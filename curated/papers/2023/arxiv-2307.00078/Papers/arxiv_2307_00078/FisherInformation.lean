module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianModel
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Gaussian Fisher Information Matrix and Cramér–Rao Lower Bound

Formalizes the complex-Gaussian Fisher Information Matrix (FIM), quadratic-form identities,
positive-semidefiniteness nullspace characterization, the complex-Gaussian log-likelihood Hessian
bridge (Section 2b), the Cramér–Rao lower bound connection to
`InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral` and
`InformationTheory.dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral_of_unbiased`,
and the $8 \times 8$ block partitioning with complex path-gain orthogonality (`arXiv:2307.00078v1`,
Section III).

## Main declarations

- `Papers.arxiv_2307_00078.gaussianFIM`: Fisher Information Matrix for a multi-transmission
  complex Gaussian observation model with noise variance $\sigma^2$.
- `Papers.arxiv_2307_00078.gaussianFIM_quadForm_eq`,
  `Papers.arxiv_2307_00078.gaussianFIM_posSemidef`,
  `Papers.arxiv_2307_00078.gaussianFIM_posDef_of_inj`: exact quadratic-form identity, positive
  semidefiniteness, and injectivity criterion for strict positive definiteness.
- `Papers.arxiv_2307_00078.posSemidef_quad_nonneg`,
  `Papers.arxiv_2307_00078.mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero`: quadratic
  nonnegativity and null-vector criterion for positive-semidefinite matrices.
- `Papers.arxiv_2307_00078.cramerRaoBoundHolds`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds.posDef`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds.posSemidef_sub_inv`,
  `Papers.arxiv_2307_00078.not_cramerRaoBoundHolds_of_not_posDef`,
  `Papers.arxiv_2307_00078.not_cramerRaoBoundHolds_zero`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds_of_fisherMatrix`,
  `Papers.arxiv_2307_00078.exists_cramerRaoBoundHolds_of_fisherMatrix_fin2`: matrix
  Loewner-order Cramér–Rao lower bound guarded by `J.PosDef`, projection and singular-FIM
  rejection lemmas, connection to `InformationTheory.fisherMatrix`, and non-degenerate
  `Fin 2` witness.
- `Papers.arxiv_2307_00078.hasDerivAt_log_properComplexGaussianPDFReal`,
  `Papers.arxiv_2307_00078.hasDerivAt_deriv_log_properComplexGaussianPDFReal`,
  `Papers.arxiv_2307_00078.neg_integral_hessian_log_properComplexGaussianPDFReal_eq_gaussianFIM`,
  `Papers.arxiv_2307_00078.gaussianFIM_eq_fisherMatrix_complexGaussianScoreOp`,
  `Papers.arxiv_2307_00078.gaussianFIM_posDef_iff_injective`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds_gaussianFIM_of_unbiased`,
  `Papers.arxiv_2307_00078.exists_cramerRaoBoundHolds_gaussianFIM_fin2`: direct complex-Gaussian
  log-likelihood Hessian to `gaussianFIM` bridge, direct CRLB for unbiased estimators, and
  unconditional `Fin 2` non-vacuity witness.
- `Papers.arxiv_2307_00078.fimBlock8x8`,
  `Papers.arxiv_2307_00078.gaussianFIM_complexGain_orth`: $8 \times 8$ FIM block partitioning
  and complex path-gain orthogonality $J_{\beta_{\mathrm{R}}, \beta_{\mathrm{I}}} = 0$.

## Source correspondence

- `main.tex` Section III Definition 1 (Eq. `(4)`,
  lines 528–557): `gaussianFIM`, `cramerRaoBoundHolds`, `cramerRaoBoundHolds_of_fisherMatrix`,
  `neg_integral_hessian_log_properComplexGaussianPDFReal_eq_gaussianFIM`,
  `gaussianFIM_eq_fisherMatrix_complexGaussianScoreOp`,
  `cramerRaoBoundHolds_gaussianFIM_of_unbiased`,
  `gaussianFIM_isSymm`, `gaussianFIM_posSemidef`.
- `main.tex` Section III Eq. `(5)` (lines 545–556): `fimBlock8x8`,
  `gaussianFIM_complexGain_orth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Matrix MeasureTheory

/-! ### 1. Gaussian Fisher Information Matrix and Quadratic-Form Identities -/

/-- Fisher Information Matrix $\mathbf{J}_{\boldsymbol{\eta}} \in \mathbb{R}^{\iota \times \iota}$
for $T$ complex Gaussian observations $\mathbf{y}_t \sim \mathcal{CN}(\boldsymbol{\mu}_t
(\boldsymbol{\eta}), \sigma^2 \mathbf{I}_{N_U})$, defined by
$[\mathbf{J}]_{i,j} = \frac{2}{\sigma^2} \sum_{t=1}^T \Re\left\{\left(\frac{\partial
\boldsymbol{\mu}_t}{\partial \eta_i}\right)^H \frac{\partial \boldsymbol{\mu}_t}{\partial
\eta_j}\right\}$. -/
@[expose] def gaussianFIM {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
      Complex.re (star (dμ i t u) * dμ j t u)

/-- Entry `(i, j)` of `gaussianFIM`. -/
@[simp]
theorem gaussianFIM_apply {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ)
    (i j : ι) :
    gaussianFIM σSq dμ i j =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ i t u) * dμ j t u) := rfl

/-- The Gaussian Fisher Information Matrix is symmetric: $\mathbf{J}^T = \mathbf{J}$. -/
theorem gaussianFIM_isSymm {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).IsSymm := by
  ext i j
  simp only [transpose_apply, gaussianFIM_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hconj : star (star (dμ i t u) * dμ j t u) = star (dμ j t u) * dμ i t u := by
    simp [mul_comm]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- The Gaussian Fisher Information Matrix is Hermitian as a real matrix. -/
theorem gaussianFIM_isHermitian {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).IsHermitian :=
  gaussianFIM_isSymm σSq dμ

/-- Exact vector quadratic form of `gaussianFIM`:
$\mathbf{x}^T \mathbf{J} \mathbf{x} = \frac{2}{\sigma^2} \sum_{t,u} \left|\sum_i x_i
\frac{\partial \mu_{t,u}}{\partial \eta_i}\right|^2$. -/
theorem gaussianFIM_quadForm_eq {ι : Type*} [Fintype ι] {T NU : ℕ} (σSq : ℝ)
    (dμ : ι → Fin T → Fin NU → ℂ) (x : ι → ℝ) :
    x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x) =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
        Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
  have hinner : ∀ t : Fin T, ∀ u : Fin NU,
      Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) =
        ∑ i : ι, ∑ j : ι, x i * Complex.re (star (dμ i t u) * dμ j t u) * x j := by
    intro t u
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x)
        = ∑ i : ι, ∑ j : ι, x i * gaussianFIM σSq dμ i j * x j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : ι, ∑ j : ι, x i * ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.re (star (dμ i t u) * dμ j t u)) * x j := by
        simp only [gaussianFIM_apply]
    _ = ∑ i : ι, ∑ t : Fin T, ∑ j : ι, ∑ u : Fin NU,
          (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc
          (∑ j : ι, x i * ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
              Complex.re (star (dμ i t u) * dμ j t u)) * x j)
              = ∑ j : ι, ∑ t : Fin T, ∑ u : Fin NU,
                  (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ ↦ by ring
          _ = ∑ t : Fin T, ∑ j : ι, ∑ u : Fin NU,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
              Finset.sum_comm
    _ = ∑ t : Fin T, ∑ i : ι, ∑ j : ι, ∑ u : Fin NU,
          (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
        Finset.sum_comm
    _ = (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          ∑ i : ι, ∑ j : ι, x i * Complex.re (star (dμ i t u) * dμ j t u) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hswap2 :
            (∑ i : ι, ∑ j : ι, ∑ u : Fin NU,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j)) =
            ∑ i : ι, ∑ u : Fin NU, ∑ j : ι,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hswap2, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
        simp_rw [hinner]

/-- Conversion between `Finsupp` matrix quadratic forms and `v ⬝ᵥ (A *ᵥ v)` on finite index
types. -/
theorem finsupp_sum_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (v : ι → ℝ) :
    ((Finsupp.equivFunOnFinite.symm v).sum fun i zi ↦
      (Finsupp.equivFunOnFinite.symm v).sum fun j zj ↦ star zi * A i j * zj) =
      v ⬝ᵥ (A *ᵥ v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    ring

/-- `Finsupp` quadratic-form identity for `gaussianFIM`. -/
theorem gaussianFIM_finsupp_quadForm_eq {ι : Type*} [Fintype ι] {T NU : ℕ} (σSq : ℝ)
    (dμ : ι → Fin T → Fin NU → ℂ) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * gaussianFIM σSq dμ i j * xj) =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
        Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
  have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * gaussianFIM σSq dμ i j * xj) =
      x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, gaussianFIM_quadForm_eq]

/-- The Gaussian Fisher Information Matrix is positive semidefinite whenever $\sigma^2 \ge 0$. -/
theorem gaussianFIM_posSemidef {ι : Type*} [Finite ι] {T NU : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine ⟨gaussianFIM_isHermitian σSq dμ, fun x ↦ ?_⟩
  rw [gaussianFIM_finsupp_quadForm_eq]
  refine mul_nonneg (div_nonneg (by norm_num) hσ) ?_
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦ Complex.normSq_nonneg _

/-- Positive definiteness of `gaussianFIM` when $\sigma^2 > 0$ and the real linear map
$x \mapsto \sum_i x_i \frac{\partial \boldsymbol{\mu}}{\partial \eta_i}$ is injective. -/
theorem gaussianFIM_posDef_of_inj {ι : Type*} [Fintype ι] {T NU : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (dμ : ι → Fin T → Fin NU → ℂ)
    (hinj : ∀ x : ι → ℝ, (∀ (t : Fin T) (u : Fin NU), ∑ i : ι, (x i : ℂ) * dμ i t u = 0) →
      x = 0) :
    (gaussianFIM σSq dμ).PosDef := by
  have hpsd := gaussianFIM_posSemidef hσ.le dμ
  refine ⟨hpsd.1, fun {x} hx ↦ ?_⟩
  refine lt_of_le_of_ne (hpsd.2 x) (Ne.symm ?_)
  intro hzero
  rw [gaussianFIM_finsupp_quadForm_eq] at hzero
  have h2σ : (2 / σSq : ℝ) ≠ 0 := (div_pos (by norm_num) hσ).ne'
  have hsum0 : (∑ t : Fin T, ∑ u : Fin NU,
      Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h2σ
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    Finset.sum_nonneg fun u _ ↦ Complex.normSq_nonneg _).mp hsum0
  have hlin : ∀ (t : Fin T) (u : Fin NU), ∑ i : ι, (x i : ℂ) * dμ i t u = 0 := fun t u ↦
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
      Complex.normSq_nonneg _).mp (ht0 t (Finset.mem_univ t)) u (Finset.mem_univ u))
  exact hx (DFunLike.ext' (hinj (fun i ↦ x i) hlin))

/-- Nonnegativity of `v ⬝ᵥ (A *ᵥ v)` for any positive-semidefinite real matrix `A`. -/
theorem posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  rw [← finsupp_sum_eq_dotProduct_mulVec]
  exact hA.2 _

/-- Any vector achieving zero quadratic form `c ⬝ᵥ (A *ᵥ c) = 0` on a positive-semidefinite
real matrix `A` lies in the nullspace `A *ᵥ c = 0`. -/
theorem mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ι → ℝ} (hc : c ⬝ᵥ (A *ᵥ c) = 0) :
    A *ᵥ c = 0 := by
  classical
  ext i
  set w : ι → ℝ := Pi.single i 1
  have hquad : ∀ r : ℝ, 0 ≤ (c + r • w) ⬝ᵥ (A *ᵥ (c + r • w)) := fun r ↦
    posSemidef_quad_nonneg hA (c + r • w)
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    calc
      u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
      _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (A *ᵥ u) ⬝ᵥ v := by rw [hA.1.isSymm.eq]
      _ = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
  have hexp : ∀ r : ℝ,
      (c + r • w) ⬝ᵥ (A *ᵥ (c + r • w)) =
        c ⬝ᵥ (A *ᵥ c) + 2 * r * (w ⬝ᵥ (A *ᵥ c)) + r ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
    intro r
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsym c w]
    ring
  set b : ℝ := w ⬝ᵥ (A *ᵥ c)
  set a : ℝ := w ⬝ᵥ (A *ᵥ w)
  have hpoly : ∀ r : ℝ, 0 ≤ 2 * r * b + r ^ 2 * a := by
    intro r
    have h := hquad r
    rw [hexp r, hc, zero_add] at h
    exact h
  have hb0 : b = 0 := by
    by_contra hb
    have h1 := hpoly (-b / (a + 1))
    have ha0 : 0 ≤ a := by
      have h0 := hquad 1
      rw [hexp 1, hc] at h0
      have hm1 := hquad (-1)
      rw [hexp (-1), hc] at hm1
      linarith
    have ha1 : 0 < a + 1 := by linarith
    have hneg : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      field_simp [ha1.ne']
      ring
    rw [hneg] at h1
    have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hb) (by linarith)
    have hden : 0 < (a + 1) ^ 2 := sq_pos_of_pos ha1
    have hlt : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hden
    linarith
  simpa [b, w, dotProduct] using hb0

/-! ### 2. Cramér–Rao Lower Bound and Block FIM Structure -/

/-- Information inequality (Cramér–Rao bound, `main.tex` Def. 1, line 539): an error covariance
matrix $\mathbf{C}$ satisfies $\mathbf{C} \succeq \mathbf{J}_{\boldsymbol{\eta}}^{-1}$ when
$\mathbf{J}_{\boldsymbol{\eta}}$ is positive definite and $\mathbf{C} -
\mathbf{J}_{\boldsymbol{\eta}}^{-1}$ is positive semidefinite. The `J.PosDef` conjunct guards
against Mathlib's totalized `Matrix.inv` (`J⁻¹ = 0`) on singular Fisher information matrices. -/
@[expose] def cramerRaoBoundHolds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov J : Matrix ι ι ℝ) : Prop :=
  J.PosDef ∧ (Cov - J⁻¹).PosSemidef

/-- Definitional equivalence for `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov J : Matrix ι ι ℝ) :
    cramerRaoBoundHolds Cov J ↔ J.PosDef ∧ (Cov - J⁻¹).PosSemidef := Iff.rfl

/-- Extract positive definiteness of the Fisher information matrix from `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds.posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (h : cramerRaoBoundHolds Cov J) : J.PosDef := h.1

/-- Extract the Loewner-order inequality `(Cov - J⁻¹).PosSemidef` from `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds.posSemidef_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (h : cramerRaoBoundHolds Cov J) : (Cov - J⁻¹).PosSemidef := h.2

/-- Negative guard: `cramerRaoBoundHolds Cov J` fails whenever `J` is not positive definite. -/
theorem not_cramerRaoBoundHolds_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (hJ : ¬ J.PosDef) : ¬ cramerRaoBoundHolds Cov J :=
  fun h ↦ hJ h.posDef

/-- Negative guard: on any nonempty parameter space, `cramerRaoBoundHolds Cov 0` is false,
blocking vacuous satisfaction via Mathlib's totalized `0⁻¹ = 0`. -/
theorem not_cramerRaoBoundHolds_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Cov : Matrix ι ι ℝ) : ¬ cramerRaoBoundHolds Cov (0 : Matrix ι ι ℝ) := by
  refine not_cramerRaoBoundHolds_of_not_posDef fun h0 ↦ ?_
  have hdiag : (0 : ℝ) < (0 : Matrix ι ι ℝ) (Classical.arbitrary ι) (Classical.arbitrary ι) :=
    h0.diag_pos
  simp at hdiag

/-- **Multivariate Cramér–Rao Bound (`main.tex` Def. 1, line 539)**:
For any finite-measure regular parametric score operator $S : (\iota \to \mathbb{R}) \to_L
L^2(\mu)$ with positive-definite `InformationTheory.fisherMatrix S` and any square-integrable
unbiased estimator $T : \Omega \to (\iota \to \mathbb{R})$ (`J = 1` in the covariance identity),
the error covariance matrix `Cov i j = ∫ x, (T x i - m i) * (T x j - m j) ∂μ` satisfies
`cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S)`. -/
theorem cramerRaoBoundHolds_of_fisherMatrix {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι] [DecidableEq ι]
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ} (hS : (InformationTheory.fisherMatrix S).PosDef)
    {T : Ω → (ι → ℝ)} (hT : ∀ a : ι, MemLp (fun x ↦ T x a) 2 μ)
    (hcov : ∀ (v w : ι → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ) :
    let m : ι → ℝ := fun a ↦ ∫ y, T y a ∂μ
    let Cov : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
    cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S) := by
  classical
  dsimp only
  set m : ι → ℝ := fun a ↦ ∫ y, T y a ∂μ
  set Cov : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
  have hint_prod : ∀ i j : ι, Integrable (fun x ↦ (T x i - m i) * (T x j - m j)) μ := by
    intro i j
    have hi : MemLp (fun x ↦ T x i - m i) 2 μ := (hT i).sub (memLp_const (m i))
    have hj : MemLp (fun x ↦ T x j - m j) 2 μ := (hT j).sub (memLp_const (m j))
    exact hi.integrable_mul hj
  have hsum_int_fn : ∀ (s : Finset ι) (g : ι → Ω → ℝ),
      (∀ k ∈ s, Integrable (g k) μ) →
      Integrable (fun x ↦ ∑ k ∈ s, g k x) μ ∧
        (∑ k ∈ s, ∫ x, g k x ∂μ) = ∫ x, ∑ k ∈ s, g k x ∂μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert k s hk ih =>
      have hk_int : Integrable (g k) μ := hg k (Finset.mem_insert_self k s)
      have hs_int : ∀ a ∈ s, Integrable (g a) μ := fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
      rcases ih hs_int with ⟨hsum_i, hsum_eq⟩
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hk]
        exact hk_int.add hsum_i
      · simp only [Finset.sum_insert hk, hsum_eq]
        exact (MeasureTheory.integral_add hk_int hsum_i).symm
  have hCovHerm : Cov.IsHermitian := by
    ext i j
    simp only [Cov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hJInvHerm : (InformationTheory.fisherMatrix S)⁻¹.IsHermitian := hS.inv.1
  have hquad_cov : ∀ w : ι → ℝ,
      w ⬝ᵥ (Cov *ᵥ w) = ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ := by
    intro w
    have h1 : ∀ i : ι,
        Integrable (fun x ↦ ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) μ ∧
        (∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ) =
          ∫ x, (∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := by
      intro i
      have hsub := hsum_int_fn Finset.univ
        (fun j x ↦ w i * w j * ((T x i - m i) * (T x j - m j)))
        (fun j _ ↦ (hint_prod i j).const_mul _)
      refine ⟨hsub.1, ?_⟩
      rw [← hsub.2]
      refine Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    have h2 := hsum_int_fn Finset.univ
      (fun i x ↦ ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j)))
      (fun i _ ↦ (h1 i).1)
    have hsum_int :
        (∑ i : ι, ∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ) =
        ∫ x, (∑ i : ι, ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := by
      rw [← h2.2]
      refine Finset.sum_congr rfl fun i _ ↦ (h1 i).2
    calc
      w ⬝ᵥ (Cov *ᵥ w)
          = ∑ i : ι, ∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ := by
            simp only [dotProduct, Matrix.mulVec, Cov, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∫ x, (∑ i : ι, ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := hsum_int
      _ = ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            simp only [dotProduct, Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT (J := 1)
    (fun v w ↦ by simpa [Matrix.one_mulVec] using hcov v w)
  refine ⟨hS, hCovHerm.sub hJInvHerm, fun x ↦ ?_⟩
  have hquad_sub :
      (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (Cov - (InformationTheory.fisherMatrix S)⁻¹) i j * xj) =
      (x : ι → ℝ) ⬝ᵥ (Cov *ᵥ (x : ι → ℝ)) -
        (x : ι → ℝ) ⬝ᵥ ((InformationTheory.fisherMatrix S)⁻¹ *ᵥ (x : ι → ℝ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hrow : ∀ i : ι,
        (x.sum fun j xj ↦
          star (x i) * (Cov - (InformationTheory.fisherMatrix S)⁻¹) i j * xj) =
        x i * (Cov *ᵥ (x : ι → ℝ)) i -
          x i * ((InformationTheory.fisherMatrix S)⁻¹ *ᵥ (x : ι → ℝ)) i := by
      intro i
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, Matrix.sub_apply, Matrix.mulVec, dotProduct, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_sub_distrib, dotProduct]
  rw [hquad_sub, hquad_cov (x : ι → ℝ)]
  have hxcr := hcr (x : ι → ℝ)
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hxcr
  linarith

/-- Unconditional non-vacuity witness for `cramerRaoBoundHolds_of_fisherMatrix` and
`cramerRaoBoundHolds` on `Bool × Bool` with two real parameters (`Fin 2 → ℝ`). -/
theorem exists_cramerRaoBoundHolds_of_fisherMatrix_fin2 :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ) (T : Bool × Bool → (Fin 2 → ℝ)),
      (InformationTheory.fisherMatrix S).PosDef ∧
      (∀ a : Fin 2, MemLp (fun x ↦ T x a) 2 μ) ∧
      (∀ (v w : Fin 2 → ℝ),
        w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ) ∧
      let m : Fin 2 → ℝ := fun a ↦ ∫ y, T y a ∂μ
      let Cov : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
      cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S) := by
  rcases InformationTheory.exists_cramerRao_equality_fin2 with
    ⟨μ, hprob, S₀, T₀, _, hfisher_id, hcov₀, _⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ := S₀.comp e.symm.toContinuousLinearMap
  let T : Bool × Bool → (Fin 2 → ℝ) := fun x ↦ e (T₀ x)
  have hinj₀ : Function.Injective S₀ :=
    (InformationTheory.injective_fisherOperator_iff S₀).mp
      (by rw [hfisher_id]; exact Function.injective_id)
  have hS : (InformationTheory.fisherMatrix S).PosDef :=
    (InformationTheory.posDef_fisherMatrix_iff_injective S).mpr (hinj₀.comp e.symm.injective)
  have hT : ∀ a : Fin 2, MemLp (fun x ↦ T x a) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean : e (∫ y, T₀ y ∂μ) = fun a ↦ ∫ y, T y a ∂μ := by
    ext a
    have hcomm : e (∫ y, T₀ y ∂μ) = ∫ y, e (T₀ y) ∂μ :=
      (e.toContinuousLinearMap.integral_comp_comm Integrable.of_finite).symm
    rw [hcomm]
    exact MeasureTheory.eval_integral (fun _ ↦ Integrable.of_finite) a
  have hcov : ∀ (v w : Fin 2 → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ := by
    intro v w
    have h0 := hcov₀ (e.symm v) (e.symm w)
    have hinner_vw : inner ℝ (e.symm v) (e.symm w) = w ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    rw [hinner_vw] at h0
    refine h0.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    have hinner_Tx :
        inner ℝ (e.symm w) (T₀ x - ∫ y, T₀ y ∂μ) =
          w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (T₀ x - ∫ y, T₀ y ∂μ).ofLp ⬝ᵥ w = w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)
      rw [dotProduct_comm, ← hmean]
      rfl
    dsimp only
    rw [hinner_Tx]
    rfl
  exact ⟨μ, hprob, S, T, hS, hT, hcov, cramerRaoBoundHolds_of_fisherMatrix hS hT hcov⟩

/-! ### 2b. Complex-Gaussian Log-Likelihood Hessian and Cramér–Rao Bridge -/

section ComplexGaussianBridge

open Filter TauCeti.Probability
open scoped ComplexOrder Topology

private lemma inv_sq_smul_one_complex' {κ : Type*} [Fintype κ] [DecidableEq κ]
    {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ))⁻¹ = (((σ ^ 2)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have hσC : (σ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hσ).ne'
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσC, one_smul]

private lemma log_properComplexGaussianPDFReal_sq_smul_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m y : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) y) =
      -(1 / σ ^ 2) * ∑ k : κ, ((y k - m k).re ^ 2 + (y k - m k).im ^ 2) -
        Real.log (Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ) := by
  have hC : ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).PosDef :=
    InformationTheory.posDef_sq_smul_one_complex hσ
  have hdet : (((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).det).re = (σ ^ 2) ^ Fintype.card κ := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    norm_cast
  have hquad :
      (star (y - m) ⬝ᵥ ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ))⁻¹ *ᵥ (y - m)).re =
        (1 / σ ^ 2) * ∑ k : κ, ((y k - m k).re ^ 2 + (y k - m k).im ^ 2) := by
    rw [inv_sq_smul_one_complex' hσ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.mul_re]
    have him : (((σ ^ 2)⁻¹ : ℂ)).im = 0 := by norm_cast
    have hre : (((σ ^ 2)⁻¹ : ℂ)).re = (σ ^ 2)⁻¹ := by norm_cast
    rw [him, zero_mul, sub_zero, hre, one_div]
    congr 1
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.sub_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [properComplexGaussianPDFReal_of_posDef m y hC, hdet, hquad]
  have hpos_den : 0 < Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ :=
    mul_pos (pow_pos Real.pi_pos _) (pow_pos (sq_pos_of_pos hσ) _)
  rw [Real.log_div (Real.exp_pos _).ne' hpos_den.ne', Real.log_exp]
  ring

/-- First directional derivative of the proper complex Gaussian log-likelihood
$\ln \chi(\mathbf{y} \mid \boldsymbol{\eta})$ equals the complex Gaussian score function
$\frac{2}{\sigma^2} \Re\bigl\{(\mathbf{y} - \mathbf{h}(\boldsymbol{\eta}))^H
\frac{\partial \mathbf{h}}{\partial s}\bigr\}$ (`main.tex` Def. 1 & line 557). -/
theorem hasDerivAt_log_properComplexGaussianPDFReal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : ℝ → (κ → ℂ)} {g' : κ → ℂ} {s₀ : ℝ} (hg : HasDerivAt g g' s₀)
    (y : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s ↦ Real.log (properComplexGaussianPDFReal (g s) ((σ ^ 2 : ℂ) • 1) y))
      ((2 / σ ^ 2) * ∑ k : κ, (star (y k - g s₀ k) * g' k).re) s₀ := by
  have hfun :
      (fun s ↦ Real.log (properComplexGaussianPDFReal (g s) ((σ ^ 2 : ℂ) • 1) y)) =
        fun s ↦ -(1 / σ ^ 2) * ∑ k : κ, ((y k - g s k).re ^ 2 + (y k - g s k).im ^ 2) -
          Real.log (Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ) :=
    funext fun s ↦ log_properComplexGaussianPDFReal_sq_smul_one (g s) y hσ
  rw [hfun]
  have hterm : ∀ k : κ,
      HasDerivAt (fun s ↦ (y k - g s k).re ^ 2 + (y k - g s k).im ^ 2)
        (-2 * (star (y k - g s₀ k) * g' k).re) s₀ := by
    intro k
    have hgk : HasDerivAt (fun s ↦ g s k) (g' k) s₀ :=
      (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s₀ hg
    have hdiff : HasDerivAt (fun s ↦ y k - g s k) (-g' k) s₀ := by
      simpa only [zero_sub] using (hasDerivAt_const s₀ (y k)).fun_sub hgk
    have hre : HasDerivAt (fun s ↦ (y k - g s k).re) (-(g' k).re) s₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hdiff
    have him : HasDerivAt (fun s ↦ (y k - g s k).im) (-(g' k).im) s₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hdiff
    have hsq := (hre.pow 2).fun_add (him.pow 2)
    convert hsq using 1
    simp only [Nat.cast_ofNat, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hsum :
      HasDerivAt (fun s ↦ ∑ k : κ, ((y k - g s k).re ^ 2 + (y k - g s k).im ^ 2))
        (∑ k : κ, (-2 * (star (y k - g s₀ k) * g' k).re)) s₀ := by
    convert HasDerivAt.sum fun k _ ↦ hterm k using 1
    ext s
    simp [Finset.sum_apply]
  have hmul := (hsum.const_mul (-(1 / σ ^ 2))).sub_const
    (Real.log (Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ))
  convert hmul using 1
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- Second mixed partial derivative of the proper complex Gaussian log-likelihood
$\frac{\partial^2 \ln \chi(\mathbf{y} \mid \boldsymbol{\eta})}{\partial \eta_j \partial \eta_i}$
at $\boldsymbol{\eta}_0$ (`main.tex` Eq. (4)). -/
theorem hasDerivAt_deriv_log_properComplexGaussianPDFReal {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : (ι → ℝ) → (κ → ℂ)} {θ₀ : ι → ℝ} (i j : ι) [DecidableEq ι]
    {dh_i : ℝ → (κ → ℂ)} {d_j d_ij : κ → ℂ}
    (hd_i : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) (dh_i t) 0)
    (hd_j : HasDerivAt (fun t : ℝ ↦ h (θ₀ + t • Pi.single j 1)) d_j 0)
    (hd_ij : HasDerivAt dh_i d_ij 0)
    (y : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (properComplexGaussianPDFReal
          (h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) ((σ ^ 2 : ℂ) • 1) y)) 0)
      (-(2 / σ ^ 2) * ∑ k : κ, (star (dh_i 0 k) * d_j k).re +
        (2 / σ ^ 2) * ∑ k : κ, (star (y k - h θ₀ k) * d_ij k).re) 0 := by
  have hev :
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (properComplexGaussianPDFReal
          (h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) ((σ ^ 2 : ℂ) • 1) y)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (2 / σ ^ 2) * ∑ k : κ,
        (star (y k - h (θ₀ + t • Pi.single j 1) k) * dh_i t k).re := by
    filter_upwards [hd_i] with t ht
    have hlog := hasDerivAt_log_properComplexGaussianPDFReal ht y hσ
    simpa [zero_smul, add_zero] using hlog.deriv
  rw [Filter.EventuallyEq.hasDerivAt_iff hev]
  have hterm : ∀ k : κ,
      HasDerivAt (fun t : ℝ ↦ (star (y k - h (θ₀ + t • Pi.single j 1) k) * dh_i t k).re)
        (-(star (dh_i 0 k) * d_j k).re + (star (y k - h θ₀ k) * d_ij k).re) 0 := by
    intro k
    have hjk : HasDerivAt (fun t : ℝ ↦ h (θ₀ + t • Pi.single j 1) k) (d_j k) 0 :=
      (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_j
    have hijk : HasDerivAt (fun t : ℝ ↦ dh_i t k) (d_ij k) 0 :=
      (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_ij
    have hdiff : HasDerivAt (fun t : ℝ ↦ y k - h (θ₀ + t • Pi.single j 1) k) (-d_j k) 0 := by
      simpa only [zero_sub] using (hasDerivAt_const 0 (y k)).fun_sub hjk
    have hconj : HasDerivAt (fun t : ℝ ↦ star (y k - h (θ₀ + t • Pi.single j 1) k))
        (star (-d_j k)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hdiff
    have hmul := hconj.fun_mul hijk
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
    change HasDerivAt (fun t : ℝ ↦ (star (y k - h (θ₀ + t • Pi.single j 1) k) * dh_i t k).re)
      _ 0 at hre
    refine hre.congr_deriv ?_
    simp only [zero_smul, add_zero, Complex.reCLM_apply, Complex.add_re, star_neg, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ k : κ, (star (y k - h (θ₀ + t • Pi.single j 1) k) * dh_i t k).re)
        (∑ k : κ, (-(star (dh_i 0 k) * d_j k).re + (star (y k - h θ₀ k) * d_ij k).re)) 0 := by
    convert HasDerivAt.sum fun k _ ↦ hterm k using 1
    ext t
    simp [Finset.sum_apply]
  have hmul := hsum.const_mul (2 / σ ^ 2)
  convert hmul using 1
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add, mul_neg, neg_mul]

/-- **Complex-Gaussian Log-Likelihood Hessian Identity (`main.tex` Eq. `(4)` & line 557)**:
For a proper complex Gaussian observation model
$\mathbf{y} \sim \mathcal{CN}(\mathbf{h}(\boldsymbol{\eta}), \sigma^2 \mathbf{I})$ on
$\mathrm{Fin}\;T \times \mathrm{Fin}\;N_U$ with $\sigma > 0$, the negative expected Hessian of
the log-likelihood $\ln \chi(\mathbf{y} \mid \boldsymbol{\eta})$ at $\boldsymbol{\eta}_0$
equals `gaussianFIM (σ ^ 2) dμ`:
$$-\mathbb{E}_{\mathbf{y}}\!\left[\frac{\partial^2 \ln \chi(\mathbf{y} \mid \boldsymbol{\eta})}
{\partial \eta_j \partial \eta_i}\right] = [\mathbf{J}_{\boldsymbol{\eta}}]_{i,j}.$$ -/
theorem neg_integral_hessian_log_properComplexGaussianPDFReal_eq_gaussianFIM
    {ι : Type*} [DecidableEq ι] {T NU : ℕ}
    {h : (ι → ℝ) → (Fin T × Fin NU → ℂ)} {θ₀ : ι → ℝ} (i j : ι)
    {dh_i : ℝ → (Fin T × Fin NU → ℂ)} {d_j d_ij : Fin T × Fin NU → ℂ}
    (hd_i : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) (dh_i t) 0)
    (hd_j : HasDerivAt (fun t : ℝ ↦ h (θ₀ + t • Pi.single j 1)) d_j 0)
    (hd_ij : HasDerivAt dh_i d_ij 0)
    {σ : ℝ} (hσ : 0 < σ)
    (dμ : ι → Fin T → Fin NU → ℂ)
    (hdμ_i : ∀ t u, dμ i t u = dh_i 0 (t, u))
    (hdμ_j : ∀ t u, dμ j t u = d_j (t, u)) :
    -(∫ y : Fin T × Fin NU → ℂ,
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (properComplexGaussianPDFReal
          (h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) ((σ ^ 2 : ℂ) • 1) y)) 0) 0
      ∂(InformationTheory.properComplexGaussianLocationModel h σ θ₀)) =
      gaussianFIM (σ ^ 2) dμ i j := by
  let P₀ := InformationTheory.properComplexGaussianLocationModel h σ θ₀
  have hderiv : ∀ y : Fin T × Fin NU → ℂ,
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (properComplexGaussianPDFReal
          (h (θ₀ + s • Pi.single i 1 + t • Pi.single j 1)) ((σ ^ 2 : ℂ) • 1) y)) 0) 0 =
      -(2 / σ ^ 2) * ∑ k : Fin T × Fin NU, (star (dh_i 0 k) * d_j k).re +
        (2 / σ ^ 2) * ∑ k : Fin T × Fin NU, (star (y k - h θ₀ k) * d_ij k).re :=
    fun y ↦ (hasDerivAt_deriv_log_properComplexGaussianPDFReal i j hd_i hd_j hd_ij y hσ).deriv
  simp_rw [hderiv]
  let D_ij : (ι → ℝ) →L[ℝ] (Fin T × Fin NU → ℂ) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight d_ij
  have hscore_eq : ∀ y : Fin T × Fin NU → ℂ,
      (2 / σ ^ 2) * ∑ k : Fin T × Fin NU, (star (y k - h θ₀ k) * d_ij k).re =
        InformationTheory.complexGaussianScoreFun h σ D_ij θ₀ (Pi.single i 1) y := by
    intro y
    simp only [InformationTheory.complexGaussianScoreFun_apply, D_ij,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      one_smul]
  simp_rw [hscore_eq]
  have hint_score :
      Integrable (InformationTheory.complexGaussianScoreFun h σ D_ij θ₀ (Pi.single i 1)) P₀ :=
    (InformationTheory.memLp_complexGaussianScoreFun h σ D_ij θ₀ (Pi.single i 1)).integrable
      one_le_two
  have hint_const :
      Integrable (fun _ : Fin T × Fin NU → ℂ ↦
        -(2 / σ ^ 2) * ∑ k : Fin T × Fin NU, (star (dh_i 0 k) * d_j k).re) P₀ :=
    integrable_const _
  rw [MeasureTheory.integral_add hint_const hint_score,
    InformationTheory.integral_complexGaussianScoreFun_eq_zero h σ D_ij θ₀ (Pi.single i 1),
    add_zero, MeasureTheory.integral_const, smul_eq_mul,
    show P₀.real Set.univ = 1 by simp [Measure.real, measure_univ],
    one_mul, neg_mul, neg_neg, gaussianFIM_apply, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hdμ_i t u, hdμ_j t u]

/-- Identification of `gaussianFIM` with the $L^2$-score Fisher information matrix
`InformationTheory.fisherMatrix (InformationTheory.complexGaussianScoreOp h σ Dh θ₀)`
for a proper complex Gaussian location model
$\mathbf{y} \sim \mathcal{CN}(\mathbf{h}(\boldsymbol{\eta}), \sigma^2 \mathbf{I})$
(`main.tex` Eq. `(4)` & line 557). -/
theorem gaussianFIM_eq_fisherMatrix_complexGaussianScoreOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T NU : ℕ} (h : (ι → ℝ) → (Fin T × Fin NU → ℂ)) {σ : ℝ} (hσ : 0 < σ)
    (Dh : (ι → ℝ) →L[ℝ] (Fin T × Fin NU → ℂ)) (θ₀ : ι → ℝ) :
    gaussianFIM (σ ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u)) =
      InformationTheory.fisherMatrix (InformationTheory.complexGaussianScoreOp h σ Dh θ₀) := by
  ext i j
  rw [gaussianFIM_apply, InformationTheory.fisherMatrix_complexGaussianScoreOp h hσ Dh θ₀ i j,
    Fintype.sum_prod_type]

/-- Positive definiteness of `gaussianFIM` for a proper complex Gaussian location model with
$\sigma > 0$ holds if and only if the Fréchet derivative `Dh` is injective. -/
theorem gaussianFIM_posDef_iff_injective {ι : Type*} [Finite ι] [DecidableEq ι]
    {T NU : ℕ} (h : (ι → ℝ) → (Fin T × Fin NU → ℂ)) {σ : ℝ} (hσ : 0 < σ)
    (Dh : (ι → ℝ) →L[ℝ] (Fin T × Fin NU → ℂ)) (θ₀ : ι → ℝ) :
    (gaussianFIM (σ ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))).PosDef ↔
      Function.Injective Dh := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [gaussianFIM_eq_fisherMatrix_complexGaussianScoreOp h hσ Dh θ₀,
    InformationTheory.posDef_fisherMatrix_complexGaussianScoreOp_iff h hσ Dh θ₀]

/-- **Complex-Gaussian Cramér–Rao Lower Bound (`main.tex` Def. 1, line 539 & line 557)**:
For a proper complex Gaussian observation model
$\mathbf{y} \sim \mathcal{CN}(\mathbf{h}(\boldsymbol{\eta}), \sigma^2 \mathbf{I})$ on
$\mathrm{Fin}\;T \times \mathrm{Fin}\;N_U$ with $\sigma > 0$, Fréchet derivative $\mathrm{Dh}$
at $\boldsymbol{\eta}_0$, positive-definite `gaussianFIM`, and any locally unbiased regular
estimator $T_{\mathrm{est}}$, the error covariance matrix satisfies
`cramerRaoBoundHolds Cov (gaussianFIM (σ ^ 2) dμ)`. -/
theorem cramerRaoBoundHolds_gaussianFIM_of_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T NU : ℕ} {h : (ι → ℝ) → (Fin T × Fin NU → ℂ)}
    {Dh : (ι → ℝ) →L[ℝ] (Fin T × Fin NU → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ : ι → ℝ} (hh : HasFDerivAt h Dh θ₀)
    (hFIM : (gaussianFIM (σ ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))).PosDef)
    {T_est : (Fin T × Fin NU → ℂ) → (ι → ℝ)}
    (hT_meas : ∀ i : ι, Measurable (fun z ↦ T_est z i))
    (hT_lp : ∀ i : ι, ∀ᶠ θ in 𝓝 θ₀,
      MemLp (fun z ↦ T_est z i) 2 (InformationTheory.properComplexGaussianLocationModel h σ θ))
    (hT_cont : ∀ i j : ι, ContinuousAt (fun t : ℝ ↦
      ∫ z, T_est z i ^ 2
        ∂(InformationTheory.properComplexGaussianLocationModel h σ (θ₀ + t • Pi.single j 1))) 0)
    (hunb : ∀ᶠ θ in 𝓝 θ₀, ∀ i : ι,
      ∫ z, T_est z i ∂(InformationTheory.properComplexGaussianLocationModel h σ θ) = θ i) :
    let P₀ := InformationTheory.properComplexGaussianLocationModel h σ θ₀
    let Cov : Matrix ι ι ℝ :=
      Matrix.of fun i j ↦ ∫ z, (T_est z i - θ₀ i) * (T_est z j - θ₀ j) ∂P₀
    cramerRaoBoundHolds Cov (gaussianFIM (σ ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))) := by
  classical
  dsimp only
  set P₀ := InformationTheory.properComplexGaussianLocationModel h σ θ₀
  set Cov : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ ∫ z, (T_est z i - θ₀ i) * (T_est z j - θ₀ j) ∂P₀
  have hDh : Function.Injective Dh :=
    (gaussianFIM_posDef_iff_injective h hσ Dh θ₀).mp hFIM
  have hT_at : ∀ i : ι, MemLp (fun z ↦ T_est z i) 2 P₀ := fun i ↦ (hT_lp i).self_of_nhds
  have hint_prod : ∀ i j : ι, Integrable (fun z ↦ (T_est z i - θ₀ i) * (T_est z j - θ₀ j)) P₀ :=
    fun i j ↦ ((hT_at i).sub (memLp_const (θ₀ i))).integrable_mul
      ((hT_at j).sub (memLp_const (θ₀ j)))
  have hsum_int_fn : ∀ (s : Finset ι) (g : ι → (Fin T × Fin NU → ℂ) → ℝ),
      (∀ k ∈ s, Integrable (g k) P₀) →
      Integrable (fun x ↦ ∑ k ∈ s, g k x) P₀ ∧
        (∑ k ∈ s, ∫ x, g k x ∂P₀) = ∫ x, ∑ k ∈ s, g k x ∂P₀ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert k s hk ih =>
      have hk_int : Integrable (g k) P₀ := hg k (Finset.mem_insert_self k s)
      have hs_int : ∀ a ∈ s, Integrable (g a) P₀ := fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
      rcases ih hs_int with ⟨hsum_i, hsum_eq⟩
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hk]; exact hk_int.add hsum_i
      · simp only [Finset.sum_insert hk, hsum_eq]
        exact (MeasureTheory.integral_add hk_int hsum_i).symm
  have hCovHerm : Cov.IsHermitian := by
    ext i j
    simp only [Cov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hquad_cov : ∀ w : ι → ℝ,
      w ⬝ᵥ (Cov *ᵥ w) = ∫ z, (w ⬝ᵥ (T_est z - θ₀)) ^ 2 ∂P₀ := by
    intro w
    have h1 : ∀ i : ι,
        Integrable (fun z ↦ ∑ j : ι, w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j))) P₀ ∧
        (∑ j : ι, w i * w j * ∫ z, (T_est z i - θ₀ i) * (T_est z j - θ₀ j) ∂P₀) =
          ∫ z, (∑ j : ι, w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j))) ∂P₀ := by
      intro i
      have hsub := hsum_int_fn Finset.univ
        (fun j z ↦ w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j)))
        (fun j _ ↦ (hint_prod i j).const_mul _)
      refine ⟨hsub.1, ?_⟩
      rw [← hsub.2]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    have h2 := hsum_int_fn Finset.univ
      (fun i z ↦ ∑ j : ι, w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j)))
      (fun i _ ↦ (h1 i).1)
    have hsum_int :
        (∑ i : ι, ∑ j : ι, w i * w j * ∫ z, (T_est z i - θ₀ i) * (T_est z j - θ₀ j) ∂P₀) =
        ∫ z, (∑ i : ι, ∑ j : ι, w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j))) ∂P₀ := by
      rw [← h2.2]
      exact Finset.sum_congr rfl fun i _ ↦ (h1 i).2
    calc
      w ⬝ᵥ (Cov *ᵥ w)
          = ∑ i : ι, ∑ j : ι, w i * w j *
              ∫ z, (T_est z i - θ₀ i) * (T_est z j - θ₀ j) ∂P₀ := by
            simp only [dotProduct, Matrix.mulVec, Cov, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∫ z, (∑ i : ι, ∑ j : ι, w i * w j * ((T_est z i - θ₀ i) * (T_est z j - θ₀ j))) ∂P₀ :=
            hsum_int
      _ = ∫ z, (w ⬝ᵥ (T_est z - θ₀)) ^ 2 ∂P₀ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            simp only [dotProduct, Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcr :=
    InformationTheory.dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral_of_unbiased
      hσ hh hDh hT_meas hT_lp hT_cont hunb
  rw [← gaussianFIM_eq_fisherMatrix_complexGaussianScoreOp h hσ Dh θ₀] at hcr
  refine ⟨hFIM, hCovHerm.sub hFIM.inv.1, fun x ↦ ?_⟩
  let J := gaussianFIM (σ ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))
  have hquad_sub :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Cov - J⁻¹) i j * xj) =
      (x : ι → ℝ) ⬝ᵥ (Cov *ᵥ (x : ι → ℝ)) - (x : ι → ℝ) ⬝ᵥ (J⁻¹ *ᵥ (x : ι → ℝ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hrow : ∀ i : ι,
        (x.sum fun j xj ↦ star (x i) * (Cov - J⁻¹) i j * xj) =
        x i * (Cov *ᵥ (x : ι → ℝ)) i - x i * (J⁻¹ *ᵥ (x : ι → ℝ)) i := by
      intro i
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, Matrix.sub_apply, Matrix.mulVec, dotProduct, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_sub_distrib, dotProduct]
  rw [hquad_sub, hquad_cov (x : ι → ℝ)]
  have hxcr := hcr (x : ι → ℝ)
  linarith

/-- Unconditional non-vacuity witness for the complex-Gaussian log-likelihood Hessian identity
(`neg_integral_hessian_log_properComplexGaussianPDFReal_eq_gaussianFIM`) and the direct
complex-Gaussian Cramér–Rao bound (`cramerRaoBoundHolds_gaussianFIM_of_unbiased`) on
$T = 1, N_U = 2$ with $\sigma = 1$ and linear mean $\mathbf{h}(\boldsymbol{\theta}) =
\boldsymbol{\theta}$. -/
theorem exists_cramerRaoBoundHolds_gaussianFIM_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 1 × Fin 2 → ℂ))
      (Dh : (Fin 2 → ℝ) →L[ℝ] (Fin 1 × Fin 2 → ℂ))
      (T_est : (Fin 1 × Fin 2 → ℂ) → (Fin 2 → ℝ)),
      HasFDerivAt h Dh 0 ∧
      let J := gaussianFIM (1 ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))
      let P₀ := InformationTheory.properComplexGaussianLocationModel h 1 0
      let Cov : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ ∫ z, (T_est z i - (0 : Fin 2 → ℝ) i) *
          (T_est z j - (0 : Fin 2 → ℝ) j) ∂P₀
      J = (2 : ℝ) • 1 ∧ J.PosDef ∧ cramerRaoBoundHolds Cov J ∧
        (∀ i j : Fin 2,
          -(∫ y : Fin 1 × Fin 2 → ℂ,
            deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
              Real.log (properComplexGaussianPDFReal
                (h ((0 : Fin 2 → ℝ) + s • Pi.single i 1 + t • Pi.single j 1))
                ((1 ^ 2 : ℂ) • 1) y)) 0) 0 ∂P₀) = J i j) := by
  let h : (Fin 2 → ℝ) → (Fin 1 × Fin 2 → ℂ) := fun θ p ↦ (θ p.2 : ℂ)
  let Dh : (Fin 2 → ℝ) →L[ℝ] (Fin 1 × Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun p ↦
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj p.2 : (Fin 2 → ℝ) →L[ℝ] ℝ)
  let T_est : (Fin 1 × Fin 2 → ℂ) → (Fin 2 → ℝ) := fun z i ↦ (z (0, i)).re
  have hfun_eq : ∀ θ : Fin 2 → ℝ, h θ = Dh θ := fun θ ↦ by
    ext p
    simp [h, Dh]
  have hh : HasFDerivAt h Dh 0 := by
    rw [show h = fun θ ↦ Dh θ from funext hfun_eq]
    exact Dh.hasFDerivAt
  have hDh_eq : ∀ i t u, Dh (Pi.single i 1) (t, u) = if u = i then (1 : ℂ) else 0 := by
    intro i t u
    simp only [Dh, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.single_apply]
    split_ifs <;> simp
  have hJ : gaussianFIM (1 ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u)) = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussianFIM_apply, hDh_eq, Fin.sum_univ_two]
  have hFIM : (gaussianFIM (1 ^ 2) (fun i t u ↦ Dh (Pi.single i 1) (t, u))).PosDef := by
    rw [hJ]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hT_meas : ∀ i : Fin 2, Measurable (fun z : Fin 1 × Fin 2 → ℂ ↦ T_est z i) := fun i ↦
    Complex.continuous_re.measurable.comp (measurable_pi_apply (0, i))
  have hT_lp : ∀ i : Fin 2, ∀ θ : Fin 2 → ℝ,
      MemLp (fun z ↦ T_est z i) 2 (InformationTheory.properComplexGaussianLocationModel h 1 θ) := by
    intro i θ
    rw [InformationTheory.properComplexGaussianLocationModel_apply]
    have hz := memLp_apply_properComplexGaussianMeasure (h θ) (((1 : ℝ) : ℂ) ^ 2 • 1) (0, i) 2
      (by norm_num)
    refine hz.norm.mono' (hT_meas i).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa [T_est, norm_norm] using Complex.abs_re_le_norm (z (0, i))
  have hint_id : ∀ θ : Fin 2 → ℝ,
      Integrable (id : (Fin 1 × Fin 2 → ℂ) → (Fin 1 × Fin 2 → ℂ))
        (InformationTheory.properComplexGaussianLocationModel h 1 θ) := by
    intro θ
    rw [InformationTheory.properComplexGaussianLocationModel_apply]
    have hcoord : ∀ k : Fin 1 × Fin 2,
        Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦ ‖z k‖)
          (properComplexGaussianMeasure (h θ) (((1 : ℝ) : ℂ) ^ 2 • 1)) :=
      fun k ↦ ((memLp_apply_properComplexGaussianMeasure (h θ) (((1 : ℝ) : ℂ) ^ 2 • 1) k 1
        (by norm_num)).integrable le_rfl).norm
    have hsum :
        Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦ ‖z (0, 0)‖ + ‖z (0, 1)‖)
          (properComplexGaussianMeasure (h θ) (((1 : ℝ) : ℂ) ^ 2 • 1)) :=
      (hcoord (0, 0)).add (hcoord (0, 1))
    refine hsum.mono' (continuous_id.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [id_eq, pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rintro ⟨t, u⟩
    fin_cases t; fin_cases u
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hunb_all : ∀ θ : Fin 2 → ℝ, ∀ i : Fin 2,
      ∫ z, T_est z i ∂(InformationTheory.properComplexGaussianLocationModel h 1 θ) = θ i := by
    intro θ i
    let P := InformationTheory.properComplexGaussianLocationModel h 1 θ
    let ev : (Fin 1 × Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (0, i)
    have hcoord_int : ∫ z, z (0, i) ∂P = h θ (0, i) := by
      have h1 := ev.integral_comp_comm (hint_id θ)
      change ∫ z, z (0, i) ∂P = (∫ z, z ∂P) (0, i) at h1
      rw [h1]
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply,
        integral_id_properComplexGaussianMeasure]
    have hcoord_int' : Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦ z (0, i)) P := by
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply]
      exact (memLp_apply_properComplexGaussianMeasure (h θ) (((1 : ℝ) : ℂ) ^ 2 • 1) (0, i) 1
        (by norm_num)).integrable le_rfl
    have hre := Complex.reCLM.integral_comp_comm hcoord_int'
    change ∫ z, T_est z i ∂P = (∫ z, z (0, i) ∂P).re at hre
    rw [hre, hcoord_int]
    simp [h]
  have hsq_eval : ∀ θ : Fin 2 → ℝ, ∀ i : Fin 2,
      ∫ z, T_est z i ^ 2 ∂(InformationTheory.properComplexGaussianLocationModel h 1 θ) =
        θ i ^ 2 + 1 / 2 := by
    intro θ i
    let P := InformationTheory.properComplexGaussianLocationModel h 1 θ
    let C : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := ((1 : ℝ) : ℂ) ^ 2 • 1
    have hC : C.PosSemidef := (InformationTheory.posDef_sq_smul_one_complex one_pos).posSemidef
    have hcov_int :
        Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦
          (z (0, i) - h θ (0, i)) * star (z (0, i) - h θ (0, i))) P := by
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply]
      exact integrable_mul_conj_sub_properComplexGaussianMeasure (h θ) C (0, i) (0, i)
    have hpseudo_int :
        Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦
          (z (0, i) - h θ (0, i)) * (z (0, i) - h θ (0, i))) P := by
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply]
      exact integrable_mul_sub_properComplexGaussianMeasure (h θ) C (0, i) (0, i)
    have hsum_int :
        Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦
          (z (0, i) - h θ (0, i)) * star (z (0, i) - h θ (0, i)) +
            (z (0, i) - h θ (0, i)) * (z (0, i) - h θ (0, i))) P :=
      hcov_int.add hpseudo_int
    have hcov_val :
        ∫ z, (z (0, i) - h θ (0, i)) * star (z (0, i) - h θ (0, i)) ∂P = 1 := by
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply]
      have h1 := integral_mul_conj_sub_properComplexGaussianMeasure (h θ) hC (0, i) (0, i)
      simpa [C] using h1
    have hpseudo_val :
        ∫ z, (z (0, i) - h θ (0, i)) * (z (0, i) - h θ (0, i)) ∂P = 0 := by
      simp only [P, InformationTheory.properComplexGaussianLocationModel_apply]
      exact integral_mul_sub_properComplexGaussianMeasure (h θ) hC (0, i) (0, i)
    have hre_centered :
        ∫ z, (T_est z i - θ i) ^ 2 ∂P = 1 / 2 := by
      have hre := Complex.reCLM.integral_comp_comm hsum_int
      rw [MeasureTheory.integral_add hcov_int hpseudo_int, hcov_val, hpseudo_val, add_zero] at hre
      have hpt : ∀ z : Fin 1 × Fin 2 → ℂ,
          (T_est z i - θ i) ^ 2 =
            (1 / 2 : ℝ) *
              ((z (0, i) - h θ (0, i)) * star (z (0, i) - h θ (0, i)) +
                (z (0, i) - h θ (0, i)) * (z (0, i) - h θ (0, i))).re := by
        intro z
        simp only [T_est, h, Complex.add_re, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero]
        ring
      simp_rw [hpt, integral_const_mul]
      change (1 / 2 : ℝ) * ∫ z, (Complex.reCLM
        ((z (0, i) - h θ (0, i)) * star (z (0, i) - h θ (0, i)) +
          (z (0, i) - h θ (0, i)) * (z (0, i) - h θ (0, i)))) ∂P = 1 / 2
      rw [hre]
      norm_num
    have hsq_mem : MemLp (fun z : Fin 1 × Fin 2 → ℂ ↦ T_est z i - θ i) 2 P :=
      (hT_lp i θ).sub (memLp_const (θ i))
    have hsq_int : Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦ (T_est z i - θ i) ^ 2) P :=
      (hsq_mem.integrable_mul hsq_mem).congr (Filter.Eventually.of_forall fun z ↦ by simp [sq])
    have hlin_int : Integrable (fun z : Fin 1 × Fin 2 → ℂ ↦ 2 * θ i * T_est z i - θ i ^ 2) P :=
      (((hT_lp i θ).integrable one_le_two).const_mul (2 * θ i)).sub (integrable_const _)
    have h_eq : ∀ z : Fin 1 × Fin 2 → ℂ,
        T_est z i ^ 2 = (T_est z i - θ i) ^ 2 + (2 * θ i * T_est z i - θ i ^ 2) := fun z ↦ by ring
    simp_rw [h_eq]
    rw [MeasureTheory.integral_add hsq_int hlin_int, hre_centered,
      MeasureTheory.integral_sub (((hT_lp i θ).integrable one_le_two).const_mul _)
        (integrable_const _),
      integral_const_mul, hunb_all θ i, MeasureTheory.integral_const, smul_eq_mul,
      show P.real Set.univ = 1 by simp [Measure.real, measure_univ], one_mul]
    ring
  have hh_line : ∀ v c : Fin 2 → ℝ, HasDerivAt (fun s : ℝ ↦ h (c + s • v)) (Dh v) 0 := by
    intro v c
    have haff : (fun s : ℝ ↦ h (c + s • v)) = fun s : ℝ ↦ Dh c + s • Dh v := by
      ext s p
      simp [hfun_eq, map_add, map_smul]
    rw [haff]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Dh v)).const_add (Dh c)
  refine ⟨h, Dh, T_est, hh, hJ, hFIM, ?_, ?_⟩
  · refine cramerRaoBoundHolds_gaussianFIM_of_unbiased (σ := 1) one_pos hh hFIM hT_meas
      (fun i ↦ Filter.Eventually.of_forall fun θ ↦ hT_lp i θ)
      (fun i j ↦ ?_)
      (Filter.Eventually.of_forall fun θ i ↦ hunb_all θ i)
    simp_rw [hsq_eval]
    fun_prop
  · intro i j
    refine neg_integral_hessian_log_properComplexGaussianPDFReal_eq_gaussianFIM i j
      (Filter.Eventually.of_forall fun t ↦ by
        refine (hh_line (Pi.single i 1) (t • Pi.single j 1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [zero_add, add_comm])
      (hh_line (Pi.single j 1) 0)
      (hasDerivAt_const 0 (Dh (Pi.single i 1))) one_pos
      (fun i t u ↦ Dh (Pi.single i 1) (t, u))
      (fun t u ↦ rfl) (fun t u ↦ rfl)

end ComplexGaussianBridge

/-- $4 \times 4$ block-matrix assembly of the $8 \times 8$ FIM
$\mathbf{J}_{\boldsymbol{\eta}}$ for $\boldsymbol{\eta} = [\mathbf{p}_U, \mathbf{\Phi}_B,
\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T \in \mathbb{R}^{(3 \oplus 3) \oplus (1 \oplus 1)}$. -/
@[expose] def fimBlock8x8
    (Jpp JpΦ : Matrix (Fin 3) (Fin 3) ℝ) (JpR JpI : Matrix (Fin 3) (Fin 1) ℝ)
    (JΦΦ : Matrix (Fin 3) (Fin 3) ℝ) (JΦR JΦI : Matrix (Fin 3) (Fin 1) ℝ)
    (JRR JRI JII : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 3 ⊕ Fin 3) ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks Jpp JpΦ JpΦᵀ JΦΦ)
    (Matrix.fromBlocks JpR JpI JΦR JΦI)
    (Matrix.fromBlocks JpRᵀ JΦRᵀ JpIᵀ JΦIᵀ)
    (Matrix.fromBlocks JRR JRI JRIᵀ JII)

/-- Definitional expansion of `fimBlock8x8`. -/
theorem fimBlock8x8_def
    (Jpp JpΦ : Matrix (Fin 3) (Fin 3) ℝ) (JpR JpI : Matrix (Fin 3) (Fin 1) ℝ)
    (JΦΦ : Matrix (Fin 3) (Fin 3) ℝ) (JΦR JΦI : Matrix (Fin 3) (Fin 1) ℝ)
    (JRR JRI JII : Matrix (Fin 1) (Fin 1) ℝ) :
    fimBlock8x8 Jpp JpΦ JpR JpI JΦΦ JΦR JΦI JRR JRI JII =
      Matrix.fromBlocks
        (Matrix.fromBlocks Jpp JpΦ JpΦᵀ JΦΦ)
        (Matrix.fromBlocks JpR JpI JΦR JΦI)
        (Matrix.fromBlocks JpRᵀ JΦRᵀ JpIᵀ JΦIᵀ)
        (Matrix.fromBlocks JRR JRI JRIᵀ JII) := rfl

/-- When $\frac{\partial \boldsymbol{\mu}_t}{\partial \beta_{\mathrm{I}}} = j
\frac{\partial \boldsymbol{\mu}_t}{\partial \beta_{\mathrm{R}}}$, the complex path-gain
diagonal entries of the FIM are equal ($J_{\beta_{\mathrm{R}}, \beta_{\mathrm{R}}} =
J_{\beta_{\mathrm{I}}, \beta_{\mathrm{I}}}$) and their cross-information vanishes
($J_{\beta_{\mathrm{R}}, \beta_{\mathrm{I}}} = 0$). -/
theorem gaussianFIM_complexGain_orth {T NU : ℕ} (σSq : ℝ)
    (dμR dμI : Fin T → Fin NU → ℂ)
    (hI : ∀ t u, dμI t u = Complex.I * dμR t u) :
    let J := gaussianFIM σSq (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    J 0 0 = J 1 1 ∧ J 0 1 = 0 ∧ J 1 0 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [hI t u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    have hzero : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμR t u) * dμI t u) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hI t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzero, mul_zero]
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    have hzero : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμI t u) * dμR t u) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hI t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzero, mul_zero]

end Papers.arxiv_2307_00078
