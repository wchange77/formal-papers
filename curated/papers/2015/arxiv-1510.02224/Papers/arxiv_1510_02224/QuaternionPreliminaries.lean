module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kit Ian Kou, Yong-Hui Xia, "Linear
   Quaternion Differential Equations: Basic Theory and Fundamental Results", arXiv:1510.02224,
   https://arxiv.org/abs/1510.02224. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quaternion Algebra, Calculus, Norms, and Existence-Uniqueness for Linear QDEs

This module develops, under standard Lean axioms, the algebraic, analytic, and differential
foundations for linear quaternion differential equations (QDEs) over the real Hamilton quaternion
division algebra `ℍ[ℝ]` (`Quaternion ℝ`).

## Main declarations

- `quatI`, `quatJ`, `quatK`, `quat_eq_re_add_im`, `im_eq_imI_add_imJ_add_imK`,
  `quatI_mul_quatJ_mul_quatK`, `quatInner`, `quatInner_eq_inner`, `norm_eq_sqrt_quatInner_self`,
  `norm_eq_sqrt_sum_sq`, `norm_sq_eq_normSq`, `star_eq_re_sub_im`, `star_mul_quat`,
  `inv_eq_star_div_norm_sq`, `norm_add_le_quat`, `norm_mul_eq_quat`, `norm_mul_le_quat`,
  `re_mul_star_comm`: standard Hamilton basis `i, j, k`, multiplication table, inner product,
  Euclidean modulus, conjugation, inversion, and real-part symmetry on `ℍ[ℝ]`.
- `hasDerivWithinAt_quat_iff_components`, `hasDerivAt_quat_iff_components`,
  `hasDerivAt_quat_decomp`, `hasDerivWithinAt_quatVec_iff`, `hasDerivAt_quatVec_iff`,
  `hasDerivWithinAt_quatVec_fin_two_iff`, `hasDerivAt_quatVec_fin_two_iff`,
  `hasDerivWithinAt_quatMatrix_iff`, `hasDerivAt_quatMatrix_iff`: componentwise and entrywise
  differentiation characterizations for quaternion-valued functions, vector curves, and matrix
  curves.
- `intervalIntegrable_quat_iff_components`, `intervalIntegral_quat_decomp`,
  `quatMatrixIntervalIntegral`, `hasDerivAt_quatMatrixIntervalIntegral`,
  `hasDerivWithinAt_quatMatrixIntervalIntegral`: componentwise Bochner interval integration on
  `ℍ[ℝ]` and entrywise matrix interval integration with fundamental theorem of calculus rules.
- `quatVecNorm1`, `quatMatNorm1`, `quatMatNorm1_mul_le`, `quatVecNorm1_mulVec_le`,
  `quatMatNorm1_add_le`, `quatVecNorm1_add_le`, `quatMatNorm1_pow_le`,
  `quatMatNorm1_mul_le_fin_two`, `quatVecNorm1_mulVec_le_fin_two`: entrywise `ℓ¹` vector and
  matrix norms over `ℍ[ℝ]` and their submultiplicativity, triangle, and power inequalities.
- `tendsto_quatVec_iff_components`, `lim_quatVec_eq_components`,
  `tendsto_quatVecFun_pointwise_iff_components`, `tendstoUniformlyOn_quatVecFun_iff_components`,
  `summable_quatVecNorm1_of_le_icc`, `summable_quatVecFun_of_le_icc`,
  `tendstoUniformlyOn_tsum_quatVecFun_icc`, `tendsto_intervalIntegral_quatVecFun_of_uniform_icc`,
  `tendsto_intervalIntegral_quatVec_of_uniform_icc`: componentwise limits, uniform convergence,
  Weierstrass M-test, and uniform-limit interval integral interchange for quaternion vector
  sequences and series.
- `extendOn`, `IsLinearQDESolOn`, `IsLinearQDESol`, `IsIntervalLinearQDESol`,
  `existsUnique_intervalLinearQDESol_icc`, `existsUnique_intervalLinearQDESol_fin_two`,
  `exists_linearQDESolOn_icc`, `eqOn_of_isLinearQDESolOn_icc`, `existsUnique_linearQDESol`:
  interval and ambient solution predicates for homogeneous linear QDE systems `Ψ'(t) = A(t) Ψ(t)`,
  right `ℍ[ℝ]`-linear closure laws, and Picard-Bielecki existence and uniqueness on compact
  intervals `[a, b]` and globally on `ℝ`.

## Source correspondence

- `QDE1-2017-9-1-PRE.tex`, Section 2 (lines 542-635): quaternion
  basis `i, j, k`, inner product, modulus, conjugate, inverse, componentwise derivative and
  integral, and entrywise `ℓ¹` vector and matrix norms.
- `QDE1-2017-9-1-PRE.tex`, Section 3 (lines 637-702): convergence
  and uniform convergence of quaternion vector sequences and series, Weierstrass M-test, integral
  interchange, and Theorem 3.1 (existence and uniqueness for the linear QDE initial value problem).

## Formalization notes

- Minor typographical slips in Section 2 of the preprint (`<q, h>` in place of `<q, q>` in
  `|q| = \sqrt{<q, q>}` at line 558, and `dψ_{i2}/dt k` in place of `dψ_{i3}/dt k` at line 602)
  are formalized with the mathematically intended components; see `README.md` (`## Formalization
  Notes`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Quaternion Matrix Matrix.Norms.Operator Topology RealInnerProductSpace

namespace Papers.arxiv_1510_02224

/-! ### 1. Hamilton Quaternions and Section 2 Identities -/

/-- The first imaginary quaternion unit `i = (0, 1, 0, 0)` in `ℍ[ℝ]`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- Defining equality for `quatI`. -/
theorem quatI_def : quatI = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := rfl

/-- The second imaginary quaternion unit `j = (0, 0, 1, 0)` in `ℍ[ℝ]`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Defining equality for `quatJ`. -/
theorem quatJ_def : quatJ = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := rfl

/-- The third imaginary quaternion unit `k = (0, 0, 0, 1)` in `ℍ[ℝ]`. -/
def quatK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Defining equality for `quatK`. -/
theorem quatK_def : quatK = (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := rfl

@[simp, grind =] theorem quatI_re : quatI.re = 0 := rfl
@[simp, grind =] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp, grind =] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp, grind =] theorem quatI_imK : quatI.imK = 0 := rfl

@[simp, grind =] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp, grind =] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp, grind =] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp, grind =] theorem quatJ_imK : quatJ.imK = 0 := rfl

@[simp, grind =] theorem quatK_re : quatK.re = 0 := rfl
@[simp, grind =] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp, grind =] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp, grind =] theorem quatK_imK : quatK.imK = 1 := rfl

@[simp, grind =] theorem star_quatI : star quatI = -quatI := by ext <;> simp
@[simp, grind =] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp
@[simp, grind =] theorem star_quatK : star quatK = -quatK := by ext <;> simp

@[simp, grind =] theorem normSq_quatI : Quaternion.normSq quatI = 1 := by
  simp [Quaternion.normSq_def']

@[simp, grind =] theorem normSq_quatJ : Quaternion.normSq quatJ = 1 := by
  simp [Quaternion.normSq_def']

@[simp, grind =] theorem normSq_quatK : Quaternion.normSq quatK = 1 := by
  simp [Quaternion.normSq_def']

@[simp, grind =] theorem norm_quatI : ‖quatI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_quatI, Real.sqrt_one]

@[simp, grind =] theorem norm_quatJ : ‖quatJ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_quatJ, Real.sqrt_one]

@[simp, grind =] theorem norm_quatK : ‖quatK‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_quatK, Real.sqrt_one]

@[simp] theorem quatI_ne_zero : quatI ≠ 0 := by
  intro h; have h1 := congrArg QuaternionAlgebra.imI h; norm_num at h1

@[simp] theorem quatJ_ne_zero : quatJ ≠ 0 := by
  intro h; have h1 := congrArg QuaternionAlgebra.imJ h; norm_num at h1

@[simp] theorem quatK_ne_zero : quatK ≠ 0 := by
  intro h; have h1 := congrArg QuaternionAlgebra.imK h; norm_num at h1

/-- Standard basis decomposition `q = q₀ + q₁ i + q₂ j + q₃ k` in `ℍ[ℝ]`. -/
theorem quat_eq_re_add_im (q : ℍ[ℝ]) :
    q = (q.re : ℍ[ℝ]) + q.imI • quatI + q.imJ • quatJ + q.imK • quatK := by ext <;> simp

/-- Basis expansion of the pure imaginary part `Im q = q₁ i + q₂ j + q₃ k`. -/
theorem im_eq_imI_add_imJ_add_imK (q : ℍ[ℝ]) :
    q.im = q.imI • quatI + q.imJ • quatJ + q.imK • quatK := by ext <;> simp

@[simp, grind =] theorem quatI_sq : quatI ^ 2 = -1 := by ext <;> simp [sq]
@[simp, grind =] theorem quatJ_sq : quatJ ^ 2 = -1 := by ext <;> simp [sq]
@[simp, grind =] theorem quatK_sq : quatK ^ 2 = -1 := by ext <;> simp [sq]
@[simp, grind =] theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp
@[simp, grind =] theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp
@[simp, grind =] theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp
@[simp, grind =] theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp
@[simp, grind =] theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp
@[simp, grind =] theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp

/-- Hamilton triple product identity `i * j * k = -1`. -/
@[grind =]
theorem quatI_mul_quatJ_mul_quatK : quatI * quatJ * quatK = -1 := by
  rw [quatI_mul_quatJ, ← sq, quatK_sq]

/-- Coordinate inner product `<q, h> = q₀ h₀ + q₁ h₁ + q₂ h₂ + q₃ h₃` on `ℍ[ℝ]`. -/
def quatInner (q h : ℍ[ℝ]) : ℝ :=
  q.re * h.re + q.imI * h.imI + q.imJ * h.imJ + q.imK * h.imK

/-- Defining equality for `quatInner`. -/
theorem quatInner_def (q h : ℍ[ℝ]) :
    quatInner q h = q.re * h.re + q.imI * h.imI + q.imJ * h.imJ + q.imK * h.imK := rfl

/-- Coordinate evaluation of `quatInner`. -/
@[simp, grind =]
theorem quatInner_apply (q h : ℍ[ℝ]) :
    quatInner q h = q.re * h.re + q.imI * h.imI + q.imJ * h.imJ + q.imK * h.imK := rfl

/-- Agreement of `quatInner` with the canonical real inner product on `ℍ[ℝ]`. -/
theorem quatInner_eq_inner (q h : ℍ[ℝ]) : quatInner q h = inner ℝ q h := by
  rw [Quaternion.inner_def, quatInner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- Self inner product as the sum of squared real components. -/
theorem quatInner_self_eq_sum_sq (q : ℍ[ℝ]) :
    quatInner q q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [quatInner_def]; ring

/-- Quaternion modulus expressed via `quatInner q q`. -/
theorem norm_eq_sqrt_quatInner_self (q : ℍ[ℝ]) :
    ‖q‖ = Real.sqrt (quatInner q q) := by
  rw [quatInner_eq_inner, norm_eq_sqrt_real_inner]

/-- Quaternion modulus expressed as `√(q₀² + q₁² + q₂² + q₃²)`. -/
theorem norm_eq_sqrt_sum_sq (q : ℍ[ℝ]) :
    ‖q‖ = Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [norm_eq_sqrt_quatInner_self, quatInner_self_eq_sum_sq]

/-- Squared quaternion modulus equals `Quaternion.normSq q`. -/
theorem norm_sq_eq_normSq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]

/-- Conjugate decomposition `star q = q₀ - q₁ i - q₂ j - q₃ k`. -/
theorem star_eq_re_sub_im (q : ℍ[ℝ]) :
    star q = (q.re : ℍ[ℝ]) - q.imI • quatI - q.imJ • quatJ - q.imK • quatK := by
  ext <;> simp

/-- Anti-multiplicativity of quaternion conjugation: `star (q * h) = star h * star q`. -/
theorem star_mul_quat (q h : ℍ[ℝ]) : star (q * h) = star h * star q := star_mul q h

/-- Quaternion inverse formula `q⁻¹ = |q|⁻² • star q` for `q ≠ 0`. -/
theorem inv_eq_star_div_norm_sq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  have hnorm : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  refine mul_left_cancel₀ hq ?_
  rw [mul_inv_cancel₀ hq, Algebra.mul_smul_comm, Quaternion.self_mul_star,
    ← norm_sq_eq_normSq, Quaternion.smul_coe, inv_mul_cancel₀ hnorm, Quaternion.coe_one]

/-- Triangle inequality on `ℍ[ℝ]`. -/
theorem norm_add_le_quat (q p : ℍ[ℝ]) : ‖q + p‖ ≤ ‖q‖ + ‖p‖ := norm_add_le q p

/-- Multiplicativity of the Euclidean modulus on `ℍ[ℝ]`. -/
theorem norm_mul_eq_quat (q p : ℍ[ℝ]) : ‖q * p‖ = ‖q‖ * ‖p‖ := norm_mul q p

/-- Submultiplicativity of the Euclidean modulus on `ℍ[ℝ]`. -/
theorem norm_mul_le_quat (q p : ℍ[ℝ]) : ‖q * p‖ ≤ ‖q‖ * ‖p‖ := (norm_mul q p).le

/-- Symmetry of the real part `(a * star b).re = (star a * b).re` on `ℍ[ℝ]`. -/
theorem re_mul_star_comm (a b : ℍ[ℝ]) : (a * star b).re = (star a * b).re := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-! ### 2. Quaternion Function, Vector, and Matrix Calculus -/

private noncomputable def reCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  { QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ) with cont := Quaternion.continuous_re }
private noncomputable def imICLM : ℍ[ℝ] →L[ℝ] ℝ :=
  { QuaternionAlgebra.imIₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ) with cont := Quaternion.continuous_imI }
private noncomputable def imJCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  { QuaternionAlgebra.imJₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ) with cont := Quaternion.continuous_imJ }
private noncomputable def imKCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  { QuaternionAlgebra.imKₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ) with cont := Quaternion.continuous_imK }
private noncomputable def coeCLM : ℝ →L[ℝ] ℍ[ℝ] :=
  { (Algebra.linearMap ℝ ℍ[ℝ]) with cont := Quaternion.continuous_coe }

@[simp] private lemma reCLM_apply (q : ℍ[ℝ]) : reCLM q = q.re := rfl
@[simp] private lemma imICLM_apply (q : ℍ[ℝ]) : imICLM q = q.imI := rfl
@[simp] private lemma imJCLM_apply (q : ℍ[ℝ]) : imJCLM q = q.imJ := rfl
@[simp] private lemma imKCLM_apply (q : ℍ[ℝ]) : imKCLM q = q.imK := rfl
@[simp] private lemma coeCLM_apply (r : ℝ) : coeCLM r = (r : ℍ[ℝ]) := rfl

private lemma intervalIntegrable_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- Componentwise characterization of `HasDerivWithinAt` for a quaternion curve `ψ : ℝ → ℍ[ℝ]`. -/
theorem hasDerivWithinAt_quat_iff_components (ψ : ℝ → ℍ[ℝ]) (ψ' : ℍ[ℝ]) (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt ψ ψ' I t ↔
      HasDerivWithinAt (fun s ↦ (ψ s).re) ψ'.re I t ∧
      HasDerivWithinAt (fun s ↦ (ψ s).imI) ψ'.imI I t ∧
      HasDerivWithinAt (fun s ↦ (ψ s).imJ) ψ'.imJ I t ∧
      HasDerivWithinAt (fun s ↦ (ψ s).imK) ψ'.imK I t := by
  refine ⟨fun h ↦ ⟨reCLM.hasFDerivAt.comp_hasDerivWithinAt t h,
      imICLM.hasFDerivAt.comp_hasDerivWithinAt t h,
      imJCLM.hasFDerivAt.comp_hasDerivWithinAt t h,
      imKCLM.hasFDerivAt.comp_hasDerivWithinAt t h⟩, ?_⟩
  rintro ⟨hre, himI, himJ, himK⟩
  have hsum : HasDerivWithinAt
      (fun s ↦ ((ψ s).re : ℍ[ℝ]) + (ψ s).imI • quatI + (ψ s).imJ • quatJ + (ψ s).imK • quatK)
      ((ψ'.re : ℍ[ℝ]) + ψ'.imI • quatI + ψ'.imJ • quatJ + ψ'.imK • quatK) I t :=
    ((((coeCLM.hasFDerivAt.comp_hasDerivWithinAt t hre).add (himI.smul_const quatI)).add
      (himJ.smul_const quatJ)).add (himK.smul_const quatK))
  rw [← quat_eq_re_add_im ψ'] at hsum
  exact hsum.congr (fun s _ ↦ quat_eq_re_add_im (ψ s)) (quat_eq_re_add_im (ψ t))

/-- Componentwise characterization of `HasDerivAt` for a quaternion curve `ψ : ℝ → ℍ[ℝ]`. -/
theorem hasDerivAt_quat_iff_components (ψ : ℝ → ℍ[ℝ]) (ψ' : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt ψ ψ' t ↔
      HasDerivAt (fun s ↦ (ψ s).re) ψ'.re t ∧
      HasDerivAt (fun s ↦ (ψ s).imI) ψ'.imI t ∧
      HasDerivAt (fun s ↦ (ψ s).imJ) ψ'.imJ t ∧
      HasDerivAt (fun s ↦ (ψ s).imK) ψ'.imK t := by
  simp only [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_quat_iff_components ψ ψ' univ t

/-- Basis expansion of the derivative of a differentiable quaternion curve `ψ : ℝ → ℍ[ℝ]`. -/
theorem hasDerivAt_quat_decomp {ψ : ℝ → ℍ[ℝ]} {ψ' : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt ψ ψ' t) :
    ψ' = ((deriv (fun s ↦ (ψ s).re) t : ℝ) : ℍ[ℝ]) + deriv (fun s ↦ (ψ s).imI) t • quatI +
      deriv (fun s ↦ (ψ s).imJ) t • quatJ + deriv (fun s ↦ (ψ s).imK) t • quatK := by
  obtain ⟨h0, h1, h2, h3⟩ := (hasDerivAt_quat_iff_components ψ ψ' t).mp h
  rw [h0.deriv, h1.deriv, h2.deriv, h3.deriv, ← quat_eq_re_add_im ψ']

/-- Coordinatewise characterization of `HasDerivWithinAt` for a quaternion vector curve
`Ψ : ℝ → (n → ℍ[ℝ])`. -/
theorem hasDerivWithinAt_quatVec_iff {n : Type*} (Ψ : ℝ → (n → ℍ[ℝ]))
    (Ψ' : n → ℍ[ℝ]) (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt Ψ Ψ' I t ↔ ∀ i, HasDerivWithinAt (fun s ↦ Ψ s i) (Ψ' i) I t :=
  hasDerivWithinAt_pi

/-- Coordinatewise characterization of `HasDerivAt` for a quaternion vector curve
`Ψ : ℝ → (n → ℍ[ℝ])`. -/
theorem hasDerivAt_quatVec_iff {n : Type*} (Ψ : ℝ → (n → ℍ[ℝ]))
    (Ψ' : n → ℍ[ℝ]) (t : ℝ) :
    HasDerivAt Ψ Ψ' t ↔ ∀ i, HasDerivAt (fun s ↦ Ψ s i) (Ψ' i) t :=
  hasDerivAt_pi

/-- Specialization of `hasDerivWithinAt_quatVec_iff` to two-dimensional quaternion vector curves
`Ψ : ℝ → (Fin 2 → ℍ[ℝ])`. -/
theorem hasDerivWithinAt_quatVec_fin_two_iff (Ψ : ℝ → (Fin 2 → ℍ[ℝ])) (Ψ' : Fin 2 → ℍ[ℝ])
    (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt Ψ Ψ' I t ↔
      HasDerivWithinAt (fun s ↦ Ψ s 0) (Ψ' 0) I t ∧
      HasDerivWithinAt (fun s ↦ Ψ s 1) (Ψ' 1) I t := by
  rw [hasDerivWithinAt_quatVec_iff, Fin.forall_fin_two]

/-- Specialization of `hasDerivAt_quatVec_iff` to two-dimensional quaternion vector curves
`Ψ : ℝ → (Fin 2 → ℍ[ℝ])`. -/
theorem hasDerivAt_quatVec_fin_two_iff (Ψ : ℝ → (Fin 2 → ℍ[ℝ])) (Ψ' : Fin 2 → ℍ[ℝ]) (t : ℝ) :
    HasDerivAt Ψ Ψ' t ↔
      HasDerivAt (fun s ↦ Ψ s 0) (Ψ' 0) t ∧ HasDerivAt (fun s ↦ Ψ s 1) (Ψ' 1) t := by
  rw [hasDerivAt_quatVec_iff, Fin.forall_fin_two]

private noncomputable def evalQuatMatrixCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm A i j)

private noncomputable def singleQuatMatrixCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) : ℍ[ℝ] →L[ℝ] Matrix m n ℍ[ℝ] :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ Matrix.single i j q
      map_add' := fun p q ↦ Matrix.single_add i j p q
      map_smul' := fun r q ↦ (Matrix.smul_single r i j q).symm }
    1 (fun q ↦ by
      change ‖Matrix.single i j q‖ ≤ 1 * ‖q‖
      rw [one_mul, Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset m).sup fun a : m ↦ ∑ b : n, ‖Matrix.single i j q a b‖₊) ≤
          ‖q‖₊ := Finset.sup_le fun a _ ↦ by
        by_cases ha : a = i
        · subst ha
          rw [Finset.sum_eq_single j (fun b _ hbj ↦ by
              rw [Matrix.single_apply_of_col_ne a a (Ne.symm hbj) q, nnNorm_zero])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
          simp
        · rw [Finset.sum_eq_zero fun b _ ↦ by
            rw [Matrix.single_apply_of_row_ne (Ne.symm ha) j b q, nnNorm_zero]]
          exact zero_le
      exact_mod_cast hsup)

/-- Entrywise characterization of `HasDerivWithinAt` for a quaternion matrix curve
`A : ℝ → Matrix m n ℍ[ℝ]`. -/
theorem hasDerivWithinAt_quatMatrix_iff {m n : Type*} [Finite m] [Finite n]
    (A : ℝ → Matrix m n ℍ[ℝ]) (A' : Matrix m n ℍ[ℝ]) (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt A A' I t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ A s i j) (A' i j) I t := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  refine ⟨fun h i j ↦ (evalQuatMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, Matrix.single i j (A s i j))
      (∑ i, ∑ j, Matrix.single i j (A' i j)) I t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (singleQuatMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t (h i j)
  have heq : ∀ M : Matrix m n ℍ[ℝ], (∑ i, ∑ j, Matrix.single i j (M i j)) = M :=
    fun M ↦ (Matrix.matrix_eq_sum_single M).symm
  rw [heq A'] at hd
  exact hd.congr (fun s _ ↦ (heq (A s)).symm) (heq (A t)).symm

/-- Entrywise characterization of `HasDerivAt` for a quaternion matrix curve
`A : ℝ → Matrix m n ℍ[ℝ]`. -/
theorem hasDerivAt_quatMatrix_iff {m n : Type*} [Finite m] [Finite n]
    (A : ℝ → Matrix m n ℍ[ℝ]) (A' : Matrix m n ℍ[ℝ]) (t : ℝ) :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  have huniv : HasDerivWithinAt A A' univ t ↔ HasDerivAt A A' t := hasFDerivWithinAt_univ
  rw [← huniv, hasDerivWithinAt_quatMatrix_iff]
  simp_rw [hasDerivWithinAt_univ]

/-- Componentwise characterization of `IntervalIntegrable` for `f : ℝ → ℍ[ℝ]`. -/
theorem intervalIntegrable_quat_iff_components (f : ℝ → ℍ[ℝ]) (a b : ℝ) :
    IntervalIntegrable f volume a b ↔
      IntervalIntegrable (fun t ↦ (f t).re) volume a b ∧
      IntervalIntegrable (fun t ↦ (f t).imI) volume a b ∧
      IntervalIntegrable (fun t ↦ (f t).imJ) volume a b ∧
      IntervalIntegrable (fun t ↦ (f t).imK) volume a b := by
  refine ⟨fun hf ↦ ⟨intervalIntegrable_comp_clm reCLM hf, intervalIntegrable_comp_clm imICLM hf,
    intervalIntegrable_comp_clm imJCLM hf, intervalIntegrable_comp_clm imKCLM hf⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  have hc0 : IntervalIntegrable (fun t ↦ ((f t).re : ℍ[ℝ])) volume a b :=
    intervalIntegrable_comp_clm coeCLM h0
  have hc1 : IntervalIntegrable (fun t ↦ (f t).imI • quatI) volume a b :=
    h1.smul_continuousOn continuousOn_const
  have hc2 : IntervalIntegrable (fun t ↦ (f t).imJ • quatJ) volume a b :=
    h2.smul_continuousOn continuousOn_const
  have hc3 : IntervalIntegrable (fun t ↦ (f t).imK • quatK) volume a b :=
    h3.smul_continuousOn continuousOn_const
  exact (((hc0.add hc1).add hc2).add hc3).congr (fun t _ ↦ (quat_eq_re_add_im (f t)).symm)

/-- Componentwise Bochner interval integral formula on `ℍ[ℝ]`. -/
theorem intervalIntegral_quat_decomp {f : ℝ → ℍ[ℝ]} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, f t =
      (((∫ t in a..b, (f t).re) : ℝ) : ℍ[ℝ]) + (∫ t in a..b, (f t).imI) • quatI +
        (∫ t in a..b, (f t).imJ) • quatJ + (∫ t in a..b, (f t).imK) • quatK := by
  have hre : (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
    (reCLM.intervalIntegral_comp_comm hf).symm
  have himI : (∫ t in a..b, f t).imI = ∫ t in a..b, (f t).imI :=
    (imICLM.intervalIntegral_comp_comm hf).symm
  have himJ : (∫ t in a..b, f t).imJ = ∫ t in a..b, (f t).imJ :=
    (imJCLM.intervalIntegral_comp_comm hf).symm
  have himK : (∫ t in a..b, f t).imK = ∫ t in a..b, (f t).imK :=
    (imKCLM.intervalIntegral_comp_comm hf).symm
  rw [← hre, ← himI, ← himJ, ← himK, ← quat_eq_re_add_im]

/-- Entrywise interval integral `∫ t in a..b, A(t) dt = (∫ t in a..b, a_{ij}(t) dt)` of a
quaternion matrix curve. -/
noncomputable def quatMatrixIntervalIntegral {m n : Type*} (A : ℝ → Matrix m n ℍ[ℝ])
    (a b : ℝ) : Matrix m n ℍ[ℝ] :=
  Matrix.of fun i j ↦ ∫ t in a..b, A t i j

/-- Defining equality for `quatMatrixIntervalIntegral`. -/
theorem quatMatrixIntervalIntegral_def {m n : Type*} (A : ℝ → Matrix m n ℍ[ℝ]) (a b : ℝ) :
    quatMatrixIntervalIntegral A a b = Matrix.of fun i j ↦ ∫ t in a..b, A t i j := rfl

/-- Entry evaluation of `quatMatrixIntervalIntegral`. -/
@[simp, grind =]
theorem quatMatrixIntervalIntegral_apply {m n : Type*} (A : ℝ → Matrix m n ℍ[ℝ])
    (a b : ℝ) (i : m) (j : n) :
    quatMatrixIntervalIntegral A a b i j = ∫ t in a..b, A t i j := rfl

/-- Vanishing of `quatMatrixIntervalIntegral` on a degenerate interval `[a, a]`. -/
@[simp]
theorem quatMatrixIntervalIntegral_same {m n : Type*} (A : ℝ → Matrix m n ℍ[ℝ]) (a : ℝ) :
    quatMatrixIntervalIntegral A a a = 0 := Matrix.ext fun _ _ ↦ by simp

/-- Derivative of `t ↦ quatMatrixIntervalIntegral A t₀ t` for a globally continuous matrix curve
`A`. -/
theorem hasDerivAt_quatMatrixIntervalIntegral {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℍ[ℝ]} (hA : Continuous A) (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ quatMatrixIntervalIntegral A t₀ s) (A t) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [hasDerivAt_quatMatrix_iff]
  exact fun i j ↦ (((evalQuatMatrixCLM i j).continuous.comp hA).integral_hasStrictDerivAt t₀
    t).hasDerivAt

/-- Within-interval derivative of `t ↦ quatMatrixIntervalIntegral A t₀ t` for a matrix curve `A`
continuous on `[a, b]`. -/
theorem hasDerivWithinAt_quatMatrixIntervalIntegral {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℍ[ℝ]} {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) :
    HasDerivWithinAt (fun s ↦ quatMatrixIntervalIntegral A t₀ s) (A t) (Icc a b) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  rw [hasDerivWithinAt_quatMatrix_iff]
  intro i j
  let g : ℝ → ℍ[ℝ] := fun s ↦ A (projIcc a b hab s) i j
  have hg : Continuous g := (evalQuatMatrixCLM i j).continuous.comp <|
    hA.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hprim : HasDerivAt (fun r ↦ ∫ s in t₀..r, g s) (A t i j) t := by
    simpa only [g, projIcc_of_mem hab ht] using (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hEq : ∀ r ∈ Icc a b, quatMatrixIntervalIntegral A t₀ r i j = ∫ s in t₀..r, g s :=
    fun r hr ↦ intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc ht₀ hr hs)]
  exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)

/-! ### 3. Entrywise `ℓ¹` Vector and Matrix Norms -/

/-- Entrywise `ℓ¹` norm `‖x‖ = ∑ i, |x_i|` on a quaternion vector `x : n → ℍ[ℝ]`. -/
noncomputable def quatVecNorm1 {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) : ℝ := ∑ i, ‖x i‖

/-- Defining equality for `quatVecNorm1`. -/
theorem quatVecNorm1_def {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) : quatVecNorm1 x = ∑ i, ‖x i‖ := rfl

/-- Entrywise `ℓ¹` norm `‖A‖ = ∑ i, ∑ j, |A_{ij}|` on a quaternion matrix `A : Matrix m n ℍ[ℝ]`. -/
noncomputable def quatMatNorm1 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : ℝ := ∑ i, ∑ j, ‖A i j‖

/-- Defining equality for `quatMatNorm1`. -/
theorem quatMatNorm1_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    quatMatNorm1 A = ∑ i, ∑ j, ‖A i j‖ := rfl

@[simp, grind =] theorem quatVecNorm1_zero {n : Type*} [Fintype n] :
    quatVecNorm1 (0 : n → ℍ[ℝ]) = 0 := by simp [quatVecNorm1_def]

@[simp, grind =] theorem quatMatNorm1_zero {m n : Type*} [Fintype m] [Fintype n] :
    quatMatNorm1 (0 : Matrix m n ℍ[ℝ]) = 0 := by simp [quatMatNorm1_def]

@[simp, grind =] theorem quatVecNorm1_neg {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    quatVecNorm1 (-x) = quatVecNorm1 x := by simp [quatVecNorm1_def]

@[simp, grind =] theorem quatMatNorm1_neg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : quatMatNorm1 (-A) = quatMatNorm1 A := by simp [quatMatNorm1_def]

@[simp, grind =] theorem quatVecNorm1_smul_real {n : Type*} [Fintype n] (r : ℝ) (x : n → ℍ[ℝ]) :
    quatVecNorm1 (r • x) = |r| * quatVecNorm1 x := by
  simp [quatVecNorm1_def, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

@[simp, grind =] theorem quatMatNorm1_smul_real {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℍ[ℝ]) : quatMatNorm1 (r • A) = |r| * quatMatNorm1 A := by
  simp [quatMatNorm1_def, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

@[simp] theorem quatVecNorm1_nonneg {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    0 ≤ quatVecNorm1 x := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp] theorem quatMatNorm1_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    0 ≤ quatMatNorm1 A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem quatVecNorm1_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    quatVecNorm1 x = 0 ↔ x = 0 := by
  rw [quatVecNorm1_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp [funext_iff]

@[simp, grind =] theorem quatMatNorm1_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : quatMatNorm1 A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ norm_eq_zero.mp ?_, ?_⟩
  · rw [quatMatNorm1_def] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ norm_nonneg (A r c))).mp h i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ norm_nonneg (A i c))).mp hi j
      (Finset.mem_univ j)
  · rintro rfl; exact quatMatNorm1_zero

@[simp, grind =] theorem quatMatNorm1_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : quatMatNorm1 Aᴴ = quatMatNorm1 A := by
  rw [quatMatNorm1_def, quatMatNorm1_def, Finset.sum_comm]; simp [Matrix.conjTranspose_apply]

@[simp, grind =] theorem quatMatNorm1_one {n : Type*} [Fintype n] [DecidableEq n] :
    quatMatNorm1 (1 : Matrix n n ℍ[ℝ]) = Fintype.card n := by
  rw [quatMatNorm1_def]; simp [Matrix.one_apply, apply_ite]

/-- Each coordinate is bounded by `quatVecNorm1`. -/
theorem norm_apply_le_quatVecNorm1 {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) (i : n) :
    ‖x i‖ ≤ quatVecNorm1 x := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- Each matrix entry is bounded by `quatMatNorm1`. -/
theorem norm_apply_le_quatMatNorm1 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) : ‖A i j‖ ≤ quatMatNorm1 A :=
  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The `ℓ^∞` sup norm on `n → ℍ[ℝ]` is bounded by `quatVecNorm1`. -/
theorem norm_le_quatVecNorm1 {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) : ‖x‖ ≤ quatVecNorm1 x :=
  (pi_norm_le_iff_of_nonneg (quatVecNorm1_nonneg x)).mpr (norm_apply_le_quatVecNorm1 x)

/-- The `L₁-L∞` operator norm on `Matrix m n ℍ[ℝ]` is bounded by `quatMatNorm1`. -/
theorem linfty_opNorm_le_quatMatNorm1 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : ‖A‖ ≤ quatMatNorm1 A := by
  rw [Matrix.linfty_opNorm_def, quatMatNorm1_def]
  have hsup : ((Finset.univ : Finset m).sup fun i : m ↦ ∑ j : n, ‖A i j‖₊) ≤
      ∑ i : m, ∑ j : n, ‖A i j‖₊ :=
    Finset.sup_le fun i hi ↦
      Finset.single_le_sum (f := fun k : m ↦ ∑ j : n, ‖A k j‖₊) (fun _ _ ↦ zero_le) hi
  simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr hsup

/-- Triangle inequality for `quatVecNorm1`. -/
theorem quatVecNorm1_add_le {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    quatVecNorm1 (x + y) ≤ quatVecNorm1 x + quatVecNorm1 y := by
  rw [quatVecNorm1_def, quatVecNorm1_def, quatVecNorm1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (x i) (y i)

/-- Triangle inequality for `quatMatNorm1`. -/
theorem quatMatNorm1_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℍ[ℝ]) : quatMatNorm1 (A + B) ≤ quatMatNorm1 A + quatMatNorm1 B := by
  rw [quatMatNorm1_def, quatMatNorm1_def, quatMatNorm1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ norm_add_le (A i j) (B i j)

/-- Submultiplicativity `‖A B‖ ≤ ‖A‖ · ‖B‖` of `quatMatNorm1`. -/
theorem quatMatNorm1_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℍ[ℝ]) (B : Matrix m n ℍ[ℝ]) :
    quatMatNorm1 (A * B) ≤ quatMatNorm1 A * quatMatNorm1 B := by
  calc quatMatNorm1 (A * B)
      = ∑ i, ∑ k, ‖∑ j, A i j * B j k‖ := by simp_rw [quatMatNorm1_def, Matrix.mul_apply]
    _ ≤ ∑ i, ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    _ = ∑ i, ∑ j, ‖A i j‖ * (∑ k, ‖B j k‖) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * quatMatNorm1 B :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ j)) (norm_nonneg _)
    _ = quatMatNorm1 A * quatMatNorm1 B := by simp_rw [quatMatNorm1_def, Finset.sum_mul]

/-- Matrix-vector submultiplicativity `‖A *ᵥ x‖ ≤ ‖A‖ · ‖x‖` for `quatMatNorm1` and
`quatVecNorm1`. -/
theorem quatVecNorm1_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    quatVecNorm1 (A *ᵥ x) ≤ quatMatNorm1 A * quatVecNorm1 x := by
  calc quatVecNorm1 (A *ᵥ x)
      = ∑ i, ‖∑ j, A i j * x j‖ := by simp_rw [quatVecNorm1_def, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * quatVecNorm1 x := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_apply_le_quatVecNorm1 x j)
          (norm_nonneg _)
    _ = quatMatNorm1 A * quatVecNorm1 x := by simp_rw [quatMatNorm1_def, Finset.sum_mul]

/-- Specialization of `quatMatNorm1_mul_le` to `2 × 2` quaternion matrices. -/
theorem quatMatNorm1_mul_le_fin_two (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatMatNorm1 (A * B) ≤ quatMatNorm1 A * quatMatNorm1 B := quatMatNorm1_mul_le A B

/-- Specialization of `quatVecNorm1_mulVec_le` to `2 × 2` quaternion matrices and `Fin 2`
vectors. -/
theorem quatVecNorm1_mulVec_le_fin_two (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (x : Fin 2 → ℍ[ℝ]) :
    quatVecNorm1 (A *ᵥ x) ≤ quatMatNorm1 A * quatVecNorm1 x := quatVecNorm1_mulVec_le A x

/-- Power bound `‖A^k‖ ≤ ‖A‖^k` for `k ≥ 1` in the entrywise `ℓ¹` matrix norm. -/
theorem quatMatNorm1_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) : ∀ k : ℕ, 1 ≤ k → quatMatNorm1 (A ^ k) ≤ quatMatNorm1 A ^ k
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := quatMatNorm1_pow_le A (k + 1) (Nat.succ_pos k)
      calc quatMatNorm1 (A ^ (k + 2))
          = quatMatNorm1 (A ^ (k + 1) * A) := by rw [pow_succ]
        _ ≤ quatMatNorm1 (A ^ (k + 1)) * quatMatNorm1 A := quatMatNorm1_mul_le _ _
        _ ≤ quatMatNorm1 A ^ (k + 1) * quatMatNorm1 A :=
            mul_le_mul_of_nonneg_right ih (quatMatNorm1_nonneg A)
        _ = quatMatNorm1 A ^ (k + 2) := (pow_succ (quatMatNorm1 A) (k + 1)).symm

/-! ### 4. Sequence and Series Convergence, Weierstrass M-Test, and Integral Interchange -/

private theorem tendsto_quat_iff_components {α : Type*} {l : Filter α} (x : α → ℍ[ℝ]) (y : ℍ[ℝ]) :
    Tendsto x l (𝓝 y) ↔
      Tendsto (fun k ↦ (x k).re) l (𝓝 y.re) ∧
      Tendsto (fun k ↦ (x k).imI) l (𝓝 y.imI) ∧
      Tendsto (fun k ↦ (x k).imJ) l (𝓝 y.imJ) ∧
      Tendsto (fun k ↦ (x k).imK) l (𝓝 y.imK) := by
  refine ⟨fun h ↦ ⟨(Quaternion.continuous_re.tendsto y).comp h,
      (Quaternion.continuous_imI.tendsto y).comp h,
      (Quaternion.continuous_imJ.tendsto y).comp h,
      (Quaternion.continuous_imK.tendsto y).comp h⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  have hsum := ((((Quaternion.continuous_coe.tendsto y.re).comp h0).add (h1.smul_const quatI)).add
    (h2.smul_const quatJ)).add (h3.smul_const quatK)
  rw [← quat_eq_re_add_im y] at hsum
  exact hsum.congr fun k ↦ (quat_eq_re_add_im (x k)).symm

/-- Componentwise characterization of convergence of a sequence of quaternion vectors
`x : ℕ → (n → ℍ[ℝ])`. -/
theorem tendsto_quatVec_iff_components {n : Type*} (x : ℕ → (n → ℍ[ℝ])) (y : n → ℍ[ℝ]) :
    Tendsto x atTop (𝓝 y) ↔
      ∀ i, Tendsto (fun k ↦ (x k i).re) atTop (𝓝 (y i).re) ∧
        Tendsto (fun k ↦ (x k i).imI) atTop (𝓝 (y i).imI) ∧
        Tendsto (fun k ↦ (x k i).imJ) atTop (𝓝 (y i).imJ) ∧
        Tendsto (fun k ↦ (x k i).imK) atTop (𝓝 (y i).imK) :=
  tendsto_pi_nhds.trans <| forall_congr' fun i ↦ tendsto_quat_iff_components (fun k ↦ x k i) (y i)

/-- Limit decomposition `lim_{k→∞} x^k_i = lim x^k_{i0} + (lim x^k_{i1}) i + (lim x^k_{i2}) j +
(lim x^k_{i3}) k` for a convergent sequence of quaternion vectors. -/
theorem lim_quatVec_eq_components {n : Type*} {x : ℕ → (n → ℍ[ℝ])} {y : n → ℍ[ℝ]}
    (hx : Tendsto x atTop (𝓝 y)) (i : n) :
    limUnder atTop (fun k ↦ x k i) =
      ((limUnder atTop (fun k ↦ (x k i).re) : ℝ) : ℍ[ℝ]) +
        limUnder atTop (fun k ↦ (x k i).imI) • quatI +
        limUnder atTop (fun k ↦ (x k i).imJ) • quatJ +
        limUnder atTop (fun k ↦ (x k i).imK) • quatK := by
  have hi : Tendsto (fun k ↦ x k i) atTop (𝓝 (y i)) := tendsto_pi_nhds.mp hx i
  obtain ⟨h0, h1, h2, h3⟩ := (tendsto_quat_iff_components _ _).mp hi
  rw [hi.limUnder_eq, h0.limUnder_eq, h1.limUnder_eq, h2.limUnder_eq, h3.limUnder_eq,
    ← quat_eq_re_add_im (y i)]

/-- Componentwise characterization of pointwise convergence of quaternion vector functions
`x : ℕ → ℝ → (n → ℍ[ℝ])` at `t : ℝ`. -/
theorem tendsto_quatVecFun_pointwise_iff_components {n : Type*}
    (x : ℕ → ℝ → (n → ℍ[ℝ])) (g : ℝ → (n → ℍ[ℝ])) (t : ℝ) :
    Tendsto (fun k ↦ x k t) atTop (𝓝 (g t)) ↔
      ∀ i, Tendsto (fun k ↦ (x k t i).re) atTop (𝓝 (g t i).re) ∧
        Tendsto (fun k ↦ (x k t i).imI) atTop (𝓝 (g t i).imI) ∧
        Tendsto (fun k ↦ (x k t i).imJ) atTop (𝓝 (g t i).imJ) ∧
        Tendsto (fun k ↦ (x k t i).imK) atTop (𝓝 (g t i).imK) :=
  tendsto_quatVec_iff_components (fun k ↦ x k t) (g t)

/-- Componentwise characterization of uniform convergence `TendstoUniformlyOn` for a sequence of
quaternion vector functions `x : ℕ → ℝ → (n → ℍ[ℝ])` on a domain `I : Set ℝ`. -/
theorem tendstoUniformlyOn_quatVecFun_iff_components {n : Type*} [Finite n]
    (x : ℕ → ℝ → (n → ℍ[ℝ])) (g : ℝ → (n → ℍ[ℝ])) (I : Set ℝ) :
    TendstoUniformlyOn x g atTop I ↔
      ∀ i, TendstoUniformlyOn (fun k t ↦ (x k t i).re) (fun t ↦ (g t i).re) atTop I ∧
        TendstoUniformlyOn (fun k t ↦ (x k t i).imI) (fun t ↦ (g t i).imI) atTop I ∧
        TendstoUniformlyOn (fun k t ↦ (x k t i).imJ) (fun t ↦ (g t i).imJ) atTop I ∧
        TendstoUniformlyOn (fun k t ↦ (x k t i).imK) (fun t ↦ (g t i).imK) atTop I := by
  let _ := Fintype.ofFinite n
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : TendstoUniformlyOn (fun k t ↦ x k t i) (fun t ↦ g t i) atTop I := by
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro ε hε
      filter_upwards [h ε hε] with k hk t ht
      have hkt := hk t ht
      rw [dist_eq_norm] at hkt ⊢
      exact (norm_le_pi_norm (g t - x k t) i).trans_lt hkt
    exact ⟨reCLM.uniformContinuous.comp_tendstoUniformlyOn hi,
      imICLM.uniformContinuous.comp_tendstoUniformlyOn hi,
      imJCLM.uniformContinuous.comp_tendstoUniformlyOn hi,
      imKCLM.uniformContinuous.comp_tendstoUniformlyOn hi⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    have hall : ∀ i : n, ∀ᶠ k in atTop, ∀ t ∈ I,
        |(g t i).re - (x k t i).re| < ε / 4 ∧ |(g t i).imI - (x k t i).imI| < ε / 4 ∧
        |(g t i).imJ - (x k t i).imJ| < ε / 4 ∧ |(g t i).imK - (x k t i).imK| < ε / 4 := fun i ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := h i
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 (ε / 4) hε4,
        Metric.tendstoUniformlyOn_iff.mp h1 (ε / 4) hε4,
        Metric.tendstoUniformlyOn_iff.mp h2 (ε / 4) hε4,
        Metric.tendstoUniformlyOn_iff.mp h3 (ε / 4) hε4] with k hk0 hk1 hk2 hk3 t ht
      simpa only [Real.dist_eq] using ⟨hk0 t ht, hk1 t ht, hk2 t ht, hk3 t ht⟩
    rw [← Filter.eventually_all] at hall
    filter_upwards [hall] with k hk t ht
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hε).mpr fun i ↦ ?_
    obtain ⟨b0, b1, b2, b3⟩ := hk i t ht
    have hq_norm (q : ℍ[ℝ]) : ‖q‖ ≤ |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
      calc ‖q‖ = ‖(q.re : ℍ[ℝ]) + q.imI • quatI + q.imJ • quatJ + q.imK • quatK‖ :=
            congrArg norm (quat_eq_re_add_im q)
        _ ≤ ‖(q.re : ℍ[ℝ]) + q.imI • quatI + q.imJ • quatJ‖ + ‖q.imK • quatK‖ := norm_add_le _ _
        _ ≤ ‖(q.re : ℍ[ℝ]) + q.imI • quatI‖ + ‖q.imJ • quatJ‖ + ‖q.imK • quatK‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(q.re : ℍ[ℝ])‖ + ‖q.imI • quatI‖ + ‖q.imJ • quatJ‖ + ‖q.imK • quatK‖ := by
            gcongr; exact norm_add_le _ _
        _ = |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
            simp [Quaternion.norm_coe, norm_smul, Real.norm_eq_abs]
    have hle := hq_norm (g t i - x k t i)
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub] at hle
    change ‖g t i - x k t i‖ < ε
    linarith

/-- **Weierstrass M-test (absolute convergence)**: if `quatVecNorm1 (x k t) ≤ δ k` on `[a, b]`
and `∑ δ k` converges, then `∑ quatVecNorm1 (x k t)` converges at every `t ∈ [a, b]`. -/
theorem summable_quatVecNorm1_of_le_icc {n : Type*} [Fintype n]
    {x : ℕ → ℝ → (n → ℍ[ℝ])} {δ : ℕ → ℝ} {a b : ℝ}
    (hbound : ∀ k, ∀ t ∈ Icc a b, quatVecNorm1 (x k t) ≤ δ k) (hδ : Summable δ) :
    ∀ t ∈ Icc a b, Summable (fun k ↦ quatVecNorm1 (x k t)) := fun t ht ↦
  Summable.of_nonneg_of_le (fun k ↦ quatVecNorm1_nonneg (x k t)) (fun k ↦ hbound k t ht) hδ

/-- **Weierstrass M-test (vector summability)**: if `quatVecNorm1 (x k t) ≤ δ k` on `[a, b]`
and `∑ δ k` converges, then `∑ x k t` is summable in `n → ℍ[ℝ]` at every `t ∈ [a, b]`. -/
theorem summable_quatVecFun_of_le_icc {n : Type*} [Fintype n]
    {x : ℕ → ℝ → (n → ℍ[ℝ])} {δ : ℕ → ℝ} {a b : ℝ}
    (hbound : ∀ k, ∀ t ∈ Icc a b, quatVecNorm1 (x k t) ≤ δ k) (hδ : Summable δ) :
    ∀ t ∈ Icc a b, Summable (fun k ↦ x k t) := fun t ht ↦
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_le_quatVecNorm1 (x k t)).trans (hbound k t ht)) hδ).of_norm

/-- **Weierstrass M-test (uniform convergence)**: if `quatVecNorm1 (x k t) ≤ δ k` on `[a, b]`
and `∑ δ k` converges, then the partial sums `∑ k ∈ range N, x k t` converge uniformly on `[a, b]`
to `∑' k, x k t`. -/
theorem tendstoUniformlyOn_tsum_quatVecFun_icc {n : Type*} [Fintype n]
    {x : ℕ → ℝ → (n → ℍ[ℝ])} {δ : ℕ → ℝ} {a b : ℝ}
    (hbound : ∀ k, ∀ t ∈ Icc a b, quatVecNorm1 (x k t) ≤ δ k) (hδ : Summable δ) :
    TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, x k t) (fun t ↦ ∑' k, x k t)
      atTop (Icc a b) :=
  tendstoUniformlyOn_tsum_nat hδ fun k t ht ↦
    (norm_le_quatVecNorm1 (x k t)).trans (hbound k t ht)

/-- **Uniform-limit and interval-integral interchange (coordinatewise)**: if `x k` are continuous
on `[a, b]` (`a ≤ b`) and converge uniformly on `[a, b]` to `g`, then the coordinatewise interval
integrals `fun i ↦ ∫ t in a..b, x k t i` converge to `fun i ↦ ∫ t in a..b, g t i`. -/
theorem tendsto_intervalIntegral_quatVecFun_of_uniform_icc {n : Type*} [Finite n]
    {x : ℕ → ℝ → (n → ℍ[ℝ])} {g : ℝ → (n → ℍ[ℝ])} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ k, ContinuousOn (x k) (Icc a b))
    (hunif : TendstoUniformlyOn x g atTop (Icc a b)) :
    Tendsto (fun k ↦ fun i ↦ ∫ t in a..b, x k t i) atTop
      (𝓝 (fun i ↦ ∫ t in a..b, g t i)) := by
  let _ := Fintype.ofFinite n
  have hg_cont : ContinuousOn g (Icc a b) := hunif.continuousOn (Frequently.of_forall hcont)
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases heq : b - a = 0
  · have hab' : b = a := sub_eq_zero.mp heq; subst hab'; simp [hε]
  · have hba_pos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm heq)
    have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / (2 * (b - a))) hε'] with k hk
    have hxk_int : IntervalIntegrable (fun t ↦ x k t i) volume a b :=
      ((continuous_apply i).comp_continuousOn (hcont k)).intervalIntegrable_of_Icc hab
    have hg_int : IntervalIntegrable (fun t ↦ g t i) volume a b :=
      ((continuous_apply i).comp_continuousOn hg_cont).intervalIntegrable_of_Icc hab
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hxk_int hg_int]
    have hle : ‖∫ t in a..b, (x k t i - g t i)‖ ≤ (ε / (2 * (b - a))) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hab] at ht
        have hkt := hk t ⟨ht.1.le, ht.2⟩
        rw [dist_eq_norm, norm_sub_rev] at hkt
        exact (norm_le_pi_norm (x k t - g t) i).trans hkt.le
    rw [abs_of_pos hba_pos] at hle
    have hcancel : (ε / (2 * (b - a))) * (b - a) = ε / 2 := by field_simp [hba_pos.ne']
    linarith

/-- **Uniform-limit and Bochner interval-integral interchange**: if `x k` are continuous on
`[a, b]` (`a ≤ b`) and converge uniformly on `[a, b]` to `g`, then `∫ t in a..b, x k t` converges
to `∫ t in a..b, g t` in `n → ℍ[ℝ]`. -/
theorem tendsto_intervalIntegral_quatVec_of_uniform_icc {n : Type*} [Fintype n]
    {x : ℕ → ℝ → (n → ℍ[ℝ])} {g : ℝ → (n → ℍ[ℝ])} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ k, ContinuousOn (x k) (Icc a b))
    (hunif : TendstoUniformlyOn x g atTop (Icc a b)) :
    Tendsto (fun k ↦ ∫ t in a..b, x k t) atTop (𝓝 (∫ t in a..b, g t)) := by
  have hg_cont : ContinuousOn g (Icc a b) := hunif.continuousOn (Frequently.of_forall hcont)
  have hproj (f : ℝ → (n → ℍ[ℝ])) (hf : ContinuousOn f (Icc a b)) :
      (∫ t in a..b, f t) = fun i ↦ ∫ t in a..b, f t i := funext fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm
      (hf.intervalIntegrable_of_Icc hab)).symm
  rw [hproj g hg_cont]
  exact (tendsto_intervalIntegral_quatVecFun_of_uniform_icc hab hcont hunif).congr
    fun k ↦ (hproj (x k) (hcont k)).symm

/-! ### 5. Linear QDE Solution Predicates and Theorem 3.1 Existence and Uniqueness -/

/-- Zero-extension of a function `Ψ : I → E` defined on a subset `I : Set ℝ` to the ambient real
line `ℝ`. -/
noncomputable def extendOn {E : Type*} [Zero E] {I : Set ℝ} (Ψ : I → E) (t : ℝ) : E :=
  @dite E (t ∈ I) (Classical.propDecidable (t ∈ I)) (fun ht ↦ Ψ ⟨t, ht⟩) (fun _ ↦ 0)

/-- Defining equality for `extendOn`. -/
theorem extendOn_def {E : Type*} [Zero E] {I : Set ℝ} (Ψ : I → E) (t : ℝ) :
    extendOn Ψ t =
      @dite E (t ∈ I) (Classical.propDecidable (t ∈ I)) (fun ht ↦ Ψ ⟨t, ht⟩) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem extendOn_coe {E : Type*} [Zero E] {I : Set ℝ} (Ψ : I → E) (t : I) :
    extendOn Ψ (t : ℝ) = Ψ t := by rw [extendOn_def, dite_eq_left t.2]

theorem extendOn_of_mem {E : Type*} [Zero E] {I : Set ℝ} (Ψ : I → E) {t : ℝ} (ht : t ∈ I) :
    extendOn Ψ t = Ψ ⟨t, ht⟩ := by rw [extendOn_def, dite_eq_left ht]

@[simp] theorem extendOn_zero {E : Type*} [Zero E] {I : Set ℝ} : extendOn (0 : I → E) = 0 := by
  ext t; rw [extendOn_def]; split_ifs <;> rfl

theorem extendOn_add {E : Type*} [AddZeroClass E] {I : Set ℝ} (Ψ₁ Ψ₂ : I → E) :
    extendOn (Ψ₁ + Ψ₂) = extendOn Ψ₁ + extendOn Ψ₂ := by
  ext t; simp only [Pi.add_apply, extendOn_def]; split_ifs <;> simp

theorem extendOn_smul_op {n : Type*} {I : Set ℝ} (q : ℍ[ℝ]) (Ψ : I → (n → ℍ[ℝ])) :
    extendOn (MulOpposite.op q • Ψ) = fun t i ↦ extendOn Ψ t i * q :=
  funext fun t ↦ funext fun _ ↦ by simp only [extendOn_def]; split_ifs <;> simp

/-- Extending the domain restriction `I.domRestrict φ` agrees with `φ` on `I`. -/
theorem eqOn_extendOn_restrict {E : Type*} [Zero E] (φ : ℝ → E) (I : Set ℝ) :
    EqOn (extendOn (I.domRestrict φ)) φ I := fun _ ht ↦ extendOn_of_mem (I.domRestrict φ) ht

/-- **Ambient-curve linear QDE solution on `I`**: `Ψ : ℝ → (n → ℍ[ℝ])` satisfies
`Ψ'(t) = A(t) *ᵥ Ψ(t)` within `I` at every `t ∈ I`. -/
def IsLinearQDESolOn {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ)
    (Ψ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt Ψ (A t *ᵥ Ψ t) I t

theorem isLinearQDESolOn_def {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ)
    (Ψ : ℝ → (n → ℍ[ℝ])) :
    IsLinearQDESolOn A I Ψ = ∀ t ∈ I, HasDerivWithinAt Ψ (A t *ᵥ Ψ t) I t := rfl

@[grind =] theorem isLinearQDESolOn_iff {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (I : Set ℝ) (Ψ : ℝ → (n → ℍ[ℝ])) :
    IsLinearQDESolOn A I Ψ ↔ ∀ t ∈ I, HasDerivWithinAt Ψ (A t *ᵥ Ψ t) I t := Iff.rfl

/-- **Global linear QDE solution on `ℝ`**: `Ψ : ℝ → (n → ℍ[ℝ])` satisfies
`Ψ'(t) = A(t) *ᵥ Ψ(t)` at every `t : ℝ`. -/
def IsLinearQDESol {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (Ψ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∀ t : ℝ, HasDerivAt Ψ (A t *ᵥ Ψ t) t

theorem isLinearQDESol_def {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (Ψ : ℝ → (n → ℍ[ℝ])) : IsLinearQDESol A Ψ = ∀ t : ℝ, HasDerivAt Ψ (A t *ᵥ Ψ t) t := rfl

@[grind =] theorem isLinearQDESol_iff {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (Ψ : ℝ → (n → ℍ[ℝ])) : IsLinearQDESol A Ψ ↔ ∀ t : ℝ, HasDerivAt Ψ (A t *ᵥ Ψ t) t := Iff.rfl

theorem IsLinearQDESol.isLinearQDESolOn {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {Ψ : ℝ → (n → ℍ[ℝ])} (hΨ : IsLinearQDESol A Ψ) (I : Set ℝ) :
    IsLinearQDESolOn A I Ψ := fun t _ ↦ (hΨ t).hasDerivWithinAt

/-- Global-domain equivalence: `IsLinearQDESolOn A univ Ψ` coincides with `IsLinearQDESol A Ψ`. -/
@[simp] theorem isLinearQDESolOn_univ_iff {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (Ψ : ℝ → (n → ℍ[ℝ])) : IsLinearQDESolOn A univ Ψ ↔ IsLinearQDESol A Ψ := by
  simp [isLinearQDESolOn_iff, isLinearQDESol_iff, hasDerivWithinAt_univ]

/-- **Interval-domain linear QDE solution**: `Ψ : I → (n → ℍ[ℝ])` solves `Ψ'(t) = A(t) *ᵥ Ψ(t)`
within `I` via `extendOn Ψ`. -/
def IsIntervalLinearQDESol {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ)
    (Ψ : I → (n → ℍ[ℝ])) : Prop :=
  IsLinearQDESolOn A I (extendOn Ψ)

theorem isIntervalLinearQDESol_def {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ)
    (Ψ : I → (n → ℍ[ℝ])) : IsIntervalLinearQDESol A I Ψ = IsLinearQDESolOn A I (extendOn Ψ) := rfl

@[grind =] theorem isIntervalLinearQDESol_iff {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ) (Ψ : I → (n → ℍ[ℝ])) :
    IsIntervalLinearQDESol A I Ψ ↔
      ∀ t ∈ I, HasDerivWithinAt (extendOn Ψ) (A t *ᵥ extendOn Ψ t) I t := Iff.rfl

/-- Restricting an ambient curve `φ : ℝ → (n → ℍ[ℝ])` to `I` satisfies `IsIntervalLinearQDESol`
if and only if `φ` satisfies `IsLinearQDESolOn A I φ`. -/
@[simp, grind =]
theorem isIntervalLinearQDESol_restrict_iff {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℍ[ℝ]) (I : Set ℝ) (φ : ℝ → (n → ℍ[ℝ])) :
    IsIntervalLinearQDESol A I (I.domRestrict φ) ↔ IsLinearQDESolOn A I φ := by
  simp only [isIntervalLinearQDESol_iff, isLinearQDESolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have heq := eqOn_extendOn_restrict φ I
  rw [heq ht]
  exact ⟨fun h ↦ h.congr heq.symm (heq ht).symm, fun h ↦ h.congr heq (heq ht)⟩

/-- The zero curve is an ambient solution of every homogeneous linear QDE on `I`. -/
@[simp] theorem isLinearQDESolOn_zero {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (I : Set ℝ) : IsLinearQDESolOn A I 0 := fun t _ ↦ by
  rw [Pi.zero_apply, Matrix.mulVec_zero]; exact hasDerivWithinAt_const t I (0 : n → ℍ[ℝ])

theorem IsLinearQDESolOn.add {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]} {I : Set ℝ}
    {Ψ₁ Ψ₂ : ℝ → (n → ℍ[ℝ])} (h₁ : IsLinearQDESolOn A I Ψ₁) (h₂ : IsLinearQDESolOn A I Ψ₂) :
    IsLinearQDESolOn A I (Ψ₁ + Ψ₂) := fun t ht ↦ by
  simpa only [Pi.add_apply, Matrix.mulVec_add] using (h₁ t ht).add (h₂ t ht)

/-- Right multiplication `t ↦ (i ↦ Ψ t i * q)` by a quaternion constant `q : ℍ[ℝ]` preserves
ambient solutions of `Ψ' = A(t) *ᵥ Ψ` (whereas left multiplication fails by noncommutativity). -/
theorem IsLinearQDESolOn.mul_const_right {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {I : Set ℝ} {Ψ : ℝ → (n → ℍ[ℝ])} (hΨ : IsLinearQDESolOn A I Ψ) (q : ℍ[ℝ]) :
    IsLinearQDESolOn A I (fun t i ↦ Ψ t i * q) := fun t ht ↦ by
  rw [hasDerivWithinAt_quatVec_iff]
  intro i
  have hi := (hasDerivWithinAt_quatVec_iff Ψ (A t *ᵥ Ψ t) I t).mp (hΨ t ht) i
  have hmul : (A t *ᵥ fun j ↦ Ψ t j * q) i = (A t *ᵥ Ψ t) i * q := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hmul]; exact hi.mul_const q

/-- The zero curve on `I` is an interval-domain solution of every homogeneous linear QDE. -/
@[simp] theorem isIntervalLinearQDESol_zero {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    (I : Set ℝ) : IsIntervalLinearQDESol A I 0 := by
  rw [IsIntervalLinearQDESol, extendOn_zero]; exact isLinearQDESolOn_zero A I

theorem IsIntervalLinearQDESol.add {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]} {I : Set ℝ}
    {Ψ₁ Ψ₂ : I → (n → ℍ[ℝ])} (h₁ : IsIntervalLinearQDESol A I Ψ₁)
    (h₂ : IsIntervalLinearQDESol A I Ψ₂) :
    IsIntervalLinearQDESol A I (Ψ₁ + Ψ₂) := by
  rw [IsIntervalLinearQDESol, extendOn_add]; exact IsLinearQDESolOn.add h₁ h₂

/-- Right quaternion scalar multiplication `MulOpposite.op q • Ψ` preserves interval-domain
linear QDE solutions on `I`. -/
theorem IsIntervalLinearQDESol.smul_op {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {I : Set ℝ} {Ψ : I → (n → ℍ[ℝ])} (hΨ : IsIntervalLinearQDESol A I Ψ) (q : ℍ[ℝ]) :
    IsIntervalLinearQDESol A I (MulOpposite.op q • Ψ) := by
  rw [IsIntervalLinearQDESol, extendOn_smul_op]; exact IsLinearQDESolOn.mul_const_right hΨ q

/-- Every ambient linear QDE solution on `I` is continuous on `I`. -/
theorem IsLinearQDESolOn.continuousOn {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {I : Set ℝ} {Ψ : ℝ → (n → ℍ[ℝ])} (hΨ : IsLinearQDESolOn A I Ψ) :
    ContinuousOn Ψ I := fun t ht ↦ (hΨ t ht).continuousWithinAt

private lemma continuousOn_finsetSum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma qdeField_continuousOn_and_lipschitz {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {a b : ℝ} (hA : ContinuousOn A (Icc a b)) :
    ContinuousOn (uncurry fun t (x : n → ℍ[ℝ]) ↦ A t *ᵥ x) (Icc a b ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x y : n → ℍ[ℝ], ‖A t *ᵥ x - A t *ᵥ y‖ ≤ K * ‖x - y‖ := by
  have hcont : ContinuousOn (uncurry fun t (x : n → ℍ[ℝ]) ↦ A t *ᵥ x) (Icc a b ×ˢ univ) := by
    rw [continuousOn_pi]
    intro i
    change ContinuousOn (fun p : ℝ × (n → ℍ[ℝ]) ↦ ∑ j : n, A p.1 i j * p.2 j) (Icc a b ×ˢ univ)
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hAij : ContinuousOn (fun p : ℝ × (n → ℍ[ℝ]) ↦ A p.1 i j) (Icc a b ×ˢ univ) :=
      ((evalQuatMatrixCLM i j).continuous.comp_continuousOn hA).comp continuousOn_fst
        fun p hp ↦ hp.1
    have hxj : ContinuousOn (fun p : ℝ × (n → ℍ[ℝ]) ↦ p.2 j) (Icc a b ×ˢ univ) :=
      ((continuous_apply j).comp continuous_snd).continuousOn
    exact hAij.mul hxj
  have hnorm_cont : ContinuousOn (fun t ↦ quatMatNorm1 (A t)) (Icc a b) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      continuous_norm.comp_continuousOn ((evalQuatMatrixCLM i j).continuous.comp_continuousOn hA)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hnorm_cont
  refine ⟨hcont, K, fun t ht x y ↦ ?_⟩
  calc ‖A t *ᵥ x - A t *ᵥ y‖ = ‖A t *ᵥ (x - y)‖ := by rw [Matrix.mulVec_sub]
    _ ≤ ‖A t‖ * ‖x - y‖ := Matrix.linfty_opNorm_mulVec (A t) (x - y)
    _ ≤ quatMatNorm1 (A t) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (linfty_opNorm_le_quatMatNorm1 (A t)) (norm_nonneg _)
    _ ≤ K * ‖x - y‖ := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK t ht)) (norm_nonneg _)

/-- Ambient-curve existence on `[a, b]` for the linear QDE initial value problem
`Ψ'(t) = A(t) *ᵥ Ψ(t)`, `Ψ(t₀) = ξ`. -/
theorem exists_linearQDESolOn_icc {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℍ[ℝ])
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) (ξ : n → ℍ[ℝ]) :
    ∃ Ψ : ℝ → (n → ℍ[ℝ]), IsLinearQDESolOn A (Icc a b) Ψ ∧ Ψ t₀ = ξ := by
  obtain ⟨hcont, K, hlip⟩ := qdeField_continuousOn_and_lipschitz hA
  let F : ℝ → (n → ℍ[ℝ]) → (n → ℍ[ℝ]) := fun t x ↦ A t *ᵥ x
  exact ⟨ODE.nonautFlow F a b t₀ ξ, fun _ ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hcont hlip ξ ht,
    ODE.nonautFlow_init F ht₀ ξ⟩

/-- Ambient-curve uniqueness on `[a, b]` for two solutions of `Ψ'(t) = A(t) *ᵥ Ψ(t)` sharing the
same value at `t₀ ∈ [a, b]`. -/
theorem eqOn_of_isLinearQDESolOn_icc {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    {Ψ₁ Ψ₂ : ℝ → (n → ℍ[ℝ])} (h₁ : IsLinearQDESolOn A (Icc a b) Ψ₁)
    (h₂ : IsLinearQDESolOn A (Icc a b) Ψ₂) (hinit : Ψ₁ t₀ = Ψ₂ t₀) :
    EqOn Ψ₁ Ψ₂ (Icc a b) := by
  obtain ⟨hcont, K, hlip⟩ := qdeField_continuousOn_and_lipschitz hA
  have heq₁ := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hcont hlip h₁.continuousOn hinit h₁
  have heq₂ := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hcont hlip h₂.continuousOn rfl h₂
  exact fun _ ht ↦ (heq₁ ht).trans (heq₂ ht).symm

/-- **Existence and uniqueness for `n`-dimensional linear QDE initial value problems on `[a, b]`**:
for any continuous coefficient matrix `A : ℝ → Matrix n n ℍ[ℝ]` on `[a, b]`, initial time
`t₀ ∈ [a, b]`, and initial state `ξ : n → ℍ[ℝ]`, there exists a unique interval solution
`Ψ : Set.Icc a b → (n → ℍ[ℝ])` of `Ψ'(t) = A(t) *ᵥ Ψ(t)` with `Ψ(t₀) = ξ`. -/
theorem existsUnique_intervalLinearQDESol_icc {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℍ[ℝ]) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (ξ : n → ℍ[ℝ]) :
    ∃! Ψ : Icc a b → (n → ℍ[ℝ]),
      IsIntervalLinearQDESol A (Icc a b) Ψ ∧ Ψ ⟨t₀, ht₀⟩ = ξ := by
  obtain ⟨φ, hφ_sol, hφ_init⟩ := exists_linearQDESolOn_icc A ht₀ hA ξ
  refine ⟨(Icc a b).domRestrict φ, ⟨(isIntervalLinearQDESol_restrict_iff A _ φ).mpr hφ_sol,
    hφ_init⟩, ?_⟩
  rintro Ψ ⟨hΨ_sol, hΨ_init⟩
  refine funext fun ⟨t, ht⟩ ↦ ?_
  have hEq := eqOn_of_isLinearQDESolOn_icc ht₀ hA hΨ_sol hφ_sol
    (by rw [extendOn_coe Ψ ⟨t₀, ht₀⟩, hΨ_init, hφ_init]) ht
  simpa only [extendOn_coe Ψ ⟨t, ht⟩, domRestrict_apply] using hEq

/-- **Existence and uniqueness for two-dimensional linear QDE initial value problems on `[a, b]`**:
exact specialization of `existsUnique_intervalLinearQDESol_icc` to `Fin 2`. -/
theorem existsUnique_intervalLinearQDESol_fin_two
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (ξ : Fin 2 → ℍ[ℝ]) :
    ∃! Ψ : Icc a b → (Fin 2 → ℍ[ℝ]),
      IsIntervalLinearQDESol A (Icc a b) Ψ ∧ Ψ ⟨t₀, ht₀⟩ = ξ :=
  existsUnique_intervalLinearQDESol_icc A ht₀ hA ξ

/-- **Global existence and uniqueness on `ℝ`** for linear QDE initial value problems with a
globally continuous coefficient matrix `A : ℝ → Matrix n n ℍ[ℝ]`. -/
theorem existsUnique_linearQDESol {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℍ[ℝ]) (hA : Continuous A) (t₀ : ℝ) (ξ : n → ℍ[ℝ]) :
    ∃! Ψ : ℝ → (n → ℍ[ℝ]), IsLinearQDESol A Ψ ∧ Ψ t₀ = ξ := by
  let F : ℝ → (n → ℍ[ℝ]) → (n → ℍ[ℝ]) := fun t x ↦ A t *ᵥ x
  let γ : ℝ → (n → ℍ[ℝ]) := fun t ↦ ODE.nonautFlow F (min t₀ t - 1) (max t₀ t + 1) t₀ ξ t
  have hγ_init : γ t₀ = ξ := ODE.nonautFlow_init F
    ⟨by linarith [min_le_left t₀ t₀], by linarith [le_max_left t₀ t₀]⟩ ξ
  have hγ_sol : IsLinearQDESol A γ := fun t ↦ by
    let a := min t₀ t - 1; let b := max t₀ t + 1
    have ht₀_ab : t₀ ∈ Icc a b := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
    have ht_oo : t ∈ Ioo a b := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
    obtain ⟨hcont, K, hlip⟩ := qdeField_continuousOn_and_lipschitz hA.continuousOn
    have hderiv := ODE.hasDerivAt_nonautFlow ht₀_ab hcont hlip ξ ht_oo
    have heq : γ =ᶠ[𝓝 t] ODE.nonautFlow F a b t₀ ξ := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
      let a' := min t₀ s - 1; let b' := max t₀ s + 1
      let A_lo := min a a'; let B_hi := max b b'
      have ht₀_big : t₀ ∈ Icc A_lo B_hi :=
        ⟨(min_le_left a a').trans ht₀_ab.1, ht₀_ab.2.trans (le_max_left b b')⟩
      obtain ⟨hcont_big, K_big, hlip_big⟩ :=
        qdeField_continuousOn_and_lipschitz (a := A_lo) (b := B_hi) hA.continuousOn
      have hsub1 : Icc a b ⊆ Icc A_lo B_hi := Icc_subset_Icc (min_le_left a a') (le_max_left b b')
      have hsub2 : Icc a' b' ⊆ Icc A_lo B_hi :=
        Icc_subset_Icc (min_le_right a a') (le_max_right b b')
      have h1 := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_ab
        (hcont_big.mono (prod_mono_left hsub1)) (fun τ hτ ↦ hlip_big τ (hsub1 hτ))
        ((ODE.continuousOn_nonautFlow ht₀_big hcont_big hlip_big ξ).mono hsub1)
        (ODE.nonautFlow_init F ht₀_big ξ)
        (fun τ hτ ↦ (ODE.hasDerivWithinAt_nonautFlow ht₀_big hcont_big hlip_big ξ
          (hsub1 hτ)).mono hsub1) (Ioo_subset_Icc_self hs)
      have ht₀_a'b' : t₀ ∈ Icc a' b' :=
        ⟨by linarith [min_le_left t₀ s], by linarith [le_max_left t₀ s]⟩
      have hs_a'b' : s ∈ Icc a' b' :=
        ⟨by linarith [min_le_right t₀ s], by linarith [le_max_right t₀ s]⟩
      have h2 := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_a'b'
        (hcont_big.mono (prod_mono_left hsub2)) (fun τ hτ ↦ hlip_big τ (hsub2 hτ))
        ((ODE.continuousOn_nonautFlow ht₀_big hcont_big hlip_big ξ).mono hsub2)
        (ODE.nonautFlow_init F ht₀_big ξ)
        (fun τ hτ ↦ (ODE.hasDerivWithinAt_nonautFlow ht₀_big hcont_big hlip_big ξ
          (hsub2 hτ)).mono hsub2) hs_a'b'
      exact h2.symm.trans h1
    rw [show A t *ᵥ γ t = F t (ODE.nonautFlow F a b t₀ ξ t) by rw [heq.eq_of_nhds]]
    exact hderiv.congr_of_eventuallyEq heq
  refine ⟨γ, ⟨hγ_sol, hγ_init⟩, fun Ψ ⟨hΨ_sol, hΨ_init⟩ ↦ funext fun t ↦ ?_⟩
  exact eqOn_of_isLinearQDESolOn_icc ⟨min_le_left t₀ t, le_max_left t₀ t⟩ hA.continuousOn
    (hΨ_sol.isLinearQDESolOn _) (hγ_sol.isLinearQDESolOn _) (hΨ_init.trans hγ_init.symm)
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

end Papers.arxiv_1510_02224
