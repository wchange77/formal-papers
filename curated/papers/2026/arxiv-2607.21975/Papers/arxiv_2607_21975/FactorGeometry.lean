module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# LoRA Factor Geometry, Local Smoothness, and Stochastic Oracle Bounds

Formalization of the stacked-factor geometry, Fréchet gradient chain rule, local Lipschitz
smoothness on Frobenius balls, fourth-order modified descent lemmas, and stochastic factor-oracle
unbiasedness, variance, and mean-square smoothness bounds for Low-Rank Adaptation (LoRA) from
Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank
Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `topFactor`, `bottomFactor`, `fromRows_topFactor_bottomFactor`: extraction and reconstruction of
  stacked LoRA factors `V = [B; Aᵀ] : Matrix (m ⊕ n) r ℝ`.
* `loraProduct`, `loraObj`, `loraGrad`, `IsFirstOrderStationary`, `factorStochGrad`: low-rank
  product `BA`, factorized objective `J(V) = f(BA)`, factor gradient `∇ J(V)`, `ε`-first-order
  stationarity, and stochastic factor gradient `G(V; ξ)`.
* `norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq`, `norm_loraProduct_le_mul`,
  `norm_loraProduct_le_half_norm_sq`, `hasFDerivAt_loraObj`, `norm_loraGrad_sq_eq`,
  `norm_loraGrad_le_norm_gradF_mul_norm`, `norm_loraProduct_sub_le`,
  `norm_loraGrad_sub_le_on_closedBall`, `loraObj_le_add_inner_add_div_norm_sq_on_closedBall`:
  factor geometry, chain-rule derivative, bilinear product difference bound, and local smoothness
  and quadratic descent on Frobenius closed balls.
* `loraObj_add_le_modified_descent`, `loraObj_sub_smul_loraGrad_le`,
  `norm_grad_sq_le_two_mul_rho_sub`: fourth-order modified descent lemma, one-step LoRA-GD
  decrease lemma, and self-bounding gradient inequality for lower-bounded smooth objectives.
* `integral_factorStochGrad_eq`, `integral_norm_factorStochGrad_sub_sq_le`,
  `norm_grad_sub_le_of_mss`,
  `integral_norm_factorStochGrad_sub_factorStochGrad_sq_le_intermediate`,
  `integral_norm_factorStochGrad_sub_factorStochGrad_sq_le`: unbiasedness, factor-norm-scaled
  variance bound, and local mean-square smoothness of the stochastic factor gradient.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:preliminaries}`, Definition `\label{def:factor-stationarity}`:
  `topFactor`, `bottomFactor`, `loraProduct`, `loraObj`, `loraGrad`, `IsFirstOrderStationary`,
  `factorStochGrad`.
* Proposition `\label{prop:factor-geometry}` and Lemma `\label{lem:nsgdm-local-control}`:
  `norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq`, `norm_loraProduct_le_mul`,
  `norm_loraProduct_le_half_norm_sq`, `hasFDerivAt_loraObj`, `norm_loraGrad_sq_eq`,
  `norm_loraGrad_le_norm_gradF_mul_norm`, `norm_loraProduct_sub_le`,
  `norm_loraGrad_sub_le_on_closedBall`, `loraObj_le_add_inner_add_div_norm_sq_on_closedBall`.
* Appendix `\label{app:auxiliary-lemmas}`, Lemmas `\label{lem:appendix-modified-descent}`, and
  `\label{lem:appendix-gradient-bound}`:
  `loraObj_add_le_modified_descent`, `loraObj_sub_smul_loraGrad_le`,
  `norm_grad_sq_le_two_mul_rho_sub`.
* Lemma `\label{lem:factor-oracle-variance}` and Proposition `\label{prop:factor-mss}`:
  `integral_factorStochGrad_eq`, `integral_norm_factorStochGrad_sub_sq_le`,
  `integral_norm_factorStochGrad_sub_factorStochGrad_sq_le_intermediate`,
  `integral_norm_factorStochGrad_sub_factorStochGrad_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

section FactorAlgebra

variable {m n r : Type*}

/-- Top factor `B : Matrix m r ℝ` extracted from stacked LoRA parameter `V = [B; Aᵀ]`. -/
def topFactor (V : Matrix (m ⊕ n) r ℝ) : Matrix m r ℝ :=
  Matrix.submatrix V Sum.inl id

/-- Defining formula for `topFactor`. -/
theorem topFactor_def (V : Matrix (m ⊕ n) r ℝ) :
    topFactor V = Matrix.submatrix V Sum.inl id := rfl

/-- Entrywise evaluation of `topFactor`. -/
@[simp]
theorem topFactor_apply (V : Matrix (m ⊕ n) r ℝ) (i : m) (k : r) :
    topFactor V i k = V (Sum.inl i) k := rfl

/-- Bottom factor `A : Matrix r n ℝ` extracted from stacked LoRA parameter `V = [B; Aᵀ]`. -/
def bottomFactor (V : Matrix (m ⊕ n) r ℝ) : Matrix r n ℝ :=
  (Matrix.submatrix V Sum.inr id)ᵀ

/-- Defining formula for `bottomFactor`. -/
theorem bottomFactor_def (V : Matrix (m ⊕ n) r ℝ) :
    bottomFactor V = (Matrix.submatrix V Sum.inr id)ᵀ := rfl

/-- Entrywise evaluation of `bottomFactor`. -/
@[simp]
theorem bottomFactor_apply (V : Matrix (m ⊕ n) r ℝ) (k : r) (j : n) :
    bottomFactor V k j = V (Sum.inr j) k := rfl

/-- Reconstructing a stacked matrix `V : Matrix (m ⊕ n) r ℝ` from its top and bottom factors. -/
@[simp]
theorem fromRows_topFactor_bottomFactor (V : Matrix (m ⊕ n) r ℝ) :
    Matrix.fromRows (topFactor V) (bottomFactor V)ᵀ = V := by
  ext (i | j) k <;> rfl

/-- Extracting the top factor from `Matrix.fromRows B Aᵀ` recovers `B`. -/
@[simp]
theorem topFactor_fromRows (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    topFactor (Matrix.fromRows B Aᵀ) = B := by
  ext i k; rfl

/-- Extracting the bottom factor from `Matrix.fromRows B Aᵀ` recovers `A`. -/
@[simp]
theorem bottomFactor_fromRows (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    bottomFactor (Matrix.fromRows B Aᵀ) = A := by
  ext k j; rfl

@[simp]
theorem topFactor_zero : topFactor (0 : Matrix (m ⊕ n) r ℝ) = 0 := by
  ext i k; rfl

@[simp]
theorem bottomFactor_zero : bottomFactor (0 : Matrix (m ⊕ n) r ℝ) = 0 := by
  ext k j; rfl

@[simp]
theorem topFactor_add (U V : Matrix (m ⊕ n) r ℝ) :
    topFactor (U + V) = topFactor U + topFactor V := by
  ext i k; rfl

@[simp]
theorem bottomFactor_add (U V : Matrix (m ⊕ n) r ℝ) :
    bottomFactor (U + V) = bottomFactor U + bottomFactor V := by
  ext k j; rfl

@[simp]
theorem topFactor_sub (U V : Matrix (m ⊕ n) r ℝ) :
    topFactor (U - V) = topFactor U - topFactor V := by
  ext i k; rfl

@[simp]
theorem bottomFactor_sub (U V : Matrix (m ⊕ n) r ℝ) :
    bottomFactor (U - V) = bottomFactor U - bottomFactor V := by
  ext k j; rfl

@[simp]
theorem topFactor_smul (c : ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    topFactor (c • V) = c • topFactor V := by
  ext i k; rfl

@[simp]
theorem bottomFactor_smul (c : ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    bottomFactor (c • V) = c • bottomFactor V := by
  ext k j; rfl

end FactorAlgebra

section FactorProduct

variable {m n r : Type*} [Fintype r]

/-- Low-rank matrix product `B * A` associated with stacked LoRA parameter `V = [B; Aᵀ]`. -/
def loraProduct (V : Matrix (m ⊕ n) r ℝ) : Matrix m n ℝ :=
  topFactor V * bottomFactor V

/-- Defining formula for `loraProduct`. -/
theorem loraProduct_def (V : Matrix (m ⊕ n) r ℝ) :
    loraProduct V = topFactor V * bottomFactor V := rfl

@[simp]
theorem loraProduct_fromRows (B : Matrix m r ℝ) (A : Matrix r n ℝ) :
    loraProduct (Matrix.fromRows B Aᵀ) = B * A := by
  simp [loraProduct_def]

@[simp]
theorem loraProduct_zero : loraProduct (0 : Matrix (m ⊕ n) r ℝ) = 0 := by
  simp [loraProduct_def]

/-- Factorized LoRA objective `J(V) = f(B * A)`. -/
def loraObj (f : Matrix m n ℝ → ℝ) (V : Matrix (m ⊕ n) r ℝ) : ℝ :=
  f (loraProduct V)

/-- Defining formula for `loraObj`. -/
theorem loraObj_def (f : Matrix m n ℝ → ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    loraObj f V = f (loraProduct V) := rfl

end FactorProduct

section FactorGrad

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Factor-space gradient `∇ J(V) = [∇ f(BA) Aᵀ; ∇ f(BA)ᵀ B]` of the LoRA objective. -/
def loraGrad (gradF : Matrix m n ℝ → Matrix m n ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    Matrix (m ⊕ n) r ℝ :=
  Matrix.fromRows
    (gradF (loraProduct V) * (bottomFactor V)ᵀ)
    ((gradF (loraProduct V))ᵀ * topFactor V)

/-- Defining formula for `loraGrad`. -/
theorem loraGrad_def (gradF : Matrix m n ℝ → Matrix m n ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    loraGrad gradF V =
      Matrix.fromRows
        (gradF (loraProduct V) * (bottomFactor V)ᵀ)
        ((gradF (loraProduct V))ᵀ * topFactor V) := rfl

/-- `ε`-first-order stationarity `‖∇ J(V)‖_F ≤ ε` of a stacked LoRA parameter `V`. -/
def IsFirstOrderStationary (gradF : Matrix m n ℝ → Matrix m n ℝ) (ε : ℝ)
    (V : Matrix (m ⊕ n) r ℝ) : Prop :=
  ‖loraGrad gradF V‖ ≤ ε

/-- Defining condition for `IsFirstOrderStationary`. -/
theorem isFirstOrderStationary_def (gradF : Matrix m n ℝ → Matrix m n ℝ) (ε : ℝ)
    (V : Matrix (m ⊕ n) r ℝ) :
    IsFirstOrderStationary gradF ε V = (‖loraGrad gradF V‖ ≤ ε) := rfl

/-- Characterization of `IsFirstOrderStationary`. -/
@[simp, grind =]
theorem isFirstOrderStationary_iff (gradF : Matrix m n ℝ → Matrix m n ℝ) (ε : ℝ)
    (V : Matrix (m ⊕ n) r ℝ) :
    IsFirstOrderStationary gradF ε V ↔ ‖loraGrad gradF V‖ ≤ ε := Iff.rfl

/-- Stochastic factor-space gradient oracle
`G(V; ξ) = [∇ F(BA; ξ) Aᵀ; ∇ F(BA; ξ)ᵀ B]`. -/
def factorStochGrad {Ξ : Type*} (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V : Matrix (m ⊕ n) r ℝ) (ξ : Ξ) : Matrix (m ⊕ n) r ℝ :=
  Matrix.fromRows
    (gradStoch (loraProduct V) ξ * (bottomFactor V)ᵀ)
    ((gradStoch (loraProduct V) ξ)ᵀ * topFactor V)

/-- Defining formula for `factorStochGrad`. -/
theorem factorStochGrad_def {Ξ : Type*} (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V : Matrix (m ⊕ n) r ℝ) (ξ : Ξ) :
    factorStochGrad gradStoch V ξ =
      Matrix.fromRows
        (gradStoch (loraProduct V) ξ * (bottomFactor V)ᵀ)
        ((gradStoch (loraProduct V) ξ)ᵀ * topFactor V) := rfl

end FactorGrad

/-! ### Private Frobenius-norm and block-matrix helpers -/

section Helpers

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma le_of_sq_le_sq {x y : ℝ} (hsq : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra! hlt
  have hpos : 0 < x + y := by linarith
  nlinarith

private lemma frobenius_norm_sq_eq_sum {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

private lemma norm_fromRows_sq (B : Matrix m r ℝ) (C : Matrix n r ℝ) :
    ‖Matrix.fromRows B C‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_sum_type]
  rfl

private lemma inner_fromRows (B : Matrix m r ℝ) (C : Matrix n r ℝ) (H : Matrix (m ⊕ n) r ℝ) :
    ⟪Matrix.fromRows B C, H⟫_ℝ = ⟪B, topFactor H⟫_ℝ + ⟪C, (bottomFactor H)ᵀ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type]
  rfl

private def liftFactorGradLM (V : Matrix (m ⊕ n) r ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix (m ⊕ n) r ℝ where
  toFun G := Matrix.fromRows (G * (bottomFactor V)ᵀ) (Gᵀ * topFactor V)
  map_add' G₁ G₂ := by
    ext (i | j) k <;> simp [Matrix.add_mul, Matrix.transpose_add]
  map_smul' c G := by
    ext (i | j) k <;> simp [Matrix.smul_mul, Matrix.transpose_smul]

private lemma norm_liftFactorGradLM_le (V : Matrix (m ⊕ n) r ℝ) (G : Matrix m n ℝ) :
    ‖liftFactorGradLM V G‖ ≤ ‖V‖ * ‖G‖ := by
  have hsq : ‖liftFactorGradLM V G‖ ^ 2 ≤ (‖V‖ * ‖G‖) ^ 2 := by
    calc
      ‖liftFactorGradLM V G‖ ^ 2
        = ‖G * (bottomFactor V)ᵀ‖ ^ 2 + ‖Gᵀ * topFactor V‖ ^ 2 :=
          norm_fromRows_sq _ _
      _ ≤ (‖G‖ * ‖(bottomFactor V)ᵀ‖) ^ 2 + (‖Gᵀ‖ * ‖topFactor V‖) ^ 2 := by
          gcongr
          · exact Matrix.frobenius_norm_mul _ _
          · exact Matrix.frobenius_norm_mul _ _
      _ = ‖G‖ ^ 2 * (‖topFactor V‖ ^ 2 + ‖bottomFactor V‖ ^ 2) := by
          simp only [Matrix.frobenius_norm_transpose]
          ring
      _ = ‖G‖ ^ 2 * (‖topFactor V‖ ^ 2 + ‖(bottomFactor V)ᵀ‖ ^ 2) := by
          simp only [Matrix.frobenius_norm_transpose]
      _ = (‖V‖ * ‖G‖) ^ 2 := by
          rw [← norm_fromRows_sq, fromRows_topFactor_bottomFactor]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg V) (norm_nonneg G))

private def liftFactorGradCLM (V : Matrix (m ⊕ n) r ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix (m ⊕ n) r ℝ :=
  (liftFactorGradLM V).mkContinuous ‖V‖ (norm_liftFactorGradLM_le V)

private lemma liftFactorGradCLM_apply (V : Matrix (m ⊕ n) r ℝ) (G : Matrix m n ℝ) :
    liftFactorGradCLM V G = Matrix.fromRows (G * (bottomFactor V)ᵀ) (Gᵀ * topFactor V) := rfl

private lemma inner_product_variation (G : Matrix m n ℝ) (V H : Matrix (m ⊕ n) r ℝ) :
    ⟪G, topFactor V * bottomFactor H + topFactor H * bottomFactor V⟫_ℝ =
      ⟪liftFactorGradCLM V G, H⟫_ℝ := by
  have h1 :
      ⟪G, topFactor V * bottomFactor H⟫_ℝ =
        ⟪Gᵀ * topFactor V, (bottomFactor H)ᵀ⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [← Matrix.trace_transpose (Gᵀ * (topFactor V * bottomFactor H)),
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 :
      ⟪G, topFactor H * bottomFactor V⟫_ℝ =
        ⟪G * (bottomFactor V)ᵀ, topFactor H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [inner_add_right, h1, h2, liftFactorGradCLM_apply, inner_fromRows, add_comm]

private def topFactorCLM : Matrix (m ⊕ n) r ℝ →L[ℝ] Matrix m r ℝ :=
  { toFun := topFactor
    map_add' := topFactor_add
    map_smul' := topFactor_smul
    cont := continuous_pi fun i ↦ continuous_pi fun k ↦ (continuous_apply k).comp
      (continuous_apply (Sum.inl i)) }

private def bottomFactorCLM : Matrix (m ⊕ n) r ℝ →L[ℝ] Matrix r n ℝ :=
  { toFun := bottomFactor
    map_add' := bottomFactor_add
    map_smul' := bottomFactor_smul
    cont := continuous_pi fun k ↦ continuous_pi fun j ↦ (continuous_apply k).comp
      (continuous_apply (Sum.inr j)) }

private def matrixMulCLB : Matrix m r ℝ →L[ℝ] Matrix r n ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun B ↦
        { toFun := fun A ↦ B * A
          map_add' := Matrix.mul_add B
          map_smul' := Matrix.mul_smul B }
      map_add' := fun B₁ B₂ ↦ by ext A i j; simp [Matrix.add_mul]
      map_smul' := fun c B ↦ by ext A i j; simp [Matrix.smul_mul] }
    1
    fun B A ↦ by simpa using Matrix.frobenius_norm_mul B A

private lemma hasFDerivAt_loraProduct (V : Matrix (m ⊕ n) r ℝ) :
    HasFDerivAt (loraProduct : Matrix (m ⊕ n) r ℝ → Matrix m n ℝ)
      (matrixMulCLB.isBoundedBilinearMap.deriv (topFactor V, bottomFactor V) ∘L
        (topFactorCLM.prod bottomFactorCLM)) V := by
  have hpair : HasFDerivAt
      (fun W : Matrix (m ⊕ n) r ℝ ↦ (topFactor W, bottomFactor W))
      (topFactorCLM.prod bottomFactorCLM) V :=
    topFactorCLM.hasFDerivAt.prodMk bottomFactorCLM.hasFDerivAt
  exact (matrixMulCLB.isBoundedBilinearMap.hasFDerivAt (topFactor V, bottomFactor V)).comp V hpair

/-- Linear functional `H ↦ ⟪G, H⟫_ℝ` on real matrices equipped with the Frobenius norm. -/
def frobDualLM {p q : Type*} [Fintype p] [Fintype q] (G : Matrix p q ℝ) :
    Matrix p q ℝ →ₗ[ℝ] ℝ where
  toFun H := ⟪G, H⟫_ℝ
  map_add' H₁ H₂ := inner_add_right G H₁ H₂
  map_smul' c H := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Continuous linear functional `H ↦ ⟪G, H⟫_ℝ` on real matrices with the Frobenius norm. -/
def frobDualCLM {p q : Type*} [Fintype p] [Fintype q] (G : Matrix p q ℝ) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  (frobDualLM G).mkContinuous ‖G‖ fun H ↦ by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm G H

/-- Evaluation of `frobDualCLM G` at `H`. -/
@[simp]
theorem frobDualCLM_apply {p q : Type*} [Fintype p] [Fintype q]
    (G H : Matrix p q ℝ) :
    frobDualCLM G H = ⟪G, H⟫_ℝ := rfl

private lemma hasFDerivAt_frobDual_of_hasLipschitzGrad {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (W : Matrix m n ℝ) :
    HasFDerivAt f (frobDualCLM (gradF W)) W := by
  refine hasFDerivAt_iff_isLittleO.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hC : 0 < 3 * ρ / 2 + 1 := by linarith [hf.nonneg]
  filter_upwards [Metric.closedBall_mem_nhds W (div_pos hc hC)] with W' hW'
  rw [Metric.mem_closedBall, dist_eq_norm] at hW'
  have hub1 : f W' - f W - ⟪gradF W, W' - W⟫_ℝ ≤ ρ / 2 * ‖W' - W‖ ^ 2 := by
    linarith [hf.apply_le_add_inner_add_div_norm_sq W W']
  have hub2 : f W - f W' - ⟪gradF W', W - W'⟫_ℝ ≤ ρ / 2 * ‖W - W'‖ ^ 2 := by
    linarith [hf.apply_le_add_inner_add_div_norm_sq W' W]
  have hinner_diff :
      ⟪gradF W, W' - W⟫_ℝ + ⟪gradF W', W - W'⟫_ℝ = ⟪gradF W - gradF W', W' - W⟫_ℝ := by
    have hneg : W - W' = -(W' - W) := (neg_sub W' W).symm
    rw [hneg, inner_neg_right, inner_sub_left]
    ring
  have hcs : ⟪gradF W - gradF W', W' - W⟫_ℝ ≤ ρ * ‖W' - W‖ ^ 2 := by
    have h1 : ⟪gradF W - gradF W', W' - W⟫_ℝ ≤ ‖gradF W - gradF W'‖ * ‖W' - W‖ :=
      real_inner_le_norm _ _
    have h2 : ‖gradF W - gradF W'‖ ≤ ρ * ‖W' - W‖ := by
      simpa [norm_sub_rev] using hf.lipschitz W W'
    nlinarith [norm_nonneg (W' - W)]
  have hnorm_rev : ‖W - W'‖ ^ 2 = ‖W' - W‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_rev] at hub2
  have hlow : -(3 * ρ / 2 * ‖W' - W‖ ^ 2) ≤ f W' - f W - ⟪gradF W, W' - W⟫_ℝ := by
    linarith
  have habs : ‖f W' - f W - frobDualCLM (gradF W) (W' - W)‖ ≤ (3 * ρ / 2 + 1) * ‖W' - W‖ ^ 2 := by
    rw [frobDualCLM_apply, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg ‖W' - W‖, hf.nonneg]
  calc
    ‖f W' - f W - frobDualCLM (gradF W) (W' - W)‖
      ≤ (3 * ρ / 2 + 1) * ‖W' - W‖ ^ 2 := habs
    _ = ((3 * ρ / 2 + 1) * ‖W' - W‖) * ‖W' - W‖ := by ring
    _ ≤ c * ‖W' - W‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hW' hC.le).trans_eq (mul_div_cancel₀ c hC.ne')

end Helpers

/-! ### Proposition 2.1: Factor geometry, Fréchet gradient, and local smoothness -/

section FactorGeometry

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Pythagoras identity `‖V‖_F^2 = ‖B‖_F^2 + ‖A‖_F^2` for stacked LoRA factors `V = [B; Aᵀ]`. -/
theorem norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq (V : Matrix (m ⊕ n) r ℝ) :
    ‖V‖ ^ 2 = ‖topFactor V‖ ^ 2 + ‖bottomFactor V‖ ^ 2 := by
  conv_lhs => rw [← fromRows_topFactor_bottomFactor V]
  rw [norm_fromRows_sq, Matrix.frobenius_norm_transpose]

/-- Submultiplicativity bound `‖B * A‖_F ≤ ‖B‖_F * ‖A‖_F`. -/
theorem norm_loraProduct_le_mul (V : Matrix (m ⊕ n) r ℝ) :
    ‖loraProduct V‖ ≤ ‖topFactor V‖ * ‖bottomFactor V‖ :=
  Matrix.frobenius_norm_mul (topFactor V) (bottomFactor V)

/-- Quadratic factor bound `‖B * A‖_F ≤ (1 / 2) * ‖V‖_F^2`. -/
theorem norm_loraProduct_le_half_norm_sq (V : Matrix (m ⊕ n) r ℝ) :
    ‖loraProduct V‖ ≤ 1 / 2 * ‖V‖ ^ 2 := by
  have hmul := norm_loraProduct_le_mul V
  have hsq := norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq V
  nlinarith [sq_nonneg (‖topFactor V‖ - ‖bottomFactor V‖)]

/-- Fréchet derivative chain rule for the factorized LoRA objective `J(V) = f(B * A)`. -/
theorem hasFDerivAt_loraObj {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (V : Matrix (m ⊕ n) r ℝ) :
    HasFDerivAt (loraObj f) (frobDualCLM (loraGrad gradF V)) V := by
  have hcomp := (hasFDerivAt_frobDual_of_hasLipschitzGrad hf (loraProduct V)).comp V
    (hasFDerivAt_loraProduct V)
  refine hcomp.congr_fderiv ?_
  ext H
  exact inner_product_variation (gradF (loraProduct V)) V H

/-- Squared Frobenius norm decomposition of the factor gradient `∇ J(V)`. -/
theorem norm_loraGrad_sq_eq (gradF : Matrix m n ℝ → Matrix m n ℝ) (V : Matrix (m ⊕ n) r ℝ) :
    ‖loraGrad gradF V‖ ^ 2 =
      ‖gradF (loraProduct V) * (bottomFactor V)ᵀ‖ ^ 2 +
        ‖(topFactor V)ᵀ * gradF (loraProduct V)‖ ^ 2 := by
  rw [loraGrad_def, norm_fromRows_sq]
  have htr :
      ‖((gradF (loraProduct V))ᵀ * topFactor V)ᵀ‖ =
        ‖(gradF (loraProduct V))ᵀ * topFactor V‖ :=
    Matrix.frobenius_norm_transpose _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
  rw [← htr]

/-- Characterization of `ε`-first-order stationarity via squared block norms for `0 ≤ ε`. -/
theorem isFirstOrderStationary_sq_iff {gradF : Matrix m n ℝ → Matrix m n ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (V : Matrix (m ⊕ n) r ℝ) :
    IsFirstOrderStationary gradF ε V ↔
      ‖gradF (loraProduct V) * (bottomFactor V)ᵀ‖ ^ 2 +
        ‖(topFactor V)ᵀ * gradF (loraProduct V)‖ ^ 2 ≤ ε ^ 2 := by
  rw [isFirstOrderStationary_iff, ← norm_loraGrad_sq_eq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (loraGrad gradF V)],
    fun h ↦ le_of_sq_le_sq h hε⟩

/-- Frobenius norm bound `‖∇ J(V)‖_F ≤ ‖∇ f(BA)‖_F * ‖V‖_F`. -/
theorem norm_loraGrad_le_norm_gradF_mul_norm (gradF : Matrix m n ℝ → Matrix m n ℝ)
    (V : Matrix (m ⊕ n) r ℝ) :
    ‖loraGrad gradF V‖ ≤ ‖gradF (loraProduct V)‖ * ‖V‖ := by
  rw [mul_comm]
  exact norm_liftFactorGradLM_le V (gradF (loraProduct V))

/-- Local Lipschitz bound `‖BA - B̃Ã‖_F ≤ max ‖U‖_F ‖V‖_F * ‖V - U‖_F` for the bilinear product. -/
theorem norm_loraProduct_sub_le (U V : Matrix (m ⊕ n) r ℝ) :
    ‖loraProduct V - loraProduct U‖ ≤ max ‖U‖ ‖V‖ * ‖V - U‖ := by
  have hid :
      loraProduct V - loraProduct U =
        (1 / 2 : ℝ) •
          ((topFactor V - topFactor U) * (bottomFactor V + bottomFactor U) +
            (topFactor V + topFactor U) * (bottomFactor V - bottomFactor U)) := by
    ext i j
    simp only [loraProduct_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htri :
      ‖loraProduct V - loraProduct U‖ ≤
        1 / 2 *
          (‖topFactor V - topFactor U‖ * ‖bottomFactor V + bottomFactor U‖ +
            ‖topFactor V + topFactor U‖ * ‖bottomFactor V - bottomFactor U‖) := by
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
      (Matrix.frobenius_norm_mul _ _))
  have hcs :
      ‖topFactor V - topFactor U‖ * ‖bottomFactor V + bottomFactor U‖ +
        ‖topFactor V + topFactor U‖ * ‖bottomFactor V - bottomFactor U‖ ≤
      ‖V - U‖ * ‖V + U‖ := by
    have hdiff :
        ‖V - U‖ ^ 2 = ‖topFactor V - topFactor U‖ ^ 2 + ‖bottomFactor V - bottomFactor U‖ ^ 2 := by
      simpa using norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq (V - U)
    have hsum :
        ‖V + U‖ ^ 2 = ‖topFactor V + topFactor U‖ ^ 2 + ‖bottomFactor V + bottomFactor U‖ ^ 2 := by
      simpa using norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq (V + U)
    have hsq :
        (‖topFactor V - topFactor U‖ * ‖bottomFactor V + bottomFactor U‖ +
          ‖topFactor V + topFactor U‖ * ‖bottomFactor V - bottomFactor U‖) ^ 2 ≤
        (‖V - U‖ * ‖V + U‖) ^ 2 := by
      rw [mul_pow, hdiff, hsum]
      nlinarith [sq_nonneg (‖topFactor V - topFactor U‖ * ‖topFactor V + topFactor U‖ -
        ‖bottomFactor V - bottomFactor U‖ * ‖bottomFactor V + bottomFactor U‖)]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hVU : ‖V + U‖ ≤ 2 * max ‖U‖ ‖V‖ := by
    have h1 := norm_add_le V U
    have h2 : ‖U‖ ≤ max ‖U‖ ‖V‖ := le_max_left _ _
    have h3 : ‖V‖ ≤ max ‖U‖ ‖V‖ := le_max_right _ _
    linarith
  calc
    ‖loraProduct V - loraProduct U‖
      ≤ 1 / 2 * (‖V - U‖ * ‖V + U‖) := by linarith
    _ ≤ 1 / 2 * (‖V - U‖ * (2 * max ‖U‖ ‖V‖)) := by gcongr
    _ = max ‖U‖ ‖V‖ * ‖V - U‖ := by ring

/-- Local Lipschitz continuity of `∇ J` on the closed Frobenius ball `{W | ‖W‖ ≤ R}`. -/
theorem norm_loraGrad_sub_le_on_closedBall {ρ R : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    {U V : Matrix (m ⊕ n) r ℝ} (hU : ‖U‖ ≤ R) (hV : ‖V‖ ≤ R) :
    ‖loraGrad gradF V - loraGrad gradF U‖ ≤ (‖gradF 0‖ + 3 * ρ * R ^ 2 / 2) * ‖V - U‖ := by
  have hR : 0 ≤ R := (norm_nonneg U).trans hU
  have hsplit :
      loraGrad gradF V - loraGrad gradF U =
        liftFactorGradCLM V (gradF (loraProduct V) - gradF (loraProduct U)) +
          liftFactorGradCLM (V - U) (gradF (loraProduct U)) := by
    ext (i | j) k <;>
      simp [loraGrad_def, liftFactorGradCLM_apply, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.transpose_sub]
  have hgradU : ‖gradF (loraProduct U)‖ ≤ ‖gradF 0‖ + ρ * R ^ 2 / 2 := by
    have h1 : ‖gradF (loraProduct U)‖ ≤ ‖gradF 0‖ + ‖gradF (loraProduct U) - gradF 0‖ := by
      simpa using norm_add_le (gradF 0) (gradF (loraProduct U) - gradF 0)
    have h2 : ‖gradF (loraProduct U) - gradF 0‖ ≤ ρ * ‖loraProduct U‖ := by
      simpa using hf.lipschitz (loraProduct U) 0
    have h3 : ‖loraProduct U‖ ≤ 1 / 2 * R ^ 2 :=
      (norm_loraProduct_le_half_norm_sq U).trans (by gcongr)
    nlinarith [hf.nonneg]
  have hprod : ‖loraProduct V - loraProduct U‖ ≤ R * ‖V - U‖ :=
    (norm_loraProduct_sub_le U V).trans (mul_le_mul_of_nonneg_right (max_le hU hV) (norm_nonneg _))
  have hterm1 :
      ‖liftFactorGradCLM V (gradF (loraProduct V) - gradF (loraProduct U))‖ ≤
        ρ * R ^ 2 * ‖V - U‖ := by
    calc
      ‖liftFactorGradCLM V (gradF (loraProduct V) - gradF (loraProduct U))‖
        ≤ ‖V‖ * ‖gradF (loraProduct V) - gradF (loraProduct U)‖ :=
          norm_liftFactorGradLM_le _ _
      _ ≤ R * (ρ * (R * ‖V - U‖)) := by
          gcongr
          exact (hf.lipschitz (loraProduct V) (loraProduct U)).trans
            (mul_le_mul_of_nonneg_left hprod hf.nonneg)
      _ = ρ * R ^ 2 * ‖V - U‖ := by ring
  have hterm2 :
      ‖liftFactorGradCLM (V - U) (gradF (loraProduct U))‖ ≤
        (‖gradF 0‖ + ρ * R ^ 2 / 2) * ‖V - U‖ := by
    calc
      ‖liftFactorGradCLM (V - U) (gradF (loraProduct U))‖
        ≤ ‖V - U‖ * ‖gradF (loraProduct U)‖ := norm_liftFactorGradLM_le _ _
      _ ≤ ‖V - U‖ * (‖gradF 0‖ + ρ * R ^ 2 / 2) := by gcongr
      _ = (‖gradF 0‖ + ρ * R ^ 2 / 2) * ‖V - U‖ := by ring
  calc
    ‖loraGrad gradF V - loraGrad gradF U‖
      ≤ ‖liftFactorGradCLM V (gradF (loraProduct V) - gradF (loraProduct U))‖ +
          ‖liftFactorGradCLM (V - U) (gradF (loraProduct U))‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ ρ * R ^ 2 * ‖V - U‖ + (‖gradF 0‖ + ρ * R ^ 2 / 2) * ‖V - U‖ :=
        add_le_add hterm1 hterm2
    _ = (‖gradF 0‖ + 3 * ρ * R ^ 2 / 2) * ‖V - U‖ := by ring

private lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ l ∈ s, Continuous (f l)) :
    Continuous (fun x ↦ ∑ l ∈ s, f l x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (hf l (Finset.mem_insert_self l s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Local quadratic descent inequality for `J` on the closed Frobenius ball `{W | ‖W‖ ≤ R}`. -/
theorem loraObj_le_add_inner_add_div_norm_sq_on_closedBall {ρ R : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    {U V : Matrix (m ⊕ n) r ℝ} (hU : ‖U‖ ≤ R) (hV : ‖V‖ ≤ R) :
    loraObj f V ≤
      loraObj f U + ⟪loraGrad gradF U, V - U⟫_ℝ +
        (‖gradF 0‖ + 3 * ρ * R ^ 2 / 2) / 2 * ‖V - U‖ ^ 2 := by
  let L := ‖gradF 0‖ + 3 * ρ * R ^ 2 / 2
  let γ : ℝ → Matrix (m ⊕ n) r ℝ := fun t ↦ U + t • (V - U)
  let φ : ℝ → ℝ := fun t ↦ loraObj f (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪loraGrad gradF (γ t), V - U⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have hγ : HasDerivAt γ (V - U) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ U + s • (V - U)) (0 + (1 : ℝ) • (V - U)) t :=
        (hasDerivAt_const t U).add ((hasDerivAt_id t).smul_const (V - U))
      simpa [γ] using h1
    have hcomp := (hasFDerivAt_loraObj (m := m) (n := n) (r := r) hf (γ t)).comp_hasDerivAt t hγ
    exact hasDerivAt_iff_isLittleO.mpr (HasDerivAt.isLittleO hcomp)
  have hcont_grad : Continuous (loraGrad (r := r) gradF) := by
    have hprod_cont : Continuous (loraProduct : Matrix (m ⊕ n) r ℝ → Matrix m n ℝ) :=
      continuous_iff_continuousAt.mpr fun W ↦ (hasFDerivAt_loraProduct W).continuousAt
    have hgf : Continuous fun W : Matrix (m ⊕ n) r ℝ ↦ gradF (loraProduct W) :=
      hf.continuous_grad.comp hprod_cont
    refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    rcases i with i | j
    · simp only [loraGrad_def, Matrix.fromRows_apply_inl, Matrix.mul_apply, Matrix.transpose_apply]
      refine continuous_finset_sum Finset.univ
        (f := fun l W ↦ gradF (loraProduct W) i l * bottomFactor W k l) fun l _ ↦
          Continuous.mul ?_ ?_
      · exact ((continuous_apply l).comp ((continuous_apply i).comp hgf))
      · exact (continuous_apply k).comp (continuous_apply (Sum.inr l))
    · simp only [loraGrad_def, Matrix.fromRows_apply_inr, Matrix.mul_apply, Matrix.transpose_apply]
      refine continuous_finset_sum Finset.univ
        (f := fun l W ↦ gradF (loraProduct W) l j * topFactor W l k) fun l _ ↦
          Continuous.mul ?_ ?_
      · exact ((continuous_apply j).comp ((continuous_apply l).comp hgf))
      · exact (continuous_apply k).comp (continuous_apply (Sum.inl l))
  have hint : IntervalIntegrable φ' volume 0 1 := by
    have hφ'cont : Continuous φ' :=
      (hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const
    exact hφ'cont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hbound :
      ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ ⟪loraGrad gradF U, V - U⟫_ℝ + L * ‖V - U‖ ^ 2 * t := by
    intro t ht
    have hγt : ‖γ t‖ ≤ R := by
      have heq : γ t = (1 - t) • U + t • V := by
        simp only [γ, sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      calc
        ‖(1 - t) • U + t • V‖ ≤ ‖(1 - t) • U‖ + ‖t • V‖ := norm_add_le _ _
        _ = (1 - t) * ‖U‖ + t * ‖V‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
            Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * R + t * R :=
          add_le_add (mul_le_mul_of_nonneg_left hU (sub_nonneg.2 ht.2))
            (mul_le_mul_of_nonneg_left hV ht.1)
        _ = R := by ring
    have hdiff : φ' t - ⟪loraGrad gradF U, V - U⟫_ℝ ≤ L * ‖V - U‖ ^ 2 * t := by
      calc
        φ' t - ⟪loraGrad gradF U, V - U⟫_ℝ
          = ⟪loraGrad gradF (γ t) - loraGrad gradF U, V - U⟫_ℝ := by
            simp only [φ', inner_sub_left]
        _ ≤ ‖loraGrad gradF (γ t) - loraGrad gradF U‖ * ‖V - U‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖γ t - U‖) * ‖V - U‖ := by
            gcongr
            exact norm_loraGrad_sub_le_on_closedBall hf hU hγt
        _ = L * ‖V - U‖ ^ 2 * t := by
            have hγU : ‖γ t - U‖ = t * ‖V - U‖ := by
              simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
            rw [hγU]
            ring
    linarith
  have hint_ub :
      (∫ t in (0 : ℝ)..1, φ' t) ≤
        ∫ t in (0 : ℝ)..1, (⟪loraGrad gradF U, V - U⟫_ℝ + L * ‖V - U‖ ^ 2 * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint ?_ hbound
    exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_t : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t * t / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ by
        convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2 using 1
        · ext x
          simp
        · simp)
      (continuous_id.intervalIntegrable 0 1)
    linarith
  have hrhs :
      (∫ t in (0 : ℝ)..1, (⟪loraGrad gradF U, V - U⟫_ℝ + L * ‖V - U‖ ^ 2 * t)) =
        ⟪loraGrad gradF U, V - U⟫_ℝ + L / 2 * ‖V - U‖ ^ 2 := by
    rw [intervalIntegral.integral_add
        (f := fun _ : ℝ ↦ ⟪loraGrad gradF U, V - U⟫_ℝ)
        (g := fun t : ℝ ↦ L * ‖V - U‖ ^ 2 * t)
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_t]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hφ1 : φ 1 = loraObj f V := by simp [φ, γ]
  have hφ0 : φ 0 = loraObj f U := by simp [φ, γ]
  dsimp only [L] at hrhs
  linarith

end FactorGeometry

/-! ### Appendix B: Modified descent lemma, one-step LoRA-GD decrease, and gradient bound -/

section AuxiliaryLemmas

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Modified fourth-order descent lemma for the factorized LoRA objective
`J(V + U)` under `ρ`-smoothness of `f`. -/
theorem loraObj_add_le_modified_descent {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (V U : Matrix (m ⊕ n) r ℝ) :
    loraObj f (V + U) ≤
      loraObj f V + ⟪loraGrad gradF V, U⟫_ℝ +
        Real.sqrt 2 * ρ * ‖U‖ ^ 2 * ‖V‖ ^ 2 +
        Real.sqrt 2 * ρ * ‖U‖ ^ 3 * ‖V‖ +
        Real.sqrt 2 * ρ / 4 * ‖U‖ ^ 4 +
        ‖gradF (loraProduct V)‖ * ‖U‖ ^ 2 := by
  let D := loraProduct (V + U) - loraProduct V
  have hD :
      D =
        (topFactor V * bottomFactor U + topFactor U * bottomFactor V) +
          topFactor U * bottomFactor U := by
    simp only [D, loraProduct_def, topFactor_add, bottomFactor_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hquad :
      loraObj f (V + U) ≤
        loraObj f V + ⟪gradF (loraProduct V), D⟫_ℝ + ρ / 2 * ‖D‖ ^ 2 :=
    hf.apply_le_add_inner_add_div_norm_sq (loraProduct V) (loraProduct (V + U))
  have hlin :
      ⟪gradF (loraProduct V), D⟫_ℝ ≤
        ⟪loraGrad gradF V, U⟫_ℝ + ‖gradF (loraProduct V)‖ * ‖U‖ ^ 2 := by
    rw [hD, inner_add_right, inner_product_variation]
    have hcross :
        ⟪gradF (loraProduct V), topFactor U * bottomFactor U⟫_ℝ ≤
          ‖gradF (loraProduct V)‖ * ‖U‖ ^ 2 := by
      calc
        ⟪gradF (loraProduct V), topFactor U * bottomFactor U⟫_ℝ
          ≤ ‖gradF (loraProduct V)‖ * ‖topFactor U * bottomFactor U‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖gradF (loraProduct V)‖ * (1 / 2 * ‖U‖ ^ 2) := by
            gcongr
            exact norm_loraProduct_le_half_norm_sq U
        _ ≤ ‖gradF (loraProduct V)‖ * ‖U‖ ^ 2 := by
            nlinarith [norm_nonneg (gradF (loraProduct V)), sq_nonneg ‖U‖]
    change ⟪loraGrad gradF V, U⟫_ℝ + ⟪gradF (loraProduct V), topFactor U * bottomFactor U⟫_ℝ ≤ _
    linarith
  have hDnorm : ‖D‖ ≤ ‖V‖ * ‖U‖ + 1 / 2 * ‖U‖ ^ 2 := by
    have hfirst : ‖topFactor V * bottomFactor U + topFactor U * bottomFactor V‖ ≤ ‖V‖ * ‖U‖ := by
      have htri := (norm_add_le _ _).trans (add_le_add
        (Matrix.frobenius_norm_mul (topFactor V) (bottomFactor U))
        (Matrix.frobenius_norm_mul (topFactor U) (bottomFactor V)))
      have hsq :
          (‖topFactor V‖ * ‖bottomFactor U‖ + ‖topFactor U‖ * ‖bottomFactor V‖) ^ 2 ≤
            (‖V‖ * ‖U‖) ^ 2 := by
        rw [mul_pow, norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq V,
          norm_sq_eq_norm_topFactor_sq_add_norm_bottomFactor_sq U]
        nlinarith [sq_nonneg (‖topFactor V‖ * ‖topFactor U‖ -
          ‖bottomFactor V‖ * ‖bottomFactor U‖)]
      exact htri.trans (le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg V) (norm_nonneg U)))
    rw [hD]
    exact (norm_add_le _ _).trans (add_le_add hfirst (norm_loraProduct_le_half_norm_sq U))
  have hDsq :
      ρ / 2 * ‖D‖ ^ 2 ≤
        Real.sqrt 2 * ρ * ‖U‖ ^ 2 * ‖V‖ ^ 2 +
          Real.sqrt 2 * ρ * ‖U‖ ^ 3 * ‖V‖ +
          Real.sqrt 2 * ρ / 4 * ‖U‖ ^ 4 := by
    have hsq1 : ‖D‖ ^ 2 ≤ (‖V‖ * ‖U‖ + 1 / 2 * ‖U‖ ^ 2) ^ 2 := by
      nlinarith [norm_nonneg D, norm_nonneg V, norm_nonneg U]
    have hρ : 0 ≤ ρ := hf.nonneg
    have hsq2 : ρ / 2 * ‖D‖ ^ 2 ≤ ρ / 2 * (‖V‖ * ‖U‖ + 1 / 2 * ‖U‖ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq1 (div_nonneg hρ (by norm_num))
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hc1 : ρ / 2 ≤ Real.sqrt 2 * ρ := by nlinarith
    have hc2 : ρ / 8 ≤ Real.sqrt 2 * ρ / 4 := by nlinarith
    have ht1 : ρ / 2 * (‖U‖ ^ 2 * ‖V‖ ^ 2) ≤ Real.sqrt 2 * ρ * ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hc1 (mul_nonneg (sq_nonneg ‖U‖) (sq_nonneg ‖V‖))
    have ht2 : ρ / 2 * (‖U‖ ^ 3 * ‖V‖) ≤ Real.sqrt 2 * ρ * ‖U‖ ^ 3 * ‖V‖ := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hc1 (mul_nonneg (pow_nonneg (norm_nonneg U) 3) (norm_nonneg V))
    have ht3 : ρ / 8 * ‖U‖ ^ 4 ≤ Real.sqrt 2 * ρ / 4 * ‖U‖ ^ 4 :=
      mul_le_mul_of_nonneg_right hc2 (pow_nonneg (norm_nonneg U) 4)
    have hexp :
        ρ / 2 * (‖V‖ * ‖U‖ + 1 / 2 * ‖U‖ ^ 2) ^ 2 =
          ρ / 2 * (‖U‖ ^ 2 * ‖V‖ ^ 2) + ρ / 2 * (‖U‖ ^ 3 * ‖V‖) + ρ / 8 * ‖U‖ ^ 4 := by ring
    linarith
  linarith

/-- One-step sufficient decrease for LoRA gradient descent under adaptive stepsize control. -/
theorem loraObj_sub_smul_loraGrad_le {ρ η : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (hρ : 1 ≤ ρ) (V : Matrix (m ⊕ n) r ℝ) (hη0 : 0 < η)
    (hη : η ≤ 1 / max 1 (4 * Real.sqrt 2 * ρ * (‖V‖ ^ 2 + ‖gradF (loraProduct V)‖))) :
    loraObj f (V - η • loraGrad gradF V) ≤ loraObj f V - η / 4 * ‖loraGrad gradF V‖ ^ 2 := by
  set G := loraGrad gradF V
  set a := ‖V‖
  set b := ‖gradF (loraProduct V)‖
  set d := a ^ 2 + b
  by_cases hd0 : d = 0
  · have ha0 : a = 0 := by nlinarith [norm_nonneg V, norm_nonneg (gradF (loraProduct V))]
    have hG0 : ‖G‖ = 0 := by
      have hGle := norm_loraGrad_le_norm_gradF_mul_norm gradF V
      change ‖G‖ ≤ b * a at hGle
      rw [ha0, mul_zero] at hGle
      exact le_antisymm hGle (norm_nonneg G)
    have hGeq : G = 0 := norm_eq_zero.1 hG0
    simp [hGeq]
  · have hdpos : 0 < d :=
      lt_of_le_of_ne (by positivity) (Ne.symm hd0)
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hsr : 1 ≤ Real.sqrt 2 * ρ := by nlinarith
    have h4sr : 4 ≤ 4 * Real.sqrt 2 * ρ := by linarith
    have hdenom_pos : 0 < 4 * Real.sqrt 2 * ρ * d := by positivity
    have hη_le : η ≤ 1 / (4 * Real.sqrt 2 * ρ * d) :=
      hη.trans (one_div_le_one_div_of_le hdenom_pos (le_max_right _ _))
    have hη_mul : η * (4 * Real.sqrt 2 * ρ * d) ≤ 1 :=
      (le_div_iff₀ hdenom_pos).1 hη_le
    have hG_le : ‖G‖ ≤ b * a := norm_loraGrad_le_norm_gradF_mul_norm gradF V
    have hstep_eq : V - η • G = V + (-η) • G := by rw [sub_eq_add_neg, neg_smul]
    have hdesc := loraObj_add_le_modified_descent hf V ((-η) • G)
    have hnormU : ‖(-η) • G‖ = η * ‖G‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη0]
    have hinnerU : ⟪G, (-η) • G⟫_ℝ = -η * ‖G‖ ^ 2 := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq]
    have h4d : 4 * (η * d) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h4sr (mul_nonneg hη0.le hdpos.le)
      linarith
    have hηb : η * b ≤ 1 / 4 := by
      have hb_le : b ≤ d := by linarith [sq_nonneg a]
      have hb_mul : η * b ≤ η * d := mul_le_mul_of_nonneg_left hb_le hη0.le
      linarith
    have hηa2 : Real.sqrt 2 * ρ * η * a ^ 2 ≤ 1 / 4 := by
      have ha2_le : a ^ 2 ≤ d := by linarith [norm_nonneg (gradF (loraProduct V))]
      have ha2_mul : η * a ^ 2 ≤ η * d := mul_le_mul_of_nonneg_left ha2_le hη0.le
      have hmul := mul_le_mul_of_nonneg_left ha2_mul (by positivity : 0 ≤ Real.sqrt 2 * ρ)
      linarith
    have h1 : η * (Real.sqrt 2 * ρ * a ^ 2 + b) ≤ 1 / 4 := by
      have hb : b ≤ Real.sqrt 2 * ρ * b := by
        simpa using mul_le_mul_of_nonneg_right hsr (norm_nonneg (gradF (loraProduct V)))
      have hsum_le : Real.sqrt 2 * ρ * a ^ 2 + b ≤ Real.sqrt 2 * ρ * d := by
        have hdist : Real.sqrt 2 * ρ * d = Real.sqrt 2 * ρ * a ^ 2 + Real.sqrt 2 * ρ * b := by
          dsimp [d]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le hη0.le
      linarith
    have h2 : Real.sqrt 2 * ρ * η ^ 2 * ‖G‖ * a ≤ 1 / 16 := by
      have hGa : ‖G‖ * a ≤ b * a ^ 2 := by
        calc
          ‖G‖ * a ≤ (b * a) * a := mul_le_mul_of_nonneg_right hG_le (norm_nonneg V)
          _ = b * a ^ 2 := by ring
      have hprod : (η * b) * (Real.sqrt 2 * ρ * η * a ^ 2) ≤ (1 / 4) * (1 / 4) :=
        mul_le_mul hηb hηa2 (by positivity) (by positivity)
      have hstep1 : Real.sqrt 2 * ρ * η ^ 2 * (‖G‖ * a) ≤
          Real.sqrt 2 * ρ * η ^ 2 * (b * a ^ 2) :=
        mul_le_mul_of_nonneg_left hGa (by positivity)
      linarith
    have h3 : Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2 ≤ 1 / 256 := by
      have hGsq : ‖G‖ ^ 2 ≤ b ^ 2 * a ^ 2 := by
        have hba : ‖G‖ ^ 2 ≤ (b * a) ^ 2 := by
          nlinarith [norm_nonneg G, norm_nonneg (gradF (loraProduct V)), norm_nonneg V]
        linarith [show (b * a) ^ 2 = b ^ 2 * a ^ 2 by ring]
      have hprod1 : (η * b) * (η * b) ≤ (1 / 4) * (1 / 4) :=
        mul_le_mul hηb hηb (by positivity) (by positivity)
      have hprod2 :
          ((η * b) * (η * b)) * (Real.sqrt 2 * ρ * η * a ^ 2) ≤ (1 / 4 * (1 / 4)) * (1 / 4) :=
        mul_le_mul hprod1 hηa2 (by positivity) (by positivity)
      have hstep1 : Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2 ≤
          Real.sqrt 2 * ρ / 4 * η ^ 3 * (b ^ 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hGsq (by positivity)
      linarith
    have hfactor :
        Real.sqrt 2 * ρ * ‖(-η) • G‖ ^ 2 * a ^ 2 +
          Real.sqrt 2 * ρ * ‖(-η) • G‖ ^ 3 * a +
          Real.sqrt 2 * ρ / 4 * ‖(-η) • G‖ ^ 4 +
          b * ‖(-η) • G‖ ^ 2 =
        η * ‖G‖ ^ 2 *
          (η * (Real.sqrt 2 * ρ * a ^ 2 + b) +
            Real.sqrt 2 * ρ * η ^ 2 * ‖G‖ * a +
            Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2) := by
      rw [hnormU]
      ring
    have hsum :
        η * (Real.sqrt 2 * ρ * a ^ 2 + b) +
          Real.sqrt 2 * ρ * η ^ 2 * ‖G‖ * a +
          Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2 ≤
        1 / 4 + 1 / 16 + 1 / 256 := by linarith
    have hprod_le :
        η * ‖G‖ ^ 2 *
          (η * (Real.sqrt 2 * ρ * a ^ 2 + b) +
            Real.sqrt 2 * ρ * η ^ 2 * ‖G‖ * a +
            Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2) ≤
        η * ‖G‖ ^ 2 * (1 / 4 + 1 / 16 + 1 / 256) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [hstep_eq]
    calc
      loraObj f (V + (-η) • G)
        ≤ loraObj f V + ⟪G, (-η) • G⟫_ℝ +
            (Real.sqrt 2 * ρ * ‖(-η) • G‖ ^ 2 * a ^ 2 +
              Real.sqrt 2 * ρ * ‖(-η) • G‖ ^ 3 * a +
              Real.sqrt 2 * ρ / 4 * ‖(-η) • G‖ ^ 4 +
              b * ‖(-η) • G‖ ^ 2) := by linarith
      _ = loraObj f V - η * ‖G‖ ^ 2 +
            η * ‖G‖ ^ 2 *
              (η * (Real.sqrt 2 * ρ * a ^ 2 + b) +
                Real.sqrt 2 * ρ * η ^ 2 * ‖G‖ * a +
                Real.sqrt 2 * ρ / 4 * η ^ 3 * ‖G‖ ^ 2) := by
            rw [hinnerU, hfactor]
            ring
      _ ≤ loraObj f V - η * ‖G‖ ^ 2 + η * ‖G‖ ^ 2 * (1 / 4 + 1 / 16 + 1 / 256) := by
            linarith
      _ ≤ loraObj f V - η / 4 * ‖G‖ ^ 2 := by
            nlinarith [mul_nonneg hη0.le (sq_nonneg ‖G‖)]

/-- Self-bounding gradient inequality `‖∇ f(W)‖_F^2 ≤ 2 ρ (f(W) - f_⋆)` for a `ρ`-smooth
function bounded below by `f_⋆`. -/
theorem norm_grad_sq_le_two_mul_rho_sub {ρ fStar : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (hρ : 1 ≤ ρ) (hmin : ∀ W : Matrix m n ℝ, fStar ≤ f W) (W : Matrix m n ℝ) :
    ‖gradF W‖ ^ 2 ≤ 2 * ρ * (f W - fStar) := by
  have hρpos : 0 < ρ := by linarith
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq W (W - (1 / ρ) • gradF W)
  have hlow := hmin (W - (1 / ρ) • gradF W)
  have hsub : (W - (1 / ρ) • gradF W) - W = (-(1 / ρ)) • gradF W := by
    rw [sub_sub_cancel_left, neg_smul]
  rw [hsub, real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / ρ)] at hdesc
  have hcancel :
      f W + -(1 / ρ) * ‖gradF W‖ ^ 2 + ρ / 2 * (1 / ρ * ‖gradF W‖) ^ 2 =
        f W - 1 / (2 * ρ) * ‖gradF W‖ ^ 2 := by
    field_simp
    ring
  rw [hcancel] at hdesc
  have h1 : 1 / (2 * ρ) * ‖gradF W‖ ^ 2 ≤ f W - fStar := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  have h3 : 2 * ρ * (1 / (2 * ρ) * ‖gradF W‖ ^ 2) = ‖gradF W‖ ^ 2 := by
    field_simp
  linarith

end AuxiliaryLemmas

/-! ### Lemma 2.2 & Proposition 5.1: Stochastic factor-oracle bounds -/

section StochasticOracle

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]
  [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]

private lemma frobDualCLM_single_one_apply {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (a : p) (b : q) (X : Matrix p q ℝ) :
    frobDualCLM (Matrix.single a b (1 : ℝ)) X = X a b := by
  simp only [frobDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hi; simp [hi.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

omit [IsProbabilityMeasure μ₀] in
private lemma integrable_matrix_entry {p q : Type*} [Fintype p] [Fintype q]
    {g : Ξ → Matrix p q ℝ} (hInt : Integrable g μ₀) (a : p) (b : q) :
    Integrable (fun ξ ↦ g ξ a b) μ₀ := by
  classical
  refine ((frobDualCLM (Matrix.single a b (1 : ℝ))).integrable_comp hInt).congr ?_
  exact Filter.Eventually.of_forall fun ξ ↦ frobDualCLM_single_one_apply a b (g ξ)

omit [IsProbabilityMeasure μ₀] in
private lemma integral_matrix_entry {p q : Type*} [Fintype p] [Fintype q]
    {g : Ξ → Matrix p q ℝ} (hInt : Integrable g μ₀) (a : p) (b : q) :
    ∫ ξ, g ξ a b ∂μ₀ = (∫ ξ, g ξ ∂μ₀) a b := by
  classical
  calc
    ∫ ξ, g ξ a b ∂μ₀
      = ∫ ξ, frobDualCLM (Matrix.single a b (1 : ℝ)) (g ξ) ∂μ₀ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
          (frobDualCLM_single_one_apply a b (g ξ)).symm)
    _ = frobDualCLM (Matrix.single a b (1 : ℝ)) (∫ ξ, g ξ ∂μ₀) :=
        (frobDualCLM (Matrix.single a b (1 : ℝ))).integral_comp_comm hInt
    _ = (∫ ξ, g ξ ∂μ₀) a b :=
        frobDualCLM_single_one_apply a b _

private lemma integrable_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

omit [IsProbabilityMeasure μ₀] in
/-- Unbiasedness of the stochastic factor gradient `G(V; ξ)` (`Lemma 2.2`, first claim). -/
theorem integral_factorStochGrad_eq {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} (V : Matrix (m ⊕ n) r ℝ)
    (hInt : Integrable (gradStoch (loraProduct V)) μ₀)
    (hUnb : ∫ ξ, gradStoch (loraProduct V) ξ ∂μ₀ = gradF (loraProduct V)) :
    Integrable (factorStochGrad gradStoch V) μ₀ ∧
      ∫ ξ, factorStochGrad gradStoch V ξ ∂μ₀ = loraGrad gradF V := by
  have heq :
      factorStochGrad gradStoch V = fun ξ ↦ liftFactorGradCLM V (gradStoch (loraProduct V) ξ) :=
    rfl
  have hIntF : Integrable (factorStochGrad gradStoch V) μ₀ := by
    rw [heq]
    exact (liftFactorGradCLM V).integrable_comp hInt
  have hEntry : ∀ a b, ∫ ξ, gradStoch (loraProduct V) ξ a b ∂μ₀ = gradF (loraProduct V) a b := by
    intro a b
    rw [integral_matrix_entry μ₀ hInt a b, hUnb]
  refine ⟨hIntF, ?_⟩
  ext (i | j) k
  · rw [← integral_matrix_entry μ₀ hIntF (Sum.inl i) k]
    have hsum :
        (fun ξ ↦ factorStochGrad gradStoch V ξ (Sum.inl i) k) =
          fun ξ ↦ ∑ l, gradStoch (loraProduct V) ξ i l * bottomFactor V k l := by
      ext ξ
      simp [factorStochGrad_def, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, integral_finset_sum _ fun l _ ↦
      (integrable_matrix_entry μ₀ hInt i l).mul_const _]
    simp only [loraGrad_def, Matrix.fromRows_apply_inl, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, hEntry i l]
  · rw [← integral_matrix_entry μ₀ hIntF (Sum.inr j) k]
    have hsum :
        (fun ξ ↦ factorStochGrad gradStoch V ξ (Sum.inr j) k) =
          fun ξ ↦ ∑ l, gradStoch (loraProduct V) ξ l j * topFactor V l k := by
      ext ξ
      simp [factorStochGrad_def, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, integral_finset_sum _ fun l _ ↦
      (integrable_matrix_entry μ₀ hInt l j).mul_const _]
    simp only [loraGrad_def, Matrix.fromRows_apply_inr, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, hEntry l j, mul_comm]

omit [IsProbabilityMeasure μ₀] in
/-- Factor-norm-scaled variance bound `𝔼_ξ ‖G(V; ξ) - ∇ J(V)‖_F^2 ≤ σ^2 ‖V‖_F^2`
(`Lemma 2.2`, second claim). -/
theorem integral_norm_factorStochGrad_sub_sq_le {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} {σ : ℝ} (V : Matrix (m ⊕ n) r ℝ)
    (hInt : Integrable (gradStoch (loraProduct V)) μ₀)
    (hIntSq : Integrable (fun ξ ↦ ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ ^ 2) μ₀)
    (hVar : ∫ ξ, ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    Integrable (fun ξ ↦ ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2) μ₀ ∧
      ∫ ξ, ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2 ∂μ₀ ≤ σ ^ 2 * ‖V‖ ^ 2 := by
  have hdiff :
      ∀ ξ, factorStochGrad gradStoch V ξ - loraGrad gradF V =
        liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradF (loraProduct V)) := fun ξ ↦ by
    ext (i | j) k <;>
      simp [factorStochGrad_def, loraGrad_def, liftFactorGradCLM_apply,
        Matrix.sub_mul, Matrix.transpose_sub]
  have haesm :
      AEStronglyMeasurable
        (fun ξ ↦ ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2) μ₀ := by
    have h1 : AEStronglyMeasurable (factorStochGrad gradStoch V) μ₀ :=
      (liftFactorGradCLM V).continuous.comp_aestronglyMeasurable hInt.aestronglyMeasurable
    exact ((continuous_norm.pow 2).comp
      (continuous_id.sub continuous_const)).comp_aestronglyMeasurable h1
  have hpt :
      ∀ ξ, ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2 ≤
        ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ ^ 2 := by
    intro ξ
    rw [hdiff ξ]
    have hle :
        ‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradF (loraProduct V))‖ ≤
          ‖V‖ * ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ :=
      norm_liftFactorGradLM_le V (gradStoch (loraProduct V) ξ - gradF (loraProduct V))
    nlinarith [norm_nonneg
        (liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradF (loraProduct V))),
      norm_nonneg V, norm_nonneg (gradStoch (loraProduct V) ξ - gradF (loraProduct V))]
  have hIntLeft :
      Integrable (fun ξ ↦ ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2) μ₀ := by
    refine (hIntSq.const_mul (‖V‖ ^ 2)).mono haesm (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hpt ξ
  refine ⟨hIntLeft, ?_⟩
  calc
    ∫ ξ, ‖factorStochGrad gradStoch V ξ - loraGrad gradF V‖ ^ 2 ∂μ₀
      ≤ ∫ ξ, ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ ^ 2 ∂μ₀ :=
        integral_mono hIntLeft (hIntSq.const_mul (‖V‖ ^ 2)) hpt
    _ = ‖V‖ ^ 2 * ∫ ξ, ‖gradStoch (loraProduct V) ξ - gradF (loraProduct V)‖ ^ 2 ∂μ₀ :=
        integral_const_mul _ _
    _ ≤ ‖V‖ ^ 2 * σ ^ 2 := by gcongr
    _ = σ ^ 2 * ‖V‖ ^ 2 := mul_comm _ _

/-- Unbiasedness and mean-square smoothness of `gradStoch` imply `ℓ`-Lipschitzness of `gradF`. -/
theorem norm_grad_sub_le_of_mss {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {W W' : Matrix m n ℝ}
    (hIntW : Integrable (gradStoch W) μ₀)
    (hIntW' : Integrable (gradStoch W') μ₀)
    (hUnbW : ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hUnbW' : ∫ ξ, gradStoch W' ξ ∂μ₀ = gradF W')
    (hIntSq : Integrable (fun ξ ↦ ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2) μ₀)
    (hMss : ∫ ξ, ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2 ∂μ₀ ≤ ℓ ^ 2 * ‖W - W'‖ ^ 2) :
    ‖gradF W - gradF W'‖ ≤ ℓ * ‖W - W'‖ := by
  have hconv : ConvexOn ℝ univ (fun X : Matrix m n ℝ ↦ ‖X‖ ^ 2) :=
    (convexOn_univ_norm).pow (fun _ _ ↦ norm_nonneg _) 2
  have hjensen := hconv.map_integral_le (continuous_norm.pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) (hIntW.sub hIntW') hIntSq
  have hint_sub : ∫ ξ, (gradStoch W ξ - gradStoch W' ξ) ∂μ₀ = gradF W - gradF W' := by
    rw [integral_sub hIntW hIntW', hUnbW, hUnbW']
  dsimp only [Pi.sub_apply] at hjensen
  rw [hint_sub] at hjensen
  have hsq : ‖gradF W - gradF W'‖ ^ 2 ≤ (ℓ * ‖W - W'‖) ^ 2 := by
    calc
      ‖gradF W - gradF W'‖ ^ 2
        ≤ ∫ ξ, ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2 ∂μ₀ := hjensen
      _ ≤ ℓ ^ 2 * ‖W - W'‖ ^ 2 := hMss
      _ = (ℓ * ‖W - W'‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hℓ (norm_nonneg _))

private lemma integral_norm_sq_le_norm_sq_add_variance
    {g : Ξ → Matrix m n ℝ} {v : Matrix m n ℝ} {σ : ℝ}
    (hInt : Integrable g μ₀)
    (hUnb : ∫ ξ, g ξ ∂μ₀ = v)
    (hIntSq : Integrable (fun ξ ↦ ‖g ξ - v‖ ^ 2) μ₀)
    (hVar : ∫ ξ, ‖g ξ - v‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ₀ ∧ ∫ ξ, ‖g ξ‖ ^ 2 ∂μ₀ ≤ ‖v‖ ^ 2 + σ ^ 2 := by
  have h_id : ∀ ξ, ‖g ξ‖ ^ 2 = ‖g ξ - v‖ ^ 2 + 2 * ⟪g ξ - v, v⟫_ℝ + ‖v‖ ^ 2 := by
    intro ξ
    have heq : g ξ = (g ξ - v) + v := (sub_add_cancel (g ξ) v).symm
    conv_lhs => rw [heq]
    exact norm_add_sq_real (g ξ - v) v
  have hSubInt : Integrable (fun ξ ↦ g ξ - v) μ₀ := hInt.sub (integrable_const v)
  have hL : Integrable (fun ξ ↦ frobDualCLM v (g ξ - v)) μ₀ :=
    (frobDualCLM v).integrable_comp hSubInt
  have hIntInner : Integrable (fun ξ ↦ 2 * ⟪g ξ - v, v⟫_ℝ) μ₀ := by
    refine (hL.const_mul 2).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [frobDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hIntConst : Integrable (fun _ : Ξ ↦ ‖v‖ ^ 2) μ₀ := integrable_const _
  have hIntAll : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ₀ := by
    refine ((hIntSq.add hIntInner).add hIntConst).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact (h_id ξ).symm
  have hEntry : ∀ i j, ∫ ξ, (g ξ i j - v i j) ∂μ₀ = 0 := by
    intro i j
    have h1 := integral_matrix_entry μ₀ hInt i j
    rw [hUnb] at h1
    rw [integral_sub (integrable_matrix_entry μ₀ hInt i j) (integrable_const _), integral_const]
    simp [h1]
  have hInnerZero : ∫ ξ, 2 * ⟪g ξ - v, v⟫_ℝ ∂μ₀ = 0 := by
    have hsum :
        (fun ξ ↦ ⟪g ξ - v, v⟫_ℝ) =
          fun ξ ↦ ∑ i, ∑ j, v i j * (g ξ i j - v i j) := by
      ext ξ
      rw [real_inner_comm, Matrix.frobenius_real_inner_eq_sum_mul]
      rfl
    have hint1 :
        ∫ ξ, ∑ i : m, ∑ j : n, v i j * (g ξ i j - v i j) ∂μ₀ =
          ∑ i : m, ∫ ξ, ∑ j : n, v i j * (g ξ i j - v i j) ∂μ₀ :=
      integral_finset_sum Finset.univ
        (f := fun (i : m) (ξ : Ξ) ↦ ∑ j : n, v i j * (g ξ i j - v i j))
        fun i _ ↦ integrable_finset_sum Finset.univ
          (f := fun (j : n) (ξ : Ξ) ↦ v i j * (g ξ i j - v i j))
          fun j _ ↦ (integrable_matrix_entry μ₀ hSubInt i j).const_mul _
    have hint2 :
        ∀ i : m, ∫ ξ, ∑ j : n, v i j * (g ξ i j - v i j) ∂μ₀ =
          ∑ j : n, ∫ ξ, v i j * (g ξ i j - v i j) ∂μ₀ := fun i ↦
      integral_finset_sum Finset.univ (f := fun (j : n) (ξ : Ξ) ↦ v i j * (g ξ i j - v i j))
        fun j _ ↦ (integrable_matrix_entry μ₀ hSubInt i j).const_mul _
    rw [integral_const_mul, hsum, hint1]
    simp [hint2, integral_const_mul, hEntry]
  refine ⟨hIntAll, ?_⟩
  calc
    ∫ ξ, ‖g ξ‖ ^ 2 ∂μ₀
      = ∫ ξ, ((‖g ξ - v‖ ^ 2 + 2 * ⟪g ξ - v, v⟫_ℝ) + ‖v‖ ^ 2) ∂μ₀ :=
        integral_congr_ae (Filter.Eventually.of_forall h_id)
    _ = (∫ ξ, (‖g ξ - v‖ ^ 2 + 2 * ⟪g ξ - v, v⟫_ℝ) ∂μ₀) +
          ∫ _ : Ξ, ‖v‖ ^ 2 ∂μ₀ :=
        integral_add (hIntSq.add hIntInner) hIntConst
    _ = (∫ ξ, ‖g ξ - v‖ ^ 2 ∂μ₀) + (∫ ξ, 2 * ⟪g ξ - v, v⟫_ℝ ∂μ₀) +
          ∫ _ : Ξ, ‖v‖ ^ 2 ∂μ₀ := by
        rw [integral_add hIntSq hIntInner]
    _ = (∫ ξ, ‖g ξ - v‖ ^ 2 ∂μ₀) + ‖v‖ ^ 2 := by
        rw [hInnerZero, integral_const]
        simp
    _ ≤ σ ^ 2 + ‖v‖ ^ 2 := by linarith
    _ = ‖v‖ ^ 2 + σ ^ 2 := add_comm _ _

/-- Intermediate local mean-square smoothness bound for `G(V; ξ)` (`Proposition 5.1`, first
estimate). -/
theorem integral_norm_factorStochGrad_sub_factorStochGrad_sq_le_intermediate
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} {ℓ σ : ℝ} (hℓ : 0 ≤ ℓ)
    (U V : Matrix (m ⊕ n) r ℝ)
    (hIntV : Integrable (gradStoch (loraProduct V)) μ₀)
    (hIntU : Integrable (gradStoch (loraProduct U)) μ₀)
    (hInt0 : Integrable (gradStoch 0) μ₀)
    (hUnbU : ∫ ξ, gradStoch (loraProduct U) ξ ∂μ₀ = gradF (loraProduct U))
    (hUnb0 : ∫ ξ, gradStoch 0 ξ ∂μ₀ = gradF 0)
    (hIntVarU : Integrable (fun ξ ↦ ‖gradStoch (loraProduct U) ξ - gradF (loraProduct U)‖ ^ 2) μ₀)
    (hVarU : ∫ ξ, ‖gradStoch (loraProduct U) ξ - gradF (loraProduct U)‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hIntMssVU :
      Integrable (fun ξ ↦ ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2) μ₀)
    (hMssVU :
      ∫ ξ, ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀ ≤
        ℓ ^ 2 * ‖loraProduct V - loraProduct U‖ ^ 2)
    (hIntMssU0 : Integrable (fun ξ ↦ ‖gradStoch (loraProduct U) ξ - gradStoch 0 ξ‖ ^ 2) μ₀)
    (hMssU0 :
      ∫ ξ, ‖gradStoch (loraProduct U) ξ - gradStoch 0 ξ‖ ^ 2 ∂μ₀ ≤
        ℓ ^ 2 * ‖loraProduct U - 0‖ ^ 2) :
    ∫ ξ, ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2 ∂μ₀ ≤
      (2 * ℓ ^ 2 * (max ‖U‖ ‖V‖) ^ 4 +
        2 * ((‖gradF 0‖ + ℓ * (max ‖U‖ ‖V‖) ^ 2 / 2) ^ 2 + σ ^ 2)) * ‖V - U‖ ^ 2 := by
  set R := max ‖U‖ ‖V‖
  have hR : 0 ≤ R := le_trans (norm_nonneg U) (le_max_left _ _)
  have hV_le : ‖V‖ ≤ R := le_max_right _ _
  have hU_le : ‖U‖ ≤ R := le_max_left _ _
  have hlipU0 : ‖gradF (loraProduct U) - gradF 0‖ ≤ ℓ * ‖loraProduct U‖ := by
    simpa using norm_grad_sub_le_of_mss μ₀ hℓ hIntU hInt0 hUnbU hUnb0 hIntMssU0 hMssU0
  have hgradU_norm : ‖gradF (loraProduct U)‖ ≤ ‖gradF 0‖ + ℓ * R ^ 2 / 2 := by
    have h1 : ‖gradF (loraProduct U)‖ ≤ ‖gradF 0‖ + ‖gradF (loraProduct U) - gradF 0‖ := by
      simpa using norm_add_le (gradF 0) (gradF (loraProduct U) - gradF 0)
    have h2 : ‖loraProduct U‖ ≤ 1 / 2 * R ^ 2 :=
      (norm_loraProduct_le_half_norm_sq U).trans (by gcongr)
    nlinarith
  obtain ⟨hIntGU2, hGU2_le⟩ :=
    integral_norm_sq_le_norm_sq_add_variance μ₀ hIntU hUnbU hIntVarU hVarU
  have hGU2_R : ∫ ξ, ‖gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀ ≤
      (‖gradF 0‖ + ℓ * R ^ 2 / 2) ^ 2 + σ ^ 2 := by
    have hsq : ‖gradF (loraProduct U)‖ ^ 2 ≤ (‖gradF 0‖ + ℓ * R ^ 2 / 2) ^ 2 := by
      nlinarith [norm_nonneg (gradF (loraProduct U)), norm_nonneg (gradF 0)]
    linarith
  have hsplit :
      ∀ ξ, factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ =
        liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ) +
          liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ) := by
    intro ξ
    ext (i | j) k <;>
      simp [factorStochGrad_def, liftFactorGradCLM_apply, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.transpose_sub]
  have hpt :
      ∀ ξ, ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2 ≤
        2 * ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 +
          2 * ‖V - U‖ ^ 2 * ‖gradStoch (loraProduct U) ξ‖ ^ 2 := by
    intro ξ
    rw [hsplit ξ]
    have h1 :
        ‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ) +
          liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)‖ ^ 2 ≤
        2 * ‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)‖ ^ 2 +
          2 * ‖liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)‖ ^ 2 := by
      have htri := norm_add_le
        (liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ))
        (liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ))
      nlinarith [norm_nonneg
        (liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ) +
          liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)),
        sq_nonneg
          (‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)‖ -
            ‖liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)‖)]
    have h2 :
        ‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)‖ ^ 2 ≤
          ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 := by
      have hle :
          ‖liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)‖ ≤
            ‖V‖ * ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ :=
        norm_liftFactorGradLM_le V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)
      nlinarith [norm_nonneg
        (liftFactorGradCLM V (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)),
        norm_nonneg V,
        norm_nonneg (gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ)]
    have h3 :
        ‖liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)‖ ^ 2 ≤
          ‖V - U‖ ^ 2 * ‖gradStoch (loraProduct U) ξ‖ ^ 2 := by
      have hle :
          ‖liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)‖ ≤
            ‖V - U‖ * ‖gradStoch (loraProduct U) ξ‖ :=
        norm_liftFactorGradLM_le (V - U) (gradStoch (loraProduct U) ξ)
      nlinarith [norm_nonneg (liftFactorGradCLM (V - U) (gradStoch (loraProduct U) ξ)),
        norm_nonneg (V - U), norm_nonneg (gradStoch (loraProduct U) ξ)]
    linarith
  have haesm :
      AEStronglyMeasurable
        (fun ξ ↦ ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2) μ₀ := by
    have hV_aesm : AEStronglyMeasurable (factorStochGrad gradStoch V) μ₀ :=
      (liftFactorGradCLM V).continuous.comp_aestronglyMeasurable hIntV.aestronglyMeasurable
    have hU_aesm : AEStronglyMeasurable (factorStochGrad gradStoch U) μ₀ :=
      (liftFactorGradCLM U).continuous.comp_aestronglyMeasurable hIntU.aestronglyMeasurable
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable (hV_aesm.sub hU_aesm)
  have hIntRhs :
      Integrable
        (fun ξ ↦
          2 * ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 +
            2 * ‖V - U‖ ^ 2 * ‖gradStoch (loraProduct U) ξ‖ ^ 2) μ₀ :=
    (hIntMssVU.const_mul (2 * ‖V‖ ^ 2)).add (hIntGU2.const_mul (2 * ‖V - U‖ ^ 2))
  have hIntLhs :
      Integrable
        (fun ξ ↦ ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2) μ₀ := by
    refine hIntRhs.mono haesm (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hpt ξ
  have hprod_diff : ‖loraProduct V - loraProduct U‖ ^ 2 ≤ R ^ 2 * ‖V - U‖ ^ 2 := by
    have hle := norm_loraProduct_sub_le U V
    change ‖loraProduct V - loraProduct U‖ ≤ R * ‖V - U‖ at hle
    nlinarith [norm_nonneg (loraProduct V - loraProduct U), norm_nonneg (V - U)]
  calc
    ∫ ξ, ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2 ∂μ₀
      ≤ ∫ ξ,
          (2 * ‖V‖ ^ 2 * ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 +
            2 * ‖V - U‖ ^ 2 * ‖gradStoch (loraProduct U) ξ‖ ^ 2) ∂μ₀ :=
        integral_mono hIntLhs hIntRhs hpt
    _ = 2 * ‖V‖ ^ 2 *
          (∫ ξ, ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀) +
        2 * ‖V - U‖ ^ 2 * (∫ ξ, ‖gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀) := by
        rw [integral_add (hIntMssVU.const_mul _) (hIntGU2.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * R ^ 2 * (ℓ ^ 2 * (R ^ 2 * ‖V - U‖ ^ 2)) +
        2 * ‖V - U‖ ^ 2 * ((‖gradF 0‖ + ℓ * R ^ 2 / 2) ^ 2 + σ ^ 2) := by
        have hV2 : ‖V‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg V]
        have hMssBound :
            ∫ ξ, ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀ ≤
              ℓ ^ 2 * (R ^ 2 * ‖V - U‖ ^ 2) :=
          hMssVU.trans (mul_le_mul_of_nonneg_left hprod_diff (sq_nonneg ℓ))
        gcongr
    _ = (2 * ℓ ^ 2 * R ^ 4 + 2 * ((‖gradF 0‖ + ℓ * R ^ 2 / 2) ^ 2 + σ ^ 2)) * ‖V - U‖ ^ 2 := by
        ring

/-- Local mean-square smoothness bound for the stochastic factor gradient `G(V; ξ)`
(`Proposition 5.1`). -/
theorem integral_norm_factorStochGrad_sub_factorStochGrad_sq_le
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} {ℓ σ : ℝ} (hℓ : 0 ≤ ℓ)
    (U V : Matrix (m ⊕ n) r ℝ)
    (hIntV : Integrable (gradStoch (loraProduct V)) μ₀)
    (hIntU : Integrable (gradStoch (loraProduct U)) μ₀)
    (hInt0 : Integrable (gradStoch 0) μ₀)
    (hUnbU : ∫ ξ, gradStoch (loraProduct U) ξ ∂μ₀ = gradF (loraProduct U))
    (hUnb0 : ∫ ξ, gradStoch 0 ξ ∂μ₀ = gradF 0)
    (hIntVarU : Integrable (fun ξ ↦ ‖gradStoch (loraProduct U) ξ - gradF (loraProduct U)‖ ^ 2) μ₀)
    (hVarU : ∫ ξ, ‖gradStoch (loraProduct U) ξ - gradF (loraProduct U)‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hIntMssVU :
      Integrable (fun ξ ↦ ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2) μ₀)
    (hMssVU :
      ∫ ξ, ‖gradStoch (loraProduct V) ξ - gradStoch (loraProduct U) ξ‖ ^ 2 ∂μ₀ ≤
        ℓ ^ 2 * ‖loraProduct V - loraProduct U‖ ^ 2)
    (hIntMssU0 : Integrable (fun ξ ↦ ‖gradStoch (loraProduct U) ξ - gradStoch 0 ξ‖ ^ 2) μ₀)
    (hMssU0 :
      ∫ ξ, ‖gradStoch (loraProduct U) ξ - gradStoch 0 ξ‖ ^ 2 ∂μ₀ ≤
        ℓ ^ 2 * ‖loraProduct U - 0‖ ^ 2) :
    ∫ ξ, ‖factorStochGrad gradStoch V ξ - factorStochGrad gradStoch U ξ‖ ^ 2 ∂μ₀ ≤
      (3 * ℓ ^ 2 * (max ‖U‖ ‖V‖) ^ 4 + 4 * ‖gradF 0‖ ^ 2 + 2 * σ ^ 2) * ‖V - U‖ ^ 2 := by
  have hinterm := integral_norm_factorStochGrad_sub_factorStochGrad_sq_le_intermediate
    μ₀ hℓ U V hIntV hIntU hInt0 hUnbU hUnb0 hIntVarU hVarU hIntMssVU hMssVU hIntMssU0 hMssU0
  set R := max ‖U‖ ‖V‖
  have hcoeff :
      2 * ℓ ^ 2 * R ^ 4 + 2 * ((‖gradF 0‖ + ℓ * R ^ 2 / 2) ^ 2 + σ ^ 2) ≤
        3 * ℓ ^ 2 * R ^ 4 + 4 * ‖gradF 0‖ ^ 2 + 2 * σ ^ 2 := by
    nlinarith [sq_nonneg (‖gradF 0‖ - ℓ * R ^ 2 / 2)]
  exact hinterm.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖V - U‖))

end StochasticOracle

end Papers.arxiv_2607_21975

end
