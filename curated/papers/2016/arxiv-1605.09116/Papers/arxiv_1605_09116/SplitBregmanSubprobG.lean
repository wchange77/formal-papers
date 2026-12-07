module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.SplitBregmanKKT
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Joint Split Bregman Formulation and General Subproblem Solver

Formalization under standard Lean axioms of the joint Split Bregman formulation (Eqs. `(3.14)`,
`(3.14a)`), fixed-point optimality of KKT points, and the general linear-operator $g$-subproblem
solver (Eq. `(3.15a)`) together with its strong convexity, uniqueness, and exact bridge to the 2D
FFT solver (Eq. `(3.21)`) from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image segmentation based on
the hybrid total variation model and the K-means clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.jointSplitBregmanObj`,
  `Papers.arxiv_1605_09116.isJointSplitBregmanFixedPoint_of_isSplitBregmanKKT`: joint Split
  Bregman objective (Eq. `(3.14a)`) and fixed-point optimality of KKT points (Eq. `(3.14)`).
- `Papers.arxiv_1605_09116.generalSubprobGObj`, `Papers.arxiv_1605_09116.generalNormalMat`,
  `Papers.arxiv_1605_09116.generalSubprobGRHS`, `Papers.arxiv_1605_09116.subprobGSolve`,
  `Papers.arxiv_1605_09116.subprobGSolve_eulerLagrange`,
  `Papers.arxiv_1605_09116.isMinOn_subprobGSolve`,
  `Papers.arxiv_1605_09116.subprobGSolve_bccb2D_eq_fftNormalSolve`: general $g$-subproblem
  solver (Eq. `(3.15a)`) and exact equivalence with `fftNormalSolve` on BCCB operators
  (Eq. `(3.21)`).

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.14)`, `(3.14a)`, `(3.15a)`, `(3.21)`,
lines 318–355).

## Formalization notes

See `PeriodicOperators.lean`, `FFTSolver.lean`, and `SplitBregmanKKT.lean` for the data-fidelity
parameter `α > 0` unifying Eqs. `(3.14a)` / `(3.15a)` (`α = 2`) with Eqs. `(3.16a)` / `(3.21)`
(`α = 1`).
-/

public section

namespace Papers.arxiv_1605_09116

open Set
open scoped BigOperators InnerProductSpace Matrix

section PrivateHelpers

private lemma dotProduct_four_combo {κ : Type*} [Fintype κ] (α μ₁ μ₂ μ₃ : ℝ)
    (uA uQ uV uZ h : κ → ℝ) :
    dotProduct (α • uA + μ₁ • uQ - μ₂ • uV + μ₃ • uZ) h =
      α * dotProduct uA h + μ₁ * dotProduct uQ h + μ₂ * dotProduct (-uV) h +
        μ₃ * dotProduct uZ h := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma sum_norm_add_sq_ge {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} (hμ : 0 ≤ μ) (b δ : κ → H) :
    (μ / 2) * (∑ p, ‖b p‖ ^ 2) + μ * (∑ p, ⟪b p, δ p⟫_ℝ) ≤
      (μ / 2) * ∑ p, ‖b p + δ p‖ ^ 2 := by
  have hexp : ∑ p, ‖b p + δ p‖ ^ 2 =
      (∑ p, ‖b p‖ ^ 2) + 2 * (∑ p, ⟪b p, δ p⟫_ℝ) + ∑ p, ‖δ p‖ ^ 2 := by
    simp_rw [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnn : 0 ≤ (μ / 2) * ∑ p, ‖δ p‖ ^ 2 :=
    mul_nonneg (div_nonneg hμ zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [congrArg ((μ / 2) * ·) hexp]

private lemma dataFidelity_quad_ge {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ)
    (f g₀ g : κ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (α / 2) * (∑ p, (f p - (A *ᵥ g₀) p) ^ 2) +
        α * dotProduct (Aᵀ *ᵥ (A *ᵥ g₀ - f)) (g - g₀) ≤
      (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) := by
  set h := g - g₀
  have hdot : dotProduct (Aᵀ *ᵥ (A *ᵥ g₀ - f)) h = ∑ p, ((A *ᵥ g₀) p - f p) * (A *ᵥ h) p := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A,
      Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]; rfl
  have hgh : ∀ p, (A *ᵥ g) p = (A *ᵥ g₀) p + (A *ᵥ h) p := fun p ↦ by
    rw [← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel]
  have hexp : ∑ p, (f p - (A *ᵥ g) p) ^ 2 = ∑ p, (f p - (A *ᵥ g₀) p) ^ 2 +
      2 * dotProduct (Aᵀ *ᵥ (A *ᵥ g₀ - f)) h + ∑ p, ((A *ᵥ h) p) ^ 2 := by
    rw [hdot]; simp_rw [hgh]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : 0 ≤ (α / 2) * ∑ p, ((A *ᵥ h) p) ^ 2 :=
    mul_nonneg (div_nonneg hα zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [congrArg ((α / 2) * ·) hexp]

private lemma sum_weighted_subgrad_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p) (μ : ℝ)
    (u₀ u r b : κ → H)
    (hr : ∀ p, r p ∈ TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (‖x‖ : EReal)) (u₀ p))
    (heq : ∀ p, w p • r p - μ • b p = 0) :
    (∑ p, w p * ‖u₀ p‖) + μ * (∑ p, ⟪b p, u p - u₀ p⟫_ℝ) ≤ ∑ p, w p * ‖u p‖ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hrp : ‖u₀ p‖ + ⟪u p - u₀ p, r p⟫_ℝ ≤ ‖u p‖ :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun x ↦ ‖x‖)).mp (hr p) (u p)
  have hmul := mul_le_mul_of_nonneg_left hrp (hw p)
  have hinn : w p * ⟪u p - u₀ p, r p⟫_ℝ = μ * ⟪b p, u p - u₀ p⟫_ℝ := by
    rw [← real_inner_smul_right, sub_eq_zero.mp (heq p), real_inner_smul_right,
      real_inner_comm]
  linarith

end PrivateHelpers

section JointSplitBregmanScheme

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Extended-real objective of the joint Split Bregman subproblem (Eq. `(3.14a)`) at dual
multipliers `(b, c, d)` evaluated on `(g, q, v, z)`. -/
noncomputable def jointSplitBregmanObj
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
    (α lam γ ι μ₁ μ₂ μ₃ : ℝ) (b : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d g : Fin m × Fin n → ℝ)
    (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) : EReal :=
  discreteSplitObj A f ω α lam γ ι g q v z +
    (((μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 +
      (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 +
      (μ₃ / 2) * ∑ p, (d p + g p - z p) ^ 2 : ℝ) : EReal)

@[simp, grind =] lemma jointSplitBregmanObj_apply
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
    (α lam γ ι μ₁ μ₂ μ₃ : ℝ) (b : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d g : Fin m × Fin n → ℝ)
    (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) :
    jointSplitBregmanObj A f ω α lam γ ι μ₁ μ₂ μ₃ b c d g q v z =
      discreteSplitObj A f ω α lam γ ι g q v z +
        (((μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 +
          (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 +
          (μ₃ / 2) * ∑ p, (d p + g p - z p) ^ 2 : ℝ) : EReal) := by rfl

/-- Every KKT tuple `(gStar, qStar, vStar, zStar, bStar, cStar, dStar)` of Eq. `(3.17)` is a fixed
point of the joint Split Bregman scheme (Eq. `(3.14)`), globally minimizing Eq. `(3.14a)` at
`(bStar, cStar, dStar)` and satisfying dual stationarity Eqs. `(3.17e)`–`(3.17g)`. -/
theorem isJointSplitBregmanFixedPoint_of_isSplitBregmanKKT
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃)
    {gStar zStar dStar : Fin m × Fin n → ℝ}
    {qStar bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)}
    (hkkt : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar) :
    (∀ g q v z,
      jointSplitBregmanObj A f ω α lam γ ι μ₁ μ₂ μ₃
          bStar cStar dStar gStar qStar vStar zStar ≤
        jointSplitBregmanObj A f ω α lam γ ι μ₁ μ₂ μ₃ bStar cStar dStar g q v z) ∧
      bStar = bStar + discreteHess gStar - qStar ∧
      cStar = cStar + discreteGrad gStar - vStar ∧
      dStar = dStar + gStar - zStar := by
  have hgStar_mem : ∀ p, gStar p ∈ Set.Icc 0 ι := hkkt.mem_Icc
  rw [isSplitBregmanKKT_def] at hkkt
  obtain ⟨⟨hq, hv, hz⟩, hnorm, ⟨rStar, hr_sub, hr_eq⟩, ⟨sStar, hs_sub, hs_eq⟩,
    ⟨varpiStar, hvarpi_sub, hvarpi_eq⟩⟩ := hkkt
  refine ⟨fun g q v z ↦ ?_, by simp [hq], by simp [hv], by simp [hz]⟩
  rw [hq] at hr_sub; rw [hv] at hs_sub; rw [hz] at hvarpi_sub; rw [hq, hv, hz]
  simp only [jointSplitBregmanObj_apply, discreteSplitObj_apply]
  rw [boxIndicatorGrid_of_mem hgStar_mem, add_zero]
  by_cases hz_mem : ∀ p, z p ∈ Set.Icc 0 ι
  · rw [boxIndicatorGrid_of_mem hz_mem, add_zero, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    simp only [discreteSplitFiniteObj_apply, add_sub_cancel_right]; set h := g - gStar
    have hquad := dataFidelity_quad_ge A f gStar g hα
    have hq_sub := sum_weighted_subgrad_le
      (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2)) μ₁
      (discreteHess gStar) q rStar bStar hr_sub hr_eq
    have hv_sub := sum_weighted_subgrad_le (fun p ↦ mul_nonneg hγ (hω p).1) μ₂
      (discreteGrad gStar) v sStar cStar hs_sub hs_eq
    simp only [mul_assoc] at hq_sub hv_sub ⊢
    have hz_sub : μ₃ * (∑ p, dStar p * (z p - gStar p)) ≤ 0 := by
      have hw := ((TauCeti.mem_subdifferential_iff (gridDotPairing _)).mp hvarpi_sub).2.2 z
      rwa [boxIndicatorGrid_of_mem hgStar_mem, boxIndicatorGrid_of_mem hz_mem, zero_add,
        EReal.coe_nonpos, gridDotPairing_apply, sub_eq_zero.mp hvarpi_eq, dotProduct_smul,
        smul_eq_mul, dotProduct_comm] at hw
    have hq_pen := sum_norm_add_sq_ge hμ₁ bStar (fun p ↦ discreteHess g p - q p)
    have hv_pen := sum_norm_add_sq_ge hμ₂ cStar (fun p ↦ discreteGrad g p - v p)
    simp_rw [add_sub_assoc]
    have hq_split : ∑ p, ⟪bStar p, discreteHess g p - q p⟫_ℝ =
        dotProduct (discreteDiv2 bStar) h - ∑ p, ⟪bStar p, q p - discreteHess gStar p⟫_ℝ := by
      rw [dotProduct, sum_discreteDiv2_mul_eq_inner_discreteHess, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← inner_sub_right, show h = g - gStar from rfl, discreteHess_sub, Pi.sub_apply]
        congr 1; abel
    have hv_split : ∑ p, ⟪cStar p, discreteGrad g p - v p⟫_ℝ =
        dotProduct (-discreteDiv cStar) h - ∑ p, ⟪cStar p, v p - discreteGrad gStar p⟫_ℝ := by
      rw [dotProduct]
      simp_rw [Pi.neg_apply]
      rw [sum_neg_discreteDiv_mul_eq_inner_discreteGrad, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← inner_sub_right, show h = g - gStar from rfl, discreteGrad_sub, Pi.sub_apply]
        congr 1; abel
    have hz_pen : (μ₃ / 2) * (∑ p, (dStar p) ^ 2) +
        μ₃ * (dotProduct dStar h - ∑ p, dStar p * (z p - gStar p)) ≤
        (μ₃ / 2) * ∑ p, (dStar p + (g p - z p)) ^ 2 := by
      have hexp : ∑ p, (dStar p + (g p - z p)) ^ 2 = (∑ p, (dStar p) ^ 2) +
          2 * (dotProduct dStar h - ∑ p, dStar p * (z p - gStar p)) + ∑ p, (g p - z p) ^ 2 := by
        simp only [dotProduct, h, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnn : 0 ≤ (μ₃ / 2) * ∑ p, (g p - z p) ^ 2 :=
        mul_nonneg (div_nonneg hμ₃ zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [congrArg ((μ₃ / 2) * ·) hexp]
    have hlin0 := dotProduct_four_combo α μ₁ μ₂ μ₃ (Aᵀ *ᵥ (A *ᵥ gStar - f))
      (discreteDiv2 bStar) (discreteDiv cStar) dStar h
    rw [hnorm, zero_dotProduct] at hlin0; rw [hq_split] at hq_pen; rw [hv_split] at hv_pen
    linarith
  · rw [boxIndicatorGrid_of_not_mem hz_mem, EReal.coe_add_top, EReal.top_add_coe]; exact le_top

end JointSplitBregmanScheme

section GeneralSubprobG

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Quadratic objective of the general linear-operator $g$-subproblem (Eq. `(3.15a)`). -/
noncomputable def generalSubprobGObj
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) : ℝ :=
  (α / 2) * ∑ p, (f p - (A *ᵥ g) p) ^ 2 +
    (μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 +
    (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 +
    (μ₃ / 2) * ∑ p, (d p + g p - z p) ^ 2

@[simp, grind =] lemma generalSubprobGObj_apply
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) :
    generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g =
      (α / 2) * ∑ p, (f p - (A *ᵥ g) p) ^ 2 +
        (μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 +
        (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 +
        (μ₃ / 2) * ∑ p, (d p + g p - z p) ^ 2 := by rfl

/-- Normal matrix `α Aᵀ A + μ₁ (∇²)ᵀ ∇² + μ₂ (-div ∇) + μ₃ I` for a general matrix `A`. -/
def generalNormalMat (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  α • (Aᵀ * A) + μ₁ • biharmonicMat m n + μ₂ • laplacianMat m n + μ₃ • 1

lemma generalNormalMat_def (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    generalNormalMat A α μ₁ μ₂ μ₃ =
      α • (Aᵀ * A) + μ₁ • biharmonicMat m n + μ₂ • laplacianMat m n + μ₃ • 1 := by rfl

@[simp] theorem transpose_generalNormalMat
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    (generalNormalMat A α μ₁ μ₂ μ₃)ᵀ = generalNormalMat A α μ₁ μ₂ μ₃ := by
  simp [generalNormalMat_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Right-hand side `α Aᵀ f - μ₁ div²(b - q) + μ₂ div(c - v) - μ₃(d - z)` for general `A`. -/
def generalSubprobGRHS (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    Fin m × Fin n → ℝ :=
  α • (Aᵀ *ᵥ f) - μ₁ • discreteDiv2 (b - q) + μ₂ • discreteDiv (c - v) - μ₃ • (d - z)

lemma generalSubprobGRHS_def (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    generalSubprobGRHS A α μ₁ μ₂ μ₃ f b q c v d z =
      α • (Aᵀ *ᵥ f) - μ₁ • discreteDiv2 (b - q) +
        μ₂ • discreteDiv (c - v) - μ₃ • (d - z) := by rfl

/-- Uniform quadratic coercivity bound `μ₃ ⟨u, u⟩ ≤ ⟨u, generalNormalMat *ᵥ u⟩`. -/
theorem mul_dotProduct_le_generalNormalMat
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) {α μ₁ μ₂ : ℝ} (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) (μ₃ : ℝ) (u : Fin m × Fin n → ℝ) :
    μ₃ * dotProduct u u ≤ dotProduct u (generalNormalMat A α μ₁ μ₂ μ₃ *ᵥ u) := by
  have hA : dotProduct u ((Aᵀ * A) *ᵥ u) = ∑ p, ((A *ᵥ u) p) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hH : dotProduct u (biharmonicMat m n *ᵥ u) = ∑ p, ‖discreteHess u p‖ ^ 2 := by
    rw [← discreteDiv2_discreteHess]; change ∑ p, u p * discreteDiv2 (discreteHess u) p = _
    simp_rw [mul_comm (u _), sum_discreteDiv2_mul_eq_inner_discreteHess,
      real_inner_self_eq_norm_sq]
  have hG : dotProduct u (laplacianMat m n *ᵥ u) = ∑ p, ‖discreteGrad u p‖ ^ 2 := by
    rw [← neg_discreteDiv_discreteGrad]; change ∑ p, u p * (-discreteDiv (discreteGrad u) p) = _
    simp_rw [mul_comm (u _), sum_neg_discreteDiv_mul_eq_inner_discreteGrad,
      real_inner_self_eq_norm_sq]
  simp only [generalNormalMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hA, hH, hG]
  have hA_nn : 0 ≤ α * ∑ p, ((A *ᵥ u) p) ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_nn : 0 ≤ μ₁ * ∑ p, ‖discreteHess u p‖ ^ 2 :=
    mul_nonneg hμ₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hG_nn : 0 ≤ μ₂ * ∑ p, ‖discreteGrad u p‖ ^ 2 :=
    mul_nonneg hμ₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Positive definiteness of `generalNormalMat A α μ₁ μ₂ μ₃` for `0 ≤ α, μ₁, μ₂` and `0 < μ₃`. -/
theorem generalNormalMat_posDef (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) :
    (generalNormalMat A α μ₁ μ₂ μ₃).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_generalNormalMat], fun u hu ↦ ?_⟩
  rw [star_trivial]; obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
  exact lt_of_lt_of_le (mul_pos hμ₃ (Finset.sum_pos' (fun p _ ↦ mul_self_nonneg (u p))
    ⟨p₀, Finset.mem_univ p₀, mul_self_pos.mpr hp₀⟩))
    (mul_dotProduct_le_generalNormalMat A hα hμ₁ hμ₂ μ₃ u)

/-- Injectivity of `(generalNormalMat A α μ₁ μ₂ μ₃).mulVecLin` for `0 ≤ α, μ₁, μ₂` and
`0 < μ₃`. -/
theorem injective_generalNormalMat_mulVecLin
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) :
    Function.Injective (generalNormalMat A α μ₁ μ₂ μ₃).mulVecLin := by
  intro u v huv
  have hle := mul_dotProduct_le_generalNormalMat A hα hμ₁ hμ₂ μ₃ (u - v)
  have hsub : generalNormalMat A α μ₁ μ₂ μ₃ *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact huv
  rw [hsub, dotProduct_zero] at hle
  have hdot : dotProduct (u - v) (u - v) ≤ 0 := nonpos_of_mul_nonpos_right hle hμ₃
  have h0 : ∑ p, (u - v) p * (u - v) p = 0 :=
    le_antisymm hdot (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg ((u - v) p))
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_self_nonneg ((u - v) p)).mp h0
  ext p
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hall p (Finset.mem_univ p)))

/-- Invertibility (`IsUnit det`) of `generalNormalMat A α μ₁ μ₂ μ₃`. -/
theorem isUnit_det_generalNormalMat
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) :
    IsUnit (generalNormalMat A α μ₁ μ₂ μ₃).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (generalNormalMat_posDef A hα hμ₁ hμ₂ hμ₃).isUnit

/-- Exact solver `(generalNormalMat A α μ₁ μ₂ μ₃)⁻¹ *ᵥ generalSubprobGRHS ...` for the general
linear-operator $g$-subproblem (Eq. `(3.15a)`). -/
noncomputable def subprobGSolve (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    Fin m × Fin n → ℝ :=
  (generalNormalMat A α μ₁ μ₂ μ₃)⁻¹ *ᵥ generalSubprobGRHS A α μ₁ μ₂ μ₃ f b q c v d z

lemma subprobGSolve_def (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z =
      (generalNormalMat A α μ₁ μ₂ μ₃)⁻¹ *ᵥ
        generalSubprobGRHS A α μ₁ μ₂ μ₃ f b q c v d z := by rfl

section SubprobGSolveProps
variable (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) {α μ₁ μ₂ μ₃ : ℝ}
  (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃)
  (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
  (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ)

include hα hμ₁ hμ₂ hμ₃ in
/-- `subprobGSolve` solves the normal system `generalNormalMat *ᵥ g = generalSubprobGRHS`. -/
theorem generalNormalMat_mulVec_subprobGSolve :
    generalNormalMat A α μ₁ μ₂ μ₃ *ᵥ subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z =
      generalSubprobGRHS A α μ₁ μ₂ μ₃ f b q c v d z := by
  rw [subprobGSolve_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_generalNormalMat A hα hμ₁ hμ₂ hμ₃),
    Matrix.one_mulVec]

include hα hμ₁ hμ₂ hμ₃ in
/-- Uniqueness characterization of `subprobGSolve` via the normal equation. -/
theorem subprobGSolve_unique (g : Fin m × Fin n → ℝ) :
    generalNormalMat A α μ₁ μ₂ μ₃ *ᵥ g = generalSubprobGRHS A α μ₁ μ₂ μ₃ f b q c v d z ↔
      g = subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z := by
  refine ⟨fun hg ↦ injective_generalNormalMat_mulVecLin A hα hμ₁ hμ₂ hμ₃ ?_,
    fun hg ↦ hg ▸ generalNormalMat_mulVec_subprobGSolve A hα hμ₁ hμ₂ hμ₃ f b q c v d z⟩
  have hsolve := generalNormalMat_mulVec_subprobGSolve A hα hμ₁ hμ₂ hμ₃ f b q c v d z
  simpa using hg.trans hsolve.symm

include hα hμ₁ hμ₂ hμ₃ in
/-- First-order Euler–Lagrange optimality equation `(3.16a)` for `subprobGSolve`. -/
theorem subprobGSolve_eulerLagrange :
    let gNext := subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z
    α • (Aᵀ *ᵥ (A *ᵥ gNext - f)) + μ₁ • discreteDiv2 (discreteHess gNext + b - q) -
      μ₂ • discreteDiv (discreteGrad gNext + c - v) + μ₃ • (gNext + d - z) = 0 := by
  intro gNext
  have hnorm := generalNormalMat_mulVec_subprobGSolve A hα hμ₁ hμ₂ hμ₃ f b q c v d z
  change generalNormalMat A α μ₁ μ₂ μ₃ *ᵥ gNext = _ at hnorm
  have hdiv2 : discreteDiv2 (discreteHess gNext + b - q) =
      biharmonicMat m n *ᵥ gNext + discreteDiv2 (b - q) := by
    rw [add_sub_assoc, discreteDiv2_add, discreteDiv2_discreteHess]
  have hdiv : -discreteDiv (discreteGrad gNext + c - v) =
      laplacianMat m n *ᵥ gNext - discreteDiv (c - v) := by
    rw [add_sub_assoc, discreteDiv_add, neg_add, neg_discreteDiv_discreteGrad,
      ← sub_eq_add_neg]
  ext p; have hp := congrFun hnorm p
  simp only [generalNormalMat_def, generalSubprobGRHS_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hp
  rw [sub_eq_add_neg (α • _ + _), ← smul_neg, hdiv2, hdiv]
  simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  linarith

include hα hμ₁ hμ₂ hμ₃ in
private lemma generalSubprobGObj_strongConvex (g : Fin m × Fin n → ℝ) :
    let g₀ := subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z
    generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g₀ + (μ₃ / 2) * ∑ p, ((g - g₀) p) ^ 2 ≤
      generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g := by
  intro g₀; set h := g - g₀; have hA := dataFidelity_quad_ge A f g₀ g hα
  have hH : (μ₁ / 2) * (∑ p, ‖b p + discreteHess g₀ p - q p‖ ^ 2) +
      μ₁ * dotProduct (discreteDiv2 (discreteHess g₀ + b - q)) h ≤
      (μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 := by
    have hp := sum_norm_add_sq_ge hμ₁ (fun p ↦ b p + discreteHess g₀ p - q p) (discreteHess h)
    rw [dotProduct, sum_discreteDiv2_mul_eq_inner_discreteHess,
      show (∑ p, ⟪(discreteHess g₀ + b - q) p, discreteHess h p⟫_ℝ) =
        ∑ p, ⟪b p + discreteHess g₀ p - q p, discreteHess h p⟫_ℝ from
      Finset.sum_congr rfl fun p _ ↦ by
        congr 1; simp only [Pi.add_apply, Pi.sub_apply]; abel]
    refine hp.trans_eq (congrArg _ (Finset.sum_congr rfl fun p _ ↦ congrArg (‖·‖ ^ 2) ?_))
    rw [show discreteHess h p = discreteHess g p - discreteHess g₀ p by
      rw [← Pi.sub_apply, ← discreteHess_sub]]; abel
  have hG : (μ₂ / 2) * (∑ p, ‖c p + discreteGrad g₀ p - v p‖ ^ 2) +
      μ₂ * dotProduct (-discreteDiv (discreteGrad g₀ + c - v)) h ≤
      (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 := by
    have hp := sum_norm_add_sq_ge hμ₂ (fun p ↦ c p + discreteGrad g₀ p - v p) (discreteGrad h)
    rw [dotProduct]
    simp_rw [Pi.neg_apply]
    rw [sum_neg_discreteDiv_mul_eq_inner_discreteGrad,
      show (∑ p, ⟪(discreteGrad g₀ + c - v) p, discreteGrad h p⟫_ℝ) =
        ∑ p, ⟪c p + discreteGrad g₀ p - v p, discreteGrad h p⟫_ℝ from
      Finset.sum_congr rfl fun p _ ↦ by
        congr 1; simp only [Pi.add_apply, Pi.sub_apply]; abel]
    refine hp.trans_eq (congrArg _ (Finset.sum_congr rfl fun p _ ↦ congrArg (‖·‖ ^ 2) ?_))
    rw [show discreteGrad h p = discreteGrad g p - discreteGrad g₀ p by
      rw [← Pi.sub_apply, ← discreteGrad_sub]]; abel
  have hI : (μ₃ / 2) * (∑ p, (d p + g₀ p - z p) ^ 2) +
      μ₃ * dotProduct (g₀ + d - z) h + (μ₃ / 2) * (∑ p, (h p) ^ 2) =
      (μ₃ / 2) * ∑ p, (d p + g p - z p) ^ 2 := by
    have hexp : ∑ p, (d p + g p - z p) ^ 2 = (∑ p, (d p + g₀ p - z p) ^ 2) +
        2 * dotProduct (g₀ + d - z) h + ∑ p, (h p) ^ 2 := by
      simp only [dotProduct, h, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]; ring
  have hel := subprobGSolve_eulerLagrange A hα hμ₁ hμ₂ hμ₃ f b q c v d z; dsimp only at hel
  have hlin0 := dotProduct_four_combo α μ₁ μ₂ μ₃ (Aᵀ *ᵥ (A *ᵥ g₀ - f))
    (discreteDiv2 (discreteHess g₀ + b - q))
    (discreteDiv (discreteGrad g₀ + c - v)) (g₀ + d - z) h
  rw [hel, zero_dotProduct] at hlin0; simp only [generalSubprobGObj_apply]; linarith

include hα hμ₁ hμ₂ hμ₃ in
/-- Global optimality of `subprobGSolve` for `generalSubprobGObj` (Eq. `(3.15a)`). -/
theorem isMinOn_subprobGSolve :
    IsMinOn (generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z) Set.univ
      (subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z) := fun g _ ↦ by
  set g₀ := subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z
  change generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g₀ ≤ _
  have hb := generalSubprobGObj_strongConvex A hα hμ₁ hμ₂ hμ₃ f b q c v d z g
  dsimp only at hb
  linarith [mul_nonneg (by positivity : 0 ≤ μ₃ / 2)
    (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg ((g - g₀) p))]

include hα hμ₁ hμ₂ hμ₃ in
/-- Strict uniqueness of `subprobGSolve` as the global minimizer of `generalSubprobGObj`. -/
theorem subprobGSolve_obj_unique (g : Fin m × Fin n → ℝ) :
    let g₀ := subprobGSolve A α μ₁ μ₂ μ₃ f b q c v d z
    generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g ≤
      generalSubprobGObj A α μ₁ μ₂ μ₃ f b q c v d z g₀ ↔ g = g₀ := by
  intro g₀; refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hb := generalSubprobGObj_strongConvex A hα hμ₁ hμ₂ hμ₃ f b q c v d z g
  dsimp only at hb
  have hsum0 : ∑ p : Fin m × Fin n, ((g - g₀) p) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg ((g - g₀) p)).mp hsum0
  ext p; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall p (Finset.mem_univ p)))

end SubprobGSolveProps

/-- Agreement of `generalSubprobGObj` with `hybridSubprobGObj` on 2D BCCB matrices. -/
theorem generalSubprobGObj_bccb2D (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) :
    generalSubprobGObj (Matrix.bccb2D kA) α μ₁ μ₂ μ₃ f b q c v d z g =
      hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g :=
  (hybridSubprobGObj_def kA α μ₁ μ₂ μ₃ f b q c v d z g).symm

/-- Exact equivalence (Eq. `(3.21)`): when `A = Matrix.bccb2D kA`, `subprobGSolve` coincides with
the closed-form 2D FFT solver `fftNormalSolve`. -/
theorem subprobGSolve_bccb2D_eq_fftNormalSolve
    (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    subprobGSolve (Matrix.bccb2D kA) α μ₁ μ₂ μ₃ f b q c v d z =
      fftNormalSolve kA α μ₁ μ₂ μ₃ (hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z) := by
  refine (fftNormalSolve_unique kA hα hμ₁ hμ₂ hμ₃ _ _).mp ?_
  rw [hybridNormalMat_def, ← generalNormalMat_def (Matrix.bccb2D kA) α μ₁ μ₂ μ₃,
    generalNormalMat_mulVec_subprobGSolve (Matrix.bccb2D kA) hα hμ₁ hμ₂ hμ₃,
    hybridSubprobGRHS_def, generalSubprobGRHS_def]

end GeneralSubprobG

end Papers.arxiv_1605_09116
