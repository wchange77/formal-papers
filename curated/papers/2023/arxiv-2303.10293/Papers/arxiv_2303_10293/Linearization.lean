module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.MomentPyramid

/-!
# First-Order Linearization and Convex Subproblem Formulations

Defines the bilinear and trilinear first-order linearization operators $\mathrm{lin}(\cdot, \cdot)$
and $\mathrm{lin}(\cdot, \cdot, \cdot)$, the linearized moment propagation operators
$(\bar{f}, \bar{g}, \bar{h})$, the linearized chance constraints, and the convexified objective
function for Sequential Convex Programming (Section 3.2 and Appendix C).

## Main declarations

- `Papers.arxiv_2303_10293.linBilinear`,
  `Papers.arxiv_2303_10293.linTrilinear`: first-order Taylor linearizations of bilinear and
  trilinear products.
- `Papers.arxiv_2303_10293.meanStepLin`,
  `Papers.arxiv_2303_10293.paramCovStepLin`,
  `Papers.arxiv_2303_10293.stateCovStepLin`,
  `Papers.arxiv_2303_10293.stepStageMomentsLin`: linearized moment propagation maps
  $\bar{f}$, $\bar{h}$, and $\bar{g}$.
- `Papers.arxiv_2303_10293.stateChanceConLin`,
  `Papers.arxiv_2303_10293.inputChanceConLin`,
  `Papers.arxiv_2303_10293.stateChanceCon_le_stateChanceConLin`: linearized chance constraints
  and global Cantelli majorization.
- `Papers.arxiv_2303_10293.convexCost`,
  `Papers.arxiv_2303_10293.convexCostUnsquared`: smooth proximal-regularized and literal
  unsquared convex subproblem objectives, with collapse-at-reference identities.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Section 3.2, Equations (17a)–(17c)
  and Appendix C: `linBilinear`, `linTrilinear`, `meanStepLin`,
  `paramCovStepLin`, `stateCovStepLin`.
- Section 3.2, Equations (18)–(20) and Problem (21):
  `stateChanceConLin`, `inputChanceConLin`, `convexCost`, `convexCostUnsquared`.

## Formalization Notes

See `README.md#formalization-notes` for source discrepancies in Equations (18)–(20), Problem (21),
and Appendix C repaired in `meanStepLin`, `paramCovStepLin`, `stateCovStepLin`, and `convexCost`.
-/

public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2303_10293

/-! ### 1. Bilinear and Trilinear First-Order Linearization Operators -/

/-- First-order linearization $\mathrm{lin}(x, y) = (x - \hat{x})\hat{y} + \hat{x}(y - \hat{y})
+ \hat{x}\hat{y}$ around $(\hat{x}, \hat{y})$. -/
def linBilinear {E₁ E₂ F : Type*} [Sub E₁] [Sub E₂] [Add F]
    (mul : E₁ → E₂ → F) (xHat : E₁) (yHat : E₂) (x : E₁) (y : E₂) : F :=
  mul (x - xHat) yHat + mul xHat (y - yHat) + mul xHat yHat

/-- Definitional unfolding of `linBilinear`. -/
theorem linBilinear_def {E₁ E₂ F : Type*} [Sub E₁] [Sub E₂] [Add F]
    (mul : E₁ → E₂ → F) (xHat : E₁) (yHat : E₂) (x : E₁) (y : E₂) :
    linBilinear mul xHat yHat x y =
      mul (x - xHat) yHat + mul xHat (y - yHat) + mul xHat yHat := by rfl

@[simp, grind =]
theorem linBilinear_self {E₁ E₂ F : Type*} [AddGroup E₁] [AddGroup E₂] [AddMonoid F]
    (mul : E₁ → E₂ → F) (h0l : ∀ y, mul 0 y = 0) (h0r : ∀ x, mul x 0 = 0)
    (xHat : E₁) (yHat : E₂) :
    linBilinear mul xHat yHat xHat yHat = mul xHat yHat := by
  simp [linBilinear_def, h0l, h0r]

/-- First-order linearization $\mathrm{lin}(x, y, z) = (x - \hat{x})\hat{y}\hat{z} +
\hat{x}(y - \hat{y})\hat{z} + \hat{x}\hat{y}(z - \hat{z}) + \hat{x}\hat{y}\hat{z}$ around
$(\hat{x}, \hat{y}, \hat{z})$. -/
def linTrilinear {E₁ E₂ E₃ F : Type*} [Sub E₁] [Sub E₂] [Sub E₃] [Add F]
    (mul₃ : E₁ → E₂ → E₃ → F) (xHat : E₁) (yHat : E₂) (zHat : E₃)
    (x : E₁) (y : E₂) (z : E₃) : F :=
  mul₃ (x - xHat) yHat zHat + mul₃ xHat (y - yHat) zHat +
    mul₃ xHat yHat (z - zHat) + mul₃ xHat yHat zHat

/-- Definitional unfolding of `linTrilinear`. -/
theorem linTrilinear_def {E₁ E₂ E₃ F : Type*} [Sub E₁] [Sub E₂] [Sub E₃] [Add F]
    (mul₃ : E₁ → E₂ → E₃ → F) (xHat : E₁) (yHat : E₂) (zHat : E₃)
    (x : E₁) (y : E₂) (z : E₃) :
    linTrilinear mul₃ xHat yHat zHat x y z =
      mul₃ (x - xHat) yHat zHat + mul₃ xHat (y - yHat) zHat +
        mul₃ xHat yHat (z - zHat) + mul₃ xHat yHat zHat := by rfl

@[simp, grind =]
theorem linTrilinear_self {E₁ E₂ E₃ F : Type*} [AddGroup E₁] [AddGroup E₂] [AddGroup E₃]
    [AddMonoid F] (mul₃ : E₁ → E₂ → E₃ → F)
    (h0₁ : ∀ y z, mul₃ 0 y z = 0) (h0₂ : ∀ x z, mul₃ x 0 z = 0)
    (h0₃ : ∀ x y, mul₃ x y 0 = 0) (xHat : E₁) (yHat : E₂) (zHat : E₃) :
    linTrilinear mul₃ xHat yHat zHat xHat yHat zHat = mul₃ xHat yHat zHat := by
  simp [linTrilinear_def, h0₁, h0₂, h0₃]

/-- When the first factor equals its linearization point, `linBilinear` reduces to the exact
bilinear product in the second factor. -/
theorem linBilinear_self_left {E₁ E₂ F : Type*} [AddGroup E₁] [AddCommGroup E₂] [AddCommGroup F]
    (mul : E₁ → E₂ → F) (h0l : ∀ y, mul 0 y = 0)
    (hadd_r : ∀ x y₁ y₂, mul x (y₁ + y₂) = mul x y₁ + mul x y₂)
    (hneg_r : ∀ x y, mul x (-y) = -mul x y) (xHat : E₁) (yHat y : E₂) :
    linBilinear mul xHat yHat xHat y = mul xHat y := by
  rw [linBilinear_def, sub_self, h0l, zero_add, sub_eq_add_neg, hadd_r, hneg_r,
    neg_add_cancel_right]

/-- When the second factor equals its linearization point, `linBilinear` reduces to the exact
bilinear product in the first factor. -/
theorem linBilinear_self_right {E₁ E₂ F : Type*} [AddCommGroup E₁] [AddGroup E₂] [AddCommGroup F]
    (mul : E₁ → E₂ → F) (h0r : ∀ x, mul x 0 = 0)
    (hadd_l : ∀ x₁ x₂ y, mul (x₁ + x₂) y = mul x₁ y + mul x₂ y)
    (hneg_l : ∀ x y, mul (-x) y = -mul x y) (xHat x : E₁) (yHat : E₂) :
    linBilinear mul xHat yHat x yHat = mul x yHat := by
  rw [linBilinear_def, sub_self, h0r, add_zero, sub_eq_add_neg, hadd_l, hneg_l,
    neg_add_cancel_right]

/-- When the outer two factors match their linearization points, `linTrilinear` reduces to the
exact trilinear product in the middle factor. -/
theorem linTrilinear_self_middle {E₁ E₂ E₃ F : Type*} [AddGroup E₁] [AddCommGroup E₂]
    [AddGroup E₃] [AddCommGroup F] (mul₃ : E₁ → E₂ → E₃ → F)
    (h0₁ : ∀ y z, mul₃ 0 y z = 0) (h0₃ : ∀ x y, mul₃ x y 0 = 0)
    (hadd_m : ∀ x y₁ y₂ z, mul₃ x (y₁ + y₂) z = mul₃ x y₁ z + mul₃ x y₂ z)
    (hneg_m : ∀ x y z, mul₃ x (-y) z = -mul₃ x y z) (xHat : E₁) (yHat y : E₂) (zHat : E₃) :
    linTrilinear mul₃ xHat yHat zHat xHat y zHat = mul₃ xHat y zHat := by
  rw [linTrilinear_def, sub_self, h0₁, zero_add, sub_self, h0₃, add_zero,
    sub_eq_add_neg, hadd_m, hneg_m, neg_add_cancel_right]

/-! ### 2. Linearized Single-Step Moment Equations (Eqs. 17a–17c and Appendix C) -/

/-- Linearized single-step mean propagation map $\bar{f}$ around $(\hat{L}, \hat{\mu})$. -/
def meanStepLin {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (muCurrHat : Fin nx → ℝ) (muExtHat : Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (muCurr : Fin nx → ℝ) (muExt : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) : Fin nx → ℝ :=
  dyn.aBar *ᵥ muCurr + dyn.bBar *ᵥ linBilinear (· *ᵥ ·) LHat muCurrHat L muCurr +
    pMomCurr • (dyn.bBar *ᵥ v) +
    ∑ j' : Fin np, (dyn.aTilde j' *ᵥ muExt j' +
      dyn.bTilde j' *ᵥ linBilinear (· *ᵥ ·) LHat (muExtHat j') L (muExt j') +
      pMomExt j' • (dyn.bTilde j' *ᵥ v))

/-- Definitional unfolding of `meanStepLin`. -/
theorem meanStepLin_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (muCurrHat : Fin nx → ℝ) (muExtHat : Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (muCurr : Fin nx → ℝ) (muExt : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) :
    meanStepLin dyn LHat muCurrHat muExtHat L v muCurr muExt pMomCurr pMomExt =
      dyn.aBar *ᵥ muCurr + dyn.bBar *ᵥ linBilinear (· *ᵥ ·) LHat muCurrHat L muCurr +
        pMomCurr • (dyn.bBar *ᵥ v) +
        ∑ j' : Fin np, (dyn.aTilde j' *ᵥ muExt j' +
          dyn.bTilde j' *ᵥ linBilinear (· *ᵥ ·) LHat (muExtHat j') L (muExt j') +
          pMomExt j' • (dyn.bTilde j' *ᵥ v)) := by rfl

@[simp, grind =]
theorem meanStepLin_self {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (muCurrHat : Fin nx → ℝ) (muExtHat : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) :
    meanStepLin dyn LHat muCurrHat muExtHat LHat v muCurrHat muExtHat pMomCurr pMomExt =
      meanStep dyn LHat v muCurrHat muExtHat pMomCurr pMomExt := by
  rw [meanStepLin_def dyn, meanStep_def dyn]
  simp only [linBilinear_self (· *ᵥ ·) Matrix.zero_mulVec (Matrix.mulVec_zero (α := ℝ)),
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- Linearized single-step state-parameter cross-covariance propagation map $\bar{h}$ around
$(\hat{L}, \hat{\Sigma})$. -/
def paramCovStepLin {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPExtHat : Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPExt : Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) : Fin nx → ℝ :=
  dyn.aBar *ᵥ sigXPCurr + dyn.bBar *ᵥ linBilinear (· *ᵥ ·) LHat sigXPCurrHat L sigXPCurr +
    pCovCurr • (dyn.bBar *ᵥ v) +
    ∑ i' : Fin np, (dyn.aTilde i' *ᵥ sigXPExt i' +
      dyn.bTilde i' *ᵥ linBilinear (· *ᵥ ·) LHat (sigXPExtHat i') L (sigXPExt i') +
      pCovExt i' • (dyn.bTilde i' *ᵥ v))

/-- Definitional unfolding of `paramCovStepLin`. -/
theorem paramCovStepLin_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPExtHat : Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPExt : Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) :
    paramCovStepLin dyn LHat sigXPCurrHat sigXPExtHat L v sigXPCurr sigXPExt pCovCurr pCovExt =
      dyn.aBar *ᵥ sigXPCurr + dyn.bBar *ᵥ linBilinear (· *ᵥ ·) LHat sigXPCurrHat L sigXPCurr +
        pCovCurr • (dyn.bBar *ᵥ v) +
        ∑ i' : Fin np, (dyn.aTilde i' *ᵥ sigXPExt i' +
          dyn.bTilde i' *ᵥ linBilinear (· *ᵥ ·) LHat (sigXPExtHat i') L (sigXPExt i') +
          pCovExt i' • (dyn.bTilde i' *ᵥ v)) := by rfl

@[simp, grind =]
theorem paramCovStepLin_self {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPExtHat : Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) :
    paramCovStepLin dyn LHat sigXPCurrHat sigXPExtHat LHat v sigXPCurrHat sigXPExtHat
        pCovCurr pCovExt =
      paramCovStep dyn LHat v sigXPCurrHat sigXPExtHat pCovCurr pCovExt := by
  rw [paramCovStepLin_def dyn, paramCovStep_def dyn]
  simp only [linBilinear_self (· *ᵥ ·) Matrix.zero_mulVec (Matrix.mulVec_zero (α := ℝ)),
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- Elementary quadratic covariance block for `(A₀ + B₀ L, A₁ + B₁ L, B₀ v, B₁ v)` appearing
in `stateCovStep`. -/
def quadCovBlock {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sig : Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : Fin nx → ℝ) (pCov : ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  let a₀ := A₀ + B₀ * L
  let a₁ := A₁ + B₁ * L
  let u₀ := B₀ *ᵥ v
  let u₁ := B₁ *ᵥ v
  a₀ * sig * a₁ᵀ + a₀ * Matrix.vecMulVec sigXP u₁ +
    Matrix.vecMulVec u₀ sigPX * a₁ᵀ + pCov • Matrix.vecMulVec u₀ u₁

private lemma vecMulVec_mulVec_right {m n r : ℕ} (x : Fin m → ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℝ) :
    Matrix.vecMulVec x (B *ᵥ v) = Matrix.vecMulVec x v * Bᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma vecMulVec_mulVec_left {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ)
    (y : Fin n → ℝ) :
    Matrix.vecMulVec (B *ᵥ v) y = B * Matrix.vecMulVec v y := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma vecMulVec_mulVec_both {m n r₁ r₂ : ℕ}
    (B₀ : Matrix (Fin m) (Fin r₁) ℝ) (v₀ : Fin r₁ → ℝ)
    (B₁ : Matrix (Fin n) (Fin r₂) ℝ) (v₁ : Fin r₂ → ℝ) :
    Matrix.vecMulVec (B₀ *ᵥ v₀) (B₁ *ᵥ v₁) = B₀ * Matrix.vecMulVec v₀ v₁ * B₁ᵀ := by
  rw [vecMulVec_mulVec_right, vecMulVec_mulVec_left]

/-- Expanded bilinear/trilinear normal form of `quadCovBlock`. -/
theorem quadCovBlock_eq_expanded {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sig : Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : Fin nx → ℝ) (pCov : ℝ) :
    quadCovBlock A₀ A₁ B₀ B₁ L v sig sigXP sigPX pCov =
      A₀ * sig * A₁ᵀ + A₀ * (sig * Lᵀ) * B₁ᵀ + B₀ * (L * sig) * A₁ᵀ +
        B₀ * (L * sig * Lᵀ) * B₁ᵀ +
      A₀ * Matrix.vecMulVec sigXP v * B₁ᵀ + B₀ * (L * Matrix.vecMulVec sigXP v) * B₁ᵀ +
      B₀ * Matrix.vecMulVec v sigPX * A₁ᵀ + B₀ * (Matrix.vecMulVec v sigPX * Lᵀ) * B₁ᵀ +
      pCov • (B₀ * Matrix.vecMulVec v v * B₁ᵀ) := by
  rw [quadCovBlock]
  rw [vecMulVec_mulVec_right sigXP B₁ v, vecMulVec_mulVec_left B₀ v sigPX,
    vecMulVec_mulVec_both B₀ v B₁ v]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- First-order linearization of `quadCovBlock` around
`(LHat, vHat, sigHat, sigXPHat, sigPXHat)`. -/
def quadCovBlockLin {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigHat : Matrix (Fin nx) (Fin nx) ℝ) (sigXPHat sigPXHat : Fin nx → ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sig : Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : Fin nx → ℝ) (pCov : ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  A₀ * sig * A₁ᵀ +
    A₀ * linBilinear (· * ·) sigHat LHatᵀ sig Lᵀ * B₁ᵀ +
    B₀ * linBilinear (· * ·) LHat sigHat L sig * A₁ᵀ +
    B₀ * linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ * B₁ᵀ +
  A₀ * linBilinear Matrix.vecMulVec sigXPHat vHat sigXP v * B₁ᵀ +
    B₀ * linTrilinear (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
      LHat sigXPHat vHat L sigXP v * B₁ᵀ +
  B₀ * linBilinear Matrix.vecMulVec vHat sigPXHat v sigPX * A₁ᵀ +
    B₀ * linTrilinear (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
      vHat sigPXHat LHatᵀ v sigPX Lᵀ * B₁ᵀ +
  pCov • (B₀ * linBilinear Matrix.vecMulVec vHat vHat v v * B₁ᵀ)

/-- Definitional unfolding of `quadCovBlockLin`. -/
theorem quadCovBlockLin_def {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigHat : Matrix (Fin nx) (Fin nx) ℝ) (sigXPHat sigPXHat : Fin nx → ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sig : Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : Fin nx → ℝ) (pCov : ℝ) :
    quadCovBlockLin A₀ A₁ B₀ B₁ LHat vHat sigHat sigXPHat sigPXHat L v sig sigXP sigPX pCov =
      A₀ * sig * A₁ᵀ +
        A₀ * linBilinear (· * ·) sigHat LHatᵀ sig Lᵀ * B₁ᵀ +
        B₀ * linBilinear (· * ·) LHat sigHat L sig * A₁ᵀ +
        B₀ * linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ * B₁ᵀ +
      A₀ * linBilinear Matrix.vecMulVec sigXPHat vHat sigXP v * B₁ᵀ +
        B₀ * linTrilinear (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
          LHat sigXPHat vHat L sigXP v * B₁ᵀ +
      B₀ * linBilinear Matrix.vecMulVec vHat sigPXHat v sigPX * A₁ᵀ +
        B₀ * linTrilinear (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
          vHat sigPXHat LHatᵀ v sigPX Lᵀ * B₁ᵀ +
      pCov • (B₀ * linBilinear Matrix.vecMulVec vHat vHat v v * B₁ᵀ) := by rfl

@[simp, grind =]
theorem quadCovBlockLin_self {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigHat : Matrix (Fin nx) (Fin nx) ℝ) (sigXPHat sigPXHat : Fin nx → ℝ) (pCov : ℝ) :
    quadCovBlockLin A₀ A₁ B₀ B₁ LHat vHat sigHat sigXPHat sigPXHat
        LHat vHat sigHat sigXPHat sigPXHat pCov =
      quadCovBlock A₀ A₁ B₀ B₁ LHat vHat sigHat sigXPHat sigPXHat pCov := by
  rw [quadCovBlockLin, quadCovBlock_eq_expanded]
  have hvv0l : ∀ y : Fin nu → ℝ, Matrix.vecMulVec (0 : Fin nx → ℝ) y = 0 := by
    intro y; ext i j; simp [Matrix.vecMulVec_apply]
  have hvv0r : ∀ x : Fin nx → ℝ, Matrix.vecMulVec x (0 : Fin nu → ℝ) = 0 := by
    intro x; ext i j; simp [Matrix.vecMulVec_apply]
  have hvv0l' : ∀ y : Fin nx → ℝ, Matrix.vecMulVec (0 : Fin nu → ℝ) y = 0 := by
    intro y; ext i j; simp [Matrix.vecMulVec_apply]
  have hvv0r' : ∀ x : Fin nu → ℝ, Matrix.vecMulVec x (0 : Fin nx → ℝ) = 0 := by
    intro x; ext i j; simp [Matrix.vecMulVec_apply]
  have hvv0l'' : ∀ y : Fin nu → ℝ, Matrix.vecMulVec (0 : Fin nu → ℝ) y = 0 := by
    intro y; ext i j; simp [Matrix.vecMulVec_apply]
  have hvv0r'' : ∀ x : Fin nu → ℝ, Matrix.vecMulVec x (0 : Fin nu → ℝ) = 0 := by
    intro x; ext i j; simp [Matrix.vecMulVec_apply]
  rw [linBilinear_self (· * ·) Matrix.zero_mul Matrix.mul_zero,
    linBilinear_self (· * ·) Matrix.zero_mul Matrix.mul_zero,
    linTrilinear_self (fun X Y Z ↦ X * Y * Z)
      (fun Y Z ↦ by simp) (fun X Z ↦ by simp) (fun X Y ↦ by simp),
    linBilinear_self Matrix.vecMulVec hvv0l hvv0r,
    linTrilinear_self (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
      (fun s' v' ↦ by simp) (fun L' v' ↦ by simp [hvv0l]) (fun L' s' ↦ by simp [hvv0r]),
    linBilinear_self Matrix.vecMulVec hvv0l' hvv0r',
    linTrilinear_self (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
      (fun s' LT' ↦ by simp [hvv0l']) (fun v' LT' ↦ by simp [hvv0r']) (fun v' s' ↦ by simp),
    linBilinear_self Matrix.vecMulVec hvv0l'' hvv0r'']

/-- Block-structured reformulation of `stateCovStep`. -/
theorem stateCovStep_eq_blocks {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    stateCovStep dyn L v sigXXCurr sigXXRight sigXXLeft sigXXBoth
        sigXPCurr sigXPRight sigXPLeft sigXPBoth sigPXCurr sigPXRight sigPXLeft sigPXBoth
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth =
      quadCovBlock dyn.aBar dyn.aBar dyn.bBar dyn.bBar L v
        sigXXCurr sigXPCurr sigPXCurr pCovCurr +
      (∑ j' : Fin np, quadCovBlock dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j') L v
        (sigXXRight j') (sigXPRight j') (sigPXRight j') (pCovRight j')) +
      (∑ i' : Fin np, quadCovBlock (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar L v
        (sigXXLeft i') (sigXPLeft i') (sigPXLeft i') (pCovLeft i')) +
      (∑ i' : Fin np, ∑ j' : Fin np,
        quadCovBlock (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j') L v
          (sigXXBoth i' j') (sigXPBoth i' j') (sigPXBoth i' j') (pCovBoth i' j')) +
      (pMomCurr • (dyn.dBar * dyn.dBarᵀ) +
        ∑ j' : Fin np, pMomRight j' • (dyn.dBar * (dyn.dTilde j')ᵀ) +
        ∑ i' : Fin np, (pMomLeft i' • (dyn.dTilde i' * dyn.dBarᵀ) +
          ∑ j' : Fin np, pMomBoth i' j' • (dyn.dTilde i' * (dyn.dTilde j')ᵀ))) := by
  rw [stateCovStep_def dyn]
  simp only [quadCovBlock, Finset.sum_add_distrib]
  abel

/-- Linearized single-step state-product covariance propagation map $\bar{g}$ around
$(\hat{L}, \hat{v}, \hat{\Sigma})$. -/
def stateCovStepLin {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigXXCurrHat : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRightHat sigXXLeftHat : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBothHat : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPRightHat sigXPLeftHat : Fin np → (Fin nx → ℝ))
    (sigXPBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurrHat : Fin nx → ℝ) (sigPXRightHat sigPXLeftHat : Fin np → (Fin nx → ℝ))
    (sigPXBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  quadCovBlockLin dyn.aBar dyn.aBar dyn.bBar dyn.bBar
    LHat vHat sigXXCurrHat sigXPCurrHat sigPXCurrHat
    L v sigXXCurr sigXPCurr sigPXCurr pCovCurr +
  (∑ j' : Fin np, quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
    LHat vHat (sigXXRightHat j') (sigXPRightHat j') (sigPXRightHat j')
    L v (sigXXRight j') (sigXPRight j') (sigPXRight j') (pCovRight j')) +
  (∑ i' : Fin np, quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
    LHat vHat (sigXXLeftHat i') (sigXPLeftHat i') (sigPXLeftHat i')
    L v (sigXXLeft i') (sigXPLeft i') (sigPXLeft i') (pCovLeft i')) +
  (∑ i' : Fin np, ∑ j' : Fin np,
    quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j')
      LHat vHat (sigXXBothHat i' j') (sigXPBothHat i' j') (sigPXBothHat i' j')
      L v (sigXXBoth i' j') (sigXPBoth i' j') (sigPXBoth i' j') (pCovBoth i' j')) +
  (pMomCurr • (dyn.dBar * dyn.dBarᵀ) +
    ∑ j' : Fin np, pMomRight j' • (dyn.dBar * (dyn.dTilde j')ᵀ) +
    ∑ i' : Fin np, (pMomLeft i' • (dyn.dTilde i' * dyn.dBarᵀ) +
      ∑ j' : Fin np, pMomBoth i' j' • (dyn.dTilde i' * (dyn.dTilde j')ᵀ)))

/-- Definitional unfolding of `stateCovStepLin`. -/
theorem stateCovStepLin_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigXXCurrHat : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRightHat sigXXLeftHat : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBothHat : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPRightHat sigXPLeftHat : Fin np → (Fin nx → ℝ))
    (sigXPBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurrHat : Fin nx → ℝ) (sigPXRightHat sigPXLeftHat : Fin np → (Fin nx → ℝ))
    (sigPXBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    stateCovStepLin dyn LHat vHat sigXXCurrHat sigXXRightHat sigXXLeftHat sigXXBothHat
        sigXPCurrHat sigXPRightHat sigXPLeftHat sigXPBothHat
        sigPXCurrHat sigPXRightHat sigPXLeftHat sigPXBothHat
        L v sigXXCurr sigXXRight sigXXLeft sigXXBoth
        sigXPCurr sigXPRight sigXPLeft sigXPBoth sigPXCurr sigPXRight sigPXLeft sigPXBoth
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth =
      quadCovBlockLin dyn.aBar dyn.aBar dyn.bBar dyn.bBar
        LHat vHat sigXXCurrHat sigXPCurrHat sigPXCurrHat
        L v sigXXCurr sigXPCurr sigPXCurr pCovCurr +
      (∑ j' : Fin np, quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
        LHat vHat (sigXXRightHat j') (sigXPRightHat j') (sigPXRightHat j')
        L v (sigXXRight j') (sigXPRight j') (sigPXRight j') (pCovRight j')) +
      (∑ i' : Fin np, quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
        LHat vHat (sigXXLeftHat i') (sigXPLeftHat i') (sigPXLeftHat i')
        L v (sigXXLeft i') (sigXPLeft i') (sigPXLeft i') (pCovLeft i')) +
      (∑ i' : Fin np, ∑ j' : Fin np,
        quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j')
          LHat vHat (sigXXBothHat i' j') (sigXPBothHat i' j') (sigPXBothHat i' j')
          L v (sigXXBoth i' j') (sigXPBoth i' j') (sigPXBoth i' j') (pCovBoth i' j')) +
      (pMomCurr • (dyn.dBar * dyn.dBarᵀ) +
        ∑ j' : Fin np, pMomRight j' • (dyn.dBar * (dyn.dTilde j')ᵀ) +
        ∑ i' : Fin np, (pMomLeft i' • (dyn.dTilde i' * dyn.dBarᵀ) +
          ∑ j' : Fin np, pMomBoth i' j' • (dyn.dTilde i' * (dyn.dTilde j')ᵀ))) := by rfl

@[simp, grind =]
theorem stateCovStepLin_self {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigXXCurrHat : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRightHat sigXXLeftHat : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBothHat : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPRightHat sigXPLeftHat : Fin np → (Fin nx → ℝ))
    (sigXPBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurrHat : Fin nx → ℝ) (sigPXRightHat sigPXLeftHat : Fin np → (Fin nx → ℝ))
    (sigPXBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    stateCovStepLin dyn LHat vHat sigXXCurrHat sigXXRightHat sigXXLeftHat sigXXBothHat
        sigXPCurrHat sigXPRightHat sigXPLeftHat sigXPBothHat
        sigPXCurrHat sigPXRightHat sigPXLeftHat sigPXBothHat
        LHat vHat sigXXCurrHat sigXXRightHat sigXXLeftHat sigXXBothHat
        sigXPCurrHat sigXPRightHat sigXPLeftHat sigXPBothHat
        sigPXCurrHat sigPXRightHat sigPXLeftHat sigPXBothHat
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth =
      stateCovStep dyn LHat vHat sigXXCurrHat sigXXRightHat sigXXLeftHat sigXXBothHat
        sigXPCurrHat sigXPRightHat sigXPLeftHat sigXPBothHat
        sigPXCurrHat sigPXRightHat sigPXLeftHat sigPXBothHat
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth := by
  rw [stateCovStepLin_def dyn, stateCovStep_eq_blocks dyn]
  simp only [quadCovBlockLin_self]

/-- Advances stage moments from `k.castSucc` to `k.succ` using the linearized moment maps
`(meanStepLin, stateCovStepLin, paramCovStepLin)` around `(LHat, vHat, prevHat)`. -/
noncomputable def stepStageMomentsLin {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat prev : StageMoments N nx np k.castSucc)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) : StageMoments N nx np k.succ where
  mean α :=
    meanStepLin dyn LHat
      (prevHat.mean (castSuccWord k α)) (fun j' ↦ prevHat.mean (snocWord k α j'))
      L v (prev.mean (castSuccWord k α)) (fun j' ↦ prev.mean (snocWord k α j'))
      (paramRawMoment ens α.1) (fun j' ↦ paramRawMoment ens (α.1 ++ [j']))
  stateCov α β :=
    stateCovStepLin dyn LHat vHat
      (prevHat.stateCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prevHat.stateCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prevHat.stateCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prevHat.stateCov (snocWord k α i') (snocWord k β j'))
      (prevHat.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prevHat.paramCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prevHat.paramCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prevHat.paramCov (snocWord k α i') (snocWord k β j'))
      (prevHat.paramCov (castSuccWord k β) (castSuccWord k α))
      (fun j' ↦ prevHat.paramCov (snocWord k β j') (castSuccWord k α))
      (fun i' ↦ prevHat.paramCov (castSuccWord k β) (snocWord k α i'))
      (fun i' j' ↦ prevHat.paramCov (snocWord k β j') (snocWord k α i'))
      L v
      (prev.stateCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prev.stateCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prev.stateCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prev.stateCov (snocWord k α i') (snocWord k β j'))
      (prev.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prev.paramCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prev.paramCov (snocWord k α i') (snocWord k β j'))
      (prev.paramCov (castSuccWord k β) (castSuccWord k α))
      (fun j' ↦ prev.paramCov (snocWord k β j') (castSuccWord k α))
      (fun i' ↦ prev.paramCov (castSuccWord k β) (snocWord k α i'))
      (fun i' j' ↦ prev.paramCov (snocWord k β j') (snocWord k α i'))
      (paramCrossCov ens α.1 β.1) (fun j' ↦ paramCrossCov ens α.1 (β.1 ++ [j']))
      (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)
      (fun i' j' ↦ paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j']))
      (paramRawMoment ens (α.1 ++ β.1)) (fun j' ↦ paramRawMoment ens (α.1 ++ (β.1 ++ [j'])))
      (fun i' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ β.1))
      (fun i' j' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ (β.1 ++ [j'])))
  paramCov α β :=
    paramCovStepLin dyn LHat
      (prevHat.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun i' ↦ prevHat.paramCov (snocWord k α i') (castSuccWord k β))
      L v
      (prev.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
      (paramCrossCov ens α.1 β.1) (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)

@[simp, grind =]
theorem stepStageMomentsLin_mean {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat prev : StageMoments N nx np k.castSucc)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (α : WordUpTo np (N - k.succ.val)) :
    (stepStageMomentsLin dyn ens LHat vHat k prevHat prev L v).mean α =
      meanStepLin dyn LHat
        (prevHat.mean (castSuccWord k α)) (fun j' ↦ prevHat.mean (snocWord k α j'))
        L v (prev.mean (castSuccWord k α)) (fun j' ↦ prev.mean (snocWord k α j'))
        (paramRawMoment ens α.1) (fun j' ↦ paramRawMoment ens (α.1 ++ [j'])) := by rfl

@[simp, grind =]
theorem stepStageMomentsLin_stateCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat prev : StageMoments N nx np k.castSucc)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (α β : WordUpTo np (N - k.succ.val)) :
    (stepStageMomentsLin dyn ens LHat vHat k prevHat prev L v).stateCov α β =
      stateCovStepLin dyn LHat vHat
        (prevHat.stateCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prevHat.stateCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prevHat.stateCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prevHat.stateCov (snocWord k α i') (snocWord k β j'))
        (prevHat.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prevHat.paramCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prevHat.paramCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prevHat.paramCov (snocWord k α i') (snocWord k β j'))
        (prevHat.paramCov (castSuccWord k β) (castSuccWord k α))
        (fun j' ↦ prevHat.paramCov (snocWord k β j') (castSuccWord k α))
        (fun i' ↦ prevHat.paramCov (castSuccWord k β) (snocWord k α i'))
        (fun i' j' ↦ prevHat.paramCov (snocWord k β j') (snocWord k α i'))
        L v
        (prev.stateCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prev.stateCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prev.stateCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prev.stateCov (snocWord k α i') (snocWord k β j'))
        (prev.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prev.paramCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prev.paramCov (snocWord k α i') (snocWord k β j'))
        (prev.paramCov (castSuccWord k β) (castSuccWord k α))
        (fun j' ↦ prev.paramCov (snocWord k β j') (castSuccWord k α))
        (fun i' ↦ prev.paramCov (castSuccWord k β) (snocWord k α i'))
        (fun i' j' ↦ prev.paramCov (snocWord k β j') (snocWord k α i'))
        (paramCrossCov ens α.1 β.1) (fun j' ↦ paramCrossCov ens α.1 (β.1 ++ [j']))
        (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)
        (fun i' j' ↦ paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j']))
        (paramRawMoment ens (α.1 ++ β.1)) (fun j' ↦ paramRawMoment ens (α.1 ++ (β.1 ++ [j'])))
        (fun i' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ β.1))
        (fun i' j' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ (β.1 ++ [j']))) := by rfl

@[simp, grind =]
theorem stepStageMomentsLin_paramCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat prev : StageMoments N nx np k.castSucc)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (α β : WordUpTo np (N - k.succ.val)) :
    (stepStageMomentsLin dyn ens LHat vHat k prevHat prev L v).paramCov α β =
      paramCovStepLin dyn LHat
        (prevHat.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun i' ↦ prevHat.paramCov (snocWord k α i') (castSuccWord k β))
        L v
        (prev.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
        (paramCrossCov ens α.1 β.1) (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1) := by rfl

@[simp, grind =]
theorem stepStageMomentsLin_self {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat : StageMoments N nx np k.castSucc) :
    stepStageMomentsLin dyn ens LHat vHat k prevHat prevHat LHat vHat =
      stepStageMoments dyn ens LHat vHat k prevHat := by
  ext α
  · simp only [stepStageMomentsLin_mean dyn, stepStageMoments_mean dyn, meanStepLin_self dyn]
  · simp only [stepStageMomentsLin_stateCov dyn, stepStageMoments_stateCov dyn,
      stateCovStepLin_self dyn]
  · simp only [stepStageMomentsLin_paramCov dyn, stepStageMoments_paramCov dyn,
      paramCovStepLin_self dyn]

/-- When `L = LHat`, `meanStepLin` matches `meanStep` independently of the reference means. -/
theorem meanStepLin_eq_meanStep_of_eq {nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (v : Fin nu → ℝ) (muCurrHat muCurr : Fin nx → ℝ) (muExtHat muExt : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) :
    meanStepLin dyn LHat muCurrHat muExtHat LHat v muCurr muExt pMomCurr pMomExt =
      meanStep dyn LHat v muCurr muExt pMomCurr pMomExt := by
  rw [meanStepLin_def dyn, meanStep_def dyn]
  have hb : ∀ (yHat y : Fin nx → ℝ),
      linBilinear (· *ᵥ ·) LHat yHat LHat y = LHat *ᵥ y := fun yHat y ↦
    linBilinear_self_left (· *ᵥ ·) Matrix.zero_mulVec (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)
      (fun _ _ ↦ Matrix.mulVec_neg _ _) LHat yHat y
  simp only [hb, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- When `L = LHat`, `paramCovStepLin` matches `paramCovStep` independently of reference
cross-covariances. -/
theorem paramCovStepLin_eq_paramCovStep_of_eq {nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (LHat : Matrix (Fin nu) (Fin nx) ℝ)
    (v : Fin nu → ℝ) (sigXPCurrHat sigXPCurr : Fin nx → ℝ)
    (sigXPExtHat sigXPExt : Fin np → (Fin nx → ℝ)) (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) :
    paramCovStepLin dyn LHat sigXPCurrHat sigXPExtHat LHat v sigXPCurr sigXPExt pCovCurr pCovExt =
      paramCovStep dyn LHat v sigXPCurr sigXPExt pCovCurr pCovExt := by
  rw [paramCovStepLin_def dyn, paramCovStep_def dyn]
  have hb : ∀ (x y : Fin nx → ℝ),
      linBilinear (· *ᵥ ·) LHat x LHat y = LHat *ᵥ y := fun x y ↦
    linBilinear_self_left (· *ᵥ ·) Matrix.zero_mulVec (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)
      (fun _ _ ↦ Matrix.mulVec_neg _ _) LHat x y
  simp only [hb, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- When `(L, v) = (LHat, vHat)`, `quadCovBlockLin` matches `quadCovBlock` independently of the
reference covariance arguments. -/
theorem quadCovBlockLin_eq_quadCovBlock_of_eq {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigHat : Matrix (Fin nx) (Fin nx) ℝ) (sigXPHat sigPXHat : Fin nx → ℝ)
    (sig : Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : Fin nx → ℝ) (pCov : ℝ) :
    quadCovBlockLin A₀ A₁ B₀ B₁ LHat vHat sigHat sigXPHat sigPXHat
        LHat vHat sig sigXP sigPX pCov =
      quadCovBlock A₀ A₁ B₀ B₁ LHat vHat sig sigXP sigPX pCov := by
  rw [quadCovBlockLin_def, quadCovBlock_eq_expanded]
  have h1 : linBilinear (· * ·) sigHat LHatᵀ sig LHatᵀ = sig * LHatᵀ :=
    linBilinear_self_right (· * ·) Matrix.mul_zero Matrix.add_mul Matrix.neg_mul sigHat sig LHatᵀ
  have h2 : linBilinear (· * ·) LHat sigHat LHat sig = LHat * sig :=
    linBilinear_self_left (· * ·) Matrix.zero_mul Matrix.mul_add Matrix.mul_neg LHat sigHat sig
  have h3 : linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ LHat sig LHatᵀ =
      LHat * sig * LHatᵀ :=
    linTrilinear_self_middle (fun X Y Z ↦ X * Y * Z)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun X Y₁ Y₂ Z ↦ by simp [Matrix.mul_add, Matrix.add_mul])
      (fun X Y Z ↦ by simp) LHat sigHat sig LHatᵀ
  have h4 : linBilinear Matrix.vecMulVec sigXPHat vHat sigXP vHat =
      Matrix.vecMulVec sigXP vHat :=
    linBilinear_self_right Matrix.vecMulVec (fun _ ↦ by ext i j; simp [Matrix.vecMulVec_apply])
      (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply, add_mul])
      (fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply])
      sigXPHat sigXP vHat
  have h5 : linTrilinear (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
      LHat sigXPHat vHat LHat sigXP vHat = LHat * Matrix.vecMulVec sigXP vHat :=
    linTrilinear_self_middle (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
      (fun _ _ ↦ by simp)
      (fun L' s' ↦ by
        rw [show Matrix.vecMulVec s' (0 : Fin nu → ℝ) = 0 by
          ext i j; simp [Matrix.vecMulVec_apply], Matrix.mul_zero])
      (fun L' s₁ s₂ v' ↦ by
        rw [show Matrix.vecMulVec (s₁ + s₂) v' =
            Matrix.vecMulVec s₁ v' + Matrix.vecMulVec s₂ v' by
          ext i j; simp [Matrix.vecMulVec_apply, add_mul], Matrix.mul_add])
      (fun L' s' v' ↦ by
        rw [show Matrix.vecMulVec (-s') v' = -Matrix.vecMulVec s' v' by
          ext i j; simp [Matrix.vecMulVec_apply], Matrix.mul_neg])
      LHat sigXPHat sigXP vHat
  have h6 : linBilinear Matrix.vecMulVec vHat sigPXHat vHat sigPX =
      Matrix.vecMulVec vHat sigPX :=
    linBilinear_self_left Matrix.vecMulVec (fun _ ↦ by ext i j; simp [Matrix.vecMulVec_apply])
      (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_add])
      (fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply])
      vHat sigPXHat sigPX
  have h7 : linTrilinear (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
      vHat sigPXHat LHatᵀ vHat sigPX LHatᵀ = Matrix.vecMulVec vHat sigPX * LHatᵀ :=
    linTrilinear_self_middle (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
      (fun _ _ ↦ by ext i j; simp) (fun _ _ ↦ by simp)
      (fun v' s₁ s₂ LT' ↦ by
        rw [show Matrix.vecMulVec v' (s₁ + s₂) =
            Matrix.vecMulVec v' s₁ + Matrix.vecMulVec v' s₂ by
          ext i j; simp [Matrix.vecMulVec_apply, mul_add], Matrix.add_mul])
      (fun v' s' LT' ↦ by
        rw [show Matrix.vecMulVec v' (-s') = -Matrix.vecMulVec v' s' by
          ext i j; simp [Matrix.vecMulVec_apply], Matrix.neg_mul])
      vHat sigPXHat sigPX LHatᵀ
  have h8 : linBilinear Matrix.vecMulVec vHat vHat vHat vHat = Matrix.vecMulVec vHat vHat :=
    linBilinear_self Matrix.vecMulVec (fun _ ↦ by ext i j; simp [Matrix.vecMulVec_apply])
      (fun _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]) vHat vHat
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-- When `(L, v) = (LHat, vHat)`, `stateCovStepLin` matches `stateCovStep` independently of the
reference covariance arguments. -/
theorem stateCovStepLin_eq_stateCovStep_of_eq {nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigXXCurrHat : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRightHat sigXXLeftHat : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBothHat : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurrHat : Fin nx → ℝ) (sigXPRightHat sigXPLeftHat : Fin np → (Fin nx → ℝ))
    (sigXPBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurrHat : Fin nx → ℝ) (sigPXRightHat sigPXLeftHat : Fin np → (Fin nx → ℝ))
    (sigPXBothHat : Fin np → Fin np → (Fin nx → ℝ))
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    stateCovStepLin dyn LHat vHat sigXXCurrHat sigXXRightHat sigXXLeftHat sigXXBothHat
        sigXPCurrHat sigXPRightHat sigXPLeftHat sigXPBothHat
        sigPXCurrHat sigPXRightHat sigPXLeftHat sigPXBothHat
        LHat vHat sigXXCurr sigXXRight sigXXLeft sigXXBoth
        sigXPCurr sigXPRight sigXPLeft sigXPBoth sigPXCurr sigPXRight sigPXLeft sigPXBoth
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth =
      stateCovStep dyn LHat vHat sigXXCurr sigXXRight sigXXLeft sigXXBoth
        sigXPCurr sigXPRight sigXPLeft sigXPBoth sigPXCurr sigPXRight sigPXLeft sigPXBoth
        pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth := by
  rw [stateCovStepLin_def dyn, stateCovStep_eq_blocks dyn]
  simp only [quadCovBlockLin_eq_quadCovBlock_of_eq]

/-- When `(L, v) = (LHat, vHat)`, `stepStageMomentsLin` collapses to `stepStageMoments` for any
previous stage moments `prev`, independently of `prevHat`. -/
theorem stepStageMomentsLin_eq_stepStageMoments_of_eq {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ) (k : Fin N)
    (prevHat prev : StageMoments N nx np k.castSucc) :
    stepStageMomentsLin dyn ens LHat vHat k prevHat prev LHat vHat =
      stepStageMoments dyn ens LHat vHat k prev := by
  ext α
  · simp only [stepStageMomentsLin_mean dyn, stepStageMoments_mean dyn,
      meanStepLin_eq_meanStep_of_eq dyn]
  · simp only [stepStageMomentsLin_stateCov dyn, stepStageMoments_stateCov dyn,
      stateCovStepLin_eq_stateCovStep_of_eq dyn]
  · simp only [stepStageMomentsLin_paramCov dyn, stepStageMoments_paramCov dyn,
      paramCovStepLin_eq_paramCovStep_of_eq dyn]

/-! ### 3. Linearized Chance Constraints and Convex Objectives -/

/-- Reference variance $\lambda_{x, i_x, k} = \alpha_{x, i_x}^\top \hat{\Sigma}[x_k, x_k]
\alpha_{x, i_x}$ for the linearized state chance constraint. -/
def stateChanceRefVar {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) : ℝ :=
  let a := chance.alphaX ix
  a ⬝ᵥ (pyrHat.stageCov k *ᵥ a)

/-- Definitional unfolding of `stateChanceRefVar`. -/
theorem stateChanceRefVar_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) :
    stateChanceRefVar chance pyrHat ix k =
      chance.alphaX ix ⬝ᵥ (pyrHat.stageCov k *ᵥ chance.alphaX ix) := by rfl

/-- Reference variance $\lambda_{u, i_u, k} = \alpha_{u, i_u}^\top \hat{L}_k
\hat{\Sigma}[x_k, x_k] \hat{L}_k^\top \alpha_{u, i_u}$ for the linearized input chance
constraint. -/
def inputChanceRefVar {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (polHat : AffineFeedbackPolicy N nx nu)
    (pyrHat : MomentPyramid N nx np) (iu : Fin Nu) (k : Fin N) : ℝ :=
  let a := chance.alphaU iu
  let L := polHat.gain k
  a ⬝ᵥ ((L * pyrHat.stageCov k * Lᵀ) *ᵥ a)

/-- Definitional unfolding of `inputChanceRefVar`. -/
theorem inputChanceRefVar_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (polHat : AffineFeedbackPolicy N nx nu)
    (pyrHat : MomentPyramid N nx np) (iu : Fin Nu) (k : Fin N) :
    inputChanceRefVar chance polHat pyrHat iu k =
      let a := chance.alphaU iu
      let L := polHat.gain k
      a ⬝ᵥ ((L * pyrHat.stageCov k * Lᵀ) *ᵥ a) := by rfl

/-- Linearized affine state chance constraint value (feasible when $\le 0$). -/
noncomputable def stateChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat pyr : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) : ℝ :=
  let a := chance.alphaX ix
  let lam := stateChanceRefVar chance pyrHat ix k
  (√lam / 2 + 1 / (2 * √lam) * (a ⬝ᵥ (pyr.stageCov k *ᵥ a))) *
      ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) +
    a ⬝ᵥ pyr.stageMean k - chance.betaX ix

/-- Definitional unfolding of `stateChanceConLin`. -/
theorem stateChanceConLin_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat pyr : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) :
    stateChanceConLin chance pyrHat pyr ix k =
      let a := chance.alphaX ix
      let lam := stateChanceRefVar chance pyrHat ix k
      (√lam / 2 + 1 / (2 * √lam) * (a ⬝ᵥ (pyr.stageCov k *ᵥ a))) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) +
        a ⬝ᵥ pyr.stageMean k - chance.betaX ix := by rfl

/-- At the reference pyramid `pyr = pyrHat` (whenever `0 < stateChanceRefVar chance pyrHat ix k`),
`stateChanceConLin` collapses identically to `stateChanceCon`. -/
theorem stateChanceConLin_self {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) (hlam : 0 < stateChanceRefVar chance pyrHat ix k) :
    stateChanceConLin chance pyrHat pyrHat ix k = stateChanceCon chance pyrHat ix k := by
  rw [stateChanceConLin_def, stateChanceCon_def]
  dsimp only
  rw [← stateChanceRefVar_def]
  set lam := stateChanceRefVar chance pyrHat ix k
  have hs : √lam ≠ 0 := Real.sqrt_ne_zero'.mpr hlam
  have hhalf : √lam / 2 + 1 / (2 * √lam) * lam = √lam := by
    calc √lam / 2 + 1 / (2 * √lam) * lam
        = √lam / 2 + (√lam * √lam) / (2 * √lam) := by
            rw [Real.mul_self_sqrt hlam.le]; ring
      _ = √lam / 2 + √lam / 2 := by field_simp [hs]
      _ = √lam := by ring
  rw [hhalf]; ring

/-- Global majorization of `stateChanceCon` by `stateChanceConLin` for any positive-variance
reference pyramid `0 < stateChanceRefVar chance pyrHat ix k` and any `pyr` with
`0 ≤ α_x ⬝ᵥ (pyr.stageCov k *ᵥ α_x)`. -/
theorem stateChanceCon_le_stateChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat pyr : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N)
    (hlam : 0 < stateChanceRefVar chance pyrHat ix k)
    (hs : 0 ≤ chance.alphaX ix ⬝ᵥ (pyr.stageCov k *ᵥ chance.alphaX ix)) :
    stateChanceCon chance pyr ix k ≤ stateChanceConLin chance pyrHat pyr ix k := by
  rw [stateChanceCon_def, stateChanceConLin_def]
  dsimp only
  set lam := stateChanceRefVar chance pyrHat ix k
  set s := chance.alphaX ix ⬝ᵥ (pyr.stageCov k *ᵥ chance.alphaX ix)
  have hsqrt : √s ≤ √lam / 2 + 1 / (2 * √lam) * s := by
    have hlam0 : 0 < √lam := Real.sqrt_pos.mpr hlam
    have hmul : 2 * √lam * √s ≤ lam + s := by
      have h1 : 0 ≤ (√lam - √s) ^ 2 := sq_nonneg _
      have h2 : (√lam - √s) ^ 2 = (√lam) ^ 2 - 2 * √lam * √s + (√s) ^ 2 := by ring
      rw [Real.sq_sqrt hlam.le, Real.sq_sqrt hs] at h2
      linarith
    calc √s
        = (2 * √lam * √s) / (2 * √lam) := by field_simp
      _ ≤ (lam + s) / (2 * √lam) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = (√lam * √lam + s) / (2 * √lam) := by rw [Real.mul_self_sqrt hlam.le]
      _ = √lam / 2 + 1 / (2 * √lam) * s := by field_simp
  have hκ : 0 ≤ ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) :=
    ChanceConstrained.cantelliReliabilityIndex_nonneg _
  nlinarith

/-- Linearized affine input chance constraint value (feasible when $\le 0$). -/
noncomputable def inputChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np)
    (iu : Fin Nu) (k : Fin N) : ℝ :=
  let a := chance.alphaU iu
  let LHat := polHat.gain k
  let sigHat := pyrHat.stageCov k
  let muHat := pyrHat.stageMean k
  let L := pol.gain k
  let sig := pyr.stageCov k
  let mu := pyr.stageMean k
  let lam := inputChanceRefVar chance polHat pyrHat iu k
  let linQuad := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
  let linGainMu := linBilinear (· *ᵥ ·) LHat muHat L mu
  (√lam / 2 + 1 / (2 * √lam) * (a ⬝ᵥ (linQuad *ᵥ a))) *
      ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) +
    a ⬝ᵥ (pol.feedforward k + linGainMu) - chance.betaU iu

/-- Definitional unfolding of `inputChanceConLin`. -/
theorem inputChanceConLin_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np)
    (iu : Fin Nu) (k : Fin N) :
    inputChanceConLin chance polHat pyrHat pol pyr iu k =
      let a := chance.alphaU iu
      let LHat := polHat.gain k
      let sigHat := pyrHat.stageCov k
      let muHat := pyrHat.stageMean k
      let L := pol.gain k
      let sig := pyr.stageCov k
      let mu := pyr.stageMean k
      let lam := inputChanceRefVar chance polHat pyrHat iu k
      let linQuad := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
      let linGainMu := linBilinear (· *ᵥ ·) LHat muHat L mu
      (√lam / 2 + 1 / (2 * √lam) * (a ⬝ᵥ (linQuad *ᵥ a))) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) +
        a ⬝ᵥ (pol.feedforward k + linGainMu) - chance.betaU iu := by rfl

/-- At the reference `(polHat, pyrHat)` whenever `0 < inputChanceRefVar chance polHat pyrHat iu k`,
`inputChanceConLin` collapses identically to `inputChanceCon`. -/
theorem inputChanceConLin_self {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (iu : Fin Nu) (k : Fin N) (hlam : 0 < inputChanceRefVar chance polHat pyrHat iu k) :
    inputChanceConLin chance polHat pyrHat polHat pyrHat iu k =
      inputChanceCon chance polHat pyrHat iu k := by
  rw [inputChanceConLin_def, inputChanceCon_def]
  dsimp only
  rw [linTrilinear_self (fun X Y Z ↦ X * Y * Z)
      (fun Y Z ↦ by simp) (fun X Z ↦ by simp) (fun X Y ↦ by simp),
    linBilinear_self (· *ᵥ ·) Matrix.zero_mulVec (Matrix.mulVec_zero (α := ℝ)),
    ← inputChanceRefVar_def]
  set lam := inputChanceRefVar chance polHat pyrHat iu k
  have hs : √lam ≠ 0 := Real.sqrt_ne_zero'.mpr hlam
  have hhalf : √lam / 2 + 1 / (2 * √lam) * lam = √lam := by
    calc √lam / 2 + 1 / (2 * √lam) * lam
        = √lam / 2 + (√lam * √lam) / (2 * √lam) := by
            rw [Real.mul_self_sqrt hlam.le]; ring
      _ = √lam / 2 + √lam / 2 := by field_simp [hs]
      _ = √lam := by ring
  rw [hhalf]; ring

/-- Stage-wise squared Euclidean trust-region penalty $\Delta_R (\|v_k - \hat{v}_k\|_2^2 +
\|\mathrm{vec}(L_k - \hat{L}_k)\|_2^2)$. -/
def stageProxPenaltySq {N nx nu : ℕ} (ΔR : ℝ)
    (polHat pol : AffineFeedbackPolicy N nx nu) (k : Fin N) : ℝ :=
  ΔR * ((∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
    ∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2)

/-- Definitional unfolding of `stageProxPenaltySq`. -/
theorem stageProxPenaltySq_def {N nx nu : ℕ} (ΔR : ℝ)
    (polHat pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    stageProxPenaltySq ΔR polHat pol k =
      ΔR * ((∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
        ∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2) := by rfl

@[simp, grind =]
theorem stageProxPenaltySq_self {N nx nu : ℕ} (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    stageProxPenaltySq ΔR polHat polHat k = 0 := by
  simp [stageProxPenaltySq_def ΔR polHat]

/-- Stage-wise unsquared $\ell_2$ trust-region penalty $\Delta_R (\|v_k - \hat{v}_k\|_2 +
\|\mathrm{vec}(L_k - \hat{L}_k)\|_2)$. -/
noncomputable def stageProxPenaltyUnsquared {N nx nu : ℕ} (ΔR : ℝ)
    (polHat pol : AffineFeedbackPolicy N nx nu) (k : Fin N) : ℝ :=
  ΔR * (√(∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
    √(∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2))

/-- Definitional unfolding of `stageProxPenaltyUnsquared`. -/
theorem stageProxPenaltyUnsquared_def {N nx nu : ℕ} (ΔR : ℝ)
    (polHat pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    stageProxPenaltyUnsquared ΔR polHat pol k =
      ΔR * (√(∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
        √(∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2)) := by rfl

@[simp, grind =]
theorem stageProxPenaltyUnsquared_self {N nx nu : ℕ} (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    stageProxPenaltyUnsquared ΔR polHat polHat k = 0 := by
  simp [stageProxPenaltyUnsquared_def ΔR polHat]

/-- Smooth convexified quadratic objective with squared proximal regularization ensuring
differentiability at `(polHat, pyrHat)`. -/
def convexCost {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) : ℝ :=
  ∑ k : Fin N,
    let mu := pyr.stageMean k
    let sig := pyr.stageCov k
    let muHat := pyrHat.stageMean k
    let sigHat := pyrHat.stageCov k
    let LHat := polHat.gain k
    let L := pol.gain k
    let uNomLin := pol.feedforward k + linBilinear (· *ᵥ ·) LHat muHat L mu
    let sigULin := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
    mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNomLin ⬝ᵥ (cost.controlWeight *ᵥ uNomLin) +
      (sig * cost.stateWeight).trace + (sigULin * cost.controlWeight).trace +
      stageProxPenaltySq ΔR polHat pol k

/-- Definitional unfolding of `convexCost`. -/
theorem convexCost_def {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) :
    convexCost cost ΔR polHat pyrHat pol pyr = ∑ k : Fin N,
      let mu := pyr.stageMean k
      let sig := pyr.stageCov k
      let muHat := pyrHat.stageMean k
      let sigHat := pyrHat.stageCov k
      let LHat := polHat.gain k
      let L := pol.gain k
      let uNomLin := pol.feedforward k + linBilinear (· *ᵥ ·) LHat muHat L mu
      let sigULin := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
      mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNomLin ⬝ᵥ (cost.controlWeight *ᵥ uNomLin) +
        (sig * cost.stateWeight).trace + (sigULin * cost.controlWeight).trace +
        stageProxPenaltySq ΔR polHat pol k := by rfl

@[simp, grind =]
theorem convexCost_self {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    convexCost cost ΔR polHat pyrHat polHat pyrHat = deterministicCost cost polHat pyrHat := by
  rw [convexCost_def cost ΔR polHat pyrHat, deterministicCost_def cost polHat pyrHat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [linBilinear_self (· *ᵥ ·) Matrix.zero_mulVec (Matrix.mulVec_zero (α := ℝ)),
    linTrilinear_self (fun X Y Z ↦ X * Y * Z)
      (fun Y Z ↦ by simp) (fun X Z ↦ by simp) (fun X Y ↦ by simp),
    stageProxPenaltySq_self, add_zero]

/-- Convexified quadratic objective with unsquared $\ell_2$ proximal penalty. -/
noncomputable def convexCostUnsquared {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) : ℝ :=
  ∑ k : Fin N,
    let mu := pyr.stageMean k
    let sig := pyr.stageCov k
    let muHat := pyrHat.stageMean k
    let sigHat := pyrHat.stageCov k
    let LHat := polHat.gain k
    let L := pol.gain k
    let uNomLin := pol.feedforward k + linBilinear (· *ᵥ ·) LHat muHat L mu
    let sigULin := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
    mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNomLin ⬝ᵥ (cost.controlWeight *ᵥ uNomLin) +
      (sig * cost.stateWeight).trace + (sigULin * cost.controlWeight).trace +
      stageProxPenaltyUnsquared ΔR polHat pol k

/-- Definitional unfolding of `convexCostUnsquared`. -/
theorem convexCostUnsquared_def {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) :
    convexCostUnsquared cost ΔR polHat pyrHat pol pyr = ∑ k : Fin N,
      let mu := pyr.stageMean k
      let sig := pyr.stageCov k
      let muHat := pyrHat.stageMean k
      let sigHat := pyrHat.stageCov k
      let LHat := polHat.gain k
      let L := pol.gain k
      let uNomLin := pol.feedforward k + linBilinear (· *ᵥ ·) LHat muHat L mu
      let sigULin := linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat LHatᵀ L sig Lᵀ
      mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNomLin ⬝ᵥ (cost.controlWeight *ᵥ uNomLin) +
        (sig * cost.stateWeight).trace + (sigULin * cost.controlWeight).trace +
        stageProxPenaltyUnsquared ΔR polHat pol k := by rfl

@[simp, grind =]
theorem convexCostUnsquared_self {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    convexCostUnsquared cost ΔR polHat pyrHat polHat pyrHat =
      deterministicCost cost polHat pyrHat := by
  simp only [convexCostUnsquared_def cost ΔR polHat pyrHat,
    deterministicCost_def cost polHat pyrHat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [linBilinear_self (· *ᵥ ·) Matrix.zero_mulVec (Matrix.mulVec_zero (α := ℝ)),
    linTrilinear_self (fun X Y Z ↦ X * Y * Z)
      (fun Y Z ↦ by simp) (fun X Z ↦ by simp) (fun X Y ↦ by simp),
    stageProxPenaltyUnsquared_self, add_zero]

end Papers.arxiv_2303_10293
