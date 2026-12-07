module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.Stage2CovarianceTail

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage-2 Covariance Error Radii (`epsD`–`epsSigma`) and Basic Properties

This module formalizes the explicit Stage-2 error radii (`epsD`, `epsL`, `epsC`, `epsCD`,
`epsEta0`, `epsEtaM`, `epsD1`, `epsD2`, `epsDD`, `epsSigma`) from Appendix G of Yu Xing, Benjamin
Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification of Linear Systems
with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`, lines 3538–3675),
together with their nonnegativity, zero-constant degeneracies, strict positivity of `epsSigma`, and
antitonicity of `epsBernstein`, `epsD`, `epsL`, `eps0`, and `epsAB` in `δ`, under standard Lean
axioms. Higher-level antitonicity, tail inversions, linear rate bounds, and Theorem 3 are completed
in `Stage2RateInversion.lean` and `FiniteSampleCovariance.lean`.

## Formalization Notes

* Incorporates the Erratum 4–5 repairs (`8 * ‖A‖` vs. `8 * √‖A‖`, `135 * ‖B‖^2 * eAB34^2` vs.
  duplicate `‖A‖`, zero-matrix guards, and `λ_min(D Dᵀ)` in `epsSigma`; see
  `Papers/arxiv_2106_16078/README.md`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Explicit Stage-2 Error Radii -/

/-- Inverted Matrix Bernstein error radius `ε_D(δ)` satisfying `η_D(ε_D(δ)) = δ`. -/
def epsD (n ℓ nr : ℕ) (cF δ : ℝ) : ℝ := epsBernstein (n * (n + 1) / 2) ℓ nr cF δ

/-- Definitional unfolding of `epsD`. -/
theorem epsD_def (n ℓ nr : ℕ) (cF δ : ℝ) :
    epsD n ℓ nr cF δ = epsBernstein (n * (n + 1) / 2) ℓ nr cF δ := by rfl

/-- Inverted Matrix Bernstein error radius `ε_L(δ)` satisfying `η_L(ε_L(δ)) = δ`. -/
def epsL (n m ℓ nr : ℕ) (cW δ : ℝ) : ℝ := epsBernstein (n * m) ℓ nr cW δ

/-- Definitional unfolding of `epsL`. -/
theorem epsL_def (n m ℓ nr : ℕ) (cW δ : ℝ) :
    epsL n m ℓ nr cW δ = epsBernstein (n * m) ℓ nr cW δ := by rfl

/-- Repaired 17-term Stage-2 target design error radius `ε_C(δ)` inverting `etaC`. -/
def epsC {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : ℝ :=
  let eD17 := epsD n ℓ nr cF (δ / 17)
  let eL34 := epsL n m ℓ nr cW (δ / 34)
  let eAB17 := epsAB nr cN Y Z εmax (δ / 17)
  let eAB34 := epsAB nr cN Y Z εmax (δ / 34)
  let eAB68 := epsAB nr cN Y Z εmax (δ / 68)
  max
    (max
      (max (max (5 * eD17) (if M1 = 0 then 0 else 60 * ‖M1‖ * eAB17 ^ 2))
        (max (if M1 = 0 ∨ A = 0 then 0 else 120 * ‖M1‖ * ‖A‖ * eAB17)
          (if A = 0 then 0 else 30 * ‖A‖ ^ 2 * eD17)))
      (max (max (240 * eAB17 ^ 4) (if A = 0 then 0 else 960 * ‖A‖ ^ 2 * eAB17 ^ 2))
        (max (15 * eD17 ^ 2) (if L1 = 0 then 0 else 45 * ‖L1‖ * eAB68 ^ 2))))
    (max
      (max
        (max (if L1 = 0 ∨ B = 0 then 0 else 45 * ‖L1‖ * ‖B‖ * eAB34)
          (if L1 = 0 ∨ A = 0 then 0 else 45 * ‖L1‖ * ‖A‖ * eAB34))
        (max (if A = 0 ∨ B = 0 then 0 else 15 * ‖A‖ * ‖B‖ * eL34) (135 * eAB68 ^ 4)))
      (max
        (max (if B = 0 then 0 else 135 * ‖B‖ ^ 2 * eAB34 ^ 2)
          (if A = 0 then 0 else 135 * ‖A‖ ^ 2 * eAB34 ^ 2))
        (max (15 * eL34 ^ 2)
          (max (if U = 0 then 0 else 20 * ‖U‖ * eAB17 ^ 2)
            (if U = 0 ∨ B = 0 then 0 else 40 * ‖U‖ * ‖B‖ * eAB17)))))

/-- Definitional unfolding of `epsC`. -/
theorem epsC_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsC nr cN cF cW A B M1 L1 U Y Z εmax δ =
      let eD17 := epsD n ℓ nr cF (δ / 17)
      let eL34 := epsL n m ℓ nr cW (δ / 34)
      let eAB17 := epsAB nr cN Y Z εmax (δ / 17)
      let eAB34 := epsAB nr cN Y Z εmax (δ / 34)
      let eAB68 := epsAB nr cN Y Z εmax (δ / 68)
      max
        (max
          (max (max (5 * eD17) (if M1 = 0 then 0 else 60 * ‖M1‖ * eAB17 ^ 2))
            (max (if M1 = 0 ∨ A = 0 then 0 else 120 * ‖M1‖ * ‖A‖ * eAB17)
              (if A = 0 then 0 else 30 * ‖A‖ ^ 2 * eD17)))
          (max (max (240 * eAB17 ^ 4) (if A = 0 then 0 else 960 * ‖A‖ ^ 2 * eAB17 ^ 2))
            (max (15 * eD17 ^ 2) (if L1 = 0 then 0 else 45 * ‖L1‖ * eAB68 ^ 2))))
        (max
          (max
            (max (if L1 = 0 ∨ B = 0 then 0 else 45 * ‖L1‖ * ‖B‖ * eAB34)
              (if L1 = 0 ∨ A = 0 then 0 else 45 * ‖L1‖ * ‖A‖ * eAB34))
            (max (if A = 0 ∨ B = 0 then 0 else 15 * ‖A‖ * ‖B‖ * eL34) (135 * eAB68 ^ 4)))
          (max
            (max (if B = 0 then 0 else 135 * ‖B‖ ^ 2 * eAB34 ^ 2)
              (if A = 0 then 0 else 135 * ‖A‖ ^ 2 * eAB34 ^ 2))
            (max (15 * eL34 ^ 2)
              (max (if U = 0 then 0 else 20 * ‖U‖ * eAB17 ^ 2)
                (if U = 0 ∨ B = 0 then 0 else 40 * ‖U‖ * ‖B‖ * eAB17))))) := by rfl

/-- Repaired Stage-2 cross-Gram error radius `ε_{CD}(δ)` inverting `etaCD`. -/
def epsCD {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) : ℝ :=
  let eC := epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 4)
  let eD := epsD n ℓ nr cF (δ / 4)
  max (max (3 * eC ^ 2) (3 * eD ^ 2))
    (max (if D = 0 then 0 else 3 * ‖D‖ * eC) (if C = 0 then 0 else 3 * ‖C‖ * eD))

/-- Definitional unfolding of `epsCD`. -/
theorem epsCD_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ =
      let eC := epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 4)
      let eD := epsD n ℓ nr cF (δ / 4)
      max (max (3 * eC ^ 2) (3 * eD ^ 2))
        (max (if D = 0 then 0 else 3 * ‖D‖ * eC) (if C = 0 then 0 else 3 * ‖C‖ * eD)) := by rfl

/-- Stage-2 auto-Gram error radius `ε_{η0}(δ)` satisfying `eta0(ε_{η0}(δ)) = δ`. -/
def epsEta0 {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) : ℝ :=
  gramEps0 D (epsD n ℓ nr cF δ)

/-- Definitional unfolding of `epsEta0`. -/
theorem epsEta0_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsEta0 nr cF D δ = gramEps0 D (epsD n ℓ nr cF δ) := by rfl

/-- Stage-2 covering-tail error radius `ε_{ηm}(δ)` satisfying `etaM(ε_{ηm}(δ)) = δ`. -/
def epsEtaM {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) : ℝ :=
  gramEps0 D (epsD n ℓ nr cF (δ / gramCovFactor D))

/-- Definitional unfolding of `epsEtaM`. -/
theorem epsEtaM_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsEtaM nr cF D δ = gramEps0 D (epsD n ℓ nr cF (δ / gramCovFactor D)) := by rfl

/-- Explicit covering-exponent expansion of `epsEtaM`. -/
theorem epsEtaM_eq {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsEtaM nr cF D δ = epsEta0 nr cF D
      (δ / (9 ^ (n * (n + 1) / 2 + m * (m + 1) / 2) +
        (16 * (D * Dᵀ).lambdaMax / (D * Dᵀ).lambdaMin + 1) ^
          (n * (n + 1) / 2 + m * (m + 1) / 2))) := by
  simp [epsEtaM_def, epsEta0_def, gramCovFactor_def, Fintype.card_sum, card_lowerTriIdx]

/-- First Stage-2 Gram-pseudoinverse error radius component `ε_{D1}(δ)`. -/
def epsD1 {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) : ℝ :=
  gramEps1 D εmax (epsEta0 nr cF D δ)

/-- Definitional unfolding of `epsD1`. -/
theorem epsD1_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsD1 nr cF D εmax δ = gramEps1 D εmax (epsEta0 nr cF D δ) := by rfl

/-- Second Stage-2 Gram-pseudoinverse error radius component `ε_{D2}(δ)`. -/
def epsD2 {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) : ℝ :=
  gramEps2 D εmax (epsEtaM nr cF D δ)

/-- Definitional unfolding of `epsD2`. -/
theorem epsD2_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsD2 nr cF D εmax δ = gramEps2 D εmax (epsEtaM nr cF D δ) := by rfl

/-- Combined Stage-2 Gram-pseudoinverse error radius `ε_{DD}(δ) = max(ε_{D1}(δ/2), ε_{D2}(δ/2))`.
-/
def epsDD {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) : ℝ :=
  max (epsD1 nr cF D εmax (δ / 2)) (epsD2 nr cF D εmax (δ / 2))

/-- Definitional unfolding of `epsDD`. -/
theorem epsDD_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsDD nr cF D εmax δ = max (epsD1 nr cF D εmax (δ / 2)) (epsD2 nr cF D εmax (δ / 2)) := by rfl

/-- Repaired Stage-2 covariance error radius `ε_Σ(δ)` inverting `etaSigma`. -/
def epsSigma {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) : ℝ :=
  let eCD := epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4)
  let eDD := epsDD nr cF D εmax (δ / 4)
  max (max (3 * eCD / (D * Dᵀ).lambdaMin) (3 * eCD ^ 2))
    (max (if C = 0 then 0 else 3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) * eDD)
      (3 * eDD ^ 2))

/-- Definitional unfolding of `epsSigma`. -/
theorem epsSigma_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ =
      let eCD := epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4)
      let eDD := epsDD nr cF D εmax (δ / 4)
      max (max (3 * eCD / (D * Dᵀ).lambdaMin) (3 * eCD ^ 2))
        (max (if C = 0 then 0 else 3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) * eDD)
          (3 * eDD ^ 2)) := by rfl

/-! ### 2. Nonnegativity, Zero-Constant Degeneracies, Positivity, and Antitonicity -/

/-- `epsBernstein dim ℓ nr c δ` is nonnegative when `0 < δ ≤ dim + ℓ`. -/
theorem epsBernstein_nonneg {dim ℓ nr : ℕ} {c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ dim + ℓ) :
    0 ≤ epsBernstein dim ℓ nr c δ := by
  rw [epsBernstein_def]
  have hlog : 0 ≤ Real.log ((dim + ℓ : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  positivity

private lemma epsY_eq_epsBernstein (n ℓ nr : ℕ) (cN δ : ℝ) :
    epsY n ℓ nr cN δ = epsBernstein n ℓ nr cN δ := by rw [epsY_def, epsBernstein_def]

/-- `epsY n ℓ nr cN δ` is nonnegative when `0 < δ ≤ n + ℓ`. -/
theorem epsY_nonneg {n ℓ nr : ℕ} {cN δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ n + ℓ) :
    0 ≤ epsY n ℓ nr cN δ := by rw [epsY_eq_epsBernstein]; exact epsBernstein_nonneg hδ0 hδ1

/-- `epsD n ℓ nr cF δ` is nonnegative when `0 < δ ≤ ↑(n * (n + 1) / 2) + ℓ`. -/
theorem epsD_nonneg {n ℓ nr : ℕ} {cF δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) : 0 ≤ epsD n ℓ nr cF δ :=
  epsBernstein_nonneg hδ0 hδ1

/-- `epsL n m ℓ nr cW δ` is nonnegative when `0 < δ ≤ ↑(n * m) + ℓ`. -/
theorem epsL_nonneg {n m ℓ nr : ℕ} {cW δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ ((n * m : ℕ) : ℝ) + ℓ) : 0 ≤ epsL n m ℓ nr cW δ :=
  epsBernstein_nonneg hδ0 hδ1

/-- `eps0 nr cN Z δ` is nonnegative when `0 < δ ≤ n + ℓ`. -/
theorem eps0_nonneg {n m ℓ nr : ℕ} {cN δ : ℝ} (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ n + ℓ) : 0 ≤ eps0 nr cN Z δ := by
  rw [eps0_def]; have := epsY_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cN := cN) hδ0 hδ1; positivity

private lemma one_le_covFactorZ {n m ℓ : ℕ} (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) :
    1 ≤ 9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m) := by
  simpa [gramCovFactor_def] using one_le_gramCovFactor Z

/-- `epsZZ nr cN Z εmax δ` is nonnegative when `0 ≤ εmax` and `0 < δ / 2 ≤ n + ℓ`. -/
theorem epsZZ_nonneg {n m ℓ nr : ℕ} {cN εmax δ : ℝ} (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hεmax : 0 ≤ εmax) (hδ0 : 0 < δ) (hδ1 : δ / 2 ≤ n + ℓ) : 0 ≤ epsZZ nr cN Z εmax δ := by
  have hK := one_le_covFactorZ Z
  have hZ2 : 0 ≤ epsZ2 nr cN Z εmax (δ / 2) := by
    rw [epsZ2_def, epsM_def, eps0_def]
    have := epsY_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cN := cN)
      (div_pos (half_pos hδ0) (zero_lt_one.trans_le hK))
      ((div_le_self (by positivity) hK).trans hδ1)
    have := (posSemidef_mul_transpose_self Z).lambdaMin_nonneg
    have := (posSemidef_mul_transpose_self Z).lambdaMax_nonneg
    positivity
  rw [epsZZ_def]; exact hZ2.trans (le_max_right _ _)

/-- `epsAB nr cN Y Z εmax δ` is unconditionally nonnegative. -/
theorem epsAB_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) : 0 ≤ epsAB nr cN Y Z εmax δ := by
  rw [epsAB_def]; exact (by positivity : 0 ≤ 3 * epsZZ nr cN Z εmax (δ / 4) ^ 2).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- `epsC` is unconditionally nonnegative. -/
theorem epsC_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    0 ≤ epsC nr cN cF cW A B M1 L1 U Y Z εmax δ := by
  rw [epsC_def]; exact (by positivity : 0 ≤ 240 * epsAB nr cN Y Z εmax (δ / 17) ^ 4).trans
    (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_left _ _))

/-- `epsCD` is unconditionally nonnegative. -/
theorem epsCD_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    0 ≤ epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ := by
  rw [epsCD_def]; dsimp only
  exact (by positivity : 0 ≤ 3 * epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 4) ^ 2).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- `epsEta0 nr cF D δ` is nonnegative when `0 < δ ≤ ↑(n * (n + 1) / 2) + ℓ`. -/
theorem epsEta0_nonneg {n m ℓ nr : ℕ} {cF δ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) : 0 ≤ epsEta0 nr cF D δ := by
  rw [epsEta0_def, gramEps0_def]
  have := epsD_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cF := cF) hδ0 hδ1; positivity

/-- `epsEtaM nr cF D δ` is nonnegative when `0 < δ ≤ ↑(n * (n + 1) / 2) + ℓ`. -/
theorem epsEtaM_nonneg {n m ℓ nr : ℕ} {cF δ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) : 0 ≤ epsEtaM nr cF D δ := by
  rw [epsEtaM_def, gramEps0_def]; have hK := one_le_gramCovFactor D
  have := epsD_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cF := cF)
    (div_pos hδ0 (zero_lt_one.trans_le hK)) ((div_le_self hδ0.le hK).trans hδ1)
  positivity

/-- `epsD2 nr cF D εmax δ` is nonnegative when `0 ≤ εmax` and `0 < δ ≤ ↑(n * (n + 1) / 2) + ℓ`.
-/
theorem epsD2_nonneg {n m ℓ nr : ℕ} {cF εmax δ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hεmax : 0 ≤ εmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    0 ≤ epsD2 nr cF D εmax δ := by
  rw [epsD2_def, gramEps2_def]; have := epsEtaM_nonneg (nr := nr) (cF := cF) D hδ0 hδ1
  have := (posSemidef_mul_transpose_self D).lambdaMin_nonneg
  have := (posSemidef_mul_transpose_self D).lambdaMax_nonneg; positivity

/-- `epsDD nr cF D εmax δ` is nonnegative when `0 ≤ εmax` and `0 < δ / 2 ≤ ↑(n * (n + 1) / 2) + ℓ`.
-/
theorem epsDD_nonneg {n m ℓ nr : ℕ} {cF εmax δ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hεmax : 0 ≤ εmax) (hδ0 : 0 < δ) (hδ1 : δ / 2 ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    0 ≤ epsDD nr cF D εmax δ := by
  rw [epsDD_def]; exact (epsD2_nonneg D hεmax (half_pos hδ0) hδ1).trans (le_max_right _ _)

/-- `epsSigma` is unconditionally nonnegative. -/
theorem epsSigma_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    0 ≤ epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ := by
  rw [epsSigma_def]; dsimp only
  exact (by positivity : 0 ≤ 3 * epsDD nr cF D εmax (δ / 4) ^ 2).trans
    ((le_max_right _ _).trans (le_max_right _ _))

@[simp] theorem epsBernstein_zero (dim ℓ nr : ℕ) (δ : ℝ) : epsBernstein dim ℓ nr 0 δ = 0 := by
  simp [epsBernstein_def]
@[simp] theorem epsY_zero (n ℓ nr : ℕ) (δ : ℝ) : epsY n ℓ nr 0 δ = 0 := by simp [epsY_def]
@[simp] theorem epsD_zero (n ℓ nr : ℕ) (δ : ℝ) : epsD n ℓ nr 0 δ = 0 := by simp [epsD_def]
@[simp] theorem epsL_zero (n m ℓ nr : ℕ) (δ : ℝ) : epsL n m ℓ nr 0 δ = 0 := by simp [epsL_def]
@[simp] theorem eps0_zero {n m ℓ : ℕ} (nr : ℕ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) :
    eps0 nr 0 Z δ = 0 := by simp [eps0_def]
@[simp] theorem epsM_zero {n m ℓ : ℕ} (nr : ℕ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsM nr 0 Z δ = 0 := by simp [epsM_def]
@[simp] theorem epsYZ_zero (n ℓ nr : ℕ) (normY normZ δ : ℝ) :
    epsYZ n ℓ nr 0 normY normZ δ = 0 := by simp [epsYZ_def]
@[simp] theorem epsZ1_zero {n m ℓ : ℕ} (nr : ℕ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : epsZ1 nr 0 Z εmax δ = 0 := by simp [epsZ1_def]
@[simp] theorem epsZ2_zero {n m ℓ : ℕ} (nr : ℕ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : epsZ2 nr 0 Z εmax δ = 0 := by simp [epsZ2_def]
@[simp] theorem epsZZ_zero {n m ℓ : ℕ} (nr : ℕ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : epsZZ nr 0 Z εmax δ = 0 := by simp [epsZZ_def]
@[simp] theorem epsAB_zero {n m ℓ : ℕ} (nr : ℕ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) : epsAB nr 0 Y Z εmax δ = 0 := by
  simp [epsAB_def]
@[simp] theorem epsEta0_zero {n m ℓ : ℕ} (nr : ℕ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsEta0 nr 0 D δ = 0 := by simp [epsEta0_def, gramEps0_def]
@[simp] theorem epsEtaM_zero {n m ℓ : ℕ} (nr : ℕ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsEtaM nr 0 D δ = 0 := by simp [epsEtaM_def, gramEps0_def]
@[simp] theorem epsD1_zero {n m ℓ : ℕ} (nr : ℕ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsD1 nr 0 D εmax δ = 0 := by simp [epsD1_def, gramEps1_def]
@[simp] theorem epsD2_zero {n m ℓ : ℕ} (nr : ℕ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsD2 nr 0 D εmax δ = 0 := by simp [epsD2_def, gramEps2_def]
@[simp] theorem epsDD_zero {n m ℓ : ℕ} (nr : ℕ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsDD nr 0 D εmax δ = 0 := by simp [epsDD_def]
@[simp] theorem epsC_zero {n m ℓ : ℕ} (nr : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsC nr 0 0 0 A B M1 L1 U Y Z εmax δ = 0 := by simp [epsC_def]
@[simp] theorem epsCD_zero {n m ℓ : ℕ} (nr : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsCD nr 0 0 0 A B M1 L1 U Y Z C D εmax δ = 0 := by simp [epsCD_def]
@[simp] theorem epsSigma_zero {n m ℓ : ℕ} (nr : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsSigma nr 0 0 0 A B M1 L1 U Y Z C D εmax δ = 0 := by simp [epsSigma_def]

private lemma epsBernstein_pos_of_pos {dim ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < dim + ℓ) :
    0 < epsBernstein dim ℓ nr c δ := (bernsteinTail_epsBernstein_eq hnr hℓ hc hδ0 hδ1).2

/-- Strict positivity of `epsSigma` whenever at least one of `cN, cF, cW` is nonzero. -/
theorem epsSigma_pos_of_ne_zero {n m ℓ nr : ℕ} [NeZero n] [NeZero m] (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {cN cF cW εmax δ : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) {Y : Matrix (Fin n) (Fin ℓ) ℝ}
    {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ} (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ} (hUnitZ : IsUnit (Z * Zᵀ))
    (hUnitD : IsUnit (D * Dᵀ)) (hεmax : 0 < εmax) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hcN : 0 ≤ cN)
    (hcF : 0 ≤ cF) (hcW : 0 ≤ cW) (hne : cN ≠ 0 ∨ cF ≠ 0 ∨ cW ≠ 0) :
    0 < epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) := ⟨Sum.inl ⟨(⟨0, hn0⟩, ⟨0, hn0⟩), le_rfl⟩⟩
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn0⟩⟩
  have hD0 : D ≠ 0 := fun h0 ↦
    zero_ne_one (isUnit_zero_iff.mp (by simp only [h0, Matrix.zero_mul] at hUnitD; exact hUnitD))
  have hDnorm_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  obtain ⟨_, hDmin_pos, _⟩ := gram_posDef_and_eigen_pos hUnitD
  have hFromC (heC : 0 < epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 16)) :
      0 < epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ := by
    have heCD : 0 < epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4) := by
      rw [epsCD_def, show (δ / 4) / 4 = δ / 16 by ring]; dsimp only
      have ht : 0 < if D = 0 then 0 else
          3 * ‖D‖ * epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 16) := by
        simp only [hD0, ↓reduceIte]; positivity
      exact ht.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    rw [epsSigma_def]; dsimp only
    exact (by positivity : 0 < 3 * epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4) /
      (D * Dᵀ).lambdaMin).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  rcases hne with hcN_ne | hcF_ne | hcW_ne
  · have hcN_pos : 0 < cN := lt_of_le_of_ne hcN (Ne.symm hcN_ne)
    have hK := one_le_covFactorZ Z
    have hd_lt : (δ / 16 / 17 / 4 / 2) / (9 ^ (n + m) +
        (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m)) < (n + ℓ : ℝ) :=
      ((div_le_div_of_nonneg_right (by linarith [hδ.1] : δ / 16 / 17 / 4 / 2 ≤ δ)
          (zero_lt_one.trans_le hK).le).trans_lt ((div_le_self hδ.1.le hK).trans_lt hδ.2)).trans_le
        (by exact_mod_cast (by omega : 1 ≤ n + ℓ))
    have heY : 0 < epsY n ℓ nr cN ((δ / 16 / 17 / 4 / 2) / (9 ^ (n + m) +
        (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))) := by
      rw [epsY_eq_epsBernstein]
      exact epsBernstein_pos_of_pos hnr hℓ hcN_pos (div_pos (by linarith [hδ.1])
        (zero_lt_one.trans_le hK)) hd_lt
    obtain ⟨_, _, _⟩ := gram_posDef_and_eigen_pos hUnitZ
    have heZ2 : 0 < epsZ2 nr cN Z εmax (δ / 16 / 17 / 4 / 2) := by
      rw [epsZ2_def, epsM_def, eps0_def]; positivity
    have heZZ : 0 < epsZZ nr cN Z εmax (δ / 16 / 17 / 4) := by
      rw [epsZZ_def]; exact heZ2.trans_le (le_max_right _ _)
    have heAB : 0 < epsAB nr cN Y Z εmax (δ / 16 / 17) := by
      rw [epsAB_def]
      exact (by positivity : 0 < 3 * epsZZ nr cN Z εmax (δ / 16 / 17 / 4) ^ 2).trans_le
        ((le_max_right _ _).trans (le_max_right _ _))
    refine hFromC ?_; rw [epsC_def]
    exact (by positivity : 0 < 240 * epsAB nr cN Y Z εmax (δ / 16 / 17) ^ 4).trans_le
      (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
        (le_max_left _ _))
  · have hcF_pos : 0 < cF := lt_of_le_of_ne hcF (Ne.symm hcF_ne)
    have hK := one_le_gramCovFactor D
    have hd_lt : (δ / 8) / gramCovFactor D < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ :=
      ((div_le_div_of_nonneg_right (by linarith [hδ.1] : δ / 8 ≤ δ)
          (zero_lt_one.trans_le hK).le).trans_lt ((div_le_self hδ.1.le hK).trans_lt hδ.2)).trans_le
        (by exact_mod_cast (by omega : 1 ≤ n * (n + 1) / 2 + ℓ))
    have heD : 0 < epsD n ℓ nr cF ((δ / 8) / gramCovFactor D) := by
      rw [epsD_def]
      exact epsBernstein_pos_of_pos hnr hℓ hcF_pos (div_pos (by linarith [hδ.1])
        (zero_lt_one.trans_le hK)) hd_lt
    have heD2 : 0 < epsD2 nr cF D εmax (δ / 8) := by
      rw [epsD2_def, gramEps2_def, epsEtaM_def, gramEps0_def]
      have := (posSemidef_mul_transpose_self D).lambdaMax_nonneg
      positivity
    have heDD : 0 < epsDD nr cF D εmax (δ / 4) := by
      rw [epsDD_def, show (δ / 4) / 2 = δ / 8 by ring]; exact heD2.trans_le (le_max_right _ _)
    rw [epsSigma_def]; dsimp only
    exact (by positivity : 0 < 3 * epsDD nr cF D εmax (δ / 4) ^ 2).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hcW_pos : 0 < cW := lt_of_le_of_ne hcW (Ne.symm hcW_ne)
    have h1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) + ℓ := by exact_mod_cast (by nlinarith : 1 ≤ n * m + ℓ)
    have heL : 0 < epsL n m ℓ nr cW (δ / 16 / 34) := by
      rw [epsL_def]
      exact epsBernstein_pos_of_pos hnr hℓ hcW_pos (by have := hδ.1; positivity)
        (by linarith [hδ.2, h1] : δ / 16 / 34 < ((n * m : ℕ) : ℝ) + ℓ)
    refine hFromC ?_; rw [epsC_def]
    exact (by positivity : 0 < 15 * epsL n m ℓ nr cW (δ / 16 / 34) ^ 2).trans_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

/-- `epsBernstein dim ℓ nr c` is antitone in `δ` on `(0, dim + ℓ]`. -/
theorem antitoneOn_epsBernstein_delta (dim ℓ nr : ℕ) (c : ℝ) :
    AntitoneOn (epsBernstein dim ℓ nr c) (Set.Ioc 0 (dim + ℓ : ℝ)) := by
  rintro d₁ ⟨hd1_pos, _⟩ d₂ ⟨hd2_pos, hd2_le⟩ hd12
  rw [epsBernstein_def, epsBernstein_def]
  have hdim_pos : 0 < (dim + ℓ : ℝ) := hd2_pos.trans_le hd2_le
  have hlog_le := Real.log_le_log (div_pos hdim_pos hd2_pos)
    (div_le_div_of_nonneg_left hdim_pos.le hd1_pos hd12)
  have hlog2_nn : 0 ≤ Real.log ((dim + ℓ : ℝ) / d₂) :=
    Real.log_nonneg ((one_le_div hd2_pos).mpr hd2_le)
  have hlog1_nn : 0 ≤ Real.log ((dim + ℓ : ℝ) / d₁) := hlog2_nn.trans hlog_le
  exact add_le_add (by gcongr) (Real.sqrt_le_sqrt (add_le_add (by gcongr) (by gcongr)))

/-- Antitonicity of `epsD` in `δ`. -/
theorem epsD_le_of_delta_le {n ℓ nr : ℕ} {cF d₁ d₂ : ℝ} (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂)
    (hd2 : d₂ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) : epsD n ℓ nr cF d₂ ≤ epsD n ℓ nr cF d₁ :=
  antitoneOn_epsBernstein_delta _ ℓ nr cF ⟨hd1, hd12.trans hd2⟩ ⟨hd1.trans_le hd12, hd2⟩ hd12

/-- Antitonicity of `epsL` in `δ`. -/
theorem epsL_le_of_delta_le {n m ℓ nr : ℕ} {cW d₁ d₂ : ℝ} (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂)
    (hd2 : d₂ ≤ ((n * m : ℕ) : ℝ) + ℓ) : epsL n m ℓ nr cW d₂ ≤ epsL n m ℓ nr cW d₁ :=
  antitoneOn_epsBernstein_delta _ ℓ nr cW ⟨hd1, hd12.trans hd2⟩ ⟨hd1.trans_le hd12, hd2⟩ hd12

/-- Antitonicity of `eps0` in `δ`. -/
theorem eps0_le_of_delta_le {n m ℓ nr : ℕ} {cN d₁ d₂ : ℝ}
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ n + ℓ) :
    eps0 nr cN Z d₂ ≤ eps0 nr cN Z d₁ := by
  have hy2 := epsY_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cN := cN) (hd1.trans_le hd12) hd2
  have hle : epsY n ℓ nr cN d₂ ≤ epsY n ℓ nr cN d₁ := by
    rw [epsY_eq_epsBernstein, epsY_eq_epsBernstein]
    exact antitoneOn_epsBernstein_delta n ℓ nr cN ⟨hd1, hd12.trans hd2⟩
      ⟨hd1.trans_le hd12, hd2⟩ hd12
  rw [eps0_def, eps0_def]; have := Real.sqrt_nonneg (Z * Zᵀ).lambdaMax; nlinarith

/-- Antitonicity of `epsAB` in `δ`. -/
theorem epsAB_le_of_delta_le {n m ℓ nr : ℕ} {cN εmax d₁ d₂ : ℝ}
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hεmax : 0 ≤ εmax) (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ / 8 ≤ n + ℓ) :
    epsAB nr cN Y Z εmax d₂ ≤ epsAB nr cN Y Z εmax d₁ := by
  have hd2_pos : 0 < d₂ := hd1.trans_le hd12
  have hd1_8 : 0 < d₁ / 8 := by positivity
  have hd2_8 : 0 ≤ d₂ / 8 := by positivity
  have hyz : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (d₂ / 4) ≤ epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (d₁ / 4) := by
    have he2 := epsY_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cN := cN) (by positivity) hd2
    have hle : epsY n ℓ nr cN (d₂ / 8) ≤ epsY n ℓ nr cN (d₁ / 8) := by
      rw [epsY_eq_epsBernstein, epsY_eq_epsBernstein]
      exact antitoneOn_epsBernstein_delta n ℓ nr cN
        ⟨hd1_8, (by linarith : d₁ / 8 ≤ d₂ / 8).trans hd2⟩ ⟨by positivity, hd2⟩ (by linarith)
    have : 0 ≤ ‖Y‖ + ‖Z‖ := add_nonneg (norm_nonneg Y) (norm_nonneg Z)
    rw [epsYZ_def, epsYZ_def, show (d₂ / 4) / 2 = d₂ / 8 by ring,
      show (d₁ / 4) / 2 = d₁ / 8 by ring]; nlinarith
  have heyz2 : 0 ≤ epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (d₂ / 4) := by
    rw [epsYZ_def, show (d₂ / 4) / 2 = d₂ / 8 by ring]
    have := epsY_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cN := cN) (by positivity) hd2; positivity
  have hzz : epsZZ nr cN Z εmax (d₂ / 4) ≤ epsZZ nr cN Z εmax (d₁ / 4) := by
    have hz1 : epsZ1 nr cN Z εmax (d₂ / 8) ≤ epsZ1 nr cN Z εmax (d₁ / 8) := by
      rw [epsZ1_def, epsZ1_def]
      have h0 : eps0 nr cN Z (d₂ / 8) ≤ eps0 nr cN Z (d₁ / 8) :=
        eps0_le_of_delta_le Z hd1_8 (by linarith) hd2
      have hrt : Real.sqrt (1 - 8 * eps0 nr cN Z (d₁ / 8) / (εmax * (Z * Zᵀ).lambdaMin ^ 2)) ≤
          Real.sqrt (1 - 8 * eps0 nr cN Z (d₂ / 8) / (εmax * (Z * Zᵀ).lambdaMin ^ 2)) := by
        gcongr
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hrt 1) (by positivity)
    have hz2 : epsZ2 nr cN Z εmax (d₂ / 8) ≤ epsZ2 nr cN Z εmax (d₁ / 8) := by
      rw [epsZ2_def, epsZ2_def, epsM_def, epsM_def]
      have hK := one_le_covFactorZ Z
      have h0 : eps0 nr cN Z ((d₂ / 8) / (9 ^ (n + m) +
          (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))) ≤
          eps0 nr cN Z ((d₁ / 8) / (9 ^ (n + m) +
            (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))) :=
        eps0_le_of_delta_le Z (div_pos hd1_8 (zero_lt_one.trans_le hK))
          (div_le_div_of_nonneg_right (by linarith) (zero_lt_one.trans_le hK).le)
          ((div_le_self hd2_8 hK).trans hd2)
      have := (posSemidef_mul_transpose_self Z).lambdaMin_nonneg
      have := (posSemidef_mul_transpose_self Z).lambdaMax_nonneg
      exact mul_le_mul_of_nonneg_left h0 (by positivity)
    rw [epsZZ_def, epsZZ_def, show (d₂ / 4) / 2 = d₂ / 8 by ring,
      show (d₁ / 4) / 2 = d₁ / 8 by ring]
    exact max_le_max hz1 hz2
  have hezz2 : 0 ≤ epsZZ nr cN Z εmax (d₂ / 4) :=
    epsZZ_nonneg Z hεmax (by positivity) (by linarith)
  have := (posSemidef_mul_transpose_self Z).lambdaMin_nonneg
  rw [epsAB_def, epsAB_def]
  exact max_le_max (max_le_max (div_le_div_of_nonneg_right (by linarith) ‹_›) (by nlinarith))
    (max_le_max (mul_le_mul_of_nonneg_left hzz (by positivity)) (by nlinarith))

end Papers.arxiv_2106_16078

end

end
