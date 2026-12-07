module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.Defs

import Mathlib.Tactic.Linarith

/-!
# Hybrid Back-Substitution Engine for `∂`-CROWN (`arXiv:2305.10157v1`)

This module formalizes the general hybrid back-substitution and box-concretization engine shared
by **Theorem 1** (Appendix B.3, `main.tex:889-1135`), **Theorem 2** (Appendix B.4,
`main.tex:1137-1382`), and **Lemma B.1** (Appendix B.5, `main.tex:1387-1405`) under standard
Lean axioms:

1. **Layer step and coupled affine bounds**:
   `HybridLayerStep` (`lowerEval`, `upperEval`, `lowerMatX`, `upperMatX`, `lowerBias`,
   `upperBias`, `IsSoundAt`), `HybridLinearBound` (`ofReadout`, `toAffineVecBound`,
   `stepBackward`, `stepBackward_sound`), and closed-form box concretization (`boxMin`, `boxMax`,
   `isLeast_boxMin`, `isGreatest_boxMax`, `concretize`, `mem_concretize`).
2. **Multi-layer hybrid back-substitution**:
   `hybridBackprop`, `hybridBackpropFin`, `hybridBackpropFin_eq_hybridBackprop`,
   `hybridBackprop_sound`, `hybridBackpropReadout`, `hybridBackpropReadout_sound`,
   `hybridBackpropReadout_box_sound`, and `outputWeightMatrix`.
3. **Distributed coordinate form under positive hidden dimensions**:
   `HybridCoordBound` (`ofReadout`, `toLinearBound`, `stepBackwardAvg`,
   `toLinearBound_stepBackwardAvg`), `hybridBackpropAvg`, `toLinearBound_hybridBackpropAvg`,
   `hybridBackpropAvg_eq_hybridBackprop`, `hybridBackpropReadoutAvg`, and
   `hybridBackpropReadoutAvg_eq`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-! ### Hybrid Layer Step and Coupled Linear Bounds -/

section HybridBackpropEngine

/-- One layer transition step in the hybrid back-substitution recursion relating
`uIn : Fin dIn → ℝ` and `x : Fin dX → ℝ` to `uOut : Fin dOut → ℝ`:
`∑ n, (beta0 j n * uIn n + beta3 j n ⬝ᵥ x + beta4 j n) ≤ uOut j ≤`
`∑ n, (alpha0 j n * uIn n + alpha3 j n ⬝ᵥ x + alpha4 j n)`. -/
@[ext]
structure HybridLayerStep (dIn dOut dX : ℕ) where
  /-- Lower-bound matrix on the previous hidden vector `uIn`. -/
  beta0 : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Upper-bound matrix on the previous hidden vector `uIn`. -/
  alpha0 : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Lower-bound input-vector coefficients per `(j, n)` pair. -/
  beta3 : Fin dOut → Fin dIn → Fin dX → ℝ
  /-- Upper-bound input-vector coefficients per `(j, n)` pair. -/
  alpha3 : Fin dOut → Fin dIn → Fin dX → ℝ
  /-- Lower-bound scalar offsets per `(j, n)` pair. -/
  beta4 : Fin dOut → Fin dIn → ℝ
  /-- Upper-bound scalar offsets per `(j, n)` pair. -/
  alpha4 : Fin dOut → Fin dIn → ℝ

namespace HybridLayerStep

section Methods
variable {dIn dOut dX : ℕ} (s : HybridLayerStep dIn dOut dX)

/-- Lower coordinatewise sum of a `HybridLayerStep`. -/
def lowerEval (u : Fin dIn → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  fun j ↦ ∑ n : Fin dIn, (s.beta0 j n * u n + s.beta3 j n ⬝ᵥ x + s.beta4 j n)

/-- Upper coordinatewise sum of a `HybridLayerStep`. -/
def upperEval (u : Fin dIn → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  fun j ↦ ∑ n : Fin dIn, (s.alpha0 j n * u n + s.alpha3 j n ⬝ᵥ x + s.alpha4 j n)

/-- Collapsed input matrix `∑ n, s.beta3 j n r` for the lower bound. -/
def lowerMatX : Matrix (Fin dOut) (Fin dX) ℝ :=
  Matrix.of fun j r ↦ ∑ n : Fin dIn, s.beta3 j n r

/-- Collapsed input matrix `∑ n, s.alpha3 j n r` for the upper bound. -/
def upperMatX : Matrix (Fin dOut) (Fin dX) ℝ :=
  Matrix.of fun j r ↦ ∑ n : Fin dIn, s.alpha3 j n r

/-- Collapsed scalar bias `∑ n, s.beta4 j n` for the lower bound. -/
def lowerBias : Fin dOut → ℝ := fun j ↦ ∑ n : Fin dIn, s.beta4 j n

/-- Collapsed scalar bias `∑ n, s.alpha4 j n` for the upper bound. -/
def upperBias : Fin dOut → ℝ := fun j ↦ ∑ n : Fin dIn, s.alpha4 j n

@[simp, grind =] lemma lowerMatX_apply (j : Fin dOut) (r : Fin dX) :
    s.lowerMatX j r = ∑ n : Fin dIn, s.beta3 j n r := by rfl
@[simp, grind =] lemma upperMatX_apply (j : Fin dOut) (r : Fin dX) :
    s.upperMatX j r = ∑ n : Fin dIn, s.alpha3 j n r := by rfl
@[simp, grind =] lemma lowerBias_apply (j : Fin dOut) :
    s.lowerBias j = ∑ n : Fin dIn, s.beta4 j n := by rfl
@[simp, grind =] lemma upperBias_apply (j : Fin dOut) :
    s.upperBias j = ∑ n : Fin dIn, s.alpha4 j n := by rfl
@[simp, grind =] lemma lowerEval_apply (u : Fin dIn → ℝ) (x : Fin dX → ℝ) (j : Fin dOut) :
    s.lowerEval u x j =
      ∑ n : Fin dIn, (s.beta0 j n * u n + s.beta3 j n ⬝ᵥ x + s.beta4 j n) := by rfl
@[simp, grind =] lemma upperEval_apply (u : Fin dIn → ℝ) (x : Fin dX → ℝ) (j : Fin dOut) :
    s.upperEval u x j =
      ∑ n : Fin dIn, (s.alpha0 j n * u n + s.alpha3 j n ⬝ᵥ x + s.alpha4 j n) := by rfl

/-- Matrix-vector equivalence for `HybridLayerStep.lowerEval`. -/
theorem lowerEval_eq (u : Fin dIn → ℝ) (x : Fin dX → ℝ) :
    s.lowerEval u x = s.beta0 *ᵥ u + s.lowerMatX *ᵥ x + s.lowerBias := by
  ext j
  simp only [lowerEval_apply, lowerMatX_apply, lowerBias_apply, Pi.add_apply, Matrix.mulVec,
    dotProduct, Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm

/-- Matrix-vector equivalence for `HybridLayerStep.upperEval`. -/
theorem upperEval_eq (u : Fin dIn → ℝ) (x : Fin dX → ℝ) :
    s.upperEval u x = s.alpha0 *ᵥ u + s.upperMatX *ᵥ x + s.upperBias := by
  ext j
  simp only [upperEval_apply, upperMatX_apply, upperBias_apply, Pi.add_apply, Matrix.mulVec,
    dotProduct, Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm

/-- Pointwise soundness of a `HybridLayerStep` linking `(uIn, x)` to `uOut`. -/
def IsSoundAt (uIn : Fin dIn → ℝ) (x : Fin dX → ℝ) (uOut : Fin dOut → ℝ) : Prop :=
  ∀ j : Fin dOut, s.lowerEval uIn x j ≤ uOut j ∧ uOut j ≤ s.upperEval uIn x j

/-- Definitional formula for `HybridLayerStep.IsSoundAt`. -/
theorem isSoundAt_def (uIn : Fin dIn → ℝ) (x : Fin dX → ℝ) (uOut : Fin dOut → ℝ) :
    s.IsSoundAt uIn x uOut ↔
      ∀ j : Fin dOut, s.lowerEval uIn x j ≤ uOut j ∧ uOut j ≤ s.upperEval uIn x j := by rfl

end Methods

end HybridLayerStep

/-- Coupled affine upper and lower bounds in `(u, x)`:
`matU_L *ᵥ u + matX_L *ᵥ x + biasL ≤ val ≤ matU_U *ᵥ u + matX_U *ᵥ x + biasU`. -/
@[ext]
structure HybridLinearBound (dOut dCur dX : ℕ) where
  /-- Lower-bound matrix on `u`. -/
  matU_L : Matrix (Fin dOut) (Fin dCur) ℝ
  /-- Upper-bound matrix on `u`. -/
  matU_U : Matrix (Fin dOut) (Fin dCur) ℝ
  /-- Lower-bound matrix on `x`. -/
  matX_L : Matrix (Fin dOut) (Fin dX) ℝ
  /-- Upper-bound matrix on `x`. -/
  matX_U : Matrix (Fin dOut) (Fin dX) ℝ
  /-- Lower-bound bias vector. -/
  biasL : Fin dOut → ℝ
  /-- Upper-bound bias vector. -/
  biasU : Fin dOut → ℝ

namespace HybridLinearBound

section Basic
variable {dOut dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)

/-- Evaluate the lower bound `hb.matU_L *ᵥ u + hb.matX_L *ᵥ x + hb.biasL`. -/
def lowerEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  hb.matU_L *ᵥ u + hb.matX_L *ᵥ x + hb.biasL

/-- Evaluate the upper bound `hb.matU_U *ᵥ u + hb.matX_U *ᵥ x + hb.biasU`. -/
def upperEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  hb.matU_U *ᵥ u + hb.matX_U *ᵥ x + hb.biasU

theorem lowerEval_def (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    hb.lowerEval u x = hb.matU_L *ᵥ u + hb.matX_L *ᵥ x + hb.biasL := by rfl
theorem upperEval_def (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    hb.upperEval u x = hb.matU_U *ᵥ u + hb.matX_U *ᵥ x + hb.biasU := by rfl

@[simp, grind =] lemma lowerEval_apply (u : Fin dCur → ℝ) (x : Fin dX → ℝ) (i : Fin dOut) :
    hb.lowerEval u x i = hb.matU_L i ⬝ᵥ u + hb.matX_L i ⬝ᵥ x + hb.biasL i := by rfl
@[simp, grind =] lemma upperEval_apply (u : Fin dCur → ℝ) (x : Fin dX → ℝ) (i : Fin dOut) :
    hb.upperEval u x i = hb.matU_U i ⬝ᵥ u + hb.matX_U i ⬝ᵥ x + hb.biasU i := by rfl

end Basic

/-- Exact linear bound representing readout `W *ᵥ u`. -/
def ofReadout {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    HybridLinearBound dOut dCur dX where
  matU_L := W
  matU_U := W
  matX_L := 0
  matX_U := 0
  biasL := 0
  biasU := 0

@[simp, grind =] lemma ofReadout_matU_L {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).matU_L = W := by rfl
@[simp, grind =] lemma ofReadout_matU_U {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).matU_U = W := by rfl
@[simp, grind =] lemma ofReadout_matX_L {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).matX_L = 0 := by rfl
@[simp, grind =] lemma ofReadout_matX_U {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).matX_U = 0 := by rfl
@[simp, grind =] lemma ofReadout_biasL {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).biasL = 0 := by rfl
@[simp, grind =] lemma ofReadout_biasU {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).biasU = 0 := by rfl

/-- Lower evaluation of `ofReadout W` equals `W *ᵥ u`. -/
@[simp, grind =] theorem ofReadout_lowerEval {dOut dCur dX : ℕ}
    (W : Matrix (Fin dOut) (Fin dCur) ℝ) (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    (ofReadout (dX := dX) W).lowerEval u x = W *ᵥ u := by
  rw [lowerEval_def, ofReadout_matU_L, ofReadout_matX_L, ofReadout_biasL]; simp

/-- Upper evaluation of `ofReadout W` equals `W *ᵥ u`. -/
@[simp, grind =] theorem ofReadout_upperEval {dOut dCur dX : ℕ}
    (W : Matrix (Fin dOut) (Fin dCur) ℝ) (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    (ofReadout (dX := dX) W).upperEval u x = W *ᵥ u := by
  rw [upperEval_def, ofReadout_matU_U, ofReadout_matX_U, ofReadout_biasU]; simp

/-- Collapse a `HybridLinearBound` evaluated at a fixed vector `u₀` into an `AffineVecBound` in
`x`. -/
def toAffineVecBound {dOut dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)
    (u₀ : Fin dCur → ℝ) : AffineVecBound dOut dX where
  matL := hb.matX_L
  matU := hb.matX_U
  biasL := hb.matU_L *ᵥ u₀ + hb.biasL
  biasU := hb.matU_U *ᵥ u₀ + hb.biasU

@[simp, grind =] lemma toAffineVecBound_matL {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) :
    (hb.toAffineVecBound u₀).matL = hb.matX_L := by rfl
@[simp, grind =] lemma toAffineVecBound_matU {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) :
    (hb.toAffineVecBound u₀).matU = hb.matX_U := by rfl
@[simp, grind =] lemma toAffineVecBound_biasL {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) :
    (hb.toAffineVecBound u₀).biasL = hb.matU_L *ᵥ u₀ + hb.biasL := by rfl
@[simp, grind =] lemma toAffineVecBound_biasU {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) :
    (hb.toAffineVecBound u₀).biasU = hb.matU_U *ᵥ u₀ + hb.biasU := by rfl

/-- Evaluating `(hb.toAffineVecBound u₀).lowerEval x` agrees with `hb.lowerEval u₀ x`. -/
@[simp, grind =] theorem toAffineVecBound_lowerEval {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    (hb.toAffineVecBound u₀).lowerEval x = hb.lowerEval u₀ x := by
  ext i
  rw [AffineVecBound.lowerEval_apply, lowerEval_apply, toAffineVecBound_matL,
    toAffineVecBound_biasL, Pi.add_apply]
  change hb.matX_L i ⬝ᵥ x + (hb.matU_L i ⬝ᵥ u₀ + hb.biasL i) =
    hb.matU_L i ⬝ᵥ u₀ + hb.matX_L i ⬝ᵥ x + hb.biasL i
  ring

/-- Evaluating `(hb.toAffineVecBound u₀).upperEval x` agrees with `hb.upperEval u₀ x`. -/
@[simp, grind =] theorem toAffineVecBound_upperEval {dOut dCur dX : ℕ}
    (hb : HybridLinearBound dOut dCur dX) (u₀ : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    (hb.toAffineVecBound u₀).upperEval x = hb.upperEval u₀ x := by
  ext i
  rw [AffineVecBound.upperEval_apply, upperEval_apply, toAffineVecBound_matU,
    toAffineVecBound_biasU, Pi.add_apply]
  change hb.matX_U i ⬝ᵥ x + (hb.matU_U i ⬝ᵥ u₀ + hb.biasU i) =
    hb.matU_U i ⬝ᵥ u₀ + hb.matX_U i ⬝ᵥ x + hb.biasU i
  ring

/-- One backward substitution step replacing `uCur` by `(uPrev, x)` via `s`. -/
def stepBackward {dOut dPrev dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)
    (s : HybridLayerStep dPrev dCur dX) : HybridLinearBound dOut dPrev dX where
  matU_L := matPos hb.matU_L * s.beta0 + matNeg hb.matU_L * s.alpha0
  matU_U := matPos hb.matU_U * s.alpha0 + matNeg hb.matU_U * s.beta0
  matX_L := hb.matX_L + matPos hb.matU_L * s.lowerMatX + matNeg hb.matU_L * s.upperMatX
  matX_U := hb.matX_U + matPos hb.matU_U * s.upperMatX + matNeg hb.matU_U * s.lowerMatX
  biasL := hb.biasL + matPos hb.matU_L *ᵥ s.lowerBias + matNeg hb.matU_L *ᵥ s.upperBias
  biasU := hb.biasU + matPos hb.matU_U *ᵥ s.upperBias + matNeg hb.matU_U *ᵥ s.lowerBias

theorem stepBackward_def {dOut dPrev dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)
    (s : HybridLayerStep dPrev dCur dX) :
    hb.stepBackward s =
      ⟨matPos hb.matU_L * s.beta0 + matNeg hb.matU_L * s.alpha0,
       matPos hb.matU_U * s.alpha0 + matNeg hb.matU_U * s.beta0,
       hb.matX_L + matPos hb.matU_L * s.lowerMatX + matNeg hb.matU_L * s.upperMatX,
       hb.matX_U + matPos hb.matU_U * s.upperMatX + matNeg hb.matU_U * s.lowerMatX,
       hb.biasL + matPos hb.matU_L *ᵥ s.lowerBias + matNeg hb.matU_L *ᵥ s.upperBias,
       hb.biasU + matPos hb.matU_U *ᵥ s.upperBias + matNeg hb.matU_U *ᵥ s.lowerBias⟩ := by rfl

/-- Pointwise soundness preservation under `HybridLinearBound.stepBackward`. -/
theorem stepBackward_sound {dOut dPrev dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)
    (s : HybridLayerStep dPrev dCur dX) {uPrev : Fin dPrev → ℝ} {uCur : Fin dCur → ℝ}
    {x : Fin dX → ℝ} {val : Fin dOut → ℝ} (hs : s.IsSoundAt uPrev x uCur)
    (hval : ∀ i, hb.lowerEval uCur x i ≤ val i ∧ val i ≤ hb.upperEval uCur x i) :
    ∀ i, (hb.stepBackward s).lowerEval uPrev x i ≤ val i ∧
      val i ≤ (hb.stepBackward s).upperEval uPrev x i := by
  intro i
  have hlo := le_mulVec_of_bounds hb.matU_L (fun j ↦ (hs j).1) (fun j ↦ (hs j).2) i
  have hhi := mulVec_le_of_bounds hb.matU_U (fun j ↦ (hs j).1) (fun j ↦ (hs j).2) i
  rw [s.lowerEval_eq, s.upperEval_eq] at hlo hhi
  simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec] at hlo hhi
  obtain ⟨hvL, hvU⟩ := hval i
  rw [lowerEval_def, Pi.add_apply, Pi.add_apply] at hvL
  rw [upperEval_def, Pi.add_apply, Pi.add_apply] at hvU
  rw [lowerEval_def, upperEval_def, stepBackward_def]
  simp only [Pi.add_apply, Matrix.add_mulVec]
  exact ⟨by linarith, by linarith⟩

section BoxConcretization
variable {dOut dCur dX : ℕ} (hb : HybridLinearBound dOut dCur dX)
  (Bu : IntervalBox dCur) (Bx : IntervalBox dX)

/-- Closed-form global minimum of `hb.lowerEval u x i` over `(u, x) ∈ Bu × Bx`. -/
def boxMin (i : Fin dOut) : ℝ :=
  Bu.affineBoxMin (hb.matU_L i) 0 + Bx.affineBoxMin (hb.matX_L i) (hb.biasL i)

/-- Closed-form global maximum of `hb.upperEval u x i` over `(u, x) ∈ Bu × Bx`. -/
def boxMax (i : Fin dOut) : ℝ :=
  Bu.affineBoxMax (hb.matU_U i) 0 + Bx.affineBoxMax (hb.matX_U i) (hb.biasU i)

/-- Lower box bound soundness: `hb.boxMin Bu Bx i ≤ hb.lowerEval u x i` on `Bu × Bx`. -/
theorem boxMin_le {u : Fin dCur → ℝ} {x : Fin dX → ℝ}
    (hu : Bu.mem u) (hx : Bx.mem x) (i : Fin dOut) :
    hb.boxMin Bu Bx i ≤ hb.lowerEval u x i := by
  have h1 := Bu.affineBoxMin_le (hb.matU_L i) 0 hu
  have h2 := Bx.affineBoxMin_le (hb.matX_L i) (hb.biasL i) hx
  rw [boxMin, lowerEval_apply]; linarith

/-- Upper box bound soundness: `hb.upperEval u x i ≤ hb.boxMax Bu Bx i` on `Bu × Bx`. -/
theorem le_boxMax {u : Fin dCur → ℝ} {x : Fin dX → ℝ}
    (hu : Bu.mem u) (hx : Bx.mem x) (i : Fin dOut) :
    hb.upperEval u x i ≤ hb.boxMax Bu Bx i := by
  have h1 := Bu.le_affineBoxMax (hb.matU_U i) 0 hu
  have h2 := Bx.le_affineBoxMax (hb.matX_U i) (hb.biasU i) hx
  rw [boxMax, upperEval_apply]; linarith

/-- `hb.boxMin Bu Bx i` is attained as the least value of `hb.lowerEval` on `Bu × Bx`. -/
theorem isLeast_boxMin (i : Fin dOut) :
    IsLeast ((fun p : (Fin dCur → ℝ) × (Fin dX → ℝ) ↦ hb.lowerEval p.1 p.2 i) ''
      {p | Bu.mem p.1 ∧ Bx.mem p.2}) (hb.boxMin Bu Bx i) := by
  refine ⟨⟨(Bu.minWitness (hb.matU_L i), Bx.minWitness (hb.matX_L i)),
    ⟨Bu.minWitness_mem _, Bx.minWitness_mem _⟩, ?_⟩, ?_⟩
  · have h1 := Bu.dotProduct_minWitness_add (hb.matU_L i) 0
    have h2 := Bx.dotProduct_minWitness_add (hb.matX_L i) (hb.biasL i)
    dsimp only; rw [boxMin, lowerEval_apply]; linarith
  · rintro _ ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩; exact hb.boxMin_le Bu Bx hu hx i

/-- `hb.boxMax Bu Bx i` is attained as the greatest value of `hb.upperEval` on `Bu × Bx`. -/
theorem isGreatest_boxMax (i : Fin dOut) :
    IsGreatest ((fun p : (Fin dCur → ℝ) × (Fin dX → ℝ) ↦ hb.upperEval p.1 p.2 i) ''
      {p | Bu.mem p.1 ∧ Bx.mem p.2}) (hb.boxMax Bu Bx i) := by
  refine ⟨⟨(Bu.maxWitness (hb.matU_U i), Bx.maxWitness (hb.matX_U i)),
    ⟨Bu.maxWitness_mem _, Bx.maxWitness_mem _⟩, ?_⟩, ?_⟩
  · have h1 := Bu.dotProduct_maxWitness_add (hb.matU_U i) 0
    have h2 := Bx.dotProduct_maxWitness_add (hb.matX_U i) (hb.biasU i)
    dsimp only; rw [boxMax, upperEval_apply]; linarith
  · rintro _ ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩; exact hb.le_boxMax Bu Bx hu hx i

/-- Closed-form box concretization of a `HybridLinearBound` over `Bu × Bx`. -/
def concretize : IntervalBox dOut where
  lo := hb.boxMin Bu Bx
  hi := fun i ↦ max (hb.boxMin Bu Bx i) (hb.boxMax Bu Bx i)
  le := fun _ ↦ le_max_left _ _

@[simp, grind =] lemma concretize_lo (i : Fin dOut) :
    (hb.concretize Bu Bx).lo i = hb.boxMin Bu Bx i := by rfl

/-- When `hb` encloses `val` at some `(u, x) ∈ Bu × Bx`, `(hb.concretize Bu Bx).hi i` equals
`hb.boxMax Bu Bx i`. -/
theorem concretize_hi_eq {u : Fin dCur → ℝ} {x : Fin dX → ℝ} {val : Fin dOut → ℝ}
    (hu : Bu.mem u) (hx : Bx.mem x)
    (hval : ∀ i, hb.lowerEval u x i ≤ val i ∧ val i ≤ hb.upperEval u x i) (i : Fin dOut) :
    (hb.concretize Bu Bx).hi i = hb.boxMax Bu Bx i := by
  obtain ⟨hL, hU⟩ := hval i
  exact max_eq_right (le_trans (hb.boxMin_le Bu Bx hu hx i)
    (le_trans hL (le_trans hU (hb.le_boxMax Bu Bx hu hx i))))

/-- Soundness of `HybridLinearBound.concretize` for any `val` enclosed by `hb` on `Bu × Bx`. -/
theorem mem_concretize {u : Fin dCur → ℝ} {x : Fin dX → ℝ}
    {val : Fin dOut → ℝ} (hu : Bu.mem u) (hx : Bx.mem x)
    (hval : ∀ i, hb.lowerEval u x i ≤ val i ∧ val i ≤ hb.upperEval u x i) :
    (hb.concretize Bu Bx).mem val := by
  intro i; obtain ⟨hL, hU⟩ := hval i
  exact ⟨le_trans (hb.boxMin_le Bu Bx hu hx i) hL,
    le_trans (le_trans hU (hb.le_boxMax Bu Bx hu hx i)) (le_max_right _ _)⟩

end BoxConcretization

end HybridLinearBound

/-- Direct matrix-vector hybrid back-substitution across `k` layers, valid for all dimensions
(including `0`). -/
def hybridBackprop {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) :
    (k : ℕ) → HybridLinearBound dOut (d k) dX → HybridLinearBound dOut (d 0) dX
  | 0, hb => hb
  | k + 1, hb => hybridBackprop d steps k (hb.stepBackward (steps k))

@[simp, grind =] theorem hybridBackprop_zero {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (hb : HybridLinearBound dOut (d 0) dX) :
    hybridBackprop d steps 0 hb = hb := by rfl

@[simp, grind =] theorem hybridBackprop_succ {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) (k : ℕ)
    (hb : HybridLinearBound dOut (d (k + 1)) dX) :
    hybridBackprop d steps (k + 1) hb = hybridBackprop d steps k (hb.stepBackward (steps k)) := by
  rfl

/-- Bounded-domain variant of `hybridBackprop` taking steps only for `j < k`. -/
def hybridBackpropFin {dOut dX : ℕ} (d : ℕ → ℕ) :
    (k : ℕ) → ((j : ℕ) → j < k → HybridLayerStep (d j) (d (j + 1)) dX) →
      HybridLinearBound dOut (d k) dX → HybridLinearBound dOut (d 0) dX
  | 0, _, hb => hb
  | k + 1, steps, hb =>
    hybridBackpropFin d k (fun j hj ↦ steps j (Nat.lt_succ_of_lt hj))
      (hb.stepBackward (steps k (Nat.lt_succ_self k)))

/-- Agreement between `hybridBackpropFin` and `hybridBackprop` whenever their step families match
on `j < k`. -/
theorem hybridBackpropFin_eq_hybridBackprop {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) :
    ∀ (k : ℕ) (stepsFin : (j : ℕ) → j < k → HybridLayerStep (d j) (d (j + 1)) dX)
      (_heq : ∀ j (hj : j < k), stepsFin j hj = steps j)
      (hb : HybridLinearBound dOut (d k) dX),
      hybridBackpropFin d k stepsFin hb = hybridBackprop d steps k hb
  | 0, _, _, _ => by rfl
  | k + 1, stepsFin, heq, hb => by
    rw [hybridBackpropFin, hybridBackprop, heq k (Nat.lt_succ_self k)]
    exact hybridBackpropFin_eq_hybridBackprop d steps k
      (fun j hj ↦ stepsFin j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)) _

/-- Soundness of `hybridBackprop` across `k` layer steps. -/
theorem hybridBackprop_sound {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) :
    ∀ (k : ℕ) (hb : HybridLinearBound dOut (d k) dX) (u : ∀ j, Fin (d j) → ℝ)
      (x : Fin dX → ℝ) (val : Fin dOut → ℝ),
      (∀ j < k, (steps j).IsSoundAt (u j) x (u (j + 1))) →
      (∀ i, hb.lowerEval (u k) x i ≤ val i ∧ val i ≤ hb.upperEval (u k) x i) →
      ∀ i, (hybridBackprop d steps k hb).lowerEval (u 0) x i ≤ val i ∧
        val i ≤ (hybridBackprop d steps k hb).upperEval (u 0) x i
  | 0, _, _, _, _, _, hval => hval
  | k + 1, hb, u, x, val, hs, hval => by
    rw [hybridBackprop]
    exact hybridBackprop_sound d steps k (hb.stepBackward (steps k)) u x val
      (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))
      (hb.stepBackward_sound (steps k) (hs k (Nat.lt_succ_self k)) hval)

/-- Readout specialization of `hybridBackprop` starting from `uOut = W *ᵥ u K`. -/
def hybridBackpropReadout {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) : HybridLinearBound dOut (d 0) dX :=
  hybridBackprop d steps K (HybridLinearBound.ofReadout W)

theorem hybridBackpropReadout_def {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) :
    hybridBackpropReadout K d steps W =
      hybridBackprop d steps K (HybridLinearBound.ofReadout W) := by rfl

/-- Soundness of `hybridBackpropReadout` for `W *ᵥ u K`. -/
theorem hybridBackpropReadout_sound {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) (u : ∀ j, Fin (d j) → ℝ) (x : Fin dX → ℝ)
    (hs : ∀ j < K, (steps j).IsSoundAt (u j) x (u (j + 1))) :
    ∀ i, (hybridBackpropReadout K d steps W).lowerEval (u 0) x i ≤ (W *ᵥ u K) i ∧
      (W *ᵥ u K) i ≤ (hybridBackpropReadout K d steps W).upperEval (u 0) x i :=
  hybridBackprop_sound d steps K (HybridLinearBound.ofReadout W) u x (W *ᵥ u K) hs fun i ↦ by
    rw [HybridLinearBound.ofReadout_lowerEval, HybridLinearBound.ofReadout_upperEval]
    exact ⟨le_rfl, le_rfl⟩

/-- Closed-form global box enclosure for `W *ᵥ u K` over `(u 0, x) ∈ Bu × Bx`. -/
theorem hybridBackpropReadout_box_sound {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) (Bu : IntervalBox (d 0)) (Bx : IntervalBox dX)
    (u : ∀ j, Fin (d j) → ℝ) (x : Fin dX → ℝ) (hu : Bu.mem (u 0)) (hx : Bx.mem x)
    (hs : ∀ j < K, (steps j).IsSoundAt (u j) x (u (j + 1))) :
    ((hybridBackpropReadout K d steps W).concretize Bu Bx).mem (W *ᵥ u K) :=
  (hybridBackpropReadout K d steps W).mem_concretize Bu Bx hu hx
    (hybridBackpropReadout_sound K d steps W u x hs)

/-- Output weight matrix `W^{(L)} : Matrix (Fin Φ.outDim) (Fin (Φ.dimAt (Φ.length - 1))) ℝ`,
transported along `Φ.chain.dimAt_length_sub_one_add_one`. -/
def outputWeightMatrix (Φ : ANN) :
    Matrix (Fin Φ.outDim) (Fin (Φ.dimAt (Φ.length - 1))) ℝ :=
  Matrix.of fun j l ↦
    (Φ.layerAt (Φ.length - 1)).weight (j.cast Φ.chain.dimAt_length_sub_one_add_one.symm) l

@[simp, grind =] lemma outputWeightMatrix_apply (Φ : ANN) (j : Fin Φ.outDim)
    (l : Fin (Φ.dimAt (Φ.length - 1))) :
    outputWeightMatrix Φ j l =
      (Φ.layerAt (Φ.length - 1)).weight (j.cast Φ.chain.dimAt_length_sub_one_add_one.symm) l := by
  rfl

theorem outputWeightMatrix_mulVec_eq (Φ : ANN) (v : Fin (Φ.dimAt (Φ.length - 1)) → ℝ) :
    outputWeightMatrix Φ *ᵥ v =
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).weight *ᵥ v) := by
  ext j; rfl

/-! ### Averaged Coordinate Form under Positive Dimensions -/

/-- Sum-distributed coordinate representation of a hybrid bound:
`∑ j, (coeffU_L i j * u j + coeffX_L i j ⬝ᵥ x + coeffBias_L i j)`. -/
@[ext]
structure HybridCoordBound (dOut dCur dX : ℕ) where
  /-- Lower-bound coefficients on `u`. -/
  coeffU_L : Matrix (Fin dOut) (Fin dCur) ℝ
  /-- Upper-bound coefficients on `u`. -/
  coeffU_U : Matrix (Fin dOut) (Fin dCur) ℝ
  /-- Distributed lower-bound `x`-coefficients. -/
  coeffX_L : Fin dOut → Fin dCur → Fin dX → ℝ
  /-- Distributed upper-bound `x`-coefficients. -/
  coeffX_U : Fin dOut → Fin dCur → Fin dX → ℝ
  /-- Distributed lower-bound scalar offsets. -/
  coeffBias_L : Fin dOut → Fin dCur → ℝ
  /-- Distributed upper-bound scalar offsets. -/
  coeffBias_U : Fin dOut → Fin dCur → ℝ

namespace HybridCoordBound

section Eval
variable {dOut dCur dX : ℕ} (cb : HybridCoordBound dOut dCur dX)

/-- Evaluate the distributed lower sum `∑ j, (coeffU_L i j * u j + coeffX_L i j ⬝ᵥ x + ...)`. -/
def lowerEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  fun i ↦ ∑ j : Fin dCur, (cb.coeffU_L i j * u j + cb.coeffX_L i j ⬝ᵥ x + cb.coeffBias_L i j)

/-- Evaluate the distributed upper sum `∑ j, (coeffU_U i j * u j + coeffX_U i j ⬝ᵥ x + ...)`. -/
def upperEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) : Fin dOut → ℝ :=
  fun i ↦ ∑ j : Fin dCur, (cb.coeffU_U i j * u j + cb.coeffX_U i j ⬝ᵥ x + cb.coeffBias_U i j)

@[simp, grind =] lemma lowerEval_apply (u : Fin dCur → ℝ) (x : Fin dX → ℝ) (i : Fin dOut) :
    cb.lowerEval u x i =
      ∑ j : Fin dCur, (cb.coeffU_L i j * u j + cb.coeffX_L i j ⬝ᵥ x + cb.coeffBias_L i j) := by
  rfl

@[simp, grind =] lemma upperEval_apply (u : Fin dCur → ℝ) (x : Fin dX → ℝ) (i : Fin dOut) :
    cb.upperEval u x i =
      ∑ j : Fin dCur, (cb.coeffU_U i j * u j + cb.coeffX_U i j ⬝ᵥ x + cb.coeffBias_U i j) := by
  rfl

/-- Collapse distributed coordinate coefficients to a `HybridLinearBound`. -/
def toLinearBound : HybridLinearBound dOut dCur dX where
  matU_L := cb.coeffU_L
  matU_U := cb.coeffU_U
  matX_L := Matrix.of fun i r ↦ ∑ j : Fin dCur, cb.coeffX_L i j r
  matX_U := Matrix.of fun i r ↦ ∑ j : Fin dCur, cb.coeffX_U i j r
  biasL := fun i ↦ ∑ j : Fin dCur, cb.coeffBias_L i j
  biasU := fun i ↦ ∑ j : Fin dCur, cb.coeffBias_U i j

@[simp, grind =] lemma toLinearBound_matU_L : cb.toLinearBound.matU_L = cb.coeffU_L := by rfl
@[simp, grind =] lemma toLinearBound_matU_U : cb.toLinearBound.matU_U = cb.coeffU_U := by rfl
@[simp, grind =] lemma toLinearBound_matX_L_apply (i : Fin dOut) (r : Fin dX) :
    cb.toLinearBound.matX_L i r = ∑ j : Fin dCur, cb.coeffX_L i j r := by rfl
@[simp, grind =] lemma toLinearBound_matX_U_apply (i : Fin dOut) (r : Fin dX) :
    cb.toLinearBound.matX_U i r = ∑ j : Fin dCur, cb.coeffX_U i j r := by rfl
@[simp, grind =] lemma toLinearBound_biasL_apply (i : Fin dOut) :
    cb.toLinearBound.biasL i = ∑ j : Fin dCur, cb.coeffBias_L i j := by rfl
@[simp, grind =] lemma toLinearBound_biasU_apply (i : Fin dOut) :
    cb.toLinearBound.biasU i = ∑ j : Fin dCur, cb.coeffBias_U i j := by rfl

/-- `cb.toLinearBound.lowerEval` matches `cb.lowerEval` identically. -/
theorem toLinearBound_lowerEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    cb.toLinearBound.lowerEval u x = cb.lowerEval u x := by
  ext i
  simp only [HybridLinearBound.lowerEval_apply, toLinearBound_matU_L,
    toLinearBound_matX_L_apply, toLinearBound_biasL_apply, lowerEval_apply, dotProduct,
    Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _

/-- `cb.toLinearBound.upperEval` matches `cb.upperEval` identically. -/
theorem toLinearBound_upperEval (u : Fin dCur → ℝ) (x : Fin dX → ℝ) :
    cb.toLinearBound.upperEval u x = cb.upperEval u x := by
  ext i
  simp only [HybridLinearBound.upperEval_apply, toLinearBound_matU_U,
    toLinearBound_matX_U_apply, toLinearBound_biasU_apply, upperEval_apply, dotProduct,
    Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _

end Eval

/-- Readout initialization `W *ᵥ u` in distributed coordinate form. -/
def ofReadout {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    HybridCoordBound dOut dCur dX where
  coeffU_L := W
  coeffU_U := W
  coeffX_L := 0
  coeffX_U := 0
  coeffBias_L := 0
  coeffBias_U := 0

@[simp, grind =] lemma ofReadout_coeffU_L {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffU_L = W := by rfl
@[simp, grind =] lemma ofReadout_coeffU_U {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffU_U = W := by rfl
@[simp, grind =] lemma ofReadout_coeffX_L {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffX_L = 0 := by rfl
@[simp, grind =] lemma ofReadout_coeffX_U {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffX_U = 0 := by rfl
@[simp, grind =] lemma ofReadout_coeffBias_L {dOut dCur dX : ℕ}
    (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffBias_L = 0 := by rfl
@[simp, grind =] lemma ofReadout_coeffBias_U {dOut dCur dX : ℕ}
    (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).coeffBias_U = 0 := by rfl

@[simp] lemma toLinearBound_ofReadout {dOut dCur dX : ℕ} (W : Matrix (Fin dOut) (Fin dCur) ℝ) :
    (ofReadout (dX := dX) W).toLinearBound = HybridLinearBound.ofReadout W := by
  ext i j <;> simp [toLinearBound, ofReadout]

/-- Averaged coordinate backward step distributing `x`-terms and biases evenly via
`1 / (dPrev : ℝ)` across `n : Fin dPrev`. Faithful whenever `0 < dPrev`. -/
def stepBackwardAvg {dOut dPrev dCur dX : ℕ} (cb : HybridCoordBound dOut dCur dX)
    (s : HybridLayerStep dPrev dCur dX) : HybridCoordBound dOut dPrev dX where
  coeffU_L := Matrix.of fun i n ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta0 j n +
      NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha0 j n)
  coeffU_U := Matrix.of fun i n ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha0 j n +
      NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta0 j n)
  coeffX_L := fun i n r ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta3 j n r +
      NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha3 j n r +
      (1 / (dPrev : ℝ)) * cb.coeffX_L i j r)
  coeffX_U := fun i n r ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha3 j n r +
      NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta3 j n r +
      (1 / (dPrev : ℝ)) * cb.coeffX_U i j r)
  coeffBias_L := fun i n ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta4 j n +
      NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha4 j n +
      (1 / (dPrev : ℝ)) * cb.coeffBias_L i j)
  coeffBias_U := fun i n ↦
    ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha4 j n +
      NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta4 j n +
      (1 / (dPrev : ℝ)) * cb.coeffBias_U i j)

@[simp, grind =] lemma stepBackwardAvg_coeffU_L {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) :
    (cb.stepBackwardAvg s).coeffU_L i n =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta0 j n +
        NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha0 j n) := by rfl

@[simp, grind =] lemma stepBackwardAvg_coeffU_U {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) :
    (cb.stepBackwardAvg s).coeffU_U i n =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha0 j n +
        NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta0 j n) := by rfl

@[simp, grind =] lemma stepBackwardAvg_coeffX_L {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) (r : Fin dX) :
    (cb.stepBackwardAvg s).coeffX_L i n r =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta3 j n r +
        NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha3 j n r +
        (1 / (dPrev : ℝ)) * cb.coeffX_L i j r) := by rfl

@[simp, grind =] lemma stepBackwardAvg_coeffX_U {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) (r : Fin dX) :
    (cb.stepBackwardAvg s).coeffX_U i n r =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha3 j n r +
        NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta3 j n r +
        (1 / (dPrev : ℝ)) * cb.coeffX_U i j r) := by rfl

@[simp, grind =] lemma stepBackwardAvg_coeffBias_L {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) :
    (cb.stepBackwardAvg s).coeffBias_L i n =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_L i j) * s.beta4 j n +
        NumericalAnalysis.negPart (cb.coeffU_L i j) * s.alpha4 j n +
        (1 / (dPrev : ℝ)) * cb.coeffBias_L i j) := by rfl

@[simp, grind =] lemma stepBackwardAvg_coeffBias_U {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (i : Fin dOut) (n : Fin dPrev) :
    (cb.stepBackwardAvg s).coeffBias_U i n =
      ∑ j : Fin dCur, (NumericalAnalysis.posPart (cb.coeffU_U i j) * s.alpha4 j n +
        NumericalAnalysis.negPart (cb.coeffU_U i j) * s.beta4 j n +
        (1 / (dPrev : ℝ)) * cb.coeffBias_U i j) := by rfl

private lemma sum_fin_inv_mul_eq {d : ℕ} (hd : 0 < d) (c : ℝ) :
    (∑ _ : Fin d, (1 / (d : ℝ)) * c) = c := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hd0]

/-- Exact equality between `stepBackwardAvg` and `HybridLinearBound.stepBackward` whenever
`0 < dPrev`. -/
theorem toLinearBound_stepBackwardAvg {dOut dPrev dCur dX : ℕ}
    (cb : HybridCoordBound dOut dCur dX) (s : HybridLayerStep dPrev dCur dX)
    (hd : 0 < dPrev) :
    (cb.stepBackwardAvg s).toLinearBound = cb.toLinearBound.stepBackward s := by
  ext i j
  · simp [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def, Matrix.mul_apply,
      Finset.sum_add_distrib]
  · simp [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def, Matrix.mul_apply,
      Finset.sum_add_distrib]
  · simp only [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def,
      Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, matPos_apply, matNeg_apply,
      HybridLayerStep.lowerMatX_apply, HybridLayerStep.upperMatX_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_inv_mul_eq hd]
    abel
  · simp only [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def,
      Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, matPos_apply, matNeg_apply,
      HybridLayerStep.lowerMatX_apply, HybridLayerStep.upperMatX_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_inv_mul_eq hd]
    abel
  · simp only [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def,
      Pi.add_apply, Matrix.mulVec, dotProduct, matPos_apply, matNeg_apply,
      HybridLayerStep.lowerBias_apply, HybridLayerStep.upperBias_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_inv_mul_eq hd]
    abel
  · simp only [toLinearBound, stepBackwardAvg, HybridLinearBound.stepBackward_def,
      Pi.add_apply, Matrix.mulVec, dotProduct, matPos_apply, matNeg_apply,
      HybridLayerStep.lowerBias_apply, HybridLayerStep.upperBias_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_inv_mul_eq hd]
    abel

end HybridCoordBound

/-- Averaged coordinate hybrid back-substitution across `k` layers. -/
def hybridBackpropAvg {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) :
    (k : ℕ) → HybridCoordBound dOut (d k) dX → HybridCoordBound dOut (d 0) dX
  | 0, cb => cb
  | k + 1, cb => hybridBackpropAvg d steps k (cb.stepBackwardAvg (steps k))

@[simp, grind =] theorem hybridBackpropAvg_zero {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (cb : HybridCoordBound dOut (d 0) dX) :
    hybridBackpropAvg d steps 0 cb = cb := by rfl

@[simp, grind =] theorem hybridBackpropAvg_succ {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) (k : ℕ)
    (cb : HybridCoordBound dOut (d (k + 1)) dX) :
    hybridBackpropAvg d steps (k + 1) cb =
      hybridBackpropAvg d steps k (cb.stepBackwardAvg (steps k)) := by rfl

/-- Exact collapsed-bound equality between `hybridBackpropAvg` and `hybridBackprop` whenever all
propagated hidden dimensions `d j` (`j < k`) are strictly positive. -/
theorem toLinearBound_hybridBackpropAvg {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX) :
    ∀ (k : ℕ) (cb : HybridCoordBound dOut (d k) dX),
      (∀ j < k, 0 < d j) →
      (hybridBackpropAvg d steps k cb).toLinearBound =
        hybridBackprop d steps k cb.toLinearBound
  | 0, _, _ => by rfl
  | k + 1, cb, hpos => by
    rw [hybridBackpropAvg, hybridBackprop]
    have hstep := cb.toLinearBound_stepBackwardAvg (steps k) (hpos k (Nat.lt_succ_self k))
    rw [← hstep]
    exact toLinearBound_hybridBackpropAvg d steps k (cb.stepBackwardAvg (steps k))
      (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))

/-- Pointwise evaluation equality between `hybridBackpropAvg` and `hybridBackprop` when
`∀ j < k, 0 < d j`. -/
theorem hybridBackpropAvg_eq_hybridBackprop {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (k : ℕ) (cb : HybridCoordBound dOut (d k) dX) (hpos : ∀ j < k, 0 < d j)
    (u₀ : Fin (d 0) → ℝ) (x : Fin dX → ℝ) :
    (hybridBackpropAvg d steps k cb).lowerEval u₀ x =
        (hybridBackprop d steps k cb.toLinearBound).lowerEval u₀ x ∧
      (hybridBackpropAvg d steps k cb).upperEval u₀ x =
        (hybridBackprop d steps k cb.toLinearBound).upperEval u₀ x := by
  have heq := toLinearBound_hybridBackpropAvg d steps k cb hpos
  rw [← HybridCoordBound.toLinearBound_lowerEval, ← HybridCoordBound.toLinearBound_upperEval, heq]
  exact ⟨rfl, rfl⟩

/-- Readout specialization of `hybridBackpropAvg` starting from `W *ᵥ u K`. -/
def hybridBackpropReadoutAvg {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) : HybridCoordBound dOut (d 0) dX :=
  hybridBackpropAvg d steps K (HybridCoordBound.ofReadout W)

theorem hybridBackpropReadoutAvg_def {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) :
    hybridBackpropReadoutAvg K d steps W =
      hybridBackpropAvg d steps K (HybridCoordBound.ofReadout W) := by rfl

/-- Exact equality between `hybridBackpropReadoutAvg` and `hybridBackpropReadout` when
`∀ j < K, 0 < d j`. -/
theorem hybridBackpropReadoutAvg_eq {dOut dX : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (steps : (k : ℕ) → HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d K)) ℝ) (hpos : ∀ j < K, 0 < d j)
    (u₀ : Fin (d 0) → ℝ) (x : Fin dX → ℝ) :
    (hybridBackpropReadoutAvg K d steps W).lowerEval u₀ x =
        (hybridBackpropReadout K d steps W).lowerEval u₀ x ∧
      (hybridBackpropReadoutAvg K d steps W).upperEval u₀ x =
        (hybridBackpropReadout K d steps W).upperEval u₀ x := by
  simpa [hybridBackpropReadoutAvg, hybridBackpropReadout] using
    hybridBackpropAvg_eq_hybridBackprop d steps K (HybridCoordBound.ofReadout W) hpos u₀ x

end HybridBackpropEngine

end

end Papers.arxiv_2305_10157
