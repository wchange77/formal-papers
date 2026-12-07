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

public import Papers.arxiv_2305_10157.FirstDerivBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Theorem 2: Hybrid `∂`-CROWN Second-Derivative Bounds (`arXiv:2305.10157v1`)

This module formalizes **Theorem 2** (`\label{thm:second_derivative_bounds}`, Section 4.1
`main.tex:416-431`, Appendix B.4 `main.tex:1137-1383`) under standard Lean axioms, building on
`HybridBackprop`, `PartialDerivatives` (Lemma 2), and `FirstDerivBounds` (Theorem 1):

1. **Weighted first-derivative and `σ''(y^{(k)})` bounds (`main.tex:1198-1208`)**:
   `secondDerivWeightedFirstBound`/`Box` (`E^{(k), L/U}`, `e^{(k), L/U}`, `θ^{(k), L/U}`) and
   `secondDerivSigma2Bound`/`Box` (`H^{(k), L/U}`, `h^{(k), L/U}`, `ι^{(k), L/U}`).
2. **Mixed second-order layer operator bounds (`main.tex:1217-1253`)**:
   McCormick coefficients `secondDerivNuU0`..`NuL2` and `secondDerivUpsilonU`..`UpsilonL`,
   `layerMixedDerivBound` (`M^{(k), L/U}`, `m^{(k), L/U}`), `layerMixedDerivBound_sound`,
   `layerMixedDerivBox`, and `layerMixedDerivBox_sound`.
3. **Theorem 2 (`thm:second_derivative_bounds`, `main.tex:1140-1383`)**:
   double-McCormick coefficients `secondDerivAlpha0`..`Alpha6` and `secondDerivBeta0`..`Beta6`,
   `secondDerivLayerStepAt`, `secondDerivHiddenBox`, `secondDerivHiddenBound`, `secondDerivBound`,
   `secondDerivBound_sound`, `secondDerivBound_eq_coordSum`, closed-form global box bounds
   `secondDerivGlobalBox`, `secondDerivGlobalBox_sound`, `secondDerivGlobalBox_lo/hi_coordSum`,
   the end-to-end 0th/1st/2nd-order `∂`-CROWN constructor (`secondDerivEndToEndBound` /
   `secondDerivEndToEndBox`), and a concrete `2 → 2 → 1` `Real.tanh` witness.

## Source notes

In Appendix B.4 (`main.tex:1225`), the formula for `\nu^{(k), U}_{1, j}` prints
`\rho^{(k)}_j \theta^{(k), L}_j + (1 - \rho^{(k)}_j) \iota^{(k), U}_j` (with a spurious `, n`)
instead of `\rho^{(k)}_j \theta^{(k), L}_j + (1 - \rho^{(k)}_j) \theta^{(k), U}_j`, repaired in
`secondDerivNuU1`. Furthermore, `main.tex:1147-1148, 1271, 1299, 1329, 1357` print a spurious
`+ \psi^{(1), U/L}_{0, j, i}` (resp. `\rho^{(1), U/L}_{0, j, i}`) term even though
`\partial_{x_i^2} z^{(0)} = 0` by Lemma 2; `secondDerivBound` evaluates at `u₀ = 0` (counterexample
in `erratum_appB4_thm2_psi0_counterexample`). Minor notation slips (`main.tex:1200, 1201, 1204,
1233-1234, 1254, 1277-1313, 1336-1372`) are likewise resolved here.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-! ### Auxiliary Bounds for `W ∂_{x_i} z^{(k-1)}`, `σ''(y^{(k)})`, and `layerMixedDeriv` -/

section MixedLayerBounds

section WeightedFirstDefs
variable (Φ : ANN) (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)

/-- Linear affine bounds `E^{(k), L/U} x + e^{(k), L/U}` on `(Φ.layerAt k).weight *ᵥ ∂_{x_i}
z^{(k)}` induced by `z1Bound k` (`main.tex:1200-1201`). -/
def secondDerivWeightedFirstBound (k : ℕ) : AffineVecBound (Φ.dimAt (k + 1)) Φ.inDim where
  matL := matPos (Φ.layerAt k).weight * (z1Bound k).matL +
    matNeg (Φ.layerAt k).weight * (z1Bound k).matU
  matU := matPos (Φ.layerAt k).weight * (z1Bound k).matU +
    matNeg (Φ.layerAt k).weight * (z1Bound k).matL
  biasL := matPos (Φ.layerAt k).weight *ᵥ (z1Bound k).biasL +
    matNeg (Φ.layerAt k).weight *ᵥ (z1Bound k).biasU
  biasU := matPos (Φ.layerAt k).weight *ᵥ (z1Bound k).biasU +
    matNeg (Φ.layerAt k).weight *ᵥ (z1Bound k).biasL

@[simp, grind =] lemma secondDerivWeightedFirstBound_matL (k : ℕ) :
    (secondDerivWeightedFirstBound Φ z1Bound k).matL =
      matPos (Φ.layerAt k).weight * (z1Bound k).matL +
        matNeg (Φ.layerAt k).weight * (z1Bound k).matU := by
  rfl

@[simp, grind =] lemma secondDerivWeightedFirstBound_matU (k : ℕ) :
    (secondDerivWeightedFirstBound Φ z1Bound k).matU =
      matPos (Φ.layerAt k).weight * (z1Bound k).matU +
        matNeg (Φ.layerAt k).weight * (z1Bound k).matL := by
  rfl

@[simp, grind =] lemma secondDerivWeightedFirstBound_biasL (k : ℕ) :
    (secondDerivWeightedFirstBound Φ z1Bound k).biasL =
      matPos (Φ.layerAt k).weight *ᵥ (z1Bound k).biasL +
        matNeg (Φ.layerAt k).weight *ᵥ (z1Bound k).biasU := by
  rfl

@[simp, grind =] lemma secondDerivWeightedFirstBound_biasU (k : ℕ) :
    (secondDerivWeightedFirstBound Φ z1Bound k).biasU =
      matPos (Φ.layerAt k).weight *ᵥ (z1Bound k).biasU +
        matNeg (Φ.layerAt k).weight *ᵥ (z1Bound k).biasL := by
  rfl

/-- Soundness of `secondDerivWeightedFirstBound` for `(Φ.layerAt k).weight *ᵥ z1` whenever
`z1Bound k` is sound for `z1` on `C`. -/
theorem secondDerivWeightedFirstBound_sound {k : ℕ} {C : Set (Fin Φ.inDim → ℝ)}
    {z1 : (Fin Φ.inDim → ℝ) → Fin (Φ.dimAt k) → ℝ}
    (hz1 : (z1Bound k).IsSoundOn z1 C) :
    (secondDerivWeightedFirstBound Φ z1Bound k).IsSoundOn
      (fun x ↦ (Φ.layerAt k).weight *ᵥ z1 x) C := by
  intro x hx j
  have hhz := hz1 x hx
  simp only [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hhz ⊢
  rw [secondDerivWeightedFirstBound_matL, secondDerivWeightedFirstBound_matU,
    secondDerivWeightedFirstBound_biasL, secondDerivWeightedFirstBound_biasU]
  exact affine_mulVec_bounds (Φ.layerAt k).weight (z1Bound k).matL (z1Bound k).matU
    (z1Bound k).biasL (z1Bound k).biasU (fun n ↦ (hhz n).1) (fun n ↦ (hhz n).2) j

/-- Concretized scalar box bounds `[θ^{(k), L}, θ^{(k), U}]` on
`(Φ.layerAt k).weight *ᵥ ∂_{x_i} z^{(k)}` over `B` (`main.tex:1203`). -/
def secondDerivWeightedFirstBox (B : IntervalBox Φ.inDim) (k : ℕ) :
    IntervalBox (Φ.dimAt (k + 1)) :=
  (secondDerivWeightedFirstBound Φ z1Bound k).concretize B

theorem secondDerivWeightedFirstBox_sound (B : IntervalBox Φ.inDim) {k : ℕ}
    {z1 : (Fin Φ.inDim → ℝ) → Fin (Φ.dimAt k) → ℝ}
    (hz1 : (z1Bound k).IsSoundOn z1 {x | B.mem x}) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (secondDerivWeightedFirstBox Φ z1Bound B k).mem ((Φ.layerAt k).weight *ᵥ z1 x) :=
  (secondDerivWeightedFirstBound Φ z1Bound k).mem_concretize B x hx
    (secondDerivWeightedFirstBound_sound Φ z1Bound hz1)

end WeightedFirstDefs

section Sigma2Defs
variable (Φ : ANN) {σ σ'' : ℝ → ℝ} {C : Set (Fin Φ.inDim → ℝ)}
  (P : PreActivationBounds Φ σ C)
  (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))

/-- Linear affine bounds `H^{(k), L/U} x + h^{(k), L/U}` on `σ''(Φ.preAct σ k x)` obtained
by substituting `P.linBounds k` into `rel2 k` (`main.tex:1204-1208`). -/
def secondDerivSigma2Bound (k : ℕ) : AffineVecBound (Φ.dimAt (k + 1)) Φ.inDim where
  matL := Matrix.of fun j ↦
    NumericalAnalysis.posPart ((rel2 k j).lower.slope) • (P.linBounds k).matL j +
      NumericalAnalysis.negPart ((rel2 k j).lower.slope) • (P.linBounds k).matU j
  matU := Matrix.of fun j ↦
    NumericalAnalysis.posPart ((rel2 k j).upper.slope) • (P.linBounds k).matU j +
      NumericalAnalysis.negPart ((rel2 k j).upper.slope) • (P.linBounds k).matL j
  biasL := fun j ↦
    NumericalAnalysis.posPart ((rel2 k j).lower.slope) * (P.linBounds k).biasL j +
      NumericalAnalysis.negPart ((rel2 k j).lower.slope) * (P.linBounds k).biasU j +
      (rel2 k j).lower.intercept
  biasU := fun j ↦
    NumericalAnalysis.posPart ((rel2 k j).upper.slope) * (P.linBounds k).biasU j +
      NumericalAnalysis.negPart ((rel2 k j).upper.slope) * (P.linBounds k).biasL j +
      (rel2 k j).upper.intercept

@[simp, grind =] lemma secondDerivSigma2Bound_matL_apply (k : ℕ)
    (j : Fin (Φ.dimAt (k + 1))) (r : Fin Φ.inDim) :
    (secondDerivSigma2Bound Φ P rel2 k).matL j r =
      NumericalAnalysis.posPart ((rel2 k j).lower.slope) * (P.linBounds k).matL j r +
        NumericalAnalysis.negPart ((rel2 k j).lower.slope) * (P.linBounds k).matU j r := by
  rfl

@[simp, grind =] lemma secondDerivSigma2Bound_matU_apply (k : ℕ)
    (j : Fin (Φ.dimAt (k + 1))) (r : Fin Φ.inDim) :
    (secondDerivSigma2Bound Φ P rel2 k).matU j r =
      NumericalAnalysis.posPart ((rel2 k j).upper.slope) * (P.linBounds k).matU j r +
        NumericalAnalysis.negPart ((rel2 k j).upper.slope) * (P.linBounds k).matL j r := by
  rfl

@[simp, grind =] lemma secondDerivSigma2Bound_biasL_apply (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    (secondDerivSigma2Bound Φ P rel2 k).biasL j =
      NumericalAnalysis.posPart ((rel2 k j).lower.slope) * (P.linBounds k).biasL j +
        NumericalAnalysis.negPart ((rel2 k j).lower.slope) * (P.linBounds k).biasU j +
        (rel2 k j).lower.intercept := by
  rfl

@[simp, grind =] lemma secondDerivSigma2Bound_biasU_apply (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    (secondDerivSigma2Bound Φ P rel2 k).biasU j =
      NumericalAnalysis.posPart ((rel2 k j).upper.slope) * (P.linBounds k).biasU j +
        NumericalAnalysis.negPart ((rel2 k j).upper.slope) * (P.linBounds k).biasL j +
        (rel2 k j).upper.intercept := by
  rfl

/-- Soundness of `secondDerivSigma2Bound` for `multidimAct σ'' (Φ.preAct σ k x)` over `C`. -/
theorem secondDerivSigma2Bound_sound (k : ℕ) :
    (secondDerivSigma2Bound Φ P rel2 k).IsSoundOn
      (fun x ↦ multidimAct σ'' (Φ.preAct σ k x)) C := by
  intro x hx j
  have hbox := P.box_sound k x hx j
  have hL_act := (rel2 k j).lower_le _ hbox
  have hU_act := (rel2 k j).le_upper _ hbox
  rw [AffineFun.eval_def] at hL_act hU_act
  have hpre := P.lin_sound k x hx j
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hpre
  have hhi := mul_le_of_bounds (a := (rel2 k j).upper.slope) hpre.1 hpre.2
  have hlo := le_mul_of_bounds (a := (rel2 k j).lower.slope) hpre.1 hpre.2
  have hL_dot : (secondDerivSigma2Bound Φ P rel2 k).matL j ⬝ᵥ x =
      NumericalAnalysis.posPart ((rel2 k j).lower.slope) * ((P.linBounds k).matL j ⬝ᵥ x) +
        NumericalAnalysis.negPart ((rel2 k j).lower.slope) *
          ((P.linBounds k).matU j ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [secondDerivSigma2Bound_matL_apply]; ring
  have hU_dot : (secondDerivSigma2Bound Φ P rel2 k).matU j ⬝ᵥ x =
      NumericalAnalysis.posPart ((rel2 k j).upper.slope) * ((P.linBounds k).matU j ⬝ᵥ x) +
        NumericalAnalysis.negPart ((rel2 k j).upper.slope) *
          ((P.linBounds k).matL j ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [secondDerivSigma2Bound_matU_apply]; ring
  dsimp only
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, multidimAct_apply,
    hL_dot, hU_dot, secondDerivSigma2Bound_biasL_apply, secondDerivSigma2Bound_biasU_apply]
  constructor <;> linarith

end Sigma2Defs

/-- Concretized constant box bounds `[ι^{(k), L}, ι^{(k), U}]` on `σ''(Φ.preAct σ k x)` over
`B` (`main.tex:1204`). -/
def secondDerivSigma2Box (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) : IntervalBox (Φ.dimAt (k + 1)) :=
  (secondDerivSigma2Bound Φ P rel2 k).concretize B

theorem secondDerivSigma2Box_sound (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (secondDerivSigma2Box Φ B P rel2 k).mem (multidimAct σ'' (Φ.preAct σ k x)) :=
  (secondDerivSigma2Bound Φ P rel2 k).mem_concretize B x hx
    (secondDerivSigma2Bound_sound Φ P rel2 k)

/-- McCormick upper coefficient `ν^{(k), U}_{0, j}` on `W^{(k)}_{j, :} ∂_{x_i} z^{(k-1)}`
(`main.tex:1224`). -/
def secondDerivNuU0 (θL θU ιL ιU ρ : ℝ) : ℝ := mcUpperA θL θU ιL ιU (1 - ρ)
/-- Repaired McCormick upper coefficient `ν^{(k), U}_{1, j}` on `σ''(y^{(k)}_j)`
(`main.tex:1225`, replacing the source typo `ι^{(k), U}_j` with `θ^{(k), U}_j`). -/
def secondDerivNuU1 (θL θU ιL ιU ρ : ℝ) : ℝ := mcUpperB θL θU ιL ιU (1 - ρ)
/-- McCormick upper constant `ν^{(k), U}_{2, j}` (`main.tex:1226`). -/
def secondDerivNuU2 (θL θU ιL ιU ρ : ℝ) : ℝ := mcUpperC θL θU ιL ιU (1 - ρ)
/-- McCormick lower coefficient `ν^{(k), L}_{0, j}` on `W^{(k)}_{j, :} ∂_{x_i} z^{(k-1)}`
(`main.tex:1227`). -/
def secondDerivNuL0 (θL θU ιL ιU τ : ℝ) : ℝ := mcLowerA θL θU ιL ιU (1 - τ)
/-- McCormick lower coefficient `ν^{(k), L}_{1, j}` on `σ''(y^{(k)}_j)`
(`main.tex:1228`). -/
def secondDerivNuL1 (θL θU ιL ιU τ : ℝ) : ℝ := mcLowerB θL θU ιL ιU (1 - τ)
/-- McCormick lower constant `ν^{(k), L}_{2, j}` (`main.tex:1229`). -/
def secondDerivNuL2 (θL θU ιL ιU τ : ℝ) : ℝ := mcLowerC θL θU ιL ιU (1 - τ)

theorem secondDerivNuU0_eq (θL θU ιL ιU ρ : ℝ) :
    secondDerivNuU0 θL θU ιL ιU ρ = ρ * ιU + (1 - ρ) * ιL := by
  rw [secondDerivNuU0, mcUpperA_def]; ring
theorem secondDerivNuU1_eq (θL θU ιL ιU ρ : ℝ) :
    secondDerivNuU1 θL θU ιL ιU ρ = ρ * θL + (1 - ρ) * θU := by
  rw [secondDerivNuU1, mcUpperB_def]; ring
theorem secondDerivNuU2_eq (θL θU ιL ιU ρ : ℝ) :
    secondDerivNuU2 θL θU ιL ιU ρ = -ρ * ιU * θL - (1 - ρ) * ιL * θU := by
  rw [secondDerivNuU2, mcUpperC_def]; ring
theorem secondDerivNuL0_eq (θL θU ιL ιU τ : ℝ) :
    secondDerivNuL0 θL θU ιL ιU τ = τ * ιL + (1 - τ) * ιU := by
  rw [secondDerivNuL0, mcLowerA_def]; ring
theorem secondDerivNuL1_eq (θL θU ιL ιU τ : ℝ) :
    secondDerivNuL1 θL θU ιL ιU τ = τ * θL + (1 - τ) * θU := by
  rw [secondDerivNuL1, mcLowerB_def]; ring
theorem secondDerivNuL2_eq (θL θU ιL ιU τ : ℝ) :
    secondDerivNuL2 θL θU ιL ιU τ = -τ * ιL * θL - (1 - τ) * ιU * θU := by
  rw [secondDerivNuL2, mcLowerC_def]; ring

/-- Weight-signed upper combination `υ^{(k), U}_{p, j, n}` (`main.tex:1238`). -/
def secondDerivUpsilonU (nuU nuL w : ℝ) : ℝ :=
  nuU * NumericalAnalysis.posPart w + nuL * NumericalAnalysis.negPart w

/-- Weight-signed lower combination `υ^{(k), L}_{p, j, n}` (`main.tex:1239`). -/
def secondDerivUpsilonL (nuU nuL w : ℝ) : ℝ :=
  nuL * NumericalAnalysis.posPart w + nuU * NumericalAnalysis.negPart w

theorem secondDerivUpsilonU_def (nuU nuL w : ℝ) :
    secondDerivUpsilonU nuU nuL w =
      nuU * NumericalAnalysis.posPart w + nuL * NumericalAnalysis.negPart w := by rfl

theorem secondDerivUpsilonL_def (nuU nuL w : ℝ) :
    secondDerivUpsilonL nuU nuL w =
      nuL * NumericalAnalysis.posPart w + nuU * NumericalAnalysis.negPart w := by rfl

section MixedAffineStep
variable (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
  (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
  (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
  (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (k : ℕ) (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ)

/-- Weight-signed McCormick upper slope on `W ∂_{x_i} z^{(k-1)}` (`υ^{(k), U}_{0, j, n}`). -/
def mixedUp0 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonU (secondDerivNuU0 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL0 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

/-- Weight-signed McCormick upper slope on `σ''(y^{(k)}_j)` (`υ^{(k), U}_{1, j, n}`). -/
def mixedUp1 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonU (secondDerivNuU1 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL1 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

/-- Weight-signed McCormick upper offset (`υ^{(k), U}_{2, j, n}`). -/
def mixedUp2 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonU (secondDerivNuU2 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL2 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

/-- Weight-signed McCormick lower slope on `W ∂_{x_i} z^{(k-1)}` (`υ^{(k), L}_{0, j, n}`). -/
def mixedLo0 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonL (secondDerivNuU0 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL0 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

/-- Weight-signed McCormick lower slope on `σ''(y^{(k)}_j)` (`υ^{(k), L}_{1, j, n}`). -/
def mixedLo1 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonL (secondDerivNuU1 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL1 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

/-- Weight-signed McCormick lower offset (`υ^{(k), L}_{2, j, n}`). -/
def mixedLo2 (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  let θ := secondDerivWeightedFirstBox Φ z1Bound B k
  let ι := secondDerivSigma2Box Φ B P rel2 k
  secondDerivUpsilonL (secondDerivNuU2 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (ρk j))
    (secondDerivNuL2 (θ.lo j) (θ.hi j) (ι.lo j) (ι.hi j) (τk j)) ((Φ.layerAt k).weight j n)

theorem mixedUp0_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedUp0 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonU
        (secondDerivNuU0 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL0 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

theorem mixedUp1_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedUp1 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonU
        (secondDerivNuU1 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL1 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

theorem mixedUp2_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedUp2 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonU
        (secondDerivNuU2 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL2 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

theorem mixedLo0_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedLo0 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonL
        (secondDerivNuU0 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL0 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

theorem mixedLo1_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedLo1 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonL
        (secondDerivNuU1 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL1 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

theorem mixedLo2_def (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    mixedLo2 Φ B P z1Bound rel2 k ρk τk j n =
      secondDerivUpsilonL
        (secondDerivNuU2 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (ρk j))
        (secondDerivNuL2 ((secondDerivWeightedFirstBox Φ z1Bound B k).lo j)
          ((secondDerivWeightedFirstBox Φ z1Bound B k).hi j)
          ((secondDerivSigma2Box Φ B P rel2 k).lo j)
          ((secondDerivSigma2Box Φ B P rel2 k).hi j) (τk j))
        ((Φ.layerAt k).weight j n) := by rfl

/-- Input-substituted upper/lower linear bounds `M^{(k), U/L}_{j, n} x + m^{(k), U/L}_{j, n}`
for row `j` of `layerMixedDeriv Φ σ σ' σ'' i k x` (`main.tex:1244-1253`). -/
def layerMixedDerivBound (j : Fin (Φ.dimAt (k + 1))) :
    AffineVecBound (Φ.dimAt k) Φ.inDim :=
  let E := secondDerivWeightedFirstBound Φ z1Bound k
  let H := secondDerivSigma2Bound Φ P rel2 k
  { matL := Matrix.of fun n ↦
      NumericalAnalysis.posPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) • E.matL j +
      NumericalAnalysis.negPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) • E.matU j +
      NumericalAnalysis.posPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) • H.matL j +
      NumericalAnalysis.negPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) • H.matU j
    matU := Matrix.of fun n ↦
      NumericalAnalysis.posPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) • E.matU j +
      NumericalAnalysis.negPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) • E.matL j +
      NumericalAnalysis.posPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) • H.matU j +
      NumericalAnalysis.negPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) • H.matL j
    biasL := fun n ↦
      NumericalAnalysis.posPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) * E.biasL j +
      NumericalAnalysis.negPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) * E.biasU j +
      NumericalAnalysis.posPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) * H.biasL j +
      NumericalAnalysis.negPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) * H.biasU j +
      mixedLo2 Φ B P z1Bound rel2 k ρk τk j n
    biasU := fun n ↦
      NumericalAnalysis.posPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) * E.biasU j +
      NumericalAnalysis.negPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) * E.biasL j +
      NumericalAnalysis.posPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) * H.biasU j +
      NumericalAnalysis.negPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) * H.biasL j +
      mixedUp2 Φ B P z1Bound rel2 k ρk τk j n }

@[simp, grind =] lemma layerMixedDerivBound_matL (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).matL n =
      NumericalAnalysis.posPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivWeightedFirstBound Φ z1Bound k).matL j +
        NumericalAnalysis.negPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivWeightedFirstBound Φ z1Bound k).matU j +
        NumericalAnalysis.posPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivSigma2Bound Φ P rel2 k).matL j +
        NumericalAnalysis.negPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivSigma2Bound Φ P rel2 k).matU j := by
  rfl

@[simp, grind =] lemma layerMixedDerivBound_matU (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).matU n =
      NumericalAnalysis.posPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivWeightedFirstBound Φ z1Bound k).matU j +
        NumericalAnalysis.negPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivWeightedFirstBound Φ z1Bound k).matL j +
        NumericalAnalysis.posPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivSigma2Bound Φ P rel2 k).matU j +
        NumericalAnalysis.negPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) •
          (secondDerivSigma2Bound Φ P rel2 k).matL j := by
  rfl

@[simp, grind =] lemma layerMixedDerivBound_biasL (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).biasL n =
      NumericalAnalysis.posPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivWeightedFirstBound Φ z1Bound k).biasL j +
        NumericalAnalysis.negPart (mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivWeightedFirstBound Φ z1Bound k).biasU j +
        NumericalAnalysis.posPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivSigma2Bound Φ P rel2 k).biasL j +
        NumericalAnalysis.negPart (mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivSigma2Bound Φ P rel2 k).biasU j +
        mixedLo2 Φ B P z1Bound rel2 k ρk τk j n := by
  rfl

@[simp, grind =] lemma layerMixedDerivBound_biasU (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).biasU n =
      NumericalAnalysis.posPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivWeightedFirstBound Φ z1Bound k).biasU j +
        NumericalAnalysis.negPart (mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivWeightedFirstBound Φ z1Bound k).biasL j +
        NumericalAnalysis.posPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivSigma2Bound Φ P rel2 k).biasU j +
        NumericalAnalysis.negPart (mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) *
          (secondDerivSigma2Bound Φ P rel2 k).biasL j +
        mixedUp2 Φ B P z1Bound rel2 k ρk τk j n := by
  rfl

/-- Soundness of `layerMixedDerivBound` for row `j` of `layerMixedDeriv Φ σ σ' σ'' i k` over `B`
(`main.tex:1217-1253`). -/
theorem layerMixedDerivBound_sound (j : Fin (Φ.dimAt (k + 1)))
    (i : Fin Φ.inDim) (hz1 : (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hρ : ρk j ∈ Set.Icc (0 : ℝ) 1) (hτ : τk j ∈ Set.Icc (0 : ℝ) 1) :
    (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).IsSoundOn
      (fun x n ↦ layerMixedDeriv Φ σ σ' σ'' i k x j n) {x | B.mem x} := by
  intro x hx n
  have hθ_box := secondDerivWeightedFirstBox_sound Φ z1Bound B hz1 hx j
  have hι_box := secondDerivSigma2Box_sound Φ B P rel2 k hx j
  have hθ_lin := secondDerivWeightedFirstBound_sound Φ z1Bound hz1 x hx j
  have hι_lin := secondDerivSigma2Bound_sound Φ P rel2 k x hx j
  dsimp only at hθ_lin hι_lin
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hθ_lin hι_lin
  rw [multidimAct_apply] at hι_box hι_lin
  have hρ' : 0 ≤ 1 - ρk j ∧ 1 - ρk j ≤ 1 := ⟨sub_nonneg.mpr hρ.2, sub_le_self 1 hρ.1⟩
  have hτ' : 0 ≤ 1 - τk j ∧ 1 - τk j ≤ 1 := ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
  have hmcU := mul_le_mcUpper hθ_box.1 hθ_box.2 hι_box.1 hι_box.2 hρ'.1 hρ'.2
  have hmcL := mcLower_le_mul hθ_box.1 hθ_box.2 hι_box.1 hι_box.2 hτ'.1 hτ'.2
  have hW_lo := le_mul_of_bounds (a := (Φ.layerAt k).weight j n) hmcL hmcU
  have hW_hi := mul_le_of_bounds (a := (Φ.layerAt k).weight j n) hmcL hmcU
  have hE_hi := mul_le_of_bounds (a := mixedUp0 Φ B P z1Bound rel2 k ρk τk j n) hθ_lin.1 hθ_lin.2
  have hH_hi := mul_le_of_bounds (a := mixedUp1 Φ B P z1Bound rel2 k ρk τk j n) hι_lin.1 hι_lin.2
  have hE_lo := le_mul_of_bounds (a := mixedLo0 Φ B P z1Bound rel2 k ρk τk j n) hθ_lin.1 hθ_lin.2
  have hH_lo := le_mul_of_bounds (a := mixedLo1 Φ B P z1Bound rel2 k ρk τk j n) hι_lin.1 hι_lin.2
  have hval : layerMixedDeriv Φ σ σ' σ'' i k x j n =
      (Φ.layerAt k).weight j n *
        (((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j *
          σ'' (Φ.preAct σ k x j)) := by
    rw [layerMixedDeriv_apply]; ring
  have hAlgL :
      mixedLo0 Φ B P z1Bound rel2 k ρk τk j n *
          ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j +
        mixedLo1 Φ B P z1Bound rel2 k ρk τk j n * σ'' (Φ.preAct σ k x j) +
        mixedLo2 Φ B P z1Bound rel2 k ρk τk j n ≤
      layerMixedDeriv Φ σ σ' σ'' i k x j n := by
    rw [hval, mixedLo0_def, mixedLo1_def, mixedLo2_def,
      secondDerivUpsilonL_def, secondDerivUpsilonL_def, secondDerivUpsilonL_def,
      secondDerivNuU0, secondDerivNuU1, secondDerivNuU2,
      secondDerivNuL0, secondDerivNuL1, secondDerivNuL2]
    refine le_trans (le_of_eq (by ring)) hW_lo
  have hAlgU :
      layerMixedDeriv Φ σ σ' σ'' i k x j n ≤
      mixedUp0 Φ B P z1Bound rel2 k ρk τk j n *
          ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j +
        mixedUp1 Φ B P z1Bound rel2 k ρk τk j n * σ'' (Φ.preAct σ k x j) +
        mixedUp2 Φ B P z1Bound rel2 k ρk τk j n := by
    rw [hval, mixedUp0_def, mixedUp1_def, mixedUp2_def,
      secondDerivUpsilonU_def, secondDerivUpsilonU_def, secondDerivUpsilonU_def,
      secondDerivNuU0, secondDerivNuU1, secondDerivNuU2,
      secondDerivNuL0, secondDerivNuL1, secondDerivNuL2]
    exact le_trans hW_hi (le_of_eq (by ring))
  dsimp only
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
    layerMixedDerivBound_matL, layerMixedDerivBound_matU, layerMixedDerivBound_biasL,
    layerMixedDerivBound_biasU]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor <;> linarith [hAlgL, hAlgU, hE_lo, hH_lo, hE_hi, hH_hi]

/-- Concretized scalar box bounds on row `j` of `layerMixedDeriv Φ σ σ' σ'' i k` over `B`. -/
def layerMixedDerivBox (j : Fin (Φ.dimAt (k + 1))) : IntervalBox (Φ.dimAt k) :=
  (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).concretize B

theorem layerMixedDerivBox_def (j : Fin (Φ.dimAt (k + 1))) :
    layerMixedDerivBox Φ B P z1Bound rel2 k ρk τk j =
      (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).concretize B := by rfl

theorem layerMixedDerivBox_sound (j : Fin (Φ.dimAt (k + 1))) (i : Fin Φ.inDim)
    (hz1 : (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hρ : ρk j ∈ Set.Icc (0 : ℝ) 1) (hτ : τk j ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (layerMixedDerivBox Φ B P z1Bound rel2 k ρk τk j).mem
      (fun n ↦ layerMixedDeriv Φ σ σ' σ'' i k x j n) :=
  (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).mem_concretize B x hx
    (layerMixedDerivBound_sound Φ B P z1Bound rel2 k ρk τk j i hz1 hρ hτ)

end MixedAffineStep

end MixedLayerBounds

/-! ### Theorem 2: Double-McCormick Hybrid Backprop for `∂_{x_i^2} u_θ` (Appendix B.4) -/

section SecondDerivativeBounds

/-- McCormick upper coefficient `α^{(k)}_{0, j, n}` on `∂_{x_i} z^{(k-1)}_n`
(`main.tex:1178`). -/
def secondDerivAlpha0 (z1L z1U mL mU η : ℝ) : ℝ := mcUpperA z1L z1U mL mU (1 - η)
/-- McCormick upper coefficient `α^{(k)}_{1, j, n}` on `∂_{x_i z^{(k-1)}} z^{(k)}_{j, n}`
(`main.tex:1179`). -/
def secondDerivAlpha1 (z1L z1U mL mU η : ℝ) : ℝ := mcUpperB z1L z1U mL mU (1 - η)
/-- McCormick upper coefficient `α^{(k)}_{2, j, n}` on `∂_{x_i^2} z^{(k-1)}_n`
(`main.tex:1180`). -/
def secondDerivAlpha2 (z2L z2U jL jU γ : ℝ) : ℝ := mcUpperA z2L z2U jL jU (1 - γ)
/-- McCormick upper coefficient `α^{(k)}_{3, j, n}` on `∂_{z^{(k-1)}} z^{(k)}_{j, n}`
(`main.tex:1181`). -/
def secondDerivAlpha3 (z2L z2U jL jU γ : ℝ) : ℝ := mcUpperB z2L z2U jL jU (1 - γ)
/-- Combined McCormick upper constant `α^{(k)}_{4, j, n}` (`main.tex:1182-1183`). -/
def secondDerivAlpha4 (z1L z1U mL mU z2L z2U jL jU η γ : ℝ) : ℝ :=
  mcUpperC z1L z1U mL mU (1 - η) + mcUpperC z2L z2U jL jU (1 - γ)

/-- McCormick lower coefficient `β^{(k)}_{0, j, n}` on `∂_{x_i} z^{(k-1)}_n`
(`main.tex:1186`). -/
def secondDerivBeta0 (z1L z1U mL mU ζ : ℝ) : ℝ := mcLowerA z1L z1U mL mU (1 - ζ)
/-- McCormick lower coefficient `β^{(k)}_{1, j, n}` on `∂_{x_i z^{(k-1)}} z^{(k)}_{j, n}`
(`main.tex:1187`). -/
def secondDerivBeta1 (z1L z1U mL mU ζ : ℝ) : ℝ := mcLowerB z1L z1U mL mU (1 - ζ)
/-- McCormick lower coefficient `β^{(k)}_{2, j, n}` on `∂_{x_i^2} z^{(k-1)}_n`
(`main.tex:1188`). -/
def secondDerivBeta2 (z2L z2U jL jU δ : ℝ) : ℝ := mcLowerA z2L z2U jL jU (1 - δ)
/-- McCormick lower coefficient `β^{(k)}_{3, j, n}` on `∂_{z^{(k-1)}} z^{(k)}_{j, n}`
(`main.tex:1189`). -/
def secondDerivBeta3 (z2L z2U jL jU δ : ℝ) : ℝ := mcLowerB z2L z2U jL jU (1 - δ)
/-- Combined McCormick lower constant `β^{(k)}_{4, j, n}` (`main.tex:1190-1191`). -/
def secondDerivBeta4 (z1L z1U mL mU z2L z2U jL jU ζ δ : ℝ) : ℝ :=
  mcLowerC z1L z1U mL mU (1 - ζ) + mcLowerC z2L z2U jL jU (1 - δ)

theorem secondDerivAlpha0_eq (z1L z1U mL mU η : ℝ) :
    secondDerivAlpha0 z1L z1U mL mU η = η * mU + (1 - η) * mL := by
  rw [secondDerivAlpha0, mcUpperA_def]; ring
theorem secondDerivAlpha1_eq (z1L z1U mL mU η : ℝ) :
    secondDerivAlpha1 z1L z1U mL mU η = η * z1L + (1 - η) * z1U := by
  rw [secondDerivAlpha1, mcUpperB_def]; ring
theorem secondDerivAlpha2_eq (z2L z2U jL jU γ : ℝ) :
    secondDerivAlpha2 z2L z2U jL jU γ = γ * jU + (1 - γ) * jL := by
  rw [secondDerivAlpha2, mcUpperA_def]; ring
theorem secondDerivAlpha3_eq (z2L z2U jL jU γ : ℝ) :
    secondDerivAlpha3 z2L z2U jL jU γ = γ * z2L + (1 - γ) * z2U := by
  rw [secondDerivAlpha3, mcUpperB_def]; ring
theorem secondDerivAlpha4_eq (z1L z1U mL mU z2L z2U jL jU η γ : ℝ) :
    secondDerivAlpha4 z1L z1U mL mU z2L z2U jL jU η γ =
      -η * mU * z1L - (1 - η) * mL * z1U - γ * jU * z2L - (1 - γ) * jL * z2U := by
  rw [secondDerivAlpha4, mcUpperC_def, mcUpperC_def]; ring
theorem secondDerivBeta0_eq (z1L z1U mL mU ζ : ℝ) :
    secondDerivBeta0 z1L z1U mL mU ζ = ζ * mL + (1 - ζ) * mU := by
  rw [secondDerivBeta0, mcLowerA_def]; ring
theorem secondDerivBeta1_eq (z1L z1U mL mU ζ : ℝ) :
    secondDerivBeta1 z1L z1U mL mU ζ = ζ * z1L + (1 - ζ) * z1U := by
  rw [secondDerivBeta1, mcLowerB_def]; ring
theorem secondDerivBeta2_eq (z2L z2U jL jU δ : ℝ) :
    secondDerivBeta2 z2L z2U jL jU δ = δ * jL + (1 - δ) * jU := by
  rw [secondDerivBeta2, mcLowerA_def]; ring
theorem secondDerivBeta3_eq (z2L z2U jL jU δ : ℝ) :
    secondDerivBeta3 z2L z2U jL jU δ = δ * z2L + (1 - δ) * z2U := by
  rw [secondDerivBeta3, mcLowerB_def]; ring
theorem secondDerivBeta4_eq (z1L z1U mL mU z2L z2U jL jU ζ δ : ℝ) :
    secondDerivBeta4 z1L z1U mL mU z2L z2U jL jU ζ δ =
      -ζ * mL * z1L - (1 - ζ) * mU * z1U - δ * jL * z2L - (1 - δ) * jU * z2U := by
  rw [secondDerivBeta4, mcLowerC_def, mcLowerC_def]; ring

/-- Input-substituted upper coefficient vector `α^{(k)}_{5, j, n}` (`main.tex:1264`). -/
def secondDerivAlpha5 {dX : ℕ} (a0 a1 a3 : ℝ)
    (cL cU mMatL mMatU dL dU : Fin dX → ℝ) : Fin dX → ℝ :=
  NumericalAnalysis.posPart a0 • cU + NumericalAnalysis.negPart a0 • cL +
    NumericalAnalysis.posPart a1 • mMatU + NumericalAnalysis.negPart a1 • mMatL +
    NumericalAnalysis.posPart a3 • dU + NumericalAnalysis.negPart a3 • dL

/-- Input-substituted upper bias `α^{(k)}_{6, j, n}` (`main.tex:1265`). -/
def secondDerivAlpha6 (a0 a1 a3 a4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU : ℝ) : ℝ :=
  NumericalAnalysis.posPart a0 * cBiasU + NumericalAnalysis.negPart a0 * cBiasL +
    NumericalAnalysis.posPart a1 * mBiasU + NumericalAnalysis.negPart a1 * mBiasL +
    NumericalAnalysis.posPart a3 * dBiasU + NumericalAnalysis.negPart a3 * dBiasL + a4

/-- Input-substituted lower coefficient vector `β^{(k)}_{5, j, n}` (`main.tex:1266`). -/
def secondDerivBeta5 {dX : ℕ} (b0 b1 b3 : ℝ)
    (cL cU mMatL mMatU dL dU : Fin dX → ℝ) : Fin dX → ℝ :=
  NumericalAnalysis.posPart b0 • cL + NumericalAnalysis.negPart b0 • cU +
    NumericalAnalysis.posPart b1 • mMatL + NumericalAnalysis.negPart b1 • mMatU +
    NumericalAnalysis.posPart b3 • dL + NumericalAnalysis.negPart b3 • dU

/-- Input-substituted lower bias `β^{(k)}_{6, j, n}` (`main.tex:1267`). -/
def secondDerivBeta6 (b0 b1 b3 b4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU : ℝ) : ℝ :=
  NumericalAnalysis.posPart b0 * cBiasL + NumericalAnalysis.negPart b0 * cBiasU +
    NumericalAnalysis.posPart b1 * mBiasL + NumericalAnalysis.negPart b1 * mBiasU +
    NumericalAnalysis.posPart b3 * dBiasL + NumericalAnalysis.negPart b3 * dBiasU + b4

/-- Construct the `HybridLayerStep` at stage `k` for bounding `∂_{x_i^2} z^{(k+1)}` from a box
bound `z2Box` on `∂_{x_i^2} z^{(k)}` (`main.tex:1258-1269`). -/
def secondDerivLayerStepAt (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k)) :
    HybridLayerStep (Φ.dimAt k) (Φ.dimAt (k + 1)) Φ.inDim :=
  let z1Box := (z1Bound k).concretize B
  let mBound j := layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j
  let mBox j := (mBound j).concretize B
  let jBox j := (jacBound k j).concretize B
  { beta0 := Matrix.of fun j n ↦
      secondDerivBeta2 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (δk j n)
    alpha0 := Matrix.of fun j n ↦
      secondDerivAlpha2 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (γk j n)
    beta3 := fun j n ↦
      secondDerivBeta5
        (secondDerivBeta0 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ζk j n))
        (secondDerivBeta1 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ζk j n))
        (secondDerivBeta3 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (δk j n))
        ((z1Bound k).matL n) ((z1Bound k).matU n)
        ((mBound j).matL n) ((mBound j).matU n)
        ((jacBound k j).matL n) ((jacBound k j).matU n)
    alpha3 := fun j n ↦
      secondDerivAlpha5
        (secondDerivAlpha0 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ηk j n))
        (secondDerivAlpha1 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ηk j n))
        (secondDerivAlpha3 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (γk j n))
        ((z1Bound k).matL n) ((z1Bound k).matU n)
        ((mBound j).matL n) ((mBound j).matU n)
        ((jacBound k j).matL n) ((jacBound k j).matU n)
    beta4 := fun j n ↦
      secondDerivBeta6
        (secondDerivBeta0 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ζk j n))
        (secondDerivBeta1 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ζk j n))
        (secondDerivBeta3 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (δk j n))
        (secondDerivBeta4 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n)
          (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (ζk j n) (δk j n))
        ((z1Bound k).biasL n) ((z1Bound k).biasU n)
        ((mBound j).biasL n) ((mBound j).biasU n)
        ((jacBound k j).biasL n) ((jacBound k j).biasU n)
    alpha4 := fun j n ↦
      secondDerivAlpha6
        (secondDerivAlpha0 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ηk j n))
        (secondDerivAlpha1 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n) (ηk j n))
        (secondDerivAlpha3 (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (γk j n))
        (secondDerivAlpha4 (z1Box.lo n) (z1Box.hi n) ((mBox j).lo n) ((mBox j).hi n)
          (z2Box.lo n) (z2Box.hi n) ((jBox j).lo n) ((jBox j).hi n) (ηk j n) (γk j n))
        ((z1Bound k).biasL n) ((z1Bound k).biasU n)
        ((mBound j).biasL n) ((mBound j).biasU n)
        ((jacBound k j).biasL n) ((jacBound k j).biasU n) }

theorem secondDerivAlpha5_def {dX : ℕ} (a0 a1 a3 : ℝ)
    (cL cU mMatL mMatU dL dU : Fin dX → ℝ) :
    secondDerivAlpha5 a0 a1 a3 cL cU mMatL mMatU dL dU =
      NumericalAnalysis.posPart a0 • cU + NumericalAnalysis.negPart a0 • cL +
        NumericalAnalysis.posPart a1 • mMatU + NumericalAnalysis.negPart a1 • mMatL +
        NumericalAnalysis.posPart a3 • dU + NumericalAnalysis.negPart a3 • dL := by rfl

theorem secondDerivAlpha6_def (a0 a1 a3 a4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU : ℝ) :
    secondDerivAlpha6 a0 a1 a3 a4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU =
      NumericalAnalysis.posPart a0 * cBiasU + NumericalAnalysis.negPart a0 * cBiasL +
        NumericalAnalysis.posPart a1 * mBiasU + NumericalAnalysis.negPart a1 * mBiasL +
        NumericalAnalysis.posPart a3 * dBiasU + NumericalAnalysis.negPart a3 * dBiasL + a4 := by rfl

theorem secondDerivBeta5_def {dX : ℕ} (b0 b1 b3 : ℝ)
    (cL cU mMatL mMatU dL dU : Fin dX → ℝ) :
    secondDerivBeta5 b0 b1 b3 cL cU mMatL mMatU dL dU =
      NumericalAnalysis.posPart b0 • cL + NumericalAnalysis.negPart b0 • cU +
        NumericalAnalysis.posPart b1 • mMatL + NumericalAnalysis.negPart b1 • mMatU +
        NumericalAnalysis.posPart b3 • dL + NumericalAnalysis.negPart b3 • dU := by rfl

theorem secondDerivBeta6_def (b0 b1 b3 b4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU : ℝ) :
    secondDerivBeta6 b0 b1 b3 b4 cBiasL cBiasU mBiasL mBiasU dBiasL dBiasU =
      NumericalAnalysis.posPart b0 * cBiasL + NumericalAnalysis.negPart b0 * cBiasU +
        NumericalAnalysis.posPart b1 * mBiasL + NumericalAnalysis.negPart b1 * mBiasU +
        NumericalAnalysis.posPart b3 * dBiasL + NumericalAnalysis.negPart b3 * dBiasU + b4 := by rfl

theorem secondDerivLayerStepAt_beta0 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).beta0 j n =
      let jBox := (jacBound k j).concretize B
      secondDerivBeta2 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (δk j n) := by rfl

theorem secondDerivLayerStepAt_alpha0 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).alpha0 j n =
      let jBox := (jacBound k j).concretize B
      secondDerivAlpha2 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (γk j n) := by rfl

theorem secondDerivLayerStepAt_beta3 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).beta3 j n =
      let z1Box := (z1Bound k).concretize B
      let mBound := layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j
      let mBox := mBound.concretize B
      let jBox := (jacBound k j).concretize B
      secondDerivBeta5
        (secondDerivBeta0 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ζk j n))
        (secondDerivBeta1 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ζk j n))
        (secondDerivBeta3 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (δk j n))
        ((z1Bound k).matL n) ((z1Bound k).matU n)
        (mBound.matL n) (mBound.matU n)
        ((jacBound k j).matL n) ((jacBound k j).matU n) := by rfl

theorem secondDerivLayerStepAt_alpha3 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).alpha3 j n =
      let z1Box := (z1Bound k).concretize B
      let mBound := layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j
      let mBox := mBound.concretize B
      let jBox := (jacBound k j).concretize B
      secondDerivAlpha5
        (secondDerivAlpha0 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ηk j n))
        (secondDerivAlpha1 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ηk j n))
        (secondDerivAlpha3 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (γk j n))
        ((z1Bound k).matL n) ((z1Bound k).matU n)
        (mBound.matL n) (mBound.matU n)
        ((jacBound k j).matL n) ((jacBound k j).matU n) := by rfl

theorem secondDerivLayerStepAt_beta4 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).beta4 j n =
      let z1Box := (z1Bound k).concretize B
      let mBound := layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j
      let mBox := mBound.concretize B
      let jBox := (jacBound k j).concretize B
      secondDerivBeta6
        (secondDerivBeta0 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ζk j n))
        (secondDerivBeta1 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ζk j n))
        (secondDerivBeta3 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (δk j n))
        (secondDerivBeta4 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n)
          (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (ζk j n) (δk j n))
        ((z1Bound k).biasL n) ((z1Bound k).biasU n)
        (mBound.biasL n) (mBound.biasU n)
        ((jacBound k j).biasL n) ((jacBound k j).biasU n) := by rfl

theorem secondDerivLayerStepAt_alpha4 (Φ : ANN) {σ σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ) (z2Box : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).alpha4 j n =
      let z1Box := (z1Bound k).concretize B
      let mBound := layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j
      let mBox := mBound.concretize B
      let jBox := (jacBound k j).concretize B
      secondDerivAlpha6
        (secondDerivAlpha0 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ηk j n))
        (secondDerivAlpha1 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n) (ηk j n))
        (secondDerivAlpha3 (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (γk j n))
        (secondDerivAlpha4 (z1Box.lo n) (z1Box.hi n) (mBox.lo n) (mBox.hi n)
          (z2Box.lo n) (z2Box.hi n) (jBox.lo n) (jBox.hi n) (ηk j n) (γk j n))
        ((z1Bound k).biasL n) ((z1Bound k).biasU n)
        (mBound.biasL n) (mBound.biasU n)
        ((jacBound k j).biasL n) ((jacBound k j).biasU n) := by rfl

/-- Soundness of `secondDerivLayerStepAt` at stage `k` (`k + 1 < Φ.length`). -/
theorem secondDerivLayerStepAt_sound (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ (k : ℕ), Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (hk : k + 1 < Φ.length)
    (ηk γk ζk δk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρk τk : Fin (Φ.dimAt (k + 1)) → ℝ)
    (hη : ∀ j n, ηk j n ∈ Set.Icc (0 : ℝ) 1) (hγ : ∀ j n, γk j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ j n, ζk j n ∈ Set.Icc (0 : ℝ) 1) (hδ : ∀ j n, δk j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ j, ρk j ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ j, τk j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x})
    (z2Box : IntervalBox (Φ.dimAt k)) {x : Fin Φ.inDim → ℝ} (hx : B.mem x)
    (hz2 : z2Box.mem (secondDerivPost Φ σ σ' σ'' i k x)) :
    (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).IsSoundAt
      (secondDerivPost Φ σ σ' σ'' i k x) x (secondDerivPost Φ σ σ' σ'' i (k + 1) x) := by
  rw [HybridLayerStep.isSoundAt_def]
  intro j
  rw [secondDerivPost_succ_eq_layerMixedDeriv Φ σ σ' σ'' i hk x]
  change (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).lowerEval
      (secondDerivPost Φ σ σ' σ'' i k x) x j ≤
      (layerMixedDeriv Φ σ σ' σ'' i k x j) ⬝ᵥ (firstDerivPost Φ σ σ' i k x) +
        (layerJacobian Φ σ σ' k x j) ⬝ᵥ (secondDerivPost Φ σ σ' σ'' i k x) ∧
    (layerMixedDeriv Φ σ σ' σ'' i k x j) ⬝ᵥ (firstDerivPost Φ σ σ' i k x) +
        (layerJacobian Φ σ σ' k x j) ⬝ᵥ (secondDerivPost Φ σ σ' σ'' i k x) ≤
      (secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box).upperEval
        (secondDerivPost Φ σ σ' σ'' i k x) x j
  rw [HybridLayerStep.lowerEval_apply, HybridLayerStep.upperEval_apply, dotProduct, dotProduct,
    ← Finset.sum_add_distrib]
  have hz1Box := (z1Bound k).mem_concretize B x hx hz1
  have hz1Lin := hz1 x hx
  have hmBox := layerMixedDerivBox_sound Φ B P z1Bound rel2 k ρk τk j i hz1 (hρ j) (hτ j) hx
  have hmLin := layerMixedDerivBound_sound Φ B P z1Bound rel2 k ρk τk j i hz1 (hρ j) (hτ j) x hx
  have hjBox := (jacBound k j).mem_concretize B x hx (hjac j)
  have hjLin := hjac j x hx
  let step := secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k ηk γk ζk δk ρk τk z2Box
  have hterm : ∀ n : Fin (Φ.dimAt k),
      (step.beta0 j n * secondDerivPost Φ σ σ' σ'' i k x n +
        step.beta3 j n ⬝ᵥ x + step.beta4 j n ≤
          layerMixedDeriv Φ σ σ' σ'' i k x j n * firstDerivPost Φ σ σ' i k x n +
            layerJacobian Φ σ σ' k x j n * secondDerivPost Φ σ σ' σ'' i k x n) ∧
      (layerMixedDeriv Φ σ σ' σ'' i k x j n * firstDerivPost Φ σ σ' i k x n +
          layerJacobian Φ σ σ' k x j n * secondDerivPost Φ σ σ' σ'' i k x n ≤
        step.alpha0 j n * secondDerivPost Φ σ σ' σ'' i k x n +
          step.alpha3 j n ⬝ᵥ x + step.alpha4 j n) := by
    intro n
    obtain ⟨hz1L, hz1U⟩ := hz1Box n
    obtain ⟨hmL, hmU⟩ := hmBox n
    obtain ⟨hz2L, hz2U⟩ := hz2 n
    obtain ⟨hjL, hjU⟩ := hjBox n
    obtain ⟨hz1lL, hz1lU⟩ := hz1Lin n
    obtain ⟨hmlL, hmlU⟩ := hmLin n
    obtain ⟨hjlL, hjlU⟩ := hjLin n
    rw [AffineVecBound.lowerEval_apply] at hz1lL hmlL hjlL
    rw [AffineVecBound.upperEval_apply] at hz1lU hmlU hjlU
    have hη' : 0 ≤ 1 - ηk j n ∧ 1 - ηk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hη j n).2, sub_le_self 1 (hη j n).1⟩
    have hγ' : 0 ≤ 1 - γk j n ∧ 1 - γk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hγ j n).2, sub_le_self 1 (hγ j n).1⟩
    have hζ' : 0 ≤ 1 - ζk j n ∧ 1 - ζk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hζ j n).2, sub_le_self 1 (hζ j n).1⟩
    have hδ' : 0 ≤ 1 - δk j n ∧ 1 - δk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hδ j n).2, sub_le_self 1 (hδ j n).1⟩
    have hmc1U := mul_le_mcUpper hz1L hz1U hmL hmU hη'.1 hη'.2
    have hmc1L := mcLower_le_mul hz1L hz1U hmL hmU hζ'.1 hζ'.2
    have hmc2U := mul_le_mcUpper hz2L hz2U hjL hjU hγ'.1 hγ'.2
    have hmc2L := mcLower_le_mul hz2L hz2U hjL hjU hδ'.1 hδ'.2
    let mBox := (layerMixedDerivBound Φ B P z1Bound rel2 k ρk τk j).concretize B
    have hsub_z1U := mul_le_of_bounds
      (a := secondDerivAlpha0 ((z1Bound k).concretize B |>.lo n)
        ((z1Bound k).concretize B |>.hi n) (mBox.lo n) (mBox.hi n) (ηk j n)) hz1lL hz1lU
    have hsub_mU := mul_le_of_bounds
      (a := secondDerivAlpha1 ((z1Bound k).concretize B |>.lo n)
        ((z1Bound k).concretize B |>.hi n) (mBox.lo n) (mBox.hi n) (ηk j n)) hmlL hmlU
    have hsub_jU := mul_le_of_bounds
      (a := secondDerivAlpha3 (z2Box.lo n) (z2Box.hi n)
        ((jacBound k j).concretize B |>.lo n) ((jacBound k j).concretize B |>.hi n)
        (γk j n)) hjlL hjlU
    have hsub_z1L := le_mul_of_bounds
      (a := secondDerivBeta0 ((z1Bound k).concretize B |>.lo n)
        ((z1Bound k).concretize B |>.hi n) (mBox.lo n) (mBox.hi n) (ζk j n)) hz1lL hz1lU
    have hsub_mL := le_mul_of_bounds
      (a := secondDerivBeta1 ((z1Bound k).concretize B |>.lo n)
        ((z1Bound k).concretize B |>.hi n) (mBox.lo n) (mBox.hi n) (ζk j n)) hmlL hmlU
    have hsub_jL := le_mul_of_bounds
      (a := secondDerivBeta3 (z2Box.lo n) (z2Box.hi n)
        ((jacBound k j).concretize B |>.lo n) ((jacBound k j).concretize B |>.hi n)
        (δk j n)) hjlL hjlU
    dsimp [step, mBox, secondDerivLayerStepAt, secondDerivAlpha0, secondDerivAlpha1,
      secondDerivAlpha2, secondDerivAlpha3, secondDerivAlpha4, secondDerivAlpha5, secondDerivAlpha6,
      secondDerivBeta0, secondDerivBeta1, secondDerivBeta2, secondDerivBeta3,
      secondDerivBeta4, secondDerivBeta5, secondDerivBeta6, layerMixedDerivBox]
      at hmc1U hmc1L hmc2U hmc2L hmlL hmlU hjlL hjlU
        hsub_z1U hsub_mU hsub_jU hsub_z1L hsub_mL hsub_jL ⊢
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [mul_comm _ (layerMixedDeriv _ _ _ _ _ _ _ _ _)] at hmc1U hmc1L
    rw [mul_comm _ (layerJacobian _ _ _ _ _ _ _)] at hmc2U hmc2L
    constructor <;> linarith [hmc1L, hmc2L, hsub_z1L, hsub_mL, hsub_jL,
      hmc1U, hmc2U, hsub_z1U, hsub_mU, hsub_jU]
  exact ⟨Finset.sum_le_sum fun n _ ↦ (hterm n).1,
    Finset.sum_le_sum fun n _ ↦ (hterm n).2⟩

section SecondDerivPipeline
variable (Φ : ANN) {σ σ'' : ℝ → ℝ}
  (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
  (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
  (jacBound : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
  (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (η γ ζ δ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
  (ρ τ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)

/-- Stage-by-stage constant box bounds on `∂_{x_i^2} z^{(k)}` computed recursively by hybrid
back-substitution (`∂_{x_i^2} z^{(k), L/U}`, `main.tex:1270-1325`). -/
def secondDerivHiddenBox : (k : ℕ) → IntervalBox (Φ.dimAt k)
  | 0 => ⟨0, 0, fun _ ↦ le_rfl⟩
  | k + 1 =>
    let stepsFin : (j : ℕ) → j < k + 1 →
        HybridLayerStep (Φ.dimAt j) (Φ.dimAt (j + 1)) Φ.inDim :=
      fun j _ ↦
        secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 j (η j) (γ j) (ζ j) (δ j) (ρ j) (τ j)
          (secondDerivHiddenBox j)
    let hb := hybridBackpropFin Φ.dimAt (k + 1) stepsFin (HybridLinearBound.ofReadout 1)
    (hb.toAffineVecBound 0).concretize B

/-- Stage-`k` `HybridLayerStep` for `∂_{x_i^2} z^{(k)}` fed by `secondDerivHiddenBox`. -/
def secondDerivLayerStep (k : ℕ) : HybridLayerStep (Φ.dimAt k) (Φ.dimAt (k + 1)) Φ.inDim :=
  secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k (η k) (γ k) (ζ k) (δ k) (ρ k) (τ k)
    (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k)

/-- Affine lower and upper bounds in `x` on the stage-`k` second partial derivative
`∂_{x_i^2} z^{(k)}` (`main.tex:1270-1325`). -/
def secondDerivHiddenBound (k : ℕ) : AffineVecBound (Φ.dimAt k) Φ.inDim :=
  (hybridBackprop Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) k
    (HybridLinearBound.ofReadout 1)).toAffineVecBound 0

theorem secondDerivHiddenBox_zero_lo :
    (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ 0).lo = 0 := by
  rw [secondDerivHiddenBox]

theorem secondDerivHiddenBox_zero_hi :
    (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ 0).hi = 0 := by
  rw [secondDerivHiddenBox]

theorem secondDerivLayerStep_def (k : ℕ) :
    secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k =
      secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 k
        (η k) (γ k) (ζ k) (δ k) (ρ k) (τ k)
        (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k) := by rfl

theorem secondDerivHiddenBound_def (k : ℕ) :
    secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k =
      (hybridBackprop Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) k
        (HybridLinearBound.ofReadout 1)).toAffineVecBound 0 := by rfl

theorem secondDerivWeightedFirstBox_def (k : ℕ) :
    secondDerivWeightedFirstBox Φ z1Bound B k =
      (secondDerivWeightedFirstBound Φ z1Bound k).concretize B := by rfl

theorem secondDerivSigma2Box_def (k : ℕ) :
    secondDerivSigma2Box Φ B P rel2 k =
      (secondDerivSigma2Bound Φ P rel2 k).concretize B := by rfl

/-- Concretizing `secondDerivHiddenBound` over `B` recovers `secondDerivHiddenBox` identically. -/
theorem secondDerivHiddenBound_concretize_eq (k : ℕ) :
    (secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).concretize B =
      secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k := by
  cases k with
  | zero =>
    have hsound : (secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ 0).IsSoundOn
        (fun _ ↦ (0 : Fin (Φ.dimAt 0) → ℝ)) {x | B.mem x} := by
      intro x _ r
      rw [secondDerivHiddenBound, hybridBackprop_zero,
        HybridLinearBound.toAffineVecBound_lowerEval,
        HybridLinearBound.toAffineVecBound_upperEval,
        HybridLinearBound.ofReadout_lowerEval,
        HybridLinearBound.ofReadout_upperEval, Matrix.one_mulVec]
      exact ⟨le_rfl, le_rfl⟩
    have h0r : ∀ r : Fin (Φ.dimAt 0),
        (0 : Matrix (Fin (Φ.dimAt 0)) (Fin Φ.inDim) ℝ) r = 0 := fun _ ↦ rfl
    ext r
    · rw [AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def, secondDerivHiddenBound,
        hybridBackprop_zero, HybridLinearBound.toAffineVecBound_matL,
        HybridLinearBound.toAffineVecBound_biasL, HybridLinearBound.ofReadout_matX_L,
        HybridLinearBound.ofReadout_matU_L, HybridLinearBound.ofReadout_biasL,
        Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, h0r r, vecPos_def, vecNeg_def]
      simp [secondDerivHiddenBox]
    · rw [AffineVecBound.concretize_hi_eq B _ hsound r, IntervalBox.affineBoxMax_def,
        secondDerivHiddenBound, hybridBackprop_zero, HybridLinearBound.toAffineVecBound_matU,
        HybridLinearBound.toAffineVecBound_biasU, HybridLinearBound.ofReadout_matX_U,
        HybridLinearBound.ofReadout_matU_U, HybridLinearBound.ofReadout_biasU,
        Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, h0r r, vecPos_def, vecNeg_def]
      simp [secondDerivHiddenBox]
  | succ k' =>
    rw [secondDerivHiddenBound, secondDerivHiddenBox]
    have heq := hybridBackpropFin_eq_hybridBackprop (dOut := Φ.dimAt (k' + 1)) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (k' + 1)
      (fun j _ ↦ secondDerivLayerStepAt Φ B P z1Bound jacBound rel2 j (η j) (γ j) (ζ j) (δ j)
        (ρ j) (τ j) (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ j))
      (fun _ _ ↦ rfl) (HybridLinearBound.ofReadout 1)
    rw [heq]

/-- Soundness of `secondDerivHiddenBound` and `secondDerivHiddenBox` for
`secondDerivPost Φ σ σ' σ'' i k` over `{x | B.mem x}` for every stage `k < Φ.length`. -/
theorem secondDerivHiddenBound_sound {σ' : ℝ → ℝ}
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x}) :
    ∀ k < Φ.length,
      (secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).IsSoundOn
        (secondDerivPost Φ σ σ' σ'' i k) {x | B.mem x} ∧
      ∀ x : Fin Φ.inDim → ℝ, B.mem x →
        (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).mem
          (secondDerivPost Φ σ σ' σ'' i k x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hlin : (secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).IsSoundOn
        (secondDerivPost Φ σ σ' σ'' i k) {x | B.mem x} := by
      intro x hx j
      rw [secondDerivHiddenBound, HybridLinearBound.toAffineVecBound_lowerEval,
        HybridLinearBound.toAffineVecBound_upperEval, ← secondDerivPost_zero Φ σ σ' σ'' i x]
      refine hybridBackprop_sound Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) k
        (HybridLinearBound.ofReadout 1) (fun m ↦ secondDerivPost Φ σ σ' σ'' i m x) x
        (secondDerivPost Φ σ σ' σ'' i k x) ?_ ?_ j
      · intro m hm
        have hm_lt : m < Φ.length := lt_trans hm hk
        have hbox_m := (ih m hm hm_lt).2 x hx
        exact secondDerivLayerStepAt_sound Φ B P z1Bound jacBound rel2 m (by omega)
          (η m) (γ m) (ζ m) (δ m) (ρ m) (τ m) (hη m) (hγ m) (hζ m) (hδ m) (hρ m) (hτ m) i
          (hz1 m hm_lt) (hjac m (by omega))
          (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ m) hx hbox_m
      · intro r
        rw [HybridLinearBound.ofReadout_lowerEval, HybridLinearBound.ofReadout_upperEval,
          Matrix.one_mulVec]
        exact ⟨le_rfl, le_rfl⟩
    refine ⟨hlin, fun x hx ↦ ?_⟩
    rw [← secondDerivHiddenBound_concretize_eq]
    exact (secondDerivHiddenBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).mem_concretize
      B x hx hlin

theorem secondDerivHiddenBox_sound {σ' : ℝ → ℝ}
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x})
    {k : ℕ} (hk : k < Φ.length) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k).mem
      (secondDerivPost Φ σ σ' σ'' i k x) :=
  (secondDerivHiddenBound_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
    hη hγ hζ hδ hρ hτ i hz1 hjac k hk).2 x hx

/-- Coupled hybrid linear bound at the readout layer for `∂_{x_i^2} u_θ` before instantiating
`u₀ = 0`. -/
def secondDerivHybridBound : HybridLinearBound Φ.outDim (Φ.dimAt 0) Φ.inDim :=
  hybridBackpropReadout (Φ.length - 1) Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ)

/-- Affine lower and upper bounds `∂_{x_i^2} u^{L/U}_θ` in **Theorem 2**
(`\label{thm:second_derivative_bounds}`, `main.tex:1140-1153`) on `∂_{x_i^2} u_θ(x)`. -/
def secondDerivBound : AffineVecBound Φ.outDim Φ.inDim :=
  (secondDerivHybridBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).toAffineVecBound 0

theorem secondDerivHybridBound_def :
    secondDerivHybridBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ =
      hybridBackpropReadout (Φ.length - 1) Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
        (outputWeightMatrix Φ) := by rfl

theorem secondDerivBound_def :
    secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ =
      (secondDerivHybridBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).toAffineVecBound
        0 := by rfl

/-- Soundness of `secondDerivBound` for `secondDerivOut Φ σ σ' σ'' i` over `B`. -/
theorem secondDerivOut_bound_sound {σ' : ℝ → ℝ}
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x}) :
    (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).IsSoundOn
      (secondDerivOut Φ σ σ' σ'' i) {x | B.mem x} := by
  intro x hx j
  rw [secondDerivBound, HybridLinearBound.toAffineVecBound_lowerEval,
    HybridLinearBound.toAffineVecBound_upperEval, secondDerivHybridBound,
    secondDerivOut_def, ← outputWeightMatrix_mulVec_eq,
    ← secondDerivPost_zero Φ σ σ' σ'' i x]
  exact hybridBackpropReadout_sound (Φ.length - 1) Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ)
    (fun k ↦ secondDerivPost Φ σ σ' σ'' i k x) x
    (fun k _ ↦
      have hk_len : k + 1 < Φ.length := by have := Φ.one_le_length; omega
      secondDerivLayerStepAt_sound Φ B P z1Bound jacBound rel2 k hk_len
        (η k) (γ k) (ζ k) (δ k) (ρ k) (τ k) (hη k) (hγ k) (hζ k) (hδ k) (hρ k) (hτ k) i
        (hz1 k (Nat.lt_of_succ_lt hk_len)) (hjac k hk_len)
        (secondDerivHiddenBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ k) hx
        (secondDerivHiddenBox_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
          hη hγ hζ hδ hρ hτ i hz1 hjac (Nat.lt_of_succ_lt hk_len) hx)) j

/-- **Theorem 2** (`\label{thm:second_derivative_bounds}`, `main.tex:1140-1383`) with explicit
`σ'`, `σ''`, and 1st-order affine bounds `z1Bound`, `jacBound`: `secondDerivBound` is sound for
`partialDeriv2 i (Φ.realize σ)` over `{x | B.mem x}`. -/
theorem secondDerivBound_sound {σ' : ℝ → ℝ}
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x}) :
    (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).IsSoundOn
      (partialDeriv2 i (Φ.realize σ)) {x | B.mem x} := by
  intro x hx j
  rw [partialDeriv2_realize_eq' Φ hσ' hσ'' i x]
  exact secondDerivOut_bound_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
    hη hγ hζ hδ hρ hτ i hz1 hjac x hx j

/-- Distributed coordinate form `hybridBackpropReadoutAvg` for **Theorem 2**
(`main.tex:1147-1148, 1329-1382`) under `Φ.HasPosDims`. Since `∂_{x_i^2} z^{(0)} = 0`, the
`u₀`-contribution vanishes identically (omitting the spurious `\psi^{(1), L/U}_{0, j, i}` term
printed in `main.tex`; see `erratum_appB4_thm2_psi0_counterexample`), yielding
`∑ r, (ψ^{(1), L/U}_{1, j, r} ⬝ᵥ x + ψ^{(1), L/U}_{2, j, r})`. -/
theorem secondDerivBound_eq_coordSum (hpos : Φ.HasPosDims)
    (x : Fin Φ.inDim → ℝ) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ)
    (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).lowerEval x j =
        ∑ r : Fin (Φ.dimAt 0), (cb.coeffX_L j r ⬝ᵥ x + cb.coeffBias_L j r) ∧
      (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).upperEval x j =
        ∑ r : Fin (Φ.dimAt 0), (cb.coeffX_U j r ⬝ᵥ x + cb.coeffBias_U j r) := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  obtain ⟨heqL, heqU⟩ := hybridBackpropReadoutAvg_eq (Φ.length - 1) Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
    (outputWeightMatrix Φ) hdim 0 x
  rw [secondDerivBound, HybridLinearBound.toAffineVecBound_lowerEval,
    HybridLinearBound.toAffineVecBound_upperEval, secondDerivHybridBound]
  have heqL_j := congrFun heqL j
  have heqU_j := congrFun heqU j
  rw [HybridCoordBound.lowerEval_apply] at heqL_j
  rw [HybridCoordBound.upperEval_apply] at heqU_j
  simp only [Pi.zero_apply, mul_zero, zero_add] at heqL_j heqU_j
  exact ⟨heqL_j.symm, heqU_j.symm⟩

/-- Closed-form constant global box bounds `[κ^{(2), L}_j, κ^{(2), U}_j]` on `∂_{x_i^2} u_θ`
over `B` (second-order analog of Lemma B.1, `main.tex:572, 1387-1405`). -/
def secondDerivGlobalBox : IntervalBox Φ.outDim :=
  (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).concretize B

theorem secondDerivGlobalBox_def :
    secondDerivGlobalBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ =
      (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).concretize B := by rfl

theorem secondDerivGlobalBox_sound {σ' : ℝ → ℝ}
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x})
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (secondDerivGlobalBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).mem
      (partialDeriv2 i (Φ.realize σ) x) :=
  (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).mem_concretize B x hx
    (secondDerivBound_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
      hσ' hσ'' hη hγ hζ hδ hρ hτ i hz1 hjac)

theorem secondDerivGlobalBox_lo_coordSum (hpos : Φ.HasPosDims) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ)
    let BL : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_L j r₀ r
    (secondDerivGlobalBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).lo j =
      vecPos BL ⬝ᵥ B.lo + vecNeg BL ⬝ᵥ B.hi +
        ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_L j r := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  have heq := toLinearBound_hybridBackpropAvg Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (Φ.length - 1)
    (HybridCoordBound.ofReadout (outputWeightMatrix Φ)) hdim
  change ((secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).concretize B).lo j = _
  rw [AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def, secondDerivBound,
    HybridLinearBound.toAffineVecBound_matL, HybridLinearBound.toAffineVecBound_biasL,
    secondDerivHybridBound]
  have hread : hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ) =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
        (outputWeightMatrix Φ)).toLinearBound := by
    rw [hybridBackpropReadout_def, hybridBackpropReadoutAvg_def, heq]; simp
  rw [hread, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
    HybridCoordBound.toLinearBound_biasL_apply]
  rw [show (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
      (outputWeightMatrix Φ)).toLinearBound.matX_L j =
      fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0),
        (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
          (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
          (outputWeightMatrix Φ)).coeffX_L j r₀ r from
    funext fun r ↦ HybridCoordBound.toLinearBound_matX_L_apply _ j r]

theorem secondDerivGlobalBox_hi_coordSum {σ' : ℝ → ℝ} (hpos : Φ.HasPosDims)
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn (firstDerivPost Φ σ σ' i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length →
      ∀ j, (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ σ' k x j n) {x | B.mem x})
    (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ)
    let BU : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_U j r₀ r
    (secondDerivGlobalBox Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).hi j =
      vecPos BU ⬝ᵥ B.hi + vecNeg BU ⬝ᵥ B.lo +
        ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_U j r := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  have heq := toLinearBound_hybridBackpropAvg Φ.dimAt
    (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (Φ.length - 1)
    (HybridCoordBound.ofReadout (outputWeightMatrix Φ)) hdim
  have hsound := secondDerivBound_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
    hσ' hσ'' hη hγ hζ hδ hρ hτ i hz1 hjac
  change ((secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).concretize B).hi j = _
  rw [AffineVecBound.concretize_hi_eq B _ hsound j, IntervalBox.affineBoxMax_def, secondDerivBound,
    HybridLinearBound.toAffineVecBound_matU, HybridLinearBound.toAffineVecBound_biasU,
    secondDerivHybridBound]
  have hread : hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ) (outputWeightMatrix Φ) =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
        (outputWeightMatrix Φ)).toLinearBound := by
    rw [hybridBackpropReadout_def, hybridBackpropReadoutAvg_def, heq]; simp
  rw [hread, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
    HybridCoordBound.toLinearBound_biasU_apply]
  rw [show (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
      (outputWeightMatrix Φ)).toLinearBound.matX_U j =
      fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0),
        (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
          (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
          (outputWeightMatrix Φ)).coeffX_U j r₀ r from
    funext fun r ↦ HybridCoordBound.toLinearBound_matX_U_apply _ j r]

end SecondDerivPipeline

/-- **Theorem 2** (`\label{thm:second_derivative_bounds}`, `main.tex:418-431, 1140-1383`) for
any `C^2` activation `σ`: `secondDerivBound` is sound for `partialDeriv2 i (Φ.realize σ)` over
`B`. -/
theorem partialDeriv2_realize_bounds (Φ : ANN) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
    (jacBound : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (iteratedDeriv 2 σ) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (η γ ζ δ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ τ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ : ∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim)
    (hz1 : ∀ k < Φ.length,
      (z1Bound k).IsSoundOn (firstDerivPost Φ σ (deriv σ) i k) {x | B.mem x})
    (hjac : ∀ k, k + 1 < Φ.length → ∀ j,
      (jacBound k j).IsSoundOn (fun x n ↦ layerJacobian Φ σ (deriv σ) k x j n) {x | B.mem x})
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) (j : Fin Φ.outDim) :
    (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).lowerEval x j ≤
        partialDeriv2 i (Φ.realize σ) x j ∧
      partialDeriv2 i (Φ.realize σ) x j ≤
        (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).upperEval x j := by
  have hσ' : ∀ y : ℝ, HasDerivAt σ (deriv σ y) y := fun y ↦
    ((hσ.differentiable (by decide) : Differentiable ℝ σ) y).hasDerivAt
  have hσ'' : ∀ y : ℝ, HasDerivAt (deriv σ) (iteratedDeriv 2 σ y) y := fun y ↦ by
    have hdiff : Differentiable ℝ (deriv σ) := by
      simpa [iteratedDeriv_one] using
        hσ.differentiable_iteratedDeriv 1 (by decide : ((1 : ℕ) : WithTop ℕ∞) < 2)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff y).hasDerivAt
  exact secondDerivBound_sound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ
    hσ' hσ'' hη hγ hζ hδ hρ hτ i hz1 hjac x hx j

section EndToEnd
variable (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
  (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
  (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
  (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
  (i : Fin Φ.inDim)

/-- End-to-end affine lower and upper bounds on `∂_{x_i^2} u_θ` plugging Assumption 1 (`P`) and
Theorem 1 (`firstDerivHiddenBound`, `layerJacobianBound`) into Theorem 2. -/
def secondDerivEndToEndBound : AffineVecBound Φ.outDim Φ.inDim :=
  secondDerivBound Φ B P (firstDerivHiddenBound Φ B P rel1 η₁ ζ₁ i)
    (layerJacobianBound Φ P rel1) rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂

/-- End-to-end closed-form box bounds on `∂_{x_i^2} u_θ` over `B`. -/
def secondDerivEndToEndBox : IntervalBox Φ.outDim :=
  (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).concretize B

theorem secondDerivEndToEndBound_def :
    secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i =
      secondDerivBound Φ B P (firstDerivHiddenBound Φ B P rel1 η₁ ζ₁ i)
        (layerJacobianBound Φ P rel1) rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ := by rfl

theorem secondDerivEndToEndBox_def :
    secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i =
      (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).concretize B := by rfl

theorem secondDerivEndToEndBound_sound
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1) :
    (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).IsSoundOn
      (partialDeriv2 i (Φ.realize σ)) {x | B.mem x} :=
  secondDerivBound_sound Φ B P (firstDerivHiddenBound Φ B P rel1 η₁ ζ₁ i)
    (layerJacobianBound Φ P rel1) rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂
    hσ' hσ'' hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ i
    (fun k hk ↦ (firstDerivHiddenBound_sound Φ B P rel1 η₁ ζ₁ hη₁ hζ₁ i k hk).1)
    (fun k _ j ↦ layerJacobianBound_sound Φ P rel1 k j)

theorem secondDerivEndToEndBox_sound
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).mem
      (partialDeriv2 i (Φ.realize σ) x) :=
  (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).mem_concretize B x hx
    (secondDerivEndToEndBound_sound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i
      hσ' hσ'' hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂)

end EndToEnd

end SecondDerivativeBounds

end

end Papers.arxiv_2305_10157
