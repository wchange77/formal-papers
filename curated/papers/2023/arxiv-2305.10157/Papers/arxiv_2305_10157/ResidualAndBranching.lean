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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2305_10157.GreedyBranching
public import Papers.arxiv_2305_10157.PartialDerivatives

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Residual Relaxations and PDE Case Studies (`arXiv:2305.10157v1`)

Formalizes Sections 4.2 and 5.1 of
*Efficient Error Certification for Physics-Informed Neural Networks* (`arXiv:2305.10157v1`) under
standard Lean axioms, and re-exports Section 4.3 (`GreedyBranching`):

- **Section 4.2 (`main.tex:524-540, 572-573`)**: `ResidualEnvelope`, sign-aware affine
  substitution (`substResidualAffineBound`), and box concretization (`substResidualBoxBounds`,
  `residual_sq_le_of_substResidualBoxBounds`).
- **Section 5.1 (`main.tex:539, 649-678`)**: concrete PDE residual relaxations and parameters
  for Burgers, 1D Nonlinear Schrödinger, 1D Allen–Cahn, and 1D Diffusion–Sorption (`1 ≤ R`
  guard, monotonicity, concavity,
  `LinearRelaxation`).
- **Section 4.3 / Algorithm 1 (`\label{alg:greedy_input_branching}`, `main.tex:541-587`)**:
  re-exported via `public import Papers.arxiv_2305_10157.GreedyBranching`.

## Source notes

- Section 5.1 (`main.tex:677` vs. `707`, Diffusion–Sorption): prose states `u(t, 0) = 0`, whereas
  Table 1 certifies `|u_\theta(t, 0) - 1|^2` (PDEBench); this module formalizes the PDE residual
  operator `diffusionSorptionResidual` and its relaxation `diffusionSorptionEnvelope`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-! ### Section 4.2: General Linear Residual Envelopes and Squared Error Certification -/

section LinearResidualEnvelopes

/-- Linear lower and upper residual envelopes
`f^L(x) = constL + ∑ m, coeffL m * g m x` and `f^U(x) = constU + ∑ m, coeffU m * g m x`
over `k` component functions `g : Fin k → (Fin d₀ → ℝ) → ℝ` (`main.tex:535-539`). -/
@[ext]
structure ResidualEnvelope (k : ℕ) where
  /-- Constant offset `μ₀^L` of the lower envelope. -/
  constL : ℝ
  /-- Linear coefficients `μ^L` of the lower envelope. -/
  coeffL : Fin k → ℝ
  /-- Constant offset `μ₀^U` of the upper envelope. -/
  constU : ℝ
  /-- Linear coefficients `μ^U` of the upper envelope. -/
  coeffU : Fin k → ℝ

namespace ResidualEnvelope

/-- `ResidualEnvelope k` is nontrivial for every `k : ℕ`. -/
instance instNontrivial {k : ℕ} : Nontrivial (ResidualEnvelope k) :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, fun h ↦ by
    have h0 : (0 : ℝ) = 1 := congrArg constL h; norm_num at h0⟩⟩

/-- Evaluate the lower linear envelope `constL + ∑ m, coeffL m * vals m`. -/
def lowerEval {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) : ℝ :=
  E.constL + ∑ m : Fin k, E.coeffL m * vals m

/-- Evaluate the upper linear envelope `constU + ∑ m, coeffU m * vals m`. -/
def upperEval {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) : ℝ :=
  E.constU + ∑ m : Fin k, E.coeffU m * vals m

/-- Definitional formula for `ResidualEnvelope.lowerEval`. -/
theorem lowerEval_def {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) :
    E.lowerEval vals = E.constL + ∑ m : Fin k, E.coeffL m * vals m := by rfl

/-- Definitional formula for `ResidualEnvelope.upperEval`. -/
theorem upperEval_def {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) :
    E.upperEval vals = E.constU + ∑ m : Fin k, E.coeffU m * vals m := by rfl

@[simp, grind =]
lemma lowerEval_mk {k : ℕ} (cL cU : ℝ) (μL μU vals : Fin k → ℝ) :
    (ResidualEnvelope.mk cL μL cU μU).lowerEval vals = cL + ∑ m : Fin k, μL m * vals m := by rfl

@[simp, grind =]
lemma upperEval_mk {k : ℕ} (cL cU : ℝ) (μL μU vals : Fin k → ℝ) :
    (ResidualEnvelope.mk cL μL cU μU).upperEval vals = cU + ∑ m : Fin k, μU m * vals m := by rfl

/-- Soundness of `E : ResidualEnvelope k` for `f` over `g : Fin k → (Fin d₀ → ℝ) → ℝ` on `C`. -/
def IsSoundOn {k d₀ : ℕ} (E : ResidualEnvelope k) (f : (Fin d₀ → ℝ) → ℝ)
    (g : Fin k → (Fin d₀ → ℝ) → ℝ) (C : Set (Fin d₀ → ℝ)) : Prop :=
  ∀ x ∈ C, E.lowerEval (fun m ↦ g m x) ≤ f x ∧ f x ≤ E.upperEval (fun m ↦ g m x)

/-- Definitional characterization of `ResidualEnvelope.IsSoundOn`. -/
theorem isSoundOn_def {k d₀ : ℕ} (E : ResidualEnvelope k) (f : (Fin d₀ → ℝ) → ℝ)
    (g : Fin k → (Fin d₀ → ℝ) → ℝ) (C : Set (Fin d₀ → ℝ)) :
    E.IsSoundOn f g C ↔
      ∀ x ∈ C, E.lowerEval (fun m ↦ g m x) ≤ f x ∧ f x ≤ E.upperEval (fun m ↦ g m x) := by rfl

/-- View `E : ResidualEnvelope k` as an `AffineVecBound 1 k`. -/
def toAffineVecBound {k : ℕ} (E : ResidualEnvelope k) : AffineVecBound 1 k where
  matL := Matrix.of fun _ m ↦ E.coeffL m
  matU := Matrix.of fun _ m ↦ E.coeffU m
  biasL := fun _ ↦ E.constL
  biasU := fun _ ↦ E.constU

@[grind =]
lemma toAffineVecBound_lowerEval {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) :
    E.toAffineVecBound.lowerEval vals 0 = E.lowerEval vals := by
  rw [AffineVecBound.lowerEval_apply, toAffineVecBound, lowerEval_def]
  simp only [dotProduct, Matrix.of_apply]; ring

@[grind =]
lemma toAffineVecBound_upperEval {k : ℕ} (E : ResidualEnvelope k) (vals : Fin k → ℝ) :
    E.toAffineVecBound.upperEval vals 0 = E.upperEval vals := by
  rw [AffineVecBound.upperEval_apply, toAffineVecBound, upperEval_def]
  simp only [dotProduct, Matrix.of_apply]; ring

end ResidualEnvelope

/-- Construct a scalar `AffineVecBound 1 d₀` from lower and upper slope vectors and offsets. -/
def affineBoundOfScalar {d₀ : ℕ} (vL vU : Fin d₀ → ℝ) (cL cU : ℝ) : AffineVecBound 1 d₀ where
  matL := Matrix.of fun _ j ↦ vL j
  matU := Matrix.of fun _ j ↦ vU j
  biasL := fun _ ↦ cL
  biasU := fun _ ↦ cU

@[grind =]
lemma affineBoundOfScalar_lowerEval {d₀ : ℕ} (vL vU : Fin d₀ → ℝ) (cL cU : ℝ) (x : Fin d₀ → ℝ) :
    (affineBoundOfScalar vL vU cL cU).lowerEval x 0 = vL ⬝ᵥ x + cL := by
  rw [AffineVecBound.lowerEval_apply]; rfl

@[grind =]
lemma affineBoundOfScalar_upperEval {d₀ : ℕ} (vL vU : Fin d₀ → ℝ) (cL cU : ℝ) (x : Fin d₀ → ℝ) :
    (affineBoundOfScalar vL vU cL cU).upperEval x 0 = vU ⬝ᵥ x + cU := by
  rw [AffineVecBound.upperEval_apply]; rfl

/-- Stack `k` scalar affine bounds `gBounds : Fin k → AffineVecBound 1 d₀` into
`AffineVecBound k d₀`. -/
def stackAffineVecBounds {k d₀ : ℕ} (gBounds : Fin k → AffineVecBound 1 d₀) :
    AffineVecBound k d₀ where
  matL := Matrix.of fun m j ↦ (gBounds m).matL 0 j
  matU := Matrix.of fun m j ↦ (gBounds m).matU 0 j
  biasL := fun m ↦ (gBounds m).biasL 0
  biasU := fun m ↦ (gBounds m).biasU 0

@[grind =]
lemma stackAffineVecBounds_lowerEval {k d₀ : ℕ} (gBounds : Fin k → AffineVecBound 1 d₀)
    (x : Fin d₀ → ℝ) (m : Fin k) :
    (stackAffineVecBounds gBounds).lowerEval x m = (gBounds m).lowerEval x 0 := by
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.lowerEval_apply]; rfl

@[grind =]
lemma stackAffineVecBounds_upperEval {k d₀ : ℕ} (gBounds : Fin k → AffineVecBound 1 d₀)
    (x : Fin d₀ → ℝ) (m : Fin k) :
    (stackAffineVecBounds gBounds).upperEval x m = (gBounds m).upperEval x 0 := by
  rw [AffineVecBound.upperEval_apply, AffineVecBound.upperEval_apply]; rfl

/-- Soundness of `stackAffineVecBounds` for `fun x m ↦ g m x`. -/
theorem stackAffineVecBounds_soundOn {k d₀ : ℕ} {g : Fin k → (Fin d₀ → ℝ) → ℝ}
    {C : Set (Fin d₀ → ℝ)} (gBounds : Fin k → AffineVecBound 1 d₀)
    (hg : ∀ m : Fin k, (gBounds m).IsSoundOn (fun x _ ↦ g m x) C) :
    (stackAffineVecBounds gBounds).IsSoundOn (fun x m ↦ g m x) C := fun x hx m ↦ by
  rw [stackAffineVecBounds_lowerEval, stackAffineVecBounds_upperEval]; exact hg m x hx 0

/-- Sign-aware affine substitution (`main.tex:572`): substitutes sound `AffineVecBound 1 d₀`
bounds for each component `g m` into `E : ResidualEnvelope k`. -/
def substResidualAffineBound {k d₀ : ℕ} (E : ResidualEnvelope k)
    (gBounds : Fin k → AffineVecBound 1 d₀) : AffineVecBound 1 d₀ :=
  E.toAffineVecBound.comp (stackAffineVecBounds gBounds)

private lemma substAffine_sum {k d₀ : ℕ} (aL aU : Fin k → ℝ)
    (gBounds : Fin k → AffineVecBound 1 d₀) (x : Fin d₀ → ℝ) :
    (∑ c : Fin d₀, (∑ m : Fin k, aL m * (gBounds m).matL 0 c +
        ∑ m : Fin k, aU m * (gBounds m).matU 0 c) * x c) +
      ((∑ m : Fin k, aL m * (gBounds m).biasL 0) +
      (∑ m : Fin k, aU m * (gBounds m).biasU 0)) =
    ∑ m : Fin k, (aL m * (gBounds m).lowerEval x 0 + aU m * (gBounds m).upperEval x 0) := by
  have h1 : ∀ c : Fin d₀, (∑ m : Fin k, aL m * (gBounds m).matL 0 c +
      ∑ m : Fin k, aU m * (gBounds m).matU 0 c) * x c =
      ∑ m : Fin k, (aL m * ((gBounds m).matL 0 c * x c) +
        aU m * ((gBounds m).matU 0 c * x c)) := fun c ↦ by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  simp_rw [h1]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, dotProduct, dotProduct,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Lower affine evaluation formula for `substResidualAffineBound` via `NumericalAnalysis.posPart`
and `NumericalAnalysis.negPart`. -/
theorem substResidualAffineBound_lowerEval {k d₀ : ℕ} (E : ResidualEnvelope k)
    (gBounds : Fin k → AffineVecBound 1 d₀) (x : Fin d₀ → ℝ) :
    (substResidualAffineBound E gBounds).lowerEval x 0 =
      (∑ m : Fin k, (NumericalAnalysis.posPart (E.coeffL m) * (gBounds m).lowerEval x 0 +
        NumericalAnalysis.negPart (E.coeffL m) * (gBounds m).upperEval x 0)) + E.constL := by
  rw [substResidualAffineBound, AffineVecBound.lowerEval_apply, AffineVecBound.comp_def]
  simp only [dotProduct, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply, Matrix.mulVec_apply,
    Matrix.row_apply, ResidualEnvelope.toAffineVecBound, stackAffineVecBounds, Matrix.of_apply,
    matPos_apply, matNeg_apply]
  linarith [substAffine_sum (fun m ↦ NumericalAnalysis.posPart (E.coeffL m))
    (fun m ↦ NumericalAnalysis.negPart (E.coeffL m)) gBounds x]

/-- Upper affine evaluation formula for `substResidualAffineBound` via `NumericalAnalysis.posPart`
and `NumericalAnalysis.negPart`. -/
theorem substResidualAffineBound_upperEval {k d₀ : ℕ} (E : ResidualEnvelope k)
    (gBounds : Fin k → AffineVecBound 1 d₀) (x : Fin d₀ → ℝ) :
    (substResidualAffineBound E gBounds).upperEval x 0 =
      (∑ m : Fin k, (NumericalAnalysis.posPart (E.coeffU m) * (gBounds m).upperEval x 0 +
        NumericalAnalysis.negPart (E.coeffU m) * (gBounds m).lowerEval x 0)) + E.constU := by
  rw [substResidualAffineBound, AffineVecBound.upperEval_apply, AffineVecBound.comp_def]
  simp only [dotProduct, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply, Matrix.mulVec_apply,
    Matrix.row_apply, ResidualEnvelope.toAffineVecBound, stackAffineVecBounds, Matrix.of_apply,
    matPos_apply, matNeg_apply]
  have hsum := substAffine_sum (fun m ↦ NumericalAnalysis.negPart (E.coeffU m))
    (fun m ↦ NumericalAnalysis.posPart (E.coeffU m)) gBounds x
  have hcomm : (∑ c : Fin d₀, (∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) *
        (gBounds m).matU 0 c + ∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) *
        (gBounds m).matL 0 c) * x c) +
      ((∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) * (gBounds m).biasU 0 +
        ∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) * (gBounds m).biasL 0) + E.constU) =
      ((∑ c : Fin d₀, (∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) *
        (gBounds m).matL 0 c + ∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) *
        (gBounds m).matU 0 c) * x c) +
      ((∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) * (gBounds m).biasL 0) +
        (∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) * (gBounds m).biasU 0))) +
      E.constU := by
    have hc : ∀ c : Fin d₀, (∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) *
        (gBounds m).matU 0 c + ∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) *
        (gBounds m).matL 0 c) * x c =
        (∑ m : Fin k, NumericalAnalysis.negPart (E.coeffU m) * (gBounds m).matL 0 c +
        ∑ m : Fin k, NumericalAnalysis.posPart (E.coeffU m) * (gBounds m).matU 0 c) * x c :=
      fun _ ↦ by ring
    simp_rw [hc]; ring
  linarith [hcomm, hsum, show ∑ m : Fin k, (NumericalAnalysis.negPart (E.coeffU m) *
      (gBounds m).lowerEval x 0 + NumericalAnalysis.posPart (E.coeffU m) *
      (gBounds m).upperEval x 0) = ∑ m : Fin k, (NumericalAnalysis.posPart (E.coeffU m) *
      (gBounds m).upperEval x 0 + NumericalAnalysis.negPart (E.coeffU m) *
      (gBounds m).lowerEval x 0) from Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Soundness of sign-aware affine substitution (`substResidualAffineBound`) on `C`. -/
theorem substResidualAffineBound_soundOn {k d₀ : ℕ} {E : ResidualEnvelope k}
    {f : (Fin d₀ → ℝ) → ℝ} {g : Fin k → (Fin d₀ → ℝ) → ℝ} {C : Set (Fin d₀ → ℝ)}
    {gBounds : Fin k → AffineVecBound 1 d₀} (hE : E.IsSoundOn f g C)
    (hg : ∀ m : Fin k, (gBounds m).IsSoundOn (fun x _ ↦ g m x) C) :
    (substResidualAffineBound E gBounds).IsSoundOn (fun x _ ↦ f x) C := by
  intro x hx j; rw [Fin.eq_zero j]
  have hstack := stackAffineVecBounds_soundOn gBounds hg x hx
  have hE' : ∀ i : Fin 1,
      E.toAffineVecBound.lowerEval (fun m ↦ g m x) i ≤ (fun _ _ ↦ f x) x i ∧
        (fun _ _ ↦ f x) x i ≤ E.toAffineVecBound.upperEval (fun m ↦ g m x) i := fun i ↦ by
    rw [Fin.eq_zero i, ResidualEnvelope.toAffineVecBound_lowerEval,
      ResidualEnvelope.toAffineVecBound_upperEval]; exact hE x hx
  exact AffineVecBound.comp_sound E.toAffineVecBound (stackAffineVecBounds gBounds) hstack hE' 0

/-- Closed-form constant interval bounds `[f_lb, f_ub]` obtained by concretizing
`substResidualAffineBound E gBounds` over `B : IntervalBox d₀` (`main.tex:572-573`). -/
def substResidualBoxBounds {k d₀ : ℕ} (E : ResidualEnvelope k)
    (gBounds : Fin k → AffineVecBound 1 d₀) (B : IntervalBox d₀) : ℝ × ℝ :=
  let Ab := substResidualAffineBound E gBounds
  (B.affineBoxMin (Ab.matL 0) (Ab.biasL 0), B.affineBoxMax (Ab.matU 0) (Ab.biasU 0))

/-- Witness evaluation identity for `substResidualBoxBounds`. -/
theorem substResidualBoxBounds_eq_witness {k d₀ : ℕ} (E : ResidualEnvelope k)
    (gBounds : Fin k → AffineVecBound 1 d₀) (B : IntervalBox d₀) :
    let Ab := substResidualAffineBound E gBounds
    substResidualBoxBounds E gBounds B =
      (Ab.lowerEval (B.minWitness (Ab.matL 0)) 0,
       Ab.upperEval (B.maxWitness (Ab.matU 0)) 0) := by
  dsimp only [substResidualBoxBounds]
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
    B.dotProduct_minWitness_add, B.dotProduct_maxWitness_add]

/-- Soundness of `substResidualBoxBounds` over `B : IntervalBox d₀`. -/
theorem substResidualBoxBounds_sound {k d₀ : ℕ} {E : ResidualEnvelope k}
    {f : (Fin d₀ → ℝ) → ℝ} {g : Fin k → (Fin d₀ → ℝ) → ℝ}
    {gBounds : Fin k → AffineVecBound 1 d₀} (B : IntervalBox d₀)
    (hE : E.IsSoundOn f g {x | B.mem x})
    (hg : ∀ m : Fin k, (gBounds m).IsSoundOn (fun x _ ↦ g m x) {x | B.mem x})
    {x : Fin d₀ → ℝ} (hx : B.mem x) :
    (substResidualBoxBounds E gBounds B).1 ≤ f x ∧
      f x ≤ (substResidualBoxBounds E gBounds B).2 := by
  have hAb := substResidualAffineBound_soundOn hE hg x hx 0
  have hmin := B.affineBoxMin_le ((substResidualAffineBound E gBounds).matL 0)
    ((substResidualAffineBound E gBounds).biasL 0) hx
  have hmax := B.le_affineBoxMax ((substResidualAffineBound E gBounds).matU 0)
    ((substResidualAffineBound E gBounds).biasU 0) hx
  rw [AffineVecBound.lowerEval_apply] at hAb; rw [AffineVecBound.upperEval_apply] at hAb
  exact ⟨le_trans hmin hAb.1, le_trans hAb.2 hmax⟩

/-- Squared residual error bound `|f x|^2 ≤ max (f_lb^2) (f_ub^2)` over `B`. -/
theorem residual_sq_le_of_substResidualBoxBounds {k d₀ : ℕ} {E : ResidualEnvelope k}
    {f : (Fin d₀ → ℝ) → ℝ} {g : Fin k → (Fin d₀ → ℝ) → ℝ}
    {gBounds : Fin k → AffineVecBound 1 d₀} (B : IntervalBox d₀)
    (hE : E.IsSoundOn f g {x | B.mem x})
    (hg : ∀ m : Fin k, (gBounds m).IsSoundOn (fun x _ ↦ g m x) {x | B.mem x})
    {x : Fin d₀ → ℝ} (hx : B.mem x) :
    |f x| ^ 2 ≤
      max ((substResidualBoxBounds E gBounds B).1 ^ 2)
        ((substResidualBoxBounds E gBounds B).2 ^ 2) :=
  let hE_b := substResidualBoxBounds_sound B hE hg hx
  sq_le_max_sq_of_mem_Icc hE_b.1 hE_b.2

end LinearResidualEnvelopes

/-! ### Section 5.1: Concrete PDE Residual Relaxations -/

section PDERelaxations

private def intervalSqLo (a b : ℝ) : ℝ := if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2)

private def intervalSqHi (a b : ℝ) : ℝ := max (a ^ 2) (b ^ 2)

private lemma intervalSqLo_le_sq {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    intervalSqLo a b ≤ t ^ 2 :=
  (RealInterval.mem_sq (I := ⟨a, b, le_trans ha hb⟩) ⟨ha, hb⟩).1

private lemma sq_le_intervalSqHi {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    t ^ 2 ≤ intervalSqHi a b :=
  (RealInterval.mem_sq (I := ⟨a, b, le_trans ha hb⟩) ⟨ha, hb⟩).2

private lemma sq_tangent_le (d t : ℝ) : 2 * d * t - d ^ 2 ≤ t ^ 2 := by
  nlinarith [sq_nonneg (t - d)]

private lemma sq_le_secant {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    t ^ 2 ≤ (a + b) * t - a * b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-! #### (a) Burgers' Equation (`\label{eq:burgers}`, `main.tex:539, 649-654`) -/

/-- Canonical initial condition `u_0(x) = -sin(π x)` for 1D Burgers' equation (`main.tex:654`). -/
@[expose] def burgersInit (x : ℝ) : ℝ := -Real.sin (Real.pi * x)

/-- Canonical spatial domain `[-1, 1]` for 1D Burgers' equation (`main.tex:649`). -/
@[expose] def burgersSpatialBox : IntervalBox 1 where
  lo := ![-1]; hi := ![1]; le := fun i ↦ by fin_cases i; norm_num

/-- Canonical space-time domain `[0, 1] × [-1, 1]` for 1D Burgers' equation (`main.tex:649`). -/
@[expose] def burgersSpaceTimeBox : IntervalBox 2 := spaceTimeBox 1 zero_le_one burgersSpatialBox

/-- Canonical `PINNProblem 1` specification for 1D Burgers' equation (`main.tex:649-654`). -/
@[expose] def burgersProblem : PINNProblem 1 where
  T := 1
  D_set := {xHat | burgersSpatialBox.mem xHat}
  boundaryD := {![-1], ![1]}
  u0 xHat := burgersInit (xHat 0)
  a := 1; b := 0; normalVec _ := 0; ub _ _ := 0
  N_op v y := v y * partialDeriv 1 v y - burgersViscosity * partialDeriv2 1 v y

/-- Equivalence between `burgersProblem`'s PDE residual and `burgersResidual burgersViscosity`. -/
theorem burgersProblem_residual_eq (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    pdeResidual burgersProblem.N_op u x = burgersResidual burgersViscosity u x :=
  (burgersResidual_eq_pdeResidual burgersViscosity u x).symm

/-- Active component tuple `(u, ∂_t u, ∂_x u, ∂_{x^2} u)` for Burgers' equation
(`main.tex:539`). -/
@[expose] def burgersComponents (u : (Fin 2 → ℝ) → ℝ) : Fin 4 → (Fin 2 → ℝ) → ℝ :=
  ![u, partialDeriv 0 u, partialDeriv 1 u, partialDeriv2 1 u]

/-- McCormick linear residual envelope for Burgers' equation (`main.tex:539`). -/
@[expose] def burgersResidualEnvelope (ν uL uU uxL uxU η ζ : ℝ) : ResidualEnvelope 4 where
  constL := mcLowerC uL uU uxL uxU ζ
  coeffL := ![mcLowerA uL uU uxL uxU ζ, 1, mcLowerB uL uU uxL uxU ζ, -ν]
  constU := mcUpperC uL uU uxL uxU η
  coeffU := ![mcUpperA uL uU uxL uxU η, 1, mcUpperB uL uU uxL uxU η, -ν]

/-- Soundness of `burgersResidualEnvelope` for `burgersResidual ν u` on `C`. -/
theorem burgersResidualEnvelope_sound (ν uL uU uxL uxU η ζ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (C : Set (Fin 2 → ℝ))
    (hu : ∀ x ∈ C, uL ≤ u x ∧ u x ≤ uU)
    (hux : ∀ x ∈ C, uxL ≤ partialDeriv 1 u x ∧ partialDeriv 1 u x ≤ uxU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (burgersResidualEnvelope ν uL uU uxL uxU η ζ).IsSoundOn
      (burgersResidual ν u) (burgersComponents u) C := by
  intro x hx
  have hmcL := mcLower_le_mul (hu x hx).1 (hu x hx).2 (hux x hx).1 (hux x hx).2 hζ0 hζ1
  have hmcU := mul_le_mcUpper (hu x hx).1 (hu x hx).2 (hux x hx).1 (hux x hx).2 hη0 hη1
  rw [ResidualEnvelope.lowerEval_def, ResidualEnvelope.upperEval_def,
    burgersResidual_eq_pdeResidual, pdeResidual_apply]
  simp only [burgersResidualEnvelope, burgersComponents, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  constructor <;> linarith

/-- Closed-form box bounds on `burgersResidual ν u` over `B : IntervalBox 2`
(`main.tex:572-573`). -/
@[expose] def burgersResidualBoxBounds (ν uL uU uxL uxU η ζ : ℝ)
    (gBounds : Fin 4 → AffineVecBound 1 2) (B : IntervalBox 2) : ℝ × ℝ :=
  substResidualBoxBounds (burgersResidualEnvelope ν uL uU uxL uxU η ζ) gBounds B

/-- Soundness and squared-error certification for `burgersResidualBoxBounds`. -/
theorem burgersResidual_sq_le_of_boxBounds {ν uL uU uxL uxU η ζ : ℝ}
    {u : (Fin 2 → ℝ) → ℝ} {gBounds : Fin 4 → AffineVecBound 1 2} (B : IntervalBox 2)
    (hu : ∀ x, B.mem x → uL ≤ u x ∧ u x ≤ uU)
    (hux : ∀ x, B.mem x → uxL ≤ partialDeriv 1 u x ∧ partialDeriv 1 u x ≤ uxU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hg : ∀ m : Fin 4,
      (gBounds m).IsSoundOn (fun x _ ↦ burgersComponents u m x) {x | B.mem x})
    {x : Fin 2 → ℝ} (hx : B.mem x) :
    let res := burgersResidualBoxBounds ν uL uU uxL uxU η ζ gBounds B
    (res.1 ≤ burgersResidual ν u x ∧ burgersResidual ν u x ≤ res.2) ∧
      |burgersResidual ν u x| ^ 2 ≤ max (res.1 ^ 2) (res.2 ^ 2) :=
  let hE := burgersResidualEnvelope_sound ν uL uU uxL uxU η ζ u {x | B.mem x}
    hu hux hη0 hη1 hζ0 hζ1
  ⟨substResidualBoxBounds_sound B hE hg hx, residual_sq_le_of_substResidualBoxBounds B hE hg hx⟩

/-! #### (b) 1D Nonlinear Schrödinger Equation (`main.tex:658-662`) -/

/-- Real part of the 1D Nonlinear Schrödinger residual (`main.tex:660`):
`-∂_t u_im + 0.5 ∂_{xx} u_re + (u_re^2 + u_im^2) u_re`. -/
def schrodingerResidualRe (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  -partialDeriv 0 (fun y ↦ u y 1) x + 0.5 * partialDeriv2 1 (fun y ↦ u y 0) x +
    ((u x 0) ^ 2 + (u x 1) ^ 2) * (u x 0)

/-- Imaginary part of the 1D Nonlinear Schrödinger residual (`main.tex:660`):
`∂_t u_re + 0.5 ∂_{xx} u_im + (u_re^2 + u_im^2) u_im`. -/
def schrodingerResidualIm (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partialDeriv 0 (fun y ↦ u y 0) x + 0.5 * partialDeriv2 1 (fun y ↦ u y 1) x +
    ((u x 0) ^ 2 + (u x 1) ^ 2) * (u x 1)

/-- Six active scalar components `(u_re, u_im, ∂_t u_re, ∂_t u_im, ∂_{xx} u_re, ∂_{xx} u_im)`
for the 1D Nonlinear Schrödinger equation (`main.tex:660`). -/
def schrodingerComponents (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Fin 6 → (Fin 2 → ℝ) → ℝ :=
  ![fun y ↦ u y 0, fun y ↦ u y 1,
    partialDeriv 0 (fun y ↦ u y 0), partialDeriv 0 (fun y ↦ u y 1),
    partialDeriv2 1 (fun y ↦ u y 0), partialDeriv2 1 (fun y ↦ u y 1)]

private def cubicTermEnvelopeCoeffs (sL sU a0 b0 a1 b1 η ζ : ℝ) (isFirst : Bool) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let vL := if isFirst then a0 else a1; let vU := if isFirst then b0 else b1
  let d0 := (a0 + b0) / 2; let d1 := (a1 + b1) / 2
  let aL := mcLowerA sL sU vL vU ζ; let bL := mcLowerB sL sU vL vU ζ
  let aU := mcUpperA sL sU vL vU η; let bU := mcUpperB sL sU vL vU η
  let α0L := NumericalAnalysis.posPart aL * (2 * d0) +
    NumericalAnalysis.negPart aL * (a0 + b0) + (if isFirst then bL else 0)
  let α1L := NumericalAnalysis.posPart aL * (2 * d1) +
    NumericalAnalysis.negPart aL * (a1 + b1) + (if isFirst then 0 else bL)
  let γL := NumericalAnalysis.posPart aL * (-(d0 ^ 2 + d1 ^ 2)) +
    NumericalAnalysis.negPart aL * (-(a0 * b0 + a1 * b1)) + mcLowerC sL sU vL vU ζ
  let α0U := NumericalAnalysis.posPart aU * (a0 + b0) +
    NumericalAnalysis.negPart aU * (2 * d0) + (if isFirst then bU else 0)
  let α1U := NumericalAnalysis.posPart aU * (a1 + b1) +
    NumericalAnalysis.negPart aU * (2 * d1) + (if isFirst then 0 else bU)
  let γU := NumericalAnalysis.posPart aU * (-(a0 * b0 + a1 * b1)) +
    NumericalAnalysis.negPart aU * (-(d0 ^ 2 + d1 ^ 2)) + mcUpperC sL sU vL vU η
  (γL, α0L, α1L, γU, α0U, α1U)

private lemma cubicTermEnvelopeCoeffs_sound {a0 b0 a1 b1 η ζ u0 u1 : ℝ}
    (hu0 : a0 ≤ u0 ∧ u0 ≤ b0) (hu1 : a1 ≤ u1 ∧ u1 ≤ b1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (isFirst : Bool) :
    let sL := intervalSqLo a0 b0 + intervalSqLo a1 b1
    let sU := intervalSqHi a0 b0 + intervalSqHi a1 b1
    let e := cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst
    let v := if isFirst then u0 else u1
    e.1 + e.2.1 * u0 + e.2.2.1 * u1 ≤ (u0 ^ 2 + u1 ^ 2) * v ∧
      (u0 ^ 2 + u1 ^ 2) * v ≤ e.2.2.2.1 + e.2.2.2.2.1 * u0 + e.2.2.2.2.2 * u1 := by
  dsimp only
  set s := u0 ^ 2 + u1 ^ 2
  set sL := intervalSqLo a0 b0 + intervalSqLo a1 b1
  set sU := intervalSqHi a0 b0 + intervalSqHi a1 b1
  have hs_box : sL ≤ s ∧ s ≤ sU :=
    ⟨add_le_add (intervalSqLo_le_sq hu0.1 hu0.2) (intervalSqLo_le_sq hu1.1 hu1.2),
      add_le_add (sq_le_intervalSqHi hu0.1 hu0.2) (sq_le_intervalSqHi hu1.1 hu1.2)⟩
  set d0 := (a0 + b0) / 2; set d1 := (a1 + b1) / 2
  have hs_linL : 2 * d0 * u0 + 2 * d1 * u1 - (d0 ^ 2 + d1 ^ 2) ≤ s := by
    linarith [sq_tangent_le d0 u0, sq_tangent_le d1 u1]
  have hs_linU : s ≤ (a0 + b0) * u0 + (a1 + b1) * u1 - (a0 * b0 + a1 * b1) := by
    linarith [sq_le_secant hu0.1 hu0.2, sq_le_secant hu1.1 hu1.2]
  set v := if isFirst then u0 else u1
  set vL := if isFirst then a0 else a1; set vU := if isFirst then b0 else b1
  have hv_box : vL ≤ v ∧ v ≤ vU := by cases isFirst <;> [exact hu1; exact hu0]
  have hmcL := mcLower_le_mul hs_box.1 hs_box.2 hv_box.1 hv_box.2 hζ0 hζ1
  have hmcU := mul_le_mcUpper hs_box.1 hs_box.2 hv_box.1 hv_box.2 hη0 hη1
  set aL := mcLowerA sL sU vL vU ζ; set bL := mcLowerB sL sU vL vU ζ
  set cL := mcLowerC sL sU vL vU ζ; set aU := mcUpperA sL sU vL vU η
  set bU := mcUpperB sL sU vL vU η; set cU := mcUpperC sL sU vL vU η
  have hs_subL := le_mul_of_bounds (a := aL) hs_linL hs_linU
  have hs_subU := mul_le_of_bounds (a := aU) hs_linL hs_linU
  constructor
  · have hv_split : (if isFirst = true then bL else 0) * u0 +
        (if isFirst = true then 0 else bL) * u1 = bL * v := by cases isFirst <;> simp [v]
    have hcalc : (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).1 +
        (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).2.1 * u0 +
        (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).2.2.1 * u1 =
        (NumericalAnalysis.posPart aL * (2 * d0 * u0 + 2 * d1 * u1 - (d0 ^ 2 + d1 ^ 2)) +
          NumericalAnalysis.negPart aL * ((a0 + b0) * u0 + (a1 + b1) * u1 -
            (a0 * b0 + a1 * b1))) + bL * v + cL := by
      rw [← hv_split]; simp only [cubicTermEnvelopeCoeffs]; ring
    rw [hcalc]; linarith
  · have hv_split : (if isFirst = true then bU else 0) * u0 +
        (if isFirst = true then 0 else bU) * u1 = bU * v := by cases isFirst <;> simp [v]
    have hcalc : (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).2.2.2.1 +
        (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).2.2.2.2.1 * u0 +
        (cubicTermEnvelopeCoeffs sL sU a0 b0 a1 b1 η ζ isFirst).2.2.2.2.2 * u1 =
        (NumericalAnalysis.posPart aU * ((a0 + b0) * u0 + (a1 + b1) * u1 -
            (a0 * b0 + a1 * b1)) + NumericalAnalysis.negPart aU *
            (2 * d0 * u0 + 2 * d1 * u1 - (d0 ^ 2 + d1 ^ 2))) + bU * v + cU := by
      rw [← hv_split]; simp only [cubicTermEnvelopeCoeffs]; ring
    rw [hcalc]; linarith

/-- Sound linear residual envelope for `schrodingerResidualRe` (`main.tex:660`). -/
def schrodingerResidualEnvelopeRe (u0L u0U u1L u1U η ζ : ℝ) : ResidualEnvelope 6 :=
  let sL := intervalSqLo u0L u0U + intervalSqLo u1L u1U
  let sU := intervalSqHi u0L u0U + intervalSqHi u1L u1U
  let e := cubicTermEnvelopeCoeffs sL sU u0L u0U u1L u1U η ζ true
  { constL := e.1, coeffL := ![e.2.1, e.2.2.1, 0, -1, 0.5, 0]
    constU := e.2.2.2.1, coeffU := ![e.2.2.2.2.1, e.2.2.2.2.2, 0, -1, 0.5, 0] }

/-- Sound linear residual envelope for `schrodingerResidualIm` (`main.tex:660`). -/
def schrodingerResidualEnvelopeIm (u0L u0U u1L u1U η ζ : ℝ) : ResidualEnvelope 6 :=
  let sL := intervalSqLo u0L u0U + intervalSqLo u1L u1U
  let sU := intervalSqHi u0L u0U + intervalSqHi u1L u1U
  let e := cubicTermEnvelopeCoeffs sL sU u0L u0U u1L u1U η ζ false
  { constL := e.1, coeffL := ![e.2.1, e.2.2.1, 1, 0, 0, 0.5]
    constU := e.2.2.2.1, coeffU := ![e.2.2.2.2.1, e.2.2.2.2.2, 1, 0, 0, 0.5] }

/-- Soundness of `schrodingerResidualEnvelopeRe` on any domain `C`. -/
theorem schrodingerResidualEnvelopeRe_sound (u0L u0U u1L u1U η ζ : ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (C : Set (Fin 2 → ℝ))
    (hu0 : ∀ x ∈ C, u0L ≤ u x 0 ∧ u x 0 ≤ u0U)
    (hu1 : ∀ x ∈ C, u1L ≤ u x 1 ∧ u x 1 ≤ u1U)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (schrodingerResidualEnvelopeRe u0L u0U u1L u1U η ζ).IsSoundOn
      (schrodingerResidualRe u) (schrodingerComponents u) C := by
  intro x hx
  have hc := cubicTermEnvelopeCoeffs_sound (hu0 x hx) (hu1 x hx) hη0 hη1 hζ0 hζ1 true
  simp only [ite_true] at hc
  simp only [ResidualEnvelope.lowerEval_def, ResidualEnvelope.upperEval_def,
    schrodingerResidualEnvelopeRe, Fin.sum_univ_six, schrodingerComponents, schrodingerResidualRe,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> linarith [hc.1, hc.2]

/-- Soundness of `schrodingerResidualEnvelopeIm` on any domain `C`. -/
theorem schrodingerResidualEnvelopeIm_sound (u0L u0U u1L u1U η ζ : ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (C : Set (Fin 2 → ℝ))
    (hu0 : ∀ x ∈ C, u0L ≤ u x 0 ∧ u x 0 ≤ u0U)
    (hu1 : ∀ x ∈ C, u1L ≤ u x 1 ∧ u x 1 ≤ u1U)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (schrodingerResidualEnvelopeIm u0L u0U u1L u1U η ζ).IsSoundOn
      (schrodingerResidualIm u) (schrodingerComponents u) C := by
  intro x hx
  have hc := cubicTermEnvelopeCoeffs_sound (hu0 x hx) (hu1 x hx) hη0 hη1 hζ0 hζ1 false
  simp only [Bool.false_eq_true, ite_false] at hc
  simp only [ResidualEnvelope.lowerEval_def, ResidualEnvelope.upperEval_def,
    schrodingerResidualEnvelopeIm, Fin.sum_univ_six, schrodingerComponents, schrodingerResidualIm,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> linarith [hc.1, hc.2]

/-- Complex residual norm-squared bound `|f_re|^2 + |f_im|^2` over `B : IntervalBox 2`. -/
theorem schrodingerResidualNormSq_le {u0L u0U u1L u1U η ζ : ℝ}
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {gBounds : Fin 6 → AffineVecBound 1 2}
    (B : IntervalBox 2)
    (hu0 : ∀ x, B.mem x → u0L ≤ u x 0 ∧ u x 0 ≤ u0U)
    (hu1 : ∀ x, B.mem x → u1L ≤ u x 1 ∧ u x 1 ≤ u1U)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hg : ∀ m : Fin 6,
      (gBounds m).IsSoundOn (fun x _ ↦ schrodingerComponents u m x) {x | B.mem x})
    {x : Fin 2 → ℝ} (hx : B.mem x) :
    let re := substResidualBoxBounds (schrodingerResidualEnvelopeRe u0L u0U u1L u1U η ζ) gBounds B
    let im := substResidualBoxBounds (schrodingerResidualEnvelopeIm u0L u0U u1L u1U η ζ) gBounds B
    schrodingerResidualRe u x ^ 2 + schrodingerResidualIm u x ^ 2 ≤
      max (re.1 ^ 2) (re.2 ^ 2) + max (im.1 ^ 2) (im.2 ^ 2) :=
  let hre := substResidualBoxBounds_sound B (schrodingerResidualEnvelopeRe_sound u0L u0U u1L u1U
    η ζ u {x | B.mem x} hu0 hu1 hη0 hη1 hζ0 hζ1) hg hx
  let him := substResidualBoxBounds_sound B (schrodingerResidualEnvelopeIm_sound u0L u0U u1L u1U
    η ζ u {x | B.mem x} hu0 hu1 hη0 hη1 hζ0 hζ1) hg hx
  sq_add_sq_le_max_sq_of_mem_Icc hre.1 hre.2 him.1 him.2

/-! #### (c) 1D Allen–Cahn Equation (`\label{eq:allan_cahn}`, `main.tex:665-670`) -/

/-- Canonical reaction coefficient `ρ = 5` for 1D Allen–Cahn (`main.tex:670`). -/
def allenCahnRho : ℝ := 5

/-- Canonical diffusion coefficient `ν = 10^{-4}` for 1D Allen–Cahn (`main.tex:670`). -/
def allenCahnNu : ℝ := (1 : ℝ) / 10000

/-- Canonical initial datum `u_0(x) = x^2 cos(π x)` for 1D Allen–Cahn (`main.tex:670`). -/
def allenCahnInit (x : ℝ) : ℝ := x ^ 2 * Real.cos (Real.pi * x)

/-- Residual of the 1D Allen–Cahn equation (`\label{eq:allan_cahn}`, `main.tex:668`). -/
def allenCahnResidual (ρ ν : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  timeDeriv u x + ρ * u x * (u x ^ 2 - 1) - ν * partialDeriv2 1 u x

/-- Active component tuple `(u, ∂_t u, ∂_{x^2} u)` for the 1D Allen–Cahn equation. -/
def allenCahnComponents (u : (Fin 2 → ℝ) → ℝ) : Fin 3 → (Fin 2 → ℝ) → ℝ :=
  ![u, timeDeriv u, partialDeriv2 1 u]

/-- Two-stage McCormick `LinearRelaxation` of `s ↦ s * (s^2 - 1)` on `[uL, uU]`. -/
def allenCahnCubicRelaxation (uL uU η ζ : ℝ) (_hle : uL ≤ uU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    LinearRelaxation (fun s ↦ s * (s ^ 2 - 1)) uL uU :=
  let wL := intervalSqLo uL uU - 1; let wU := intervalSqHi uL uU - 1; let d := (uL + uU) / 2
  let aL := mcLowerA uL uU wL wU ζ; let bL := mcLowerB uL uU wL wU ζ
  let cL := mcLowerC uL uU wL wU ζ; let aU := mcUpperA uL uU wL wU η
  let bU := mcUpperB uL uU wL wU η; let cU := mcUpperC uL uU wL wU η
  { lower :=
      ⟨aL + NumericalAnalysis.posPart bL * (2 * d) + NumericalAnalysis.negPart bL * (uL + uU),
       NumericalAnalysis.posPart bL * (-(d ^ 2 + 1)) +
         NumericalAnalysis.negPart bL * (-(uL * uU + 1)) + cL⟩
    upper :=
      ⟨aU + NumericalAnalysis.posPart bU * (uL + uU) + NumericalAnalysis.negPart bU * (2 * d),
       NumericalAnalysis.posPart bU * (-(uL * uU + 1)) +
         NumericalAnalysis.negPart bU * (-(d ^ 2 + 1)) + cU⟩
    lower_le := fun s hs ↦ by
      have hwL := sub_le_sub_right (intervalSqLo_le_sq hs.1 hs.2) 1
      have hwU := sub_le_sub_right (sq_le_intervalSqHi hs.1 hs.2) 1
      have hmc := mcLower_le_mul hs.1 hs.2 hwL hwU hζ0 hζ1
      have hsub := le_mul_of_bounds (a := bL) (show 2 * d * s - (d ^ 2 + 1) ≤ s ^ 2 - 1 by
        linarith [sq_tangent_le d s]) (show s ^ 2 - 1 ≤ (uL + uU) * s - (uL * uU + 1) by
        linarith [sq_le_secant hs.1 hs.2])
      rw [AffineFun.eval_mk]; linarith
    le_upper := fun s hs ↦ by
      have hwL := sub_le_sub_right (intervalSqLo_le_sq hs.1 hs.2) 1
      have hwU := sub_le_sub_right (sq_le_intervalSqHi hs.1 hs.2) 1
      have hmc := mul_le_mcUpper hs.1 hs.2 hwL hwU hη0 hη1
      have hsub := mul_le_of_bounds (a := bU) (show 2 * d * s - (d ^ 2 + 1) ≤ s ^ 2 - 1 by
        linarith [sq_tangent_le d s]) (show s ^ 2 - 1 ≤ (uL + uU) * s - (uL * uU + 1) by
        linarith [sq_le_secant hs.1 hs.2])
      rw [AffineFun.eval_mk]; linarith }

/-- Construct an Allen–Cahn `ResidualEnvelope 3` from any `LinearRelaxation` of
`s ↦ s * (s^2 - 1)` on `[uL, uU]`. -/
def allenCahnEnvelopeOfRelax (ρ ν uL uU : ℝ)
    (R : LinearRelaxation (fun s ↦ s * (s ^ 2 - 1)) uL uU) : ResidualEnvelope 3 where
  constL := NumericalAnalysis.posPart ρ * R.lower.intercept +
    NumericalAnalysis.negPart ρ * R.upper.intercept
  coeffL := ![NumericalAnalysis.posPart ρ * R.lower.slope +
    NumericalAnalysis.negPart ρ * R.upper.slope, 1, -ν]
  constU := NumericalAnalysis.posPart ρ * R.upper.intercept +
    NumericalAnalysis.negPart ρ * R.lower.intercept
  coeffU := ![NumericalAnalysis.posPart ρ * R.upper.slope +
    NumericalAnalysis.negPart ρ * R.lower.slope, 1, -ν]

/-- Soundness of `allenCahnEnvelopeOfRelax` for `allenCahnResidual ρ ν u` on `C`. -/
theorem allenCahnEnvelopeOfRelax_sound (ρ ν uL uU : ℝ)
    (R : LinearRelaxation (fun s ↦ s * (s ^ 2 - 1)) uL uU)
    (u : (Fin 2 → ℝ) → ℝ) (C : Set (Fin 2 → ℝ))
    (hu : ∀ x ∈ C, uL ≤ u x ∧ u x ≤ uU) :
    (allenCahnEnvelopeOfRelax ρ ν uL uU R).IsSoundOn
      (allenCahnResidual ρ ν u) (allenCahnComponents u) C := by
  intro x hx
  have hlo := le_mul_of_bounds (a := ρ) (R.lower_le (u x) (hu x hx)) (R.le_upper (u x) (hu x hx))
  have hhi := mul_le_of_bounds (a := ρ) (R.lower_le (u x) (hu x hx)) (R.le_upper (u x) (hu x hx))
  simp only [ResidualEnvelope.lowerEval_def, ResidualEnvelope.upperEval_def,
    allenCahnEnvelopeOfRelax, allenCahnComponents, allenCahnResidual, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, AffineFun.eval_def] at *
  constructor <;> linarith

/-- Squared residual error bound for Allen–Cahn over `B : IntervalBox 2`. -/
theorem allenCahnResidual_sq_le {ρ ν uL uU : ℝ}
    (R : LinearRelaxation (fun s ↦ s * (s ^ 2 - 1)) uL uU)
    {u : (Fin 2 → ℝ) → ℝ} {gBounds : Fin 3 → AffineVecBound 1 2} (B : IntervalBox 2)
    (hu : ∀ x, B.mem x → uL ≤ u x ∧ u x ≤ uU)
    (hg : ∀ m : Fin 3, (gBounds m).IsSoundOn (fun x _ ↦ allenCahnComponents u m x) {x | B.mem x})
    {x : Fin 2 → ℝ} (hx : B.mem x) :
    let res := substResidualBoxBounds (allenCahnEnvelopeOfRelax ρ ν uL uU R) gBounds B
    (res.1 ≤ allenCahnResidual ρ ν u x ∧ allenCahnResidual ρ ν u x ≤ res.2) ∧
      |allenCahnResidual ρ ν u x| ^ 2 ≤ max (res.1 ^ 2) (res.2 ^ 2) :=
  let hE := allenCahnEnvelopeOfRelax_sound ρ ν uL uU R u {x | B.mem x} hu
  ⟨substResidualBoxBounds_sound B hE hg hx, residual_sq_le_of_substResidualBoxBounds B hE hg hx⟩

/-! #### (d) 1D Diffusion–Sorption Equation (`main.tex:672-677`) -/

/-- Canonical effective diffusion coefficient `D = 5 × 10^{-4}` (`main.tex:677`). -/
def diffSorpDeff : ℝ := (5 : ℝ) / 10000

/-- Canonical porosity `φ = 0.29` (`main.tex:677`). -/
def diffSorpPhi : ℝ := (29 : ℝ) / 100

/-- Canonical bulk density `ρ_s = 2880` (`main.tex:677`). -/
def diffSorpRhoS : ℝ := 2880

/-- Canonical Freundlich parameter `k = 3.5 × 10^{-4}` (`main.tex:677`). -/
def diffSorpKf : ℝ := (35 : ℝ) / 100000

/-- Canonical Freundlich exponent `n_f = 0.874` (`main.tex:677`). -/
def diffSorpNf : ℝ := (874 : ℝ) / 1000

/-- Retardation factor `R(u) = 1 + ((1 - φ) / φ) * ρ_s * k_f * n_f * u^(n_f - 1)` (`main.tex:677`).
Meaningful on `u > 0`, guarding the `0` totalization of `Real.rpow` at `u ≤ 0`. -/
def retardationFactor (φ ρ_s k_f n_f u : ℝ) : ℝ :=
  1 + ((1 - φ) / φ) * ρ_s * k_f * n_f * Real.rpow u (n_f - 1)

/-- Residual of the 1D Diffusion–Sorption equation (`main.tex:675`). -/
def diffusionSorptionResidual (D_eff φ ρ_s k_f n_f : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  timeDeriv u x - (D_eff / retardationFactor φ ρ_s k_f n_f (u x)) * partialDeriv2 1 u x

/-- Active component tuple `(u, ∂_t u, ∂_{x^2} u)` for the 1D Diffusion–Sorption equation. -/
def diffusionSorptionComponents (u : (Fin 2 → ℝ) → ℝ) : Fin 3 → (Fin 2 → ℝ) → ℝ :=
  ![u, timeDeriv u, partialDeriv2 1 u]

/-- Totalization guard: for `0 < φ < 1`, `0 ≤ ρ_s`, `0 ≤ k_f`, `0 < n_f`, `0 < u`,
`1 ≤ R(u)` (hence `0 < R(u)` and `R(u) ≠ 0`). -/
theorem one_le_retardationFactor {φ ρ_s k_f n_f u : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f) (hn0 : 0 < n_f) (hu : 0 < u) :
    1 ≤ retardationFactor φ ρ_s k_f n_f u := by
  have hfrac : 0 ≤ (1 - φ) / φ := div_nonneg (sub_nonneg.mpr hφ1.le) hφ0.le
  have hrpow : 0 ≤ Real.rpow u (n_f - 1) := (Real.rpow_pos_of_pos hu _).le
  have hprod : 0 ≤ ((1 - φ) / φ) * ρ_s * k_f * n_f * Real.rpow u (n_f - 1) := by positivity
  rw [retardationFactor]; linarith

/-- Verification that the canonical PDEBench Diffusion–Sorption constants are valid. -/
theorem diffSorpParams_valid :
    0 ≤ diffSorpDeff ∧ 0 < diffSorpPhi ∧ diffSorpPhi < 1 ∧ 0 ≤ diffSorpRhoS ∧
      0 ≤ diffSorpKf ∧ 0 < diffSorpNf ∧ diffSorpNf ≤ 1 := by
  norm_num [diffSorpDeff, diffSorpPhi, diffSorpRhoS, diffSorpKf, diffSorpNf]

/-- Monotonicity of `u ↦ D_eff / R(u)` on `(0, ∞)`. -/
theorem diffusionCoeff_monotoneOn {D_eff φ ρ_s k_f n_f : ℝ}
    (hD : 0 ≤ D_eff) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f)
    (hn0 : 0 < n_f) (hn1 : n_f ≤ 1) :
    MonotoneOn (fun u ↦ D_eff / retardationFactor φ ρ_s k_f n_f u) (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ h₁₂
  have hrpow : Real.rpow u₂ (n_f - 1) ≤ Real.rpow u₁ (n_f - 1) :=
    Real.rpow_le_rpow_of_nonpos hu₁ h₁₂ (sub_nonpos.mpr hn1)
  have hc : 0 ≤ ((1 - φ) / φ) * ρ_s * k_f * n_f := by
    have hfrac : 0 ≤ (1 - φ) / φ := div_nonneg (sub_nonneg.mpr hφ1.le) hφ0.le; positivity
  have hR_le : retardationFactor φ ρ_s k_f n_f u₂ ≤ retardationFactor φ ρ_s k_f n_f u₁ := by
    rw [retardationFactor, retardationFactor]; linarith [mul_le_mul_of_nonneg_left hrpow hc]
  exact div_le_div_of_nonneg_left hD
    (lt_of_lt_of_le zero_lt_one (one_le_retardationFactor hφ0 hφ1 hρ hk hn0 hu₂)) hR_le

private lemma hasDerivAt_diffusionCoeff {D_eff φ ρ_s k_f n_f u : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f) (hn0 : 0 < n_f)
    (hu : 0 < u) :
    let c := ((1 - φ) / φ) * ρ_s * k_f * n_f
    HasDerivAt (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s)
      (D_eff * c * (1 - n_f) /
        (Real.rpow u (1 - n_f / 2) + c * Real.rpow u (n_f / 2)) ^ 2) u := by
  intro c
  have hrp : HasDerivAt (fun s ↦ Real.rpow s (n_f - 1))
      ((n_f - 1) * Real.rpow u ((n_f - 1) - 1)) u :=
    Real.hasDerivAt_rpow_const (x := u) (p := n_f - 1) (Or.inl hu.ne')
  have hR : HasDerivAt (retardationFactor φ ρ_s k_f n_f)
      (c * ((n_f - 1) * Real.rpow u ((n_f - 1) - 1))) u :=
    (hrp.const_mul c).const_add 1
  have hR_ne : retardationFactor φ ρ_s k_f n_f u ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_retardationFactor hφ0 hφ1 hρ hk hn0 hu)).ne'
  convert (hasDerivAt_const u D_eff).div hR hR_ne using 1
  have hp1 : Real.rpow u (1 - n_f / 2) * Real.rpow u (1 - n_f / 2) = Real.rpow u (2 - n_f) := by
    simpa [show (1 - n_f / 2) + (1 - n_f / 2) = 2 - n_f by ring] using
      (Real.rpow_add hu (1 - n_f / 2) (1 - n_f / 2)).symm
  have hp2 : Real.rpow u (1 - n_f / 2) * Real.rpow u (n_f - 1) = Real.rpow u (n_f / 2) := by
    simpa [show (1 - n_f / 2) + (n_f - 1) = n_f / 2 by ring] using
      (Real.rpow_add hu (1 - n_f / 2) (n_f - 1)).symm
  have hp3 : Real.rpow u ((n_f - 1) - 1) * Real.rpow u (2 - n_f) = 1 := by
    simpa [show (n_f - 1) - 1 + (2 - n_f) = 0 by ring] using
      (Real.rpow_add hu ((n_f - 1) - 1) (2 - n_f)).symm
  have hdenom : (Real.rpow u (1 - n_f / 2) + c * Real.rpow u (n_f / 2)) ^ 2 =
      Real.rpow u (2 - n_f) * retardationFactor φ ρ_s k_f n_f u ^ 2 := by
    rw [retardationFactor, ← hp2, ← hp1]; ring
  have hpu1 : 0 < Real.rpow u (1 - n_f / 2) := Real.rpow_pos_of_pos hu _
  have hpu2 : 0 ≤ Real.rpow u (n_f / 2) := (Real.rpow_pos_of_pos hu _).le
  have hc0 : 0 ≤ c := by
    have hfrac : 0 ≤ (1 - φ) / φ := div_nonneg (sub_nonneg.mpr hφ1.le) hφ0.le; positivity
  have hpos1 : (Real.rpow u (1 - n_f / 2) + c * Real.rpow u (n_f / 2)) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (by linarith [mul_nonneg hc0 hpu2])).ne'
  rw [hdenom] at hpos1 ⊢
  have h2pos : Real.rpow u (2 - n_f) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  field_simp [hR_ne, h2pos]
  have hcancel : D_eff * c * (1 - n_f) =
      D_eff * c * (1 - n_f) * (Real.rpow u ((n_f - 1) - 1) * Real.rpow u (2 - n_f)) := by
    rw [hp3, mul_one]
  rw [hcancel]; ring

/-- Concavity of `u ↦ D_eff / R(u)` on `[uL, uU]` for `0 < uL ≤ uU`. -/
theorem diffusionCoeff_concaveOn {D_eff φ ρ_s k_f n_f uL uU : ℝ}
    (hD : 0 ≤ D_eff) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f)
    (hn0 : 0 < n_f) (hn1 : n_f ≤ 1) (huL : 0 < uL) :
    ConcaveOn ℝ (Set.Icc uL uU) (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s) := by
  let K : ℝ → ℝ := fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s
  let c : ℝ := ((1 - φ) / φ) * ρ_s * k_f * n_f
  have hc : 0 ≤ c := by
    have hfrac : 0 ≤ (1 - φ) / φ := div_nonneg (sub_nonneg.mpr hφ1.le) hφ0.le; positivity
  have hderiv : ∀ s ∈ Set.Icc uL uU,
      HasDerivAt K (D_eff * c * (1 - n_f) /
        (Real.rpow s (1 - n_f / 2) + c * Real.rpow s (n_f / 2)) ^ 2) s := fun s hs ↦
    hasDerivAt_diffusionCoeff hφ0 hφ1 hρ hk hn0 (lt_of_lt_of_le huL hs.1)
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc uL uU)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hxs := interior_subset hx; have hys := interior_subset hy
  have hx0 : 0 < x := lt_of_lt_of_le huL hxs.1
  rw [(hderiv x hxs).deriv, (hderiv y hys).deriv]
  have hnum : 0 ≤ D_eff * c * (1 - n_f) := mul_nonneg (mul_nonneg hD hc) (sub_nonneg.mpr hn1)
  have hp1 : Real.rpow x (1 - n_f / 2) ≤ Real.rpow y (1 - n_f / 2) :=
    Real.rpow_le_rpow hx0.le hxy (by linarith)
  have hp2 : Real.rpow x (n_f / 2) ≤ Real.rpow y (n_f / 2) :=
    Real.rpow_le_rpow hx0.le hxy (by linarith)
  have hpx1 : 0 < Real.rpow x (1 - n_f / 2) := Real.rpow_pos_of_pos hx0 _
  have hpx2 : 0 ≤ Real.rpow x (n_f / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have hbase_le : Real.rpow x (1 - n_f / 2) + c * Real.rpow x (n_f / 2) ≤
      Real.rpow y (1 - n_f / 2) + c * Real.rpow y (n_f / 2) := by
    linarith [mul_le_mul_of_nonneg_left hp2 hc]
  have hbase_pos : 0 < Real.rpow x (1 - n_f / 2) + c * Real.rpow x (n_f / 2) := by
    linarith [mul_nonneg hc hpx2]
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hbase_pos)
    (pow_le_pow_left₀ hbase_pos.le hbase_le 2)

/-- Concrete secant-and-tangent `LinearRelaxation` of `s ↦ D_eff / R(s)` on `[uL, uU]`. -/
def diffusionCoeffRelaxation {D_eff φ ρ_s k_f n_f uL uU : ℝ}
    (hD : 0 ≤ D_eff) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f)
    (hn0 : 0 < n_f) (hn1 : n_f ≤ 1) (huL : 0 < uL) (hle : uL ≤ uU) :
    LinearRelaxation (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s) uL uU :=
  let c := ((1 - φ) / φ) * ρ_s * k_f * n_f
  LinearRelaxation.ofConcaveOn
    (f' := fun s ↦ D_eff * c * (1 - n_f) /
      (Real.rpow s (1 - n_f / 2) + c * Real.rpow s (n_f / 2)) ^ 2)
    (diffusionCoeff_concaveOn hD hφ0 hφ1 hρ hk hn0 hn1 huL)
    ⟨by linarith [hle], by linarith [hle]⟩
    (hasDerivAt_diffusionCoeff hφ0 hφ1 hρ hk hn0 (by linarith [huL, hle])).hasDerivWithinAt

/-- Linear residual envelope for the 1D Diffusion–Sorption equation (`main.tex:675`). -/
def diffusionSorptionEnvelope (D_eff φ ρ_s k_f n_f uL uU uxxL uxxU η ζ : ℝ)
    (R_K : LinearRelaxation (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s) uL uU) :
    ResidualEnvelope 3 :=
  let kL := D_eff / retardationFactor φ ρ_s k_f n_f uL
  let kU := D_eff / retardationFactor φ ρ_s k_f n_f uU
  let aL := mcLowerA kL kU uxxL uxxU ζ; let bL := mcLowerB kL kU uxxL uxxU ζ
  let cL := mcLowerC kL kU uxxL uxxU ζ; let aU := mcUpperA kL kU uxxL uxxU η
  let bU := mcUpperB kL kU uxxL uxxU η; let cU := mcUpperC kL kU uxxL uxxU η
  { constL := NumericalAnalysis.posPart (-aU) * R_K.lower.intercept +
      NumericalAnalysis.negPart (-aU) * R_K.upper.intercept - cU
    coeffL := ![NumericalAnalysis.posPart (-aU) * R_K.lower.slope +
      NumericalAnalysis.negPart (-aU) * R_K.upper.slope, 1, -bU]
    constU := NumericalAnalysis.posPart (-aL) * R_K.upper.intercept +
      NumericalAnalysis.negPart (-aL) * R_K.lower.intercept - cL
    coeffU := ![NumericalAnalysis.posPart (-aL) * R_K.upper.slope +
      NumericalAnalysis.negPart (-aL) * R_K.lower.slope, 1, -bL] }

/-- Soundness of `diffusionSorptionEnvelope` on any domain `C`. -/
theorem diffusionSorptionEnvelope_sound {D_eff φ ρ_s k_f n_f uL uU uxxL uxxU η ζ : ℝ}
    (hD : 0 ≤ D_eff) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f)
    (hn0 : 0 < n_f) (hn1 : n_f ≤ 1) (huL : 0 < uL)
    (R_K : LinearRelaxation (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s) uL uU)
    (u : (Fin 2 → ℝ) → ℝ) (C : Set (Fin 2 → ℝ))
    (hu : ∀ x ∈ C, uL ≤ u x ∧ u x ≤ uU)
    (huxx : ∀ x ∈ C, uxxL ≤ partialDeriv2 1 u x ∧ partialDeriv2 1 u x ≤ uxxU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (diffusionSorptionEnvelope D_eff φ ρ_s k_f n_f uL uU uxxL uxxU η ζ R_K).IsSoundOn
      (diffusionSorptionResidual D_eff φ ρ_s k_f n_f u) (diffusionSorptionComponents u) C := by
  intro x hx
  have hmono := diffusionCoeff_monotoneOn hD hφ0 hφ1 hρ hk hn0 hn1
  have hu_pos : 0 < u x := lt_of_lt_of_le huL (hu x hx).1
  have hk_boxL := hmono huL hu_pos (hu x hx).1
  have hk_boxU := hmono hu_pos (lt_of_lt_of_le hu_pos (hu x hx).2) (hu x hx).2
  have hmcL := mcLower_le_mul hk_boxL hk_boxU (huxx x hx).1 (huxx x hx).2 hζ0 hζ1
  have hmcU := mul_le_mcUpper hk_boxL hk_boxU (huxx x hx).1 (huxx x hx).2 hη0 hη1
  set kL := D_eff / retardationFactor φ ρ_s k_f n_f uL
  set kU := D_eff / retardationFactor φ ρ_s k_f n_f uU
  have hsubL := le_mul_of_bounds (a := -mcUpperA kL kU uxxL uxxU η)
    (R_K.lower_le (u x) (hu x hx)) (R_K.le_upper (u x) (hu x hx))
  have hsubU := mul_le_of_bounds (a := -mcLowerA kL kU uxxL uxxU ζ)
    (R_K.lower_le (u x) (hu x hx)) (R_K.le_upper (u x) (hu x hx))
  simp only [ResidualEnvelope.lowerEval_def, ResidualEnvelope.upperEval_def,
    diffusionSorptionEnvelope, diffusionSorptionComponents, diffusionSorptionResidual,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, AffineFun.eval_def] at *
  constructor <;> linarith

/-- Squared residual error bound for the 1D Diffusion–Sorption equation over `B : IntervalBox 2`. -/
theorem diffusionSorptionResidual_sq_le {D_eff φ ρ_s k_f n_f uL uU uxxL uxxU η ζ : ℝ}
    (hD : 0 ≤ D_eff) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hρ : 0 ≤ ρ_s) (hk : 0 ≤ k_f)
    (hn0 : 0 < n_f) (hn1 : n_f ≤ 1) (huL : 0 < uL)
    (R_K : LinearRelaxation (fun s ↦ D_eff / retardationFactor φ ρ_s k_f n_f s) uL uU)
    {u : (Fin 2 → ℝ) → ℝ} {gBounds : Fin 3 → AffineVecBound 1 2} (B : IntervalBox 2)
    (hu : ∀ x, B.mem x → uL ≤ u x ∧ u x ≤ uU)
    (huxx : ∀ x, B.mem x → uxxL ≤ partialDeriv2 1 u x ∧ partialDeriv2 1 u x ≤ uxxU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hg : ∀ m : Fin 3,
      (gBounds m).IsSoundOn (fun x _ ↦ diffusionSorptionComponents u m x) {x | B.mem x})
    {x : Fin 2 → ℝ} (hx : B.mem x) :
    let E := diffusionSorptionEnvelope D_eff φ ρ_s k_f n_f uL uU uxxL uxxU η ζ R_K
    let res := substResidualBoxBounds E gBounds B
    (res.1 ≤ diffusionSorptionResidual D_eff φ ρ_s k_f n_f u x ∧
      diffusionSorptionResidual D_eff φ ρ_s k_f n_f u x ≤ res.2) ∧
      |diffusionSorptionResidual D_eff φ ρ_s k_f n_f u x| ^ 2 ≤
        max (res.1 ^ 2) (res.2 ^ 2) :=
  let hE := diffusionSorptionEnvelope_sound hD hφ0 hφ1 hρ hk hn0 hn1 huL R_K u {x | B.mem x}
    hu huxx hη0 hη1 hζ0 hζ1
  ⟨substResidualBoxBounds_sound B hE hg hx, residual_sq_le_of_substResidualBoxBounds B hE hg hx⟩

end PDERelaxations
end
end Papers.arxiv_2305_10157
