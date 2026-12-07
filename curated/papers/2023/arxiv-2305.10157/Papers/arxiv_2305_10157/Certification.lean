module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip H.S. Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v2), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.ActivationRelaxations
public import Papers.arxiv_2305_10157.InitialRelaxations
public import Papers.arxiv_2305_10157.ResidualAndBranching
public import Papers.arxiv_2305_10157.SecondDerivBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# End-to-End `tanh` `∂`-CROWN Certification and Burgers PINN Correctness (`arXiv:2305.10157v2`)

Composes the components of `arXiv:2305.10157v2` into an end-to-end global PINN certification
theorem under standard Lean axioms:

1. **End-to-end `Real.tanh` `∂`-CROWN pipeline** (`tanhFirstDerivBound`, `tanhFirstDerivGlobalBox`,
   `tanhSecondDerivBound`, `tanhSecondDerivBox`): wires 0th-order CROWN pre-activations
   (`PreActivationBounds.ofCrownTanh`), Table 2 first-derivative relaxations
   (`tanhDerivRelaxation`), Table 3 second-derivative relaxations (`tanhSecondDerivRelaxation`),
   Theorem 1, Lemma 3, and Theorem 2 with unconditional soundness lemmas needing only
   convex-combination weights in `[0, 1]`.
2. **End-to-end Burgers' equation global correctness certification**
   (`burgersInitBounder`, `burgersBoundaryBounder`, `burgersResidualBounder`,
   `burgers_isGloballyCorrectPINN_of_partialCrown`): combines `crownTanhANN`, `tanhFirstDerivBound`,
   `tanhSecondDerivBound`, Appendix D.1 initial-condition relaxation (`burgersInitRelaxation`),
   Section 4.2 McCormick residual envelopes (`burgersResidualBoxBounds`), and Algorithm 1
   (`greedyInputBranching`) to certify Definition 1 (`IsGloballyCorrectPINN burgersProblem`) and
   consequently bound empirical `NeuralNetwork.physicsLoss`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-! ### Section 1: End-to-End `Real.tanh` `∂`-CROWN Derivative Bounds -/

section TanhPartialCrown

/-- Derivative hypothesis `HasDerivAt Real.tanh (deriv Real.tanh y) y` everywhere on `ℝ`. -/
theorem hasDerivAt_tanh_deriv (y : ℝ) : HasDerivAt Real.tanh (deriv Real.tanh y) y :=
  (Real.hasDerivAt_tanh y).congr_deriv (by rw [Real.deriv_tanh])

/-- Second-derivative hypothesis `HasDerivAt (deriv Real.tanh) (iteratedDeriv 2 Real.tanh y) y`
everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_tanh_iterated2 (y : ℝ) :
    HasDerivAt (deriv Real.tanh) (iteratedDeriv 2 Real.tanh y) y := by
  have heq : deriv Real.tanh = fun t ↦ 1 - Real.tanh t ^ 2 := funext deriv_tanh_eq
  rw [heq]
  convert hasDerivAt_deriv_tanh y using 1
  rw [iteratedDeriv_two_tanh_eq]

/-- Table 2 (`tab:sigma_prime_relaxations`) `LinearRelaxation` selector on the pre-activation boxes
of `P : PreActivationBounds Φ Real.tanh C`. -/
def tanhDerivRel (Φ : ANN) {C : Set (Fin Φ.inDim → ℝ)}
    (P : PreActivationBounds Φ Real.tanh C) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    LinearRelaxation (deriv Real.tanh) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
  tanhDerivRelaxation α hα0 hα1 ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
    ((P.boxBounds k).le j)

@[simp]
theorem tanhDerivRel_apply (Φ : ANN) {C : Set (Fin Φ.inDim → ℝ)}
    (P : PreActivationBounds Φ Real.tanh C) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    tanhDerivRel Φ P α hα0 hα1 k j =
      tanhDerivRelaxation α hα0 hα1 ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
        ((P.boxBounds k).le j) := by rfl

/-- Table 3 (`tab:sigma_prime_prime_relaxations`) `LinearRelaxation` selector on the pre-activation
boxes of `P : PreActivationBounds Φ Real.tanh C`. -/
def tanhSecondDerivRel (Φ : ANN) {C : Set (Fin Φ.inDim → ℝ)}
    (P : PreActivationBounds Φ Real.tanh C) (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    LinearRelaxation (iteratedDeriv 2 Real.tanh) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
  tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1
    ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) ((P.boxBounds k).le j)

@[simp]
theorem tanhSecondDerivRel_apply (Φ : ANN) {C : Set (Fin Φ.inDim → ℝ)}
    (P : PreActivationBounds Φ Real.tanh C) (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    tanhSecondDerivRel Φ P αU hU0 hU1 αL hL0 hL1 k j =
      tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) ((P.boxBounds k).le j) := by rfl

/-- Self-contained `∂`-CROWN first-derivative affine bound for `Real.tanh` networks over `B`. -/
def tanhFirstDerivBound (Φ : ANN) (B : IntervalBox Φ.inDim) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (i : Fin Φ.inDim) : AffineVecBound Φ.outDim Φ.inDim :=
  let P := PreActivationBounds.ofCrownTanh Φ B
  firstDerivBound Φ B P (tanhDerivRel Φ P α hα0 hα1) η₁ ζ₁ i

/-- Self-contained `∂`-CROWN first-derivative constant global box for `Real.tanh` networks over
`B`. -/
def tanhFirstDerivGlobalBox (Φ : ANN) (B : IntervalBox Φ.inDim)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (i : Fin Φ.inDim) : IntervalBox Φ.outDim :=
  let P := PreActivationBounds.ofCrownTanh Φ B
  firstDerivGlobalBox Φ B P (tanhDerivRel Φ P α hα0 hα1) η₁ ζ₁ i

theorem tanhFirstDerivBound_def (Φ : ANN) (B : IntervalBox Φ.inDim) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (i : Fin Φ.inDim) :
    tanhFirstDerivBound Φ B α hα0 hα1 η₁ ζ₁ i =
      let P := PreActivationBounds.ofCrownTanh Φ B
      firstDerivBound Φ B P (tanhDerivRel Φ P α hα0 hα1) η₁ ζ₁ i := by rfl

theorem tanhFirstDerivGlobalBox_def (Φ : ANN) (B : IntervalBox Φ.inDim) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (i : Fin Φ.inDim) :
    tanhFirstDerivGlobalBox Φ B α hα0 hα1 η₁ ζ₁ i =
      let P := PreActivationBounds.ofCrownTanh Φ B
      firstDerivGlobalBox Φ B P (tanhDerivRel Φ P α hα0 hα1) η₁ ζ₁ i := by rfl

/-- Soundness of `tanhFirstDerivBound` for `partialDeriv i (Φ.realize Real.tanh)` on `B`. -/
theorem tanhFirstDerivBound_sound (Φ : ANN) (B : IntervalBox Φ.inDim)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1) (i : Fin Φ.inDim) :
    (tanhFirstDerivBound Φ B α hα0 hα1 η₁ ζ₁ i).IsSoundOn
      (partialDeriv i (Φ.realize Real.tanh)) {x | B.mem x} :=
  firstDerivBound_sound Φ B (PreActivationBounds.ofCrownTanh Φ B)
    (tanhDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) α hα0 hα1)
    η₁ ζ₁ hasDerivAt_tanh_deriv hη₁ hζ₁ i

/-- Soundness of `tanhFirstDerivGlobalBox` for `partialDeriv i (Φ.realize Real.tanh)` on `B`. -/
theorem tanhFirstDerivGlobalBox_sound (Φ : ANN) (B : IntervalBox Φ.inDim)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1) (i : Fin Φ.inDim)
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (tanhFirstDerivGlobalBox Φ B α hα0 hα1 η₁ ζ₁ i).mem
      (partialDeriv i (Φ.realize Real.tanh) x) :=
  firstDerivGlobalBox_sound Φ (Real.contDiff_tanh.differentiable one_ne_zero) B
    (PreActivationBounds.ofCrownTanh Φ B)
    (tanhDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) α hα0 hα1)
    η₁ ζ₁ hη₁ hζ₁ i hx

/-- Self-contained `∂`-CROWN second-derivative affine bound for `Real.tanh` networks over `B`. -/
def tanhSecondDerivBound (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (i : Fin Φ.inDim) : AffineVecBound Φ.outDim Φ.inDim :=
  let P := PreActivationBounds.ofCrownTanh Φ B
  secondDerivEndToEndBound Φ B P (tanhDerivRel Φ P αD hD0 hD1)
    (tanhSecondDerivRel Φ P αU hU0 hU1 αL hL0 hL1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i

/-- Self-contained `∂`-CROWN second-derivative constant box for `Real.tanh` networks over `B`. -/
def tanhSecondDerivBox (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (i : Fin Φ.inDim) : IntervalBox Φ.outDim :=
  let P := PreActivationBounds.ofCrownTanh Φ B
  secondDerivEndToEndBox Φ B P (tanhDerivRel Φ P αD hD0 hD1)
    (tanhSecondDerivRel Φ P αU hU0 hU1 αL hL0 hL1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i

theorem tanhSecondDerivBound_def (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (i : Fin Φ.inDim) :
    tanhSecondDerivBound Φ B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i =
      let P := PreActivationBounds.ofCrownTanh Φ B
      secondDerivEndToEndBound Φ B P (tanhDerivRel Φ P αD hD0 hD1)
        (tanhSecondDerivRel Φ P αU hU0 hU1 αL hL0 hL1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i := by rfl

theorem tanhSecondDerivBox_def (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (i : Fin Φ.inDim) :
    tanhSecondDerivBox Φ B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i =
      let P := PreActivationBounds.ofCrownTanh Φ B
      secondDerivEndToEndBox Φ B P (tanhDerivRel Φ P αD hD0 hD1)
        (tanhSecondDerivRel Φ P αU hU0 hU1 αL hL0 hL1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i := by rfl

/-- Soundness of `tanhSecondDerivBound` for `partialDeriv2 i (Φ.realize Real.tanh)` on `B`. -/
theorem tanhSecondDerivBound_sound (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1) (i : Fin Φ.inDim) :
    (tanhSecondDerivBound Φ B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).IsSoundOn
      (partialDeriv2 i (Φ.realize Real.tanh)) {x | B.mem x} :=
  secondDerivEndToEndBound_sound Φ B (PreActivationBounds.ofCrownTanh Φ B)
    (tanhDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) αD hD0 hD1)
    (tanhSecondDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) αU hU0 hU1 αL hL0 hL1)
    η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i hasDerivAt_tanh_deriv hasDerivAt_deriv_tanh_iterated2
    hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂

/-- Soundness of `tanhSecondDerivBox` for `partialDeriv2 i (Φ.realize Real.tanh)` on `B`. -/
theorem tanhSecondDerivBox_sound (Φ : ANN) (B : IntervalBox Φ.inDim)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1) (i : Fin Φ.inDim)
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (tanhSecondDerivBox Φ B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).mem
      (partialDeriv2 i (Φ.realize Real.tanh) x) :=
  secondDerivEndToEndBox_sound Φ B (PreActivationBounds.ofCrownTanh Φ B)
    (tanhDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) αD hD0 hD1)
    (tanhSecondDerivRel Φ (PreActivationBounds.ofCrownTanh Φ B) αU hU0 hU1 αL hL0 hL1)
    η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i hasDerivAt_tanh_deriv hasDerivAt_deriv_tanh_iterated2
    hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ hx

end TanhPartialCrown

/-! ### Section 2: End-to-End Burgers' Equation `∂`-CROWN Global Certification -/

section BurgersCertification

/-- Embed a 1D spatial interval box `B₀ : IntervalBox 1` into `{0} × B₀ ⊆ ℝ²` (`t = 0`). -/
def boxSliceTimeZero (B₀ : IntervalBox 1) : IntervalBox 2 where
  lo := Fin.cons 0 B₀.lo
  hi := Fin.cons 0 B₀.hi
  le := Fin.cases le_rfl B₀.le

@[simp]
lemma boxSliceTimeZero_lo (B₀ : IntervalBox 1) :
    (boxSliceTimeZero B₀).lo = Fin.cons 0 B₀.lo := by rfl

@[simp]
lemma boxSliceTimeZero_hi (B₀ : IntervalBox 1) :
    (boxSliceTimeZero B₀).hi = Fin.cons 0 B₀.hi := by rfl

theorem mem_boxSliceTimeZero_iff (B₀ : IntervalBox 1) (xHat : Fin 1 → ℝ) :
    (boxSliceTimeZero B₀).mem (spaceTimeVec 0 xHat) ↔ B₀.mem xHat := by
  constructor
  · intro h i
    have h1 := h i.succ
    simpa [boxSliceTimeZero, spaceTimeVec_succ] using h1
  · intro h i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [boxSliceTimeZero, spaceTimeVec_zero]
    · simpa [boxSliceTimeZero, spaceTimeVec_succ] using h j

/-- Slice the lower affine bound of `Ab : AffineVecBound 1 2` to `t = 0`. -/
def sliceTimeZeroLower (Ab : AffineVecBound 1 2) : AffineFun :=
  ⟨Ab.matL 0 1, Ab.biasL 0⟩

/-- Slice the upper affine bound of `Ab : AffineVecBound 1 2` to `t = 0`. -/
def sliceTimeZeroUpper (Ab : AffineVecBound 1 2) : AffineFun :=
  ⟨Ab.matU 0 1, Ab.biasU 0⟩

theorem sliceTimeZeroLower_eval (Ab : AffineVecBound 1 2) (s : ℝ) :
    (sliceTimeZeroLower Ab).eval s = Ab.lowerEval (spaceTimeVec 0 (fun _ ↦ s)) 0 := by
  have hs0 : spaceTimeVec 0 (fun _ : Fin 1 ↦ s) 0 = 0 := spaceTimeVec_zero 0 _
  have hs1 : spaceTimeVec 0 (fun _ : Fin 1 ↦ s) 1 = s := spaceTimeVec_succ 0 _ 0
  rw [sliceTimeZeroLower, AffineFun.eval_mk, AffineVecBound.lowerEval_apply, dotProduct,
    Fin.sum_univ_two, hs0, hs1]
  ring

theorem sliceTimeZeroUpper_eval (Ab : AffineVecBound 1 2) (s : ℝ) :
    (sliceTimeZeroUpper Ab).eval s = Ab.upperEval (spaceTimeVec 0 (fun _ ↦ s)) 0 := by
  have hs0 : spaceTimeVec 0 (fun _ : Fin 1 ↦ s) 0 = 0 := spaceTimeVec_zero 0 _
  have hs1 : spaceTimeVec 0 (fun _ : Fin 1 ↦ s) 1 = s := spaceTimeVec_succ 0 _ 0
  rw [sliceTimeZeroUpper, AffineFun.eval_mk, AffineVecBound.upperEval_apply, dotProduct,
    Fin.sum_univ_two, hs0, hs1]
  ring

/-- Left boundary box `[0, 1] × {-1}` for 1D Burgers' equation. -/
def burgersLeftBdBox : IntervalBox 2 where
  lo := ![0, -1]
  hi := ![1, -1]
  le := fun i ↦ by fin_cases i <;> norm_num

@[simp]
lemma burgersLeftBdBox_lo : burgersLeftBdBox.lo = ![0, -1] := by rfl

@[simp]
lemma burgersLeftBdBox_hi : burgersLeftBdBox.hi = ![1, -1] := by rfl

/-- Right boundary box `[0, 1] × {1}` for 1D Burgers' equation. -/
def burgersRightBdBox : IntervalBox 2 where
  lo := ![0, 1]
  hi := ![1, 1]
  le := fun i ↦ by fin_cases i <;> norm_num

@[simp]
lemma burgersRightBdBox_lo : burgersRightBdBox.lo = ![0, 1] := by rfl

@[simp]
lemma burgersRightBdBox_hi : burgersRightBdBox.hi = ![1, 1] := by rfl

/-- Boundary box cover `[burgersLeftBdBox, burgersRightBdBox]` for `burgersProblem`. -/
def burgersBoundaryBoxes : List (IntervalBox 2) :=
  [burgersLeftBdBox, burgersRightBdBox]

theorem burgersBoundaryBoxes_cover :
    ∀ t ∈ Set.Icc 0 burgersProblem.T, ∀ xHat ∈ burgersProblem.boundaryD,
      ∃ Bb ∈ burgersBoundaryBoxes, Bb.mem (spaceTimeVec t xHat) := by
  intro t ht xHat hxHat
  change xHat ∈ ({![-1], ![1]} : Set (Fin 1 → ℝ)) at hxHat
  rcases hxHat with rfl | rfl
  · refine ⟨burgersLeftBdBox, List.mem_cons_self, fun i ↦ ?_⟩
    fin_cases i
    · have ht1 : burgersProblem.T = 1 := rfl
      rw [ht1] at ht
      simpa [burgersLeftBdBox, spaceTimeVec_zero] using ht
    · dsimp only
      have hs1 : spaceTimeVec t ![-1] 1 = -1 := spaceTimeVec_succ t ![-1] 0
      change burgersLeftBdBox.lo 1 ≤ spaceTimeVec t ![-1] 1 ∧
        spaceTimeVec t ![-1] 1 ≤ burgersLeftBdBox.hi 1
      rw [hs1]; norm_num [burgersLeftBdBox]
  · refine ⟨burgersRightBdBox, List.mem_cons_of_mem _ List.mem_cons_self, fun i ↦ ?_⟩
    fin_cases i
    · have ht1 : burgersProblem.T = 1 := rfl
      rw [ht1] at ht
      simpa [burgersRightBdBox, spaceTimeVec_zero] using ht
    · dsimp only
      have hs1 : spaceTimeVec t ![1] 1 = 1 := spaceTimeVec_succ t ![1] 0
      change burgersRightBdBox.lo 1 ≤ spaceTimeVec t ![1] 1 ∧
        spaceTimeVec t ![1] 1 ≤ burgersRightBdBox.hi 1
      rw [hs1]; norm_num [burgersRightBdBox]

/-- Sound `∂`-CROWN bounder for Burgers' initial-condition residual `u_θ(0, x) - u_0(x)` over any
spatial sub-box `B₀ ⊆ [-1, 1]`. -/
def burgersInitBounder (c : ANNChain 2 1) (B₀ : IntervalBox 1) : ℝ × ℝ :=
  if h : -1 ≤ B₀.lo 0 ∧ B₀.hi 0 ≤ 1 then
    let Φ : ANN := ⟨2, 1, c⟩
    let Ab := crownTanhANN Φ (boxSliceTimeZero B₀)
    let R := burgersInitRelaxation (B₀.lo 0) (B₀.hi 0) h.1 (B₀.le 0) h.2
    ((affineIntervalOn (initialDiffLower (sliceTimeZeroLower Ab) R) (B₀.lo 0) (B₀.hi 0)).lo,
     (affineIntervalOn (initialDiffUpper (sliceTimeZeroUpper Ab) R) (B₀.lo 0) (B₀.hi 0)).hi)
  else (0, 0)

theorem burgersInitBounder_def (c : ANNChain 2 1) (B₀ : IntervalBox 1) :
    burgersInitBounder c B₀ =
      if h : -1 ≤ B₀.lo 0 ∧ B₀.hi 0 ≤ 1 then
        let Φ : ANN := ⟨2, 1, c⟩
        let Ab := crownTanhANN Φ (boxSliceTimeZero B₀)
        let R := burgersInitRelaxation (B₀.lo 0) (B₀.hi 0) h.1 (B₀.le 0) h.2
        ((affineIntervalOn (initialDiffLower (sliceTimeZeroLower Ab) R)
            (B₀.lo 0) (B₀.hi 0)).lo,
         (affineIntervalOn (initialDiffUpper (sliceTimeZeroUpper Ab) R)
            (B₀.lo 0) (B₀.hi 0)).hi)
      else (0, 0) := by rfl

theorem burgersInitBounder_sound (c : ANNChain 2 1) (B₀ : IntervalBox 1)
    (hsub : ∀ y, B₀.mem y → burgersSpatialBox.mem y)
    {xHat : Fin 1 → ℝ} (hx : B₀.mem xHat) :
    (burgersInitBounder c B₀).1 ≤
        c.realize Real.tanh (spaceTimeVec 0 xHat) 0 - burgersProblem.u0 xHat ∧
      c.realize Real.tanh (spaceTimeVec 0 xHat) 0 - burgersProblem.u0 xHat ≤
        (burgersInitBounder c B₀).2 := by
  have h1 : -1 ≤ B₀.lo 0 := (hsub B₀.lo B₀.mem_lo 0).1
  have h2 : B₀.hi 0 ≤ 1 := (hsub B₀.hi B₀.mem_hi 0).2
  rw [burgersInitBounder, dite_eq_left ⟨h1, h2⟩]
  let Φ : ANN := ⟨2, 1, c⟩
  let Ab := crownTanhANN Φ (boxSliceTimeZero B₀)
  let R := burgersInitRelaxation (B₀.lo 0) (B₀.hi 0) h1 (B₀.le 0) h2
  have hx0_mem : xHat 0 ∈ Set.Icc (B₀.lo 0) (B₀.hi 0) := hx 0
  have hxHat_eq : xHat = fun _ ↦ xHat 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hslice_mem : (boxSliceTimeZero B₀).mem (spaceTimeVec 0 xHat) :=
    (mem_boxSliceTimeZero_iff B₀ xHat).mpr hx
  have hAb := crownTanhANN_sound Φ (boxSliceTimeZero B₀) (spaceTimeVec 0 xHat) hslice_mem 0
  have hAbL :
      (sliceTimeZeroLower Ab).eval (xHat 0) ≤ c.realize Real.tanh (spaceTimeVec 0 xHat) 0 := by
    rw [sliceTimeZeroLower_eval, ← hxHat_eq]
    exact hAb.1
  have hAbU :
      c.realize Real.tanh (spaceTimeVec 0 xHat) 0 ≤ (sliceTimeZeroUpper Ab).eval (xHat 0) := by
    rw [sliceTimeZeroUpper_eval, ← hxHat_eq]
    exact hAb.2
  have hu0_eq : burgersProblem.u0 xHat = burgersInitFun (xHat 0) := by
    change burgersInit (xHat 0) = burgersInitFun (xHat 0)
    rw [burgersInitFun_def]; rfl
  rw [hu0_eq]
  have hmL := (mem_affineIntervalOn (initialDiffLower (sliceTimeZeroLower Ab) R) hx0_mem).1
  have hmU := (mem_affineIntervalOn (initialDiffUpper (sliceTimeZeroUpper Ab) R) hx0_mem).2
  rw [initialDiffLower_eval] at hmL
  rw [initialDiffUpper_eval] at hmU
  exact ⟨by linarith [R.le_upper (xHat 0) hx0_mem], by linarith [R.lower_le (xHat 0) hx0_mem]⟩

/-- Sound CROWN bounder for Burgers' Dirichlet boundary residual `u_θ(t, ±1)` over `Bb`. -/
def burgersBoundaryBounder (c : ANNChain 2 1) (Bb : IntervalBox 2) : ℝ × ℝ :=
  let box := (crownTanhANN ⟨2, 1, c⟩ Bb).concretize Bb
  (box.lo 0, box.hi 0)

theorem burgersBoundaryBounder_def (c : ANNChain 2 1) (Bb : IntervalBox 2) :
    burgersBoundaryBounder c Bb =
      let box := (crownTanhANN ⟨2, 1, c⟩ Bb).concretize Bb
      (box.lo 0, box.hi 0) := by rfl

theorem burgersBoundaryBounder_sound (c : ANNChain 2 1) (Bb : IntervalBox 2)
    {x : Fin 2 → ℝ} (hx : Bb.mem x) :
    let hb : (Fin 2 → ℝ) → ℝ := fun z ↦
      burgersProblem.a * c.realize Real.tanh z 0 +
        burgersProblem.b * spatialNormalDeriv burgersProblem.normalVec
          (fun y ↦ c.realize Real.tanh y 0) (z 0) (Fin.tail z) -
        burgersProblem.ub (z 0) (Fin.tail z)
    (burgersBoundaryBounder c Bb).1 ≤ hb x ∧ hb x ≤ (burgersBoundaryBounder c Bb).2 := by
  dsimp only [burgersBoundaryBounder]
  have hbox := crownTanhANN_box_sound ⟨2, 1, c⟩ Bb hx 0
  have ha : burgersProblem.a = 1 := rfl
  have hb : burgersProblem.b = 0 := rfl
  have hub : ∀ t z, burgersProblem.ub t z = 0 := fun _ _ ↦ rfl
  simpa [ha, hb, hub] using hbox

/-- Sound `∂`-CROWN bounder for the 1D Burgers PDE residual `f_θ` over `Bf : IntervalBox 2`. -/
def burgersResidualBounder (c : ANNChain 2 1)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → ℝ)
    (ηR ζR : ℝ) (Bf : IntervalBox 2) : ℝ × ℝ :=
  let Φ : ANN := ⟨2, 1, c⟩
  let Ab_u := crownTanhANN Φ Bf
  let box_u := Ab_u.concretize Bf
  let Ab_ut := tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 0
  let Ab_ux := tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 1
  let box_ux := Ab_ux.concretize Bf
  let Ab_uxx := tanhSecondDerivBound Φ Bf αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
    η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 1
  let gBounds : Fin 4 → AffineVecBound 1 2 := ![Ab_u, Ab_ut, Ab_ux, Ab_uxx]
  burgersResidualBoxBounds burgersViscosity (box_u.lo 0) (box_u.hi 0)
    (box_ux.lo 0) (box_ux.hi 0) ηR ζR gBounds Bf

theorem burgersResidualBounder_def (c : ANNChain 2 1)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → ℝ)
    (ηR ζR : ℝ) (Bf : IntervalBox 2) :
    burgersResidualBounder c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR Bf =
      let Φ : ANN := ⟨2, 1, c⟩
      let Ab_u := crownTanhANN Φ Bf
      let box_u := Ab_u.concretize Bf
      let Ab_ut := tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 0
      let Ab_ux := tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 1
      let box_ux := Ab_ux.concretize Bf
      let Ab_uxx := tanhSecondDerivBound Φ Bf αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 1
      let gBounds : Fin 4 → AffineVecBound 1 2 := ![Ab_u, Ab_ut, Ab_ux, Ab_uxx]
      burgersResidualBoxBounds burgersViscosity (box_u.lo 0) (box_u.hi 0)
        (box_ux.lo 0) (box_ux.hi 0) ηR ζR gBounds Bf := by rfl

theorem burgersResidualBounder_sound (c : ANNChain 2 1)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → ℝ)
    (ηR ζR : ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hηR0 : 0 ≤ ηR) (hηR1 : ηR ≤ 1) (hζR0 : 0 ≤ ζR) (hζR1 : ζR ≤ 1)
    (Bf : IntervalBox 2) {x : Fin 2 → ℝ} (hx : Bf.mem x) :
    let u : (Fin 2 → ℝ) → ℝ := fun y ↦ c.realize Real.tanh y 0
    let res := burgersResidualBounder c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR Bf
    res.1 ≤ pdeResidual burgersProblem.N_op u x ∧
      pdeResidual burgersProblem.N_op u x ≤ res.2 := by
  let Φ : ANN := ⟨2, 1, c⟩
  let u : (Fin 2 → ℝ) → ℝ := fun y ↦ Φ.realize Real.tanh y 0
  have hcd : ContDiff ℝ 2 (Φ.realize Real.tanh) :=
    (Φ.contDiff_realize Real.contDiff_tanh).of_le le_top
  have hdiff : ∀ y, DifferentiableAt ℝ (Φ.realize Real.tanh) y :=
    fun y ↦ (hcd.differentiable (by decide) : Differentiable ℝ _) y
  have hcd2 : ∀ y, ContDiffAt ℝ 2 (Φ.realize Real.tanh) y := fun y ↦ hcd.contDiffAt
  have hAb_u := crownTanhANN_sound Φ Bf
  have hAb_ut := tanhFirstDerivBound_sound Φ Bf αD hD0 hD1 η₁ ζ₁ hη₁ hζ₁ 0
  have hAb_ux := tanhFirstDerivBound_sound Φ Bf αD hD0 hD1 η₁ ζ₁ hη₁ hζ₁ 1
  have hAb_uxx := tanhSecondDerivBound_sound Φ Bf αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
    η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ 1
  have hu_box : ∀ y, Bf.mem y →
      ((crownTanhANN Φ Bf).concretize Bf).lo 0 ≤ u y ∧
        u y ≤ ((crownTanhANN Φ Bf).concretize Bf).hi 0 :=
    fun y hy ↦ crownTanhANN_box_sound Φ Bf hy 0
  have hux_box : ∀ y, Bf.mem y →
      ((tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 1).concretize Bf).lo 0 ≤
        partialDeriv 1 u y ∧
      partialDeriv 1 u y ≤
        ((tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 1).concretize Bf).hi 0 := by
    intro y hy
    have hb := AffineVecBound.mem_concretize Bf _ y hy hAb_ux 0
    rwa [partialDeriv_pi_apply (hdiff y) 1 0] at hb
  have hg : ∀ m : Fin 4,
      ((![crownTanhANN Φ Bf, tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 0,
        tanhFirstDerivBound Φ Bf αD hD0 hD1 η₁ ζ₁ 1,
        tanhSecondDerivBound Φ Bf αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
          η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 1] : Fin 4 → AffineVecBound 1 2) m).IsSoundOn
        (fun y _ ↦ burgersComponents u m y) {y | Bf.mem y} := by
    intro m y hy j
    rw [Fin.eq_zero j]
    fin_cases m
    · change (crownTanhANN Φ Bf).lowerEval y 0 ≤ u y ∧
          u y ≤ (crownTanhANN Φ Bf).upperEval y 0
      exact hAb_u y hy 0
    · have ht := hAb_ut y hy 0
      rwa [partialDeriv_pi_apply (hdiff y) 0 0] at ht
    · have hxs := hAb_ux y hy 0
      rwa [partialDeriv_pi_apply (hdiff y) 1 0] at hxs
    · have hxx := hAb_uxx y hy 0
      rwa [partialDeriv2_pi_apply (hcd2 y) 1 0] at hxx
  have hmain := (burgersResidual_sq_le_of_boxBounds (ν := burgersViscosity) Bf hu_box hux_box
    hηR0 hηR1 hζR0 hζR1 hg hx).1
  rw [← burgersProblem_residual_eq] at hmain
  exact hmain

/-- **End-to-End Burgers' Equation `∂`-CROWN Global Certification Theorem** (`main.tex` Sec. 4–5):
running `greedyInputBranching` with `burgersInitBounder`, `burgersBoundaryBounder`, and
`burgersResidualBounder` certifies **Definition 1**
(`IsGloballyCorrectPINN burgersProblem δ₀ δ_b ε`) and implies the `NeuralNetwork.physicsLoss`
bound on every finite collocation grid inside `[0, 1] × [-1, 1]`. -/
theorem burgers_isGloballyCorrectPINN_of_partialCrown (c : ANNChain 2 1)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → Fin (c.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (c.dimAt (k + 1)) → ℝ)
    (ηR ζR : ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1)
    (hηR0 : 0 ≤ ηR) (hηR1 : ηR ≤ 1) (hζR0 : 0 ≤ ζR) (hζR1 : ζR ≤ 1)
    (split0 : DomainSplit 1) (samples0 : List (Fin 1 → ℝ)) (N0 : ℕ)
    (hsplit0 : IsValidDomainSplit split0)
    (splitB : DomainSplit 2) (samplesB : IntervalBox 2 → List (Fin 2 → ℝ)) (NB : ℕ)
    (hsplitB : IsValidDomainSplit splitB)
    (splitF : DomainSplit 2) (samplesF : List (Fin 2 → ℝ)) (NF : ℕ)
    (hsplitF : IsValidDomainSplit splitF) :
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ c.realize Real.tanh x 0
    let res0 := greedyInputBranching (fun xHat ↦ u (spaceTimeVec 0 xHat) - burgersProblem.u0 xHat)
      (burgersInitBounder c) split0 samples0 burgersSpatialBox N0
    let hb : (Fin 2 → ℝ) → ℝ := fun z ↦
      burgersProblem.a * u z + burgersProblem.b *
        spatialNormalDeriv burgersProblem.normalVec u (z 0) (Fin.tail z) -
        burgersProblem.ub (z 0) (Fin.tail z)
    let resBL := greedyInputBranching hb (burgersBoundaryBounder c) splitB
      (samplesB burgersLeftBdBox) burgersLeftBdBox NB
    let resBR := greedyInputBranching hb (burgersBoundaryBounder c) splitB
      (samplesB burgersRightBdBox) burgersRightBdBox NB
    let resF := greedyInputBranching (pdeResidual burgersProblem.N_op u)
      (burgersResidualBounder c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR)
      splitF samplesF burgersSpaceTimeBox NF
    let δ0 := max (res0.1 ^ 2) (res0.2 ^ 2)
    let δb := max (max (resBL.1 ^ 2) (resBL.2 ^ 2)) (max (resBR.1 ^ 2) (resBR.2 ^ 2))
    let ε := max (resF.1 ^ 2) (resF.2 ^ 2)
    IsGloballyCorrectPINN burgersProblem δ0 δb ε u ∧ 0 ≤ ε ∧
      ∀ {ι : Type*} [Fintype ι] (colloc_x : ι → Fin 2 → ℝ),
        (∀ q : ι, colloc_x q ∈ spaceTimeDomain burgersProblem.T burgersProblem.D_set) →
        NeuralNetwork.physicsLoss (pdeResidual burgersProblem.N_op) 0 colloc_x u ≤ ε := by
  dsimp only
  let u : (Fin 2 → ℝ) → ℝ := fun x ↦ c.realize Real.tanh x 0
  let res0 := greedyInputBranching (fun xHat ↦ u (spaceTimeVec 0 xHat) - burgersProblem.u0 xHat)
    (burgersInitBounder c) split0 samples0 burgersSpatialBox N0
  let hb : (Fin 2 → ℝ) → ℝ := fun z ↦
    burgersProblem.a * u z + burgersProblem.b *
      spatialNormalDeriv burgersProblem.normalVec u (z 0) (Fin.tail z) -
      burgersProblem.ub (z 0) (Fin.tail z)
  let resBL := greedyInputBranching hb (burgersBoundaryBounder c) splitB
    (samplesB burgersLeftBdBox) burgersLeftBdBox NB
  let resBR := greedyInputBranching hb (burgersBoundaryBounder c) splitB
    (samplesB burgersRightBdBox) burgersRightBdBox NB
  let resF := greedyInputBranching (pdeResidual burgersProblem.N_op u)
    (burgersResidualBounder c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR)
    splitF samplesF burgersSpaceTimeBox NF
  let δ0 := max (res0.1 ^ 2) (res0.2 ^ 2)
  let δb := max (max (resBL.1 ^ 2) (resBL.2 ^ 2)) (max (resBR.1 ^ 2) (resBR.2 ^ 2))
  let ε := max (resF.1 ^ 2) (resF.2 ^ 2)
  have hcert : IsGloballyCorrectPINN burgersProblem δ0 δb ε u := by
    refine isGloballyCorrectPINN_of_greedyBranching burgersProblem zero_le_one δ0 δb ε u
      burgersSpatialBox (fun _ hx ↦ hx) burgersBoundaryBoxes burgersBoundaryBoxes_cover
      (burgersInitBounder c) split0 samples0 N0 hsplit0
      (fun B' hsub _ hx ↦ burgersInitBounder_sound c B' hsub hx) le_rfl
      (burgersBoundaryBounder c) splitB samplesB NB hsplitB
      (fun _ _ B' _ _ hx ↦ burgersBoundaryBounder_sound c B' hx)
      (fun Bb hBb ↦ by
        rcases List.mem_cons.mp hBb with rfl | hBb'
        · exact le_max_left _ _
        · rw [List.mem_singleton] at hBb'; subst hBb'; exact le_max_right _ _)
      (burgersResidualBounder c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR)
      splitF samplesF NF hsplitF
      (fun B' _ _ hx ↦ burgersResidualBounder_sound c αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ ηR ζR hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ hηR0 hηR1 hζR0 hζR1
        B' hx)
      le_rfl
  have hε0 : 0 ≤ ε := le_trans (sq_nonneg _) (le_max_left _ _)
  exact ⟨hcert, hε0, fun colloc_x hgrid ↦
    physicsLoss_le_of_isGloballyCorrectPINN hcert hε0 colloc_x hgrid⟩

end BurgersCertification

end

end Papers.arxiv_2305_10157
