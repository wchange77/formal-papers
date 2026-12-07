module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonLayer
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.Algebra.OptimalFactorizationsSymplectic.OptimalShear
import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.IsotopyExtension
import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.RidgeSplitting
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import PaperLib.NumericalAnalysis.NeuralNetwork.SmoothApproximation
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# HénonNet Symplectic Neural Networks, Analytical Inverse, and Universal Approximation

Formalization of Section 3.1 (lines 650–718) of Yongsheng Chen,
Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on
symplectic neural networks* (`ex_article.tex`), proved under
standard Lean axioms.

## Main declarations

- **Single-step anti-symplecticity vs. signed Hénon step (Section 3.1; see `README.md`
  Formalization Notes #1)**:
  `Papers.arxiv_2508_11911.not_isSymplecticMap_henonStep_one_zero`,
  `Papers.arxiv_2508_11911.det_euclidJacobian_henonStep`,
  `Papers.arxiv_2508_11911.signedHenonStep`, `Papers.arxiv_2508_11911.signedHenonStepInv`,
  `Papers.arxiv_2508_11911.signedHenonStepEquiv`,
  `Papers.arxiv_2508_11911.euclidJacobian_signedHenonStep`,
  `Papers.arxiv_2508_11911.isSymplecticMap_signedHenonStep`,
  `Papers.arxiv_2508_11911.isSymplecticMap_signedHenonStepInv`.
- **Feedforward HénonNets (Definition 3.2), analytical inverse (Proposition 3.3), and universal
  approximation**:
  `Papers.arxiv_2508_11911.henonNetPotentials`, `Papers.arxiv_2508_11911.henonNetEval`,
  `Papers.arxiv_2508_11911.henonNetEvalInv`, `Papers.arxiv_2508_11911.henonNetEvalEquiv`,
  `Papers.arxiv_2508_11911.henonNetEvalInv_henonNetEval`,
  `Papers.arxiv_2508_11911.henonNetEval_henonNetEvalInv`,
  `Papers.arxiv_2508_11911.bijective_henonNetEval`,
  `Papers.arxiv_2508_11911.contDiff_henonNetEval`,
  `Papers.arxiv_2508_11911.isSymplecticMap_henonNetEval`,
  `Papers.arxiv_2508_11911.isSymplecticMap_henonNetEvalInv`,
  `Papers.arxiv_2508_11911.exists_nontrivial_henonNetEval`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_approx_of_not_polynomial`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_approx_of_bounded_nonconstant`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_tanh_approx`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_sigmoid_approx`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_softplus_approx`.

## Source correspondence

Corresponds to Section 3.1 (lines 650–718) of `ex_article.tex`:
- Lines 661–672 (Definition 3.1) and lines 675–682 (equation `(3.2)`):
  `Dynamics.henonStep`, `Dynamics.henonLayer`, `Dynamics.isSymplecticMap_henonLayer`,
  `Dynamics.not_isSymplecticMap_henonStep`,
  `Papers.arxiv_2508_11911.not_isSymplecticMap_henonStep_one_zero`,
  `Papers.arxiv_2508_11911.det_euclidJacobian_henonStep`,
  `Papers.arxiv_2508_11911.signedHenonStep`,
  `Papers.arxiv_2508_11911.isSymplecticMap_signedHenonStep`.
- Lines 683–714 (Definition 3.2, Proposition 3.3):
  `Papers.arxiv_2508_11911.henonNetPotentials`, `Papers.arxiv_2508_11911.henonNetEval`,
  `Papers.arxiv_2508_11911.henonNetEvalInv`, `Papers.arxiv_2508_11911.henonNetEvalEquiv`,
  `Papers.arxiv_2508_11911.henonNetEvalInv_henonNetEval`,
  `Papers.arxiv_2508_11911.henonNetEval_henonNetEvalInv`,
  `Papers.arxiv_2508_11911.isSymplecticMap_henonNetEval`,
  `Papers.arxiv_2508_11911.isSymplecticMap_henonNetEvalInv`.
- Lines 717–718 (weight-independent symplecticity and HénonNet universal approximation):
  `Papers.arxiv_2508_11911.exists_henonNetEval_approx_of_not_polynomial`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_approx_of_bounded_nonconstant`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_tanh_approx`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_sigmoid_approx`,
  `Papers.arxiv_2508_11911.exists_henonNetEval_softplus_approx`.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Private Jacobian and linear-map helpers -/

private lemma euclidJacobian_phasePair_eq_fromBlocks {a b : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin a ⊕ Fin a) → EuclideanSpace ℝ (Fin b)}
    {L₁ L₂ : EuclideanSpace ℝ (Fin a ⊕ Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    {z : EuclideanSpace ℝ (Fin a ⊕ Fin a)} (hf₁ : HasFDerivAt f₁ L₁ z) (hf₂ : HasFDerivAt f₂ L₂ z)
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin b) (Fin a) ℝ)
    (hL₁ : ∀ q p, L₁ (phasePair q p) = Matrix.toEuclideanLin A₁₁ q + Matrix.toEuclideanLin A₁₂ p)
    (hL₂ : ∀ q p, L₂ (phasePair q p) = Matrix.toEuclideanLin A₂₁ q + Matrix.toEuclideanLin A₂₂ p) :
    euclidJacobian (fun w ↦ phasePair (f₁ w) (f₂ w)) z = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  have hpair := (hasFDerivAt_phasePair hf₁ hf₂).fderiv
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  conv_lhs => rw [← phasePair_phaseQ_phaseP v]
  conv_rhs => rw [← phasePair_phaseQ_phaseP v]
  rw [toEuclideanLin_euclidJacobian_apply, hpair, toEuclideanLin_fromBlocks_phasePair]
  simp only [add_apply, ContinuousLinearMap.comp_apply, phaseInl_apply, phaseInr_apply,
    phasePair_add, add_zero, zero_add]
  rw [hL₁, hL₂]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix γ β ℝ) (B : Matrix β α ℝ) (x : EuclideanSpace ℝ α) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  change (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B) x = _; rw [← Matrix.toLpLin_mul]

/-! ### Section 3.1: Reversible Hénon steps, Erratum 1, and signed Hénon steps -/

section SingleStepAndErratumOne

variable {n : ℕ}

/-- Concrete `n = 1` counterexample: even for `V = 0` and `η = 0`, the single reversible Hénon
step `henonStep` fails to be symplectic on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem not_isSymplecticMap_henonStep_one_zero :
    ¬ IsSymplecticMap
      (henonStep (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (0 : EuclideanSpace ℝ (Fin 1))) :=
  not_isSymplecticMap_henonStep (n := 1) le_rfl contDiff_const 0

/-- The Jacobian determinant of a single reversible Hénon step `henonStep V η` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` is `(-1 : ℝ) ^ n`, reversing orientation whenever `n` is odd. -/
theorem det_euclidJacobian_henonStep {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (euclidJacobian (henonStep V η) z).det = (-1 : ℝ) ^ n := by
  rw [euclidJacobian_henonStep hV]
  let M := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 1
    (euclidJacobian (gradient V) (phaseP z))
  have hmul : poissonMatrix n * M =
      Matrix.fromBlocks 1 (euclidJacobian (gradient V) (phaseP z)) 0 (-1) := by
    rw [poissonMatrix_eq_fromBlocks]
    simp [M, Matrix.fromBlocks_multiply]
  calc M.det = (poissonMatrix n * M).det := by rw [Matrix.det_mul, det_poissonMatrix, one_mul]
    _ = (-1 : ℝ) ^ n := by
      rw [hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg,
        Fintype.card_fin, Matrix.det_one, mul_one]

/-- Classical signed Hénon step `(x, y) ↦ (y + η, -x + ∇V(y))` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def signedHenonStep (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (phaseP z + η) (-phaseQ z + gradient V (phaseP z))

/-- Analytical two-sided inverse `(u, v) ↦ (-v + ∇V(u - η), u - η)` of `signedHenonStep V η`. -/
noncomputable def signedHenonStepInv (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (-phaseP z + gradient V (phaseQ z - η)) (phaseQ z - η)

section SignedStepAPI
variable (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
  (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))

theorem signedHenonStep_def :
    signedHenonStep V η z = phasePair (phaseP z + η) (-phaseQ z + gradient V (phaseP z)) := by rfl
theorem signedHenonStepInv_def :
    signedHenonStepInv V η z =
      phasePair (-phaseP z + gradient V (phaseQ z - η)) (phaseQ z - η) := by rfl

@[simp, grind =] theorem phaseQ_signedHenonStep : phaseQ (signedHenonStep V η z) = phaseP z + η :=
  phaseQ_phasePair _ _
@[simp, grind =] theorem phaseP_signedHenonStep :
    phaseP (signedHenonStep V η z) = -phaseQ z + gradient V (phaseP z) := phaseP_phasePair _ _
theorem signedHenonStep_phasePair (x y : EuclideanSpace ℝ (Fin n)) :
    signedHenonStep V η (phasePair x y) = phasePair (y + η) (-x + gradient V y) := by
  simp [signedHenonStep]

@[simp, grind =] theorem phaseQ_signedHenonStepInv :
    phaseQ (signedHenonStepInv V η z) = -phaseP z + gradient V (phaseQ z - η) :=
  phaseQ_phasePair _ _
@[simp, grind =] theorem phaseP_signedHenonStepInv :
    phaseP (signedHenonStepInv V η z) = phaseQ z - η := phaseP_phasePair _ _
theorem signedHenonStepInv_phasePair (u v : EuclideanSpace ℝ (Fin n)) :
    signedHenonStepInv V η (phasePair u v) = phasePair (-v + gradient V (u - η)) (u - η) := by
  simp [signedHenonStepInv]

@[simp, grind =] theorem signedHenonStepInv_signedHenonStep :
    signedHenonStepInv V η (signedHenonStep V η z) = z := by
  simp [signedHenonStepInv, signedHenonStep]
@[simp, grind =] theorem signedHenonStep_signedHenonStepInv :
    signedHenonStep V η (signedHenonStepInv V η z) = z := by
  simp [signedHenonStep, signedHenonStepInv]

/-- Bundled phase-space permutation induced by `signedHenonStep V η`. -/
noncomputable def signedHenonStepEquiv : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := signedHenonStep V η
  invFun := signedHenonStepInv V η
  left_inv := signedHenonStepInv_signedHenonStep V η
  right_inv := signedHenonStep_signedHenonStepInv V η

@[simp, grind =] theorem signedHenonStepEquiv_apply :
    signedHenonStepEquiv V η z = signedHenonStep V η z := by rfl
@[simp, grind =] theorem signedHenonStepEquiv_symm_apply :
    (signedHenonStepEquiv V η).symm z = signedHenonStepInv V η z := by rfl

end SignedStepAPI

/-- A `C^{m+1}` scalar potential `V` induces a `C^m` classical signed Hénon step. -/
theorem contDiff_signedHenonStep {m : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (m + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (signedHenonStep V η) :=
  contDiff_phasePair (phaseP.contDiff.add contDiff_const)
    (phaseQ.contDiff.neg.add ((hV.gradient_right le_rfl).comp phaseP.contDiff))

/-- A `C^{m+1}` scalar potential `V` induces a `C^m` inverse signed Hénon step. -/
theorem contDiff_signedHenonStepInv {m : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (m + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (signedHenonStepInv V η) :=
  contDiff_phasePair
    (phaseP.contDiff.neg.add ((hV.gradient_right le_rfl).comp (phaseQ.contDiff.sub contDiff_const)))
    (phaseQ.contDiff.sub contDiff_const)

/-- Block Jacobian of `signedHenonStep V η` for a `C²` potential `V`. -/
theorem euclidJacobian_signedHenonStep {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (signedHenonStep V η) z =
      Matrix.fromBlocks 0 1 (-1) (euclidJacobian (gradient V) (phaseP z)) := by
  have hgrad : Differentiable ℝ (gradient V) :=
    (hV.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hf₁ : HasFDerivAt (fun w ↦ phaseP w + η) phaseP z := phaseP.hasFDerivAt.add_const η
  have hf₂ : HasFDerivAt (fun w ↦ -phaseQ w + gradient V (phaseP w))
      (-phaseQ + (fderiv ℝ (gradient V) (phaseP z)).comp phaseP) z :=
    phaseQ.hasFDerivAt.neg.add ((hgrad (phaseP z)).hasFDerivAt.comp z phaseP.hasFDerivAt)
  exact euclidJacobian_phasePair_eq_fromBlocks hf₁ hf₂ 0 1 (-1)
    (euclidJacobian (gradient V) (phaseP z)) (fun _ _ ↦ by simp) fun _ _ ↦ by simp

/-- Every classical signed Hénon step `signedHenonStep V η` of a `C²` potential is globally
symplectic in a single step (contrasting with `not_isSymplecticMap_henonStep`). -/
theorem isSymplecticMap_signedHenonStep {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (signedHenonStep V η) := by
  have hd : Differentiable ℝ (signedHenonStep V η) :=
    (contDiff_signedHenonStep (m := 1)
      (by simpa only [one_add_one_eq_two] using hV) η).differentiable one_ne_zero
  refine isSymplecticMap_iff.mpr fun z ↦ ⟨hd z, ?_⟩
  rw [euclidJacobian_signedHenonStep hV, poissonMatrix_eq_fromBlocks, Matrix.fromBlocks_transpose,
    (isSymm_euclidJacobian_gradient hV (phaseP z)).eq]
  simp [Matrix.fromBlocks_multiply]

/-- The inverse signed Hénon step `signedHenonStepInv V η` of a `C²` potential is globally
symplectic. -/
theorem isSymplecticMap_signedHenonStepInv {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (signedHenonStepInv V η) := by
  have hS := isSymplecticMap_signedHenonStep hV η
  have hdInv : Differentiable ℝ (signedHenonStepInv V η) :=
    (contDiff_signedHenonStepInv (m := 1)
      (by simpa only [one_add_one_eq_two] using hV) η).differentiable one_ne_zero
  refine isSymplecticMap_iff.mpr fun z ↦ ⟨hdInv z, ?_⟩
  let J₁ := euclidJacobian (signedHenonStep V η) (signedHenonStepInv V η z)
  let J₂ := euclidJacobian (signedHenonStepInv V η) z
  have hmul : J₁ * J₂ = 1 := by
    dsimp only [J₁, J₂]
    rw [← euclidJacobian_comp (hS.differentiable _) (hdInv z),
      (funext (signedHenonStep_signedHenonStepInv V η) :
        signedHenonStep V η ∘ signedHenonStepInv V η = id), euclidJacobian_id]
  calc J₂ᵀ * poissonMatrix n * J₂
      = J₂ᵀ * (J₁ᵀ * poissonMatrix n * J₁) * J₂ := by
        rw [(isSymplecticMap_iff.mp hS (signedHenonStepInv V η z)).2]
    _ = (J₁ * J₂)ᵀ * poissonMatrix n * (J₁ * J₂) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = poissonMatrix n := by simp [hmul]

end SingleStepAndErratumOne

/-! ### Section 3.1: Feedforward HénonNets, analytical inverse, and universal approximation -/

section NeuralHenonNet

/-- List of realized scalar ANN potential-shift pairs `((V i).realizeEuclidScalar a, η i)`
defining a depth-`N` HénonNet on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def henonNetPotentials (a : ℝ → ℝ) {n N : ℕ} (V : Fin N → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)) :=
  List.ofFn fun i ↦ ((V i).realizeEuclidScalar a (hin i) (hout i), η i)

/-- Forward evaluation `\mathcal{H}(V_{N-1}, η_{N-1}) ∘ ⋯ ∘ \mathcal{H}(V_0, η_0)` of a
depth-`N` HénonNet with scalar activation `a`. -/
noncomputable def henonNetEval (a : ℝ → ℝ) {n N : ℕ} (V : Fin N → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonComp (henonNetPotentials a V hin hout η)

/-- Explicit analytical inverse `\mathcal{H}⁻¹(V_0, η_0) ∘ ⋯ ∘ \mathcal{H}⁻¹(V_{N-1}, η_{N-1})`
of `henonNetEval`. -/
noncomputable def henonNetEvalInv (a : ℝ → ℝ) {n N : ℕ} (V : Fin N → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonCompInv (henonNetPotentials a V hin hout η)

section HenonNetAPI
variable (a : ℝ → ℝ) {n N : ℕ} (V : Fin N → NeuralNetwork.ANN)
  (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
  (η : Fin N → EuclideanSpace ℝ (Fin n))

theorem henonNetPotentials_def :
    henonNetPotentials a V hin hout η =
      List.ofFn fun i ↦ ((V i).realizeEuclidScalar a (hin i) (hout i), η i) := by rfl
theorem henonNetEval_def :
    henonNetEval a V hin hout η = henonComp (henonNetPotentials a V hin hout η) := by rfl
theorem henonNetEvalInv_def :
    henonNetEvalInv a V hin hout η = henonCompInv (henonNetPotentials a V hin hout η) := by rfl

/-- Exact analytical left-inverse identity `henonNetEvalInv ... (henonNetEval ... z) = z`, valid
for arbitrary activation functions `a` and arbitrary network parameters. -/
@[simp, grind =] theorem henonNetEvalInv_henonNetEval (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    henonNetEvalInv a V hin hout η (henonNetEval a V hin hout η z) = z := by
  rw [henonNetEvalInv_def, henonNetEval_def, henonCompInv_henonComp]

/-- Exact analytical right-inverse identity `henonNetEval ... (henonNetEvalInv ... z) = z`. -/
@[simp, grind =] theorem henonNetEval_henonNetEvalInv (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    henonNetEval a V hin hout η (henonNetEvalInv a V hin hout η z) = z := by
  rw [henonNetEval_def, henonNetEvalInv_def, henonComp_henonCompInv]

/-- Every HénonNet evaluation `henonNetEval a V hin hout η` is bijective on phase space. -/
theorem bijective_henonNetEval : Function.Bijective (henonNetEval a V hin hout η) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨henonNetEvalInv a V hin hout η, henonNetEvalInv_henonNetEval a V hin hout η,
      henonNetEval_henonNetEvalInv a V hin hout η⟩

/-- Bundled phase-space permutation induced by `henonNetEval a V hin hout η`. -/
noncomputable def henonNetEvalEquiv : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := henonNetEval a V hin hout η
  invFun := henonNetEvalInv a V hin hout η
  left_inv := henonNetEvalInv_henonNetEval a V hin hout η
  right_inv := henonNetEval_henonNetEvalInv a V hin hout η

@[simp, grind =] theorem henonNetEvalEquiv_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    henonNetEvalEquiv a V hin hout η z = henonNetEval a V hin hout η z := by rfl
@[simp, grind =] theorem henonNetEvalEquiv_symm_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (henonNetEvalEquiv a V hin hout η).symm z = henonNetEvalInv a V hin hout η z := by rfl

end HenonNetAPI

@[simp, grind =] theorem henonNetEval_zero (a : ℝ → ℝ) {n : ℕ} (V : Fin 0 → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin 0 → EuclideanSpace ℝ (Fin n)) : henonNetEval a V hin hout η = id := by
  simp [henonNetEval_def, henonNetPotentials_def]
@[simp, grind =] theorem henonNetEvalInv_zero (a : ℝ → ℝ) {n : ℕ} (V : Fin 0 → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin 0 → EuclideanSpace ℝ (Fin n)) : henonNetEvalInv a V hin hout η = id := by
  simp [henonNetEvalInv_def, henonNetPotentials_def]

/-- Inductive layer decomposition at depth `N + 1`: `henonNetEval` applies layer `0` first,
followed by the remaining `N` layers. -/
theorem henonNetEval_succ (a : ℝ → ℝ) {n N : ℕ} (V : Fin (N + 1) → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    henonNetEval a V hin hout η =
      henonNetEval a (fun i ↦ V i.succ) (fun i ↦ hin i.succ) (fun i ↦ hout i.succ)
          (fun i ↦ η i.succ) ∘
        henonLayer ((V 0).realizeEuclidScalar a (hin 0) (hout 0)) (η 0) := by
  rw [henonNetEval_def, henonNetPotentials_def, List.ofFn_succ, henonComp_cons]; rfl

/-- Reverse-order inverse layer decomposition at depth `N + 1`. -/
theorem henonNetEvalInv_succ (a : ℝ → ℝ) {n N : ℕ} (V : Fin (N + 1) → NeuralNetwork.ANN)
    (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    henonNetEvalInv a V hin hout η =
      henonLayerInv ((V 0).realizeEuclidScalar a (hin 0) (hout 0)) (η 0) ∘
        henonNetEvalInv a (fun i ↦ V i.succ) (fun i ↦ hin i.succ) (fun i ↦ hout i.succ)
          (fun i ↦ η i.succ) := by
  rw [henonNetEvalInv_def, henonNetPotentials_def, List.ofFn_succ, henonCompInv_cons]; rfl

private lemma contDiff_henonNetPotentials {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ m a)
    {n N : ℕ} (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
    (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∀ p ∈ henonNetPotentials a V hin hout η, ContDiff ℝ m p.1 := by
  rintro p hp; rw [henonNetPotentials_def, List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
  exact (V i).contDiff_realizeEuclidScalar ha (hin i) (hout i)

/-- If the activation `a` is `C^{m+1}`, then `henonNetEval a V hin hout η` is `C^m`. -/
theorem contDiff_henonNetEval {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ (m + 1) a) {n N : ℕ}
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) : ContDiff ℝ m (henonNetEval a V hin hout η) :=
  contDiff_henonComp (contDiff_henonNetPotentials ha V hin hout η)

/-- If the activation `a` is `C^{m+1}`, then `henonNetEvalInv a V hin hout η` is `C^m`. -/
theorem contDiff_henonNetEvalInv {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ (m + 1) a) {n N : ℕ}
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) : ContDiff ℝ m (henonNetEvalInv a V hin hout η) :=
  contDiff_henonCompInv (contDiff_henonNetPotentials ha V hin hout η)

/-- **Intrinsic symplecticity of HénonNet**: whenever the scalar activation `a` is `C²`,
`henonNetEval a V hin hout η` is globally symplectic for every depth `N`, every choice of network
architectures/weights `V`, and every shift family `η`. -/
theorem isSymplecticMap_henonNetEval {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {n N : ℕ}
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (henonNetEval a V hin hout η) :=
  isSymplecticMap_henonComp (contDiff_henonNetPotentials ha V hin hout η)

/-- Whenever `a` is `C²`, the analytical inverse `henonNetEvalInv a V hin hout η` is globally
symplectic. -/
theorem isSymplecticMap_henonNetEvalInv {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {n N : ℕ}
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (henonNetEvalInv a V hin hout η) :=
  isSymplecticMap_henonCompInv (contDiff_henonNetPotentials ha V hin hout η)

/-- Intended-domain non-vacuity witness for `henonNetEval`: there exists a genuine depth-2
`Real.tanh`-activated HénonNet on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` that is smooth, symplectic,
explicitly invertible, and non-identity (`henonNetEval ... 0 ≠ 0`). -/
theorem exists_nontrivial_henonNetEval :
    ∃ (V : Fin 2 → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = 1)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ (henonNetEval Real.tanh V hin hout η) ∧
        IsSymplecticMap (henonNetEval Real.tanh V hin hout η) ∧
        henonNetEval Real.tanh V hin hout η 0 ≠ 0 := by
  let net0 := NeuralNetwork.ANN.single ⟨(0 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  let V : Fin 2 → NeuralNetwork.ANN := fun _ ↦ net0
  let hin : ∀ i, (V i).inDim = 1 := fun _ ↦ rfl
  let hout : ∀ i, (V i).outDim = 1 := fun _ ↦ rfl
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let η : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then e₀ else 0
  have hrealV : ∀ i : Fin 2, (V i).realizeEuclidScalar Real.tanh (hin i) (hout i) =
      Function.const (EuclideanSpace ℝ (Fin 1)) 0 := fun _ ↦ funext fun x ↦ by
    change ((0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x.ofLp + (0 : Fin 1 → ℝ)) 0 = 0; simp
  have hstep : ∀ (i : Fin 2) δ x y,
      henonStep ((V i).realizeEuclidScalar Real.tanh (hin i) (hout i)) δ (phasePair x y) =
        phasePair (y + δ) x := fun i δ x y ↦ by
    rw [henonStep_phasePair, hrealV i, gradient_const, add_zero]
  have hL0 : henonLayer ((V 0).realizeEuclidScalar Real.tanh (hin 0) (hout 0)) (η 0) 0 =
      phasePair ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) := by
    rw [henonLayer_apply, ← phasePair_zero_zero]
    change (henonStep _ e₀)^[4] (phasePair 0 0) = _
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep 0, zero_add,
      two_smul]
  have hL1 : ∀ z, henonLayer ((V 1).realizeEuclidScalar Real.tanh (hin 1) (hout 1)) (η 1)
      (phasePair z z) = phasePair z z := fun z ↦ by
    rw [henonLayer_apply]; change (henonStep _ 0)^[4] (phasePair z z) = _
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep 1, add_zero]
  refine ⟨V, hin, hout, η, contDiff_henonNetEval (m := ∞) NeuralNetwork.contDiff_tanh V hin hout η,
    isSymplecticMap_henonNetEval NeuralNetwork.contDiff_tanh V hin hout η, fun h0 ↦ ?_⟩
  rw [henonNetEval_succ, henonNetEval_succ, henonNetEval_zero, Function.id_comp,
    Function.comp_apply, hL0, Fin.succ_zero_eq_one, hL1 ((2 : ℝ) • e₀)] at h0
  have hq := congrArg (fun z ↦ (phaseQ z).ofLp 0) h0
  simp [e₀, EuclideanSpace.single] at hq

private noncomputable def quadFormPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin B u, u⟫_ℝ

private lemma contDiff_quadFormPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadFormPotential B) :=
  contDiff_const.mul
    (((Matrix.toEuclideanLin B).toContinuousLinearMap).contDiff.inner ℝ contDiff_id)

private lemma gradient_quadFormPotential {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (u : EuclideanSpace ℝ (Fin n)) :
    gradient (quadFormPotential B) u = Matrix.toEuclideanLin B u := by
  let L := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hsym : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanLin B x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin B y⟫_ℝ := fun x y ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq]
  have hquad := ((L.hasFDerivAt (x := u)).inner ℝ (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    (hquad.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))).gradient
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
    smul_eq_mul, toDual_apply_apply, L, LinearMap.coe_toContinuousLinearMap']
  linarith [real_inner_comm (Matrix.toEuclideanLin B v) u, hsym u v]

private lemma upperPotentialShear_quadFormPotential {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    upperPotentialShear (quadFormPotential B) z =
      Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z := by
  conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [Matrix.upperSymplecticShear_def, toEuclideanLin_fromBlocks_phasePair,
    upperPotentialShear_def, gradient_quadFormPotential hB]; simp

private lemma lowerPotentialShear_quadFormPotential {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    lowerPotentialShear (quadFormPotential C) z =
      Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z := by
  conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [Matrix.lowerSymplecticShear_def, toEuclideanLin_fromBlocks_phasePair,
    lowerPotentialShear_def, gradient_quadFormPotential hC]; simp [add_comm]

private lemma exists_henonComp_eq_shearList_on_closedBall {n : ℕ} :
    ∀ (shears : List (Bool × Matrix (Fin n) (Fin n) ℝ)),
      (∀ p ∈ shears, p.2.IsSymm) → ∀ {R : ℝ}, 0 ≤ R →
      ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
        (∀ q ∈ layers, ContDiff ℝ ∞ q.1 ∧ HasCompactSupport q.1) ∧
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
            henonComp layers z =
              shears.foldr (fun p acc w ↦
                acc ((if p.1 then Matrix.toEuclideanLin (Matrix.upperSymplecticShear p.2)
                  else Matrix.toEuclideanLin (Matrix.lowerSymplecticShear p.2)) w)) id z
  | [], _, _, _ => ⟨[], by simp, fun _ _ ↦ by rw [henonComp_nil]; rfl⟩
  | (b, M) :: rest, hM, R, hR => by
    have hMs : M.IsSymm := hM (b, M) List.mem_cons_self
    let Φ := if b then upperPotentialShear (quadFormPotential M)
      else lowerPotentialShear (quadFormPotential M)
    have hΦ_eq : ∀ w, Φ w = (if b then Matrix.toEuclideanLin (Matrix.upperSymplecticShear M)
        else Matrix.toEuclideanLin (Matrix.lowerSymplecticShear M)) w := fun w ↦ by
      cases b <;> [exact lowerPotentialShear_quadFormPotential hMs w;
        exact upperPotentialShear_quadFormPotential hMs w]
    have hΦ_cont : Continuous Φ := by
      cases b <;>
        [exact (contDiff_lowerPotentialShear (k := ∞) (contDiff_quadFormPotential M)).continuous;
        exact (contDiff_upperPotentialShear (k := ∞) (contDiff_quadFormPotential M)).continuous]
    obtain ⟨V, η, hVs, hVc, hVz⟩ : ∃ V η, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
        ∀ z ∈ Metric.closedBall 0 R, henonLayer V η z = Φ z := by
      cases b <;>
        [exact exists_henonLayer_eq_lowerPotentialShear_on_closedBall hR
          (contDiff_quadFormPotential M);
        exact exists_henonLayer_eq_upperPotentialShear_on_closedBall hR
          (contDiff_quadFormPotential M)]
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R).image
      hΦ_cont).isBounded.subset_closedBall 0
    obtain ⟨restLayers, hrest_props, hrest_eq⟩ := exists_henonComp_eq_shearList_on_closedBall rest
      (fun p hp ↦ hM p (List.mem_cons_of_mem _ hp)) (le_max_left 0 B)
    refine ⟨(V, η) :: restLayers,
      fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hVs, hVc⟩) (hrest_props q), fun z hz ↦ ?_⟩
    have hΦz : Φ z ∈ Metric.closedBall 0 (max 0 B) :=
      closedBall_subset_closedBall (le_max_right 0 B) (hB (mem_image_of_mem Φ hz))
    rw [henonComp_cons, Function.comp_apply, hVz z hz, hrest_eq (Φ z) hΦz]; simp [hΦ_eq]

private lemma exists_henonComp_eq_toEuclideanLin_on_closedBall {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
      (∀ p ∈ layers, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1) ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
          henonComp layers z = Matrix.toEuclideanLin S z := by
  obtain ⟨B₁, C₁, B₂, C₂, B₃, hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ :=
    SymplecticGroup.exists_five_shear_ululu hS
  let shears := [(true, B₃), (false, C₂), (true, B₂), (false, C₁), (true, B₁)]
  have hshears : ∀ p ∈ shears, p.2.IsSymm := fun p hp ↦ by
    simp only [shears, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨layers, hprops, hball⟩ := exists_henonComp_eq_shearList_on_closedBall shears hshears hR
  refine ⟨layers, hprops, fun z hz ↦ (hball z hz).trans ?_⟩
  simp only [shears, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte, id_eq]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply, ← hfac]

private lemma exists_henonComp_approx_of_isSymplecticMap {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
      (∀ p ∈ layers, ContDiff ℝ ∞ p.1) ∧ ∀ z ∈ Ω, ‖henonComp layers z - Φ z‖ < ε := by
  obtain ⟨hS, _, H, ψ, hRH, hH_smooth, _, hH_vanish, hψ0, hψ_ode, _, hψ_eq⟩ :=
    exists_compactSupport_hamiltonianFlow_comp_symplecticGroup_eq_on_compact
      hΦ_smooth hΦ_inj hΦ_symp hΩ
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
  have hΩ_sub : Ω ⊆ Metric.closedBall 0 (max 0 R₀) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_right 0 R₀))
  let S := euclidJacobian Φ 0
  obtain ⟨layers₁, hprops₁, heq₁⟩ :=
    exists_henonComp_eq_toEuclideanLin_on_closedBall hS (le_max_left 0 R₀)
  let LS := (Matrix.toEuclideanLin S).toContinuousLinearMap
  obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (max 0 R₀)).image LS.continuous).isBounded.subset_closedBall 0
  obtain ⟨layers₂, hprops₂, happrox₂⟩ :=
    exists_henonComp_approx_compactSupport_hamiltonianFlow hRH hH_smooth
      (fun t _ z hz ↦ hH_vanish t z hz) hψ0 (fun z t _ ↦ hψ_ode t z) (Φ 0) (le_max_left 0 B₁) hε
  refine ⟨layers₁ ++ layers₂,
    fun p hp ↦ (List.mem_append.mp hp).elim (fun h ↦ (hprops₁ p h).1) (fun h ↦ (hprops₂ p h).1),
    fun z hz ↦ ?_⟩
  rw [henonComp_append, Function.comp_apply, heq₁ z (hΩ_sub hz), ← hψ_eq z hz]
  exact happrox₂ (Matrix.toEuclideanLin S z)
    (closedBall_subset_closedBall (le_max_right 0 B₁) (hB₁ (mem_image_of_mem LS (hΩ_sub hz))))

private lemma exists_henonNetEval_of_approx_layers {n : ℕ} {a : ℝ → ℝ}
    (hc1 : ∀ {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))},
      IsCompact K → ContDiff ℝ 1 ψ → ∀ δ : ℝ, 0 < δ →
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = 1),
        ∀ x ∈ K, ‖gradient (Φ.realizeEuclidScalar a hin hout) x - gradient ψ x‖ < δ)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    (hlayers : ∀ p ∈ layers, ContDiff ℝ ∞ p.1)
    (happrox : ∀ z ∈ Ω, ‖henonComp layers z - Φ z‖ < ε / 2) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      ∀ z ∈ Ω, ‖henonNetEval a V hin hout η z - Φ z‖ < ε := by
  let N := layers.length
  let V₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ layers[i].1
  let η : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ layers[i].2
  have hV₀ : ∀ i, ContDiff ℝ 2 (V₀ i) := fun i ↦
    (hlayers layers[i] (List.getElem_mem ..)).of_le (by simp)
  obtain ⟨R₀, _, δ, hδ, hstab⟩ :=
    exists_henonComp_sub_lt_of_gradient_sub_lt hV₀ η hΩ (half_pos hε)
  choose V hin hout hVgrad using fun i : Fin N ↦
    hc1 (isCompact_closedBall 0 R₀) ((hV₀ i).of_le (by norm_num)) δ hδ
  refine ⟨N, V, hin, hout, η, fun z hz ↦ ?_⟩
  have hlist : List.ofFn (fun i : Fin N ↦ (V₀ i, η i)) = layers :=
    List.ext_getElem (by simp [N]) fun _ _ _ ↦ by simp [V₀, η]
  have h1 := hstab (fun i ↦ (V i).realizeEuclidScalar a (hin i) (hout i)) hVgrad z hz
  rw [hlist, ← henonNetPotentials_def, ← henonNetEval_def] at h1
  calc ‖henonNetEval a V hin hout η z - Φ z‖
      = ‖(henonNetEval a V hin hout η z - henonComp layers z) + (henonComp layers z - Φ z)‖ := by
        abel_nf
    _ ≤ ‖henonNetEval a V hin hout η z - henonComp layers z‖ + ‖henonComp layers z - Φ z‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (happrox z hz)
    _ = ε := add_halves ε

/-- **Universal approximation of symplectic maps by HénonNets (smooth non-polynomial activation)**:
any injective `C^∞` symplectic map `Φ : ℝ^{2n} → ℝ^{2n}` is uniformly approximated within `ε` on
any compact `Ω ⊆ ℝ^{2n}` by a symplectic feedforward HénonNet. -/
theorem exists_henonNetEval_approx_of_not_polynomial {n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (henonNetEval a V hin hout η) ∧
        ∀ z ∈ Ω, ‖henonNetEval a V hin hout η z - Φ z‖ < ε := by
  obtain ⟨layers, hlayers, happrox⟩ :=
    exists_henonComp_approx_of_isSymplecticMap hΦ_smooth hΦ_inj hΦ_symp hΩ (half_pos hε)
  obtain ⟨N, V, hin, hout, η, hnet⟩ := exists_henonNetEval_of_approx_layers
    (fun hK hψ _ hδ ↦ by
      obtain ⟨Φi, hi, ho, _, _, hg⟩ :=
        NeuralNetwork.ANN.exists_realizeEuclidScalar_c1_approx_of_not_polynomial ha hnp hK hψ hδ
      exact ⟨Φi, hi, ho, hg⟩) hΩ hε layers hlayers happrox
  exact ⟨N, V, hin, hout, η, isSymplecticMap_henonNetEval (ha.of_le (by simp)) V hin hout η, hnet⟩

/-- **Universal approximation of symplectic maps by HénonNets (bounded non-constant `C²`
activation)**: same conclusion for any bounded non-constant `C²` activation `a`. -/
theorem exists_henonNetEval_approx_of_bounded_nonconstant {n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |a t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, a t₁ ≠ a t₂)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (henonNetEval a V hin hout η) ∧
        ∀ z ∈ Ω, ‖henonNetEval a V hin hout η z - Φ z‖ < ε := by
  obtain ⟨layers, hlayers, happrox⟩ :=
    exists_henonComp_approx_of_isSymplecticMap hΦ_smooth hΦ_inj hΦ_symp hΩ (half_pos hε)
  obtain ⟨N, V, hin, hout, η, hnet⟩ := exists_henonNetEval_of_approx_layers
    (fun hK hψ _ hδ ↦ by
      obtain ⟨Φi, hi, ho, _, _, hg⟩ :=
        NeuralNetwork.ANN.exists_realizeEuclidScalar_c1_approx_of_bounded_nonconstant
          (ha.of_le (by norm_num)) hbdd hnc hK hψ hδ
      exact ⟨Φi, hi, ho, hg⟩) hΩ hε layers hlayers happrox
  exact ⟨N, V, hin, hout, η, isSymplecticMap_henonNetEval ha V hin hout η, hnet⟩

/-- Universal approximation of smooth injective symplectic maps by `Real.tanh`-activated
HénonNets. -/
theorem exists_henonNetEval_tanh_approx {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (henonNetEval Real.tanh V hin hout η) ∧
        ∀ z ∈ Ω, ‖henonNetEval Real.tanh V hin hout η z - Φ z‖ < ε :=
  exists_henonNetEval_approx_of_not_polynomial NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hΦ_smooth hΦ_inj hΦ_symp hΩ hε

/-- Universal approximation of smooth injective symplectic maps by `Real.sigmoid`-activated
HénonNets. -/
theorem exists_henonNetEval_sigmoid_approx {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (henonNetEval Real.sigmoid V hin hout η) ∧
        ∀ z ∈ Ω, ‖henonNetEval Real.sigmoid V hin hout η z - Φ z‖ < ε :=
  exists_henonNetEval_approx_of_not_polynomial (contDiff_sigmoid.of_le le_top)
    NeuralNetwork.not_exists_polynomial_eval_sigmoid hΦ_smooth hΦ_inj hΦ_symp hΩ hε

/-- Universal approximation of smooth injective symplectic maps by `Real.softplus`-activated
HénonNets. -/
theorem exists_henonNetEval_softplus_approx {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (henonNetEval Real.softplus V hin hout η) ∧
        ∀ z ∈ Ω, ‖henonNetEval Real.softplus V hin hout η z - Φ z‖ < ε :=
  exists_henonNetEval_approx_of_not_polynomial NeuralNetwork.contDiff_softplus
    NeuralNetwork.not_exists_polynomial_eval_softplus hΦ_smooth hΦ_inj hΦ_symp hΩ hε

end NeuralHenonNet

end Papers.arxiv_2508_11911

end
