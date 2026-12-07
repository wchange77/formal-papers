/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco
   Canini, Peter Richtárik, "Kimad: Adaptive Gradient Compression with Bandwidth Awareness",
   arXiv:2312.08053 (v1), https://arxiv.org/abs/2312.08053v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.LayerSmooth
public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.Compression.Unbiased

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Layer-Wise EF21 Convergence Analysis for Kimad

Formalization under standard Lean axioms of the layer-wise Error Feedback 21 (EF21)
optimization algorithm and its nonconvex convergence rate theorem from *Kimad: Adaptive Gradient
Compression with Bandwidth Awareness* (`arXiv:2312.08053v1`, Section 3.3 and Appendices D–F):

- **Layer-wise and global smoothness assumptions**: positive coordinate-wise smoothness
  (`HasLayerSmoothness`) and positive global gradient Lipschitz smoothness
  (`HasGlobalSmoothness`) on finite Euclidean $\ell^2$-product Hilbert spaces `PiLp 2 H`, together
  with the global-to-layer smoothness bridge (`HasGlobalSmoothness.hasLayerSmoothness`).
- **Layer-wise EF21 dynamics**: deterministic (`layerEF21DetIter`) and stochastic
  (`layerEF21Iter`) coupled block updates $x_i^{k+1} = x_i^k - \gamma_i^k \hat{u}_i^k$ and
  $\hat{u}_i^{k+1} = \hat{u}_i^k + \mathcal{C}_i^k(\nabla_i f(x^{k+1}) - \hat{u}_i^k)$.
- **Technical inequalities and three-point contraction**: Young's squared-norm inequality
  (`young_sq_norm_add_le`), completion-of-squares step identity (`lem_relation`), one-step
  layer-wise gradient descent bound (`lem_descent`), weighted gradient error potentials
  (`layerGradError`, `weightedGradError`), contraction/error parameters (`thetaCoeff`,
  `betaCoeff`, `minThetaCoeff`), and conditional/deterministic three-point contraction (3PC)
  inequalities (`lem_theta_beta`, `lem_theta_beta_det`).
- **Step-size condition and main nonconvex convergence theorems**: quadratic step-size
  condition (`SatisfiesMainStepsize`), existence of admissible positive step sizes
  (`exists_mainStepsize`), and the $\mathcal{O}(1/K)$ convergence rate on general filtered
  probability spaces (`thm_main`), canonical infinite-product probability spaces
  (`thm_main_prod`), and deterministic contractive compressors (`thm_main_det`).

## Main declarations

- **Smoothness assumptions**: `HasLayerSmoothness`, `hasLayerSmoothness_def`,
  `hasLayerSmoothness_iff`, `HasLayerSmoothness.pos`, `HasLayerSmoothness.isLayerSmooth`,
  `HasGlobalSmoothness`, `hasGlobalSmoothness_def`, `hasGlobalSmoothness_iff`,
  `HasGlobalSmoothness.pos`, `HasGlobalSmoothness.hasLipschitzGrad`,
  `HasGlobalSmoothness.hasLayerSmoothness`.
- **Layer-wise EF21 iterations**: `layerEF21DetIter`, `layerEF21DetIter_def`,
  `layerEF21DetIter_fst_zero`, `layerEF21DetIter_snd_zero`, `layerEF21DetIter_fst_succ`,
  `layerEF21DetIter_snd_succ`, `layerEF21Iter`, `layerEF21Iter_def`,
  `layerEF21Iter_fst_zero`, `layerEF21Iter_snd_zero`, `layerEF21Iter_fst_succ`,
  `layerEF21Iter_snd_succ`, `layerEF21Iter_const_eq_det`.
- **Technical lemmas & 3PC bounds**: `young_sq_norm_add_le`, `lem_relation`, `lem_descent`,
  `layerGradError`, `layerGradError_def`, `layerGradError_apply`, `layerGradError_nonneg`,
  `weightedGradError`, `weightedGradError_def`, `weightedGradError_apply`,
  `weightedGradError_nonneg`, `thetaCoeff`, `thetaCoeff_def`, `thetaCoeff_pos_of_lt`,
  `betaCoeff`, `betaCoeff_def`, `betaCoeff_nonneg`, `minThetaCoeff`, `minThetaCoeff_def`,
  `minThetaCoeff_pos`, `minThetaCoeff_le`, `lem_theta_beta`, `lem_theta_beta_det`.
- **Step-size admissibility & main convergence theorems**: `SatisfiesMainStepsize`,
  `satisfiesMainStepsize_def`, `satisfiesMainStepsize_iff`, `exists_mainStepsize`,
  `thm_main`, `thm_main_prod`, `thm_main_det`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.08053v1`):
- Section 3.3, Equations (4)–(6): `layerEF21DetIter`, `layerEF21Iter`.
- Section 3.3, Theorem 1 and Equation (8): `SatisfiesMainStepsize`, `exists_mainStepsize`,
  `thm_main`, `thm_main_prod`, `thm_main_det`.
- Appendix D, Assumption 1 (`ass:L_i`): `HasLayerSmoothness`.
- Appendix D, Assumption 2 (`ass:L`): `HasGlobalSmoothness`,
  `HasGlobalSmoothness.hasLayerSmoothness`.
- Appendix D, Equation (10): `layerGradError`, `weightedGradError`.
- Appendix D, Equation (11): `young_sq_norm_add_le`.
- Appendix E, Lemma 1 (`lem:relation`, Equation (13)): `lem_relation`.
- Appendix E, Lemma 2 (`lem:98u09ufd_897`): `lem_descent`.
- Appendix E, Lemma 3 (`lem:theta-beta`, Equations (15)–(16)): `thetaCoeff`, `betaCoeff`,
  `minThetaCoeff`, `lem_theta_beta`, `lem_theta_beta_det`.
- Appendix F, Proof of Theorem 1: `thm_main`, `thm_main_prod`, `thm_main_det`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory

namespace Papers.arxiv_2312_08053

/-! ### Layer-wise and global smoothness assumptions -/

section SmoothnessAssumptions

variable {ℓ : ℕ} {H : Fin ℓ → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Layer-wise smoothness assumption on a finite Euclidean $\ell^2$-product Hilbert space
`PiLp 2 H`: each coordinate smoothness modulus $L_i$ is strictly positive and $f$ is layer-wise
$L$-smooth with gradient field `gradF`. -/
def HasLayerSmoothness (L : Fin ℓ → ℝ) (f : PiLp 2 H → ℝ) (gradF : PiLp 2 H → PiLp 2 H) : Prop :=
  (∀ i : Fin ℓ, 0 < L i) ∧ Optimization.IsLayerSmooth L f gradF

/-- Definitional unfolding of `HasLayerSmoothness`. -/
theorem hasLayerSmoothness_def (L : Fin ℓ → ℝ) (f : PiLp 2 H → ℝ)
    (gradF : PiLp 2 H → PiLp 2 H) :
    HasLayerSmoothness L f gradF =
      ((∀ i : Fin ℓ, 0 < L i) ∧ Optimization.IsLayerSmooth L f gradF) :=
  rfl

/-- Characterization of `HasLayerSmoothness` as coordinate positivity together with
`Optimization.IsLayerSmooth`. -/
@[simp, grind =]
theorem hasLayerSmoothness_iff {L : Fin ℓ → ℝ} {f : PiLp 2 H → ℝ}
    {gradF : PiLp 2 H → PiLp 2 H} :
    HasLayerSmoothness L f gradF ↔
      (∀ i : Fin ℓ, 0 < L i) ∧ Optimization.IsLayerSmooth L f gradF :=
  Iff.rfl

/-- Each coordinate smoothness modulus $L_i$ of a layer-wise smooth objective is strictly
positive. -/
theorem HasLayerSmoothness.pos {L : Fin ℓ → ℝ} {f : PiLp 2 H → ℝ}
    {gradF : PiLp 2 H → PiLp 2 H} (h : HasLayerSmoothness L f gradF) (i : Fin ℓ) :
    0 < L i :=
  h.1 i

/-- Underlying `Optimization.IsLayerSmooth` witness extracted from `HasLayerSmoothness`. -/
theorem HasLayerSmoothness.isLayerSmooth {L : Fin ℓ → ℝ} {f : PiLp 2 H → ℝ}
    {gradF : PiLp 2 H → PiLp 2 H} (h : HasLayerSmoothness L f gradF) :
    Optimization.IsLayerSmooth L f gradF :=
  h.2

/-- Global smoothness assumption on a finite Euclidean $\ell^2$-product Hilbert space
`PiLp 2 H`: the global smoothness modulus $L$ is strictly positive and $f$ has $L$-Lipschitz
gradient `gradF`. -/
def HasGlobalSmoothness (L : ℝ) (f : PiLp 2 H → ℝ) (gradF : PiLp 2 H → PiLp 2 H) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f gradF

/-- Definitional unfolding of `HasGlobalSmoothness`. -/
theorem hasGlobalSmoothness_def (L : ℝ) (f : PiLp 2 H → ℝ) (gradF : PiLp 2 H → PiLp 2 H) :
    HasGlobalSmoothness L f gradF = (0 < L ∧ TauCeti.HasLipschitzGrad L f gradF) :=
  rfl

/-- Characterization of `HasGlobalSmoothness` as positivity of $L$ together with
`TauCeti.HasLipschitzGrad`. -/
@[simp, grind =]
theorem hasGlobalSmoothness_iff {L : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H} :
    HasGlobalSmoothness L f gradF ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f gradF :=
  Iff.rfl

/-- Positivity of the global smoothness constant $L$. -/
theorem HasGlobalSmoothness.pos {L : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (h : HasGlobalSmoothness L f gradF) :
    0 < L :=
  h.1

/-- Underlying `TauCeti.HasLipschitzGrad` witness extracted from `HasGlobalSmoothness`. -/
theorem HasGlobalSmoothness.hasLipschitzGrad {L : ℝ} {f : PiLp 2 H → ℝ}
    {gradF : PiLp 2 H → PiLp 2 H} (h : HasGlobalSmoothness L f gradF) :
    TauCeti.HasLipschitzGrad L f gradF :=
  h.2

/-- Every globally $L$-smooth objective on `PiLp 2 H` satisfies `HasLayerSmoothness` with
constant layer modulus `fun _ ↦ L`. -/
theorem HasGlobalSmoothness.hasLayerSmoothness {L : ℝ} {f : PiLp 2 H → ℝ}
    {gradF : PiLp 2 H → PiLp 2 H} (h : HasGlobalSmoothness L f gradF) :
    HasLayerSmoothness (fun _ : Fin ℓ ↦ L) f gradF :=
  ⟨fun _ ↦ h.pos, Optimization.isLayerSmooth_const_of_hasLipschitzGrad h.hasLipschitzGrad⟩

end SmoothnessAssumptions

/-! ### Layer-wise EF21 iterations -/

section LayerEF21Iteration

variable {ℓ : ℕ} {H : Fin ℓ → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, Module ℝ (H i)]

/-- Deterministic layer-wise EF21 iteration returning the pair `(x, \hat{u})` of iterate
sequences `ℕ → PiLp 2 H` initialized at `(x0, uHat0)`. -/
def layerEF21DetIter (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) :
    (ℕ → PiLp 2 H) × (ℕ → PiLp 2 H) :=
  let pair : ℕ → PiLp 2 H × PiLp 2 H :=
    Nat.rec (x0, uHat0) fun k prev ↦
      let xNext : PiLp 2 H := WithLp.toLp 2 (fun i : Fin ℓ ↦ prev.1 i - γ k i • prev.2 i)
      let uNext : PiLp 2 H :=
        WithLp.toLp 2 (fun i : Fin ℓ ↦ prev.2 i + C k i (gradF xNext i - prev.2 i))
      (xNext, uNext)
  (fun k ↦ (pair k).1, fun k ↦ (pair k).2)

/-- Definitional unfolding of `layerEF21DetIter`. -/
theorem layerEF21DetIter_def (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) :
    layerEF21DetIter gradF C γ x0 uHat0 =
      let pair : ℕ → PiLp 2 H × PiLp 2 H :=
        Nat.rec (x0, uHat0) fun k prev ↦
          let xNext : PiLp 2 H := WithLp.toLp 2 (fun i : Fin ℓ ↦ prev.1 i - γ k i • prev.2 i)
          let uNext : PiLp 2 H :=
            WithLp.toLp 2 (fun i : Fin ℓ ↦ prev.2 i + C k i (gradF xNext i - prev.2 i))
          (xNext, uNext)
      (fun k ↦ (pair k).1, fun k ↦ (pair k).2) :=
  rfl

/-- Initial model state of `layerEF21DetIter` at step `0`. -/
@[simp, grind =]
theorem layerEF21DetIter_fst_zero (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) :
    (layerEF21DetIter gradF C γ x0 uHat0).1 0 = x0 :=
  rfl

/-- Initial gradient estimator of `layerEF21DetIter` at step `0`. -/
@[simp, grind =]
theorem layerEF21DetIter_snd_zero (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) :
    (layerEF21DetIter gradF C γ x0 uHat0).2 0 = uHat0 :=
  rfl

/-- Model update equation of `layerEF21DetIter` at step `k + 1`. -/
@[simp, grind =]
theorem layerEF21DetIter_fst_succ (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) (k : ℕ) :
    (layerEF21DetIter gradF C γ x0 uHat0).1 (k + 1) =
      WithLp.toLp 2 (fun i : Fin ℓ ↦
        (layerEF21DetIter gradF C γ x0 uHat0).1 k i -
          γ k i • (layerEF21DetIter gradF C γ x0 uHat0).2 k i) :=
  rfl

/-- Gradient estimator update equation of `layerEF21DetIter` at step `k + 1`. -/
@[simp, grind =]
theorem layerEF21DetIter_snd_succ (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) (k : ℕ) :
    (layerEF21DetIter gradF C γ x0 uHat0).2 (k + 1) =
      WithLp.toLp 2 (fun i : Fin ℓ ↦
        (layerEF21DetIter gradF C γ x0 uHat0).2 k i +
          C k i (gradF ((layerEF21DetIter gradF C γ x0 uHat0).1 (k + 1)) i -
            (layerEF21DetIter gradF C γ x0 uHat0).2 k i)) :=
  rfl

/-- Stochastic layer-wise EF21 iteration returning the pair `(x, \hat{u})` of random iterate
processes `ℕ → Ω → PiLp 2 H` initialized at `(x0, uHat0)`. -/
def layerEF21Iter {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) :
    (ℕ → Ω → PiLp 2 H) × (ℕ → Ω → PiLp 2 H) :=
  let pair : ℕ → Ω → PiLp 2 H × PiLp 2 H :=
    Nat.rec (fun ω ↦ (x0 ω, uHat0 ω)) fun k prev ω ↦
      let xNext : PiLp 2 H :=
        WithLp.toLp 2 (fun i : Fin ℓ ↦ (prev ω).1 i - γ k i • (prev ω).2 i)
      let uNext : PiLp 2 H :=
        WithLp.toLp 2 (fun i : Fin ℓ ↦ (prev ω).2 i + C k i ω (gradF xNext i - (prev ω).2 i))
      (xNext, uNext)
  (fun k ω ↦ (pair k ω).1, fun k ω ↦ (pair k ω).2)

/-- Definitional unfolding of `layerEF21Iter`. -/
theorem layerEF21Iter_def {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) :
    layerEF21Iter gradF C γ x0 uHat0 =
      let pair : ℕ → Ω → PiLp 2 H × PiLp 2 H :=
        Nat.rec (fun ω ↦ (x0 ω, uHat0 ω)) fun k prev ω ↦
          let xNext : PiLp 2 H :=
            WithLp.toLp 2 (fun i : Fin ℓ ↦ (prev ω).1 i - γ k i • (prev ω).2 i)
          let uNext : PiLp 2 H :=
            WithLp.toLp 2 (fun i : Fin ℓ ↦ (prev ω).2 i + C k i ω (gradF xNext i - (prev ω).2 i))
          (xNext, uNext)
      (fun k ω ↦ (pair k ω).1, fun k ω ↦ (pair k ω).2) :=
  rfl

/-- Initial model state of `layerEF21Iter` at step `0`. -/
@[simp, grind =]
theorem layerEF21Iter_fst_zero {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) (ω : Ω) :
    (layerEF21Iter gradF C γ x0 uHat0).1 0 ω = x0 ω :=
  rfl

/-- Initial gradient estimator of `layerEF21Iter` at step `0`. -/
@[simp, grind =]
theorem layerEF21Iter_snd_zero {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) (ω : Ω) :
    (layerEF21Iter gradF C γ x0 uHat0).2 0 ω = uHat0 ω :=
  rfl

/-- Model update equation of `layerEF21Iter` at step `k + 1`. -/
@[simp, grind =]
theorem layerEF21Iter_fst_succ {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) (k : ℕ) (ω : Ω) :
    (layerEF21Iter gradF C γ x0 uHat0).1 (k + 1) ω =
      WithLp.toLp 2 (fun i : Fin ℓ ↦
        (layerEF21Iter gradF C γ x0 uHat0).1 k ω i -
          γ k i • (layerEF21Iter gradF C γ x0 uHat0).2 k ω i) :=
  rfl

/-- Gradient estimator update equation of `layerEF21Iter` at step `k + 1`. -/
@[simp, grind =]
theorem layerEF21Iter_snd_succ {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H) (k : ℕ) (ω : Ω) :
    (layerEF21Iter gradF C γ x0 uHat0).2 (k + 1) ω =
      WithLp.toLp 2 (fun i : Fin ℓ ↦
        (layerEF21Iter gradF C γ x0 uHat0).2 k ω i +
          C k i ω (gradF ((layerEF21Iter gradF C γ x0 uHat0).1 (k + 1) ω) i -
            (layerEF21Iter gradF C γ x0 uHat0).2 k ω i)) :=
  rfl

/-- On deterministic initial vectors and $\omega$-independent compressors, `layerEF21Iter` agrees
pointwise with `layerEF21DetIter`. -/
theorem layerEF21Iter_const_eq_det {Ω : Type*} (gradF : PiLp 2 H → PiLp 2 H)
    (C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i)
    (γ : ℕ → Fin ℓ → ℝ) (x0 uHat0 : PiLp 2 H) (k : ℕ) (ω : Ω) :
    (layerEF21Iter gradF (fun k i _ u ↦ C k i u) γ (fun _ ↦ x0) (fun _ ↦ uHat0)).1 k ω =
      (layerEF21DetIter gradF C γ x0 uHat0).1 k ∧
    (layerEF21Iter gradF (fun k i _ u ↦ C k i u) γ (fun _ ↦ x0) (fun _ ↦ uHat0)).2 k ω =
      (layerEF21DetIter gradF C γ x0 uHat0).2 k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      rcases ih with ⟨ihx, ihu⟩
      have hx :
          (layerEF21Iter gradF (fun k i _ u ↦ C k i u) γ (fun _ ↦ x0) (fun _ ↦ uHat0)).1
            (k + 1) ω = (layerEF21DetIter gradF C γ x0 uHat0).1 (k + 1) := by
        simp only [layerEF21Iter_fst_succ, layerEF21DetIter_fst_succ, ihx, ihu]
      refine ⟨hx, ?_⟩
      simp only [layerEF21Iter_snd_succ, layerEF21DetIter_snd_succ, hx, ihu]

end LayerEF21Iteration

/-! ### Inequalities, error potentials, and three-point contraction lemmas -/

section TechnicalLemmas

variable {ℓ : ℕ} {H : Fin ℓ → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Young's squared-norm inequality: for any $x, y$ in a real seminormed additive commutative
group and any $\zeta > 0$, $\|x + y\|^2 \le (1 + \zeta)\|x\|^2 + (1 + \zeta^{-1})\|y\|^2$. -/
theorem young_sq_norm_add_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) {ζ : ℝ}
    (hζ : 0 < ζ) :
    ‖x + y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 :=
  Optimization.norm_add_sq_le_young x y hζ

/-- Technical completion-of-squares identity for an inexact step $x^+ = x - \gamma \hat{u}$ with
$\gamma \ne 0$:
$\langle h, x^+ - x\rangle + \frac{M}{2}\|x^+ - x\|^2 =
-\frac{\gamma}{2}\|h\|^2 - \left(\frac{1}{2\gamma} - \frac{M}{2}\right)\|x^+ - x\|^2 +
\frac{\gamma}{2}\|\hat{u} - h\|^2$. -/
theorem lem_relation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x uHat h : E) {γ : ℝ} (hγ : γ ≠ 0) (M : ℝ) :
    let xPlus : E := x - γ • uHat
    ⟪h, xPlus - x⟫_ℝ + (M / 2) * ‖xPlus - x‖ ^ 2 =
      -(γ / 2) * ‖h‖ ^ 2 - (1 / (2 * γ) - M / 2) * ‖xPlus - x‖ ^ 2 +
        (γ / 2) * ‖uHat - h‖ ^ 2 :=
  Optimization.inner_add_half_norm_sq_step_eq x uHat h hγ M

/-- One-step layer-wise gradient descent inequality under `HasLayerSmoothness`: for positive
block step sizes $\gamma_i > 0$ and update $x_i^+ = x_i - \gamma_i \hat{u}_i$,
$f(x^+) \le f(x) + \sum_i \left(-\frac{\gamma_i}{2}\|\nabla_i f(x)\|^2 -
\left(\frac{1}{2\gamma_i} - \frac{L_i}{2}\right)\|x_i^+ - x_i\|^2 +
\frac{\gamma_i}{2}\|\hat{u}_i - \nabla_i f(x)\|^2\right)$. -/
theorem lem_descent [∀ i, InnerProductSpace ℝ (H i)] {L : Fin ℓ → ℝ}
    {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (h : HasLayerSmoothness L f gradF) (x uHat : PiLp 2 H) (γ : Fin ℓ → ℝ)
    (hγ : ∀ i : Fin ℓ, 0 < γ i) :
    let xPlus : PiLp 2 H := WithLp.toLp 2 (fun i : Fin ℓ ↦ x i - γ i • uHat i)
    f xPlus ≤ f x + ∑ i : Fin ℓ, (-(γ i / 2) * ‖gradF x i‖ ^ 2 -
      (1 / (2 * γ i) - L i / 2) * ‖xPlus i - x i‖ ^ 2 + (γ i / 2) * ‖uHat i - gradF x i‖ ^ 2) :=
  h.isLayerSmooth.descent_step_le x uHat γ hγ

/-- Coordinate-wise squared gradient estimation error $G_i = \|\hat{u}_i - \nabla_i f(x)\|^2$
on layer $i$. -/
def layerGradError (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) (i : Fin ℓ) : ℝ :=
  ‖uHat i - gradF x i‖ ^ 2

/-- Definitional unfolding of `layerGradError`. -/
theorem layerGradError_def (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) (i : Fin ℓ) :
    layerGradError gradF x uHat i = ‖uHat i - gradF x i‖ ^ 2 :=
  rfl

/-- Evaluation formula for `layerGradError`. -/
@[simp, grind =]
theorem layerGradError_apply (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) (i : Fin ℓ) :
    layerGradError gradF x uHat i = ‖uHat i - gradF x i‖ ^ 2 :=
  rfl

/-- `layerGradError` is always nonnegative. -/
theorem layerGradError_nonneg (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) (i : Fin ℓ) :
    0 ≤ layerGradError gradF x uHat i :=
  sq_nonneg _

/-- Weighted sum of layer-wise squared gradient errors
$G = \sum_{i=1}^\ell \delta_i \|\hat{u}_i - \nabla_i f(x)\|^2$. -/
def weightedGradError (δ : Fin ℓ → ℝ) (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) : ℝ :=
  ∑ i : Fin ℓ, δ i * layerGradError gradF x uHat i

/-- Definitional unfolding of `weightedGradError`. -/
theorem weightedGradError_def (δ : Fin ℓ → ℝ) (gradF : PiLp 2 H → PiLp 2 H)
    (x uHat : PiLp 2 H) :
    weightedGradError δ gradF x uHat = ∑ i : Fin ℓ, δ i * layerGradError gradF x uHat i :=
  rfl

/-- Evaluation formula for `weightedGradError`. -/
@[simp, grind =]
theorem weightedGradError_apply (δ : Fin ℓ → ℝ) (gradF : PiLp 2 H → PiLp 2 H)
    (x uHat : PiLp 2 H) :
    weightedGradError δ gradF x uHat = ∑ i : Fin ℓ, δ i * layerGradError gradF x uHat i :=
  rfl

/-- For nonnegative layer weights $\delta_i \ge 0$, `weightedGradError` is nonnegative. -/
theorem weightedGradError_nonneg {δ : Fin ℓ → ℝ} (hδ : ∀ i : Fin ℓ, 0 ≤ δ i)
    (gradF : PiLp 2 H → PiLp 2 H) (x uHat : PiLp 2 H) :
    0 ≤ weightedGradError δ gradF x uHat :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hδ i) (layerGradError_nonneg gradF x uHat i)

/-- Contraction decay coefficient $\theta(\alpha, \zeta) = 1 - (1 - \alpha)(1 + \zeta)$. -/
def thetaCoeff (α ζ : ℝ) : ℝ :=
  1 - (1 - α) * (1 + ζ)

/-- Definitional unfolding of `thetaCoeff`. -/
theorem thetaCoeff_def (α ζ : ℝ) :
    thetaCoeff α ζ = 1 - (1 - α) * (1 + ζ) :=
  rfl

/-- Positivity of `thetaCoeff α ζ` whenever $(1 - \alpha)(1 + \zeta) < 1$. -/
theorem thetaCoeff_pos_of_lt {α ζ : ℝ} (h : (1 - α) * (1 + ζ) < 1) :
    0 < thetaCoeff α ζ :=
  sub_pos.mpr h

/-- Error amplification coefficient $\beta(\alpha, \zeta) = (1 - \alpha)(1 + \zeta^{-1})$. -/
def betaCoeff (α ζ : ℝ) : ℝ :=
  (1 - α) * (1 + ζ⁻¹)

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def (α ζ : ℝ) :
    betaCoeff α ζ = (1 - α) * (1 + ζ⁻¹) :=
  rfl

/-- Nonnegativity of `betaCoeff α ζ` when $\alpha \le 1$ and $\zeta > 0$. -/
theorem betaCoeff_nonneg {α ζ : ℝ} (hα : α ≤ 1) (hζ : 0 < ζ) :
    0 ≤ betaCoeff α ζ :=
  mul_nonneg (sub_nonneg.mpr hα) (by positivity)

/-- Minimum contraction decay coefficient $\theta = \min_i \theta(\alpha_i, \zeta_i)$ across
nonempty layers `[NeZero ℓ]`. -/
def minThetaCoeff [NeZero ℓ] (α ζ : Fin ℓ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ thetaCoeff (α i) (ζ i))

/-- Definitional unfolding of `minThetaCoeff`. -/
theorem minThetaCoeff_def [NeZero ℓ] (α ζ : Fin ℓ → ℝ) :
    minThetaCoeff α ζ = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ thetaCoeff (α i) (ζ i)) :=
  rfl

/-- Positivity of `minThetaCoeff α ζ` when $(1 - \alpha_i)(1 + \zeta_i) < 1$ for every layer
$i$. -/
theorem minThetaCoeff_pos [NeZero ℓ] {α ζ : Fin ℓ → ℝ}
    (h : ∀ i : Fin ℓ, (1 - α i) * (1 + ζ i) < 1) :
    0 < minThetaCoeff α ζ :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ thetaCoeff_pos_of_lt (h i)

/-- Upper bound `minThetaCoeff α ζ ≤ thetaCoeff (α i) (ζ i)` for every layer $i$. -/
theorem minThetaCoeff_le [NeZero ℓ] (α ζ : Fin ℓ → ℝ) (i : Fin ℓ) :
    minThetaCoeff α ζ ≤ thetaCoeff (α i) (ζ i) :=
  Finset.inf'_le (fun j ↦ thetaCoeff (α j) (ζ j)) (Finset.mem_univ i)

private lemma stronglyMeasurable_piLp_apply {Ω : Type*} {m : MeasurableSpace Ω}
    {v : Ω → PiLp 2 H} (hv : StronglyMeasurable[m] v) (i : Fin ℓ) :
    StronglyMeasurable[m] (fun ω ↦ v ω i) :=
  (PiLp.continuous_apply 2 H i).comp_stronglyMeasurable hv

private lemma memLp_piLp_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    {v : Ω → PiLp 2 H} (hv : MemLp v 2 ℙ) (i : Fin ℓ) :
    MemLp (fun ω ↦ v ω i) 2 ℙ :=
  hv.mono ((PiLp.continuous_apply 2 H i).comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ PiLp.norm_apply_le (v ω) i)

private lemma integrable_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have ha_int : Integrable (g a) ℙ := hg a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) ℙ :=
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
        funext ω
        exact Finset.sum_insert ha
      rw [heq]
      exact ha_int.add hs_int

private lemma integral_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) ℙ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂ℙ = ∑ i ∈ s, ∫ ω, g i ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (g a) ℙ := hg a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) ℙ :=
        integrable_finset_sum_aux s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
        funext ω
        exact Finset.sum_insert ha
      rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma memLp_piLp_of_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    {v : Ω → PiLp 2 H} (hv_sm : StronglyMeasurable v)
    (hv_coord : ∀ i : Fin ℓ, MemLp (fun ω ↦ v ω i) 2 ℙ) :
    MemLp v 2 ℙ := by
  refine (memLp_two_iff_integrable_sq_norm hv_sm.aestronglyMeasurable).mpr ?_
  have hsum : Integrable (fun ω ↦ ∑ i : Fin ℓ, ‖v ω i‖ ^ 2) ℙ :=
    integrable_finset_sum_aux Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq_norm (hv_coord i).aestronglyMeasurable).mp (hv_coord i)
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  exact (PiLp.norm_sq_eq_of_L2 H (v ω)).symm

private lemma stronglyMeasurable_piLp_of_coord {Ω : Type*} {m : MeasurableSpace Ω}
    {g : ∀ i : Fin ℓ, Ω → H i} (hg : ∀ i : Fin ℓ, StronglyMeasurable[m] (g i)) :
    StronglyMeasurable[m] (fun ω ↦ WithLp.toLp 2 (fun i : Fin ℓ ↦ g i ω)) := by
  let singleLp : ∀ i : Fin ℓ, H i → PiLp 2 H := fun i v ↦ WithLp.toLp 2 (Pi.single i v)
  have hsingle_cont : ∀ i : Fin ℓ, Continuous (singleLp i) := by
    intro i
    refine (PiLp.continuous_toLp 2 H).comp (continuous_pi fun j ↦ ?_)
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simpa only [Pi.single_eq_of_ne (Ne.symm hij)] using
        (continuous_const : Continuous (fun _ : H i ↦ (0 : H j)))
  have hsum_eq :
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin ℓ ↦ g i ω)) =
        fun ω ↦ ∑ i : Fin ℓ, singleLp i (g i ω) := by
    funext ω
    refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
    change g j ω = (WithLp.ofLp (∑ i : Fin ℓ, singleLp i (g i ω))) j
    have hlin :
        ∀ s : Finset (Fin ℓ),
          (WithLp.ofLp (∑ i ∈ s, singleLp i (g i ω))) j = ∑ i ∈ s, Pi.single i (g i ω) j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (singleLp a (g a ω)) j + (WithLp.ofLp (∑ i ∈ s, singleLp i (g i ω))) j = _
          rw [ih]
    rw [hlin Finset.univ, Finset.sum_pi_single]
    simp
  rw [hsum_eq]
  have hsum_sm :
      ∀ s : Finset (Fin ℓ), StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, singleLp i (g i ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (@stronglyMeasurable_const Ω (PiLp 2 H) m _ 0)
    | @insert a s ha ih =>
        have ha_sm : StronglyMeasurable[m] (fun ω ↦ singleLp a (g a ω)) :=
          (hsingle_cont a).comp_stronglyMeasurable (hg a)
        have hstep :
            (fun ω ↦ ∑ i ∈ insert a s, singleLp i (g i ω)) =
              fun ω ↦ singleLp a (g a ω) + ∑ i ∈ s, singleLp i (g i ω) := by
          funext ω
          exact Finset.sum_insert ha
        rw [hstep]
        exact ha_sm.add ih
  exact hsum_sm Finset.univ

/-- Conditional three-point contraction (3PC) inequality for the stochastic layer-wise EF21
iteration: for a conditional $\alpha_i$-contractive compressor $\mathcal{C}_i^k$ with respect to
$\mathcal{G}_k \le m_\Omega$, $\alpha_i \le 1$, $\zeta_i > 0$, and $\mathcal{G}_k$-strongly
measurable $L^2(\mathbb{P})$ vectors $\hat{u}^k$, $\nabla f(x^k)$, and $\nabla f(x^{k+1})$,
$\mathbb{E}[G_i^{k+1} \mid \mathcal{G}_k] \le (1 - \theta_i) G_i^k +
\beta_i \|\nabla_i f(x^{k+1}) - \nabla_i f(x^k)\|^2$ $\mathbb{P}$-almost surely. -/
theorem lem_theta_beta {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] [∀ i, Module ℝ (H i)] {𝒢 : ℕ → MeasurableSpace Ω}
    {gradF : PiLp 2 H → PiLp 2 H}
    {C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i}
    {γ : ℕ → Fin ℓ → ℝ} {x0 uHat0 : Ω → PiLp 2 H}
    {α ζ : Fin ℓ → ℝ} (k : ℕ) (i : Fin ℓ)
    (hC : Optimization.IsCondContractiveCompressor (𝒢 k) ℙ (C k i) (α i))
    (h𝒢 : 𝒢 k ≤ mΩ) (hα : α i ≤ 1) (hζ : 0 < ζ i)
    (hu_sm : StronglyMeasurable[𝒢 k] ((layerEF21Iter gradF C γ x0 uHat0).2 k))
    (hu_mem : MemLp ((layerEF21Iter gradF C γ x0 uHat0).2 k) 2 ℙ)
    (hg_sm : StronglyMeasurable[𝒢 k]
      (fun ω ↦ gradF ((layerEF21Iter gradF C γ x0 uHat0).1 k ω)))
    (hg_mem : MemLp (fun ω ↦ gradF ((layerEF21Iter gradF C γ x0 uHat0).1 k ω)) 2 ℙ)
    (hg_next_sm : StronglyMeasurable[𝒢 k]
      (fun ω ↦ gradF ((layerEF21Iter gradF C γ x0 uHat0).1 (k + 1) ω)))
    (hg_next_mem : MemLp
      (fun ω ↦ gradF ((layerEF21Iter gradF C γ x0 uHat0).1 (k + 1) ω)) 2 ℙ) :
    let x := (layerEF21Iter gradF C γ x0 uHat0).1
    let uHat := (layerEF21Iter gradF C γ x0 uHat0).2
    ℙ[fun ω ↦ layerGradError gradF (x (k + 1) ω) (uHat (k + 1) ω) i | 𝒢 k] ≤ᵐ[ℙ]
      fun ω ↦ (1 - thetaCoeff (α i) (ζ i)) * layerGradError gradF (x k ω) (uHat k ω) i +
        betaCoeff (α i) (ζ i) * ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2 := by
  dsimp only
  exact hC.condExp_three_point_bound h𝒢 hα hζ
    (stronglyMeasurable_piLp_apply hu_sm i) (memLp_piLp_apply hu_mem i)
    (stronglyMeasurable_piLp_apply hg_sm i) (memLp_piLp_apply hg_mem i)
    (stronglyMeasurable_piLp_apply hg_next_sm i) (memLp_piLp_apply hg_next_mem i)

/-- Deterministic three-point contraction (3PC) inequality for `layerEF21DetIter`:
for a deterministic $\alpha_i$-contractive compressor $C_i^k$ with $\alpha_i \le 1$ and
$\zeta_i > 0$,
$G_i^{k+1} \le (1 - \theta_i) G_i^k + \beta_i \|\nabla_i f(x^{k+1}) - \nabla_i f(x^k)\|^2$. -/
theorem lem_theta_beta_det [∀ i, Module ℝ (H i)] {gradF : PiLp 2 H → PiLp 2 H}
    {C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i}
    {γ : ℕ → Fin ℓ → ℝ} {x0 uHat0 : PiLp 2 H}
    {α ζ : Fin ℓ → ℝ} (k : ℕ) (i : Fin ℓ)
    (hC : Optimization.IsDetContractiveCompressor (C k i) (α i)) (hα : α i ≤ 1) (hζ : 0 < ζ i) :
    let x := (layerEF21DetIter gradF C γ x0 uHat0).1
    let uHat := (layerEF21DetIter gradF C γ x0 uHat0).2
    layerGradError gradF (x (k + 1)) (uHat (k + 1)) i ≤
      (1 - thetaCoeff (α i) (ζ i)) * layerGradError gradF (x k) (uHat k) i +
        betaCoeff (α i) (ζ i) * ‖gradF (x (k + 1)) i - gradF (x k) i‖ ^ 2 := by
  dsimp only
  let x := (layerEF21DetIter gradF C γ x0 uHat0).1
  let uHat := (layerEF21DetIter gradF C γ x0 uHat0).2
  exact hC.three_point_bound hα hζ (uHat k i) (gradF (x k) i) (gradF (x (k + 1)) i)

end TechnicalLemmas

private lemma weighted_three_point_sum_le {ℓ : ℕ} [NeZero ℓ]
    {L_global : ℝ} {α ζ δ : Fin ℓ → ℝ}
    (hα : ∀ i, α i ≤ 1) (hζ : ∀ i, 0 < ζ i) (hδ : ∀ i, 0 < δ i)
    {E_next E_curr D_grad R_step : Fin ℓ → ℝ}
    (hE_curr_nn : ∀ i, 0 ≤ E_curr i) (hD_nn : ∀ i, 0 ≤ D_grad i)
    (hstep : ∀ i,
      E_next i ≤ (1 - thetaCoeff (α i) (ζ i)) * E_curr i + betaCoeff (α i) (ζ i) * D_grad i)
    (hlip : ∑ i : Fin ℓ, D_grad i ≤ L_global ^ 2 * ∑ i : Fin ℓ, R_step i) :
    ∑ i : Fin ℓ, δ i * E_next i ≤
      (1 - minThetaCoeff α ζ) * (∑ i : Fin ℓ, δ i * E_curr i) +
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))) *
          L_global ^ 2 * (∑ i : Fin ℓ, R_step i) := by
  let θ : ℝ := minThetaCoeff α ζ
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))
  have hsum1 :
      ∑ i : Fin ℓ, δ i * ((1 - thetaCoeff (α i) (ζ i)) * E_curr i) ≤
        (1 - θ) * ∑ i : Fin ℓ, δ i * E_curr i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hθi : 1 - thetaCoeff (α i) (ζ i) ≤ 1 - θ := sub_le_sub_left (minThetaCoeff_le α ζ i) 1
    have hterm_nn : 0 ≤ δ i * E_curr i := mul_nonneg (hδ i).le (hE_curr_nn i)
    calc
      δ i * ((1 - thetaCoeff (α i) (ζ i)) * E_curr i)
        = (1 - thetaCoeff (α i) (ζ i)) * (δ i * E_curr i) := by ring
      _ ≤ (1 - θ) * (δ i * E_curr i) := mul_le_mul_of_nonneg_right hθi hterm_nn
  have hsum2 :
      ∑ i : Fin ℓ, δ i * (betaCoeff (α i) (ζ i) * D_grad i) ≤
        B_max * ∑ i : Fin ℓ, D_grad i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hBi : δ i * betaCoeff (α i) (ζ i) ≤ B_max :=
      Finset.le_sup' (fun j ↦ δ j * betaCoeff (α j) (ζ j)) (Finset.mem_univ i)
    calc
      δ i * (betaCoeff (α i) (ζ i) * D_grad i)
        = (δ i * betaCoeff (α i) (ζ i)) * D_grad i := by ring
      _ ≤ B_max * D_grad i := mul_le_mul_of_nonneg_right hBi (hD_nn i)
  have hB_nn : 0 ≤ B_max := by
    let i₀ : Fin ℓ := ⟨0, NeZero.pos ℓ⟩
    exact (mul_nonneg (hδ i₀).le (betaCoeff_nonneg (hα i₀) (hζ i₀))).trans
      (Finset.le_sup' (fun j ↦ δ j * betaCoeff (α j) (ζ j)) (Finset.mem_univ i₀))
  calc
    ∑ i : Fin ℓ, δ i * E_next i
      ≤ ∑ i : Fin ℓ, δ i *
          ((1 - thetaCoeff (α i) (ζ i)) * E_curr i + betaCoeff (α i) (ζ i) * D_grad i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hstep i) (hδ i).le
    _ = (∑ i : Fin ℓ, δ i * ((1 - thetaCoeff (α i) (ζ i)) * E_curr i)) +
        (∑ i : Fin ℓ, δ i * (betaCoeff (α i) (ζ i) * D_grad i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (1 - θ) * (∑ i : Fin ℓ, δ i * E_curr i) + B_max * (L_global ^ 2 * ∑ i : Fin ℓ, R_step i) :=
        add_le_add hsum1 (hsum2.trans (mul_le_mul_of_nonneg_left hlip hB_nn))
    _ = (1 - θ) * (∑ i : Fin ℓ, δ i * E_curr i) + B_max * L_global ^ 2 * ∑ i : Fin ℓ, R_step i := by
        ring

/-! ### Step-size condition and main nonconvex convergence theorems -/

section MainConvergence

variable {ℓ : ℕ} {H : Fin ℓ → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Quadratic step-size admissibility condition for the layer-wise EF21 convergence theorem:
$\gamma^2 \frac{w_i (\max_j w_j / \delta_j)(\max_j \delta_j \beta_j) L^2}{\theta} +
\gamma L_i w_i \le 1$ for every layer $i$. -/
def SatisfiesMainStepsize [NeZero ℓ] (L_layer : Fin ℓ → ℝ) (L_global : ℝ)
    (α ζ w δ : Fin ℓ → ℝ) (γ : ℝ) : Prop :=
  ∀ i : Fin ℓ,
    γ ^ 2 * ((w i * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))) *
      L_global ^ 2) / minThetaCoeff α ζ) + γ * (L_layer i * w i) ≤ 1

/-- Definitional unfolding of `SatisfiesMainStepsize`. -/
theorem satisfiesMainStepsize_def [NeZero ℓ] (L_layer : Fin ℓ → ℝ) (L_global : ℝ)
    (α ζ w δ : Fin ℓ → ℝ) (γ : ℝ) :
    SatisfiesMainStepsize L_layer L_global α ζ w δ γ =
      (∀ i : Fin ℓ,
        γ ^ 2 * ((w i * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
          (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))) *
          L_global ^ 2) / minThetaCoeff α ζ) + γ * (L_layer i * w i) ≤ 1) :=
  rfl

/-- Characterization of `SatisfiesMainStepsize`. -/
@[simp, grind =]
theorem satisfiesMainStepsize_iff [NeZero ℓ] {L_layer : Fin ℓ → ℝ} {L_global : ℝ}
    {α ζ w δ : Fin ℓ → ℝ} {γ : ℝ} :
    SatisfiesMainStepsize L_layer L_global α ζ w δ γ ↔
      ∀ i : Fin ℓ,
        γ ^ 2 * ((w i * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
          (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))) *
          L_global ^ 2) / minThetaCoeff α ζ) + γ * (L_layer i * w i) ≤ 1 :=
  Iff.rfl

/-- Existence of a strictly positive step size $\gamma > 0$ satisfying `SatisfiesMainStepsize`
under standard positivity and contraction parameter assumptions. -/
theorem exists_mainStepsize [NeZero ℓ] {L_layer : Fin ℓ → ℝ} {L_global : ℝ}
    {α ζ w δ : Fin ℓ → ℝ}
    (hL_global : 0 < L_global) (hL_layer : ∀ i : Fin ℓ, 0 < L_layer i)
    (hw : ∀ i : Fin ℓ, 0 < w i) (hδ : ∀ i : Fin ℓ, 0 < δ i)
    (hα : ∀ i : Fin ℓ, α i ≤ 1) (hζ : ∀ i : Fin ℓ, 0 < ζ i)
    (hθ_lt : ∀ i : Fin ℓ, (1 - α i) * (1 + ζ i) < 1) :
    ∃ γ : ℝ, 0 < γ ∧ SatisfiesMainStepsize L_layer L_global α ζ w δ γ := by
  let i₀ : Fin ℓ := ⟨0, NeZero.pos ℓ⟩
  have hθ_pos : 0 < minThetaCoeff α ζ := minThetaCoeff_pos hθ_lt
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))
  have hW_pos : 0 < W_max :=
    (div_pos (hw i₀) (hδ i₀)).trans_le (Finset.le_sup' (fun j ↦ w j / δ j) (Finset.mem_univ i₀))
  have hB_nn : 0 ≤ B_max :=
    (mul_nonneg (hδ i₀).le (betaCoeff_nonneg (hα i₀) (hζ i₀))).trans
      (Finset.le_sup' (fun j ↦ δ j * betaCoeff (α j) (ζ j)) (Finset.mem_univ i₀))
  let A : Fin ℓ → ℝ := fun i ↦ (w i * W_max * B_max * L_global ^ 2) / minThetaCoeff α ζ
  let B : Fin ℓ → ℝ := fun i ↦ L_layer i * w i
  let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty A
  let B_max_lin : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  have hAi_nn : ∀ i : Fin ℓ, 0 ≤ A i := fun i ↦
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hw i).le hW_pos.le) hB_nn) (pow_pos hL_global 2).le)
      hθ_pos.le
  have hA_max_nn : 0 ≤ A_max :=
    (hAi_nn i₀).trans (Finset.le_sup' A (Finset.mem_univ i₀))
  have hB_max_pos : 0 < B_max_lin :=
    (mul_pos (hL_layer i₀) (hw i₀)).trans_le (Finset.le_sup' B (Finset.mem_univ i₀))
  have hAB_pos : 0 < 2 * (A_max + B_max_lin) := by linarith
  let γ : ℝ := min 1 (2 * (A_max + B_max_lin))⁻¹
  refine ⟨γ, lt_min zero_lt_one (inv_pos.mpr hAB_pos), fun i ↦ ?_⟩
  have hγ_nn : 0 ≤ γ := le_min zero_le_one (inv_nonneg.mpr hAB_pos.le)
  have hγ_le_one : γ ≤ 1 := min_le_left _ _
  have hγ_le_inv : γ ≤ (2 * (A_max + B_max_lin))⁻¹ := min_le_right _ _
  have hγ_sq : γ ^ 2 ≤ γ := by nlinarith
  have hAi_le : A i ≤ A_max := Finset.le_sup' A (Finset.mem_univ i)
  have hBi_le : B i ≤ B_max_lin := Finset.le_sup' B (Finset.mem_univ i)
  have hprod : γ * (A_max + B_max_lin) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hγ_le_inv (by linarith : 0 ≤ A_max + B_max_lin)
    have hcancel : (2 * (A_max + B_max_lin))⁻¹ * (A_max + B_max_lin) = 1 / 2 := by
      have hne : A_max + B_max_lin ≠ 0 := by linarith
      field_simp [hne]
    linarith
  calc
    γ ^ 2 * A i + γ * B i ≤ γ * A_max + γ * B_max_lin := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hAi_le (sq_nonneg γ)).trans
          (mul_le_mul_of_nonneg_right hγ_sq hA_max_nn))
        (mul_le_mul_of_nonneg_left hBi_le hγ_nn)
    _ = γ * (A_max + B_max_lin) := by ring
    _ ≤ 1 := hprod

private lemma lyapunov_telescoping_bound [NeZero ℓ]
    {L_layer : Fin ℓ → ℝ} {L_global : ℝ} {α ζ w δ : Fin ℓ → ℝ} {γ : ℝ}
    (hθ_pos : 0 < minThetaCoeff α ζ) (hw : ∀ i : Fin ℓ, 0 < w i) (hδ : ∀ i : Fin ℓ, 0 < δ i)
    (hγ_pos : 0 < γ) (hγ : SatisfiesMainStepsize L_layer L_global α ζ w δ γ)
    {Δ G S : ℕ → ℝ} {R : ℕ → Fin ℓ → ℝ}
    (hΔ_nn : ∀ k, 0 ≤ Δ k) (hG_nn : ∀ k, 0 ≤ G k) (hR_nn : ∀ k i, 0 ≤ R k i)
    (hG_rec : ∀ k,
      G (k + 1) ≤ (1 - minThetaCoeff α ζ) * G k +
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))) *
          L_global ^ 2 * (∑ i : Fin ℓ, R k i))
    (hΔ_rec : ∀ k,
      Δ (k + 1) ≤ Δ k - (γ / 2) * S k -
        ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
        (γ / 2) * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) * G k)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S k ≤
      (2 * Δ 0) / (γ * (K : ℝ)) +
        ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) * G 0) /
          (minThetaCoeff α ζ * (K : ℝ)) := by
  let θ : ℝ := minThetaCoeff α ζ
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))
  let i₀ : Fin ℓ := ⟨0, NeZero.pos ℓ⟩
  have hW_pos : 0 < W_max :=
    (div_pos (hw i₀) (hδ i₀)).trans_le (Finset.le_sup' (fun j ↦ w j / δ j) (Finset.mem_univ i₀))
  let c : ℝ := γ * W_max / (2 * θ)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hγ_pos.le hW_pos.le) (by linarith)
  let Φ : ℕ → ℝ := fun k ↦ Δ k + c * G k
  have hstep : ∀ k : ℕ, (γ / 2) * S k ≤ Φ k - Φ (k + 1) := by
    intro k
    have h1 := hΔ_rec k
    have h2 := mul_le_mul_of_nonneg_left (hG_rec k) hc_nn
    have hG_coeff : (γ / 2) * W_max * G k + c * ((1 - θ) * G k) = c * G k := by
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      dsimp only [c]
      field_simp [hθ_ne]
      ring
    have hR_sum :
        ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i -
          c * (B_max * L_global ^ 2 * ∑ i : Fin ℓ, R k i) =
          ∑ i : Fin ℓ,
            (1 / (2 * (γ * w i)) - L_layer i / 2 - c * (B_max * L_global ^ 2)) * R k i := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hR_nonneg :
        0 ≤ ∑ i : Fin ℓ,
          (1 / (2 * (γ * w i)) - L_layer i / 2 - c * (B_max * L_global ^ 2)) * R k i := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hR_nn k i)
      have hpos : 0 < 2 * (γ * w i) := mul_pos two_pos (mul_pos hγ_pos (hw i))
      have hγ_ne : γ ≠ 0 := hγ_pos.ne'
      have hw_ne : w i ≠ 0 := (hw i).ne'
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      have hid :
          1 / (2 * (γ * w i)) - L_layer i / 2 - c * (B_max * L_global ^ 2) =
            (1 - (γ ^ 2 * ((w i * W_max * B_max * L_global ^ 2) / θ) +
              γ * (L_layer i * w i))) / (2 * (γ * w i)) := by
        dsimp only [c]
        field_simp [hγ_ne, hw_ne, hθ_ne]
        ring
      rw [hid]
      exact div_nonneg (sub_nonneg.mpr (hγ i)) hpos.le
    dsimp only [Φ]
    linarith [h1, h2, hG_coeff, hR_sum, hR_nonneg]
  have hsum_le : (γ / 2) * ∑ k ∈ Finset.range K, S k ≤ Φ 0 - Φ K := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range K, (γ / 2) * S k
        ≤ ∑ k ∈ Finset.range K, (Φ k - Φ (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = Φ 0 - Φ K := Finset.sum_range_sub' Φ K
  have hΦK_nn : 0 ≤ Φ K := add_nonneg (hΔ_nn K) (mul_nonneg hc_nn (hG_nn K))
  have hsum_Φ0 : (γ / 2) * ∑ k ∈ Finset.range K, S k ≤ Φ 0 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hscale_pos : 0 < 2 / (γ * (K : ℝ)) := div_pos two_pos (mul_pos hγ_pos hK_pos)
  have hmul := mul_le_mul_of_nonneg_left hsum_Φ0 hscale_pos.le
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hlhs :
      (2 / (γ * (K : ℝ))) * ((γ / 2) * ∑ k ∈ Finset.range K, S k) =
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S k := by
    field_simp [hγ_ne, hK_ne]
  have hrhs :
      (2 / (γ * (K : ℝ))) * Φ 0 =
        (2 * Δ 0) / (γ * (K : ℝ)) + (W_max * G 0) / (θ * (K : ℝ)) := by
    dsimp only [Φ, c]
    field_simp [hγ_ne, hK_ne, hθ_ne]
  linarith

private lemma stronglyMeasurable_and_memLp_grad {Ω : Type*} {𝒢₀ mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] (h𝒢₀ : 𝒢₀ ≤ mΩ)
    {L_global : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_global : HasGlobalSmoothness L_global f gradF)
    {v : Ω → PiLp 2 H} (hv_sm : StronglyMeasurable[𝒢₀] v) (hv_mem : MemLp v 2 ℙ) :
    StronglyMeasurable[𝒢₀] (fun ω ↦ gradF (v ω)) ∧ MemLp (fun ω ↦ gradF (v ω)) 2 ℙ := by
  have hg_sm : StronglyMeasurable[𝒢₀] (fun ω ↦ gradF (v ω)) :=
    hL_global.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable hv_sm
  refine ⟨hg_sm, ?_⟩
  have hg_sm_amb : StronglyMeasurable (fun ω ↦ gradF (v ω)) := hg_sm.mono h𝒢₀
  refine (memLp_two_iff_integrable_sq_norm hg_sm_amb.aestronglyMeasurable).mpr ?_
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hdom : Integrable (fun ω ↦ 2 * L_global ^ 2 * ‖v ω‖ ^ 2 + 2 * ‖gradF 0‖ ^ 2) ℙ :=
    (hv_sq.const_mul (2 * L_global ^ 2)).add (integrable_const _)
  refine hdom.mono' (hg_sm_amb.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hlip : ‖gradF (v ω) - gradF 0‖ ≤ L_global * ‖v ω‖ := by
    simpa only [sub_zero] using hL_global.hasLipschitzGrad.lipschitz (v ω) 0
  have htri : ‖gradF (v ω)‖ ≤ L_global * ‖v ω‖ + ‖gradF 0‖ := by
    have h1 : ‖gradF (v ω)‖ ≤ ‖gradF (v ω) - gradF 0‖ + ‖gradF 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (gradF (v ω) - gradF 0) (gradF 0)
    linarith
  have hsq : ‖gradF (v ω)‖ ^ 2 ≤ (L_global * ‖v ω‖ + ‖gradF 0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (L_global * ‖v ω‖ - ‖gradF 0‖)]

private lemma integrable_obj_of_memLp {Ω : Type*} {𝒢₀ mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] (h𝒢₀ : 𝒢₀ ≤ mΩ)
    {L_global f_inf : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_global : HasGlobalSmoothness L_global f gradF)
    (hf_inf : ∀ y : PiLp 2 H, f_inf ≤ f y)
    {v : Ω → PiLp 2 H} (hv_sm : StronglyMeasurable[𝒢₀] v) (hv_mem : MemLp v 2 ℙ) :
    Integrable (fun ω ↦ f (v ω)) ℙ := by
  have hf_sm : StronglyMeasurable (fun ω ↦ f (v ω)) :=
    (hL_global.hasLipschitzGrad.continuous.comp_stronglyMeasurable hv_sm).mono h𝒢₀
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  let C₀ : ℝ := |f_inf| + |f 0| + (1 / 2 : ℝ) * ‖gradF 0‖ ^ 2
  have hdom : Integrable (fun ω ↦ C₀ + ((1 + L_global) / 2) * ‖v ω‖ ^ 2) ℙ :=
    (integrable_const C₀).add (hv_sq.const_mul ((1 + L_global) / 2))
  refine hdom.mono' hf_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have hlow : f_inf ≤ f (v ω) := hf_inf (v ω)
    have habs : -|f_inf| ≤ f_inf := neg_abs_le f_inf
    have h1 : 0 ≤ |f 0| + (1 / 2 : ℝ) * ‖gradF 0‖ ^ 2 := by positivity
    have h2 : 0 ≤ ((1 + L_global) / 2) * ‖v ω‖ ^ 2 :=
      mul_nonneg (by linarith [hL_global.pos]) (sq_nonneg _)
    dsimp only [C₀]
    linarith
  · have hupp := hL_global.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq 0 (v ω)
    rw [sub_zero] at hupp
    have hcs : ⟪gradF 0, v ω⟫_ℝ ≤ ‖gradF 0‖ * ‖v ω‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm (gradF 0) (v ω))
    have hamgm : ‖gradF 0‖ * ‖v ω‖ ≤ (1 / 2 : ℝ) * ‖gradF 0‖ ^ 2 + (1 / 2 : ℝ) * ‖v ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradF 0‖ - ‖v ω‖)]
    have hf0 : f 0 ≤ |f 0| := le_abs_self (f 0)
    have hfinf_nn : 0 ≤ |f_inf| := abs_nonneg f_inf
    dsimp only [C₀]
    linarith

private lemma layerEF21Iter_memLp_and_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] {𝒢 : ℕ → MeasurableSpace Ω}
    (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {L_global : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_global : HasGlobalSmoothness L_global f gradF)
    {C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i} {α : Fin ℓ → ℝ}
    (hC : ∀ k i, Optimization.IsCondContractiveCompressor (𝒢 k) ℙ (C k i) (α i))
    (γ_step : ℕ → Fin ℓ → ℝ) (x0 uHat0 : Ω → PiLp 2 H)
    (hx_sm : ∀ k, StronglyMeasurable[𝒢 k] ((layerEF21Iter gradF C γ_step x0 uHat0).1 k))
    (hu_sm : ∀ k, StronglyMeasurable[𝒢 k] ((layerEF21Iter gradF C γ_step x0 uHat0).2 k))
    (hx0_mem : MemLp ((layerEF21Iter gradF C γ_step x0 uHat0).1 0) 2 ℙ)
    (hu0_mem : MemLp ((layerEF21Iter gradF C γ_step x0 uHat0).2 0) 2 ℙ) :
    let x := (layerEF21Iter gradF C γ_step x0 uHat0).1
    let uHat := (layerEF21Iter gradF C γ_step x0 uHat0).2
    (∀ k, MemLp (x k) 2 ℙ) ∧ (∀ k, MemLp (uHat k) 2 ℙ) ∧
      (∀ k, StronglyMeasurable[𝒢 k] (x (k + 1))) := by
  let x := (layerEF21Iter gradF C γ_step x0 uHat0).1
  let uHat := (layerEF21Iter gradF C γ_step x0 uHat0).2
  have hx_succ_sm : ∀ k, StronglyMeasurable[𝒢 k] (x (k + 1)) := by
    intro k
    refine stronglyMeasurable_piLp_of_coord fun i ↦ ?_
    exact (stronglyMeasurable_piLp_apply (hx_sm k) i).sub
      ((stronglyMeasurable_piLp_apply (hu_sm k) i).const_smul (γ_step k i))
  have hmem : ∀ k, MemLp (x k) 2 ℙ ∧ MemLp (uHat k) 2 ℙ := by
    intro k
    induction k with
    | zero => exact ⟨hx0_mem, hu0_mem⟩
    | succ k ih =>
        rcases ih with ⟨ihx, ihu⟩
        have hx_next : MemLp (x (k + 1)) 2 ℙ := by
          refine memLp_piLp_of_coord ((hx_sm (k + 1)).mono (h𝒢 (k + 1))) fun i ↦ ?_
          have hcoord : MemLp (fun ω ↦ x k ω i - γ_step k i • uHat k ω i) 2 ℙ :=
            (memLp_piLp_apply ihx i).sub ((memLp_piLp_apply ihu i).const_smul (γ_step k i))
          exact hcoord
        have hg_next :=
          stronglyMeasurable_and_memLp_grad (h𝒢 k) hL_global (hx_succ_sm k) hx_next
        have hu_next : MemLp (uHat (k + 1)) 2 ℙ := by
          refine memLp_piLp_of_coord ((hu_sm (k + 1)).mono (h𝒢 (k + 1))) fun i ↦ ?_
          have hd_sm : StronglyMeasurable[𝒢 k] (fun ω ↦ gradF (x (k + 1) ω) i - uHat k ω i) :=
            (stronglyMeasurable_piLp_apply hg_next.1 i).sub
              (stronglyMeasurable_piLp_apply (hu_sm k) i)
          have hd_mem : MemLp (fun ω ↦ gradF (x (k + 1) ω) i - uHat k ω i) 2 ℙ :=
            (memLp_piLp_apply hg_next.2 i).sub (memLp_piLp_apply ihu i)
          exact (memLp_piLp_apply ihu i).add ((hC k i).memLp_comp hd_sm hd_mem)
        exact ⟨hx_next, hu_next⟩
  exact ⟨fun k ↦ (hmem k).1, fun k ↦ (hmem k).2, hx_succ_sm⟩

/-- **Main convergence theorem for layer-wise EF21 on a general filtered probability space**:
under layer smoothness (`HasLayerSmoothness`), global smoothness (`HasGlobalSmoothness`), lower
boundedness $f(y) \ge f^{\inf}$, conditional $\alpha_i$-contractive compressors $\mathcal{C}_i^k$
adapted to a filtration $\mathcal{G}_k \le m_\Omega$, and step sizes $\gamma_i^k = \gamma w_i$
satisfying `SatisfiesMainStepsize`, the ergodic average of weighted squared gradient norms decays
at rate $\mathcal{O}(1/K)$. -/
theorem thm_main {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] [NeZero ℓ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {L_layer : Fin ℓ → ℝ} {L_global f_inf : ℝ}
    {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_layer : HasLayerSmoothness L_layer f gradF)
    (hL_global : HasGlobalSmoothness L_global f gradF)
    (hf_inf : ∀ y : PiLp 2 H, f_inf ≤ f y)
    {C : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i}
    {α ζ w δ : Fin ℓ → ℝ} {γ : ℝ}
    (hC : ∀ k i, Optimization.IsCondContractiveCompressor (𝒢 k) ℙ (C k i) (α i))
    (hα : ∀ i, α i ≤ 1) (hζ : ∀ i, 0 < ζ i)
    (hθ_lt : ∀ i, (1 - α i) * (1 + ζ i) < 1)
    (hw : ∀ i, 0 < w i) (hδ : ∀ i, 0 < δ i)
    (hγ_pos : 0 < γ) (hγ : SatisfiesMainStepsize L_layer L_global α ζ w δ γ)
    (x0 uHat0 : Ω → PiLp 2 H) :
    let x := (layerEF21Iter gradF C (fun _ i ↦ γ * w i) x0 uHat0).1
    let uHat := (layerEF21Iter gradF C (fun _ i ↦ γ * w i) x0 uHat0).2
    (∀ k, StronglyMeasurable[𝒢 k] (x k)) →
    (∀ k, StronglyMeasurable[𝒢 k] (uHat k)) →
    MemLp (x 0) 2 ℙ →
    MemLp (uHat 0) 2 ℙ →
    ∀ {K : ℕ}, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ i : Fin ℓ,
        w i * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂ℙ ≤
        (2 * ((∫ ω, f (x 0 ω) ∂ℙ) - f_inf)) / (γ * (K : ℝ)) +
          ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
            ∫ ω, weightedGradError δ gradF (x 0 ω) (uHat 0 ω) ∂ℙ) /
            (minThetaCoeff α ζ * (K : ℝ)) := by
  dsimp only
  intro hx_sm hu_sm hx0_mem hu0_mem K hK
  let γ_step : ℕ → Fin ℓ → ℝ := fun _ i ↦ γ * w i
  let x := (layerEF21Iter gradF C γ_step x0 uHat0).1
  let uHat := (layerEF21Iter gradF C γ_step x0 uHat0).2
  obtain ⟨hx_mem, hu_mem, hx_succ_sm⟩ :=
    layerEF21Iter_memLp_and_adapted h𝒢 hL_global hC γ_step x0 uHat0 hx_sm hu_sm hx0_mem hu0_mem
  have hg_prop : ∀ k, StronglyMeasurable[𝒢 k] (fun ω ↦ gradF (x k ω)) ∧
      MemLp (fun ω ↦ gradF (x k ω)) 2 ℙ :=
    fun k ↦ stronglyMeasurable_and_memLp_grad (h𝒢 k) hL_global (hx_sm k) (hx_mem k)
  have hg_succ_prop : ∀ k, StronglyMeasurable[𝒢 k] (fun ω ↦ gradF (x (k + 1) ω)) ∧
      MemLp (fun ω ↦ gradF (x (k + 1) ω)) 2 ℙ :=
    fun k ↦ stronglyMeasurable_and_memLp_grad (h𝒢 k) hL_global (hx_succ_sm k) (hx_mem (k + 1))
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) ℙ :=
    fun k ↦ integrable_obj_of_memLp (h𝒢 k) hL_global hf_inf (hx_sm k) (hx_mem k)
  have herr_i_int : ∀ k i, Integrable (fun ω ↦ layerGradError gradF (x k ω) (uHat k ω) i) ℙ := by
    intro k i
    have hd : MemLp (fun ω ↦ uHat k ω i - gradF (x k ω) i) 2 ℙ :=
      (memLp_piLp_apply (hu_mem k) i).sub (memLp_piLp_apply (hg_prop k).2 i)
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hgrad_i_int : ∀ k i, Integrable (fun ω ↦ ‖gradF (x k ω) i‖ ^ 2) ℙ := by
    intro k i
    have hd := memLp_piLp_apply (hg_prop k).2 i
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hstep_i_int : ∀ k i, Integrable (fun ω ↦ ‖x (k + 1) ω i - x k ω i‖ ^ 2) ℙ := by
    intro k i
    have hd := (memLp_piLp_apply (hx_mem (k + 1)) i).sub (memLp_piLp_apply (hx_mem k) i)
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hstep_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) ℙ := by
    intro k
    have hd := (hx_mem (k + 1)).sub (hx_mem k)
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  let θ : ℝ := minThetaCoeff α ζ
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))
  let Δ : ℕ → ℝ := fun k ↦ (∫ ω, f (x k ω) ∂ℙ) - f_inf
  let G : ℕ → ℝ := fun k ↦ ∫ ω, weightedGradError δ gradF (x k ω) (uHat k ω) ∂ℙ
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin ℓ, w i * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂ℙ
  let R : ℕ → Fin ℓ → ℝ := fun k i ↦ ∫ ω, ‖x (k + 1) ω i - x k ω i‖ ^ 2 ∂ℙ
  have hΔ_nn : ∀ k, 0 ≤ Δ k := by
    intro k
    have hle : ∫ _, f_inf ∂ℙ ≤ ∫ ω, f (x k ω) ∂ℙ :=
      integral_mono (integrable_const f_inf) (hf_int k) fun ω ↦ hf_inf (x k ω)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact sub_nonneg.mpr hle
  have hG_nn : ∀ k, 0 ≤ G k := fun k ↦
    integral_nonneg fun ω ↦ weightedGradError_nonneg (fun i ↦ (hδ i).le) gradF (x k ω) (uHat k ω)
  have hR_nn : ∀ k i, 0 ≤ R k i := fun k i ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hG_eq : ∀ k, G k = ∑ i : Fin ℓ, δ i * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ := by
    intro k
    dsimp only [G]
    simp_rw [weightedGradError_apply]
    rw [integral_finset_sum_aux Finset.univ fun i _ ↦ (herr_i_int k i).const_mul (δ i)]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (δ i) _
  have hG_rec : ∀ k,
      G (k + 1) ≤ (1 - θ) * G k + B_max * L_global ^ 2 * (∑ i : Fin ℓ, R k i) := by
    intro k
    have hi_le : ∀ i : Fin ℓ,
        ∫ ω, layerGradError gradF (x (k + 1) ω) (uHat (k + 1) ω) i ∂ℙ ≤
          (1 - thetaCoeff (α i) (ζ i)) *
            ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ +
          betaCoeff (α i) (ζ i) *
            ∫ ω, ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2 ∂ℙ := by
      intro i
      have h3pc := lem_theta_beta k i (hC k i) (h𝒢 k) (hα i) (hζ i)
        (hu_sm k) (hu_mem k) (hg_prop k).1 (hg_prop k).2 (hg_succ_prop k).1 (hg_succ_prop k).2
      have hdiff_mem : MemLp (fun ω ↦ gradF (x (k + 1) ω) i - gradF (x k ω) i) 2 ℙ :=
        (memLp_piLp_apply (hg_succ_prop k).2 i).sub (memLp_piLp_apply (hg_prop k).2 i)
      have hdiff_int : Integrable (fun ω ↦ ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2) ℙ :=
        (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
      have hrhs_int :
          Integrable (fun ω ↦
            (1 - thetaCoeff (α i) (ζ i)) * layerGradError gradF (x k ω) (uHat k ω) i +
              betaCoeff (α i) (ζ i) * ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2) ℙ :=
        ((herr_i_int k i).const_mul (1 - thetaCoeff (α i) (ζ i))).add
          (hdiff_int.const_mul (betaCoeff (α i) (ζ i)))
      have hint := (integral_condExp (h𝒢 k)).symm.trans_le
        (integral_mono_ae integrable_condExp hrhs_int h3pc)
      have hrhs_eq :
          ∫ ω, ((1 - thetaCoeff (α i) (ζ i)) * layerGradError gradF (x k ω) (uHat k ω) i +
            betaCoeff (α i) (ζ i) * ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2) ∂ℙ =
            (1 - thetaCoeff (α i) (ζ i)) *
              ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ +
            betaCoeff (α i) (ζ i) *
              ∫ ω, ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2 ∂ℙ := by
        rw [integral_add ((herr_i_int k i).const_mul _) (hdiff_int.const_mul _),
          integral_const_mul, integral_const_mul]
      exact hint.trans_eq hrhs_eq
    have hgrad_diff_int : ∀ i : Fin ℓ,
        Integrable (fun ω ↦ ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2) ℙ := by
      intro i
      have hd := (memLp_piLp_apply (hg_succ_prop k).2 i).sub (memLp_piLp_apply (hg_prop k).2 i)
      exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
    have hgrad_norm_int : Integrable (fun ω ↦ ‖gradF (x (k + 1) ω) - gradF (x k ω)‖ ^ 2) ℙ := by
      have hd := (hg_succ_prop k).2.sub (hg_prop k).2
      exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
    have hsum_grad :
        ∑ i : Fin ℓ, ∫ ω, ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2 ∂ℙ ≤
          L_global ^ 2 * ∑ i : Fin ℓ, R k i := by
      rw [← integral_finset_sum_aux Finset.univ fun i _ ↦ hgrad_diff_int i]
      have hnorm_eq :
          (fun ω ↦ ∑ i : Fin ℓ, ‖gradF (x (k + 1) ω) i - gradF (x k ω) i‖ ^ 2) =
            fun ω ↦ ‖gradF (x (k + 1) ω) - gradF (x k ω)‖ ^ 2 := by
        funext ω
        exact (PiLp.norm_sq_eq_of_L2 H (gradF (x (k + 1) ω) - gradF (x k ω))).symm
      rw [hnorm_eq]
      have hlip_int :
          ∫ ω, ‖gradF (x (k + 1) ω) - gradF (x k ω)‖ ^ 2 ∂ℙ ≤
            L_global ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂ℙ := by
        rw [← integral_const_mul]
        refine integral_mono hgrad_norm_int ((hstep_int k).const_mul (L_global ^ 2)) fun ω ↦ ?_
        have hlip := hL_global.hasLipschitzGrad.lipschitz (x (k + 1) ω) (x k ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rwa [mul_pow] at hsq
      have hstep_sum :
          ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂ℙ = ∑ i : Fin ℓ, R k i := by
        dsimp only [R]
        rw [← integral_finset_sum_aux Finset.univ fun i _ ↦ hstep_i_int k i]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact PiLp.norm_sq_eq_of_L2 H (x (k + 1) ω - x k ω)
      rw [hstep_sum] at hlip_int
      exact hlip_int
    rw [hG_eq (k + 1), hG_eq k]
    exact weighted_three_point_sum_le hα hζ hδ
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hi_le hsum_grad
  have hΔ_rec : ∀ k,
      Δ (k + 1) ≤ Δ k - (γ / 2) * S k -
        ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
        (γ / 2) * W_max * G k := by
    intro k
    let term : Fin ℓ → Ω → ℝ := fun i ω ↦
      -((γ * w i) / 2) * ‖gradF (x k ω) i‖ ^ 2 -
        (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) ω i - x k ω i‖ ^ 2 +
        ((γ * w i) / 2) * layerGradError gradF (x k ω) (uHat k ω) i
    have hterm_int : ∀ i : Fin ℓ, Integrable (term i) ℙ := by
      intro i
      exact (((hgrad_i_int k i).const_mul (-((γ * w i) / 2))).sub
        ((hstep_i_int k i).const_mul (1 / (2 * (γ * w i)) - L_layer i / 2))).add
        ((herr_i_int k i).const_mul ((γ * w i) / 2))
    have hpt : ∀ ω : Ω, f (x (k + 1) ω) ≤ f (x k ω) + ∑ i : Fin ℓ, term i ω := by
      intro ω
      have hdesc :
          f (x (k + 1) ω) ≤ f (x k ω) +
            ∑ i : Fin ℓ, (-((γ * w i) / 2) * ‖gradF (x k ω) i‖ ^ 2 -
              (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) ω i - x k ω i‖ ^ 2 +
              ((γ * w i) / 2) * ‖uHat k ω i - gradF (x k ω) i‖ ^ 2) :=
        lem_descent hL_layer (x k ω) (uHat k ω) (fun i ↦ γ * w i)
          (fun i ↦ mul_pos hγ_pos (hw i))
      exact hdesc
    have hint_le :
        ∫ ω, f (x (k + 1) ω) ∂ℙ ≤
          (∫ ω, f (x k ω) ∂ℙ) + ∑ i : Fin ℓ, ∫ ω, term i ω ∂ℙ := by
      have hsum_int := integrable_finset_sum_aux Finset.univ fun i _ ↦ hterm_int i
      have h1 := integral_mono (hf_int (k + 1)) ((hf_int k).add hsum_int) hpt
      have heq :
          ∫ ω, (f (x k ω) + ∑ i : Fin ℓ, term i ω) ∂ℙ =
            (∫ ω, f (x k ω) ∂ℙ) + ∑ i : Fin ℓ, ∫ ω, term i ω ∂ℙ := by
        rw [integral_add (hf_int k) hsum_int,
          integral_finset_sum_aux Finset.univ fun i _ ↦ hterm_int i]
      exact h1.trans_eq heq
    have hterm_eq : ∀ i : Fin ℓ,
        ∫ ω, term i ω ∂ℙ =
          -((γ * w i) / 2) * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂ℙ -
            (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
            ((γ * w i) / 2) * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ := by
      intro i
      dsimp only [term, R]
      have h12_int :
          Integrable (fun ω ↦ -((γ * w i) / 2) * ‖gradF (x k ω) i‖ ^ 2 -
            (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) ω i - x k ω i‖ ^ 2) ℙ :=
        ((hgrad_i_int k i).const_mul _).sub ((hstep_i_int k i).const_mul _)
      have h12 :
          ∫ ω, (-((γ * w i) / 2) * ‖gradF (x k ω) i‖ ^ 2 -
            (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) ω i - x k ω i‖ ^ 2) ∂ℙ =
            -((γ * w i) / 2) * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂ℙ -
              (1 / (2 * (γ * w i)) - L_layer i / 2) * ∫ ω, ‖x (k + 1) ω i - x k ω i‖ ^ 2 ∂ℙ := by
        rw [integral_sub ((hgrad_i_int k i).const_mul _) ((hstep_i_int k i).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [integral_add h12_int ((herr_i_int k i).const_mul _), h12, integral_const_mul]
    have herr_sum_le :
        ∑ i : Fin ℓ, ((γ * w i) / 2) * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ ≤
          (γ / 2) * W_max * G k := by
      rw [hG_eq k, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hWi : w i / δ i ≤ W_max :=
        Finset.le_sup' (fun j ↦ w j / δ j) (Finset.mem_univ i)
      have hδ_ne : δ i ≠ 0 := (hδ i).ne'
      have hterm_nn : 0 ≤ δ i * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ :=
        mul_nonneg (hδ i).le (integral_nonneg fun _ ↦ sq_nonneg _)
      have hcoeff_le : (γ / 2) * (w i / δ i) ≤ (γ / 2) * W_max :=
        mul_le_mul_of_nonneg_left hWi (by positivity)
      calc
        ((γ * w i) / 2) * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ
          = ((γ / 2) * (w i / δ i)) *
              (δ i * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ) := by
            field_simp [hδ_ne]
        _ ≤ ((γ / 2) * W_max) * (δ i * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ) :=
            mul_le_mul_of_nonneg_right hcoeff_le hterm_nn
    have hsum_split :
        ∑ i : Fin ℓ, ∫ ω, term i ω ∂ℙ =
          -(γ / 2) * S k - ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
            ∑ i : Fin ℓ, ((γ * w i) / 2) * ∫ ω, layerGradError gradF (x k ω) (uHat k ω) i ∂ℙ := by
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hS :
          ∑ i : Fin ℓ, -((γ * w i) / 2) * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂ℙ = -(γ / 2) * S k := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hS]
    dsimp only [Δ]
    linarith [hint_le, hsum_split, herr_sum_le]
  exact lyapunov_telescoping_bound (minThetaCoeff_pos hθ_lt) hw hδ hγ_pos hγ
    hΔ_nn hG_nn hR_nn hG_rec hΔ_rec hK

/-- **Main convergence theorem for layer-wise EF21 on canonical infinite-product probability
spaces**: on $\Omega = (\mathbb{N} \times \mathrm{Fin}\,\ell) \to \Xi$ equipped with
`Measure.infinitePi μ` and deterministic initialization $(x^0, \hat{u}^0)$, assuming only
`IsContractiveCompressor (C k i) (μ (k, i)) (α i)` and joint strong measurability
`StronglyMeasurable (Function.uncurry (C k i))` (with no external filtration or integrability
hypotheses on the iterates), the ergodic average of weighted squared gradient norms decays at
rate $\mathcal{O}(1/K)$. -/
theorem thm_main_prod {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ℕ × Fin ℓ → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)]
    [∀ i, CompleteSpace (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)] [NeZero ℓ]
    {L_layer : Fin ℓ → ℝ} {L_global f_inf : ℝ}
    {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_layer : HasLayerSmoothness L_layer f gradF)
    (hL_global : HasGlobalSmoothness L_global f gradF)
    (hf_inf : ∀ y : PiLp 2 H, f_inf ≤ f y)
    {C : ∀ (_k : ℕ) (i : Fin ℓ), Ξ → H i → H i}
    {α ζ w δ : Fin ℓ → ℝ} {γ : ℝ}
    (hC : ∀ k i, Optimization.IsContractiveCompressor (C k i) (μ (k, i)) (α i))
    (hC_meas : ∀ k i, StronglyMeasurable (Function.uncurry (C k i)))
    (hα : ∀ i, α i ≤ 1) (hζ : ∀ i, 0 < ζ i)
    (hθ_lt : ∀ i, (1 - α i) * (1 + ζ i) < 1)
    (hw : ∀ i, 0 < w i) (hδ : ∀ i, 0 < δ i)
    (hγ_pos : 0 < γ) (hγ : SatisfiesMainStepsize L_layer L_global α ζ w δ γ)
    (x0 uHat0 : PiLp 2 H) {K : ℕ} (hK : 1 ≤ K) :
    let C_rand : ∀ (_k : ℕ) (i : Fin ℓ), ((ℕ × Fin ℓ) → Ξ) → H i → H i :=
      fun k i ω u ↦ C k i (ω (k, i)) u
    let x := (layerEF21Iter gradF C_rand (fun _ i ↦ γ * w i) (fun _ ↦ x0) (fun _ ↦ uHat0)).1
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ i : Fin ℓ,
      w i * ∫ ω, ‖gradF (x k ω) i‖ ^ 2 ∂(Measure.infinitePi μ) ≤
      (2 * (f x0 - f_inf)) / (γ * (K : ℝ)) +
        ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
          weightedGradError δ gradF x0 uHat0) /
          (minThetaCoeff α ζ * (K : ℝ)) := by
  dsimp only
  let Ω := (ℕ × Fin ℓ) → Ξ
  let C_rand : ∀ (_k : ℕ) (i : Fin ℓ), Ω → H i → H i := fun k i ω u ↦ C k i (ω (k, i)) u
  let γ_step : ℕ → Fin ℓ → ℝ := fun _ i ↦ γ * w i
  let x := (layerEF21Iter gradF C_rand γ_step (fun _ ↦ x0) (fun _ ↦ uHat0)).1
  let uHat := (layerEF21Iter gradF C_rand γ_step (fun _ ↦ x0) (fun _ ↦ uHat0)).2
  let s : ℕ → Finset (ℕ × Fin ℓ) := fun k ↦ Finset.range k ×ˢ Finset.univ
  let 𝒢 : ℕ → MeasurableSpace Ω := fun k ↦ MeasureTheory.Filtration.piFinset (s k)
  have h𝒢 : ∀ k, 𝒢 k ≤ MeasurableSpace.pi :=
    fun k ↦ MeasureTheory.Filtration.le (MeasureTheory.Filtration.piFinset (X := fun _ ↦ Ξ)) (s k)
  have hC_cond : ∀ k i,
      Optimization.IsCondContractiveCompressor (𝒢 k) (Measure.infinitePi μ) (C_rand k i) (α i) := by
    intro k i
    have hnotmem : (k, i) ∉ s k := by
      simp [s]
    exact (hC k i).isCondContractiveCompressor_infinitePi (hC_meas k i) (s k) hnotmem
  have hadapted : ∀ k, StronglyMeasurable[𝒢 k] (x k) ∧ StronglyMeasurable[𝒢 k] (uHat k) := by
    intro k
    induction k with
    | zero =>
        exact ⟨@stronglyMeasurable_const Ω (PiLp 2 H) (𝒢 0) _ x0,
          @stronglyMeasurable_const Ω (PiLp 2 H) (𝒢 0) _ uHat0⟩
    | succ k ih =>
        rcases ih with ⟨ihx, ihu⟩
        have hsub : s k ⊆ s (k + 1) := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          exact Finset.mem_product.mpr ⟨Finset.range_mono (Nat.le_succ k) hp1, hp2⟩
        have h𝒢_le : 𝒢 k ≤ 𝒢 (k + 1) :=
          (MeasureTheory.Filtration.piFinset (X := fun _ : ℕ × Fin ℓ ↦ Ξ)).mono hsub
        have hx_next_k : StronglyMeasurable[𝒢 k] (x (k + 1)) := by
          refine stronglyMeasurable_piLp_of_coord fun i ↦ ?_
          exact (stronglyMeasurable_piLp_apply ihx i).sub
            ((stronglyMeasurable_piLp_apply ihu i).const_smul (γ_step k i))
        have hx_next : StronglyMeasurable[𝒢 (k + 1)] (x (k + 1)) := hx_next_k.mono h𝒢_le
        have hu_k_next : StronglyMeasurable[𝒢 (k + 1)] (uHat k) := ihu.mono h𝒢_le
        have hg_next : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ gradF (x (k + 1) ω)) :=
          hL_global.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable hx_next
        have hu_next : StronglyMeasurable[𝒢 (k + 1)] (uHat (k + 1)) := by
          refine stronglyMeasurable_piLp_of_coord fun i ↦ ?_
          have hmem_ki : (k, i) ∈ s (k + 1) :=
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), Finset.mem_univ i⟩
          have hcoord : Measurable[𝒢 (k + 1)] (fun ω : Ω ↦ ω (k, i)) :=
            (measurable_pi_apply (⟨(k, i), hmem_ki⟩ : s (k + 1))).comp
              (comap_measurable ((s (k + 1)).restrict (π := fun _ : ℕ × Fin ℓ ↦ Ξ)))
          have hv_sm :
              StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ gradF (x (k + 1) ω) i - uHat k ω i) :=
            (stronglyMeasurable_piLp_apply hg_next i).sub
              (stronglyMeasurable_piLp_apply hu_k_next i)
          have hcomp :
              StronglyMeasurable[𝒢 (k + 1)]
                (fun ω ↦ C k i (ω (k, i)) (gradF (x (k + 1) ω) i - uHat k ω i)) :=
            (hC_meas k i).comp_measurable (hcoord.prodMk hv_sm.measurable)
          exact (stronglyMeasurable_piLp_apply hu_k_next i).add hcomp
        exact ⟨hx_next, hu_next⟩
  have hmain := thm_main h𝒢 hL_layer hL_global hf_inf hC_cond hα hζ hθ_lt hw hδ hγ_pos hγ
    (fun _ ↦ x0) (fun _ ↦ uHat0) (fun k ↦ (hadapted k).1) (fun k ↦ (hadapted k).2)
    (memLp_const x0) (memLp_const uHat0) hK
  simp only [layerEF21Iter_fst_zero, layerEF21Iter_snd_zero] at hmain
  have hf0 : ∫ _ : Ω, f x0 ∂(Measure.infinitePi μ) = f x0 := by
    rw [integral_const, probReal_univ, one_smul]
  have herr0 :
      ∫ _ : Ω, weightedGradError δ gradF x0 uHat0 ∂(Measure.infinitePi μ) =
        weightedGradError δ gradF x0 uHat0 := by
    rw [integral_const, probReal_univ, one_smul]
  rwa [hf0, herr0] at hmain

/-- **Main convergence theorem for deterministic layer-wise EF21**: for deterministic
$\alpha_i$-contractive compressors `IsDetContractiveCompressor (C k i) (α i)` on
`layerEF21DetIter`, the ergodic average of weighted squared gradient norms decays at rate
$\mathcal{O}(1/K)$. -/
theorem thm_main_det [NeZero ℓ]
    {L_layer : Fin ℓ → ℝ} {L_global f_inf : ℝ}
    {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hL_layer : HasLayerSmoothness L_layer f gradF)
    (hL_global : HasGlobalSmoothness L_global f gradF)
    (hf_inf : ∀ y : PiLp 2 H, f_inf ≤ f y)
    {C : ∀ (_k : ℕ) (i : Fin ℓ), H i → H i}
    {α ζ w δ : Fin ℓ → ℝ} {γ : ℝ}
    (hC : ∀ k i, Optimization.IsDetContractiveCompressor (C k i) (α i))
    (hα : ∀ i, α i ≤ 1) (hζ : ∀ i, 0 < ζ i)
    (hθ_lt : ∀ i, (1 - α i) * (1 + ζ i) < 1)
    (hw : ∀ i, 0 < w i) (hδ : ∀ i, 0 < δ i)
    (hγ_pos : 0 < γ) (hγ : SatisfiesMainStepsize L_layer L_global α ζ w δ γ)
    (x0 uHat0 : PiLp 2 H) {K : ℕ} (hK : 1 ≤ K) :
    let x := (layerEF21DetIter gradF C (fun _ i ↦ γ * w i) x0 uHat0).1
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ i : Fin ℓ,
      w i * ‖gradF (x k) i‖ ^ 2 ≤
      (2 * (f x0 - f_inf)) / (γ * (K : ℝ)) +
        ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
          weightedGradError δ gradF x0 uHat0) /
          (minThetaCoeff α ζ * (K : ℝ)) := by
  dsimp only
  let x := (layerEF21DetIter gradF C (fun _ i ↦ γ * w i) x0 uHat0).1
  let uHat := (layerEF21DetIter gradF C (fun _ i ↦ γ * w i) x0 uHat0).2
  let θ : ℝ := minThetaCoeff α ζ
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ j * betaCoeff (α j) (ζ j))
  let Δ : ℕ → ℝ := fun k ↦ f (x k) - f_inf
  let G : ℕ → ℝ := fun k ↦ weightedGradError δ gradF (x k) (uHat k)
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin ℓ, w i * ‖gradF (x k) i‖ ^ 2
  let R : ℕ → Fin ℓ → ℝ := fun k i ↦ ‖x (k + 1) i - x k i‖ ^ 2
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ sub_nonneg.mpr (hf_inf (x k))
  have hG_nn : ∀ k, 0 ≤ G k := fun k ↦ weightedGradError_nonneg (fun i ↦ (hδ i).le) gradF _ _
  have hR_nn : ∀ k i, 0 ≤ R k i := fun _ _ ↦ sq_nonneg _
  have hG_rec : ∀ k,
      G (k + 1) ≤ (1 - θ) * G k + B_max * L_global ^ 2 * (∑ i : Fin ℓ, R k i) := by
    intro k
    have hlip_sum :
        ∑ i : Fin ℓ, ‖gradF (x (k + 1)) i - gradF (x k) i‖ ^ 2 ≤
          L_global ^ 2 * ∑ i : Fin ℓ, R k i := by
      have h1 :
          ∑ i : Fin ℓ, ‖gradF (x (k + 1)) i - gradF (x k) i‖ ^ 2 =
            ‖gradF (x (k + 1)) - gradF (x k)‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 H (gradF (x (k + 1)) - gradF (x k))).symm
      have h2 : ∑ i : Fin ℓ, R k i = ‖x (k + 1) - x k‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 H (x (k + 1) - x k)).symm
      rw [h1, h2]
      have hlip := hL_global.hasLipschitzGrad.lipschitz (x (k + 1)) (x k)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow] at hsq
    dsimp only [G]
    rw [weightedGradError_apply, weightedGradError_apply]
    exact weighted_three_point_sum_le hα hζ hδ
      (fun i ↦ layerGradError_nonneg gradF (x k) (uHat k) i) (fun _ ↦ sq_nonneg _)
      (fun i ↦ lem_theta_beta_det k i (hC k i) (hα i) (hζ i)) hlip_sum
  have hΔ_rec : ∀ k,
      Δ (k + 1) ≤ Δ k - (γ / 2) * S k -
        ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
        (γ / 2) * W_max * G k := by
    intro k
    have hdesc :
        f (x (k + 1)) ≤ f (x k) +
          ∑ i : Fin ℓ, (-((γ * w i) / 2) * ‖gradF (x k) i‖ ^ 2 -
            (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) i - x k i‖ ^ 2 +
            ((γ * w i) / 2) * ‖uHat k i - gradF (x k) i‖ ^ 2) :=
      lem_descent hL_layer (x k) (uHat k) (fun i ↦ γ * w i) (fun i ↦ mul_pos hγ_pos (hw i))
    have herr_sum_le :
        ∑ i : Fin ℓ, ((γ * w i) / 2) * ‖uHat k i - gradF (x k) i‖ ^ 2 ≤ (γ / 2) * W_max * G k := by
      dsimp only [G]
      rw [weightedGradError_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hWi : w i / δ i ≤ W_max :=
        Finset.le_sup' (fun j ↦ w j / δ j) (Finset.mem_univ i)
      have hδ_ne : δ i ≠ 0 := (hδ i).ne'
      have hterm_nn : 0 ≤ δ i * layerGradError gradF (x k) (uHat k) i :=
        mul_nonneg (hδ i).le (layerGradError_nonneg gradF (x k) (uHat k) i)
      have hcoeff_le : (γ / 2) * (w i / δ i) ≤ (γ / 2) * W_max :=
        mul_le_mul_of_nonneg_left hWi (by positivity)
      calc
        ((γ * w i) / 2) * ‖uHat k i - gradF (x k) i‖ ^ 2
          = ((γ / 2) * (w i / δ i)) * (δ i * layerGradError gradF (x k) (uHat k) i) := by
            rw [layerGradError_apply]
            field_simp [hδ_ne]
        _ ≤ ((γ / 2) * W_max) * (δ i * layerGradError gradF (x k) (uHat k) i) :=
            mul_le_mul_of_nonneg_right hcoeff_le hterm_nn
    have hsum_split :
        ∑ i : Fin ℓ, (-((γ * w i) / 2) * ‖gradF (x k) i‖ ^ 2 -
          (1 / (2 * (γ * w i)) - L_layer i / 2) * ‖x (k + 1) i - x k i‖ ^ 2 +
          ((γ * w i) / 2) * ‖uHat k i - gradF (x k) i‖ ^ 2) =
          -(γ / 2) * S k - ∑ i : Fin ℓ, (1 / (2 * (γ * w i)) - L_layer i / 2) * R k i +
            ∑ i : Fin ℓ, ((γ * w i) / 2) * ‖uHat k i - gradF (x k) i‖ ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hS : ∑ i : Fin ℓ, -((γ * w i) / 2) * ‖gradF (x k) i‖ ^ 2 = -(γ / 2) * S k := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hS]
    dsimp only [Δ]
    linarith [hdesc, hsum_split, herr_sum_le]
  exact lyapunov_telescoping_bound (minThetaCoeff_pos hθ_lt) hw hδ hγ_pos hγ
    hΔ_nn hG_nn hR_nn hG_rec hΔ_rec hK

end MainConvergence

end Papers.arxiv_2312_08053

end
