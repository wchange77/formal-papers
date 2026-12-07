module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Rout, "Fast, Convex and
   Conditioned Network for Multi-Fidelity Vectors and Stiff Univariate Differential Equations",
   arXiv:2508.05921 (v1), https://arxiv.org/abs/2508.05921. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Extreme Learning Machines, Shifted Gaussian Encoding, and PI-ELM Formulations

This module defines the single-layer Extreme Learning Machine (ELM), the proposed Shifted
Gaussian Encoded ELM architecture, and the Physics-Informed Neural Network (PINN) and
Physics-Informed Extreme Learning Machine (PI-ELM) composite loss and least-squares collocation
structures on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.«arxiv-2508.05921».elmHidden`, `Papers.«arxiv-2508.05921».elmBasis`,
  `Papers.«arxiv-2508.05921».elmEval`, `Papers.«arxiv-2508.05921».elmBatchActivation`,
  `Papers.«arxiv-2508.05921».elmBatchPredict`, `Papers.«arxiv-2508.05921».elmAnnChain`,
  `Papers.«arxiv-2508.05921».elmAnn`, `Papers.«arxiv-2508.05921».elmAnn_realize_eq_elmEval`,
  `Papers.«arxiv-2508.05921».elmBatchPredict_eq_elmEval`: single-sample, batch, and
  `NeuralNetwork.ANN` evaluation maps built on `NeuralNetwork.AffineLayer` and
  `NeuralNetwork.multidimAct`.
- `Papers.«arxiv-2508.05921».uniformShiftGrid`, `Papers.«arxiv-2508.05921».shiftedGaussian`,
  `Papers.«arxiv-2508.05921».shiftedGaussianMultiVec`, `Papers.«arxiv-2508.05921».encodedElmHidden`,
  `Papers.«arxiv-2508.05921».encodedElmEval`,
  `Papers.«arxiv-2508.05921».encodedElmBatchActivation_eq_encodedElmHidden`,
  `Papers.«arxiv-2508.05921».encodedElmBatchPredict_eq_encodedElmEval`,
  `Papers.«arxiv-2508.05921».shiftedGaussianElmBasis`,
  `Papers.«arxiv-2508.05921».shiftedGaussianElmEval`,
  `Papers.«arxiv-2508.05921».det_shiftedGaussianGridLimit`,
  `Papers.«arxiv-2508.05921».eventually_fullRank_shiftedGaussianGridMatrix`: the Shifted Gaussian
  Encoding filter $E_d(x) = \exp(-x^2 / d)$, uniform shift centers $\mu_i = i / L$,
  Hadamard-filtered ELM maps, smoothness, off-center decay as $d \to 0^+$, large-$d$ recovery of
  unencoded ELMs, and full-rank grid conditioning for small $d > 0$.
- `Papers.«arxiv-2508.05921».pinnCompositeLoss`, `Papers.«arxiv-2508.05921».pielmDataLoss`,
  `Papers.«arxiv-2508.05921».pielmPhysicsLoss`, `Papers.«arxiv-2508.05921».pielmCompositeLoss`,
  `Papers.«arxiv-2508.05921».pielmMatrix`, `Papers.«arxiv-2508.05921».pielmTarget`,
  `Papers.«arxiv-2508.05921».pielmTrainWeights`, `Papers.«arxiv-2508.05921».pielmBatchInfer`,
  `Papers.«arxiv-2508.05921».pielmBatchInfer_eq_sum`:
  PINN and PI-ELM composite losses, stacked collocation matrix $H$ and target vector $T$,
  Moore–Penrose training weights $H^+ T$ via `Matrix.pinv`, and batch inference.

## Source correspondence

- `arXiv:2508.05921v1`, Section 3 (`\label{eq:1}`, `\label{eq:2}`), Section 4
  (`\label{encoded_ELM}` and Shifted Gaussian Encoding), Appendix A (`\label{pf: elmconvexity}`),
  and Appendix B (`\label{pinn_algo}`, `\label{eq: datafit}`, `\label{eq: pdefit}`,
  `\label{eq: multiobj}`, `\label{algo_pielm}`, `\label{eq:elm}`, `\label{eq:PIELM_Inversion}`).

## Formalization Notes

- In `arXiv:2508.05921v1`, Appendix A (`arxiv.tex:404`), the trainable output weight matrix for
  hidden dimension $L$, output dimension $C_2$, and $n$ samples is typed as
  $\beta \in \mathbb{R}^{C_2 \times L}$ (rather than $\mathbb{R}^{C_2 \times n}$) so that
  $\beta \phi(W X + b) \in \mathbb{R}^{C_2 \times n}$. See `Papers/arxiv-2508.05921/README.md`.
-/

public section

namespace Papers.arxiv_2508_05921

open Filter Matrix Topology

/-! ### Single-Layer Extreme Learning Machine (ELM) -/

/-- Hidden-layer activation vector $\phi(W x + b) \in \mathbb{R}^L$ of a single-layer Extreme
Learning Machine on `NeuralNetwork.AffineLayer d L`. -/
def elmHidden (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (x : Fin d → ℝ) : Fin L → ℝ :=
  NeuralNetwork.multidimAct φ (layer.eval x)

lemma elmHidden_def (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (x : Fin d → ℝ) :
    elmHidden φ layer x = NeuralNetwork.multidimAct φ (layer.eval x) := by rfl

@[simp, grind =]
lemma elmHidden_apply (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (x : Fin d → ℝ) (k : Fin L) :
    elmHidden φ layer x k = φ ((layer.weight *ᵥ x) k + layer.bias k) := by
  simp [elmHidden, NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]

/-- The $k$-th scalar hidden basis function $x \mapsto \phi((W x)_k + b_k)$ of an ELM. -/
def elmBasis (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (k : Fin L) (x : Fin d → ℝ) : ℝ :=
  elmHidden φ layer x k

lemma elmBasis_def (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (k : Fin L) (x : Fin d → ℝ) :
    elmBasis φ layer k x = elmHidden φ layer x k := by rfl

@[simp, grind =]
lemma elmBasis_apply (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (k : Fin L) (x : Fin d → ℝ) :
    elmBasis φ layer k x = φ ((layer.weight *ᵥ x) k + layer.bias k) :=
  elmHidden_apply φ layer x k

/-- Scalar-output Extreme Learning Machine prediction $u_\beta(x) = \phi(W x + b) \cdot \beta$
with fixed input affine layer `layer` and trainable output weights `β : Fin L → ℝ`. -/
def elmEval (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β : Fin L → ℝ) (x : Fin d → ℝ) : ℝ :=
  elmHidden φ layer x ⬝ᵥ β

lemma elmEval_def (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β : Fin L → ℝ) (x : Fin d → ℝ) :
    elmEval φ layer β x = elmHidden φ layer x ⬝ᵥ β := by rfl

/-- Expansion of `elmEval` as a linear combination of the hidden basis functions `elmBasis`. -/
theorem elmEval_eq_sum (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β : Fin L → ℝ) (x : Fin d → ℝ) :
    elmEval φ layer β x = ∑ k : Fin L, elmBasis φ layer k x * β k := by rfl

@[simp, grind =]
lemma elmEval_zero (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (x : Fin d → ℝ) :
    elmEval φ layer 0 x = 0 := by
  simp [elmEval]

@[simp, grind =]
lemma elmEval_add (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β₁ β₂ : Fin L → ℝ) (x : Fin d → ℝ) :
    elmEval φ layer (β₁ + β₂) x = elmEval φ layer β₁ x + elmEval φ layer β₂ x := by
  simp [elmEval, dotProduct_add]

@[simp, grind =]
lemma elmEval_smul (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (c : ℝ) (β : Fin L → ℝ) (x : Fin d → ℝ) :
    elmEval φ layer (c • β) x = c * elmEval φ layer β x := by
  simp [elmEval, dotProduct_smul, smul_eq_mul]

/-- Canonical two-layer `NeuralNetwork.ANNChain` representation of a single-hidden-layer ELM with
fixed hidden layer `layer` and linear readout matrix `β` (zero output bias). -/
def elmAnnChain {d L C₂ : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : NeuralNetwork.ANNChain d C₂ :=
  NeuralNetwork.ANNChain.cons layer (NeuralNetwork.ANNChain.single ⟨β, 0⟩)

/-- Canonical `NeuralNetwork.ANN` carrier representing a single-hidden-layer ELM. -/
@[reducible, expose] def elmAnn {d L C₂ : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk d C₂ (elmAnnChain layer β)

/-- Compatibility between `elmEval` and `NeuralNetwork.ANNChain.realize` on `elmAnnChain`. -/
theorem elmAnnChain_realize_eq_elmEval (φ : ℝ → ℝ) {d L : ℕ}
    (layer : NeuralNetwork.AffineLayer d L) (β : Fin L → ℝ) (x : Fin d → ℝ) :
    (elmAnnChain layer (Matrix.replicateRow (Fin 1) β)).realize φ x 0 = elmEval φ layer β x := by
  simp [elmAnnChain, NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, elmEval_eq_sum, Matrix.mulVec, dotProduct, mul_comm]

/-- Compatibility between `elmEval` and `NeuralNetwork.ANN.realize` on `elmAnn`. -/
theorem elmAnn_realize_eq_elmEval (φ : ℝ → ℝ) {d L : ℕ}
    (layer : NeuralNetwork.AffineLayer d L) (β : Fin L → ℝ) (x : Fin d → ℝ) :
    (elmAnn layer (Matrix.replicateRow (Fin 1) β)).realize φ x 0 = elmEval φ layer β x := by
  dsimp only [elmAnn]
  rw [NeuralNetwork.ANN.realize_mk, elmAnnChain_realize_eq_elmEval]

/-- Smoothness of each hidden basis function `elmBasis` for a $C^n$ activation $\phi$. -/
theorem contDiff_elmBasis {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L) (k : Fin L) :
    ContDiff ℝ n (elmBasis φ layer k) := by
  have heval : ContDiff ℝ n ((fun y : Fin L → ℝ ↦ y k) ∘ layer.eval) :=
    (contDiff_apply ℝ (fun _ : Fin L ↦ ℝ) k).comp layer.contDiff_eval
  have hfn : elmBasis φ layer k = φ ∘ ((fun y : Fin L → ℝ ↦ y k) ∘ layer.eval) := by
    ext x
    simp [Function.comp_def, elmBasis, elmHidden, NeuralNetwork.AffineLayer.eval_apply]
  rw [hfn]
  exact hφ.comp heval

/-- Smoothness of the ELM output `elmEval` for a $C^n$ activation $\phi$. -/
theorem contDiff_elmEval {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L) (β : Fin L → ℝ) :
    ContDiff ℝ n (elmEval φ layer β) := by
  unfold elmEval
  exact ContDiff.sum fun k _ ↦ (contDiff_elmBasis hφ layer k).mul contDiff_const

/-- Batch hidden activation matrix $A = \phi(W X + b) \in \mathbb{R}^{L \times n}$ for input matrix
$X \in \mathbb{R}^{C_1 \times n}$, fixed weight $W \in \mathbb{R}^{L \times C_1}$, and fixed bias
$b \in \mathbb{R}^L$ broadcast across columns. -/
def elmBatchActivation (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun k j ↦ φ ((W * X) k j + b k)

lemma elmBatchActivation_def (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    elmBatchActivation φ W b X = Matrix.of fun k j ↦ φ ((W * X) k j + b k) := by rfl

@[simp, grind =]
lemma elmBatchActivation_apply (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (k : Fin L) (j : Fin n) :
    elmBatchActivation φ W b X k j = φ ((W * X) k j + b k) := by rfl

/-- Columnwise compatibility between `elmBatchActivation` and single-sample `elmHidden`. -/
theorem elmBatchActivation_eq_elmHidden (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (k : Fin L) (j : Fin n) :
    elmBatchActivation φ W b X k j = elmHidden φ ⟨W, b⟩ (fun r ↦ X r j) k := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Multi-output batch ELM prediction $\mathcal{N}(X, \beta, W, b) = \beta \phi(W X + b)$ in
$\mathbb{R}^{C_2 \times n}$ for trainable output weights $\beta \in \mathbb{R}^{C_2 \times L}$. -/
def elmBatchPredict (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : Matrix (Fin C₂) (Fin n) ℝ :=
  β * elmBatchActivation φ W b X

lemma elmBatchPredict_def (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmBatchPredict φ W b X β = β * elmBatchActivation φ W b X := by rfl

@[simp, grind =]
lemma elmBatchPredict_zero (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    elmBatchPredict φ W b X (0 : Matrix (Fin C₂) (Fin L) ℝ) = 0 := by
  simp [elmBatchPredict]

@[simp, grind =]
lemma elmBatchPredict_add (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β₁ β₂ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmBatchPredict φ W b X (β₁ + β₂) =
      elmBatchPredict φ W b X β₁ + elmBatchPredict φ W b X β₂ := by
  simp [elmBatchPredict, Matrix.add_mul]

@[simp, grind =]
lemma elmBatchPredict_smul (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (c : ℝ) (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmBatchPredict φ W b X (c • β) = c • elmBatchPredict φ W b X β := by
  simp [elmBatchPredict, Matrix.smul_mul]

/-- Columnwise compatibility between batch `elmBatchPredict` and single-sample `elmEval`. -/
theorem elmBatchPredict_eq_elmEval (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin L) ℝ)
    (i : Fin C₂) (j : Fin n) :
    elmBatchPredict φ W b X β i j = elmEval φ ⟨W, b⟩ (β i) (fun r ↦ X r j) := by
  simp [elmBatchPredict_def, Matrix.mul_apply, elmEval_def, Matrix.mulVec, dotProduct,
    mul_comm]

/-! ### Proposed Architecture: Shifted Gaussian Encoding -/

/-- Uniform shift centers $\mu_i = i / L$ for $i \in \{0, \dots, L\}$ on $L + 1$ hidden nodes. -/
noncomputable def uniformShiftGrid (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  (i : ℝ) / (L : ℝ)

lemma uniformShiftGrid_def (L : ℕ) (i : Fin (L + 1)) :
    uniformShiftGrid L i = (i : ℝ) / (L : ℝ) := by rfl

@[simp, grind =]
lemma uniformShiftGrid_zero (L : ℕ) : uniformShiftGrid L 0 = 0 := by
  simp [uniformShiftGrid]

@[simp, grind =]
lemma uniformShiftGrid_last {L : ℕ} (hL : 0 < L) :
    uniformShiftGrid L (Fin.last L) = 1 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp [uniformShiftGrid, hLne]

/-- Every shift center $\mu_i = i / L$ lies in $[0, 1]$. -/
theorem uniformShiftGrid_mem_Icc (L : ℕ) (i : Fin (L + 1)) :
    uniformShiftGrid L i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [uniformShiftGrid, Fin.eq_zero i]
  · refine ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg L), ?_⟩
    exact (div_le_one (Nat.cast_pos.mpr hL)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))

/-- For $L > 0$, the shift centers $\mu_0, \dots, \mu_L$ are pairwise distinct. -/
theorem uniformShiftGrid_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (uniformShiftGrid L) := by
  intro i j hij
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := (div_left_inj₀ hLne).mp hij
  exact Fin.ext (Nat.cast_injective hcast)

/-- Shifted Gaussian encoding kernel $E_d(x) = \exp(-x^2 / d)$ with filter width $d \in \mathbb{R}$.
-/
noncomputable def shiftedGaussian (d x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / d)

lemma shiftedGaussian_def (d x : ℝ) :
    shiftedGaussian d x = Real.exp (-x ^ 2 / d) := by rfl

@[simp, grind =]
lemma shiftedGaussian_zero (d : ℝ) : shiftedGaussian d 0 = 1 := by
  simp [shiftedGaussian]

@[simp, grind =]
lemma shiftedGaussian_neg (d x : ℝ) : shiftedGaussian d (-x) = shiftedGaussian d x := by
  simp [shiftedGaussian]

/-- The Gaussian encoding kernel $E_d(x)$ is strictly positive everywhere. -/
theorem shiftedGaussian_pos (d x : ℝ) : 0 < shiftedGaussian d x :=
  Real.exp_pos _

/-- For positive filter width $d > 0$, the Gaussian encoding satisfies $E_d(x) \le 1$. -/
theorem shiftedGaussian_le_one {d : ℝ} (hd : 0 < d) (x : ℝ) :
    shiftedGaussian d x ≤ 1 := by
  rw [shiftedGaussian, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hd.le

/-- For $d > 0$ and $x \neq 0$, the Gaussian encoding satisfies $E_d(x) < 1$, so $x = 0$ is the
unique global maximizer of $E_d$. -/
theorem shiftedGaussian_lt_one {d x : ℝ} (hd : 0 < d) (hx : x ≠ 0) :
    shiftedGaussian d x < 1 := by
  rw [shiftedGaussian, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx)) hd

/-- Smoothness of the Gaussian encoding $x \mapsto E_d(x)$ of arbitrary order $n$. -/
theorem contDiff_shiftedGaussian (d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (shiftedGaussian d) := by
  unfold shiftedGaussian
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const d)

/-- Off-center exponential localization: for every $x \neq 0$, $E_d(x) \to 0$ as the filter width
$d \to 0^+$. -/
theorem tendsto_shiftedGaussian_nhdsWithin_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun d ↦ shiftedGaussian d x) (𝓝[>] 0) (𝓝 0) := by
  have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hinv : Tendsto (fun d : ℝ ↦ d⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun d : ℝ ↦ x ^ 2 * d⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hsq hinv
  have hneg : Tendsto (fun d : ℝ ↦ -x ^ 2 / d) (𝓝[>] 0) atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp hmul
    simpa [Function.comp_def, neg_div, div_eq_mul_inv] using h1
  exact Real.tendsto_exp_atBot.comp hneg

/-- Large-width limit: for every $x \in \mathbb{R}$, $E_d(x) \to 1$ as $d \to +\infty$, recovering
the unencoded ELM activation. -/
theorem tendsto_shiftedGaussian_atTop (x : ℝ) :
    Tendsto (fun d ↦ shiftedGaussian d x) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun d : ℝ ↦ -x ^ 2 / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [shiftedGaussian, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv

/-- Multidimensional isotropic radial Shifted Gaussian encoding vector
$i \mapsto \exp(-\|x - \mu_i\|_2^2 / d)$ on $\mathbb{R}^m$. -/
noncomputable def shiftedGaussianMultiVec (d : ℝ) {m M : ℕ}
    (μ : Fin M → Fin m → ℝ) (x : Fin m → ℝ) : Fin M → ℝ :=
  fun i ↦ Real.exp (-(∑ r : Fin m, (x r - μ i r) ^ 2) / d)

@[simp, grind =]
lemma shiftedGaussianMultiVec_apply (d : ℝ) {m M : ℕ}
    (μ : Fin M → Fin m → ℝ) (x : Fin m → ℝ) (i : Fin M) :
    shiftedGaussianMultiVec d μ x i = Real.exp (-(∑ r : Fin m, (x r - μ i r) ^ 2) / d) := by rfl

/-- Off-center localization in $\mathbb{R}^m$: whenever $x \neq \mu_i$, the $i$-th radial Gaussian
filter component tends to $0$ as $d \to 0^+$. -/
theorem tendsto_shiftedGaussianMultiVec_nhdsWithin_zero {m M : ℕ}
    (μ : Fin M → Fin m → ℝ) {x : Fin m → ℝ} {i : Fin M} (hx : x ≠ μ i) :
    Tendsto (fun d ↦ shiftedGaussianMultiVec d μ x i) (𝓝[>] 0) (𝓝 0) := by
  have hne : ∃ r : Fin m, x r - μ i r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext fun r ↦ sub_eq_zero.mp (hall r))
  obtain ⟨r₀, hr₀⟩ := hne
  have hsq : 0 < ∑ r : Fin m, (x r - μ i r) ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hr₀) ?_
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r - μ i r)) (Finset.mem_univ r₀)
  have hmul : Tendsto (fun d : ℝ ↦ (∑ r : Fin m, (x r - μ i r) ^ 2) * d⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hsq tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun d : ℝ ↦ -(∑ r : Fin m, (x r - μ i r) ^ 2) / d) (𝓝[>] 0) atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp hmul
    simpa [Function.comp_def, neg_div, div_eq_mul_inv] using h1
  exact Real.tendsto_exp_atBot.comp hneg

/-- Hadamard-encoded hidden activation vector $\phi((W x) \odot E(x) + b) \in \mathbb{R}^M$ for
general encoding vector map `enc : (Fin m → ℝ) → (Fin M → ℝ)`. -/
def encodedElmHidden (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (x : Fin m → ℝ) : Fin M → ℝ :=
  NeuralNetwork.multidimAct φ ((layer.weight *ᵥ x) * enc x + layer.bias)

lemma encodedElmHidden_def (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (x : Fin m → ℝ) :
    encodedElmHidden φ layer enc x =
      NeuralNetwork.multidimAct φ ((layer.weight *ᵥ x) * enc x + layer.bias) := by rfl

@[simp, grind =]
lemma encodedElmHidden_apply (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (x : Fin m → ℝ) (i : Fin M) :
    encodedElmHidden φ layer enc x i =
      φ ((layer.weight *ᵥ x) i * enc x i + layer.bias i) := by
  simp [encodedElmHidden, NeuralNetwork.multidimAct_apply]

/-- Scalar-output Hadamard-encoded ELM prediction
$u_\beta(x) = \phi((W x) \odot E(x) + b) \cdot \beta$. -/
def encodedElmEval (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (β : Fin M → ℝ) (x : Fin m → ℝ) : ℝ :=
  encodedElmHidden φ layer enc x ⬝ᵥ β

lemma encodedElmEval_def (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (β : Fin M → ℝ) (x : Fin m → ℝ) :
    encodedElmEval φ layer enc β x = encodedElmHidden φ layer enc x ⬝ᵥ β := by rfl

@[simp, grind =]
lemma encodedElmEval_zero (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (x : Fin m → ℝ) :
    encodedElmEval φ layer enc 0 x = 0 := by
  simp [encodedElmEval]

@[simp, grind =]
lemma encodedElmEval_add (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (β₁ β₂ : Fin M → ℝ) (x : Fin m → ℝ) :
    encodedElmEval φ layer enc (β₁ + β₂) x =
      encodedElmEval φ layer enc β₁ x + encodedElmEval φ layer enc β₂ x := by
  simp [encodedElmEval, dotProduct_add]

@[simp, grind =]
lemma encodedElmEval_smul (φ : ℝ → ℝ) {m M : ℕ} (layer : NeuralNetwork.AffineLayer m M)
    (enc : (Fin m → ℝ) → (Fin M → ℝ)) (c : ℝ) (β : Fin M → ℝ) (x : Fin m → ℝ) :
    encodedElmEval φ layer enc (c • β) x = c * encodedElmEval φ layer enc β x := by
  simp [encodedElmEval, dotProduct_smul, smul_eq_mul]

/-- Batch hidden activation matrix $\phi((W X) \odot E(X) + b) \in \mathbb{R}^{M \times n}$ of an
encoded ELM for batch encoding matrix $E \in \mathbb{R}^{M \times n}$. -/
def encodedElmBatchActivation (φ : ℝ → ℝ) {C₁ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ ((W * X) i j * E i j + b i)

lemma encodedElmBatchActivation_def (φ : ℝ → ℝ) {C₁ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    encodedElmBatchActivation φ W b E X =
      Matrix.of fun i j ↦ φ ((W * X) i j * E i j + b i) := by rfl

@[simp, grind =]
lemma encodedElmBatchActivation_apply (φ : ℝ → ℝ) {C₁ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (i : Fin M) (j : Fin n) :
    encodedElmBatchActivation φ W b E X i j = φ ((W * X) i j * E i j + b i) := by rfl

/-- Multi-output batch prediction $\beta \, \phi((W X) \odot E(X) + b)$ of an encoded ELM. -/
def encodedElmBatchPredict (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin M) ℝ) : Matrix (Fin C₂) (Fin n) ℝ :=
  β * encodedElmBatchActivation φ W b E X

lemma encodedElmBatchPredict_def (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmBatchPredict φ W b E X β = β * encodedElmBatchActivation φ W b E X := by rfl

/-- Columnwise compatibility between `encodedElmBatchActivation` and `encodedElmHidden`. -/
theorem encodedElmBatchActivation_eq_encodedElmHidden (φ : ℝ → ℝ) {C₁ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (i : Fin M) (j : Fin n) :
    encodedElmBatchActivation φ W b E X i j =
      encodedElmHidden φ ⟨W, b⟩ (fun _ k ↦ E k j) (fun r ↦ X r j) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Columnwise compatibility between `encodedElmBatchActivation` formed from an encoding map `enc`
and `encodedElmHidden`. -/
theorem encodedElmBatchActivation_of_enc_eq_encodedElmHidden (φ : ℝ → ℝ) {C₁ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (enc : (Fin C₁ → ℝ) → (Fin M → ℝ))
    (X : Matrix (Fin C₁) (Fin n) ℝ) (i : Fin M) (j : Fin n) :
    encodedElmBatchActivation φ W b (Matrix.of fun k col ↦ enc (fun r ↦ X r col) k) X i j =
      encodedElmHidden φ ⟨W, b⟩ enc (fun r ↦ X r j) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Columnwise compatibility between `encodedElmBatchPredict` and `encodedElmEval`. -/
theorem encodedElmBatchPredict_eq_encodedElmEval (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin M) ℝ) (i : Fin C₂) (j : Fin n) :
    encodedElmBatchPredict φ W b E X β i j =
      encodedElmEval φ ⟨W, b⟩ (fun _ k ↦ E k j) (β i) (fun r ↦ X r j) := by
  simp [encodedElmBatchPredict_def, Matrix.mul_apply, encodedElmEval_def, Matrix.mulVec,
    dotProduct, mul_comm]

/-- Columnwise compatibility between `encodedElmBatchPredict` formed from an encoding map `enc` and
`encodedElmEval`. -/
theorem encodedElmBatchPredict_of_enc_eq_encodedElmEval (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (enc : (Fin C₁ → ℝ) → (Fin M → ℝ))
    (X : Matrix (Fin C₁) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ)
    (i : Fin C₂) (j : Fin n) :
    encodedElmBatchPredict φ W b
        (Matrix.of fun k col ↦ enc (fun r ↦ X r col) k) X β i j =
      encodedElmEval φ ⟨W, b⟩ enc (β i) (fun r ↦ X r j) := by
  simp [encodedElmBatchPredict_def, Matrix.mul_apply, encodedElmEval_def, Matrix.mulVec,
    dotProduct, mul_comm]

/-- Univariate Shifted Gaussian encoding vector $(E_d(x - \mu_0), \dots, E_d(x - \mu_L))$ with
$\mu_i = i / L$ on $L + 1$ hidden nodes. -/
noncomputable def shiftedGaussianVec (L : ℕ) (d x : ℝ) : Fin (L + 1) → ℝ :=
  fun i ↦ shiftedGaussian d (x - uniformShiftGrid L i)

lemma shiftedGaussianVec_def (L : ℕ) (d x : ℝ) :
    shiftedGaussianVec L d x = fun i ↦ shiftedGaussian d (x - uniformShiftGrid L i) := by rfl

@[simp, grind =]
lemma shiftedGaussianVec_apply (L : ℕ) (d x : ℝ) (i : Fin (L + 1)) :
    shiftedGaussianVec L d x i = shiftedGaussian d (x - uniformShiftGrid L i) := by rfl

/-- Compatibility between 1D `shiftedGaussianVec` and multidimensional radial
`shiftedGaussianMultiVec` at input dimension $m = 1$. -/
theorem shiftedGaussianMultiVec_finOne_eq (L : ℕ) (d x : ℝ) :
    shiftedGaussianMultiVec d (fun i : Fin (L + 1) ↦ ![uniformShiftGrid L i]) ![x] =
      shiftedGaussianVec L d x := by
  ext i
  simp [shiftedGaussianMultiVec, shiftedGaussianVec, shiftedGaussian]

/-- Univariate Shifted Gaussian Encoded ELM $i$-th hidden basis function
$x \mapsto \phi(w_i x E_d(x - \mu_i) + b_i)$ on $L + 1$ hidden nodes. -/
noncomputable def shiftedGaussianElmBasis (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (i : Fin (L + 1)) (x : ℝ) : ℝ :=
  φ (w i * x * shiftedGaussian d (x - uniformShiftGrid L i) + b i)

lemma shiftedGaussianElmBasis_def (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (i : Fin (L + 1)) (x : ℝ) :
    shiftedGaussianElmBasis φ w b d i x =
      φ (w i * x * shiftedGaussian d (x - uniformShiftGrid L i) + b i) := by rfl

/-- Univariate Shifted Gaussian Encoded ELM prediction
$u_\beta(x) = \sum_{i=0}^L \phi(w_i x E_d(x - \mu_i) + b_i) \beta_i$. -/
noncomputable def shiftedGaussianElmEval (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (β : Fin (L + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (L + 1), shiftedGaussianElmBasis φ w b d i x * β i

lemma shiftedGaussianElmEval_def (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (β : Fin (L + 1) → ℝ) (x : ℝ) :
    shiftedGaussianElmEval φ w b d β x =
      ∑ i : Fin (L + 1), shiftedGaussianElmBasis φ w b d i x * β i := by rfl

/-- Compatibility between `shiftedGaussianElmEval` on `ℝ` and `encodedElmEval` on `Fin 1 → ℝ`. -/
theorem shiftedGaussianElmEval_eq_encodedElmEval (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (β : Fin (L + 1) → ℝ) (x : ℝ) :
    shiftedGaussianElmEval φ w b d β x =
      encodedElmEval φ ⟨Matrix.of fun i _ ↦ w i, b⟩
        (fun z ↦ shiftedGaussianVec L d (z 0)) β ![x] := by
  simp [shiftedGaussianElmEval, shiftedGaussianElmBasis, encodedElmEval, dotProduct, mulVec]

/-- Smoothness of each univariate Shifted Gaussian Encoded basis function for $C^n$ activation. -/
theorem contDiff_shiftedGaussianElmBasis {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    {L : ℕ} (w b : Fin (L + 1) → ℝ) (d : ℝ) (i : Fin (L + 1)) :
    ContDiff ℝ n (shiftedGaussianElmBasis φ w b d i) := by
  unfold shiftedGaussianElmBasis
  have hshift : ContDiff ℝ n (fun x : ℝ ↦ x - uniformShiftGrid L i) :=
    contDiff_id.sub contDiff_const
  have hgauss : ContDiff ℝ n (fun x : ℝ ↦ shiftedGaussian d (x - uniformShiftGrid L i)) :=
    (contDiff_shiftedGaussian d).comp hshift
  have hinner :
      ContDiff ℝ n (fun x : ℝ ↦ w i * x * shiftedGaussian d (x - uniformShiftGrid L i) + b i) :=
    ((contDiff_const.mul contDiff_id).mul hgauss).add contDiff_const
  exact hφ.comp hinner

/-- Smoothness of `shiftedGaussianElmEval` for a $C^n$ activation $\phi$. -/
theorem contDiff_shiftedGaussianElmEval {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    {L : ℕ} (w b : Fin (L + 1) → ℝ) (d : ℝ) (β : Fin (L + 1) → ℝ) :
    ContDiff ℝ n (shiftedGaussianElmEval φ w b d β) := by
  unfold shiftedGaussianElmEval
  exact ContDiff.sum fun i _ ↦ (contDiff_shiftedGaussianElmBasis hφ w b d i).mul contDiff_const

/-- Square $(L + 1) \times (L + 1)$ Shifted Gaussian Encoded activation matrix evaluated at the
shift grid nodes $x_j = \mu_j = j / L$. -/
noncomputable def shiftedGaussianGridMatrix (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun j i ↦ shiftedGaussianElmBasis φ w b d i (uniformShiftGrid L j)

lemma shiftedGaussianGridMatrix_def (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) :
    shiftedGaussianGridMatrix φ w b d =
      Matrix.of fun j i ↦ shiftedGaussianElmBasis φ w b d i (uniformShiftGrid L j) := by rfl

@[simp, grind =]
lemma shiftedGaussianGridMatrix_apply (φ : ℝ → ℝ) {L : ℕ}
    (w b : Fin (L + 1) → ℝ) (d : ℝ) (j i : Fin (L + 1)) :
    shiftedGaussianGridMatrix φ w b d j i =
      shiftedGaussianElmBasis φ w b d i (uniformShiftGrid L j) := by rfl

/-- Small-width limit theorem for Shifted Gaussian Encoding: for $L > 0$ and continuous activation
$\phi$, as filter width $d \to 0^+$, `shiftedGaussianGridMatrix` converges entrywise to the matrix
with diagonal entries $\phi(w_i \mu_i + b_i)$ and off-diagonal entries $\phi(b_i)$. -/
theorem tendsto_shiftedGaussianGridMatrix {φ : ℝ → ℝ} (hφ : Continuous φ)
    {L : ℕ} (hL : 0 < L) (w b : Fin (L + 1) → ℝ) :
    Tendsto (shiftedGaussianGridMatrix φ w b) (𝓝[>] 0)
      (𝓝 (Matrix.of fun j i ↦
        if j = i then φ (w i * uniformShiftGrid L i + b i) else φ (b i))) := by
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp [shiftedGaussianElmBasis]
  · have hne : uniformShiftGrid L j - uniformShiftGrid L i ≠ 0 :=
      sub_ne_zero.mpr ((uniformShiftGrid_injective hL).ne hji)
    have hlim :
        Tendsto (fun d ↦ w i * uniformShiftGrid L j *
          shiftedGaussian d (uniformShiftGrid L j - uniformShiftGrid L i) + b i)
          (𝓝[>] 0) (𝓝 (b i)) := by
      simpa using ((tendsto_shiftedGaussian_nhdsWithin_zero hne).const_mul
        (w i * uniformShiftGrid L j)).add_const (b i)
    have hcomp := (hφ.tendsto (b i)).comp hlim
    simpa [hji, shiftedGaussianElmBasis, Function.comp_def] using hcomp

/-- Exact closed-form determinant of the small-width ($d \to 0^+$) limit matrix of
`shiftedGaussianGridMatrix`:
$\det(M) = \phi(b_0) \prod_{i=1}^L (\phi(w_i \mu_i + b_i) - \phi(b_i))$, obtained by eliminating
off-diagonal entries via column $0$ (where $\mu_0 = 0$). -/
theorem det_shiftedGaussianGridLimit (φ : ℝ → ℝ) {L : ℕ} (w b : Fin (L + 1) → ℝ) :
    (Matrix.of fun j i : Fin (L + 1) ↦
      if j = i then φ (w i * uniformShiftGrid L i + b i) else φ (b i)).det =
      φ (b 0) * ∏ i : Fin L,
        (φ (w i.succ * uniformShiftGrid L i.succ + b i.succ) - φ (b i.succ)) := by
  set M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
    Matrix.of fun j i ↦ if j = i then φ (w i * uniformShiftGrid L i + b i) else φ (b i)
  by_cases hb0 : φ (b 0) = 0
  · have hcol0 : ∀ j : Fin (L + 1), M j 0 = 0 := by
      intro j
      by_cases hj : j = 0 <;> simp [M, hj, hb0]
    have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
    rw [hdet0, hb0, zero_mul]
  · set U : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
      Matrix.of fun k i ↦ if k = i then 1 else if k = 0 then -(φ (b i) / φ (b 0)) else 0
    have hUT_lower : Uᵀ.IsLowerTriangular := by
      intro i k hik
      have hki : i < k := OrderDual.ofDual_lt_ofDual.mp hik
      have hne : k ≠ i := hki.ne'
      have hk0 : k ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hki).ne'
      simp [U, hne, hk0]
    have hdetU : U.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isLowerTriangular Uᵀ hUT_lower]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [U]
    have hMU_lower : (M * U).IsLowerTriangular := by
      intro j i hlt
      have hji : j < i := OrderDual.ofDual_lt_ofDual.mp hlt
      have hne : j ≠ i := hji.ne
      have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hji).ne'
      have hcol0_j : M j 0 = φ (b 0) := by
        by_cases hj0 : j = 0 <;> simp [M, hj0]
      simp only [Matrix.mul_apply, U, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      have htail :
          (∑ k : Fin L, M j k.succ *
            (if k.succ = i then (1 : ℝ) else if k.succ = 0 then -(φ (b i) / φ (b 0)) else 0)) =
            M j i := by
        rw [Finset.sum_eq_single (i.pred hi0)]
        · simp [Fin.succ_pred]
        · intro k _ hk
          have hne_succ : k.succ ≠ i :=
            fun h ↦ hk (Fin.succ_inj.mp (h.trans (Fin.succ_pred i hi0).symm))
          simp [hne_succ]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [htail]
      simp only [↓reduceIte, hi0.symm, hcol0_j]
      have hMji : M j i = φ (b i) := by simp [M, hne]
      rw [hMji]
      field_simp [hb0]
      ring
    have hdetMU : (M * U).det =
        φ (b 0) * ∏ i : Fin L,
          (φ (w i.succ * uniformShiftGrid L i.succ + b i.succ) - φ (b i.succ)) := by
      rw [Matrix.det_of_isLowerTriangular (M * U) hMU_lower, Fin.prod_univ_succ]
      congr 1
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [M, U, (Fin.succ_ne_zero _).symm]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcol0_i : M i.succ 0 = φ (b 0) := by simp [M]
        simp only [Matrix.mul_apply, U, Matrix.of_apply]
        rw [Fin.sum_univ_succ]
        have htail :
            (∑ k : Fin L, M i.succ k.succ *
              (if k.succ = i.succ then (1 : ℝ)
                else if k.succ = 0 then -(φ (b i.succ) / φ (b 0)) else 0)) =
              M i.succ i.succ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            have hne_succ : k.succ ≠ i.succ := fun h ↦ hk (Fin.succ_inj.mp h)
            simp [hne_succ]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        rw [htail]
        simp only [(Fin.succ_ne_zero _).symm, ↓reduceIte, hcol0_i]
        have hMii : M i.succ i.succ = φ (w i.succ * uniformShiftGrid L i.succ + b i.succ) := by
          simp [M]
        rw [hMii]
        field_simp [hb0]
        ring
    calc M.det = M.det * U.det := by rw [hdetU, mul_one]
      _ = (M * U).det := (Matrix.det_mul M U).symm
      _ = φ (b 0) * ∏ i : Fin L,
            (φ (w i.succ * uniformShiftGrid L i.succ + b i.succ) - φ (b i.succ)) := hdetMU

/-- Small-width full-rank conditioning theorem: if $L > 0$, $\phi$ is continuous, $\phi(b_0) \neq 0$
at the origin node $\mu_0 = 0$, and $\phi(w_i \mu_i + b_i) \neq \phi(b_i)$ for every $i \neq 0$,
then for all sufficiently small filter widths $d > 0$, `shiftedGaussianGridMatrix φ w b d` is
invertible (`IsUnit`) and achieves full rank $L + 1$. -/
theorem eventually_fullRank_shiftedGaussianGridMatrix {φ : ℝ → ℝ} (hφ : Continuous φ)
    {L : ℕ} (hL : 0 < L) (w b : Fin (L + 1) → ℝ)
    (hb0 : φ (b 0) ≠ 0)
    (hdiag : ∀ i : Fin (L + 1), i ≠ 0 → φ (w i * uniformShiftGrid L i + b i) ≠ φ (b i)) :
    ∀ᶠ d in 𝓝[>] 0,
      IsUnit (shiftedGaussianGridMatrix φ w b d) ∧
        (shiftedGaussianGridMatrix φ w b d).rank = L + 1 := by
  set M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
    Matrix.of fun j i ↦ if j = i then φ (w i * uniformShiftGrid L i + b i) else φ (b i)
  have hdetM : M.det ≠ 0 := by
    rw [det_shiftedGaussianGridLimit]
    refine mul_ne_zero hb0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    exact sub_ne_zero.mpr (hdiag i.succ (Fin.succ_ne_zero i))
  have hcontDet : Continuous (Matrix.det : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  have htendDet :
      Tendsto (fun d ↦ (shiftedGaussianGridMatrix φ w b d).det) (𝓝[>] 0) (𝓝 M.det) :=
    (hcontDet.tendsto M).comp (tendsto_shiftedGaussianGridMatrix hφ hL w b)
  have hev : ∀ᶠ d in 𝓝[>] 0, (shiftedGaussianGridMatrix φ w b d).det ≠ 0 :=
    htendDet.eventually_ne hdetM
  refine hev.mono fun d hdet ↦ ?_
  have hunit : IsUnit (shiftedGaussianGridMatrix φ w b d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  refine ⟨hunit, ?_⟩
  simpa using Matrix.rank_of_isUnit (shiftedGaussianGridMatrix φ w b d) hunit

/-! ### PINN and PI-ELM Composite Losses and Collocation Systems -/

/-- Unweighted Physics-Informed Neural Network composite objective
$\mathcal{L}_{\mathrm{data}} + \mathcal{L}_{\mathrm{phys}}$ built on `NeuralNetwork.dataLoss` and
`NeuralNetwork.physicsLoss`. -/
noncomputable def pinnCompositeLoss {X Y W ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    (N_op : (X → Y) → X → W) (obs_x : ι_u → X) (obs_u : ι_u → Y)
    (pts_f : ι_f → X) (u : X → Y) : ℝ :=
  NeuralNetwork.dataLoss obs_x obs_u u + NeuralNetwork.physicsLoss N_op 0 pts_f u

lemma pinnCompositeLoss_def {X Y W ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    (N_op : (X → Y) → X → W) (obs_x : ι_u → X) (obs_u : ι_u → Y)
    (pts_f : ι_f → X) (u : X → Y) :
    pinnCompositeLoss N_op obs_x obs_u pts_f u =
      NeuralNetwork.dataLoss obs_x obs_u u + NeuralNetwork.physicsLoss N_op 0 pts_f u := by rfl

/-- Nonnegativity of `pinnCompositeLoss`. -/
theorem pinnCompositeLoss_nonneg {X Y W ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    (N_op : (X → Y) → X → W) (obs_x : ι_u → X) (obs_u : ι_u → Y)
    (pts_f : ι_f → X) (u : X → Y) :
    0 ≤ pinnCompositeLoss N_op obs_x obs_u pts_f u :=
  add_nonneg (NeuralNetwork.dataLoss_nonneg obs_x obs_u u)
    (NeuralNetwork.physicsLoss_nonneg N_op 0 pts_f u)

/-- Exact zero-residual characterization of `pinnCompositeLoss` on nonempty data and collocation
sets. -/
theorem pinnCompositeLoss_eq_zero_iff {X Y W ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f]
    [NormedAddCommGroup Y] [NormedAddCommGroup W] [Nonempty ι_u] [Nonempty ι_f]
    (N_op : (X → Y) → X → W) (obs_x : ι_u → X) (obs_u : ι_u → Y)
    (pts_f : ι_f → X) (u : X → Y) :
    pinnCompositeLoss N_op obs_x obs_u pts_f u = 0 ↔
      (∀ i, u (obs_x i) = obs_u i) ∧ (∀ j, N_op u (pts_f j) = 0) := by
  rw [pinnCompositeLoss, add_eq_zero_iff_of_nonneg (NeuralNetwork.dataLoss_nonneg obs_x obs_u u)
    (NeuralNetwork.physicsLoss_nonneg N_op 0 pts_f u),
    NeuralNetwork.dataLoss_eq_zero_iff, NeuralNetwork.physicsLoss_eq_zero_iff]
  simp

/-- Global optimality of any exact data-and-physics interpolant for `pinnCompositeLoss`. -/
theorem isMinOn_pinnCompositeLoss_of_exact {X Y W ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    (N_op : (X → Y) → X → W) (obs_x : ι_u → X) (obs_u : ι_u → Y)
    (pts_f : ι_f → X) {u : X → Y}
    (hdata : ∀ i, u (obs_x i) = obs_u i) (hphys : ∀ j, N_op u (pts_f j) = 0) :
    IsMinOn (pinnCompositeLoss N_op obs_x obs_u pts_f) Set.univ u := by
  intro v _
  have hu0 : pinnCompositeLoss N_op obs_x obs_u pts_f u = 0 := by
    rw [pinnCompositeLoss_def, NeuralNetwork.dataLoss_eq_zero_of_exact obs_x obs_u hdata,
      NeuralNetwork.physicsLoss_eq_zero_of_exact N_op 0 pts_f (fun j ↦ by simp [hphys j]), add_zero]
  rw [hu0]
  exact pinnCompositeLoss_nonneg N_op obs_x obs_u pts_f v

/-- Unnormalized PI-ELM data-fitting loss $\sum_{i} (u_\beta(x_u^i) - u^i)^2$ for basis functions
$\psi : \mathrm{Fin}\, M \to X \to \mathbb{R}$. -/
def pielmDataLoss {X ι_u : Type*} [Fintype ι_u] {M : ℕ}
    (ψ : Fin M → X → ℝ) (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (β : Fin M → ℝ) : ℝ :=
  ∑ i : ι_u, ((∑ k : Fin M, ψ k (obs_x i) * β k) - obs_u i) ^ 2

lemma pielmDataLoss_def {X ι_u : Type*} [Fintype ι_u] {M : ℕ}
    (ψ : Fin M → X → ℝ) (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (β : Fin M → ℝ) :
    pielmDataLoss ψ obs_x obs_u β =
      ∑ i : ι_u, ((∑ k : Fin M, ψ k (obs_x i) * β k) - obs_u i) ^ 2 := by rfl

/-- Unnormalized PI-ELM physics residual loss $\sum_{j} (\mathcal{N}[u_\beta](x_f^j))^2$ at
collocation points `pts_f`. -/
def pielmPhysicsLoss {X ι_f : Type*} [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (N_op : (X → ℝ) → X → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) : ℝ :=
  ∑ j : ι_f, (N_op (fun x ↦ ∑ k : Fin M, ψ k x * β k) (pts_f j)) ^ 2

lemma pielmPhysicsLoss_def {X ι_f : Type*} [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (N_op : (X → ℝ) → X → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    pielmPhysicsLoss ψ N_op pts_f β =
      ∑ j : ι_f, (N_op (fun x ↦ ∑ k : Fin M, ψ k x * β k) (pts_f j)) ^ 2 := by rfl

/-- Composite PI-ELM loss $\mathcal{L}(\beta) = \mathcal{L}_{\mathrm{data}}(\beta) +
\mathcal{L}_{\mathrm{phys}}(\beta)$ summing squared data and collocation residuals. -/
def pielmCompositeLoss {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (N_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) : ℝ :=
  pielmDataLoss ψ obs_x obs_u β + pielmPhysicsLoss ψ N_op pts_f β

lemma pielmCompositeLoss_def {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (N_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    pielmCompositeLoss ψ N_op obs_x obs_u pts_f β =
      pielmDataLoss ψ obs_x obs_u β + pielmPhysicsLoss ψ N_op pts_f β := by rfl

/-- Nonnegativity of `pielmCompositeLoss`. -/
theorem pielmCompositeLoss_nonneg {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (N_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    0 ≤ pielmCompositeLoss ψ N_op obs_x obs_u pts_f β :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Stacked PI-ELM activation/collocation matrix
$H \in \mathbb{R}^{(\iota_u \oplus \iota_f) \times M}$ whose top rows evaluate $\psi_k(x_u^i)$ and
bottom rows evaluate $\mathcal{A}[\psi_k](x_f^j)$. -/
def pielmMatrix {X ι_u ι_f : Type*} {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (pts_f : ι_f → X) : Matrix (ι_u ⊕ ι_f) (Fin M) ℝ :=
  Matrix.of (Sum.elim (fun i k ↦ ψ k (obs_x i)) (fun j k ↦ A_op (ψ k) (pts_f j)))

lemma pielmMatrix_def {X ι_u ι_f : Type*} {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (pts_f : ι_f → X) :
    pielmMatrix ψ A_op obs_x pts_f =
      Matrix.of (Sum.elim (fun i k ↦ ψ k (obs_x i)) (fun j k ↦ A_op (ψ k) (pts_f j))) := by rfl

@[simp, grind =]
lemma pielmMatrix_inl {X ι_u ι_f : Type*} {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (pts_f : ι_f → X) (i : ι_u) (k : Fin M) :
    pielmMatrix ψ A_op obs_x pts_f (Sum.inl i) k = ψ k (obs_x i) := by rfl

@[simp, grind =]
lemma pielmMatrix_inr {X ι_u ι_f : Type*} {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → X → ℝ)
    (obs_x : ι_u → X) (pts_f : ι_f → X) (j : ι_f) (k : Fin M) :
    pielmMatrix ψ A_op obs_x pts_f (Sum.inr j) k = A_op (ψ k) (pts_f j) := by rfl

/-- Stacked PI-ELM target vector $T \in \mathbb{R}^{\iota_u \oplus \iota_f}$ combining boundary/data
targets $u^i$ and differential right-hand values $g(x_f^j)$. -/
def pielmTarget {ι_u ι_f : Type*} (obs_u : ι_u → ℝ) (rhs_f : ι_f → ℝ) : ι_u ⊕ ι_f → ℝ :=
  Sum.elim obs_u rhs_f

lemma pielmTarget_def {ι_u ι_f : Type*} (obs_u : ι_u → ℝ) (rhs_f : ι_f → ℝ) :
    pielmTarget obs_u rhs_f = Sum.elim obs_u rhs_f := by rfl

@[simp, grind =]
lemma pielmTarget_inl {ι_u ι_f : Type*} (obs_u : ι_u → ℝ) (rhs_f : ι_f → ℝ) (i : ι_u) :
    pielmTarget obs_u rhs_f (Sum.inl i) = obs_u i := by rfl

@[simp, grind =]
lemma pielmTarget_inr {ι_u ι_f : Type*} (obs_u : ι_u → ℝ) (rhs_f : ι_f → ℝ) (j : ι_f) :
    pielmTarget obs_u rhs_f (Sum.inr j) = rhs_f j := by rfl

/-- Moore–Penrose pseudoinverse PI-ELM training weights $\beta^* = H^+ T$ defined via canonical
`Matrix.pinv`. -/
noncomputable def pielmTrainWeights {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) : Fin M → ℝ :=
  H.pinv *ᵥ T

lemma pielmTrainWeights_def {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) :
    pielmTrainWeights H T = H.pinv *ᵥ T := by rfl

/-- Batch PI-ELM inference $\hat{Y} = \Phi_{\mathrm{new}} \beta^*$ at new evaluation points
`pts_new : ι_new → X` (Algorithm 2, Step 5, Eq. (30)). -/
noncomputable def pielmBatchInfer {X ι_new Row : Type*} [Fintype Row] {M : ℕ}
    (ψ : Fin M → X → ℝ) (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ)
    (pts_new : ι_new → X) : ι_new → ℝ :=
  (Matrix.of fun i k ↦ ψ k (pts_new i)) *ᵥ pielmTrainWeights H T

@[simp, grind =]
lemma pielmBatchInfer_apply {X ι_new Row : Type*} [Fintype Row] {M : ℕ}
    (ψ : Fin M → X → ℝ) (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ)
    (pts_new : ι_new → X) (i : ι_new) :
    pielmBatchInfer ψ H T pts_new i = ∑ k : Fin M, ψ k (pts_new i) * pielmTrainWeights H T k := by
  simp [pielmBatchInfer, Matrix.mulVec, dotProduct]

/-- Expansion of `pielmBatchInfer` as the linear combination of basis functions `ψ k` weighted by
`pielmTrainWeights H T`. -/
theorem pielmBatchInfer_eq_sum {X ι_new Row : Type*} [Fintype Row] {M : ℕ}
    (ψ : Fin M → X → ℝ) (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ)
    (pts_new : ι_new → X) (i : ι_new) :
    pielmBatchInfer ψ H T pts_new i =
      ∑ k : Fin M, ψ k (pts_new i) * pielmTrainWeights H T k :=
  pielmBatchInfer_apply ψ H T pts_new i

end Papers.arxiv_2508_05921

end
