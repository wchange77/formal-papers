module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao
   Xu, Shengze Cai, "Learning Provable Neural Network Observer for Uncertain Dynamical Systems",
   arXiv:2609.30819 (v2), https://arxiv.org/abs/2609.30819. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uncertain Dynamical Systems, Residual Neural Observers, and Lyapunov Objectives

Formalization of the dynamical-system setup, residual feedforward neural network observer
parameterization, LMI isolation matrices, error-state dynamics, quadratic Lyapunov upper bound,
and Stage I / Stage II optimization objectives from Sections 2–3 and Appendix B of
`arXiv:2609.30819v2` (*Learning Provable Neural Network Observer for Uncertain Dynamical Systems*
by Zhangyi Wang, Jiaxu Liu, Song Chen, Chao Xu, and Shengze Cai).

## Main declarations

- `ResidualNetwork`, `ResidualNetwork.layerOutput`, `ResidualNetwork.eval`,
  `ResidualNetwork.paramNormSq`: multi-layer residual neural network with linear shortcut
  `W^{[L+2]}` and activation `σ` (Appendix B).
- `ResidualNetwork.HiddenIdx`, `ResidualNetwork.preActivationStack`,
  `ResidualNetwork.activationStack`, `ResidualNetwork.isolationNpiX`,
  `ResidualNetwork.isolationNpiS`, `ResidualNetwork.isolationNxiX`,
  `ResidualNetwork.isolationNxiS`, `ResidualNetwork.lmiLiftPi`, `ResidualNetwork.lmiLiftXi`,
  `ResidualNetwork.lmiLiftPi_mulVec`, `ResidualNetwork.lmiLiftXi_mulVec`:
  exact block-matrix linear isolation of the residual network nonlinearity (Appendix B).
- `lipschitzWith_tanh`, `ResidualNetwork.lipschitzWith_eval`: global Lipschitz continuity of
  `Real.tanh` and of residual networks with Lipschitz activations.
- `UncertainPlant`, `ObserverConfig`, `errorStateMatrix`, `observerNonlinearity`,
  `observerErrorDynamics_eq`: uncertain plant, augmented observer, stretched-time error dynamics,
  and Lipschitz constant of the observer nonlinearity (Section 2).
- `quadLyapunov`, `lyapunovUpperBound`, `pointLyapunovLoss`, `lmiFineTuneLoss`:
  quadratic Lyapunov candidate `V(η) = ηᵀ P η`, computable upper bound `F_V(η, θ)`,
  point-guided loss `L_point(θ)`, and eigenvalue-penalty fine-tuning loss `L_LMI(θ)`.

## Source correspondence

- `main.tex`, Section `sec-pro` (Equations (1)–(3)),
  Section `sec-method` (Equations (6)–(8)), and Appendix `apd-observer-param`
  (Equations (15)–(21)).

## Formalization Notes

None in this module; see `Papers/arxiv-2609.30819/README.md` (`#formalization-notes`) for the
disturbance-and-margin conditions refining Remark 3 (`Θ_LMI ⊆ Θ_point`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_30819

/-! ### 1. Hyperbolic Tangent Regularity -/

/-- Hyperbolic tangent `Real.tanh` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := Real.lipschitzWith_tanh

/-! ### 2. Residual Feedforward Neural Network and LMI Isolation (Appendix B) -/

/-- Stage dimension `n_l` at `l : ℕ` (`l ≤ numHidden`) of an `L`-hidden-layer residual network. -/
def stageDimNat (inDim : ℕ) {numHidden : ℕ} (widths : Fin numHidden → ℕ) : ℕ → ℕ
  | 0 => inDim
  | l + 1 => if h : l < numHidden then widths ⟨l, h⟩ else 0

@[simp]
theorem stageDimNat_zero (inDim : ℕ) {numHidden : ℕ} (widths : Fin numHidden → ℕ) :
    stageDimNat inDim widths 0 = inDim := rfl

@[simp]
theorem stageDimNat_succ_of_lt (inDim : ℕ) {numHidden : ℕ} (widths : Fin numHidden → ℕ)
    {l : ℕ} (hl : l < numHidden) :
    stageDimNat inDim widths (l + 1) = widths ⟨l, hl⟩ := by simp [stageDimNat, hl]

private lemma stageDimNat_eq_of_eq (inDim : ℕ) {numHidden : ℕ} (widths : Fin numHidden → ℕ)
    {a b : ℕ} (hab : a = b) : stageDimNat inDim widths a = stageDimNat inDim widths b := by
  subst hab; rfl

/-- Total number of hidden neurons `n_σ = ∑_{l=1}^L n_l` across all hidden layers. -/
def hiddenTotal {numHidden : ℕ} (widths : Fin numHidden → ℕ) : ℕ :=
  ∑ l : Fin numHidden, widths l

/-- Definitional equality for `hiddenTotal`. -/
theorem hiddenTotal_def {numHidden : ℕ} (widths : Fin numHidden → ℕ) :
    hiddenTotal widths = ∑ l : Fin numHidden, widths l := rfl

/-- Residual feedforward neural network `π_θ(x) = W^{[L+1]} π_θ^{[L]}(x) + W^{[L+2]} x` with
`L = numHidden` hidden layers, hidden weights `W^{[1]}, …, W^{[L]}`, output weight `W^{[L+1]}`,
linear shortcut `W^{[L+2]}`, and scalar activation `σ`. -/
structure ResidualNetwork where
  /-- Input dimension `n_in`. -/
  inDim : ℕ
  /-- Output dimension `n_out`. -/
  outDim : ℕ
  /-- Number of hidden layers `L`. -/
  numHidden : ℕ
  /-- Width `n_l` of each hidden layer `l ∈ {0, …, L - 1}`. -/
  widths : Fin numHidden → ℕ
  /-- Hidden layer weight matrices `W^{[l+1]} ∈ ℝ^{n_{l+1} × n_l}`. -/
  hiddenWeights :
    ∀ l : Fin numHidden, Matrix (Fin (widths l)) (Fin (stageDimNat inDim widths l.val)) ℝ
  /-- Output layer weight matrix `W^{[L+1]} ∈ ℝ^{n_out × n_L}`. -/
  outputWeight :
    Matrix (Fin outDim) (Fin (stageDimNat inDim widths numHidden)) ℝ
  /-- Direct linear shortcut matrix `W^{[L+2]} ∈ ℝ^{n_out × n_in}`. -/
  shortcutWeight : Matrix (Fin outDim) (Fin inDim) ℝ
  /-- Elementwise hidden activation function `σ`. -/
  activation : ℝ → ℝ

namespace ResidualNetwork

/-- Recursive layer-wise activation vector `π_θ^{[l]}(x)` indexed by `l : ℕ` (`l ≤ numHidden`). -/
noncomputable def layerOutputNat (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    ∀ l : ℕ, EuclideanSpace ℝ (Fin (stageDimNat net.inDim net.widths l))
  | 0 => x
  | l + 1 =>
    if h : l < net.numHidden then
      let l' : Fin net.numHidden := ⟨l, h⟩
      let prev : EuclideanSpace ℝ (Fin (stageDimNat net.inDim net.widths l)) :=
        layerOutputNat net x l
      let post : EuclideanSpace ℝ (Fin (net.widths l')) :=
        (EuclideanSpace.equiv (Fin (net.widths l')) ℝ).symm fun i ↦
          net.activation ((net.hiddenWeights l' *ᵥ prev.ofLp) i)
      (EuclideanSpace.equiv (Fin (stageDimNat net.inDim net.widths (l + 1))) ℝ).symm
        (fun i ↦ post.ofLp (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths h) i))
    else 0

@[simp]
theorem layerOutputNat_zero (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.layerOutputNat x 0 = x := rfl

@[simp]
theorem layerOutputNat_succ_apply (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim))
    (l : Fin net.numHidden) (i : Fin (net.widths l)) :
    (net.layerOutputNat x (l.val + 1)).ofLp
        (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths l.isLt).symm i) =
      net.activation ((net.hiddenWeights l *ᵥ (net.layerOutputNat x l.val).ofLp) i) := by
  simp [layerOutputNat, l.isLt]

/-- Layer-wise activation vector `π_θ^{[l]}(x)` for `l : Fin (net.numHidden + 1)`. -/
noncomputable def layerOutput (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim))
    (l : Fin (net.numHidden + 1)) :
    EuclideanSpace ℝ (Fin (stageDimNat net.inDim net.widths l.val)) :=
  net.layerOutputNat x l.val

/-- Forward evaluation `π_θ(x) = W^{[L+1]} π_θ^{[L]}(x) + W^{[L+2]} x` of a residual network. -/
noncomputable def eval (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim)) :
    EuclideanSpace ℝ (Fin net.outDim) :=
  (EuclideanSpace.equiv (Fin net.outDim) ℝ).symm
    (net.outputWeight *ᵥ (net.layerOutputNat x net.numHidden).ofLp +
      net.shortcutWeight *ᵥ x.ofLp)

/-- Definitional equality for `ResidualNetwork.eval`. -/
theorem eval_def (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.eval x =
      (EuclideanSpace.equiv (Fin net.outDim) ℝ).symm
        (net.outputWeight *ᵥ (net.layerOutputNat x net.numHidden).ofLp +
          net.shortcutWeight *ᵥ x.ofLp) := rfl

@[simp]
theorem eval_apply (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim))
    (i : Fin net.outDim) :
    (net.eval x).ofLp i =
      (net.outputWeight *ᵥ (net.layerOutputNat x net.numHidden).ofLp) i +
        (net.shortcutWeight *ᵥ x.ofLp) i := rfl

/-- Squared Frobenius norm `‖θ‖_F^2` of all weight matrices in a `ResidualNetwork`. -/
def paramNormSq (net : ResidualNetwork) : ℝ :=
  (∑ l : Fin net.numHidden, ∑ i : Fin (net.widths l),
    ∑ j : Fin (stageDimNat net.inDim net.widths l.val), (net.hiddenWeights l i j) ^ 2) +
  (∑ i : Fin net.outDim, ∑ j : Fin (stageDimNat net.inDim net.widths net.numHidden),
    (net.outputWeight i j) ^ 2) +
  (∑ i : Fin net.outDim, ∑ j : Fin net.inDim, (net.shortcutWeight i j) ^ 2)

/-- Definitional equality for `ResidualNetwork.paramNormSq`. -/
theorem paramNormSq_def (net : ResidualNetwork) :
    net.paramNormSq =
      (∑ l : Fin net.numHidden, ∑ i : Fin (net.widths l),
        ∑ j : Fin (stageDimNat net.inDim net.widths l.val), (net.hiddenWeights l i j) ^ 2) +
      (∑ i : Fin net.outDim, ∑ j : Fin (stageDimNat net.inDim net.widths net.numHidden),
        (net.outputWeight i j) ^ 2) +
      (∑ i : Fin net.outDim, ∑ j : Fin net.inDim, (net.shortcutWeight i j) ^ 2) := rfl

/-- Squared Frobenius norm of network weights is always nonnegative. -/
theorem paramNormSq_nonneg (net : ResidualNetwork) : 0 ≤ net.paramNormSq := by
  rw [paramNormSq_def]
  positivity

/-- Index type `(l : Fin net.numHidden) × Fin (net.widths l)` for stacked hidden neurons. -/
abbrev HiddenIdx (net : ResidualNetwork) : Type :=
  (l : Fin net.numHidden) × Fin (net.widths l)

/-- Cardinality of `net.HiddenIdx` equals `hiddenTotal net.widths`. -/
theorem card_hiddenIdx (net : ResidualNetwork) :
    Fintype.card net.HiddenIdx = hiddenTotal net.widths := by
  simp [HiddenIdx, hiddenTotal]

/-- Stacked pre-activation vector `ξ_σ(x)` across all hidden layers. -/
noncomputable def preActivationStack (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    EuclideanSpace ℝ net.HiddenIdx :=
  (EuclideanSpace.equiv net.HiddenIdx ℝ).symm fun p ↦
    (net.hiddenWeights p.1 *ᵥ (net.layerOutputNat x p.1.val).ofLp) p.2

/-- Stacked post-activation vector `s_σ(x)` across all hidden layers. -/
noncomputable def activationStack (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    EuclideanSpace ℝ net.HiddenIdx :=
  (EuclideanSpace.equiv net.HiddenIdx ℝ).symm fun p ↦
    (net.layerOutputNat x (p.1.val + 1)).ofLp
      (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths p.1.isLt).symm p.2)

@[simp]
theorem preActivationStack_apply (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) (p : net.HiddenIdx) :
    (net.preActivationStack x).ofLp p =
      (net.hiddenWeights p.1 *ᵥ (net.layerOutputNat x p.1.val).ofLp) p.2 := rfl

@[simp]
theorem activationStack_apply (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) (p : net.HiddenIdx) :
    (net.activationStack x).ofLp p =
      (net.layerOutputNat x (p.1.val + 1)).ofLp
        (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths p.1.isLt).symm p.2) := rfl

/-- Every entry of `s_σ(x)` equals `σ` applied to the corresponding entry of `ξ_σ(x)`. -/
theorem activationStack_eq_activation_preActivationStack (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) (p : net.HiddenIdx) :
    (net.activationStack x).ofLp p = net.activation ((net.preActivationStack x).ofLp p) := by
  simp

/-- Isolation matrix `N_{π x} = W^{[L+2]}` mapping `x` to the shortcut part of `π_θ(x)`. -/
def isolationNpiX (net : ResidualNetwork) : Matrix (Fin net.outDim) (Fin net.inDim) ℝ :=
  net.shortcutWeight

/-- Isolation matrix `N_{π s} = [O ⋯ O W^{[L+1]}]` extracting `W^{[L+1]} π_θ^{[L]}(x)` from
`s_σ(x)`. -/
def isolationNpiS (net : ResidualNetwork) :
    Matrix (Fin net.outDim) net.HiddenIdx ℝ :=
  Matrix.of fun r p ↦
    if h : p.1.val + 1 = net.numHidden then
      net.outputWeight r (Fin.cast (by
        have hs : stageDimNat net.inDim net.widths net.numHidden = net.widths p.1 :=
          (stageDimNat_eq_of_eq net.inDim net.widths h).symm.trans
            (stageDimNat_succ_of_lt net.inDim net.widths p.1.isLt)
        exact hs.symm) p.2)
    else 0

/-- Isolation matrix `N_{ξ x} = [(W^{[1]})ᵀ O ⋯ O]ᵀ` mapping `x` to `W^{[1]} x`. -/
def isolationNxiX (net : ResidualNetwork) :
    Matrix net.HiddenIdx (Fin net.inDim) ℝ :=
  Matrix.of fun p c ↦
    if h : p.1.val = 0 then
      net.hiddenWeights p.1 p.2 (Fin.cast (by rw [h, stageDimNat_zero]) c)
    else 0

/-- Block lower-shift matrix `N_{ξ s}` whose `(l, l - 1)` block is `W^{[l]}` for `l ≥ 2`. -/
def isolationNxiS (net : ResidualNetwork) :
    Matrix net.HiddenIdx net.HiddenIdx ℝ :=
  Matrix.of fun p₁ p₂ ↦
    if h : p₁.1.val = p₂.1.val + 1 then
      net.hiddenWeights p₁.1 p₁.2 (Fin.cast (by
        have hs : stageDimNat net.inDim net.widths p₁.1.val = net.widths p₂.1 :=
          (stageDimNat_eq_of_eq net.inDim net.widths h).trans
            (stageDimNat_succ_of_lt net.inDim net.widths p₂.1.isLt)
        exact hs.symm) p₂.2)
    else 0

/-- Upper LMI lifting matrix `R̂_π(θ) = [[I, O], [N_{π x}, N_{π s}]]`. -/
def lmiLiftPi (net : ResidualNetwork) :
    Matrix (Fin net.inDim ⊕ Fin net.outDim) (Fin net.inDim ⊕ net.HiddenIdx) ℝ :=
  Matrix.fromBlocks 1 0 net.isolationNpiX net.isolationNpiS

/-- Lower LMI lifting matrix `R̂_ξ(θ) = [[N_{ξ x}, N_{ξ s}], [O, I]]`. -/
def lmiLiftXi (net : ResidualNetwork) :
    Matrix (net.HiddenIdx ⊕ net.HiddenIdx) (Fin net.inDim ⊕ net.HiddenIdx) ℝ :=
  Matrix.fromBlocks net.isolationNxiX net.isolationNxiS 0 1

private lemma layerOutputNat_cast_eq (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) {a b : ℕ} (hab : a = b)
    (i : Fin (stageDimNat net.inDim net.widths a)) :
    (net.layerOutputNat x a).ofLp i =
      (net.layerOutputNat x b).ofLp (Fin.cast (by rw [hab]) i) := by
  subst hab
  rfl

/-- Linear isolation identity for the network output (`N_{π x} x + N_{π s} s_σ(x) = π_θ(x)`)
whenever the network has at least one hidden layer (`0 < net.numHidden`). -/
theorem isolation_eval_eq (net : ResidualNetwork) (hL : 0 < net.numHidden)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.isolationNpiX *ᵥ x.ofLp + net.isolationNpiS *ᵥ (net.activationStack x).ofLp =
      (net.eval x).ofLp := by
  ext r
  simp only [Pi.add_apply, eval_apply, isolationNpiX]
  rw [add_comm]
  congr 1
  simp only [Matrix.mulVec, dotProduct, isolationNpiS, Matrix.of_apply, Fintype.sum_sigma]
  let lLast : Fin net.numHidden := ⟨net.numHidden - 1, Nat.sub_lt hL Nat.one_pos⟩
  have hlLast_val : lLast.val + 1 = net.numHidden := Nat.sub_add_cancel hL
  rw [Finset.sum_eq_single lLast]
  · simp only [hlLast_val, ↓reduceDIte, activationStack_apply]
    have hdim : net.widths lLast = stageDimNat net.inDim net.widths net.numHidden :=
      (stageDimNat_succ_of_lt net.inDim net.widths lLast.isLt).symm.trans
        (stageDimNat_eq_of_eq net.inDim net.widths hlLast_val)
    refine Finset.sum_bij' (fun j _ ↦ Fin.cast hdim j) (fun k _ ↦ Fin.cast hdim.symm k)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun j _ ↦ ?_
    have hw : net.outputWeight r (Fin.cast (by
        have hs : stageDimNat net.inDim net.widths net.numHidden = net.widths lLast :=
          (stageDimNat_eq_of_eq net.inDim net.widths hlLast_val).symm.trans
            (stageDimNat_succ_of_lt net.inDim net.widths lLast.isLt)
        exact hs.symm) j) = net.outputWeight r (Fin.cast hdim j) := by
      congr 1
    have hv : (net.layerOutputNat x (lLast.val + 1)).ofLp
        (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths lLast.isLt).symm j) =
        (net.layerOutputNat x net.numHidden).ofLp (Fin.cast hdim j) :=
      layerOutputNat_cast_eq net x hlLast_val _
    rw [hw, hv]
  · intro l _ hl
    have hne : l.val + 1 ≠ net.numHidden := fun heq ↦ hl (Fin.ext (by omega))
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ lLast) hmem

/-- Linear isolation identity for the stacked pre-activations:
`N_{ξ x} x + N_{ξ s} s_σ(x) = ξ_σ(x)`. -/
theorem isolation_preActivation_eq (net : ResidualNetwork)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.isolationNxiX *ᵥ x.ofLp + net.isolationNxiS *ᵥ (net.activationStack x).ofLp =
      (net.preActivationStack x).ofLp := by
  ext ⟨l, i⟩
  simp only [Pi.add_apply, preActivationStack_apply]
  rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
  · have hxiX : (net.isolationNxiX *ᵥ x.ofLp) ⟨l, i⟩ =
        (net.hiddenWeights l *ᵥ (net.layerOutputNat x l.val).ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, isolationNxiX, Matrix.of_apply, hl0, ↓reduceDIte]
      have hdim : net.inDim = stageDimNat net.inDim net.widths l.val := by
        rw [hl0, stageDimNat_zero]
      refine Finset.sum_bij' (fun c _ ↦ Fin.cast hdim c) (fun k _ ↦ Fin.cast hdim.symm k)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun c _ ↦ ?_
      have hw : net.hiddenWeights l i (Fin.cast (by rw [hl0, stageDimNat_zero]) c) =
          net.hiddenWeights l i (Fin.cast hdim c) := by
        congr 1
      have hv : x.ofLp c = (net.layerOutputNat x l.val).ofLp (Fin.cast hdim c) :=
        layerOutputNat_cast_eq net x hl0.symm c
      rw [hw, hv]
    have hxiS : (net.isolationNxiS *ᵥ (net.activationStack x).ofLp) ⟨l, i⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ⟨l₂, j⟩ _ ↦ ?_
      have hne : l.val ≠ l₂.val + 1 := by omega
      simp [isolationNxiS, hne]
    rw [hxiX, hxiS, add_zero]
  · have hxiX : (net.isolationNxiX *ᵥ x.ofLp) ⟨l, i⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [isolationNxiX, hlpos.ne']
    have hxiS : (net.isolationNxiS *ᵥ (net.activationStack x).ofLp) ⟨l, i⟩ =
        (net.hiddenWeights l *ᵥ (net.layerOutputNat x l.val).ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, isolationNxiS, Matrix.of_apply, Fintype.sum_sigma]
      let lPrev : Fin net.numHidden :=
        ⟨l.val - 1, Nat.lt_trans (Nat.sub_lt hlpos Nat.one_pos) l.isLt⟩
      have hlPrev_val : l.val = lPrev.val + 1 := (Nat.sub_add_cancel hlpos).symm
      rw [Finset.sum_eq_single lPrev]
      · simp only [hlPrev_val, ↓reduceDIte, activationStack_apply]
        have hdim : net.widths lPrev = stageDimNat net.inDim net.widths l.val :=
          (stageDimNat_succ_of_lt net.inDim net.widths lPrev.isLt).symm.trans
            (stageDimNat_eq_of_eq net.inDim net.widths hlPrev_val.symm)
        refine Finset.sum_bij' (fun j _ ↦ Fin.cast hdim j) (fun k _ ↦ Fin.cast hdim.symm k)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun j _ ↦ ?_
        have hw : net.hiddenWeights l i (Fin.cast (by
            have hs : stageDimNat net.inDim net.widths l.val = net.widths lPrev :=
              (stageDimNat_eq_of_eq net.inDim net.widths hlPrev_val).trans
                (stageDimNat_succ_of_lt net.inDim net.widths lPrev.isLt)
            exact hs.symm) j) = net.hiddenWeights l i (Fin.cast hdim j) := by
          congr 1
        have hv : (net.layerOutputNat x (lPrev.val + 1)).ofLp
            (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths lPrev.isLt).symm j) =
            (net.layerOutputNat x l.val).ofLp (Fin.cast hdim j) :=
          layerOutputNat_cast_eq net x hlPrev_val.symm _
        rw [hw, hv]
      · intro l₂ _ hl₂
        have hne : l.val ≠ l₂.val + 1 := fun heq ↦ hl₂ (Fin.ext (by omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ lPrev) hmem
    rw [hxiX, hxiS, zero_add]

/-- Action of `R̂_π(θ)` on `[x, s_σ(x)]ᵀ` produces `[x, π_θ(x)]ᵀ` when `0 < net.numHidden`. -/
theorem lmiLiftPi_mulVec (net : ResidualNetwork) (hL : 0 < net.numHidden)
    (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.lmiLiftPi *ᵥ Sum.elim x.ofLp (net.activationStack x).ofLp =
      Sum.elim x.ofLp (net.eval x).ofLp := by
  simp only [lmiLiftPi, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr, isolation_eval_eq net hL x]

/-- Action of `R̂_ξ(θ)` on `[x, s_σ(x)]ᵀ` produces `[ξ_σ(x), s_σ(x)]ᵀ`. -/
theorem lmiLiftXi_mulVec (net : ResidualNetwork) (x : EuclideanSpace ℝ (Fin net.inDim)) :
    net.lmiLiftXi *ᵥ Sum.elim x.ofLp (net.activationStack x).ofLp =
      Sum.elim (net.preActivationStack x).ofLp (net.activationStack x).ofLp := by
  simp only [lmiLiftXi, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, isolation_preActivation_eq net x]

/-- Recursive Lipschitz constant bound for stage `l : ℕ` of `net` under `K`-Lipschitz activation. -/
noncomputable def layerLipschitzNat (net : ResidualNetwork) (K : NNReal) : ℕ → NNReal
  | 0 => 1
  | l + 1 =>
    if h : l < net.numHidden then
      K * ‖net.hiddenWeights ⟨l, h⟩‖₊ * layerLipschitzNat net K l
    else 0

/-- Global Lipschitz constant bound for `net.eval` under `K`-Lipschitz activation. -/
noncomputable def evalLipschitz (net : ResidualNetwork) (K : NNReal) : NNReal :=
  ‖net.outputWeight‖₊ * net.layerLipschitzNat K net.numHidden + ‖net.shortcutWeight‖₊

private lemma lipschitzWith_comp_activation {n : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) :
    LipschitzWith K (fun v : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ σ (v.ofLp i)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin n, ‖σ (u.ofLp i) - σ (v.ofLp i)‖ ^ 2 ≤
      ((K : ℝ) * ‖u.ofLp i - v.ofLp i‖) ^ 2 := fun i ↦ by
    have h1 : ‖σ (u.ofLp i) - σ (v.ofLp i)‖ ≤ (K : ℝ) * ‖u.ofLp i - v.ofLp i‖ :=
      hσ.norm_sub_le (u.ofLp i) (v.ofLp i)
    exact sq_le_sq' (by linarith [norm_nonneg (σ (u.ofLp i) - σ (v.ofLp i))]) h1
  calc √(∑ i : Fin n, ‖σ (u.ofLp i) - σ (v.ofLp i)‖ ^ 2)
      ≤ √(∑ i : Fin n, ((K : ℝ) * ‖u.ofLp i - v.ofLp i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = √((K : ℝ) ^ 2 * ∑ i : Fin n, ‖u.ofLp i - v.ofLp i‖ ^ 2) := by
        congr 1; simp_rw [mul_pow, Finset.mul_sum]
    _ = (K : ℝ) * √(∑ i : Fin n, ‖u.ofLp i - v.ofLp i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K.coe_nonneg]

private lemma lipschitzWith_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith ‖M‖₊ (fun v : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v.ofLp)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  have hsub : (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ u.ofLp) -
      (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v.ofLp) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ (u - v).ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [hsub]
  simpa [coe_nnNorm] using M.l2_opNorm_mulVec (u - v)

/-- Every intermediate layer `net.layerOutputNat · l` is globally Lipschitz when `net.activation`
is Lipschitz. -/
theorem lipschitzWith_layerOutputNat (net : ResidualNetwork) {K : NNReal}
    (hact : LipschitzWith K net.activation) :
    ∀ l : ℕ, LipschitzWith (net.layerLipschitzNat K l) (fun x ↦ net.layerOutputNat x l)
  | 0 => by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    simp only [layerOutputNat, layerLipschitzNat, NNReal.coe_one, one_mul]
    exact le_rfl
  | l + 1 => by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    by_cases h : l < net.numHidden
    · let l' : Fin net.numHidden := ⟨l, h⟩
      have ih := (lipschitzWith_layerOutputNat net hact l).norm_sub_le x y
      have hcomp := ((lipschitzWith_comp_activation hact).comp
        (lipschitzWith_mulVec (net.hiddenWeights l'))).norm_sub_le
          (net.layerOutputNat x l) (net.layerOutputNat y l)
      have hcast : ∀ z : EuclideanSpace ℝ (Fin (net.widths l')),
          ‖(EuclideanSpace.equiv (Fin (stageDimNat net.inDim net.widths (l + 1))) ℝ).symm
            (fun i ↦ z.ofLp (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths h) i))‖ =
          ‖z‖ := fun z ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        let eCast : Fin (stageDimNat net.inDim net.widths (l + 1)) ≃ Fin (net.widths l') :=
          ⟨fun i ↦ Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths h) i,
           fun i ↦ Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths h).symm i,
           fun i ↦ Fin.ext rfl, fun i ↦ Fin.ext rfl⟩
        rw [← Equiv.sum_comp eCast.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [eCast]
      have hdiff : net.layerOutputNat x (l + 1) - net.layerOutputNat y (l + 1) =
          (EuclideanSpace.equiv (Fin (stageDimNat net.inDim net.widths (l + 1))) ℝ).symm
            (fun i ↦ (((EuclideanSpace.equiv (Fin (net.widths l')) ℝ).symm fun j ↦
              net.activation ((net.hiddenWeights l' *ᵥ (net.layerOutputNat x l).ofLp) j)) -
              ((EuclideanSpace.equiv (Fin (net.widths l')) ℝ).symm fun j ↦
              net.activation ((net.hiddenWeights l' *ᵥ (net.layerOutputNat y l).ofLp) j))).ofLp
                (Fin.cast (stageDimNat_succ_of_lt net.inDim net.widths h) i)) := by
        ext i; simp [layerOutputNat, h, l']
      rw [hdiff, hcast]
      have hmul : ((net.layerLipschitzNat K (l + 1) : NNReal) : ℝ) * ‖x - y‖ =
          ((K * ‖net.hiddenWeights l'‖₊ : NNReal) : ℝ) *
            (((net.layerLipschitzNat K l : NNReal) : ℝ) * ‖x - y‖) := by
        simp [layerLipschitzNat, h, l', mul_assoc]
      rw [hmul]
      exact hcomp.trans (mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg _))
    · simp [layerOutputNat, layerLipschitzNat, h]

/-- A residual network `net.eval` is globally Lipschitz whenever its activation `net.activation`
is Lipschitz. -/
theorem lipschitzWith_eval (net : ResidualNetwork) {K : NNReal}
    (hact : LipschitzWith K net.activation) :
    LipschitzWith (net.evalLipschitz K) net.eval := by
  have h1 := (lipschitzWith_mulVec net.outputWeight).comp
    (net.lipschitzWith_layerOutputNat hact net.numHidden)
  have h2 := lipschitzWith_mulVec net.shortcutWeight
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h1' := h1.norm_sub_le x y
  have h2' := h2.norm_sub_le x y
  have hadd : net.eval x - net.eval y =
      ((EuclideanSpace.equiv (Fin net.outDim) ℝ).symm
        (net.outputWeight *ᵥ (net.layerOutputNat x net.numHidden).ofLp) -
       (EuclideanSpace.equiv (Fin net.outDim) ℝ).symm
        (net.outputWeight *ᵥ (net.layerOutputNat y net.numHidden).ofLp)) +
      ((EuclideanSpace.equiv (Fin net.outDim) ℝ).symm (net.shortcutWeight *ᵥ x.ofLp) -
       (EuclideanSpace.equiv (Fin net.outDim) ℝ).symm (net.shortcutWeight *ᵥ y.ofLp)) := by
    ext i; simp [eval]; ring
  rw [hadd]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖net.outputWeight‖₊ : ℝ) * (net.layerLipschitzNat K net.numHidden : ℝ) * ‖x - y‖ +
          (‖net.shortcutWeight‖₊ : ℝ) * ‖x - y‖ := by
        simpa [mul_assoc] using add_le_add h1' h2'
    _ = ((net.evalLipschitz K : NNReal) : ℝ) * ‖x - y‖ := by
        simp [evalLipschitz]; ring

end ResidualNetwork

/-! ### 3. Uncertain Dynamical System, Observer, and Error Dynamics (Section 2) -/

/-- Known linear matrices `(A, B, C, B_ω)` of the uncertain dynamical system
`ẋ = A x + B u + B_ω K(x, d, t)`, `y = C x`. -/
@[ext]
structure UncertainPlant (nIn nU nOut nDist : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n_in × n_in}`. -/
  A : Matrix (Fin nIn) (Fin nIn) ℝ
  /-- Control input matrix `B ∈ ℝ^{n_in × n_u}`. -/
  B : Matrix (Fin nIn) (Fin nU) ℝ
  /-- Measurement output matrix `C ∈ ℝ^{n_out × n_in}`. -/
  C : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Disturbance input matrix `B_ω ∈ ℝ^{n_in × n_ω}`. -/
  Bω : Matrix (Fin nIn) (Fin nDist) ℝ

/-- Augmented neural network observer configuration specifying the plant, gain parameter `ε > 0`,
state-correction subnetwork `π_{θ_1}`, and disturbance-estimation subnetwork `π_{θ_2}`. -/
@[ext]
structure ObserverConfig (nIn nU nOut nDist : ℕ) where
  /-- Nominal plant matrices. -/
  plant : UncertainPlant nIn nU nOut nDist
  /-- High-gain observer scaling factor `ε > 0`. -/
  eps : ℝ
  /-- State feedback neural subnetwork `π_{θ_1} : ℝ^{n_out} → ℝ^{n_in}`. -/
  stateNet : ResidualNetwork
  /-- Disturbance feedback neural subnetwork `π_{θ_2} : ℝ^{n_out} → ℝ^{n_ω}`. -/
  distNet : ResidualNetwork
  /-- Input dimension compatibility for `π_{θ_1}`. -/
  stateNet_in : stateNet.inDim = nOut
  /-- Output dimension compatibility for `π_{θ_1}`. -/
  stateNet_out : stateNet.outDim = nIn
  /-- Input dimension compatibility for `π_{θ_2}`. -/
  distNet_in : distNet.inDim = nOut
  /-- Output dimension compatibility for `π_{θ_2}`. -/
  distNet_out : distNet.outDim = nDist

/-- Scaled augmented error matrix `A_ε = [[ε A, B_ω], [O, O]]`. -/
def errorStateMatrix {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ :=
  Matrix.fromBlocks (obs.eps • obs.plant.A) obs.plant.Bω 0 0

/-- Definitional equality for `errorStateMatrix`. -/
theorem errorStateMatrix_def {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    errorStateMatrix obs = Matrix.fromBlocks (obs.eps • obs.plant.A) obs.plant.Bω 0 0 := rfl

/-- Observer neural nonlinearity `ν(η, θ) = [π_{θ_1}(C η_1), π_{θ_2}(C η_1)]ᵀ` on the
augmented error state `η = (η_1, η_2)`. -/
noncomputable def observerNonlinearity {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) :=
  let yErr : EuclideanSpace ℝ (Fin nOut) :=
    (EuclideanSpace.equiv (Fin nOut) ℝ).symm (obs.plant.C *ᵥ (fun i ↦ η.ofLp (Sum.inl i)))
  let v1 := obs.stateNet.eval ((EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
    (fun k ↦ yErr.ofLp (Fin.cast obs.stateNet_in k)))
  let v2 := obs.distNet.eval ((EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
    (fun k ↦ yErr.ofLp (Fin.cast obs.distNet_in k)))
  (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
    (Sum.elim (fun i ↦ v1.ofLp (Fin.cast obs.stateNet_out.symm i))
      (fun j ↦ v2.ofLp (Fin.cast obs.distNet_out.symm j)))

@[simp]
theorem observerNonlinearity_inl {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (i : Fin nIn) :
    (observerNonlinearity obs η).ofLp (Sum.inl i) =
      (obs.stateNet.eval ((EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
        (fun k ↦ (obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r)))
          (Fin.cast obs.stateNet_in k)))).ofLp
        (Fin.cast obs.stateNet_out.symm i) := rfl

@[simp]
theorem observerNonlinearity_inr {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (j : Fin nDist) :
    (observerNonlinearity obs η).ofLp (Sum.inr j) =
      (obs.distNet.eval ((EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
        (fun k ↦ (obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r)))
          (Fin.cast obs.distNet_in k)))).ofLp
        (Fin.cast obs.distNet_out.symm j) := rfl

/-- Total squared parameter norm `‖θ‖² = ‖θ_1‖_F^2 + ‖θ_2‖_F^2` of the observer subnetworks. -/
def observerParamNormSq {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) : ℝ :=
  obs.stateNet.paramNormSq + obs.distNet.paramNormSq

private lemma ofLp_euclideanEquiv_symm {κ : Type*} (f : κ → ℝ) :
    ((EuclideanSpace.equiv κ ℝ).symm f).ofLp = f := rfl

/-- Exact stretched-time error-dynamics derivation (`τ = t / ε`): if `x(t)` satisfies the
uncertain plant ODE (1) and `(x̂_1(t), x̂_2(t))` satisfies the neural observer ODE (2), then
`η(τ) = (ε⁻¹ (x(ε τ) - x̂_1(ε τ)), K(ε τ) - x̂_2(ε τ))` satisfies
`dη/dτ = A_ε η(τ) - ν(η(τ), θ) + ε w(τ)` with `w(τ) = (0, K̇(ε τ))`. -/
theorem observerErrorDynamics_eq {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : obs.eps ≠ 0)
    {x xHat1 : ℝ → EuclideanSpace ℝ (Fin nIn)}
    {disturbance distDot xHat2 : ℝ → EuclideanSpace ℝ (Fin nDist)}
    {u : ℝ → EuclideanSpace ℝ (Fin nU)} {τ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ (x t).ofLp i)
      ((obs.plant.A *ᵥ (x (obs.eps * τ)).ofLp +
        obs.plant.B *ᵥ (u (obs.eps * τ)).ofLp +
        obs.plant.Bω *ᵥ (disturbance (obs.eps * τ)).ofLp) i) (obs.eps * τ))
    (hxHat1 : ∀ i, HasDerivAt (fun t ↦ (xHat1 t).ofLp i)
      ((obs.plant.A *ᵥ (xHat1 (obs.eps * τ)).ofLp +
        obs.plant.B *ᵥ (u (obs.eps * τ)).ofLp +
        obs.plant.Bω *ᵥ (xHat2 (obs.eps * τ)).ofLp) i +
        (obs.stateNet.eval ((EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
          (fun k ↦ (obs.eps⁻¹ • (obs.plant.C *ᵥ (x (obs.eps * τ)).ofLp -
            obs.plant.C *ᵥ (xHat1 (obs.eps * τ)).ofLp))
            (Fin.cast obs.stateNet_in k)))).ofLp
          (Fin.cast obs.stateNet_out.symm i)) (obs.eps * τ))
    (hxHat2 : ∀ j, HasDerivAt (fun t ↦ (xHat2 t).ofLp j)
      (obs.eps⁻¹ * (obs.distNet.eval ((EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
        (fun k ↦ (obs.eps⁻¹ • (obs.plant.C *ᵥ (x (obs.eps * τ)).ofLp -
          obs.plant.C *ᵥ (xHat1 (obs.eps * τ)).ofLp))
          (Fin.cast obs.distNet_in k)))).ofLp
        (Fin.cast obs.distNet_out.symm j)) (obs.eps * τ))
    (hdist : ∀ j, HasDerivAt (fun t ↦ (disturbance t).ofLp j)
      ((distDot (obs.eps * τ)).ofLp j) (obs.eps * τ)) :
    let η : ℝ → EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) := fun s ↦
      (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (Sum.elim (fun i ↦ obs.eps⁻¹ * ((x (obs.eps * s)).ofLp i - (xHat1 (obs.eps * s)).ofLp i))
          (fun j ↦ (disturbance (obs.eps * s)).ofLp j - (xHat2 (obs.eps * s)).ofLp j))
    let w : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) :=
      (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (Sum.elim 0 (fun j ↦ (distDot (obs.eps * τ)).ofLp j))
    HasDerivAt η
      ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (errorStateMatrix obs *ᵥ (η τ).ofLp) -
        observerNonlinearity obs (η τ) + obs.eps • w) τ := by
  intro η w
  have hpi : HasDerivAt (fun s idx ↦ (η s).ofLp idx)
      (fun idx ↦ ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (errorStateMatrix obs *ᵥ (η τ).ofLp) -
        observerNonlinearity obs (η τ) + obs.eps • w).ofLp idx) τ := by
    rw [hasDerivAt_pi]
    intro idx
    have hlin : HasDerivAt (fun s : ℝ ↦ obs.eps * s) obs.eps τ := by
      simpa using (hasDerivAt_id τ).const_mul obs.eps
    rcases idx with i | j
    · have hdiff := ((hx i).comp τ hlin).sub ((hxHat1 i).comp τ hlin)
      have hscaled := hdiff.const_mul obs.eps⁻¹
      refine hscaled.congr_deriv ?_
      simp only [η, w, errorStateMatrix, observerNonlinearity,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofLp_euclideanEquiv_symm,
        Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.smul_mulVec, Pi.zero_apply, mul_zero, add_zero]
      have hd1 : (fun r ↦ obs.eps⁻¹ * ((x (obs.eps * τ)).ofLp r - (xHat1 (obs.eps * τ)).ofLp r)) =
          obs.eps⁻¹ • ((x (obs.eps * τ)).ofLp - (xHat1 (obs.eps * τ)).ofLp) := rfl
      have hd2 : (fun r ↦ (disturbance (obs.eps * τ)).ofLp r - (xHat2 (obs.eps * τ)).ofLp r) =
          (disturbance (obs.eps * τ)).ofLp - (xHat2 (obs.eps * τ)).ofLp := rfl
      rw [hd1, hd2, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, smul_smul, mul_inv_cancel₀ heps, one_smul]
      simp only [Pi.add_apply, Pi.sub_apply]
      field_simp [heps]
      ring
    · have hdiff := ((hdist j).comp τ hlin).sub ((hxHat2 j).comp τ hlin)
      refine hdiff.congr_deriv ?_
      simp only [η, w, errorStateMatrix, observerNonlinearity,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofLp_euclideanEquiv_symm,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_inr, Sum.elim_inl, add_zero,
        Pi.zero_apply, zero_sub]
      have hd1 : (fun i ↦ obs.eps⁻¹ * ((x (obs.eps * τ)).ofLp i - (xHat1 (obs.eps * τ)).ofLp i)) =
          obs.eps⁻¹ • ((x (obs.eps * τ)).ofLp - (xHat1 (obs.eps * τ)).ofLp) := rfl
      rw [hd1, Matrix.mulVec_smul, Matrix.mulVec_sub]
      field_simp [heps]
      ring
  have hcomp := (PiLp.hasFDerivAt_toLp 2 (fun idx ↦ (η τ).ofLp idx)).comp_hasDerivAt τ hpi
  convert hcomp using 1 <;> rfl

private lemma norm_cast_mulVec_proj_sub_le {nIn nOut nDist d : ℕ}
    (C : Matrix (Fin nOut) (Fin nIn) ℝ) (hd : d = nOut)
    (η₁ η₂ : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    let proj1 : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) → EuclideanSpace ℝ (Fin nIn) :=
      fun η ↦ (EuclideanSpace.equiv (Fin nIn) ℝ).symm (fun i ↦ η.ofLp (Sum.inl i))
    let y1 : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun k ↦ (C *ᵥ (proj1 η₁).ofLp) (Fin.cast hd k))
    let y2 : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun k ↦ (C *ᵥ (proj1 η₂).ofLp) (Fin.cast hd k))
    ‖y1 - y2‖ ≤ ‖C‖ * ‖η₁ - η₂‖ := by
  intro proj1 y1 y2
  have hproj1 : ‖proj1 η₁ - proj1 η₂‖ ≤ ‖η₁ - η₂‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_sum_type]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ le_rfl)
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have heq : ‖y1 - y2‖ = ‖(EuclideanSpace.equiv (Fin nOut) ℝ).symm
      (C *ᵥ (proj1 η₁ - proj1 η₂).ofLp)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let eCast : Fin d ≃ Fin nOut :=
      ⟨fun k ↦ Fin.cast hd k, fun k ↦ Fin.cast hd.symm k,
        fun k ↦ Fin.ext rfl, fun k ↦ Fin.ext rfl⟩
    rw [← Equiv.sum_comp eCast.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [y1, y2, eCast, Matrix.mulVec_sub]
  rw [heq]
  exact (C.l2_opNorm_mulVec (proj1 η₁ - proj1 η₂)).trans
    (mul_le_mul_of_nonneg_left hproj1 (norm_nonneg _))

/-- The observer nonlinearity `ν(η, θ)` is globally Lipschitz when `stateNet` and `distNet`
have Lipschitz activations. -/
theorem lipschitzWith_observerNonlinearity {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) {K1 K2 : NNReal}
    (h1 : LipschitzWith K1 obs.stateNet.activation)
    (h2 : LipschitzWith K2 obs.distNet.activation) :
    LipschitzWith ((obs.stateNet.evalLipschitz K1 + obs.distNet.evalLipschitz K2) *
      ‖obs.plant.C‖₊) (observerNonlinearity obs) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro η₁ η₂
  let proj1 : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) → EuclideanSpace ℝ (Fin nIn) :=
    fun η ↦ (EuclideanSpace.equiv (Fin nIn) ℝ).symm (fun i ↦ η.ofLp (Sum.inl i))
  let y1 : EuclideanSpace ℝ (Fin obs.stateNet.inDim) :=
    (EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
      (fun k ↦ (obs.plant.C *ᵥ (proj1 η₁).ofLp) (Fin.cast obs.stateNet_in k))
  let y1' : EuclideanSpace ℝ (Fin obs.stateNet.inDim) :=
    (EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
      (fun k ↦ (obs.plant.C *ᵥ (proj1 η₂).ofLp) (Fin.cast obs.stateNet_in k))
  have hy1 : ‖y1 - y1'‖ ≤ ‖obs.plant.C‖ * ‖η₁ - η₂‖ :=
    norm_cast_mulVec_proj_sub_le obs.plant.C obs.stateNet_in η₁ η₂
  let y2 : EuclideanSpace ℝ (Fin obs.distNet.inDim) :=
    (EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
      (fun k ↦ (obs.plant.C *ᵥ (proj1 η₁).ofLp) (Fin.cast obs.distNet_in k))
  let y2' : EuclideanSpace ℝ (Fin obs.distNet.inDim) :=
    (EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
      (fun k ↦ (obs.plant.C *ᵥ (proj1 η₂).ofLp) (Fin.cast obs.distNet_in k))
  have hy2 : ‖y2 - y2'‖ ≤ ‖obs.plant.C‖ * ‖η₁ - η₂‖ :=
    norm_cast_mulVec_proj_sub_le obs.plant.C obs.distNet_in η₁ η₂
  have hv1 : ‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖ ≤
      (obs.stateNet.evalLipschitz K1 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ := by
    calc ‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖
        ≤ (obs.stateNet.evalLipschitz K1 : ℝ) * ‖y1 - y1'‖ :=
          (obs.stateNet.lipschitzWith_eval h1).norm_sub_le y1 y1'
      _ ≤ (obs.stateNet.evalLipschitz K1 : ℝ) * (‖obs.plant.C‖ * ‖η₁ - η₂‖) :=
          mul_le_mul_of_nonneg_left hy1 (NNReal.coe_nonneg _)
      _ = (obs.stateNet.evalLipschitz K1 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ := by ring
  have hv2 : ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖ ≤
      (obs.distNet.evalLipschitz K2 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ := by
    calc ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖
        ≤ (obs.distNet.evalLipschitz K2 : ℝ) * ‖y2 - y2'‖ :=
          (obs.distNet.lipschitzWith_eval h2).norm_sub_le y2 y2'
      _ ≤ (obs.distNet.evalLipschitz K2 : ℝ) * (‖obs.plant.C‖ * ‖η₁ - η₂‖) :=
          mul_le_mul_of_nonneg_left hy2 (NNReal.coe_nonneg _)
      _ = (obs.distNet.evalLipschitz K2 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ := by ring
  have hsum_le : ‖observerNonlinearity obs η₁ - observerNonlinearity obs η₂‖ ≤
      ‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖ +
        ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖ := by
    have hsq : ‖observerNonlinearity obs η₁ - observerNonlinearity obs η₂‖ ^ 2 ≤
        (‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖ +
          ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hs1 : ∑ i : Fin nIn,
          ‖(observerNonlinearity obs η₁ - observerNonlinearity obs η₂).ofLp (Sum.inl i)‖ ^ 2 =
          ‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let e1 : Fin nIn ≃ Fin obs.stateNet.outDim :=
          ⟨fun i ↦ Fin.cast obs.stateNet_out.symm i, fun i ↦ Fin.cast obs.stateNet_out i,
            fun i ↦ Fin.ext rfl, fun i ↦ Fin.ext rfl⟩
        rw [← Equiv.sum_comp e1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [observerNonlinearity, y1, y1', proj1, e1]
      have hs2 : ∑ j : Fin nDist,
          ‖(observerNonlinearity obs η₁ - observerNonlinearity obs η₂).ofLp (Sum.inr j)‖ ^ 2 =
          ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let e2 : Fin nDist ≃ Fin obs.distNet.outDim :=
          ⟨fun j ↦ Fin.cast obs.distNet_out.symm j, fun j ↦ Fin.cast obs.distNet_out j,
            fun j ↦ Fin.ext rfl, fun j ↦ Fin.ext rfl⟩
        rw [← Equiv.sum_comp e2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [observerNonlinearity, y2, y2', proj1, e2]
      rw [hs1, hs2, add_sq]
      nlinarith [norm_nonneg (obs.stateNet.eval y1 - obs.stateNet.eval y1'),
        norm_nonneg (obs.distNet.eval y2 - obs.distNet.eval y2')]
    exact le_of_sq_le_sq hsq (by positivity)
  calc ‖observerNonlinearity obs η₁ - observerNonlinearity obs η₂‖
      ≤ ‖obs.stateNet.eval y1 - obs.stateNet.eval y1'‖ +
          ‖obs.distNet.eval y2 - obs.distNet.eval y2'‖ := hsum_le
    _ ≤ (obs.stateNet.evalLipschitz K1 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ +
          (obs.distNet.evalLipschitz K2 : ℝ) * ‖obs.plant.C‖ * ‖η₁ - η₂‖ :=
        add_le_add hv1 hv2
    _ = (((obs.stateNet.evalLipschitz K1 + obs.distNet.evalLipschitz K2) *
          ‖obs.plant.C‖₊ : NNReal) : ℝ) * ‖η₁ - η₂‖ := by
        simp; ring

/-! ### 4. Quadratic Lyapunov Candidate and Training Losses (Sections 2–3) -/

section LyapunovObjectives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic Lyapunov candidate `V(η) = ηᵀ P η` on `EuclideanSpace ℝ ι`. -/
noncomputable def quadLyapunov (P : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) : ℝ :=
  ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ

/-- Definitional equality for `quadLyapunov`. -/
theorem quadLyapunov_def (P : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    quadLyapunov P η = ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ := rfl

@[simp]
theorem quadLyapunov_apply (P : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    quadLyapunov P η = dotProduct η.ofLp (P *ᵥ η.ofLp) := by
  simp [quadLyapunov, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- For a symmetric matrix `P`, `quadLyapunov P` is Fréchet differentiable everywhere with
derivative `v ↦ 2 ⟪v, Matrix.toEuclideanCLM P η⟫_ℝ`. -/
theorem hasFDerivAt_quadLyapunov {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (η : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadLyapunov P)
      ((2 : ℝ) • (innerSL ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η))) η := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x) (ContinuousLinearMap.id ℝ _) η :=
    hasFDerivAt_id η
  have h2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) x)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).hasFDerivAt
  refine (h1.inner ℝ h2).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply, Function.comp_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hadj : ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) v⟫_ℝ =
      ⟪(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η, v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η v
    rw [Matrix.adjoint_toEuclideanCLM, hP.eq] at h
    simpa [real_inner_comm] using h
  rw [hadj, real_inner_comm v ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η)]
  ring

/-- `quadLyapunov P` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_quadLyapunov (P : Matrix ι ι ℝ) : Continuous (quadLyapunov P) :=
  continuous_id.inner (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).continuous

/-- For a positive definite matrix `P`, `quadLyapunov P η > 0` for `η ≠ 0`. -/
theorem quadLyapunov_pos_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) : 0 < quadLyapunov P η := by
  rw [quadLyapunov_apply]
  have hne : η.ofLp ≠ 0 := fun h ↦ hη (WithLp.ofLp_injective 2 h)
  simpa only [star_trivial] using hP.dotProduct_mulVec_pos hne

/-- Upper quadratic bound `V(η) ≤ ‖P‖ ‖η‖²` in terms of the Euclidean operator norm of `P`. -/
theorem quadLyapunov_le_opNorm_mul_norm_sq (P : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    quadLyapunov P η ≤ ‖P‖ * ‖η‖ ^ 2 := by
  rw [quadLyapunov_def]
  calc ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ
      ≤ ‖η‖ * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η‖ := real_inner_le_norm _ _
    _ ≤ ‖η‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left
          ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).le_opNorm η) (norm_nonneg _)
    _ = ‖P‖ * ‖η‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Lower quadratic bound `λ_min(P) ‖η‖² ≤ V(η)` for a positive definite matrix `P` on a nonempty
index type `ι`. -/
theorem min_eigenvalue_mul_norm_sq_le_quadLyapunov [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (η : EuclideanSpace ℝ ι) :
    (Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues) * ‖η‖ ^ 2 ≤
      quadLyapunov P η := by
  let U := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let y : EuclideanSpace ℝ ι := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (star U)) η
  have hy_norm : ‖y‖ ^ 2 = ‖η‖ ^ 2 := by
    have hmem : star U ∈ Matrix.unitaryGroup ι ℝ :=
      Unitary.star_mem hP.isHermitian.eigenvectorUnitary.prop
    have hy_eq : y = Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨star U, hmem⟩ η := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rfl
    rw [hy_eq, (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨star U, hmem⟩).norm_map η]
  have hquad : quadLyapunov P η =
      ∑ i : ι, hP.isHermitian.eigenvalues i * (y.ofLp i) ^ 2 := by
    have hspec : P = U * Matrix.diagonal hP.isHermitian.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hP.isHermitian.spectral_theorem
    rw [quadLyapunov_def]
    conv_lhs => rw [hspec]
    simp only [map_mul, mul_apply_eq_comp]
    have hadj : ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) U)
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (Matrix.diagonal hP.isHermitian.eigenvalues)) y)⟫_ℝ =
        ⟪y, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (Matrix.diagonal hP.isHermitian.eigenvalues)) y⟫_ℝ := by
      have h := ContinuousLinearMap.adjoint_inner_left
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) U)
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (Matrix.diagonal hP.isHermitian.eigenvalues)) y) η
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      have hstar : star U = Uᵀ := rfl
      simpa [y, hstar] using h.symm
    rw [hadj, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad, ← hy_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := Finset.inf'_le hP.isHermitian.eigenvalues (Finset.mem_univ i)
  have hsq : 0 ≤ (y.ofLp i) ^ 2 := sq_nonneg _
  simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hle hsq

/-- Computable pointwise Lyapunov upper bound (Equation (6)):
`F_V(η, θ) = ηᵀ (A_εᵀ P + P A_ε + ρ P) η - 2 ν(η, θ)ᵀ P η + 2 ε M_w ‖ηᵀ P‖`. -/
noncomputable def lyapunovUpperBound (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw : ℝ)
    (η : EuclideanSpace ℝ ι) : ℝ :=
  ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) η⟫_ℝ -
    2 * ⟪ν η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ +
    2 * ε * Mw * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Pᵀ) η‖

/-- Definitional equality for `lyapunovUpperBound`. -/
theorem lyapunovUpperBound_def (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw : ℝ)
    (η : EuclideanSpace ℝ ι) :
    lyapunovUpperBound Aε P ν ρ ε Mw η =
      ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) η⟫_ℝ -
        2 * ⟪ν η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ +
        2 * ε * Mw * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Pᵀ) η‖ := rfl

/-- When `P` is symmetric (`P.IsHermitian`), `‖ηᵀ P‖ = ‖P η‖` in `lyapunovUpperBound`. -/
theorem lyapunovUpperBound_eq_of_isHermitian (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw : ℝ)
    (η : EuclideanSpace ℝ ι) :
    lyapunovUpperBound Aε P ν ρ ε Mw η =
      ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) η⟫_ℝ -
        2 * ⟪ν η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ +
        2 * ε * Mw * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η‖ := by
  rw [lyapunovUpperBound_def, ← Matrix.conjTranspose_eq_transpose_of_trivial P, hP.eq]

/-- Point-guided Lyapunov pre-training loss (Equation (7)):
`L_point(θ) = (1 / N) ∑_{i=1}^N [F_V(η_i, θ) + ξ]_+ + γ ‖θ‖²`. -/
noncomputable def pointLyapunovLoss {Θ : Type*} (Aε P : Matrix ι ι ℝ)
    (ν : Θ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (paramNormSq : Θ → ℝ)
    (ρ ε Mw ξ γ : ℝ) {N : ℕ} (samples : Fin N → EuclideanSpace ℝ ι) (theta : Θ) : ℝ :=
  ((1 : ℝ) / N) *
    (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P (ν theta) ρ ε Mw (samples i) + ξ)) +
    γ * paramNormSq theta

/-- Definitional equality for `pointLyapunovLoss`. -/
theorem pointLyapunovLoss_def {Θ : Type*} (Aε P : Matrix ι ι ℝ)
    (ν : Θ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (paramNormSq : Θ → ℝ)
    (ρ ε Mw ξ γ : ℝ) {N : ℕ} (samples : Fin N → EuclideanSpace ℝ ι) (theta : Θ) :
    pointLyapunovLoss Aε P ν paramNormSq ρ ε Mw ξ γ samples theta =
      ((1 : ℝ) / N) *
        (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P (ν theta) ρ ε Mw (samples i) + ξ)) +
        γ * paramNormSq theta := rfl

/-- Stage II LMI fine-tuning objective (Equation (8)):
`L_LMI(θ) = φ(λ_max(H(θ))) + β ‖θ‖²`. -/
noncomputable def lmiFineTuneLoss {Θ m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (H : Θ → Matrix m m ℝ) (hH : ∀ theta, (H theta).IsHermitian) (paramNormSq : Θ → ℝ)
    (phi : ℝ → ℝ) (β : ℝ) (theta : Θ) : ℝ :=
  phi (Finset.univ.sup' Finset.univ_nonempty (hH theta).eigenvalues) + β * paramNormSq theta

/-- Definitional equality for `lmiFineTuneLoss`. -/
theorem lmiFineTuneLoss_def {Θ m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (H : Θ → Matrix m m ℝ) (hH : ∀ theta, (H theta).IsHermitian) (paramNormSq : Θ → ℝ)
    (phi : ℝ → ℝ) (β : ℝ) (theta : Θ) :
    lmiFineTuneLoss H hH paramNormSq phi β theta =
      phi (Finset.univ.sup' Finset.univ_nonempty (hH theta).eigenvalues) +
        β * paramNormSq theta := rfl

/-- A symmetric matrix `H` satisfies `-H ≻ O` (`(-H).PosDef`) if and only if every eigenvalue
of `H` is strictly negative. -/
theorem neg_posDef_iff_eigenvalues_neg {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) :
    (-H).PosDef ↔ ∀ i : m, hH.eigenvalues i < 0 := by
  have hneg : (-H).IsHermitian := hH.neg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ i ↦ ?_, fun heig ↦ ⟨hneg, fun x hx ↦ ?_⟩⟩
  · let v : EuclideanSpace ℝ m := hH.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have h2 : v = 0 := WithLp.ofLp_injective 2 h0
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    have hmul : H *ᵥ v.ofLp = hH.eigenvalues i • v.ofLp := by
      simpa [v] using hH.mulVec_eigenvectorBasis i
    have hdot := hpos hv_ne
    simp only [star_trivial, Matrix.neg_mulVec, hmul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul] at hdot
    have hself : dotProduct v.ofLp v.ofLp = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, sq] using h1
    nlinarith
  · let U := (hH.eigenvectorUnitary : Matrix m m ℝ)
    let xE : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm x
    let y : EuclideanSpace ℝ m := (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) (star U)) xE
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hmul_star : U * star U = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
      have hstar_x : star U *ᵥ x = 0 := by
        simpa [y, xE] using congrArg WithLp.ofLp hy0
      have hx0 : x = 0 := by
        calc
          x = (1 : Matrix m m ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (U * star U) *ᵥ x := by rw [hmul_star]
          _ = U *ᵥ (star U *ᵥ x) := (Matrix.mulVec_mulVec x U (star U)).symm
          _ = U *ᵥ 0 := by rw [hstar_x]
          _ = 0 := Matrix.mulVec_zero U
      exact hx hx0
    have hspec : H = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hquad : dotProduct x (H *ᵥ x) = ∑ i : m, hH.eigenvalues i * (y.ofLp i) ^ 2 := by
      have h1 : dotProduct x (H *ᵥ x) =
          ⟪xE, (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) H) xE⟫_ℝ := by
        simp [xE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [h1]
      conv_lhs => rw [hspec]
      simp only [map_mul, mul_apply_eq_comp]
      have hadj : ⟪xE, (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) U)
          ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ)
            (Matrix.diagonal hH.eigenvalues)) y)⟫_ℝ =
          ⟪y, (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ)
            (Matrix.diagonal hH.eigenvalues)) y⟫_ℝ := by
        have h := ContinuousLinearMap.adjoint_inner_left
          (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) U)
          ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ)
            (Matrix.diagonal hH.eigenvalues)) y) xE
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at h
        have hstar : star U = Uᵀ := rfl
        simpa [y, xE, hstar] using h.symm
      rw [hadj, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        star_trivial, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hquad, neg_pos]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, y.ofLp i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy_ne
      ext i
      exact hall i
    have hterm_neg : hH.eigenvalues i₀ * (y.ofLp i₀) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (heig i₀) (sq_pos_of_ne_zero hi₀)
    have hterm_nonpos : ∀ i ∈ (Finset.univ : Finset m),
        hH.eigenvalues i * (y.ofLp i) ^ 2 ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (heig i).le (sq_nonneg _)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i ↦ hH.eigenvalues i * (y.ofLp i) ^ 2) (Finset.mem_univ i₀)
    have herase : ∑ i ∈ Finset.univ.erase i₀, hH.eigenvalues i * (y.ofLp i) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hterm_nonpos i (Finset.mem_of_mem_erase hi)
    linarith

/-- On a nonempty finite index type, a symmetric matrix `H` satisfies `-H ≻ O` (`(-H).PosDef`)
if and only if its largest eigenvalue `λ_max(H)` is strictly negative. -/
theorem neg_posDef_iff_max_eigenvalue_lt_zero {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) :
    (-H).PosDef ↔ Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues < 0 := by
  rw [neg_posDef_iff_eigenvalues_neg hH, Finset.sup'_lt_iff]
  simp

end LyapunovObjectives

end Papers.arxiv_2609_30819
