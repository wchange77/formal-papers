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

public import Papers.arxiv_2508_05921.AdvectionDiffusion
public import Papers.arxiv_2508_05921.Convexity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# End-to-End Convexity and Moore–Penrose Optimality for Differential PI-ELM Solvers

This module synthesizes the convexity and Moore–Penrose pseudoinverse least-squares theory of
`Convexity` with the univariate linear ODE and 1D steady stiff advection–diffusion collocation
identities of `AdvectionDiffusion`, establishing global convexity, minimum-norm least-squares
optimality, exact two-node steady advection–diffusion recovery, and concrete intended-domain
full-rank conditioning for Shifted Gaussian Encoded PI-ELMs under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.05921».convexOn_pielmCompositeLoss_elmBasis_linearOde`,
  `Papers.«arxiv-2508.05921».convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_linearOde`,
  `Papers.«arxiv-2508.05921».isMinOn_pielmCompositeLoss_elmBasis_linearOde`,
  `Papers.«arxiv-2508.05921».isMinOn_pielmCompositeLoss_shiftedGaussianElmBasis_linearOde`:
  global convexity and unique minimum-norm Moore–Penrose optimality for $n$-th order linear ODE
  PI-ELM and Shifted Gaussian Encoded PI-ELM solvers with $C^n$ activations.
- `Papers.«arxiv-2508.05921».convexOn_pielmCompositeLoss_elmBasis_steadyAdeOp`,
  `Papers.«arxiv-2508.05921».convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp`,
  `Papers.«arxiv-2508.05921».isMinOn_pielmCompositeLoss_elmBasis_steadyAdeOp`,
  `Papers.«arxiv-2508.05921».isMinOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp`:
  specialization to the 1D steady advection–diffusion equation $u' = \epsilon u''$ for $C^2$
  activations.
- `Papers.«arxiv-2508.05921».pielmCompositeLoss_steadyAdeTwoNode_trainWeights_eq_zero`:
  the Moore–Penrose pseudoinverse solution on the 2-node exponential ELM achieves exact zero
  steady advection–diffusion PI-ELM loss for every collocation grid and minimum Euclidean norm.
- `Papers.«arxiv-2508.05921».eventually_fullRank_shiftedGaussianGridMatrix_exp_zeroBias`:
  small-$d$ invertibility and full rank $L + 1$ of `shiftedGaussianGridMatrix Real.exp w 0 d`
  for any $L > 0$, zero bias $b = 0$, and weights $w_i \neq 0$ ($i \neq 0$).
- `Papers.«arxiv-2508.05921».shiftedGaussian_tanh_steadyAde_nonvacuous`,
  `Papers.«arxiv-2508.05921».exists_shiftedGaussian_tanh_steadyAde_witness`,
  `Papers.«arxiv-2508.05921».exists_concrete_shiftedGaussian_tanh_steadyAde`:
  joint intended-domain instantiation for $\phi = \tanh$ on $L + 1$ hidden nodes proving small-$d$
  full-rank grid conditioning alongside global convexity and Moore–Penrose optimality on the 1D
  steady advection–diffusion equation, together with existential witness corollaries (including
  a concrete 3-node stiff regime $\epsilon = 1 / 100$ witness).
- `Papers.«arxiv-2508.05921».pielmBatchInfer_shiftedGaussianElmBasis_eq_eval`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_eq_zero_of_map_sum_of_isUnit`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_eq_zero_of_isUnit`,
  `Papers.«arxiv-2508.05921».pielmBatchInfer_shiftedGaussian_steadyAde_eq_of_isUnit`:
  equivalence of batch Shifted Gaussian PI-ELM inference with `shiftedGaussianElmEval`, exact
  zero composite loss, and exact boundary/collocation interpolation under invertible $H$.
- `Papers.«arxiv-2508.05921».convexOn_multiscaleTargetFun_elmSquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_multiscaleTargetFun_encodedElmSquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_multiscaleTargetFun_shiftedGaussianElmSquaredLoss`:
  global convexity in $\beta$ of the squared Frobenius batch loss on samples of the multi-scale
  oscillatory target function `multiscaleTargetFun` (Section 5.3, Eq. (12)) for standard,
  Hadamard-encoded, and Shifted Gaussian Encoded ELMs.

## Source correspondence

- `arXiv:2508.05921v1`, Abstract, Section 3.2 (`\label{th: elmconvexity}`), Section 4
  (`\label{encoded_ELM}`), Section 5.1 (`\label{orderOfscales}`), Section 5.2
  (`\label{steadyAdvectionDiffusion}`), Section 5.3 (`\label{stiff Data}`, Eq. (12)), and
  Appendix B (`\label{algo_pielm}`, `\label{eq:PIELM_Inversion}`).

## Formalization Notes

- None in this module; see `Papers/arxiv-2508.05921/README.md` for source-level formalization
  notes on `arXiv:2508.05921v1`.
-/

public section

namespace Papers.arxiv_2508_05921

open Filter Matrix Topology

/-! ### Linear $n$-th Order Univariate ODE PI-ELM Convexity and Optimality -/

/-- Global convexity of the standard PI-ELM composite loss on an $n$-th order linear ODE for any
$C^n$ activation $\phi$. -/
theorem convexOn_pielmCompositeLoss_elmBasis_linearOde {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    ConvexOn ℝ Set.univ
      (pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeResidual a rhs)
        obs_x obs_u pts_f) := by
  have heq :
      pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeResidual a rhs)
          obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeOp a) obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_elmBasis_linearOdeResidual_eq_norm_sq hφ layer a rhs
      obs_x obs_u pts_f)
  rw [heq]
  exact convexOn_sq_euclideanNorm_mulVec_sub _ _

/-- Global convexity of the Shifted Gaussian Encoded PI-ELM composite loss on an $n$-th order
linear ODE for any $C^n$ activation $\phi$ and filter width $d \in \mathbb{R}$. -/
theorem convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_linearOde {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    ConvexOn ℝ Set.univ
      (pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (linearOdeResidual a rhs)
        obs_x obs_u pts_f) := by
  have heq :
      pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (linearOdeResidual a rhs)
          obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (shiftedGaussianElmBasis φ w b d) (linearOdeOp a) obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_shiftedGaussianElmBasis_linearOdeResidual_eq_norm_sq hφ w b d
      a rhs obs_x obs_u pts_f)
  rw [heq]
  exact convexOn_sq_euclideanNorm_mulVec_sub _ _

/-- Moore–Penrose global least-squares optimality and unique minimum-Euclidean-norm property for
standard PI-ELM on an $n$-th order linear ODE with $C^n$ activation $\phi$. -/
theorem isMinOn_pielmCompositeLoss_elmBasis_linearOde {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    let ψ := fun k x ↦ elmBasis φ layer k ![x]
    let H := pielmMatrix ψ (linearOdeOp a) obs_x pts_f
    let T := pielmTarget obs_u (fun j ↦ rhs (pts_f j))
    IsMinOn (pielmCompositeLoss ψ (linearOdeResidual a rhs) obs_x obs_u pts_f) Set.univ
      (pielmTrainWeights H T) ∧
      ∀ β : Fin M → ℝ,
        IsMinOn (pielmCompositeLoss ψ (linearOdeResidual a rhs) obs_x obs_u pts_f) Set.univ β →
          ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
            (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
              β = pielmTrainWeights H T) := by
  dsimp only
  have heq :
      pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeResidual a rhs)
          obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeOp a) obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_elmBasis_linearOdeResidual_eq_norm_sq hφ layer a rhs
      obs_x obs_u pts_f)
  rw [heq]
  exact ⟨isMinOn_sq_euclideanNorm_pielmTrainWeights _ _,
    fun _ hmin ↦ norm_pielmTrainWeights_le_of_isMinOn hmin⟩

/-- Moore–Penrose global least-squares optimality and unique minimum-Euclidean-norm property for
Shifted Gaussian Encoded PI-ELM on an $n$-th order linear ODE with $C^n$ activation $\phi$. -/
theorem isMinOn_pielmCompositeLoss_shiftedGaussianElmBasis_linearOde {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    let ψ := shiftedGaussianElmBasis φ w b d
    let H := pielmMatrix ψ (linearOdeOp a) obs_x pts_f
    let T := pielmTarget obs_u (fun j ↦ rhs (pts_f j))
    IsMinOn (pielmCompositeLoss ψ (linearOdeResidual a rhs) obs_x obs_u pts_f) Set.univ
      (pielmTrainWeights H T) ∧
      ∀ β : Fin (L + 1) → ℝ,
        IsMinOn (pielmCompositeLoss ψ (linearOdeResidual a rhs) obs_x obs_u pts_f) Set.univ β →
          ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
            (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
              β = pielmTrainWeights H T) := by
  dsimp only
  have heq :
      pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (linearOdeResidual a rhs)
          obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (shiftedGaussianElmBasis φ w b d) (linearOdeOp a) obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_shiftedGaussianElmBasis_linearOdeResidual_eq_norm_sq hφ w b d
      a rhs obs_x obs_u pts_f)
  rw [heq]
  exact ⟨isMinOn_sq_euclideanNorm_pielmTrainWeights _ _,
    fun _ hmin ↦ norm_pielmTrainWeights_le_of_isMinOn hmin⟩

/-! ### Steady 1D Stiff Advection–Diffusion PI-ELM Convexity and Optimality -/

/-- Global convexity of the standard PI-ELM composite loss on the 1D steady advection–diffusion
equation $u' = \epsilon u''$ for any $C^2$ activation $\phi$. -/
theorem convexOn_pielmCompositeLoss_elmBasis_steadyAdeOp {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M) (ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    ConvexOn ℝ Set.univ
      (pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (steadyAdeOp ε)
        obs_x obs_u pts_f) := by
  rw [steadyAdeOp_eq_linearOdeResidual ε]
  exact convexOn_pielmCompositeLoss_elmBasis_linearOde hφ layer
    ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 obs_x obs_u pts_f

/-- Global convexity of the Shifted Gaussian Encoded PI-ELM composite loss on the 1D steady
advection–diffusion equation $u' = \epsilon u''$ for any $C^2$ activation $\phi$. -/
theorem convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    ConvexOn ℝ Set.univ
      (pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
        obs_x obs_u pts_f) := by
  rw [steadyAdeOp_eq_linearOdeResidual ε]
  exact convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_linearOde hφ w b d
    ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 obs_x obs_u pts_f

/-- Moore–Penrose global least-squares optimality and unique minimum-norm property for standard
PI-ELM on the 1D steady advection–diffusion equation. -/
theorem isMinOn_pielmCompositeLoss_elmBasis_steadyAdeOp {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M) (ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    let ψ := fun k x ↦ elmBasis φ layer k ![x]
    let H := pielmMatrix ψ (steadyAdeOp ε) obs_x pts_f
    let T := pielmTarget obs_u 0
    IsMinOn (pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f) Set.univ
      (pielmTrainWeights H T) ∧
      ∀ β : Fin M → ℝ,
        IsMinOn (pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f) Set.univ β →
          ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
            (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
              β = pielmTrainWeights H T) := by
  dsimp only
  have heq :
      pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (steadyAdeOp ε) obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (fun k x ↦ elmBasis φ layer k ![x]) (steadyAdeOp ε) obs_x pts_f *ᵥ β -
            pielmTarget obs_u 0)‖ ^ 2 :=
    funext (pielmCompositeLoss_elmBasis_steadyAdeOp_eq_norm_sq hφ layer ε obs_x obs_u pts_f)
  rw [heq]
  exact ⟨isMinOn_sq_euclideanNorm_pielmTrainWeights _ _,
    fun _ hmin ↦ norm_pielmTrainWeights_le_of_isMinOn hmin⟩

/-- Moore–Penrose global least-squares optimality and unique minimum-norm property for Shifted
Gaussian Encoded PI-ELM on the 1D steady advection–diffusion equation. -/
theorem isMinOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) :
    let ψ := shiftedGaussianElmBasis φ w b d
    let H := pielmMatrix ψ (steadyAdeOp ε) obs_x pts_f
    let T := pielmTarget obs_u 0
    IsMinOn (pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f) Set.univ
      (pielmTrainWeights H T) ∧
      ∀ β : Fin (L + 1) → ℝ,
        IsMinOn (pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f) Set.univ β →
          ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
            (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
              β = pielmTrainWeights H T) := by
  dsimp only
  have heq :
      pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x pts_f *ᵥ β -
            pielmTarget obs_u 0)‖ ^ 2 :=
    funext (pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp_eq_norm_sq hφ w b d ε
      obs_x obs_u pts_f)
  rw [heq]
  exact ⟨isMinOn_sq_euclideanNorm_pielmTrainWeights _ _,
    fun _ hmin ↦ norm_pielmTrainWeights_le_of_isMinOn hmin⟩

/-- On the 2-node exponential ELM `steadyAdeTwoNodeLayer ε` ($\epsilon \neq 0$), the single-step
Moore–Penrose pseudoinverse weights `pielmTrainWeights H T` achieve exact zero composite PI-ELM
loss across the boundary constraints $(0, 0)$, $(1, 1)$ and arbitrary collocation points `pts_f`,
with Euclidean norm bounded by the closed-form weight vector `steadyAdeTwoNodeWeights ε`. -/
theorem pielmCompositeLoss_steadyAdeTwoNode_trainWeights_eq_zero {ι_f : Type*} [Fintype ι_f]
    {ε : ℝ} (hε : ε ≠ 0) (pts_f : ι_f → ℝ) :
    let ψ := fun k x ↦ elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![x]
    let H := pielmMatrix ψ (steadyAdeOp ε) ![0, 1] pts_f
    let T := pielmTarget (![0, 1] : Fin 2 → ℝ) 0
    pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f (pielmTrainWeights H T) = 0 ∧
      ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 (steadyAdeTwoNodeWeights ε)‖ := by
  dsimp only
  set ψ := fun k x ↦ elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![x]
  set H := pielmMatrix ψ (steadyAdeOp ε) ![0, 1] pts_f
  set T := pielmTarget (![0, 1] : Fin 2 → ℝ) 0
  obtain ⟨hminTrain, hnorm⟩ :=
    isMinOn_pielmCompositeLoss_elmBasis_steadyAdeOp (Real.contDiff_exp)
      (steadyAdeTwoNodeLayer ε) ε ![0, 1] ![0, 1] pts_f
  have hexact0 : pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f
      (steadyAdeTwoNodeWeights ε) = 0 :=
    pielmCompositeLoss_steadyAdeTwoNode_eq_zero hε pts_f
  have hle : pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f (pielmTrainWeights H T) ≤
      0 := by
    have h1 : pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f (pielmTrainWeights H T) ≤
        pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f (steadyAdeTwoNodeWeights ε) :=
      hminTrain (Set.mem_univ _)
    linarith
  have hge : 0 ≤ pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f
      (pielmTrainWeights H T) :=
    pielmCompositeLoss_nonneg _ _ _ _ _ _
  have hminExact : IsMinOn (pielmCompositeLoss ψ (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f)
      Set.univ (steadyAdeTwoNodeWeights ε) := by
    intro β _
    rw [hexact0]
    exact pielmCompositeLoss_nonneg _ _ _ _ _ β
  exact ⟨le_antisymm hle hge, (hnorm (steadyAdeTwoNodeWeights ε) hminExact).1⟩

/-- Concrete intended-domain joint non-vacuity check: for $\phi = \tanh$, any positive shift-grid
resolution $L > 0$, unit weights $w_i = 1$, bias $b = e_0$, diffusivity $\epsilon > 0$, and any
collocation grid `pts_f`, there exist positive filter widths $d > 0$ (indeed all sufficiently
small $d > 0$) for which simultaneously:
1. the $(L + 1) \times (L + 1)$ Shifted Gaussian grid activation matrix is invertible and achieves
   full rank $L + 1$,
2. the steady 1D advection–diffusion PI-ELM composite loss is globally convex in $\beta$, and
3. `pielmTrainWeights` globally minimizes the composite PI-ELM loss with unique minimum norm. -/
theorem shiftedGaussian_tanh_steadyAde_nonvacuous {ι_f : Type*} [Fintype ι_f]
    {L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (pts_f : ι_f → ℝ) :
    let w : Fin (L + 1) → ℝ := fun _ ↦ 1
    let b : Fin (L + 1) → ℝ := Pi.single 0 1
    ∀ᶠ d in 𝓝[>] 0,
      IsUnit (shiftedGaussianGridMatrix Real.tanh w b d) ∧
        (shiftedGaussianGridMatrix Real.tanh w b d).rank = L + 1 ∧
        ConvexOn ℝ Set.univ
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε)
            ![0, 1] ![0, 1] pts_f) ∧
        IsMinOn
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε)
            ![0, 1] ![0, 1] pts_f)
          Set.univ
          (pielmTrainWeights
            (pielmMatrix (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε) ![0, 1] pts_f)
            (pielmTarget (![0, 1] : Fin 2 → ℝ) 0)) ∧
        IsSteadyAdeSolution ε (steadyAdeExact ε) := by
  dsimp only
  set w : Fin (L + 1) → ℝ := fun _ ↦ 1
  set b : Fin (L + 1) → ℝ := Pi.single 0 1
  have htanh_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.tanh x := fun hx ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos _)
  have hb0 : Real.tanh (b 0) ≠ 0 := by
    simpa [b] using (htanh_pos zero_lt_one).ne'
  have hb : ∀ i : Fin (L + 1), i ≠ 0 → Real.tanh (b i) = 0 := by
    intro i hi0
    simp [b, Pi.single_eq_of_ne hi0]
  have hdiag : ∀ i : Fin (L + 1), i ≠ 0 → Real.tanh (w i * uniformShiftGrid L i + b i) ≠ 0 := by
    intro i hi0
    have hipos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.mpr hi0
    have hgridPos : 0 < uniformShiftGrid L i := by
      rw [uniformShiftGrid_def]
      exact div_pos (Nat.cast_pos.mpr hipos) (Nat.cast_pos.mpr hL)
    simpa [w, b, Pi.single_eq_of_ne hi0] using (htanh_pos hgridPos).ne'
  have hev := eventually_fullRank_shiftedGaussianGridMatrix
    (NeuralNetwork.contDiff_tanh (k := (2 : ℕ))).continuous hL w b hb0
    (fun i hi0 ↦ by rw [hb i hi0]; exact hdiag i hi0)
  refine hev.mono fun d ⟨hunit, hrank⟩ ↦ ?_
  refine ⟨hunit, hrank,
    convexOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp
      NeuralNetwork.contDiff_tanh w b d ε ![0, 1] ![0, 1] pts_f,
    (isMinOn_pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp
      NeuralNetwork.contDiff_tanh w b d ε ![0, 1] ![0, 1] pts_f).1,
    isSteadyAdeSolution_steadyAdeExact hε.ne'⟩

/-- Small-width full-rank conditioning for exponential activation $\phi = \exp$ with zero bias
$b = 0$: for any $L > 0$ and weights $w : \mathrm{Fin}(L + 1) \to \mathbb{R}$ with $w_i \neq 0$
for all $i \neq 0$, `shiftedGaussianGridMatrix Real.exp w 0 d` is invertible (`IsUnit`) and has
full rank $L + 1$ for all sufficiently small filter widths $d > 0$. -/
theorem eventually_fullRank_shiftedGaussianGridMatrix_exp_zeroBias
    {L : ℕ} (hL : 0 < L) (w : Fin (L + 1) → ℝ)
    (hw : ∀ i : Fin (L + 1), i ≠ 0 → w i ≠ 0) :
    ∀ᶠ d in 𝓝[>] 0,
      IsUnit (shiftedGaussianGridMatrix Real.exp w 0 d) ∧
        (shiftedGaussianGridMatrix Real.exp w 0 d).rank = L + 1 := by
  refine eventually_fullRank_shiftedGaussianGridMatrix Real.continuous_exp hL w 0
    (by norm_num) fun i hi0 ↦ ?_
  have hipos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.mpr hi0
  have hgrid_ne : uniformShiftGrid L i ≠ 0 := by
    rw [uniformShiftGrid_def]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hipos.ne') (Nat.cast_ne_zero.mpr hL.ne')
  have harg : w i * uniformShiftGrid L i + (0 : Fin (L + 1) → ℝ) i ≠
      (0 : Fin (L + 1) → ℝ) i := by
    simpa using mul_ne_zero (hw i hi0) hgrid_ne
  exact Real.exp_injective.ne harg

/-- Existential intended-domain non-vacuity witness extracted from
`shiftedGaussian_tanh_steadyAde_nonvacuous`: for every $L > 0$, $\epsilon > 0$, and collocation grid
`pts_f`, there exists a positive filter width $d > 0$ simultaneously witnessing full-rank grid
conditioning, global loss convexity, Moore–Penrose optimality, and exact steady ADE solvability. -/
theorem exists_shiftedGaussian_tanh_steadyAde_witness {ι_f : Type*} [Fintype ι_f]
    {L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (pts_f : ι_f → ℝ) :
    let w : Fin (L + 1) → ℝ := fun _ ↦ 1
    let b : Fin (L + 1) → ℝ := Pi.single 0 1
    ∃ d > (0 : ℝ),
      IsUnit (shiftedGaussianGridMatrix Real.tanh w b d) ∧
        (shiftedGaussianGridMatrix Real.tanh w b d).rank = L + 1 ∧
        ConvexOn ℝ Set.univ
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε)
            ![0, 1] ![0, 1] pts_f) ∧
        IsMinOn
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε)
            ![0, 1] ![0, 1] pts_f)
          Set.univ
          (pielmTrainWeights
            (pielmMatrix (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp ε) ![0, 1] pts_f)
            (pielmTarget (![0, 1] : Fin 2 → ℝ) 0)) ∧
        IsSteadyAdeSolution ε (steadyAdeExact ε) := by
  dsimp only
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hmem : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact (hmem.and (shiftedGaussian_tanh_steadyAde_nonvacuous hL hε pts_f)).exists

/-- Concrete closed intended-domain witness in the stiff advection-dominated regime
$\epsilon = 1 / 100$ (Table 1) with $L = 2$ ($3$ hidden nodes) and three interior collocation
points `![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ`. -/
theorem exists_concrete_shiftedGaussian_tanh_steadyAde :
    let w : Fin 3 → ℝ := fun _ ↦ 1
    let b : Fin 3 → ℝ := Pi.single 0 1
    let pts_f : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    ∃ d > (0 : ℝ),
      IsUnit (shiftedGaussianGridMatrix Real.tanh w b d) ∧
        (shiftedGaussianGridMatrix Real.tanh w b d).rank = 3 ∧
        ConvexOn ℝ Set.univ
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp (1 / 100))
            ![0, 1] ![0, 1] pts_f) ∧
        IsMinOn
          (pielmCompositeLoss (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp (1 / 100))
            ![0, 1] ![0, 1] pts_f)
          Set.univ
          (pielmTrainWeights
            (pielmMatrix (shiftedGaussianElmBasis Real.tanh w b d) (steadyAdeOp (1 / 100))
              ![0, 1] pts_f)
            (pielmTarget (![0, 1] : Fin 2 → ℝ) 0)) ∧
        IsSteadyAdeSolution (1 / 100) (steadyAdeExact (1 / 100)) :=
  exists_shiftedGaussian_tanh_steadyAde_witness (L := 2) (by norm_num) (ε := 1 / 100)
    (by norm_num) (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ)

/-! ### Shifted Gaussian PI-ELM Inference and Exact Square Collocation Interpolation -/

/-- Exact pointwise equivalence between `pielmBatchInfer` on `shiftedGaussianElmBasis` and
`shiftedGaussianElmEval` evaluated at the Moore–Penrose weights `pielmTrainWeights H T`
(Algorithm 2, Step 5, Eq. (30), `arxiv.tex:531`). -/
theorem pielmBatchInfer_shiftedGaussianElmBasis_eq_eval {ι_new Row : Type*} [Fintype Row]
    {L : ℕ} (φ : ℝ → ℝ) (w b : Fin (L + 1) → ℝ) (d : ℝ)
    (H : Matrix Row (Fin (L + 1)) ℝ) (T : Row → ℝ) (pts_new : ι_new → ℝ) :
    pielmBatchInfer (shiftedGaussianElmBasis φ w b d) H T pts_new =
      fun i ↦ shiftedGaussianElmEval φ w b d (pielmTrainWeights H T) (pts_new i) := by
  ext i
  rw [pielmBatchInfer_apply, shiftedGaussianElmEval_def]

private lemma mulVec_pielmTrainWeights_eq_of_isUnit_reindex {Row : Type*} [Fintype Row] {M : ℕ}
    (e : Row ≃ Fin M) {H : Matrix Row (Fin M) ℝ}
    (hH : IsUnit (Matrix.reindex e (Equiv.refl (Fin M)) H)) (T : Row → ℝ) :
    H *ᵥ pielmTrainWeights H T = T := by
  let Hsq : Matrix (Fin M) (Fin M) ℝ := Matrix.reindex e (Equiv.refl (Fin M)) H
  let β₀ : Fin M → ℝ := Hsq⁻¹ *ᵥ fun k ↦ T (e.symm k)
  have hmul₀ : H *ᵥ β₀ = T := by
    ext r
    have hinv : Hsq *ᵥ β₀ = fun k ↦ T (e.symm k) := by
      dsimp [β₀]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv Hsq ((Matrix.isUnit_iff_isUnit_det Hsq).mp hH), Matrix.one_mulVec]
    have hr := congr_fun hinv (e r)
    simpa [Hsq, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply] using hr
  have hmin := (isMinOn_iff.mp (isMinOn_sq_euclideanNorm_pielmTrainWeights H T)) β₀
    (Set.mem_univ β₀)
  have hzero : ‖WithLp.toLp 2 (H *ᵥ β₀ - T)‖ ^ 2 = 0 := by
    rw [hmul₀, sub_self]
    simp
  have hle : ‖WithLp.toLp 2 (H *ᵥ pielmTrainWeights H T - T)‖ ^ 2 ≤ 0 := by linarith
  have hge : 0 ≤ ‖WithLp.toLp 2 (H *ᵥ pielmTrainWeights H T - T)‖ ^ 2 := sq_nonneg _
  have hsq : ‖WithLp.toLp 2 (H *ᵥ pielmTrainWeights H T - T)‖ ^ 2 = 0 := le_antisymm hle hge
  rw [sq_eq_zero_iff, norm_eq_zero] at hsq
  have hsub : H *ᵥ pielmTrainWeights H T - T = 0 := by
    simpa using congr_arg WithLp.ofLp hsq
  exact sub_eq_zero.mp hsub

/-- Exact zero-residual and exact boundary/collocation interpolation for a PI-ELM system when
`A_op` acts linearly on finite combinations of `ψ` and the stacked collocation matrix
`H = pielmMatrix ψ A_op obs_x pts_f` is square and invertible via `e : (ι_u ⊕ ι_f) ≃ Fin M`. -/
theorem pielmCompositeLoss_eq_zero_of_map_sum_of_isUnit
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → X → ℝ) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X)
    (hA : ∀ (γ : Fin M → ℝ) (j : ι_f),
      A_op (fun x ↦ ∑ k : Fin M, ψ k x * γ k) (pts_f j) =
        ∑ k : Fin M, A_op (ψ k) (pts_f j) * γ k)
    (e : (ι_u ⊕ ι_f) ≃ Fin M)
    (hH : IsUnit (Matrix.reindex e (Equiv.refl (Fin M)) (pielmMatrix ψ A_op obs_x pts_f))) :
    let H := pielmMatrix ψ A_op obs_x pts_f
    let T := pielmTarget obs_u (fun j ↦ g (pts_f j))
    let β_star := pielmTrainWeights H T
    H *ᵥ β_star = T ∧
      pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β_star = 0 ∧
      (∀ i : ι_u, pielmBatchInfer ψ H T obs_x i = obs_u i) ∧
      (∀ j : ι_f, A_op (fun x ↦ ∑ k : Fin M, ψ k x * β_star k) (pts_f j) = g (pts_f j)) := by
  dsimp only
  set H := pielmMatrix ψ A_op obs_x pts_f
  set T := pielmTarget obs_u (fun j ↦ g (pts_f j))
  set β_star := pielmTrainWeights H T
  have hmul : H *ᵥ β_star = T := mulVec_pielmTrainWeights_eq_of_isUnit_reindex e hH T
  have hloss : pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β_star = 0 := by
    rw [pielmCompositeLoss_eq_sq_euclideanNorm_of_map_sum ψ A_op g obs_x obs_u pts_f hA β_star,
      hmul, sub_self]
    simp
  refine ⟨hmul, hloss, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := congr_fun hmul (Sum.inl i)
    simpa [H, T, Matrix.mulVec, dotProduct] using hi
  · have hj := congr_fun hmul (Sum.inr j)
    rw [hA β_star j]
    simpa [H, T, Matrix.mulVec, dotProduct] using hj

/-- Exact zero-residual and exact boundary/collocation interpolation for a general linear PI-ELM
operator `A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)` when `H = pielmMatrix ψ A_op obs_x pts_f` is square and
invertible via `e : (ι_u ⊕ ι_f) ≃ Fin M`. -/
theorem pielmCompositeLoss_eq_zero_of_isUnit
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X)
    (e : (ι_u ⊕ ι_f) ≃ Fin M)
    (hH : IsUnit (Matrix.reindex e (Equiv.refl (Fin M)) (pielmMatrix ψ A_op obs_x pts_f))) :
    let H := pielmMatrix ψ A_op obs_x pts_f
    let T := pielmTarget obs_u (fun j ↦ g (pts_f j))
    let β_star := pielmTrainWeights H T
    H *ᵥ β_star = T ∧
      pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β_star = 0 ∧
      (∀ i : ι_u, pielmBatchInfer ψ H T obs_x i = obs_u i) ∧
      (∀ j : ι_f, A_op (fun x ↦ ∑ k : Fin M, ψ k x * β_star k) (pts_f j) = g (pts_f j)) :=
  pielmCompositeLoss_eq_zero_of_map_sum_of_isUnit ψ A_op g obs_x obs_u pts_f
    (fun γ j ↦ by
      have hfun : (fun x ↦ ∑ k : Fin M, ψ k x * γ k) = ∑ k : Fin M, γ k • ψ k := by
        ext x
        simp [Finset.sum_apply, mul_comm]
      rw [hfun, map_sum]
      simp [Finset.sum_apply, mul_comm])
    e hH

/-- Exact boundary interpolation and differential-equation collocation satisfaction for the
Shifted Gaussian Encoded PI-ELM on the 1D steady advection–diffusion equation $u' = \epsilon u''$
whenever the stacked collocation matrix $H$ is square and invertible (`IsUnit`). -/
theorem pielmBatchInfer_shiftedGaussian_steadyAde_eq_of_isUnit {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ)
    (e : (ι_u ⊕ ι_f) ≃ Fin (L + 1))
    (hH : IsUnit (Matrix.reindex e (Equiv.refl (Fin (L + 1)))
      (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x pts_f))) :
    let ψ := shiftedGaussianElmBasis φ w b d
    let H := pielmMatrix ψ (steadyAdeOp ε) obs_x pts_f
    let T := pielmTarget obs_u 0
    let β_star := pielmTrainWeights H T
    H *ᵥ β_star = T ∧
      pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f β_star = 0 ∧
      (∀ i : ι_u, pielmBatchInfer ψ H T obs_x i = obs_u i) ∧
      (∀ j : ι_f, steadyAdeOp ε (shiftedGaussianElmEval φ w b d β_star) (pts_f j) = 0) ∧
      (∀ j : ι_f, steadyAdeOp ε (pielmBatchInfer ψ H T id) (pts_f j) = 0) := by
  dsimp only
  have hlin : ∀ (γ : Fin (L + 1) → ℝ) (j : ι_f),
      steadyAdeOp ε (fun x ↦ ∑ k : Fin (L + 1), shiftedGaussianElmBasis φ w b d k x * γ k)
        (pts_f j) =
        ∑ k : Fin (L + 1), steadyAdeOp ε (shiftedGaussianElmBasis φ w b d k) (pts_f j) * γ k :=
    fun γ j ↦ steadyAdeOp_sum_mul ε (contDiff_shiftedGaussianElmBasis hφ w b d) γ (pts_f j)
  obtain ⟨hmul, hloss, hdata, hphys⟩ :=
    pielmCompositeLoss_eq_zero_of_map_sum_of_isUnit (shiftedGaussianElmBasis φ w b d)
      (steadyAdeOp ε) 0 obs_x obs_u pts_f hlin e hH
  have hloss' :
      pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x obs_u pts_f
        (pielmTrainWeights (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
          obs_x pts_f) (pielmTarget obs_u 0)) = 0 := by
    simp only [Pi.zero_apply, sub_zero] at hloss
    exact hloss
  have heval_eq :
      shiftedGaussianElmEval φ w b d
          (pielmTrainWeights (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
            obs_x pts_f) (pielmTarget obs_u 0)) =
        fun x ↦ ∑ k : Fin (L + 1), shiftedGaussianElmBasis φ w b d k x *
          pielmTrainWeights (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
            obs_x pts_f) (pielmTarget obs_u 0) k := by
    ext x
    rw [shiftedGaussianElmEval_def]
  have hinfer_eq :
      pielmBatchInfer (shiftedGaussianElmBasis φ w b d)
          (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x pts_f)
          (pielmTarget obs_u 0) id =
        shiftedGaussianElmEval φ w b d
          (pielmTrainWeights (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
            obs_x pts_f) (pielmTarget obs_u 0)) :=
    pielmBatchInfer_shiftedGaussianElmBasis_eq_eval φ w b d _ _ id
  refine ⟨hmul, hloss', hdata, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [heval_eq]
    exact hphys j
  · rw [hinfer_eq, heval_eq]
    exact hphys j

/-! ### Multi-Scale Oscillatory Target Function Convexity (Section 5.3, Eq. (12)) -/

/-- Global convexity in $\beta$ of the squared Frobenius ELM batch loss `elmSquaredLoss` on
arbitrary finite sample grids `xs : Fin n → ℝ` of `multiscaleTargetFun` (Section 5.3, Eq. (12)).
-/
theorem convexOn_multiscaleTargetFun_elmSquaredLoss (φ : ℝ → ℝ) {L n : ℕ}
    (W : Matrix (Fin L) (Fin 1) ℝ) (b : Fin L → ℝ) (xs : Fin n → ℝ) :
    ConvexOn ℝ Set.univ
      (elmSquaredLoss φ W b (Matrix.replicateRow (Fin 1) xs)
        (Matrix.replicateRow (Fin 1) (fun j ↦ multiscaleTargetFun (xs j)))) :=
  convexOn_elmSquaredLoss φ W b (Matrix.replicateRow (Fin 1) xs)
    (Matrix.replicateRow (Fin 1) (fun j ↦ multiscaleTargetFun (xs j)))

/-- Global convexity in $\beta$ of the squared Frobenius Hadamard-encoded ELM batch loss
`encodedElmSquaredLoss` on arbitrary finite sample grids `xs : Fin n → ℝ` of
`multiscaleTargetFun` (Section 5.3, Eq. (12)). -/
theorem convexOn_multiscaleTargetFun_encodedElmSquaredLoss (φ : ℝ → ℝ) {M n : ℕ}
    (W : Matrix (Fin M) (Fin 1) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (xs : Fin n → ℝ) :
    ConvexOn ℝ Set.univ
      (encodedElmSquaredLoss φ W b E (Matrix.replicateRow (Fin 1) xs)
        (Matrix.replicateRow (Fin 1) (fun j ↦ multiscaleTargetFun (xs j)))) :=
  convexOn_encodedElmSquaredLoss φ W b E (Matrix.replicateRow (Fin 1) xs)
    (Matrix.replicateRow (Fin 1) (fun j ↦ multiscaleTargetFun (xs j)))

/-- Global convexity in $\beta$ of the squared Frobenius Shifted Gaussian Encoded ELM batch loss
on arbitrary finite sample grids `xs : Fin n → ℝ` of `multiscaleTargetFun` (Section 5.3,
Eq. (12)) for any filter width $d \in \mathbb{R}$. -/
theorem convexOn_multiscaleTargetFun_shiftedGaussianElmSquaredLoss (φ : ℝ → ℝ) {L n : ℕ}
    (W : Matrix (Fin (L + 1)) (Fin 1) ℝ) (b : Fin (L + 1) → ℝ)
    (d : ℝ) (xs : Fin n → ℝ) :
    ConvexOn ℝ Set.univ
      (encodedElmSquaredLoss φ W b
        (Matrix.of fun i j ↦ shiftedGaussian d (xs j - uniformShiftGrid L i))
        (Matrix.replicateRow (Fin 1) xs)
        (Matrix.replicateRow (Fin 1) (fun j ↦ multiscaleTargetFun (xs j)))) :=
  convexOn_multiscaleTargetFun_encodedElmSquaredLoss φ W b _ xs

end Papers.arxiv_2508_05921

end
