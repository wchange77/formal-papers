module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei
   Lin, "Neural Event-Triggered Control with Optimal Scheduling", arXiv:2507.14653,
   https://arxiv.org/abs/2507.14653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Analysis.ODE.ControlBarrier
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Geometry.Neuromanifold.Activation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neural Architectures, Spectral Lipschitz Bounds, UMNN Class-$\mathcal{K}$ Maps, and Losses

Formalizes the neural certificate and controller architectures, global Lipschitz bounds via
matrix $L^2$-operator (spectral) norms, UMNN class-$\mathcal{K}$ / $\mathcal{K}_\infty$
integral parameterizations, and training loss objectives for Neural Event-Triggered Control
with Optimal Scheduling (`arXiv:2507.14653`), under standard Lean axioms.

## Main declarations

- **ICNN Lyapunov**: `icnnCandidate`, `icnnSmoothLyapunov`, `icnnCandidate_zero`,
  `icnnSmoothLyapunov_zero`, `mul_norm_sq_le_icnnSmoothLyapunov`, `icnnSmoothLyapunov_nonneg`,
  `convexOn_icnnCandidate`, `convexOn_icnnCandidate_relu`, `convexOn_icnnSmoothLyapunov`,
  `convexOn_icnnSmoothLyapunov_euclidean`.
- **Quad-NLC Lyapunov**: `quadNlcLyapunov`, `quadNlcLyapunov_nonneg`, `quadNlcLyapunov_self`,
  `quadNlcLyapunov_eq_norm_sq`, `quadNlcLyapunov_eq_dotProduct`, `quadNlcLyapunov_le_opNorm_sq`,
  `mlpMatrix`, `continuous_mlpMatrix`, `continuous_quadNlcLyapunov`.
- **UMNN class-$\mathcal{K}$**: `realElu`, `continuous_realElu`, `strictMono_realElu`,
  `one_add_realElu_pos`, `umnnClassK`, `umnnClassK_zero`, `hasDerivAt_umnnClassK`,
  `continuousOn_umnnClassK_Ici`, `isClassK_umnnClassK`, `isClassKInf_umnnClassK_and_inv_lipschitz`,
  `isClassKInf_umnnClassK_of_exists`, `umnnIntegrandSpec`, `umnnIntegrandNet`,
  `continuous_umnnIntegrandNet`, `umnnIntegrandNet_pos`, `isClassK_umnnClassK_net`,
  `isClassKInf_umnnClassK_net_of_bddBelow`, `isClassKInf_umnnClassK_net_of_nonneg_outWeight`.
- **Spectral-norm controllers**: `controlNetDiag`, `controlNetDiag_self`, `controlNetSub`,
  `controlNetSub_self`, `mlpGlobalLip`, `lipschitzWith_mlp_realize`,
  `lipschitzWith_relu_mlp_realize`, `lipschitzWith_tanh_mlp_realize`,
  `lipschitzWith_controlNetSub`, `spectralRegLoss`, `spectralRegLoss_nonneg`,
  `prod_opNorm_le_spectralRegLoss_rpow`, `mlpGlobalLip_le_spectralRegLoss_rpow`.
- **Training losses**: `stabLoss`, `stabLoss_nonneg`, `stabLoss_eq_zero_iff`, `mcStabLoss`,
  `mcStabLoss_nonneg`, `mcStabLoss_eq_zero_iff`, `invIntegrandLoss`, `invIntegrandLoss_nonneg`,
  `invIntegrandLoss_le_inv_of_lower_bound`, `eventLoss`, `eventLoss_nonneg`, `warmupLoss`,
  `warmupLoss_nonneg`, `pathIntegralLoss`, `pathIntegralLoss_nonneg`,
  `warmupLoss_le_pathIntegralLoss`, `monteCarloLoss`, `monteCarloLoss_nonneg`.
- **Witnesses & errata**: `not_isClassK_umnnClassK_rawElu`, `architectures_witness_fin2`.

## Source correspondence

Anchored to `example_paper.tex`:
- Section 3.1: `icnnCandidate`, `controlNetDiag`, `controlNetSub`, `spectralRegLoss`, `stabLoss`,
  `eventLoss`, `pathIntegralLoss`.
- Section 3.2: `umnnClassK`, `isClassK_umnnClassK`, `isClassKInf_umnnClassK_and_inv_lipschitz`,
  `mcStabLoss`, `invIntegrandLoss`, `monteCarloLoss`.
- Appendix A.2: `warmupLoss`.
- Appendix A.3.1: `icnnSmoothLyapunov`, `realElu`, `umnnIntegrandSpec`, `umnnIntegrandNet`,
  `not_isClassK_umnnClassK_rawElu`, `mlpGlobalLip`, `lipschitzWith_mlp_realize`,
  `lipschitzWith_relu_mlp_realize`, `lipschitzWith_tanh_mlp_realize`,
  `prod_opNorm_le_spectralRegLoss_rpow`.
- Appendix A.3.2–A.3.4: `quadNlcLyapunov`, `mlpMatrix`.

## Formalization Notes

* Appendix A.3.1 (class-$\mathcal{K}$ network display): the displayed last layer writes
  $q_k = \mathrm{ELU}(W_{k-1} q_{k-1} + b_{k-1})$ without the $+ 1$ shift from the UMNN
  construction, whereas Section 3.2 specifies $q_{\theta_\alpha}(\cdot) \ge 0$. Since
  $\mathrm{ELU}$ takes negative values on $(-\infty, 0)$, the unshifted integral need not belong
  to class $\mathcal{K}$ (`not_isClassK_umnnClassK_rawElu`); `umnnIntegrandNet` uses the
  strictly positive $1 + \mathrm{ELU}$ integrand.
-/

public section
noncomputable section

open scoped NNReal RealInnerProductSpace Gradient Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_14653

/-! ### 1. ICNN Lyapunov Parameterization -/

section ICNNLyapunov
variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ} (net : Optimization.Ficnn nIn 1 width)

private lemma convexOn_sum_sq_fin (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (x i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hid : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
      a * b * (x i - y i) ^ 2 := by
    rw [← mul_one (a * (x i) ^ 2 + b * (y i) ^ 2), ← hab]
    ring
  have hnonneg : 0 ≤ a * b * (x i - y i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_eps_norm_sq (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ ε * ‖WithLp.toLp 2 x‖ ^ 2) := by
  have hsq : ∀ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := fun x ↦ by
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simp_rw [hsq]
  exact (convexOn_sum_sq_fin n).smul hε

/-- Unsmoothed ICNN Lyapunov candidate `V(x) = ICNN(x) - ICNN(0) + ε ‖x‖²`. -/
@[expose, nolint defsWithUnderscore]
def icnnCandidate (σ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin nIn)) : ℝ :=
  (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2
theorem icnnCandidate_def (σ : ℝ → ℝ) (ε : ℝ) : icnnCandidate net σ ε =
    fun x ↦ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem icnnCandidate_apply (σ : ℝ → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    icnnCandidate net σ ε x = (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := rfl

/-- Smoothed ICNN Lyapunov candidate `V(x) = σ(ICNN(x) - ICNN(0)) + ε ‖x‖²`. -/
@[expose, nolint defsWithUnderscore]
def icnnSmoothLyapunov (σ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin nIn)) : ℝ :=
  σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2
theorem icnnSmoothLyapunov_def (σ : ℝ → ℝ) (ε : ℝ) : icnnSmoothLyapunov net σ ε =
    fun x ↦ σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem icnnSmoothLyapunov_apply (σ : ℝ → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    icnnSmoothLyapunov net σ ε x =
      σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := rfl

/-- The unsmoothed ICNN Lyapunov candidate vanishes at the origin. -/
theorem icnnCandidate_zero (σ : ℝ → ℝ) (ε : ℝ) : icnnCandidate net σ ε 0 = 0 := by simp

/-- The smoothed ICNN Lyapunov candidate vanishes at the origin when `σ 0 = 0`. -/
theorem icnnSmoothLyapunov_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (ε : ℝ) :
    icnnSmoothLyapunov net σ ε 0 = 0 := by simp [hσ0]

/-- When `σ` is everywhere nonnegative, `icnnSmoothLyapunov` dominates `ε ‖x‖²`. -/
theorem mul_norm_sq_le_icnnSmoothLyapunov {σ : ℝ → ℝ} (hσ_nonneg : ∀ t, 0 ≤ σ t) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) : ε * ‖x‖ ^ 2 ≤ icnnSmoothLyapunov net σ ε x := by
  rw [icnnSmoothLyapunov_apply]
  linarith [hσ_nonneg (net.evalScalar σ x.ofLp - net.evalScalar σ 0)]

/-- When `σ ≥ 0` and `0 ≤ ε`, `icnnSmoothLyapunov` is everywhere nonnegative. -/
theorem icnnSmoothLyapunov_nonneg {σ : ℝ → ℝ} (hσ_nonneg : ∀ t, 0 ≤ σ t) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin nIn)) : 0 ≤ icnnSmoothLyapunov net σ ε x :=
  (mul_nonneg hε (sq_nonneg ‖x‖)).trans (mul_norm_sq_le_icnnSmoothLyapunov net hσ_nonneg ε x)

/-- Global convexity of `icnnCandidate` on `Fin nIn → ℝ` for nonnegative weights, convex
nondecreasing `σ`, and `0 ≤ ε`. -/
theorem convexOn_icnnCandidate {σ : ℝ → ℝ} (hW : net.IsNonnegWeights)
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (fun x : Fin nIn → ℝ ↦ icnnCandidate net σ ε (WithLp.toLp 2 x)) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : Fin nIn → ℝ ↦ net.evalScalar σ x - net.evalScalar σ 0) :=
    (net.convexOn_evalScalar hW hσ_conv hσ_mono).sub (concaveOn_const _ convex_univ)
  have hsum : (fun x : Fin nIn → ℝ ↦ icnnCandidate net σ ε (WithLp.toLp 2 x)) =
      (fun x ↦ net.evalScalar σ x - net.evalScalar σ 0) +
        (fun x ↦ ε * ‖WithLp.toLp 2 x‖ ^ 2) := rfl
  rw [hsum]
  exact h1.add (convexOn_eps_norm_sq nIn hε)

/-- Global convexity of `icnnCandidate` with `Real.relu` activation, nonnegative weights, and
`0 ≤ ε`. -/
theorem convexOn_icnnCandidate_relu (hW : net.IsNonnegWeights) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ
      (fun x : Fin nIn → ℝ ↦ icnnCandidate net Real.relu ε (WithLp.toLp 2 x)) :=
  convexOn_icnnCandidate net hW Optimization.convexOn_relu Real.relu_mono hε

/-- Global convexity of `icnnSmoothLyapunov` on `Fin nIn → ℝ` for nonnegative weights, convex
nondecreasing `σ`, and `0 ≤ ε`. -/
theorem convexOn_icnnSmoothLyapunov {σ : ℝ → ℝ} (hW : net.IsNonnegWeights)
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (fun x : Fin nIn → ℝ ↦ icnnSmoothLyapunov net σ ε (WithLp.toLp 2 x)) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : Fin nIn → ℝ ↦ net.evalScalar σ x - net.evalScalar σ 0) :=
    (net.convexOn_evalScalar hW hσ_conv hσ_mono).sub (concaveOn_const _ convex_univ)
  have h2 := Optimization.convexOn_comp_monotone hσ_conv hσ_mono h1
  have hsum : (fun x : Fin nIn → ℝ ↦ icnnSmoothLyapunov net σ ε (WithLp.toLp 2 x)) =
      (fun x ↦ σ (net.evalScalar σ x - net.evalScalar σ 0)) +
        (fun x ↦ ε * ‖WithLp.toLp 2 x‖ ^ 2) := rfl
  rw [hsum]
  exact h2.add (convexOn_eps_norm_sq nIn hε)

/-- Global convexity of `icnnSmoothLyapunov` directly on `EuclideanSpace ℝ (Fin nIn)`. -/
theorem convexOn_icnnSmoothLyapunov_euclidean {σ : ℝ → ℝ} (hW : net.IsNonnegWeights)
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (icnnSmoothLyapunov net σ ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : WithLp.toLp 2 (a • x.ofLp + b • y.ofLp) = a • x + b • y := by ext i; simp
  have hineq := (convexOn_icnnSmoothLyapunov net hW hσ_conv hσ_mono hε).2
    (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab
  dsimp only at hineq
  rwa [hlin, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hineq

end ICNNLyapunov

/-! ### 2. Quad-NLC Lyapunov Function -/

section QuadNLCLyapunov
variable {L r d : ℕ}

private lemma continuous_mlp_evalPrefix (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (hact : ∀ j : Fin (L - 1), Continuous (A.activation j)) :
    ∀ i : Fin (L + 1), Continuous (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [show (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x 0) = id from
      funext (A.evalPrefix_zero θ)]
    exact continuous_id
  | succ i ih =>
    have hlayer : Continuous (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]; exact hact ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    refine continuous_pi fun j ↦ hlayer.comp ?_
    change Continuous fun x : Fin (A.width 0) → ℝ ↦
      (∑ k, (θ i).1 j k * A.evalPrefix θ x i.castSucc k) + (θ i).2 j
    have hcoord : ∀ k, Continuous fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i.castSucc k :=
      fun k ↦ (continuous_apply k).comp ih
    fun_prop

section QuadForm
variable (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin r) (Fin d) ℝ)
  (xStar : EuclideanSpace ℝ (Fin d))

/-- Quadratic-form neural Lyapunov candidate
`V(x) = (x - x*)ᵀ M(x)ᵀ M(x) (x - x*) = ∑ i, ((M x *ᵥ (x - x*).ofLp) i)²`. -/
@[expose, nolint defsWithUnderscore]
def quadNlcLyapunov (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin r, ((M x *ᵥ (x - xStar).ofLp) i) ^ 2
theorem quadNlcLyapunov_def :
    quadNlcLyapunov M xStar = fun x ↦ ∑ i : Fin r, ((M x *ᵥ (x - xStar).ofLp) i) ^ 2 := rfl
@[simp, grind =] theorem quadNlcLyapunov_apply (x : EuclideanSpace ℝ (Fin d)) :
    quadNlcLyapunov M xStar x = ∑ i : Fin r, ((M x *ᵥ (x - xStar).ofLp) i) ^ 2 := rfl

/-- `quadNlcLyapunov` is everywhere nonnegative. -/
theorem quadNlcLyapunov_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadNlcLyapunov M xStar x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `quadNlcLyapunov` vanishes at the equilibrium `xStar`. -/
theorem quadNlcLyapunov_self : quadNlcLyapunov M xStar xStar = 0 := by simp

/-- `quadNlcLyapunov` equals the squared Euclidean norm `‖M(x)(x - x*)‖²`. -/
theorem quadNlcLyapunov_eq_norm_sq (x : EuclideanSpace ℝ (Fin d)) : quadNlcLyapunov M xStar x =
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M x *ᵥ (x - xStar).ofLp)‖ ^ 2 := by
  rw [quadNlcLyapunov_apply, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Matrix quadratic-form identity
`quadNlcLyapunov M xStar x = (x - x*) ⬝ᵥ (M xᵀ * M x) *ᵥ (x - x*)`. -/
theorem quadNlcLyapunov_eq_dotProduct (x : EuclideanSpace ℝ (Fin d)) :
    quadNlcLyapunov M xStar x = (x - xStar).ofLp ⬝ᵥ ((M x)ᵀ * M x) *ᵥ (x - xStar).ofLp := by
  rw [quadNlcLyapunov_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- Spectral operator-norm bound `quadNlcLyapunov M xStar x ≤ ‖M x‖² ‖x - x*‖²`. -/
theorem quadNlcLyapunov_le_opNorm_sq (x : EuclideanSpace ℝ (Fin d)) :
    quadNlcLyapunov M xStar x ≤ ‖M x‖ ^ 2 * ‖x - xStar‖ ^ 2 := by
  rw [quadNlcLyapunov_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (M x) (x - xStar)) 2

end QuadForm

section MLPMatrix

variable (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (θ : A.Parameters)
  (hin : A.width 0 = d) (hout : A.width (Fin.last (L + 1)) = r * d)

/-- Reshapes the `r * d`-dimensional output of an MLP `A : MLPSpec ℝ (L + 1)` into an `r × d`
matrix `M(x)` for Quad-NLC Lyapunov parameterizations. -/
@[expose, nolint defsWithUnderscore]
def mlpMatrix (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm (finProdFinEquiv (i, j)))
theorem mlpMatrix_def : mlpMatrix A θ hin hout = fun x ↦ Matrix.of fun i j ↦
    A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm (finProdFinEquiv (i, j))) := rfl
@[simp, grind =] theorem mlpMatrix_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) (j : Fin d) :
    mlpMatrix A θ hin hout x i j =
      A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm (finProdFinEquiv (i, j))) := rfl

/-- `mlpMatrix` is continuous whenever all hidden activations of `A` are continuous. -/
theorem continuous_mlpMatrix (hact : ∀ j : Fin L, Continuous (A.activation j)) :
    Continuous (mlpMatrix A θ hin hout) := by
  have hreal : Continuous (fun x : Fin (A.width 0) → ℝ ↦ A.realize θ x) := by
    rw [show (fun x : Fin (A.width 0) → ℝ ↦ A.realize θ x) =
      fun x ↦ A.evalPrefix θ x (Fin.last (L + 1)) from funext (A.realize_def θ)]
    exact continuous_mlp_evalPrefix A θ (fun j ↦ hact ⟨j.1, by simp⟩) (Fin.last (L + 1))
  have hin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ∘ Fin.cast hin) :=
    continuous_pi fun k ↦ (continuous_apply (Fin.cast hin k)).comp
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm (finProdFinEquiv (i, j)))
  exact (continuous_apply _).comp (hreal.comp hin_cont)

end MLPMatrix

/-- `quadNlcLyapunov M xStar` is continuous whenever `M` is continuous. -/
theorem continuous_quadNlcLyapunov {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin r) (Fin d) ℝ}
    (hM : Continuous M) (xStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (quadNlcLyapunov M xStar) := by
  have hcoordM : ∀ i j, Continuous fun x ↦ M x i j :=
    fun i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp hM))
  have hcoordX : ∀ j, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j :=
    fun j ↦ (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  simp_rw [quadNlcLyapunov_def, Matrix.mulVec, dotProduct, PiLp.sub_apply]
  fun_prop

end QuadNLCLyapunov

/-! ### 3. UMNN Class-$\mathcal{K}$ Networks -/

section UMNNClassK

/-- Scalar Exponential Linear Unit `ELU(x) = x` for `x ≥ 0` and `exp(x) - 1` for `x < 0`. -/
@[expose, nolint defsWithUnderscore]
def realElu (x : ℝ) : ℝ := if 0 ≤ x then x else Real.exp x - 1
theorem realElu_def : realElu = fun x : ℝ ↦ if 0 ≤ x then x else Real.exp x - 1 := rfl
@[simp, grind =] theorem realElu_apply (x : ℝ) :
    realElu x = if 0 ≤ x then x else Real.exp x - 1 := rfl

/-- On nonnegative inputs, `realElu x = x`. -/
theorem realElu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realElu x = x := by
  rw [realElu_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On negative inputs, `realElu x = Real.exp x - 1`. -/
theorem realElu_of_neg {x : ℝ} (hx : x < 0) : realElu x = Real.exp x - 1 := by
  rw [realElu_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge

/-- `realElu` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_realElu : Continuous realElu := by
  change Continuous fun x : ℝ ↦ if 0 ≤ x then x else Real.exp x - 1
  refine Continuous.if (fun x hx ↦ ?_) continuous_id (Real.continuous_exp.sub continuous_const)
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx; simp [hx]

/-- `realElu` is strictly increasing on `ℝ`. -/
theorem strictMono_realElu : StrictMono realElu := by
  intro x y hxy
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [realElu_of_nonneg hx, realElu_of_nonneg hy]; exact hxy
  · linarith
  · push Not at hx; rw [realElu_of_neg hx, realElu_of_nonneg hy]
    linarith [Real.exp_lt_one_iff.mpr hx]
  · push Not at hx hy; rw [realElu_of_neg hx, realElu_of_neg hy]
    linarith [Real.exp_lt_exp.mpr hxy]

/-- `1 + realElu x` is strictly positive for every `x : ℝ`. -/
theorem one_add_realElu_pos (x : ℝ) : 0 < 1 + realElu x := by
  by_cases hx : 0 ≤ x
  · rw [realElu_of_nonneg hx]; linarith
  · push Not at hx; rw [realElu_of_neg hx]; linarith [Real.exp_pos x]

/-- Unconstrained Monotonic Neural Network (UMNN) class-$\mathcal{K}$ integral
`α(x) = ∫ s in 0..x, q(s)`. -/
@[expose, nolint defsWithUnderscore]
def umnnClassK (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, q s
theorem umnnClassK_def (q : ℝ → ℝ) : umnnClassK q = fun x ↦ ∫ s in (0 : ℝ)..x, q s := rfl
theorem umnnClassK_apply (q : ℝ → ℝ) (x : ℝ) : umnnClassK q x = ∫ s in (0 : ℝ)..x, q s := rfl

/-- Every UMNN integral vanishes at `0`. -/
@[simp, grind =] theorem umnnClassK_zero (q : ℝ → ℝ) : umnnClassK q 0 = 0 := by
  rw [umnnClassK_apply, intervalIntegral.integral_same]

/-- By the fundamental theorem of calculus, `umnnClassK q` has derivative `q x` at every `x`
when `q` is continuous. -/
theorem hasDerivAt_umnnClassK {q : ℝ → ℝ} (hq : Continuous q) (x : ℝ) :
    HasDerivAt (umnnClassK q) (q x) x := by
  change HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, q s) (q x) x
  exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 x)
    (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt

/-- If `q` is continuous on `[0, ∞)`, then `umnnClassK q` is continuous on `[0, ∞)`. -/
theorem continuousOn_umnnClassK_Ici {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Ici 0)) :
    ContinuousOn (umnnClassK q) (Set.Ici 0) := by
  intro x₀ hx₀
  have hx₀' : 0 ≤ x₀ := Set.mem_Ici.mp hx₀
  have hsub : Set.Icc 0 (x₀ + 1) ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  have hint : IntervalIntegrable q MeasureTheory.volume 0 (x₀ + 1) :=
    (hq.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have hcont_on : ContinuousOn (umnnClassK q) (Set.uIcc 0 (x₀ + 1)) := by
    simpa only [umnnClassK_def] using
      intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  have hu : Set.uIcc 0 (x₀ + 1) = Set.Icc 0 (x₀ + 1) := Set.uIcc_of_le (by linarith)
  have hx₀_uIcc : x₀ ∈ Set.uIcc 0 (x₀ + 1) := by rw [hu]; exact ⟨hx₀', by linarith⟩
  have hnhds : Set.uIcc 0 (x₀ + 1) ∈ nhdsWithin x₀ (Set.Ici 0) := by
    rw [hu, mem_nhdsWithin]
    refine ⟨Set.Iio (x₀ + 1), isOpen_Iio, lt_add_one x₀, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact (hcont_on x₀ hx₀_uIcc).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)

private lemma umnnClassK_sub_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Ici 0))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    IntervalIntegrable q MeasureTheory.volume r₁ r₂ ∧
      umnnClassK q r₂ - umnnClassK q r₁ = ∫ s in r₁..r₂, q s := by
  have hsub0 : Set.Icc 0 r₁ ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  have hsub12 : Set.Icc r₁ r₂ ⊆ Set.Ici 0 := fun _ ht ↦ hr₁.trans ht.1
  have h1 : IntervalIntegrable q MeasureTheory.volume 0 r₁ :=
    (hq.mono hsub0).intervalIntegrable_of_Icc hr₁
  have h2 : IntervalIntegrable q MeasureTheory.volume r₁ r₂ :=
    (hq.mono hsub12).intervalIntegrable_of_Icc hr
  refine ⟨h2, ?_⟩
  rw [umnnClassK_apply, umnnClassK_apply, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    add_sub_cancel_left]

/-- Any integrand `q` that is continuous and strictly positive on `[0, ∞)` produces an
`ODE.IsClassK` function `umnnClassK q`. -/
theorem isClassK_umnnClassK {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Ici 0))
    (hq_pos : ∀ s ≥ 0, 0 < q s) : ODE.IsClassK (umnnClassK q) := by
  refine ⟨continuousOn_umnnClassK_Ici hq, umnnClassK_zero q, fun r₁ hr₁ r₂ _ hr ↦ ?_⟩
  have hr₁' : 0 ≤ r₁ := Set.mem_Ici.mp hr₁
  obtain ⟨h2, hsub⟩ := umnnClassK_sub_eq hq hr₁' hr.le
  have hpos : 0 < ∫ s in r₁..r₂, q s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ hq_pos s (hr₁'.trans hs.1.le)) hr
  linarith

/-- If `q` is continuous on `[0, ∞)` and uniformly bounded below by `δ > 0`, then `umnnClassK q`
belongs to `ODE.IsClassKInf` and satisfies the inverse Lipschitz bound
`r₂ - r₁ ≤ δ⁻¹ * (umnnClassK q r₂ - umnnClassK q r₁)` for `0 ≤ r₁ ≤ r₂`. -/
theorem isClassKInf_umnnClassK_and_inv_lipschitz {q : ℝ → ℝ}
    (hq : ContinuousOn q (Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ) (hq_lb : ∀ s ≥ 0, δ ≤ q s) :
    ODE.IsClassKInf (umnnClassK q) ∧
      ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ δ⁻¹ * (umnnClassK q r₂ - umnnClassK q r₁) := by
  have hk := isClassK_umnnClassK hq (fun s hs ↦ lt_of_lt_of_le hδ (hq_lb s hs))
  have hdiff : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → δ * (r₂ - r₁) ≤ umnnClassK q r₂ - umnnClassK q r₁ := by
    intro r₁ r₂ hr₁ hr
    obtain ⟨h2, hsub⟩ := umnnClassK_sub_eq hq hr₁ hr
    rw [hsub]
    have hmono := intervalIntegral.integral_mono_on hr intervalIntegrable_const h2
      fun s hs ↦ hq_lb s (hr₁.trans hs.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r₂ - r₁) δ] using hmono
  have htend : Filter.Tendsto (umnnClassK q) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' (l := Filter.atTop) (f₁ := fun r ↦ δ * r) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
      simpa only [sub_zero, umnnClassK_zero] using hdiff 0 r le_rfl hr
    · simpa only [mul_comm, id_eq] using Filter.Tendsto.const_mul_atTop hδ Filter.tendsto_id
  exact ⟨⟨hk, htend⟩, fun r₁ r₂ hr₁ hr ↦
    (le_inv_mul_iff₀ hδ).mpr (by linarith [hdiff r₁ r₂ hr₁ hr])⟩

/-- Existential form of `isClassKInf_umnnClassK_and_inv_lipschitz`. -/
theorem isClassKInf_umnnClassK_of_exists {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Ici 0))
    (hq_lb : ∃ δ > 0, ∀ s ≥ 0, δ ≤ q s) : ODE.IsClassKInf (umnnClassK q) := by
  obtain ⟨δ, hδ, hlb⟩ := hq_lb
  exact (isClassKInf_umnnClassK_and_inv_lipschitz hq hδ hlb).1

section UMNNNetwork
variable {k : ℕ} (d : Fin (k + 3) → ℕ)

/-- Depth-`(k + 2)` ReLU MLP specification used for the UMNN integrand network. -/
@[expose, nolint defsWithUnderscore]
def umnnIntegrandSpec : TauCeti.Neuromanifold.MLPSpec ℝ (k + 2) where
  width := d
  activation _ := Real.relu
theorem umnnIntegrandSpec_def :
    umnnIntegrandSpec d = { width := d, activation := fun _ ↦ Real.relu } := rfl
@[simp, grind =] theorem umnnIntegrandSpec_width : (umnnIntegrandSpec d).width = d := rfl
@[simp, grind =] theorem umnnIntegrandSpec_activation (j : Fin (k + 1)) :
    (umnnIntegrandSpec d).activation j = Real.relu := rfl

variable (hd0 : d 0 = 1) (hdlast : d (Fin.last (k + 2)) = 1)
  (θ : (umnnIntegrandSpec d).Parameters)

/-- UMNN integrand `q(s) = 1 + ELU(MLP(s))` built from `umnnIntegrandSpec d`. -/
@[expose, nolint defsWithUnderscore]
def umnnIntegrandNet (s : ℝ) : ℝ :=
  1 + realElu
    ((umnnIntegrandSpec d).realize θ ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.cast hdlast.symm 0))
theorem umnnIntegrandNet_def : umnnIntegrandNet d hd0 hdlast θ = fun s ↦ 1 + realElu
    ((umnnIntegrandSpec d).realize θ ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0)
      (Fin.cast hdlast.symm 0)) := rfl
@[simp, grind =] theorem umnnIntegrandNet_apply (s : ℝ) :
    umnnIntegrandNet d hd0 hdlast θ s = 1 + realElu ((umnnIntegrandSpec d).realize θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.cast hdlast.symm 0)) := rfl

/-- The UMNN integrand network `umnnIntegrandNet` is continuous on `ℝ`. -/
theorem continuous_umnnIntegrandNet : Continuous (umnnIntegrandNet d hd0 hdlast θ) := by
  have hreal : Continuous fun x : Fin ((umnnIntegrandSpec d).width 0) → ℝ ↦
      (umnnIntegrandSpec d).realize θ x := by
    rw [show (fun x : Fin ((umnnIntegrandSpec d).width 0) → ℝ ↦
        (umnnIntegrandSpec d).realize θ x) =
      fun x ↦ (umnnIntegrandSpec d).evalPrefix θ x (Fin.last (k + 2)) from
      funext ((umnnIntegrandSpec d).realize_def θ)]
    exact continuous_mlp_evalPrefix (umnnIntegrandSpec d) θ (fun _ ↦ Real.continuous_relu)
      (Fin.last (k + 2))
  have hin : Continuous fun s : ℝ ↦ ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) :=
    continuous_pi fun _ ↦ continuous_id
  change Continuous fun s ↦ 1 + realElu
    ((umnnIntegrandSpec d).realize θ ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0)
      (Fin.cast hdlast.symm 0))
  have hout : Continuous fun s : ℝ ↦ (umnnIntegrandSpec d).realize θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.cast hdlast.symm 0) :=
    (continuous_apply _).comp (hreal.comp hin)
  fun_prop

/-- The UMNN integrand network `umnnIntegrandNet` is strictly positive everywhere on `ℝ`. -/
theorem umnnIntegrandNet_pos (s : ℝ) : 0 < umnnIntegrandNet d hd0 hdlast θ s :=
  one_add_realElu_pos _

/-- Integrating `umnnIntegrandNet` from `0` yields an `ODE.IsClassK` function for every
parameter vector `θ`. -/
theorem isClassK_umnnClassK_net :
    ODE.IsClassK (umnnClassK (umnnIntegrandNet d hd0 hdlast θ)) :=
  isClassK_umnnClassK (continuous_umnnIntegrandNet d hd0 hdlast θ).continuousOn
    fun s _ ↦ umnnIntegrandNet_pos d hd0 hdlast θ s

/-- If the pre-ELU output of `umnnIntegrandNet` is bounded below on `[0, ∞)`, then its integral
belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_umnnClassK_net_of_bddBelow
    (hbd : ∃ M : ℝ, ∀ s ≥ 0, M ≤ (umnnIntegrandSpec d).realize θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.cast hdlast.symm 0)) :
    ODE.IsClassKInf (umnnClassK (umnnIntegrandNet d hd0 hdlast θ)) := by
  obtain ⟨M, hM⟩ := hbd
  refine (isClassKInf_umnnClassK_and_inv_lipschitz
    (continuous_umnnIntegrandNet d hd0 hdlast θ).continuousOn
    (one_add_realElu_pos M) fun s hs ↦ ?_).1
  rw [umnnIntegrandNet_apply]
  linarith [strictMono_realElu.monotone (hM s hs)]

/-- If the output layer weights of `umnnIntegrandSpec d` are nonnegative, then the ReLU hidden
activations force the pre-ELU output to be bounded below by the output bias, so `umnnClassK`
automatically belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_umnnClassK_net_of_nonneg_outWeight
    (hout : ∀ j, 0 ≤ (θ (Fin.last (k + 1))).1 (Fin.cast hdlast.symm 0) j) :
    ODE.IsClassKInf (umnnClassK (umnnIntegrandNet d hd0 hdlast θ)) := by
  let b₀ : ℝ := (θ (Fin.last (k + 1))).2 (Fin.cast hdlast.symm 0)
  refine isClassKInf_umnnClassK_net_of_bddBelow d hd0 hdlast θ ⟨b₀, fun s _ ↦ ?_⟩
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ, Pi.add_apply]
  have hhid_nonneg : ∀ j, 0 ≤ (umnnIntegrandSpec d).evalPrefix θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.last (k + 1)).castSucc j := by
    intro j
    let idx : Fin (k + 2) := ⟨k, by omega⟩
    change 0 ≤ (umnnIntegrandSpec d).evalPrefix θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) idx.succ j
    rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
      (umnnIntegrandSpec d).layerActivation_of_lt idx (by simp [idx])]
    exact Real.relu_nonneg _
  have hdot : 0 ≤ ((θ (Fin.last (k + 1))).1 *ᵥ (umnnIntegrandSpec d).evalPrefix θ
      ((fun _ : Fin 1 ↦ s) ∘ Fin.cast hd0) (Fin.last (k + 1)).castSucc)
      (Fin.cast hdlast.symm 0) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hout j) (hhid_nonneg j)
  linarith

end UMNNNetwork
end UMNNClassK

/-! ### 4. Spectral-Norm Control Networks and Global Lipschitz Bounds -/

section SpectralControlNetworks
variable {L d : ℕ}

section ParameterizedControllers
variable (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (θ : A.Parameters)
  (hin : A.width 0 = d) (hout : A.width (Fin.last (L + 1)) = d)
  (xStar : EuclideanSpace ℝ (Fin d))

/-- Diagonal-factored neural controller `u(x) = diag(x - x*) NN(x)` vanishing at `x*`. -/
@[expose, nolint defsWithUnderscore]
def controlNetDiag (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    (x.ofLp i - xStar.ofLp i) * A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm i)
theorem controlNetDiag_def : controlNetDiag A θ hin hout xStar = fun x ↦ WithLp.toLp 2 fun i ↦
    (x.ofLp i - xStar.ofLp i) * A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm i) := rfl
@[simp, grind =] theorem controlNetDiag_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    controlNetDiag A θ hin hout xStar x i =
      (x.ofLp i - xStar.ofLp i) * A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm i) := rfl

/-- `controlNetDiag` vanishes at the equilibrium `xStar`. -/
theorem controlNetDiag_self : controlNetDiag A θ hin hout xStar xStar = 0 := by ext i; simp

/-- Difference-parameterized neural controller `u(x) = NN(x) - NN(x*)` vanishing at `x*`. -/
@[expose, nolint defsWithUnderscore]
def controlNetSub (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    (A.realize θ (x.ofLp ∘ Fin.cast hin) ∘ Fin.cast hout.symm -
      A.realize θ (xStar.ofLp ∘ Fin.cast hin) ∘ Fin.cast hout.symm)
theorem controlNetSub_def : controlNetSub A θ hin hout xStar = fun x ↦ WithLp.toLp 2
    (A.realize θ (x.ofLp ∘ Fin.cast hin) ∘ Fin.cast hout.symm -
      A.realize θ (xStar.ofLp ∘ Fin.cast hin) ∘ Fin.cast hout.symm) := rfl
@[simp, grind =] theorem controlNetSub_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    controlNetSub A θ hin hout xStar x i =
      A.realize θ (x.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm i) -
        A.realize θ (xStar.ofLp ∘ Fin.cast hin) (Fin.cast hout.symm i) := rfl

/-- `controlNetSub` vanishes at the equilibrium `xStar`. -/
theorem controlNetSub_self : controlNetSub A θ hin hout xStar xStar = 0 := by ext i; simp

end ParameterizedControllers

section MLPBounds
variable (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (θ : A.Parameters)

/-- Global Lipschitz bound `(∏ i, ‖W_i‖₊) * (∏ j, K_act j)` for an `MLPSpec ℝ (L + 1)`. -/
@[expose, nolint defsWithUnderscore]
def mlpGlobalLip (K_act : Fin L → ℝ≥0) : ℝ≥0 :=
  (∏ i : Fin (L + 1), ‖(θ i).1‖₊) * (∏ j : Fin L, K_act j)
theorem mlpGlobalLip_def (K_act : Fin L → ℝ≥0) :
    mlpGlobalLip A θ K_act = (∏ i : Fin (L + 1), ‖(θ i).1‖₊) * (∏ j : Fin L, K_act j) := rfl
@[simp, grind =] theorem mlpGlobalLip_apply (K_act : Fin L → ℝ≥0) :
    mlpGlobalLip A θ K_act = (∏ i : Fin (L + 1), ‖(θ i).1‖₊) * (∏ j : Fin L, K_act j) := rfl

private lemma lipschitzWith_comp_euclideanSpace {m : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) :
    LipschitzWith K (fun v : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (σ ∘ v.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg K.coe_nonneg (norm_nonneg (u - v)))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |σ (u.ofLp i) - σ (v.ofLp i)| ≤ K * |u.ofLp i - v.ofLp i| := by
    simpa [Real.dist_eq] using hσ.dist_le_mul (u.ofLp i) (v.ofLp i)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  simpa only [PiLp.sub_apply, Function.comp_def, PiLp.toLp_apply, sq_abs, mul_pow] using h2

private lemma lipschitzWith_affine_euclideanSpace {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : LipschitzWith ‖W‖₊
      (fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (W *ᵥ v.ofLp + b)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : WithLp.toLp 2 (W *ᵥ u.ofLp + b) - WithLp.toLp 2 (W *ᵥ v.ofLp + b) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm (W *ᵥ (u - v).ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [hsub]
  exact Matrix.l2_opNorm_mulVec W (u - v)

private def prefixLip (K_act : Fin L → ℝ≥0) : Fin (L + 1) → ℝ≥0 :=
  Fin.induction 1 fun j acc ↦ (K_act j * ‖(θ j.castSucc).1‖₊) * acc

private lemma prefixLip_eq_prod (K_act : Fin L → ℝ≥0) (i : Fin (L + 1)) : prefixLip A θ K_act i =
    ∏ j : Fin L, if (j : ℕ) < i then K_act j * ‖(θ j.castSucc).1‖₊ else 1 := by
  induction i using Fin.induction with
  | zero => simp [prefixLip]
  | succ k ih =>
    dsimp only [prefixLip]
    rw [Fin.induction_succ]
    change K_act k * ‖(θ k.castSucc).1‖₊ * prefixLip A θ K_act k.castSucc = _
    rw [ih]
    have hsplit : (∏ j : Fin L, if (j : ℕ) < k.succ then K_act j * ‖(θ j.castSucc).1‖₊ else 1) =
        ∏ j : Fin L, (if j = k then K_act j * ‖(θ j.castSucc).1‖₊ else 1) *
          (if (j : ℕ) < k.castSucc then K_act j * ‖(θ j.castSucc).1‖₊ else 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
      · have hne : j ≠ k := fun h ↦ by simp [h] at hlt
        simp [hlt, hne, show (j : ℕ) < (k : ℕ) + 1 by omega]
      · simp [Fin.ext heq]
      · have hne : j ≠ k := fun h ↦ by simp [h] at hgt
        simp [hne, hgt.not_gt, show ¬ ((j : ℕ) < (k : ℕ) + 1) by omega]
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp

/-- Global Lipschitz bound for an MLP realization in terms of the spectral operator norms of its
weight matrices and the Lipschitz constants of its hidden activations. -/
theorem lipschitzWith_mlp_realize {K_act : Fin L → ℝ≥0}
    (hact : ∀ j : Fin L, LipschitzWith (K_act j) (A.activation j)) :
    LipschitzWith (mlpGlobalLip A θ K_act)
      (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ x.ofLp)) := by
  have hpref : ∀ i : Fin (L + 1), LipschitzWith (prefixLip A θ K_act i)
      (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
        WithLp.toLp 2 (A.evalPrefix θ x.ofLp i.castSucc)) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have hid : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
          WithLp.toLp 2 (A.evalPrefix θ x.ofLp (0 : Fin (L + 1)).castSucc)) = id := by
        ext x r; simp
      have hp0 : prefixLip A θ K_act 0 = 1 := Fin.induction_zero ..
      rw [hp0, hid]
      exact LipschitzWith.id
    | succ j ih =>
      have hsucc : prefixLip A θ K_act j.succ =
          (K_act j * ‖(θ j.castSucc).1‖₊) * prefixLip A θ K_act j.castSucc :=
        Fin.induction_succ ..
      rw [hsucc]
      have hcomp := (lipschitzWith_comp_euclideanSpace (m := A.width j.castSucc.succ)
        (hact j)).comp (lipschitzWith_affine_euclideanSpace (θ j.castSucc).1 (θ j.castSucc).2)
      have hfull := hcomp.comp ih
      have heq : ((fun v : EuclideanSpace ℝ (Fin (A.width j.castSucc.succ)) ↦
            WithLp.toLp 2 (A.activation j ∘ v.ofLp)) ∘
          (fun v : EuclideanSpace ℝ (Fin (A.width j.castSucc.castSucc)) ↦
            WithLp.toLp 2 ((θ j.castSucc).1 *ᵥ v.ofLp + (θ j.castSucc).2)) ∘
          (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
            WithLp.toLp 2 (A.evalPrefix θ x.ofLp j.castSucc.castSucc))) =
          fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
            WithLp.toLp 2 (A.evalPrefix θ x.ofLp j.succ.castSucc) := by
        ext x r
        simp only [Function.comp_apply, WithLp.ofLp_toLp, Pi.add_apply]
        change A.activation j
            (((θ j.castSucc).1 *ᵥ A.evalPrefix θ x.ofLp j.castSucc.castSucc) r +
              (θ j.castSucc).2 r) =
          A.evalPrefix θ x.ofLp j.castSucc.succ r
        rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
          TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc]
      rwa [← heq]
  have hlast := (lipschitzWith_affine_euclideanSpace (θ (Fin.last L)).1
    (θ (Fin.last L)).2).comp (hpref (Fin.last L))
  have hlip_eq : ‖(θ (Fin.last L)).1‖₊ * prefixLip A θ K_act (Fin.last L) =
      mlpGlobalLip A θ K_act := by
    rw [prefixLip_eq_prod, mlpGlobalLip_apply, Fin.prod_univ_castSucc]
    have hprod : (∏ j : Fin L, if (j : ℕ) < Fin.last L then K_act j * ‖(θ j.castSucc).1‖₊ else 1) =
        (∏ j : Fin L, K_act j) * (∏ j : Fin L, ‖(θ j.castSucc).1‖₊) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
    rw [hprod]; ring
  have heq_real : ((fun v : EuclideanSpace ℝ (Fin (A.width (Fin.last L).castSucc)) ↦
        WithLp.toLp 2 ((θ (Fin.last L)).1 *ᵥ v.ofLp + (θ (Fin.last L)).2)) ∘
      (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
        WithLp.toLp 2 (A.evalPrefix θ x.ofLp (Fin.last L).castSucc))) =
      fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ x.ofLp) := by
    ext x r
    change ((θ (Fin.last L)).1 *ᵥ A.evalPrefix θ x.ofLp (Fin.last L).castSucc +
        (θ (Fin.last L)).2) r = A.realize θ x.ofLp r
    rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]
  rw [← heq_real]
  exact hlast.weaken hlip_eq.le

/-- Concrete spectral Lipschitz bound for ReLU MLPs (`K_act = 1`). -/
theorem lipschitzWith_relu_mlp_realize (hact : ∀ j : Fin L, A.activation j = Real.relu) :
    LipschitzWith (mlpGlobalLip A θ (fun _ ↦ 1))
      (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ x.ofLp)) :=
  lipschitzWith_mlp_realize A θ fun j ↦ by rw [hact j]; exact Real.lipschitzWith_relu

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  have hderiv : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    intro t
    have hq := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have hsq : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      simpa only [← sq] using Real.cosh_sq_sub_sinh_sq t
    have heq : Real.sinh / Real.cosh = Real.tanh :=
      funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
    rw [heq, hsq] at hq
    exact hq
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
  rw [(hderiv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  have hge : (1 : ℝ) ≤ Real.cosh t ^ 2 := by rw [Real.cosh_sq']; linarith [sq_nonneg (Real.sinh t)]
  rw [Real.norm_of_nonneg (by positivity), one_div]
  exact inv_le_one_of_one_le₀ hge

/-- Concrete spectral Lipschitz bound for `Real.tanh` MLPs (`K_act = 1`). -/
theorem lipschitzWith_tanh_mlp_realize (hact : ∀ j : Fin L, A.activation j = Real.tanh) :
    LipschitzWith (mlpGlobalLip A θ (fun _ ↦ 1))
      (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ x.ofLp)) :=
  lipschitzWith_mlp_realize A θ fun j ↦ by rw [hact j]; exact lipschitzWith_tanh

/-- `controlNetSub` inherits the exact global Lipschitz bound `mlpGlobalLip A θ K_act`. -/
theorem lipschitzWith_controlNetSub (hin : A.width 0 = d) (hout : A.width (Fin.last (L + 1)) = d)
    (xStar : EuclideanSpace ℝ (Fin d)) {K_act : Fin L → ℝ≥0}
    (hact : ∀ j : Fin L, LipschitzWith (K_act j) (A.activation j)) :
    LipschitzWith (mlpGlobalLip A θ K_act) (controlNetSub A θ hin hout xStar) := by
  have hmlp := lipschitzWith_mlp_realize A θ hact
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let x' : EuclideanSpace ℝ (Fin (A.width 0)) := WithLp.toLp 2 (x.ofLp ∘ Fin.cast hin)
  let y' : EuclideanSpace ℝ (Fin (A.width 0)) := WithLp.toLp 2 (y.ofLp ∘ Fin.cast hin)
  have hcast : ∀ {a b : ℕ} (h : a = b) (f g : Fin b → ℝ),
      ‖WithLp.toLp 2 (f ∘ Fin.cast h) - WithLp.toLp 2 (g ∘ Fin.cast h)‖ =
        ‖WithLp.toLp 2 f - WithLp.toLp 2 g‖ := by
    intro a b h f g
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
      _ _ fun i ↦ by simp
  have hsub_eq : controlNetSub A θ hin hout xStar x - controlNetSub A θ hin hout xStar y =
      WithLp.toLp 2 (A.realize θ x'.ofLp ∘ Fin.cast hout.symm) -
        WithLp.toLp 2 (A.realize θ y'.ofLp ∘ Fin.cast hout.symm) := by
    ext i; simp [x', y']
  have hdiff_out : ‖controlNetSub A θ hin hout xStar x - controlNetSub A θ hin hout xStar y‖ =
      ‖WithLp.toLp 2 (A.realize θ x'.ofLp) - WithLp.toLp 2 (A.realize θ y'.ofLp)‖ := by
    rw [hsub_eq]; exact hcast hout.symm (A.realize θ x'.ofLp) (A.realize θ y'.ofLp)
  have hdiff_in : ‖x' - y'‖ = ‖x - y‖ := hcast hin x.ofLp y.ofLp
  rw [hdiff_out, ← dist_eq_norm, ← hdiff_in, ← dist_eq_norm x' y']
  exact hmlp.dist_le_mul x' y'

end MLPBounds

/-- Spectral-norm regularization loss `L_lip = ∑ i, ‖W_i‖²`. -/
@[expose, nolint defsWithUnderscore]
def spectralRegLoss (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) : ℝ :=
  ∑ i : Fin L, ‖(θ i).1‖ ^ 2
theorem spectralRegLoss_def (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) :
    spectralRegLoss A θ = ∑ i : Fin L, ‖(θ i).1‖ ^ 2 := rfl
@[simp, grind =] theorem spectralRegLoss_apply (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) : spectralRegLoss A θ = ∑ i : Fin L, ‖(θ i).1‖ ^ 2 := rfl

/-- Spectral regularization loss is everywhere nonnegative. -/
theorem spectralRegLoss_nonneg (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) :
    0 ≤ spectralRegLoss A θ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- By AM-GM on `‖W_i‖²`, the product of weight operator norms is bounded by
`(spectralRegLoss A θ / (L + 1)) ^ ((L + 1) / 2)`. -/
theorem prod_opNorm_le_spectralRegLoss_rpow
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (θ : A.Parameters) :
    ∏ i : Fin (L + 1), ‖(θ i).1‖ ≤
      (spectralRegLoss A θ / (L + 1 : ℝ)) ^ (((L + 1 : ℕ) : ℝ) / 2) := by
  let n : ℝ := ((L + 1 : ℕ) : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos L)
  have hamgm : ∏ i : Fin (L + 1), (‖(θ i).1‖ ^ 2) ^ n⁻¹ ≤
      ∑ i : Fin (L + 1), n⁻¹ * ‖(θ i).1‖ ^ 2 := by
    refine Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ n⁻¹)
      (fun i ↦ ‖(θ i).1‖ ^ 2) (fun _ _ ↦ inv_nonneg.mpr hn.le) ?_ (fun _ _ ↦ sq_nonneg _)
    simpa [n] using mul_inv_cancel₀ hn.ne'
  have hrhs : ∑ i : Fin (L + 1), n⁻¹ * ‖(θ i).1‖ ^ 2 = spectralRegLoss A θ / (L + 1 : ℝ) := by
    rw [← Finset.mul_sum, spectralRegLoss_apply, ← div_eq_inv_mul]; simp [n]
  have hrpow := Real.rpow_le_rpow
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (hamgm.trans_eq hrhs)
    (by positivity : 0 ≤ n / 2)
  have hlhs : (∏ i : Fin (L + 1), (‖(θ i).1‖ ^ 2) ^ n⁻¹) ^ (n / 2) =
      ∏ i : Fin (L + 1), ‖(θ i).1‖ := by
    rw [← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (sq_nonneg _), show n⁻¹ * (n / 2) = (2 : ℝ)⁻¹ by field_simp [hn.ne'],
      ← Real.rpow_natCast ‖(θ i).1‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    simp
  simpa only [hlhs, n] using hrpow

/-- Spectral regularization bounds the global MLP Lipschitz constant `mlpGlobalLip`. -/
theorem mlpGlobalLip_le_spectralRegLoss_rpow
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (θ : A.Parameters) (K_act : Fin L → ℝ≥0) :
    (mlpGlobalLip A θ K_act : ℝ) ≤
      (spectralRegLoss A θ / (L + 1 : ℝ)) ^ (((L + 1 : ℕ) : ℝ) / 2) *
        (∏ j : Fin L, (K_act j : ℝ)) := by
  have h1 := prod_opNorm_le_spectralRegLoss_rpow A θ
  have h2 : 0 ≤ ∏ j : Fin L, (K_act j : ℝ) := Finset.prod_nonneg fun j _ ↦ (K_act j).coe_nonneg
  simpa only [mlpGlobalLip_apply, NNReal.coe_mul, NNReal.coe_prod, coe_nnNorm] using
    mul_le_mul_of_nonneg_right h1 h2

end SpectralControlNetworks

/-! ### 5. Loss Functions -/

section TrainingLosses
variable {d N M Ma L : ℕ} {U : Type*}

/-- Inverse UMNN integrand loss `M⁻¹ ∑ i, (q (s i))⁻¹`. -/
@[expose, nolint defsWithUnderscore]
def invIntegrandLoss (q : ℝ → ℝ) (s : Fin M → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, (q (s i))⁻¹
theorem invIntegrandLoss_def (q : ℝ → ℝ) (s : Fin M → ℝ) :
    invIntegrandLoss q s = (M : ℝ)⁻¹ * ∑ i : Fin M, (q (s i))⁻¹ := rfl
@[simp, grind =] theorem invIntegrandLoss_apply (q : ℝ → ℝ) (s : Fin M → ℝ) :
    invIntegrandLoss q s = (M : ℝ)⁻¹ * ∑ i : Fin M, (q (s i))⁻¹ := rfl

/-- `invIntegrandLoss` is nonnegative when every sampled integrand value `q (s i)` is positive. -/
theorem invIntegrandLoss_nonneg {q : ℝ → ℝ} {s : Fin M → ℝ} (hq : ∀ i, 0 < q (s i)) :
    0 ≤ invIntegrandLoss q s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hq i)).le)

/-- When `0 < M` and `0 < δ ≤ q (s i)` at all sample points, `invIntegrandLoss q s ≤ δ⁻¹`. -/
theorem invIntegrandLoss_le_inv_of_lower_bound (hM : 0 < M) {q : ℝ → ℝ}
    {s : Fin M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ i, δ ≤ q (s i)) :
    invIntegrandLoss q s ≤ δ⁻¹ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [invIntegrandLoss_apply]
  have hsum : ∑ i : Fin M, (q (s i))⁻¹ ≤ (M : ℝ) * δ⁻¹ := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ inv_anti₀ hδ (hq i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  calc (M : ℝ)⁻¹ * ∑ i : Fin M, (q (s i))⁻¹
      ≤ (M : ℝ)⁻¹ * ((M : ℝ) * δ⁻¹) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
    _ = δ⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]

/-- Event triggering-time loss `M⁻¹ ∑ i, (t1 (x i))⁻¹`. -/
@[expose, nolint defsWithUnderscore]
def eventLoss (t1 : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, (t1 (x i))⁻¹
theorem eventLoss_def (t1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    eventLoss t1 x = (M : ℝ)⁻¹ * ∑ i : Fin M, (t1 (x i))⁻¹ := rfl
@[simp, grind =] theorem eventLoss_apply (t1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    eventLoss t1 x = (M : ℝ)⁻¹ * ∑ i : Fin M, (t1 (x i))⁻¹ := rfl

/-- `eventLoss` is nonnegative when every sampled first triggering time `t1 (x i)` is positive. -/
theorem eventLoss_nonneg {t1 : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin M → EuclideanSpace ℝ (Fin d)} (ht1 : ∀ i, 0 < t1 (x i)) : 0 ≤ eventLoss t1 x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (ht1 i)).le)

section VectorFieldLosses
variable (V : EuclideanSpace ℝ (Fin d) → ℝ)
  (f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d))
  (u : EuclideanSpace ℝ (Fin d) → U)

/-- Discrete stabilization loss `N⁻¹ ∑ i, max 0 (⟪∇V (x i), f (x i) (u (x i))⟫ + V (x i))`. -/
@[expose, nolint defsWithUnderscore]
def stabLoss (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + V (x i))
theorem stabLoss_def (x : Fin N → EuclideanSpace ℝ (Fin d)) : stabLoss V f u x =
    (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + V (x i)) := rfl
@[simp, grind =] theorem stabLoss_apply (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    stabLoss V f u x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + V (x i)) := rfl

/-- `stabLoss` is everywhere nonnegative. -/
theorem stabLoss_nonneg (x : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ stabLoss V f u x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)

/-- Monte Carlo stabilization loss
`N⁻¹ ∑ i, max 0 (⟪∇V (x i), f (x i) (u (x i))⟫ + α ‖x i‖)`. -/
@[expose, nolint defsWithUnderscore]
def mcStabLoss (α : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + α ‖x i‖)
theorem mcStabLoss_def (α : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : mcStabLoss V f u α x =
    (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + α ‖x i‖) := rfl
@[simp, grind =] theorem mcStabLoss_apply (α : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcStabLoss V f u α x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (⟪∇ V (x i), f (x i) (u (x i))⟫ + α ‖x i‖) := rfl

/-- `mcStabLoss` is everywhere nonnegative. -/
theorem mcStabLoss_nonneg (α : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ mcStabLoss V f u α x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)

section CompositeLosses
variable (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)

/-- Warmup objective `L_stab + λ₁ L_lip` for pre-training Neural ETC-PI. -/
@[expose, nolint defsWithUnderscore]
def warmupLoss (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam1 : ℝ) : ℝ :=
  stabLoss V f u x + lam1 * spectralRegLoss A θ
theorem warmupLoss_def (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam1 : ℝ) :
    warmupLoss V f u A θ x lam1 = stabLoss V f u x + lam1 * spectralRegLoss A θ := rfl
@[simp, grind =] theorem warmupLoss_apply (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam1 : ℝ) :
    warmupLoss V f u A θ x lam1 = stabLoss V f u x + lam1 * spectralRegLoss A θ := rfl

/-- `warmupLoss` is nonnegative whenever `0 ≤ lam1`. -/
theorem warmupLoss_nonneg (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    0 ≤ warmupLoss V f u A θ x lam1 :=
  add_nonneg (stabLoss_nonneg V f u x) (mul_nonneg hlam1 (spectralRegLoss_nonneg A θ))

/-- Path-integral training objective `L_stab + λ₁ L_lip + λ₂ L_event`. -/
@[expose, nolint defsWithUnderscore]
def pathIntegralLoss (t1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    (xEvent : Fin M → EuclideanSpace ℝ (Fin d)) (lam1 lam2 : ℝ) : ℝ :=
  stabLoss V f u xStab + lam1 * spectralRegLoss A θ + lam2 * eventLoss t1 xEvent
theorem pathIntegralLoss_def (t1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    (xEvent : Fin M → EuclideanSpace ℝ (Fin d)) (lam1 lam2 : ℝ) :
    pathIntegralLoss V f u A θ t1 xStab xEvent lam1 lam2 =
      stabLoss V f u xStab + lam1 * spectralRegLoss A θ + lam2 * eventLoss t1 xEvent := rfl
@[simp, grind =] theorem pathIntegralLoss_apply (t1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    (xEvent : Fin M → EuclideanSpace ℝ (Fin d)) (lam1 lam2 : ℝ) :
    pathIntegralLoss V f u A θ t1 xStab xEvent lam1 lam2 =
      stabLoss V f u xStab + lam1 * spectralRegLoss A θ + lam2 * eventLoss t1 xEvent := rfl

/-- `pathIntegralLoss` is nonnegative when `0 ≤ lam1`, `0 ≤ lam2`, and all sampled triggering
times `t1 (xEvent i)` are positive. -/
theorem pathIntegralLoss_nonneg {t1 : EuclideanSpace ℝ (Fin d) → ℝ}
    (xStab : Fin N → EuclideanSpace ℝ (Fin d)) {xEvent : Fin M → EuclideanSpace ℝ (Fin d)}
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (ht1 : ∀ i, 0 < t1 (xEvent i)) :
    0 ≤ pathIntegralLoss V f u A θ t1 xStab xEvent lam1 lam2 :=
  add_nonneg
    (add_nonneg (stabLoss_nonneg V f u xStab) (mul_nonneg hlam1 (spectralRegLoss_nonneg A θ)))
    (mul_nonneg hlam2 (eventLoss_nonneg ht1))

/-- When `0 ≤ lam2` and sampled triggering times are positive, `warmupLoss` is bounded above by
`pathIntegralLoss`. -/
theorem warmupLoss_le_pathIntegralLoss {t1 : EuclideanSpace ℝ (Fin d) → ℝ}
    (xStab : Fin N → EuclideanSpace ℝ (Fin d)) {xEvent : Fin M → EuclideanSpace ℝ (Fin d)}
    (lam1 : ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (ht1 : ∀ i, 0 < t1 (xEvent i)) :
    warmupLoss V f u A θ xStab lam1 ≤ pathIntegralLoss V f u A θ t1 xStab xEvent lam1 lam2 := by
  rw [warmupLoss_apply, pathIntegralLoss_apply]
  exact le_add_of_nonneg_right (mul_nonneg hlam2 (eventLoss_nonneg ht1))

/-- Monte Carlo training objective `mcStabLoss + λ₁ L_lip + λ₂ L_{α⁻¹}`. -/
@[expose, nolint defsWithUnderscore]
def monteCarloLoss (α q : ℝ → ℝ) (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    (sSample : Fin Ma → ℝ) (lam1 lam2 : ℝ) : ℝ :=
  mcStabLoss V f u α xStab + lam1 * spectralRegLoss A θ + lam2 * invIntegrandLoss q sSample
theorem monteCarloLoss_def (α q : ℝ → ℝ) (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    (sSample : Fin Ma → ℝ) (lam1 lam2 : ℝ) :
    monteCarloLoss V f u A θ α q xStab sSample lam1 lam2 =
      mcStabLoss V f u α xStab + lam1 * spectralRegLoss A θ +
        lam2 * invIntegrandLoss q sSample := rfl
@[simp, grind =] theorem monteCarloLoss_apply (α q : ℝ → ℝ)
    (xStab : Fin N → EuclideanSpace ℝ (Fin d)) (sSample : Fin Ma → ℝ) (lam1 lam2 : ℝ) :
    monteCarloLoss V f u A θ α q xStab sSample lam1 lam2 =
      mcStabLoss V f u α xStab + lam1 * spectralRegLoss A θ +
        lam2 * invIntegrandLoss q sSample := rfl

/-- `monteCarloLoss` is nonnegative when `0 ≤ lam1`, `0 ≤ lam2`, and all sampled integrand values
`q (sSample i)` are positive. -/
theorem monteCarloLoss_nonneg (α : ℝ → ℝ) {q : ℝ → ℝ} (xStab : Fin N → EuclideanSpace ℝ (Fin d))
    {sSample : Fin Ma → ℝ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hq : ∀ i, 0 < q (sSample i)) :
    0 ≤ monteCarloLoss V f u A θ α q xStab sSample lam1 lam2 :=
  add_nonneg
    (add_nonneg (mcStabLoss_nonneg V f u α xStab) (mul_nonneg hlam1 (spectralRegLoss_nonneg A θ)))
    (mul_nonneg hlam2 (invIntegrandLoss_nonneg hq))

end CompositeLosses
end VectorFieldLosses

/-- For `0 < N`, `stabLoss V f u x = 0` iff the Lyapunov decay inequality holds at every
collocation point `x i`. -/
theorem stabLoss_eq_zero_iff (hN : 0 < N) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → U) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    stabLoss V f u x = 0 ↔ ∀ i : Fin N, ⟪∇ V (x i), f (x i) (u (x i))⟫ + V (x i) ≤ 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  rw [stabLoss_apply, mul_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _]; simp

/-- For `0 < N`, `mcStabLoss V f u α x = 0` iff the class-$\mathcal{K}$ decay inequality holds
at every collocation point `x i`. -/
theorem mcStabLoss_eq_zero_iff (hN : 0 < N) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → U) (α : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcStabLoss V f u α x = 0 ↔ ∀ i : Fin N, ⟪∇ V (x i), f (x i) (u (x i))⟫ + α ‖x i‖ ≤ 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  rw [mcStabLoss_apply, mul_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _]; simp

end TrainingLosses

/-! ### 6. Concrete Witnesses and Appendix A.3.1 ELU Discrepancy -/

section Witnesses

/-- **Unshifted ELU integrand counterexample**: without the `1 +` offset from the UMNN
construction, `realElu` takes negative values on `(-∞, 0)` and integrating `s ↦ realElu (s - 2)`
produces a negative value at `1`, failing `ODE.IsClassK`. -/
theorem not_isClassK_umnnClassK_rawElu :
    realElu (-1) < 0 ∧ ¬ ODE.IsClassK (umnnClassK (fun s ↦ realElu (s - 2))) := by
  have hneg : realElu (-1) < 0 := by
    rw [realElu_of_neg (by norm_num : (-1 : ℝ) < 0)]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨hneg, fun hK ↦ ?_⟩
  have hcont : Continuous fun s : ℝ ↦ realElu (s - 2) :=
    continuous_realElu.comp (continuous_id.sub continuous_const)
  have hpos := hK.pos (show (0 : ℝ) < 1 by norm_num)
  have hlt : umnnClassK (fun s ↦ realElu (s - 2)) 1 < 0 := by
    rw [umnnClassK_apply]
    have hneg_on : ∀ s ∈ Set.Icc (0 : ℝ) 1, realElu (s - 2) ≤ realElu (-1) := fun s hs ↦
      strictMono_realElu.monotone (by linarith [hs.2])
    have hint : ∫ s in (0 : ℝ)..1, realElu (s - 2) ≤ ∫ _ in (0 : ℝ)..1, realElu (-1) :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont.intervalIntegrable 0 1) intervalIntegrable_const hneg_on
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hint
    linarith
  linarith

/-- **Concrete `Fin 2` neural architecture witness**: simultaneously instantiates
`icnnSmoothLyapunov`, `umnnIntegrandNet`, and `controlNetSub` on nontrivial `Fin 2` networks
with verified convexity, `ODE.IsClassKInf`, and spectral global Lipschitz bounds. -/
theorem architectures_witness_fin2 :
    ∃ (net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2))
      (θq : (umnnIntegrandSpec (k := 0) ![1, 2, 1]).Parameters)
      (A : TauCeti.Neuromanifold.MLPSpec ℝ 2) (θu : A.Parameters)
      (hin : A.width 0 = 2) (hout : A.width (Fin.last 2) = 2),
      net.IsNonnegWeights ∧
      ConvexOn ℝ Set.univ (icnnSmoothLyapunov net Real.relu (1 / 1000)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / 1000 : ℝ) * ‖x‖ ^ 2 ≤ icnnSmoothLyapunov net Real.relu (1 / 1000) x) ∧
      ODE.IsClassKInf (umnnClassK (umnnIntegrandNet ![1, 2, 1] rfl rfl θq)) ∧
      controlNetSub A θu hin hout 0 0 = 0 ∧
      LipschitzWith (mlpGlobalLip A θu (fun _ ↦ 1)) (controlNetSub A θu hin hout 0) := by
  let net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
    { firstSkip := 1
      firstBias := 0
      interWeight := fun i ↦ Fin.elim0 i
      interSkip := fun i ↦ Fin.elim0 i
      interBias := fun i ↦ Fin.elim0 i
      outWeight := Matrix.of fun _ _ ↦ 1
      outSkip := 0
      outBias := 0 }
  have hnetW : net.IsNonnegWeights := ⟨fun i ↦ Fin.elim0 i, fun _ _ ↦ by simp [net]⟩
  let θq : (umnnIntegrandSpec (k := 0) ![1, 2, 1]).Parameters := fun i ↦
    (Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ 0)
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := ![2, 2, 2], activation := fun _ ↦ Real.relu }
  let θu : A.Parameters := fun i ↦ (Matrix.of fun r c ↦ if r.1 = c.1 then (1 : ℝ) else 0, fun _ ↦ 0)
  refine ⟨net, θq, A, θu, rfl, rfl, hnetW,
    convexOn_icnnSmoothLyapunov_euclidean net hnetW Optimization.convexOn_relu Real.relu_mono
      (by norm_num),
    fun x ↦ mul_norm_sq_le_icnnSmoothLyapunov net Real.relu_nonneg (1 / 1000) x,
    isClassKInf_umnnClassK_net_of_nonneg_outWeight ![1, 2, 1] rfl rfl θq
      (fun j ↦ by dsimp [θq]; exact zero_le_one),
    controlNetSub_self A θu rfl rfl 0,
    lipschitzWith_controlNetSub A θu rfl rfl 0 fun _ ↦ Real.lipschitzWith_relu⟩

end Witnesses

end Papers.arxiv_2507_14653
