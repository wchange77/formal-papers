module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23210.LikelihoodSufficiency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Single-Bin Log-Likelihood Derivatives, Uniform `C³` Bounds, and Second-Moment Identity

Formalizes the single-bin log-likelihood derivatives (`eq:single_bin_derivatives`), uniform `C³`
bounds and Taylor remainders on `Θ`, aggregated score/Hessian maps (`phaseLogLikGrad`,
`phaseLogLikHess`), and the Bartlett / second-moment identity (`lem:second_moment_identity`) from
Appendix C of Jorgensen and Johnson (`arXiv:2605.23210v1`, L1206–1494).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Single-Bin Log-Likelihood, Derivatives, Hessian, and Uniform `C³` Bounds -/

section SingleBinDerivatives

/-- Single-bin Bernoulli log-likelihood `m_r(y; θ) = y log p_r(θ) + (1 - y) log(1 - p_r(θ))`
(`eq:single_bin_derivatives`). -/
def binLogProb {I₀ : Type*} (p_r : EuclideanSpace ℝ I₀ → ℝ) (y : Bool)
    (θ : EuclideanSpace ℝ I₀) : ℝ :=
  if y then Real.log (p_r θ) else Real.log (1 - p_r θ)

/-- Definitional equality for `binLogProb`. -/
theorem binLogProb_def {I₀ : Type*} (p_r : EuclideanSpace ℝ I₀ → ℝ) :
    binLogProb p_r = fun y θ ↦ if y then Real.log (p_r θ) else Real.log (1 - p_r θ) := by rfl

@[simp, grind =]
theorem binLogProb_true {I₀ : Type*} (p_r : EuclideanSpace ℝ I₀ → ℝ)
    (θ : EuclideanSpace ℝ I₀) : binLogProb p_r true θ = Real.log (p_r θ) := by rfl

@[simp, grind =]
theorem binLogProb_false {I₀ : Type*} (p_r : EuclideanSpace ℝ I₀ → ℝ)
    (θ : EuclideanSpace ℝ I₀) : binLogProb p_r false θ = Real.log (1 - p_r θ) := by rfl

/-- Single-bin log-likelihood expressed directly in terms of the rate `λ_r(θ)` via
`p_r(θ) = 1 - exp(-λ_r(θ))`. -/
def binLogProbRate {I₀ : Type*} (lam_r : EuclideanSpace ℝ I₀ → ℝ) (y : Bool)
    (θ : EuclideanSpace ℝ I₀) : ℝ :=
  if y then Real.log (1 - Real.exp (-lam_r θ)) else -lam_r θ

/-- Definitional equality for `binLogProbRate`. -/
theorem binLogProbRate_def {I₀ : Type*} (lam_r : EuclideanSpace ℝ I₀ → ℝ) :
    binLogProbRate lam_r =
      fun y θ ↦ if y then Real.log (1 - Real.exp (-lam_r θ)) else -lam_r θ := by rfl

@[simp, grind =]
theorem binLogProbRate_true {I₀ : Type*} (lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (θ : EuclideanSpace ℝ I₀) :
    binLogProbRate lam_r true θ = Real.log (1 - Real.exp (-lam_r θ)) := by rfl

@[simp, grind =]
theorem binLogProbRate_false {I₀ : Type*} (lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (θ : EuclideanSpace ℝ I₀) : binLogProbRate lam_r false θ = -lam_r θ := by rfl

theorem binLogProb_eq_binLogProbRate {I₀ : Type*} {p_r lam_r : EuclideanSpace ℝ I₀ → ℝ}
    {θ : EuclideanSpace ℝ I₀} (hp : p_r θ = 1 - Real.exp (-lam_r θ)) (y : Bool) :
    binLogProb p_r y θ = binLogProbRate lam_r y θ := by
  cases y
  · simp [hp]
  · simp [hp]

/-- Single-bin score `s_r(y; θ) = ((y - p_r(θ)) / p_r(θ)) ∇λ_r(θ)`
(`eq:single_bin_derivatives`, `main.tex` L1276). -/
def binScore {I₀ : Type*} [Fintype I₀] (p_r lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (y : Bool) (θ : EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
  ((boolVal y - p_r θ) / p_r θ) • gradient lam_r θ

/-- Definitional equality for `binScore`. -/
theorem binScore_def {I₀ : Type*} [Fintype I₀] (p_r lam_r : EuclideanSpace ℝ I₀ → ℝ) :
    binScore p_r lam_r = fun y θ ↦ ((boolVal y - p_r θ) / p_r θ) • gradient lam_r θ := by rfl

theorem binScore_apply {I₀ : Type*} [Fintype I₀] (p_r lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (y : Bool) (θ : EuclideanSpace ℝ I₀) :
    binScore p_r lam_r y θ = ((boolVal y - p_r θ) / p_r θ) • gradient lam_r θ := by rfl

/-- Rate-parameterized single-bin score. -/
def binScoreRate {I₀ : Type*} [Fintype I₀] (lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (y : Bool) (θ : EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
  binScore (fun ϑ ↦ 1 - Real.exp (-lam_r ϑ)) lam_r y θ

/-- Definitional equality for `binScoreRate`. -/
theorem binScoreRate_def {I₀ : Type*} [Fintype I₀] (lam_r : EuclideanSpace ℝ I₀ → ℝ) :
    binScoreRate lam_r = fun y θ ↦
      ((boolVal y - (1 - Real.exp (-lam_r θ))) / (1 - Real.exp (-lam_r θ))) •
        gradient lam_r θ := by rfl

theorem binScoreRate_apply {I₀ : Type*} [Fintype I₀] (lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (y : Bool) (θ : EuclideanSpace ℝ I₀) :
    binScoreRate lam_r y θ =
      ((boolVal y - (1 - Real.exp (-lam_r θ))) / (1 - Real.exp (-lam_r θ))) •
        gradient lam_r θ := by rfl

theorem binScore_eq_binScoreRate {I₀ : Type*} [Fintype I₀]
    {p_r lam_r : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀}
    (hp : p_r θ = 1 - Real.exp (-lam_r θ)) (y : Bool) :
    binScore p_r lam_r y θ = binScoreRate lam_r y θ := by
  rw [binScore_apply, binScoreRate_apply, hp]

/-- Coordinate Hessian matrix `(∂²f / ∂θᵢ ∂θⱼ)(θ)` of a real function `f` on
`EuclideanSpace ℝ I₀`. -/
def hessianMatrix {I₀ : Type*} [DecidableEq I₀] (f : EuclideanSpace ℝ I₀ → ℝ)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional equality for `hessianMatrix`. -/
theorem hessianMatrix_def {I₀ : Type*} [DecidableEq I₀]
    (f : EuclideanSpace ℝ I₀ → ℝ) :
    hessianMatrix f = fun θ ↦ Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

@[simp, grind =]
theorem hessianMatrix_apply {I₀ : Type*} [DecidableEq I₀]
    (f : EuclideanSpace ℝ I₀ → ℝ) (θ : EuclideanSpace ℝ I₀) (i j : I₀) :
    hessianMatrix f θ i j =
      fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Single-bin Hessian `J_r(y; θ) = ∇_θ² m_r(y; θ)` (`eq:single_bin_derivatives`). -/
def binHessian {I₀ : Type*} [DecidableEq I₀] (lam_r : EuclideanSpace ℝ I₀ → ℝ)
    (y : Bool) (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  hessianMatrix (binLogProbRate lam_r y) θ

/-- Definitional equality for `binHessian`. -/
theorem binHessian_def {I₀ : Type*} [DecidableEq I₀]
    (lam_r : EuclideanSpace ℝ I₀ → ℝ) :
    binHessian lam_r = fun y θ ↦ hessianMatrix (binLogProbRate lam_r y) θ := by rfl

theorem binHessian_apply {I₀ : Type*} [DecidableEq I₀]
    (lam_r : EuclideanSpace ℝ I₀ → ℝ) (y : Bool) (θ : EuclideanSpace ℝ I₀) :
    binHessian lam_r y θ = hessianMatrix (binLogProbRate lam_r y) θ := by rfl

private lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]

private lemma hasDerivAt_log_one_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-t)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    exact ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u).neg.exp).congr_deriv (by simp)
  exact (h1.log (one_sub_exp_neg_pos hu).ne').congr_deriv (by ring)

private lemma contDiffAt_log_one_sub_exp_neg {u : ℝ} (hu : 0 < u) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) u :=
  (contDiffAt_const.sub contDiffAt_id.neg.exp).log (one_sub_exp_neg_pos hu).ne'

theorem contDiffOn_binLogProbRate {I₀ : Type*} [Fintype I₀] {U : Set (EuclideanSpace ℝ I₀)}
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {n : WithTop ℕ∞}
    (hlam : ContDiffOn ℝ n lam_r U) (y : Bool) :
    ContDiffOn ℝ n (binLogProbRate lam_r y) (U ∩ {ϑ | 0 < lam_r ϑ}) := by
  have hsub : U ∩ {ϑ | 0 < lam_r ϑ} ⊆ U := Set.inter_subset_left
  cases y
  · rw [show binLogProbRate lam_r false = fun ϑ ↦ -lam_r ϑ from funext (binLogProbRate_false _)]
    exact (hlam.mono hsub).neg
  · rw [show binLogProbRate lam_r true = fun ϑ ↦ Real.log (1 - Real.exp (-lam_r ϑ)) from
      funext (binLogProbRate_true _)]
    exact (contDiffOn_const.sub (hlam.mono hsub).neg.exp).log fun _ hx ↦
      (one_sub_exp_neg_pos hx.2).ne'

theorem isOpen_inter_pos_of_contDiffOn {I₀ : Type*} [Fintype I₀] {U : Set (EuclideanSpace ℝ I₀)}
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hlam : ContDiffOn ℝ n lam_r U) : IsOpen (U ∩ {ϑ | 0 < lam_r ϑ}) :=
  hlam.continuousOn.isOpen_inter_preimage hU isOpen_Ioi

theorem gradient_binLogProbRate {I₀ : Type*} [Fintype I₀] {lam_r : EuclideanSpace ℝ I₀ → ℝ}
    {θ : EuclideanSpace ℝ I₀} (hlam_pos : 0 < lam_r θ) (hlam_diff : DifferentiableAt ℝ lam_r θ)
    (y : Bool) : gradient (binLogProbRate lam_r y) θ = binScoreRate lam_r y θ := by
  have hp_pos : 0 < 1 - Real.exp (-lam_r θ) := one_sub_exp_neg_pos hlam_pos
  cases y
  · rw [show binLogProbRate lam_r false = -lam_r from funext (binLogProbRate_false _),
      TauCeti.gradient_neg, binScoreRate_apply, boolVal_false]
    have hcoeff : (0 - (1 - Real.exp (-lam_r θ))) / (1 - Real.exp (-lam_r θ)) = -1 := by
      field_simp [hp_pos.ne']; ring
    rw [hcoeff, neg_one_smul]
  · rw [show binLogProbRate lam_r true = (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) ∘ lam_r from
      funext (binLogProbRate_true _)]
    rw [((hasDerivAt_log_one_sub_exp_neg hlam_pos).comp_hasGradientAt
      hlam_diff.hasGradientAt).gradient, binScoreRate_apply, boolVal_true]
    congr 1; field_simp [hp_pos.ne']; ring

theorem gradient_binLogProb {I₀ : Type*} [Fintype I₀]
    {Θ : Set (EuclideanSpace ℝ I₀)} {p_r lam_r : EuclideanSpace ℝ I₀ → ℝ}
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ interior Θ)
    (hp : ∀ ϑ ∈ Θ, p_r ϑ = 1 - Real.exp (-lam_r ϑ))
    (hlam_pos : 0 < lam_r θ) (hlam_diff : DifferentiableAt ℝ lam_r θ) (y : Bool) :
    gradient (binLogProb p_r y) θ = binScore p_r lam_r y θ := by
  have hev : binLogProb p_r y =ᶠ[𝓝 θ] binLogProbRate lam_r y :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hθ) fun ϑ hϑ ↦
      binLogProb_eq_binLogProbRate (hp ϑ hϑ) y
  rw [hev.gradient_eq, gradient_binLogProbRate hlam_pos hlam_diff y,
    binScore_eq_binScoreRate (hp θ (interior_subset hθ))]

private lemma sum_smul_single_eq {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (u : EuclideanSpace ℝ I₀) :
    ∑ i : I₀, u i • EuclideanSpace.single i (1 : ℝ) = u := by
  ext k
  simp [Pi.single_apply]

theorem inner_toEuclideanLin_hessianMatrix {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (f : EuclideanSpace ℝ I₀ → ℝ) (θ u v : EuclideanSpace ℝ I₀) :
    ⟪u, (hessianMatrix f θ).toEuclideanLin v⟫ = fderiv ℝ (fderiv ℝ f) θ u v := by
  classical
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  conv_rhs => rw [← sum_smul_single_eq u, ← sum_smul_single_eq v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    hessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem hessianMatrix_isSymm {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {f : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀} (hf : ContDiffAt ℝ 2 f θ) :
    (hessianMatrix f θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)

theorem binHessian_isSymm {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀}
    (hlam_pos : 0 < lam_r θ) (hlam : ContDiffAt ℝ 2 lam_r θ)
    (y : Bool) : (binHessian lam_r y θ).IsSymm := by
  refine hessianMatrix_isSymm ?_
  cases y
  · rw [show binLogProbRate lam_r false = -lam_r from funext (binLogProbRate_false _)]
    exact hlam.neg
  · rw [show binLogProbRate lam_r true = (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) ∘ lam_r from
      funext (binLogProbRate_true _)]
    exact (contDiffAt_log_one_sub_exp_neg hlam_pos 2).comp θ hlam

theorem inner_toEuclideanLin_binHessian {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (lam_r : EuclideanSpace ℝ I₀ → ℝ) (y : Bool) (θ u v : EuclideanSpace ℝ I₀) :
    ⟪u, (binHessian lam_r y θ).toEuclideanLin v⟫ =
      fderiv ℝ (fderiv ℝ (binLogProbRate lam_r y)) θ u v :=
  inner_toEuclideanLin_hessianMatrix _ θ u v

theorem binHessian_eq_hessianMatrix_binLogProb {I₀ : Type*} [Finite I₀] [DecidableEq I₀]
    {Θ : Set (EuclideanSpace ℝ I₀)} {p_r lam_r : EuclideanSpace ℝ I₀ → ℝ}
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ interior Θ)
    (hp : ∀ ϑ ∈ Θ, p_r ϑ = 1 - Real.exp (-lam_r ϑ)) (y : Bool) :
    binHessian lam_r y θ = hessianMatrix (binLogProb p_r y) θ := by
  let _ := Fintype.ofFinite I₀
  have hev : binLogProb p_r y =ᶠ[𝓝 θ] binLogProbRate lam_r y :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hθ) fun ϑ hϑ ↦
      binLogProb_eq_binLogProbRate (hp ϑ hϑ) y
  have hev_fd : fderiv ℝ (binLogProb p_r y) =ᶠ[𝓝 θ] fderiv ℝ (binLogProbRate lam_r y) :=
    Filter.EventuallyEq.fderiv hev
  ext i j
  rw [binHessian_apply, hessianMatrix_apply, hessianMatrix_apply, hev_fd.fderiv_eq]

private lemma deriv_log_one_sub_exp_neg_eq {u : ℝ} (hu : 0 < u) :
    deriv (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) u =
      Real.exp (-u) / (1 - Real.exp (-u)) :=
  (hasDerivAt_log_one_sub_exp_neg hu).deriv

private lemma iteratedDeriv_two_log_one_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) u =
      -(Real.exp (-u) / (1 - Real.exp (-u)) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) =ᶠ[𝓝 u]
      fun t : ℝ ↦ Real.exp (-t) / (1 - Real.exp (-t)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun t ht ↦
      deriv_log_one_sub_exp_neg_eq ht
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u).neg.exp
  have hd := hnum.div hden (one_sub_exp_neg_pos hu).ne'
  refine hd.deriv.trans ?_
  field_simp [(one_sub_exp_neg_pos hu).ne']
  ring

theorem binHessian_false {I₀ : Type*} [Finite I₀] [DecidableEq I₀]
    (lam_r : EuclideanSpace ℝ I₀ → ℝ) (θ : EuclideanSpace ℝ I₀) :
    binHessian lam_r false θ = -hessianMatrix lam_r θ := by
  let _ := Fintype.ofFinite I₀
  ext i j
  rw [binHessian_apply, hessianMatrix_apply, Matrix.neg_apply, hessianMatrix_apply]
  have hf : binLogProbRate lam_r false = -lam_r := funext (binLogProbRate_false lam_r)
  have hfd : fderiv ℝ (binLogProbRate lam_r false) = -fderiv ℝ lam_r := by
    ext x v; simp [hf, fderiv_neg]
  rw [hfd, fderiv_neg]
  simp

theorem binHessian_true {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀}
    (hlam_pos : 0 < lam_r θ) (hlam : ContDiffAt ℝ 2 lam_r θ) :
    let p_val := 1 - Real.exp (-lam_r θ)
    binHessian lam_r true θ =
      -((1 - p_val) / p_val ^ 2) • outerProdVec (gradient lam_r θ) +
        ((1 - p_val) / p_val) • hessianMatrix lam_r θ := by
  intro p_val
  ext i j
  rw [binHessian_apply, hessianMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, outerProdVec_apply, hessianMatrix_apply]
  have hf : binLogProbRate lam_r true = (fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) ∘ lam_r :=
    funext (binLogProbRate_true lam_r)
  rw [hf, TauCeti.fderiv_fderiv_scalar_comp_apply (contDiffAt_log_one_sub_exp_neg hlam_pos 2) hlam]
  classical
  have hgi : fderiv ℝ lam_r θ (EuclideanSpace.single i 1) = gradient lam_r θ i := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, PiLp.inner_apply]
    simp
  classical
  have hgj : fderiv ℝ lam_r θ (EuclideanSpace.single j 1) = gradient lam_r θ j := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, PiLp.inner_apply]
    simp
  rw [hgi, hgj, deriv_log_one_sub_exp_neg_eq hlam_pos,
    iteratedDeriv_two_log_one_sub_exp_neg hlam_pos, smul_eq_mul, smul_eq_mul]
  have hq : 1 - p_val = Real.exp (-lam_r θ) := by dsimp [p_val]; ring
  rw [hq]; dsimp [p_val]; ring

theorem exists_uniform_binLogProbRate_iteratedFDeriv_bound {I₀ : Type*} [Fintype I₀]
    {K : ℕ} {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ 3, ∀ (r : Fin K) (y : Bool), ∀ θ ∈ Θ,
      ‖iteratedFDeriv ℝ m (binLogProbRate (fun ϑ ↦ lam ϑ r) y) θ‖ ≤ C := by
  classical
  rcases eq_or_ne K 0 with rfl | hK
  · exact ⟨0, le_rfl, fun _ _ r ↦ Fin.elim0 r⟩
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  have hC : ∀ p : Fin K × Bool, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ 3, ∀ θ ∈ Θ,
      ‖iteratedFDeriv ℝ m (binLogProbRate (fun ϑ ↦ lam ϑ p.1) p.2) θ‖ ≤ C := by
    rintro ⟨r, y⟩
    have hV_open : IsOpen (U ∩ {ϑ | 0 < lam ϑ r}) :=
      isOpen_inter_pos_of_contDiffOn hU (hcont r)
    have hΘV : Θ ⊆ U ∩ {ϑ | 0 < lam ϑ r} := fun θ hθ ↦
      ⟨hΘU hθ, hmin.trans_le (hlam_bdd θ hθ r).1⟩
    exact (contDiffOn_binLogProbRate (hcont r) y).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      hV_open hAss.isCompact hΘV
  choose C hC0 hC_le using hC
  refine ⟨∑ q : Fin K × Bool, C q, Finset.sum_nonneg fun q _ ↦ hC0 q, fun m hm r y θ hθ ↦ ?_⟩
  exact (hC_le (r, y) m hm θ hθ).trans
    (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ (r, y)))

theorem exists_uniform_binLogProb_bound {I₀ : Type*} [Fintype I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin K) (y : Bool), ∀ θ ∈ Θ,
      |binLogProb (fun ϑ ↦ p ϑ r) y θ| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_binLogProbRate_iteratedFDeriv_bound hAss
  refine ⟨C, hC0, fun r y θ hθ ↦ ?_⟩
  rw [binLogProb_eq_binLogProbRate (lam_r := fun ϑ ↦ lam ϑ r) (hAss.p_eq hθ r) y]
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC 0 (by norm_num) r y θ hθ

theorem exists_uniform_binScore_bound {I₀ : Type*} [Fintype I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin K) (y : Bool), ∀ θ ∈ Θ,
      ‖binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_binLogProbRate_iteratedFDeriv_bound hAss
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  refine ⟨C, hC0, fun r y θ hθ ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (fun ϑ ↦ lam ϑ r) θ :=
    ((hcont r).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hΘU hθ))
  have hpos : 0 < lam θ r := hmin.trans_le (hlam_bdd θ hθ r).1
  rw [binScore_eq_binScoreRate (hAss.p_eq hθ r), ← gradient_binLogProbRate hpos hdiff y,
    TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
  exact hC 1 (by norm_num) r y θ hθ

theorem exists_uniform_binHessian_bound {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin K) (y : Bool), ∀ θ ∈ Θ,
      (∀ u v : EuclideanSpace ℝ I₀,
        |⟪u, (binHessian (fun ϑ ↦ lam ϑ r) y θ).toEuclideanLin v⟫| ≤ C * ‖u‖ * ‖v‖) ∧
      (∀ i j : I₀, |binHessian (fun ϑ ↦ lam ϑ r) y θ i j| ≤ C) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_binLogProbRate_iteratedFDeriv_bound hAss
  refine ⟨C, hC0, fun r y θ hθ ↦ ⟨fun u v ↦ ?_, fun i j ↦ ?_⟩⟩
  · rw [inner_toEuclideanLin_binHessian, ← Real.norm_eq_abs]
    have h1 : fderiv ℝ (fderiv ℝ (binLogProbRate (fun ϑ ↦ lam ϑ r) y)) θ u v =
        iteratedFDeriv ℝ 2 (binLogProbRate (fun ϑ ↦ lam ϑ r) y) θ ![u, v] := by
      simp [iteratedFDeriv_two_apply]
    rw [h1]
    have hop := (iteratedFDeriv ℝ 2 (binLogProbRate (fun ϑ ↦ lam ϑ r) y) θ).le_opNorm ![u, v]
    have hprod : ∏ k : Fin 2, ‖(![u, v] : Fin 2 → EuclideanSpace ℝ I₀) k‖ = ‖u‖ * ‖v‖ := by
      simp [Fin.prod_univ_two]
    rw [hprod] at hop
    exact hop.trans ((mul_le_mul_of_nonneg_right (hC 2 (by norm_num) r y θ hθ)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans_eq (mul_assoc _ _ _).symm)
  · rw [binHessian_apply, hessianMatrix_apply, ← Real.norm_eq_abs]
    have h1 : fderiv ℝ (fderiv ℝ (binLogProbRate (fun ϑ ↦ lam ϑ r) y)) θ
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 2 (binLogProbRate (fun ϑ ↦ lam ϑ r) y) θ
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      simp [iteratedFDeriv_two_apply]
    rw [h1]
    have hop := (iteratedFDeriv ℝ 2 (binLogProbRate (fun ϑ ↦ lam ϑ r) y) θ).le_opNorm
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]
    have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have he2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have hprod : ∏ k : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ I₀) k‖ = 1 := by
      simp [Fin.prod_univ_two, he1, he2]
    rw [hprod, mul_one] at hop
    exact hop.trans (hC 2 (by norm_num) r y θ hθ)

theorem exists_ball_taylor_binLogProb {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ ρ > 0, ∃ C ≥ 0, Metric.ball θ₀ ρ ⊆ Θ ∧
      ∀ (r : Fin K) (y : Bool) (h : EuclideanSpace ℝ I₀), ‖h‖ < ρ →
        |binLogProb (fun ϑ ↦ p ϑ r) y (θ₀ + h) - binLogProb (fun ϑ ↦ p ϑ r) y θ₀ -
          ⟪h, binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀⟫ -
          (1 / 2) * ⟪h, (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h⟫| ≤ C * ‖h‖ ^ 3 := by
  obtain ⟨ρ, hρ_pos, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior θ₀ hAss.theta0_mem_interior
  obtain ⟨C, hC0, hC⟩ := exists_uniform_binLogProbRate_iteratedFDeriv_bound hAss
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  refine ⟨ρ, hρ_pos, C / 2, by positivity, hball.trans interior_subset, fun r y h hh ↦ ?_⟩
  let f := binLogProbRate (fun ϑ ↦ lam ϑ r) y
  have hV_open : IsOpen (U ∩ {ϑ | 0 < lam ϑ r}) :=
    isOpen_inter_pos_of_contDiffOn hU (hcont r)
  have hΘV : Θ ⊆ U ∩ {ϑ | 0 < lam ϑ r} := fun θ hθ ↦
    ⟨hΘU hθ, hmin.trans_le (hlam_bdd θ hθ r).1⟩
  have hf_cd : ContDiffOn ℝ 3 f (U ∩ {ϑ | 0 < lam ϑ r}) :=
    contDiffOn_binLogProbRate (hcont r) y
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • h ∈ Θ := fun t ht ↦ by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (2 + 1 : ℕ) f (θ₀ + t • h) := fun t ht ↦
    hf_cd.contDiffAt (hV_open.mem_nhds (hΘV (hseg t ht)))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd_seg
  have h0_mem : θ₀ ∈ Θ := hAss.theta0_mem
  have h1_mem : θ₀ + h ∈ Θ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hdiff0 : DifferentiableAt ℝ (fun ϑ ↦ lam ϑ r) θ₀ :=
    ((hcont r).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hΘU h0_mem))
  have hpos0 : 0 < lam θ₀ r := hmin.trans_le (hlam_bdd θ₀ h0_mem r).1
  have hf_k0 : ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ 0 f θ₀ (fun _ ↦ h) = f θ₀ := by
    simp
  have hf_k1 : ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ 1 f θ₀ (fun _ ↦ h) =
      ⟪h, binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀⟫ := by
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_one_apply]
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      gradient_binLogProbRate hpos0 hdiff0 y, binScore_eq_binScoreRate (hAss.p_eq h0_mem r)]
  have hf_k2 : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f θ₀ (fun _ ↦ h) =
      (1 / 2) * ⟪h, (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h⟫ := by
    simp only [Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul, iteratedFDeriv_two_apply]
    rw [inner_toEuclideanLin_binHessian, one_div]
  have hsum3 : ∑ k ∈ Finset.range (2 + 1),
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ k f θ₀ (fun _ ↦ h) =
      f θ₀ + ⟪h, binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀⟫ +
        (1 / 2) * ⟪h, (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h⟫ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hf_k0, hf_k1, hf_k2]
  rw [binLogProb_eq_binLogProbRate (lam_r := fun ϑ ↦ lam ϑ r) (hAss.p_eq h1_mem r) y,
    binLogProb_eq_binLogProbRate (lam_r := fun ϑ ↦ lam ϑ r) (hAss.p_eq h0_mem r) y]
  have hsub : f (θ₀ + h) - f θ₀ - ⟪h, binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀⟫ -
      (1 / 2) * ⟪h, (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h⟫ =
      ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (θ₀ + t • h) (fun _ ↦ h) := by
    rw [htay, hsum3]; ring
  rw [hsub, smul_eq_mul, abs_mul, abs_inv, show |((Nat.factorial 2 : ℕ) : ℝ)| = 2 by norm_num]
  have hnorm_le : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (θ₀ + t • h) (fun _ ↦ h)‖ ≤ C * ‖h‖ ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h3 : ‖iteratedFDeriv ℝ 3 f (θ₀ + t • h) (fun _ ↦ h)‖ ≤ C * ‖h‖ ^ 3 := by
      have hop := (iteratedFDeriv ℝ 3 f (θ₀ + t • h)).le_opNorm (fun _ ↦ h)
      have hprod : ∏ _ : Fin 3, ‖h‖ = ‖h‖ ^ 3 := by simp
      rw [hprod] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right (hC 3 (by norm_num) r y _ (hseg t ht_icc))
        (by positivity))
    exact (mul_le_mul_of_nonneg_right h1t (norm_nonneg _)).trans (by simpa using h3)
  have hint_le : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (θ₀ + t • h) (fun _ ↦ h)| ≤ C * ‖h‖ ^ 3 := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  calc (2 : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (θ₀ + t • h) (fun _ ↦ h)|
      ≤ (2 : ℝ)⁻¹ * (C * ‖h‖ ^ 3) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (C / 2) * ‖h‖ ^ 3 := by ring

/-- Aggregated log-likelihood score `∇ℓ_T(θ) = ∑_{t < T} G_t s_t(Y_t; θ)` for feasible paths. -/
def phaseLogLikGrad {I₀ : Type*} [Fintype I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
  ∑ t : Fin T, let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    boolVal (x t).1 • binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) (x t).2 θ

/-- Definitional equality for `phaseLogLikGrad`. -/
theorem phaseLogLikGrad_def {I₀ : Type*} [Fintype I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool) :
    phaseLogLikGrad K T hK p lam x = fun θ ↦ ∑ t : Fin T,
      let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      boolVal (x t).1 • binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) (x t).2 θ := by rfl

theorem phaseLogLikGrad_apply {I₀ : Type*} [Fintype I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) :
    phaseLogLikGrad K T hK p lam x θ = ∑ t : Fin T,
      let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      boolVal (x t).1 • binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) (x t).2 θ := by rfl

/-- Aggregated log-likelihood Hessian `∇²ℓ_T(θ) = ∑_{t < T} G_t J_t(Y_t; θ)`. -/
def phaseLogLikHess {I₀ : Type*} [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  ∑ t : Fin T, let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    boolVal (x t).1 • binHessian (fun ϑ ↦ lam ϑ r) (x t).2 θ

/-- Definitional equality for `phaseLogLikHess`. -/
theorem phaseLogLikHess_def {I₀ : Type*} [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool) :
    phaseLogLikHess K T hK lam x = fun θ ↦ ∑ t : Fin T,
      let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      boolVal (x t).1 • binHessian (fun ϑ ↦ lam ϑ r) (x t).2 θ := by rfl

theorem phaseLogLikHess_apply {I₀ : Type*} [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) :
    phaseLogLikHess K T hK lam x θ = ∑ t : Fin T,
      let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      boolVal (x t).1 • binHessian (fun ϑ ↦ lam ϑ r) (x t).2 θ := by rfl

theorem dedNormalizedScore_eq_phaseLogLikGrad {I₀ : Type*} [Fintype I₀] (K T : ℕ)
    (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (x : Fin T → Bool × Bool) :
    dedNormalizedScore K T hK p lam θ₀ x =
      (Real.sqrt T)⁻¹ • phaseLogLikGrad K T hK p lam x θ₀ := by
  rw [dedNormalizedScore_apply, phaseLogLikGrad_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [binScore_apply, smul_smul, mul_div_assoc]

theorem phaseLogLik_eq_sum_fin {I₀ : Type*} {K T : ℕ} (hK : 0 < K)
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ} {x : Fin T → Bool × Bool}
    (hx : IsFeasiblePath T x) (θ : EuclideanSpace ℝ I₀) :
    phaseLogLik K T p x θ =
      ∑ t : Fin T, boolVal (x t).1 *
        binLogProb (fun ϑ ↦ p ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ := by
  classical
  let g : Fin T → Fin K := fun t ↦ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _), phaseLogLik_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmod : ∀ t : Fin T, g t = r ↔ t.1 % K = r.1 := fun _ ↦ Fin.ext_iff
  have hsplit : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
        boolVal (x t).1 * binLogProb (fun ϑ ↦ p ϑ (g t)) (x t).2 θ =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
        if (x t).2 then Real.log (p θ r) else 0) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
        if (x t).1 && !(x t).2 then Real.log (1 - p θ r) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.mp ht).2]
    cases hg1 : (x t).1 <;> cases hy2 : (x t).2
    · simp
    · exact absurd hy2 (by rw [(isFeasiblePath_iff T x).mp hx t hg1]; decide)
    · simp
    · simp
  have hdet_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
        if (x t).2 then Real.log (p θ r) else 0) =
      (phaseDetectCount K T x r : ℝ) * Real.log (p θ r) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_filter]
    congr 1; norm_cast
    rw [phaseDetectCount_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [hmod t]
  have hmiss_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
        if (x t).1 && !(x t).2 then Real.log (1 - p θ r) else 0) =
      ((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) *
        Real.log (1 - p θ r) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_filter]
    congr 1; norm_cast
    have hsum := Finset.card_filter_add_card_filter_not (fun t : Fin T ↦ (x t).2 = true)
      (s := Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true))
    have h1 : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).filter
        (fun t ↦ (x t).2 = true) =
        Finset.univ.filter (fun t ↦ g t = r ∧ (x t).2 = true) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun ⟨hg, hy⟩ ↦ ⟨⟨hg, Bool.eq_true_of_not_eq_false
        fun hf ↦ Bool.false_ne_true (((isFeasiblePath_iff T x).mp hx t hf).symm.trans hy)⟩, hy⟩⟩
    have h2 : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).filter
        (fun t ↦ ¬ (x t).2 = true) = Finset.univ.filter (fun t ↦ g t = r ∧
          ((x t).1 && !(x t).2) = true) := by
      ext t; simp [Bool.and_eq_true, Bool.not_eq_true, and_assoc]
    have hact : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).card =
        phaseActiveCount K T x r := by
      rw [phaseActiveCount_apply, Finset.card_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [hmod t]
    have hdet : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).2 = true)).card =
        phaseDetectCount K T x r := by
      rw [phaseDetectCount_apply, Finset.card_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [hmod t]
    rw [h1, h2, hact, hdet] at hsum; omega
  rw [hsplit, hdet_eq, hmiss_eq]

theorem gradient_phaseLogLik {I₀ : Type*} [Fintype I₀] {K T : ℕ} (hK : 0 < K)
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ θ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) (hθ : θ ∈ interior Θ)
    {x : Fin T → Bool × Bool} (hx : IsFeasiblePath T x) :
    gradient (phaseLogLik K T p x) θ = phaseLogLikGrad K T hK p lam x θ := by
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  have hev : phaseLogLik K T p x =ᶠ[𝓝 θ]
      fun ϑ ↦ ∑ t : Fin T, boolVal (x t).1 *
        binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hθ) fun ϑ _ ↦
      phaseLogLik_eq_sum_fin hK hx ϑ
  rw [hev.gradient_eq, phaseLogLikGrad_apply]
  have hterm : ∀ t : Fin T,
      DifferentiableAt ℝ (fun ϑ ↦ boolVal (x t).1 *
        binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ) θ ∧
      gradient (fun ϑ ↦ boolVal (x t).1 *
        binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ) θ =
        boolVal (x t).1 • binScore (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩)
          (fun ϑ' ↦ lam ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ := by
    intro t
    let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    have hV_open : IsOpen (U ∩ {ϑ | 0 < lam ϑ r}) :=
      isOpen_inter_pos_of_contDiffOn hU (hcont r)
    have hθV : θ ∈ U ∩ {ϑ | 0 < lam ϑ r} :=
      ⟨hΘU (interior_subset hθ), hmin.trans_le (hlam_bdd θ (interior_subset hθ) r).1⟩
    have hbin_cd : ContDiffAt ℝ 3 (binLogProbRate (fun ϑ' ↦ lam ϑ' r) (x t).2) θ :=
      (contDiffOn_binLogProbRate (hcont r) (x t).2).contDiffAt (hV_open.mem_nhds hθV)
    have hev_t : binLogProb (fun ϑ' ↦ p ϑ' r) (x t).2 =ᶠ[𝓝 θ]
        binLogProbRate (fun ϑ' ↦ lam ϑ' r) (x t).2 :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hθ) fun ϑ hϑ ↦
        binLogProb_eq_binLogProbRate (hAss.p_eq hϑ r) (x t).2
    have hbin_diff : DifferentiableAt ℝ (binLogProb (fun ϑ' ↦ p ϑ' r) (x t).2) θ :=
      (hbin_cd.differentiableAt (by norm_num)).congr_of_eventuallyEq hev_t
    have hlam_diff : DifferentiableAt ℝ (fun ϑ' ↦ lam ϑ' r) θ :=
      ((hcont r).differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hΘU (interior_subset hθ)))
    refine ⟨hbin_diff.const_mul _, ?_⟩
    rw [show (fun ϑ ↦ boolVal (x t).1 * binLogProb (fun ϑ' ↦ p ϑ' r) (x t).2 ϑ) =
        boolVal (x t).1 • binLogProb (fun ϑ' ↦ p ϑ' r) (x t).2 from rfl,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      gradient_binLogProb hθ (fun ϑ hϑ ↦ hAss.p_eq hϑ r) hθV.2 hlam_diff]
  have hgrad_sum :
      gradient (fun ϑ ↦ ∑ t : Fin T, boolVal (x t).1 *
          binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ) θ =
        ∑ t : Fin T, gradient (fun ϑ ↦ boolVal (x t).1 *
          binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ) θ := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).injective
    simp only [toDual_gradient, map_sum]
    have hfn : (fun ϑ ↦ ∑ t : Fin T, boolVal (x t).1 *
        binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ) =
        ∑ t : Fin T, fun ϑ ↦ boolVal (x t).1 *
          binLogProb (fun ϑ' ↦ p ϑ' ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 ϑ := by
      ext ϑ; simp
    rw [hfn, fderiv_sum fun t _ ↦ (hterm t).1]
  rw [hgrad_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (hterm t).2

theorem exists_ball_binScore_taylor {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ ρ > 0, ∃ C ≥ 0, Metric.ball θ₀ ρ ⊆ Θ ∧
      ∀ (r : Fin K) (y : Bool) (h : EuclideanSpace ℝ I₀), ‖h‖ < ρ →
        ‖binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y (θ₀ + h) -
          binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀ -
          (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h‖ ≤ C * ‖h‖ ^ 2 := by
  classical
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hAss.theta0_mem_interior
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  have hC_pair : ∀ q : Fin K × Bool, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ 2, ∀ θ ∈ Θ,
      ‖iteratedFDeriv ℝ m (gradient (binLogProbRate (fun ϑ ↦ lam ϑ q.1) q.2)) θ‖ ≤ C := by
    rintro ⟨r, y⟩
    have hV_open : IsOpen (U ∩ {ϑ | 0 < lam ϑ r}) :=
      isOpen_inter_pos_of_contDiffOn hU (hcont r)
    have hΘV : Θ ⊆ U ∩ {ϑ | 0 < lam ϑ r} := fun θ hθ ↦
      ⟨hΘU hθ, hmin.trans_le (hlam_bdd θ hθ r).1⟩
    have hf_cd : ContDiffOn ℝ 3 (binLogProbRate (fun ϑ ↦ lam ϑ r) y) (U ∩ {ϑ | 0 < lam ϑ r}) :=
      contDiffOn_binLogProbRate (hcont r) y
    have hg_cd : ContDiffOn ℝ 2 (gradient (binLogProbRate (fun ϑ ↦ lam ϑ r) y))
        (U ∩ {ϑ | 0 < lam ϑ r}) := by
      have hcomp : gradient (binLogProbRate (fun ϑ ↦ lam ϑ r) y) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm ∘
            fderiv ℝ (binLogProbRate (fun ϑ ↦ lam ϑ r) y) := by
        ext ϑ; simp [gradient]
      rw [hcomp]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm.contDiff.comp_contDiffOn
        (hf_cd.fderiv_of_isOpen hV_open (by norm_num))
    exact hg_cd.exists_nonneg_bound_iteratedFDeriv_of_isOpen hV_open hAss.isCompact hΘV
  choose C hC0 hC_le using hC_pair
  let Ctot := ∑ q : Fin K × Bool, C q
  refine ⟨ρ, hρ_pos, Ctot, Finset.sum_nonneg fun q _ ↦ hC0 q, hball.trans interior_subset,
    fun r y h hh ↦ ?_⟩
  let g := binLogProbRate (fun ϑ ↦ lam ϑ r) y
  let f := gradient g
  have hV_open : IsOpen (U ∩ {ϑ | 0 < lam ϑ r}) :=
    isOpen_inter_pos_of_contDiffOn hU (hcont r)
  have hΘV : Θ ⊆ U ∩ {ϑ | 0 < lam ϑ r} := fun θ hθ ↦
    ⟨hΘU hθ, hmin.trans_le (hlam_bdd θ hθ r).1⟩
  have hg_cd_V : ContDiffOn ℝ 3 g (U ∩ {ϑ | 0 < lam ϑ r}) :=
    contDiffOn_binLogProbRate (hcont r) y
  have hf_cd_V : ContDiffOn ℝ 2 f (U ∩ {ϑ | 0 < lam ϑ r}) := by
    have hcomp : f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm ∘ fderiv ℝ g := by
      ext ϑ; simp [f, gradient]
    rw [hcomp]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm.contDiff.comp_contDiffOn
      (hg_cd_V.fderiv_of_isOpen hV_open (by norm_num))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • h ∈ Θ := fun t ht ↦ by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1 : ℕ) f (θ₀ + t • h) := fun t ht ↦
    hf_cd_V.contDiffAt (hV_open.mem_nhds (hΘV (hseg t ht)))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd_seg
  have h0_mem : θ₀ ∈ Θ := hAss.theta0_mem
  have h1_mem : θ₀ + h ∈ Θ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hlam0_diff : DifferentiableAt ℝ (fun ϑ ↦ lam ϑ r) θ₀ :=
    ((hcont r).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hΘU h0_mem))
  have hlam1_diff : DifferentiableAt ℝ (fun ϑ ↦ lam ϑ r) (θ₀ + h) :=
    ((hcont r).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hΘU h1_mem))
  have hlam0_pos : 0 < lam θ₀ r := hmin.trans_le (hlam_bdd θ₀ h0_mem r).1
  have hlam1_pos : 0 < lam (θ₀ + h) r := hmin.trans_le (hlam_bdd (θ₀ + h) h1_mem r).1
  have hf_hess : fderiv ℝ f θ₀ h = (binHessian (fun ϑ ↦ lam ϑ r) y θ₀).toEuclideanLin h := by
    refine ext_inner_left ℝ fun u ↦ ?_
    have hg_at0 : ContDiffAt ℝ 2 g θ₀ :=
      (hg_cd_V.contDiffAt (hV_open.mem_nhds (hΘV h0_mem))).of_le (by norm_num)
    have hfd_f : HasFDerivAt (fun ϑ ↦ ⟪u, f ϑ⟫)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀) u).comp (fderiv ℝ f θ₀)) θ₀ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀) u).hasFDerivAt.comp θ₀
        ((hf_cd_V.contDiffAt (hV_open.mem_nhds (hΘV h0_mem))).of_le
          (by norm_num)).differentiableAt_one.hasFDerivAt
    have hfd_eq : fderiv ℝ (fun ϑ ↦ ⟪u, f ϑ⟫) θ₀ = fderiv ℝ (fun ϑ ↦ fderiv ℝ g ϑ u) θ₀ :=
      Filter.EventuallyEq.fderiv_eq (Eventually.of_forall fun ϑ ↦ by
        dsimp only
        rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient])
    have hev_g : HasFDerivAt (fun ϑ ↦ fderiv ℝ g ϑ u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) θ₀)) θ₀ :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp θ₀
        ((hg_at0.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hLHS : ⟪u, fderiv ℝ f θ₀ h⟫ = fderiv ℝ (fderiv ℝ g) θ₀ h u := by
      have hclm := (hfd_f.fderiv).symm
      have h1 : fderiv ℝ (fun ϑ ↦ ⟪u, f ϑ⟫) θ₀ h = ⟪u, fderiv ℝ f θ₀ h⟫ := by
        rw [← hclm]; simp
      rw [← h1, hfd_eq, hev_g.fderiv]; rfl
    rw [hLHS, (hg_at0.isSymmSndFDerivAt (by norm_num)).eq h u, inner_toEuclideanLin_binHessian]
  have hscore0 : f θ₀ = binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y θ₀ := by
    rw [binScore_eq_binScoreRate (hAss.p_eq h0_mem r)]
    exact gradient_binLogProbRate hlam0_pos hlam0_diff y
  have hscore1 : f (θ₀ + h) = binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) y (θ₀ + h) := by
    rw [binScore_eq_binScoreRate (hAss.p_eq h1_mem r)]
    exact gradient_binLogProbRate hlam1_pos hlam1_diff y
  rw [← hscore1, ← hscore0, ← hf_hess]
  have hsum2 : ∑ k ∈ Finset.range (1 + 1),
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ k f θ₀ (fun _ ↦ h) =
      f θ₀ + fderiv ℝ f θ₀ h := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hsub : f (θ₀ + h) - f θ₀ - fderiv ℝ f θ₀ h =
      ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 1 • iteratedFDeriv ℝ (1 + 1) f (θ₀ + t • h) (fun _ ↦ h) := by
    rw [htay, hsum2]; abel
  rw [hsub, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  have hnorm_le : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) ^ 1 • iteratedFDeriv ℝ (1 + 1) f (θ₀ + t • h) (fun _ ↦ h)‖ ≤ Ctot * ‖h‖ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have h1t : 1 - t ≤ 1 := by linarith [ht.1]
    have h2 : ‖iteratedFDeriv ℝ 2 f (θ₀ + t • h) (fun _ ↦ h)‖ ≤ Ctot * ‖h‖ ^ 2 := by
      have hop := (iteratedFDeriv ℝ 2 f (θ₀ + t • h)).le_opNorm (fun _ ↦ h)
      have hprod : ∏ _ : Fin 2, ‖h‖ = ‖h‖ ^ 2 := by simp
      rw [hprod] at hop
      have hC_mem : ‖iteratedFDeriv ℝ 2 f (θ₀ + t • h)‖ ≤ Ctot :=
        (hC_le (r, y) 2 le_rfl _ (hseg t ht_icc)).trans
          (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ (r, y)))
      exact hop.trans (mul_le_mul_of_nonneg_right hC_mem (by positivity))
    exact (mul_le_mul_of_nonneg_right h1t (norm_nonneg _)).trans (by simpa using h2)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le

theorem continuousOn_phaseFisher {I₀ : Type*} [Fintype I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) (r : Fin K) (i j : I₀) :
    ContinuousOn (fun θ ↦ phaseFisher K p lam r θ i j) Θ := by
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  have hgrad_cont : ContinuousOn (gradient (fun ϑ ↦ lam ϑ r)) Θ := by
    have hcomp : gradient (fun ϑ ↦ lam ϑ r) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm ∘
          fderiv ℝ (fun ϑ ↦ lam ϑ r) := by
      ext ϑ; simp [gradient]
    rw [hcomp]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I₀)).symm.continuous.comp_continuousOn
      ((hcont r).continuousOn_fderiv_of_isOpen hU (by norm_num))).mono hΘU
  have hlam_cont : ContinuousOn (fun θ ↦ lam θ r) Θ := ((hcont r).continuousOn).mono hΘU
  have heq : Set.EqOn (fun θ ↦ phaseFisher K p lam r θ i j)
      (fun θ ↦ ((Real.exp (-lam θ r)) / (1 - Real.exp (-lam θ r))) *
        (gradient (fun ϑ ↦ lam ϑ r) θ i * gradient (fun ϑ ↦ lam ϑ r) θ j)) Θ := by
    intro θ hθ
    dsimp only
    rw [phaseFisher_apply, Matrix.smul_apply, smul_eq_mul, outerProdVec_apply, hAss.p_eq hθ r]
    congr 1; ring
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div hlam_cont.neg.rexp (continuousOn_const.sub hlam_cont.neg.rexp)
      fun θ hθ ↦ (one_sub_exp_neg_pos (hmin.trans_le (hlam_bdd θ hθ r).1)).ne'
  · exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hgrad_cont).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hgrad_cont)

end SingleBinDerivatives

/-! ### 2. Single-Bin Second Moment Identity (`lem:second_moment_identity`) -/

section SecondMomentIdentity

private lemma outerProdVec_smul {I₀ : Type*} (c : ℝ) (v : EuclideanSpace ℝ I₀) :
    outerProdVec (c • v) = (c ^ 2) • outerProdVec v := by
  ext i j
  simp only [outerProdVec_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Single-bin negative expected Hessian equals `phaseFisher` (`lem:second_moment_identity`). -/
theorem second_moment_identity_hessian {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀}
    (hlam_pos : 0 < lam_r θ) (hlam : ContDiffAt ℝ 2 lam_r θ) :
    let p_val := 1 - Real.exp (-lam_r θ);
    -(p_val • binHessian lam_r true θ + (1 - p_val) • binHessian lam_r false θ) =
      ((1 - p_val) / p_val) • outerProdVec (gradient lam_r θ) := by
  intro p_val
  have hp_pos : 0 < p_val := one_sub_exp_neg_pos hlam_pos
  rw [binHessian_true hlam_pos hlam, binHessian_false]
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [p_val] at hp_pos ⊢
  field_simp [hp_pos.ne']
  ring

/-- Single-bin expected score outer product equals `phaseFisher` (`lem:second_moment_identity`). -/
theorem second_moment_identity_score {I₀ : Type*} [Fintype I₀]
    {lam_r : EuclideanSpace ℝ I₀ → ℝ} {θ : EuclideanSpace ℝ I₀} (hlam_pos : 0 < lam_r θ) :
    let p_val := 1 - Real.exp (-lam_r θ)
    p_val • outerProdVec (binScoreRate lam_r true θ) +
        (1 - p_val) • outerProdVec (binScoreRate lam_r false θ) =
      ((1 - p_val) / p_val) • outerProdVec (gradient lam_r θ) := by
  intro p_val
  have hp_pos : 0 < p_val := one_sub_exp_neg_pos hlam_pos
  have hst : binScoreRate lam_r true θ = ((1 - p_val) / p_val) • gradient lam_r θ := by
    rw [binScoreRate_apply, boolVal_true]
  have hsf : binScoreRate lam_r false θ = (-1 : ℝ) • gradient lam_r θ := by
    rw [binScoreRate_apply, boolVal_false]
    congr 1
    change (0 - p_val) / p_val = -1
    field_simp [hp_pos.ne']; ring
  rw [hst, hsf, outerProdVec_smul, outerProdVec_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hp_pos.ne']
  ring

/-- **Lemma (`lem:second_moment_identity`)**: For `Y ~ Ber(p_r(θ))` under `HasDEDLANAssumptions`,
`-E_θ[J_r(Y; θ)] = E_θ[s_r(Y; θ) s_r(Y; θ)ᵀ] = I_r(θ)`. -/
theorem second_moment_identity {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ θ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) (hθ : θ ∈ Θ) (r : Fin K) :
    -(p θ r • binHessian (fun ϑ ↦ lam ϑ r) true θ +
        (1 - p θ r) • binHessian (fun ϑ ↦ lam ϑ r) false θ) =
      phaseFisher K p lam r θ ∧
    p θ r • outerProdVec (binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) true θ) +
        (1 - p θ r) • outerProdVec (binScore (fun ϑ ↦ p ϑ r) (fun ϑ ↦ lam ϑ r) false θ) =
      phaseFisher K p lam r θ := by
  obtain ⟨lamMin, _lamMax, hmin, _hminmax, hlam_bdd⟩ := hAss.exists_lam_bounds
  obtain ⟨U, hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  have hlam_pos : 0 < lam θ r := hmin.trans_le (hlam_bdd θ hθ r).1
  have hlam_cd : ContDiffAt ℝ 2 (fun ϑ ↦ lam ϑ r) θ :=
    ((hcont r).contDiffAt (hU.mem_nhds (hΘU hθ))).of_le (by norm_num)
  have hp_eq := hAss.p_eq hθ r
  refine ⟨?_, ?_⟩
  · rw [phaseFisher_apply, hp_eq]
    exact second_moment_identity_hessian hlam_pos hlam_cd
  · rw [binScore_eq_binScoreRate hp_eq, binScore_eq_binScoreRate hp_eq, phaseFisher_apply, hp_eq]
    exact second_moment_identity_score (lam_r := fun ϑ ↦ lam ϑ r) hlam_pos

end SecondMomentIdentity


end Papers.arxiv_2605_23210

end
