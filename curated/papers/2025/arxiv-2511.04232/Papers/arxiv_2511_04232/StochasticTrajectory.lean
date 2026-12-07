module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_04232.AlgorithmEquivalence
public import Papers.arxiv_2511_04232.Defs

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Closed-Loop Stochastic Trajectory, Filtrations, Smooth Descent, and Moment Sums

Formalizes the closed-loop stochastic Diag-OCP trajectory unfolding and equivalence API, historical
filtration measurability and causal predictability, the smooth descent lemma for Lipschitz
gradients, Bochner integrability of iterates, gradients, and auxiliary objective values, and
quadratic Jensen bounds on bias-corrected first-moment sums from Section 4.3 and Appendix A.5–A.6
of `arXiv:2511.04232v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section StochasticTrajectory

variable {d : ℕ} {Ω : Type*}

/-! ### Unfolding and trajectory-equivalence API -/

/-- Defining equation for `diagOcpStochasticState`. -/
theorem diagOcpStochasticState_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticState M β₁ β₂ f x_init ζ H k ω =
      diagOcpFeedback M β₁ β₂ x_init (fun j y ↦ gradient f y + ζ j ω) (fun j _ ↦ H j ω) k :=
  rfl

/-- Initial state `k = 0` of `diagOcpStochasticState`. -/
@[simp, grind =]
theorem diagOcpStochasticState_zero (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    diagOcpStochasticState M β₁ β₂ f x_init ζ H 0 ω = (x_init, 0, 0) := rfl

/-- First state `k = 1` of `diagOcpStochasticState`. -/
@[simp, grind =]
theorem diagOcpStochasticState_one (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    diagOcpStochasticState M β₁ β₂ f x_init ζ H 1 ω =
      (x_init, (1 - β₁) • (gradient f x_init + ζ 1 ω), (1 - β₂) • H 1 ω) := rfl

/-- Step recurrence for `diagOcpStochasticState` at `k + 2`. -/
@[simp, grind =]
theorem diagOcpStochasticState_succ_succ (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 2) ω =
      let prev := diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω
      let x_next := prev.1 -
        diagOcpDir M ((1 - β₂ ^ (k + 1))⁻¹ • prev.2.2) ((1 - β₁ ^ (k + 1))⁻¹ • prev.2.1) (k + 1)
      (x_next, β₁ • prev.2.1 + (1 - β₁) • (gradient f x_next + ζ (k + 2) ω),
        β₂ • prev.2.2 + (1 - β₂) • H (k + 2) ω) := by
  simp [diagOcpStochasticState_def, diagOcpFeedback_succ_succ]

/-- Defining equation for `diagOcpStochasticIter`. -/
theorem diagOcpStochasticIter_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω =
      (diagOcpStochasticState M β₁ β₂ f x_init ζ H k ω).1 := rfl

/-- Dummy index `k = 0` iterate of `diagOcpStochasticIter`. -/
@[simp, grind =]
theorem diagOcpStochasticIter_zero (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    diagOcpStochasticIter M β₁ β₂ f x_init ζ H 0 ω = x_init := rfl

/-- Initial `k = 1` iterate of `diagOcpStochasticIter`. -/
@[simp, grind =]
theorem diagOcpStochasticIter_one (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    diagOcpStochasticIter M β₁ β₂ f x_init ζ H 1 ω = x_init := rfl

/-- Defining equation for `diagOcpStochasticGrad`. -/
theorem diagOcpStochasticGrad_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k ω =
      gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω) + ζ k ω := rfl

/-- Compatibility of `diagOcpStochasticGrad` with `stochasticGrad`. -/
theorem diagOcpStochasticGrad_eq_stochasticGrad (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k ω =
      stochasticGrad (gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω)) (ζ k ω) :=
  (stochasticGrad_apply _ _).symm

/-- Each sample path of `diagOcpStochasticIter` coincides with `diagOcpTraj` driven by the
realized streams `j ↦ diagOcpStochasticGrad ... j ω` and `j ↦ H j ω`. -/
theorem diagOcpStochasticIter_eq_diagOcpTraj (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω =
      diagOcpTraj M β₁ β₂ x_init
        (fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω)
        (fun j ↦ H j ω) k :=
  diagOcpFeedback_traj_eq M β₁ β₂ x_init (fun j y ↦ gradient f y + ζ j ω) (fun j _ ↦ H j ω) k

private lemma diagOcpStochasticState_moments_eq (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    ∀ k : ℕ,
      (diagOcpStochasticState M β₁ β₂ f x_init ζ H k ω).2.1 =
        diagOcpFirstMoment β₁ (fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω) k ∧
      (diagOcpStochasticState M β₁ β₂ f x_init ζ H k ω).2.2 =
        diagOcpSecondMoment β₂ (fun j ↦ H j ω) k
  | 0 => by simp
  | 1 => by simp [diagOcpStochasticGrad_def]
  | k + 2 => by
    obtain ⟨ihm, ihD⟩ := diagOcpStochasticState_moments_eq M β₁ β₂ f x_init ζ H ω (k + 1)
    refine ⟨?_, ?_⟩
    · rw [diagOcpStochasticState_succ_succ, diagOcpFirstMoment_succ, ← ihm,
        diagOcpStochasticGrad_def, diagOcpStochasticIter_def, diagOcpStochasticState_succ_succ]
    · rw [diagOcpStochasticState_succ_succ, diagOcpSecondMoment_succ, ← ihD]

/-- Defining equation for `diagOcpHistorySigma`. -/
theorem diagOcpHistorySigma_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    diagOcpHistorySigma M β₁ β₂ f x_init ζ H n =
      ⨆ j ∈ Finset.Icc 1 n,
        (MeasurableSpace.comap (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j) inferInstance ⊔
          MeasurableSpace.comap (H j) inferInstance) := rfl

/-- Trivial historical `σ`-algebra at `n = 0`. -/
@[simp, grind =]
theorem diagOcpHistorySigma_zero (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpHistorySigma M β₁ β₂ f x_init ζ H 0 = ⊥ := by
  simp [diagOcpHistorySigma_def]

/-- Monotonicity of the historical `σ`-algebra `\mathcal{F}_n` in `n`. -/
theorem diagOcpHistorySigma_mono (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    Monotone (diagOcpHistorySigma M β₁ β₂ f x_init ζ H) := by
  intro m n hmn
  rw [diagOcpHistorySigma_def, diagOcpHistorySigma_def]
  refine iSup₂_le fun j hj ↦ ?_
  exact le_iSup₂_of_le j
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmn⟩) le_rfl

/-! ### Measurability and filtration adaptedness -/

private lemma measurable_toEuclideanLin_comp [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun ω ↦ Matrix.toEuclideanLin (A ω) (v ω)) := by
  change Measurable (fun ω ↦ WithLp.toLp 2 (A ω *ᵥ WithLp.ofLp (v ω)))
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv))

private lemma measurable_matrix_sub_comp [MeasurableSpace Ω]
    {A B : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma measurable_matrix_smul_comp [MeasurableSpace Ω] (c : ℝ)
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ c • A ω) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hA)

private lemma measurable_diagOcpDir_comp [MeasurableSpace Ω] (M : Matrix (Fin d) (Fin d) ℝ)
    {D_hat : Ω → Matrix (Fin d) (Fin d) ℝ} {m_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hD : Measurable D_hat) (hm : Measurable m_hat) :
    ∀ l : ℕ, Measurable (fun ω ↦ diagOcpDir M (D_hat ω) (m_hat ω) l)
  | 0 => by
    simp only [diagOcpDir_zero]
    exact measurable_toEuclideanLin_comp measurable_const hm
  | l + 1 => by
    simp only [diagOcpDir_succ]
    have h1 : Measurable (fun ω ↦ Matrix.toEuclideanLin M (m_hat ω)) :=
      measurable_toEuclideanLin_comp measurable_const hm
    have hA : Measurable (fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) - M * D_hat ω) :=
      measurable_matrix_sub_comp measurable_const (measurable_const.mul hD)
    have h2 : Measurable (fun ω ↦
        Matrix.toEuclideanLin (1 - M * D_hat ω) (diagOcpDir M (D_hat ω) (m_hat ω) l)) :=
      measurable_toEuclideanLin_comp hA (measurable_diagOcpDir_comp M hD hm l)
    exact h1.add h2

/-- Borel measurability of the closed-loop stochastic Diag-OCP state `(x_k, m_k, D_k)` whenever
the noise streams `ζ j` and `H j` are measurable. -/
theorem measurable_diagOcpStochasticState [MeasurableSpace Ω] (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j)) :
    ∀ k : ℕ, Measurable (diagOcpStochasticState M β₁ β₂ f x_init ζ H k)
  | 0 => measurable_const
  | 1 => by
    have hfn : diagOcpStochasticState M β₁ β₂ f x_init ζ H 1 = fun ω ↦
        (x_init, (1 - β₁) • (gradient f x_init + ζ 1 ω), (1 - β₂) • H 1 ω) :=
      funext (diagOcpStochasticState_one M β₁ β₂ f x_init ζ H)
    rw [hfn]
    have hm : Measurable (fun ω ↦ (1 - β₁) • (gradient f x_init + ζ 1 ω)) :=
      (measurable_const.add (hζ 1)).const_smul (1 - β₁)
    have hD : Measurable (fun ω ↦ (1 - β₂) • H 1 ω) :=
      measurable_matrix_smul_comp (1 - β₂) (hH 1)
    exact measurable_const.prodMk (hm.prodMk hD)
  | k + 2 => by
    have hfn : diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 2) = fun ω ↦
        let prev := diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω
        let x_next := prev.1 -
          diagOcpDir M ((1 - β₂ ^ (k + 1))⁻¹ • prev.2.2) ((1 - β₁ ^ (k + 1))⁻¹ • prev.2.1) (k + 1)
        (x_next, β₁ • prev.2.1 + (1 - β₁) • (gradient f x_next + ζ (k + 2) ω),
          β₂ • prev.2.2 + (1 - β₂) • H (k + 2) ω) :=
      funext (diagOcpStochasticState_succ_succ M β₁ β₂ f x_init ζ H k)
    rw [hfn]
    have ih := measurable_diagOcpStochasticState M β₁ β₂ f x_init hζ hH (k + 1)
    have hx_prev : Measurable (fun ω ↦ (diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).1) :=
      measurable_fst.comp ih
    have hm_prev : Measurable (fun ω ↦
        (diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).2.1) :=
      measurable_fst.comp (measurable_snd.comp ih)
    have hD_prev : Measurable (fun ω ↦
        (diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).2.2) :=
      measurable_snd.comp (measurable_snd.comp ih)
    have hdir := measurable_diagOcpDir_comp M
      (measurable_matrix_smul_comp (1 - β₂ ^ (k + 1))⁻¹ hD_prev)
      (hm_prev.const_smul (1 - β₁ ^ (k + 1))⁻¹) (k + 1)
    have hx_next := hx_prev.sub hdir
    have hg_next : Measurable (fun ω ↦
        gradient f ((diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).1 -
          diagOcpDir M ((1 - β₂ ^ (k + 1))⁻¹ •
            (diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).2.2)
            ((1 - β₁ ^ (k + 1))⁻¹ •
            (diagOcpStochasticState M β₁ β₂ f x_init ζ H (k + 1) ω).2.1) (k + 1)) +
          ζ (k + 2) ω) :=
      ((TauCeti.measurable_gradient f).comp hx_next).add (hζ (k + 2))
    have hm_next := (hm_prev.const_smul β₁).add (hg_next.const_smul (1 - β₁))
    have hD_next := (measurable_matrix_smul_comp β₂ hD_prev).add
      (measurable_matrix_smul_comp (1 - β₂) (hH (k + 2)))
    exact hx_next.prodMk (hm_next.prodMk hD_next)

/-- Borel measurability of the closed-loop stochastic parameter iterate `x_k`. -/
theorem measurable_diagOcpStochasticIter [MeasurableSpace Ω] (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j)) (k : ℕ) :
    Measurable (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k) :=
  measurable_fst.comp (measurable_diagOcpStochasticState M β₁ β₂ f x_init hζ hH k)

/-- Borel measurability of the realized stochastic gradient `g_k`. -/
theorem measurable_diagOcpStochasticGrad [MeasurableSpace Ω] (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j)) (k : ℕ) :
    Measurable (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k) :=
  ((TauCeti.measurable_gradient f).comp
    (measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH k)).add (hζ k)

/-- Sub-`σ`-algebra inclusion `\mathcal{F}_n \le m_\Omega` when `ζ` and `H` are measurable. -/
theorem diagOcpHistorySigma_le [mΩ : MeasurableSpace Ω] (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j)) (n : ℕ) :
    diagOcpHistorySigma M β₁ β₂ f x_init ζ H n ≤ mΩ := by
  rw [diagOcpHistorySigma_def]
  refine iSup₂_le fun j _ ↦ sup_le ?_ ?_
  · exact (measurable_diagOcpStochasticGrad M β₁ β₂ f x_init hζ hH j).comap_le
  · exact (hH j).comap_le

private lemma measurable_iter_succ_of_prefix_meas [MeasurableSpace Ω]
    (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (hg_meas : ∀ j, 1 ≤ j → j ≤ n → Measurable (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j))
    (hH_meas : ∀ j, 1 ≤ j → j ≤ n → Measurable (H j)) :
    Measurable (diagOcpStochasticIter M β₁ β₂ f x_init ζ H (n + 1)) := by
  have hm_meas : ∀ k, k ≤ n →
      Measurable (fun ω ↦ diagOcpFirstMoment β₁
        (fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω) k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      simp only [diagOcpFirstMoment_succ]
      exact ((ih (Nat.le_of_succ_le hk)).const_smul β₁).add
        ((hg_meas (k' + 1) (Nat.succ_pos k') hk).const_smul (1 - β₁))
  have hD_meas : ∀ k, k ≤ n →
      Measurable (fun ω ↦ diagOcpSecondMoment β₂ (fun j ↦ H j ω) k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      simp only [diagOcpSecondMoment_succ]
      exact (measurable_matrix_smul_comp β₂ (ih (Nat.le_of_succ_le hk))).add
        (measurable_matrix_smul_comp (1 - β₂) (hH_meas (k' + 1) (Nat.succ_pos k') hk))
  suffices hrec : ∀ k, k ≤ n →
      Measurable (diagOcpStochasticIter M β₁ β₂ f x_init ζ H (k + 1)) from hrec n le_rfl
  intro k hk
  induction k with
  | zero => exact measurable_const
  | succ k' ih =>
    set D_hat : Ω → Matrix (Fin d) (Fin d) ℝ :=
      fun ω ↦ (1 - β₂ ^ (k' + 1))⁻¹ • diagOcpSecondMoment β₂ (fun j ↦ H j ω) (k' + 1)
    set m_hat : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ (1 - β₁ ^ (k' + 1))⁻¹ •
        diagOcpFirstMoment β₁ (fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω) (k' + 1)
    have hD_k : Measurable D_hat := measurable_matrix_smul_comp _ (hD_meas (k' + 1) hk)
    have hm_k : Measurable m_hat := (hm_meas (k' + 1) hk).const_smul (1 - β₁ ^ (k' + 1))⁻¹
    have hstep : diagOcpStochasticIter M β₁ β₂ f x_init ζ H (k' + 2) = fun ω ↦
        diagOcpStochasticIter M β₁ β₂ f x_init ζ H (k' + 1) ω -
          diagOcpDir M (D_hat ω) (m_hat ω) (k' + 1) := by
      funext ω
      obtain ⟨ihm, ihD⟩ := diagOcpStochasticState_moments_eq M β₁ β₂ f x_init ζ H ω (k' + 1)
      rw [diagOcpStochasticIter_def, diagOcpStochasticState_succ_succ]
      dsimp only
      rw [ihm, ihD]
      rfl
    rw [hstep]
    exact (ih (Nat.le_of_succ_le hk)).sub (measurable_diagOcpDir_comp M hD_k hm_k (k' + 1))

/-- Causal predictability of the closed-loop parameter iterate: `x_{n+1}` is measurable with
respect to the historical `σ`-algebra `\mathcal{F}_n = \sigma(\{g_j, H_j\}_{j=1}^n)`. -/
theorem measurable_diagOcpStochasticIter_succ_historySigma (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    @Measurable Ω (EuclideanSpace ℝ (Fin d))
      (diagOcpHistorySigma M β₁ β₂ f x_init ζ H n) inferInstance
      (diagOcpStochasticIter M β₁ β₂ f x_init ζ H (n + 1)) := by
  refine @measurable_iter_succ_of_prefix_meas d Ω
    (diagOcpHistorySigma M β₁ β₂ f x_init ζ H n) M β₁ β₂ f x_init ζ H n
    (fun j hj1 hjn ↦ ?_) (fun j hj1 hjn ↦ ?_)
  · refine @Measurable.mono Ω (EuclideanSpace ℝ (Fin d))
      (MeasurableSpace.comap (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j) inferInstance)
      (diagOcpHistorySigma M β₁ β₂ f x_init ζ H n) inferInstance inferInstance
      (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j)
      (comap_measurable _) ?_ le_rfl
    rw [diagOcpHistorySigma_def]
    exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩) le_sup_left
  · refine @Measurable.mono Ω (Matrix (Fin d) (Fin d) ℝ)
      (MeasurableSpace.comap (H j) inferInstance)
      (diagOcpHistorySigma M β₁ β₂ f x_init ζ H n) inferInstance inferInstance
      (H j) (comap_measurable _) ?_ le_rfl
    rw [diagOcpHistorySigma_def]
    exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩) le_sup_right

/-! ### Smooth descent and Bochner integrability -/

/-- Smoothness descent lemma for differentiable functions with `L`-Lipschitz gradient:
`f` and `gradient f` are continuous, and `f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`
for all `x, y : EuclideanSpace ℝ (Fin d)`. -/
theorem smooth_descent_of_lipschitz_gradient {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    Continuous f ∧ Continuous (gradient f) ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  have hcf : Continuous f := hf.continuous
  have hcg : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip x y).continuous
  refine ⟨hcf, hcg, fun x y ↦ ?_⟩
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪gradient f x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t :=
    fun t ↦ by
      have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d)) (E := ℝ) t
        (hf (AffineMap.lineMap (k := ℝ) x y t)).hasGradientAt.hasFDerivAt
        AffineMap.hasDerivAt_lineMap
      rwa [InnerProductSpace.toDual_apply_apply] at hd
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradient f x, y - x⟫
    rw [one_mul] at hid
    have hss := HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ⟪gradient f (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤
        ⟪gradient f x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm
      (gradient f (AffineMap.lineMap (k := ℝ) x y t) - gradient f x) (y - x)
    rw [inner_sub_left] at hcs
    have hlt := hlip (AffineMap.lineMap (k := ℝ) x y t) x
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlt
    nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

private lemma integrable_of_ae_norm_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (hbd : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all P hbd)

private lemma abs_apply_le_of_lipschitz_gradient {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y : EuclideanSpace ℝ (Fin d),
      f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    |f x| ≤ |f x₀| + ‖gradient f x₀‖ * ‖x - x₀‖ + L / 2 * ‖x - x₀‖ ^ 2 := by
  have h1 : f x - f x₀ ≤ ‖gradient f x₀‖ * ‖x - x₀‖ + L / 2 * ‖x - x₀‖ ^ 2 := by
    linarith [hdesc x₀ x, real_inner_le_norm (gradient f x₀) (x - x₀)]
  have h2 : f x₀ - f x ≤ ‖gradient f x₀‖ * ‖x - x₀‖ + L / 2 * ‖x - x₀‖ ^ 2 := by
    have hneg_lip : ∀ a b, ‖gradient (-f) a - gradient (-f) b‖ ≤ L * ‖a - b‖ := fun a b ↦ by
      simp only [TauCeti.gradient_neg, neg_sub_neg, norm_sub_rev]; exact hlip a b
    have hneg_desc := (smooth_descent_of_lipschitz_gradient hL hf.neg hneg_lip).2.2 x₀ x
    simp only [Pi.neg_apply, TauCeti.gradient_neg, inner_neg_left] at hneg_desc
    have hcs : -⟪gradient f x₀, x - x₀⟫ ≤ ‖gradient f x₀‖ * ‖x - x₀‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-gradient f x₀) (x - x₀)
    linarith
  have habs : |f x - f x₀| ≤ ‖gradient f x₀‖ * ‖x - x₀‖ + L / 2 * ‖x - x₀‖ ^ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
    simpa only [sub_add_cancel] using abs_add_le (f x - f x₀) (f x₀)
  linarith

/-- Bochner integrability of `‖\nabla f(x_k)‖^2` on a probability space when `‖\nabla f‖ ≤ H_grad`.
-/
theorem integrable_norm_gradient_diagOcpStochasticIter_sq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H_grad : ℝ} (hgrad_bd : ∀ x, ‖gradient f x‖ ≤ H_grad)
    (x_init : EuclideanSpace ℝ (Fin d)) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j)) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω)‖ ^ 2) P :=
  integrable_of_ae_norm_le
    ((((TauCeti.measurable_gradient f).comp
      (measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH k)).norm).pow_const 2)
    (H_grad ^ 2) fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd _) 2

private lemma l2_opNorm_pow_le (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n : ℕ, 1 ≤ n → ‖A ^ n‖ ≤ ‖A‖ ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A (n + 1) (Nat.succ_pos n)) (norm_nonneg _))

private lemma gamma_uniform_bound {M : Matrix (Fin d) (Fin d) ℝ} {μ ρ β₂ : ℝ}
    (hρ₁ : ρ < 1) {H : ℕ → Matrix (Fin d) (Fin d) ℝ} (j : ℕ)
    (hnorm : ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ ≤ ρ)
    (hDinv : ‖(diagOcpSecondMomentHat β₂ H j)⁻¹‖ ≤ μ⁻¹) :
    ‖diagOcpGamma M (diagOcpSecondMomentHat β₂ H j) j‖ ≤ (1 + max ρ 0) * μ⁻¹ := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp
  have hpow : ‖(1 - M * diagOcpSecondMomentHat β₂ H j) ^ (j + 1)‖ ≤ max ρ 0 :=
    ((l2_opNorm_pow_le _ (j + 1) (Nat.succ_pos j)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (le_max_left ρ 0)) _)).trans
      ((pow_le_pow_of_le_one (le_max_right ρ 0)
        (max_le hρ₁.le zero_le_one) (Nat.succ_pos j)).trans_eq (pow_one _))
  rw [diagOcpGamma_apply]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 hpow)) hDinv
      (norm_nonneg _) (by positivity))

/-- Bochner integrability of `f(z_k)` along the closed-loop auxiliary sequence on a probability
space under `L`-Lipschitz gradient, `0 ≤ β₁ < 1`, bounded stochastic gradients, and contraction. -/
theorem integrable_comp_diagOcpAux_of_bounded_stochasticGrad [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix (Fin d) (Fin d) ℝ} {L μ ρ β₁ β₂ H_g : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hρ₁ : ρ < 1)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x_init : EuclideanSpace ℝ (Fin d)) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hnorm : ∀ j ω, 1 ≤ j →
      ‖1 - M * diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j‖ ≤ ρ)
    (hDinv : ∀ j ω, 1 ≤ j →
      ‖(diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j)⁻¹‖ ≤ μ⁻¹)
    (hg_bd : ∀ j ω, 1 ≤ j → ‖diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω‖ ≤ H_g)
    (k : ℕ) :
    Integrable (fun ω ↦ f (diagOcpAux β₁
      (fun j ↦ diagOcpStochasticIter M β₁ β₂ f x_init ζ H j ω) k)) P := by
  obtain ⟨hcf, _, hdesc⟩ := smooth_descent_of_lipschitz_gradient hL hf hlip
  let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  let z := fun j ω ↦ diagOcpAux β₁ (fun i ↦ x i ω) j
  have hx_meas : ∀ j, Measurable (x j) :=
    fun j ↦ measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH j
  have hz_meas : Measurable (z k) := by
    have hz_fn : z k = fun ω ↦ x k ω + (β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω) :=
      funext fun ω ↦ diagOcpAux_apply β₁ (fun i ↦ x i ω) k
    rw [hz_fn]
    exact (hx_meas k).add (((hx_meas k).sub (hx_meas (k - 1))).const_smul (β₁ / (1 - β₁)))
  set B : ℝ := (1 + max ρ 0) * μ⁻¹ * H_g
  have hstep_bd : ∀ j ω, ‖x (j + 1) ω - x j ω‖ ≤ B := fun j ω ↦ by
    cases j with
    | zero =>
      change ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H 1 ω -
          diagOcpStochasticIter M β₁ β₂ f x_init ζ H 0 ω‖ ≤ B
      rw [diagOcpStochasticIter_one, diagOcpStochasticIter_zero, sub_self, norm_zero]
      positivity
    | succ j' =>
      have hj : 1 ≤ j' + 1 := Nat.succ_pos j'
      change ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H (j' + 2) ω -
          diagOcpStochasticIter M β₁ β₂ f x_init ζ H (j' + 1) ω‖ ≤ B
      rw [diagOcpStochasticIter_eq_diagOcpTraj, diagOcpStochasticIter_eq_diagOcpTraj,
        diagOcpTraj_succ_succ, sub_sub_cancel_left, norm_neg,
        diagOcpDir_eq_diagOcpGamma ((hnorm (j' + 1) ω hj).trans_lt hρ₁)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (gamma_uniform_bound hρ₁ (j' + 1) (hnorm (j' + 1) ω hj) (hDinv (j' + 1) ω hj))
        (norm_diagOcpFirstMomentHat_le hβ₁₀ hβ₁₁ hHg _ hj fun i hi _ ↦ hg_bd i ω hi)
        (norm_nonneg _) (by positivity))
  have hx_disp : ∀ j ω, ‖x j ω - x_init‖ ≤ (j : ℝ) * B := fun j ω ↦ by
    induction j with
    | zero =>
      change ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H 0 ω - x_init‖ ≤ (0 : ℕ) * B
      rw [diagOcpStochasticIter_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ j' ih =>
      have htri := norm_add_le (x (j' + 1) ω - x j' ω) (x j' ω - x_init)
      rw [sub_add_sub_cancel] at htri
      have h1 := add_le_add (hstep_bd j' ω) ih
      calc
        ‖x (j' + 1) ω - x_init‖ ≤ B + (j' : ℝ) * B := htri.trans h1
        _ = ((j' + 1 : ℕ) : ℝ) * B := by push_cast; ring
  set R_k : ℝ := (k : ℝ) * B + (β₁ / (1 - β₁)) * B
  have hzk_disp : ∀ ω, ‖z k ω - x_init‖ ≤ R_k := fun ω ↦ by
    have hz_eq : z k ω - x_init = (x k ω - x_init) + (β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω) := by
      rw [show z k ω = x k ω + (β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω) from
        diagOcpAux_apply β₁ (fun i ↦ x i ω) k]; abel
    have hdiff : ‖x k ω - x (k - 1) ω‖ ≤ B := by
      cases k with
      | zero =>
        change ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H 0 ω -
            diagOcpStochasticIter M β₁ β₂ f x_init ζ H 0 ω‖ ≤ B
        rw [sub_self, norm_zero]; positivity
      | succ k' => simpa using hstep_bd k' ω
    rw [hz_eq]
    have hsm : ‖(β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω)‖ =
        (β₁ / (1 - β₁)) * ‖x k ω - x (k - 1) ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁₀ (sub_nonneg.mpr hβ₁₁.le))]
    have hmul := mul_le_mul_of_nonneg_left hdiff (div_nonneg hβ₁₀ (sub_nonneg.mpr hβ₁₁.le))
    linarith [norm_add_le (x k ω - x_init) ((β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω)), hx_disp k ω]
  refine integrable_of_ae_norm_le (hcf.measurable.comp hz_meas)
    (|f x_init| + ‖gradient f x_init‖ * R_k + L / 2 * R_k ^ 2) fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_apply_le_of_lipschitz_gradient hL hf hlip hdesc x_init (z k ω)
  have h2 := mul_le_mul_of_nonneg_left (hzk_disp ω) (norm_nonneg (gradient f x_init))
  have h3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hzk_disp ω) 2) (by positivity : 0 ≤ L / 2)
  linarith

/-- Bochner integrability of `‖\nabla f(x_k)‖^2` and `f(z_k)` without bounded-gradient assumptions,
assuming square-integrable noise `ζ`, `L`-Lipschitz gradient, `0 ≤ β₁ < 1`, and uniform contraction
and inverse bounds on `H_j`. -/
theorem integrable_norm_gradient_diagOcpStochasticIter_sq_of_sq_integrable [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix (Fin d) (Fin d) ℝ}
    {L μ ρ β₁ β₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hρ₁ : ρ < 1)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x_init : EuclideanSpace ℝ (Fin d)) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hζ_sq : ∀ j, Integrable (fun ω ↦ ‖ζ j ω‖ ^ 2) P)
    (hnorm : ∀ j ω, 1 ≤ j →
      ‖1 - M * diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j‖ ≤ ρ)
    (hDinv : ∀ j ω, 1 ≤ j →
      ‖(diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j)⁻¹‖ ≤ μ⁻¹) :
    ∀ k : ℕ,
      Integrable (fun ω ↦ ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω - x_init‖ ^ 2) P ∧
      Integrable
        (fun ω ↦ ‖gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω)‖ ^ 2) P ∧
      Integrable
        (fun ω ↦ ‖diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ f (diagOcpAux β₁
        (fun j ↦ diagOcpStochasticIter M β₁ β₂ f x_init ζ H j ω) k)) P := by
  obtain ⟨hcf, _, hdesc⟩ := smooth_descent_of_lipschitz_gradient hL hf hlip
  let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  let g := diagOcpStochasticGrad M β₁ β₂ f x_init ζ H
  have hx_meas : ∀ k, Measurable (x k) :=
    fun k ↦ measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH k
  have hg_meas : ∀ k, Measurable (g k) :=
    fun k ↦ measurable_diagOcpStochasticGrad M β₁ β₂ f x_init hζ hH k
  set CΓ : ℝ := (1 + max ρ 0) * μ⁻¹
  have hCΓ : 0 ≤ CΓ := by positivity
  have hstep_integrable : ∀ k : ℕ,
      Integrable (fun ω ↦ ‖x k ω - x_init‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hx_int : Integrable (fun ω ↦ ‖x k ω - x_init‖ ^ 2) P := by
        cases k with
        | zero => simp [x]
        | succ k' =>
          cases k' with
          | zero => simp [x]
          | succ m =>
            have hxm_int := (ih (m + 1) (by omega)).1
            have hm_vec : Measurable (fun ω ↦
                diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)) := by
              rw [show (fun ω ↦ diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)) =
                  fun ω ↦ (1 - β₁ ^ (m + 1))⁻¹ •
                    ((1 - β₁) • ∑ j ∈ Finset.Icc 1 (m + 1), β₁ ^ (m + 1 - j) • g j ω) from
                funext fun ω ↦ by
                  rw [diagOcpFirstMomentHat_succ_eq, diagOcpFirstMoment_eq_sum]
                  congr 1
                  rw [Finset.smul_sum]
                  refine Finset.sum_bij (fun j _ ↦ j + 1)
                    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
                    (fun _ _ _ _ h ↦ Nat.succ.inj h)
                    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr
                      (by have := Finset.mem_Icc.mp hj; omega),
                      Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
                    fun j hj ↦ by
                      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
                      rw [smul_smul, show m + 1 - (j + 1) = m + 1 - 1 - j by omega, mul_comm]]
              have hm_sum : Measurable (fun ω ↦
                  ∑ j ∈ Finset.Icc 1 (m + 1), β₁ ^ (m + 1 - j) • g j ω) :=
                Finset.measurable_sum _ fun j _ ↦ (hg_meas j).const_smul (β₁ ^ (m + 1 - j))
              exact (hm_sum.const_smul (1 - β₁)).const_smul (1 - β₁ ^ (m + 1))⁻¹
            have hm_dom : Integrable (fun ω ↦
                ((m + 1 : ℝ) * ∑ j ∈ Finset.Icc 1 (m + 1), ‖g j ω‖ ^ 2)) P :=
              (integrable_finsetSum _ fun j hj ↦
                (ih j (by have := (Finset.mem_Icc.mp hj).2; omega)).2.2).const_mul _
            have hm_int : Integrable (fun ω ↦
                ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖ ^ 2) P := by
              refine hm_dom.mono' (hm_vec.norm.pow_const 2).aestronglyMeasurable
                (ae_of_all P fun ω ↦ ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              set Mω := Finset.sup' (Finset.Icc 1 (m + 1))
                (Finset.nonempty_Icc.mpr (Nat.succ_pos m)) (fun j ↦ ‖g j ω‖)
              have hM_nn : 0 ≤ Mω :=
                le_trans (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖g j ω‖)
                  (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩))
              have hm_le := norm_diagOcpFirstMomentHat_le hβ₁₀ hβ₁₁ hM_nn (fun j ↦ g j ω)
                (Nat.succ_pos m) fun j hj1 hjm ↦ Finset.le_sup' (fun j ↦ ‖g j ω‖)
                  (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)
              obtain ⟨j₀, hj₀, hEq⟩ := Finset.exists_mem_eq_sup'
                (Finset.nonempty_Icc.mpr (Nat.succ_pos m)) (fun j ↦ ‖g j ω‖)
              have hM_eq : Mω = ‖g j₀ ω‖ := hEq
              have hM_sq : Mω ^ 2 ≤ ∑ j ∈ Finset.Icc 1 (m + 1), ‖g j ω‖ ^ 2 := by
                rw [hM_eq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g j ω‖) hj₀
              have h1m : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
              exact (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans (hM_sq.trans
                (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1m))
            have hdom : Integrable (fun ω ↦ 2 * ‖x (m + 1) ω - x_init‖ ^ 2 +
                2 * CΓ ^ 2 * ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖ ^ 2) P :=
              (hxm_int.const_mul 2).add (hm_int.const_mul (2 * CΓ ^ 2))
            refine hdom.mono'
              (((hx_meas (m + 2)).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
              (ae_of_all P fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hstep_norm : ‖x (m + 2) ω - x (m + 1) ω‖ ≤
                CΓ * ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖ := by
              change ‖diagOcpStochasticIter M β₁ β₂ f x_init ζ H (m + 2) ω -
                  diagOcpStochasticIter M β₁ β₂ f x_init ζ H (m + 1) ω‖ ≤ _
              rw [diagOcpStochasticIter_eq_diagOcpTraj, diagOcpStochasticIter_eq_diagOcpTraj,
                diagOcpTraj_succ_succ, sub_sub_cancel_left, norm_neg,
                diagOcpDir_eq_diagOcpGamma ((hnorm (m + 1) ω (Nat.succ_pos m)).trans_lt hρ₁)]
              exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                (gamma_uniform_bound hρ₁ (m + 1) (hnorm (m + 1) ω (Nat.succ_pos m))
                  (hDinv (m + 1) ω (Nat.succ_pos m))) (norm_nonneg _))
            have htri : ‖x (m + 2) ω - x_init‖ ≤
                ‖x (m + 1) ω - x_init‖ +
                  CΓ * ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖ := by
              calc
                ‖x (m + 2) ω - x_init‖ = ‖(x (m + 2) ω - x (m + 1) ω) + (x (m + 1) ω - x_init)‖ :=
                  by rw [sub_add_sub_cancel]
                _ ≤ ‖x (m + 2) ω - x (m + 1) ω‖ + ‖x (m + 1) ω - x_init‖ := norm_add_le _ _
                _ ≤ ‖x (m + 1) ω - x_init‖ +
                      CΓ * ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖ := by linarith
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖x (m + 1) ω - x_init‖ -
              CΓ * ‖diagOcpFirstMomentHat β₁ (fun j ↦ g j ω) (m + 1)‖)]
      have hgrad_int : Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P := by
        refine ((integrable_const (2 * ‖gradient f x_init‖ ^ 2)).add
          (hx_int.const_mul (2 * L ^ 2))).mono'
          (((TauCeti.measurable_gradient f).comp (hx_meas k)).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all P fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖gradient f (x k ω)‖ ≤ ‖gradient f x_init‖ + L * ‖x k ω - x_init‖ := by
          have ht := norm_add_le (gradient f (x k ω) - gradient f x_init) (gradient f x_init)
          rw [sub_add_cancel] at ht
          linarith [hlip (x k ω) x_init]
        have hsq_le : ‖gradient f (x k ω)‖ ^ 2 ≤ (‖gradient f x_init‖ + L * ‖x k ω - x_init‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2ab : (‖gradient f x_init‖ + L * ‖x k ω - x_init‖) ^ 2 ≤
            2 * ‖gradient f x_init‖ ^ 2 + 2 * L ^ 2 * ‖x k ω - x_init‖ ^ 2 := by
          nlinarith [sq_nonneg (‖gradient f x_init‖ - L * ‖x k ω - x_init‖)]
        have hsum : (((fun _ : Ω ↦ 2 * ‖gradient f x_init‖ ^ 2) +
            (fun ω ↦ (2 * L ^ 2) * ‖x k ω - x_init‖ ^ 2)) : Ω → ℝ) ω =
            2 * ‖gradient f x_init‖ ^ 2 + 2 * L ^ 2 * ‖x k ω - x_init‖ ^ 2 := by
          change 2 * ‖gradient f x_init‖ ^ 2 + (2 * L ^ 2) * ‖x k ω - x_init‖ ^ 2 = _; ring
        rw [hsum]
        exact hsq_le.trans h2ab
      have hg_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P := by
        refine ((hgrad_int.const_mul 2).add ((hζ_sq k).const_mul 2)).mono'
          ((hg_meas k).norm.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖g k ω‖ ≤ ‖gradient f (x k ω)‖ + ‖ζ k ω‖ := by
          simpa [g, diagOcpStochasticGrad_def] using norm_add_le (gradient f (x k ω)) (ζ k ω)
        have hsq : ‖g k ω‖ ^ 2 ≤ (‖gradient f (x k ω)‖ + ‖ζ k ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2ab : (‖gradient f (x k ω)‖ + ‖ζ k ω‖) ^ 2 ≤
            2 * ‖gradient f (x k ω)‖ ^ 2 + 2 * ‖ζ k ω‖ ^ 2 := by
          nlinarith [sq_nonneg (‖gradient f (x k ω)‖ - ‖ζ k ω‖)]
        have hsum : (((fun ω ↦ (2 : ℝ) * ‖gradient f (x k ω)‖ ^ 2) +
            fun ω ↦ (2 : ℝ) * ‖ζ k ω‖ ^ 2) : Ω → ℝ) ω =
            2 * ‖gradient f (x k ω)‖ ^ 2 + 2 * ‖ζ k ω‖ ^ 2 := rfl
        rw [hsum]
        exact hsq.trans h2ab
      exact ⟨hx_int, hgrad_int, hg_int⟩
  intro k
  obtain ⟨hxk, hgradk, hgk⟩ := hstep_integrable k
  refine ⟨hxk, hgradk, hgk, ?_⟩
  have hx_meas_z : Measurable (fun ω ↦ diagOcpAux β₁ (fun j ↦ x j ω) k) := by
    rw [show (fun ω ↦ diagOcpAux β₁ (fun j ↦ x j ω) k) =
        fun ω ↦ x k ω + (β₁ / (1 - β₁)) • (x k ω - x (k - 1) ω) from
      funext fun ω ↦ diagOcpAux_apply β₁ (fun j ↦ x j ω) k]
    exact (hx_meas k).add (((hx_meas k).sub (hx_meas (k - 1))).const_smul (β₁ / (1 - β₁)))
  set a : ℝ := β₁ / (1 - β₁)
  have hz_sq_int : Integrable (fun ω ↦ ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ^ 2) P := by
    refine ((hxk.const_mul (2 * (1 + a) ^ 2)).add
        ((hstep_integrable (k - 1)).1.const_mul (2 * a ^ 2))).mono'
      ((hx_meas_z.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz_eq : diagOcpAux β₁ (fun j ↦ x j ω) k - x_init =
        (1 + a) • (x k ω - x_init) - a • (x (k - 1) ω - x_init) := by
      rw [diagOcpAux_apply]; change x k ω + a • (x k ω - x (k - 1) ω) - x_init = _
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have htri : ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ≤
        |1 + a| * ‖x k ω - x_init‖ + |a| * ‖x (k - 1) ω - x_init‖ := by
      rw [hz_eq]
      exact (norm_sub_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : (|1 + a| * ‖x k ω - x_init‖ + |a| * ‖x (k - 1) ω - x_init‖) ^ 2 ≤
        2 * (1 + a) ^ 2 * ‖x k ω - x_init‖ ^ 2 + 2 * a ^ 2 * ‖x (k - 1) ω - x_init‖ ^ 2 := by
      nlinarith [sq_nonneg (|1 + a| * ‖x k ω - x_init‖ - |a| * ‖x (k - 1) ω - x_init‖),
        sq_abs (1 + a), sq_abs a]
    have hsum : (((fun ω ↦ (2 * (1 + a) ^ 2) * ‖x k ω - x_init‖ ^ 2) +
        fun ω ↦ (2 * a ^ 2) * ‖x (k - 1) ω - x_init‖ ^ 2) : Ω → ℝ) ω =
        2 * (1 + a) ^ 2 * ‖x k ω - x_init‖ ^ 2 + 2 * a ^ 2 * ‖x (k - 1) ω - x_init‖ ^ 2 := by
      change (2 * (1 + a) ^ 2) * ‖x k ω - x_init‖ ^ 2 +
        (2 * a ^ 2) * ‖x (k - 1) ω - x_init‖ ^ 2 = _; ring
    rw [hsum]
    exact hsq.trans h2ab
  have hnorm_lin_int : Integrable (fun ω ↦ ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖) P := by
    refine ((integrable_const (1 : ℝ)).add hz_sq_int).mono'
      (hx_meas_z.sub measurable_const).norm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hnn : 0 ≤ (‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ - 1) ^ 2 := sq_nonneg _
    have hsum : (((fun _ : Ω ↦ (1 : ℝ)) +
        fun ω ↦ ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ^ 2) : Ω → ℝ) ω =
        1 + ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ^ 2 := rfl
    rw [hsum]
    nlinarith [hnn]
  refine (((integrable_const |f x_init|).add
      (hnorm_lin_int.const_mul ‖gradient f x_init‖)).add (hz_sq_int.const_mul (L / 2))).mono'
    (hcf.measurable.comp hx_meas_z).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsum : ((((fun _ : Ω ↦ |f x_init|) +
      fun ω ↦ ‖gradient f x_init‖ * ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖) +
      fun ω ↦ (L / 2) * ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ^ 2) : Ω → ℝ) ω =
      |f x_init| + ‖gradient f x_init‖ * ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ +
        L / 2 * ‖diagOcpAux β₁ (fun j ↦ x j ω) k - x_init‖ ^ 2 := rfl
  rw [hsum]
  exact abs_apply_le_of_lipschitz_gradient hL hf hlip hdesc x_init _

end StochasticTrajectory

/-! ### Quadratic Jensen moment-sum bounds -/

section MomentSumBounds

variable {d : ℕ}

private lemma one_sub_pow_ge_one_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - β ≤ 1 - β ^ k := by
  have : β ^ k ≤ β := by simpa using pow_le_pow_of_le_one hβ₀ hβ₁.le hk
  linarith

/-- **Quadratic Jensen moment-sum bound**: for `0 ≤ β₁ < 1`, any vector sequence `g`, and `T : ℕ`,
`\sum_{k=1}^T ‖\hat{m}_k‖^2 ≤ (1 - \beta_1)^{-1} \sum_{j=1}^T ‖g_j‖^2`. -/
theorem sum_norm_diagOcpFirstMomentHat_sq_le {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ‖diagOcpFirstMomentHat β₁ g k‖ ^ 2 ≤
      (1 - β₁)⁻¹ * ∑ j ∈ Finset.Icc 1 T, ‖g j‖ ^ 2 := by
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hk_bound : ∀ k ∈ Finset.Icc 1 T,
      ‖diagOcpFirstMomentHat β₁ g k‖ ^ 2 ≤ ∑ j ∈ Finset.Icc 1 k, β₁ ^ (k - j) * ‖g j‖ ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases k with _ | k'
    · omega
    have hpos_den : 0 < 1 - β₁ ^ (k' + 1) := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
    let w : ℕ → ℝ := fun j ↦ ((1 - β₁) / (1 - β₁ ^ (k' + 1))) * β₁ ^ (k' + 1 - j)
    have hw_nn : ∀ j, 0 ≤ w j :=
      fun j ↦ mul_nonneg (div_nonneg h1m_pos.le hpos_den.le) (pow_nonneg hβ₁₀ _)
    have hw_sum : ∑ j ∈ Finset.Icc 1 (k' + 1), w j = 1 := by
      have h1 : ∑ j ∈ Finset.Icc 1 (k' + 1), w j =
          ((1 - β₁) * ∑ j ∈ Finset.Icc 1 (k' + 1), β₁ ^ (k' + 1 - j)) / (1 - β₁ ^ (k' + 1)) := by
        simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum]
      have hpow_sum : ∑ j ∈ Finset.Icc 1 (k' + 1), β₁ ^ (k' + 1 - j) =
          ∑ j ∈ Finset.range (k' + 1), β₁ ^ j := by
        refine Finset.sum_bij (fun j _ ↦ k' + 1 - j)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun m hm ↦ ⟨k' + 1 - m, Finset.mem_Icc.mpr
            (by have := Finset.mem_range.mp hm; omega),
            by have := Finset.mem_range.mp hm; omega⟩)
          fun _ _ ↦ rfl
      rw [h1, hpow_sum, one_sub_mul_sum_pow_eq β₁ (k' + 1), div_self hpos_den.ne']
    have hm_eq : diagOcpFirstMomentHat β₁ g (k' + 1) =
        ∑ j ∈ Finset.Icc 1 (k' + 1), w j • g j := by
      rw [diagOcpFirstMomentHat_succ_eq, diagOcpFirstMoment_eq_sum, Finset.smul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hj; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        fun j hj ↦ by
          have hj_lt : j < k' + 1 := Finset.mem_range.mp hj
          rw [smul_smul]; congr 1
          simp only [w, div_eq_inv_mul, mul_assoc,
            show k' + 1 - (j + 1) = k' + 1 - 1 - j by omega]
    have hnorm_le : ‖diagOcpFirstMomentHat β₁ g (k' + 1)‖ ≤
        ∑ j ∈ Finset.Icc 1 (k' + 1), Real.sqrt (w j) * (Real.sqrt (w j) * ‖g j‖) := by
      rw [hm_eq]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [norm_smul, Real.norm_of_nonneg (hw_nn j), ← mul_assoc, Real.mul_self_sqrt (hw_nn j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (k' + 1))
      (fun j ↦ Real.sqrt (w j)) (fun j ↦ Real.sqrt (w j) * ‖g j‖)
    have hw_sq_sum : ∑ j ∈ Finset.Icc 1 (k' + 1), (Real.sqrt (w j)) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw_nn j)).trans hw_sum
    have hwg_sq_sum : ∑ j ∈ Finset.Icc 1 (k' + 1), (Real.sqrt (w j) * ‖g j‖) ^ 2 =
        ∑ j ∈ Finset.Icc 1 (k' + 1), w j * ‖g j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn j)]
    rw [hw_sq_sum, one_mul, hwg_sq_sum] at hcs
    refine ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs).trans
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hrat_le : (1 - β₁) / (1 - β₁ ^ (k' + 1)) ≤ 1 :=
      (div_le_one hpos_den).mpr (one_sub_pow_ge_one_sub hβ₁₀ hβ₁₁ hk1)
    simpa only [w, one_mul] using mul_le_mul_of_nonneg_right hrat_le (pow_nonneg hβ₁₀ _)
  have hswap : ∑ k ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 k, β₁ ^ (k - j) * ‖g j‖ ^ 2 =
      ∑ j ∈ Finset.Icc 1 T, (∑ k ∈ Finset.Icc j T, β₁ ^ (k - j)) * ‖g j‖ ^ 2 := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 k, β₁ ^ (k - j) * ‖g j‖ ^ 2 =
        ∑ j ∈ Finset.Icc 1 T, if j ≤ k then β₁ ^ (k - j) * ‖g j‖ ^ 2 else 0 := fun k hk ↦ by
      have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.sum_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  have hgeom_le : ∀ j, ∑ k ∈ Finset.Icc j T, β₁ ^ (k - j) ≤ (1 - β₁)⁻¹ := fun j ↦ by
    rcases lt_or_ge T j with hTj | hjT
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact inv_nonneg.mpr h1m_pos.le
    · have hbij : ∑ k ∈ Finset.Icc j T, β₁ ^ (k - j) =
          ∑ m ∈ Finset.range (T - j + 1), β₁ ^ m :=
        Finset.sum_bij (fun k _ ↦ k - j)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun m hm ↦ ⟨j + m, Finset.mem_Icc.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩,
            by omega⟩) (fun _ _ ↦ rfl)
      rw [hbij]
      have hmul := geom_sum_mul β₁ (T - j + 1)
      have hle1 : (∑ i ∈ Finset.range (T - j + 1), β₁ ^ i) * (1 - β₁) ≤ 1 := by
        linarith [pow_nonneg hβ₁₀ (T - j + 1)]
      exact (le_div_iff₀ h1m_pos).mpr hle1 |>.trans_eq (by rw [one_div])
  refine (Finset.sum_le_sum hk_bound).trans (hswap.le.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hgeom_le j) (sq_nonneg _)

/-- Shifted quadratic Jensen moment-sum bound for `k - 1`. -/
theorem sum_norm_diagOcpFirstMomentHat_pred_sq_le {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ‖diagOcpFirstMomentHat β₁ g (k - 1)‖ ^ 2 ≤
      (1 - β₁)⁻¹ * ∑ j ∈ Finset.Icc 1 T, ‖g j‖ ^ 2 := by
  cases T with
  | zero => simp
  | succ T' =>
    have hsplit : ∑ k ∈ Finset.Icc 1 (T' + 1), ‖diagOcpFirstMomentHat β₁ g (k - 1)‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 T', ‖diagOcpFirstMomentHat β₁ g k‖ ^ 2 := by
      have h1 : Finset.Icc 1 (T' + 1) = insert 1 (Finset.Icc 2 (T' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.sub_self, diagOcpFirstMomentHat_zero, norm_zero,
        sq, mul_zero, zero_add]
      exact Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩,
          by omega⟩) (fun _ _ ↦ rfl)
    rw [hsplit]
    have hsum_le : ∑ j ∈ Finset.Icc 1 T', ‖g j‖ ^ 2 ≤ ∑ j ∈ Finset.Icc 1 (T' + 1), ‖g j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ T'))
        fun _ _ _ ↦ sq_nonneg _
    exact (sum_norm_diagOcpFirstMomentHat_sq_le hβ₁₀ hβ₁₁ g T').trans
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sub_pos.mpr hβ₁₁).le))

end MomentSumBounds

end Papers.arxiv_2511_04232
