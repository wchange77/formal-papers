module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08751.SampleCovarianceBounds
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Markov Process Construction and Fiberwise Disintegration for $\mathsf{REnKF}$

Constructs the one-step resampling transition kernel `renkfStepKernel` and the multi-step
$\mathsf{REnKF}$ stochastic process predicate `IsREnKFProcess`, proves existence of a canonical
$\mathsf{REnKF}$ process on infinite trajectory space via Ionescu–Tulcea
(`exists_isREnKFProcess`), and proves the fiberwise $L^q$ disintegration transfer lemma
`eLpNorm_step_le_of_fiber` for *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`),
using standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2308.08751».REnKFStepNoise`: single-cycle noise tuple `(u_res, ξ, η)`.
- `Papers.«arxiv-2308.08751».iidGaussianVecKernel`,
  `Papers.«arxiv-2308.08751».renkfStepKernel`: Markov kernels sampling `N` i.i.d. Gaussian
  vectors and the full independent `(u_res, ξ, η)` cycle noise tuple.
- `Papers.«arxiv-2308.08751».renkfCycleForecastParticles`,
  `Papers.«arxiv-2308.08751».renkfCycleForecastMean`,
  `Papers.«arxiv-2308.08751».renkfCycleForecastCov`,
  `Papers.«arxiv-2308.08751».renkfCycleAnalysisMean`,
  `Papers.«arxiv-2308.08751».renkfCycleAnalysisCov`: deterministic cycle maps, measurability,
  forecast Gaussian laws, and PSD / effective-dimension invariance.
- `Papers.«arxiv-2308.08751».IsREnKFProcess`,
  `Papers.«arxiv-2308.08751».exists_isREnKFProcess`,
  `Papers.«arxiv-2308.08751».eLpNorm_step_le_of_fiber`: axiomatic $\mathsf{REnKF}$ process
  interface, Ionescu–Tulcea existence witness, and fiberwise $L^q$ bound transfer.

## Source correspondence

- `main.tex`: Section 3.1 Algorithm `\ref{algEnKFresample}`,
  Section 3.2.1 Table `\ref{tab:sec4}` and Remark `\ref{rem:DeterministicImplementations}`, and
  Sections 5.1–5.3.
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Product Gaussian Kernel and Step Resampling Kernel -/

/-- Single-cycle noise tuple `(u_res^{(j)}, ξ^{(j+1)}, η^{(j+1)})` for the `REnKF` step
transition (Algorithm `\ref{algEnKFresample}`). -/
abbrev REnKFStepNoise (d k : Type*) (N : ℕ) : Type _ :=
  (Fin N → d → ℝ) × (Fin N → d → ℝ) × (Fin N → k → ℝ)

local instance instStandardBorelSpace_renkfStepNoise (d k : Type*) [Finite d] [Finite k]
    (N : ℕ) : StandardBorelSpace (REnKFStepNoise d k N) :=
  @StandardBorelSpace.prod _ _ _ _ inferInstance
    (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)

section Kernels

private noncomputable def gaussVecEuclKernel (d : Type*) [Fintype d] [DecidableEq d] :
    Kernel ((d → ℝ) × Matrix d d ℝ) (EuclideanSpace ℝ d) where
  toFun p := multivariateGaussian (WithLp.toLp 2 p.1) p.2
  measurable' := measurable_multivariateGaussian.comp
    ((WithLp.measurable_toLp 2 (d → ℝ)).comp measurable_fst |>.prodMk measurable_snd)

private instance instIsMarkovKernel_gaussVecEuclKernel (d : Type*) [Fintype d] [DecidableEq d] :
    IsMarkovKernel (gaussVecEuclKernel d) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (multivariateGaussian (WithLp.toLp 2 p.1) p.2)
    infer_instance⟩

private noncomputable def gaussVecKernel (d : Type*) [Fintype d] [DecidableEq d] :
    Kernel ((d → ℝ) × Matrix d d ℝ) (d → ℝ) :=
  (gaussVecEuclKernel d).map WithLp.ofLp

private instance instIsMarkovKernel_gaussVecKernel (d : Type*) [Fintype d] [DecidableEq d] :
    IsMarkovKernel (gaussVecKernel d) :=
  Kernel.IsMarkovKernel.map _ (WithLp.measurable_ofLp 2 (d → ℝ))

private lemma gaussVecKernel_apply (d : Type*) [Fintype d] [DecidableEq d] (m : d → ℝ)
    (S : Matrix d d ℝ) :
    gaussVecKernel d (m, S) = (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp := by
  rw [gaussVecKernel, Kernel.map_apply _ (WithLp.measurable_ofLp 2 (d → ℝ))]
  rfl

/-- Markov kernel from `(m, S)` to `N` i.i.d. draws of `N(m, S)` on `d → ℝ`. -/
noncomputable def iidGaussianVecKernel (d : Type*) [Fintype d] [DecidableEq d] :
    (N : ℕ) → Kernel ((d → ℝ) × Matrix d d ℝ) (Fin N → d → ℝ)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | n + 1 =>
      ((gaussVecKernel d) ×ₖ iidGaussianVecKernel d n).map (fun p ↦ Fin.cons p.1 p.2)

instance instIsMarkovKernel_iidGaussianVecKernel (d : Type*) [Fintype d] [DecidableEq d] :
    ∀ N : ℕ, IsMarkovKernel (iidGaussianVecKernel d N)
  | 0 => by
      dsimp only [iidGaussianVecKernel]
      infer_instance
  | n + 1 => by
      have := instIsMarkovKernel_iidGaussianVecKernel d n
      have hcons : Measurable (fun p : (d → ℝ) × (Fin n → d → ℝ) ↦
          Fin.cons (α := fun _ ↦ d → ℝ) p.1 p.2) := by
        refine measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ ?_ i
        · exact measurable_fst
        · intro j; exact (measurable_pi_apply j).comp measurable_snd
      exact Kernel.IsMarkovKernel.map _ hcons

theorem iidGaussianVecKernel_apply (d : Type*) [Fintype d] [DecidableEq d] (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    iidGaussianVecKernel d N (m, S) =
      Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp := by
  induction N with
  | zero =>
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
        subst hs
        simp
  | succ n ih =>
      have hcons : Measurable (fun p : (d → ℝ) × (Fin n → d → ℝ) ↦
          Fin.cons (α := fun _ ↦ d → ℝ) p.1 p.2) := by
        refine measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ ?_ i
        · exact measurable_fst
        · intro j; exact (measurable_pi_apply j).comp measurable_snd
      rw [iidGaussianVecKernel, Kernel.map_apply _ hcons, Kernel.prod_apply,
        gaussVecKernel_apply, ih]
      let μ : Measure (d → ℝ) := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
      let e : (Fin (n + 1) → d → ℝ) ≃ᵐ (d → ℝ) × (Fin n → d → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ d → ℝ) 0
      have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
          (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
        simpa [e, Fin.succAbove_zero] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
      rw [← he.symm.map_eq]
      congr 1
      funext p i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- One-step resampling and noise transition kernel from `(m, S)` to `REnKFStepNoise d k N`. -/
noncomputable def renkfStepKernel (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    Kernel ((d → ℝ) × Matrix d d ℝ) (REnKFStepNoise d k N) :=
  (((iidGaussianVecKernel d N) ×ₖ
      Kernel.const _ (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp)) ×ₖ
    Kernel.const _ (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Γ).map WithLp.ofLp)).map
      MeasurableEquiv.prodAssoc

instance instIsMarkovKernel_renkfStepKernel (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    IsMarkovKernel (renkfStepKernel d k Ξ Γ N) := by
  dsimp only [renkfStepKernel]
  have : IsProbabilityMeasure
      (Measure.pi fun _ : Fin N ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ d) Ξ).map WithLp.ofLp) :=
    Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure
      (Measure.pi fun _ : Fin N ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ k) Γ).map WithLp.ofLp) :=
    Measure.pi.instIsProbabilityMeasure _
  exact Kernel.IsMarkovKernel.map _ MeasurableEquiv.prodAssoc.measurable

theorem renkfStepKernel_apply (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) (m : d → ℝ)
    (S : Matrix d d ℝ) :
    renkfStepKernel d k Ξ Γ N (m, S) =
      (Measure.pi fun _ : Fin N ↦
          (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp).prod
        ((Measure.pi fun _ : Fin N ↦
            (multivariateGaussian 0 Ξ).map WithLp.ofLp).prod
          (Measure.pi fun _ : Fin N ↦
            (multivariateGaussian 0 Γ).map WithLp.ofLp)) := by
  rw [renkfStepKernel, Kernel.prodAssoc_prod, Kernel.prod_apply, Kernel.prod_apply,
    iidGaussianVecKernel_apply, Kernel.const_apply, Kernel.const_apply]

private lemma map_pi_ofLp_toLp {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ μ.map WithLp.ofLp).map (fun x n ↦ WithLp.toLp 2 (x n)) =
      Measure.pi fun _ : Fin N ↦ μ := by
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    WithLp.measurable_toLp 2 (ι → ℝ)
  rw [Measure.pi_map_pi (fun _ ↦ hm.aemeasurable)]
  congr 1
  funext n
  rw [Measure.map_map hm (WithLp.measurable_ofLp 2 (ι → ℝ))]
  have hcomp : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ WithLp.ofLp = id := by
    funext x; rfl
  rw [hcomp, Measure.map_id]

private lemma iIndepFun_and_hasLaw_of_map_pi {Ω ι : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin N → Ω → ι → ℝ}
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hX_meas : ∀ n, Measurable (X n))
    (hmap : P.map (fun ω n ↦ X n ω) = Measure.pi fun _ : Fin N ↦ μ.map WithLp.ofLp) :
    iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P ∧
      ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω)) μ P := by
  have hpi : P.map (fun ω n ↦ WithLp.toLp 2 (X n ω)) = Measure.pi fun _ : Fin N ↦ μ := by
    have hm_to : Measurable (fun x : Fin N → ι → ℝ ↦ fun n ↦ WithLp.toLp 2 (x n)) :=
      measurable_pi_iff.mpr fun n ↦
        (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_apply n)
    have hcomp : (fun ω n ↦ WithLp.toLp 2 (X n ω)) =
        (fun x : Fin N → ι → ℝ ↦ fun n ↦ WithLp.toLp 2 (x n)) ∘ (fun ω n ↦ X n ω) := rfl
    rw [hcomp, ← Measure.map_map hm_to (measurable_pi_iff.mpr hX_meas), hmap, map_pi_ofLp_toLp]
  have hlaw : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω)) μ P := by
    intro n
    have hm : Measurable (fun ω ↦ WithLp.toLp 2 (X n ω)) :=
      (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hX_meas n)
    refine ⟨hm.aemeasurable, ?_⟩
    have heval : Measurable (fun x : Fin N → EuclideanSpace ℝ ι ↦ x n) := measurable_pi_apply n
    have hm_to2 : Measurable (fun ω m ↦ WithLp.toLp 2 (X m ω)) :=
      measurable_pi_iff.mpr fun m ↦ (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hX_meas m)
    have hcomp : (fun ω ↦ WithLp.toLp 2 (X n ω)) =
        (fun x : Fin N → EuclideanSpace ℝ ι ↦ x n) ∘ (fun ω m ↦ WithLp.toLp 2 (X m ω)) := rfl
    rw [hcomp, ← Measure.map_map heval hm_to2, hpi,
      (measurePreserving_eval (fun _ : Fin N ↦ μ) n).map_eq]
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hlaw n).aemeasurable).mpr ?_, hlaw⟩
  rw [hpi]
  simp_rw [(hlaw _).map_eq]

private lemma isProbabilityMeasure_pi_gauss {d : Type*} [Fintype d] [DecidableEq d]
    (N : ℕ) (m : EuclideanSpace ℝ d) (S : Matrix d d ℝ) :
    IsProbabilityMeasure
      (Measure.pi fun _ : Fin N ↦ (multivariateGaussian m S).map WithLp.ofLp) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma renkfStepKernel_map_u (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    (renkfStepKernel d k Ξ Γ N (m, S)).map (fun w : REnKFStepNoise d k N ↦ w.1) =
      Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp := by
  rw [renkfStepKernel_apply]
  have := isProbabilityMeasure_pi_gauss N (0 : EuclideanSpace ℝ d) Ξ
  have := isProbabilityMeasure_pi_gauss N (0 : EuclideanSpace ℝ k) Γ
  simp [Measure.map_fst_prod]

private lemma renkfStepKernel_map_xi (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    (renkfStepKernel d k Ξ Γ N (m, S)).map (fun w : REnKFStepNoise d k N ↦ w.2.1) =
      Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp := by
  rw [renkfStepKernel_apply]
  have := isProbabilityMeasure_pi_gauss N (WithLp.toLp 2 m) S
  have := isProbabilityMeasure_pi_gauss N (0 : EuclideanSpace ℝ k) Γ
  have hcomp : (fun w : REnKFStepNoise d k N ↦ w.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_snd]
  simp [Measure.map_snd_prod, Measure.map_fst_prod]

private lemma renkfStepKernel_map_eta (d k : Type*) [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    (renkfStepKernel d k Ξ Γ N (m, S)).map (fun w : REnKFStepNoise d k N ↦ w.2.2) =
      Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Γ).map WithLp.ofLp := by
  rw [renkfStepKernel_apply]
  have := isProbabilityMeasure_pi_gauss N (WithLp.toLp 2 m) S
  have := isProbabilityMeasure_pi_gauss N (0 : EuclideanSpace ℝ d) Ξ
  have hcomp : (fun w : REnKFStepNoise d k N ↦ w.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
  simp [Measure.map_snd_prod]

theorem iIndepFun_renkfStepKernel_u {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    iIndepFun (fun (n : Fin N) (w : REnKFStepNoise d k N) ↦ WithLp.toLp 2 (w.1 n))
      (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
    (renkfStepKernel_map_u d k Ξ Γ N m S)).1

theorem hasLaw_renkfStepKernel_u {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (w.1 n))
      (multivariateGaussian (WithLp.toLp 2 m) S) (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
    (renkfStepKernel_map_u d k Ξ Γ N m S)).2 n

theorem iIndepFun_renkfStepKernel_xi {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    iIndepFun (fun (n : Fin N) (w : REnKFStepNoise d k N) ↦ WithLp.toLp 2 (w.2.1 n))
      (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi
    (fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
    (renkfStepKernel_map_xi d k Ξ Γ N m S)).1

theorem hasLaw_renkfStepKernel_xi {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (w.2.1 n))
      (multivariateGaussian 0 Ξ) (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi
    (fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
    (renkfStepKernel_map_xi d k Ξ Γ N m S)).2 n

theorem iIndepFun_renkfStepKernel_eta {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    iIndepFun (fun (n : Fin N) (w : REnKFStepNoise d k N) ↦ WithLp.toLp 2 (w.2.2 n))
      (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi
    (fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    (renkfStepKernel_map_eta d k Ξ Γ N m S)).1

theorem hasLaw_renkfStepKernel_eta {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (w.2.2 n))
      (multivariateGaussian 0 Γ) (renkfStepKernel d k Ξ Γ N (m, S)) :=
  (iIndepFun_and_hasLaw_of_map_pi
    (fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    (renkfStepKernel_map_eta d k Ξ Γ N m S)).2 n

theorem indepFun_renkfStepKernel_u_xi {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    IndepFun (fun w : REnKFStepNoise d k N ↦ w.1) (fun w ↦ w.2.1)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [renkfStepKernel_apply]
  exact indepFun_prod
    (μ := Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
    (ν := (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp).prod
      (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Γ).map WithLp.ofLp))
    measurable_id measurable_fst

theorem indepFun_renkfStepKernel_u_eta {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    IndepFun (fun w : REnKFStepNoise d k N ↦ w.1) (fun w ↦ w.2.2)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [renkfStepKernel_apply]
  exact indepFun_prod
    (μ := Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
    (ν := (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp).prod
      (Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Γ).map WithLp.ofLp))
    measurable_id measurable_snd

theorem indepFun_renkfStepKernel_xi_eta {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    IndepFun (fun w : REnKFStepNoise d k N ↦ w.2.1) (fun w ↦ w.2.2)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [renkfStepKernel_apply, indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun w : REnKFStepNoise d k N ↦ (w.2.1, w.2.2)) = Prod.snd := rfl
  have hf : (fun w : REnKFStepNoise d k N ↦ w.2.1) = Prod.fst ∘ Prod.snd := rfl
  have hg : (fun w : REnKFStepNoise d k N ↦ w.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [hcomp, hf, hg, Measure.map_snd_prod, ← Measure.map_map measurable_fst measurable_snd,
    ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

theorem indepFun_renkfStepKernel_u_xi_eta {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) :
    IndepFun (fun w : REnKFStepNoise d k N ↦ (w.1, w.2.1)) (fun w ↦ w.2.2)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [renkfStepKernel_apply, indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  let μu := Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
  let μξ := Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp
  let μη := Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Γ).map WithLp.ofLp
  have hassoc : ((μu.prod μξ).prod μη).map MeasurableEquiv.prodAssoc = μu.prod (μξ.prod μη) :=
    Measure.prodAssoc_prod
  have hlhs : (μu.prod (μξ.prod μη)).map (fun w : REnKFStepNoise d k N ↦ ((w.1, w.2.1), w.2.2)) =
      (μu.prod μξ).prod μη := by
    have hinv : (fun w : REnKFStepNoise d k N ↦ ((w.1, w.2.1), w.2.2)) =
        MeasurableEquiv.prodAssoc.symm := rfl
    rw [hinv, ← hassoc, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp [MeasurableEquiv.symm_comp_self]
  have hf : (μu.prod (μξ.prod μη)).map (fun w : REnKFStepNoise d k N ↦ (w.1, w.2.1)) =
      μu.prod μξ := by
    have hcomp : (fun w : REnKFStepNoise d k N ↦ (w.1, w.2.1)) ∘ MeasurableEquiv.prodAssoc =
        Prod.fst := rfl
    rw [← hassoc, Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable, hcomp,
      Measure.map_fst_prod]
    simp
  have hg : (μu.prod (μξ.prod μη)).map (fun w : REnKFStepNoise d k N ↦ w.2.2) = μη := by
    have hcomp : (fun w : REnKFStepNoise d k N ↦ w.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod]
    simp [Measure.map_snd_prod]
  rw [hlhs, hf, hg]

end Kernels

/-! ### 2. Deterministic Step Updates, Measurability, Forecast Laws, and Invariance -/

section StepMaps

/-- Forecast ensemble particles at a single `REnKF` cycle. -/
def renkfCycleForecastParticles {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) : Fin N → d → ℝ :=
  enkfForecastParticles A.mulVec w.1 w.2.1

lemma renkfCycleForecastParticles_def {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) :
    renkfCycleForecastParticles A w = enkfForecastParticles A.mulVec w.1 w.2.1 := by rfl

/-- Forecast ensemble mean at a single `REnKF` cycle. -/
noncomputable def renkfCycleForecastMean {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) : d → ℝ :=
  sampleMean (renkfCycleForecastParticles A w)

lemma renkfCycleForecastMean_def {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) :
    renkfCycleForecastMean A w = sampleMean (renkfCycleForecastParticles A w) := by rfl

/-- Forecast ensemble covariance at a single `REnKF` cycle. -/
noncomputable def renkfCycleForecastCov {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) : Matrix d d ℝ :=
  sampleCov (renkfCycleForecastParticles A w)

lemma renkfCycleForecastCov_def {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) :
    renkfCycleForecastCov A w = sampleCov (renkfCycleForecastParticles A w) := by rfl

/-- Analysis mean update at a single `REnKF` cycle (`\eqref{eq:Combinedupdate}`). -/
noncomputable def renkfCycleAnalysisMean {d k : Type*} [Fintype d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) (yNext : k → ℝ) (w : REnKFStepNoise d k N) : d → ℝ :=
  combinedAnalysisMean φ H Γ (renkfCycleForecastMean A w) (renkfCycleForecastCov A w) yNext
    (sampleMean w.2.2)

lemma renkfCycleAnalysisMean_def {d k : Type*} [Fintype d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) (yNext : k → ℝ) (w : REnKFStepNoise d k N) :
    renkfCycleAnalysisMean φ A H Γ yNext w =
      combinedAnalysisMean φ H Γ (renkfCycleForecastMean A w) (renkfCycleForecastCov A w) yNext
        (sampleMean w.2.2) := by rfl

/-- Analysis covariance update at a single `REnKF` cycle (`\eqref{eq:Combinedupdate}`). -/
noncomputable def renkfCycleAnalysisCov {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) (w : REnKFStepNoise d k N) : Matrix d d ℝ :=
  combinedAnalysisCov φ H Γ (renkfCycleForecastCov A w) (sampleCov w.2.2)
    (sampleCrossCov (renkfCycleForecastParticles A w) w.2.2)

lemma renkfCycleAnalysisCov_def {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) (w : REnKFStepNoise d k N) :
    renkfCycleAnalysisCov φ A H Γ w =
      combinedAnalysisCov φ H Γ (renkfCycleForecastCov A w) (sampleCov w.2.2)
        (sampleCrossCov (renkfCycleForecastParticles A w) w.2.2) := by rfl

private lemma measurable_matrix_of_entries {α m n : Type*} [MeasurableSpace α]
    {f : α → Matrix m n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) : Measurable f :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hf i j

private lemma measurable_matrix_inv {k : Type*} [Fintype k] [DecidableEq k] :
    Measurable (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) := by
  have heq : (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_kalmanGain {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) :
    Measurable (fun C : Matrix d d ℝ ↦ kalmanGain H Γ C) := by
  have heq : (fun C : Matrix d d ℝ ↦ kalmanGain H Γ C) =
      fun C ↦ C * Hᵀ * (H * C * Hᵀ + Γ)⁻¹ := by
    funext C; exact kalmanGain_def H Γ C
  rw [heq]
  refine measurable_matrix_of_entries fun i j ↦ ?_
  have hinv : Measurable (fun C : Matrix d d ℝ ↦ (H * C * Hᵀ + Γ)⁻¹) :=
    measurable_matrix_inv.comp (measurable_matrix_of_entries fun a b ↦ by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun a _ ↦ Measurable.mul ?_ ((measurable_pi_apply j).comp
    ((measurable_pi_apply a).comp hinv))
  fun_prop

theorem measurable_sampleMean {N : ℕ} {d : Type*} :
    Measurable (fun x : Fin N → d → ℝ ↦ sampleMean x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [sampleMean_apply]; fun_prop

theorem measurable_sampleCov {N : ℕ} {d : Type*} :
    Measurable (fun x : Fin N → d → ℝ ↦ sampleCov x) := by
  refine measurable_matrix_of_entries fun i j ↦ ?_
  simp only [sampleCov_apply, sampleMean_apply]; fun_prop

theorem measurable_sampleCrossCov {N : ℕ} {d k : Type*} :
    Measurable (fun p : (Fin N → d → ℝ) × (Fin N → k → ℝ) ↦ sampleCrossCov p.1 p.2) := by
  refine measurable_matrix_of_entries fun i j ↦ ?_
  simp only [sampleCrossCov_apply, sampleMean_apply]; fun_prop

theorem measurable_renkfCycleForecastParticles {d k : Type*} [Fintype d] {N : ℕ}
    (A : Matrix d d ℝ) :
    Measurable (renkfCycleForecastParticles A : REnKFStepNoise d k N → Fin N → d → ℝ) := by
  refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun i ↦ ?_
  simp only [renkfCycleForecastParticles_def, enkfForecastParticles_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  fun_prop

theorem measurable_renkfCycleForecastMean {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ) :
    Measurable (renkfCycleForecastMean A : REnKFStepNoise d k N → d → ℝ) :=
  measurable_sampleMean.comp (measurable_renkfCycleForecastParticles A)

theorem measurable_renkfCycleForecastCov {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ) :
    Measurable (renkfCycleForecastCov A : REnKFStepNoise d k N → Matrix d d ℝ) :=
  measurable_sampleCov.comp (measurable_renkfCycleForecastParticles A)

theorem measurable_renkfCycleAnalysisMean {d k : Type*} [Fintype d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) (yNext : k → ℝ) :
    Measurable (renkfCycleAnalysisMean φ A H Γ yNext : REnKFStepNoise d k N → d → ℝ) := by
  have hm := measurable_renkfCycleForecastMean (k := k) (N := N) A
  have hC := measurable_renkfCycleForecastCov (k := k) (N := N) A
  have hK : Measurable (fun w : REnKFStepNoise d k N ↦
      kalmanGain H Γ (renkfCycleForecastCov A w)) :=
    (measurable_kalmanGain H Γ).comp hC
  have hη : Measurable (fun w : REnKFStepNoise d k N ↦ sampleMean w.2.2) :=
    measurable_sampleMean.comp (measurable_snd.comp measurable_snd)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [renkfCycleAnalysisMean_def, combinedAnalysisMean_def, kalmanMeanUpdate_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.sub_apply]
  have hm_i : Measurable (fun w : REnKFStepNoise d k N ↦ renkfCycleForecastMean A w i) :=
    (measurable_pi_apply i).comp hm
  have hη_j : ∀ j, Measurable (fun w : REnKFStepNoise d k N ↦ sampleMean w.2.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp hη
  have hK_ij : ∀ j, Measurable (fun w : REnKFStepNoise d k N ↦
      kalmanGain H Γ (renkfCycleForecastCov A w) i j) :=
    fun j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hK)
  refine (hm_i.add (Finset.measurable_sum _ fun j _ ↦ (hK_ij j).mul
    (measurable_const.sub (Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul ((measurable_pi_apply a).comp hm))))).add
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hK_ij j).mul (hη_j j)))

theorem measurable_renkfCycleAnalysisCov {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {N : ℕ} (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Γ : Matrix k k ℝ) :
    Measurable (renkfCycleAnalysisCov φ A H Γ : REnKFStepNoise d k N → Matrix d d ℝ) := by
  have hC := measurable_renkfCycleForecastCov (k := k) (N := N) A
  have hK : Measurable (fun w : REnKFStepNoise d k N ↦
      kalmanGain H Γ (renkfCycleForecastCov A w)) :=
    (measurable_kalmanGain H Γ).comp hC
  have hΓHat : Measurable (fun w : REnKFStepNoise d k N ↦ sampleCov w.2.2) :=
    measurable_sampleCov.comp (measurable_snd.comp measurable_snd)
  have hCuη : Measurable (fun w : REnKFStepNoise d k N ↦
      sampleCrossCov (renkfCycleForecastParticles A w) w.2.2) :=
    measurable_sampleCrossCov.comp ((measurable_renkfCycleForecastParticles A).prodMk
      (measurable_snd.comp measurable_snd))
  refine measurable_matrix_of_entries fun i j ↦ ?_
  simp only [renkfCycleAnalysisCov_def, combinedAnalysisCov_def, kalmanCovUpdate_def,
    renkfOffset_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
  fun_prop

private lemma map_pair_pi_eq_pi_prod_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)).map
        (fun p n ↦ (p.1 n, p.2 n)) =
      Measure.pi fun _ : Fin N ↦ μ.prod ν := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hψ : Measurable (fun p : (Fin N → α) × (Fin N → β) ↦ fun n ↦ (p.1 n, p.2 n)) :=
    measurable_pi_iff.mpr fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
  rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin N → α) × (Fin N → β) ↦ fun n ↦ (p.1 n, p.2 n)) ⁻¹'
      (Set.univ.pi s) =
      {p | ∀ n : Fin N, p.2 n ∈ Prod.mk (p.1 n) ⁻¹' (s n)} := by
    ext p; simp
  have hmeas_pre : MeasurableSet
      {p : (Fin N → α) × (Fin N → β) | ∀ n : Fin N, p.2 n ∈ Prod.mk (p.1 n) ⁻¹' (s n)} :=
    hpre ▸ (MeasurableSet.univ_pi hs).preimage hψ
  rw [hpre, Measure.prod_apply hmeas_pre]
  have hsec (x : Fin N → α) :
      (Measure.pi fun _ : Fin N ↦ ν)
          (Prod.mk x ⁻¹' {p : (Fin N → α) × (Fin N → β) |
            ∀ n : Fin N, p.2 n ∈ Prod.mk (p.1 n) ⁻¹' (s n)}) =
        ∏ n : Fin N, ν (Prod.mk (x n) ⁻¹' (s n)) := by
    have hset :
        Prod.mk x ⁻¹' {p : (Fin N → α) × (Fin N → β) |
          ∀ n : Fin N, p.2 n ∈ Prod.mk (p.1 n) ⁻¹' (s n)} =
        Set.univ.pi (fun n ↦ Prod.mk (x n) ⁻¹' (s n)) := by ext y; simp
    rw [hset, Measure.pi_pi]
  simp_rw [hsec]
  have hind :
      iIndepFun (fun (n : Fin N) (x : Fin N → α) ↦ x n) (Measure.pi fun _ : Fin N ↦ μ) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hind_f : iIndepFun (fun (n : Fin N) (x : Fin N → α) ↦ ν (Prod.mk (x n) ⁻¹' (s n)))
      (Measure.pi fun _ : Fin N ↦ μ) :=
    hind.comp (fun n a ↦ ν (Prod.mk a ⁻¹' (s n)))
      (fun n ↦ measurable_measure_prodMk_left (hs n))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun (n : Fin N) (x : Fin N → α) ↦ ν (Prod.mk (x n) ⁻¹' (s n))) hind_f
    (fun n ↦ (measurable_measure_prodMk_left (hs n)).comp (measurable_pi_apply n))]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hmeas_sec : Measurable (fun a : α ↦ ν (Prod.mk a ⁻¹' s n)) :=
    measurable_measure_prodMk_left (hs n)
  rw [Measure.prod_apply (hs n)]
  calc
    (∫⁻ x, ν (Prod.mk (x n) ⁻¹' s n) ∂Measure.pi fun _ : Fin N ↦ μ) =
        ∫⁻ a, ν (Prod.mk a ⁻¹' s n)
          ∂(Measure.pi fun _ : Fin N ↦ μ).map (Function.eval n) :=
      (MeasureTheory.lintegral_map hmeas_sec (measurable_pi_apply n)).symm
    _ = ∫⁻ a, ν (Prod.mk a ⁻¹' s n) ∂μ := by
      rw [(measurePreserving_eval (fun _ : Fin N ↦ μ) n).map_eq]

theorem iIndepFun_renkfCycleForecastParticles {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (A : Matrix d d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (N : ℕ) (m : d → ℝ) (S : Matrix d d ℝ) :
    iIndepFun (fun n (w : REnKFStepNoise d k N) ↦
        WithLp.toLp 2 (renkfCycleForecastParticles A w n))
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  let P₀ := renkfStepKernel d k Ξ Γ N (m, S)
  let μu := Measure.pi fun _ : Fin N ↦ (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
  let μξ := Measure.pi fun _ : Fin N ↦ (multivariateGaussian 0 Ξ).map WithLp.ofLp
  have : IsProbabilityMeasure
      ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp) := inferInstance
  have : IsProbabilityMeasure
      ((multivariateGaussian (0 : EuclideanSpace ℝ d) Ξ).map WithLp.ofLp) := inferInstance
  have hp : P₀.map (fun w : REnKFStepNoise d k N ↦ (w.1, w.2.1)) = μu.prod μξ := by
    have hmap_u : P₀.map (fun w ↦ w.1) = μu := renkfStepKernel_map_u d k Ξ Γ N m S
    have hmap_ξ : P₀.map (fun w ↦ w.2.1) = μξ := renkfStepKernel_map_xi d k Ξ Γ N m S
    have hind : P₀.map (fun w : REnKFStepNoise d k N ↦ (w.1, w.2.1)) =
        (P₀.map (fun w ↦ w.1)).prod (P₀.map (fun w ↦ w.2.1)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (f := fun w : REnKFStepNoise d k N ↦ w.1)
        (g := fun w : REnKFStepNoise d k N ↦ w.2.1) (by fun_prop) (by fun_prop)).mp
        (indepFun_renkfStepKernel_u_xi Ξ Γ N m S)
    rw [← hmap_u, ← hmap_ξ]
    exact hind
  have hpi : P₀.map (fun w : REnKFStepNoise d k N ↦ fun n : Fin N ↦ (w.1 n, w.2.1 n)) =
      Measure.pi fun _ : Fin N ↦
        ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp).prod
          ((multivariateGaussian 0 Ξ).map WithLp.ofLp) := by
    have hcomp : (fun w : REnKFStepNoise d k N ↦ fun n ↦ (w.1 n, w.2.1 n)) =
        (fun p : (Fin N → d → ℝ) × (Fin N → d → ℝ) ↦ fun n ↦ (p.1 n, p.2 n)) ∘
          (fun w ↦ (w.1, w.2.1)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hp, map_pair_pi_eq_pi_prod_local]
  have hind_pair : iIndepFun (fun n (w : REnKFStepNoise d k N) ↦ (w.1 n, w.2.1 n)) P₀ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun n ↦ by fun_prop)).mpr ?_
    rw [hpi]
    refine Measure.pi_eq fun s hs ↦ ?_
    have hproj (n : Fin N) : P₀.map (fun w ↦ (w.1 n, w.2.1 n)) =
        ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp).prod
          ((multivariateGaussian 0 Ξ).map WithLp.ofLp) := by
      have hc : (fun w : REnKFStepNoise d k N ↦ (w.1 n, w.2.1 n)) =
          (fun q : Fin N → (d → ℝ) × (d → ℝ) ↦ q n) ∘ (fun w m ↦ (w.1 m, w.2.1 m)) := rfl
      rw [hc, ← Measure.map_map (measurable_pi_apply n) (by fun_prop), hpi,
        (measurePreserving_eval _ n).map_eq]
    simp_rw [hproj]
    rw [Measure.pi_pi]
  have hrew : (fun n (w : REnKFStepNoise d k N) ↦
        WithLp.toLp 2 (renkfCycleForecastParticles A w n)) =
      fun n w ↦ (fun p : (d → ℝ) × (d → ℝ) ↦ WithLp.toLp 2 (A.mulVec p.1 + p.2))
        (w.1 n, w.2.1 n) := by
    funext n w
    simp [renkfCycleForecastParticles_def, enkfForecastParticles_apply]
  rw [hrew]
  exact hind_pair.comp (fun _ p ↦ WithLp.toLp 2 (A.mulVec p.1 + p.2)) (fun _ ↦ by fun_prop)

theorem hasLaw_renkfCycleForecastParticles {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (A : Matrix d d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (N : ℕ) (m : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosSemidef) (hΞ : Ξ.PosSemidef)
    (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (renkfCycleForecastParticles A w n))
      (multivariateGaussian (WithLp.toLp 2 (A.mulVec m)) (A * S * Aᵀ + Ξ))
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  let P₀ := renkfStepKernel d k Ξ Γ N (m, S)
  let X₁ : REnKFStepNoise d k N → EuclideanSpace ℝ d := fun w ↦ WithLp.toLp 2 (w.1 n)
  let X₂ : REnKFStepNoise d k N → EuclideanSpace ℝ d := fun w ↦ WithLp.toLp 2 (w.2.1 n)
  have hX₁ : HasLaw X₁ (multivariateGaussian (WithLp.toLp 2 m) S) P₀ :=
    hasLaw_renkfStepKernel_u Ξ Γ N m S n
  have hX₂ : HasLaw X₂ (multivariateGaussian 0 Ξ) P₀ :=
    hasLaw_renkfStepKernel_xi Ξ Γ N m S n
  have hAX₁ : HasLaw (fun w ↦ A.toEuclideanLin (X₁ w))
      (multivariateGaussian (WithLp.toLp 2 (A.mulVec m)) (A * S * Aᵀ)) P₀ := by
    refine ⟨(by fun_prop), ?_⟩
    rw [show (fun w ↦ A.toEuclideanLin (X₁ w)) = A.toEuclideanLin ∘ X₁ from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX₁.aemeasurable, hX₁.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 m) hS A (0 : EuclideanSpace ℝ d)
    have hAm : A.toEuclideanLin (WithLp.toLp 2 m) = WithLp.toLp 2 (A.mulVec m) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simpa [hAm, Matrix.conjTranspose_eq_transpose_of_trivial] using haff
  have hind : IndepFun (fun w ↦ A.toEuclideanLin (X₁ w)) X₂ P₀ := by
    have hbase := indepFun_renkfStepKernel_u_xi Ξ Γ N m S
    have h1 : (fun w ↦ A.toEuclideanLin (X₁ w)) =
        (fun u : Fin N → d → ℝ ↦ A.toEuclideanLin (WithLp.toLp 2 (u n))) ∘ (fun w ↦ w.1) := rfl
    have h2 : X₂ = (fun ξ : Fin N → d → ℝ ↦ WithLp.toLp 2 (ξ n)) ∘ (fun w ↦ w.2.1) := rfl
    rw [h1, h2]
    exact hbase.comp (by fun_prop) (by fun_prop)
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have hsum : HasLaw (fun w ↦ A.toEuclideanLin (X₁ w) + X₂ w)
      (multivariateGaussian (WithLp.toLp 2 (A.mulVec m)) (A * S * Aᵀ + Ξ)) P₀ := by
    have hconv := hind.hasLaw_add hAX₁ hX₂
    rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hASA hΞ,
      add_zero] at hconv
  have heq : (fun w : REnKFStepNoise d k N ↦
        WithLp.toLp 2 (renkfCycleForecastParticles A w n)) =
      fun w ↦ A.toEuclideanLin (X₁ w) + X₂ w := by
    ext w i
    simp [renkfCycleForecastParticles_def, enkfForecastParticles_apply, X₁, X₂,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rwa [heq]

theorem posSemidef_renkfCycleForecastCov {d k : Type*} [Fintype d] {N : ℕ} (A : Matrix d d ℝ)
    (w : REnKFStepNoise d k N) :
    (renkfCycleForecastCov A w).PosSemidef :=
  sampleCov_posSemidef _

theorem posSemidef_renkfCycleAnalysisCov {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {N : ℕ} {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) (A : Matrix d d ℝ)
    (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (w : REnKFStepNoise d k N) :
    (renkfCycleAnalysisCov φ A H Γ w).PosSemidef := by
  rw [renkfCycleAnalysisCov_def, renkfCycleForecastCov_def]
  exact posSemidef_combinedAnalysisCov hφ H hΓ (renkfCycleForecastParticles A w) w.2.2

theorem effectiveDim_renkfCycleAnalysisCov_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {N : ℕ} {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) (A : Matrix d d ℝ)
    (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (w : REnKFStepNoise d k N) :
    effectiveDim (renkfCycleAnalysisCov φ A H Γ w) ≤ (N : ℝ) := by
  rw [renkfCycleAnalysisCov_def, renkfCycleForecastCov_def]
  exact effectiveDim_combinedAnalysisCov_le hφ H hΓ (renkfCycleForecastParticles A w) w.2.2

end StepMaps

/-! ### 3. `IsREnKFProcess`, Canonical Existence, and Fiberwise `L^q` Disintegration -/

section Process

/-- Axiomatic stochastic process interface for `REnKF` (Algorithm `\ref{algEnKFresample}`,
Remark `\ref{rem:DeterministicImplementations}`), packaging the resampled ensemble, perturbations,
forecast/analysis iterates, and regular conditional distribution given `(μHat j, SHat j)`. -/
structure IsREnKFProcess {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (P : Measure Ω) [IsFiniteMeasure P] (φ : ℝ)
    (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ) where
  /-- Resampled ensemble `u^{(j)}` at cycle `j`. -/
  uResampled : ℕ → Ω → Fin N → d → ℝ
  /-- Forecast Gaussian noise `ξ^{(j+1)}` at cycle `j`. -/
  xiNoise : ℕ → Ω → Fin N → d → ℝ
  /-- Observation perturbation noise `η^{(j+1)}` at cycle `j`. -/
  etaNoise : ℕ → Ω → Fin N → k → ℝ
  /-- Forecast ensemble particles `\widehat{u}^{(j)}` at step `j`. -/
  uHat : ℕ → Ω → Fin N → d → ℝ
  /-- Forecast ensemble mean `\widehat{m}^{(j)}` at step `j`. -/
  mHat : ℕ → Ω → d → ℝ
  /-- Forecast ensemble covariance `\widehat{C}^{(j)}` at step `j`. -/
  CHat : ℕ → Ω → Matrix d d ℝ
  /-- Analysis ensemble mean `\widehat{μ}^{(j)}` at step `j`. -/
  μHat : ℕ → Ω → d → ℝ
  /-- Analysis ensemble covariance `\widehat{Σ}^{(j)}` at step `j`. -/
  SHat : ℕ → Ω → Matrix d d ℝ
  measurable_stepNoise : ∀ j, Measurable (fun ω ↦ (uResampled j ω, xiNoise j ω, etaNoise j ω))
  measurable_μHat_zero : Measurable (μHat 0)
  measurable_SHat_zero : Measurable (SHat 0)
  uHat_succ_eq : ∀ j ω,
    uHat (j + 1) ω = renkfCycleForecastParticles A (uResampled j ω, xiNoise j ω, etaNoise j ω)
  mHat_succ_eq : ∀ j ω,
    mHat (j + 1) ω = renkfCycleForecastMean A (uResampled j ω, xiNoise j ω, etaNoise j ω)
  CHat_succ_eq : ∀ j ω,
    CHat (j + 1) ω = renkfCycleForecastCov A (uResampled j ω, xiNoise j ω, etaNoise j ω)
  μHat_succ_eq : ∀ j ω,
    μHat (j + 1) ω =
      renkfCycleAnalysisMean φ A H Γ (y (j + 1)) (uResampled j ω, xiNoise j ω, etaNoise j ω)
  SHat_succ_eq : ∀ j ω,
    SHat (j + 1) ω =
      renkfCycleAnalysisCov φ A H Γ (uResampled j ω, xiNoise j ω, etaNoise j ω)
  init_mean_ae : μHat 0 =ᵐ[P] fun _ ↦ μ₀
  init_cov_ae : SHat 0 =ᵐ[P] fun _ ↦ S₀
  condDistrib_step_ae : ∀ j : ℕ,
    condDistrib (fun ω ↦ (uResampled j ω, xiNoise j ω, etaNoise j ω))
      (fun ω ↦ (μHat j ω, SHat j ω)) P =ᵐ[P.map fun ω ↦ (μHat j ω, SHat j ω)]
        renkfStepKernel d k Ξ Γ N

namespace IsREnKFProcess

variable {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
  [Fintype k] [DecidableEq k] {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ}
  {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
  {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}

/-- Combined step noise tuple `(uResampled j ω, xiNoise j ω, etaNoise j ω)` at cycle `j`. -/
def stepNoise (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (ω : Ω) :
    REnKFStepNoise d k N :=
  (proc.uResampled j ω, proc.xiNoise j ω, proc.etaNoise j ω)

lemma stepNoise_def (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (ω : Ω) :
    proc.stepNoise j ω = (proc.uResampled j ω, proc.xiNoise j ω, proc.etaNoise j ω) := by rfl

@[simp]
lemma stepNoise_fst (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (ω : Ω) :
    (proc.stepNoise j ω).1 = proc.uResampled j ω := by rfl

@[simp]
lemma stepNoise_snd_fst (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (ω : Ω) :
    (proc.stepNoise j ω).2.1 = proc.xiNoise j ω := by rfl

@[simp]
lemma stepNoise_snd_snd (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (ω : Ω) :
    (proc.stepNoise j ω).2.2 = proc.etaNoise j ω := by rfl

lemma measurable_stepNoise' (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.stepNoise j) :=
  proc.measurable_stepNoise j

lemma measurable_μHat (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) :
    ∀ j : ℕ, Measurable (proc.μHat j)
  | 0 => proc.measurable_μHat_zero
  | j + 1 => by
      have heq : proc.μHat (j + 1) =
          fun ω ↦ renkfCycleAnalysisMean φ A H Γ (y (j + 1)) (proc.stepNoise j ω) := by
        funext ω; exact proc.μHat_succ_eq j ω
      rw [heq]
      exact (measurable_renkfCycleAnalysisMean φ A H Γ (y (j + 1))).comp
        (proc.measurable_stepNoise j)

lemma measurable_SHat (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) :
    ∀ j : ℕ, Measurable (proc.SHat j)
  | 0 => proc.measurable_SHat_zero
  | j + 1 => by
      have heq : proc.SHat (j + 1) =
          fun ω ↦ renkfCycleAnalysisCov φ A H Γ (proc.stepNoise j ω) := by
        funext ω; exact proc.SHat_succ_eq j ω
      rw [heq]
      exact (measurable_renkfCycleAnalysisCov φ A H Γ).comp (proc.measurable_stepNoise j)

lemma measurable_uHat_succ (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.uHat (j + 1)) := by
  have heq : proc.uHat (j + 1) = fun ω ↦ renkfCycleForecastParticles A (proc.stepNoise j ω) := by
    funext ω; exact proc.uHat_succ_eq j ω
  rw [heq]
  exact (measurable_renkfCycleForecastParticles A).comp (proc.measurable_stepNoise j)

lemma measurable_uHat (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) :
    Measurable (proc.uHat j) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact proc.measurable_uHat_succ j'

lemma measurable_mHat_succ (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.mHat (j + 1)) := by
  have heq : proc.mHat (j + 1) = fun ω ↦ renkfCycleForecastMean A (proc.stepNoise j ω) := by
    funext ω; exact proc.mHat_succ_eq j ω
  rw [heq]
  exact (measurable_renkfCycleForecastMean A).comp (proc.measurable_stepNoise j)

lemma measurable_mHat (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) :
    Measurable (proc.mHat j) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact proc.measurable_mHat_succ j'

lemma measurable_CHat_succ (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.CHat (j + 1)) := by
  have heq : proc.CHat (j + 1) = fun ω ↦ renkfCycleForecastCov A (proc.stepNoise j ω) := by
    funext ω; exact proc.CHat_succ_eq j ω
  rw [heq]
  exact (measurable_renkfCycleForecastCov A).comp (proc.measurable_stepNoise j)

lemma measurable_CHat (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) :
    Measurable (proc.CHat j) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact proc.measurable_CHat_succ j'

lemma ae_posSemidef_and_effectiveDim_SHat_le
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (hφ : φ = 0 ∨ φ = 1) (hΓ : Γ.PosDef)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) :
    ∀ j : ℕ, ∀ᵐ ω ∂P, (proc.SHat j ω).PosSemidef ∧ effectiveDim (proc.SHat j ω) ≤ (N : ℝ)
  | 0 => by
      filter_upwards [proc.init_cov_ae] with ω hω
      rw [hω]
      exact ⟨hS₀, hNeff₀⟩
  | j + 1 => by
      refine ae_of_all P fun ω ↦ ?_
      rw [proc.SHat_succ_eq j ω]
      exact ⟨posSemidef_renkfCycleAnalysisCov hφ A H hΓ _,
        effectiveDim_renkfCycleAnalysisCov_le hφ A H hΓ _⟩

end IsREnKFProcess

private lemma continuous_matrix_entry {m n : Type*} (i : m) (j : n) :
    Continuous (fun S : Matrix m n ℝ ↦ S i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun S : Matrix m n ℝ ↦ S i)

private lemma isClosed_posSemidef (d : Type*) :
    IsClosed {S : Matrix d d ℝ | S.PosSemidef} := by
  have heq : {S : Matrix d d ℝ | S.PosSemidef} =
      (⋂ i : d, ⋂ j : d, {S : Matrix d d ℝ | S j i = S i j}) ∩
        (⋂ x : d →₀ ℝ, {S : Matrix d d ℝ |
          0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ xi * S i j * xj}) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.PosSemidef,
      Matrix.IsHermitian, star_trivial]
    constructor
    · rintro ⟨hH, hquad⟩
      refine ⟨fun i j ↦ ?_, fun x ↦ ?_⟩
      · simpa using congr_fun (congr_fun hH i) j
      · simpa using hquad x
    · rintro ⟨hsymm, hquad⟩
      refine ⟨?_, fun x ↦ ?_⟩
      · ext i j; simpa using hsymm i j
      · simpa using hquad x
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_matrix_entry j i) (continuous_matrix_entry i j))
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [Finsupp.sum]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul (continuous_matrix_entry i j)).mul continuous_const

/-- Canonical existence of an `IsREnKFProcess` on the infinite noise trajectory space via
the Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.trajMeasure`). -/
theorem exists_isREnKFProcess.{u, v} {d : Type u} {k : Type v} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) (N : ℕ) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) := by
  let X : ℕ → Type (max u v) := fun _ ↦ REnKFStepNoise d k N
  let stateAt (n : ℕ) (x : Π i : Finset.Iic n, X i) : (d → ℝ) × Matrix d d ℝ :=
    let w := x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    (renkfCycleAnalysisMean φ A H Γ (y (n + 1)) w, renkfCycleAnalysisCov φ A H Γ w)
  have hstateAt (n : ℕ) : Measurable (stateAt n) :=
    ((measurable_renkfCycleAnalysisMean φ A H Γ (y (n + 1))).prodMk
      (measurable_renkfCycleAnalysisCov φ A H Γ)).comp (measurable_pi_apply _)
  let trajκ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)) :=
    fun n ↦ (renkfStepKernel d k Ξ Γ N).comap (stateAt n) (hstateAt n)
  have (n : ℕ) : IsMarkovKernel (trajκ n) :=
    Kernel.IsMarkovKernel.comap _ (hstateAt n)
  let ν₀ : Measure (X 0) := renkfStepKernel d k Ξ Γ N (μ₀, S₀)
  have : IsProbabilityMeasure ν₀ :=
    IsMarkovKernel.isProbabilityMeasure (μ₀, S₀)
  let P : Measure (Π n, X n) := Kernel.trajMeasure ν₀ trajκ
  have hP : IsProbabilityMeasure P := inferInstance
  let μHatFn : ℕ → (Π n, X n) → d → ℝ
    | 0, _ => μ₀
    | j + 1, x => renkfCycleAnalysisMean φ A H Γ (y (j + 1)) (x j)
  let SHatFn : ℕ → (Π n, X n) → Matrix d d ℝ
    | 0, _ => S₀
    | j + 1, x => renkfCycleAnalysisCov φ A H Γ (x j)
  let uHatFn : ℕ → (Π n, X n) → Fin N → d → ℝ
    | 0, _ => 0
    | j + 1, x => renkfCycleForecastParticles A (x j)
  let mHatFn : ℕ → (Π n, X n) → d → ℝ
    | 0, _ => 0
    | j + 1, x => renkfCycleForecastMean A (x j)
  let CHatFn : ℕ → (Π n, X n) → Matrix d d ℝ
    | 0, _ => 0
    | j + 1, x => renkfCycleForecastCov A (x j)
  have hcond : ∀ j : ℕ,
      condDistrib (fun x : Π n, X n ↦ x j) (fun x ↦ (μHatFn j x, SHatFn j x)) P =ᵐ[
        P.map fun x ↦ (μHatFn j x, SHatFn j x)] renkfStepKernel d k Ξ Γ N := by
    intro j
    cases j with
    | zero =>
        have hP0 : P.map (fun x : Π n, X n ↦ x 0) = ν₀ := by
          have hf : (fun x : Π n, X n ↦ x 0) =
              (fun y : Π i : Finset.Iic 0, X i ↦ y ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
                Preorder.frestrictLe 0 := rfl
          rw [hf, ← Measure.map_map (measurable_pi_apply _)
            (Preorder.measurable_frestrictLe 0)]
          dsimp only [P]
          rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_le le_rfl,
            Measure.deterministic_comp_eq_map, Measure.map_map (by fun_prop) (by fun_prop),
            Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
          refine Eq.trans ?_ Measure.map_id
          congr 1
        have h0 : (fun x : Π n, X n ↦ (μHatFn 0 x, SHatFn 0 x)) = fun _ ↦ (μ₀, S₀) := rfl
        rw [h0]
        refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_const
          (measurable_pi_apply 0) ?_
        have hlhs : P.map (fun x : Π n, X n ↦ ((μ₀, S₀), x 0)) =
            ν₀.map (Prod.mk (μ₀, S₀)) := by
          have hf : (fun x : Π n, X n ↦ ((μ₀, S₀), x 0)) =
              Prod.mk (μ₀, S₀) ∘ (fun x ↦ x 0) := rfl
          rw [hf, ← Measure.map_map measurable_prodMk_left (measurable_pi_apply 0), hP0]
        have hrhs : (P.map (fun _ : Π n, X n ↦ (μ₀, S₀))) ⊗ₘ renkfStepKernel d k Ξ Γ N =
            ν₀.map (Prod.mk (μ₀, S₀)) := by
          rw [Measure.map_const, measure_univ, one_smul]
          ext s hs
          rw [Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs]
        exact hlhs.trans hrhs.symm
    | succ n =>
        refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
          ((hstateAt n).comp (Preorder.measurable_frestrictLe (X := X) n))
          (measurable_pi_apply (n + 1)) ?_
        have hcomp_traj : (P.map (Preorder.frestrictLe n)) ⊗ₘ trajκ n =
            P.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) :=
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        have hmap_lhs : P.map (fun x ↦ (stateAt n (Preorder.frestrictLe n x), x (n + 1))) =
            ((P.map (Preorder.frestrictLe n)) ⊗ₘ trajκ n).map (Prod.map (stateAt n) id) := by
          rw [hcomp_traj, Measure.map_map ((hstateAt n).prodMap measurable_id)
            ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
          rfl
        have hmap_rhs :
            ((P.map (Preorder.frestrictLe n)) ⊗ₘ trajκ n).map (Prod.map (stateAt n) id) =
              (P.map (stateAt n ∘ Preorder.frestrictLe n)) ⊗ₘ renkfStepKernel d k Ξ Γ N := by
          ext s hs
          rw [Measure.map_apply ((hstateAt n).prodMap measurable_id) hs,
            Measure.compProd_apply (hs.preimage ((hstateAt n).prodMap measurable_id)),
            Measure.compProd_apply hs, ← Measure.map_map (hstateAt n)
              (Preorder.measurable_frestrictLe n),
            MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hstateAt n)]
          refine lintegral_congr fun z ↦ ?_
          simp only [trajκ, Kernel.comap_apply]
          rfl
        exact hmap_lhs.trans hmap_rhs
  refine ⟨Π n, X n, inferInstance, P, hP, ⟨{
    uResampled := fun j x ↦ (x j).1
    xiNoise := fun j x ↦ (x j).2.1
    etaNoise := fun j x ↦ (x j).2.2
    uHat := uHatFn
    mHat := mHatFn
    CHat := CHatFn
    μHat := μHatFn
    SHat := SHatFn
    measurable_stepNoise := fun j ↦ measurable_pi_apply j
    measurable_μHat_zero := measurable_const
    measurable_SHat_zero := measurable_const
    uHat_succ_eq := fun _ _ ↦ rfl
    mHat_succ_eq := fun _ _ ↦ rfl
    CHat_succ_eq := fun _ _ ↦ rfl
    μHat_succ_eq := fun _ _ ↦ rfl
    SHat_succ_eq := fun _ _ ↦ rfl
    init_mean_ae := ae_of_all _ fun _ ↦ rfl
    init_cov_ae := ae_of_all _ fun _ ↦ rfl
    condDistrib_step_ae := hcond
  }⟩⟩

/-- Fiberwise $L^q$ disintegration transfer lemma: bounds the process $L^q$ norm of a cycle
statistic `f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω)` by the $L^q$ norm of a
nonnegative measurable upper bound `B (proc.μHat j ω) (proc.SHat j ω)` proved on each
`renkfStepKernel d k Ξ Γ N (m, S)` fiber with `S.PosSemidef` and `effectiveDim S ≤ N`. -/
theorem eLpNorm_step_le_of_fiber {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ}
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) {q : ℝ} (hq : 0 < q)
    {f : ((d → ℝ) × Matrix d d ℝ) → REnKFStepNoise d k N → ℝ}
    {B : (d → ℝ) → Matrix d d ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hB_meas : Measurable (Function.uncurry B))
    (hB_nonneg : ∀ m S, 0 ≤ B m S)
    (hfiber : ∀ m S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm (f (m, S)) (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
        ENNReal.ofReal (B m S))
    (j : ℕ) :
    eLpNorm (fun ω ↦ f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω))
        (ENNReal.ofReal q) P ≤
      eLpNorm (fun ω ↦ B (proc.μHat j ω) (proc.SHat j ω)) (ENNReal.ofReal q) P := by
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_pos.mpr hq |>.ne'
  have hq_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  let X : Ω → (d → ℝ) × Matrix d d ℝ := fun ω ↦ (proc.μHat j ω, proc.SHat j ω)
  let Y : Ω → REnKFStepNoise d k N := proc.stepNoise j
  have hX_meas : Measurable X := (proc.measurable_μHat j).prodMk (proc.measurable_SHat j)
  have hY_meas : Measurable Y := proc.measurable_stepNoise j
  have hLHS_meas : Measurable (fun ω ↦ f (X ω) (Y ω)) :=
    hf_meas.comp (hX_meas.prodMk hY_meas)
  have hRHS_meas : Measurable (fun ω ↦ B (proc.μHat j ω) (proc.SHat j ω)) :=
    hB_meas.comp hX_meas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top hLHS_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top hRHS_meas.aestronglyMeasurable,
    hq_toReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let g : ((d → ℝ) × Matrix d d ℝ) × REnKFStepNoise d k N → ℝ≥0∞ :=
    fun p ↦ ‖Function.uncurry f p‖ₑ ^ q
  have hg_meas : Measurable g := (hf_meas.eNorm).pow_const q
  have hstep1 :
      (∫⁻ ω, ‖f (X ω) (Y ω)‖ₑ ^ q ∂P) =
        ∫⁻ p, ∫⁻ w, ‖f p w‖ₑ ^ q ∂(condDistrib Y X P p) ∂(P.map X) := by
    calc (∫⁻ ω, ‖f (X ω) (Y ω)‖ₑ ^ q ∂P)
        = ∫⁻ z, g z ∂(P.map (fun ω ↦ (X ω, Y ω))) := by
          rw [MeasureTheory.lintegral_map hg_meas (hX_meas.prodMk hY_meas)]
          rfl
      _ = ∫⁻ z, g z ∂((P.map X) ⊗ₘ condDistrib Y X P) := by
          rw [compProd_map_condDistrib hX_meas.aemeasurable hY_meas.aemeasurable]
      _ = ∫⁻ p, ∫⁻ w, g (p, w) ∂(condDistrib Y X P p) ∂(P.map X) :=
          Measure.lintegral_compProd hg_meas
  have hstep2 :
      (∫⁻ p, ∫⁻ w, ‖f p w‖ₑ ^ q ∂(condDistrib Y X P p) ∂(P.map X)) =
        ∫⁻ p, ∫⁻ w, ‖f p w‖ₑ ^ q ∂(renkfStepKernel d k Ξ Γ N p) ∂(P.map X) := by
    have hY_eq : Y = fun ω ↦ (proc.uResampled j ω, proc.xiNoise j ω, proc.etaNoise j ω) :=
      funext fun ω ↦ proc.stepNoise_def j ω
    rw [hY_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [proc.condDistrib_step_ae j] with p hp
    rw [hp]
  have hset_meas : MeasurableSet
      {p : (d → ℝ) × Matrix d d ℝ | p.2.PosSemidef ∧ effectiveDim p.2 ≤ (N : ℝ)} := by
    have hpsd_meas : MeasurableSet {S : Matrix d d ℝ | S.PosSemidef} :=
      (isClosed_posSemidef d).measurableSet
    have heff_meas : Measurable (fun S : Matrix d d ℝ ↦ effectiveDim S) := by
      have heq : (fun S : Matrix d d ℝ ↦ effectiveDim S) = fun S ↦ S.trace / ‖S‖ := by
        funext S; exact effectiveDim_def S
      rw [heq]
      have htr : Continuous (fun S : Matrix d d ℝ ↦ S.trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum _ fun i _ ↦ continuous_matrix_entry i i
      have hnorm : Continuous (fun S : Matrix d d ℝ ↦ ‖S‖) :=
        Continuous.norm (continuous_matrix fun i j ↦ continuous_matrix_entry i j)
      exact htr.measurable.div hnorm.measurable
    exact (hpsd_meas.preimage measurable_snd).inter
      ((heff_meas.comp measurable_snd) measurableSet_Iic)
  have hae_valid : ∀ᵐ p ∂(P.map X), p.2.PosSemidef ∧ effectiveDim p.2 ≤ (N : ℝ) := by
    rw [ae_map_iff hX_meas.aemeasurable hset_meas]
    exact proc.ae_posSemidef_and_effectiveDim_SHat_le hφ hΓ hS₀ hNeff₀ j
  have hstep3 :
      (∫⁻ p, ∫⁻ w, ‖f p w‖ₑ ^ q ∂(renkfStepKernel d k Ξ Γ N p) ∂(P.map X)) ≤
        ∫⁻ p, ‖B p.1 p.2‖ₑ ^ q ∂(P.map X) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_valid] with p hp
    rcases p with ⟨m, S⟩
    have hf_ms : Measurable (f (m, S)) := hf_meas.comp measurable_prodMk_left
    have hbd := hfiber m S hp.1 hp.2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top hf_ms.aestronglyMeasurable,
      hq_toReal] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hq.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hpow
    refine hpow.trans_eq ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hB_nonneg m S)]
  have hstep4 :
      (∫⁻ p, ‖B p.1 p.2‖ₑ ^ q ∂(P.map X)) =
        ∫⁻ ω, ‖B (proc.μHat j ω) (proc.SHat j ω)‖ₑ ^ q ∂P := by
    have hB_pair : Measurable (fun p : (d → ℝ) × Matrix d d ℝ ↦ ‖B p.1 p.2‖ₑ ^ q) :=
      (hB_meas.eNorm).pow_const q
    rw [MeasureTheory.lintegral_map hB_pair hX_meas]
  exact (hstep1.trans hstep2).trans_le (hstep3.trans_eq hstep4)

end Process

end Papers.arxiv_2308_08751
