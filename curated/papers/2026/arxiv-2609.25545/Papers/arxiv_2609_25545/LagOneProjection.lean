module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Population Lag-One Projection Operator and Strict Spectral Bound

This module formalizes the stationary purely non-deterministic forecast-residual specification,
the lag-one projection operator, the normal equations and Lyapunov covariance identity, and the
strict spectral-radius bound $\rho(\Phi) < 1$ from `arXiv:2609.25545` using standard Lean axioms:

1. **Lag-$j$ autocovariance, lag-one projection, and closed linear past**: `lagCovMatrix`
   ($\Gamma(j) = \mathbb{E}[q_j q_0^{\mathsf{T}}]$), `lagOneProjection`
   ($\Phi = \Gamma(1)\Gamma(0)^{-1}$), `lagOneResidual` ($u_t = q_t - \Phi q_{t-1}$),
   `closedLinearPast` ($H_t = \overline{\mathrm{span}_{\mathbb{R}}\{q_{s,i} : s \le t,\,
   i \in \iota\}} \subseteq L^2(\mu)$), `IsPurelyNonDeterministic`
   ($\bigcap_{t \in \mathbb{Z}} H_t = \{0\}$), and `IsStationaryForecastResidual`.
2. **Weak-stationarity bridge**: every linear projection $t \mapsto \langle v, q_t \rangle$ and
   coordinate $t \mapsto q_{t,i}$ satisfies `ProbabilityTheory.IsWeaklyStationary`, with lag-$j$
   autocovariance $v^{\mathsf{T}} \Gamma(j) v$.
3. **Normal equations, Lyapunov identity, and strict spectral bound**:
   $\mathbb{E}[u_t q_{t-1}^{\mathsf{T}}] = 0$, $\Gamma(0) = \Phi \Gamma(0) \Phi^{\mathsf{T}} + Q$
   with $Q \succeq 0$, exclusion of $\|z\| > 1$ via
   $(1 - \|z\|^2)\, x^* \Gamma(0) x = x^* Q x \ge 0$, exclusion of $\|z\| = 1$ via
   $\bigcap_{t \in \mathbb{Z}} H_t = \{0\}$, and conclusion $\rho(\Phi) < 1$ and
   `Matrix.IsSchurStable`.
4. **Joint non-vacuity witness**: an $\mathrm{MA}(1)$ process on i.i.d. fair Rademacher signs
   satisfying `IsStationaryForecastResidual` with $\Phi = \frac{2}{5} I_1 \ne 0$ and
   $0 < \rho(\Phi) < 1$.

## Main declarations

- `Papers.arxiv_2609_25545.lagCovMatrix`, `Papers.arxiv_2609_25545.lagOneProjection`,
  `Papers.arxiv_2609_25545.lagOneResidual`, `Papers.arxiv_2609_25545.closedLinearPast`,
  `Papers.arxiv_2609_25545.IsPurelyNonDeterministic`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual`
- `Papers.arxiv_2609_25545.IsStationaryForecastResidual.isWeaklyStationary_inner`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.isWeaklyStationary_coord`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.crossSecondMoment_lagOneResidual_prev`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.lagCovMatrix_zero_eq_lyapunov`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.complexQuadForm_lyapunov_eigenpair`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.norm_lt_one_of_eigenpair_transpose`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.spectralRadius_lagOneProjection_lt_one`,
  `Papers.arxiv_2609_25545.IsStationaryForecastResidual.isSchurStable_lagOneProjection`,
  `Papers.arxiv_2609_25545.spectralRadius_lagOneProjection_lt_one_inert_and_stabilized`,
  `Papers.arxiv_2609_25545.exists_nontrivial_isStationaryForecastResidual_nonzero_projection`

## Source correspondence

- `\label{ass:A1}`, `\label{ass:A3}`(c): `lagCovMatrix`, `closedLinearPast`,
  `IsPurelyNonDeterministic`, `IsStationaryForecastResidual`,
  `IsStationaryForecastResidual.isWeaklyStationary_inner`,
  `IsStationaryForecastResidual.isWeaklyStationary_coord`.
- `\label{prop:o1}`, `\eqref{eq:o1lyap}`: `lagOneProjection`,
  `lagOneResidual`, `IsStationaryForecastResidual.crossSecondMoment_lagOneResidual_prev`,
  `IsStationaryForecastResidual.lagCovMatrix_zero_eq_lyapunov`,
  `IsStationaryForecastResidual.posSemidef_secondMomentMatrix_lagOneResidual`,
  `IsStationaryForecastResidual.complexQuadForm_lyapunov_eigenpair`,
  `IsStationaryForecastResidual.norm_le_one_of_eigenpair_transpose`,
  `IsStationaryForecastResidual.norm_lt_one_of_eigenpair_transpose`,
  `IsStationaryForecastResidual.spectralRadius_lagOneProjection_lt_one`,
  `IsStationaryForecastResidual.isSchurStable_lagOneProjection`,
  `spectralRadius_lagOneProjection_lt_one_inert_and_stabilized`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_25545

/-! ### Lag-`j` autocovariance, lag-one projection, and closed linear past -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*}

/-- Lag-$j$ cross second-moment matrix $\Gamma(j) = \mathbb{E}[q_j q_0^{\mathsf{T}}]$. -/
noncomputable def lagCovMatrix (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι)
    (j : ℤ) : Matrix ι ι ℝ :=
  crossSecondMomentMatrix μ (q j) (q 0)

/-- Definitional expansion of `lagCovMatrix`. -/
theorem lagCovMatrix_def (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) (j : ℤ) :
    lagCovMatrix μ q j = crossSecondMomentMatrix μ (q j) (q 0) := by rfl

/-- Entrywise evaluation of `lagCovMatrix`. -/
@[simp]
theorem lagCovMatrix_apply (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) (j : ℤ) (i l : ι) :
    lagCovMatrix μ q j i l = ∫ ω, q j ω i * q 0 ω l ∂μ := by rfl

/-- The lag-$0$ matrix `lagCovMatrix μ q 0` equals `secondMomentMatrix μ (q 0)`. -/
theorem lagCovMatrix_zero (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) :
    lagCovMatrix μ q 0 = secondMomentMatrix μ (q 0) := by
  rw [lagCovMatrix_def, secondMomentMatrix_eq_crossSecondMomentMatrix_self]

/-- The lag-$0$ matrix `lagCovMatrix μ q 0` is symmetric. -/
theorem lagCovMatrix_zero_isSymm (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) :
    (lagCovMatrix μ q 0).IsSymm := by
  rw [lagCovMatrix_zero]; exact secondMomentMatrix_transpose μ (q 0)

/-- Population lag-one projection operator $\Phi = \Gamma(1)\Gamma(0)^{-1}$. -/
noncomputable def lagOneProjection [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  lagCovMatrix μ q 1 * (lagCovMatrix μ q 0)⁻¹

/-- Definitional expansion of `lagOneProjection`. -/
theorem lagOneProjection_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) :
    lagOneProjection μ q = lagCovMatrix μ q 1 * (lagCovMatrix μ q 0)⁻¹ := by rfl

/-- Population lag-one projection residual $u_t(\omega) = q_t(\omega) - \Phi q_{t-1}(\omega)$. -/
noncomputable def lagOneResidual [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  q t ω - (lagOneProjection μ q).toEuclideanLin (q (t - 1) ω)

/-- Function-level definitional expansion of `lagOneResidual`. -/
theorem lagOneResidual_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) :
    lagOneResidual μ q t = fun ω ↦ q t ω - (lagOneProjection μ q).toEuclideanLin (q (t - 1) ω) :=
  by rfl

/-- Pointwise evaluation of `lagOneResidual`. -/
@[simp]
theorem lagOneResidual_apply [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    lagOneResidual μ q t ω = q t ω - (lagOneProjection μ q).toEuclideanLin (q (t - 1) ω) := by
  rfl

/-- Closed linear past space
$H_t = \overline{\mathrm{span}_{\mathbb{R}}\{q_{s,i} : s \le t,\, i \in \iota\}}$
in $L^2(\mu)$. -/
noncomputable def closedLinearPast (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℤ) : Submodule ℝ (Lp ℝ 2 μ) :=
  (Submodule.span ℝ {f : Lp ℝ 2 μ |
    ∃ (s : ℤ) (_ : s ≤ t) (i : ι), (f : Ω → ℝ) =ᵐ[μ] fun ω ↦ q s ω i}).topologicalClosure

/-- Definitional expansion of `closedLinearPast`. -/
theorem closedLinearPast_def (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) :
    closedLinearPast μ q t =
      (Submodule.span ℝ {f : Lp ℝ 2 μ |
        ∃ (s : ℤ) (_ : s ≤ t) (i : ι), (f : Ω → ℝ) =ᵐ[μ] fun ω ↦ q s ω i}).topologicalClosure :=
  by rfl

/-- Monotonicity of the closed linear past spaces $H_t$ in $t \in \mathbb{Z}$. -/
theorem closedLinearPast_mono (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι)
    {t₁ t₂ : ℤ} (h : t₁ ≤ t₂) : closedLinearPast μ q t₁ ≤ closedLinearPast μ q t₂ :=
  Submodule.topologicalClosure_mono <| Submodule.span_mono fun _ ⟨s, hs, i, hf⟩ ↦
    ⟨s, hs.trans h, i, hf⟩

/-- Pure non-determinism: $\bigcap_{t \in \mathbb{Z}} H_t = \{0\}$ in $L^2(\mu)$. -/
def IsPurelyNonDeterministic (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ⨅ t : ℤ, closedLinearPast μ q t = ⊥

/-- Definitional expansion of `IsPurelyNonDeterministic`. -/
theorem isPurelyNonDeterministic_def (μ : Measure Ω) (q : ℤ → Ω → EuclideanSpace ℝ ι) :
    IsPurelyNonDeterministic μ q = (⨅ t : ℤ, closedLinearPast μ q t = ⊥) := by rfl

/-- Characterization of `IsPurelyNonDeterministic`. -/
@[simp]
theorem isPurelyNonDeterministic_iff {μ : Measure Ω} {q : ℤ → Ω → EuclideanSpace ℝ ι} :
    IsPurelyNonDeterministic μ q ↔ ⨅ t : ℤ, closedLinearPast μ q t = ⊥ := by exact Iff.rfl

/-- Stationary centered purely non-deterministic forecast-residual specification (shared by the
inert reference limit and the stabilized regime). -/
def IsStationaryForecastResidual [Fintype ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  (∀ t : ℤ, MemLp (q t) 2 μ) ∧
    (∀ t : ℤ, ∫ ω, q t ω ∂μ = 0) ∧
    (∀ t s : ℤ, crossSecondMomentMatrix μ (q t) (q s) = lagCovMatrix μ q (t - s)) ∧
    (lagCovMatrix μ q 0).PosDef ∧
    IsPurelyNonDeterministic μ q

/-- Definitional expansion of `IsStationaryForecastResidual`. -/
theorem isStationaryForecastResidual_def [Fintype ι] (μ : Measure Ω)
    (q : ℤ → Ω → EuclideanSpace ℝ ι) :
    IsStationaryForecastResidual μ q =
      ((∀ t : ℤ, MemLp (q t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, q t ω ∂μ = 0) ∧
        (∀ t s : ℤ, crossSecondMomentMatrix μ (q t) (q s) = lagCovMatrix μ q (t - s)) ∧
        (lagCovMatrix μ q 0).PosDef ∧
        IsPurelyNonDeterministic μ q) := by rfl

/-- Unfolding equivalence for `IsStationaryForecastResidual`. -/
theorem isStationaryForecastResidual_iff [Fintype ι] {μ : Measure Ω}
    {q : ℤ → Ω → EuclideanSpace ℝ ι} :
    IsStationaryForecastResidual μ q ↔
      (∀ t : ℤ, MemLp (q t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, q t ω ∂μ = 0) ∧
        (∀ t s : ℤ, crossSecondMomentMatrix μ (q t) (q s) = lagCovMatrix μ q (t - s)) ∧
        (lagCovMatrix μ q 0).PosDef ∧
        IsPurelyNonDeterministic μ q := by exact Iff.rfl

section Accessors

variable [Fintype ι] {μ : Measure Ω} {q : ℤ → Ω → EuclideanSpace ℝ ι}

/-- Every time slice $q_t$ belongs to $L^2(\mu)$. -/
theorem IsStationaryForecastResidual.memLp (hq : IsStationaryForecastResidual μ q) (t : ℤ) :
    MemLp (q t) 2 μ := by exact hq.1 t

/-- Every time slice $q_t$ has zero mean. -/
theorem IsStationaryForecastResidual.integral_eq_zero (hq : IsStationaryForecastResidual μ q)
    (t : ℤ) : ∫ ω, q t ω ∂μ = 0 := by exact hq.2.1 t

/-- Covariance stationarity: $\mathbb{E}[q_t q_s^{\mathsf{T}}] = \Gamma(t - s)$. -/
theorem IsStationaryForecastResidual.crossSecondMomentMatrix_eq
    (hq : IsStationaryForecastResidual μ q) (t s : ℤ) :
    crossSecondMomentMatrix μ (q t) (q s) = lagCovMatrix μ q (t - s) := by exact hq.2.2.1 t s

/-- Positive definiteness of the contemporaneous covariance $\Gamma(0) \succ 0$. -/
theorem IsStationaryForecastResidual.posDef_lagCovMatrix_zero
    (hq : IsStationaryForecastResidual μ q) : (lagCovMatrix μ q 0).PosDef := by exact hq.2.2.2.1

/-- Pure non-determinism of a stationary forecast residual. -/
theorem IsStationaryForecastResidual.isPurelyNonDeterministic
    (hq : IsStationaryForecastResidual μ q) : IsPurelyNonDeterministic μ q := by exact hq.2.2.2.2

/-- Stationarity at lag $j$: $\mathbb{E}[q_t q_{t - j}^{\mathsf{T}}] = \Gamma(j)$. -/
theorem IsStationaryForecastResidual.crossSecondMomentMatrix_sub
    (hq : IsStationaryForecastResidual μ q) (t j : ℤ) :
    crossSecondMomentMatrix μ (q t) (q (t - j)) = lagCovMatrix μ q j := by
  rw [hq.crossSecondMomentMatrix_eq, sub_sub_cancel]

/-- Every coordinate $q_{t,i}$ belongs to $L^2(\mu)$. -/
theorem IsStationaryForecastResidual.memLp_coord (hq : IsStationaryForecastResidual μ q)
    (t : ℤ) (i : ι) : MemLp (fun ω ↦ q t ω i) 2 μ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' (hq.memLp t)

end Accessors

end Definitions

/-! ### Bridge to scalar weak stationarity and autocovariance -/

section WeakStationarityBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
variable {μ : Measure Ω} {q : ℤ → Ω → EuclideanSpace ℝ ι}

private lemma inner_eq_dotProduct_ofLp (v x : EuclideanSpace ℝ ι) :
    ⟪v, x⟫_ℝ = v.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Every scalar linear projection $t \mapsto \langle v, q_t \rangle$ is centered. -/
theorem IsStationaryForecastResidual.integral_inner_eq_zero [IsFiniteMeasure μ]
    (hq : IsStationaryForecastResidual μ q) (v : EuclideanSpace ℝ ι) (t : ℤ) :
    ∫ ω, ⟪v, q t ω⟫_ℝ ∂μ = 0 := by
  rw [integral_inner ((hq.memLp t).integrable one_le_two), hq.integral_eq_zero t,
    inner_zero_right]

/-- Every scalar linear projection $t \mapsto \langle v, q_t \rangle$ is weakly stationary in the
sense of `ProbabilityTheory.IsWeaklyStationary`. -/
theorem IsStationaryForecastResidual.isWeaklyStationary_inner [IsFiniteMeasure μ]
    (hq : IsStationaryForecastResidual μ q) (v : EuclideanSpace ℝ ι) :
    IsWeaklyStationary (fun t ω ↦ ⟪v, q t ω⟫_ℝ) μ := by
  refine ⟨fun t ↦ (hq.memLp t).const_inner v, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [hq.integral_inner_eq_zero v t, hq.integral_inner_eq_zero v 0]
  · simp only [covariance, hq.integral_inner_eq_zero, sub_zero]
    simp only [inner_eq_dotProduct_ofLp]
    rw [← dotProduct_crossSecondMomentMatrix_mulVec (hq.memLp t) (hq.memLp s) v.ofLp v.ofLp,
      ← dotProduct_crossSecondMomentMatrix_mulVec (hq.memLp (t - s)) (hq.memLp 0) v.ofLp v.ofLp,
      hq.crossSecondMomentMatrix_eq t s, hq.crossSecondMomentMatrix_eq (t - s) 0, sub_zero]

/-- The lag-$j$ autocovariance of $t \mapsto \langle v, q_t \rangle$ equals
$v^{\mathsf{T}} \Gamma(j) v$. -/
theorem IsStationaryForecastResidual.autocovariance_inner [IsFiniteMeasure μ]
    (hq : IsStationaryForecastResidual μ q) (v : EuclideanSpace ℝ ι) (j : ℤ) :
    autocovariance (fun t ω ↦ ⟪v, q t ω⟫_ℝ) μ j =
      v.ofLp ⬝ᵥ (lagCovMatrix μ q j *ᵥ v.ofLp) := by
  rw [autocovariance_apply, covariance]
  simp only [hq.integral_inner_eq_zero, sub_zero]
  simp only [inner_eq_dotProduct_ofLp]
  rw [← dotProduct_crossSecondMomentMatrix_mulVec (hq.memLp j) (hq.memLp 0) v.ofLp v.ofLp,
    lagCovMatrix_def]

/-- Every coordinate process $t \mapsto q_{t,i}$ is weakly stationary. -/
theorem IsStationaryForecastResidual.isWeaklyStationary_coord [IsFiniteMeasure μ]
    (hq : IsStationaryForecastResidual μ q) (i : ι) :
    IsWeaklyStationary (fun t ω ↦ q t ω i) μ := by
  classical
  simpa [EuclideanSpace.inner_single_left] using
    hq.isWeaklyStationary_inner (EuclideanSpace.single i 1)

/-- The lag-$j$ autocovariance of coordinate $i$ equals $\Gamma(j)_{i,i}$. -/
theorem IsStationaryForecastResidual.autocovariance_coord [IsFiniteMeasure μ]
    (hq : IsStationaryForecastResidual μ q) (i : ι) (j : ℤ) :
    autocovariance (fun t ω ↦ q t ω i) μ j = lagCovMatrix μ q j i i := by
  classical
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.single] using
    hq.autocovariance_inner (EuclideanSpace.single i 1) j

end WeakStationarityBridge

/-! ### Normal equations, Lyapunov covariance identity, and strict spectral bound -/

section MomentHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] {μ : Measure Ω}

private lemma memLp_toEuclideanLin {τ : Type*} [Fintype τ] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (A : Matrix τ ι ℝ) :
    MemLp (fun ω ↦ A.toEuclideanLin (X ω)) 2 μ :=
  A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX

private lemma integrable_coord_mul {κ : Type*} [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (i : ι) (j : κ) :
    Integrable (fun ω ↦ X ω i * Y ω j) μ :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hX).integrable_mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp_memLp' hY)

private lemma crossSecondMomentMatrix_toEuclideanLin_left {κ τ : Type*} [Fintype κ]
    [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (A : Matrix τ ι ℝ) :
    crossSecondMomentMatrix μ (fun ω ↦ A.toEuclideanLin (X ω)) Y =
      A * crossSecondMomentMatrix μ X Y := by
  ext r j
  rw [crossSecondMomentMatrix_apply, Matrix.mul_apply]
  have hpoint (ω : Ω) :
      A.toEuclideanLin (X ω) r * Y ω j = ∑ k : ι, A r k * (X ω k * Y ω j) := by
    change (A *ᵥ (X ω).ofLp) r * Y ω j = _
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_coord_mul hX hY k j).const_mul (A r k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, crossSecondMomentMatrix_apply]

private lemma crossSecondMomentMatrix_toEuclideanLin_right {κ τ : Type*} [Fintype κ]
    [DecidableEq κ] {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (B : Matrix τ κ ℝ) :
    crossSecondMomentMatrix μ X (fun ω ↦ B.toEuclideanLin (Y ω)) =
      crossSecondMomentMatrix μ X Y * Bᵀ := by
  rw [← Matrix.transpose_transpose (crossSecondMomentMatrix μ X _),
    crossSecondMomentMatrix_transpose, crossSecondMomentMatrix_toEuclideanLin_left hY hX B,
    Matrix.transpose_mul, crossSecondMomentMatrix_transpose]

private lemma crossSecondMomentMatrix_sub_left {κ : Type*} [Fintype κ]
    {X₁ X₂ : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) (hY : MemLp Y 2 μ) :
    crossSecondMomentMatrix μ (fun ω ↦ X₁ ω - X₂ ω) Y =
      crossSecondMomentMatrix μ X₁ Y - crossSecondMomentMatrix μ X₂ Y := by
  ext i j
  simp only [crossSecondMomentMatrix_apply, Matrix.sub_apply, PiLp.sub_apply, sub_mul]
  exact integral_sub (integrable_coord_mul hX₁ hY i j) (integrable_coord_mul hX₂ hY i j)

private lemma crossSecondMomentMatrix_sub_right {κ : Type*} [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y₁ Y₂ : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    crossSecondMomentMatrix μ X (fun ω ↦ Y₁ ω - Y₂ ω) =
      crossSecondMomentMatrix μ X Y₁ - crossSecondMomentMatrix μ X Y₂ := by
  rw [← Matrix.transpose_transpose (crossSecondMomentMatrix μ X _),
    crossSecondMomentMatrix_transpose, crossSecondMomentMatrix_sub_left hY₁ hY₂ hX,
    Matrix.transpose_sub, crossSecondMomentMatrix_transpose, crossSecondMomentMatrix_transpose]

private lemma coeFn_finset_sum_lp {κ : Type*} (s : Finset κ) (g : κ → Lp ℝ 2 μ) :
    ((∑ k ∈ s, g k : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ k ∈ s, g k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω; simpa using hω
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ k ∈ s, g k), ih] with ω hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma memLp_dotProduct_of_memLp {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (c : ι → ℝ) : MemLp (fun ω ↦ c ⬝ᵥ (X ω).ofLp) 2 μ := by
  simpa only [inner_eq_dotProduct_ofLp] using hX.const_inner (𝕜 := ℝ) (WithLp.toLp 2 c)

private lemma mem_closedLinearPast_of_ae_dotProduct {q : ℤ → Ω → EuclideanSpace ℝ ι}
    (hq : IsStationaryForecastResidual μ q) {t s : ℤ} (hst : s ≤ t) (c : ι → ℝ) {f : Lp ℝ 2 μ}
    (hf : (f : Ω → ℝ) =ᵐ[μ] fun ω ↦ c ⬝ᵥ (q s ω).ofLp) : f ∈ closedLinearPast μ q t := by
  let g : ι → Lp ℝ 2 μ := fun i ↦ (hq.memLp_coord s i).toLp (fun ω ↦ q s ω i)
  have hsum_mem : ∑ i : ι, c i • g i ∈ closedLinearPast μ q t :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) <|
      Submodule.le_topologicalClosure _ <| Submodule.subset_span
        ⟨s, hst, i, MemLp.coeFn_toLp (hq.memLp_coord s i)⟩
  have hsum_ae :
      ((∑ i : ι, c i • g i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ c ⬝ᵥ (q s ω).ofLp := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : ι, (c i • g i : Lp ℝ 2 μ) ω = c i * q s ω i :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [Lp.coeFn_smul (c i) (g i),
          MemLp.coeFn_toLp (hq.memLp_coord s i)] with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun i ↦ c i • g i), hall] with ω h1 h2
    rw [h1]; simp [dotProduct, h2]
  rwa [Lp.ext (hf.trans hsum_ae.symm)]

private lemma star_vecMul_map_ofReal_eq (A : Matrix ι ι ℝ) (x : ι → ℂ) :
    star x ᵥ* (A.map Complex.ofReal) = star ((Aᵀ.map Complex.ofReal) *ᵥ x) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.map_apply,
    Matrix.transpose_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end MomentHelpers

section LagOneSpectralBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : Measure Ω} {q : ℤ → Ω → EuclideanSpace ℝ ι}

/-- The lag-one projection residual $u_t = q_t - \Phi q_{t-1}$ belongs to $L^2(\mu)$. -/
theorem IsStationaryForecastResidual.memLp_lagOneResidual
    (hq : IsStationaryForecastResidual μ q) (t : ℤ) : MemLp (lagOneResidual μ q t) 2 μ :=
  (hq.memLp t).sub (memLp_toEuclideanLin (hq.memLp (t - 1)) (lagOneProjection μ q))

/-- Normal-equation matrix identity $\Phi \Gamma(0) = \Gamma(1)$. -/
theorem IsStationaryForecastResidual.lagOneProjection_mul_lagCovMatrix_zero
    (hq : IsStationaryForecastResidual μ q) :
    lagOneProjection μ q * lagCovMatrix μ q 0 = lagCovMatrix μ q 1 := by
  rw [lagOneProjection_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hq.posDef_lagCovMatrix_zero.det_pos.ne'.isUnit, Matrix.mul_one]

/-- Normal equations for the lag-one projection residual:
$\mathbb{E}[u_t q_{t-1}^{\mathsf{T}}] = \Gamma(1) - \Phi \Gamma(0) = 0$. -/
theorem IsStationaryForecastResidual.crossSecondMoment_lagOneResidual_prev
    (hq : IsStationaryForecastResidual μ q) (t : ℤ) :
    crossSecondMomentMatrix μ (lagOneResidual μ q t) (q (t - 1)) = 0 := by
  rw [lagOneResidual_def,
    crossSecondMomentMatrix_sub_left (hq.memLp t)
      (memLp_toEuclideanLin (hq.memLp (t - 1)) (lagOneProjection μ q)) (hq.memLp (t - 1)),
    crossSecondMomentMatrix_toEuclideanLin_left (hq.memLp (t - 1)) (hq.memLp (t - 1))
      (lagOneProjection μ q),
    hq.crossSecondMomentMatrix_sub t 1, hq.crossSecondMomentMatrix_eq (t - 1) (t - 1), sub_self,
    hq.lagOneProjection_mul_lagCovMatrix_zero, sub_self]

/-- Covariance (discrete Lyapunov) identity for the lag-one projection:
$\Gamma(0) = \Phi \Gamma(0) \Phi^{\mathsf{T}} + Q$, where
$Q = \mathbb{E}[u_t u_t^{\mathsf{T}}]$. -/
theorem IsStationaryForecastResidual.lagCovMatrix_zero_eq_lyapunov
    (hq : IsStationaryForecastResidual μ q) (t : ℤ) :
    lagCovMatrix μ q 0 =
      lagOneProjection μ q * lagCovMatrix μ q 0 * (lagOneProjection μ q)ᵀ +
        secondMomentMatrix μ (lagOneResidual μ q t) := by
  have hQ :
      secondMomentMatrix μ (lagOneResidual μ q t) =
        lagCovMatrix μ q 0 -
          lagOneProjection μ q * lagCovMatrix μ q 0 * (lagOneProjection μ q)ᵀ := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      show crossSecondMomentMatrix μ (lagOneResidual μ q t) (lagOneResidual μ q t) =
        crossSecondMomentMatrix μ (lagOneResidual μ q t) (q t) -
          crossSecondMomentMatrix μ (lagOneResidual μ q t)
            (fun ω ↦ (lagOneProjection μ q).toEuclideanLin (q (t - 1) ω)) from
        crossSecondMomentMatrix_sub_right (hq.memLp_lagOneResidual t) (hq.memLp t)
          (memLp_toEuclideanLin (hq.memLp (t - 1)) (lagOneProjection μ q)),
      crossSecondMomentMatrix_toEuclideanLin_right (hq.memLp_lagOneResidual t) (hq.memLp (t - 1))
        (lagOneProjection μ q),
      hq.crossSecondMoment_lagOneResidual_prev t, Matrix.zero_mul, sub_zero, lagOneResidual_def,
      crossSecondMomentMatrix_sub_left (hq.memLp t)
        (memLp_toEuclideanLin (hq.memLp (t - 1)) (lagOneProjection μ q)) (hq.memLp t),
      crossSecondMomentMatrix_toEuclideanLin_left (hq.memLp (t - 1)) (hq.memLp t)
        (lagOneProjection μ q),
      hq.crossSecondMomentMatrix_eq t t, sub_self,
      ← crossSecondMomentMatrix_transpose μ (q t) (q (t - 1)),
      hq.crossSecondMomentMatrix_sub t 1, ← hq.lagOneProjection_mul_lagCovMatrix_zero,
      Matrix.transpose_mul, lagCovMatrix_zero_isSymm μ q, Matrix.mul_assoc]
  rw [hQ, add_sub_cancel]

/-- The lag-one residual covariance matrix $Q = \mathbb{E}[u_t u_t^{\mathsf{T}}]$ is positive
semidefinite. -/
theorem IsStationaryForecastResidual.posSemidef_secondMomentMatrix_lagOneResidual
    (hq : IsStationaryForecastResidual μ q) (t : ℤ) :
    (secondMomentMatrix μ (lagOneResidual μ q t)).PosSemidef :=
  posSemidef_secondMomentMatrix (hq.memLp_lagOneResidual t)

/-- Hermitian quadratic-form identity along any complex eigenpair
$\Phi^{\mathsf{T}} x = z x$: $(1 - \|z\|^2)\, x^* \Gamma(0) x = x^* Q x$. -/
theorem IsStationaryForecastResidual.complexQuadForm_lyapunov_eigenpair
    (hq : IsStationaryForecastResidual μ q) (t : ℤ) {z : ℂ} {x : ι → ℂ}
    (heig : ((lagOneProjection μ q)ᵀ.map Complex.ofReal) *ᵥ x = z • x) :
    (1 - ‖z‖ ^ 2) * Matrix.complexQuadForm (lagCovMatrix μ q 0) x =
      Matrix.complexQuadForm (secondMomentMatrix μ (lagOneResidual μ q t)) x := by
  let Φ : Matrix ι ι ℝ := lagOneProjection μ q
  let Γ0 : Matrix ι ι ℝ := lagCovMatrix μ q 0
  let Q : Matrix ι ι ℝ := secondMomentMatrix μ (lagOneResidual μ q t)
  have hlyap : Γ0 = Φ * Γ0 * Φᵀ + Q := hq.lagCovMatrix_zero_eq_lyapunov t
  have hmap : Γ0.map Complex.ofReal =
      (Φ.map Complex.ofReal) * (Γ0.map Complex.ofReal) * (Φᵀ.map Complex.ofReal) +
        Q.map Complex.ofReal := by
    conv_lhs => rw [hlyap]
    ext i j; simp [Matrix.mul_apply]
  have hleft : star x ᵥ* (Φ.map Complex.ofReal) = star z • star x := by
    rw [star_vecMul_map_ofReal_eq Φ x, heig, star_smul]
  have hquad_Φ :
      star x ⬝ᵥ
          (((Φ.map Complex.ofReal) * (Γ0.map Complex.ofReal) * (Φᵀ.map Complex.ofReal)) *ᵥ x) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (Matrix.complexQuadForm Γ0 x : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft, heig,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      (lagCovMatrix_zero_isSymm μ q).star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
      ← mul_assoc, mul_comm (star z) z, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hQsymm : Q.IsSymm := secondMomentMatrix_transpose μ (lagOneResidual μ q t)
  have hC : (Matrix.complexQuadForm Γ0 x : ℂ) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) * (Matrix.complexQuadForm Γ0 x : ℂ) +
        (Matrix.complexQuadForm Q x : ℂ) := by
    have h1 := congrArg (fun M : Matrix ι ι ℂ ↦ star x ⬝ᵥ (M *ᵥ x)) hmap
    simp only [Matrix.add_mulVec, dotProduct_add] at h1
    rw [(lagCovMatrix_zero_isSymm μ q).star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
      hQsymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x, hquad_Φ] at h1
    exact h1
  have hR : Matrix.complexQuadForm Γ0 x =
      ‖z‖ ^ 2 * Matrix.complexQuadForm Γ0 x + Matrix.complexQuadForm Q x := by exact_mod_cast hC
  linarith

/-- Every eigenvalue of $\Phi^{\mathsf{T}}$ lies in the closed unit disk $\|z\| \le 1$. -/
theorem IsStationaryForecastResidual.norm_le_one_of_eigenpair_transpose
    (hq : IsStationaryForecastResidual μ q) {z : ℂ} {x : ι → ℂ} (hx : x ≠ 0)
    (heig : ((lagOneProjection μ q)ᵀ.map Complex.ofReal) *ᵥ x = z • x) : ‖z‖ ≤ 1 := by
  have hpos := hq.posDef_lagCovMatrix_zero.complexQuadForm_pos hx
  have hnn := (hq.posSemidef_secondMomentMatrix_lagOneResidual 0).complexQuadForm_nonneg x
  rw [← hq.complexQuadForm_lyapunov_eigenpair 0 heig] at hnn
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := nonneg_of_mul_nonneg_left hnn hpos
  exact le_of_sq_le_sq (by linarith : ‖z‖ ^ 2 ≤ 1 ^ 2) zero_le_one

/-- Every eigenvalue of $\Phi^{\mathsf{T}}$ lies strictly inside the open unit disk $\|z\| < 1$:
pure non-determinism excludes unit-modulus eigenvalues via the remote past. -/
theorem IsStationaryForecastResidual.norm_lt_one_of_eigenpair_transpose
    (hq : IsStationaryForecastResidual μ q) {z : ℂ} {x : ι → ℂ} (hx : x ≠ 0)
    (heig : ((lagOneProjection μ q)ᵀ.map Complex.ofReal) *ᵥ x = z • x) : ‖z‖ < 1 := by
  refine lt_of_le_of_ne (hq.norm_le_one_of_eigenpair_transpose hx heig) fun hnorm ↦ ?_
  let a : ι → ℝ := fun i ↦ (x i).re
  let b : ι → ℝ := fun i ↦ (x i).im
  let y : ℤ → Ω → ℂ := fun t ω ↦ star x ⬝ᵥ (Complex.ofReal ∘ (q t ω).ofLp)
  have hy_re (t : ℤ) (ω : Ω) : (y t ω).re = a ⬝ᵥ (q t ω).ofLp := by simp [y, a, dotProduct]
  have hy_im (t : ℤ) (ω : Ω) : (y t ω).im = -(b ⬝ᵥ (q t ω).ofLp) := by
    simp [y, b, dotProduct, Finset.sum_neg_distrib]
  -- `‖z‖ = 1` forces `x^* u_t = 0` a.e., hence `y_t = star z * y_{t-1}` a.e.
  have hstep (t : ℤ) : ∀ᵐ ω ∂μ, y t ω = star z * y (t - 1) ω := by
    have hQzero : Matrix.complexQuadForm (secondMomentMatrix μ (lagOneResidual μ q t)) x = 0 := by
      rw [← hq.complexQuadForm_lyapunov_eigenpair t heig, hnorm]; ring
    have hQsymm : (secondMomentMatrix μ (lagOneResidual μ q t)).IsSymm :=
      secondMomentMatrix_transpose μ (lagOneResidual μ q t)
    have hsplit := hQsymm.complexQuadForm_eq_re_im_sum x
    dsimp only at hsplit
    rw [dotProduct_secondMomentMatrix_mulVec (hq.memLp_lagOneResidual t) a,
      dotProduct_secondMomentMatrix_mulVec (hq.memLp_lagOneResidual t) b] at hsplit
    rw [hsplit] at hQzero
    have hnn (v : ι → ℝ) : 0 ≤ ∫ ω, (v ⬝ᵥ (lagOneResidual μ q t ω).ofLp) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdot_ae (v : ι → ℝ) (hv : ∫ ω, (v ⬝ᵥ (lagOneResidual μ q t ω).ofLp) ^ 2 ∂μ = 0) :
        ∀ᵐ ω ∂μ, v ⬝ᵥ (lagOneResidual μ q t ω).ofLp = 0 := by
      have hsq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ ↦ sq_nonneg _)
        (memLp_dotProduct_of_memLp (hq.memLp_lagOneResidual t) v).integrable_sq).mp hv
      filter_upwards [hsq] with ω hω; exact sq_eq_zero_iff.mp hω
    have hleft : star x ᵥ* ((lagOneProjection μ q).map Complex.ofReal) = star z • star x := by
      rw [star_vecMul_map_ofReal_eq (lagOneProjection μ q) x, heig, star_smul]
    filter_upwards [hdot_ae a (by linarith [hnn a, hnn b]),
      hdot_ae b (by linarith [hnn a, hnn b])] with ω haω hbω
    have hu_zero : star x ⬝ᵥ (Complex.ofReal ∘ (lagOneResidual μ q t ω).ofLp) = 0 :=
      Complex.ext (by simpa [a, dotProduct] using haω)
        (by simpa [b, dotProduct, Finset.sum_neg_distrib] using hbω)
    have hu_vec : Complex.ofReal ∘ (lagOneResidual μ q t ω).ofLp =
        Complex.ofReal ∘ (q t ω).ofLp -
          ((lagOneProjection μ q).map Complex.ofReal) *ᵥ
            (Complex.ofReal ∘ (q (t - 1) ω).ofLp) := by
      funext i
      change ((q t ω i - ((lagOneProjection μ q) *ᵥ (q (t - 1) ω).ofLp) i : ℝ) : ℂ) = _
      simp [Matrix.mulVec, dotProduct]
    apply sub_eq_zero.mp
    calc y t ω - star z * y (t - 1) ω
        = star x ⬝ᵥ (Complex.ofReal ∘ (q t ω).ofLp) -
            (star z • star x) ⬝ᵥ (Complex.ofReal ∘ (q (t - 1) ω).ofLp) := by
              simp [y, smul_dotProduct, smul_eq_mul]
      _ = star x ⬝ᵥ (Complex.ofReal ∘ (q t ω).ofLp) -
            star x ⬝ᵥ (((lagOneProjection μ q).map Complex.ofReal) *ᵥ
              (Complex.ofReal ∘ (q (t - 1) ω).ofLp)) := by
                rw [← hleft, Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ (Complex.ofReal ∘ (lagOneResidual μ q t ω).ofLp) := by
            rw [← dotProduct_sub, ← hu_vec]
      _ = 0 := hu_zero
  -- By induction on `k`, `y 0 = (star z)^k * y (-k)` a.e., placing `a ⬝ᵥ q 0, b ⬝ᵥ q 0` in `⊥`.
  have hiter (k : ℕ) : ∀ᵐ ω ∂μ, y 0 ω = (star z) ^ k * y (-(k : ℤ)) ω := by
    induction k with
    | zero => exact ae_of_all μ fun _ ↦ by simp
    | succ k ih =>
      filter_upwards [ih, hstep (-(k : ℤ))] with ω h1 h2
      rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h2
      rw [h1, h2, pow_succ, mul_assoc]
  have hzero_of_remote (v : ι → ℝ) (hrem : ∀ k : ℕ, ∃ c : ι → ℝ,
      ∀ᵐ ω ∂μ, v ⬝ᵥ (q 0 ω).ofLp = c ⬝ᵥ (q (-(k : ℤ)) ω).ofLp) :
      ∀ᵐ ω ∂μ, v ⬝ᵥ (q 0 ω).ofLp = 0 := by
    let f : Lp ℝ 2 μ := (memLp_dotProduct_of_memLp (hq.memLp 0) v).toLp
      (fun ω ↦ v ⬝ᵥ (q 0 ω).ofLp)
    have hf_mem : f ∈ ⨅ t : ℤ, closedLinearPast μ q t := by
      rw [Submodule.mem_iInf]; intro t
      obtain ⟨c, hc⟩ := hrem (-t).toNat
      exact mem_closedLinearPast_of_ae_dotProduct hq (by omega : -((-t).toNat : ℤ) ≤ t) c
        ((MemLp.coeFn_toLp (memLp_dotProduct_of_memLp (hq.memLp 0) v)).trans hc)
    rw [hq.isPurelyNonDeterministic, Submodule.mem_bot] at hf_mem
    filter_upwards [MemLp.coeFn_toLp (memLp_dotProduct_of_memLp (hq.memLp 0) v),
      Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
    have hf0 : (f : Ω → ℝ) ω = ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω := by rw [hf_mem]
    rw [← h1, hf0, h2, Pi.zero_apply]
  have ha0 : ∀ᵐ ω ∂μ, a ⬝ᵥ (q 0 ω).ofLp = 0 := hzero_of_remote a fun k ↦
    ⟨fun i ↦ ((star z) ^ k).re * a i + ((star z) ^ k).im * b i, by
      filter_upwards [hiter k] with ω h2
      rw [← hy_re 0 ω, h2, Complex.mul_re, hy_re, hy_im]
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring⟩
  have hb0 : ∀ᵐ ω ∂μ, b ⬝ᵥ (q 0 ω).ofLp = 0 := hzero_of_remote b fun k ↦
    ⟨fun i ↦ ((star z) ^ k).re * b i - ((star z) ^ k).im * a i, by
      filter_upwards [hiter k] with ω h2
      have him := congrArg Complex.im h2
      rw [hy_im 0 ω, Complex.mul_im, hy_re, hy_im] at him
      rw [show b ⬝ᵥ (q 0 ω).ofLp = ((star z) ^ k).re * (b ⬝ᵥ (q (-(k : ℤ)) ω).ofLp) -
        ((star z) ^ k).im * (a ⬝ᵥ (q (-(k : ℤ)) ω).ofLp) by linarith]
      simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]⟩
  have hΓ0_zero : Matrix.complexQuadForm (lagCovMatrix μ q 0) x = 0 := by
    have hsplit := (lagCovMatrix_zero_isSymm μ q).complexQuadForm_eq_re_im_sum x
    dsimp only at hsplit
    rw [hsplit, lagCovMatrix_zero, dotProduct_secondMomentMatrix_mulVec (hq.memLp 0) a,
      dotProduct_secondMomentMatrix_mulVec (hq.memLp 0) b,
      integral_eq_zero_of_ae (by filter_upwards [ha0] with ω hω; simp [hω]),
      integral_eq_zero_of_ae (by filter_upwards [hb0] with ω hω; simp [hω]), add_zero]
  exact (hq.posDef_lagCovMatrix_zero.complexQuadForm_pos hx).ne' hΓ0_zero

/-- **Proposition (`prop:o1`)**: For any stationary, centered, purely non-deterministic
forecast-residual process with $\Gamma(0) \succ 0$ (applying identically to the inert limit under
`ass:A1` and the stabilized regime under `ass:A3`(c)), $\rho(\Phi) < 1$. -/
theorem IsStationaryForecastResidual.spectralRadius_lagOneProjection_lt_one
    (hq : IsStationaryForecastResidual μ q) :
    spectralRadius ℂ ((lagOneProjection μ q).map Complex.ofReal) < 1 := by
  have hT : spectralRadius ℂ ((lagOneProjection μ q)ᵀ.map Complex.ofReal) < 1 :=
    Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mpr
      fun _ _ hx heig ↦ hq.norm_lt_one_of_eigenpair_transpose hx heig
  have hEq :
      ((lagOneProjection μ q)ᵀ.map Complex.ofReal) =
        ((lagOneProjection μ q).map Complex.ofReal)ᵀ := rfl
  rw [hEq, Matrix.spectralRadius_transpose] at hT
  exact hT

/-- Schur stability of the population lag-one projection operator $\Phi = \Gamma(1)\Gamma(0)^{-1}$
under `IsStationaryForecastResidual`. -/
theorem IsStationaryForecastResidual.isSchurStable_lagOneProjection
    (hq : IsStationaryForecastResidual μ q) : (lagOneProjection μ q).IsSchurStable := by
  have hρ := hq.spectralRadius_lagOneProjection_lt_one
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro z hz
  by_contra! hle
  exact hz (spectrum.mem_resolventSet_of_spectralRadius_lt (hρ.trans_le (by exact_mod_cast hle)))

/-- Shared lag-one spectral contraction of the inert limit (I) under `ass:A1` and the stabilized
regime (S) under `ass:A3`(c). -/
theorem spectralRadius_lagOneProjection_lt_one_inert_and_stabilized
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {μI : Measure Ω₁} {μS : Measure Ω₂}
    {qI : ℤ → Ω₁ → EuclideanSpace ℝ ι₁} {qS : ℤ → Ω₂ → EuclideanSpace ℝ ι₂}
    (hI : IsStationaryForecastResidual μI qI) (hS : IsStationaryForecastResidual μS qS) :
    spectralRadius ℂ ((lagOneProjection μI qI).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((lagOneProjection μS qS).map Complex.ofReal) < 1 :=
  ⟨hI.spectralRadius_lagOneProjection_lt_one, hS.spectralRadius_lagOneProjection_lt_one⟩

end LagOneSpectralBound

/-! ### Nontrivial joint non-vacuity witness -/

section NonVacuityWitness

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def rademacherPiMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure

private lemma isProbabilityMeasure_rademacherPiMeasure :
    IsProbabilityMeasure rademacherPiMeasure := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  unfold rademacherPiMeasure; infer_instance

private def rademacherSign (r : ℤ) (ω : ℤ → Bool) : ℝ := boolSign (ω r)

private lemma memLp_rademacherSign (r : ℤ) :
    MemLp (rademacherSign r) 2 rademacherPiMeasure := by
  let : IsProbabilityMeasure rademacherPiMeasure := isProbabilityMeasure_rademacherPiMeasure
  refine MemLp.of_bound
    ((measurable_of_finite boolSign).comp (measurable_pi_apply r)).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  cases h : ω r <;> simp [rademacherSign, boolSign, h]

private lemma integral_rademacher_eval (f : Bool → ℝ) (r : ℤ) :
    ∫ ω, f (ω r) ∂rademacherPiMeasure = (f true + f false) / 2 := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hfin (b : Bool) : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  have hmap : rademacherPiMeasure.map (fun ω : ℤ → Bool ↦ ω r) = fairBoolMeasure :=
    Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ fairBoolMeasure) r
  have hint := integral_map (μ := rademacherPiMeasure) (measurable_pi_apply r).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable
  rw [hmap, fairBoolMeasure, integral_add_measure .of_finite .of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac] at hint
  rw [← hint]
  simp only [one_div, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

private lemma integral_rademacherSign_mul (r m : ℤ) :
    ∫ ω, rademacherSign r ω * rademacherSign m ω ∂rademacherPiMeasure =
      if r = m then 1 else 0 := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  split_ifs with hrm
  · subst hrm
    rw [show ∫ ω, rademacherSign r ω * rademacherSign r ω ∂rademacherPiMeasure =
        ∫ ω, (fun b ↦ boolSign b * boolSign b) (ω r) ∂rademacherPiMeasure from rfl,
      integral_rademacher_eval (fun b ↦ boolSign b * boolSign b) r]; norm_num [boolSign]
  · have hindep : IndepFun (rademacherSign r) (rademacherSign m) rademacherPiMeasure :=
      (iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairBoolMeasure)
        (X := fun _ : ℤ ↦ boolSign) (fun _ ↦ measurable_of_finite _)).indepFun hrm
    rw [hindep.integral_fun_mul_eq_mul_integral (memLp_rademacherSign r).aestronglyMeasurable
        (memLp_rademacherSign m).aestronglyMeasurable,
      show ∫ ω, rademacherSign r ω ∂rademacherPiMeasure =
        ∫ ω, boolSign (ω r) ∂rademacherPiMeasure from rfl,
      integral_rademacher_eval boolSign r]
    norm_num [boolSign]

private def ma1Witness (t : ℤ) (ω : ℤ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * rademacherSign t ω + rademacherSign (t - 1) ω

private lemma memLp_ma1Witness (t : ℤ) : MemLp (ma1Witness t) 2 rademacherPiMeasure := by
  let : IsProbabilityMeasure rademacherPiMeasure := isProbabilityMeasure_rademacherPiMeasure
  have hmeas : Measurable (ma1Witness t) :=
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦
      (((measurable_of_finite boolSign).comp (measurable_pi_apply t)).const_mul 2).add
        ((measurable_of_finite boolSign).comp (measurable_pi_apply (t - 1))))
  refine MemLp.of_bound hmeas.aestronglyMeasurable 3 (ae_of_all _ fun ω ↦ ?_)
  rw [show ‖ma1Witness t ω‖ = |2 * rademacherSign t ω + rademacherSign (t - 1) ω| by
    simp [ma1Witness, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]]
  cases h1 : ω t <;> cases h2 : ω (t - 1) <;> norm_num [rademacherSign, boolSign, h1, h2]

private lemma integral_ma1Witness_coord (t s : ℤ) :
    ∫ ω, ma1Witness t ω 0 * ma1Witness s ω 0 ∂rademacherPiMeasure =
      4 * (if t = s then (1 : ℝ) else 0) + 2 * (if t = s - 1 then (1 : ℝ) else 0) +
        2 * (if t - 1 = s then (1 : ℝ) else 0) + (if t - 1 = s - 1 then (1 : ℝ) else 0) := by
  have hint (a b : ℤ) :
      Integrable (fun ω ↦ rademacherSign a ω * rademacherSign b ω) rademacherPiMeasure :=
    (memLp_rademacherSign a).integrable_mul (memLp_rademacherSign b)
  let f1 := fun ω ↦ 4 * (rademacherSign t ω * rademacherSign s ω)
  let f2 := fun ω ↦ 2 * (rademacherSign t ω * rademacherSign (s - 1) ω)
  let f3 := fun ω ↦ 2 * (rademacherSign (t - 1) ω * rademacherSign s ω)
  let f4 := fun ω ↦ rademacherSign (t - 1) ω * rademacherSign (s - 1) ω
  have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) rademacherPiMeasure :=
    ((hint t s).const_mul 4).add ((hint t (s - 1)).const_mul 2)
  have h123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) rademacherPiMeasure :=
    h12.add ((hint (t - 1) s).const_mul 2)
  have hexp (ω : ℤ → Bool) : ma1Witness t ω 0 * ma1Witness s ω 0 = f1 ω + f2 ω + f3 ω + f4 ω := by
    change (2 * rademacherSign t ω + rademacherSign (t - 1) ω) *
        (2 * rademacherSign s ω + rademacherSign (s - 1) ω) = _
    dsimp only [f1, f2, f3, f4]; ring
  simp_rw [hexp]
  rw [integral_add h123 (hint (t - 1) (s - 1)), integral_add h12 ((hint (t - 1) s).const_mul 2),
    integral_add ((hint t s).const_mul 4) ((hint t (s - 1)).const_mul 2)]
  simp only [integral_const_mul, integral_rademacherSign_mul]

private lemma isPurelyNonDeterministic_ma1Witness :
    IsPurelyNonDeterministic rademacherPiMeasure ma1Witness := by
  let ξ (r : ℤ) : Lp ℝ 2 rademacherPiMeasure := (memLp_rademacherSign r).toLp (rademacherSign r)
  have hinner_ξ (r m : ℤ) : ⟪ξ r, ξ m⟫_ℝ = if r = m then 1 else 0 := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp (memLp_rademacherSign r),
        MemLp.coeFn_toLp (memLp_rademacherSign m)] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]), integral_rademacherSign_mul]
  let M (t : ℤ) : Submodule ℝ (Lp ℝ 2 rademacherPiMeasure) :=
    (Submodule.span ℝ {g | ∃ r ≤ t, g = ξ r}).topologicalClosure
  let M_all : Submodule ℝ (Lp ℝ 2 rademacherPiMeasure) :=
    (Submodule.span ℝ (Set.range ξ)).topologicalClosure
  have hH_le_M (t : ℤ) : closedLinearPast rademacherPiMeasure ma1Witness t ≤ M t := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun f ⟨s, hst, _, hf⟩ ↦ ?_)
    have hf_eq : f = (2 : ℝ) • ξ s + ξ (s - 1) := Lp.ext <| by
      filter_upwards [hf, Lp.coeFn_add ((2 : ℝ) • ξ s) (ξ (s - 1)), Lp.coeFn_smul (2 : ℝ) (ξ s),
        MemLp.coeFn_toLp (memLp_rademacherSign s),
        MemLp.coeFn_toLp (memLp_rademacherSign (s - 1))] with ω h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; rfl
    rw [hf_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ 2 (Submodule.subset_span ⟨s, hst, rfl⟩))
      (Submodule.subset_span ⟨s - 1, by omega, rfl⟩)
  have hM_orth (m : ℤ) : M (m - 1) ≤ (ℝ ∙ ξ m)ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ ⟨r, hrm, hr⟩ ↦ by
      rw [hr, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        hinner_ξ r m, ite_eq_right_iff.mpr (by omega)]) (Submodule.isClosed_orthogonal _)
  rw [isPurelyNonDeterministic_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_iInf] at hf
  have hf_orth_all : M_all ≤ (ℝ ∙ f)ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦ by
      rw [← hm, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (hM_orth m (hH_le_M (m - 1) (hf (m - 1))))) (Submodule.isClosed_orthogonal _)
  have hM_le_all : M 0 ≤ M_all :=
    Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨r, _, h⟩ ↦ ⟨r, h.symm⟩)
  exact inner_self_eq_zero.mp <| Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (hf_orth_all (hM_le_all (hH_le_M 0 (hf 0))))

/-- **Joint non-vacuity witness**: there exists a nontrivial probability space and a stationary,
centered, purely non-deterministic forecast-residual process (the $\mathrm{MA}(1)$ process
$q_t = 2\xi_t + \xi_{t-1}$ driven by i.i.d. fair Rademacher signs) with $\Gamma(0) = [5]$,
$\Gamma(1) = [2]$, nonzero lag-one projection $\Phi = [2/5]$, and $0 < \rho(\Phi) < 1$. -/
theorem exists_nontrivial_isStationaryForecastResidual_nonzero_projection :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (q : ℤ → Ω → EuclideanSpace ℝ (Fin 1)),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ IsStationaryForecastResidual μ q ∧
        lagCovMatrix μ q 0 = !![5] ∧ lagCovMatrix μ q 1 = !![2] ∧
        lagOneProjection μ q = !![(2 : ℝ) / 5] ∧ lagOneProjection μ q ≠ 0 ∧
        0 < spectralRadius ℂ ((lagOneProjection μ q).map Complex.ofReal) ∧
        spectralRadius ℂ ((lagOneProjection μ q).map Complex.ofReal) < 1 ∧
        (lagOneProjection μ q).IsSchurStable := by
  let : IsProbabilityMeasure rademacherPiMeasure := isProbabilityMeasure_rademacherPiMeasure
  let Φ : Matrix (Fin 1) (Fin 1) ℝ := lagOneProjection rademacherPiMeasure ma1Witness
  have hΓ0 : lagCovMatrix rademacherPiMeasure ma1Witness 0 = !![5] := by
    ext i j; fin_cases i; fin_cases j
    change ∫ ω, ma1Witness 0 ω 0 * ma1Witness 0 ω 0 ∂rademacherPiMeasure = 5
    rw [integral_ma1Witness_coord]; norm_num
  have hΓ1 : lagCovMatrix rademacherPiMeasure ma1Witness 1 = !![2] := by
    ext i j; fin_cases i; fin_cases j
    change ∫ ω, ma1Witness 1 ω 0 * ma1Witness 0 ω 0 ∂rademacherPiMeasure = 2
    rw [integral_ma1Witness_coord]; norm_num
  have hstat : IsStationaryForecastResidual rademacherPiMeasure ma1Witness := by
    refine ⟨memLp_ma1Witness, fun t ↦ ?_, fun t s ↦ ?_, ?_, isPurelyNonDeterministic_ma1Witness⟩
    · apply integral_eq_zero_of_forall_integral_inner_eq_zero (𝕜 := ℝ) (ma1Witness t)
        ((memLp_ma1Witness t).integrable one_le_two)
      intro v
      have hinner (ω : ℤ → Bool) : ⟪v, ma1Witness t ω⟫_ℝ =
          (2 * v 0) * rademacherSign t ω + v 0 * rademacherSign (t - 1) ω := by
        rw [inner_eq_dotProduct_ofLp, dotProduct, Fin.sum_univ_one]
        change v 0 * (2 * rademacherSign t ω + rademacherSign (t - 1) ω) = _; ring
      simp_rw [hinner]
      rw [integral_add (((memLp_rademacherSign t).integrable one_le_two).const_mul _)
          (((memLp_rademacherSign (t - 1)).integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul,
        show ∫ ω, rademacherSign t ω ∂rademacherPiMeasure =
          ∫ ω, boolSign (ω t) ∂rademacherPiMeasure from rfl,
        show ∫ ω, rademacherSign (t - 1) ω ∂rademacherPiMeasure =
          ∫ ω, boolSign (ω (t - 1)) ∂rademacherPiMeasure from rfl,
        integral_rademacher_eval, integral_rademacher_eval]
      norm_num [boolSign]
    · ext i j; fin_cases i; fin_cases j
      change ∫ ω, ma1Witness t ω 0 * ma1Witness s ω 0 ∂rademacherPiMeasure =
        ∫ ω, ma1Witness (t - s) ω 0 * ma1Witness 0 ω 0 ∂rademacherPiMeasure
      rw [integral_ma1Witness_coord, integral_ma1Witness_coord]
      simp only [show (t = s) ↔ (t - s = 0) by omega,
        show (t = s - 1) ↔ (t - s = 0 - 1) by omega,
        show (t - 1 = s) ↔ (t - s - 1 = 0) by omega,
        show (t - 1 = s - 1) ↔ (t - s - 1 = 0 - 1) by omega]
    · rw [hΓ0, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
      have hx0 : x 0 ≠ 0 := by intro h; apply hx; ext i; rw [Fin.eq_zero i]; exact h
      have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      have hval : star x ⬝ᵥ (!![(5 : ℝ)] *ᵥ x) = 5 * x 0 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, sq]; ring
      rw [hval]; linarith
  have hΦ : Φ = !![(2 : ℝ) / 5] := by
    have hmul : Φ * !![(5 : ℝ)] = !![(2 : ℝ)] := by
      rw [← hΓ0, ← hΓ1]; exact hstat.lagOneProjection_mul_lagCovMatrix_zero
    ext i j; fin_cases i; fin_cases j; change Φ 0 0 = 2 / 5
    have h00 := congrFun (congrFun hmul 0) 0; simp [Matrix.mul_apply] at h00; linarith
  have hΦ_ne : Φ ≠ 0 := fun hzero ↦ by
    rw [hΦ] at hzero; have h00 := congrFun (congrFun hzero 0) 0; norm_num at h00
  have hρ_pos : 0 < spectralRadius ℂ (Φ.map Complex.ofReal) := by
    have hmem : (((2 : ℝ) / 5 : ℂ)) ∈ spectrum ℂ (Φ.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), by
          ext i; fin_cases i; simp [hΦ, Matrix.mulVec, dotProduct]⟩
    have hle : (‖(((2 : ℝ) / 5 : ℂ))‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (Φ.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ _) ↦ (‖k‖₊ : ℝ≥0∞)) _ hmem
    exact (by norm_num : (0 : ℝ≥0∞) < (‖(((2 : ℝ) / 5 : ℂ))‖₊ : ℝ≥0∞)).trans_le hle
  refine ⟨ℤ → Bool, inferInstance, rademacherPiMeasure, ma1Witness,
    ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩,
    isProbabilityMeasure_rademacherPiMeasure, hstat, hΓ0, hΓ1, hΦ, hΦ_ne, hρ_pos,
    hstat.spectralRadius_lagOneProjection_lt_one, hstat.isSchurStable_lagOneProjection⟩

end NonVacuityWitness

end Papers.arxiv_2609_25545
