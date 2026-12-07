module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
public import Papers.arxiv_2603_09076.GramianIdentifiability
public import Papers.arxiv_2603_09076.LeftInvertibility
public import Papers.arxiv_2603_09076.ObservabilityMap
public import Papers.arxiv_2603_09076.PDESolvability
public import Papers.arxiv_2603_09076.VariationalImmersion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local Identifiability of PEBO Regressors and Joint Non-Vacuity

Assembles Proposition 4 (`prop:id`, Section 4.3 of `arXiv:2603.09076` (v2)) under standard Lean
axioms, localized to local flows `IsFlowOn`, combining generic injectivity and variational generic
immersion (`ℰ_u = ℰ_v ∪ ℰ`), existence of the least-squares left inverse on bounded nonempty state
regions, local identifiability for any `C¹`-extended left inverse via `peboExtGramian` over
`[t₁, T]` with `tStar < t₁ < T` and `0 ≤ t₀ ≤ t₁` (lifted to `[t₀, T]` via Appendix Lemma 2), and
the constructive least-squares variant via `peboGramian`. Also constructs a concrete two-dimensional
nonlinear witness jointly inhabiting all hypotheses and conclusions of Propositions 1–4.

## Main declarations

- `prop4_step1_variational_immersion`: generic immersion of `realPeboTransform` on `𝒳 × [tStar, ∞)`
  outside a zero-Lebesgue-measure set `ℰ_v ⊂ ℂ^{n+1}` under Assumption 4 and a local `C²` flow
  `IsFlowOn f X 𝒳 J` (`[0, ∞) ⊆ J`); the `ContDiff ℝ 2 H` regularity requirement is sharp by
  `prop4_step1_variational_immersion_C1_counterexample` in `ImmersionCounterexample.lean`.
- `prop4_step1_injectiveImmersion`: combined generic injectivity on `S ⊆ U` and immersion on
  open `𝒳 ⊆ U` outside `ℰ_u = ℰ_v ∪ ℰ` of zero Lebesgue measure under `IsFlowOn f X U J`.
- `exists_leastSquaresLeftInverse`: existence of a least-squares left inverse `φL` whenever
  `closure 𝒳` is compact and `𝒳` is nonempty.
- `prop4_local_identifiability`: Proposition 4 (`prop:id`) of `arXiv:2603.09076` (v2) yielding
  local identifiability of the PEBO regressor over `[t₁, T]` and `[t₀, T]` for any `C¹`-extended
  left inverse `φL` whose extended Gramian `peboExtGramian` on `[t₁, T]` is nonsingular, under
  `IsFlowOn f X 𝒳 J`.
- `prop4_local_identifiability_leastSquares`: constructive least-squares Proposition 4 under
  Assumption 4, backward distinguishability on `closure 𝒳`, and `IsFlowOn f X U J`
  (`closure 𝒳 ⊆ U`), using `peboGramian`.
- `pebo_joint_nonvacuity_nonlinear`: concrete nonlinear two-dimensional witness with nonzero
  equilibrium jointly satisfying all hypotheses and conclusions of Propositions 1–4 (including both
  `prop4_local_identifiability` and `prop4_local_identifiability_leastSquares`), with Gramian
  invertibility verified via a Vandermonde exponential-independence argument.

## Source correspondence

Corresponds to Section 4.3 (`prop:id`, Eqs. (18)–(20)) of `arXiv:2603.09076` (v2).

## Formalization notes

The `ContDiff ℝ 2 H` hypothesis in `prop4_step1_variational_immersion`,
`prop4_step1_injectiveImmersion`, and `prop4_local_identifiability_leastSquares` is strictly
necessary: `prop4_step1_variational_immersion_C1_counterexample` in `ImmersionCounterexample.lean`
refutes the literal `ContDiff ℝ 1 H` version on a positive-Lebesgue-measure set of eigenvalues.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory Set Filter Topology
open scoped Interval InnerProductSpace Matrix

/-! ### Part 1: Generic Immersion, Injective Immersion, and Least-Squares Left Inverse -/

section Proposition4Step1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n p : ℕ}

/-- **Proposition 4 (Step 1a — Generic Variational Immersion)**: under Assumption 4
(`IsInfinitesimallyDistinguishable h X 𝒳 tStar`), Condition 1 (`IsDiffeoOutput H`), `C²`
regularity (sharp for `H` by `prop4_step1_variational_immersion_C1_counterexample` in
`ImmersionCounterexample.lean`), a local flow `IsFlowOn f X 𝒳 J` on open `𝒳` and open convex `J`
with `[0, ∞) ⊆ J`, and `finrank ℝ E ≤ n`, there exists a zero-Lebesgue-measure set
`ℰ_v ⊂ ℂ^{n+1}` such that for every `lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v`, `t ≥ tStar`, and
`x ∈ 𝒳`, the spatial Jacobian `fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x` is
injective. -/
theorem prop4_step1_variational_immersion
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 2 h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hH_diffeo : IsDiffeoOutput H)
    (hid : IsInfinitesimallyDistinguishable h X 𝒳 tStar) :
    ∃ ℰ_v : Set (Fin (n + 1) → ℂ), volume ℰ_v = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v, ∀ t ≥ tStar, ∀ x ∈ 𝒳,
        Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x) := by
  obtain ⟨ℰ_v, hℰ_v, himm⟩ := variational_realPeboTransform_immersion_of_set hdim
    (𝒳 ×ˢ Set.Ici tStar) (fun q hq ↦ lt_of_lt_of_le htStar hq.2) hf hh hH
    h𝒳_open hJ_open hJ_conv (hJ_nonneg le_rfl) hX
    (Set.prod_mono Subset.rfl fun _ ht ↦ hJ_nonneg (le_trans htStar.le ht)) hH_diffeo
    (fun q hq δx h0 ↦
      (isInfinitesimallyDistinguishable_iff_eq_zero.mp hid) q.2 hq.2 q.1 hq.1 δx fun s hs ↦
        have hqt : tStar ≤ q.2 := hq.2
        h0 s ⟨by linarith [hqt, hs.1], hs.2⟩)
  exact ⟨ℰ_v, hℰ_v, fun lam hlam t ht x hx ↦ himm lam hlam (x, t) ⟨hx, ht⟩⟩

/-- **Proposition 4 (Step 1b — Combined Generic Injective Immersion)**: combining finite-horizon
generic injectivity on `S ⊆ U` (exceptional set `ℰ`, allowing non-open `S` such as `closure 𝒳`) and
generic variational immersion on open `𝒳 ⊆ U` (exceptional set `ℰ_v`, where `ContDiff ℝ 2 H` is
sharp by `prop4_step1_variational_immersion_C1_counterexample` in `ImmersionCounterexample.lean`)
for a local flow `IsFlowOn f X U J` (`[0, ∞) ⊆ J`) yields a single zero-Lebesgue-measure set
`ℰ_u = ℰ_v ∪ ℰ` outside which `realPeboTransform` is simultaneously injective on `S` and an
immersion at every `x ∈ 𝒳` for all `t ≥ tStar`. -/
theorem prop4_step1_injectiveImmersion
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {S 𝒳 U : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 2 h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hSU : S ⊆ U) (h𝒳_open : IsOpen 𝒳) (h𝒳U : 𝒳 ⊆ U)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J)
    (hX : IsFlowOn f X U J)
    (hbd : IsBackwardDistinguishable h X S tStar)
    (hid : IsInfinitesimallyDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ_u : Set (Fin (n + 1) → ℂ), volume ℰ_u = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_u, ∀ t ≥ tStar,
        Set.InjOn (fun y ↦ realPeboTransform lam h H X y t) S ∧
        ∀ x ∈ 𝒳, Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x) := by
  have hH_inj : ∀ s ≥ (0 : ℝ), Function.Injective (fun y ↦ H y s) :=
    fun _ hs ↦ hH_diffeo.injective hs
  obtain ⟨ℰ, hℰ, hinj⟩ := realPeboTransform_injective_of_set hdim S (Set.Ici tStar)
    (fun _ ht ↦ lt_of_lt_of_le htStar ht) (hf.of_le (by norm_num)) (hh.of_le (by norm_num))
    (hH.of_le (by norm_num)) hU_open hJ_open hJ_conv (hJ_nonneg le_rfl) hX hSU
    (fun _ ht ↦ hJ_nonneg (le_trans htStar.le ht)) hH_inj
    (fun t ht xₐ hxₐ x_b hx_b heq ↦
      backwardDistinguishable_altOutput hbd hH_inj t ht xₐ hxₐ x_b hx_b fun s hs ↦ by
        have h1 := heq s ⟨(sub_nonneg.mpr ht).trans hs.1, hs.2⟩
        rw [outputEvolution_apply, outputEvolution_apply] at h1
        rw [altOutputEvolution_apply, altOutputEvolution_apply, h1])
  obtain ⟨ℰ_v, hℰ_v, himm⟩ :=
    prop4_step1_variational_immersion hdim htStar hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg
      (hX.mono h𝒳U Subset.rfl) hH_diffeo hid
  refine ⟨ℰ_v ∪ ℰ, measure_union_null hℰ_v hℰ, fun lam hlam t ht ↦ ⟨?_, ?_⟩⟩
  · exact hinj lam ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inr hmem)⟩ t ht
  · exact himm lam ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inl hmem)⟩ t ht

/-- **Existence of a Least-Squares Left Inverse**: whenever `closure 𝒳` is compact, `𝒳` is
nonempty, and `φ` is jointly continuous, the least-squares problem
`argmin_{x ∈ cl(𝒳)} ‖z - φ(x, t)‖²` admits a global minimizer `φL(z, t)` for all `z` and `t`. -/
theorem exists_leastSquaresLeftInverse
    {E' Z : Type*} [TopologicalSpace E'] [NormedAddCommGroup Z]
    {φ : E' → ℝ → Z} {𝒳 : Set E'} {I : Set ℝ}
    (h𝒳_cpt : IsCompact (closure 𝒳)) (h𝒳_ne : 𝒳.Nonempty)
    (hφ : Continuous (fun q : E' × ℝ ↦ φ q.1 q.2)) :
    ∃ φL : Z → ℝ → E', IsLeastSquaresLeftInverse φ φL 𝒳 I := by
  have hex : ∀ z : Z, ∀ t : ℝ, ∃ x ∈ closure 𝒳,
      ∀ y ∈ closure 𝒳, ‖z - φ x t‖ ^ 2 ≤ ‖z - φ y t‖ ^ 2 := by
    intro z t
    have hcont : Continuous (fun y : E' ↦ ‖z - φ y t‖ ^ 2) :=
      ((continuous_const.sub (hφ.comp (continuous_id.prodMk continuous_const))).norm).pow 2
    obtain ⟨x, hx_mem, hx_min⟩ :=
      h𝒳_cpt.exists_isMinOn (h𝒳_ne.mono subset_closure) hcont.continuousOn
    exact ⟨x, hx_mem, fun y hy ↦ isMinOn_iff.mp hx_min y hy⟩
  choose φL hφL using hex
  exact ⟨φL, isLeastSquaresLeftInverse_iff.mpr fun t _ z ↦ hφL z t⟩

end Proposition4Step1

/-! ### Part 2: Proposition 4 (`prop:id`) and Constructive Least-Squares Variant -/

section Proposition4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n p : ℕ}

/-- **Proposition 4 (`prop:id`, Local Identifiability of the PEBO Regressor)**:
Under `C¹` regularity, `finrank ℝ E ≤ n`, a local flow `IsFlowOn f X 𝒳 J` on open `𝒳` (containing
`x₀`) and open convex `J` with `[0, ∞) ⊆ J`, forward boundedness in `𝒳` (Assumption 1), backward
distinguishability on `𝒳` over `[0, tStar]` (Assumption 2), and Condition 1 (`IsDiffeoOutput H`),
there exists a zero-Lebesgue-measure set `ℰ_u ⊂ ℂ^{n+1}` such that for every
`lam ∈ openLeftHalfPlane (n + 1) \ ℰ_u`:
1. `realPeboTransform lam h H X (·, τ)` is injective on `𝒳` for all `τ ≥ tStar`; and
2. for every `t₀ ≥ 0`, `t₁ > tStar` with `t₀ ≤ t₁ < T`, every dynamic extension `ζ` from `t₀`
   along `X(x₀, 0; ·)`, every left inverse `φL` on `𝒳 × [t₁, T]` admitting a `C¹` extension to an
   open neighborhood `U` of `{(φ(X(x₀, 0; τ), τ), τ) | τ ∈ [t₁, T]}`, nonsingularity of
   `peboExtGramian h φ φL (fun τ ↦ X x₀ 0 τ) t₁ T` implies local identifiability of
   `peboRegressor h φL ζ` at `φ(X(x₀, 0; t₀), t₀) - ζ(t₀)` over both `[t₁, T]` and `[t₀, T]`. -/
theorem prop4_local_identifiability
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hx₀ : x₀ ∈ 𝒳)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J)
    (hX : IsFlowOn f X 𝒳 J)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ_u : Set (Fin (n + 1) → ℂ), volume ℰ_u = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_u,
        let φ := realPeboTransform lam h H X
        let β := realPeboBeta lam H
        (∀ τ ≥ tStar, Set.InjOn (fun y ↦ φ y τ) 𝒳) ∧
        ∀ t₀ t₁ T : ℝ, 0 ≤ t₀ → tStar < t₁ → t₀ ≤ t₁ → t₁ < T →
          ∀ ζ : ℝ → EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2),
            IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀ →
            ∀ φL : EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2) → ℝ → E,
              IsLeftInverseOn φ φL 𝒳 (Set.Icc t₁ T) →
              ∀ U : Set (EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2) × ℝ),
                IsOpen U →
                (∀ τ ∈ Set.Icc t₁ T, (φ (X x₀ 0 τ) τ, τ) ∈ U) →
                ContDiffOn ℝ 1
                  (fun q : EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2) × ℝ ↦ φL q.1 q.2)
                  U →
                Function.Injective (peboExtGramian h φ φL (fun τ ↦ X x₀ 0 τ) t₁ T) →
                IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ (X x₀ 0 t₀) t₀ - ζ t₀)
                  (Set.Icc t₁ T) ∧
                IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ (X x₀ 0 t₀) t₀ - ζ t₀)
                  (Set.Icc t₀ T) := by
  have h0J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  obtain ⟨ℰ_u, hℰ_u, hinj⟩ :=
    prop2_realPeboTransform_injective hdim htStar hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg hX
      hbd hH_diffeo
  refine ⟨ℰ_u, hℰ_u, fun lam hlam ↦ ?_⟩
  dsimp only
  refine ⟨hinj lam hlam, fun t₀ t₁ T ht₀ _htStar1 ht₀₁ ht₁T ζ hζ φL hφL U hU_open hU_sub
      hφL_cd hW ↦ ?_⟩
  let φ := realPeboTransform lam h H X
  let β := realPeboBeta lam H
  have hφ_pde : SolvesPeboPDE f h β φ 𝒳 :=
    realPeboTransform_solvesPeboPDE (𝒳 := 𝒳) hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg hX lam
  have hx_mem_all : ∀ τ ≥ (0 : ℝ), X x₀ 0 τ ∈ 𝒳 := (isForwardBoundedIn_iff.mp hfb).2
  have hfol_all : ∀ τ ≥ t₀, φ (X x₀ 0 τ) τ = ζ τ + (φ (X x₀ 0 t₀) t₀ - ζ t₀) :=
    invariant_foliation_from hφ_pde ht₀ (fun τ hτ ↦ hx_mem_all τ (le_trans ht₀ hτ))
      (fun τ hτ ↦ hX.hasDerivAt hx₀ h0J (hJ_nonneg (le_trans ht₀ hτ))) hζ
  have hζ_cont : ContinuousOn ζ (Set.Icc t₁ T) := fun τ hτ ↦
    ((isDynamicExtensionFrom_iff.mp hζ) τ (le_trans ht₀₁ hτ.1)).continuousAt.continuousWithinAt
  have hφL_inv : ∀ τ ∈ Set.Icc t₁ T, φL (φ (X x₀ 0 τ) τ) τ = X x₀ 0 τ := fun τ hτ ↦
    (isLeftInverseOn_iff.mp hφL) τ hτ (X x₀ 0 τ) (hx_mem_all τ (le_trans ht₀ (le_trans ht₀₁ hτ.1)))
  have hX_cont : ContinuousOn (fun τ ↦ X x₀ 0 τ) (Set.Icc t₁ T) :=
    (hX.continuousOn_time hx₀ h0J).mono fun _ hτ ↦ hJ_nonneg (le_trans ht₀ (le_trans ht₀₁ hτ.1))
  have hloc : IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ (X x₀ 0 t₀) t₀ - ζ t₀)
      (Set.Icc t₁ T) :=
    locallyIdentifiable_of_contDiffOn_leftInverse hh ht₁T hX_cont hζ_cont
      (fun τ hτ ↦ hfol_all τ (le_trans ht₀₁ hτ.1)) hU_open hU_sub hφL_cd hφL_inv hW
  exact ⟨hloc, hloc.mono_interval (Icc_subset_Icc_left ht₀₁)⟩

/-- **Proposition 4 (Constructive Least-Squares Variant)**: under `C²` regularity (sharp for `H`
by `prop4_step1_variational_immersion_C1_counterexample` in `ImmersionCounterexample.lean`),
`finrank ℝ E ≤ n`, a local flow `IsFlowOn f X U J` on open `U ⊇ closure 𝒳` and open convex `J`
with `[0, ∞) ⊆ J`, forward boundedness in an open bounded domain `𝒳` (Assumption 1, `x₀ ∈ 𝒳`),
backward distinguishability on `closure 𝒳` over `[0, tStar]` (Assumption 2), infinitesimal
distinguishability on `𝒳` over `[0, tStar]` (Assumption 4), and Condition 1 (`IsDiffeoOutput H`),
there exists a zero-Lebesgue-measure set `ℰ_u ⊂ ℂ^{n+1}` such that for every
`lam ∈ openLeftHalfPlane (n + 1) \ ℰ_u`:
1. `realPeboTransform lam h H X (·, τ)` is injective on `closure 𝒳` and an immersion on `𝒳` for
   all `τ ≥ tStar`; and
2. for every `tStar ≤ t₁ < T`, every least-squares left inverse `φL` on `[t₁, T]`, and every
   dynamic extension `ζ` along the trajectory `X(x₀, 0; ·)`, nonsingularity of the Moore–Penrose
   Gramian `peboGramian` over `[t₁, T]` implies local identifiability of `peboRegressor h φL ζ` at
   `φ(x₀, 0) - ζ(0)` over both `[t₁, T]` and `[0, T]`. -/
theorem prop4_local_identifiability_leastSquares
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 U : Set E} {x₀ : E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 2 h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (h𝒳_cl : closure 𝒳 ⊆ U)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J)
    (hX : IsFlowOn f X U J)
    (h𝒳_open : IsOpen 𝒳) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hbd : IsBackwardDistinguishable h X (closure 𝒳) tStar)
    (hid : IsInfinitesimallyDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ_u : Set (Fin (n + 1) → ℂ), volume ℰ_u = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_u,
        let φ := realPeboTransform lam h H X
        let β := realPeboBeta lam H
        (∀ τ ≥ tStar, Set.InjOn (fun y ↦ φ y τ) (closure 𝒳) ∧
          ∀ x ∈ 𝒳, Function.Injective (fderiv ℝ (fun y ↦ φ y τ) x)) ∧
        ∀ t₁ T : ℝ, tStar ≤ t₁ → t₁ < T →
          ∀ φL : EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2) → ℝ → E,
            IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc t₁ T) →
            ∀ ζ : ℝ → EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2),
              IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ →
              Function.Injective
                (peboGramian h (fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y)
                  (fun τ ↦ X x₀ 0 τ) t₁ T) →
              IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ x₀ 0 - ζ 0) (Set.Icc t₁ T) ∧
              IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ x₀ 0 - ζ 0) (Set.Icc 0 T) := by
  have h𝒳U : 𝒳 ⊆ U := subset_trans subset_closure h𝒳_cl
  have h0J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  obtain ⟨ℰ_u, hℰ_u, hstep1⟩ := prop4_step1_injectiveImmersion hdim htStar hf hh hH
    hU_open h𝒳_cl h𝒳_open h𝒳U hJ_open hJ_conv hJ_nonneg hX hbd hid hH_diffeo
  refine ⟨ℰ_u, hℰ_u, fun lam hlam ↦ ?_⟩
  dsimp only
  refine ⟨hstep1 lam hlam, fun t₁ T ht₁ ht₁T φL hφL ζ hζ hW ↦ ?_⟩
  let φ := realPeboTransform lam h H X
  let β := realPeboBeta lam H
  have hφ_cd : ContDiffOn ℝ 2 (fun q : E × ℝ ↦ φ q.1 q.2) (U ×ˢ J) :=
    realPeboTransform_contDiff (k := 1) hf hh hH hU_open hJ_open hJ_conv h0J hX lam
  have hf1 : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2) := hf.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) :=
    hH.of_le (by norm_num)
  have hφ_pde : SolvesPeboPDE f h β φ 𝒳 :=
    realPeboTransform_solvesPeboPDE (𝒳 := 𝒳) hf1 hh1 hH1 h𝒳_open hJ_open hJ_conv hJ_nonneg
      (hX.mono h𝒳U Subset.rfl) lam
  have hx_mem_all : ∀ τ ≥ (0 : ℝ), X x₀ 0 τ ∈ 𝒳 := (isForwardBoundedIn_iff.mp hfb).2
  have hfol_all : ∀ τ ≥ (0 : ℝ), φ (X x₀ 0 τ) τ = ζ τ + (φ x₀ 0 - ζ 0) := by
    have hinv := invariant_foliation hφ_pde hx_mem_all
      (fun τ hτ ↦ hX.hasDerivAt (h𝒳U hx₀) h0J (hJ_nonneg hτ)) hζ
    simpa [hX.init (h𝒳U hx₀) h0J] using hinv
  have hmem_Icc : ∀ τ ∈ Set.Icc t₁ T, X x₀ 0 τ ∈ 𝒳 := fun τ hτ ↦
    hx_mem_all τ (by linarith [htStar, ht₁, hτ.1])
  have hIccJ : Set.Icc t₁ T ⊆ J := fun _ hτ ↦
    hJ_nonneg (le_trans htStar.le (le_trans ht₁ hτ.1))
  have hζ_cont : ContinuousOn ζ (Set.Icc t₁ T) := fun τ hτ ↦
    ((isDynamicExtension_iff.mp hζ) τ
      (by linarith [htStar, ht₁, hτ.1])).continuousAt.continuousWithinAt
  have hloc : IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ x₀ 0 - ζ 0) (Set.Icc t₁ T) :=
    locallyIdentifiable_of_peboGramian_injective h𝒳_open h𝒳_bdd.isCompact_closure
      hU_open h𝒳_cl hJ_open hIccJ hφ_cd hh1 ht₁T
      ((hX.continuousOn_time (h𝒳U hx₀) h0J).mono hIccJ) hmem_Icc hζ_cont
      (fun τ hτ ↦ hfol_all τ (by linarith [htStar, ht₁, hτ.1]))
      (fun τ hτ ↦ (hstep1 lam hlam τ (le_trans ht₁ hτ.1)).1)
      (fun τ hτ ↦ (hstep1 lam hlam τ (le_trans ht₁ hτ.1)).2 (X x₀ 0 τ) (hmem_Icc τ hτ))
      hφL hW
  exact ⟨hloc, hloc.mono_interval (Icc_subset_Icc_left (by linarith [htStar, ht₁]))⟩

end Proposition4

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Witness (Propositions 1–4) -/

section JointNonVacuity

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Z23 := EuclideanSpace ℝ ((Fin 2 × Fin 3) × Fin 2)

/-- Vandermonde linear independence of complex exponentials on a nonempty open interval:
if `∑ k, d k * exp (μ k * τ) = 0` on `(a, b)` with `a < b` and pairwise distinct exponents `μ`,
then all coefficients `d k` vanish. -/
private lemma exp_linear_comb_eq_zero_imp {N : ℕ} {μ d : Fin N → ℂ} {a b : ℝ} (hab : a < b)
    (hμ : Function.Injective μ)
    (hzero : ∀ τ ∈ Set.Ioo a b, ∑ k : Fin N, d k * Complex.exp (μ k * (τ : ℂ)) = 0) :
    ∀ k : Fin N, d k = 0 := by
  let g : ℕ → ℝ → ℂ := fun r τ ↦ ∑ k : Fin N, d k * (μ k) ^ r * Complex.exp (μ k * (τ : ℂ))
  have hderiv : ∀ r : ℕ, ∀ τ : ℝ, HasDerivAt (g r) (g (r + 1) τ) τ := fun r τ ↦ by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun t : ℝ ↦ d k * (μ k) ^ r * Complex.exp (μ k * (t : ℂ)))
          (d k * (μ k) ^ (r + 1) * Complex.exp (μ k * (τ : ℂ))) τ := fun k _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ μ k * (t : ℂ)) (μ k) τ := by
        simpa [mul_one] using ((hasDerivAt_id τ).ofReal_comp).const_mul (μ k)
      refine ((harg.cexp).const_mul (d k * (μ k) ^ r)).congr_deriv ?_
      rw [pow_succ]; ring
    simpa [g] using HasDerivAt.fun_sum hterm
  have hg_zero : ∀ r, ∀ τ ∈ Set.Ioo a b, g r τ = 0 := by
    intro r; induction r with
    | zero => intro τ hτ; simpa [g] using hzero τ hτ
    | succ r ih =>
      intro τ hτ
      have hev : g r =ᶠ[𝓝 τ] fun _ ↦ (0 : ℂ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) ih
      rw [← (hderiv r τ).deriv, hev.deriv_eq, deriv_const]
  let τ₀ : ℝ := (a + b) / 2
  have hτ₀ : τ₀ ∈ Set.Ioo a b := ⟨by dsimp [τ₀]; linarith, by dsimp [τ₀]; linarith⟩
  let w : Fin N → ℂ := fun k ↦ d k * Complex.exp (μ k * (τ₀ : ℂ))
  have hmul : (Matrix.vandermonde μ)ᵀ *ᵥ w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, w]
    simpa [g, mul_left_comm, mul_comm, mul_assoc] using hg_zero r.1 τ₀ hτ₀
  have hunit : IsUnit ((Matrix.vandermonde μ)ᵀ).det :=
    isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hμ)
  have hw0 : w = 0 := by
    have hinv := congrArg (((Matrix.vandermonde μ)ᵀ)⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  intro k
  exact (mul_eq_zero.mp (congrFun hw0 k)).resolve_right (Complex.exp_ne_zero _)

/-- Real-part exponential-integral independence: if `∑ j, Re(c_j * ∫₀^τ exp(α_j s) ds) = 0` on
`[a, b]` (`a < b`) and the `2 m` complex numbers `α_j, star α_j` are pairwise distinct, then
`c_j = 0` for all `j`. -/
private lemma real_exp_integral_comb_eq_zero_imp {m : ℕ} {α c : Fin m → ℂ} {a b : ℝ} (hab : a < b)
    (hα_inj : Function.Injective α) (hα_conj : ∀ i j : Fin m, α i ≠ star (α j))
    (hzero : ∀ τ ∈ Set.Icc a b,
      ∑ j : Fin m, (c j * ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ))).re = 0) :
    ∀ j : Fin m, c j = 0 := by
  let F : ℝ → ℝ := fun τ ↦
    ∑ j : Fin m, (c j * ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ))).re
  have hF_deriv : ∀ τ : ℝ,
      HasDerivAt F (∑ j : Fin m, (c j * Complex.exp (α j * (τ : ℂ))).re) τ := fun τ ↦ by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun t : ℝ ↦ (c j * ∫ s in (0 : ℝ)..t, Complex.exp (α j * (s : ℂ))).re)
          (c j * Complex.exp (α j * (τ : ℂ))).re τ := fun j _ ↦ by
      have hcont : Continuous (fun s : ℝ ↦ Complex.exp (α j * (s : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 τ)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 τ)) hcont.continuousAt
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hint.const_mul (c j))
    simpa [F] using HasDerivAt.fun_sum hterm
  have hre_zero : ∀ τ ∈ Set.Ioo a b,
      ∑ j : Fin m, (c j * Complex.exp (α j * (τ : ℂ))).re = 0 := fun τ hτ ↦ by
    have hev : F =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun t ht ↦ hzero t ⟨ht.1.le, ht.2.le⟩
    rw [← (hF_deriv τ).deriv, hev.deriv_eq, deriv_const]
  let μ : Fin (m + m) → ℂ := fun k ↦
    if h : k.1 < m then α ⟨k.1, h⟩ else star (α ⟨k.1 - m, by omega⟩)
  let d : Fin (m + m) → ℂ := fun k ↦
    if h : k.1 < m then c ⟨k.1, h⟩ else star (c ⟨k.1 - m, by omega⟩)
  have hμ_inj : Function.Injective μ := by
    intro k₁ k₂ hEq; dsimp only [μ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Fin.ext (congrArg (fun a : Fin m ↦ a.1) (hα_inj hEq))
    · exact absurd hEq (hα_conj ⟨k₁.1, h1⟩ ⟨k₂.1 - m, by omega⟩)
    · exact absurd hEq.symm (hα_conj ⟨k₂.1, h2⟩ ⟨k₁.1 - m, by omega⟩)
    · have hsub := congrArg (fun a : Fin m ↦ a.1) (hα_inj (star_injective hEq))
      exact Fin.ext (by dsimp only at hsub; omega)
  have hsum_zero : ∀ τ ∈ Set.Ioo a b,
      ∑ k : Fin (m + m), d k * Complex.exp (μ k * (τ : ℂ)) = 0 := fun τ hτ ↦ by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    have hrewrite :
        ∑ j : Fin m, (d (Fin.castAdd m j) * Complex.exp (μ (Fin.castAdd m j) * (τ : ℂ)) +
          d (Fin.natAdd m j) * Complex.exp (μ (Fin.natAdd m j) * (τ : ℂ))) =
        ∑ j : Fin m, (c j * Complex.exp (α j * (τ : ℂ)) +
          starRingEnd ℂ (c j * Complex.exp (α j * (τ : ℂ)))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hnot : ¬ (m + j.1 < m) := by omega
        simp only [μ, d, Fin.val_castAdd, j.2, ↓reduceDIte, Fin.eta, Fin.val_natAdd, hnot,
          add_tsub_cancel_left]
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]; rfl
    rw [hrewrite]
    simp_rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Finset.mul_sum,
      ← Complex.ofReal_sum, hre_zero τ hτ, Complex.ofReal_zero, mul_zero]
  intro j
  simpa [d, j.2] using exp_linear_comb_eq_zero_imp hab hμ_inj hsum_zero (Fin.castAdd m j)

private def witnessF (x : E2) (_ : ℝ) : E2 :=
  WithLp.toLp 2 ![1 - x 0, -x 1 + (x 0) ^ 2]

private noncomputable def witnessX (x : E2) (t s : ℝ) : E2 :=
  WithLp.toLp 2
    ![1 + Real.exp (-(s - t)) * (x 0 - 1),
      Real.exp (-(s - t)) * x 1 + (1 - Real.exp (-(s - t))) +
        2 * (x 0 - 1) * (s - t) * Real.exp (-(s - t)) +
        (x 0 - 1) ^ 2 * (Real.exp (-(s - t)) - Real.exp (-2 * (s - t)))]

private def witnessHOut (x : E2) : E2 :=
  WithLp.toLp 2 ![x 0 + (x 0) ^ 3, x 1 + (x 0) ^ 3]

private def witnessX0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 1]

private def witnessOmegaGood : Set (Fin 3 → ℂ) :=
  {lam | ∀ j : Fin 3,
    (lam j).re ∈ Set.Ioo (-2 * (j.1 + 1 : ℝ)) (-2 * (j.1 + 1 : ℝ) + 1) ∧
    (lam j).im ∈ Set.Ioo (1 : ℝ) 2}

private lemma witnessF_contDiff : ContDiff ℝ 2 (fun q : E2 × ℝ ↦ witnessF q.1 q.2) := by
  have h0 : ContDiff ℝ 2 (fun q : E2 × ℝ ↦ q.1 0) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2))).comp contDiff_fst
  have h1 : ContDiff ℝ 2 (fun q : E2 × ℝ ↦ q.1 1) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2))).comp contDiff_fst
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.sub h0
  · exact h1.neg.add (h0.pow 2)

private lemma witnessHOut_contDiff : ContDiff ℝ 2 witnessHOut := by
  have h0 : ContDiff ℝ 2 (fun x : E2 ↦ x 0) :=
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2))
  have h1 : ContDiff ℝ 2 (fun x : E2 ↦ x 1) :=
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact h0.add (h0.pow 3)
  · exact h1.add (h0.pow 3)

private lemma expDecayOutput_contDiff (ρ : ℝ) :
    ContDiff ℝ 2 (fun q : E2 × ℝ ↦ expDecayOutput ρ q.1 q.2) := by
  have hEq : (fun q : E2 × ℝ ↦ expDecayOutput ρ q.1 q.2) = fun q ↦ Real.exp (-ρ * q.2) • q.1 :=
    funext fun q ↦ expDecayOutput_apply ρ q.1 q.2
  rw [hEq]
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul contDiff_fst

private lemma witnessX_isCompleteFlow : IsCompleteFlow witnessF witnessX := by
  rw [isCompleteFlow_iff]
  refine ⟨fun x t ↦ by ext i; fin_cases i <;> simp [witnessX], fun x t s ↦ ?_⟩
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hu : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
  have he1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - t))) (-Real.exp (-(s - t))) s := by
    simpa using hu.neg.exp
  have he2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (u - t)))
      (-2 * Real.exp (-2 * (s - t))) s := by
    simpa [mul_comm] using (by simpa using hu.const_mul (-2 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ -2 * (u - t)) (-2) s).exp
  have hd0 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-(u - t)) * (x 0 - 1))
      (witnessF (witnessX x t s) s 0) s := by
    refine ((he1.mul_const (x 0 - 1)).const_add 1).congr_deriv ?_
    simp only [witnessF, witnessX, Matrix.cons_val_zero, WithLp.ofLp_toLp]; ring
  have hd1 : HasDerivAt (fun u : ℝ ↦
      Real.exp (-(u - t)) * x 1 + (1 - Real.exp (-(u - t))) +
        2 * (x 0 - 1) * (u - t) * Real.exp (-(u - t)) +
        (x 0 - 1) ^ 2 * (Real.exp (-(u - t)) - Real.exp (-2 * (u - t))))
      (witnessF (witnessX x t s) s 1) s := by
    have htot := (((he1.mul_const (x 1)).add (he1.const_sub 1)).add
      ((hu.const_mul (2 * (x 0 - 1))).mul he1)).add ((he1.sub he2).const_mul ((x 0 - 1) ^ 2))
    refine htot.congr_deriv ?_
    simp only [witnessF, witnessX, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
    have hexp_sq : Real.exp (-(s - t)) ^ 2 = Real.exp (-2 * (s - t)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [hexp_sq]
  have hpi : HasDerivAt (fun u : ℝ ↦
      ![1 + Real.exp (-(u - t)) * (x 0 - 1),
        Real.exp (-(u - t)) * x 1 + (1 - Real.exp (-(u - t))) +
          2 * (x 0 - 1) * (u - t) * Real.exp (-(u - t)) +
          (x 0 - 1) ^ 2 * (Real.exp (-(u - t)) - Real.exp (-2 * (u - t)))])
      (fun i ↦ witnessF (witnessX x t s) s i) s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun u : ℝ ↦
        ![1 + Real.exp (-(u - t)) * (x 0 - 1),
          Real.exp (-(u - t)) * x 1 + (1 - Real.exp (-(u - t))) +
            2 * (x 0 - 1) * (u - t) * Real.exp (-(u - t)) +
            (x 0 - 1) ^ 2 * (Real.exp (-(u - t)) - Real.exp (-2 * (u - t)))])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.toSpanSingleton ℝ (witnessF (witnessX x t s) s i)) s :=
      hasFDerivAt_pi.2 fun i ↦ by
        fin_cases i
        · exact hd0.hasFDerivAt
        · exact hd1.hasFDerivAt
    exact hfd.congr_fderiv (by ext r; simp)
  exact toE.hasFDerivAt.comp_hasDerivAt s hpi

private lemma witnessX_eq_x0 (t s : ℝ) : witnessX witnessX0 t s = witnessX0 := by
  ext i; fin_cases i <;> simp [witnessX, witnessX0]

private lemma witnessHOut_injective : Function.Injective witnessHOut := by
  intro x y hxy
  have h0 : x 0 + (x 0) ^ 3 = y 0 + (y 0) ^ 3 := by
    simpa [witnessHOut] using congrArg (fun v : E2 ↦ v 0) hxy
  have h1 : x 1 + (x 0) ^ 3 = y 1 + (y 0) ^ 3 := by
    simpa [witnessHOut] using congrArg (fun v : E2 ↦ v 1) hxy
  have hx0 : x 0 = y 0 := by
    by_contra hne
    have hfac : (x 0 - y 0) * (1 + (x 0) ^ 2 + x 0 * y 0 + (y 0) ^ 2) = 0 := by linarith
    have hpos : 0 < 1 + (x 0) ^ 2 + x 0 * y 0 + (y 0) ^ 2 := by
      nlinarith [sq_nonneg (x 0 + y 0 / 2), sq_nonneg (y 0)]
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne'))
  have hx1 : x 1 = y 1 := by linarith [congrArg (· ^ 3) hx0]
  ext i; fin_cases i <;> assumption

private lemma witnessHOut_fderiv_apply (x δx : E2) :
    fderiv ℝ witnessHOut x δx =
      WithLp.toLp 2 ![(1 + 3 * (x 0) ^ 2) * δx 0, δx 1 + 3 * (x 0) ^ 2 * δx 0] := by
  let p0 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  let L : E2 →L[ℝ] E2 := toE.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then (1 + 3 * (x 0) ^ 2) • p0 else p1 + (3 * (x 0) ^ 2) • p0)
  have hcube : HasFDerivAt (fun y : E2 ↦ (y 0) ^ 3) ((3 * (x 0) ^ 2) • p0) x := by
    have hc := (by simpa using hasDerivAt_pow 3 (x 0) :
      HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * (x 0) ^ 2) (x 0)).hasFDerivAt.comp x
        (p0.hasFDerivAt (x := x))
    exact hc.congr_fderiv (by ext v; simp [p0, smul_eq_mul]; ring)
  have hpi : HasFDerivAt (fun y : E2 ↦ ![y 0 + (y 0) ^ 3, y 1 + (y 0) ^ 3])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (1 + 3 * (x 0) ^ 2) • p0 else p1 + (3 * (x 0) ^ 2) • p0) x := by
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact ((p0.hasFDerivAt (x := x)).add hcube).congr_fderiv
        (by ext v; simp [p0, smul_eq_mul]; ring)
    · exact ((p1.hasFDerivAt (x := x)).add hcube).congr_fderiv
        (by ext v; simp [p0, p1, smul_eq_mul])
  have hfd : HasFDerivAt witnessHOut L x := toE.hasFDerivAt.comp x hpi
  rw [hfd.fderiv]
  ext i; fin_cases i <;> simp [L, toE, p0, p1]

private lemma witnessHOut_fderiv_injective (x : E2) :
    Function.Injective (fderiv ℝ witnessHOut x) := by
  refine (injective_iff_map_eq_zero _).2 fun δx h0 ↦ ?_
  rw [witnessHOut_fderiv_apply] at h0
  have hc0 : (1 + 3 * (x 0) ^ 2) * δx 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v 0) h0
  have hc1 : δx 1 + 3 * (x 0) ^ 2 * δx 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v 1) h0
  have hd0 : δx 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (by positivity)
  have hd1 : δx 1 = 0 := by rw [hd0, mul_zero, add_zero] at hc1; exact hc1
  ext i; fin_cases i <;> assumption

private lemma witness_obs_immersion (K : Set E2) :
    IsCompactInjectiveImmersion K (fun y ↦ observabilityMap witnessF witnessHOut 1 y 1) := by
  rw [isCompactInjectiveImmersion_iff]
  refine ⟨fun x _ y _ hxy ↦ witnessHOut_injective
    (by simpa [observabilityMap_apply, iterDiffOp_zero] using congrFun hxy 0), fun x _ ↦ ?_⟩
  let proj0 : (Fin 2 → E2) →L[ℝ] E2 := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have hcd : ContDiff ℝ 1 (fun y ↦ observabilityMap witnessF witnessHOut 1 y 1) :=
    (observabilityMap_contDiff (k := 1) witnessF_contDiff witnessHOut_contDiff).comp
      (contDiff_id.prodMk contDiff_const)
  have hcomp := proj0.hasFDerivAt.comp x (hcd.differentiable one_ne_zero x).hasFDerivAt
  have hfun : proj0 ∘ (fun y ↦ observabilityMap witnessF witnessHOut 1 y 1) = witnessHOut :=
    funext fun y ↦ by simp [proj0, observabilityMap_apply, iterDiffOp_zero]
  rw [hfun] at hcomp
  intro u v huv
  apply witnessHOut_fderiv_injective x
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv]

private lemma witnessOmegaGood_diff_null_nonempty {ℰ : Set (Fin 3 → ℂ)} (hℰ : volume ℰ = 0) :
    (witnessOmegaGood \ ℰ).Nonempty := by
  have hopen : IsOpen witnessOmegaGood := by
    have hEq : witnessOmegaGood = ⋂ j : Fin 3,
        ((fun lam : Fin 3 → ℂ ↦ (lam j).re) ⁻¹'
          Set.Ioo (-2 * (j.1 + 1 : ℝ)) (-2 * (j.1 + 1 : ℝ) + 1)) ∩
        ((fun lam : Fin 3 → ℂ ↦ (lam j).im) ⁻¹' Set.Ioo (1 : ℝ) 2) := by
      ext lam; simp [witnessOmegaGood]
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦
      (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply j))).inter
        (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply j)))
  have hne : witnessOmegaGood.Nonempty :=
    ⟨fun j ↦ ⟨-2 * (j.1 + 1 : ℝ) + 1 / 2, 3 / 2⟩,
      fun j ↦ ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hdiff_pos : 0 < volume (witnessOmegaGood \ ℰ) := by
    rw [measure_sdiff_null hℰ]; exact hopen.measure_pos volume hne
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, measure_empty] at hdiff_pos
  exact lt_irrefl _ hdiff_pos

private lemma witness_fderiv_X_basis (τ s : ℝ) :
    fderiv ℝ (fun y ↦ witnessX y τ s) witnessX0 (WithLp.toLp 2 ![(0 : ℝ), 1]) =
      WithLp.toLp 2 ![(0 : ℝ), Real.exp (-(s - τ))] ∧
    (fderiv ℝ (fun y ↦ witnessX y τ s) witnessX0 (WithLp.toLp 2 ![(1 : ℝ), 0])) 0 =
      Real.exp (-(s - τ)) := by
  have hX_diff : DifferentiableAt ℝ (fun y ↦ witnessX y τ s) witnessX0 :=
    ((witnessX_isCompleteFlow.contDiff (k := 0) (witnessF_contDiff.of_le (by norm_num))).comp
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable one_ne_zero _
  refine ⟨?_, ?_⟩
  · let e1 : E2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hline : HasDerivAt (fun r : ℝ ↦ witnessX0 + r • e1) e1 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add witnessX0
    have hfd0 : HasFDerivAt (fun y ↦ witnessX y τ s)
        (fderiv ℝ (fun y ↦ witnessX y τ s) witnessX0) (witnessX0 + (0 : ℝ) • e1) := by
      simpa using hX_diff.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt 0 hline
    have hEq : ((fun y ↦ witnessX y τ s) ∘ fun r : ℝ ↦ witnessX0 + r • e1) =
        fun r : ℝ ↦ witnessX0 + (r * Real.exp (-(s - τ))) • e1 := by
      funext r; ext i; fin_cases i <;> simp [witnessX, witnessX0, e1]; ring
    rw [hEq] at hcomp
    have hline2 : HasDerivAt (fun r : ℝ ↦ witnessX0 + (r * Real.exp (-(s - τ))) • e1)
        (Real.exp (-(s - τ)) • e1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (-(s - τ)))).smul_const
        e1).const_add witnessX0
    rw [hcomp.unique hline2]; ext i; fin_cases i <;> simp [e1]
  · let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let p0 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hline : HasDerivAt (fun r : ℝ ↦ witnessX0 + r • e0) e0 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add witnessX0
    have hfd0 : HasFDerivAt (fun y ↦ witnessX y τ s)
        (fderiv ℝ (fun y ↦ witnessX y τ s) witnessX0) (witnessX0 + (0 : ℝ) • e0) := by
      simpa using hX_diff.hasFDerivAt
    have hcomp := p0.hasFDerivAt.comp_hasDerivAt 0 (hfd0.comp_hasDerivAt 0 hline)
    have hEq : (⇑p0 ∘ (fun y ↦ witnessX y τ s) ∘ fun r : ℝ ↦ witnessX0 + r • e0) =
        fun r : ℝ ↦ 1 + Real.exp (-(s - τ)) * r :=
      funext fun r ↦ by simp [p0, witnessX, witnessX0, e0]
    rw [hEq] at hcomp
    exact hcomp.unique (by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (-(s - τ)))).const_add 1)

private lemma witness_gramian_injective {lam : Fin 3 → ℂ} (hlam : lam ∈ witnessOmegaGood)
    (himm : ∀ τ ∈ Set.Icc (1 : ℝ) 2,
      Function.Injective
        (fderiv ℝ (fun y ↦ realPeboTransform lam witnessHOut (expDecayOutput 7) witnessX y τ)
          witnessX0)) :
    Function.Injective
      (peboGramian witnessHOut
        (fun y τ ↦ fderiv ℝ (fun u ↦
          realPeboTransform lam witnessHOut (expDecayOutput 7) witnessX u τ) y)
        (fun τ ↦ witnessX witnessX0 0 τ) 1 2) := by
  let H := expDecayOutput (p := 2) (7 : ℝ)
  let φ := realPeboTransform lam witnessHOut H witnessX
  let ψ : E2 → ℝ → (E2 →L[ℝ] Z23) := fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y
  have hf1 : ContDiff ℝ 1 (fun q : E2 × ℝ ↦ witnessF q.1 q.2) :=
    witnessF_contDiff.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 witnessHOut := witnessHOut_contDiff.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (fun q : E2 × ℝ ↦ H q.1 q.2) :=
    (expDecayOutput_contDiff 7).of_le (by norm_num)
  have hX_univ : IsFlowOn witnessF witnessX Set.univ Set.univ :=
    witnessX_isCompleteFlow.isFlowOn Set.univ Set.univ
  have hφ1 : ContDiff ℝ 1 (fun q : E2 × ℝ ↦ φ q.1 q.2) :=
    contDiffOn_univ.1 (by
      simpa only [Set.univ_prod_univ] using
        (realPeboTransform_contDiff (k := 1) witnessF_contDiff witnessHOut_contDiff
          (expDecayOutput_contDiff 7) isOpen_univ isOpen_univ convex_univ (Set.mem_univ 0)
          hX_univ lam).of_le (by norm_num))
  rw [show (fun τ : ℝ ↦ witnessX witnessX0 0 τ) = fun _ ↦ witnessX0 from
    funext fun τ ↦ witnessX_eq_x0 0 τ]
  let L : ℝ → (Z23 →L[ℝ] E2) := fun τ ↦ (fderiv ℝ witnessHOut witnessX0).comp
    (ψ witnessX0 τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap
  have hψ_cont : ContinuousOn (fun τ ↦ ψ witnessX0 τ) (Set.Icc 1 2) := by
    have hEq : (fun τ ↦ ψ witnessX0 τ) = fun τ ↦
        ((ContinuousLinearMap.compL ℝ E2 (E2 × ℝ) Z23).flip (ContinuousLinearMap.inl ℝ E2 ℝ))
          (fderiv ℝ (fun q : E2 × ℝ ↦ φ q.1 q.2) (witnessX0, τ)) := funext fun τ ↦
      (HasFDerivAt.comp (g := fun q : E2 × ℝ ↦ φ q.1 q.2) (f := fun u : E2 ↦ (u, τ)) witnessX0
        (hφ1.differentiable one_ne_zero (witnessX0, τ)).hasFDerivAt
        ((hasFDerivAt_id witnessX0).prodMk (hasFDerivAt_const τ witnessX0))).fderiv
    rw [hEq]
    exact (((ContinuousLinearMap.compL ℝ E2 (E2 × ℝ) Z23).flip
      (ContinuousLinearMap.inl ℝ E2 ℝ)).continuous.comp
      ((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id))).continuousOn
  have hL_cont : ContinuousOn L (Set.Icc 1 2) :=
    (ContinuousLinearMap.compL ℝ Z23 E2 E2).continuous₂.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_moorePenroseInverse_of_injective hψ_cont himm))
  have hadj_cont : Continuous (fun A : Z23 →L[ℝ] E2 ↦ ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint : _ ≃ₗᵢ⋆[ℝ] _).continuous
  have hgram_int : IntervalIntegrable (fun τ ↦ (L τ).adjoint.comp (L τ)) volume (1 : ℝ) 2 :=
    ((ContinuousLinearMap.compL ℝ Z23 E2 Z23).continuous₂.comp_continuousOn
      ((hadj_cont.comp_continuousOn hL_cont).prodMk hL_cont)).intervalIntegrable_of_Icc
      (by norm_num)
  rw [peboGramian_injective_iff_posDef (by norm_num) hgram_int]
  intro v hv_ne
  rw [peboGramian_inner_self hgram_int v]
  by_contra hnotpos
  have hcont_norm : ContinuousOn (fun τ ↦ ‖L τ v‖ ^ 2) (Set.Icc 1 2) :=
    (((ContinuousLinearMap.apply ℝ E2 v).continuous.comp_continuousOn hL_cont).norm).pow 2
  have hL_zero : ∀ τ ∈ Set.Icc (1 : ℝ) 2, L τ v = 0 := fun τ hτ ↦ by
    by_contra hne
    exact hnotpos (intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2) hcont_norm
      (fun t _ ↦ sq_nonneg _) ⟨τ, hτ, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩)
  have hinner_zero : ∀ τ ∈ Set.Icc (1 : ℝ) 2, ∀ u : E2, ⟪ψ witnessX0 τ u, v⟫_ℝ = 0 :=
    fun τ hτ u ↦ by
    have hmp0 : (ψ witnessX0 τ).toLinearMap.moorePenroseInverse v = 0 :=
      witnessHOut_fderiv_injective witnessX0
        ((hL_zero τ hτ).trans (map_zero (fderiv ℝ witnessHOut witnessX0)).symm)
    rw [← moorePenroseInverse_eq_inv_comp_adjoint (himm τ hτ)] at hmp0
    let G := LinearEquiv.ofInjectiveEndo
      ((ψ witnessX0 τ).toLinearMap.adjoint.comp (ψ witnessX0 τ).toLinearMap)
      (adjoint_comp_injective_of_injective (himm τ hτ))
    have hadj0 : (ψ witnessX0 τ).toLinearMap.adjoint v = 0 :=
      G.symm.injective (by simpa [G] using hmp0)
    calc ⟪ψ witnessX0 τ u, v⟫_ℝ
        = ⟪u, (ψ witnessX0 τ).toLinearMap.adjoint v⟫_ℝ :=
            (LinearMap.adjoint_inner_right (ψ witnessX0 τ).toLinearMap u v).symm
      _ = 0 := by rw [hadj0, inner_zero_right]
  have hH_fd : ∀ s : ℝ, ∀ y w : E2, fderiv ℝ (fun u ↦ H u s) y w = Real.exp (-(7 : ℝ) * s) • w :=
    fun s y w ↦ by
    let S : E2 →L[ℝ] E2 := Real.exp (-(7 : ℝ) * s) • ContinuousLinearMap.id ℝ _
    rw [show (fun u ↦ H u s) = S from funext fun u ↦ by simp [H, S, expDecayOutput_apply],
      S.fderiv]; rfl
  let α : Fin 3 → ℂ := fun j ↦ -(lam j + (8 : ℂ))
  have hα_inj : Function.Injective α := by
    intro j₁ j₂ hEq
    have hre := congrArg Complex.re (add_right_cancel (neg_inj.mp hEq))
    have h1 := (hlam j₁).1; have h2 := (hlam j₂).1
    refine Fin.ext (by_contra fun hne ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
      linarith [h1.1, h2.2]
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
      linarith [h2.1, h1.2]
  have hα_conj : ∀ i j : Fin 3, α i ≠ star (α j) := fun i j hEq ↦ by
    have him := congrArg Complex.im hEq
    simp [α] at him
    linarith [(hlam i).2.1, (hlam j).2.1]
  have hinner_expand : ∀ τ : ℝ, ∀ u : E2,
      ⟪ψ witnessX0 τ u, v⟫_ℝ = ∑ i : Fin 2, ∑ j : Fin 3,
        (Complex.mk (v ((i, j), 0)) (-v ((i, j), 1)) *
          (fderiv ℝ (fun y ↦ complexPeboTransform lam witnessHOut H witnessX y τ)
            witnessX0 u (i, j))).re := fun τ u ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hfr := fderiv_realPeboTransform_eq hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
      (Set.mem_univ 0) hX_univ lam (Set.mem_univ witnessX0) (Set.mem_univ τ)
    simp only [ψ, φ, hfr, ContinuousLinearMap.comp_apply, RCLike.inner_apply, conj_trivial,
      Complex.mul_re]
    change v ((i, j), 0) * complexToRealEquiv (Fin 2 × Fin 3) _ ((i, j), 0) +
        v ((i, j), 1) * complexToRealEquiv (Fin 2 × Fin 3) _ ((i, j), 1) = _
    rw [complexToRealEquiv_apply_zero, complexToRealEquiv_apply_one]; ring
  have hvanish : ∀ (i : Fin 2) (c : ℝ), 0 < c →
      (∀ τ ∈ Set.Icc (1 : ℝ) 2,
        ∑ j : Fin 3, (Complex.mk (v ((i, j), 0)) (-v ((i, j), 1)) *
          (((c * Real.exp τ : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ)))).re = 0) →
      ∀ j : Fin 3, v ((i, j), 0) = 0 ∧ v ((i, j), 1) = 0 := fun i c hc hsum ↦ by
    have hcomb : ∀ τ ∈ Set.Icc (1 : ℝ) 2,
        ∑ j : Fin 3, (Complex.mk (v ((i, j), 0)) (-v ((i, j), 1)) *
          ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ))).re = 0 := fun τ hτ ↦ by
      have h0 := hsum τ hτ
      have hfac : ∀ j : Fin 3,
          (Complex.mk (v ((i, j), 0)) (-v ((i, j), 1)) *
            (((c * Real.exp τ : ℝ) : ℂ) *
              ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ)))).re =
            (c * Real.exp τ) * (Complex.mk (v ((i, j), 0)) (-v ((i, j), 1)) *
              ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ))).re := fun j ↦ by
        rw [mul_left_comm, Complex.re_ofReal_mul]
      simp_rw [hfac, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_pos hc (Real.exp_pos τ)).ne'
    have hc0 := real_exp_integral_comb_eq_zero_imp (by norm_num : (1 : ℝ) < 2) hα_inj hα_conj hcomb
    intro j
    exact ⟨by simpa using congrArg Complex.re (hc0 j), by simpa using congrArg Complex.im (hc0 j)⟩
  have hexp_comb : ∀ (j : Fin 3) (τ s : ℝ),
      Complex.exp (-(lam j) * (s : ℂ)) *
        (Complex.exp (-(7 : ℂ) * (s : ℂ)) * Complex.exp (-((s : ℂ) - (τ : ℂ)))) =
      Complex.exp (τ : ℂ) * Complex.exp (α j * (s : ℂ)) := fun j τ s ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [α]; ring
  have hv1 : ∀ j : Fin 3, v ((1, j), 0) = 0 ∧ v ((1, j), 1) = 0 := by
    let e1 : E2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    refine hvanish 1 1 zero_lt_one fun τ hτ ↦ ?_
    have h0 := hinner_zero τ hτ e1
    rw [hinner_expand τ e1, Fin.sum_univ_two] at h0
    have hi0 : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ complexPeboTransform lam witnessHOut H witnessX y τ)
          witnessX0 e1 (0, j) = 0 := fun j ↦ by
      rw [fderiv_complexPeboTransform_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
        (Set.mem_univ 0) hX_univ lam (Set.mem_univ witnessX0) e1 (Set.mem_univ τ)]
      have hint0 : ∀ s : ℝ, Complex.exp (-(lam j) * (s : ℂ)) *
          (fderiv ℝ (fun y ↦ altOutputEvolution witnessHOut H witnessX y τ s)
            witnessX0 e1 0 : ℂ) = 0 := fun s ↦ by
        rw [fderiv_altOutputEvolution_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
          hX_univ (Set.mem_univ witnessX0) e1 (Set.mem_univ τ) (Set.mem_univ s),
          witnessX_eq_x0, (witness_fderiv_X_basis τ s).1, witnessHOut_fderiv_apply, hH_fd]; simp
      simp_rw [hint0]; exact intervalIntegral.integral_zero
    have hi1 : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ complexPeboTransform lam witnessHOut H witnessX y τ)
          witnessX0 e1 (1, j) =
          ((1 * Real.exp τ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ)) :=
      fun j ↦ by
      rw [fderiv_complexPeboTransform_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
        (Set.mem_univ 0) hX_univ lam (Set.mem_univ witnessX0) e1 (Set.mem_univ τ),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [fderiv_altOutputEvolution_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
        hX_univ (Set.mem_univ witnessX0) e1 (Set.mem_univ τ) (Set.mem_univ s),
        witnessX_eq_x0, (witness_fderiv_X_basis τ s).1, witnessHOut_fderiv_apply, hH_fd]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      simpa [Complex.ofReal_exp] using hexp_comb j τ s
    simpa [hi0, hi1] using h0
  have hv0 : ∀ j : Fin 3, v ((0, j), 0) = 0 ∧ v ((0, j), 1) = 0 := by
    let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    refine hvanish 0 4 (by norm_num) fun τ hτ ↦ ?_
    have h0 := hinner_zero τ hτ e0
    rw [hinner_expand τ e0, Fin.sum_univ_two] at h0
    have hi1_zero : ∑ j : Fin 3, (Complex.mk (v ((1, j), 0)) (-v ((1, j), 1)) *
        fderiv ℝ (fun y ↦ complexPeboTransform lam witnessHOut H witnessX y τ)
          witnessX0 e0 (1, j)).re = 0 := Finset.sum_eq_zero fun j _ ↦ by
      obtain ⟨ha, hb⟩ := hv1 j
      rw [show Complex.mk (v ((1, j), 0)) (-v ((1, j), 1)) = 0 from
        Complex.ext (by simp [ha]) (by simp [hb]), zero_mul, Complex.zero_re]
    rw [hi1_zero, add_zero] at h0
    have hi0 : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ complexPeboTransform lam witnessHOut H witnessX y τ)
          witnessX0 e0 (0, j) =
          ((4 * Real.exp τ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..τ, Complex.exp (α j * (s : ℂ)) :=
      fun j ↦ by
      rw [fderiv_complexPeboTransform_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
        (Set.mem_univ 0) hX_univ lam (Set.mem_univ witnessX0) e0 (Set.mem_univ τ),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [fderiv_altOutputEvolution_apply hf1 hh1 hH1 isOpen_univ isOpen_univ convex_univ
        hX_univ (Set.mem_univ witnessX0) e0 (Set.mem_univ τ) (Set.mem_univ s),
        witnessX_eq_x0, witnessHOut_fderiv_apply, hH_fd]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [show (fderiv ℝ (fun y ↦ witnessX y τ s) witnessX0 e0) 0 = Real.exp (-(s - τ)) from
        (witness_fderiv_X_basis τ s).2,
        show (1 + 3 * (witnessX0 0) ^ 2) = 4 by simp [witnessX0]; norm_num]
      push_cast
      have h4e : Complex.exp (-(lam j) * (s : ℂ)) *
          (Complex.exp (-(7 : ℂ) * (s : ℂ)) * (4 * Complex.exp (-((s : ℂ) - (τ : ℂ))))) =
          4 * Complex.exp (τ : ℂ) * Complex.exp (α j * (s : ℂ)) := by
        linear_combination 4 * hexp_comb j τ s
      simpa [Complex.ofReal_exp] using h4e
    simpa [hi0] using h0
  apply hv_ne
  ext ⟨⟨i, j⟩, r⟩
  fin_cases i <;> fin_cases r
  · exact (hv0 j).1
  · exact (hv0 j).2
  · exact (hv1 j).1
  · exact (hv1 j).2

private lemma witness_zeta_props {lam : Fin 3 → ℂ} (hlam : lam ∈ witnessOmegaGood) :
    let H := expDecayOutput (p := 2) (7 : ℝ)
    let φ := realPeboTransform lam witnessHOut H witnessX
    let ζ : ℝ → Z23 := fun τ ↦ φ witnessX0 τ - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    IsDynamicExtension (realPeboBeta lam H) (fun τ ↦ witnessHOut (witnessX witnessX0 0 τ)) ζ ∧
      Bornology.IsBounded (ζ '' Set.Ici (0 : ℝ)) := by
  dsimp only
  let H := expDecayOutput (p := 2) (7 : ℝ)
  let φ := realPeboTransform lam witnessHOut H witnessX
  let θ₀ : Z23 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ζ : ℝ → Z23 := fun τ ↦ φ witnessX0 τ - θ₀
  have hφ_pde : SolvesPeboPDE witnessF witnessHOut (realPeboBeta lam H) φ Set.univ :=
    realPeboTransform_solvesPeboPDE (𝒳 := Set.univ) (witnessF_contDiff.of_le (by norm_num))
      (witnessHOut_contDiff.of_le (by norm_num)) ((expDecayOutput_contDiff 7).of_le (by norm_num))
      isOpen_univ isOpen_univ convex_univ (subset_univ _)
      (witnessX_isCompleteFlow.isFlowOn Set.univ Set.univ) lam
  refine ⟨isDynamicExtension_iff.mpr fun t ht ↦ ?_, Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨Real.sqrt 6 * 2 + ‖θ₀‖, ?_⟩⟩
  · have hcomp := hφ_pde.hasDerivAt_comp (x := fun τ ↦ witnessX witnessX0 0 τ) ht
      (Set.mem_univ _) (witnessX_isCompleteFlow.hasDerivAt witnessX0 0 t)
    have hEq : (fun τ ↦ φ (witnessX witnessX0 0 τ) τ) = fun τ ↦ φ witnessX0 τ :=
      funext fun τ ↦ by rw [witnessX_eq_x0]
    rw [hEq] at hcomp
    exact hcomp.sub_const θ₀
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ idx : Fin 2 × Fin 3,
        ‖complexPeboTransform lam witnessHOut H witnessX witnessX0 τ idx‖ ≤ 2 := fun ⟨i, j⟩ ↦ by
      rw [complexPeboTransform_eq_integral]
      have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) τ,
          ‖Complex.exp (-(lam j) * (s : ℂ)) *
            (altOutputEvolution witnessHOut H witnessX witnessX0 τ s i : ℂ)‖ ≤
            2 * Real.exp (-s) := fun s hs ↦ by
        rw [altOutputEvolution_apply, witnessX_eq_x0]; dsimp only [H]; rw [expDecayOutput_apply]
        have hhi : |witnessHOut witnessX0 i| ≤ 2 := by
          fin_cases i <;> simp [witnessHOut, witnessX0] <;> norm_num
        have hre_le : -(lam j).re - 7 ≤ -1 := by
          have : (j.1 : ℝ) ≤ 2 := by exact_mod_cast (Nat.le_of_lt_succ j.2)
          linarith [(hlam j).1.1]
        have hexp_le : Real.exp (-(lam j).re * s) * Real.exp (-7 * s) ≤ Real.exp (-s) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, PiLp.smul_apply, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [mul_le_mul hexp_le hhi (abs_nonneg _) (Real.exp_pos _).le]
      have hint : IntervalIntegrable (fun s : ℝ ↦ 2 * Real.exp (-s)) volume 0 τ :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 τ
      have hle := intervalIntegral.norm_integral_le_of_norm_le hτ
        (Filter.Eventually.of_forall hbd) hint
      have hval : ∫ s in (0 : ℝ)..τ, 2 * Real.exp (-s) = 2 * (1 - Real.exp (-τ)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
          refine (((hasDerivAt_id s).neg.exp).const_mul (-2 : ℝ)).congr_deriv ?_
          simp only [Pi.neg_apply, id_eq]; ring) hint]
        simp; ring
      linarith [Real.exp_pos (-τ)]
    have hsq : ‖complexPeboTransform lam witnessHOut H witnessX witnessX0 τ‖ ^ 2 ≤
        (Real.sqrt 6 * 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      calc ∑ idx : Fin 2 × Fin 3,
            ‖complexPeboTransform lam witnessHOut H witnessX witnessX0 τ idx‖ ^ 2
          ≤ ∑ _idx : Fin 2 × Fin 3, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun idx _ ↦ by
            nlinarith [hcoord idx, norm_nonneg
              (complexPeboTransform lam witnessHOut H witnessX witnessX0 τ idx)]
        _ = 6 * 2 ^ 2 := by norm_num
    have hφ_norm : ‖φ witnessX0 τ‖ ≤ Real.sqrt 6 * 2 := by
      rw [show ‖φ witnessX0 τ‖ = ‖complexPeboTransform lam witnessHOut H witnessX witnessX0 τ‖ by
        dsimp only [φ]; rw [realPeboTransform_def]; exact (complexToRealEquiv _).norm_map _]
      nlinarith [norm_nonneg (complexPeboTransform lam witnessHOut H witnessX witnessX0 τ),
        Real.sqrt_nonneg 6]
    linarith [norm_sub_le (φ witnessX0 τ) θ₀]

/-- **Joint Intended-Domain Non-Vacuity Witness (Propositions 1–4)**:
There exist a concrete nonlinear `C²` two-dimensional system `(f, h)` with complete flow `X`,
exponentially decaying diffeomorphic auxiliary output `H = expDecayOutput 7`, nonempty open
bounded state domain `𝒳 = B(x₀, 1/2)` around the nonzero equilibrium `x₀ = (1, 1)`, zero-measure
exceptional set `ℰ_u ⊂ ℂ³`, parameter `lam ∈ openLeftHalfPlane 3 \ ℰ_u`, least-squares left
inverse `φL` on `[1/2, 5/2]`, open neighborhood `U` of `{(φ(x₀, τ), τ) | τ ∈ [1, 2]}` on which
`φL` is `C¹`, and bounded dynamic extension `ζ` satisfying simultaneously all hypotheses and
conclusions of Propositions 1–4 (including both `prop4_local_identifiability` and
`prop4_local_identifiability_leastSquares`), with both `peboExtGramian` and `peboGramian`
nonsingular over `[1, 2]`, global identifiability on `feasibleParamInter` over `[1, 2]`, and local
identifiability over `[1, 2]`, `[0, 2]`, and `[t₀, 2]` for every `t₀ ∈ [0, 1]`. -/
theorem pebo_joint_nonvacuity_nonlinear :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (X : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2))
      (ℰ_u : Set (Fin 3 → ℂ))
      (lam : Fin 3 → ℂ)
      (φL : EuclideanSpace ℝ ((Fin 2 × Fin 3) × Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (U : Set (EuclideanSpace ℝ ((Fin 2 × Fin 3) × Fin 2) × ℝ))
      (ζ : ℝ → EuclideanSpace ℝ ((Fin 2 × Fin 3) × Fin 2)),
      let φ := realPeboTransform lam h H X
      let β := realPeboBeta lam H
      ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f q.1 q.2) ∧
      ContDiff ℝ 2 h ∧
      ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ H q.1 q.2) ∧
      IsCompleteFlow f X ∧
      IsOpen 𝒳 ∧ Bornology.IsBounded 𝒳 ∧ 𝒳.Nonempty ∧ x₀ ≠ 0 ∧
      IsForwardBoundedIn X 𝒳 x₀ ∧
      IsBackwardDistinguishable h X 𝒳 (1 / 2) ∧
      IsBackwardDistinguishable h X (closure 𝒳) (1 / 2) ∧
      IsInfinitesimallyDistinguishable h X 𝒳 (1 / 2) ∧
      IsDiffeoOutput H ∧
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h 1 y 1) ∧
      SolvesPeboPDE f h β φ 𝒳 ∧
      volume ℰ_u = 0 ∧ lam ∈ openLeftHalfPlane 3 \ ℰ_u ∧
      (∀ τ ≥ (1 / 2 : ℝ), IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ)) ∧
      IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc (1 / 2 : ℝ) (5 / 2)) ∧
      IsLeftInverseOn φ φL 𝒳 (Set.Icc (1 : ℝ) 2) ∧
      IsOpen U ∧
      (∀ τ ∈ Set.Icc (1 : ℝ) 2, (φ (X x₀ 0 τ) τ, τ) ∈ U) ∧
      ContDiffOn ℝ 1
        (fun q : EuclideanSpace ℝ ((Fin 2 × Fin 3) × Fin 2) × ℝ ↦ φL q.1 q.2) U ∧
      IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ ∧
      Bornology.IsBounded (ζ '' Set.Ici (0 : ℝ)) ∧
      Function.Injective (peboExtGramian h φ φL (fun τ ↦ X x₀ 0 τ) 1 2) ∧
      Function.Injective
        (peboGramian h (fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y) (fun τ ↦ X x₀ 0 τ) 1 2) ∧
      IsGloballyIdentifiableOnAt (peboRegressor h φL ζ)
        (feasibleParamInter φ 𝒳 ζ 1 2) (φ x₀ 0 - ζ 0) (Set.Icc 1 2) ∧
      IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ x₀ 0 - ζ 0) (Set.Icc 1 2) ∧
      IsLocallyIdentifiableAt (peboRegressor h φL ζ) (φ x₀ 0 - ζ 0) (Set.Icc 0 2) ∧
      ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀ ∧
        IsLocallyIdentifiableAt (peboRegressor h φL ζ)
          (φ (X x₀ 0 t₀) t₀ - ζ t₀) (Set.Icc t₀ 2) := by
  let H := expDecayOutput (p := 2) (7 : ℝ)
  let 𝒳 : Set E2 := Metric.ball witnessX0 (1 / 2)
  have hdim : Module.finrank ℝ E2 ≤ 2 := by simp
  have hf := witnessF_contDiff
  have hh := witnessHOut_contDiff
  have hH := expDecayOutput_contDiff 7
  have hX := witnessX_isCompleteFlow
  have hX_univ : IsFlowOn witnessF witnessX Set.univ Set.univ := hX.isFlowOn Set.univ Set.univ
  have hX_𝒳 : IsFlowOn witnessF witnessX 𝒳 Set.univ := hX.isFlowOn 𝒳 Set.univ
  have h𝒳_open : IsOpen 𝒳 := Metric.isOpen_ball
  have h𝒳_bdd : Bornology.IsBounded 𝒳 := Metric.isBounded_ball
  have hx0_mem : witnessX0 ∈ 𝒳 := Metric.mem_ball_self (by norm_num)
  have hx0_ne : witnessX0 ≠ 0 := fun h0 ↦ by
    simpa [witnessX0] using congrArg (fun v : E2 ↦ v 0) h0
  have hfb : IsForwardBoundedIn witnessX 𝒳 witnessX0 :=
    isForwardBoundedIn_iff.mpr ⟨(Bornology.isBounded_singleton (x := witnessX0)).subset
      (by rintro _ ⟨t, _, rfl⟩; simp [witnessX_eq_x0]),
      fun t _ ↦ by simpa [witnessX_eq_x0] using hx0_mem⟩
  have hbd_cl : IsBackwardDistinguishable witnessHOut witnessX (closure 𝒳) (1 / 2) :=
    isBackwardDistinguishable_iff.mpr fun t ht xₐ _ x_b _ heq ↦ witnessHOut_injective (by
      have h1 := heq t ⟨by linarith, le_rfl⟩
      simpa only [outputEvolution_apply, hX.init] using h1)
  have hbd : IsBackwardDistinguishable witnessHOut witnessX 𝒳 (1 / 2) :=
    isBackwardDistinguishable_iff.mpr fun t ht xₐ hxₐ x_b hx_b heq ↦
      (isBackwardDistinguishable_iff.mp hbd_cl) t ht xₐ (subset_closure hxₐ)
        x_b (subset_closure hx_b) heq
  have hid_univ : IsInfinitesimallyDistinguishable witnessHOut witnessX Set.univ (1 / 2) :=
    isInfinitesimallyDistinguishable_iff_eq_zero.mpr fun t ht x _ δx h0 ↦ by
      have h1 := h0 t ⟨by linarith, le_rfl⟩
      rw [hX.init, show (fun y ↦ witnessX y t t) = id from funext fun y ↦ hX.init y t,
        fderiv_id, ContinuousLinearMap.id_apply] at h1
      exact witnessHOut_fderiv_injective x (h1.trans (map_zero _).symm)
  have hid : IsInfinitesimallyDistinguishable witnessHOut witnessX 𝒳 (1 / 2) :=
    isInfinitesimallyDistinguishable_iff.mpr fun t ht x _ ↦
      (isInfinitesimallyDistinguishable_iff.mp hid_univ) t ht x (Set.mem_univ x)
  have hH_diffeo : IsDiffeoOutput H := isDiffeoOutput_expDecayOutput 7
  have hO_imm : IsCompactInjectiveImmersion (closure 𝒳)
      (fun y ↦ observabilityMap witnessF witnessHOut 1 y 1) := witness_obs_immersion (closure 𝒳)
  have htStar : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ℰ_p4, hℰ_p4, hp4⟩ := prop4_local_identifiability hdim htStar
    (hf.of_le (by norm_num)) (hh.of_le (by norm_num)) (hH.of_le (by norm_num))
    h𝒳_open hx0_mem isOpen_univ convex_univ (subset_univ _) hX_𝒳 hfb hbd hH_diffeo
  obtain ⟨ℰ_ls, hℰ_ls, hls⟩ := prop4_local_identifiability_leastSquares hdim htStar hf hh hH
    isOpen_univ (subset_univ _) isOpen_univ convex_univ (subset_univ _) hX_univ
    h𝒳_open h𝒳_bdd hx0_mem hfb hbd_cl hid hH_diffeo
  obtain ⟨ℰ_cl, hℰ_cl, hcl⟩ := prop4_step1_injectiveImmersion hdim htStar hf hh hH
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _) isOpen_univ convex_univ
    (subset_univ _) hX_univ hbd_cl hid_univ hH_diffeo
  let ℰ_u : Set (Fin 3 → ℂ) := ℰ_p4 ∪ (ℰ_ls ∪ ℰ_cl)
  have hℰ_u : volume ℰ_u = 0 :=
    measure_union_null hℰ_p4 (measure_union_null hℰ_ls hℰ_cl)
  obtain ⟨lam, hlam_good, hlam_not⟩ := witnessOmegaGood_diff_null_nonempty hℰ_u
  have hlam_lhp : lam ∈ openLeftHalfPlane 3 := mem_openLeftHalfPlane_iff.mpr fun j ↦ by
    have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    linarith [(hlam_good j).1.2]
  have hlam_p4 : lam ∈ openLeftHalfPlane 3 \ ℰ_p4 :=
    ⟨hlam_lhp, fun hm ↦ hlam_not (Or.inl hm)⟩
  have hlam_ls : lam ∈ openLeftHalfPlane 3 \ ℰ_ls :=
    ⟨hlam_lhp, fun hm ↦ hlam_not (Or.inr (Or.inl hm))⟩
  have hlam_cl : lam ∈ openLeftHalfPlane 3 \ ℰ_cl :=
    ⟨hlam_lhp, fun hm ↦ hlam_not (Or.inr (Or.inr hm))⟩
  let φ := realPeboTransform lam witnessHOut H witnessX
  let β := realPeboBeta lam H
  have hφ_cd : ContDiffOn ℝ 2 (fun q : E2 × ℝ ↦ φ q.1 q.2) (Set.univ ×ˢ Set.univ) :=
    realPeboTransform_contDiff (k := 1) hf hh hH isOpen_univ isOpen_univ convex_univ
      (Set.mem_univ 0) hX_univ lam
  have hφ_pde : SolvesPeboPDE witnessF witnessHOut β φ 𝒳 :=
    realPeboTransform_solvesPeboPDE (𝒳 := 𝒳) (hf.of_le (by norm_num))
      (hh.of_le (by norm_num)) (hH.of_le (by norm_num)) h𝒳_open isOpen_univ convex_univ
      (subset_univ _) hX_𝒳 lam
  have hφ_imm : ∀ τ ≥ (1 / 2 : ℝ), IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ) :=
    fun τ hτ ↦ isCompactInjectiveImmersion_iff.mpr
      ⟨(hcl lam hlam_cl τ hτ).1, fun x _ ↦ (hcl lam hlam_cl τ hτ).2 x (Set.mem_univ x)⟩
  obtain ⟨φL, hφL⟩ := exists_leastSquaresLeftInverse (I := Set.Icc (1 / 2 : ℝ) (5 / 2))
    h𝒳_bdd.isCompact_closure ⟨witnessX0, hx0_mem⟩
    (continuousOn_univ.1 (by simpa only [Set.univ_prod_univ] using hφ_cd.continuousOn))
  have hφL_12 : IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc (1 : ℝ) 2) :=
    isLeastSquaresLeftInverse_iff.mpr fun τ hτ ↦
      (isLeastSquaresLeftInverse_iff.mp hφL) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hφL_inv : IsLeftInverseOn φ φL 𝒳 (Set.Icc (1 : ℝ) 2) :=
    hφL_12.isLeftInverseOn fun τ hτ ↦
      (isCompactInjectiveImmersion_iff.mp (hφ_imm τ (by linarith [hτ.1]))).1
  let ζ : ℝ → Z23 := fun τ ↦ φ witnessX0 τ - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  obtain ⟨hζ, hζ_bdd⟩ := witness_zeta_props hlam_good
  have hift : ∀ τ₀ ∈ Set.Icc (1 : ℝ) 2,
      ∃ U₀ : Set (Z23 × ℝ), IsOpen U₀ ∧ (φ witnessX0 τ₀, τ₀) ∈ U₀ ∧ ∃ ψ_loc : Z23 × ℝ → E2,
        ContDiffOn ℝ 1 ψ_loc U₀ ∧
        (∀ p ∈ U₀, p.2 ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) → φL p.1 p.2 = ψ_loc p) ∧
        HasFDerivAt (fun z ↦ φL z τ₀)
          ((fderiv ℝ (fun y ↦ φ y τ₀) witnessX0).toLinearMap.moorePenroseInverse
            |>.toContinuousLinearMap)
          (φ witnessX0 τ₀) := by
    intro τ₀ hτ₀
    obtain ⟨U₀, hU₀_open, hU₀_mem, ψ_loc, hψ_cd, hψ_agree, _, hφL_fd⟩ :=
      leastSquaresLeftInverse_local_contDiff_and_fderiv h𝒳_open h𝒳_bdd.isCompact_closure
        isOpen_univ (subset_univ _) isOpen_univ (subset_univ _) hφ_cd
        hx0_mem ⟨by linarith [hτ₀.1], by linarith [hτ₀.2]⟩
        (fun τ hτ ↦ (isCompactInjectiveImmersion_iff.mp (hφ_imm τ hτ.1)).1)
        ((isCompactInjectiveImmersion_iff.mp
          (hφ_imm τ₀ (by linarith [hτ₀.1]))).2 witnessX0 (subset_closure hx0_mem))
        hφL
    exact ⟨U₀, hU₀_open, hU₀_mem, ψ_loc, hψ_cd, hψ_agree, hφL_fd⟩
  choose U₀ hU₀_open hU₀_mem ψ_loc hψ_cd hψ_agree hφL_fd using hift
  let U : Set (Z23 × ℝ) :=
    ⋃ (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Icc (1 : ℝ) 2),
      U₀ τ₀ hτ₀ ∩ (Set.univ ×ˢ Set.Ioo (1 / 2 : ℝ) (5 / 2))
  have hU_open : IsOpen U :=
    isOpen_iUnion fun τ₀ ↦ isOpen_iUnion fun hτ₀ ↦
      (hU₀_open τ₀ hτ₀).inter (isOpen_univ.prod isOpen_Ioo)
  have hU_sub : ∀ τ ∈ Set.Icc (1 : ℝ) 2, (φ (witnessX witnessX0 0 τ) τ, τ) ∈ U := by
    intro τ hτ
    rw [witnessX_eq_x0]
    exact Set.mem_iUnion₂.mpr ⟨τ, hτ, hU₀_mem τ hτ, Set.mem_univ _,
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  have hφL_cd : ContDiffOn ℝ 1 (fun q : Z23 × ℝ ↦ φL q.1 q.2) U := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨τ₀, hτ₀, hp_U₀, hp_Ioo⟩
    let V : Set (Z23 × ℝ) := U₀ τ₀ hτ₀ ∩ (Set.univ ×ˢ Set.Ioo (1 / 2 : ℝ) (5 / 2))
    have hV_open : IsOpen V := (hU₀_open τ₀ hτ₀).inter (isOpen_univ.prod isOpen_Ioo)
    have hψ_at : ContDiffAt ℝ 1 (ψ_loc τ₀ hτ₀) p :=
      (hψ_cd τ₀ hτ₀).contDiffAt ((hU₀_open τ₀ hτ₀).mem_nhds hp_U₀)
    have hev : (fun q : Z23 × ℝ ↦ φL q.1 q.2) =ᶠ[𝓝 p] ψ_loc τ₀ hτ₀ := by
      filter_upwards [hV_open.mem_nhds ⟨hp_U₀, hp_Ioo⟩] with q hq
      exact hψ_agree τ₀ hτ₀ q hq.1 ⟨hq.2.2.1.le, hq.2.2.2.le⟩
    exact (hψ_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hW : Function.Injective
      (peboGramian witnessHOut (fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y)
        (fun τ ↦ witnessX witnessX0 0 τ) 1 2) :=
    witness_gramian_injective hlam_good fun τ hτ ↦
      (isCompactInjectiveImmersion_iff.mp
        (hφ_imm τ (by linarith [hτ.1]))).2 witnessX0 (subset_closure hx0_mem)
  have hW_ext_eq :
      peboExtGramian witnessHOut φ φL (fun τ ↦ witnessX witnessX0 0 τ) 1 2 =
      peboGramian witnessHOut (fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y)
        (fun τ ↦ witnessX witnessX0 0 τ) 1 2 := by
    rw [peboExtGramian_def, gramianOp_def, peboGramian_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hτ
    rw [witnessX_eq_x0, (hφL_fd τ hτ').fderiv]
  have hW_ext : Function.Injective
      (peboExtGramian witnessHOut φ φL (fun τ ↦ witnessX witnessX0 0 τ) 1 2) := by
    rwa [hW_ext_eq]
  have hglob : IsGloballyIdentifiableOnAt (peboRegressor witnessHOut φL ζ)
      (feasibleParamInter φ 𝒳 ζ 1 2) (φ witnessX0 0 - ζ 0) (Set.Icc 1 2) :=
    global_identifiable_of_peboPDE_and_obs (k := 1) hf hh h𝒳_open isOpen_univ convex_univ
      (subset_univ _) hX_𝒳 h𝒳_bdd hx0_mem hfb
      ((hφ_cd.of_le (by norm_num)).mono (Set.prod_mono (subset_univ _) Subset.rfl)) hφ_pde hζ
      zero_le_one (by norm_num : (1 : ℝ) < 2) le_rfl (fun τ hτ ↦ hφ_imm τ (by linarith [hτ.1]))
      hO_imm hφL_inv
  obtain ⟨hloc12, _⟩ :=
    (hp4 lam hlam_p4).2 0 1 2 le_rfl (by norm_num) zero_le_one (by norm_num) ζ (hζ.to_from le_rfl)
      φL hφL_inv U hU_open hU_sub hφL_cd hW_ext
  rw [witnessX_eq_x0] at hloc12
  obtain ⟨_, hloc02⟩ :=
    (hls lam hlam_ls).2 1 2 (by norm_num) (by norm_num) φL hφL_12 ζ hζ hW
  have hloc_all_t0 : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      IsDynamicExtensionFrom β (fun τ ↦ witnessHOut (witnessX witnessX0 0 τ)) ζ t₀ ∧
      IsLocallyIdentifiableAt (peboRegressor witnessHOut φL ζ)
        (φ (witnessX witnessX0 0 t₀) t₀ - ζ t₀) (Set.Icc t₀ 2) := fun t₀ ht₀ ↦
    ⟨hζ.to_from ht₀.1,
      ((hp4 lam hlam_p4).2 t₀ 1 2 ht₀.1 (by norm_num) ht₀.2 (by norm_num) ζ (hζ.to_from ht₀.1)
        φL hφL_inv U hU_open hU_sub hφL_cd hW_ext).2⟩
  exact ⟨witnessF, witnessHOut, H, witnessX, 𝒳, witnessX0, ℰ_u, lam, φL, U, ζ, hf, hh, hH, hX,
    h𝒳_open, h𝒳_bdd, ⟨witnessX0, hx0_mem⟩, hx0_ne, hfb, hbd, hbd_cl, hid, hH_diffeo, hO_imm,
    hφ_pde, hℰ_u, ⟨hlam_lhp, hlam_not⟩, hφ_imm, hφL, hφL_inv, hU_open, hU_sub, hφL_cd, hζ,
    hζ_bdd, hW_ext, hW, hglob, hloc12, hloc02, hloc_all_t0⟩

end JointNonVacuity

end Papers.arxiv_2603_09076

end
