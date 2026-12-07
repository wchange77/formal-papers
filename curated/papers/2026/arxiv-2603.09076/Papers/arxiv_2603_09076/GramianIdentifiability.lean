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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Infinitesimal Distinguishability, Least-Squares Left Inverse Jacobian, and PEBO Gramian

Formalization of the analytic core of Section 4.3 (`prop:id`) of `arXiv:2603.09076` (v2):

- `IsInfinitesimallyDistinguishable`: Assumption 4 (`assm:4`) on backward distinguishability of
  the linearized variational system along flow trajectories, together with its zero-perturbation
  characterization and equivalence with `IsVariationalSolutionOn` along local flows `IsFlowOn`.
- `IsLeastSquaresLeftInverse`: least-squares left inverse on `closure 𝒳`, left-inverse property
  under injectivity, and local `C¹` regularity with Moore–Penrose pseudoinverse Jacobian via the
  implicit function theorem (`leastSquaresLeftInverse_local_contDiff_and_fderiv`).
- `moorePenroseInverse_eq_inv_comp_adjoint`, `continuousOn_moorePenroseInverse_of_injective`:
  normal-equations representation `(M† M)⁻¹ M†` of the Moore–Penrose inverse on injective maps and
  its continuity along continuous families of injective linear maps.
- `gramianOp`, `gramianOp_inner_self`, `gramianOp_injective_iff_posDef`: general operator
  Gramian `∫_{t₁}^T G(τ)† ∘ G(τ) dτ` over `[t₁, T]` and its strict positive-definiteness
  characterization.
- `peboExtGramian`, `peboExtGramian_inner_self`, `peboExtGramian_injective_iff_posDef`,
  `locallyIdentifiable_of_contDiffOn_leftInverse`: general PEBO Gramian for any `C¹`-extended
  left inverse `φL` (`prop:id`) and local identifiability of the PEBO regressor over `[t₁, T]`.
- `peboGramian`, `peboGramian_inner_self`, `peboGramian_injective_iff_posDef`,
  `locallyIdentifiable_of_peboGramian_injective`: Moore–Penrose PEBO Gramian over `[t₁, T]` and
  local identifiability for least-squares left inverses (`prop:id`).

## Source correspondence

Corresponds to Section 2.1, Section 4.3 (Assumption `assm:4`, Proposition `prop:id`), and
Discussion D5 of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open Set Filter Topology MeasureTheory NormedSpace
open scoped ContDiff Interval InnerProductSpace

/-! ### Part 1: Assumption 4 — Infinitesimal Distinguishability (Section 4.3, Eq. (19)) -/

section InfinitesimalDistinguishability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Assumption 4 (`assm:4`, Eq. (19))**: Infinitesimal distinguishability of `(f, h)` along the
flow `X` on `𝒳` over `[0, tStar]`. -/
def IsInfinitesimallyDistinguishable
    (h : E → F) (X : E → ℝ → ℝ → E) (𝒳 : Set E) (tStar : ℝ) : Prop :=
  ∀ t ≥ tStar, ∀ x ∈ 𝒳, ∀ δxₐ δx_b : E,
    (∀ s ∈ Set.Icc (t - tStar) t,
      fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δxₐ) =
      fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx_b)) →
    δxₐ = δx_b

theorem isInfinitesimallyDistinguishable_def
    (h : E → F) (X : E → ℝ → ℝ → E) (𝒳 : Set E) (tStar : ℝ) :
    IsInfinitesimallyDistinguishable h X 𝒳 tStar =
      (∀ t ≥ tStar, ∀ x ∈ 𝒳, ∀ δxₐ δx_b : E,
        (∀ s ∈ Set.Icc (t - tStar) t,
          fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δxₐ) =
          fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx_b)) →
        δxₐ = δx_b) := by rfl

@[simp]
theorem isInfinitesimallyDistinguishable_iff
    {h : E → F} {X : E → ℝ → ℝ → E} {𝒳 : Set E} {tStar : ℝ} :
    IsInfinitesimallyDistinguishable h X 𝒳 tStar ↔
      ∀ t ≥ tStar, ∀ x ∈ 𝒳, ∀ δxₐ δx_b : E,
        (∀ s ∈ Set.Icc (t - tStar) t,
          fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δxₐ) =
          fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx_b)) →
        δxₐ = δx_b := by rfl

/-- Linear characterization of Assumption 4: infinitesimal distinguishability holds iff every
initial tangent vector with identically zero variational output over `[t - tStar, t]` vanishes. -/
theorem isInfinitesimallyDistinguishable_iff_eq_zero
    {h : E → F} {X : E → ℝ → ℝ → E} {𝒳 : Set E} {tStar : ℝ} :
    IsInfinitesimallyDistinguishable h X 𝒳 tStar ↔
      ∀ t ≥ tStar, ∀ x ∈ 𝒳, ∀ δx : E,
        (∀ s ∈ Set.Icc (t - tStar) t,
          fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx) = 0) →
        δx = 0 := by
  rw [isInfinitesimallyDistinguishable_iff]
  constructor
  · intro hid t ht x hx δx h0
    refine hid t ht x hx δx 0 fun s hs ↦ ?_
    simp [h0 s hs]
  · intro h0 t ht x hx δxₐ δx_b heq
    have hdiff : δxₐ - δx_b = 0 := by
      refine h0 t ht x hx (δxₐ - δx_b) fun s hs ↦ ?_
      rw [map_sub, map_sub, heq s hs, sub_self]
    exact sub_eq_zero.mp hdiff

/-- Localized variational-solution formulation of Assumption 4 (Eq. (19) via Appendix Lemma 3,
Discussion D5): under `IsInfinitesimallyDistinguishable` for a local `C¹` flow `X` on `U × J × J`
with `[0, ∞) ⊆ J` and `𝒳 ⊆ U`, any two solutions `δXₐ, δX_b` of the variational ODE Eq. (18) on
`J` with identical linearized outputs on `[t - tStar, t]` share the same initial condition
`δxₐ = δx_b`. -/
theorem IsInfinitesimallyDistinguishable.eq_of_isVariationalSolutionOn
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E' → ℝ → E'} {h : E' → F'} {X : E' → ℝ → ℝ → E'} {𝒳 : Set E'} {tStar : ℝ}
    (hf : ContDiff ℝ 1 (fun p : E' × ℝ ↦ f p.1 p.2))
    {U : Set E'} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X U J) (h𝒳U : 𝒳 ⊆ U)
    (hid : IsInfinitesimallyDistinguishable h X 𝒳 tStar)
    {t : ℝ} (ht : t ≥ tStar) {x : E'} (hx : x ∈ 𝒳)
    {δxₐ δx_b : E'} {δXₐ δX_b : ℝ → E'}
    (hₐ : IsVariationalSolutionOn f X x δxₐ t J δXₐ)
    (h_b : IsVariationalSolutionOn f X x δx_b t J δX_b)
    (heq : ∀ s ∈ Set.Icc (t - tStar) t,
      fderiv ℝ h (X x t s) (δXₐ s) = fderiv ℝ h (X x t s) (δX_b s)) :
    δxₐ = δx_b := by
  by_cases htStar : 0 ≤ tStar
  · have htJ : t ∈ J := hJ_nonneg (le_trans htStar ht)
    refine (isInfinitesimallyDistinguishable_iff.mp hid) t ht x hx δxₐ δx_b fun s hs ↦ ?_
    have hsJ : s ∈ J := hJ_nonneg (le_trans (sub_nonneg.mpr ht) hs.1)
    rw [← variational_solutionOn_apply_eq_fderiv_flow hf hX hU hJ hJ_conv (h𝒳U hx) htJ hₐ hsJ,
        ← variational_solutionOn_apply_eq_fderiv_flow hf hX hU hJ hJ_conv (h𝒳U hx) htJ h_b hsJ]
    exact heq s hs
  · have htStar_lt : tStar < 0 := lt_of_not_ge htStar
    refine (isInfinitesimallyDistinguishable_iff.mp hid) tStar le_rfl x hx δxₐ δx_b fun s hs ↦ ?_
    exfalso
    linarith [hs.1, hs.2, htStar_lt]

/-- Conversely, the localized variational-solution distinguishability condition Eq. (19) on `J`
along a local `C¹` flow `X` on `U × J × J` (`[0, ∞) ⊆ J`, `𝒳 ⊆ U`) is equivalent to
`IsInfinitesimallyDistinguishable`. -/
theorem isInfinitesimallyDistinguishable_iff_variationalOn
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E' → ℝ → E'} {h : E' → F'} {X : E' → ℝ → ℝ → E'} {𝒳 : Set E'} {tStar : ℝ}
    (hf : ContDiff ℝ 1 (fun p : E' × ℝ ↦ f p.1 p.2))
    {U : Set E'} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X U J) (h𝒳U : 𝒳 ⊆ U) :
    IsInfinitesimallyDistinguishable h X 𝒳 tStar ↔
      ∀ t ≥ tStar, ∀ x ∈ 𝒳, ∀ δxₐ δx_b : E', ∀ δXₐ δX_b : ℝ → E',
        IsVariationalSolutionOn f X x δxₐ t J δXₐ →
        IsVariationalSolutionOn f X x δx_b t J δX_b →
        (∀ s ∈ Set.Icc (t - tStar) t,
          fderiv ℝ h (X x t s) (δXₐ s) = fderiv ℝ h (X x t s) (δX_b s)) →
        δxₐ = δx_b := by
  constructor
  · intro hid t ht x hx δxₐ δx_b δXₐ δX_b hₐ h_b heq
    exact hid.eq_of_isVariationalSolutionOn hf hU hJ hJ_conv hJ_nonneg hX h𝒳U ht hx hₐ h_b heq
  · intro hvar
    rw [isInfinitesimallyDistinguishable_iff]
    intro t ht x hx δxₐ δx_b heq
    by_cases htStar : 0 ≤ tStar
    · have htJ : t ∈ J := hJ_nonneg (le_trans htStar ht)
      exact hvar t ht x hx δxₐ δx_b _ _
        (fderiv_flow_isVariationalSolutionOn hf hX hU hJ hJ_conv (h𝒳U hx) δxₐ htJ)
        (fderiv_flow_isVariationalSolutionOn hf hX hU hJ hJ_conv (h𝒳U hx) δx_b htJ) heq
    · have htStar_lt : tStar < 0 := lt_of_not_ge htStar
      have h0J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
      exact hvar 0 htStar_lt.le x hx δxₐ δx_b _ _
        (fderiv_flow_isVariationalSolutionOn hf hX hU hJ hJ_conv (h𝒳U hx) δxₐ h0J)
        (fderiv_flow_isVariationalSolutionOn hf hX hU hJ hJ_conv (h𝒳U hx) δx_b h0J)
        fun s hs ↦ False.elim (by linarith [hs.1, hs.2, htStar_lt])

end InfinitesimalDistinguishability

/-! ### Part 2: Least-Squares Left Inverse & Moore–Penrose Jacobian via IFT -/

section LeastSquaresAndMoorePenrose

/-- **Least-squares left inverse (Section 2.1.1 / Eqs. (16)–(17))**: for every `t ∈ I` and `z : Z`,
`φL z t` belongs to `closure 𝒳` and minimizes `x ↦ ‖z - φ x t‖ ^ 2` over `closure 𝒳`. -/
def IsLeastSquaresLeftInverse {E Z : Type*} [TopologicalSpace E] [NormedAddCommGroup Z]
    (φ : E → ℝ → Z) (φL : Z → ℝ → E) (𝒳 : Set E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ z : Z, φL z t ∈ closure 𝒳 ∧
    ∀ x ∈ closure 𝒳, ‖z - φ (φL z t) t‖ ^ 2 ≤ ‖z - φ x t‖ ^ 2

theorem isLeastSquaresLeftInverse_def {E Z : Type*} [TopologicalSpace E] [NormedAddCommGroup Z]
    (φ : E → ℝ → Z) (φL : Z → ℝ → E) (𝒳 : Set E) (I : Set ℝ) :
    IsLeastSquaresLeftInverse φ φL 𝒳 I =
      (∀ t ∈ I, ∀ z : Z, φL z t ∈ closure 𝒳 ∧
        ∀ x ∈ closure 𝒳, ‖z - φ (φL z t) t‖ ^ 2 ≤ ‖z - φ x t‖ ^ 2) := by rfl

@[simp]
theorem isLeastSquaresLeftInverse_iff {E Z : Type*} [TopologicalSpace E] [NormedAddCommGroup Z]
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {𝒳 : Set E} {I : Set ℝ} :
    IsLeastSquaresLeftInverse φ φL 𝒳 I ↔
      ∀ t ∈ I, ∀ z : Z, φL z t ∈ closure 𝒳 ∧
        ∀ x ∈ closure 𝒳, ‖z - φ (φL z t) t‖ ^ 2 ≤ ‖z - φ x t‖ ^ 2 := by rfl

/-- When `φ(·, t)` is injective on `closure 𝒳` for all `t ∈ I`, any least-squares left inverse
is a left inverse on `closure 𝒳`. -/
theorem IsLeastSquaresLeftInverse.isLeftInverseOn_closure
    {E Z : Type*} [TopologicalSpace E] [NormedAddCommGroup Z]
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {𝒳 : Set E} {I : Set ℝ}
    (hφL : IsLeastSquaresLeftInverse φ φL 𝒳 I)
    (hinj : ∀ t ∈ I, Set.InjOn (fun x ↦ φ x t) (closure 𝒳)) :
    IsLeftInverseOn φ φL (closure 𝒳) I := by
  rw [isLeftInverseOn_iff]
  intro t ht x hx
  obtain ⟨hmem, hmin⟩ := (isLeastSquaresLeftInverse_iff.mp hφL) t ht (φ x t)
  have hle : ‖φ x t - φ (φL (φ x t) t) t‖ ^ 2 ≤ 0 := by
    simpa [sub_self] using hmin x hx
  have hzero : ‖φ x t - φ (φL (φ x t) t) t‖ = 0 := by
    nlinarith [sq_nonneg ‖φ x t - φ (φL (φ x t) t) t‖, norm_nonneg (φ x t - φ (φL (φ x t) t) t)]
  have hfeq : φ (φL (φ x t) t) t = φ x t := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  exact hinj t ht hmem hx hfeq

/-- When `φ(·, t)` is injective on `closure 𝒳` for all `t ∈ I`, any least-squares left inverse
is a left inverse on `𝒳`. -/
theorem IsLeastSquaresLeftInverse.isLeftInverseOn
    {E Z : Type*} [TopologicalSpace E] [NormedAddCommGroup Z]
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {𝒳 : Set E} {I : Set ℝ}
    (hφL : IsLeastSquaresLeftInverse φ φL 𝒳 I)
    (hinj : ∀ t ∈ I, Set.InjOn (fun x ↦ φ x t) (closure 𝒳)) :
    IsLeftInverseOn φ φL 𝒳 I := by
  rw [isLeftInverseOn_iff]
  intro t ht x hx
  exact (isLeftInverseOn_iff.mp (hφL.isLeftInverseOn_closure hinj)) t ht x (subset_closure hx)

section MoorePenroseNormalEquations

variable {E Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- If `M : E →ₗ[ℝ] Z` is injective, then its Gram operator `M† ∘ M` is injective. -/
theorem adjoint_comp_injective_of_injective {M : E →ₗ[ℝ] Z} (hM : Function.Injective M) :
    Function.Injective (M.adjoint.comp M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hinner : ⟪M x, M x⟫_ℝ = 0 := by
    calc ⟪M x, M x⟫_ℝ = ⟪x, M.adjoint (M x)⟫_ℝ := (LinearMap.adjoint_inner_right M x (M x)).symm
      _ = ⟪x, (0 : E)⟫_ℝ := by rw [← LinearMap.comp_apply, hx]
      _ = 0 := inner_zero_right x
  exact hM ((inner_self_eq_zero.mp hinner).trans (map_zero M).symm)

/-- **Normal-equations formula for the Moore–Penrose inverse**: for an injective linear map
`M : E →ₗ[ℝ] Z` between finite-dimensional real inner product spaces,
`M⁺ = (M† ∘ M)⁻¹ ∘ M†`. -/
theorem moorePenroseInverse_eq_inv_comp_adjoint {M : E →ₗ[ℝ] Z} (hM : Function.Injective M) :
    (LinearEquiv.ofInjectiveEndo (M.adjoint.comp M)
      (adjoint_comp_injective_of_injective hM)).symm.toLinearMap.comp M.adjoint =
      M.moorePenroseInverse := by
  let G : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofInjectiveEndo (M.adjoint.comp M) (adjoint_comp_injective_of_injective hM)
  let B : Z →ₗ[ℝ] E := G.symm.toLinearMap.comp M.adjoint
  have hG_coe : (G : E →ₗ[ℝ] E) = M.adjoint.comp M := by
    ext x; exact congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
  have hBA : B.comp M = LinearMap.id := by
    change (G.symm.toLinearMap.comp M.adjoint).comp M = LinearMap.id
    rw [LinearMap.comp_assoc, ← hG_coe]
    ext x; simp
  have hG_symm : (G : E →ₗ[ℝ] E).IsSymmetric := by
    rw [hG_coe]
    intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
  have hGinv_symm : G.symm.toLinearMap.IsSymmetric := by
    intro x y
    calc ⟪G.symm x, y⟫_ℝ = ⟪G.symm x, G (G.symm y)⟫_ℝ := by simp
      _ = ⟪G (G.symm x), G.symm y⟫_ℝ := (hG_symm (G.symm x) (G.symm y)).symm
      _ = ⟪x, G.symm y⟫_ℝ := by simp
  refine (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse (A := M) (B := B)).mp ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hBA, LinearMap.comp_id]
  · rw [← LinearMap.comp_assoc, hBA, LinearMap.id_comp]
  · intro u v
    change ⟪M (G.symm (M.adjoint u)), v⟫_ℝ = ⟪u, M (G.symm (M.adjoint v))⟫_ℝ
    calc ⟪M (G.symm (M.adjoint u)), v⟫_ℝ
        = ⟪G.symm (M.adjoint u), M.adjoint v⟫_ℝ := (LinearMap.adjoint_inner_right M _ _).symm
      _ = ⟪M.adjoint u, G.symm (M.adjoint v)⟫_ℝ := hGinv_symm (M.adjoint u) (M.adjoint v)
      _ = ⟪u, M (G.symm (M.adjoint v))⟫_ℝ := LinearMap.adjoint_inner_left M _ _
  · rw [hBA]
    exact LinearMap.IsSymmetric.id

/-- Continuity of the Moore–Penrose pseudoinverse `M(τ)⁺` along any continuous family of injective
continuous linear maps on finite-dimensional real inner product spaces. -/
theorem continuousOn_moorePenroseInverse_of_injective
    {α : Type*} [TopologicalSpace α] {s : Set α} {M : α → (E →L[ℝ] Z)}
    (hM_cont : ContinuousOn M s) (hM_inj : ∀ τ ∈ s, Function.Injective (M τ)) :
    ContinuousOn
      (fun τ ↦ (M τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap) s := by
  have hadj_cont : Continuous (fun A : E →L[ℝ] Z ↦ ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] Z) ≃ₗᵢ⋆[ℝ] (Z →L[ℝ] E)).continuous
  let gram : α → (E →L[ℝ] E) := fun τ ↦ (ContinuousLinearMap.adjoint (M τ)).comp (M τ)
  have hgram_cont : ContinuousOn gram s :=
    (ContinuousLinearMap.compL ℝ E Z E).continuous₂.comp_continuousOn
      ((hadj_cont.comp_continuousOn hM_cont).prodMk hM_cont)
  have hgram_inv : ∀ τ ∈ s, (gram τ).IsInvertible := by
    intro τ hτ
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo ((M τ).toLinearMap.adjoint.comp
      (M τ).toLinearMap) (adjoint_comp_injective_of_injective (hM_inj τ hτ))
    have he_eq : (e.toContinuousLinearEquiv : E →L[ℝ] E) = gram τ := by
      ext x
      change e x = (ContinuousLinearMap.adjoint (M τ)) (M τ x)
      exact congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
    rw [← he_eq]
    exact ContinuousLinearMap.isInvertible_equiv
  have hinv_cont : ContinuousOn (fun τ ↦ (gram τ).inverse) s := fun τ hτ ↦
    ((hgram_inv τ hτ).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt
      (hgram_cont τ hτ)
  have hprod_cont : ContinuousOn
      (fun τ ↦ (gram τ).inverse.comp (ContinuousLinearMap.adjoint (M τ))) s :=
    (ContinuousLinearMap.compL ℝ Z E E).continuous₂.comp_continuousOn
      (hinv_cont.prodMk (hadj_cont.comp_continuousOn hM_cont))
  refine hprod_cont.congr fun τ hτ ↦ ?_
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo ((M τ).toLinearMap.adjoint.comp
    (M τ).toLinearMap) (adjoint_comp_injective_of_injective (hM_inj τ hτ))
  have he_eq : (e.toContinuousLinearEquiv : E →L[ℝ] E) = gram τ := by
    ext x
    change e x = (ContinuousLinearMap.adjoint (M τ)) (M τ x)
    exact congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
  have hinv_eq : (gram τ).inverse = (e.toContinuousLinearEquiv.symm : E →L[ℝ] E) := by
    rw [← he_eq, ContinuousLinearMap.inverse_equiv]
  ext z
  have hmp := congrArg (fun L : Z →ₗ[ℝ] E ↦ L z)
    (moorePenroseInverse_eq_inv_comp_adjoint (M := (M τ).toLinearMap) (hM_inj τ hτ))
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [← hmp]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinv_eq]
  rfl

end MoorePenroseNormalEquations

section LeastSquaresIFT

variable {E Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
private lemma spatial_fderiv_eq {φ : E → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU_open : IsOpen U) (hJ_open : IsOpen J)
    (hφ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    {y : E} (hy : y ∈ U) {τ : ℝ} (hτ : τ ∈ J) :
    fderiv ℝ (fun u ↦ φ u τ) y =
      (fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (y, τ)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (HasFDerivAt.comp (g := fun p : E × ℝ ↦ φ p.1 p.2) (f := fun u : E ↦ (u, τ)) y
    ((hφ.differentiableOn one_ne_zero).differentiableAt
      ((hU_open.prod hJ_open).mem_nhds ⟨hy, hτ⟩)).hasFDerivAt
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const τ y))).fderiv

/-- Joint `C¹` regularity on `(Set.univ ×ˢ J) ×ˢ U` of the least-squares stationarity map
`G ((z, τ), y) = (∂φ/∂x(y, τ))† (φ(y, τ) - z)`. -/
private lemma contDiff_lsq_stationarity {φ : E → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU_open : IsOpen U)
    (hφ : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J)) :
    ContDiffOn ℝ 1 (fun q : (Z × ℝ) × E ↦
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u q.1.2) q.2) (φ q.2 q.1.2 - q.1.1))
      ((Set.univ ×ˢ J) ×ˢ U) := by
  have hφ1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J) := hφ.of_le (by norm_num)
  have hfd_left : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ fderiv ℝ (fun u ↦ φ u p.2) p.1) (U ×ˢ J) :=
    hφ.fderiv_left hU_open
  have harg : ContDiff ℝ 1 (fun q : (Z × ℝ) × E ↦ (q.2, q.1.2)) :=
    contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have harg_maps : Set.MapsTo (fun q : (Z × ℝ) × E ↦ (q.2, q.1.2))
      ((Set.univ ×ˢ J) ×ˢ U) (U ×ˢ J) := fun _ hq ↦ ⟨hq.2, hq.1.2⟩
  have hcomp_inl : ContDiffOn ℝ 1 (fun q : (Z × ℝ) × E ↦ fderiv ℝ (fun u ↦ φ u q.1.2) q.2)
      ((Set.univ ×ˢ J) ×ˢ U) :=
    hfd_left.comp harg.contDiffOn harg_maps
  have hadj_clm : ContDiff ℝ 1 (fun A : E →L[ℝ] Z ↦ ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] Z) ≃ₗᵢ⋆[ℝ] (Z →L[ℝ] E)).toContinuousLinearEquiv.contDiff
  have hres : ContDiffOn ℝ 1 (fun q : (Z × ℝ) × E ↦ φ q.2 q.1.2 - q.1.1)
      ((Set.univ ×ˢ J) ×ˢ U) :=
    (hφ1.comp harg.contDiffOn harg_maps).sub (contDiff_fst.comp contDiff_fst).contDiffOn
  exact (hadj_clm.comp_contDiffOn hcomp_inl).clm_apply hres

/-- Derivative of the least-squares stationarity map at a zero residual point `((φ x₀ t₀, t₀), x₀)`
with `(x₀, t₀) ∈ U ×ˢ J` with respect to the state variable `y` equals `M† ∘ M` where
`M = ∂φ/∂x(x₀, t₀)`. -/
private lemma hasFDerivAt_lsq_stationarity_state {φ : E → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU_open : IsOpen U)
    (hφ : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    {x₀ : E} (hx₀ : x₀ ∈ U) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    HasFDerivAt
      (fun y : E ↦
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u t₀) y) (φ y t₀ - φ x₀ t₀))
      ((ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u t₀) x₀)).comp
        (fderiv ℝ (fun u ↦ φ u t₀) x₀)) x₀ := by
  have hφ1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J) := hφ.of_le (by norm_num)
  have hfd_left : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ fderiv ℝ (fun u ↦ φ u p.2) p.1) (U ×ˢ J) :=
    hφ.fderiv_left hU_open
  have hA_cd : ContDiffOn ℝ 1 (fun y : E ↦
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u t₀) y)) U := by
    have hcomp_inl : ContDiffOn ℝ 1 (fun y : E ↦ fderiv ℝ (fun u ↦ φ u t₀) y) U :=
      hfd_left.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ ⟨hy, ht₀⟩
    exact ((ContinuousLinearMap.adjoint : (E →L[ℝ] Z) ≃ₗᵢ⋆[ℝ]
      (Z →L[ℝ] E)).toContinuousLinearEquiv.contDiff).comp_contDiffOn hcomp_inl
  have hA_hd := ((hA_cd.differentiableOn one_ne_zero).differentiableAt
    (hU_open.mem_nhds hx₀)).hasFDerivAt
  have hres_hd : HasFDerivAt (fun y : E ↦ φ y t₀ - φ x₀ t₀)
      (fderiv ℝ (fun u ↦ φ u t₀) x₀) x₀ := by
    have hφ_slice : DifferentiableAt ℝ (fun u ↦ φ u t₀) x₀ :=
      ((hφ1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hy ↦ ⟨hy, ht₀⟩).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hx₀)
    simpa using hφ_slice.hasFDerivAt.sub_const (φ x₀ t₀)
  have hprod := hA_hd.clm_apply hres_hd
  simpa [sub_self, ContinuousLinearMap.flip_apply] using hprod

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- Convergence of the least-squares left inverse `φL z τ → x₀` as `(z, τ) → (φ x₀ t₀, t₀)` within
`τ ∈ Icc t₁ T`, by compactness of `closure 𝒳 ⊆ U`, continuity of `φ` on open `U ×ˢ J`, and
injectivity of `φ(·, t₀)` on `closure 𝒳`. -/
private lemma tendsto_lsq_of_compact_inj
    {𝒳 : Set E} (hK : IsCompact (closure 𝒳))
    {U : Set E} {J : Set ℝ} (hU_open : IsOpen U) (h𝒳U : closure 𝒳 ⊆ U) (hJ_open : IsOpen J)
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {t₁ T : ℝ}
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    {x₀ : E} (hx₀ : x₀ ∈ closure 𝒳) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hφ_inj0 : Set.InjOn (fun y ↦ φ y t₀) (closure 𝒳))
    (hφL : IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc t₁ T)) :
    ∀ W ∈ 𝓝 x₀, ∀ᶠ p : Z × ℝ in 𝓝 (φ x₀ t₀, t₀), p.2 ∈ Set.Icc t₁ T → φL p.1 p.2 ∈ W := by
  intro W hW
  obtain ⟨V, hVW, hV_open, hx₀_V⟩ := mem_nhds_iff.mp hW
  have hKV : IsCompact (closure 𝒳 \ V) := hK.diff hV_open
  by_cases hne : (closure 𝒳 \ V).Nonempty
  · have hφ_t₀ : ContinuousOn (fun y : E ↦ φ y t₀) (closure 𝒳 \ V) :=
      hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨h𝒳U hy.1, ht₀⟩
    have hcont_dist : ContinuousOn (fun y : E ↦ ‖φ x₀ t₀ - φ y t₀‖) (closure 𝒳 \ V) :=
      (continuousOn_const.sub hφ_t₀).norm
    obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := hKV.exists_isMinOn hne hcont_dist
    have hδ_pos : 0 < ‖φ x₀ t₀ - φ y₁ t₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hy₁_mem.2 ?_
      have heq : y₁ = x₀ := hφ_inj0 hy₁_mem.1 hx₀ (sub_eq_zero.mp h0).symm
      rwa [heq]
    set δ : ℝ := ‖φ x₀ t₀ - φ y₁ t₀‖
    have hcont_unif : ∀ᶠ τ : ℝ in 𝓝 t₀, ∀ y ∈ closure 𝒳, ‖φ y τ - φ y t₀‖ < δ / 4 := by
      refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
      have hφ_at : ContinuousAt (fun p : E × ℝ ↦ φ p.1 p.2) (y, t₀) :=
        hφ_cont.continuousAt ((hU_open.prod hJ_open).mem_nhds ⟨h𝒳U hy, ht₀⟩)
      have hc1 : ContinuousAt (fun q : ℝ × E ↦ φ q.2 q.1) (t₀, y) :=
        ContinuousAt.comp (g := fun p : E × ℝ ↦ φ p.1 p.2) (f := fun q : ℝ × E ↦ (q.2, q.1))
          (x := (t₀, y)) hφ_at (continuous_snd.prodMk continuous_fst).continuousAt
      have hc2 : ContinuousAt (fun q : ℝ × E ↦ φ q.2 t₀) (t₀, y) :=
        ContinuousAt.comp (g := fun p : E × ℝ ↦ φ p.1 p.2) (f := fun q : ℝ × E ↦ (q.2, t₀))
          (x := (t₀, y)) hφ_at (continuous_snd.prodMk continuous_const).continuousAt
      have hc : ContinuousAt (fun q : ℝ × E ↦ ‖φ q.2 q.1 - φ q.2 t₀‖) (t₀, y) :=
        (hc1.sub hc2).norm
      have h0 : (fun q : ℝ × E ↦ ‖φ q.2 q.1 - φ q.2 t₀‖) (t₀, y) ∈ Set.Iio (δ / 4) := by
        change ‖φ y t₀ - φ y t₀‖ < δ / 4
        simp [div_pos hδ_pos (by norm_num : (0 : ℝ) < 4)]
      exact hc.eventually (isOpen_Iio.mem_nhds h0)
    have hz_near : ∀ᶠ z : Z in 𝓝 (φ x₀ t₀), ‖z - φ x₀ t₀‖ < δ / 4 := by
      have hc : Continuous (fun z : Z ↦ ‖z - φ x₀ t₀‖) :=
        (continuous_id.sub continuous_const).norm
      have h0 : (fun z : Z ↦ ‖z - φ x₀ t₀‖) (φ x₀ t₀) ∈ Set.Iio (δ / 4) := by
        change ‖φ x₀ t₀ - φ x₀ t₀‖ < δ / 4
        simp [div_pos hδ_pos (by norm_num : (0 : ℝ) < 4)]
      exact (hc.continuousAt (x := φ x₀ t₀)).eventually (isOpen_Iio.mem_nhds h0)
    have hprod_ev : ∀ᶠ p : Z × ℝ in 𝓝 (φ x₀ t₀, t₀),
        ‖p.1 - φ x₀ t₀‖ < δ / 4 ∧ ∀ y ∈ closure 𝒳, ‖φ y p.2 - φ y t₀‖ < δ / 4 := by
      rw [nhds_prod_eq]
      exact hz_near.prod_mk hcont_unif
    filter_upwards [hprod_ev] with p ⟨hzp, hτp⟩ hpI
    obtain ⟨hmem, hmin⟩ := (isLeastSquaresLeftInverse_iff.mp hφL) p.2 hpI p.1
    by_contra hnotW
    have hnotV : φL p.1 p.2 ∉ V := fun hV ↦ hnotW (hVW hV)
    have hδ_le : δ ≤ ‖φ x₀ t₀ - φ (φL p.1 p.2) t₀‖ := hy₁_min ⟨hmem, hnotV⟩
    have hupper : ‖p.1 - φ x₀ p.2‖ < δ / 2 := by
      have h1 : p.1 - φ x₀ p.2 = (p.1 - φ x₀ t₀) - (φ x₀ p.2 - φ x₀ t₀) := by abel
      rw [h1]
      calc ‖(p.1 - φ x₀ t₀) - (φ x₀ p.2 - φ x₀ t₀)‖
          ≤ ‖p.1 - φ x₀ t₀‖ + ‖φ x₀ p.2 - φ x₀ t₀‖ := norm_sub_le _ _
        _ < δ / 4 + δ / 4 := add_lt_add hzp (hτp x₀ hx₀)
        _ = δ / 2 := by ring
    have hlower : δ / 2 < ‖p.1 - φ (φL p.1 p.2) p.2‖ := by
      have htri : φ x₀ t₀ - φ (φL p.1 p.2) t₀ =
          (p.1 - φ (φL p.1 p.2) p.2) - (p.1 - φ x₀ t₀) +
            (φ (φL p.1 p.2) p.2 - φ (φL p.1 p.2) t₀) := by abel
      have hle1 : δ ≤ ‖p.1 - φ (φL p.1 p.2) p.2‖ + ‖p.1 - φ x₀ t₀‖ +
          ‖φ (φL p.1 p.2) p.2 - φ (φL p.1 p.2) t₀‖ := by
        calc δ ≤ ‖φ x₀ t₀ - φ (φL p.1 p.2) t₀‖ := hδ_le
          _ ≤ ‖(p.1 - φ (φL p.1 p.2) p.2) - (p.1 - φ x₀ t₀)‖ +
              ‖φ (φL p.1 p.2) p.2 - φ (φL p.1 p.2) t₀‖ := by rw [htri]; exact norm_add_le _ _
          _ ≤ ‖p.1 - φ (φL p.1 p.2) p.2‖ + ‖p.1 - φ x₀ t₀‖ +
              ‖φ (φL p.1 p.2) p.2 - φ (φL p.1 p.2) t₀‖ :=
                add_le_add_left (norm_sub_le _ _) _
      linarith [hzp, hτp (φL p.1 p.2) hmem]
    have hsq : ‖p.1 - φ (φL p.1 p.2) p.2‖ ^ 2 ≤ ‖p.1 - φ x₀ p.2‖ ^ 2 := hmin x₀ hx₀
    nlinarith [norm_nonneg (p.1 - φ (φL p.1 p.2) p.2), norm_nonneg (p.1 - φ x₀ p.2)]
  · refine Filter.Eventually.of_forall fun p hpI ↦ ?_
    obtain ⟨hmem, _⟩ := (isLeastSquaresLeftInverse_iff.mp hφL) p.2 hpI p.1
    by_contra hnotW
    exact hne ⟨φL p.1 p.2, hmem, fun hV ↦ hnotW (hVW hV)⟩

/-- **IFT Regularity and Moore–Penrose Jacobian of the Least-Squares Left Inverse** (Proposition 4,
Step 2): near `(φ x₀ t₀, t₀)` with `x₀ ∈ 𝒳` open, `closure 𝒳 ⊆ U` compact, `[t₁, T] ⊆ J`,
`U` and `J` open, `φ` jointly `C²` on `U ×ˢ J`, `φ(·, t₀)` injective on `closure 𝒳`, and
`∂φ/∂x(x₀, t₀)` injective, the least-squares left inverse `φL` coincides on `V ∩ (Z × [t₁, T])`
with a `C¹` implicit function `ψ_loc` whose `z`-derivative at `φ x₀ t₀` is the Moore–Penrose
pseudoinverse `(∂φ/∂x(x₀, t₀))⁺`. -/
theorem leastSquaresLeftInverse_local_contDiff_and_fderiv
    {𝒳 : Set E} (h𝒳_open : IsOpen 𝒳) (h𝒳_cpt : IsCompact (closure 𝒳))
    {φ : E → ℝ → Z} {φL : Z → ℝ → E}
    {U : Set E} {J : Set ℝ} {t₁ T : ℝ}
    (hU_open : IsOpen U) (h𝒳U : closure 𝒳 ⊆ U) (hJ_open : IsOpen J)
    (hIccJ : Set.Icc t₁ T ⊆ J)
    (hφ : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    {x₀ : E} {t₀ : ℝ}
    (hx₀ : x₀ ∈ 𝒳) (ht₀ : t₀ ∈ Set.Icc t₁ T)
    (hφ_inj : ∀ τ ∈ Set.Icc t₁ T, Set.InjOn (fun y ↦ φ y τ) (closure 𝒳))
    (hφ_imm : Function.Injective (fderiv ℝ (fun y ↦ φ y t₀) x₀))
    (hφL : IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc t₁ T)) :
    ∃ V : Set (Z × ℝ), IsOpen V ∧ (φ x₀ t₀, t₀) ∈ V ∧ ∃ ψ_loc : Z × ℝ → E,
      ContDiffOn ℝ 1 ψ_loc V ∧
      (∀ p ∈ V, p.2 ∈ Set.Icc t₁ T → φL p.1 p.2 = ψ_loc p) ∧
      HasFDerivAt (fun z ↦ ψ_loc (z, t₀))
        ((fderiv ℝ (fun y ↦ φ y t₀) x₀).toLinearMap.moorePenroseInverse.toContinuousLinearMap)
        (φ x₀ t₀) ∧
      HasFDerivAt (fun z ↦ φL z t₀)
        ((fderiv ℝ (fun y ↦ φ y t₀) x₀).toLinearMap.moorePenroseInverse.toContinuousLinearMap)
        (φ x₀ t₀) := by
  let z₀ : Z := φ x₀ t₀
  let M : E →L[ℝ] Z := fderiv ℝ (fun y ↦ φ y t₀) x₀
  let G : (Z × ℝ) × E → E := fun q ↦
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u q.1.2) q.2) (φ q.2 q.1.2 - q.1.1)
  have hx₀U : x₀ ∈ U := h𝒳U (subset_closure hx₀)
  have ht₀J : t₀ ∈ J := hIccJ ht₀
  have hG_cd : ContDiffOn ℝ 1 G ((Set.univ ×ˢ J) ×ˢ U) :=
    contDiff_lsq_stationarity hU_open hφ
  have hG_at : ContDiffAt ℝ 1 G ((z₀, t₀), x₀) :=
    hG_cd.contDiffAt (((isOpen_univ.prod hJ_open).prod hU_open).mem_nhds
      ⟨⟨Set.mem_univ z₀, ht₀J⟩, hx₀U⟩)
  have hG_zero : G ((z₀, t₀), x₀) = 0 := by simp [G, z₀]
  have hG_inr : fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inr ℝ (Z × ℝ) E =
      (ContinuousLinearMap.adjoint M).comp M := by
    have hcomp : HasFDerivAt (fun y : E ↦ G ((z₀, t₀), y))
        (fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inr ℝ (Z × ℝ) E) x₀ :=
      HasFDerivAt.comp (g := G) (f := fun y : E ↦ ((z₀, t₀), y)) x₀
        (hG_at.differentiableAt one_ne_zero).hasFDerivAt
        ((hasFDerivAt_const (z₀, t₀) x₀).prodMk (hasFDerivAt_id x₀))
    exact hcomp.unique (hasFDerivAt_lsq_stationarity_state hU_open hφ hx₀U ht₀J)
  let gramEquiv : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofInjectiveEndo (M.toLinearMap.adjoint.comp M.toLinearMap)
      (adjoint_comp_injective_of_injective hφ_imm)
  have hgram_eq : (gramEquiv.toContinuousLinearEquiv : E →L[ℝ] E) =
      (ContinuousLinearMap.adjoint M).comp M := by
    ext v
    change gramEquiv v = (ContinuousLinearMap.adjoint M) (M v)
    exact congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) v
  have hinv_inr :
      (fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inr ℝ (Z × ℝ) E).IsInvertible := by
    rw [hG_inr, ← hgram_eq]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ_loc : Z × ℝ → E := hG_at.implicitFunction one_ne_zero hinv_inr
  have hψ_cdAt : ContDiffAt ℝ 1 ψ_loc (z₀, t₀) :=
    hG_at.contDiffAt_implicitFunction one_ne_zero hinv_inr
  have hψ_eq_iff := hG_at.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv_inr
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hψ_cdAt.contDiffOn (m := 1) le_rfl (by simp)
  have hU₁_ev : ∀ᶠ p : Z × ℝ in 𝓝 (z₀, t₀), p ∈ U₁ := hU₁_nhds
  rw [nhds_prod_eq] at hψ_eq_iff
  obtain ⟨U₂, hU₂_nhds, W, hW_nhds, hUW⟩ := Filter.eventually_prod_iff.mp hψ_eq_iff
  have hW' : {y : E | W y} ∩ 𝒳 ∈ 𝓝 x₀ := Filter.inter_mem hW_nhds (h𝒳_open.mem_nhds hx₀)
  have hlsq_mem := tendsto_lsq_of_compact_inj h𝒳_cpt hU_open h𝒳U hJ_open hφ.continuousOn
    (subset_closure hx₀) ht₀J (hφ_inj t₀ ht₀) hφL ({y : E | W y} ∩ 𝒳) hW'
  have hV_nhds : {p : Z × ℝ | p ∈ U₁ ∧ U₂ p ∧
      (p.2 ∈ Set.Icc t₁ T → φL p.1 p.2 ∈ {y : E | W y} ∩ 𝒳)} ∈ 𝓝 (z₀, t₀) :=
    Filter.inter_mem hU₁_ev (Filter.inter_mem hU₂_nhds hlsq_mem)
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hV_nhds
  have hagree : ∀ p ∈ V, p.2 ∈ Set.Icc t₁ T → φL p.1 p.2 = ψ_loc p := by
    intro p hp hpI
    obtain ⟨_, hpU₂, hpW𝒳⟩ := hV_sub hp
    have hmem_W𝒳 := hpW𝒳 hpI
    have hloc_min : IsLocalMin (fun y : E ↦ ‖φ y p.2 - p.1‖ ^ 2) (φL p.1 p.2) := by
      refine Filter.eventually_of_mem (h𝒳_open.mem_nhds hmem_W𝒳.2) fun y hy ↦ ?_
      have hmin := ((isLeastSquaresLeftInverse_iff.mp hφL) p.2 hpI p.1).2 y (subset_closure hy)
      simpa only [norm_sub_rev] using hmin
    have hφ_slice : DifferentiableAt ℝ (fun y : E ↦ φ y p.2) (φL p.1 p.2) := by
      have hφ_at : DifferentiableAt ℝ (fun q : E × ℝ ↦ φ q.1 q.2) (φL p.1 p.2, p.2) :=
        (hφ.differentiableOn (by norm_num)).differentiableAt
          ((hU_open.prod hJ_open).mem_nhds ⟨h𝒳U (subset_closure hmem_W𝒳.2), hIccJ hpI⟩)
      exact (HasFDerivAt.comp (g := fun q : E × ℝ ↦ φ q.1 q.2) (f := fun y : E ↦ (y, p.2))
        (φL p.1 p.2) hφ_at.hasFDerivAt
        ((hasFDerivAt_id (φL p.1 p.2)).prodMk (hasFDerivAt_const p.2 _))).differentiableAt
    have hsq_deriv : HasFDerivAt (fun y : E ↦ ‖φ y p.2 - p.1‖ ^ 2)
        (((2 : ℕ) • innerSL ℝ (φ (φL p.1 p.2) p.2 - p.1)).comp
          (fderiv ℝ (fun y : E ↦ φ y p.2) (φL p.1 p.2))) (φL p.1 p.2) :=
      HasFDerivAt.comp (g := fun z : Z ↦ ‖z - p.1‖ ^ 2) (f := fun y : E ↦ φ y p.2) (φL p.1 p.2)
        (TauCeti.hasFDerivAt_norm_sq_sub p.1 (φ (φL p.1 p.2) p.2)) hφ_slice.hasFDerivAt
    have hcrit : (((2 : ℕ) • innerSL ℝ (φ (φL p.1 p.2) p.2 - p.1)).comp
        (fderiv ℝ (fun y : E ↦ φ y p.2) (φL p.1 p.2))) = 0 :=
      hloc_min.hasFDerivAt_eq_zero hsq_deriv
    have hG_eq : G (p, φL p.1 p.2) = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcrit
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        zero_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hv
      rw [inner_zero_left]
      change ⟪ContinuousLinearMap.adjoint (fderiv ℝ (fun u ↦ φ u p.2) (φL p.1 p.2))
        (φ (φL p.1 p.2) p.2 - p.1), v⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact hv
    exact ((hUW hpU₂ hmem_W𝒳.1).mp (hG_eq.trans hG_zero.symm)).symm
  have hψ_fderiv : HasFDerivAt (fun z : Z ↦ ψ_loc (z, t₀))
      (M.toLinearMap.moorePenroseInverse.toContinuousLinearMap) z₀ := by
    have hstrict := hG_at.hasStrictFDerivAt_implicitFunction one_ne_zero hinv_inr
    have hcomp := HasFDerivAt.comp (g := ψ_loc) (f := fun z : Z ↦ (z, t₀)) z₀ hstrict.hasFDerivAt
      ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const t₀ z₀))
    have hGz : HasFDerivAt (fun z : Z ↦ G ((z, t₀), x₀)) (-ContinuousLinearMap.adjoint M) z₀ := by
      have hlin : (fun z : Z ↦ G ((z, t₀), x₀)) =
          fun z ↦ ContinuousLinearMap.adjoint M (φ x₀ t₀) + (-ContinuousLinearMap.adjoint M) z := by
        ext z; simp [G, M, sub_eq_add_neg]
      rw [hlin]
      have hadd := (hasFDerivAt_const (ContinuousLinearMap.adjoint M (φ x₀ t₀)) z₀).add
        (-ContinuousLinearMap.adjoint M).hasFDerivAt
      rwa [zero_add] at hadd
    have hGz_eq : (fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inl ℝ (Z × ℝ) E) ∘L
        ContinuousLinearMap.inl ℝ Z ℝ = -ContinuousLinearMap.adjoint M := by
      have hc : HasFDerivAt (fun z : Z ↦ G ((z, t₀), x₀))
          ((fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inl ℝ (Z × ℝ) E) ∘L
            ContinuousLinearMap.inl ℝ Z ℝ) z₀ := by
        have h1_prod : HasFDerivAt (fun z : Z ↦ ((z, t₀), x₀))
            (((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] ℝ)).prod (0 : Z →L[ℝ] E)) z₀ :=
          ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const t₀ z₀)).prodMk (hasFDerivAt_const x₀ z₀)
        have h1_eq : ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] ℝ)).prod (0 : Z →L[ℝ] E) =
            (ContinuousLinearMap.inl ℝ (Z × ℝ) E) ∘L ContinuousLinearMap.inl ℝ Z ℝ := by
          ext z <;> simp
        rw [h1_eq] at h1_prod
        simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using
          (hG_at.differentiableAt one_ne_zero).hasFDerivAt.comp z₀ h1_prod
      exact hc.unique hGz
    have hderiv_eq :
        (-((fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inr ℝ (Z × ℝ) E).inverse ∘L
          (fderiv ℝ G ((z₀, t₀), x₀) ∘L ContinuousLinearMap.inl ℝ (Z × ℝ) E))) ∘L
          ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] ℝ)) =
          M.toLinearMap.moorePenroseInverse.toContinuousLinearMap := by
      have hinl_eq : (ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] ℝ) =
          ContinuousLinearMap.inl ℝ Z ℝ := by ext z <;> simp
      rw [hinl_eq, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, hGz_eq, hG_inr,
        ← hgram_eq, ContinuousLinearMap.inverse_equiv]
      ext z
      have hmp := congrArg (fun L : Z →ₗ[ℝ] E ↦ L z)
        (moorePenroseInverse_eq_inv_comp_adjoint (M := M.toLinearMap) hφ_imm)
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_neg,
        LinearMap.coe_toContinuousLinearMap']
      rw [← hmp]
      rfl
    rw [hderiv_eq] at hcomp
    exact hcomp
  have hφL_fderiv : HasFDerivAt (fun z : Z ↦ φL z t₀)
      (M.toLinearMap.moorePenroseInverse.toContinuousLinearMap) z₀ := by
    refine hψ_fderiv.congr_of_eventuallyEq ?_
    have hopen_slice : IsOpen {z : Z | (z, t₀) ∈ V} :=
      hV_open.preimage (continuous_id.prodMk continuous_const)
    refine Filter.eventually_of_mem (hopen_slice.mem_nhds hV_mem) fun z hz ↦ ?_
    exact hagree (z, t₀) hz ht₀
  exact ⟨V, hV_open, hV_mem, ψ_loc, hU₁_cd.mono fun p hp ↦ (hV_sub hp).1, hagree,
    hψ_fderiv, hφL_fderiv⟩

end LeastSquaresIFT

end LeastSquaresAndMoorePenrose

/-! ### Part 3: PEBO Gramian and Step-3 Local Identifiability (`prop:id`) -/

section PeboGramian

section GeneralGramian

variable {F Z : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **General Gramian operator over `[t₁, T]`**:
`W[t₁, T] = ∫_{t₁}^T G(τ)† ∘ G(τ) dτ` for `G : ℝ → (Z →L[ℝ] F)`. -/
noncomputable def gramianOp (G : ℝ → (Z →L[ℝ] F)) (t₁ T : ℝ) : Z →L[ℝ] Z :=
  ∫ τ in t₁..T, (G τ).adjoint.comp (G τ)

theorem gramianOp_def (G : ℝ → (Z →L[ℝ] F)) (t₁ T : ℝ) :
    gramianOp G t₁ T = ∫ τ in t₁..T, (G τ).adjoint.comp (G τ) := by rfl

/-- Quadratic form identity for `gramianOp`:
`⟪v, gramianOp G t₁ T v⟫ = ∫ τ in t₁..T, ‖G τ v‖ ^ 2`. -/
theorem gramianOp_inner_self
    {G : ℝ → (Z →L[ℝ] F)} {t₁ T : ℝ}
    (hint : IntervalIntegrable (fun τ ↦ (G τ).adjoint.comp (G τ)) volume t₁ T) (v : Z) :
    ⟪v, gramianOp G t₁ T v⟫_ℝ = ∫ τ in t₁..T, ‖G τ v‖ ^ 2 := by
  let ev : (Z →L[ℝ] Z) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ Z v)
  have hcomm : ev (∫ τ in t₁..T, (G τ).adjoint.comp (G τ)) =
      ∫ τ in t₁..T, ev ((G τ).adjoint.comp (G τ)) :=
    (ev.intervalIntegral_comp_comm hint).symm
  rw [gramianOp_def]
  change ev (∫ τ in t₁..T, (G τ).adjoint.comp (G τ)) = _
  rw [hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Symmetry of `gramianOp`: `⟪u, W v⟫ = ⟪W u, v⟫`. -/
private lemma gramianOp_inner_symm
    {G : ℝ → (Z →L[ℝ] F)} {t₁ T : ℝ}
    (hint : IntervalIntegrable (fun τ ↦ (G τ).adjoint.comp (G τ)) volume t₁ T) (u v : Z) :
    ⟪u, gramianOp G t₁ T v⟫_ℝ = ⟪gramianOp G t₁ T u, v⟫_ℝ := by
  let ev₁ : (Z →L[ℝ] Z) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ Z v)
  let ev₂ : (Z →L[ℝ] Z) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ Z u)
  rw [gramianOp_def]
  conv_rhs => rw [real_inner_comm]
  change ev₁ (∫ τ in t₁..T, (G τ).adjoint.comp (G τ)) =
    ev₂ (∫ τ in t₁..T, (G τ).adjoint.comp (G τ))
  rw [← ev₁.intervalIntegral_comp_comm hint, ← ev₂.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [ev₁, ev₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Positive semidefiniteness of `gramianOp` for `t₁ ≤ T`. -/
private lemma gramianOp_inner_self_nonneg
    {G : ℝ → (Z →L[ℝ] F)} {t₁ T : ℝ} (ht : t₁ ≤ T)
    (hint : IntervalIntegrable (fun τ ↦ (G τ).adjoint.comp (G τ)) volume t₁ T) (v : Z) :
    0 ≤ ⟪v, gramianOp G t₁ T v⟫_ℝ := by
  rw [gramianOp_inner_self hint v]
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg _

/-- **Characterization of Gramian nonsingularity**: for `t₁ ≤ T` and an integrable Gramian
integrand, `gramianOp G t₁ T` is injective if and only if it is strictly positive definite
(`∀ v ≠ 0, 0 < ⟪v, W v⟫`). -/
theorem gramianOp_injective_iff_posDef
    {G : ℝ → (Z →L[ℝ] F)} {t₁ T : ℝ} (ht : t₁ ≤ T)
    (hint : IntervalIntegrable (fun τ ↦ (G τ).adjoint.comp (G τ)) volume t₁ T) :
    Function.Injective (gramianOp G t₁ T) ↔
      ∀ v : Z, v ≠ 0 → 0 < ⟪v, gramianOp G t₁ T v⟫_ℝ := by
  let W := gramianOp G t₁ T
  constructor
  · intro hinj v hv
    refine lt_of_le_of_ne (gramianOp_inner_self_nonneg ht hint v) ?_
    intro h0
    have hWv : W v = 0 := by
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [inner_zero_right]
      have hquad : ∀ s : ℝ, 0 ≤ ⟪v + s • u, W (v + s • u)⟫_ℝ :=
        fun s ↦ gramianOp_inner_self_nonneg ht hint (v + s • u)
      have hexp : ∀ s : ℝ, ⟪v + s • u, W (v + s • u)⟫_ℝ =
          s ^ 2 * ⟪u, W u⟫_ℝ + 2 * s * ⟪u, W v⟫_ℝ := fun s ↦ by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right, ← h0,
          gramianOp_inner_symm hint v u, real_inner_comm (W v) u]
        simp only [conj_trivial]
        ring
      by_contra hne
      let s : ℝ := -(⟪u, W v⟫_ℝ) / (⟪u, W u⟫_ℝ + 1)
      have hden : 0 < ⟪u, W u⟫_ℝ + 1 := by
        linarith [gramianOp_inner_self_nonneg ht hint u]
      have hval := hquad s
      rw [hexp s] at hval
      have hneg : s ^ 2 * ⟪u, W u⟫_ℝ + 2 * s * ⟪u, W v⟫_ℝ < 0 := by
        have hcalc : s ^ 2 * ⟪u, W u⟫_ℝ + 2 * s * ⟪u, W v⟫_ℝ =
            -((⟪u, W v⟫_ℝ) ^ 2 * (⟪u, W u⟫_ℝ + 2) / (⟪u, W u⟫_ℝ + 1) ^ 2) := by
          simp only [s]; field_simp [hden.ne']; ring
        rw [hcalc]
        have hpos_num : 0 < (⟪u, W v⟫_ℝ) ^ 2 * (⟪u, W u⟫_ℝ + 2) :=
          mul_pos (sq_pos_of_ne_zero hne) (by linarith [gramianOp_inner_self_nonneg ht hint u])
        have hpos_den : 0 < (⟪u, W u⟫_ℝ + 1) ^ 2 := sq_pos_of_pos hden
        linarith [div_pos hpos_num hpos_den]
      linarith
    exact hv (hinj (hWv.trans (map_zero W).symm))
  · intro hpos
    refine (injective_iff_map_eq_zero W).mpr fun v hv ↦ ?_
    by_contra hne
    have hlt := hpos v hne
    rw [hv, inner_zero_right] at hlt
    exact lt_irrefl _ hlt

end GeneralGramian

section PeboExtGramian

variable {E F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **PEBO Gramian over `[t₁, T]` for any `C¹`-extended left inverse `φL`** (`prop:id`):
`W_Φ[t₁, T] = ∫_{t₁}^T G(τ)† ∘ G(τ) dτ` with
`G(τ) = (∂h/∂x)(x(τ)) ∘ (∂φL/∂z)(φ(x(τ), τ), τ)`. -/
noncomputable def peboExtGramian
    (h : E → F) (φ : E → ℝ → Z) (φL : Z → ℝ → E) (x : ℝ → E) (t₁ T : ℝ) : Z →L[ℝ] Z :=
  gramianOp (fun τ ↦ (fderiv ℝ h (x τ)).comp (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))) t₁ T

theorem peboExtGramian_def
    (h : E → F) (φ : E → ℝ → Z) (φL : Z → ℝ → E) (x : ℝ → E) (t₁ T : ℝ) :
    peboExtGramian h φ φL x t₁ T =
      gramianOp
        (fun τ ↦ (fderiv ℝ h (x τ)).comp (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))) t₁ T := by
  rfl

/-- Quadratic form identity for `peboExtGramian`:
`⟪v, peboExtGramian h φ φL x t₁ T v⟫ = ∫ τ in t₁..T, ‖G(τ) v‖ ^ 2`. -/
theorem peboExtGramian_inner_self
    {h : E → F} {φ : E → ℝ → Z} {φL : Z → ℝ → E} {x : ℝ → E} {t₁ T : ℝ}
    (hint : IntervalIntegrable
      (fun τ ↦
        ((fderiv ℝ h (x τ)).comp
          (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))).adjoint.comp
        ((fderiv ℝ h (x τ)).comp
          (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))))
      volume t₁ T) (v : Z) :
    ⟪v, peboExtGramian h φ φL x t₁ T v⟫_ℝ =
      ∫ τ in t₁..T,
        ‖((fderiv ℝ h (x τ)).comp (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))) v‖ ^ 2 :=
  gramianOp_inner_self hint v

/-- **Characterization of `peboExtGramian` nonsingularity**: for `t₁ ≤ T` and an integrable
Gramian integrand, `peboExtGramian h φ φL x t₁ T` is injective if and only if it is strictly
positive definite (`∀ v ≠ 0, 0 < ⟪v, W v⟫`). -/
theorem peboExtGramian_injective_iff_posDef
    {h : E → F} {φ : E → ℝ → Z} {φL : Z → ℝ → E} {x : ℝ → E} {t₁ T : ℝ}
    (ht : t₁ ≤ T)
    (hint : IntervalIntegrable
      (fun τ ↦
        ((fderiv ℝ h (x τ)).comp
          (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))).adjoint.comp
        ((fderiv ℝ h (x τ)).comp
          (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))))
      volume t₁ T) :
    Function.Injective (peboExtGramian h φ φL x t₁ T) ↔
      ∀ v : Z, v ≠ 0 → 0 < ⟪v, peboExtGramian h φ φL x t₁ T v⟫_ℝ :=
  gramianOp_injective_iff_posDef ht hint

end PeboExtGramian

/-- Shared local-`C¹`-approximation, MVT, and Gramian coercivity engine for local
identifiability of a regressor `Φ : Z → ℝ → F` from injectivity of `gramianOp L t₁ T`. -/
private lemma locallyIdentifiable_of_local_contDiff_gramian
    {F Z : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {Φ : Z → ℝ → F} {L : ℝ → (Z →L[ℝ] F)} {ζ : ℝ → Z} {θ : Z} {t₁ T : ℝ}
    (ht : t₁ < T)
    (hζ_cont : ContinuousOn ζ (Set.Icc t₁ T))
    (hL_cont : ContinuousOn L (Set.Icc t₁ T))
    (hW_inj : Function.Injective (gramianOp L t₁ T))
    (hloc : ∀ τ₀ ∈ Set.Icc t₁ T,
      ∃ U : Set (Z × ℝ), IsOpen U ∧ (ζ τ₀ + θ, τ₀) ∈ U ∧
        ∃ g : Z × ℝ → F, ContDiffOn ℝ 1 g U ∧
          (∀ τ ∈ Set.Icc t₁ T, ∀ u : Z, (ζ τ + u, τ) ∈ U → Φ u τ = g (ζ τ + u, τ)) ∧
          fderiv ℝ (fun z ↦ g (z, τ₀)) (ζ τ₀ + θ) = L τ₀) :
    IsLocallyIdentifiableAt Φ θ (Set.Icc t₁ T) := by
  have hadj_cont : Continuous (fun A : Z →L[ℝ] F ↦ ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint : (Z →L[ℝ] F) ≃ₗᵢ⋆[ℝ] (F →L[ℝ] Z)).continuous
  have hgram_cont : ContinuousOn (fun τ ↦ (L τ).adjoint.comp (L τ)) (Set.Icc t₁ T) :=
    (ContinuousLinearMap.compL ℝ Z F Z).continuous₂.comp_continuousOn
      ((hadj_cont.comp_continuousOn hL_cont).prodMk hL_cont)
  have hgram_int : IntervalIntegrable (fun τ ↦ (L τ).adjoint.comp (L τ)) volume t₁ T :=
    hgram_cont.intervalIntegrable_of_Icc ht.le
  have hW_pos : ∀ v : Z, v ≠ 0 → 0 < ⟪v, gramianOp L t₁ T v⟫_ℝ :=
    (gramianOp_injective_iff_posDef ht.le hgram_int).mp hW_inj
  -- Coercivity constant c > 0 on the unit sphere of finite-dimensional Z
  have hcoerc : ∃ c > (0 : ℝ), ∀ v : Z, c * ‖v‖ ^ 2 ≤ ∫ τ in t₁..T, ‖L τ v‖ ^ 2 := by
    by_cases hne : (Metric.sphere (0 : Z) 1).Nonempty
    · have hcont_q : Continuous (fun v : Z ↦ ⟪v, gramianOp L t₁ T v⟫_ℝ) :=
        continuous_id.inner (gramianOp L t₁ T).continuous
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : Z) 1).exists_isMinOn hne hcont_q.continuousOn
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_mem
      have hc_pos : 0 < ⟪v₀, gramianOp L t₁ T v₀⟫_ℝ := hW_pos v₀ hv₀_ne
      refine ⟨⟪v₀, gramianOp L t₁ T v₀⟫_ℝ, hc_pos, fun v ↦ ?_⟩
      rw [← gramianOp_inner_self hgram_int v]
      by_cases hv : v = 0
      · simp [hv]
      · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hle : ⟪v₀, gramianOp L t₁ T v₀⟫_ℝ ≤
            ⟪‖v‖⁻¹ • v, gramianOp L t₁ T (‖v‖⁻¹ • v)⟫_ℝ :=
          hv₀_min (by simp [norm_smul, inv_mul_cancel₀ hp.ne'])
        simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
        have hsimp : ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, gramianOp L t₁ T v⟫_ℝ) * ‖v‖ ^ 2 =
            ⟪v, gramianOp L t₁ T v⟫_ℝ := by
          field_simp [hp.ne']
        linarith
    · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · exfalso
        have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
        exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩
  obtain ⟨c, hc_pos, hc_bound⟩ := hcoerc
  set ε : ℝ := (1 / 2 : ℝ) * Real.sqrt (c / (T - t₁))
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hc_pos (sub_pos.mpr ht)))
  -- Uniform local C¹ approximation of u ↦ Φ u τ over τ ∈ [t₁, T]
  have hloc_approx : ∀ τ₀ ∈ Set.Icc t₁ T, ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ τ ∈ Set.Icc t₁ T, |τ - τ₀| < r →
        (∀ θ_hat ∈ Metric.ball θ δ,
          HasFDerivAt (fun u ↦ Φ u τ)
            (fderiv ℝ (fun u ↦ Φ u τ) θ_hat) θ_hat ∧
          ‖fderiv ℝ (fun u ↦ Φ u τ) θ_hat - L τ‖ ≤ ε) := by
    intro τ₀ hτ₀
    obtain ⟨U, hU_open, hU_mem', g, hg_cd, hg_agree, hg_fd0⟩ := hloc τ₀ hτ₀
    have hgd_cont : ContinuousOn (fun p : Z × ℝ ↦
        (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ Z ℝ)) U :=
      ((ContinuousLinearMap.compL ℝ Z (Z × ℝ) F).flip
        (ContinuousLinearMap.inl ℝ Z ℝ)).continuous.comp_continuousOn
        (hg_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl)
    have hgd_val0 : (fderiv ℝ g (ζ τ₀ + θ, τ₀)).comp (ContinuousLinearMap.inl ℝ Z ℝ) = L τ₀ := by
      have hslice : HasFDerivAt (fun z ↦ g (z, τ₀))
          ((fderiv ℝ g (ζ τ₀ + θ, τ₀)).comp (ContinuousLinearMap.inl ℝ Z ℝ)) (ζ τ₀ + θ) :=
        HasFDerivAt.comp (g := g) (f := fun z : Z ↦ (z, τ₀)) (ζ τ₀ + θ)
          (hg_cd.differentiableOn one_ne_zero (ζ τ₀ + θ, τ₀) hU_mem' |>.differentiableAt
            (hU_open.mem_nhds hU_mem')).hasFDerivAt
          ((hasFDerivAt_id (ζ τ₀ + θ)).prodMk (hasFDerivAt_const τ₀ (ζ τ₀ + θ)))
      rw [← hslice.fderiv, hg_fd0]
    have hopen_near : IsOpen {p : Z × ℝ | p ∈ U ∧
        ‖(fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀‖ < ε / 2} := by
      have hcont_sub : ContinuousOn (fun p : Z × ℝ ↦
          ‖(fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀‖) U :=
        (hgd_cont.sub continuousOn_const).norm
      exact hcont_sub.isOpen_inter_preimage hU_open isOpen_Iio
    have hmem_near : (ζ τ₀ + θ, τ₀) ∈ {p : Z × ℝ | p ∈ U ∧
        ‖(fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀‖ < ε / 2} :=
      ⟨hU_mem', by rw [hgd_val0, sub_self, norm_zero]; exact half_pos hε_pos⟩
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hopen_near _ hmem_near
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hζ_cont τ₀ hτ₀) (ρ / 2) (half_pos hρ_pos)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hL_cont τ₀ hτ₀) (ε / 2) (half_pos hε_pos)
    set r : ℝ := min ρ (min r₁ r₂)
    have hr_pos : 0 < r := lt_min hρ_pos (lt_min hr₁_pos hr₂_pos)
    refine ⟨ρ / 2, half_pos hρ_pos, r, hr_pos, fun τ hτ hτ_lt θ_hat hθ_hat ↦ ?_⟩
    have hτ_dist : dist τ τ₀ < r := by simpa [Real.dist_eq] using hτ_lt
    have hζ_lt : dist (ζ τ) (ζ τ₀) < ρ / 2 :=
      hr₁ hτ (hτ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hL_lt : dist (L τ) (L τ₀) < ε / 2 :=
      hr₂ hτ (hτ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hp_in_ball : (ζ τ + θ_hat, τ) ∈ Metric.ball (ζ τ₀ + θ, τ₀) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hτ_dist.trans_le (min_le_left _ _)⟩
      have hsub : (ζ τ + θ_hat) - (ζ τ₀ + θ) = (ζ τ - ζ τ₀) + (θ_hat - θ) := by abel
      rw [dist_eq_norm, hsub]
      have h1 : ‖ζ τ - ζ τ₀‖ < ρ / 2 := by simpa [dist_eq_norm] using hζ_lt
      have h2 : ‖θ_hat - θ‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ_hat
      calc ‖(ζ τ - ζ τ₀) + (θ_hat - θ)‖ ≤ ‖ζ τ - ζ τ₀‖ + ‖θ_hat - θ‖ := norm_add_le _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
        _ = ρ := by ring
    obtain ⟨hp_U, hgd_lt⟩ := hρ_ball hp_in_ball
    have hslice_g : HasFDerivAt (fun u : Z ↦ g (ζ τ + u, τ))
        ((fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ)) θ_hat := by
      have hg_diff := (hg_cd.differentiableOn one_ne_zero _ hp_U |>.differentiableAt
        (hU_open.mem_nhds hp_U)).hasFDerivAt
      have hmap : HasFDerivAt (fun u : Z ↦ (ζ τ + u, τ))
          (ContinuousLinearMap.inl ℝ Z ℝ) θ_hat := by
        have h1 : HasFDerivAt (fun u : Z ↦ ζ τ + u) (ContinuousLinearMap.id ℝ Z) θ_hat :=
          (hasFDerivAt_id θ_hat).const_add (ζ τ)
        have h2 : HasFDerivAt (fun _ : Z ↦ τ) (0 : Z →L[ℝ] ℝ) θ_hat := hasFDerivAt_const τ θ_hat
        have hinl : (ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] ℝ) =
            ContinuousLinearMap.inl ℝ Z ℝ := by ext v <;> simp
        simpa [hinl] using h1.prodMk h2
      exact hg_diff.comp θ_hat hmap
    have hev_eq : (fun u : Z ↦ Φ u τ) =ᶠ[𝓝 θ_hat] fun u : Z ↦ g (ζ τ + u, τ) := by
      have hopen_u : IsOpen {u : Z | (ζ τ + u, τ) ∈ U} :=
        hU_open.preimage ((continuous_const.add continuous_id).prodMk continuous_const)
      refine Filter.eventually_of_mem (hopen_u.mem_nhds hp_U) fun u hu ↦ ?_
      exact hg_agree τ hτ u hu
    have hfd_reg : HasFDerivAt (fun u ↦ Φ u τ)
        ((fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ)) θ_hat :=
      hslice_g.congr_of_eventuallyEq hev_eq
    refine ⟨hfd_reg.differentiableAt.hasFDerivAt, ?_⟩
    rw [hfd_reg.fderiv]
    have htri : (fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ =
        ((fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀) +
          (L τ₀ - L τ) := by abel
    rw [htri]
    have hL_norm : ‖L τ₀ - L τ‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hL_lt
    calc ‖((fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀) +
            (L τ₀ - L τ)‖
        ≤ ‖(fderiv ℝ g (ζ τ + θ_hat, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ) - L τ₀‖ +
            ‖L τ₀ - L τ‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hgd_lt.le hL_norm.le
      _ = ε := by ring
  -- Extract uniform δ > 0 over compact [t₁, T] by finite subcover
  have huniform : ∃ δ > (0 : ℝ), ∀ τ ∈ Set.Icc t₁ T, ∀ θ_hat ∈ Metric.ball θ δ,
      HasFDerivAt (fun u ↦ Φ u τ) (fderiv ℝ (fun u ↦ Φ u τ) θ_hat) θ_hat ∧
      ‖fderiv ℝ (fun u ↦ Φ u τ) θ_hat - L τ‖ ≤ ε := by
    choose δ_f hδ_f r_f hr_f hprop using hloc_approx
    have hcov : Set.Icc t₁ T ⊆ ⋃ τ₀ : {τ // τ ∈ Set.Icc t₁ T},
        Metric.ball τ₀.1 (r_f τ₀.1 τ₀.2) := fun τ hτ ↦
      Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hr_f τ hτ)⟩
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
      (fun τ₀ : {τ // τ ∈ Set.Icc t₁ T} ↦ Metric.ball τ₀.1 (r_f τ₀.1 τ₀.2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hmem : t₁ ∈ Set.Icc t₁ T := ⟨le_rfl, ht.le⟩
      have := hs hmem
      simp [h] at this
    set δ : ℝ := s.inf' hs_ne (fun τ₀ ↦ δ_f τ₀.1 τ₀.2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun τ₀ _ ↦ hδ_f τ₀.1 τ₀.2
    refine ⟨δ, hδ_pos, fun τ hτ θ_hat hθ_hat ↦ ?_⟩
    obtain ⟨τ₀, hτ₀_s, hτ_ball⟩ := Set.mem_iUnion₂.mp (hs hτ)
    have hδ_le : δ ≤ δ_f τ₀.1 τ₀.2 := Finset.inf'_le _ hτ₀_s
    have hθ_ball' : θ_hat ∈ Metric.ball θ (δ_f τ₀.1 τ₀.2) :=
      Metric.ball_subset_ball hδ_le hθ_hat
    have hτ_abs : |τ - τ₀.1| < r_f τ₀.1 τ₀.2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
    exact hprop τ₀.1 τ₀.2 τ hτ hτ_abs θ_hat hθ_ball'
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := huniform
  -- Apply MVT on Metric.ball θ δ and integrate over [t₁, T]
  rw [isLocallyIdentifiableAt_iff]
  refine ⟨δ, hδ_pos, fun θ_hat hθ_hat hmatch ↦ ?_⟩
  have hpointwise : ∀ τ ∈ Set.Icc t₁ T, ‖L τ (θ_hat - θ)‖ ≤ ε * ‖θ_hat - θ‖ := by
    intro τ hτ
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun u ↦ Φ u τ)
      (f' := fun u ↦ fderiv ℝ (fun w ↦ Φ w τ) u)
      (φ := L τ) (s := Metric.ball θ δ) (C := ε)
      (fun u hu ↦ (hδ_prop τ hτ u hu).1.hasFDerivWithinAt)
      (fun u hu ↦ (hδ_prop τ hτ u hu).2)
      (convex_ball θ δ) (Metric.mem_ball_self hδ_pos) hθ_hat
    rw [hmatch τ hτ, sub_self, zero_sub, norm_neg] at hmvt
    exact hmvt
  have hsq_le : ∀ τ ∈ Set.Icc t₁ T, ‖L τ (θ_hat - θ)‖ ^ 2 ≤ (ε * ‖θ_hat - θ‖) ^ 2 :=
    fun τ hτ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpointwise τ hτ) 2
  have hint_norm_sq : IntervalIntegrable (fun τ ↦ ‖L τ (θ_hat - θ)‖ ^ 2) volume t₁ T :=
    (((ContinuousLinearMap.apply ℝ F (θ_hat - θ)).continuous.comp_continuousOn hL_cont).norm.pow
      2).intervalIntegrable_of_Icc ht.le
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (ε * ‖θ_hat - θ‖) ^ 2) volume t₁ T :=
    intervalIntegrable_const
  have hint_le : ∫ τ in t₁..T, ‖L τ (θ_hat - θ)‖ ^ 2 ≤
      ∫ _ in t₁..T, (ε * ‖θ_hat - θ‖) ^ 2 :=
    intervalIntegral.integral_mono_on ht.le hint_norm_sq hint_const hsq_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hε_sq : (T - t₁) * ε ^ 2 = c / 4 := by
    have hpos_div : 0 ≤ c / (T - t₁) := (div_pos hc_pos (sub_pos.mpr ht)).le
    simp only [ε]
    rw [mul_pow, Real.sq_sqrt hpos_div]
    have hne : T - t₁ ≠ 0 := (sub_pos.mpr ht).ne'
    field_simp [hne]
    ring
  have hmain : c * ‖θ_hat - θ‖ ^ 2 ≤ (c / 4) * ‖θ_hat - θ‖ ^ 2 := by
    calc c * ‖θ_hat - θ‖ ^ 2
        ≤ ∫ τ in t₁..T, ‖L τ (θ_hat - θ)‖ ^ 2 := hc_bound (θ_hat - θ)
      _ ≤ (T - t₁) * (ε * ‖θ_hat - θ‖) ^ 2 := hint_le
      _ = ((T - t₁) * ε ^ 2) * ‖θ_hat - θ‖ ^ 2 := by ring
      _ = (c / 4) * ‖θ_hat - θ‖ ^ 2 := by rw [hε_sq]
  have hnorm_zero : ‖θ_hat - θ‖ = 0 := by
    have hsq0 : ‖θ_hat - θ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖θ_hat - θ‖]
    exact sq_eq_zero_iff.mp hsq0
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

section MoorePenroseGramian

variable {E F Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **PEBO regressor Gramian over `[t₁, T]`** using the Moore–Penrose pseudoinverse Jacobian:
`W_Φ[t₁, T] = ∫_{t₁}^T (∂h/∂x(x(τ)) ∘ ψ(x(τ), τ)⁺)† ∘ (∂h/∂x(x(τ)) ∘ ψ(x(τ), τ)⁺) dτ`. -/
noncomputable def peboGramian
    (h : E → F) (ψ : E → ℝ → (E →L[ℝ] Z)) (x : ℝ → E) (t₁ T : ℝ) : Z →L[ℝ] Z :=
  gramianOp
    (fun τ ↦
      (fderiv ℝ h (x τ)).comp
        (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap)
    t₁ T

theorem peboGramian_def
    (h : E → F) (ψ : E → ℝ → (E →L[ℝ] Z)) (x : ℝ → E) (t₁ T : ℝ) :
    peboGramian h ψ x t₁ T =
      ∫ τ in t₁..T,
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap).adjoint.comp
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap) := by rfl

/-- Quadratic form identity for the PEBO Gramian:
`⟪v, peboGramian h ψ x t₁ T v⟫ = ∫ τ in t₁..T, ‖(∂h/∂x(x(τ)) ∘ ψ(x(τ), τ)⁺) v‖ ^ 2`. -/
theorem peboGramian_inner_self
    {h : E → F} {ψ : E → ℝ → (E →L[ℝ] Z)} {x : ℝ → E} {t₁ T : ℝ}
    (hint : IntervalIntegrable
      (fun τ ↦
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap).adjoint.comp
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap))
      volume t₁ T) (v : Z) :
    ⟪v, peboGramian h ψ x t₁ T v⟫_ℝ =
      ∫ τ in t₁..T,
        ‖((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap) v‖ ^ 2 :=
  gramianOp_inner_self hint v

/-- **Characterization of Gramian nonsingularity**: for `t₁ ≤ T` and an integrable Gramian
integrand, `peboGramian h ψ x t₁ T` is injective if and only if it is strictly positive definite
(`∀ v ≠ 0, 0 < ⟪v, W v⟫`). -/
theorem peboGramian_injective_iff_posDef
    {h : E → F} {ψ : E → ℝ → (E →L[ℝ] Z)} {x : ℝ → E} {t₁ T : ℝ}
    (ht : t₁ ≤ T)
    (hint : IntervalIntegrable
      (fun τ ↦
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap).adjoint.comp
        ((fderiv ℝ h (x τ)).comp
          (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap))
      volume t₁ T) :
    Function.Injective (peboGramian h ψ x t₁ T) ↔
      ∀ v : Z, v ≠ 0 → 0 < ⟪v, peboGramian h ψ x t₁ T v⟫_ℝ :=
  gramianOp_injective_iff_posDef ht hint

/-- **Proposition 4 (Local Identifiability from Nonsingular Moore–Penrose PEBO Gramian)**:
If `φ` is jointly `C²` on `U ×ˢ J` with `U` and `J` open, `closure 𝒳 ⊆ U` compact, `[t₁, T] ⊆ J`,
`h` is `C¹`, `x(τ) ∈ 𝒳` on `[t₁, T]` with `t₁ < T`, `φ(x(τ), τ) = ζ(τ) + θ`, `φ(·, τ)` is injective
on `closure 𝒳` and an immersion at `x(τ)` for all `τ ∈ [t₁, T]`, `φL` is a least-squares left
inverse on `[t₁, T]`, and the PEBO Gramian `peboGramian` over `[t₁, T]` is injective, then the
PEBO regressor `peboRegressor h φL ζ` is locally identifiable at `θ` over `[t₁, T]`. -/
theorem locallyIdentifiable_of_peboGramian_injective
    {𝒳 : Set E} (h𝒳_open : IsOpen 𝒳) (h𝒳_cpt : IsCompact (closure 𝒳))
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {h : E → F}
    {U : Set E} {J : Set ℝ} {t₁ T : ℝ}
    (hU_open : IsOpen U) (h𝒳U : closure 𝒳 ⊆ U) (hJ_open : IsOpen J)
    (hIccJ : Set.Icc t₁ T ⊆ J)
    (hφ : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    (hh : ContDiff ℝ 1 h)
    {x : ℝ → E} {ζ : ℝ → Z} {θ : Z}
    (ht : t₁ < T)
    (hx_cont : ContinuousOn x (Set.Icc t₁ T))
    (hx_mem : ∀ τ ∈ Set.Icc t₁ T, x τ ∈ 𝒳)
    (hζ_cont : ContinuousOn ζ (Set.Icc t₁ T))
    (hfol : ∀ τ ∈ Set.Icc t₁ T, φ (x τ) τ = ζ τ + θ)
    (hφ_inj : ∀ τ ∈ Set.Icc t₁ T, Set.InjOn (fun y ↦ φ y τ) (closure 𝒳))
    (hφ_imm : ∀ τ ∈ Set.Icc t₁ T, Function.Injective (fderiv ℝ (fun y ↦ φ y τ) (x τ)))
    (hφL : IsLeastSquaresLeftInverse φ φL 𝒳 (Set.Icc t₁ T))
    (hW_inj : Function.Injective
      (peboGramian h (fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y) x t₁ T)) :
    IsLocallyIdentifiableAt (peboRegressor h φL ζ) θ (Set.Icc t₁ T) := by
  let ψ : E → ℝ → (E →L[ℝ] Z) := fun y τ ↦ fderiv ℝ (fun u ↦ φ u τ) y
  let L : ℝ → (Z →L[ℝ] F) := fun τ ↦
    (fderiv ℝ h (x τ)).comp (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap
  have hφ1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J) := hφ.of_le (by norm_num)
  have hψ_cont : ContinuousOn (fun τ ↦ ψ (x τ) τ) (Set.Icc t₁ T) := by
    have hfd_cont : ContinuousOn (fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2)) (U ×ˢ J) :=
      hφ1.continuousOn_fderiv_of_isOpen (hU_open.prod hJ_open) le_rfl
    have hcomp_cont : ContinuousOn (fun τ ↦
        ((ContinuousLinearMap.compL ℝ E (E × ℝ) Z).flip
          (ContinuousLinearMap.inl ℝ E ℝ))
          (fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x τ, τ)))
        (Set.Icc t₁ T) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) Z).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
        (hfd_cont.comp (hx_cont.prodMk continuousOn_id) fun τ hτ ↦
          ⟨h𝒳U (subset_closure (hx_mem τ hτ)), hIccJ hτ⟩)
    refine hcomp_cont.congr fun τ hτ ↦ ?_
    exact spatial_fderiv_eq hU_open hJ_open hφ1 (h𝒳U (subset_closure (hx_mem τ hτ))) (hIccJ hτ)
  have hmp_cont : ContinuousOn
      (fun τ ↦ (ψ (x τ) τ).toLinearMap.moorePenroseInverse.toContinuousLinearMap)
      (Set.Icc t₁ T) :=
    continuousOn_moorePenroseInverse_of_injective hψ_cont hφ_imm
  have hL_cont : ContinuousOn L (Set.Icc t₁ T) :=
    (ContinuousLinearMap.compL ℝ Z E F).continuous₂.comp_continuousOn
      (((hh.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont).prodMk hmp_cont)
  refine locallyIdentifiable_of_local_contDiff_gramian ht hζ_cont hL_cont hW_inj fun τ₀ hτ₀ ↦ ?_
  obtain ⟨V, hV_open, hV_mem, ψ_loc, hψ_cd, hψ_agree, hψ_fd, _⟩ :=
    leastSquaresLeftInverse_local_contDiff_and_fderiv h𝒳_open h𝒳_cpt
      hU_open h𝒳U hJ_open hIccJ hφ (hx_mem τ₀ hτ₀) hτ₀ hφ_inj (hφ_imm τ₀ hτ₀) hφL
  have hV_mem' : (ζ τ₀ + θ, τ₀) ∈ V := by rwa [← hfol τ₀ hτ₀]
  let g : Z × ℝ → F := fun p ↦ h (ψ_loc p)
  have hg_cd : ContDiffOn ℝ 1 g V := hh.comp_contDiffOn hψ_cd
  refine ⟨V, hV_open, hV_mem', g, hg_cd, fun τ hτ u hu ↦ ?_, ?_⟩
  · simp only [peboRegressor_apply, g]
    rw [hψ_agree (ζ τ + u, τ) hu hτ]
  · have hψ_at0 : ψ_loc (ζ τ₀ + θ, τ₀) = x τ₀ := by
      rw [← hfol τ₀ hτ₀, ← hψ_agree (φ (x τ₀) τ₀, τ₀) hV_mem hτ₀]
      exact (isLeftInverseOn_iff.mp (hφL.isLeftInverseOn hφ_inj))
        τ₀ hτ₀ (x τ₀) (hx_mem τ₀ hτ₀)
    have hcomp : HasFDerivAt (fun z ↦ g (z, τ₀)) (L τ₀) (ζ τ₀ + θ) := by
      have hh_at : HasFDerivAt h (fderiv ℝ h (x τ₀)) (ψ_loc (ζ τ₀ + θ, τ₀)) := by
        rw [hψ_at0]; exact (hh.differentiable one_ne_zero (x τ₀)).hasFDerivAt
      have hψ_at : HasFDerivAt (fun z ↦ ψ_loc (z, τ₀))
          ((ψ (x τ₀) τ₀).toLinearMap.moorePenroseInverse.toContinuousLinearMap) (ζ τ₀ + θ) := by
        rwa [← hfol τ₀ hτ₀]
      exact hh_at.comp (ζ τ₀ + θ) hψ_at
    exact hcomp.fderiv

end MoorePenroseGramian

/-- **Proposition 4 (Local Identifiability for any `C¹`-Extended Left Inverse, `prop:id`)**:
if `h` is `C¹`, `t₁ < T`, `x` and `ζ` are continuous on `[t₁, T]`, `φ(x(τ), τ) = ζ(τ) + θ`
along `[t₁, T]`, `φL` is `C¹` on an open neighborhood `U ⊆ Z × ℝ` of the graph
`{(φ(x(τ), τ), τ) | τ ∈ [t₁, T]}` and satisfies `φL(φ(x(τ), τ), τ) = x(τ)` on `[t₁, T]`, and
`peboExtGramian h φ φL x t₁ T` is injective, then `peboRegressor h φL ζ` is locally
identifiable at `θ` over `[t₁, T]`. -/
theorem locallyIdentifiable_of_contDiffOn_leftInverse
    {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {h : E → F} {φ : E → ℝ → Z} {φL : Z → ℝ → E}
    {x : ℝ → E} {ζ : ℝ → Z} {θ : Z} {t₁ T : ℝ} {U : Set (Z × ℝ)}
    (hh : ContDiff ℝ 1 h)
    (ht : t₁ < T)
    (hx_cont : ContinuousOn x (Set.Icc t₁ T))
    (hζ_cont : ContinuousOn ζ (Set.Icc t₁ T))
    (hfol : ∀ τ ∈ Set.Icc t₁ T, φ (x τ) τ = ζ τ + θ)
    (hU_open : IsOpen U)
    (hU_sub : ∀ τ ∈ Set.Icc t₁ T, (φ (x τ) τ, τ) ∈ U)
    (hφL_cd : ContDiffOn ℝ 1 (fun p : Z × ℝ ↦ φL p.1 p.2) U)
    (hφL_inv : ∀ τ ∈ Set.Icc t₁ T, φL (φ (x τ) τ) τ = x τ)
    (hW_inj : Function.Injective (peboExtGramian h φ φL x t₁ T)) :
    IsLocallyIdentifiableAt (peboRegressor h φL ζ) θ (Set.Icc t₁ T) := by
  let L : ℝ → (Z →L[ℝ] F) := fun τ ↦
    (fderiv ℝ h (x τ)).comp (fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))
  let φL' : Z × ℝ → E := fun p ↦ φL p.1 p.2
  have hφL_fd : ∀ p ∈ U,
      fderiv ℝ (fun z ↦ φL z p.2) p.1 =
        (fderiv ℝ φL' p).comp (ContinuousLinearMap.inl ℝ Z ℝ) := by
    intro p hp
    have hdiff : DifferentiableAt ℝ φL' p :=
      (hφL_cd.differentiableOn one_ne_zero p hp).differentiableAt (hU_open.mem_nhds hp)
    have hcomp : HasFDerivAt (fun z ↦ φL z p.2)
        ((fderiv ℝ φL' p).comp (ContinuousLinearMap.inl ℝ Z ℝ)) p.1 :=
      HasFDerivAt.comp (g := φL') (f := fun z : Z ↦ (z, p.2)) p.1 hdiff.hasFDerivAt
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    exact hcomp.fderiv
  have hφL_cont_jac : ContinuousOn (fun τ ↦ fderiv ℝ (fun z ↦ φL z τ) (φ (x τ) τ))
      (Set.Icc t₁ T) := by
    have hU_cd_cont : ContinuousOn (fun p : Z × ℝ ↦
        (fderiv ℝ φL' p).comp (ContinuousLinearMap.inl ℝ Z ℝ)) U :=
      ((ContinuousLinearMap.compL ℝ Z (Z × ℝ) E).flip
        (ContinuousLinearMap.inl ℝ Z ℝ)).continuous.comp_continuousOn
        (hφL_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl)
    have hpath_cont : ContinuousOn (fun τ ↦ (ζ τ + θ, τ)) (Set.Icc t₁ T) :=
      (hζ_cont.add continuousOn_const).prodMk continuousOn_id
    have hcomp_cont : ContinuousOn (fun τ ↦
        (fderiv ℝ φL' (ζ τ + θ, τ)).comp (ContinuousLinearMap.inl ℝ Z ℝ)) (Set.Icc t₁ T) :=
      hU_cd_cont.comp hpath_cont fun τ hτ ↦ by
        rw [← hfol τ hτ]
        exact hU_sub τ hτ
    refine hcomp_cont.congr fun τ hτ ↦ ?_
    rw [hfol τ hτ]
    exact hφL_fd (ζ τ + θ, τ) (by rw [← hfol τ hτ]; exact hU_sub τ hτ)
  have hL_cont : ContinuousOn L (Set.Icc t₁ T) :=
    (ContinuousLinearMap.compL ℝ Z E F).continuous₂.comp_continuousOn
      (((hh.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont).prodMk hφL_cont_jac)
  refine locallyIdentifiable_of_local_contDiff_gramian ht hζ_cont hL_cont hW_inj fun τ₀ hτ₀ ↦ ?_
  have hU_mem' : (ζ τ₀ + θ, τ₀) ∈ U := by
    rw [← hfol τ₀ hτ₀]
    exact hU_sub τ₀ hτ₀
  let g : Z × ℝ → F := fun p ↦ h (φL p.1 p.2)
  have hg_cd : ContDiffOn ℝ 1 g U := hh.comp_contDiffOn hφL_cd
  refine ⟨U, hU_open, hU_mem', g, hg_cd, fun τ _ u _ ↦ peboRegressor_apply h φL ζ u τ, ?_⟩
  have hφL_at0 : DifferentiableAt ℝ (fun z ↦ φL z τ₀) (ζ τ₀ + θ) := by
    have hp_diff : DifferentiableAt ℝ φL' (ζ τ₀ + θ, τ₀) :=
      (hφL_cd.differentiableOn one_ne_zero _ hU_mem').differentiableAt
        (hU_open.mem_nhds hU_mem')
    exact (HasFDerivAt.comp (g := φL') (f := fun z : Z ↦ (z, τ₀)) (ζ τ₀ + θ)
      hp_diff.hasFDerivAt
      ((hasFDerivAt_id (ζ τ₀ + θ)).prodMk (hasFDerivAt_const τ₀ (ζ τ₀ + θ)))).differentiableAt
  have hh_at0 : HasFDerivAt h (fderiv ℝ h (x τ₀)) (φL (ζ τ₀ + θ) τ₀) := by
    rw [← hfol τ₀ hτ₀, hφL_inv τ₀ hτ₀]
    exact (hh.differentiable one_ne_zero (x τ₀)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ g (z, τ₀)) (L τ₀) (ζ τ₀ + θ) := by
    have hslice := hh_at0.comp (ζ τ₀ + θ) hφL_at0.hasFDerivAt
    dsimp only [L]
    rw [hfol τ₀ hτ₀]
    exact hslice
  exact hcomp.fderiv

end PeboGramian

end Papers.arxiv_2603_09076

end
