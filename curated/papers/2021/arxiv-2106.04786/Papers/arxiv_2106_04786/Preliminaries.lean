module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Preliminaries for the Inexact Scaled Gradient Projection Method

Foundational definitions and preliminary results for O. P. Ferreira, M. V. Lemes, and
L. F. Prudente, *"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`),
covering Section 1 standing definitions and Section 2 preliminaries:

- Optimal value $f^*$ (`optimalValue`) and solution set $\Omega^*$ (`solutionSet`) for constrained
  optimization on $C \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).
- Smoothness descent lemma (`descent_lemma_lipschitzOn`), first-order gradient characterization
  of convexity (`convexOn_iff_forall_le_sub_inner_gradient`), and stationary points
  (`IsStationaryPoint`) with convex global optimality
  (`IsStationaryPoint.mem_solutionSet_of_convexOn`).
- Scaled positive-definite matrix class $\mathcal{D}_\mu$ (`scaledMatrixSet`), spectral eigenvalue
  bounds, compactness, closure under inversion, `IsMetricOperator` bridge, and quadratic norm
  equivalence (`weightedNorm_sq_bounds_of_mem_scaledMatrixSet`).
- Variable-metric quasi-Fejér convergence (`IsQuasiFejerConvergent`) with boundedness and
  convergence from a cluster point in the target set.

## Main declarations

- `Papers.arxiv_2106_04786.optimalValue`, `Papers.arxiv_2106_04786.solutionSet`.
- `Papers.arxiv_2106_04786.descent_lemma_lipschitzOn`,
  `Papers.arxiv_2106_04786.convexOn_iff_forall_le_sub_inner_gradient`,
  `Papers.arxiv_2106_04786.IsStationaryPoint`,
  `Papers.arxiv_2106_04786.IsStationaryPoint.mem_solutionSet_of_convexOn`.
- `Papers.arxiv_2106_04786.scaledMatrixSet`,
  `Papers.arxiv_2106_04786.isCompact_scaledMatrixSet`,
  `Papers.arxiv_2106_04786.inv_mem_scaledMatrixSet`,
  `Papers.arxiv_2106_04786.mem_scaledMatrixSet_iff_eigenvalues`,
  `Papers.arxiv_2106_04786.isMetricOperator_toEuclideanCLM`,
  `Papers.arxiv_2106_04786.weightedNorm_sq_bounds_of_mem_scaledMatrixSet`.
- `Papers.arxiv_2106_04786.IsQuasiFejerConvergent`,
  `Papers.arxiv_2106_04786.IsQuasiFejerConvergent.isBounded_range`,
  `Papers.arxiv_2106_04786.IsQuasiFejerConvergent.tendsto_of_mapClusterPt`,
  `Papers.arxiv_2106_04786.quasiFejer_isBounded_and_tendsto`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Sections 1–2:
  - Problem Eq. (1) (`SGPMNonMon4Junho2021.tex:89–91`): `optimalValue`, `solutionSet`.
  - Lemma 1 (`SGPMNonMon4Junho2021.tex:112–114`): `descent_lemma_lipschitzOn`.
  - Eq. (2) (`SGPMNonMon4Junho2021.tex:118–120`): `IsStationaryPoint`,
    `IsStationaryPoint.mem_solutionSet_of_convexOn`.
  - Eqs. (3)–(4) (`SGPMNonMon4Junho2021.tex:122–128`): `scaledMatrixSet`,
    `mem_scaledMatrixSet_iff_eigenvalues`, `isCompact_scaledMatrixSet`, `inv_mem_scaledMatrixSet`,
    `weightedNorm_sq_bounds_of_mem_scaledMatrixSet`.
  - Definition 1 (`SGPMNonMon4Junho2021.tex:130–132`): `IsQuasiFejerConvergent`.
  - Theorem 2 (`SGPMNonMon4Junho2021.tex:136–138`): `quasiFejer_isBounded_and_tendsto`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### 1. Problem Data, Optimal Value, and Solution Set -/

section ProblemData

variable {E : Type*}

/-- Optimal objective value $f^* = \inf_{x \in C} f(x)$ of the constrained problem. -/
@[nolint defsWithUnderscore]
noncomputable def optimalValue (f : E → ℝ) (C : Set E) : ℝ :=
  sInf (f '' C)

theorem optimalValue_def (f : E → ℝ) (C : Set E) :
    optimalValue f C = sInf (f '' C) := by rfl

/-- Solution set $\Omega^* = \{x \in C : \forall y \in C,\ f(x) \le f(y)\}$. -/
@[nolint defsWithUnderscore]
def solutionSet (f : E → ℝ) (C : Set E) : Set E :=
  {x ∈ C | IsMinOn f C x}

theorem solutionSet_def (f : E → ℝ) (C : Set E) :
    solutionSet f C = {x ∈ C | IsMinOn f C x} := by rfl

@[grind =]
theorem mem_solutionSet_iff {f : E → ℝ} {C : Set E} {x : E} :
    x ∈ solutionSet f C ↔ x ∈ C ∧ IsMinOn f C x := by rfl

theorem bddBelow_image_of_solutionSet_nonempty {f : E → ℝ} {C : Set E}
    (hsol : (solutionSet f C).Nonempty) : BddBelow (f '' C) := by
  obtain ⟨xStar, -, hmin⟩ := hsol
  refine ⟨f xStar, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

theorem optimalValue_le_of_mem {f : E → ℝ} {C : Set E} (hbdd : BddBelow (f '' C))
    {x : E} (hx : x ∈ C) : optimalValue f C ≤ f x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

theorem optimalValue_eq_of_mem_solutionSet {f : E → ℝ} {C : Set E} {xStar : E}
    (hxStar : xStar ∈ solutionSet f C) : optimalValue f C = f xStar := by
  refine le_antisymm (optimalValue_le_of_mem
    (bddBelow_image_of_solutionSet_nonempty ⟨xStar, hxStar⟩) hxStar.1) ?_
  refine le_csInf ⟨f xStar, xStar, hxStar.1, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hxStar.2 hy

end ProblemData

/-! ### 2. Smoothness Descent Lemma, Convexity, and Stationary Points -/

section SmoothAndConvex

variable {n : ℕ}

/-- Smoothness descent lemma (`Le:derivlipsch`): on a convex set `C`, if `f` is differentiable
on `C` and `∇ f` is `L`-Lipschitz on `C`, then
`f y - f x - ⟪gradient f x, y - x⟫_ℝ ≤ (L / 2) * ‖x - y‖ ^ 2` for all `x, y ∈ C`. -/
theorem descent_lemma_lipschitzOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ}
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    f y - f x - ⟪gradient f x, y - x⟫_ℝ ≤ (L / 2) * ‖x - y‖ ^ 2 := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := fun t ht ↦ by
    have hcomb := hC hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rwa [heq] at hcomb
  have hdes := Optimization.descent_lemma_of_gradient_lipschitzOn_segment zero_le_one hseg
    hdiff hlip
  rw [one_smul, add_sub_cancel, one_pow, mul_one, norm_sub_rev y x] at hdes
  linarith

/-- First-order gradient lower bound for a differentiable convex function on a convex set. -/
theorem convexOn_add_inner_gradient_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hconv : ConvexOn ℝ C f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C)
    (hdiff : DifferentiableAt ℝ f x) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hdiff.hasGradientAt.hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by
    simpa [zero_smul, add_zero, smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hmem : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hmem, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hlim := le_of_tendsto hslope hle
  linarith

/-- First-order characterization of convexity for differentiable functions on a convex set. -/
theorem convexOn_iff_forall_le_sub_inner_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  refine ⟨fun hconv x hx y hy ↦ convexOn_add_inner_gradient_le hconv hx hy (hdiff x hx),
    fun hgrad ↦ ?_⟩
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hz : z ∈ C := hC hx hy ha hb hab
  have hx_ge := hgrad z hz x hx
  have hy_ge := hgrad z hz y hy
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = z - (1 : ℝ) • z := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx_ge ha)
    (mul_le_mul_of_nonneg_left hy_ge hb)
  have hinner_zero :
      a * ⟪gradient f z, x - z⟫_ℝ + b * ⟪gradient f z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
  rw [smul_eq_mul, smul_eq_mul]
  have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  linarith

/-- A point `xBar ∈ C` is stationary for minimizing `f` over `C` if
`⟪gradient f xBar, x - xBar⟫_ℝ ≥ 0` for all `x ∈ C`. -/
@[nolint defsWithUnderscore]
def IsStationaryPoint (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ

theorem isStationaryPoint_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint f C xBar = (xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ) := by
  rfl

@[grind =]
theorem isStationaryPoint_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint f C xBar ↔ xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ :=
  by rfl

/-- For a convex differentiable objective, every stationary point belongs to `solutionSet f C`. -/
theorem IsStationaryPoint.mem_solutionSet_of_convexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hstat : IsStationaryPoint f C xBar) (hconv : ConvexOn ℝ C f)
    (hdiff : DifferentiableAt ℝ f xBar) :
    xBar ∈ solutionSet f C := by
  refine ⟨hstat.1, ?_⟩
  rw [isMinOn_iff]
  intro y hy
  have h1 := convexOn_add_inner_gradient_le hconv hstat.1 hy hdiff
  have h2 := hstat.2 y hy
  linarith

end SmoothAndConvex

/-! ### 3. Scaled Positive-Definite Matrix Class $\mathcal{D}_\mu$ -/

section ScaledMatrixSet

variable {n : ℕ}

/-- The set $\mathcal{D}_\mu$ of symmetric positive definite $n \times n$ real matrices whose
eigenvalues lie in $[\mu^{-1}, \mu]$, modeled via `Matrix.loewnerMetricBall 1 μ`. -/
@[nolint defsWithUnderscore]
def scaledMatrixSet (n : ℕ) (μ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.loewnerMetricBall (1 : Matrix (Fin n) (Fin n) ℝ) μ

theorem scaledMatrixSet_def (n : ℕ) (μ : ℝ) :
    scaledMatrixSet n μ = Matrix.loewnerMetricBall (1 : Matrix (Fin n) (Fin n) ℝ) μ := by rfl

@[grind =]
theorem mem_scaledMatrixSet_iff {μ : ℝ} {D : Matrix (Fin n) (Fin n) ℝ} :
    D ∈ scaledMatrixSet n μ ↔
      μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ D ∧ D ≤ μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  exact Matrix.mem_loewnerMetricBall_iff

theorem scaledMatrixSet_subset_posDef {μ : ℝ} (hμ : 1 ≤ μ) :
    scaledMatrixSet n μ ⊆ {D : Matrix (Fin n) (Fin n) ℝ | D.PosDef} :=
  Matrix.loewnerMetricBall_subset_posDef Matrix.PosDef.one hμ

theorem posDef_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) : D.PosDef :=
  scaledMatrixSet_subset_posDef hμ hD

theorem isHermitian_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) : D.IsHermitian :=
  (posDef_of_mem_scaledMatrixSet hμ hD).isHermitian

theorem isSymm_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) : D.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_of_mem_scaledMatrixSet hμ hD)

theorem one_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ scaledMatrixSet n μ := by
  rw [mem_scaledMatrixSet_iff]
  have h1 : (μ⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hμ
  refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff]
  · rw [show (1 : Matrix (Fin n) (Fin n) ℝ) - μ⁻¹ • 1 = (1 - μ⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)
      by rw [sub_smul, one_smul]]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h1)
  · rw [show μ • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 = (μ - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)
      by rw [sub_smul, one_smul]]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hμ)

theorem isClosed_scaledMatrixSet (n : ℕ) (μ : ℝ) : IsClosed (scaledMatrixSet n μ) :=
  Matrix.isClosed_loewnerMetricBall 1 μ

theorem convex_scaledMatrixSet (n : ℕ) (μ : ℝ) : Convex ℝ (scaledMatrixSet n μ) :=
  Matrix.convex_loewnerMetricBall 1 μ

private lemma inv_smul_one_eq {μ : ℝ} (hμ : 0 < μ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let _ : Invertible μ := invertibleOfNonzero hμ.ne'
  have hunit : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  simpa only [inv_one, invOf_eq_inv] using Matrix.inv_smul (1 : Matrix (Fin n) (Fin n) ℝ) μ hunit

theorem inv_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) : D⁻¹ ∈ scaledMatrixSet n μ := by
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ
  have hD_pos : D.PosDef := posDef_of_mem_scaledMatrixSet hμ hD
  rw [mem_scaledMatrixSet_iff] at hD ⊢
  refine ⟨?_, ?_⟩
  · have h1 := hD_pos.inv_le_inv hD.2
    rwa [inv_smul_one_eq hμ_pos] at h1
  · have h2 := (Matrix.PosDef.one.smul (inv_pos.mpr hμ_pos)).inv_le_inv hD.1
    rwa [inv_smul_one_eq (inv_pos.mpr hμ_pos), inv_inv] at h2

theorem isCompact_scaledMatrixSet (n : ℕ) {μ : ℝ} (hμ : 1 ≤ μ) :
    IsCompact (scaledMatrixSet n μ) := by
  have hbox : IsCompact ((Set.Icc (-μ) μ).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_Icc.matrix
  refine hbox.of_isClosed_subset (isClosed_scaledMatrixSet n μ) fun D hD ↦ ?_
  have hD_psd : D.PosSemidef := (posDef_of_mem_scaledMatrixSet hμ hD).posSemidef
  have hop : @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm D ≤
      μ := by
    open scoped Matrix.Norms.L2Operator in
    calc ‖D‖ ≤ ‖μ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
          Matrix.l2_opNorm_le_of_le hD_psd (mem_scaledMatrixSet_iff.mp hD).2
      _ = μ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hμ)]
      _ ≤ μ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (zero_le_one.trans hμ)
      _ = μ := mul_one μ
  intro i j
  rw [Set.mem_Icc]
  exact abs_le.mp ((Matrix.norm_apply_le_l2_opNorm D i j).trans hop)

private lemma inner_toEuclideanLin_eq_dot (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M x y

theorem mem_scaledMatrixSet_iff_eigenvalues {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} :
    D ∈ scaledMatrixSet n μ ↔
      ∃ hD : D.PosDef, ∀ i : Fin n,
        μ⁻¹ ≤ hD.isHermitian.eigenvalues i ∧ hD.isHermitian.eigenvalues i ≤ μ := by
  constructor
  · intro hmem
    have hD : D.PosDef := posDef_of_mem_scaledMatrixSet hμ hmem
    refine ⟨hD, fun i ↦ ?_⟩
    have hmem' := mem_scaledMatrixSet_iff.mp hmem
    let v : EuclideanSpace ℝ (Fin n) := hD.isHermitian.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hD.isHermitian.eigenvectorBasis.norm_eq_one i
    have hDv : ⟪v, D.toEuclideanLin v⟫_ℝ = hD.isHermitian.eigenvalues i := by
      rw [inner_toEuclideanLin_eq_dot]
      simpa only [RCLike.re_to_real, star_trivial, v] using (hD.isHermitian.eigenvalues_eq i).symm
    have hlo := (Matrix.smul_one_le_iff_forall_le_weightedNorm_sq hD.posSemidef).mp hmem'.1 v
    have hhi := (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hD.posSemidef).mp hmem'.2 v
    rw [Matrix.weightedNorm_sq_of_posSemidef hD.posSemidef, hDv, hv_norm, one_pow, mul_one]
      at hlo hhi
    exact ⟨hlo, hhi⟩
  · rintro ⟨hD, heig⟩
    rw [mem_scaledMatrixSet_iff]
    cases n with
    | zero =>
      rw [Subsingleton.elim D (μ⁻¹ • 1), Subsingleton.elim (μ • (1 : Matrix (Fin 0) (Fin 0) ℝ))
        (μ⁻¹ • 1)]
      exact ⟨le_rfl, le_rfl⟩
    | succ m =>
      have hmin : μ⁻¹ ≤ hD.isHermitian.minEigenvalue := by
        obtain ⟨i, hi⟩ := hD.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
        rw [← hi]
        exact (heig i).1
      have hmax : hD.isHermitian.maxEigenvalue ≤ μ := by
        obtain ⟨i, hi⟩ := hD.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
        rw [← hi]
        exact (heig i).2
      refine ⟨(Matrix.smul_one_le_iff_forall_le_weightedNorm_sq hD.posSemidef).mpr fun v ↦ ?_,
        (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hD.posSemidef).mpr fun v ↦ ?_⟩
      · rw [Matrix.weightedNorm_sq_of_posSemidef hD.posSemidef]
        have h1 := hD.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
        rw [RCLike.re_to_real] at h1
        exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)).trans h1
      · rw [Matrix.weightedNorm_sq_of_posSemidef hD.posSemidef]
        have h2 := hD.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
        rw [RCLike.re_to_real] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg ‖v‖))

theorem isMetricOperator_toEuclideanCLM {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ) :
    MonotoneOperator.IsMetricOperator (Matrix.toEuclideanCLM (𝕜 := ℝ) D) μ⁻¹ μ := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  have hD_mem := mem_scaledMatrixSet_iff.mp hD
  refine ⟨?_, inv_pos.mpr (zero_lt_one.trans_le hμ), fun x ↦ ?_, fun x ↦ ?_⟩
  · intro x y
    change ⟪D.toEuclideanLin x, y⟫_ℝ = ⟪x, D.toEuclideanLin y⟫_ℝ
    exact (Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian x y).symm
  · have h := (Matrix.smul_one_le_iff_forall_le_weightedNorm_sq hD_pos.posSemidef).mp hD_mem.1 x
    rwa [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef] at h
  · have h := (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hD_pos.posSemidef).mp hD_mem.2 x
    rwa [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef] at h

@[simp, grind =]
theorem metricNorm_toEuclideanCLM (D : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    MonotoneOperator.metricNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) D) v = Matrix.weightedNorm D v := by
  rw [MonotoneOperator.metricNorm_def, Matrix.weightedNorm_def]
  rfl

/-- Weighted norm equivalence: for `D ∈ scaledMatrixSet n μ` and `1 ≤ μ`,
`μ⁻¹ * ‖d‖ ^ 2 ≤ Matrix.weightedNorm D d ^ 2 ∧ Matrix.weightedNorm D d ^ 2 ≤ μ * ‖d‖ ^ 2`. -/
theorem weightedNorm_sq_bounds_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    (d : EuclideanSpace ℝ (Fin n)) :
    μ⁻¹ * ‖d‖ ^ 2 ≤ Matrix.weightedNorm D d ^ 2 ∧
      Matrix.weightedNorm D d ^ 2 ≤ μ * ‖d‖ ^ 2 := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  have hD_mem := mem_scaledMatrixSet_iff.mp hD
  exact ⟨(Matrix.smul_one_le_iff_forall_le_weightedNorm_sq hD_pos.posSemidef).mp hD_mem.1 d,
    (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hD_pos.posSemidef).mp hD_mem.2 d⟩

theorem norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ‖d‖ ^ 2 ≤ μ * Matrix.weightedNorm D d ^ 2 := by
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ
  have hlo := (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ hD d).1
  nlinarith [mul_inv_cancel₀ hμ_pos.ne']

theorem weightedNorm_inv_sq_bounds_of_mem_scaledMatrixSet {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    (d : EuclideanSpace ℝ (Fin n)) :
    μ⁻¹ * ‖d‖ ^ 2 ≤ Matrix.weightedNorm D⁻¹ d ^ 2 ∧
      Matrix.weightedNorm D⁻¹ d ^ 2 ≤ μ * ‖d‖ ^ 2 :=
  weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ (inv_mem_scaledMatrixSet hμ hD) d

/-- Cauchy–Schwarz inequality for `Matrix.weightedNorm` when `D.PosSemidef`. -/
theorem abs_inner_toEuclideanLin_le_weightedNorm {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |⟪D.toEuclideanLin x, y⟫_ℝ| ≤ Matrix.weightedNorm D x * Matrix.weightedNorm D y := by
  rw [← Matrix.inner_toEuclideanLin_comm hD.isHermitian x y]
  have hdisc : ⟪x, D.toEuclideanLin y⟫_ℝ ^ 2 ≤
      Matrix.weightedNorm D x ^ 2 * Matrix.weightedNorm D y ^ 2 := by
    by_cases hy : Matrix.weightedNorm D y = 0
    · have h0 : ⟪y, D.toEuclideanLin y⟫_ℝ = 0 := by
        rw [← Matrix.weightedNorm_sq_of_posSemidef hD, hy, sq, mul_zero]
      have hquad : ∀ t : ℝ, 0 ≤ ⟪x + t • y, D.toEuclideanLin (x + t • y)⟫_ℝ := fun t ↦ by
        rw [← Matrix.weightedNorm_sq_of_posSemidef hD]
        exact sq_nonneg _
      have hexp : ∀ t : ℝ,
          ⟪x + t • y, D.toEuclideanLin (x + t • y)⟫_ℝ =
            Matrix.weightedNorm D x ^ 2 + 2 * t * ⟪x, D.toEuclideanLin y⟫_ℝ := fun t ↦ by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, Matrix.inner_toEuclideanLin_comm hD.isHermitian y x,
          real_inner_comm (D.toEuclideanLin y) x, h0,
          ← Matrix.weightedNorm_sq_of_posSemidef hD]
        ring
      by_contra hne
      have hne0 : ⟪x, D.toEuclideanLin y⟫_ℝ ≠ 0 := by
        intro hxy
        rw [hxy, sq, mul_zero] at hne
        exact hne (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hneg := hquad (-(Matrix.weightedNorm D x ^ 2 + 1) / (2 * ⟪x, D.toEuclideanLin y⟫_ℝ))
      rw [hexp] at hneg
      have h2ne : 2 * ⟪x, D.toEuclideanLin y⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne0
      have heq :
          Matrix.weightedNorm D x ^ 2 +
            2 * (-(Matrix.weightedNorm D x ^ 2 + 1) / (2 * ⟪x, D.toEuclideanLin y⟫_ℝ)) *
              ⟪x, D.toEuclideanLin y⟫_ℝ = -1 := by
        field_simp
        ring
      linarith
    · have hy2 : 0 < Matrix.weightedNorm D y ^ 2 := sq_pos_of_ne_zero hy
      set t : ℝ := -⟪x, D.toEuclideanLin y⟫_ℝ / Matrix.weightedNorm D y ^ 2
      have h0 : 0 ≤ ⟪x + t • y, D.toEuclideanLin (x + t • y)⟫_ℝ := by
        rw [← Matrix.weightedNorm_sq_of_posSemidef hD]
        exact sq_nonneg _
      have hcomm : ⟪y, D.toEuclideanLin x⟫_ℝ = ⟪x, D.toEuclideanLin y⟫_ℝ := by
        rw [Matrix.inner_toEuclideanLin_comm hD.isHermitian, real_inner_comm]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hcomm,
        ← Matrix.weightedNorm_sq_of_posSemidef hD x,
        ← Matrix.weightedNorm_sq_of_posSemidef hD y] at h0
      have hmul := mul_nonneg h0 hy2.le
      have hsimp :
          (Matrix.weightedNorm D x ^ 2 + t * ⟪x, D.toEuclideanLin y⟫_ℝ +
            (t * ⟪x, D.toEuclideanLin y⟫_ℝ + t * (t * Matrix.weightedNorm D y ^ 2))) *
              Matrix.weightedNorm D y ^ 2 =
            Matrix.weightedNorm D x ^ 2 * Matrix.weightedNorm D y ^ 2 -
              ⟪x, D.toEuclideanLin y⟫_ℝ ^ 2 := by
        dsimp only [t]
        field_simp [hy2.ne']
        ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Matrix.weightedNorm_nonneg D x)
    (Matrix.weightedNorm_nonneg D y)), mul_pow]
  exact Real.sqrt_le_sqrt hdisc

/-- Weighted three-point cosine identity used in inexact projection characterizations:
`2 * ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ =
Matrix.weightedNorm D (w - y) ^ 2 + Matrix.weightedNorm D (w - v) ^ 2 -
Matrix.weightedNorm D (v - y) ^ 2`. -/
theorem two_mul_inner_toEuclideanLin_sub {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (v w y : EuclideanSpace ℝ (Fin n)) :
    2 * ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ =
      Matrix.weightedNorm D (w - y) ^ 2 + Matrix.weightedNorm D (w - v) ^ 2 -
        Matrix.weightedNorm D (v - y) ^ 2 := by
  have hsub : Matrix.weightedNorm D (v - y) ^ 2 =
      Matrix.weightedNorm D ((w - y) - (w - v)) ^ 2 := by
    rw [show (w - y) - (w - v) = v - y by abel]
  rw [hsub, Matrix.weightedNorm_sub_sq_of_posSemidef hD (w - y) (w - v)]
  have hcomm : ⟪D.toEuclideanLin (w - y), w - v⟫_ℝ = ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanLin_comm hD.isHermitian, real_inner_comm]
    have h1 : w - v = -(v - w) := by abel
    have h2 : w - y = -(y - w) := by abel
    rw [h1, h2, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  linarith

end ScaledMatrixSet

/-! ### 4. Variable-Metric Quasi-Fejér Convergence -/

section QuasiFejer

variable {n : ℕ}

/-- Variable-metric quasi-Fejér convergence: sequence `y` is quasi-Fejér
convergent to `W` with respect to `(D k)` if for every `w ∈ W` there exists a nonnegative summable
sequence `ε` with `‖y (k + 1) - w‖_{D (k + 1)}^2 ≤ ‖y k - w‖_{D k}^2 + ε k` for all `k`. -/
@[nolint defsWithUnderscore]
def IsQuasiFejerConvergent (y : ℕ → EuclideanSpace ℝ (Fin n))
    (W : Set (EuclideanSpace ℝ (Fin n))) (D : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ w ∈ W, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, Matrix.weightedNorm (D (k + 1)) (y (k + 1) - w) ^ 2 ≤
      Matrix.weightedNorm (D k) (y k - w) ^ 2 + ε k

theorem isQuasiFejerConvergent_def (y : ℕ → EuclideanSpace ℝ (Fin n))
    (W : Set (EuclideanSpace ℝ (Fin n))) (D : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsQuasiFejerConvergent y W D =
      (∀ w ∈ W, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, Matrix.weightedNorm (D (k + 1)) (y (k + 1) - w) ^ 2 ≤
          Matrix.weightedNorm (D k) (y k - w) ^ 2 + ε k) :=
  by rfl

@[grind =]
theorem isQuasiFejerConvergent_iff {y : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : Set (EuclideanSpace ℝ (Fin n))} {D : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    IsQuasiFejerConvergent y W D ↔
      ∀ w ∈ W, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, Matrix.weightedNorm (D (k + 1)) (y (k + 1) - w) ^ 2 ≤
          Matrix.weightedNorm (D k) (y k - w) ^ 2 + ε k :=
  by rfl

/-- A variable-metric quasi-Fejér convergent sequence toward a nonempty
set `W` with respect to `(D k) ⊂ scaledMatrixSet n μ` is bounded. -/
theorem IsQuasiFejerConvergent.isBounded_range {μ : ℝ} (hμ : 1 ≤ μ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} {W : Set (EuclideanSpace ℝ (Fin n))}
    {D : ℕ → Matrix (Fin n) (Fin n) ℝ} (hD : ∀ k, D k ∈ scaledMatrixSet n μ)
    (hW : W.Nonempty) (hqf : IsQuasiFejerConvergent y W D) :
    Bornology.IsBounded (Set.range y) := by
  obtain ⟨w, hw⟩ := hW
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hqf w hw
  let u : ℕ → ℝ := fun k ↦ Matrix.weightedNorm (D k) (y k - w) ^ 2
  have hu_bdd : BddAbove (Set.range u) :=
    robbins_siegmund_bddAbove (u := u) (α := 0) (b := 0) (ε := ε)
      (sq_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε_nn
      (fun k ↦ by simpa only [Pi.zero_apply, add_zero, one_mul, sub_zero] using hrec k)
      summable_zero hε_sum
  obtain ⟨M, hM⟩ := hu_bdd
  have hM_nn : 0 ≤ M := (sq_nonneg _).trans (hM (mem_range_self 0))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (μ * M) + ‖w‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖y k - w‖ ^ 2 ≤ μ * M := by
    calc ‖y k - w‖ ^ 2
        ≤ μ * u k := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hμ (hD k) (y k - w)
      _ ≤ μ * M := mul_le_mul_of_nonneg_left (hM (mem_range_self k)) (zero_le_one.trans hμ)
  have hnorm_le : ‖y k - w‖ ≤ Real.sqrt (μ * M) := by
    rw [← Real.sqrt_sq (norm_nonneg (y k - w))]
    exact Real.sqrt_le_sqrt hnorm_sq
  have htri : ‖y k‖ ≤ ‖y k - w‖ + ‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y k - w) w
  linarith

/-- If `yBar ∈ W` is a cluster point of a variable-metric quasi-Fejér
convergent sequence `y` with respect to `(D k) ⊂ scaledMatrixSet n μ`, then `y k → yBar`. -/
theorem IsQuasiFejerConvergent.tendsto_of_mapClusterPt {μ : ℝ} (hμ : 1 ≤ μ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} {W : Set (EuclideanSpace ℝ (Fin n))}
    {D : ℕ → Matrix (Fin n) (Fin n) ℝ} (hD : ∀ k, D k ∈ scaledMatrixSet n μ)
    (hqf : IsQuasiFejerConvergent y W D) {yBar : EuclideanSpace ℝ (Fin n)}
    (hyBar : yBar ∈ W) (hclust : MapClusterPt yBar atTop y) :
    Tendsto y atTop (𝓝 yBar) := by
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hqf yBar hyBar
  let u : ℕ → ℝ := fun k ↦ Matrix.weightedNorm (D k) (y k - yBar) ^ 2
  obtain ⟨-, -, l, -, hl⟩ := quasi_fejer_additive (u := u) (b := (0 : ℕ → ℝ)) (ε := ε)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hε_nn
    (fun k ↦ by simpa only [Pi.zero_apply, sub_zero] using hrec k) hε_sum
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  have hsub_zero : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun j ↦ μ * ‖y (φ j) - yBar‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ y (φ j) - yBar) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using hφ_lim.sub_const yBar
      have hsq : Tendsto (fun j ↦ ‖y (φ j) - yBar‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (tendsto_zero_iff_norm_tendsto_zero.mp h0).pow 2
      simpa only [mul_zero] using hsq.const_mul μ
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hnorm_lim
    exact (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ (hD (φ j)) (y (φ j) - yBar)).2
  have hl_zero : l = 0 :=
    tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop) hsub_zero
  have hu_zero : Tendsto u atTop (𝓝 0) := hl_zero ▸ hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hsq_zero : Tendsto (fun k ↦ ‖y k - yBar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hμ (hD k) (y k - yBar))
      (by simpa only [mul_zero] using hu_zero.const_mul μ)
  simpa only [Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq_zero).congr
      (fun k ↦ Real.sqrt_sq (norm_nonneg (y k - yBar)))

/-- Boundedness and cluster-point convergence for a variable-metric quasi-Fejér convergent
sequence toward a nonempty set `W` with respect to `(D k) ⊂ scaledMatrixSet n μ`. -/
theorem quasiFejer_isBounded_and_tendsto {μ : ℝ} (hμ : 1 ≤ μ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} {W : Set (EuclideanSpace ℝ (Fin n))}
    {D : ℕ → Matrix (Fin n) (Fin n) ℝ} (hD : ∀ k, D k ∈ scaledMatrixSet n μ)
    (hW : W.Nonempty) (hqf : IsQuasiFejerConvergent y W D) :
    Bornology.IsBounded (Set.range y) ∧
      ∀ yBar ∈ W, MapClusterPt yBar atTop y → Tendsto y atTop (𝓝 yBar) :=
  ⟨hqf.isBounded_range hμ hD hW, fun _ hyBar hclust ↦
    hqf.tendsto_of_mapClusterPt hμ hD hyBar hclust⟩

end QuasiFejer

end Papers.arxiv_2106_04786
