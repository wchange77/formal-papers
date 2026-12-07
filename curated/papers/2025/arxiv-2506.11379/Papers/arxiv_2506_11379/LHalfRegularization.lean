module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11379.Defs
public import Papers.arxiv_2506_11379.HalfThresholdingOptimality
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Hilbert-Space $\ell^{1/2}$-SVD Sparsity Regularization Operator, Optimality, and Convergence

This module synthesizes the Hilbert-space $\ell^{1/2}$-SVD regularization operators from a singular
system $(\sigma_i, v_i, u_i)$ of $K : X \to Y$ using `halfThreshold` and `globalHalfThreshold`.
Under standard Lean axioms, it proves $\ell^2$ summability of singular coefficients, finite support
for compact $K$, first-order stationarity, local and strict local optimality on an explicit positive
ball, global optimality and uniqueness away from the variational jump boundary, norm bounds, and
strong convergence as $\alpha \to 0^+$.

## Main declarations

- `Papers.arxiv_2506_11379.lHalfSvdOp`, `Papers.arxiv_2506_11379.globalLHalfSvdOp`,
  `Papers.arxiv_2506_11379.lHalfSvdOp_fintype`: stationary-cutoff and global-cutoff Hilbert-space
  $\ell^{1/2}$-SVD operators and finite-rank representation.
- `Papers.arxiv_2506_11379.summable_lHalfSvdCoeff_sq_of_active_bound`,
  `Papers.arxiv_2506_11379.summable_lHalfSvdCoeff_sq`,
  `Papers.arxiv_2506_11379.isBasisSparse_lHalfSvdOp`: square-summability and compact sparsity.
- `Papers.arxiv_2506_11379.isLHalfStationaryPoint_lHalfSvdOp`,
  `Papers.arxiv_2506_11379.exists_pos_radius_localMin_lHalfSvdOp`,
  `Papers.arxiv_2506_11379.isLocalMin_lHalfSvdOp`,
  `Papers.arxiv_2506_11379.strict_localMin_lHalfSvdOp_of_injective`: stationarity and local /
  strict local optimality of `lHalfSvdOp`.
- `Papers.arxiv_2506_11379.globalLHalfSvdOp_isSparsityMinimizer`,
  `Papers.arxiv_2506_11379.eq_starProjection_globalLHalfSvdOp_of_isSparsityMinimizer`,
  `Papers.arxiv_2506_11379.isSparsityMinimizer_lHalf_iff_of_injective`,
  `Papers.arxiv_2506_11379.lHalfSvdOp_isSparsityMinimizer_of_not_transition`: global $\ell^{1/2}$
  optimality and uniqueness away from the transition boundary.
- `Papers.arxiv_2506_11379.norm_lHalfSvdOp_le_of_active_bound`,
  `Papers.arxiv_2506_11379.norm_lHalfSvdOp_le_div_alpha_sq`,
  `Papers.arxiv_2506_11379.isNonlinearRegularizationOnKerOrth_lHalfSvdOp`,
  `Papers.arxiv_2506_11379.isNonlinearRegularizationStrategy_lHalfSvdOp_of_injective`: boundedness
  and $\alpha \to 0^+$ strong convergence of the $\ell^{1/2}$-SVD regularization operator.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`), Section 3.2:
- `\label{equ1.8}`, `\label{alg2}`: `lHalfSvdOp`, `globalLHalfSvdOp`,
  `lHalfSvdOp_fintype`, `globalLHalfSvdOp_eq_lHalfSvdOp_of_not_transition`.
- `\label{the3.12}`, `\label{equ3.25}`–`\label{equ3.28}`:
  `isLHalfStationaryPoint_lHalfSvdOp`, `exists_pos_radius_localMin_lHalfSvdOp`,
  `isLocalMin_lHalfSvdOp`, `strict_localMin_lHalfSvdOp_of_injective`,
  `globalLHalfSvdOp_isSparsityMinimizer`,
  `eq_starProjection_globalLHalfSvdOp_of_isSparsityMinimizer`,
  `isSparsityMinimizer_lHalf_iff_of_injective`, `lHalfSvdOp_isSparsityMinimizer_of_not_transition`.
- `\label{the3.13}`, `\label{equ3.29}`–`\label{equ3.32}`: `norm_lHalfSvdOp_le_of_active_bound`,
  `norm_lHalfSvdOp_le_div_alpha_sq`, `tendsto_lHalfSvdOp_apply_starProjection`,
  `isNonlinearRegularizationOnKerOrth_lHalfSvdOp`,
  `isNonlinearRegularizationStrategy_lHalfSvdOp_of_injective`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

open scoped ENNReal InnerProductSpace

private lemma rpow_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

private lemma rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 2]; norm_num

private lemma rpow_third_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 4 = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 4]; norm_num

private lemma rpow_third_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 3 : ℝ) * x = x ^ (4 / 3 : ℝ) := by
  calc x ^ (1 / 3 : ℝ) * x = x ^ (1 / 3 : ℝ) * (x ^ (1 / 3 : ℝ)) ^ 3 := by rw [rpow_third_cubed hx]
    _ = (x ^ (1 / 3 : ℝ)) ^ 4 := by ring
    _ = x ^ (4 / 3 : ℝ) := rpow_third_pow_four hx

private lemma abs_globalHalfThreshold_le_abs_halfThreshold {α σ t : ℝ} (hα : 0 < α) :
    |globalHalfThreshold α σ t| ≤ |halfThreshold α σ t| := by
  rcases le_or_gt |t| (globalHalfCutoff α) with hle | hgt
  · rw [globalHalfThreshold_of_le hle, abs_zero]; exact abs_nonneg _
  · rw [globalHalfThreshold_of_gt hgt,
      halfThreshold_of_gt ((three_quarters_lt_globalHalfCutoff hα).trans hgt)]

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}

/-- Hilbert-space $\ell^{1/2}$-SVD regularization operator synthesized from a singular system
$(\sigma_i, v_i, u_i)$ via the stationary-cutoff scalar half-thresholding map `halfThreshold`. -/
def lHalfSvdOp (_hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) : X :=
  ∑' i, halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) • v i

/-- Unapplied definitional equality for `lHalfSvdOp`. -/
theorem lHalfSvdOp_def (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    lHalfSvdOp hS α yδ =
      ∑' i, halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) • v i := by rfl

/-- Hilbert-space global $\ell^{1/2}$-SVD minimizer operator synthesized via the variational jump
cutoff map `globalHalfThreshold`. -/
def globalLHalfSvdOp (_hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) : X :=
  ∑' i, globalHalfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) • v i

/-- Unapplied definitional equality for `globalLHalfSvdOp`. -/
theorem globalLHalfSvdOp_def (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    globalLHalfSvdOp hS α yδ =
      ∑' i, globalHalfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) • v i := by rfl

/-- Finite-rank SVD sum formula for `lHalfSvdOp` when the singular index type $\iota$ is finite. -/
theorem lHalfSvdOp_fintype [Fintype ι] (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    lHalfSvdOp hS α yδ =
      ∑ i : ι, halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) • v i := by
  rw [lHalfSvdOp_def, tsum_fintype]

/-- When no singular mode falls in the half-open transition interval
$((3/4)\alpha^{2/3}, \mathrm{globalHalfCutoff}(\alpha)]$, `globalLHalfSvdOp` agrees with
`lHalfSvdOp`. -/
theorem globalLHalfSvdOp_eq_lHalfSvdOp_of_not_transition (hS : K.IsSingularSystem σ v u) {α : ℝ}
    (hα : 0 < α) (yδ : Y) (hno : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ∉
      Set.Ioc ((3 / 4) * α ^ (2 / 3 : ℝ)) (globalHalfCutoff α)) :
    globalLHalfSvdOp hS α yδ = lHalfSvdOp hS α yδ := by
  rw [globalLHalfSvdOp_def, lHalfSvdOp_def]
  exact tsum_congr fun i ↦ by rw [globalHalfThreshold_eq_halfThreshold_of_not_mem_Ioc hα (hno i)]

/-- Every output of `lHalfSvdOp` belongs to $(\ker K)^\perp$. -/
theorem lHalfSvdOp_mem_ker_orthogonal (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    lHalfSvdOp hS α yδ ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ :=
  tsum_smul_mem_ker_orthogonal hS _

/-- Every output of `globalLHalfSvdOp` belongs to $(\ker K)^\perp$. -/
theorem globalLHalfSvdOp_mem_ker_orthogonal (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    globalLHalfSvdOp hS α yδ ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ :=
  tsum_smul_mem_ker_orthogonal hS _

private lemma lHalfSvdCoeff_sq_le_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ}
    (hα : 0 < α) (hc₀ : 0 ≤ c) {yδ : Y}
    (hc : ∀ i, (3 / 4) * α ^ (2 / 3 : ℝ) < |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| → 4 / 3 ≤ c * σ i)
    (i : ι) : (halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2 ≤
      c ^ 2 * ⟪yδ, u i⟫_ℝ ^ 2 := by
  have hσ : 0 < σ i := hS.pos i
  set t := (σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ
  have habs : |halfThreshold α (σ i) t| ≤ c * |⟪yδ, u i⟫_ℝ| := by
    rcases le_or_gt |t| ((3 / 4) * α ^ (2 / 3 : ℝ)) with hle | hgt
    · rw [halfThreshold_of_le hle, abs_zero]; exact mul_nonneg hc₀ (abs_nonneg _)
    · have hdiv : 4 / (3 * σ i) ≤ c := by rw [div_le_iff₀ (by positivity)]; linarith [hc i hgt]
      calc |halfThreshold α (σ i) t| ≤ (4 * |⟪yδ, u i⟫_ℝ|) / (3 * σ i) :=
            abs_halfThreshold_scaled_le hα hσ
        _ = (4 / (3 * σ i)) * |⟪yδ, u i⟫_ℝ| := by ring
        _ ≤ c * |⟪yδ, u i⟫_ℝ| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Square-summability of the half-thresholded singular coefficients under an active-mode lower
bound $4 / 3 \le c \sigma_i$. -/
theorem summable_lHalfSvdCoeff_sq_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ}
    (hα : 0 < α) (hc₀ : 0 ≤ c) {yδ : Y}
    (hc : ∀ i, (3 / 4) * α ^ (2 / 3 : ℝ) < |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| → 4 / 3 ≤ c * σ i) :
    Summable (fun i ↦ (halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2) :=
  ((summable_inner_sq_real hS.orthonormal_left yδ).mul_left (c ^ 2)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (lHalfSvdCoeff_sq_le_of_active_bound hS hα hc₀ hc)

private lemma active_mode_cube_lt (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) {yδ : Y}
    {i : ι} (hi : (3 / 4) * α ^ (2 / 3 : ℝ) < |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ|) :
    (27 / 64) * α ^ 2 < σ i * ‖yδ‖ ^ 3 := by
  have hσ : 0 < σ i := hS.pos i
  set a := α ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hα _
  set s := (σ i) ^ (1 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hσ _
  have hinner : |⟪yδ, u i⟫_ℝ| ≤ ‖yδ‖ := by
    simpa [hS.orthonormal_left.norm_eq_one i] using abs_real_inner_le_norm yδ (u i)
  have hlt : (3 / 4) * a ^ 2 < s * ‖yδ‖ := by
    calc (3 / 4) * a ^ 2 = (3 / 4) * α ^ (2 / 3 : ℝ) := by rw [rpow_third_sq hα.le]
      _ < |s * ⟪yδ, u i⟫_ℝ| := hi
      _ = s * |⟪yδ, u i⟫_ℝ| := by rw [abs_mul, abs_of_pos hs]
      _ ≤ s * ‖yδ‖ := mul_le_mul_of_nonneg_left hinner hs.le
  calc (27 / 64) * α ^ 2 = ((3 / 4) * a ^ 2) ^ 3 := by rw [← rpow_third_cubed hα.le]; ring
    _ < (s * ‖yδ‖) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    _ = σ i * ‖yδ‖ ^ 3 := by rw [mul_pow, rpow_third_cubed hσ.le]

private lemma active_mode_sigma_lower_bound (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    {yδ : Y} {i : ι} (hi : (3 / 4) * α ^ (2 / 3 : ℝ) < |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ|) :
    4 / 3 ≤ ((256 * ‖yδ‖ ^ 3) / (81 * α ^ 2)) * σ i := by
  have hmul := mul_lt_mul_of_pos_left (active_mode_cube_lt hS hα hi)
    (show 0 < 256 / (81 * α ^ 2) by positivity)
  have hlhs : (256 / (81 * α ^ 2)) * ((27 / 64) * α ^ 2) = (4 / 3 : ℝ) := by field_simp; ring
  have hrhs : (256 / (81 * α ^ 2)) * (σ i * ‖yδ‖ ^ 3) =
      ((256 * ‖yδ‖ ^ 3) / (81 * α ^ 2)) * σ i := by ring
  linarith

/-- Unconditional square-summability of the half-thresholded singular coefficients for every
$\alpha > 0$ and $y^\delta \in Y$. -/
theorem summable_lHalfSvdCoeff_sq (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    Summable (fun i ↦ (halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2) :=
  summable_lHalfSvdCoeff_sq_of_active_bound hS hα (by positivity)
    fun _ hi ↦ active_mode_sigma_lower_bound hS hα hi

/-- Unconditional square-summability of the global half-thresholded singular coefficients for every
$\alpha > 0$ and $y^\delta \in Y$. -/
theorem summable_globalLHalfSvdCoeff_sq (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (yδ : Y) :
    Summable (fun i ↦ (globalHalfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2) :=
  (summable_lHalfSvdCoeff_sq hS hα yδ).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦
    sq_le_sq.mpr (abs_globalHalfThreshold_le_abs_halfThreshold hα)

/-- Right-singular coordinate projection of `lHalfSvdOp` for $\alpha > 0$. -/
theorem inner_lHalfSvdOp_right (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y)
    (j : ι) : ⟪lHalfSvdOp hS α yδ, v j⟫_ℝ =
      halfThreshold α (σ j) ((σ j) ^ (1 / 3 : ℝ) * ⟪yδ, u j⟫_ℝ) :=
  inner_tsum_smul_eq hS.orthonormal_right (summable_lHalfSvdCoeff_sq hS hα yδ) j

/-- Right-singular coordinate projection of `globalLHalfSvdOp` for $\alpha > 0$. -/
theorem inner_globalLHalfSvdOp_right (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y)
    (j : ι) : ⟪globalLHalfSvdOp hS α yδ, v j⟫_ℝ =
      globalHalfThreshold α (σ j) ((σ j) ^ (1 / 3 : ℝ) * ⟪yδ, u j⟫_ℝ) :=
  inner_tsum_smul_eq hS.orthonormal_right (summable_globalLHalfSvdCoeff_sq hS hα yδ) j

/-- Parseval identity for `lHalfSvdOp` when $\alpha > 0$. -/
theorem norm_sq_lHalfSvdOp (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ‖lHalfSvdOp hS α yδ‖ ^ 2 =
      ∑' i, (halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2 :=
  norm_sq_tsum_smul_eq hS.orthonormal_right (summable_lHalfSvdCoeff_sq hS hα yδ)

/-- Parseval identity for `globalLHalfSvdOp` when $\alpha > 0$. -/
theorem norm_sq_globalLHalfSvdOp (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ‖globalLHalfSvdOp hS α yδ‖ ^ 2 =
      ∑' i, (globalHalfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2 :=
  norm_sq_tsum_smul_eq hS.orthonormal_right (summable_globalLHalfSvdCoeff_sq hS hα yδ)

/-- For compact $K$ and $\alpha > 0$, `lHalfSvdOp hS α yδ` has finite right-singular support. -/
theorem isBasisSparse_lHalfSvdOp (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K)
    {α : ℝ} (hα : 0 < α) (yδ : Y) : IsBasisSparse v (lHalfSvdOp hS α yδ) := by
  rw [isBasisSparse_iff]
  set ε : ℝ := (27 * α ^ 2) / (64 * (‖yδ‖ ^ 3 + 1))
  refine (hS.finite_le_sigma hK (show 0 < ε by positivity)).subset fun i hi ↦ ?_
  rw [mem_basisSupport_iff, inner_lHalfSvdOp_right hS hα yδ i] at hi
  have hcube := active_mode_cube_lt hS hα ((halfThreshold_ne_zero_iff hα (hS.pos i)).mp hi)
  have hσ_pos : 0 < σ i := hS.pos i; change ε ≤ σ i; rw [div_le_iff₀ (by positivity)]; linarith

/-- For compact $K$ and $\alpha > 0$, `globalLHalfSvdOp hS α yδ` has finite right-singular
support. -/
theorem isBasisSparse_globalLHalfSvdOp (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K)
    {α : ℝ} (hα : 0 < α) (yδ : Y) : IsBasisSparse v (globalLHalfSvdOp hS α yδ) := by
  have hs := isBasisSparse_lHalfSvdOp hS hK hα yδ; rw [isBasisSparse_iff] at hs ⊢
  refine hs.subset fun i hi ↦ ?_
  rw [mem_basisSupport_iff, inner_globalLHalfSvdOp_right hS hα yδ i] at hi
  rw [mem_basisSupport_iff, inner_lHalfSvdOp_right hS hα yδ i]
  exact abs_pos.mp ((abs_pos.mpr hi).trans_le (abs_globalHalfThreshold_le_abs_halfThreshold hα))

/-- `lHalfSvdOp hS α yδ` satisfies the active-coordinate $\ell^{1/2}$ stationary equation. -/
theorem isLHalfStationaryPoint_lHalfSvdOp (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (yδ : Y) : IsLHalfStationaryPoint K v α yδ (lHalfSvdOp hS α yδ) := by
  rw [isLHalfStationaryPoint_iff_coord hS]; intro i hi
  rw [inner_lHalfSvdOp_right hS hα yδ i] at hi ⊢; rw [realSign_eq_ite_of_ne_zero hi]
  exact halfThreshold_first_order_eq hα (hS.pos i)
    ((halfThreshold_ne_zero_iff hα (hS.pos i)).mp hi)

/-- `globalLHalfSvdOp hS α yδ` satisfies the active-coordinate $\ell^{1/2}$ stationary equation. -/
theorem isLHalfStationaryPoint_globalLHalfSvdOp (hS : K.IsSingularSystem σ v u) {α : ℝ}
    (hα : 0 < α) (yδ : Y) : IsLHalfStationaryPoint K v α yδ (globalLHalfSvdOp hS α yδ) := by
  rw [isLHalfStationaryPoint_iff_coord hS]; intro i hi
  rw [inner_globalLHalfSvdOp_right hS hα yδ i] at hi ⊢
  have hgt := (globalHalfThreshold_ne_zero_iff hα (hS.pos i)).mp hi
  have ht := (three_quarters_lt_globalHalfCutoff hα).trans hgt
  have heq : globalHalfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) =
      halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) := by
    rw [globalHalfThreshold_of_gt hgt, halfThreshold_of_gt ht]
  rw [heq] at hi ⊢; rw [realSign_eq_ite_of_ne_zero hi]
  exact halfThreshold_first_order_eq hα (hS.pos i) ht

private lemma exists_admissible_localRadius (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ∃ ρ > 0, ρ ≤ (4 * α ^ (2 / 3 : ℝ)) / (9 * (‖K‖ + 1) ^ (4 / 3 : ℝ)) ∧
      ∀ i, ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ ≠ 0 →
        ρ ≤ |⟪lHalfSvdOp hS α yδ, v i⟫_ℝ| - α ^ (2 / 3 : ℝ) / (4 * (σ i) ^ (4 / 3 : ℝ)) := by
  set xStar := lHalfSvdOp hS α yδ
  set ρ₀ : ℝ := (4 * α ^ (2 / 3 : ℝ)) / (9 * (‖K‖ + 1) ^ (4 / 3 : ℝ))
  have hρ₀ : 0 < ρ₀ := by
    have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
    have : 0 < (‖K‖ + 1) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith [norm_nonneg K]) _
    positivity
  have hs := isBasisSparse_lHalfSvdOp hS hK hα yδ
  rw [isBasisSparse_iff] at hs
  set Λ : Finset ι := hs.toFinset
  set gap : ι → ℝ := fun i ↦ |⟪xStar, v i⟫_ℝ| - α ^ (2 / 3 : ℝ) / (4 * (σ i) ^ (4 / 3 : ℝ))
  have hgap_pos : ∀ i ∈ Λ, 0 < gap i := fun i hi ↦ by
    have hne : ⟪xStar, v i⟫_ℝ ≠ 0 := (mem_basisSupport_iff v xStar i).mp (hs.mem_toFinset.mp hi)
    change 0 < |⟪xStar, v i⟫_ℝ| - α ^ (2 / 3 : ℝ) / (4 * (σ i) ^ (4 / 3 : ℝ))
    rw [inner_lHalfSvdOp_right hS hα yδ i] at hne ⊢
    exact sub_pos.mpr (abs_halfThreshold_gt hα (hS.pos i)
      ((halfThreshold_ne_zero_iff hα (hS.pos i)).mp hne))
  by_cases hΛ : Λ.Nonempty
  · refine ⟨min ρ₀ (Λ.inf' hΛ gap),
      lt_min hρ₀ ((Finset.lt_inf'_iff hΛ).mpr hgap_pos), min_le_left _ _, fun i hne ↦ ?_⟩
    exact (min_le_right _ _).trans
      (Finset.inf'_le gap (hs.mem_toFinset.mpr ((mem_basisSupport_iff v xStar i).mpr hne)))
  · exact ⟨ρ₀, hρ₀, le_rfl, fun i hne ↦
      False.elim (hΛ ⟨i, hs.mem_toFinset.mpr ((mem_basisSupport_iff v xStar i).mpr hne)⟩)⟩

private lemma lHalfSvdOp_coord_diff_ge (hS : K.IsSingularSystem σ v u) {α ρ : ℝ} (hα : 0 < α)
    {yδ : Y} (hρ_inact : ρ ≤ (4 * α ^ (2 / 3 : ℝ)) / (9 * (‖K‖ + 1) ^ (4 / 3 : ℝ)))
    (hρ_act : ∀ i, ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ ≠ 0 →
      ρ ≤ |⟪lHalfSvdOp hS α yδ, v i⟫_ℝ| - α ^ (2 / 3 : ℝ) / (4 * (σ i) ^ (4 / 3 : ℝ)))
    {h : X} (hh : ‖h‖ ≤ ρ) (i : ι) :
    (if ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0) ≤
      ((σ i * ⟪lHalfSvdOp hS α yδ + h, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
        α * |⟪lHalfSvdOp hS α yδ + h, v i⟫_ℝ| ^ (1 / 2 : ℝ)) -
      ((σ i * ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
        α * |⟪lHalfSvdOp hS α yδ, v i⟫_ℝ| ^ (1 / 2 : ℝ)) ∧
    (⟪h, v i⟫_ℝ ≠ 0 →
      0 < ((σ i * ⟪lHalfSvdOp hS α yδ + h, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
            α * |⟪lHalfSvdOp hS α yδ + h, v i⟫_ℝ| ^ (1 / 2 : ℝ)) -
          ((σ i * ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
            α * |⟪lHalfSvdOp hS α yδ, v i⟫_ℝ| ^ (1 / 2 : ℝ))) := by
  have hσ : 0 < σ i := hS.pos i
  have hhi_le : |⟪h, v i⟫_ℝ| ≤ ρ :=
    (show |⟪h, v i⟫_ℝ| ≤ ‖h‖ by
      simpa [hS.orthonormal_right.norm_eq_one i] using abs_real_inner_le_norm h (v i)).trans hh
  rw [inner_add_left, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  by_cases hu0 : ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ = 0
  · simp only [hu0, ↓reduceIte, zero_add, mul_zero, zero_sub, neg_sq, abs_zero, Real.sqrt_zero,
      add_zero]
    have hu0' : halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ) = 0 := by
      rwa [inner_lHalfSvdOp_right hS hα yδ i] at hu0
    have hy_le := (halfThreshold_eq_zero_iff hα hσ).mp hu0'
    have hσK : (σ i + 1) ^ (4 / 3 : ℝ) ≤ (‖K‖ + 1) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hS.sigma_le_opNorm i]) (by positivity)
    have hα23 : 0 ≤ 4 * α ^ (2 / 3 : ℝ) := by
      have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
    have hσ1_pos : 0 < 9 * (σ i + 1) ^ (4 / 3 : ℝ) := by
      have : 0 < (σ i + 1) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _; positivity
    have hrad_le := div_le_div_of_nonneg_left hα23 hσ1_pos (by linarith :
      9 * (σ i + 1) ^ (4 / 3 : ℝ) ≤ 9 * (‖K‖ + 1) ^ (4 / 3 : ℝ))
    have hquad :=
      lHalfCoord_inactive_quad_growth hα hσ hy_le ((hhi_le.trans hρ_inact).trans hrad_le)
    exact ⟨hquad, fun hne ↦ (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero hne)).trans_le hquad⟩
  · simp only [hu0, ↓reduceIte]
    have hh_gap : |⟪h, v i⟫_ℝ| ≤ |halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)| -
        α ^ (2 / 3 : ℝ) / (4 * (σ i) ^ (4 / 3 : ℝ)) := by
      have h1 := hhi_le.trans (hρ_act i hu0); rwa [inner_lHalfSvdOp_right hS hα yδ i] at h1
    rw [inner_lHalfSvdOp_right hS hα yδ i] at hu0 ⊢
    have ht := (halfThreshold_ne_zero_iff hα hσ).mp hu0
    exact ⟨lHalfCoord_active_local_min hα hσ ht hh_gap,
      lHalfCoord_active_strict_local_min hα hσ ht hh_gap⟩

/-- Local optimality of `lHalfSvdOp hS α yδ` on an explicit positive ball $\|h\| \le \rho$ for
compact $K$ and $\alpha > 0$, together with inactive-mode quadratic growth on summable moves. -/
theorem exists_pos_radius_localMin_lHalfSvdOp (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ∃ ρ > 0, ∀ h : X, ‖h‖ ≤ ρ →
      sparsityObjectiveENNReal K v (1 / 2) α yδ (lHalfSvdOp hS α yδ) ≤
        sparsityObjectiveENNReal K v (1 / 2) α yδ (lHalfSvdOp hS α yδ + h) ∧
      (Summable (fun i ↦ |⟪lHalfSvdOp hS α yδ + h, v i⟫_ℝ| ^ (1 / 2 : ℝ)) →
        (∑' i, if ⟪lHalfSvdOp hS α yδ, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0) ≤
          sparsityObjective K v (1 / 2) α yδ (lHalfSvdOp hS α yδ + h) -
            sparsityObjective K v (1 / 2) α yδ (lHalfSvdOp hS α yδ)) := by
  obtain ⟨ρ, hρ_pos, hρ_inact, hρ_act⟩ := exists_admissible_localRadius hS hK hα yδ
  set xStar := lHalfSvdOp hS α yδ
  have hsum0 : Summable (fun i ↦ |⟪xStar, v i⟫_ℝ| ^ (1 / 2 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_lHalfSvdOp hS hK hα yδ) (by norm_num)
  refine ⟨ρ, hρ_pos, fun h hh ↦ ?_⟩
  have hgrowth : Summable (fun i ↦ |⟪xStar + h, v i⟫_ℝ| ^ (1 / 2 : ℝ)) →
      (∑' i, if ⟪xStar, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0) ≤
        sparsityObjective K v (1 / 2) α yδ (xStar + h) -
          sparsityObjective K v (1 / 2) α yδ xStar := fun hsum1 ↦ by
    obtain ⟨hF0, heq0⟩ := sparsityObjective_eq_tsum_coord hS hsum0 (α := α) (yδ := yδ)
    obtain ⟨hF1, heq1⟩ := sparsityObjective_eq_tsum_coord hS hsum1 (α := α) (yδ := yδ)
    have hdiff_sum := hF1.sub hF0
    have hpt := fun i ↦ (lHalfSvdOp_coord_diff_ge hS hα hρ_inact hρ_act hh i).1
    have hlhs_nn : ∀ i, 0 ≤ if ⟪xStar, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0 :=
      fun _ ↦ by split_ifs <;> positivity
    have htsum_le := (hdiff_sum.of_nonneg_of_le hlhs_nn hpt).tsum_le_tsum hpt hdiff_sum
    rw [hF1.tsum_sub hF0] at htsum_le; linarith
  refine ⟨?_, hgrowth⟩
  by_cases hsum1 : Summable (fun i ↦ |⟪xStar + h, v i⟫_ℝ| ^ (1 / 2 : ℝ))
  · rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsum0,
      sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsum1]
    have hnn : 0 ≤ ∑' i, if ⟪xStar, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0 :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    exact ENNReal.ofReal_le_ofReal (by linarith [hgrowth hsum1])
  · have htop : sparsityPenaltyENNReal v (1 / 2) (xStar + h) = ⊤ :=
      not_ne_iff.mp (mt sparsityPenaltyENNReal_ne_top_iff_summable.mp hsum1)
    rw [sparsityObjectiveENNReal_def (x := xStar + h), htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top]
    exact le_top

/-- For compact $K$ and $\alpha > 0$, `lHalfSvdOp hS α yδ` is a local minimizer of the extended
$\ell^{1/2}$ sparsity objective on $X$. -/
theorem isLocalMin_lHalfSvdOp (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K)
    {α : ℝ} (hα : 0 < α) (yδ : Y) :
    IsLocalMin (sparsityObjectiveENNReal K v (1 / 2) α yδ) (lHalfSvdOp hS α yδ) := by
  obtain ⟨ρ, hρ_pos, hball⟩ := exists_pos_radius_localMin_lHalfSvdOp hS hK hα yδ
  filter_upwards [Metric.closedBall_mem_nhds (lHalfSvdOp hS α yδ) hρ_pos] with x hx
  have hnorm : ‖x - lHalfSvdOp hS α yδ‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have hle := (hball (x - lHalfSvdOp hS α yδ) hnorm).1; rwa [add_sub_cancel] at hle

/-- When $K$ is compact and injective and $\alpha > 0$, `lHalfSvdOp hS α yδ` is a strict local
minimizer on an explicit positive ball $\|h\| \le \rho$. -/
theorem strict_localMin_lHalfSvdOp_of_injective (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ∃ ρ > 0, ∀ h : X, ‖h‖ ≤ ρ → h ≠ 0 →
      sparsityObjectiveENNReal K v (1 / 2) α yδ (lHalfSvdOp hS α yδ) <
        sparsityObjectiveENNReal K v (1 / 2) α yδ (lHalfSvdOp hS α yδ + h) := by
  obtain ⟨ρ, hρ_pos, hρ_inact, hρ_act⟩ := exists_admissible_localRadius hS hK hα yδ
  set xStar := lHalfSvdOp hS α yδ
  have hsum0 : Summable (fun i ↦ |⟪xStar, v i⟫_ℝ| ^ (1 / 2 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_lHalfSvdOp hS hK hα yδ) (by norm_num)
  refine ⟨ρ, hρ_pos, fun h hh hh_ne ↦ ?_⟩
  by_cases hsum1 : Summable (fun i ↦ |⟪xStar + h, v i⟫_ℝ| ^ (1 / 2 : ℝ))
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ⟪h, v i₀⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      have hker : h ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) :=
        (hS.mem_ker_iff h).mpr fun i ↦ by rw [real_inner_comm, hall i]
      exact hh_ne (hinj (by simpa using hker))
    obtain ⟨hF0, heq0⟩ := sparsityObjective_eq_tsum_coord hS hsum0 (α := α) (yδ := yδ)
    obtain ⟨hF1, heq1⟩ := sparsityObjective_eq_tsum_coord hS hsum1 (α := α) (yδ := yδ)
    have hdiff_sum := hF1.sub hF0
    have hnn : ∀ i, 0 ≤ ((σ i * ⟪xStar + h, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
            α * |⟪xStar + h, v i⟫_ℝ| ^ (1 / 2 : ℝ)) -
          ((σ i * ⟪xStar, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪xStar, v i⟫_ℝ| ^ (1 / 2 : ℝ)) :=
      fun i ↦ (show 0 ≤ if ⟪xStar, v i⟫_ℝ = 0 then (σ i) ^ 2 * ⟪h, v i⟫_ℝ ^ 2 else 0 by
        split_ifs <;> positivity).trans (lHalfSvdOp_coord_diff_ge hS hα hρ_inact hρ_act hh i).1
    have hpos_i₀ := (lHalfSvdOp_coord_diff_ge hS hα hρ_inact hρ_act hh i₀).2 hi₀
    have hle_tsum := hdiff_sum.le_tsum i₀ fun j _ ↦ hnn j
    rw [hF1.tsum_sub hF0] at hle_tsum
    have hobj0_nn : 0 ≤ sparsityObjective K v (1 / 2) α yδ xStar := by
      rw [sparsityObjective_def, sparsityPenalty_def]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg hα.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsum0,
      sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsum1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsum0]
    have htop : sparsityPenaltyENNReal v (1 / 2) (xStar + h) = ⊤ :=
      not_ne_iff.mp (mt sparsityPenaltyENNReal_ne_top_iff_summable.mp hsum1)
    rw [sparsityObjectiveENNReal_def (x := xStar + h), htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top]
    exact ENNReal.ofReal_lt_top

/-- For compact $K$ and $\alpha > 0$, `globalLHalfSvdOp hS α yδ` is a global minimizer of the
extended $\ell^{1/2}$ sparsity objective over $X$. -/
theorem globalLHalfSvdOp_isSparsityMinimizer (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    IsSparsityMinimizer K v (1 / 2) α yδ (globalLHalfSvdOp hS α yδ) := by
  rw [isSparsityMinimizer_iff_forall_summable (by norm_num : (0 : ℝ) < 1 / 2) hα]
  have hsumG : Summable (fun i ↦ |⟪globalLHalfSvdOp hS α yδ, v i⟫_ℝ| ^ (1 / 2 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_globalLHalfSvdOp hS hK hα yδ) (by norm_num)
  refine ⟨hsumG, fun x hsumx ↦ ?_⟩
  obtain ⟨hFG, heqG⟩ := sparsityObjective_eq_tsum_coord hS hsumG (α := α) (yδ := yδ)
  obtain ⟨hFx, heqx⟩ := sparsityObjective_eq_tsum_coord hS hsumx (α := α) (yδ := yδ)
  have hle : (∑' i, ((σ i * ⟪globalLHalfSvdOp hS α yδ, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 +
        α * |⟪globalLHalfSvdOp hS α yδ, v i⟫_ℝ| ^ (1 / 2 : ℝ))) ≤
      ∑' i, ((σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪x, v i⟫_ℝ| ^ (1 / 2 : ℝ)) := by
    refine hFG.tsum_le_tsum (fun i ↦ ?_) hFx
    rw [inner_globalLHalfSvdOp_right hS hα yδ i, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact lHalfCoord_globalMin hα (hS.pos i) ⟪yδ, u i⟫_ℝ ⟪x, v i⟫_ℝ
  linarith

/-- Away from the transition boundary $|\sigma_i^{1/3}\langle y^\delta, u_i \rangle| =
\mathrm{globalHalfCutoff}(\alpha)$, the orthogonal projection of any global $\ell^{1/2}$ minimizer
onto $(\ker K)^\perp$ equals `globalLHalfSvdOp hS α yδ`. -/
theorem eq_starProjection_globalLHalfSvdOp_of_isSparsityMinimizer
    (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) {yδ : Y}
    (hne : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ≠ globalHalfCutoff α)
    {xStar : X} (hmin : IsSparsityMinimizer K v (1 / 2) α yδ xStar) :
    ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection xStar : X) =
      globalLHalfSvdOp hS α yδ := by
  obtain ⟨hsumStar, hforall⟩ :=
    (isSparsityMinimizer_iff_forall_summable (by norm_num : (0 : ℝ) < 1 / 2) hα).mp hmin
  have hcoord : ∀ i₀ : ι, ⟪xStar, v i₀⟫_ℝ =
      globalHalfThreshold α (σ i₀) ((σ i₀) ^ (1 / 3 : ℝ) * ⟪yδ, u i₀⟫_ℝ) := fun i₀ ↦ by
    refine lHalfCoord_eq_globalHalfThreshold_of_isMin hα (hS.pos i₀) (hne i₀) fun t ↦ ?_
    let _ : DecidableEq ι := Classical.decEq ι
    set x : X := xStar + (t - ⟪xStar, v i₀⟫_ℝ) • v i₀
    have hx_coord : ∀ j : ι, ⟪x, v j⟫_ℝ = if j = i₀ then t else ⟪xStar, v j⟫_ℝ := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp only [x, ↓reduceIte, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hS.orthonormal_right.1 j, one_pow, mul_one]; ring
      · simp only [x, hji, ↓reduceIte, inner_add_left, real_inner_smul_left,
          hS.orthonormal_right.2 (Ne.symm hji), mul_zero, add_zero]
    have hsumx : Summable (fun j ↦ |⟪x, v j⟫_ℝ| ^ (1 / 2 : ℝ)) := by
      have hfin : Summable (fun j ↦
          if j = i₀ then |t| ^ (1 / 2 : ℝ) - |⟪xStar, v i₀⟫_ℝ| ^ (1 / 2 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {i₀}) fun j hj ↦
          ite_eq_right_iff.mpr fun hji ↦ absurd (Finset.mem_singleton.mpr hji) hj
      refine (hsumStar.add hfin).congr fun j ↦ ?_
      rw [hx_coord j]; by_cases hji : j = i₀ <;> simp [hji]
    have hobj_le := hforall x hsumx
    obtain ⟨hF0, heq0⟩ := sparsityObjective_eq_tsum_coord hS hsumStar (α := α) (yδ := yδ)
    obtain ⟨hF1, heq1⟩ := sparsityObjective_eq_tsum_coord hS hsumx (α := α) (yδ := yδ)
    have hterm : ∀ j, (((σ j * ⟪x, v j⟫_ℝ - ⟪yδ, u j⟫_ℝ) ^ 2 + α * |⟪x, v j⟫_ℝ| ^ (1 / 2 : ℝ)) -
        ((σ j * ⟪xStar, v j⟫_ℝ - ⟪yδ, u j⟫_ℝ) ^ 2 + α * |⟪xStar, v j⟫_ℝ| ^ (1 / 2 : ℝ))) =
        if j = i₀ then ((σ i₀ * t - ⟪yδ, u i₀⟫_ℝ) ^ 2 + α * Real.sqrt |t|) -
          ((σ i₀ * ⟪xStar, v i₀⟫_ℝ - ⟪yδ, u i₀⟫_ℝ) ^ 2 + α * Real.sqrt |⟪xStar, v i₀⟫_ℝ|)
        else 0 := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp only [hx_coord, ↓reduceIte, ← Real.sqrt_eq_rpow]
      · simp only [hx_coord, hji, ↓reduceIte, sub_self]
    have hdiff_eq := (tsum_congr hterm).trans (tsum_ite_eq i₀ _)
    have htsum_sub := hF1.tsum_sub hF0; linarith
  rw [← (singularSystem_expansions_real hS xStar 0).1.tsum_eq, globalLHalfSvdOp_def]
  exact tsum_congr fun i ↦ by rw [hcoord i]

/-- When $K$ is injective and no singular mode lies on the variational jump boundary, every global
$\ell^{1/2}$ minimizer equals `globalLHalfSvdOp hS α yδ`. -/
theorem eq_globalLHalfSvdOp_of_isSparsityMinimizer_of_injective
    (hS : K.IsSingularSystem σ v u) (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) {yδ : Y}
    (hne : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ≠ globalHalfCutoff α) {xStar : X}
    (hmin : IsSparsityMinimizer K v (1 / 2) α yδ xStar) : xStar = globalLHalfSvdOp hS α yδ := by
  have hx : xStar ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]; trivial
  have hproj := eq_starProjection_globalLHalfSvdOp_of_isSparsityMinimizer hS hα hne hmin
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at hproj

/-- Exact characterization of global $\ell^{1/2}$ minimizers for compact injective $K$ away from
the variational jump boundary. -/
theorem isSparsityMinimizer_lHalf_iff_of_injective (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) {yδ : Y}
    (hne : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ≠ globalHalfCutoff α) (xStar : X) :
    IsSparsityMinimizer K v (1 / 2) α yδ xStar ↔ xStar = globalLHalfSvdOp hS α yδ :=
  ⟨eq_globalLHalfSvdOp_of_isSparsityMinimizer_of_injective hS hinj hα hne,
    fun h ↦ h ▸ globalLHalfSvdOp_isSparsityMinimizer hS hK hα yδ⟩

/-- Outside $((3/4)\alpha^{2/3}, \mathrm{globalHalfCutoff}(\alpha)]$, `lHalfSvdOp hS α yδ` is a
global minimizer of the $\ell^{1/2}$ objective for compact $K$. -/
theorem lHalfSvdOp_isSparsityMinimizer_of_not_transition (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) {α : ℝ} (hα : 0 < α) {yδ : Y}
    (hno : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ∉
      Set.Ioc ((3 / 4) * α ^ (2 / 3 : ℝ)) (globalHalfCutoff α)) :
    IsSparsityMinimizer K v (1 / 2) α yδ (lHalfSvdOp hS α yδ) := by
  rw [← globalLHalfSvdOp_eq_lHalfSvdOp_of_not_transition hS hα yδ hno]
  exact globalLHalfSvdOp_isSparsityMinimizer hS hK hα yδ

/-- Outside $((3/4)\alpha^{2/3}, \mathrm{globalHalfCutoff}(\alpha)]$, `lHalfSvdOp hS α yδ` is the
unique global $\ell^{1/2}$ minimizer for compact injective $K$. -/
theorem isSparsityMinimizer_eq_lHalfSvdOp_iff_of_not_transition (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) {yδ : Y}
    (hno : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ∉
      Set.Ioc ((3 / 4) * α ^ (2 / 3 : ℝ)) (globalHalfCutoff α)) (xStar : X) :
    IsSparsityMinimizer K v (1 / 2) α yδ xStar ↔ xStar = lHalfSvdOp hS α yδ := by
  have hne : ∀ i, |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| ≠ globalHalfCutoff α := fun i heq ↦
    hno i ⟨heq ▸ three_quarters_lt_globalHalfCutoff hα, heq.le⟩
  rw [isSparsityMinimizer_lHalf_iff_of_injective hS hK hinj hα hne,
    globalLHalfSvdOp_eq_lHalfSvdOp_of_not_transition hS hα yδ hno]

/-- Active-mode norm bound $\|\mathcal{R}_\alpha y^\delta\| \le c \|y^\delta\|$ whenever
$4 / 3 \le c \sigma_i$ holds on every active singular mode. -/
theorem norm_lHalfSvdOp_le_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ}
    (hα : 0 < α) (hc₀ : 0 ≤ c) {yδ : Y}
    (hc : ∀ i, (3 / 4) * α ^ (2 / 3 : ℝ) < |(σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ| → 4 / 3 ≤ c * σ i) :
    ‖lHalfSvdOp hS α yδ‖ ≤ c * ‖yδ‖ := by
  have hsum_lhs := summable_lHalfSvdCoeff_sq_of_active_bound hS hα hc₀ hc
  have hsum_rhs := (summable_inner_sq_real hS.orthonormal_left yδ).mul_left (c ^ 2)
  have hsq : ‖lHalfSvdOp hS α yδ‖ ^ 2 ≤ (c * ‖yδ‖) ^ 2 := by
    calc ‖lHalfSvdOp hS α yδ‖ ^ 2
        = ∑' i, (halfThreshold α (σ i) ((σ i) ^ (1 / 3 : ℝ) * ⟪yδ, u i⟫_ℝ)) ^ 2 :=
          norm_sq_lHalfSvdOp hS hα yδ
      _ ≤ ∑' i, c ^ 2 * ⟪yδ, u i⟫_ℝ ^ 2 :=
          hsum_lhs.tsum_le_tsum (lHalfSvdCoeff_sq_le_of_active_bound hS hα hc₀ hc) hsum_rhs
      _ = c ^ 2 * ∑' i, ⟪yδ, u i⟫_ℝ ^ 2 := tsum_mul_left
      _ ≤ c ^ 2 * ‖yδ‖ ^ 2 := mul_le_mul_of_nonneg_left (tsum_inner_left_sq_le hS yδ) (sq_nonneg c)
      _ = (c * ‖yδ‖) ^ 2 := by ring
  calc ‖lHalfSvdOp hS α yδ‖ = Real.sqrt (‖lHalfSvdOp hS α yδ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((c * ‖yδ‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c * ‖yδ‖ := Real.sqrt_sq (mul_nonneg hc₀ (norm_nonneg yδ))

/-- Unconditional data-dependent norm bound
$\|\mathcal{R}_\alpha y^\delta\| \le \frac{256 \|y^\delta\|^3}{81 \alpha^2} \|y^\delta\|$ for
$\alpha > 0$. -/
theorem norm_lHalfSvdOp_le_div_alpha_sq (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (yδ : Y) : ‖lHalfSvdOp hS α yδ‖ ≤ ((256 * ‖yδ‖ ^ 3) / (81 * α ^ 2)) * ‖yδ‖ :=
  norm_lHalfSvdOp_le_of_active_bound hS hα (by positivity)
    fun _ hi ↦ active_mode_sigma_lower_bound hS hα hi

/-- Pointwise strong convergence $\mathcal{R}_\alpha(K x) \to P_{(\ker K)^\perp} x$ as
$\alpha \to 0^+$ for the Hilbert-space $\ell^{1/2}$-SVD regularization operator. -/
theorem tendsto_lHalfSvdOp_apply_starProjection (hS : K.IsSingularSystem σ v u) (x : X) :
    Filter.Tendsto (fun α ↦ lHalfSvdOp hS α (K x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x : X)) := by
  have hsum_x := summable_inner_sq_real hS.orthonormal_right x
  have hdom : Filter.Tendsto (fun α : ℝ ↦
      ∑' i, (halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (f := fun (α : ℝ) (i : ι) ↦
        (halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ) ^ 2)
      (g := fun _ : ι ↦ (0 : ℝ)) hsum_x (fun i ↦ ?_) ?_
    · simpa only [tsum_zero] using ht
    · have hsub : Filter.Tendsto
          (fun α : ℝ ↦ halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa only [sub_self] using
          (tendsto_halfThreshold_apply (hS.pos i) ⟪x, v i⟫_ℝ).sub_const ⟪x, v i⟫_ℝ
      simpa using hsub.pow 2
    · filter_upwards [self_mem_nhdsWithin] with α hα i
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (abs_halfThreshold_apply_sub_le hα (hS.pos i))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Filter.Tendsto (fun α : ℝ ↦ Real.sqrt
      (∑' i, (halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdom
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have harg : ∀ i, (σ i) ^ (1 / 3 : ℝ) * ⟪K x, u i⟫_ℝ = (σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ :=
    fun i ↦ by
      rw [hS.inner_apply_left_real x i, ← mul_assoc, rpow_third_mul_self (hS.sigma_nonneg i)]
  have hc_sq := (summable_lHalfSvdCoeff_sq hS hα (K x)).congr fun i ↦ by rw [harg i]
  have hdiff_sq : Summable (fun i ↦
      (halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ) ^ 2) :=
    hsum_x.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦
      sq_le_sq.mpr (abs_halfThreshold_apply_sub_le hα (hS.pos i))
  have hs1 := summable_smul_of_summable_sq hS.orthonormal_right hc_sq
  have hP_hasSum := (singularSystem_expansions_real hS x 0).1
  have hR_eq : lHalfSvdOp hS α (K x) =
      ∑' i, halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) • v i := by
    rw [lHalfSvdOp_def]; exact tsum_congr fun i ↦ by rw [harg i]
  have hsub_eq : lHalfSvdOp hS α (K x) - ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x : X) =
      ∑' i, (halfThreshold α (σ i) ((σ i) ^ (4 / 3 : ℝ) * ⟪x, v i⟫_ℝ) - ⟪x, v i⟫_ℝ) • v i := by
    rw [hR_eq, ← hP_hasSum.tsum_eq, ← hs1.tsum_sub hP_hasSum.summable]
    exact tsum_congr fun i ↦ (sub_smul _ _ _).symm
  have hnorm_sq := norm_sq_tsum_smul_eq hS.orthonormal_right hdiff_sq
  rw [← hsub_eq] at hnorm_sq; rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Nonlinear regularization strategy property on $(\ker K)^\perp$ for `lHalfSvdOp hS`. -/
theorem isNonlinearRegularizationOnKerOrth_lHalfSvdOp (hS : K.IsSingularSystem σ v u) :
    IsNonlinearRegularizationOnKerOrth K (lHalfSvdOp hS) := by
  rw [isNonlinearRegularizationOnKerOrth_iff]
  exact tendsto_lHalfSvdOp_apply_starProjection hS

/-- When $K$ is injective, `lHalfSvdOp hS` is a nonlinear regularization strategy on all of $X$:
$\mathcal{R}_\alpha(K x) \to x$ as $\alpha \to 0^+$ for every $x \in X$. -/
theorem isNonlinearRegularizationStrategy_lHalfSvdOp_of_injective (hS : K.IsSingularSystem σ v u)
    (hK : Function.Injective K) : IsNonlinearRegularizationStrategy K (lHalfSvdOp hS) :=
  (isNonlinearRegularizationOnKerOrth_lHalfSvdOp hS).toStrategy_of_injective hK

end Papers.arxiv_2506_11379
