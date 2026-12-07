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
public import Papers.arxiv_2506_11379.SoftThresholding
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# $\ell^1$-SVD Sparsity Regularization Operator, Variational Optimality, and Convergence Rates

This module formalizes Section 3.1 of Long Li and Liang Ding, *"SVD method for sparse recovery"*
(`arXiv:2506.11379v1`) on general real Hilbert spaces under standard Lean axioms. It defines the
nonlinear $\ell^1$-SVD soft-thresholding operator $\mathcal{R}_\alpha$, proves its square-summable
synthesis, compact finite-support sparsity, global variational optimality and quadratic growth for
the $\ell^1$-penalized functional $\Phi_\alpha$, nonlinear regularization convergence on
$(\ker K)^\perp$ (and on $X$ when $K$ is injective), source-condition approximation rates, noisy
stability, and end-to-end reconstruction rates.

## Main declarations

- `Papers.arxiv_2506_11379.l1SvdOp`, `Papers.arxiv_2506_11379.l1SvdOp_eq_rescaled`,
  `Papers.arxiv_2506_11379.l1SvdOp_fintype`: $\ell^1$-SVD soft-thresholding operator, rescaled
  form, and finite-rank Algorithm 1 formula (Eqs. 1.6, 3.4, Algorithm 1).
- `Papers.arxiv_2506_11379.summable_l1SvdCoeff_sq`,
  `Papers.arxiv_2506_11379.inner_l1SvdOp_right`, `Papers.arxiv_2506_11379.norm_sq_l1SvdOp`,
  `Papers.arxiv_2506_11379.isBasisSparse_l1SvdOp`: $\ell^2$ synthesis and compact sparsity.
- `Papers.arxiv_2506_11379.l1SvdOp_first_order_eq`,
  `Papers.arxiv_2506_11379.l1SvdOp_quad_growth`,
  `Papers.arxiv_2506_11379.l1SvdOp_isSparsityMinimizer`,
  `Papers.arxiv_2506_11379.eq_starProjection_l1SvdOp_of_isSparsityMinimizer`,
  `Papers.arxiv_2506_11379.isSparsityMinimizer_l1_iff_of_injective`,
  `Papers.arxiv_2506_11379.l1SvdOp_strict_min_of_injective`: variational optimality, quadratic
  growth, and uniqueness when $\ker K = \{0\}$ (Theorem 3.3, Remark 3.4, Eqs. 3.2, 3.4–3.7).
- `Papers.arxiv_2506_11379.norm_l1SvdOp_le_of_active_bound`,
  `Papers.arxiv_2506_11379.norm_sq_l1SvdOp_apply_sub_starProjection`,
  `Papers.arxiv_2506_11379.isNonlinearRegularizationOnKerOrth_l1SvdOp`,
  `Papers.arxiv_2506_11379.isNonlinearRegularizationStrategy_l1SvdOp_of_injective`: norm bound,
  exact coordinate bias, and $\alpha \to 0^+$ convergence (Theorem 3.6, Eqs. 3.8–3.15).
- `Papers.arxiv_2506_11379.norm_l1SvdOp_adjoint_sub_le_of_sigma_le`,
  `Papers.arxiv_2506_11379.norm_l1SvdOp_gram_sub_le_of_sigma_sq_le`,
  `Papers.arxiv_2506_11379.norm_l1SvdOp_adjoint_sub_le_l43`,
  `Papers.arxiv_2506_11379.norm_l1SvdOp_gram_sub_le_l1`,
  `Papers.arxiv_2506_11379.norm_l1SvdOp_sparse_sub_le`: source-condition rates (Theorem 3.8).
- `Papers.arxiv_2506_11379.norm_l1SvdOp_sub_le_of_active`,
  `Papers.arxiv_2506_11379.norm_l1SvdOp_sub_le_div_alpha`,
  `Papers.arxiv_2506_11379.l1SvdOp_noisy_rate_adjoint_l43`,
  `Papers.arxiv_2506_11379.l1SvdOp_noisy_rate_gram_l1`,
  `Papers.arxiv_2506_11379.l1SvdOp_noisy_rate_sparse`: noisy stability and reconstruction rates
  (Theorem 3.9, Eqs. 3.18–3.20).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`), Section 3.1:
- `\label{equ1.6}`, `\label{alg1}`: `l1SvdOp`, `l1SvdOp_eq_rescaled`,
  `l1SvdOp_fintype`.
- `\label{the3.3}`, `\label{equ3.5}`–`\label{equ3.7}`:
  `l1SvdOp_first_order_eq`, `l1SvdOp_quad_growth`, `l1SvdOp_isSparsityMinimizer`,
  `eq_starProjection_l1SvdOp_of_isSparsityMinimizer`, `isSparsityMinimizer_l1_iff_of_injective`,
  `l1SvdOp_strict_min_of_injective`.
- `\label{the3.6}`, `\label{equ3.8}`–`\label{equ3.15}`: `norm_l1SvdOp_le_of_active_bound`,
  `norm_l1SvdOp_le_div_alpha`, `norm_sq_l1SvdOp_apply_sub_starProjection`,
  `isNonlinearRegularizationOnKerOrth_l1SvdOp`,
  `isNonlinearRegularizationStrategy_l1SvdOp_of_injective`.
- `\label{the3.8}`, `\label{equ3.17}`: `norm_l1SvdOp_adjoint_sub_le_of_sigma_le`,
  `norm_l1SvdOp_gram_sub_le_of_sigma_sq_le`, `norm_l1SvdOp_adjoint_sub_le_l43`,
  `norm_l1SvdOp_gram_sub_le_l1`, `norm_l1SvdOp_sparse_sub_le`.
- `\label{the3.9}`, `\label{equ3.18}`–`\label{equ3.20}`: `norm_l1SvdOp_sub_le_of_active`,
  `norm_l1SvdOp_sub_le_div_alpha`, `l1SvdOp_noisy_rate_adjoint_l43`,
  `l1SvdOp_noisy_rate_gram_l1`, `l1SvdOp_noisy_rate_sparse`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

open scoped ENNReal InnerProductSpace

private lemma norm_le_of_sq_le_sq {V : Type*} [SeminormedAddCommGroup V] {v : V} {B : ℝ}
    (hB : 0 ≤ B) (h : ‖v‖ ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h
    _ = B := Real.sqrt_sq hB

private lemma summable_rpow_one_iff {ι : Type*} {f : ι → ℝ} :
    Summable (fun i ↦ (f i) ^ (1 : ℝ)) ↔ Summable f :=
  summable_congr fun i ↦ Real.rpow_one (f i)

section L1Regularization

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}

/-- Nonlinear $\ell^1$-SVD soft-thresholding regularization operator
$\mathcal{R}_\alpha(y^\delta) = \sum_i \frac{1}{\sigma_i^2} \mathcal{S}_\alpha(\sigma_i \langle
y^\delta, u_i \rangle) v_i$ associated with a singular system $(\sigma_i, v_i, u_i)$ of $K$. -/
def l1SvdOp (_hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) : X :=
  ∑' i, ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) • v i

/-- Unapplied definitional series representation of `l1SvdOp`. -/
theorem l1SvdOp_def (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    l1SvdOp hS α yδ =
      ∑' i, ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) • v i := by rfl

/-- `l1SvdOp` maps the zero data vector to $0$ whenever $0 \le \alpha$. -/
@[simp] theorem l1SvdOp_zero_right (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 ≤ α) :
    l1SvdOp hS α 0 = 0 := by rw [l1SvdOp_def]; simp [softThresholdOp_zero_right hα]

/-- Equivalent singular-value rescaled series representation
$\mathcal{R}_\alpha(y^\delta) = \sum_i \mathcal{S}_{\alpha / \sigma_i^2}(\langle y^\delta, u_i
\rangle / \sigma_i) v_i$ for $0 \le \alpha$. -/
theorem l1SvdOp_eq_rescaled (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 ≤ α) (yδ : Y) :
    l1SvdOp hS α yδ = ∑' i, softThresholdOp (α / (σ i) ^ 2) (⟪yδ, u i⟫_ℝ / σ i) • v i := by
  rw [l1SvdOp_def]; exact tsum_congr fun i ↦ by rw [softThresholdOp_div_sq hα (hS.pos i)]

/-- Finite-rank singular-system sum formula for `l1SvdOp` on a finite index type. -/
theorem l1SvdOp_fintype [Fintype ι] (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    l1SvdOp hS α yδ = ∑ i : ι, ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) • v i := by
  rw [l1SvdOp_def, tsum_fintype]

/-- Every regularized output `l1SvdOp hS α yδ` lies in $(\ker K)^\perp$. -/
theorem l1SvdOp_mem_ker_orthogonal (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) :
    l1SvdOp hS α yδ ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  rw [l1SvdOp_def]; exact tsum_smul_mem_ker_orthogonal hS _

private lemma l1SvdCoeff_sq_le_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ}
    (hα : 0 ≤ α) {yδ : Y} (hc : ∀ i, α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| → 1 ≤ c * σ i) (i : ι) :
    ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2 ≤ c ^ 2 * (⟪yδ, u i⟫_ℝ) ^ 2 := by
  rcases le_or_gt |σ i * ⟪yδ, u i⟫_ℝ| (α / 2) with habs | habs
  · rw [softThresholdOp_of_abs_le habs, mul_zero, zero_pow two_ne_zero]; positivity
  · have hσ : 0 < σ i := hS.pos i
    have hinv : 1 / σ i ≤ c := (div_le_iff₀ hσ).mpr (hc i habs)
    have hinv_sq : 1 / (σ i) ^ 2 ≤ c ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hinv 2
    calc ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2
        ≤ (⟪yδ, u i⟫_ℝ) ^ 2 / (σ i) ^ 2 := div_sq_softThresholdOp_sq_le hα hσ
      _ = (1 / (σ i) ^ 2) * (⟪yδ, u i⟫_ℝ) ^ 2 := by ring
      _ ≤ c ^ 2 * (⟪yδ, u i⟫_ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)

private lemma active_bound_div_alpha (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (yδ : Y) (i : ι) (hact : α / 2 < |σ i * ⟪yδ, u i⟫_ℝ|) : 1 ≤ (2 * ‖yδ‖ / α) * σ i := by
  have hσ : 0 < σ i := hS.pos i
  have hcs : |⟪yδ, u i⟫_ℝ| ≤ ‖yδ‖ := by
    simpa [hS.orthonormal_left.norm_eq_one i] using abs_real_inner_le_norm yδ (u i)
  rw [abs_mul, abs_of_pos hσ] at hact
  rw [div_mul_eq_mul_div, one_le_div hα]
  linarith [lt_of_lt_of_le hact (mul_le_mul_of_nonneg_left hcs hσ.le)]

/-- Square-summability of the $\ell^1$-SVD soft-thresholding coefficients under an active-mode
singular-value lower bound $c \sigma_i \ge 1$. -/
theorem summable_l1SvdCoeff_sq_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ}
    (hα : 0 ≤ α) {yδ : Y} (hc : ∀ i, α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| → 1 ≤ c * σ i) :
    Summable (fun i ↦ ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (l1SvdCoeff_sq_le_of_active_bound hS hα hc)
    ((summable_inner_sq_real hS.orthonormal_left yδ).mul_left (c ^ 2))

/-- Unconditional square-summability of the $\ell^1$-SVD soft-thresholding coefficients for every
$\alpha > 0$ and $y^\delta \in Y$ on any singular system. -/
theorem summable_l1SvdCoeff_sq (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    Summable (fun i ↦ ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2) :=
  summable_l1SvdCoeff_sq_of_active_bound hS hα.le (active_bound_div_alpha hS hα yδ)

/-- Right-singular coordinate projection identity
$\langle \mathcal{R}_\alpha(y^\delta), v_i \rangle = \frac{1}{\sigma_i^2} \mathcal{S}_\alpha(
\sigma_i \langle y^\delta, u_i \rangle)$ for $\alpha > 0$. -/
theorem inner_l1SvdOp_right (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y)
    (i : ι) :
    ⟪l1SvdOp hS α yδ, v i⟫_ℝ = (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) := by
  rw [l1SvdOp_def]
  exact inner_tsum_smul_eq hS.orthonormal_right (summable_l1SvdCoeff_sq hS hα yδ) i

/-- Parseval norm-squared identity for `l1SvdOp` whenever $\alpha > 0$. -/
theorem norm_sq_l1SvdOp (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ‖l1SvdOp hS α yδ‖ ^ 2 =
      ∑' i, ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2 := by
  rw [l1SvdOp_def]
  exact norm_sq_tsum_smul_eq hS.orthonormal_right (summable_l1SvdCoeff_sq hS hα yδ)

/-- For a compact operator $K$ and $\alpha > 0$, `l1SvdOp hS α yδ` has finite support in the right
singular basis $v$. -/
theorem isBasisSparse_l1SvdOp (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K) {α : ℝ}
    (hα : 0 < α) (yδ : Y) : IsBasisSparse v (l1SvdOp hS α yδ) := by
  rw [isBasisSparse_iff]
  have hden : 0 < 2 * (‖yδ‖ + 1) := by positivity
  refine (hS.finite_le_sigma hK (div_pos hα hden)).subset fun i hi ↦ ?_
  rw [mem_basisSupport_iff, inner_l1SvdOp_right hS hα yδ i] at hi
  have hne : softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) ≠ 0 := fun h0 ↦ hi (by rw [h0, mul_zero])
  have hact : α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| := (softThresholdOp_ne_zero_iff hα.le).mp hne
  have hσ : 0 < σ i := hS.pos i
  have hcs : |⟪yδ, u i⟫_ℝ| ≤ ‖yδ‖ + 1 := by
    have h1 : |⟪yδ, u i⟫_ℝ| ≤ ‖yδ‖ := by
      simpa [hS.orthonormal_left.norm_eq_one i] using abs_real_inner_le_norm yδ (u i)
    linarith
  rw [abs_mul, abs_of_pos hσ] at hact
  change α / (2 * (‖yδ‖ + 1)) ≤ σ i
  rw [div_le_iff₀ hden]; linarith [lt_of_lt_of_le hact (mul_le_mul_of_nonneg_left hcs hσ.le)]

/-- First-order coordinate optimality and subgradient deadzone equations satisfied by
`l1SvdOp hS α yδ` for $\alpha > 0$. -/
theorem l1SvdOp_first_order_eq (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y)
    (i : ι) :
    (⟪l1SvdOp hS α yδ, v i⟫_ℝ ≠ 0 →
      2 * σ i * (σ i * ⟪l1SvdOp hS α yδ, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) +
        α * realSign ⟪l1SvdOp hS α yδ, v i⟫_ℝ = 0) ∧
      (⟪l1SvdOp hS α yδ, v i⟫_ℝ = 0 → |σ i * ⟪yδ, u i⟫_ℝ| ≤ α / 2) := by
  have hσ : 0 < σ i := hS.pos i
  have hσ2 : 0 < (σ i) ^ 2 := sq_pos_of_pos hσ
  rw [inner_l1SvdOp_right hS hα yδ i]
  constructor
  · intro hne
    have hs_ne : softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
    rcases lt_abs.mp ((softThresholdOp_ne_zero_iff hα.le).mp hs_ne) with hpos | hneg
    · have hs_pos : 0 < (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) :=
        mul_pos (by positivity) ((softThresholdOp_pos_iff hα.le).mpr hpos)
      rw [realSign_of_pos hs_pos, softThresholdOp_of_ge hα.le hpos.le]; field_simp; ring
    · have hs_neg : (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) ((softThresholdOp_neg_iff hα.le).mpr (by linarith))
      rw [realSign_of_neg hs_neg, softThresholdOp_of_le_neg hα.le (by linarith)]; field_simp; ring
  · intro hzero
    rcases mul_eq_zero.mp hzero with hinv | hs0
    · exact absurd hinv (one_div_ne_zero hσ2.ne')
    · exact (softThresholdOp_eq_zero_iff hα.le).mp hs0

omit [CompleteSpace X] in
private lemma summable_inner_sub_abs {a b : X} (ha : Summable (fun i ↦ |⟪a, v i⟫_ℝ| ^ (1 : ℝ)))
    (hb : Summable (fun i ↦ |⟪b, v i⟫_ℝ| ^ (1 : ℝ))) : Summable (fun i ↦ |⟪a - b, v i⟫_ℝ|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun i ↦ by rw [inner_sub_left]; exact abs_sub _ _)
    ((summable_rpow_one_iff.mp ha).add (summable_rpow_one_iff.mp hb))

/-- Quadratic growth of the $\ell^1$-regularized functional around `l1SvdOp hS α yδ`:
$\Phi_\alpha(\mathcal{R}_\alpha(y^\delta)) + \|K h\|^2 \le \Phi_\alpha(\mathcal{R}_\alpha(y^\delta)
+ h)$ for every perturbation $h \in X$ with summable right-singular $\ell^1$ coordinates. -/
theorem l1SvdOp_quad_growth (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K) {α : ℝ}
    (hα : 0 < α) (yδ : Y) {h : X} (hh : Summable (fun i ↦ |⟪h, v i⟫_ℝ|)) :
    sparsityObjective K v 1 α yδ (l1SvdOp hS α yδ) + ‖K h‖ ^ 2 ≤
      sparsityObjective K v 1 α yδ (l1SvdOp hS α yδ + h) := by
  set x₀ := l1SvdOp hS α yδ
  have hx₀_rpow : Summable (fun i ↦ |⟪x₀, v i⟫_ℝ| ^ (1 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_l1SvdOp hS hK hα yδ) zero_lt_one
  have hxh_abs : Summable (fun i ↦ |⟪x₀ + h, v i⟫_ℝ|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ by rw [inner_add_left]; exact abs_add_le _ _)
      ((summable_rpow_one_iff.mp hx₀_rpow).add hh)
  obtain ⟨hF₀_sum, hF₀_eq⟩ := sparsityObjective_eq_tsum_coord hS (α := α) (yδ := yδ) hx₀_rpow
  obtain ⟨hFh_sum, hFh_eq⟩ :=
    sparsityObjective_eq_tsum_coord hS (α := α) (yδ := yδ) (summable_rpow_one_iff.mpr hxh_abs)
  have hKh_hs : HasSum (fun i ↦ (σ i) ^ 2 * (⟪h, v i⟫_ℝ) ^ 2) (‖K h‖ ^ 2) :=
    (hS.hasSum_norm_sq_apply h).congr_fun fun i ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hcoord : ∀ i,
      ((σ i * ⟪x₀, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪x₀, v i⟫_ℝ| ^ (1 : ℝ)) +
        (σ i) ^ 2 * (⟪h, v i⟫_ℝ) ^ 2 ≤
      (σ i * ⟪x₀ + h, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪x₀ + h, v i⟫_ℝ| ^ (1 : ℝ) := fun i ↦ by
    rw [Real.rpow_one, Real.rpow_one, inner_add_left]
    have hcg := l1Coord_quad_growth (y := ⟪yδ, u i⟫_ℝ) hα.le (hS.pos i) ⟪h, v i⟫_ℝ
    rw [← inner_l1SvdOp_right hS hα yδ i] at hcg; linarith
  have htsum := (hF₀_sum.add hKh_hs.summable).tsum_le_tsum hcoord hFh_sum
  rw [hF₀_sum.tsum_add hKh_hs.summable, hKh_hs.tsum_eq] at htsum; linarith [hF₀_eq, hFh_eq]

/-- For a compact operator $K$ and $\alpha > 0$, `l1SvdOp hS α yδ` is a global minimizer of the
extended-real $\ell^1$ sparsity objective `sparsityObjectiveENNReal K v 1 α yδ`. -/
theorem l1SvdOp_isSparsityMinimizer (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K)
    {α : ℝ} (hα : 0 < α) (yδ : Y) : IsSparsityMinimizer K v 1 α yδ (l1SvdOp hS α yδ) := by
  set x₀ := l1SvdOp hS α yδ
  have hx₀_rpow : Summable (fun i ↦ |⟪x₀, v i⟫_ℝ| ^ (1 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_l1SvdOp hS hK hα yδ) zero_lt_one
  rw [isSparsityMinimizer_iff_forall_summable zero_lt_one hα]
  refine ⟨hx₀_rpow, fun x hx_rpow ↦ ?_⟩
  have hqg := l1SvdOp_quad_growth hS hK hα yδ (summable_inner_sub_abs hx_rpow hx₀_rpow)
  rw [show l1SvdOp hS α yδ + (x - x₀) = x from add_sub_cancel x₀ x] at hqg
  linarith [sq_nonneg ‖K (x - x₀)‖]

/-- Every global minimizer $x^*$ of `sparsityObjectiveENNReal K v 1 α yδ` ($\alpha > 0$) has
$(\ker K)^\perp$-projection equal to `l1SvdOp hS α yδ` and right-singular coordinates given by
scalar soft thresholding. -/
theorem eq_starProjection_l1SvdOp_of_isSparsityMinimizer (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) {α : ℝ} (hα : 0 < α) {yδ : Y} {xStar : X}
    (hmin : IsSparsityMinimizer K v 1 α yδ xStar) :
    (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection xStar = l1SvdOp hS α yδ ∧
      ∀ i, ⟪xStar, v i⟫_ℝ = (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) := by
  set x₀ := l1SvdOp hS α yδ
  obtain ⟨hxStar_rpow, hforall⟩ := (isSparsityMinimizer_iff_forall_summable zero_lt_one hα).mp hmin
  have hx₀_rpow : Summable (fun i ↦ |⟪x₀, v i⟫_ℝ| ^ (1 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_l1SvdOp hS hK hα yδ) zero_lt_one
  have hqg := l1SvdOp_quad_growth hS hK hα yδ (summable_inner_sub_abs hxStar_rpow hx₀_rpow)
  rw [show l1SvdOp hS α yδ + (xStar - x₀) = xStar from add_sub_cancel x₀ xStar] at hqg
  have hle := hforall x₀ hx₀_rpow
  have hK_eq : K (xStar - x₀) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hker : xStar - x₀ ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) := LinearMap.mem_ker.mpr hK_eq
  have hcoords : ∀ i, ⟪xStar, v i⟫_ℝ =
      (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) := fun i ↦ by
    have h0 : ⟪v i, xStar - x₀⟫_ℝ = 0 := (hS.mem_ker_iff (xStar - x₀)).mp hker i
    rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
    rw [h0, inner_l1SvdOp_right hS hα yδ i]
  refine ⟨?_, hcoords⟩
  dsimp [x₀]; rw [← (singularSystem_expansions_real hS xStar 0).1.tsum_eq, l1SvdOp_def]
  exact tsum_congr fun i ↦ by rw [hcoords i]

/-- When $K$ is compact and injective ($\ker K = \{0\}$) and $\alpha > 0$, `l1SvdOp hS α yδ` is the
unique global minimizer of `sparsityObjectiveENNReal K v 1 α yδ`. -/
theorem isSparsityMinimizer_l1_iff_of_injective (hS : K.IsSingularSystem σ v u)
    (hK : IsCompactOperator K) (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) (yδ : Y)
    (xStar : X) : IsSparsityMinimizer K v 1 α yδ xStar ↔ xStar = l1SvdOp hS α yδ := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ l1SvdOp_isSparsityMinimizer hS hK hα yδ⟩
  have hproj := (eq_starProjection_l1SvdOp_of_isSparsityMinimizer hS hK hα hmin).1
  have hx : xStar ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]; trivial
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at hproj

/-- Strict global optimality of `l1SvdOp hS α yδ` for every nonzero perturbation $h \ne 0$ when $K$
is compact and injective and $\alpha > 0$. -/
theorem l1SvdOp_strict_min_of_injective (hS : K.IsSingularSystem σ v u) (hK : IsCompactOperator K)
    (hinj : Function.Injective K) {α : ℝ} (hα : 0 < α) (yδ : Y) {h : X} (hh : h ≠ 0) :
    sparsityObjectiveENNReal K v 1 α yδ (l1SvdOp hS α yδ) <
      sparsityObjectiveENNReal K v 1 α yδ (l1SvdOp hS α yδ + h) := by
  set x₀ := l1SvdOp hS α yδ
  have hx₀_rpow : Summable (fun i ↦ |⟪x₀, v i⟫_ℝ| ^ (1 : ℝ)) :=
    summable_rpow_of_isBasisSparse (isBasisSparse_l1SvdOp hS hK hα yδ) zero_lt_one
  rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hx₀_rpow]
  by_cases hxh_rpow : Summable (fun i ↦ |⟪x₀ + h, v i⟫_ℝ| ^ (1 : ℝ))
  · rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hxh_rpow]
    have hh_abs : Summable (fun i ↦ |⟪h, v i⟫_ℝ|) := by
      simpa using summable_inner_sub_abs hxh_rpow hx₀_rpow
    have hqg := l1SvdOp_quad_growth hS hK hα yδ hh_abs
    have hKh_pos : 0 < ‖K h‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hh (hinj (h0.trans (map_zero K).symm)))
    have hnn : 0 ≤ sparsityObjective K v 1 α yδ x₀ := by
      rw [sparsityObjective_def, sparsityPenalty_def]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg hα.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 1))
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · have htop : sparsityPenaltyENNReal v 1 (x₀ + h) = ⊤ :=
      not_ne_iff.mp (mt sparsityPenaltyENNReal_ne_top_iff_summable.mp hxh_rpow)
    rw [sparsityObjectiveENNReal_def (x := x₀ + h), htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top]
    exact ENNReal.ofReal_lt_top

/-- Active-mode norm bound $\|\mathcal{R}_\alpha(y^\delta)\| \le c \|y^\delta\|$ whenever
$c \sigma_i \ge 1$ holds on every active singular mode $|\sigma_i \langle y^\delta, u_i \rangle| >
\alpha / 2$. -/
theorem norm_l1SvdOp_le_of_active_bound (hS : K.IsSingularSystem σ v u) {α c : ℝ} (hα : 0 ≤ α)
    (hc₀ : 0 ≤ c) {yδ : Y} (hc : ∀ i, α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| → 1 ≤ c * σ i) :
    ‖l1SvdOp hS α yδ‖ ≤ c * ‖yδ‖ := by
  have hsum_coeff := summable_l1SvdCoeff_sq_of_active_bound hS hα hc
  have hsum_dom := (summable_inner_sq_real hS.orthonormal_left yδ).mul_left (c ^ 2)
  refine norm_le_of_sq_le_sq (mul_nonneg hc₀ (norm_nonneg yδ)) ?_
  calc ‖l1SvdOp hS α yδ‖ ^ 2
      = ∑' i, ((1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)) ^ 2 := by
        rw [l1SvdOp_def]; exact norm_sq_tsum_smul_eq hS.orthonormal_right hsum_coeff
    _ ≤ c ^ 2 * ∑' i, (⟪yδ, u i⟫_ℝ) ^ 2 := by
        rw [← tsum_mul_left]
        exact hsum_coeff.tsum_le_tsum (l1SvdCoeff_sq_le_of_active_bound hS hα hc) hsum_dom
    _ ≤ c ^ 2 * ‖yδ‖ ^ 2 := mul_le_mul_of_nonneg_left (tsum_inner_left_sq_le hS yδ) (sq_nonneg c)
    _ = (c * ‖yδ‖) ^ 2 := by ring

/-- Unconditional data-dependent norm bound $\|\mathcal{R}_\alpha(y^\delta)\| \le \frac{2
\|y^\delta\|}{\alpha} \|y^\delta\|$ for every $\alpha > 0$ and $y^\delta \in Y$. -/
theorem norm_l1SvdOp_le_div_alpha (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ‖l1SvdOp hS α yδ‖ ≤ (2 * ‖yδ‖ / α) * ‖yδ‖ :=
  norm_l1SvdOp_le_of_active_bound hS hα.le (by positivity) (active_bound_div_alpha hS hα yδ)

/-- Exact noiseless approximation error identity
$\|\mathcal{R}_\alpha(K x) - P_{(\ker K)^\perp} x\|^2 = \sum_i \min(\frac{\alpha^2}{4 \sigma_i^4},
\langle x, v_i \rangle^2)$ for $\alpha > 0$. -/
theorem norm_sq_l1SvdOp_apply_sub_starProjection (hS : K.IsSingularSystem σ v u) {α : ℝ}
    (hα : 0 < α) (x : X) :
    ‖l1SvdOp hS α (K x) - (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x‖ ^ 2 =
      ∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2) := by
  set c₁ : ι → ℝ := fun i ↦ (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪K x, u i⟫_ℝ)
  set c₂ : ι → ℝ := fun i ↦ ⟪x, v i⟫_ℝ
  have hc₁ := summable_l1SvdCoeff_sq hS hα (K x)
  have hc₂ := summable_inner_sq_real hS.orthonormal_right x
  have hterm : ∀ i, (c₁ i - c₂ i) ^ 2 = min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2) :=
    fun i ↦ by
      dsimp [c₁, c₂]; rw [hS.inner_apply_left_real x i, ← mul_assoc, ← sq (σ i)]
      exact sq_div_sq_softThresholdOp_sub_eq_min hα.le (hS.pos i)
  have hc_diff := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ by rw [hterm i]; exact min_le_right _ _) hc₂
  have hs₁ := (summable_smul_of_summable_sq hS.orthonormal_right hc₁).hasSum
  have hs₂ := (singularSystem_expansions_real hS x 0).1
  have hdiff_eq : l1SvdOp hS α (K x) - (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x =
      ∑' i, (c₁ i - c₂ i) • v i :=
    ((hs₁.sub hs₂).congr_fun fun i ↦ sub_smul (c₁ i) (c₂ i) (v i)).tsum_eq.symm
  rw [hdiff_eq, norm_sq_tsum_smul_eq hS.orthonormal_right hc_diff]
  exact tsum_congr hterm

/-- Pointwise convergence $\mathcal{R}_\alpha(K x) \to P_{(\ker K)^\perp} x$ as $\alpha \to 0^+$
for every $x \in X$ on any singular system of $K$. -/
theorem isNonlinearRegularizationOnKerOrth_l1SvdOp (hS : K.IsSingularSystem σ v u) :
    IsNonlinearRegularizationOnKerOrth K (l1SvdOp hS) := by
  rw [isNonlinearRegularizationOnKerOrth_iff]; intro x; rw [tendsto_iff_norm_sub_tendsto_zero]
  set F : ℝ → ι → ℝ := fun α i ↦ min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2)
  have hlim_coord : ∀ i, Filter.Tendsto (fun α ↦ F α i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    fun i ↦ by
      have hcont : Continuous (fun α : ℝ ↦ F α i) :=
        ((continuous_pow 2).div_const (4 * (σ i) ^ 4)).min continuous_const
      simpa [F, min_eq_left (sq_nonneg ⟪x, v i⟫_ℝ)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbdd : ∀ᶠ α in nhdsWithin 0 (Set.Ioi (0 : ℝ)), ∀ i, ‖F α i‖ ≤ (⟪x, v i⟫_ℝ) ^ 2 :=
    Filter.Eventually.of_forall fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (sq_nonneg _))]
      exact min_le_right _ _
  have htsum := tendsto_tsum_of_dominated_convergence
    (summable_inner_sq_real hS.orthonormal_right x) hlim_coord hbdd
  rw [tsum_zero] at htsum
  have hsq_tendsto : Filter.Tendsto
      (fun α ↦ ‖l1SvdOp hS α (K x) - (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    htsum.congr' (by filter_upwards [eventually_mem_nhdsWithin] with α hα
                     exact (norm_sq_l1SvdOp_apply_sub_starProjection hS hα x).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- When $K$ is injective ($\ker K = \{0\}$), `l1SvdOp hS` is a nonlinear regularization strategy
converging strongly $\mathcal{R}_\alpha(K x) \to x$ as $\alpha \to 0^+$ for all $x \in X$. -/
theorem isNonlinearRegularizationStrategy_l1SvdOp_of_injective (hS : K.IsSingularSystem σ v u)
    (hK : Function.Injective K) : IsNonlinearRegularizationStrategy K (l1SvdOp hS) :=
  (isNonlinearRegularizationOnKerOrth_l1SvdOp hS).toStrategy_of_injective hK

private lemma adjoint_mem_ker_orthogonal (y : Y) :
    K.adjoint y ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw
  have hw' : K w = 0 := LinearMap.mem_ker.mp hw
  rw [ContinuousLinearMap.adjoint_inner_right, hw', inner_zero_left]

private lemma inner_adjoint_right_real (hS : K.IsSingularSystem σ v u) (z : Y) (i : ι) :
    ⟪K.adjoint z, v i⟫_ℝ = σ i * ⟪z, u i⟫_ℝ := by
  simpa [RCLike.ofReal_real_eq_id, real_inner_comm (v i), real_inner_comm (u i)] using
    hS.inner_right_adjoint z i

private lemma inner_gram_right_real (hS : K.IsSingularSystem σ v u) (z : X) (i : ι) :
    ⟪K.adjoint (K z), v i⟫_ℝ = (σ i) ^ 2 * ⟪z, v i⟫_ℝ := by
  rw [inner_adjoint_right_real hS (K z) i, hS.inner_apply_left_real z i]; ring

private lemma norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal (hS : K.IsSingularSystem σ v u) {α : ℝ}
    (hα : 0 < α) {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) :
    Summable (fun i ↦ min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2)) ∧
      ‖l1SvdOp hS α (K x) - x‖ ^ 2 = ∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2) := by
  have hbias := norm_sq_l1SvdOp_apply_sub_starProjection hS hα x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hbias
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ le_min (by positivity) (sq_nonneg _))
    (fun _ ↦ min_le_right _ _) (summable_inner_sq_real hS.orthonormal_right x), hbias⟩

/-- Fixed-$\alpha$ source-condition bound $\|\mathcal{R}_\alpha(K K^* z) - K^* z\| \le c_1
\sqrt{\alpha} \|z\|$ whenever $\sigma_i \le c_1 \sqrt{\alpha}$ for all $i$. -/
theorem norm_l1SvdOp_adjoint_sub_le_of_sigma_le (hS : K.IsSingularSystem σ v u) {α c1 : ℝ}
    (hα : 0 < α) (hc1 : 0 ≤ c1) (hσ : ∀ i, σ i ≤ c1 * Real.sqrt α) (z : Y) :
    ‖l1SvdOp hS α (K (K.adjoint z)) - K.adjoint z‖ ≤ c1 * Real.sqrt α * ‖z‖ := by
  obtain ⟨hmin_sum, hbias⟩ :=
    norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal hS hα (adjoint_mem_ker_orthogonal z)
  have hdom := (summable_inner_sq_real hS.orthonormal_left z).mul_left ((c1 * Real.sqrt α) ^ 2)
  refine norm_le_of_sq_le_sq (by positivity) ?_
  rw [hbias]
  have hle : (∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint z, v i⟫_ℝ) ^ 2)) ≤
      (c1 * Real.sqrt α) ^ 2 * ∑' i, (⟪z, u i⟫_ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine hmin_sum.tsum_le_tsum (fun i ↦ (min_le_right _ _).trans ?_) hdom
    rw [inner_adjoint_right_real hS z i, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS.sigma_nonneg i) (hσ i) 2) (sq_nonneg _)
  calc (∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint z, v i⟫_ℝ) ^ 2))
      ≤ (c1 * Real.sqrt α) ^ 2 * ‖z‖ ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left (tsum_inner_left_sq_le hS z) (sq_nonneg _))
    _ = (c1 * Real.sqrt α * ‖z‖) ^ 2 := by ring

/-- Fixed-$\alpha$ iterated source-condition bound $\|\mathcal{R}_\alpha(K K^* K z) - K^* K z\| \le
c_2 \alpha \|z\|$ whenever $\sigma_i^2 \le c_2 \alpha$ for all $i$. -/
theorem norm_l1SvdOp_gram_sub_le_of_sigma_sq_le (hS : K.IsSingularSystem σ v u) {α c2 : ℝ}
    (hα : 0 < α) (hc2 : 0 ≤ c2) (hσ : ∀ i, (σ i) ^ 2 ≤ c2 * α) (z : X) :
    ‖l1SvdOp hS α (K (K.adjoint (K z))) - K.adjoint (K z)‖ ≤ c2 * α * ‖z‖ := by
  obtain ⟨hmin_sum, hbias⟩ :=
    norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal hS hα (adjoint_mem_ker_orthogonal (K z))
  have hdom := (summable_inner_sq_real hS.orthonormal_right z).mul_left ((c2 * α) ^ 2)
  refine norm_le_of_sq_le_sq (by positivity) ?_
  rw [hbias]
  have hle : (∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint (K z), v i⟫_ℝ) ^ 2)) ≤
      (c2 * α) ^ 2 * ∑' i, (⟪z, v i⟫_ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine hmin_sum.tsum_le_tsum (fun i ↦ (min_le_right _ _).trans ?_) hdom
    have hσ4 : (σ i) ^ 4 ≤ (c2 * α) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (σ i)) (hσ i) 2
    rw [inner_gram_right_real hS z i, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hσ4 (sq_nonneg _)
  calc (∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint (K z), v i⟫_ℝ) ^ 2))
      ≤ (c2 * α) ^ 2 * ‖z‖ ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left (tsum_inner_left_sq_le hS.adjoint z) (sq_nonneg _))
    _ = (c2 * α * ‖z‖) ^ 2 := by ring

/-- Uniform $\alpha \to 0^+$ $O(\alpha^{1/3})$ approximation rate for $x = K^* z$ when the left
singular coordinates of $z$ lie in $\ell^{4/3}$. -/
theorem norm_l1SvdOp_adjoint_sub_le_l43 (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    {z : Y} (hz : Summable (fun i ↦ |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ))) :
    ‖l1SvdOp hS α (K (K.adjoint z)) - K.adjoint z‖ ≤
      (4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
        Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ)) := by
  obtain ⟨hmin_sum, hbias⟩ :=
    norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal hS hα (adjoint_mem_ker_orthogonal z)
  set κ := (4 : ℝ) ^ (-(1 / 3 : ℝ)) * α ^ (2 / 3 : ℝ)
  have hcoord : ∀ i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint z, v i⟫_ℝ) ^ 2) ≤
      κ * |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ) := by
    intro i
    set m := min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint z, v i⟫_ℝ) ^ 2)
    have hm0 : 0 ≤ m := le_min (by positivity) (sq_nonneg _)
    refine (pow_le_pow_iff_left₀ hm0 (by positivity) (by decide : 3 ≠ 0)).mp ?_
    have hmB : m ≤ (σ i) ^ 2 * |⟪z, u i⟫_ℝ| ^ 2 := by
      have h1 : m ≤ (⟪K.adjoint z, v i⟫_ℝ) ^ 2 := min_le_right _ _
      rwa [inner_adjoint_right_real hS z i, mul_pow, ← sq_abs ⟪z, u i⟫_ℝ] at h1
    have hσ : 0 < σ i := hS.pos i
    have hm3 : m ^ 3 ≤ (1 / 4) * α ^ 2 * |⟪z, u i⟫_ℝ| ^ 4 := by
      calc m ^ 3 = m * m ^ 2 := by ring
        _ ≤ (α ^ 2 / (4 * (σ i) ^ 4)) * ((σ i) ^ 2 * |⟪z, u i⟫_ℝ| ^ 2) ^ 2 :=
          mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ hm0 hmB 2) (sq_nonneg m) (by positivity)
        _ = (1 / 4) * α ^ 2 * |⟪z, u i⟫_ℝ| ^ 4 := by field_simp
    have h4_3 : ((4 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_mul_natCast (by norm_num) (-(1 / 3 : ℝ)) 3]; norm_num
    have hα_3 : (α ^ (2 / 3 : ℝ)) ^ 3 = α ^ 2 := by
      rw [← Real.rpow_mul_natCast hα.le (2 / 3 : ℝ) 3]; norm_num
    have hz_3 : (|⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ)) ^ 3 = |⟪z, u i⟫_ℝ| ^ 4 := by
      rw [← Real.rpow_mul_natCast (abs_nonneg _) (4 / 3 : ℝ) 3]; norm_num
    dsimp [κ]; rwa [mul_pow, mul_pow, h4_3, hα_3, hz_3]
  have htsum_nn : 0 ≤ ∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h4_sq : ((4 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 = (4 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num) (-(1 / 6 : ℝ)) 2]; norm_num
  have hα_sq : (α ^ (1 / 3 : ℝ)) ^ 2 = α ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hα.le (1 / 3 : ℝ) 2]; norm_num
  refine norm_le_of_sq_le_sq (by positivity) ?_
  rw [hbias]
  calc (∑' i, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint z, v i⟫_ℝ) ^ 2))
      ≤ κ * ∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ) := by
        rw [← tsum_mul_left]; exact hmin_sum.tsum_le_tsum hcoord (hz.mul_left κ)
    _ = ((4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
          Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ))) ^ 2 := by
        dsimp [κ]; rw [mul_pow, mul_pow, h4_sq, hα_sq, Real.sq_sqrt htsum_nn, mul_assoc]

/-- Uniform $\alpha \to 0^+$ $O(\sqrt{\alpha})$ approximation rate for $x = K^* K z$ when the right
singular coordinates of $z$ lie in $\ell^1$. -/
theorem norm_l1SvdOp_gram_sub_le_l1 (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) {z : X}
    (hz : Summable (fun i ↦ |⟪z, v i⟫_ℝ|)) :
    ‖l1SvdOp hS α (K (K.adjoint (K z))) - K.adjoint (K z)‖ ≤
      Real.sqrt ((α / 2) * ∑' i, |⟪z, v i⟫_ℝ|) := by
  obtain ⟨hmin_sum, hbias⟩ :=
    norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal hS hα (adjoint_mem_ker_orthogonal (K z))
  have hcoord : ∀ i,
      min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint (K z), v i⟫_ℝ) ^ 2) ≤ (α / 2) * |⟪z, v i⟫_ℝ| := by
    intro i
    set m := min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪K.adjoint (K z), v i⟫_ℝ) ^ 2)
    have hm0 : 0 ≤ m := le_min (by positivity) (sq_nonneg _)
    refine (pow_le_pow_iff_left₀ hm0 (by positivity) (by decide : 2 ≠ 0)).mp ?_
    have hmB : m ≤ (σ i) ^ 4 * |⟪z, v i⟫_ℝ| ^ 2 := by
      have h1 : m ≤ (⟪K.adjoint (K z), v i⟫_ℝ) ^ 2 := min_le_right _ _
      rwa [inner_gram_right_real hS z i, mul_pow, ← pow_mul, ← sq_abs ⟪z, v i⟫_ℝ] at h1
    have hσ : 0 < σ i := hS.pos i
    calc m ^ 2 = m * m := sq m
      _ ≤ (α ^ 2 / (4 * (σ i) ^ 4)) * ((σ i) ^ 4 * |⟪z, v i⟫_ℝ| ^ 2) :=
        mul_le_mul (min_le_left _ _) hmB hm0 (by positivity)
      _ = ((α / 2) * |⟪z, v i⟫_ℝ|) ^ 2 := by field_simp; ring
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [hbias, ← tsum_mul_left]
  exact hmin_sum.tsum_le_tsum hcoord (hz.mul_left (α / 2))

/-- Uniform $\alpha \to 0^+$ $O(\alpha)$ approximation rate for an $s$-sparse vector
$x \in (\ker K)^\perp$ whose active singular values satisfy $\sigma_i \ge \sigma_{\min} > 0$. -/
theorem norm_l1SvdOp_sparse_sub_le (hS : K.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) {x : X}
    (hx_ker : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) {s : ℕ} (hs : IsSSparse v s x)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min) (hσ : ∀ i ∈ basisSupport v x, σ_min ≤ σ i) :
    ‖l1SvdOp hS α (K x) - x‖ ≤ (Real.sqrt s / (2 * σ_min ^ 2)) * α := by
  obtain ⟨_, hbias⟩ := norm_sq_l1SvdOp_sub_of_mem_ker_orthogonal hS hα hx_ker
  obtain ⟨hs_fin, hs_card⟩ := (isSSparse_iff v s x).mp hs
  rw [isBasisSparse_iff] at hs_fin
  rw [l0Count_def, Set.ncard_eq_toFinset_card _ hs_fin] at hs_card
  have hzero_out : ∀ i ∉ hs_fin.toFinset,
      min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2) = 0 := fun i hi ↦ by
    have hx0 : ⟪x, v i⟫_ℝ = 0 :=
      not_ne_iff.mp fun hne ↦ hi (hs_fin.mem_toFinset.mpr ((mem_basisSupport_iff v x i).mpr hne))
    rw [hx0, zero_pow two_ne_zero]; exact min_eq_right (by positivity)
  refine norm_le_of_sq_le_sq (by positivity) ?_
  rw [hbias, tsum_eq_sum hzero_out]
  calc (∑ i ∈ hs_fin.toFinset, min (α ^ 2 / (4 * (σ i) ^ 4)) ((⟪x, v i⟫_ℝ) ^ 2))
      ≤ ∑ _i ∈ hs_fin.toFinset, (α ^ 2 / (4 * σ_min ^ 4)) := Finset.sum_le_sum fun i hi ↦
          (min_le_left _ _).trans (div_le_div_of_nonneg_left (sq_nonneg α) (by positivity)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hσ_pos.le (hσ i (hs_fin.mem_toFinset.mp hi)) 4) (by norm_num)))
    _ = ((Real.sqrt s / (2 * σ_min ^ 2)) * α) ^ 2 := by
        simp [hs_card, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring

/-- Four-case active-mode noisy stability estimate
$\|\mathcal{R}_\alpha(y^\delta) - \mathcal{R}_\alpha(y)\| \le c_\alpha \delta$ whenever
$\|y^\delta - y\| \le \delta$ and $c_\alpha \sigma_i \ge 1$ holds on every mode active for either
$y^\delta$ or $y$. -/
theorem norm_l1SvdOp_sub_le_of_active (hS : K.IsSingularSystem σ v u) {α c_α δ : ℝ} (hα : 0 < α)
    (hc₀ : 0 ≤ c_α) (hδ : 0 ≤ δ) {yδ y : Y} (hy : ‖yδ - y‖ ≤ δ)
    (hc : ∀ i, (α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| ∨ α / 2 < |σ i * ⟪y, u i⟫_ℝ|) → 1 ≤ c_α * σ i) :
    ‖l1SvdOp hS α yδ - l1SvdOp hS α y‖ ≤ c_α * δ := by
  set c₁ : ι → ℝ := fun i ↦ (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ)
  set c₂ : ι → ℝ := fun i ↦ (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪y, u i⟫_ℝ)
  have hcoord : ∀ i, (c₁ i - c₂ i) ^ 2 ≤ c_α ^ 2 * (⟪yδ - y, u i⟫_ℝ) ^ 2 := fun i ↦ by
    dsimp [c₁, c₂]
    by_cases hact : α / 2 < |σ i * ⟪yδ, u i⟫_ℝ| ∨ α / 2 < |σ i * ⟪y, u i⟫_ℝ|
    · have hσ : 0 < σ i := hS.pos i
      have hinv : 1 / σ i ≤ c_α := (div_le_iff₀ hσ).mpr (hc i hact)
      have hlip : |(1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) -
          (1 / (σ i) ^ 2) * softThresholdOp α (σ i * ⟪y, u i⟫_ℝ)| ≤ c_α * |⟪yδ - y, u i⟫_ℝ| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (σ i) ^ 2)]
        have h1 := abs_softThresholdOp_sub_le hα.le (σ i * ⟪yδ, u i⟫_ℝ) (σ i * ⟪y, u i⟫_ℝ)
        rw [show σ i * ⟪yδ, u i⟫_ℝ - σ i * ⟪y, u i⟫_ℝ = σ i * ⟪yδ - y, u i⟫_ℝ by
          rw [inner_sub_left, mul_sub], abs_mul, abs_of_pos hσ] at h1
        calc (1 / (σ i) ^ 2) * |softThresholdOp α (σ i * ⟪yδ, u i⟫_ℝ) -
              softThresholdOp α (σ i * ⟪y, u i⟫_ℝ)|
            ≤ (1 / (σ i) ^ 2) * (σ i * |⟪yδ - y, u i⟫_ℝ|) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / σ i) * |⟪yδ - y, u i⟫_ℝ| := by field_simp
          _ ≤ c_α * |⟪yδ - y, u i⟫_ℝ| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    · push Not at hact
      rw [softThresholdOp_of_abs_le hact.1, softThresholdOp_of_abs_le hact.2, mul_zero, sub_self,
        zero_pow two_ne_zero]; positivity
  have hdom := (summable_inner_sq_real hS.orthonormal_left (yδ - y)).mul_left (c_α ^ 2)
  have hc_diff := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcoord hdom
  have hs₁ :=
    (summable_smul_of_summable_sq hS.orthonormal_right (summable_l1SvdCoeff_sq hS hα yδ)).hasSum
  have hs₂ :=
    (summable_smul_of_summable_sq hS.orthonormal_right (summable_l1SvdCoeff_sq hS hα y)).hasSum
  have hdiff_eq : l1SvdOp hS α yδ - l1SvdOp hS α y = ∑' i, (c₁ i - c₂ i) • v i :=
    ((hs₁.sub hs₂).congr_fun fun i ↦ sub_smul (c₁ i) (c₂ i) (v i)).tsum_eq.symm
  refine norm_le_of_sq_le_sq (mul_nonneg hc₀ hδ) ?_
  rw [hdiff_eq, norm_sq_tsum_smul_eq hS.orthonormal_right hc_diff]
  calc (∑' i, (c₁ i - c₂ i) ^ 2)
      ≤ c_α ^ 2 * ∑' i, (⟪yδ - y, u i⟫_ℝ) ^ 2 := by
        rw [← tsum_mul_left]; exact hc_diff.tsum_le_tsum hcoord hdom
    _ ≤ c_α ^ 2 * ‖yδ - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (tsum_inner_left_sq_le hS (yδ - y)) (sq_nonneg c_α)
    _ ≤ (c_α * δ) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg c_α)

/-- Automatic data-norm noisy stability estimate
$\|\mathcal{R}_\alpha(y^\delta) - \mathcal{R}_\alpha(y)\| \le \frac{d_1 \delta}{\alpha}$ whenever
$\|y^\delta - y\| \le \delta$ and $2 \max(\|y^\delta\|, \|y\|) \le d_1$. -/
theorem norm_l1SvdOp_sub_le_div_alpha (hS : K.IsSingularSystem σ v u) {α δ d1 : ℝ} (hα : 0 < α)
    (hδ : 0 ≤ δ) {yδ y : Y} (hy : ‖yδ - y‖ ≤ δ) (hd1 : 2 * max ‖yδ‖ ‖y‖ ≤ d1) :
    ‖l1SvdOp hS α yδ - l1SvdOp hS α y‖ ≤ d1 * δ / α := by
  have hd1_nn : 0 ≤ d1 := by linarith [le_trans (norm_nonneg yδ) (le_max_left ‖yδ‖ ‖y‖)]
  refine (div_mul_eq_mul_div d1 α δ ▸
    norm_l1SvdOp_sub_le_of_active hS hα (div_nonneg hd1_nn hα.le) hδ hy fun i hor ↦ ?_)
  rcases hor with h1 | h2
  · exact (active_bound_div_alpha hS hα yδ i h1).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [le_max_left ‖yδ‖ ‖y‖]) hα.le) (hS.pos i).le)
  · exact (active_bound_div_alpha hS hα y i h2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [le_max_right ‖yδ‖ ‖y‖]) hα.le) (hS.pos i).le)

/-- End-to-end $O(\delta^{1/4} E^{3/4})$ noisy reconstruction rate for $x = K^* z$ with
$\ell^{4/3}$-summable left singular coordinates under the parameter schedule
$\alpha(\delta) = c (\delta / E)^{3/4}$. -/
theorem l1SvdOp_noisy_rate_adjoint_l43 (hS : K.IsSingularSystem σ v u) {z : Y}
    (hz : Summable (fun i ↦ |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ))) {d1 d2 δ E c : ℝ}
    (hd2_bound : (4 : ℝ) ^ (-(1 / 6 : ℝ)) *
      Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ)) ≤ d2 * E)
    (hδ : 0 < δ) (hE : 0 < E) (hc : 0 < c) {yδ : Y} (hy : ‖yδ - K (K.adjoint z)‖ ≤ δ)
    (hd1 : 2 * max ‖yδ‖ ‖K (K.adjoint z)‖ ≤ d1) :
    ‖l1SvdOp hS (c * (δ / E) ^ (3 / 4 : ℝ)) yδ - K.adjoint z‖ ≤
      (d1 / c + d2 * c ^ (1 / 3 : ℝ)) * δ ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ) := by
  set α := c * (δ / E) ^ (3 / 4 : ℝ)
  have hα : 0 < α := mul_pos hc (Real.rpow_pos_of_pos (div_pos hδ hE) _)
  set a := δ ^ (1 / 4 : ℝ); set b := E ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hδ _; have hb : 0 < b := Real.rpow_pos_of_pos hE _
  have ha3 : a ^ 3 = δ ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul_natCast hδ.le (1 / 4) 3]; norm_num
  have ha4 : a ^ 4 = δ := by rw [← Real.rpow_mul_natCast hδ.le (1 / 4) 4]; norm_num
  have hb3 : b ^ 3 = E ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul_natCast hE.le (1 / 4) 3]; norm_num
  have hb4 : b ^ 4 = E := by rw [← Real.rpow_mul_natCast hE.le (1 / 4) 4]; norm_num
  have hα_eq : α = c * (a ^ 3 / b ^ 3) := by
    dsimp [α]; rw [Real.div_rpow hδ.le hE.le, ha3, hb3]
  have hα_rpow : α ^ (1 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * (a / b) := by
    have h1 : α = c * (a / b) ^ 3 := by rw [hα_eq, div_pow]
    rw [h1, Real.mul_rpow hc.le (pow_nonneg (div_nonneg ha.le hb.le) 3),
      ← Real.rpow_natCast (a / b) 3, ← Real.rpow_mul (div_nonneg ha.le hb.le)]
    norm_num
  have hbias' :
      (4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
          Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ)) ≤
        (d2 * c ^ (1 / 3 : ℝ)) * a * b ^ 3 := by
    calc (4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
            Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ))
        = α ^ (1 / 3 : ℝ) * ((4 : ℝ) ^ (-(1 / 6 : ℝ)) *
            Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ))) := by ring
      _ ≤ α ^ (1 / 3 : ℝ) * (d2 * E) :=
          mul_le_mul_of_nonneg_left hd2_bound (Real.rpow_nonneg hα.le _)
      _ = (d2 * c ^ (1 / 3 : ℝ)) * a * b ^ 3 := by
          rw [hα_rpow, ← hb4]; field_simp
  have hstab_eq : d1 * δ / α = (d1 / c) * a * b ^ 3 := by rw [hα_eq, ← ha4]; field_simp
  calc ‖l1SvdOp hS α yδ - K.adjoint z‖
      ≤ d1 * δ / α + (4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
          Real.sqrt (∑' i, |⟪z, u i⟫_ℝ| ^ (4 / 3 : ℝ)) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
          (norm_l1SvdOp_sub_le_div_alpha hS hα hδ.le hy hd1)
          (norm_l1SvdOp_adjoint_sub_le_l43 hS hα hz))
    _ ≤ (d1 / c) * a * b ^ 3 + (d2 * c ^ (1 / 3 : ℝ)) * a * b ^ 3 :=
        add_le_add (le_of_eq hstab_eq) hbias'
    _ = (d1 / c + d2 * c ^ (1 / 3 : ℝ)) * δ ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ) := by
        rw [← hb3]; ring

/-- End-to-end $O(\delta^{1/3} E^{2/3})$ noisy reconstruction rate for $x = K^* K z$ with
$\ell^1$-summable singular coordinates under the parameter schedule
$\alpha(\delta) = c (\delta / E)^{2/3}$. -/
theorem l1SvdOp_noisy_rate_gram_l1 (hS : K.IsSingularSystem σ v u) {z : X}
    (hz : Summable (fun i ↦ |⟪z, v i⟫_ℝ|)) {d1 d2 δ E c : ℝ}
    (hd2_bound : (∑' i, |⟪z, v i⟫_ℝ|) ≤ 2 * d2 * E ^ 2) (hd2 : 0 ≤ d2) (hδ : 0 < δ)
    (hE : 0 < E) (hc : 0 < c) {yδ : Y} (hy : ‖yδ - K (K.adjoint (K z))‖ ≤ δ)
    (hd1 : 2 * max ‖yδ‖ ‖K (K.adjoint (K z))‖ ≤ d1) :
    ‖l1SvdOp hS (c * (δ / E) ^ (2 / 3 : ℝ)) yδ - K.adjoint (K z)‖ ≤
      (d1 / c + Real.sqrt (d2 * c)) * δ ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) := by
  set α := c * (δ / E) ^ (2 / 3 : ℝ)
  have hα : 0 < α := mul_pos hc (Real.rpow_pos_of_pos (div_pos hδ hE) _)
  set a := δ ^ (1 / 3 : ℝ); set b := E ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hδ _; have hb : 0 < b := Real.rpow_pos_of_pos hE _
  have ha2 : a ^ 2 = δ ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul_natCast hδ.le (1 / 3) 2]; norm_num
  have ha3 : a ^ 3 = δ := by rw [← Real.rpow_mul_natCast hδ.le (1 / 3) 3]; norm_num
  have hb2 : b ^ 2 = E ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul_natCast hE.le (1 / 3) 2]; norm_num
  have hb3 : b ^ 3 = E := by rw [← Real.rpow_mul_natCast hE.le (1 / 3) 3]; norm_num
  have hα_eq : α = c * (a ^ 2 / b ^ 2) := by dsimp [α]; rw [Real.div_rpow hδ.le hE.le, ha2, hb2]
  have hbias' : Real.sqrt ((α / 2) * ∑' i, |⟪z, v i⟫_ℝ|) ≤ Real.sqrt (d2 * c) * a * b ^ 2 := by
    have hle : (α / 2) * (∑' i, |⟪z, v i⟫_ℝ|) ≤ (d2 * c) * (a * b ^ 2) ^ 2 :=
      (mul_le_mul_of_nonneg_left hd2_bound (by positivity)).trans_eq
        (by rw [hα_eq, ← hb3]; field_simp)
    calc Real.sqrt ((α / 2) * ∑' i, |⟪z, v i⟫_ℝ|)
        ≤ Real.sqrt ((d2 * c) * (a * b ^ 2) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (d2 * c) * a * b ^ 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hstab_eq : d1 * δ / α = (d1 / c) * a * b ^ 2 := by rw [hα_eq, ← ha3]; field_simp
  calc ‖l1SvdOp hS α yδ - K.adjoint (K z)‖
      ≤ d1 * δ / α + Real.sqrt ((α / 2) * ∑' i, |⟪z, v i⟫_ℝ|) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
          (norm_l1SvdOp_sub_le_div_alpha hS hα hδ.le hy hd1) (norm_l1SvdOp_gram_sub_le_l1 hS hα hz))
    _ ≤ (d1 / c) * a * b ^ 2 + Real.sqrt (d2 * c) * a * b ^ 2 :=
        add_le_add (le_of_eq hstab_eq) hbias'
    _ = (d1 / c + Real.sqrt (d2 * c)) * δ ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) := by rw [← hb2]; ring

/-- End-to-end $O(\delta^{1/2} E^{1/2})$ noisy reconstruction rate for an $s$-sparse target
$x \in (\ker K)^\perp$ under the parameter schedule $\alpha(\delta) = c (\delta / E)^{1/2}$. -/
theorem l1SvdOp_noisy_rate_sparse (hS : K.IsSingularSystem σ v u) {x : X}
    (hx_ker : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) {s : ℕ} (hs : IsSSparse v s x)
    {σ_min d1 d2 δ E c : ℝ} (hσ_pos : 0 < σ_min) (hσ : ∀ i ∈ basisSupport v x, σ_min ≤ σ i)
    (hd2_bound : Real.sqrt s / (2 * σ_min ^ 2) ≤ d2 * E) (hδ : 0 < δ) (hE : 0 < E) (hc : 0 < c)
    {yδ : Y} (hy : ‖yδ - K x‖ ≤ δ) (hd1 : 2 * max ‖yδ‖ ‖K x‖ ≤ d1) :
    ‖l1SvdOp hS (c * (δ / E) ^ (1 / 2 : ℝ)) yδ - x‖ ≤
      (d1 / c + d2 * c) * δ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
  set α := c * (δ / E) ^ (1 / 2 : ℝ)
  have hα : 0 < α := mul_pos hc (Real.rpow_pos_of_pos (div_pos hδ hE) _)
  set a := δ ^ (1 / 2 : ℝ); set b := E ^ (1 / 2 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hδ _; have hb : 0 < b := Real.rpow_pos_of_pos hE _
  have ha2 : a ^ 2 = δ := by rw [← Real.rpow_mul_natCast hδ.le (1 / 2) 2]; norm_num
  have hb2 : b ^ 2 = E := by rw [← Real.rpow_mul_natCast hE.le (1 / 2) 2]; norm_num
  have hα_eq : α = c * (a / b) := by dsimp [α]; rw [Real.div_rpow hδ.le hE.le]
  have hbias' : (Real.sqrt s / (2 * σ_min ^ 2)) * α ≤ (d2 * c) * a * b :=
    (mul_le_mul_of_nonneg_right hd2_bound hα.le).trans_eq (by rw [hα_eq, ← hb2]; field_simp)
  have hstab_eq : d1 * δ / α = (d1 / c) * a * b := by rw [hα_eq, ← ha2]; field_simp
  calc ‖l1SvdOp hS α yδ - x‖
      ≤ d1 * δ / α + (Real.sqrt s / (2 * σ_min ^ 2)) * α :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
          (norm_l1SvdOp_sub_le_div_alpha hS hα hδ.le hy hd1)
          (norm_l1SvdOp_sparse_sub_le hS hα hx_ker hs hσ_pos hσ))
    _ ≤ (d1 / c) * a * b + (d2 * c) * a * b := add_le_add (le_of_eq hstab_eq) hbias'
    _ = (d1 / c + d2 * c) * δ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by ring

end L1Regularization

end Papers.arxiv_2506_11379
