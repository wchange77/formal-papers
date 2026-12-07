module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06961.Problem
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-!
# Hyperparameter Grid Search and Cross-Validation Selection (Section 3.2)

This module formalizes Section 3.2 (, lines 602–629) and the grid-search step
of Algorithm 2 (, line 680) of Lang and Sauer, *Feature-Adaptive
Interactive Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`):

* `defaultMuGrid`: the discrete parameter grid
  `P_μ = {0.25, 0.33, 0.42, 0.50, 0.58, 0.67, 0.75} ⊂ (0, 1)` of cardinality `7`
  (`defaultMuGrid_card`), omitting `μ = 1` so the step size
  `δ = (EigMax(FFᵀ FF) + λ(1 - μ))⁻¹` remains well-defined (`mem_defaultMuGrid_bounds`).
* `defaultKMax`: default path length `k_max = 16` (`defaultKMax_eq`).
* `lambdaMax`: maximum meaningful regularization parameter `λ_max(μ) = μ⁻¹ ‖FFᵀ Θ‖₂`
  (lines 618–619), together with the zero-solution threshold property
  `faithMinimizer_eq_zero_of_ge_lambdaMax` showing `β* = 0` whenever `λ ≥ λ_max(μ)`.
* `lambdaGrid`: log-spaced regularization path
  `λ_k = ε λ_max(μ) 10^{(k / (k_max - 1)) log₁₀(ε⁻¹)}` for `k ∈ {0, ..., k_max - 1}`
  (lines 621–622), verified to interpolate strictly monotonically (`lambdaGrid_strictMono`)
  between `ε λ_max(μ)` at `k = 0` (`lambdaGrid_zero`) and `λ_max(μ)` at `k = k_max - 1`
  (`lambdaGrid_last`).
* `hyperparamGrid`, `hyperparamFinset`, and `gridSearchHyperparams`: set-theoretic and finite
  product grid `P = P_λ × P_μ` (`mem_hyperparamFinset_iff`, `nonempty_hyperparamFinset`,
  `mem_hyperparamGrid_valid`) together with the cross-validation grid-search selector
  `gridSearchHyperparams` (`gridSearchHyperparams_mem_grid`, `gridSearchHyperparams_isMin`,
  `gridSearchHyperparams_valid`).

## Main declarations

* `Papers.arxiv_2210_06961.defaultMuGrid`, `Papers.arxiv_2210_06961.nonempty_defaultMuGrid`,
  `Papers.arxiv_2210_06961.defaultMuGrid_card`,
  `Papers.arxiv_2210_06961.mem_defaultMuGrid_bounds`,
  `Papers.arxiv_2210_06961.defaultKMax`, `Papers.arxiv_2210_06961.defaultKMax_eq`:
  discrete grid `P_μ ⊂ (0, 1)` and path length `k_max = 16` (lines 611–623).
* `Papers.arxiv_2210_06961.lambdaMax`, `Papers.arxiv_2210_06961.lambdaMax_def`,
  `Papers.arxiv_2210_06961.lambdaMax_nonneg`, `Papers.arxiv_2210_06961.lambdaMax_pos`:
  maximum regularization threshold `λ_max(μ) = μ⁻¹ ‖FFᵀ Θ‖₂` (lines 618–619).
* `Papers.arxiv_2210_06961.lambdaGrid`, `Papers.arxiv_2210_06961.lambdaGrid_zero`,
  `Papers.arxiv_2210_06961.lambdaGrid_last`, `Papers.arxiv_2210_06961.lambdaGrid_pos`,
  `Papers.arxiv_2210_06961.lambdaGrid_strictMono`:
  log-spaced regularization path `P_λ` (lines 621–622).
* `Papers.arxiv_2210_06961.hyperparamGrid`, `Papers.arxiv_2210_06961.mem_hyperparamGrid_valid`,
  `Papers.arxiv_2210_06961.faithMinimizer_eq_zero_of_ge_lambdaMax`:
  joint grid `P = P_λ × P_μ` and zero-minimizer property for `λ ≥ λ_max(μ)`.
* `Papers.arxiv_2210_06961.hyperparamFinset`,
  `Papers.arxiv_2210_06961.mem_hyperparamFinset_iff`,
  `Papers.arxiv_2210_06961.nonempty_hyperparamFinset`,
  `Papers.arxiv_2210_06961.gridSearchHyperparams`,
  `Papers.arxiv_2210_06961.gridSearchHyperparams_mem_grid`,
  `Papers.arxiv_2210_06961.gridSearchHyperparams_isMin`,
  `Papers.arxiv_2210_06961.gridSearchHyperparams_valid`:
  finite hyperparameter grid `Finset (ℝ × ℝ)` and cross-validation grid-search minimizer
  `(λ*, μ*)` (lines 626–628, 680).

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

* Section 3.2 (lines 602–629): `defaultMuGrid`, `nonempty_defaultMuGrid`, `defaultMuGrid_card`,
  `mem_defaultMuGrid_bounds`, `defaultKMax`, `defaultKMax_eq`, `lambdaMax`, `lambdaMax_def`,
  `lambdaMax_nonneg`, `lambdaMax_pos`, `lambdaGrid`, `lambdaGrid_zero`, `lambdaGrid_last`,
  `lambdaGrid_pos`, `lambdaGrid_strictMono`, `hyperparamGrid`, `mem_hyperparamGrid_valid`,
  `faithMinimizer_eq_zero_of_ge_lambdaMax`, `hyperparamFinset`, `mem_hyperparamFinset_iff`,
  `nonempty_hyperparamFinset`.
* Algorithm 2 (, line 680) and Section 3.2 (lines 626–628):
  `gridSearchHyperparams`, `gridSearchHyperparams_mem_grid`, `gridSearchHyperparams_isMin`,
  `gridSearchHyperparams_valid`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Hyperparameter Grid Search (Section 3.2, lines 602–629) -/

/-- Default discrete trade-off parameter grid
`P_μ = {0.25, 0.33, 0.42, 0.50, 0.58, 0.67, 0.75}` (Section 3.2, lines 611–612). -/
noncomputable def defaultMuGrid : Finset ℝ :=
  {0.25, 0.33, 0.42, 0.50, 0.58, 0.67, 0.75}

/-- `defaultMuGrid` is nonempty. -/
theorem nonempty_defaultMuGrid : defaultMuGrid.Nonempty :=
  ⟨0.25, by simp [defaultMuGrid]⟩

/-- `defaultMuGrid` contains `7` distinct parameter values. -/
theorem defaultMuGrid_card : defaultMuGrid.card = 7 := by
  dsimp only [defaultMuGrid]
  norm_num

/-- Every element `μ ∈ defaultMuGrid` lies strictly inside `(0, 1)`, avoiding the singularity
at `μ = 1` in `δ = (EigMax(FFᵀ FF) + λ(1 - μ))⁻¹` (lines 612–614). -/
theorem mem_defaultMuGrid_bounds {mu : ℝ} (hmu : mu ∈ defaultMuGrid) :
    0 < mu ∧ mu < 1 := by
  simp only [defaultMuGrid, Finset.mem_insert, Finset.mem_singleton] at hmu
  rcases hmu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Default number of grid points `k_max = 16` along the logarithmic regularization path
(Section 3.2, line 623). -/
def defaultKMax : ℕ := 16

/-- Defining value of `defaultKMax`. -/
theorem defaultKMax_eq : defaultKMax = 16 := rfl

/-- Maximum meaningful regularization parameter `λ_max(μ) = μ⁻¹ ‖FFᵀ Θ‖₂`
(Section 3.2, lines 618–619). -/
noncomputable def lambdaMax {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (mu : ℝ) : ℝ :=
  mu⁻¹ * ‖matVecMul FFᵀ Θ‖

/-- Defining formula for `lambdaMax`. -/
theorem lambdaMax_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (mu : ℝ) :
    lambdaMax FF Θ mu = mu⁻¹ * ‖matVecMul FFᵀ Θ‖ := rfl

/-- `lambdaMax FF Θ mu ≥ 0` whenever `μ ≥ 0`. -/
theorem lambdaMax_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ lambdaMax FF Θ mu :=
  mul_nonneg (inv_nonneg.mpr hmu) (norm_nonneg _)

/-- `lambdaMax FF Θ mu > 0` whenever `μ > 0` and `FFᵀ Θ ≠ 0`. -/
theorem lambdaMax_pos {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {mu : ℝ} (hmu : 0 < mu) (hgrad : matVecMul FFᵀ Θ ≠ 0) :
    0 < lambdaMax FF Θ mu :=
  mul_pos (inv_pos.mpr hmu) (norm_pos_iff.mpr hgrad)

/-- Log-spaced regularization path `P_λ` of length `k_max` (Section 3.2, lines 621–622):
`λ_k = ε λ_max(μ) 10^{(k / (k_max - 1)) log₁₀(ε⁻¹)}` for `k : Fin k_max`. -/
noncomputable def lambdaGrid {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (mu eps : ℝ) (kMax : ℕ) (k : Fin kMax) : ℝ :=
  eps * lambdaMax FF Θ mu *
    (10 : ℝ) ^ (((k : ℝ) / ((kMax : ℝ) - 1)) * Real.logb 10 eps⁻¹)

/-- At `k = 0` (`kMax ≥ 1`), the regularization path starts at `ε λ_max(μ)`. -/
theorem lambdaGrid_zero {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (mu eps : ℝ) {kMax : ℕ} (hk : 1 ≤ kMax) :
    lambdaGrid FF Θ mu eps kMax ⟨0, hk⟩ = eps * lambdaMax FF Θ mu := by
  simp [lambdaGrid]

/-- At the final index `k = k_max - 1` (`k_max ≥ 2`, `ε > 0`), the regularization path reaches
`λ_max(μ)`. -/
theorem lambdaGrid_last {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (mu : ℝ) {eps : ℝ} (heps : 0 < eps)
    {kMax : ℕ} (hk : 2 ≤ kMax) :
    lambdaGrid FF Θ mu eps kMax ⟨kMax - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      lambdaMax FF Θ mu := by
  have hk_pos : (0 : ℝ) < (kMax : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((kMax - 1 : ℕ) : ℝ) = (kMax : ℝ) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ kMax)]
  have hdiv : ((kMax - 1 : ℕ) : ℝ) / ((kMax : ℝ) - 1) = 1 := by
    rw [hcast, div_self hk_pos.ne']
  have hpow : (10 : ℝ) ^ Real.logb 10 eps⁻¹ = eps⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr heps)
  dsimp only [lambdaGrid]
  rw [hdiv, one_mul, hpow]
  calc
    eps * lambdaMax FF Θ mu * eps⁻¹ = (eps * eps⁻¹) * lambdaMax FF Θ mu := by ring
    _ = 1 * lambdaMax FF Θ mu := by rw [mul_inv_cancel₀ heps.ne']
    _ = lambdaMax FF Θ mu := one_mul _

/-- Every grid value `lambdaGrid FF Θ mu eps kMax k` is strictly positive when `ε > 0`, `μ > 0`,
and `FFᵀ Θ ≠ 0`. -/
theorem lambdaGrid_pos {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps)
    (hgrad : matVecMul FFᵀ Θ ≠ 0) (kMax : ℕ) (k : Fin kMax) :
    0 < lambdaGrid FF Θ mu eps kMax k := by
  dsimp only [lambdaGrid]
  exact mul_pos (mul_pos heps (lambdaMax_pos FF Θ hmu hgrad)) (Real.rpow_pos_of_pos (by norm_num) _)

/-- For `μ > 0`, `0 < ε < 1`, `FFᵀ Θ ≠ 0`, and `k_max ≥ 2`, the log-spaced regularization grid
`lambdaGrid FF Θ mu eps kMax` is strictly increasing in `k`. -/
theorem lambdaGrid_strictMono {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {mu eps : ℝ} (hmu : 0 < mu) (heps0 : 0 < eps)
    (heps1 : eps < 1) (hgrad : matVecMul FFᵀ Θ ≠ 0) {kMax : ℕ} (hk : 2 ≤ kMax) :
    StrictMono (lambdaGrid FF Θ mu eps kMax) := by
  intro k₁ k₂ hk₁₂
  have hk_pos : (0 : ℝ) < (kMax : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast hk
    linarith
  have hlog_pos : 0 < Real.logb 10 eps⁻¹ :=
    Real.logb_pos (by norm_num) ((one_lt_inv₀ heps0).mpr heps1)
  have hdiv_lt : (k₁ : ℝ) / ((kMax : ℝ) - 1) < (k₂ : ℝ) / ((kMax : ℝ) - 1) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hk₁₂) hk_pos
  have hexp_lt :
      ((k₁ : ℝ) / ((kMax : ℝ) - 1)) * Real.logb 10 eps⁻¹ <
        ((k₂ : ℝ) / ((kMax : ℝ) - 1)) * Real.logb 10 eps⁻¹ :=
    mul_lt_mul_of_pos_right hdiv_lt hlog_pos
  have hpow_lt :
      (10 : ℝ) ^ (((k₁ : ℝ) / ((kMax : ℝ) - 1)) * Real.logb 10 eps⁻¹) <
        (10 : ℝ) ^ (((k₂ : ℝ) / ((kMax : ℝ) - 1)) * Real.logb 10 eps⁻¹) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
  dsimp only [lambdaGrid]
  exact mul_lt_mul_of_pos_left hpow_lt (mul_pos heps0 (lambdaMax_pos FF Θ hmu hgrad))

/-- Joint hyperparameter search grid `P = {(λ, μ) | μ ∈ P_μ, λ ∈ P_λ(μ)}`
(Section 3.2, line 626). -/
def hyperparamGrid {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ) :
    Set (ℝ × ℝ) :=
  {p | p.2 ∈ muSet ∧ ∃ k : Fin kMax, p.1 = lambdaGrid FF Θ p.2 eps kMax k}

/-- Every pair `(λ, μ) ∈ hyperparamGrid FF Θ defaultMuGrid eps kMax` satisfies `λ > 0` and
`μ ∈ (0, 1)` whenever `ε > 0` and `FFᵀ Θ ≠ 0`. -/
theorem mem_hyperparamGrid_valid {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {eps : ℝ} (heps : 0 < eps)
    (hgrad : matVecMul FFᵀ Θ ≠ 0) (kMax : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ hyperparamGrid FF Θ defaultMuGrid eps kMax) :
    0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  obtain ⟨hmu_mem, k, hk_eq⟩ := hp
  obtain ⟨hmu0, hmu1⟩ := mem_defaultMuGrid_bounds hmu_mem
  rw [hk_eq]
  exact ⟨lambdaGrid_pos FF Θ hmu0 heps hgrad kMax k, hmu0, hmu1⟩

/-- Euclidean `ℓ^2` norm on `ℝ^d` is bounded above by the `ℓ^1` norm `∑ i, |x i|`. -/
private theorem norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin d => |x i|)
        (fun _ _ => abs_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [norm_nonneg x]

/-- Whenever `λ ≥ λ_max(μ) = μ⁻¹ ‖FFᵀ Θ‖₂` (`μ ∈ (0, 1)`, `0 ≤ θ_g ≤ W`), the unique minimizer
`β*` of Equation (3) vanishes identically (`β* = 0`), justifying `λ_max(μ)` as the upper endpoint
of the regularization path `P_λ` (Section 3.2, lines 618–619). -/
theorem faithMinimizer_eq_zero_of_ge_lambdaMax {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ} (hlam : 0 < lam)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (hge : lambdaMax FF Θ mu ≤ lam) :
    faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW = 0 := by
  have hgrad_le : ‖matVecMul FFᵀ Θ‖ ≤ lam * mu := by
    have hmul := mul_le_mul_of_nonneg_left hge hmu0.le
    rw [lambdaMax_def, ← mul_assoc, mul_inv_cancel₀ hmu0.ne', one_mul, mul_comm] at hmul
    exact hmul
  have hzero_min : ∀ β ∈ constraintPolytope FF θ_g W,
      faithCompositeObj FF Θ lam mu 0 ≤ faithCompositeObj FF Θ lam mu β := by
    intro β _
    have hquad : 0 ≤ (1 / 2 : ℝ) * ‖matVecMul FF β‖ ^ 2 := by positivity
    have hl2 : 0 ≤ (lam * (1 - mu) / 2) * ‖β‖ ^ 2 := by
      have : 0 < 1 - mu := sub_pos.mpr hmu1
      positivity
    have hinner_le : ⟪matVecMul FF β, Θ⟫ ≤ (lam * mu) * ∑ i : Fin d, |β i| := by
      rw [inner_matVecMul]
      calc
        ⟪β, matVecMul FFᵀ Θ⟫ ≤ ‖β‖ * ‖matVecMul FFᵀ Θ‖ := real_inner_le_norm _ _
        _ ≤ (∑ i : Fin d, |β i|) * ‖matVecMul FFᵀ Θ‖ :=
          mul_le_mul_of_nonneg_right (norm_le_sum_abs β) (norm_nonneg _)
        _ ≤ (∑ i : Fin d, |β i|) * (lam * mu) :=
          mul_le_mul_of_nonneg_left hgrad_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = (lam * mu) * ∑ i : Fin d, |β i| := mul_comm _ _
    have hdiff :
        faithCompositeObj FF Θ lam mu β - faithCompositeObj FF Θ lam mu 0 =
          (1 / 2 : ℝ) * ‖matVecMul FF β‖ ^ 2 + (lam * (1 - mu) / 2) * ‖β‖ ^ 2 +
            ((lam * mu) * ∑ i : Fin d, |β i| - ⟪matVecMul FF β, Θ⟫) := by
      simp only [faithCompositeObj_def, smoothObj_def, l1Reg_def, matVecMul_zero, zero_sub,
        norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, PiLp.zero_apply, abs_zero, Finset.sum_const_zero, norm_sub_sq_real]
      ring
    linarith
  exact (faithMinimizer_unique FF Θ hlam hmu0.le hmu1 hθ hW
    (zero_mem_constraintPolytope FF hθ hW) hzero_min).symm

/-! ### Finite Hyperparameter Grid and Cross-Validation Selector -/

/-- Finite hyperparameter search grid `P = {(λ, μ) | μ ∈ P_μ, λ ∈ P_λ(μ)}` realized as a
`Finset (ℝ × ℝ)` (Section 3.2, line 626). -/
noncomputable def hyperparamFinset {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ) : Finset (ℝ × ℝ) :=
  (muSet ×ˢ (Finset.univ : Finset (Fin kMax))).image fun p =>
    (lambdaGrid FF Θ p.1 eps kMax p.2, p.1)

/-- Membership in `hyperparamFinset FF Θ muSet eps kMax` coincides with membership in
`hyperparamGrid FF Θ muSet eps kMax`. -/
theorem mem_hyperparamFinset_iff {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ) (p : ℝ × ℝ) :
    p ∈ hyperparamFinset FF Θ muSet eps kMax ↔ p ∈ hyperparamGrid FF Θ muSet eps kMax := by
  simp only [hyperparamFinset, hyperparamGrid, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mu, k, hmu, rfl⟩
    exact ⟨hmu, k, rfl⟩
  · rintro ⟨hmu, k, hk⟩
    exact ⟨p.2, k, hmu, Prod.ext hk.symm rfl⟩

/-- `hyperparamFinset FF Θ muSet eps kMax` is nonempty whenever `muSet` is nonempty and
`0 < kMax`. -/
theorem nonempty_hyperparamFinset {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ)
    (hmu : muSet.Nonempty) (hk : 0 < kMax) :
    (hyperparamFinset FF Θ muSet eps kMax).Nonempty := by
  obtain ⟨mu, hmu_mem⟩ := hmu
  exact ⟨(lambdaGrid FF Θ mu eps kMax ⟨0, hk⟩, mu),
    Finset.mem_image.mpr ⟨(mu, ⟨0, hk⟩), Finset.mem_product.mpr ⟨hmu_mem, Finset.mem_univ _⟩, rfl⟩⟩

/-- Cross-validation grid-search selector returning `(λ*, μ*) ∈ P` minimizing `cvScore`
(Section 3.2, lines 626–628; Algorithm 2, line 680). -/
noncomputable def gridSearchHyperparams {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ)
    (hmu : muSet.Nonempty) (hk : 0 < kMax) (cvScore : ℝ × ℝ → ℝ) : ℝ × ℝ :=
  ((hyperparamFinset FF Θ muSet eps kMax).exists_min_image cvScore
    (nonempty_hyperparamFinset FF Θ muSet eps kMax hmu hk)).choose

/-- The selected hyperparameter pair `gridSearchHyperparams ...` belongs to
`hyperparamGrid FF Θ muSet eps kMax`. -/
theorem gridSearchHyperparams_mem_grid {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ)
    (hmu : muSet.Nonempty) (hk : 0 < kMax) (cvScore : ℝ × ℝ → ℝ) :
    gridSearchHyperparams FF Θ muSet eps kMax hmu hk cvScore ∈
      hyperparamGrid FF Θ muSet eps kMax :=
  (mem_hyperparamFinset_iff FF Θ muSet eps kMax _).mp
    ((hyperparamFinset FF Θ muSet eps kMax).exists_min_image cvScore
      (nonempty_hyperparamFinset FF Θ muSet eps kMax hmu hk)).choose_spec.1

/-- Optimality of `gridSearchHyperparams`: for every `p ∈ hyperparamGrid FF Θ muSet eps kMax`,
`cvScore (gridSearchHyperparams ...) ≤ cvScore p`. -/
theorem gridSearchHyperparams_isMin {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (muSet : Finset ℝ) (eps : ℝ) (kMax : ℕ)
    (hmu : muSet.Nonempty) (hk : 0 < kMax) (cvScore : ℝ × ℝ → ℝ) :
    ∀ p ∈ hyperparamGrid FF Θ muSet eps kMax,
      cvScore (gridSearchHyperparams FF Θ muSet eps kMax hmu hk cvScore) ≤ cvScore p := by
  intro p hp
  exact ((hyperparamFinset FF Θ muSet eps kMax).exists_min_image cvScore
    (nonempty_hyperparamFinset FF Θ muSet eps kMax hmu hk)).choose_spec.2 p
    ((mem_hyperparamFinset_iff FF Θ muSet eps kMax p).mpr hp)

/-- When `muSet = defaultMuGrid`, `0 < ε`, `0 < kMax`, and `FFᵀ Θ ≠ 0`, the cross-validation
grid-search pair `p = (λ*, μ*)` satisfies `0 < λ*` and `0 < μ* < 1`. -/
theorem gridSearchHyperparams_valid {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {eps : ℝ} (heps : 0 < eps)
    (hgrad : matVecMul FFᵀ Θ ≠ 0) (kMax : ℕ) (hk : 0 < kMax)
    (cvScore : ℝ × ℝ → ℝ) :
    let p := gridSearchHyperparams FF Θ defaultMuGrid eps kMax nonempty_defaultMuGrid hk cvScore
    0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 :=
  mem_hyperparamGrid_valid FF Θ heps hgrad kMax
    (gridSearchHyperparams_mem_grid FF Θ defaultMuGrid eps kMax nonempty_defaultMuGrid hk cvScore)

end Papers.arxiv_2210_06961
