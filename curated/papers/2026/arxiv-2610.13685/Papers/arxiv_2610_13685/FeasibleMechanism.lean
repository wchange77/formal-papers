module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Mohammad Amin Zarrabian,
   Parastoo Sadeghi, Mikael Skoglund, "On Privacy Mechanism Design Under a Bounded $α$-Lift
   Leakage Constraint with $χ^2$-Utility", arXiv:2610.13685 (v1),
   https://arxiv.org/abs/2610.13685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13685.Coordinates

/-!
# Explicit Feasible Binary Mechanism and Sandwich Gap Bounds (Theorem 1)

This module formalizes Section III (lines 437–666) and the invertible-model mutual-information
comparison from Section II (`\label{system}`, lines 186–187) of `arXiv:2610.13685v1`:
explicit constants (`\eqref{epsilonmax}`, `\eqref{saferadius}`), the equiprobable directional
binary mechanism (`\eqref{safex}`–`\eqref{safey}`), **Theorem 1**:
exact $\alpha$-lift feasibility, sandwich bounds (`\eqref{sandwich}`), surrogate gap
(`\eqref{gap}`), mechanism suboptimality (`\eqref{mechanism-gap}`), $O(\epsilon^{3/2})$ /
$O(\sqrt{\epsilon})$ asymptotic gap bounds, and the invertible-model relation
$g_u = D_Y^{-1} P_{X|Y}^{-1} D_X h_u$ with $\delta = O(\sqrt{\epsilon})$ in
`\eqref{mi-comparison}`.

## Main declarations

* `Papers.arxiv_2610_13685.minPriorX`, `Papers.arxiv_2610_13685.kappaStar`,
  `Papers.arxiv_2610_13685.posteriorDirD`, `Papers.arxiv_2610_13685.radiusYStar`,
  `Papers.arxiv_2610_13685.radiusValStar`, `Papers.arxiv_2610_13685.deltaZero`,
  `Papers.arxiv_2610_13685.deltaBar`, `Papers.arxiv_2610_13685.cRho`,
  `Papers.arxiv_2610_13685.mRho`, `Papers.arxiv_2610_13685.epsilonDir`,
  `Papers.arxiv_2610_13685.epsilonRem`, `Papers.arxiv_2610_13685.epsilonMax`,
  `Papers.arxiv_2610_13685.safeRadiusSq`, `Papers.arxiv_2610_13685.safeRadius`,
  `Papers.arxiv_2610_13685.gapFactorMinus`, `Papers.arxiv_2610_13685.gapFactorPlus`
* `Papers.arxiv_2610_13685.binaryDirPosteriorY`,
  `Papers.arxiv_2610_13685.binaryDirPosteriorX`,
  `Papers.arxiv_2610_13685.binaryDirPosteriorMixture`,
  `Papers.arxiv_2610_13685.binarySafeMechanism`
* `Papers.arxiv_2610_13685.thm_feasible_channel_valid_and_private`,
  `Papers.arxiv_2610_13685.thm_feasible_lower_bound`,
  `Papers.arxiv_2610_13685.thm_feasible_upper_bound`,
  `Papers.arxiv_2610_13685.thm_feasible_sandwich`,
  `Papers.arxiv_2610_13685.thm_feasible_gap`,
  `Papers.arxiv_2610_13685.thm_feasible_mechanism_suboptimality`,
  `Papers.arxiv_2610_13685.thm_feasible_asymptotic_orders`
* `Papers.arxiv_2610_13685.invertible_posteriorRatioSubOne_eq`,
  `Papers.arxiv_2610_13685.abs_posteriorRatioSubOne_le`,
  `Papers.arxiv_2610_13685.thm_feasible_mi_comparison_asymptotic`,
  `Papers.arxiv_2610_13685.thm_feasible_binary_mi_comparison`

## Source correspondence

* Section II (`\label{system}`, lines 186–187) and Section III (lines 437–666) in
  `main.tex` (`arXiv:2610.13685v1`),
  Equations `\eqref{mi-comparison}`, `\eqref{epsilonmax}`–`\eqref{mechanism-gap}`, and Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Explicit constants and directional binary mechanism -/

section ConstantsAndDirectionalMechanism
variable {K : Type*} [Fintype K]
/-- Minimum prior probability $p_{\min} \triangleq \min_x P_X(x)$ (Section III, line 437). -/
def minPriorX [Nonempty K] (P_X : K → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty P_X

/-- Lower bound `minPriorX P_X ≤ P_X x` for every symbol `x`. -/
theorem minPriorX_le [Nonempty K] (P_X : K → ℝ) (x : K) : minPriorX P_X ≤ P_X x :=
  Finset.inf'_le P_X (Finset.mem_univ x)

/-- Strict positivity of `minPriorX P_X` for strictly positive prior `P_X`. -/
theorem minPriorX_pos [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X) :
    0 < minPriorX P_X := (Finset.lt_inf'_iff _).mpr fun x _ ↦ hPX.pos x

/-- Maximum whitened direction magnitude $\kappa_\star \triangleq \|D_X^{-1/2} v^\star\|_\infty$. -/
noncomputable def kappaStar [Nonempty K] (P_X v : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |v x| / √(P_X x))

/-- Entrywise bound `|v x| / √(P_X x) ≤ kappaStar P_X v`. -/
theorem abs_div_sqrt_le_kappaStar [Nonempty K] (P_X v : K → ℝ) (x : K) :
    |v x| / √(P_X x) ≤ kappaStar P_X v :=
  Finset.le_sup' (fun x ↦ |v x| / √(P_X x)) (Finset.mem_univ x)

/-- Entrywise bound `|v x| ≤ kappaStar P_X v * √(P_X x)` for strictly positive `P_X`. -/
theorem abs_le_kappaStar_mul_sqrt [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (v : K → ℝ) (x : K) : |v x| ≤ kappaStar P_X v * √(P_X x) :=
  (div_le_iff₀ (Real.sqrt_pos.mpr (hPX.pos x))).mp (abs_div_sqrt_le_kappaStar P_X v x)

/-- Nonnegativity of `kappaStar P_X v`. -/
theorem kappaStar_nonneg [Nonempty K] (P_X v : K → ℝ) : 0 ≤ kappaStar P_X v := by
  obtain ⟨x₀⟩ := ‹Nonempty K›
  exact (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans (abs_div_sqrt_le_kappaStar P_X v x₀)

/-- Lower bound `1 ≤ kappaStar P_X v` for any unit vector `v` and strictly positive `P_X`. -/
theorem one_le_kappaStar [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) : 1 ≤ kappaStar P_X v := by
  refine (sq_le_sq₀ zero_le_one (kappaStar_nonneg P_X v)).mp ?_
  have hnorm_sq : ∑ x, (v x) ^ 2 = 1 := by
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  calc (1 : ℝ) ^ 2 = ∑ x, (v x) ^ 2 := by rw [one_pow, hnorm_sq]
    _ ≤ ∑ x, kappaStar P_X v ^ 2 * P_X x := Finset.sum_le_sum fun x _ ↦ by
        rw [← sq_abs (v x), ← Real.sq_sqrt (hPX.nonneg x), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_kappaStar_mul_sqrt hPX v x) 2
    _ = kappaStar P_X v ^ 2 := by rw [← Finset.mul_sum, hPX.sum_eq_one, mul_one]

/-- Strict positivity of `kappaStar P_X v` for unit `v` and strictly positive `P_X`. -/
theorem kappaStar_pos [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) : 0 < kappaStar P_X v :=
  zero_lt_one.trans_le (one_le_kappaStar hPX hv_norm)

/-- Posterior perturbation direction $d^\star \triangleq P_{X|Y}^{-1} D_X^{1/2} v^\star$. -/
noncomputable def posteriorDirD [DecidableEq K] (P_X : K → ℝ) (A : Matrix K K ℝ) (v : K → ℝ) :
    K → ℝ := A⁻¹ *ᵥ (diagSqrt P_X *ᵥ v)

/-- Forward leakage action $A d^\star = D_X^{1/2} v^\star$. -/
theorem mulVec_posteriorDirD [DecidableEq K] (P_X : K → ℝ) {A : Matrix K K ℝ} (hAdet : IsUnit A.det)
    (v : K → ℝ) : A *ᵥ posteriorDirD P_X A v = diagSqrt P_X *ᵥ v := by
  rw [posteriorDirD, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec]

/-- Whitened action $D_Y^{-1/2} d^\star = W v^\star$. -/
theorem diagInvSqrt_mulVec_posteriorDirD [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) : diagInvSqrt P_Y *ᵥ posteriorDirD P_X A v = whitenedInverseW P_X P_Y A *ᵥ v := by
  change diagInvSqrt P_Y *ᵥ (A⁻¹ *ᵥ (diagSqrt P_X *ᵥ v)) =
    (diagInvSqrt P_Y * A⁻¹ * diagSqrt P_X) *ᵥ v
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Orthogonality $v \perp \sqrt{P_X}$ expressed as $\sum_x \sqrt{P_X(x)} v(x) = 0$. -/
theorem sum_sqrt_mul_eq_zero_of_inner_eq_zero {P_X v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) :
    ∑ x, √(P_X x) * v x = 0 := by simpa [PiLp.inner_apply, sqrtVec_apply] using hv_orth

/-- Zero-sum property $\sum_y d^\star(y) = 0$ for centered vectors $v \perp \sqrt{P_X}$. -/
theorem sum_posteriorDirD_eq_zero [DecidableEq K] {P_X : K → ℝ} {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) :
    ∑ y, posteriorDirD P_X A v y = 0 := by
  rw [← hA.sum_mulVec (posteriorDirD P_X A v), mulVec_posteriorDirD P_X hAdet v]
  simpa [diagSqrt_mulVec] using sum_sqrt_mul_eq_zero_of_inner_eq_zero hv_orth

/-- Non-vanishing of `posteriorDirD P_X A v` for any unit vector `v` when `A` is invertible. -/
theorem exists_posteriorDirD_ne_zero [DecidableEq K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X)
    {A : Matrix K K ℝ} (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) :
    ∃ y, posteriorDirD P_X A v y ≠ 0 := by
  by_contra h_all; push Not at h_all
  have hd0 : posteriorDirD P_X A v = 0 := funext h_all
  have hdiag0 : diagSqrt P_X *ᵥ v = 0 := by
    rw [← mulVec_posteriorDirD P_X hAdet v, hd0, Matrix.mulVec_zero]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix K K ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = diagInvSqrt P_X *ᵥ (diagSqrt P_X *ᵥ v) := by
          rw [← diagInvSqrt_mul_diagSqrt hPX, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hdiag0, Matrix.mulVec_zero]
  rw [hv0] at hv_norm; simp at hv_norm

/-- Maximum $Y$-posterior validity step size $r_Y^\star$ (line 441). -/
noncomputable def radiusYStar [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) (v : K → ℝ) :
    ℝ :=
  let d := posteriorDirD P_X A v; let S := Finset.univ.filter (fun y ↦ d y ≠ 0)
  if hS : S.Nonempty then S.inf' hS (fun y ↦ P_Y y / |d y|) else 0

/-- Strict positivity of $r_Y^\star$ for strictly positive priors, invertible `A`, and unit
`v`. -/
theorem radiusYStar_pos [DecidableEq K] {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_norm : ‖WithLp.toLp 2 v‖ = 1) : 0 < radiusYStar P_X P_Y A v := by
  obtain ⟨y₀, hy₀⟩ := exists_posteriorDirD_ne_zero hPX hAdet hv_norm
  have hS : (Finset.univ.filter (fun y ↦ posteriorDirD P_X A v y ≠ 0)).Nonempty :=
    ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  simp only [radiusYStar, hS, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun y hy ↦ div_pos (hPY.pos y) (abs_pos.mpr (Finset.mem_filter.mp hy).2)

/-- Entrywise posterior nonnegativity bound $|r \cdot d^\star(y)| \le P_Y(y)$ when
$|r| \le r_Y^\star$. -/
theorem abs_mul_posteriorDirD_le [DecidableEq K] {P_X P_Y : K → ℝ} {A : Matrix K K ℝ} {v : K → ℝ}
    {r : ℝ} (hr : |r| ≤ radiusYStar P_X P_Y A v) {y : K} (hPYy : 0 ≤ P_Y y) :
    |r * posteriorDirD P_X A v y| ≤ P_Y y := by
  by_cases hdy : posteriorDirD P_X A v y = 0
  · simp [hdy, hPYy]
  · have hyS : y ∈ Finset.univ.filter (fun y' ↦ posteriorDirD P_X A v y' ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩
    have hS : (Finset.univ.filter (fun y' ↦ posteriorDirD P_X A v y' ≠ 0)).Nonempty := ⟨y, hyS⟩
    have hle : radiusYStar P_X P_Y A v ≤ P_Y y / |posteriorDirD P_X A v y| := by
      simp only [radiusYStar, hS, ↓reduceDIte]; exact Finset.inf'_le _ hyS
    rw [abs_mul]; exact (le_div_iff₀ (abs_pos.mpr hdy)).mp (hr.trans hle)

/-- Combined posterior-validity radius $r_{\mathrm{val}}^\star$ (line 443). -/
noncomputable def radiusValStar [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) : ℝ := min (kappaStar P_X v)⁻¹ (radiusYStar P_X P_Y A v)

/-- Strict positivity of $r_{\mathrm{val}}^\star$ for strictly positive priors, invertible `A`,
and unit `v`. -/
theorem radiusValStar_pos [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) :
    0 < radiusValStar P_X P_Y A v :=
  lt_min (inv_pos.mpr (kappaStar_pos hPX hv_norm)) (radiusYStar_pos hPX hPY hAdet hv_norm)

/-- Surrogate $\ell_\infty$ likelihood perturbation scale $\delta_0(\epsilon)$ (line 445). -/
noncomputable def deltaZero [Nonempty K] (P_X v : K → ℝ) (α ε : ℝ) : ℝ :=
  kappaStar P_X v * surrogateRadius α ε

/-- Nonnegativity of $\delta_0(\epsilon)$. -/
theorem deltaZero_nonneg [Nonempty K] (P_X v : K → ℝ) (α ε : ℝ) : 0 ≤ deltaZero P_X v α ε :=
  mul_nonneg (kappaStar_nonneg P_X v) (surrogateRadius_nonneg α ε)

/-- Uniform outer $\ell_\infty$ likelihood-ratio bound $\bar\delta_\epsilon$ (lines 446–451). -/
noncomputable def deltaBar [Nonempty K] (P_X : K → ℝ) (α ε : ℝ) : ℝ :=
  if 2 ≤ α then √((Real.exp (α * ε / (α - 1)) - 1) / minPriorX P_X)
  else (minPriorX P_X)⁻¹ * √(2 * α * ε / (α - 1))

/-- Nonnegativity of $\bar\delta_\epsilon$ for strictly positive prior `P_X`. -/
theorem deltaBar_nonneg [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X) (α ε : ℝ) :
    0 ≤ deltaBar P_X α ε := by
  dsimp [deltaBar]; split_ifs
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (inv_nonneg.mpr (minPriorX_pos hPX).le) (Real.sqrt_nonneg _)

/-- Remainder radius cutoff $c_\rho$ (lines 453–454). -/
noncomputable def cRho (α ρ : ℝ) : ℝ :=
  if 0 < taylorCoeffK α ρ then min ρ (quadCoeffA α / (2 * taylorCoeffK α ρ)) else ρ

/-- Upper bound `cRho α ρ ≤ ρ`. -/
theorem cRho_le_rho (α ρ : ℝ) : cRho α ρ ≤ ρ := by
  dsimp [cRho]; split_ifs; exacts [min_le_left _ _, le_rfl]

/-- Nonnegativity of $c_\rho$ for $\alpha > 1$ and $\rho \ge 0$. -/
theorem cRho_nonneg {α ρ : ℝ} (hα : 1 < α) (hρ : 0 ≤ ρ) : 0 ≤ cRho α ρ := by
  dsimp [cRho]; split_ifs with hK
  · exact le_min hρ (div_nonneg (quadCoeffA_pos hα).le (by positivity))
  · exact hρ

/-- Directional radius threshold $m_\rho \triangleq \min\{\rho / \kappa_\star, r_Y^\star\}$. -/
noncomputable def mRho [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (ρ : ℝ) : ℝ := min (ρ / kappaStar P_X v) (radiusYStar P_X P_Y A v)

/-- Directional budget threshold $\epsilon_{\mathrm{dir}}$ (Eq. `\eqref{epsilonmax}`). -/
noncomputable def epsilonDir [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (α ρ : ℝ) : ℝ := α⁻¹ * Real.log (1 + quadCoeffA α * mRho P_X P_Y A v ρ ^ 2)

/-- Remainder budget threshold $\epsilon_{\mathrm{rem}}$ (Eq. `\eqref{epsilonmax}`). -/
noncomputable def epsilonRem [Nonempty K] (P_X : K → ℝ) (α ρ : ℝ) : ℝ :=
  if 2 ≤ α then ((α - 1) / α) * Real.log (1 + minPriorX P_X * cRho α ρ ^ 2)
  else (α - 1) * minPriorX P_X ^ 2 * cRho α ρ ^ 2 / (2 * α)

/-- Certified privacy budget $\epsilon_{\max}(\rho)$ (Eq. `\eqref{epsilonmax}`). -/
noncomputable def epsilonMax [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (α ρ : ℝ) : ℝ := min (epsilonDir P_X P_Y A v α ρ) (epsilonRem P_X α ρ)

/-- Squared safe perturbation radius $r_-^2(\epsilon; \rho)$ (Eq. `\eqref{saferadius}`). -/
noncomputable def safeRadiusSq [Nonempty K] (P_X v : K → ℝ) (α ε ρ : ℝ) : ℝ :=
  liftBudgetB α ε / (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε)

/-- Safe perturbation radius $r_-(\epsilon; \rho) \triangleq \sqrt{r_-^2(\epsilon; \rho)}$. -/
noncomputable def safeRadius [Nonempty K] (P_X v : K → ℝ) (α ε ρ : ℝ) : ℝ :=
  √(safeRadiusSq P_X v α ε ρ)

/-- Lower gap factor $G_-$ (line 489). -/
noncomputable def gapFactorMinus [Nonempty K] (P_X v : K → ℝ) (α ε ρ : ℝ) : ℝ :=
  taylorCoeffK α ρ * deltaZero P_X v α ε /
    (quadCoeffA α * (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε))

/-- Upper gap factor $G_+$ (line 492). -/
noncomputable def gapFactorPlus [Nonempty K] (P_X : K → ℝ) (α ε ρ : ℝ) : ℝ :=
  taylorCoeffK α ρ * deltaBar P_X α ε /
    (quadCoeffA α * (quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε))

/-- Nonnegativity of the squared safe radius $r_-^2(\epsilon; \rho)$. -/
theorem safeRadiusSq_nonneg [Nonempty K] (P_X v : K → ℝ) {α ε ρ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hρ1 : ρ < 1) : 0 ≤ safeRadiusSq P_X v α ε ρ :=
  div_nonneg (liftBudgetB_nonneg (zero_lt_one.trans hα).le hε) (add_nonneg (quadCoeffA_pos hα).le
    (mul_nonneg (taylorCoeffK_nonneg α hρ1) (deltaZero_nonneg P_X v α ε)))

/-- Nonnegativity of the safe radius $r_-(\epsilon; \rho)$. -/
theorem safeRadius_nonneg [Nonempty K] (P_X v : K → ℝ) (α ε ρ : ℝ) : 0 ≤ safeRadius P_X v α ε ρ :=
  Real.sqrt_nonneg _

/-- Squaring identity $r_-(\epsilon; \rho)^2 = r_-^2(\epsilon; \rho)$. -/
theorem safeRadius_sq [Nonempty K] (P_X v : K → ℝ) {α ε ρ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hρ1 : ρ < 1) : safeRadius P_X v α ε ρ ^ 2 = safeRadiusSq P_X v α ε ρ :=
  Real.sq_sqrt (safeRadiusSq_nonneg P_X v hα hε hρ1)

/-- Comparison $r_-^2(\epsilon; \rho) \le r_0^2(\epsilon)$ between safe and surrogate squared
radii. -/
theorem safeRadiusSq_le_surrogateRadiusSq [Nonempty K] (P_X v : K → ℝ) {α ε ρ : ℝ} (hα : 1 < α)
    (hε : 0 ≤ ε) (hρ1 : ρ < 1) : safeRadiusSq P_X v α ε ρ ≤ surrogateRadiusSq α ε :=
  div_le_div_of_nonneg_left (liftBudgetB_nonneg (zero_lt_one.trans hα).le hε) (quadCoeffA_pos hα)
    (le_add_of_nonneg_right (mul_nonneg (taylorCoeffK_nonneg α hρ1) (deltaZero_nonneg P_X v α ε)))

/-- Comparison $r_-(\epsilon; \rho) \le r_0(\epsilon)$ between safe and surrogate radii. -/
theorem safeRadius_le_surrogateRadius [Nonempty K] (P_X v : K → ℝ) {α ε ρ : ℝ} (hα : 1 < α)
    (hε : 0 ≤ ε) (hρ1 : ρ < 1) : safeRadius P_X v α ε ρ ≤ surrogateRadius α ε :=
  Real.sqrt_le_sqrt (safeRadiusSq_le_surrogateRadiusSq P_X v hα hε hρ1)

/-- Candidate $Y$-posteriors $P_{Y|U=u_{1,2}} = P_Y \pm r d^\star$ (Eq. `\eqref{safey}`). -/
noncomputable def binaryDirPosteriorY [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (r : ℝ) : Fin 2 → K → ℝ :=
  fun u y ↦ if u = 0 then P_Y y + r * posteriorDirD P_X A v y
    else P_Y y - r * posteriorDirD P_X A v y

/-- Candidate $X$-posteriors $P_{X|U=u_{1,2}} = P_X \pm r D_X^{1/2} v^\star$ (`\eqref{safex}`). -/
noncomputable def binaryDirPosteriorX (P_X : K → ℝ) (v : K → ℝ) (r : ℝ) : Fin 2 → K → ℝ :=
  fun u x ↦ if u = 0 then P_X x + r * √(P_X x) * v x else P_X x - r * √(P_X x) * v x

/-- Compatibility of `binaryDirPosteriorY` and `binaryDirPosteriorX` under $A = P_{X|Y}$. -/
theorem mulVec_binaryDirPosteriorY [DecidableEq K] {P_X P_Y : K → ℝ} {A : Matrix K K ℝ}
    (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) (v : K → ℝ) (r : ℝ) (u : Fin 2) :
    A *ᵥ binaryDirPosteriorY P_X P_Y A v r u = binaryDirPosteriorX P_X v r u := by
  fin_cases u
  · change A *ᵥ (P_Y + r • posteriorDirD P_X A v) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAPY, mulVec_posteriorDirD P_X hAdet v]
    ext x; simp [binaryDirPosteriorX, mul_assoc]
  · change A *ᵥ (P_Y - r • posteriorDirD P_X A v) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAPY, mulVec_posteriorDirD P_X hAdet v]
    ext x; simp [binaryDirPosteriorX, mul_assoc]

/-- Each candidate posterior `binaryDirPosteriorY` is a probability distribution when
$|r| \le r_Y^\star$. -/
theorem isProbDist_binaryDirPosteriorY [DecidableEq K] {P_X P_Y : K → ℝ} (hPY : IsProbDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {r : ℝ}
    (hrY : |r| ≤ radiusYStar P_X P_Y A v) (u : Fin 2) :
    IsProbDist (binaryDirPosteriorY P_X P_Y A v r u) := by
  have hsum_d : ∑ y, posteriorDirD P_X A v y = 0 := sum_posteriorDirD_eq_zero hA hAdet hv_orth
  fin_cases u
  · refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp [binaryDirPosteriorY]; linarith [(abs_le.mp (abs_mul_posteriorDirD_le hrY (hPY.1 y))).1]
    · change ∑ y, (P_Y y + r * posteriorDirD P_X A v y) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPY.2, hsum_d, mul_zero, add_zero]
  · refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp [binaryDirPosteriorY]; linarith [(abs_le.mp (abs_mul_posteriorDirD_le hrY (hPY.1 y))).2]
    · change ∑ y, (P_Y y - r * posteriorDirD P_X A v y) = 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hPY.2, hsum_d, mul_zero, sub_zero]

/-- Equiprobable binary directional posterior mixture (`\eqref{safex}`–`\eqref{safey}`). -/
noncomputable def binaryDirPosteriorMixture [DecidableEq K] {P_X P_Y : K → ℝ}
    (hPY : IsProbDist P_Y) {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAdet : IsUnit A.det)
    {v : K → ℝ} (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) (r : ℝ)
    (hrY : |r| ≤ radiusYStar P_X P_Y A v) : PosteriorMixture K (Fin 2) P_Y where
  p := binaryEquiprobable; q := binaryDirPosteriorY P_X P_Y A v r
  p_prob := isProbDist_binaryEquiprobable
  q_prob := isProbDist_binaryDirPosteriorY hPY hA hAdet hv_orth hrY
  barycenter := fun y ↦ by
    rw [Fin.sum_univ_two]
    change 1 / 2 * (P_Y y + r * posteriorDirD P_X A v y) +
      1 / 2 * (P_Y y - r * posteriorDirD P_X A v y) = P_Y y
    ring

/-- Induced $X$-posteriors of `binaryDirPosteriorMixture` equal `binaryDirPosteriorX`. -/
@[simp]
theorem binaryDirPosteriorMixture_posteriorX [DecidableEq K] {P_X P_Y : K → ℝ}
    (hPY : IsProbDist P_Y) {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) (r : ℝ)
    (hrY : |r| ≤ radiusYStar P_X P_Y A v) (u : Fin 2) :
    (binaryDirPosteriorMixture hPY hA hAdet hv_orth r hrY).posteriorX A u =
      binaryDirPosteriorX P_X v r u := mulVec_binaryDirPosteriorY hAPY hAdet v r u

/-- Whitened perturbation coordinates of `binaryDirPosteriorX` are $\pm r v$. -/
theorem perturbationZ_binaryDirPosteriorX [DecidableEq K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (v : K → ℝ) (r : ℝ) (u : Fin 2) :
    perturbationZ P_X (binaryDirPosteriorX P_X v r u) = if u = 0 then r • v else -(r • v) := by
  ext x; have hne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
  fin_cases u <;> simp [perturbationZ_apply, binaryDirPosteriorX] <;> field_simp [hne]

/-- Perturbation radius of `binaryDirPosteriorX` equals `r` for `r ≥ 0` and unit `v`. -/
theorem perturbationRadius_binaryDirPosteriorX [DecidableEq K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {r : ℝ}
    (hr : 0 ≤ r) (u : Fin 2) : perturbationRadius P_X (binaryDirPosteriorX P_X v r u) = r := by
  change ‖WithLp.toLp 2 (perturbationZ P_X (binaryDirPosteriorX P_X v r u))‖ = r
  rw [perturbationZ_binaryDirPosteriorX hPX v r u]; fin_cases u
  · change ‖r • WithLp.toLp 2 v‖ = r; rw [norm_smul, Real.norm_of_nonneg hr, hv_norm, mul_one]
  · change ‖-(r • WithLp.toLp 2 v)‖ = r
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr, hv_norm, mul_one]

/-- Entrywise likelihood-ratio perturbation $h_u$ for `binaryDirPosteriorX`. -/
theorem likelihoodPerturbationH_binaryDirPosteriorX {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (v : K → ℝ) (r : ℝ) (u : Fin 2) (x : K) :
    likelihoodPerturbationH P_X (binaryDirPosteriorX P_X v r u) x =
      if u = 0 then r * (v x / √(P_X x)) else -(r * (v x / √(P_X x))) := by
  classical
  rw [likelihoodPerturbationH_eq_diagInvSqrt_mulVec hPX,
    perturbationZ_binaryDirPosteriorX hPX v r u]
  fin_cases u <;> simp [diagInvSqrt_mulVec, div_eq_inv_mul, mul_left_comm]

/-- Entrywise bound $|h_u(x)| \le |r| \kappa_\star$ for `binaryDirPosteriorX`. -/
theorem abs_likelihoodPerturbationH_binaryDirPosteriorX_le [Nonempty K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (v : K → ℝ) (r : ℝ) (u : Fin 2) (x : K) :
    |likelihoodPerturbationH P_X (binaryDirPosteriorX P_X v r u) x| ≤ |r| * kappaStar P_X v := by
  rw [likelihoodPerturbationH_binaryDirPosteriorX hPX v r u x]
  have hbound : |r * (v x / √(P_X x))| ≤ |r| * kappaStar P_X v := by
    rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_div_sqrt_le_kappaStar P_X v x) (abs_nonneg r)
  fin_cases u <;> simpa using hbound

/-- Uniform $\ell_\infty$ bound $\|h_u\|_\infty \le |r| \kappa_\star$ for `binaryDirPosteriorX`. -/
theorem norm_likelihoodPerturbationH_binaryDirPosteriorX_le [Nonempty K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (v : K → ℝ) (r : ℝ) (u : Fin 2) :
    ‖likelihoodPerturbationH P_X (binaryDirPosteriorX P_X v r u)‖ ≤ |r| * kappaStar P_X v := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg r) (kappaStar_nonneg P_X v))).mpr
    fun x ↦ ?_
  simpa [Real.norm_eq_abs] using abs_likelihoodPerturbationH_binaryDirPosteriorX_le hPX v r u x

/-- Exact $\chi^2$-information $r^2 \sigma_{\max}^2(W)$ achieved by `binaryDirPosteriorMixture`. -/
theorem chiSqInfo_binaryDirPosteriorMixture [DecidableEq K] {P_X P_Y : K → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hA : IsColumnStochastic A)
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv : IsDominantCenteredSingularVector P_X P_Y A v) (r : ℝ)
    (hrY : |r| ≤ radiusYStar P_X P_Y A v) :
    chiSqInfo P_Y (binaryDirPosteriorMixture hPY.1 hA hAdet hv.2.1 r hrY).p
      (binaryDirPosteriorMixture hPY.1 hA hAdet hv.2.1 r hrY).q =
      r ^ 2 * maxSingularValueW P_X P_Y A ^ 2 := by
  have hu (u : Fin 2) : chiSqVec (binaryDirPosteriorY P_X P_Y A v r u) P_Y =
      r ^ 2 * maxSingularValueW P_X P_Y A ^ 2 := by
    rw [chiSqVec_eq_norm_sq hPY]
    have hvec : WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ (binaryDirPosteriorY P_X P_Y A v r u - P_Y)) =
        (if u = 0 then r else -r) •
          (whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 v) := by
      ext y; fin_cases u <;>
        simp [binaryDirPosteriorY, ← diagInvSqrt_mulVec_posteriorDirD, diagInvSqrt_mulVec,
          mul_left_comm]
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, hv.2.2]; fin_cases u <;> simp [sq_abs]
  rw [chiSqInfo_def]
  change ∑ u : Fin 2, (1 / 2 : ℝ) * chiSqVec (binaryDirPosteriorY P_X P_Y A v r u) P_Y = _
  rw [Fin.sum_univ_two, hu 0, hu 1]; ring

end ConstantsAndDirectionalMechanism

/-! ### 2. Theorem 1: Exact feasibility, sandwich bounds, and asymptotic gap -/

section Theorem1FeasibleAndGap

variable {K : Type*} [Fintype K]

/-- **Theorem 1, Step 1 (Direction range equivalence, `\eqref{direction-range-proof}`)**. -/
theorem le_epsilonDir_iff_surrogateRadius_le_mRho [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ}
    (hα : 1 < α) (_hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    ε ≤ epsilonDir P_X P_Y A v α ρ ↔ surrogateRadius α ε ≤ mRho P_X P_Y A v ρ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hA : 0 < quadCoeffA α := quadCoeffA_pos hα
  have hm_nn : 0 ≤ mRho P_X P_Y A v ρ :=
    le_min (div_nonneg hρ (kappaStar_nonneg P_X v)) (radiusYStar_pos hPX hPY hAdet hv_norm).le
  have harg_pos : 0 < 1 + quadCoeffA α * mRho P_X P_Y A v ρ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA.le (sq_nonneg _))
  have hr0_def : surrogateRadius α ε = √((Real.exp (α * ε) - 1) / quadCoeffA α) := rfl
  rw [epsilonDir, inv_mul_eq_div, le_div_iff₀ hα0, mul_comm ε α, ← Real.exp_le_exp,
    Real.exp_log harg_pos, hr0_def, Real.sqrt_le_left hm_nn, div_le_iff₀ hA,
    mul_comm (mRho P_X P_Y A v ρ ^ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Splitting $r_0(\epsilon) \le m_\rho$ into $\delta_0(\epsilon) \le \rho$ and
$r_0(\epsilon) \le r_Y^\star$. -/
theorem surrogateRadius_le_mRho_iff [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {A : Matrix K K ℝ} {v : K → ℝ}
    (hv_norm : ‖WithLp.toLp 2 v‖ = 1) (α ε ρ : ℝ) : surrogateRadius α ε ≤ mRho P_X P_Y A v ρ ↔
      deltaZero P_X v α ε ≤ ρ ∧ surrogateRadius α ε ≤ radiusYStar P_X P_Y A v := by
  rw [mRho, le_min_iff, deltaZero, mul_comm (kappaStar P_X v),
    le_div_iff₀ (kappaStar_pos hPX hv_norm)]

/-- **Theorem 1, Step 1 (Remainder range equivalence, `\eqref{remainder-range-proof}`)**. -/
theorem le_epsilonRem_iff_deltaBar_le_cRho [Nonempty K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {α ε ρ : ℝ} (hα : 1 < α) (_hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    ε ≤ epsilonRem P_X α ρ ↔ deltaBar P_X α ε ≤ cRho α ρ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpmin : 0 < minPriorX P_X := minPriorX_pos hPX
  have hc_nn : 0 ≤ cRho α ρ := cRho_nonneg hα hρ; dsimp [epsilonRem, deltaBar]; split_ifs with hα2
  · have harg_pos : 0 < 1 + minPriorX P_X * cRho α ρ ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hpmin.le (sq_nonneg _))
    have h1 : ε ≤ (α - 1) / α * Real.log (1 + minPriorX P_X * cRho α ρ ^ 2) ↔
        α * ε / (α - 1) ≤ Real.log (1 + minPriorX P_X * cRho α ρ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα0, div_le_iff₀ hα1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, ← Real.exp_le_exp, Real.exp_log harg_pos, Real.sqrt_le_left hc_nn,
      div_le_iff₀ hpmin, mul_comm (cRho α ρ ^ 2)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have h1 : ε ≤ (α - 1) * minPriorX P_X ^ 2 * cRho α ρ ^ 2 / (2 * α) ↔
        2 * α * ε / (α - 1) ≤ (minPriorX P_X * cRho α ρ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), div_le_iff₀ hα1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, inv_mul_eq_div, div_le_iff₀ hpmin, mul_comm (cRho α ρ),
      Real.sqrt_le_left (mul_nonneg hpmin.le hc_nn)]

/-- Splitting $\bar\delta_\epsilon \le c_\rho$ into $\bar\delta_\epsilon \le \rho$ and
$K_{\alpha, \rho} \bar\delta_\epsilon \le A_\alpha / 2$. -/
theorem deltaBar_le_cRho_iff [Nonempty K] (P_X : K → ℝ) {α ε ρ : ℝ} (hα : 1 < α) (hρ1 : ρ < 1) :
    deltaBar P_X α ε ≤ cRho α ρ ↔
      deltaBar P_X α ε ≤ ρ ∧ taylorCoeffK α ρ * deltaBar P_X α ε ≤ quadCoeffA α / 2 := by
  dsimp [cRho]; split_ifs with hK
  · rw [le_min_iff]; refine and_congr_right fun _ ↦ ?_
    rw [le_div_iff₀ (mul_pos zero_lt_two hK), le_div_iff₀ zero_lt_two]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hK0 : taylorCoeffK α ρ = 0 := le_antisymm (not_lt.mp hK) (taylorCoeffK_nonneg α hρ1)
    rw [hK0, zero_mul]
    exact ⟨fun h ↦ ⟨h, div_nonneg (quadCoeffA_pos hα).le zero_le_two⟩, fun h ↦ h.1⟩

/-- **Theorem 1, Step 1 (`\eqref{direction-range-proof}`, `\eqref{remainder-range-proof}`)**. -/
theorem thm_feasible_step1_range [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ}
    (hα : 1 < α) (hε0 : 0 ≤ ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    surrogateRadius α ε ≤ mRho P_X P_Y A v ρ ∧ surrogateRadius α ε ≤ radiusYStar P_X P_Y A v ∧
      deltaZero P_X v α ε ≤ ρ ∧ deltaBar P_X α ε ≤ cRho α ρ ∧ cRho α ρ ≤ ρ ∧
      taylorCoeffK α ρ * deltaBar P_X α ε ≤ quadCoeffA α / 2 ∧
      quadCoeffA α / 2 ≤ quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε := by
  have hdir := (le_epsilonDir_iff_surrogateRadius_le_mRho hPX hPY hAdet hv_norm hα hε0 hρ0).mp
    (hε.trans (min_le_left _ _))
  have ⟨hδ0, hrY⟩ := (surrogateRadius_le_mRho_iff hPX hv_norm α ε ρ).mp hdir
  have hrem := (le_epsilonRem_iff_deltaBar_le_cRho hPX hα hε0 hρ0).mp (hε.trans (min_le_right _ _))
  have ⟨_, hKδ⟩ := (deltaBar_le_cRho_iff P_X hα hρ1).mp hrem
  exact ⟨hdir, hrY, hδ0, hrem, cRho_le_rho α ρ, hKδ, by linarith⟩

/-- Safe perturbation radius remains within the validity radius $r_{\mathrm{val}}^\star$ when
$\epsilon \le \epsilon_{\max}(\rho)$. -/
theorem safeRadius_le_radiusValStar [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ}
    (hα : 1 < α) (hε0 : 0 ≤ ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    safeRadius P_X v α ε ρ ≤ radiusValStar P_X P_Y A v := by
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv_norm hα hε0 hρ0 hρ1 hε
  refine (safeRadius_le_surrogateRadius P_X v hα hε0 hρ1).trans (le_min ?_ hstep1.2.1)
  rw [← one_div, le_div_iff₀ (kappaStar_pos hPX hv_norm), mul_comm]; exact hstep1.2.2.1.trans hρ1.le

/-- The explicit safe binary release mechanism of **Theorem 1**. -/
noncomputable def binarySafeMechanism [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    PosteriorMixture K (Fin 2) P_Y :=
  binaryDirPosteriorMixture hPY.1 hA hAdet hv.2.1 (safeRadius P_X v α ε ρ) (by
    rw [abs_of_nonneg (safeRadius_nonneg P_X v α ε ρ)]
    exact (safeRadius_le_radiusValStar hPX hPY hAdet hv.1 hα hε0 hρ0 hρ1 hε).trans
      (min_le_right _ _))

/-- **Theorem 1, Steps 2–3 (Channel validity, exact $\alpha$-lift feasibility, and utility)**. -/
theorem thm_feasible_channel_valid_and_private [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    let M := binarySafeMechanism hPX hPY hA hAdet hv hα hε0 hρ0 hρ1 hε
    (∀ u, M.posteriorX A u = binaryDirPosteriorX P_X v (safeRadius P_X v α ε ρ) u) ∧
      IsColumnStochastic (bayesChannel P_Y M.p M.q) ∧ IsAlphaLiftFeasible P_X A α ε M ∧
      chiSqInfo P_Y M.p M.q = safeRadiusSq P_X v α ε ρ * maxSingularValueW P_X P_Y A ^ 2 := by
  intro M; let rSafe := safeRadius P_X v α ε ρ
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv.1 hα hε0 hρ0 hρ1 hε
  have hr_nn : 0 ≤ rSafe := safeRadius_nonneg P_X v α ε ρ
  have hr_le_r0 : rSafe ≤ surrogateRadius α ε := safeRadius_le_surrogateRadius P_X v hα hε0 hρ1
  have hr_sq : rSafe ^ 2 = safeRadiusSq P_X v α ε ρ := safeRadius_sq P_X v hα hε0 hρ1
  have hpostX (u : Fin 2) : M.posteriorX A u = binaryDirPosteriorX P_X v rSafe u :=
    binaryDirPosteriorMixture_posteriorX hPY.1 hA hAPY hAdet hv.2.1 rSafe _ u
  have hfeas : IsAlphaLiftFeasible P_X A α ε M := by
    rw [isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M]
    intro u; refine ⟨M.q_prob u, ?_⟩
    change alphaLiftPow (M.posteriorX A u) P_X α ≤ Real.exp (α * ε)
    have hP_prob : IsProbDist (M.posteriorX A u) := M.isProbDist_posteriorX hA u
    rw [hpostX u] at hP_prob ⊢
    have h_rad : perturbationRadius P_X (binaryDirPosteriorX P_X v rSafe u) = rSafe :=
      perturbationRadius_binaryDirPosteriorX hPX hv.1 hr_nn u
    have h_inf_δ0 : ‖likelihoodPerturbationH P_X (binaryDirPosteriorX P_X v rSafe u)‖ ≤
        deltaZero P_X v α ε :=
      (norm_likelihoodPerturbationH_binaryDirPosteriorX_le hPX v rSafe u).trans
        (by rw [abs_of_nonneg hr_nn, mul_comm]; exact
          mul_le_mul_of_nonneg_left hr_le_r0 (kappaStar_nonneg P_X v))
    have ⟨heq, hrem⟩ := lem_uniform_remainder hPX hP_prob α hρ1 (h_inf_δ0.trans hstep1.2.2.1)
    have hdenom_pos : 0 < quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε :=
      add_pos_of_pos_of_nonneg (quadCoeffA_pos hα)
        (mul_nonneg (taylorCoeffK_nonneg α hρ1) (deltaZero_nonneg P_X v α ε))
    have h1 : taylorCoeffK α ρ *
        ‖likelihoodPerturbationH P_X (binaryDirPosteriorX P_X v rSafe u)‖ * rSafe ^ 2 ≤
        taylorCoeffK α ρ * deltaZero P_X v α ε * rSafe ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_inf_δ0 (taylorCoeffK_nonneg α hρ1)) (sq_nonneg _)
    have h2 : alphaLiftPow (binaryDirPosteriorX P_X v rSafe u) P_X α ≤
        1 + (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε) * rSafe ^ 2 := by
      rw [heq, h_rad]; linarith [(abs_le.mp (h_rad ▸ hrem)).2]
    exact h2.trans_eq (by
      rw [hr_sq, safeRadiusSq, mul_div_cancel₀ _ hdenom_pos.ne']
      change 1 + (Real.exp (α * ε) - 1) = Real.exp (α * ε); ring)
  exact ⟨hpostX, M.isColumnStochastic_bayesChannel hPY, hfeas, by
    dsimp [M, binarySafeMechanism]; rw [chiSqInfo_binaryDirPosteriorMixture hPY hA hAdet hv, hr_sq]⟩

/-- Any feasible binary posterior mixture on `Fin 2` yields a lower bound on
$V_{\chi^2}(\epsilon, \alpha)$ via `chiSqInfo_le_optimalChiSqUtility`. -/
theorem binaryPosteriorMixture_le_optimalChiSqUtility [DecidableEq K] {P_X P_Y : K → ℝ}
    (_hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (_hA : IsColumnStochastic A) (_hAdet : IsUnit A.det) {v : K → ℝ}
    (_hv_norm : ‖WithLp.toLp 2 v‖ = 1)
    (_hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {α ε : ℝ}
    (M : PosteriorMixture K (Fin 2) P_Y) (hM : IsAlphaLiftFeasible P_X A α ε M) :
    chiSqInfo P_Y M.p M.q ≤ optimalChiSqUtility P_X P_Y A ε α :=
  chiSqInfo_le_optimalChiSqUtility hPY M hM

/-- **Theorem 1, Step 3 (Achievable lower bound in `\eqref{sandwich}`)**. -/
theorem thm_feasible_lower_bound [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
      (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε) ≤
        optimalChiSqUtility P_X P_Y A ε α := by
  have ⟨_, _, hfeas, hutil⟩ :=
    thm_feasible_channel_valid_and_private hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε
  have hle := chiSqInfo_le_optimalChiSqUtility hPY _ hfeas
  rwa [hutil, safeRadiusSq, div_mul_eq_mul_div] at hle

/-- **Theorem 1, Step 4 (Lift–Rényi bound `\eqref{renyi-from-lift-proof}` and uniform $\ell_\infty$
likelihood-ratio bound $\|h_u\|_\infty \le \bar\delta_\epsilon$)**. -/
theorem feasible_likelihoodPerturbationH_le_deltaBar [Nonempty K] {P_X P : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) {α ε : ℝ} (hα : 1 < α) (_hε0 : 0 ≤ ε)
    (hL : alphaLift P P_X α ≤ Real.exp ε) : renyiDivVec α P P_X ≤ α * ε / (α - 1) ∧
      (∀ x, |likelihoodPerturbationH P_X P x| ≤ deltaBar P_X α ε) ∧
      ‖likelihoodPerturbationH P_X P‖ ≤ deltaBar P_X α ε := by
  classical
  have hrenyi := (alphaLift_le_exp_iff_renyiDivVec_le hP hPX hα ε).mp hL
  have hpmin_pos : 0 < minPriorX P_X := minPriorX_pos hPX
  have h_pt (x : K) : |likelihoodPerturbationH P_X P x| ≤ deltaBar P_X α ε := by
    rw [deltaBar]; split_ifs with hα2
    · have hD2 := (renyiDivVec_mono hP hPX one_lt_two hα2).trans hrenyi
      rw [renyiDivVec_two_eq_log_one_add_chiSqVec hP hPX,
        ← perturbationRadius_sq_eq_chiSqVec hPX P] at hD2
      have hexp := (Real.log_le_iff_le_exp
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mp hD2
      have hterm : (likelihoodPerturbationH P_X P x) ^ 2 * minPriorX P_X ≤
          Real.exp (α * ε / (α - 1)) - 1 := by
        have h1 : (likelihoodPerturbationH P_X P x) ^ 2 * minPriorX P_X ≤
            P_X x * (likelihoodPerturbationH P_X P x) ^ 2 := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (minPriorX_le P_X x) (sq_nonneg _)
        have h2 := Finset.single_le_sum (fun x' _ ↦ mul_nonneg (hPX.nonneg x')
          (sq_nonneg (likelihoodPerturbationH P_X P x'))) (Finset.mem_univ x)
        rw [← perturbationRadius_sq_eq_weighted_sq hPX P] at h2; linarith
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_div_iff₀ hpmin_pos).mpr hterm)
    · have hkl := (klDivVec_le_renyiDivVec hP hPX hα).trans hrenyi
      have hl1_sq : (∑ x', |P x' - P_X x'|) ^ 2 ≤ 2 * α * ε / (α - 1) :=
        (sq_l1_sub_le_two_mul_klDivVec hP hPX).trans
          ((mul_le_mul_of_nonneg_left hkl zero_le_two).trans_eq (by ring))
      have hl1 : ∑ x', |P x' - P_X x'| ≤ √(2 * α * ε / (α - 1)) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun x' _ ↦ abs_nonneg (P x' - P_X x'))]
        exact Real.sqrt_le_sqrt hl1_sq
      have hx_le := (Finset.single_le_sum (fun x' _ ↦ abs_nonneg (P x' - P_X x'))
        (Finset.mem_univ x)).trans hl1
      have h_hx : |likelihoodPerturbationH P_X P x| = |P x - P_X x| / P_X x := by
        rw [likelihoodPerturbationH_apply,
          show P x / P_X x - 1 = (P x - P_X x) / P_X x by field_simp [hPX.ne_zero x],
          abs_div, abs_of_pos (hPX.pos x)]
      rw [h_hx, inv_mul_eq_div]
      exact div_le_div₀ (Real.sqrt_nonneg _) hx_le hpmin_pos (minPriorX_le P_X x)
  refine ⟨hrenyi, h_pt, (pi_norm_le_iff_of_nonneg (deltaBar_nonneg hPX α ε)).mpr fun x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using h_pt x

/-- **Theorem 1, Step 4 (Outer radius bound `\eqref{exact-radius-outer}`)**. -/
theorem feasible_perturbationRadius_sq_le [DecidableEq K] [Nonempty K] {P_X P : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ1 : ρ < 1) (hrem_range : deltaBar P_X α ε ≤ cRho α ρ) (hL : alphaLift P P_X α ≤ Real.exp ε) :
    perturbationRadius P_X P ^ 2 ≤
      liftBudgetB α ε / (quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε) := by
  have ⟨hδ_ρ, hKδ⟩ := (deltaBar_le_cRho_iff P_X hα hρ1).mp hrem_range
  have hdenom_pos : 0 < quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε := by
    linarith [quadCoeffA_pos hα]
  have ⟨_, _, h_inf_δ⟩ := feasible_likelihoodPerturbationH_le_deltaBar hPX hP hα hε0 hL
  have ⟨heq, hrem⟩ := lem_uniform_remainder hPX hP α hρ1 (h_inf_δ.trans hδ_ρ)
  have hpow_le : alphaLiftPow P P_X α ≤ Real.exp (α * ε) := by
    rw [← alphaLift_rpow_eq_alphaLiftPow hP hPX hα, mul_comm α ε, Real.exp_mul]
    exact Real.rpow_le_rpow (alphaLift_pos hP hPX hα).le hL (zero_lt_one.trans hα).le
  rw [le_div_iff₀ hdenom_pos]
  have h1 : taylorCoeffK α ρ * ‖likelihoodPerturbationH P_X P‖ * perturbationRadius P_X P ^ 2 ≤
      taylorCoeffK α ρ * deltaBar P_X α ε * perturbationRadius P_X P ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_inf_δ (taylorCoeffK_nonneg α hρ1)) (sq_nonneg _)
  have hb : liftBudgetB α ε = Real.exp (α * ε) - 1 := rfl
  linarith [heq, (abs_le.mp hrem).1]

/-- **Theorem 1, Step 4 (Outer upper bound in `\eqref{sandwich}`)**. -/
theorem thm_feasible_upper_bound [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) : optimalChiSqUtility P_X P_Y A ε α ≤
      liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
        (quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε) := by
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv_norm hα hε0 hρ0 hρ1 hε
  refine csSup_le (nonempty_feasibleUtilitySet hPX hPY hAPY α hε0) ?_
  rintro val ⟨μ, ⟨hprob, hμq, _hbary⟩, rfl⟩
  refine lawChiSqUtility_le_of_ae hprob (hμq.mono fun _ h ↦ h.1)
    (hμq.mono fun q ⟨hq, hq_lift⟩ ↦ ?_)
  have hrad := feasible_perturbationRadius_sq_le hPX (hA.isProbDist_mulVec hq)
    hα hε0 hρ1 hstep1.2.2.2.1 hq_lift
  rw [lem_coordinates_utility hPX hPY hAPY hAdet q, ← div_mul_eq_mul_div]
  have hW := pow_le_pow_left₀ (norm_nonneg _)
    (norm_whitenedInverseW_mulVec_le P_X P_Y A
      (WithLp.toLp 2 (perturbationZ P_X (A *ᵥ q)))) 2
  rw [mul_pow, mul_comm (maxSingularValueW P_X P_Y A ^ 2)] at hW
  exact hW.trans (mul_le_mul_of_nonneg_right hrad (sq_nonneg _))
/-- **Theorem 1, Eq. `\eqref{sandwich}` (Two-sided sandwich bound on $V_{\chi^2}$)**. -/
theorem thm_feasible_sandwich [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
        (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε) ≤
      optimalChiSqUtility P_X P_Y A ε α ∧
    optimalChiSqUtility P_X P_Y A ε α ≤ liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
        (quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε) :=
  ⟨thm_feasible_lower_bound hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε,
    thm_feasible_upper_bound hPX hPY hA hAPY hAdet hv.1 hα hε0 hρ0 hρ1 hε⟩
private lemma surrogateValue_gap_identities [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {α : ℝ} (ε : ℝ) {ρ : ℝ} (hα : 1 < α) (hρ1 : ρ < 1)
    (hhigh_pos : 0 < quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε) :
    surrogateValue P_X P_Y A ε α - liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
          (quadCoeffA α + taylorCoeffK α ρ * deltaZero P_X v α ε) =
      liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 * gapFactorMinus P_X v α ε ρ ∧
    liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 /
          (quadCoeffA α - taylorCoeffK α ρ * deltaBar P_X α ε) - surrogateValue P_X P_Y A ε α =
      liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 * gapFactorPlus P_X α ε ρ := by
  have hA_ne := (quadCoeffA_pos hα).ne'; have hhigh_ne := hhigh_pos.ne'
  have hlow_ne := (add_pos_of_pos_of_nonneg (quadCoeffA_pos hα)
    (mul_nonneg (taylorCoeffK_nonneg α hρ1) (deltaZero_nonneg P_X v α ε))).ne'
  have hV0_def : surrogateValue P_X P_Y A ε α =
      liftBudgetB α ε / quadCoeffA α * maxSingularValueW P_X P_Y A ^ 2 := rfl
  rw [hV0_def]
  exact ⟨by dsimp [gapFactorMinus]; field_simp; ring, by dsimp [gapFactorPlus]; field_simp; ring⟩
/-- **Theorem 1, Step 5, Eq. `\eqref{gap}` (Surrogate approximation gap bound)**. -/
theorem thm_feasible_gap [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| ≤
      liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 *
        max (gapFactorMinus P_X v α ε ρ) (gapFactorPlus P_X α ε ρ) := by
  have ⟨hlow, hhigh⟩ := thm_feasible_sandwich hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv.1 hα hε0 hρ0 hρ1 hε
  have ⟨hid_low, hid_high⟩ := surrogateValue_gap_identities P_X P_Y A v ε hα hρ1
    (by linarith [quadCoeffA_pos hα, hstep1.2.2.2.2.2.2])
  have hB_nn := mul_nonneg (liftBudgetB_nonneg (zero_lt_one.trans hα).le hε0)
    (sq_nonneg (maxSingularValueW P_X P_Y A))
  rw [abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (le_max_left (gapFactorMinus P_X v α ε ρ)
    (gapFactorPlus P_X α ε ρ)) hB_nn],
    by linarith [mul_le_mul_of_nonneg_left (le_max_right (gapFactorMinus P_X v α ε ρ)
    (gapFactorPlus P_X α ε ρ)) hB_nn]⟩
/-- **Theorem 1, Step 5, Eq. `\eqref{mechanism-gap}` (Suboptimality of the binary mechanism)**. -/
theorem thm_feasible_mechanism_suboptimality [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε ρ : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
    let M := binarySafeMechanism hPX hPY hA hAdet hv hα hε0 hρ0 hρ1 hε
    0 ≤ optimalChiSqUtility P_X P_Y A ε α - chiSqInfo P_Y M.p M.q ∧
      optimalChiSqUtility P_X P_Y A ε α - chiSqInfo P_Y M.p M.q ≤
        liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 *
          (gapFactorMinus P_X v α ε ρ + gapFactorPlus P_X α ε ρ) := by
  intro M
  have ⟨_, _, _, hutil⟩ :=
    thm_feasible_channel_valid_and_private hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε
  have ⟨hlow, hhigh⟩ := thm_feasible_sandwich hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv.1 hα hε0 hρ0 hρ1 hε
  have ⟨hid_low, hid_high⟩ := surrogateValue_gap_identities P_X P_Y A v ε hα hρ1
    (by linarith [quadCoeffA_pos hα, hstep1.2.2.2.2.2.2])
  rw [hutil, safeRadiusSq, div_mul_eq_mul_div]; exact ⟨by linarith, by linarith⟩
private lemma exp_sub_one_le_exp_mul {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t - 1 ≤ Real.exp T * t := by
  have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  calc Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp t * t := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    _ ≤ Real.exp T * t := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) ht0
private lemma div_le_two_mul_div_sq {K_val δ c D A_val ε : ℝ} (hK : 0 ≤ K_val) (hc : 0 ≤ c)
    (hA : 0 < A_val) (hδ : δ ≤ c * √ε) (hD : A_val ^ 2 / 2 ≤ D) :
    K_val * δ / D ≤ (2 * K_val * c / A_val ^ 2) * √ε := by
  have h1 : K_val * δ ≤ K_val * (c * √ε) := mul_le_mul_of_nonneg_left hδ hK
  have h2 : 0 ≤ K_val * (c * √ε) := mul_nonneg hK (mul_nonneg hc (Real.sqrt_nonneg _))
  exact (div_le_div₀ h2 h1 (div_pos (sq_pos_of_pos hA) zero_lt_two) hD).trans_eq
    (by rw [div_div_eq_mul_div]; ring)
/-- **Theorem 1, Step 5 (Asymptotic gap orders $O(\epsilon^{3/2})$ and $O(\sqrt{\epsilon})$)**. -/
theorem thm_feasible_asymptotic_orders [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ρ : ℝ}
    (hα : 1 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ epsilonMax P_X P_Y A v α ρ →
      |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| ≤ C * ε ^ ((3 : ℝ) / 2) ∧
      |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| /
        surrogateValue P_X P_Y A ε α ≤ C * √ε := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hA_pos : 0 < quadCoeffA α := quadCoeffA_pos hα; have hpmin := minPriorX_pos hPX
  let εM := epsilonMax P_X P_Y A v α ρ; let c_b := Real.exp (α * εM) * α
  let c_δ0 := kappaStar P_X v * √(c_b / quadCoeffA α)
  let c_δbar := max √(Real.exp (α * εM / (α - 1)) * (α / (α - 1)) / minPriorX P_X)
    ((minPriorX P_X)⁻¹ * √(2 * α / (α - 1)))
  let c_G := 2 * taylorCoeffK α ρ * max c_δ0 c_δbar / quadCoeffA α ^ 2
  let C := 1 + max (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) (quadCoeffA α * c_G)
  have hc_b_pos : 0 < c_b := mul_pos (Real.exp_pos _) hα0
  have hc_δ0_nn : 0 ≤ c_δ0 := mul_nonneg (kappaStar_nonneg P_X v) (Real.sqrt_nonneg _)
  have hc_G_nn : 0 ≤ c_G := div_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (taylorCoeffK_nonneg α hρ1)) (le_max_of_le_left hc_δ0_nn)) (sq_nonneg _)
  refine ⟨C, add_pos_of_pos_of_nonneg zero_lt_one
    (le_max_of_le_right (mul_nonneg hA_pos.le hc_G_nn)), fun ε hε_pos hε_le ↦ ?_⟩
  have hb_le : liftBudgetB α ε ≤ c_b * ε := (exp_sub_one_le_exp_mul (mul_nonneg hα0.le hε_pos.le)
      (mul_le_mul_of_nonneg_left hε_le hα0.le)).trans_eq (by dsimp [c_b]; ring)
  have hδ0_le : deltaZero P_X v α ε ≤ max c_δ0 c_δbar * √ε := by
    have hr0_def : surrogateRadius α ε = √(liftBudgetB α ε / quadCoeffA α) := rfl
    have hr0_le : surrogateRadius α ε ≤ √(c_b / quadCoeffA α) * √ε := by
      rw [hr0_def, ← Real.sqrt_mul (div_nonneg hc_b_pos.le hA_pos.le), div_mul_eq_mul_div]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hb_le hA_pos.le)
    exact ((mul_le_mul_of_nonneg_left hr0_le (kappaStar_nonneg P_X v)).trans_eq
      (by dsimp [c_δ0]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left c_δ0 c_δbar) (Real.sqrt_nonneg _))
  have hδbar_le : deltaBar P_X α ε ≤ max c_δ0 c_δbar * √ε := by
    refine (?_ : deltaBar P_X α ε ≤ c_δbar * √ε).trans
      (mul_le_mul_of_nonneg_right (le_max_right c_δ0 c_δbar) (Real.sqrt_nonneg _))
    dsimp [deltaBar]; split_ifs with hα2
    · have hexp_le : Real.exp (α * ε / (α - 1)) - 1 ≤
          Real.exp (α * εM / (α - 1)) * (α / (α - 1)) * ε := (exp_sub_one_le_exp_mul (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le hα0.le) hα1.le)).trans_eq
          (by ring)
      have hdiv : (Real.exp (α * ε / (α - 1)) - 1) / minPriorX P_X ≤
          Real.exp (α * εM / (α - 1)) * (α / (α - 1)) / minPriorX P_X * ε := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hexp_le hpmin.le
      exact ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by positivity) ε)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · rw [show 2 * α * ε / (α - 1) = (2 * α / (α - 1)) * ε by ring,
        Real.sqrt_mul (by positivity) ε, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv.1 hα hε_pos.le hρ0.le hρ1 hε_le
  have hK_nn := taylorCoeffK_nonneg α hρ1
  have hG_max : max (gapFactorMinus P_X v α ε ρ) (gapFactorPlus P_X α ε ρ) ≤ c_G * √ε := by
    refine max_le (div_le_two_mul_div_sq hK_nn (le_max_of_le_left hc_δ0_nn) hA_pos hδ0_le ?_)
      (div_le_two_mul_div_sq hK_nn (le_max_of_le_left hc_δ0_nn) hA_pos hδbar_le ?_)
    · have h0 := mul_nonneg hA_pos.le (mul_nonneg hK_nn (deltaZero_nonneg P_X v α ε))
      have hsq : 0 ≤ quadCoeffA α ^ 2 := sq_nonneg _; linarith
    · rw [show quadCoeffA α ^ 2 / 2 = quadCoeffA α * (quadCoeffA α / 2) by ring]
      exact mul_le_mul_of_nonneg_left hstep1.2.2.2.2.2.2 hA_pos.le
  have hgap := thm_feasible_gap hPX hPY hA hAPY hAdet hv hα hε_pos.le hρ0.le hρ1 hε_le
  have hε_rpow : ε * √ε = ε ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hε_pos,
      Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hG_minus_nn : 0 ≤ gapFactorMinus P_X v α ε ρ :=
      div_nonneg (mul_nonneg hK_nn (deltaZero_nonneg P_X v α ε)) (mul_nonneg hA_pos.le
          (add_nonneg hA_pos.le (mul_nonneg hK_nn (deltaZero_nonneg P_X v α ε))))
    have h1 := (hgap.trans (mul_le_mul (mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)) hG_max
      (le_max_of_le_left hG_minus_nn)
      (mul_nonneg (mul_nonneg hc_b_pos.le hε_pos.le) (sq_nonneg _)))).trans_eq
      (by rw [← hε_rpow]; ring : (c_b * ε) * maxSingularValueW P_X P_Y A ^ 2 * (c_G * √ε) =
        (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) * ε ^ ((3 : ℝ) / 2))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε_pos.le _))
    dsimp [C]; linarith [le_max_left (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G)
      (quadCoeffA α * c_G)]
  · have hσ := zero_lt_one.trans_le (one_le_maxSingularValueW hPX hPY hA hAPY hAdet)
    have hV0_pos := mul_pos (surrogateRadiusSq_pos hα hε_pos) (sq_pos_of_pos hσ)
    have hb_ne := (liftBudgetB_pos hα0 hε_pos).ne'; have hσ_ne := (sq_pos_of_pos hσ).ne'
    have hV0_def : surrogateValue P_X P_Y A ε α =
        liftBudgetB α ε / quadCoeffA α * maxSingularValueW P_X P_Y A ^ 2 := rfl
    have h1 := (div_le_div_of_nonneg_right hgap hV0_pos.le).trans_eq
      (by rw [hV0_def]; field_simp [hb_ne, hσ_ne, hA_pos.ne'] :
        liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 *
          max (gapFactorMinus P_X v α ε ρ) (gapFactorPlus P_X α ε ρ) /
            surrogateValue P_X P_Y A ε α =
          quadCoeffA α * max (gapFactorMinus P_X v α ε ρ) (gapFactorPlus P_X α ε ρ))
    refine (h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG_max hA_pos.le)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp [C]; linarith [le_max_right (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G)
      (quadCoeffA α * c_G)]

end Theorem1FeasibleAndGap

/-! ### 3. Invertible-model mutual-information comparison (`main.tex:186–187`) -/

section InvertibleMIComparison

variable {K : Type*} [Fintype K]

/-- **Invertible-model likelihood-ratio coordinate identity (`main.tex:186–187`)**:
for $q \in \mathbb{R}^K$ and invertible $P_{X|Y} = A$ with $A P_Y = P_X$, the $Y$-posterior
likelihood-ratio perturbation $g_u(y) = q(y)/P_Y(y) - 1$ satisfies
$g_u = D_Y^{-1} P_{X|Y}^{-1} D_X h_u$, where $h_u(x) = (A q)(x)/P_X(x) - 1$. -/
theorem invertible_posteriorRatioSubOne_eq [DecidableEq K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) (q : K → ℝ) :
    (fun y ↦ q y / P_Y y - 1) =
      (diagDist P_Y)⁻¹ *ᵥ
        (A⁻¹ *ᵥ (diagDist P_X *ᵥ likelihoodPerturbationH P_X (A *ᵥ q))) := by
  have hDX : diagDist P_X *ᵥ likelihoodPerturbationH P_X (A *ᵥ q) = A *ᵥ (q - P_Y) := by
    ext x
    rw [diagDist_mulVec, likelihoodPerturbationH_apply, mul_sub,
      mul_div_cancel₀ _ (hPX.ne_zero x), mul_one, Matrix.mulVec_sub, Pi.sub_apply, hAPY]
  have hAinv : A⁻¹ *ᵥ (A *ᵥ (q - P_Y)) = q - P_Y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec]
  have hDY_inv : (diagDist P_Y)⁻¹ = Matrix.diagonal (fun y ↦ (P_Y y)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    have hmul :
        ((Matrix.diagonal (fun y ↦ (P_Y y)⁻¹) * diagDist P_Y) *ᵥ
          (Pi.single j (1 : ℝ) : K → ℝ)) i = (Pi.single j (1 : ℝ) : K → ℝ) i := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, diagDist_mulVec,
        inv_mul_cancel_left₀ (hPY.ne_zero i)]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, Matrix.one_apply] using hmul
  rw [hDX, hAinv, hDY_inv]
  ext y
  rw [Matrix.mulVec_diagonal, Pi.sub_apply]
  field_simp [hPY.ne_zero y]

/-- **Invertible-model uniform likelihood-ratio bound (`main.tex:187`)**:
$|q(y)/P_Y(y) - 1| \le \frac{\sigma_{\max}(W)}{\sqrt{\min_y P_Y(y)}} \|h_u\|_\infty$ for
$h_u = \mathrm{likelihoodPerturbationH}\,P_X\,(A q)$. -/
theorem abs_posteriorRatioSubOne_le [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) (q : K → ℝ) (y : K) :
    |q y / P_Y y - 1| ≤
      (maxSingularValueW P_X P_Y A / √(minPriorX P_Y)) *
        ‖likelihoodPerturbationH P_X (A *ᵥ q)‖ := by
  let h := likelihoodPerturbationH P_X (A *ᵥ q)
  let Z := perturbationZ P_X (A *ᵥ q)
  let w : EuclideanSpace ℝ K := (whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 Z)
  have hcoord : q y / P_Y y - 1 = (√(P_Y y))⁻¹ * w.ofLp y := by
    have hw_eq : w.ofLp y = (√(P_Y y))⁻¹ * (q y - P_Y y) := by
      change (whitenedInverseW P_X P_Y A *ᵥ Z) y = _
      rw [← diagInvSqrt_mulVec_posteriorDirD]
      dsimp [posteriorDirD]
      rw [← lem_coordinates_posterior_inverse hPX hAPY hAdet q, diagInvSqrt_mulVec, Pi.sub_apply]
    have hsqrt_sq : √(P_Y y) * √(P_Y y) = P_Y y := Real.mul_self_sqrt (hPY.nonneg y)
    calc q y / P_Y y - 1 = (P_Y y)⁻¹ * (q y - P_Y y) := by field_simp [hPY.ne_zero y]
      _ = (√(P_Y y) * √(P_Y y))⁻¹ * (q y - P_Y y) := by rw [hsqrt_sq]
      _ = (√(P_Y y))⁻¹ * ((√(P_Y y))⁻¹ * (q y - P_Y y)) := by rw [mul_inv, mul_assoc]
      _ = (√(P_Y y))⁻¹ * w.ofLp y := by rw [hw_eq]
  have hZ_norm : ‖WithLp.toLp 2 Z‖ ≤ ‖h‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change perturbationRadius P_X (A *ᵥ q) ^ 2 ≤ ‖h‖ ^ 2
    rw [perturbationRadius_sq_eq_weighted_sq hPX (A *ᵥ q)]
    calc ∑ x, P_X x * (h x) ^ 2
        ≤ ∑ x, P_X x * ‖h‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hPX.nonneg x)
            rw [← sq_abs (h x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm h x) 2
      _ = ‖h‖ ^ 2 := by rw [← Finset.sum_mul, hPX.sum_eq_one, one_mul]
  have hw_le : |w.ofLp y| ≤ maxSingularValueW P_X P_Y A * ‖h‖ := by
    have hpt : |w.ofLp y| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w y
    exact hpt.trans ((norm_whitenedInverseW_mulVec_le P_X P_Y A (WithLp.toLp 2 Z)).trans
      (mul_le_mul_of_nonneg_left hZ_norm (maxSingularValueW_nonneg P_X P_Y A)))
  have hmin_pos : 0 < √(minPriorX P_Y) := Real.sqrt_pos.mpr (minPriorX_pos hPY)
  have hmin_le : √(minPriorX P_Y) ≤ √(P_Y y) := Real.sqrt_le_sqrt (minPriorX_le P_Y y)
  rw [hcoord, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
  calc |w.ofLp y| / √(P_Y y)
      ≤ (maxSingularValueW P_X P_Y A * ‖h‖) / √(minPriorX P_Y) :=
        div_le_div₀ (mul_nonneg (maxSingularValueW_nonneg P_X P_Y A) (norm_nonneg _)) hw_le
          hmin_pos hmin_le
    _ = (maxSingularValueW P_X P_Y A / √(minPriorX P_Y)) * ‖h‖ := by ring

private lemma epsilonMax_pos_of_pos [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ρ : ℝ}
    (hα : 1 < α) (hρ0 : 0 < ρ) :
    0 < epsilonMax P_X P_Y A v α ρ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hA_pos := quadCoeffA_pos hα
  have hpmin := minPriorX_pos hPX
  have hm_pos : 0 < mRho P_X P_Y A v ρ :=
    lt_min (div_pos hρ0 (kappaStar_pos hPX hv_norm)) (radiusYStar_pos hPX hPY hAdet hv_norm)
  have hc_pos : 0 < cRho α ρ := by
    change 0 < if 0 < taylorCoeffK α ρ then min ρ (quadCoeffA α / (2 * taylorCoeffK α ρ)) else ρ
    split_ifs with hK
    · exact lt_min hρ0 (div_pos hA_pos (mul_pos zero_lt_two hK))
    · exact hρ0
  have hdir_pos : 0 < epsilonDir P_X P_Y A v α ρ :=
    mul_pos (inv_pos.mpr hα0)
      (Real.log_pos (lt_add_of_pos_right 1 (mul_pos hA_pos (sq_pos_of_pos hm_pos))))
  have hrem_pos : 0 < epsilonRem P_X α ρ := by
    change 0 < if 2 ≤ α then ((α - 1) / α) * Real.log (1 + minPriorX P_X * cRho α ρ ^ 2)
      else (α - 1) * minPriorX P_X ^ 2 * cRho α ρ ^ 2 / (2 * α)
    split_ifs with hα2
    · exact mul_pos (div_pos hα1 hα0)
        (Real.log_pos (lt_add_of_pos_right 1 (mul_pos hpmin (sq_pos_of_pos hc_pos))))
    · positivity
  exact lt_min hdir_pos hrem_pos

private lemma deltaBar_le_const_mul_sqrt [Nonempty K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {α ε εM : ℝ} (hα : 1 < α) (_hε0 : 0 ≤ ε)
    (hεM : ε ≤ εM) :
    deltaBar P_X α ε ≤
      max √(Real.exp (α * εM / (α - 1)) * (α / (α - 1)) / minPriorX P_X)
        ((minPriorX P_X)⁻¹ * √(2 * α / (α - 1))) * √ε := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpmin : 0 < minPriorX P_X := minPriorX_pos hPX
  dsimp [deltaBar]
  split_ifs with hα2
  · have hexp_le : Real.exp (α * ε / (α - 1)) - 1 ≤
        Real.exp (α * εM / (α - 1)) * (α / (α - 1)) * ε :=
      (exp_sub_one_le_exp_mul (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hεM hα0.le) hα1.le)).trans_eq
        (by ring)
    have hdiv : (Real.exp (α * ε / (α - 1)) - 1) / minPriorX P_X ≤
        Real.exp (α * εM / (α - 1)) * (α / (α - 1)) / minPriorX P_X * ε := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hexp_le hpmin.le
    exact ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by positivity) ε)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · rw [show 2 * α * ε / (α - 1) = (2 * α / (α - 1)) * ε by ring,
      Real.sqrt_mul (by positivity) ε, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- **Asymptotic mutual-information comparison in the invertible model (`main.tex:186–187`,
Eq. `\eqref{mi-comparison}`)**: for any invertible system `(P_X, P_Y, A)` with `1 < α`,
`0 < ρ < 1`, and unit centered dominant singular vector `v`, there exist `C_δ > 0`, `C_mi > 0`,
and `0 < ε₀ ≤ epsilonMax P_X P_Y A v α ρ` such that for every `0 ≤ ε ≤ ε₀` and every `α`-lift
feasible finite mechanism `M : PosteriorMixture K U P_Y`, taking `δ = C_δ * √ε < 1`, we have
`|M.q u y / P_Y y - 1| ≤ δ` and
`|I(Y; U) - ½ χ²(Y; U)| ≤ δ / (6 (1 - δ)²) χ²(Y; U) ≤ C_mi √ε χ²(Y; U)`. -/
theorem thm_feasible_mi_comparison_asymptotic [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ρ : ℝ}
    (hα : 1 < α) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    ∃ C_δ > 0, ∃ C_mi > 0, ∃ ε₀ > 0, ε₀ ≤ epsilonMax P_X P_Y A v α ρ ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
        let δ := C_δ * √ε
        δ < 1 ∧
        ∀ {U : Type*} [Fintype U] (M : PosteriorMixture K U P_Y),
          IsAlphaLiftFeasible P_X A α ε M →
            (∀ u y, |M.q u y / P_Y y - 1| ≤ δ) ∧
            |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q| ≤
              δ / (6 * (1 - δ) ^ 2) * chiSqInfo P_Y M.p M.q ∧
            |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q| ≤
              C_mi * √ε * chiSqInfo P_Y M.p M.q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpminX : 0 < minPriorX P_X := minPriorX_pos hPX
  have hpminY : 0 < minPriorX P_Y := minPriorX_pos hPY
  let εM := epsilonMax P_X P_Y A v α ρ
  have hεM_pos : 0 < εM := epsilonMax_pos_of_pos hPX hPY hAdet hv.1 hα hρ0
  let c_δbar := max √(Real.exp (α * εM / (α - 1)) * (α / (α - 1)) / minPriorX P_X)
    ((minPriorX P_X)⁻¹ * √(2 * α / (α - 1)))
  have hc_δbar_pos : 0 < c_δbar := by
    refine lt_of_lt_of_le (Real.sqrt_pos.mpr ?_) (le_max_left _ _)
    exact div_pos (mul_pos (Real.exp_pos _) (div_pos hα0 hα1)) hpminX
  let C_W := maxSingularValueW P_X P_Y A / √(minPriorX P_Y)
  have hσ_pos : 0 < maxSingularValueW P_X P_Y A :=
    zero_lt_one.trans_le (one_le_maxSingularValueW hPX hPY hA hAPY hAdet)
  have hCW_pos : 0 < C_W := div_pos hσ_pos (Real.sqrt_pos.mpr hpminY)
  let C_δ := C_W * c_δbar
  have hCδ_pos : 0 < C_δ := mul_pos hCW_pos hc_δbar_pos
  let C_mi := (2 / 3 : ℝ) * C_δ
  have hCmi_pos : 0 < C_mi := mul_pos (by norm_num) hCδ_pos
  let ε₀ := min εM (1 / (4 * C_δ ^ 2))
  have hε₀_pos : 0 < ε₀ := lt_min hεM_pos (by positivity)
  refine ⟨C_δ, hCδ_pos, C_mi, hCmi_pos, ε₀, hε₀_pos, min_le_left _ _, fun {ε} hε0 hε ↦ ?_⟩
  have hε_le_εM : ε ≤ εM := hε.trans (min_le_left _ _)
  have hε_le_inv : ε ≤ 1 / (4 * C_δ ^ 2) := hε.trans (min_le_right _ _)
  have hδ_le_half : C_δ * √ε ≤ 1 / 2 := by
    have hsqrt_le : √ε ≤ 1 / (2 * C_δ) := by
      have hsq : 1 / (4 * C_δ ^ 2) = (1 / (2 * C_δ)) ^ 2 := by field_simp [hCδ_pos.ne']; ring
      rw [hsq] at hε_le_inv
      exact (Real.sqrt_le_sqrt hε_le_inv).trans_eq (Real.sqrt_sq (by positivity))
    calc C_δ * √ε ≤ C_δ * (1 / (2 * C_δ)) := mul_le_mul_of_nonneg_left hsqrt_le hCδ_pos.le
      _ = 1 / 2 := by field_simp [hCδ_pos.ne']
  have hδ_lt_one : C_δ * √ε < 1 := hδ_le_half.trans_lt (by norm_num)
  refine ⟨hδ_lt_one, fun {U} _ M hM ↦ ?_⟩
  have hg : ∀ u y, |M.q u y / P_Y y - 1| ≤ C_δ * √ε := fun u y ↦ by
    have h_inf :=
      (feasible_likelihoodPerturbationH_le_deltaBar hPX (M.isProbDist_posteriorX hA u) hα hε0
        (hM u)).2.2
    have h_δbar := deltaBar_le_const_mul_sqrt hPX hα hε0 hε_le_εM
    have h_pt := abs_posteriorRatioSubOne_le hPX hPY hAPY hAdet (M.q u) y
    calc |M.q u y / P_Y y - 1|
        ≤ C_W * ‖likelihoodPerturbationH P_X (A *ᵥ M.q u)‖ := h_pt
      _ ≤ C_W * deltaBar P_X α ε := mul_le_mul_of_nonneg_left h_inf hCW_pos.le
      _ ≤ C_W * (c_δbar * √ε) := mul_le_mul_of_nonneg_left h_δbar hCW_pos.le
      _ = C_δ * √ε := by dsimp [C_δ]; ring
  have hmi := abs_mutualInfoMix_sub_half_chiSqInfo_le hPY M hδ_lt_one hg
  have hcoeff : C_δ * √ε / (6 * (1 - C_δ * √ε) ^ 2) ≤ C_mi * √ε := by
    have h1δ_ge : (1 / 2 : ℝ) ≤ 1 - C_δ * √ε := by linarith
    have hden_ge : (3 / 2 : ℝ) ≤ 6 * (1 - C_δ * √ε) ^ 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - C_δ * √ε) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1δ_ge 2
      linarith
    have hδ_nn : 0 ≤ C_δ * √ε := mul_nonneg hCδ_pos.le (Real.sqrt_nonneg _)
    calc C_δ * √ε / (6 * (1 - C_δ * √ε) ^ 2)
        ≤ C_δ * √ε / (3 / 2 : ℝ) := div_le_div_of_nonneg_left hδ_nn (by norm_num) hden_ge
      _ = C_mi * √ε := by dsimp [C_mi]; ring
  have hchi_nn : 0 ≤ chiSqInfo P_Y M.p M.q := chiSqInfo_nonneg hPY M.p_prob M.q
  exact ⟨hg, hmi, hmi.trans (mul_le_mul_of_nonneg_right hcoeff hchi_nn)⟩

/-- **Asymptotic mutual-information comparison for `binarySafeMechanism`** (`main.tex:186–187`,
Eq. `\eqref{mi-comparison}`): the explicit safe binary mechanism of Theorem 1 satisfies
`|M.q u y / P_Y y - 1| ≤ δ = C_δ √ε < 1` and Eq. `\eqref{mi-comparison}` for all
`0 ≤ ε ≤ ε₀`. -/
theorem thm_feasible_binary_mi_comparison [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ρ : ℝ}
    (hα : 1 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C_δ > 0, ∃ C_mi > 0, ∃ ε₀ > 0, ∃ hε₀ : ε₀ ≤ epsilonMax P_X P_Y A v α ρ,
      ∀ {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ ε₀),
        let δ := C_δ * √ε
        let M := binarySafeMechanism hPX hPY hA hAdet hv hα hε0 hρ0.le hρ1 (hε.trans hε₀)
        δ < 1 ∧
        (∀ u y, |M.q u y / P_Y y - 1| ≤ δ) ∧
        |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q| ≤
          δ / (6 * (1 - δ) ^ 2) * chiSqInfo P_Y M.p M.q ∧
        |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q| ≤
          C_mi * √ε * chiSqInfo P_Y M.p M.q := by
  obtain ⟨C_δ, hCδ, C_mi, hCmi, ε₀, hε₀_pos, hε₀_le, hmain⟩ :=
    thm_feasible_mi_comparison_asymptotic hPX hPY hA hAPY hAdet hv hα hρ0 hρ1
  refine ⟨C_δ, hCδ, C_mi, hCmi, ε₀, hε₀_pos, hε₀_le, fun {ε} hε0 hε ↦ ?_⟩
  obtain ⟨hδ_lt, hfor⟩ := hmain hε0 hε
  have hfeas :=
    (thm_feasible_channel_valid_and_private hPX hPY hA hAPY hAdet hv hα hε0 hρ0.le hρ1
      (hε.trans hε₀_le)).2.2.1
  exact ⟨hδ_lt, hfor _ hfeas⟩

end InvertibleMIComparison

end Papers.arxiv_2610_13685
