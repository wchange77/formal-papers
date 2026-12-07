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

public import Papers.arxiv_2610_13685.FeasibleMechanism

/-!
# Auxiliary Radius Selection, $\alpha = 2$ Exactness, and Directional Line Search

This module formalizes Section III.A (`\label{subsec:rho}`, lines 669–794) of `arXiv:2610.13685v1`:
* **Proposition 3**: computable selection of the auxiliary radius
  $\rho_\epsilon = \max\{\delta_0(\epsilon), \bar\delta_\epsilon\}$, characterization of the
  admissible set $\mathcal{R}_\epsilon$, minimization of the gap certificate
  $E_\rho(\epsilon, \alpha)$ (`\eqref{rho-certificate}`–`\eqref{rho-best}`), and uniform
  asymptotic orders $\rho_\epsilon = O(\sqrt{\epsilon})$, eventual $\rho_\epsilon \le 1/2$, and
  $O(\epsilon^{3/2})$ / $O(\sqrt{\epsilon})$ gap orders for $\rho_\epsilon$ (`main.tex:727`).
* **Corollary 1**: exact quadratic $\alpha = 2$ lift identity
  (`\eqref{alpha2-exact}`) and closed-form optimal utility
  $V_{\chi^2}(\epsilon, 2) = (e^{2\epsilon} - 1) \sigma_{\max}^2(W)$.
* **Lemma 3**: exact directional line search $F_s(r)$, continuity and
  monotonicity on $[0, r_{\mathrm{val}}^\star]$, sublevel interval $[0, t_\epsilon]$
  (`\eqref{exact-line-search}`), channel validity and utility $t_\epsilon^2 \sigma_{\max}^2(W)$,
  comparison $r_-(\epsilon; \rho) \le t_\epsilon$, and the exact $\alpha = 3$ cubic formula with
  skewness $m_3$.

## Main declarations

* `Papers.arxiv_2610_13685.gapCertificateE`, `Papers.arxiv_2610_13685.admissibleRadii`,
  `Papers.arxiv_2610_13685.rhoEpsilon`
* `Papers.arxiv_2610_13685.mem_admissibleRadii_iff`,
  `Papers.arxiv_2610_13685.prop_rho_choice_nonempty_iff`,
  `Papers.arxiv_2610_13685.prop_rho_choice_mem_and_min`,
  `Papers.arxiv_2610_13685.rhoEpsilon_asymptotic_and_admissible`,
  `Papers.arxiv_2610_13685.prop_rho_choice_asymptotic_orders`
* `Papers.arxiv_2610_13685.cor_alpha2_exact_lift`,
  `Papers.arxiv_2610_13685.cor_alpha2_exact_optimum`
* `Papers.arxiv_2610_13685.directionalLiftF`, `Papers.arxiv_2610_13685.directionalLiftMax`,
  `Papers.arxiv_2610_13685.directionalTaylorRemainder`,
  `Papers.arxiv_2610_13685.lineSearchFeasibleSet`, `Papers.arxiv_2610_13685.lineSearchScale`,
  `Papers.arxiv_2610_13685.skewnessM3`
* `Papers.arxiv_2610_13685.lem_line_search_continuous_nondecreasing`,
  `Papers.arxiv_2610_13685.lem_line_search_sublevel_eq_Icc`,
  `Papers.arxiv_2610_13685.lem_line_search_valid_and_utility`,
  `Papers.arxiv_2610_13685.directionalLiftF_three`

## Source correspondence

* Section III.A (`\label{subsec:rho}`, lines 669–794) in `main.tex`
  (`arXiv:2610.13685v1`), Equations `\eqref{rho-certificate}`–`\eqref{rho-best}`,
  `\eqref{alpha2-exact}`, `\eqref{exact-line-search}`, Proposition 3,
  the data-dependent asymptotic order statement for $\rho_\epsilon$ (line 727), Corollary 1, and
  Lemma 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Proposition 3: Computable selection of the auxiliary radius $\rho$ -/

section Proposition3RhoChoice

variable {K : Type*} [Fintype K]

/-- Explicit gap certificate $E_\rho(\epsilon, \alpha) \triangleq b_\epsilon \sigma_{\max}^2(W)
\max\{G_-(\rho), G_+(\rho)\}$ (Eq. `\eqref{rho-certificate}`, line 675). -/
noncomputable def gapCertificateE [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) (α ε ρ : ℝ) : ℝ :=
  liftBudgetB α ε * maxSingularValueW P_X P_Y A ^ 2 *
    max (gapFactorMinus P_X v α ε ρ) (gapFactorPlus P_X α ε ρ)

/-- Admissible radius set $\mathcal{R}_\epsilon \triangleq \{\rho \in (0, 1) :
\epsilon \le \epsilon_{\max}(\rho)\}$ (line 682). -/
def admissibleRadii [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (α ε : ℝ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ρ < 1 ∧ ε ≤ epsilonMax P_X P_Y A v α ρ}

/-- Canonical data-determined radius choice $\rho_\epsilon \triangleq
\max\{\delta_0(\epsilon), \bar\delta_\epsilon\}$ (line 684). -/
noncomputable def rhoEpsilon [Nonempty K] (P_X v : K → ℝ) (α ε : ℝ) : ℝ :=
  max (deltaZero P_X v α ε) (deltaBar P_X α ε)

/-- Strict positivity of $\delta_0(\epsilon) = \kappa_\star r_0(\epsilon)$ for $\alpha > 1$ and
$\epsilon > 0$. -/
theorem deltaZero_pos [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    0 < deltaZero P_X v α ε :=
  mul_pos (kappaStar_pos hPX hv_norm) (Real.sqrt_pos.mpr (surrogateRadiusSq_pos hα hε))

/-- Strict positivity of the computable radius choice $\rho_\epsilon =
\max\{\delta_0(\epsilon), \bar\delta_\epsilon\}$ for $\alpha > 1$ and $\epsilon > 0$. -/
theorem rhoEpsilon_pos [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    0 < rhoEpsilon P_X v α ε :=
  (deltaZero_pos hPX hv_norm hα hε).trans_le (le_max_left _ _)

/-- **Proposition 3, Eq. `\eqref{rho-equivalent}` (Characterization of $\mathcal{R}_\epsilon$)**. -/
theorem mem_admissibleRadii_iff [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ}
    (hα : 1 < α) (hε : 0 < ε) :
    ρ ∈ admissibleRadii P_X P_Y A v α ε ↔
      deltaZero P_X v α ε ≤ ρ ∧ ρ < 1 ∧ surrogateRadius α ε ≤ radiusYStar P_X P_Y A v ∧
        deltaBar P_X α ε ≤ ρ ∧ taylorCoeffK α ρ * deltaBar P_X α ε ≤ quadCoeffA α / 2 := by
  constructor
  · rintro ⟨hρ0, hρ1, hε_le⟩
    have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv_norm hα hε.le hρ0.le hρ1 hε_le
    have ⟨hδ_ρ, hKδ⟩ := (deltaBar_le_cRho_iff P_X hα hρ1).mp hstep1.2.2.2.1
    exact ⟨hstep1.2.2.1, hρ1, hstep1.2.1, hδ_ρ, hKδ⟩
  · rintro ⟨hδ0, hρ1, hrY, hδbar, hKδ⟩
    have hρ0 : 0 < ρ := (deltaZero_pos hPX hv_norm hα hε).trans_le hδ0
    have hdir : ε ≤ epsilonDir P_X P_Y A v α ρ :=
      (le_epsilonDir_iff_surrogateRadius_le_mRho hPX hPY hAdet hv_norm hα hε.le hρ0.le).mpr
        ((surrogateRadius_le_mRho_iff hPX hv_norm α ε ρ).mpr ⟨hδ0, hrY⟩)
    have hrem : ε ≤ epsilonRem P_X α ρ :=
      (le_epsilonRem_iff_deltaBar_le_cRho hPX hα hε.le hρ0.le).mpr
        ((deltaBar_le_cRho_iff P_X hα hρ1).mpr ⟨hδbar, hKδ⟩)
    exact ⟨hρ0, hρ1, le_min hdir hrem⟩

/-- Lower bound $\rho_\epsilon \le \rho$ for every admissible radius
$\rho \in \mathcal{R}_\epsilon$. -/
theorem rhoEpsilon_le_of_mem_admissibleRadii [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε ρ : ℝ}
    (hα : 1 < α) (hε : 0 < ε) (hρ : ρ ∈ admissibleRadii P_X P_Y A v α ε) :
    rhoEpsilon P_X v α ε ≤ ρ := by
  have h := (mem_admissibleRadii_iff hPX hPY hAdet hv_norm hα hε).mp hρ
  exact max_le h.1 h.2.2.2.1

/-- **Proposition 3 (`\label{prop:rho-choice}`, Eq. `\eqref{rho-test}`)**:
$\mathcal{R}_\epsilon$ is nonempty if and only if $\rho_\epsilon < 1$,
$r_0(\epsilon) \le r_Y^\star$, and $K_{\alpha, \rho_\epsilon} \bar\delta_\epsilon \le A_\alpha / 2$,
in which case $\rho_\epsilon \in \mathcal{R}_\epsilon$. -/
theorem prop_rho_choice_nonempty_iff [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ε : ℝ}
    (hα : 1 < α) (hε : 0 < ε) :
    (admissibleRadii P_X P_Y A v α ε).Nonempty ↔
      rhoEpsilon P_X v α ε < 1 ∧ surrogateRadius α ε ≤ radiusYStar P_X P_Y A v ∧
        taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε ≤ quadCoeffA α / 2 := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have hle := rhoEpsilon_le_of_mem_admissibleRadii hPX hPY hAdet hv_norm hα hε hρ
    have ⟨_, hρ1, hrY, _, hKδ⟩ := (mem_admissibleRadii_iff hPX hPY hAdet hv_norm hα hε).mp hρ
    have hK_le := taylorCoeffK_mono_rho α (rhoEpsilon_pos hPX hv_norm hα hε).le hle hρ1
    exact ⟨hle.trans_lt hρ1, hrY,
      (mul_le_mul_of_nonneg_right hK_le (deltaBar_nonneg hPX α ε)).trans hKδ⟩
  · rintro ⟨hρ1, hrY, hKδ⟩
    exact ⟨rhoEpsilon P_X v α ε, (mem_admissibleRadii_iff hPX hPY hAdet hv_norm hα hε).mpr
      ⟨le_max_left _ _, hρ1, hrY, le_max_right _ _, hKδ⟩⟩

/-- Monotonicity of the lower gap factor $G_-(\rho)$ with respect to $\rho \in [0, 1)$. -/
theorem gapFactorMinus_mono_rho [Nonempty K] (P_X v : K → ℝ) (ε : ℝ) {α ρ₁ ρ₂ : ℝ}
    (hα : 1 < α) (hρ₁0 : 0 ≤ ρ₁) (hρ₂1 : ρ₂ < 1) (hle : ρ₁ ≤ ρ₂) :
    gapFactorMinus P_X v α ε ρ₁ ≤ gapFactorMinus P_X v α ε ρ₂ := by
  have hA : 0 < quadCoeffA α := quadCoeffA_pos hα
  have hδ0 : 0 ≤ deltaZero P_X v α ε := deltaZero_nonneg P_X v α ε
  have hK₁ : 0 ≤ taylorCoeffK α ρ₁ := taylorCoeffK_nonneg α (hle.trans_lt hρ₂1)
  have hK₂ : 0 ≤ taylorCoeffK α ρ₂ := taylorCoeffK_nonneg α hρ₂1
  have hK_le : taylorCoeffK α ρ₁ ≤ taylorCoeffK α ρ₂ := taylorCoeffK_mono_rho α hρ₁0 hle hρ₂1
  have hD₁ : 0 < quadCoeffA α * (quadCoeffA α + taylorCoeffK α ρ₁ * deltaZero P_X v α ε) :=
    mul_pos hA (add_pos_of_pos_of_nonneg hA (mul_nonneg hK₁ hδ0))
  have hD₂ : 0 < quadCoeffA α * (quadCoeffA α + taylorCoeffK α ρ₂ * deltaZero P_X v α ε) :=
    mul_pos hA (add_pos_of_pos_of_nonneg hA (mul_nonneg hK₂ hδ0))
  change taylorCoeffK α ρ₁ * deltaZero P_X v α ε /
      (quadCoeffA α * (quadCoeffA α + taylorCoeffK α ρ₁ * deltaZero P_X v α ε)) ≤
    taylorCoeffK α ρ₂ * deltaZero P_X v α ε /
      (quadCoeffA α * (quadCoeffA α + taylorCoeffK α ρ₂ * deltaZero P_X v α ε))
  rw [div_le_div_iff₀ hD₁ hD₂]
  have hdiff : 0 ≤ (taylorCoeffK α ρ₂ - taylorCoeffK α ρ₁) * deltaZero P_X v α ε *
      quadCoeffA α ^ 2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hK_le) hδ0) (sq_nonneg _)
  linarith

/-- Monotonicity of the upper gap factor $G_+(\rho)$ with respect to $\rho \in [0, 1)$ when
$K_{\alpha, \rho_2} \bar\delta_\epsilon \le A_\alpha / 2$. -/
theorem gapFactorPlus_mono_rho [Nonempty K] {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (ε : ℝ) {α ρ₁ ρ₂ : ℝ} (hα : 1 < α) (hρ₁0 : 0 ≤ ρ₁) (hρ₂1 : ρ₂ < 1) (hle : ρ₁ ≤ ρ₂)
    (hK₂δ : taylorCoeffK α ρ₂ * deltaBar P_X α ε ≤ quadCoeffA α / 2) :
    gapFactorPlus P_X α ε ρ₁ ≤ gapFactorPlus P_X α ε ρ₂ := by
  have hA : 0 < quadCoeffA α := quadCoeffA_pos hα
  have hδ : 0 ≤ deltaBar P_X α ε := deltaBar_nonneg hPX α ε
  have hK₂ : 0 ≤ taylorCoeffK α ρ₂ := taylorCoeffK_nonneg α hρ₂1
  have hK_le : taylorCoeffK α ρ₁ ≤ taylorCoeffK α ρ₂ := taylorCoeffK_mono_rho α hρ₁0 hle hρ₂1
  have hD₂_pos : 0 < quadCoeffA α * (quadCoeffA α - taylorCoeffK α ρ₂ * deltaBar P_X α ε) :=
    mul_pos hA (by linarith)
  have hD_le : quadCoeffA α * (quadCoeffA α - taylorCoeffK α ρ₂ * deltaBar P_X α ε) ≤
      quadCoeffA α * (quadCoeffA α - taylorCoeffK α ρ₁ * deltaBar P_X α ε) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hK_le hδ) _) hA.le
  exact div_le_div₀ (mul_nonneg hK₂ hδ) (mul_le_mul_of_nonneg_right hK_le hδ) hD₂_pos hD_le

/-- **Proposition 3 (`\label{prop:rho-choice}`, Eq. `\eqref{rho-best}`)**:
When the admissibility test holds, $\rho_\epsilon \in \mathcal{R}_\epsilon$, the surrogate gap is
bounded by $E_{\rho_\epsilon}(\epsilon, \alpha)$, and $\rho_\epsilon$ minimizes
$E_\rho(\epsilon, \alpha)$ over all $\rho \in \mathcal{R}_\epsilon$. -/
theorem prop_rho_choice_mem_and_min [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε)
    (hρ1 : rhoEpsilon P_X v α ε < 1) (hrY : surrogateRadius α ε ≤ radiusYStar P_X P_Y A v)
    (hKδ : taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε ≤ quadCoeffA α / 2) :
    rhoEpsilon P_X v α ε ∈ admissibleRadii P_X P_Y A v α ε ∧
      |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| ≤
        gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ∧
      (∀ ρ ∈ admissibleRadii P_X P_Y A v α ε,
        gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ≤
          gapCertificateE P_X P_Y A v α ε ρ) ∧
      sInf (gapCertificateE P_X P_Y A v α ε '' admissibleRadii P_X P_Y A v α ε) =
        gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) := by
  have hmem : rhoEpsilon P_X v α ε ∈ admissibleRadii P_X P_Y A v α ε :=
    (mem_admissibleRadii_iff hPX hPY hAdet hv.1 hα hε).mpr
      ⟨le_max_left _ _, hρ1, hrY, le_max_right _ _, hKδ⟩
  have hgap : |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| ≤
      gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) :=
    thm_feasible_gap hPX hPY hA hAPY hAdet hv hα hε.le hmem.1.le hmem.2.1 hmem.2.2
  have hmin (ρ : ℝ) (hρ : ρ ∈ admissibleRadii P_X P_Y A v α ε) :
      gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ≤
        gapCertificateE P_X P_Y A v α ε ρ := by
    have hle := rhoEpsilon_le_of_mem_admissibleRadii hPX hPY hAdet hv.1 hα hε hρ
    have ⟨_, hρ_lt1, _, _, hK₂δ⟩ := (mem_admissibleRadii_iff hPX hPY hAdet hv.1 hα hε).mp hρ
    have hG_m := gapFactorMinus_mono_rho P_X v ε hα hmem.1.le hρ_lt1 hle
    have hG_p := gapFactorPlus_mono_rho hPX ε hα hmem.1.le hρ_lt1 hle hK₂δ
    refine mul_le_mul_of_nonneg_left (max_le_max hG_m hG_p) ?_
    exact mul_nonneg (liftBudgetB_nonneg (zero_lt_one.trans hα).le hε.le) (sq_nonneg _)
  have h_sInf : sInf (gapCertificateE P_X P_Y A v α ε '' admissibleRadii P_X P_Y A v α ε) =
      gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) := by
    refine le_antisymm (csInf_le ⟨gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε), ?_⟩
      ⟨rhoEpsilon P_X v α ε, hmem, rfl⟩)
      (le_csInf ⟨_, ⟨rhoEpsilon P_X v α ε, hmem, rfl⟩⟩ ?_)
    · rintro _ ⟨ρ, hρ, rfl⟩; exact hmin ρ hρ
    · rintro _ ⟨ρ, hρ, rfl⟩; exact hmin ρ hρ
  exact ⟨hmem, hgap, hmin, h_sInf⟩

private lemma exp_sub_one_le_exp_mul {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t - 1 ≤ Real.exp T * t := by
  have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  calc Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp t * t := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    _ ≤ Real.exp T * t := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) ht0

private lemma epsilonMax_half_pos [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α : ℝ}
    (hα : 1 < α) :
    0 < epsilonMax P_X P_Y A v α (1 / 2) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hA_pos := quadCoeffA_pos hα
  have hpmin := minPriorX_pos hPX
  have hm_pos : 0 < mRho P_X P_Y A v (1 / 2) :=
    lt_min (div_pos (by norm_num) (kappaStar_pos hPX hv_norm))
      (radiusYStar_pos hPX hPY hAdet hv_norm)
  have hc_pos : 0 < cRho α (1 / 2) := by
    change 0 < if 0 < taylorCoeffK α (1 / 2)
      then min (1 / 2) (quadCoeffA α / (2 * taylorCoeffK α (1 / 2))) else (1 / 2)
    split_ifs with hK
    · exact lt_min (by norm_num) (div_pos hA_pos (mul_pos zero_lt_two hK))
    · norm_num
  have hdir_pos : 0 < epsilonDir P_X P_Y A v α (1 / 2) :=
    mul_pos (inv_pos.mpr hα0)
      (Real.log_pos (lt_add_of_pos_right 1 (mul_pos hA_pos (sq_pos_of_pos hm_pos))))
  have hrem_pos : 0 < epsilonRem P_X α (1 / 2) := by
    change 0 < if 2 ≤ α then ((α - 1) / α) * Real.log (1 + minPriorX P_X * cRho α (1 / 2) ^ 2)
      else (α - 1) * minPriorX P_X ^ 2 * cRho α (1 / 2) ^ 2 / (2 * α)
    split_ifs with hα2
    · exact mul_pos (div_pos hα1 hα0)
        (Real.log_pos (lt_add_of_pos_right 1 (mul_pos hpmin (sq_pos_of_pos hc_pos))))
    · positivity
  exact lt_min hdir_pos hrem_pos

/-- **Asymptotic scaling and admissibility of $\rho_\epsilon$ (`main.tex:727`)**:
for $\alpha > 1$, there exist $C_\rho > 0$ and $0 < \epsilon_0 \le \epsilon_{\max}(1/2)$ such
that for every $0 < \epsilon \le \epsilon_0$, the data-dependent choice $\rho_\epsilon$ satisfies
$\rho_\epsilon \le C_\rho \sqrt{\epsilon}$, $\rho_\epsilon \le 1/2 < 1$,
$K_{\alpha, \rho_\epsilon} \le K_{\alpha, 1/2}$, and $\rho_\epsilon \in \mathcal{R}_\epsilon$. -/
theorem rhoEpsilon_asymptotic_and_admissible [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α : ℝ}
    (hα : 1 < α) :
    ∃ C_ρ > 0, ∃ ε₀ > 0, ε₀ ≤ epsilonMax P_X P_Y A v α (1 / 2) ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ →
        rhoEpsilon P_X v α ε ≤ C_ρ * √ε ∧
        rhoEpsilon P_X v α ε ≤ 1 / 2 ∧
        rhoEpsilon P_X v α ε < 1 ∧
        surrogateRadius α ε ≤ radiusYStar P_X P_Y A v ∧
        taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε ≤ quadCoeffA α / 2 ∧
        taylorCoeffK α (rhoEpsilon P_X v α ε) ≤ taylorCoeffK α (1 / 2) ∧
        rhoEpsilon P_X v α ε ∈ admissibleRadii P_X P_Y A v α ε ∧
        (admissibleRadii P_X P_Y A v α ε).Nonempty := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hA_pos : 0 < quadCoeffA α := quadCoeffA_pos hα
  have hpmin := minPriorX_pos hPX
  let ε₀ := epsilonMax P_X P_Y A v α (1 / 2)
  have hε₀_pos : 0 < ε₀ := epsilonMax_half_pos hPX hPY hAdet hv_norm hα
  let c_b := Real.exp (α * ε₀) * α
  let c_δ0 := kappaStar P_X v * √(c_b / quadCoeffA α)
  let c_δbar := max √(Real.exp (α * ε₀ / (α - 1)) * (α / (α - 1)) / minPriorX P_X)
    ((minPriorX P_X)⁻¹ * √(2 * α / (α - 1)))
  let C_ρ := max c_δ0 c_δbar
  have hc_b_pos : 0 < c_b := mul_pos (Real.exp_pos _) hα0
  have hc_δ0_pos : 0 < c_δ0 :=
    mul_pos (kappaStar_pos hPX hv_norm) (Real.sqrt_pos.mpr (div_pos hc_b_pos hA_pos))
  have hCρ_pos : 0 < C_ρ := hc_δ0_pos.trans_le (le_max_left _ _)
  refine ⟨C_ρ, hCρ_pos, ε₀, hε₀_pos, le_rfl, fun ε hε_pos hε_le ↦ ?_⟩
  have hb_le : liftBudgetB α ε ≤ c_b * ε :=
    (exp_sub_one_le_exp_mul (mul_nonneg hα0.le hε_pos.le)
      (mul_le_mul_of_nonneg_left hε_le hα0.le)).trans_eq (by dsimp [c_b]; ring)
  have hδ0_le : deltaZero P_X v α ε ≤ C_ρ * √ε := by
    have hr0_def : surrogateRadius α ε = √(liftBudgetB α ε / quadCoeffA α) := rfl
    have hr0_le : surrogateRadius α ε ≤ √(c_b / quadCoeffA α) * √ε := by
      rw [hr0_def, ← Real.sqrt_mul (div_nonneg hc_b_pos.le hA_pos.le), div_mul_eq_mul_div]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hb_le hA_pos.le)
    exact ((mul_le_mul_of_nonneg_left hr0_le (kappaStar_nonneg P_X v)).trans_eq
      (by dsimp [c_δ0]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left c_δ0 c_δbar) (Real.sqrt_nonneg _))
  have hδbar_le : deltaBar P_X α ε ≤ C_ρ * √ε := by
    refine (?_ : deltaBar P_X α ε ≤ c_δbar * √ε).trans
      (mul_le_mul_of_nonneg_right (le_max_right c_δ0 c_δbar) (Real.sqrt_nonneg _))
    change (if 2 ≤ α then √((Real.exp (α * ε / (α - 1)) - 1) / minPriorX P_X)
      else (minPriorX P_X)⁻¹ * √(2 * α * ε / (α - 1))) ≤ c_δbar * √ε
    split_ifs with hα2
    · have hexp_le : Real.exp (α * ε / (α - 1)) - 1 ≤
          Real.exp (α * ε₀ / (α - 1)) * (α / (α - 1)) * ε :=
        (exp_sub_one_le_exp_mul (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le hα0.le) hα1.le)).trans_eq
          (by ring)
      have hdiv : (Real.exp (α * ε / (α - 1)) - 1) / minPriorX P_X ≤
          Real.exp (α * ε₀ / (α - 1)) * (α / (α - 1)) / minPriorX P_X * ε := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hexp_le hpmin.le
      exact ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by positivity) ε)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · rw [show 2 * α * ε / (α - 1) = (2 * α / (α - 1)) * ε by ring,
        Real.sqrt_mul (by positivity) ε, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hρ_le_sqrt : rhoEpsilon P_X v α ε ≤ C_ρ * √ε := max_le hδ0_le hδbar_le
  have hstep1 := thm_feasible_step1_range hPX hPY hAdet hv_norm hα hε_pos.le (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) hε_le
  have hρ_half : rhoEpsilon P_X v α ε ≤ 1 / 2 :=
    max_le hstep1.2.2.1 (hstep1.2.2.2.1.trans hstep1.2.2.2.2.1)
  have hρ_lt1 : rhoEpsilon P_X v α ε < 1 := hρ_half.trans_lt (by norm_num)
  have hρ_pos : 0 < rhoEpsilon P_X v α ε := rhoEpsilon_pos hPX hv_norm hα hε_pos
  have hK_le : taylorCoeffK α (rhoEpsilon P_X v α ε) ≤ taylorCoeffK α (1 / 2) :=
    taylorCoeffK_mono_rho α hρ_pos.le hρ_half (by norm_num)
  have hKδ : taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε ≤ quadCoeffA α / 2 :=
    (mul_le_mul_of_nonneg_right hK_le (deltaBar_nonneg hPX α ε)).trans hstep1.2.2.2.2.2.1
  have hmem : rhoEpsilon P_X v α ε ∈ admissibleRadii P_X P_Y A v α ε :=
    (mem_admissibleRadii_iff hPX hPY hAdet hv_norm hα hε_pos).mpr
      ⟨le_max_left _ _, hρ_lt1, hstep1.2.1, le_max_right _ _, hKδ⟩
  exact ⟨hρ_le_sqrt, hρ_half, hρ_lt1, hstep1.2.1, hKδ, hK_le, hmem, ⟨_, hmem⟩⟩

/-- **Asymptotic gap orders for the computable radius choice $\rho_\epsilon$ (`main.tex:727`)**:
for $\alpha > 1$, there exist $C_\rho, C, \epsilon_0 > 0$ such that for every
$0 < \epsilon \le \epsilon_0$, $\rho_\epsilon \le C_\rho \sqrt{\epsilon}$,
$\rho_\epsilon \le 1/2$, $\rho_\epsilon \in \mathcal{R}_\epsilon$,
$K_{\alpha, \rho_\epsilon} \le K_{\alpha, 1/2}$, and both the certificate
$E_{\rho_\epsilon}(\epsilon, \alpha)$ and the exact surrogate gap
$|V_{\chi^2}(\epsilon, \alpha) - V_0(\epsilon, \alpha)|$ satisfy the uniform
$O(\epsilon^{3/2})$ absolute and $O(\sqrt{\epsilon})$ relative orders. -/
theorem prop_rho_choice_asymptotic_orders [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α : ℝ} (hα : 1 < α) :
    ∃ C_ρ > 0, ∃ C > 0, ∃ ε₀ > 0,
      ∀ ε, 0 < ε → ε ≤ ε₀ →
        rhoEpsilon P_X v α ε ≤ C_ρ * √ε ∧
        rhoEpsilon P_X v α ε ≤ 1 / 2 ∧
        rhoEpsilon P_X v α ε ∈ admissibleRadii P_X P_Y A v α ε ∧
        taylorCoeffK α (rhoEpsilon P_X v α ε) ≤ taylorCoeffK α (1 / 2) ∧
        gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ≤ C * ε ^ ((3 : ℝ) / 2) ∧
        gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) /
          surrogateValue P_X P_Y A ε α ≤ C * √ε ∧
        |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| ≤
          C * ε ^ ((3 : ℝ) / 2) ∧
        |optimalChiSqUtility P_X P_Y A ε α - surrogateValue P_X P_Y A ε α| /
          surrogateValue P_X P_Y A ε α ≤ C * √ε := by
  obtain ⟨C_ρ, hCρ_pos, ε₀, hε₀_pos, _hε₀_le, hadm⟩ :=
    rhoEpsilon_asymptotic_and_admissible hPX hPY hAdet hv.1 hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hA_pos : 0 < quadCoeffA α := quadCoeffA_pos hα
  have hK_half_nn : 0 ≤ taylorCoeffK α (1 / 2) := taylorCoeffK_nonneg α (by norm_num)
  let c_b := Real.exp (α * ε₀) * α
  let c_G := 2 * taylorCoeffK α (1 / 2) * C_ρ / quadCoeffA α ^ 2
  let C := 1 + max (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) (quadCoeffA α * c_G)
  have hc_b_pos : 0 < c_b := mul_pos (Real.exp_pos _) hα0
  have hc_G_nn : 0 ≤ c_G := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hK_half_nn) hCρ_pos.le)
    (sq_nonneg _)
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_max_of_le_right (mul_nonneg hA_pos.le hc_G_nn))
  refine ⟨C_ρ, hCρ_pos, C, hC_pos, ε₀, hε₀_pos, fun ε hε_pos hε_le ↦ ?_⟩
  obtain ⟨hρ_le, hρ_half, hρ_lt1, hrY, hKδ, hK_le, hmem, _⟩ := hadm ε hε_pos hε_le
  have hK_nn : 0 ≤ taylorCoeffK α (rhoEpsilon P_X v α ε) := taylorCoeffK_nonneg α hρ_lt1
  have hδ0_nn : 0 ≤ deltaZero P_X v α ε := deltaZero_nonneg P_X v α ε
  have hδbar_nn : 0 ≤ deltaBar P_X α ε := deltaBar_nonneg hPX α ε
  have hδ0_le : deltaZero P_X v α ε ≤ C_ρ * √ε := (le_max_left _ _).trans hρ_le
  have hδbar_le : deltaBar P_X α ε ≤ C_ρ * √ε := (le_max_right _ _).trans hρ_le
  have hnum_minus : taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaZero P_X v α ε ≤
      taylorCoeffK α (1 / 2) * (C_ρ * √ε) :=
    mul_le_mul hK_le hδ0_le hδ0_nn hK_half_nn
  have hnum_plus : taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε ≤
      taylorCoeffK α (1 / 2) * (C_ρ * √ε) :=
    mul_le_mul hK_le hδbar_le hδbar_nn hK_half_nn
  have hden_minus : quadCoeffA α ^ 2 / 2 ≤
      quadCoeffA α *
        (quadCoeffA α + taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaZero P_X v α ε) := by
    rw [mul_add, ← sq]
    have h1 := mul_nonneg hA_pos.le (mul_nonneg hK_nn hδ0_nn)
    have h2 : 0 ≤ quadCoeffA α ^ 2 := sq_nonneg _
    linarith
  have hden_plus : quadCoeffA α ^ 2 / 2 ≤
      quadCoeffA α *
        (quadCoeffA α - taylorCoeffK α (rhoEpsilon P_X v α ε) * deltaBar P_X α ε) := by
    rw [show quadCoeffA α ^ 2 / 2 = quadCoeffA α * (quadCoeffA α / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
  have hden_half_pos : 0 < quadCoeffA α ^ 2 / 2 := div_pos (sq_pos_of_pos hA_pos) zero_lt_two
  have hc_rhs : taylorCoeffK α (1 / 2) * (C_ρ * √ε) / (quadCoeffA α ^ 2 / 2) = c_G * √ε := by
    dsimp [c_G]; rw [div_div_eq_mul_div]; ring
  have hG_minus : gapFactorMinus P_X v α ε (rhoEpsilon P_X v α ε) ≤ c_G * √ε :=
    (div_le_div₀ (mul_nonneg hK_half_nn (mul_nonneg hCρ_pos.le (Real.sqrt_nonneg _))) hnum_minus
      hden_half_pos hden_minus).trans_eq hc_rhs
  have hG_plus : gapFactorPlus P_X α ε (rhoEpsilon P_X v α ε) ≤ c_G * √ε :=
    (div_le_div₀ (mul_nonneg hK_half_nn (mul_nonneg hCρ_pos.le (Real.sqrt_nonneg _))) hnum_plus
      hden_half_pos hden_plus).trans_eq hc_rhs
  have hG_max : max (gapFactorMinus P_X v α ε (rhoEpsilon P_X v α ε))
      (gapFactorPlus P_X α ε (rhoEpsilon P_X v α ε)) ≤ c_G * √ε :=
    max_le hG_minus hG_plus
  have hG_minus_nn : 0 ≤ gapFactorMinus P_X v α ε (rhoEpsilon P_X v α ε) :=
    div_nonneg (mul_nonneg hK_nn hδ0_nn)
      (mul_nonneg hA_pos.le (add_nonneg hA_pos.le (mul_nonneg hK_nn hδ0_nn)))
  have hb_le : liftBudgetB α ε ≤ c_b * ε :=
    (exp_sub_one_le_exp_mul (mul_nonneg hα0.le hε_pos.le)
      (mul_le_mul_of_nonneg_left hε_le hα0.le)).trans_eq (by dsimp [c_b]; ring)
  have hε_rpow : ε * √ε = ε ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hε_pos,
      Real.rpow_one]
  have hE_abs : gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ≤
      C * ε ^ ((3 : ℝ) / 2) := by
    have h1 : gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) ≤
        (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) * ε ^ ((3 : ℝ) / 2) := by
      dsimp [gapCertificateE]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)) hG_max
        (le_max_of_le_left hG_minus_nn)
        (mul_nonneg (mul_nonneg hc_b_pos.le hε_pos.le) (sq_nonneg _))).trans_eq ?_
      rw [← hε_rpow]; ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε_pos.le _))
    dsimp [C]
    linarith [le_max_left (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) (quadCoeffA α * c_G)]
  have hσ := zero_lt_one.trans_le (one_le_maxSingularValueW hPX hPY hA hAPY hAdet)
  have hV0_pos := mul_pos (surrogateRadiusSq_pos hα hε_pos) (sq_pos_of_pos hσ)
  have hb_ne := (liftBudgetB_pos hα0 hε_pos).ne'
  have hσ_ne := (sq_pos_of_pos hσ).ne'
  have hV0_def : surrogateValue P_X P_Y A ε α =
      liftBudgetB α ε / quadCoeffA α * maxSingularValueW P_X P_Y A ^ 2 := rfl
  have hE_rel : gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) /
      surrogateValue P_X P_Y A ε α ≤ C * √ε := by
    have hdiv : gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) /
        surrogateValue P_X P_Y A ε α =
        quadCoeffA α * max (gapFactorMinus P_X v α ε (rhoEpsilon P_X v α ε))
          (gapFactorPlus P_X α ε (rhoEpsilon P_X v α ε)) := by
      dsimp [gapCertificateE]
      rw [hV0_def]
      field_simp [hb_ne, hσ_ne, hA_pos.ne']
    have h1 : gapCertificateE P_X P_Y A v α ε (rhoEpsilon P_X v α ε) /
        surrogateValue P_X P_Y A ε α ≤ (quadCoeffA α * c_G) * √ε := by
      rw [hdiv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hG_max hA_pos.le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp [C]
    linarith [le_max_right (c_b * maxSingularValueW P_X P_Y A ^ 2 * c_G) (quadCoeffA α * c_G)]
  have ⟨_, hgap, _, _⟩ := prop_rho_choice_mem_and_min hPX hPY hA hAPY hAdet hv hα hε_pos hρ_lt1
    hrY hKδ
  exact ⟨hρ_le, hρ_half, hmem, hK_le, hE_abs, hE_rel, hgap.trans hE_abs,
    (div_le_div_of_nonneg_right hgap hV0_pos.le).trans hE_rel⟩

end Proposition3RhoChoice

/-! ### 2. Corollary 1: Exact quadratic privacy relation and optimum for $\alpha = 2$ -/

section Corollary1Alpha2

variable {K : Type*} [Fintype K]

/-- **Corollary 1, Eq. `\eqref{alpha2-exact}` (Exact quadratic $\alpha = 2$ lift identity)**. -/
theorem cor_alpha2_exact_lift [DecidableEq K] {P_X P : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) (ε : ℝ) :
    alphaLift P P_X 2 ^ 2 = 1 + perturbationRadius P_X P ^ 2 ∧
      (alphaLift P P_X 2 ≤ Real.exp ε ↔ perturbationRadius P_X P ^ 2 ≤ Real.exp (2 * ε) - 1) := by
  have hpow : alphaLift P P_X 2 ^ 2 = alphaLiftPow P P_X 2 := by
    have h1 := alphaLift_rpow_eq_alphaLiftPow hP hPX one_lt_two
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have hid : alphaLift P P_X 2 ^ 2 = 1 + perturbationRadius P_X P ^ 2 := by
    rw [hpow, alphaLiftPow_two_eq_one_add_chiSqVec hP hPX, perturbationRadius_sq_eq_chiSqVec hPX P]
  refine ⟨hid, ?_⟩
  have hL_nn : 0 ≤ alphaLift P P_X 2 := (alphaLift_pos hP hPX one_lt_two).le
  rw [← sq_le_sq₀ hL_nn (Real.exp_pos ε).le, hid, ← Real.exp_nat_mul, Nat.cast_two]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Corollary 1**:
For $\alpha = 2$, $K_{2, \rho} = 0$, and whenever
$\epsilon \le \frac{1}{2} \log(1 + (r_{\mathrm{val}}^\star)^2)$, the exact optimal utility is
$V_{\chi^2}(\epsilon, 2) = (e^{2\epsilon} - 1) \sigma_{\max}^2(W)$, attained by the equiprobable
binary directional mechanism with radius $r_0 = \sqrt{e^{2\epsilon} - 1}$. -/
theorem cor_alpha2_exact_optimum [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_range : ε ≤ (1 / 2 : ℝ) * Real.log (1 + radiusValStar P_X P_Y A v ^ 2)) :
    surrogateRadius 2 ε = √(Real.exp (2 * ε) - 1) ∧
      surrogateRadius 2 ε ≤ radiusValStar P_X P_Y A v ∧
      ∃ M : PosteriorMixture K (Fin 2) P_Y,
        M.p = binaryEquiprobable ∧
        M.q = binaryDirPosteriorY P_X P_Y A v (surrogateRadius 2 ε) ∧
        IsAlphaLiftFeasible P_X A 2 ε M ∧
        chiSqInfo P_Y M.p M.q = (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 ∧
        optimalChiSqUtility P_X P_Y A ε 2 =
          (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 := by
  have hr0_sq : surrogateRadiusSq 2 ε = Real.exp (2 * ε) - 1 := by
    change (Real.exp (2 * ε) - 1) / quadCoeffA 2 = _; rw [quadCoeffA_two, div_one]
  have hr0_eq : surrogateRadius 2 ε = √(Real.exp (2 * ε) - 1) := congrArg Real.sqrt hr0_sq
  have hval_nn : 0 ≤ radiusValStar P_X P_Y A v := (radiusValStar_pos hPX hPY hAdet hv.1).le
  have hr0_le : surrogateRadius 2 ε ≤ radiusValStar P_X P_Y A v := by
    have hlog : 2 * ε ≤ Real.log (1 + radiusValStar P_X P_Y A v ^ 2) := by linarith
    have hexp := (Real.le_log_iff_exp_le
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mp hlog
    rw [hr0_eq, Real.sqrt_le_left hval_nn]; linarith
  have hrY : |surrogateRadius 2 ε| ≤ radiusYStar P_X P_Y A v := by
    rw [abs_of_nonneg (surrogateRadius_nonneg 2 ε)]
    exact hr0_le.trans (min_le_right _ _)
  let M := binaryDirPosteriorMixture hPY.1 hA hAdet hv.2.1 (surrogateRadius 2 ε) hrY
  have hM_feas : IsAlphaLiftFeasible P_X A 2 ε M := fun u ↦ by
    have hP_prob : IsProbDist (M.posteriorX A u) := M.isProbDist_posteriorX hA u
    rw [(cor_alpha2_exact_lift hPX hP_prob ε).2]
    dsimp [M]; rw [binaryDirPosteriorMixture_posteriorX hPY.1 hA hAPY hAdet hv.2.1,
      perturbationRadius_binaryDirPosteriorX hPX hv.1 (surrogateRadius_nonneg 2 ε) u,
      surrogateRadius_sq one_lt_two hε0, hr0_sq]
  have hM_util : chiSqInfo P_Y M.p M.q =
      (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 := by
    dsimp [M]; rw [chiSqInfo_binaryDirPosteriorMixture hPY hA hAdet hv,
      surrogateRadius_sq one_lt_two hε0, hr0_sq]
  have hlow : (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 ≤
      optimalChiSqUtility P_X P_Y A ε 2 := by
    rw [← hM_util]
    exact chiSqInfo_le_optimalChiSqUtility hPY M hM_feas
  have hhigh : optimalChiSqUtility P_X P_Y A ε 2 ≤
      (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 := by
    refine csSup_le (nonempty_feasibleUtilitySet hPX hPY hAPY 2 hε0) ?_
    rintro val ⟨μ, ⟨hprob, hμq, _hbary⟩, rfl⟩
    refine lawChiSqUtility_le_of_ae hprob (hμq.mono fun _ h ↦ h.1)
      (hμq.mono fun q ⟨hq, hq_lift⟩ ↦ ?_)
    have hrad := ((cor_alpha2_exact_lift hPX (hA.isProbDist_mulVec hq) ε).2).mp hq_lift
    rw [lem_coordinates_utility hPX hPY hAPY hAdet q]
    have hW := pow_le_pow_left₀ (norm_nonneg _)
      (norm_whitenedInverseW_mulVec_le P_X P_Y A
        (WithLp.toLp 2 (perturbationZ P_X (A *ᵥ q)))) 2
    rw [mul_pow, mul_comm (maxSingularValueW P_X P_Y A ^ 2)] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right hrad (sq_nonneg _))
  exact ⟨hr0_eq, hr0_le, M, rfl, rfl, hM_feas, hM_util, le_antisymm hhigh hlow⟩

end Corollary1Alpha2

/-! ### 3. Lemma 3: Exact directional line search and $\alpha = 3$ cubic formula -/

section Lemma3LineSearch

variable {K : Type*} [Fintype K]

/-- Exact directional $\alpha$-lift power $F_s(r) \triangleq \sum_x P_X(x)
\left(1 + s r \frac{v^\star(x)}{\sqrt{P_X(x)}}\right)^\alpha$ (Lemma 3, line 755). -/
noncomputable def directionalLiftF (P_X v : K → ℝ) (α s r : ℝ) : ℝ :=
  ∑ x, P_X x * (1 + s * r * (v x / √(P_X x))) ^ α

/-- Joint directional lift function $\max_{s \in \{-1, +1\}} F_s(r)$
(Eq. `\eqref{exact-line-search}`). -/
noncomputable def directionalLiftMax (P_X v : K → ℝ) (α r : ℝ) : ℝ :=
  max (directionalLiftF P_X v α 1 r) (directionalLiftF P_X v α (-1) r)

/-- Exact directional Taylor remainder $R_s(r) \triangleq F_s(r) - 1 - A_\alpha r^2$ (line 787). -/
noncomputable def directionalTaylorRemainder (P_X v : K → ℝ) (α s r : ℝ) : ℝ :=
  directionalLiftF P_X v α s r - 1 - quadCoeffA α * r ^ 2

/-- Evaluation of the directional lift function at $r = 0$: $F_s(0) = 1$. -/
theorem directionalLiftF_zero {P_X : K → ℝ} (hPX : IsProbDist P_X) (v : K → ℝ) (α s : ℝ) :
    directionalLiftF P_X v α s 0 = 1 := by
  simp [directionalLiftF, hPX.2]

/-- Evaluation of the joint directional lift function at $r = 0$:
$\max_{s \in \{-1, +1\}} F_s(0) = 1$. -/
theorem directionalLiftMax_zero {P_X : K → ℝ} (hPX : IsProbDist P_X) (v : K → ℝ) (α : ℝ) :
    directionalLiftMax P_X v α 0 = 1 := by
  simp [directionalLiftMax, directionalLiftF_zero hPX]

/-- Nonnegativity $1 + s r \frac{v(x)}{\sqrt{P_X(x)}} \ge 0$ whenever $|s| \le 1$,
$|r| \le \kappa_\star^{-1}$, and $P_X$ is strictly positive. -/
theorem one_add_mul_div_sqrt_nonneg [Nonempty K] {P_X v : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {s r : ℝ} (hs : |s| ≤ 1) (hr : |r| ≤ (kappaStar P_X v)⁻¹)
    (x : K) :
    0 ≤ 1 + s * r * (v x / √(P_X x)) := by
  have h1 : |s * r * (v x / √(P_X x))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hPX.pos x))]
    have hsr : |s| * |r| ≤ (kappaStar P_X v)⁻¹ := by
      calc |s| * |r| ≤ 1 * (kappaStar P_X v)⁻¹ :=
            mul_le_mul hs hr (abs_nonneg r) zero_le_one
        _ = (kappaStar P_X v)⁻¹ := one_mul _
    by_cases hκ : kappaStar P_X v = 0
    · have hvx : |v x| / √(P_X x) ≤ 0 := hκ ▸ abs_div_sqrt_le_kappaStar P_X v x
      have hvx0 : |v x| / √(P_X x) = 0 :=
        le_antisymm hvx (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      rw [hvx0, mul_zero]; exact zero_le_one
    · have hκ_pos : 0 < kappaStar P_X v :=
        lt_of_le_of_ne (kappaStar_nonneg P_X v) (Ne.symm hκ)
      calc |s| * |r| * (|v x| / √(P_X x))
          ≤ (kappaStar P_X v)⁻¹ * kappaStar P_X v :=
            mul_le_mul hsr (abs_div_sqrt_le_kappaStar P_X v x)
              (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (inv_nonneg.mpr hκ_pos.le)
        _ = 1 := inv_mul_cancel₀ hκ
  linarith [(abs_le.mp h1).1]

/-- Exact identification of `alphaLiftPow` of `binaryDirPosteriorX` with `directionalLiftF`. -/
theorem alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (v : K → ℝ) (α r : ℝ) (u : Fin 2) :
    alphaLiftPow (binaryDirPosteriorX P_X v r u) P_X α =
      directionalLiftF P_X v α (if u = 0 then 1 else -1) r := by
  rw [alphaLiftPow_eq_sum_one_add_likelihoodPerturbationH P_X]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [likelihoodPerturbationH_binaryDirPosteriorX hPX v r u x]
  fin_cases u <;> simp

/-- Continuity of the directional lift function $r \mapsto F_s(r)$ for $\alpha \ge 0$. -/
theorem continuous_directionalLiftF (P_X v : K → ℝ) {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    Continuous (directionalLiftF P_X v α s) := by
  unfold directionalLiftF
  have h (x : K) : Continuous (fun r : ℝ ↦ P_X x * (1 + s * r * (v x / √(P_X x))) ^ α) :=
    continuous_const.mul (((continuous_const.add ((continuous_const.mul continuous_id').mul
      continuous_const)).rpow_const fun _ ↦ Or.inr hα))
  fun_prop

/-- Continuity of the joint directional lift function
$r \mapsto \max_{s \in \{-1, +1\}} F_s(r)$ for $\alpha \ge 0$. -/
theorem continuous_directionalLiftMax (P_X v : K → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (directionalLiftMax P_X v α) :=
  (continuous_directionalLiftF P_X v hα 1).max (continuous_directionalLiftF P_X v hα (-1))

/-- Jensen lower bound $1 \le F_s(r)$ for centered $v$, $\alpha \ge 1$, $|s| \le 1$, and
$|r| \le \kappa_\star^{-1}$. -/
theorem one_le_directionalLiftF [Nonempty K] {P_X v : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {α s r : ℝ}
    (hα : 1 ≤ α) (hs : |s| ≤ 1) (hr : |r| ≤ (kappaStar P_X v)⁻¹) :
    1 ≤ directionalLiftF P_X v α s r := by
  have hsum1 : ∑ x, P_X x * (1 + s * r * (v x / √(P_X x))) = 1 := by
    have h_orth : ∑ x, P_X x * (v x / √(P_X x)) = 0 := by
      have h0 := sum_sqrt_mul_eq_zero_of_inner_eq_zero hv_orth
      rw [← h0]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsq : √(P_X x) * √(P_X x) = P_X x := Real.mul_self_sqrt (hPX.nonneg x)
      have hsqrt_ne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
      calc P_X x * (v x / √(P_X x)) = (√(P_X x) * √(P_X x)) * (v x / √(P_X x)) := by rw [hsq]
        _ = √(P_X x) * v x := by field_simp [hsqrt_ne]
    have hterm (x : K) : P_X x * (1 + s * r * (v x / √(P_X x))) =
        P_X x + s * r * (P_X x * (v x / √(P_X x))) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hPX.sum_eq_one, h_orth, mul_zero,
      add_zero]
  have hjensen := (convexOn_rpow hα).map_sum_le (t := Finset.univ) (w := P_X)
    (p := fun x ↦ 1 + s * r * (v x / √(P_X x))) (fun x _ ↦ hPX.nonneg x) hPX.sum_eq_one
    (fun x _ ↦ one_add_mul_div_sqrt_nonneg hPX hs hr x)
  simpa [directionalLiftF, smul_eq_mul, hsum1] using hjensen

/-- **Lemma 3 (`\label{lem:line-search}`, Continuity and monotonicity of $F_s$ on
$[0, r_{\mathrm{val}}^\star]$)**. -/
theorem lem_line_search_continuous_nondecreasing [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (_hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (_hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {α s : ℝ}
    (hα : 1 ≤ α) (hs : |s| ≤ 1) :
    Continuous (directionalLiftF P_X v α s) ∧
      MonotoneOn (directionalLiftF P_X v α s) (Icc 0 (radiusValStar P_X P_Y A v)) := by
  refine ⟨continuous_directionalLiftF P_X v (zero_le_one.trans hα) s, ?_⟩
  rintro r₁ ⟨hr₁0, hr₁_val⟩ r₂ ⟨hr₂0, hr₂_val⟩ hr₁₂
  by_cases hr₂_pos : r₂ ≤ 0
  · have hr_eq : r₁ = r₂ := le_antisymm hr₁₂ (hr₂_pos.trans hr₁0)
    rw [hr_eq]
  · push Not at hr₂_pos
    let θ := r₁ / r₂
    have hθ0 : 0 ≤ θ := div_nonneg hr₁0 hr₂_pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hr₂_pos).mpr hr₁₂)
    have hr₂_κ : |r₂| ≤ (kappaStar P_X v)⁻¹ := by
      rw [abs_of_pos hr₂_pos]; exact hr₂_val.trans (min_le_left _ _)
    have hpt (x : K) : (1 + s * r₁ * (v x / √(P_X x))) ^ α ≤
        (1 - θ) * 1 + θ * (1 + s * r₂ * (v x / √(P_X x))) ^ α := by
      have hcomb : (1 - θ) * 1 + θ * (1 + s * r₂ * (v x / √(P_X x))) =
          1 + s * r₁ * (v x / √(P_X x)) := by
        dsimp [θ]; field_simp [hr₂_pos.ne']; ring
      have hconv := (convexOn_rpow hα).2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
        (one_add_mul_div_sqrt_nonneg hPX hs hr₂_κ x) hθ1 hθ0 (by ring)
      dsimp [smul_eq_mul] at hconv
      rwa [hcomb, Real.one_rpow] at hconv
    have hsum : directionalLiftF P_X v α s r₁ ≤
        (1 - θ) * 1 + θ * directionalLiftF P_X v α s r₂ := by
      have hterm (x : K) :
          P_X x * ((1 - θ) * 1 + θ * (1 + s * r₂ * (v x / √(P_X x))) ^ α) =
            (1 - θ) * P_X x + θ * (P_X x * (1 + s * r₂ * (v x / √(P_X x))) ^ α) := by ring
      calc directionalLiftF P_X v α s r₁
          ≤ ∑ x, P_X x * ((1 - θ) * 1 + θ * (1 + s * r₂ * (v x / √(P_X x))) ^ α) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hPX.nonneg x)
        _ = (1 - θ) * 1 + θ * directionalLiftF P_X v α s r₂ := by
            unfold directionalLiftF
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hPX.sum_eq_one]
    have h1_le : 1 ≤ directionalLiftF P_X v α s r₂ :=
      one_le_directionalLiftF hPX hv_orth hα hs hr₂_κ
    have hmul := mul_le_mul_of_nonneg_left h1_le hθ1
    linarith

/-- Monotonicity of the joint directional lift function $r \mapsto \max_{s \in \{-1, +1\}} F_s(r)$
on $[0, r_{\mathrm{val}}^\star]$. -/
theorem monotoneOn_directionalLiftMax [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {α : ℝ} (hα : 1 ≤ α) :
    MonotoneOn (directionalLiftMax P_X v α) (Icc 0 (radiusValStar P_X P_Y A v)) := by
  have h1 :=
    (lem_line_search_continuous_nondecreasing hPX hPY hAdet hv_orth hα (s := 1) (by simp)).2
  have h2 :=
    (lem_line_search_continuous_nondecreasing hPX hPY hAdet hv_orth hα (s := -1) (by simp)).2
  exact fun r₁ hr₁ r₂ hr₂ hle ↦ max_le_max (h1 hr₁ hr₂ hle) (h2 hr₁ hr₂ hle)

/-- Set of exact line-search feasible scales
$\{r \in [0, r_{\mathrm{val}}^\star] : \max_{s \in \{-1, +1\}} F_s(r) \le e^{\alpha \epsilon}\}$
(Eq. `\eqref{exact-line-search}`). -/
def lineSearchFeasibleSet [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (α ε : ℝ) : Set ℝ :=
  {r ∈ Icc 0 (radiusValStar P_X P_Y A v) | directionalLiftMax P_X v α r ≤ Real.exp (α * ε)}

/-- Optimal exact line-search scale $t_\epsilon$ (Eq. `\eqref{exact-line-search}`, line 761). -/
noncomputable def lineSearchScale [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) (α ε : ℝ) : ℝ :=
  sSup (lineSearchFeasibleSet P_X P_Y A v α ε)

/-- **Lemma 3 (`\label{lem:line-search}`, Closed interval structure $[0, t_\epsilon]$ of exact
line-search feasible scales)**. -/
theorem lem_line_search_sublevel_eq_Icc [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε : ℝ} (hα : 1 ≤ α) (hε0 : 0 ≤ ε) :
    lineSearchScale P_X P_Y A v α ε ∈ lineSearchFeasibleSet P_X P_Y A v α ε ∧
      lineSearchFeasibleSet P_X P_Y A v α ε = Icc 0 (lineSearchScale P_X P_Y A v α ε) := by
  let S := lineSearchFeasibleSet P_X P_Y A v α ε
  have hr_val_pos : 0 < radiusValStar P_X P_Y A v := radiusValStar_pos hPX hPY hAdet hv.1
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr_val_pos.le⟩, by
    rw [directionalLiftMax_zero hPX.1]
    exact Real.one_le_exp (mul_nonneg (zero_le_one.trans hα) hε0)⟩
  have hS_bdd : BddAbove S := ⟨radiusValStar P_X P_Y A v, fun r hr ↦ hr.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Iic.preimage
      (continuous_directionalLiftMax P_X v (zero_le_one.trans hα)))
  have ht_mem : lineSearchScale P_X P_Y A v α ε ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  refine ⟨ht_mem, Set.ext fun r ↦ ⟨fun hr ↦ ⟨hr.1.1, le_csSup hS_bdd hr⟩, fun ⟨hr0, hrt⟩ ↦ ?_⟩⟩
  have hr_Icc : r ∈ Icc 0 (radiusValStar P_X P_Y A v) := ⟨hr0, hrt.trans ht_mem.1.2⟩
  exact ⟨hr_Icc, (monotoneOn_directionalLiftMax hPX hPY hAdet hv.2.1 hα hr_Icc ht_mem.1 hrt).trans
    ht_mem.2⟩

/-- **Lemma 3 (`\label{lem:line-search}`, Validity, feasibility, exact utility
$t_\epsilon^2 \sigma_{\max}^2(W)$, and comparison $r_-(\epsilon; \rho) \le t_\epsilon$)**. -/
theorem lem_line_search_valid_and_utility [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε : ℝ} (hα : 1 < α) (hε0 : 0 ≤ ε) :
    let t := lineSearchScale P_X P_Y A v α ε
    0 ≤ t ∧ t ≤ radiusValStar P_X P_Y A v ∧
      (∃ M : PosteriorMixture K (Fin 2) P_Y,
        M.p = binaryEquiprobable ∧
        M.q = binaryDirPosteriorY P_X P_Y A v t ∧
        IsColumnStochastic (bayesChannel P_Y M.p M.q) ∧
        IsAlphaLiftFeasible P_X A α ε M ∧
        chiSqInfo P_Y M.p M.q = t ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ∧
        t ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ≤ optimalChiSqUtility P_X P_Y A ε α) ∧
      (∀ ρ, 0 ≤ ρ → ρ < 1 → ε ≤ epsilonMax P_X P_Y A v α ρ →
        safeRadius P_X v α ε ρ ≤ t) := by
  intro t
  have ⟨ht_mem, hS_eq⟩ := lem_line_search_sublevel_eq_Icc hPX hPY hAdet hv hα.le hε0
  have ht0 : 0 ≤ t := ht_mem.1.1
  have ht_val : t ≤ radiusValStar P_X P_Y A v := ht_mem.1.2
  have hrY : |t| ≤ radiusYStar P_X P_Y A v := by
    rw [abs_of_nonneg ht0]; exact ht_val.trans (min_le_right _ _)
  let M := binaryDirPosteriorMixture hPY.1 hA hAdet hv.2.1 t hrY
  have hM_feas : IsAlphaLiftFeasible P_X A α ε M := by
    rw [isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M]
    intro u; refine ⟨M.q_prob u, ?_⟩
    change alphaLiftPow (M.posteriorX A u) P_X α ≤ Real.exp (α * ε)
    dsimp [M]; rw [binaryDirPosteriorMixture_posteriorX hPY.1 hA hAPY hAdet hv.2.1,
      alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF hPX v α t u]
    fin_cases u
    · exact (le_max_left _ _).trans ht_mem.2
    · exact (le_max_right _ _).trans ht_mem.2
  have hM_util : chiSqInfo P_Y M.p M.q = t ^ 2 * maxSingularValueW P_X P_Y A ^ 2 :=
    chiSqInfo_binaryDirPosteriorMixture hPY hA hAdet hv t hrY
  have hM_le_opt : t ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ≤
      optimalChiSqUtility P_X P_Y A ε α := by
    rw [← hM_util]
    exact chiSqInfo_le_optimalChiSqUtility hPY M hM_feas
  have h_safe (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : ε ≤ epsilonMax P_X P_Y A v α ρ) :
      safeRadius P_X v α ε ρ ≤ t := by
    let rSafe := safeRadius P_X v α ε ρ
    let MSafe := binarySafeMechanism hPX hPY hA hAdet hv hα hε0 hρ0 hρ1 hε
    have ⟨hpostX, _, hfeas_safe, _⟩ :=
      thm_feasible_channel_valid_and_private hPX hPY hA hAPY hAdet hv hα hε0 hρ0 hρ1 hε
    have hmem_safe :=
      (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε MSafe).mp hfeas_safe
    have hF_le : directionalLiftMax P_X v α rSafe ≤ Real.exp (α * ε) := by
      have h0 : directionalLiftF P_X v α 1 rSafe ≤ Real.exp (α * ε) := by
        have h : alphaLiftPow (MSafe.posteriorX A 0) P_X α ≤ Real.exp (α * ε) := (hmem_safe 0).2
        rwa [hpostX 0, alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF hPX v α rSafe 0] at h
      have h1 : directionalLiftF P_X v α (-1) rSafe ≤ Real.exp (α * ε) := by
        have h : alphaLiftPow (MSafe.posteriorX A 1) P_X α ≤ Real.exp (α * ε) := (hmem_safe 1).2
        rwa [hpostX 1, alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF hPX v α rSafe 1] at h
      exact max_le h0 h1
    have hr_in_S : rSafe ∈ lineSearchFeasibleSet P_X P_Y A v α ε :=
      ⟨⟨safeRadius_nonneg P_X v α ε ρ,
        safeRadius_le_radiusValStar hPX hPY hAdet hv.1 hα hε0 hρ0 hρ1 hε⟩, hF_le⟩
    rw [hS_eq] at hr_in_S; exact hr_in_S.2
  exact ⟨ht0, ht_val,
    ⟨M, rfl, rfl, M.isColumnStochastic_bayesChannel hPY, hM_feas, hM_util, hM_le_opt⟩, h_safe⟩

/-- Third-moment skewness coefficient $m_3 \triangleq \sum_x v^\star(x)^3 / \sqrt{P_X(x)}$
(Section III.A, line 789). -/
noncomputable def skewnessM3 (P_X v : K → ℝ) : ℝ :=
  ∑ x, v x ^ 3 / √(P_X x)

/-- **Lemma 3, Cubic specialization for $\alpha = 3$ (lines 789–793)**:
For $\alpha = 3$ and $s \in \{-1, +1\}$, $F_s(r) = 1 + 3 r^2 + s m_3 r^3$ and
$\max_{s \in \{-1, +1\}} F_s(r) = 1 + 3 r^2 + |m_3| r^3$ for $r \ge 0$. -/
theorem directionalLiftF_three {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1)
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (r : ℝ) :
    directionalLiftF P_X v 3 s r = 1 + 3 * r ^ 2 + s * skewnessM3 P_X v * r ^ 3 ∧
      (0 ≤ r → directionalLiftMax P_X v 3 r = 1 + 3 * r ^ 2 + |skewnessM3 P_X v| * r ^ 3) := by
  have hnorm_sq : ∑ x, (v x) ^ 2 = 1 := by
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  have horth_sum : ∑ x, √(P_X x) * v x = 0 := sum_sqrt_mul_eq_zero_of_inner_eq_zero hv_orth
  have hF (s' : ℝ) (hs' : s' = 1 ∨ s' = -1) :
      directionalLiftF P_X v 3 s' r = 1 + 3 * r ^ 2 + s' * skewnessM3 P_X v * r ^ 3 := by
    have hs'_sq : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
    have hs'_cube : s' ^ 3 = s' := by rcases hs' with rfl | rfl <;> norm_num
    have hpt (x : K) : P_X x * (1 + s' * r * (v x / √(P_X x))) ^ (3 : ℝ) =
        P_X x + 3 * s' * r * (√(P_X x) * v x) + 3 * s' ^ 2 * r ^ 2 * v x ^ 2 +
          s' ^ 3 * r ^ 3 * (v x ^ 3 / √(P_X x)) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : √(P_X x) * √(P_X x) = P_X x := Real.mul_self_sqrt (hPX.nonneg x)
      have hne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
      calc P_X x * (1 + s' * r * (v x / √(P_X x))) ^ 3
          = (√(P_X x) * √(P_X x)) * (1 + s' * r * (v x / √(P_X x))) ^ 3 := by rw [hsq]
        _ = (√(P_X x) * √(P_X x)) + 3 * s' * r * (√(P_X x) * v x) +
              3 * s' ^ 2 * r ^ 2 * v x ^ 2 + s' ^ 3 * r ^ 3 * (v x ^ 3 / √(P_X x)) := by
            field_simp [hne]; ring
        _ = P_X x + 3 * s' * r * (√(P_X x) * v x) + 3 * s' ^ 2 * r ^ 2 * v x ^ 2 +
              s' ^ 3 * r ^ 3 * (v x ^ 3 / √(P_X x)) := by rw [hsq]
    unfold directionalLiftF skewnessM3
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hPX.sum_eq_one, horth_sum, hnorm_sq,
      hs'_sq, hs'_cube]
    ring
  refine ⟨hF s hs, fun hr0 ↦ ?_⟩
  rw [directionalLiftMax, hF 1 (Or.inl rfl), hF (-1) (Or.inr rfl)]
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  rcases le_total 0 (skewnessM3 P_X v) with hm | hm
  · rw [abs_of_nonneg hm, max_eq_left] <;> nlinarith
  · rw [abs_of_nonpos hm, max_eq_right] <;> nlinarith

end Lemma3LineSearch

end Papers.arxiv_2610_13685
