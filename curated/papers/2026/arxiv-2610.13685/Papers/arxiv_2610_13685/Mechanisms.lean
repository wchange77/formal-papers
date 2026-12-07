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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2610_13685.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Release Mechanisms, $\chi^2$-Information, MI Comparison, and Problem `\eqref{problem}`

This module continues Section II of `arXiv:2610.13685v1`:
* Remark 2: exact lift–Rényi identity $D_\alpha(P_{X|U=u} \Vert P_X) = \frac{\alpha}{\alpha-1}
  \log \mathcal{L}^\alpha(X \to u)$, order monotonicity of $\alpha$-lift and Rényi divergence,
  dominance over relative entropy, and exact order-2 $\chi^2$ representation.
* Release mechanisms represented both as transition kernels $P_{U|Y}$ (with restriction of any
  column-stochastic channel to positive-probability output symbols, `main.tex:163`) and as
  posterior mixtures $(p_u, q_u)$ satisfying $\sum_u p_u q_u = P_Y$, Bayes posterior recovery
  `P_{U|Y}(u|y) P_Y(y) / p_u = q_u(y)`, and $P_{X|U=u} = A q_u$ (`\eqref{posterior-mixture}`,
  `\eqref{bayes-channel}`).
* Pearson $\chi^2$-information $\chi^2(Y; U)$, the posterior-variance identity
  $\chi^2(Y; U) = \sum_y \mathrm{Var}(P_{Y|U}(y|U)) / P_Y(y)$, the Bayes mean-square error
  reduction identity for indicator estimation, nonnegativity, and vanishing iff independence.
* Exact measure-theoretic bridges for `mutualInfoMix` to `InformationTheory.mutualInfo` and for
  `chiSqInfo` to `InformationTheory.chiSqDiv`, plus the second-order Taylor remainder bound
  `\eqref{mi-comparison}` comparing Shannon mutual information $I(Y; U)$ with
  $\frac{1}{2}\chi^2(Y; U)$.
* The $\alpha$-lift privacy design problem `\eqref{problem}` defined over arbitrary measurable
  posterior laws (covering both all finite alphabets and infinite-output channels as in
  `main.tex:246–251`), channel-mixture equivalence, and Remark 3 (anti-monotonicity of
  $V_{\chi^2}(\epsilon, \alpha)$ in $\alpha$).

## Main declarations

* `Papers.arxiv_2610_13685.renyiDivVec_eq_mul_log_alphaLift`,
  `Papers.arxiv_2610_13685.alphaLift_le_exp_iff_renyiDivVec_le`,
  `Papers.arxiv_2610_13685.alphaLift_mono`, `Papers.arxiv_2610_13685.renyiDivVec_mono`,
  `Papers.arxiv_2610_13685.klDivVec_le_renyiDivVec`,
  `Papers.arxiv_2610_13685.alphaLiftPow_two_eq_one_add_chiSqVec`,
  `Papers.arxiv_2610_13685.renyiDivVec_two_eq_log_one_add_chiSqVec`
* `Papers.arxiv_2610_13685.PosteriorMixture`, `Papers.arxiv_2610_13685.bayesChannel`,
  `Papers.arxiv_2610_13685.posteriorMixtureOfChannel`,
  `Papers.arxiv_2610_13685.posteriorMixtureOfChannelRestricted`,
  `Papers.arxiv_2610_13685.bayesChannel_mul_prior_div_eq`
* `Papers.arxiv_2610_13685.chiSqInfo`, `Papers.arxiv_2610_13685.chiSqInfo_eq_sum_var_div`,
  `Papers.arxiv_2610_13685.chiSqInfo_eq_sum_mse_reduction`,
  `Papers.arxiv_2610_13685.jointMixtureMeasure`,
  `Papers.arxiv_2610_13685.ofReal_mutualInfoMix_eq_mutualInfo`,
  `Papers.arxiv_2610_13685.ofReal_chiSqInfo_eq_chiSqDiv`,
  `Papers.arxiv_2610_13685.abs_mutualInfoMix_sub_half_chiSqInfo_le`
* `Papers.arxiv_2610_13685.phiAlpha`, `Papers.arxiv_2610_13685.feasiblePosteriors`,
  `Papers.arxiv_2610_13685.IsAlphaLiftFeasible`,
  `Papers.arxiv_2610_13685.IsAlphaLiftFeasibleChannel`,
  `Papers.arxiv_2610_13685.IsAlphaLiftFeasibleLaw`,
  `Papers.arxiv_2610_13685.optimalChiSqUtility`,
  `Papers.arxiv_2610_13685.optimalChiSqUtility_antitone_alpha`

## Source correspondence

* Section II in `main.tex` (`arXiv:2610.13685v1`),
  Equations `\eqref{mi-comparison}`, `\eqref{loc}`, `\eqref{problem}`,
  `\eqref{posterior-mixture}`, `\eqref{bayes-channel}`, and Remarks 2–3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Order monotonicity of $\alpha$-lift and Rényi divergence (Remark 2) -/

section LiftAndRenyiProperties

variable {X : Type*} [Fintype X]

/-- **Remark 2 (Lift–Rényi identity)**:
$D_\alpha(P_{X|U=u} \Vert P_X) = \frac{\alpha}{\alpha - 1} \log \mathcal{L}^\alpha(X \to u)$. -/
theorem renyiDivVec_eq_mul_log_alphaLift {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    renyiDivVec α P P_X = α / (α - 1) * Real.log (alphaLift P P_X α) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [renyiDivVec_def, alphaLift_def, Real.log_rpow (alphaLiftPow_pos hP hPX hα)]
  field_simp [hα0, hα1]

/-- **Remark 2 (Exact equivalence of $\alpha$-lift and Rényi privacy constraints)**:
$\mathcal{L}^\alpha(X \to u) \le e^\epsilon \iff D_\alpha(P_{X|U=u} \Vert P_X) \le
\frac{\alpha \epsilon}{\alpha - 1}$. -/
theorem alphaLift_le_exp_iff_renyiDivVec_le {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    alphaLift P P_X α ≤ Real.exp ε ↔ renyiDivVec α P P_X ≤ α * ε / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hL_pos : 0 < alphaLift P P_X α := alphaLift_pos hP hPX hα
  rw [renyiDivVec_eq_mul_log_alphaLift hP hPX hα, ← Real.log_le_log_iff hL_pos (Real.exp_pos ε),
    Real.log_exp]
  constructor
  · intro h
    calc α / (α - 1) * Real.log (alphaLift P P_X α)
        ≤ α / (α - 1) * ε := mul_le_mul_of_nonneg_left h (div_nonneg hα0.le hα1.le)
      _ = α * ε / (α - 1) := by ring
  · intro h
    have hmul : α / (α - 1) * Real.log (alphaLift P P_X α) ≤ α / (α - 1) * ε := by
      linarith [show α * ε / (α - 1) = α / (α - 1) * ε by ring]
    exact le_of_mul_le_mul_left hmul (div_pos hα0 hα1)

/-- **Remark 2 (Monotonicity of $\alpha$-lift in $\alpha$)**: for $1 < \alpha \le \beta$,
$\mathcal{L}^\alpha(X \to u) \le \mathcal{L}^\beta(X \to u)$. -/
theorem alphaLift_mono {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) :
    alphaLift P P_X α ≤ alphaLift P P_X β := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (β / α)) :=
    convexOn_rpow ((one_le_div hα0).mpr hαβ)
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := P_X)
    (p := fun x ↦ (P x / P_X x) ^ α) (fun x _ ↦ hPX.nonneg x) hPX.sum_eq_one
    (fun x _ ↦ Real.rpow_nonneg (div_nonneg (hP.1 x) (hPX.nonneg x)) α)
  have hpow : alphaLiftPow P P_X α ^ (β / α) ≤ alphaLiftPow P P_X β := by
    refine hjensen.trans_eq ?_
    simp only [alphaLiftPow_def, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (div_nonneg (hP.1 x) (hPX.nonneg x)), mul_div_cancel₀ _ hα0.ne']
  have h_exp : 1 / α = β / α * (1 / β) := by
    field_simp [hα0.ne', hβ0.ne']
  calc alphaLift P P_X α
      = (alphaLiftPow P P_X α ^ (β / α)) ^ (1 / β) := by
          rw [alphaLift_def, ← Real.rpow_mul (alphaLiftPow_pos hP hPX hα).le, h_exp]
    _ ≤ alphaLift P P_X β :=
          Real.rpow_le_rpow (Real.rpow_nonneg (alphaLiftPow_pos hP hPX hα).le _)
            hpow (by positivity)

/-- Monotonicity of finite-alphabet Rényi divergence in its order: for $1 < \alpha \le \beta$,
$D_\alpha(P \Vert Q) \le D_\beta(P \Vert Q)$. -/
theorem renyiDivVec_mono {P Q : X → ℝ} (hP : IsProbDist P)
    (hQ : IsStrictlyPositiveDist Q) {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) :
    renyiDivVec α P Q ≤ renyiDivVec β P Q := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β - 1 := sub_pos.mpr (hα.trans_le hαβ)
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ ((β - 1) / (α - 1))) :=
    convexOn_rpow ((one_le_div hα1).mpr (sub_le_sub_right hαβ 1))
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := P)
    (p := fun x ↦ (P x / Q x) ^ (α - 1)) (fun x _ ↦ hP.1 x) hP.2
    (fun x _ ↦ Real.rpow_nonneg (div_nonneg (hP.1 x) (hQ.nonneg x)) (α - 1))
  have h_rewrite : ∀ γ : ℝ, 1 < γ →
      ∑ x, P x * (P x / Q x) ^ (γ - 1) = alphaLiftPow P Q γ := by
    intro γ _
    simp only [alphaLiftPow_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (hP.1 x).eq_or_lt with hPx0 | hPx_pos
    · simp [← hPx0, Real.zero_rpow (by linarith : γ - 1 ≠ 0),
        Real.zero_rpow (by linarith : γ ≠ 0)]
    · have hratio_pos : 0 < P x / Q x := div_pos hPx_pos (hQ.pos x)
      calc P x * (P x / Q x) ^ (γ - 1)
          = Q x * ((P x / Q x) * (P x / Q x) ^ (γ - 1)) := by
              rw [← mul_assoc, mul_div_cancel₀ (P x) (hQ.ne_zero x)]
        _ = Q x * (P x / Q x) ^ γ := by
              congr 1
              nth_rw 1 [← Real.rpow_one (P x / Q x)]
              rw [← Real.rpow_add hratio_pos, add_sub_cancel]
  have hpow : alphaLiftPow P Q α ^ ((β - 1) / (α - 1)) ≤ alphaLiftPow P Q β := by
    rw [← h_rewrite α hα, ← h_rewrite β (hα.trans_le hαβ)]
    refine hjensen.trans_eq ?_
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (div_nonneg (hP.1 x) (hQ.nonneg x)),
      mul_div_cancel₀ _ hα1.ne']
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (alphaLiftPow_pos hP hQ hα) _) hpow
  rw [Real.log_rpow (alphaLiftPow_pos hP hQ hα)] at hlog
  rw [renyiDivVec_def, renyiDivVec_def]
  calc (α - 1)⁻¹ * Real.log (alphaLiftPow P Q α)
      = (β - 1)⁻¹ * ((β - 1) / (α - 1) * Real.log (alphaLiftPow P Q α)) := by
          field_simp [hα1.ne', hβ1.ne']
    _ ≤ (β - 1)⁻¹ * Real.log (alphaLiftPow P Q β) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ1.le)

/-- Relative entropy is bounded above by Rényi divergence of any order $\alpha > 1$:
$D(P \Vert Q) \le D_\alpha(P \Vert Q)$. -/
theorem klDivVec_le_renyiDivVec {P Q : X → ℝ} (hP : IsProbDist P)
    (hQ : IsStrictlyPositiveDist Q) {α : ℝ} (hα : 1 < α) :
    klDivVec P Q ≤ renyiDivVec α P Q := by
  classical
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let S : Finset X := Finset.univ.filter (fun x ↦ 0 < P x)
  have h_sum_P : ∑ x ∈ S, P x = 1 := by
    rw [← hP.2]
    refine Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (f := P)
      (Finset.filter_subset _ _) fun x _ hx ↦ ?_
    have hle : P x ≤ 0 := not_lt.mp (by simpa [S] using hx)
    exact le_antisymm hle (hP.1 x)
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hjensen := hconc.le_map_sum (t := S) (w := P)
    (p := fun x ↦ (P x / Q x) ^ (α - 1))
    (fun x hx ↦ (Finset.mem_filter.mp hx).2.le) h_sum_P
    (fun x hx ↦ Real.rpow_pos_of_pos (div_pos (Finset.mem_filter.mp hx).2 (hQ.pos x)) _)
  have h_lhs : ∑ x ∈ S, P x • Real.log ((P x / Q x) ^ (α - 1)) = (α - 1) * klDivVec P Q := by
    rw [klDivVec_def, Finset.mul_sum]
    have hsub : ∑ x ∈ S, P x * ((α - 1) * Real.log (P x / Q x)) =
        ∑ x, P x * ((α - 1) * Real.log (P x / Q x)) := by
      refine Finset.sum_subset (s₁ := S) (s₂ := Finset.univ)
        (f := fun x ↦ P x * ((α - 1) * Real.log (P x / Q x)))
        (Finset.filter_subset _ _) fun x _ hx ↦ ?_
      have h0 : P x = 0 := le_antisymm (not_lt.mp (by simpa [S] using hx)) (hP.1 x)
      simp [h0]
    calc ∑ x ∈ S, P x • Real.log ((P x / Q x) ^ (α - 1))
        = ∑ x ∈ S, P x * ((α - 1) * Real.log (P x / Q x)) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [smul_eq_mul,
              Real.log_rpow (div_pos (Finset.mem_filter.mp hx).2 (hQ.pos x))]
      _ = ∑ x, P x * ((α - 1) * Real.log (P x / Q x)) := hsub
      _ = ∑ x, (α - 1) * (P x * Real.log (P x / Q x)) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
  have h_rhs : ∑ x ∈ S, P x • (P x / Q x) ^ (α - 1) = alphaLiftPow P Q α := by
    rw [alphaLiftPow_def]
    refine (Finset.sum_subset (s₁ := S) (s₂ := Finset.univ)
      (f := fun x ↦ P x • (P x / Q x) ^ (α - 1))
      (Finset.filter_subset _ _) fun x _ hx ↦ ?_).trans ?_
    · have h0 : P x = 0 := le_antisymm (not_lt.mp (by simpa [S] using hx)) (hP.1 x)
      simp [h0]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases (hP.1 x).eq_or_lt with hPx0 | hPx_pos
      · simp [← hPx0, Real.zero_rpow (zero_lt_one.trans hα).ne']
      · have hratio_pos : 0 < P x / Q x := div_pos hPx_pos (hQ.pos x)
        rw [smul_eq_mul]
        calc P x * (P x / Q x) ^ (α - 1)
            = Q x * ((P x / Q x) * (P x / Q x) ^ (α - 1)) := by
                rw [← mul_assoc, mul_div_cancel₀ (P x) (hQ.ne_zero x)]
          _ = Q x * (P x / Q x) ^ α := by
                congr 1
                nth_rw 1 [← Real.rpow_one (P x / Q x)]
                rw [← Real.rpow_add hratio_pos, add_sub_cancel]
  rw [h_lhs, h_rhs] at hjensen
  rw [renyiDivVec_def]
  calc klDivVec P Q
      = (α - 1)⁻¹ * ((α - 1) * klDivVec P Q) := by
          rw [inv_mul_cancel_left₀ hα1.ne']
    _ ≤ (α - 1)⁻¹ * Real.log (alphaLiftPow P Q α) :=
          mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hα1.le)

/-- At order $\alpha = 2$, $\alphaLiftPow P Q 2 = 1 + \chi^2(P \Vert Q)$ and
$D_2(P \Vert Q) = \log(1 + \chi^2(P \Vert Q))$. -/
theorem alphaLiftPow_two_eq_one_add_chiSqVec {P Q : X → ℝ} (hP : IsProbDist P)
    (hQ : IsStrictlyPositiveDist Q) :
    alphaLiftPow P Q 2 = 1 + chiSqVec P Q := by
  rw [alphaLiftPow_def, chiSqVec_def]
  have h1 : ∑ x, Q x * (P x / Q x) ^ (2 : ℝ) = ∑ x, P x ^ 2 / Q x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.rpow_two, div_pow]
    have hQx : Q x ≠ 0 := hQ.ne_zero x
    field_simp [hQx]
  have h2 : ∑ x, (P x - Q x) ^ 2 / Q x = ∑ x, P x ^ 2 / Q x - 2 * ∑ x, P x + ∑ x, Q x := by
    calc ∑ x, (P x - Q x) ^ 2 / Q x
        = ∑ x, (P x ^ 2 / Q x - 2 * P x + Q x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hQx : Q x ≠ 0 := hQ.ne_zero x
            field_simp [hQx]
            ring
      _ = ∑ x, P x ^ 2 / Q x - 2 * ∑ x, P x + ∑ x, Q x := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, hP.2, hQ.sum_eq_one]
  ring

theorem renyiDivVec_two_eq_log_one_add_chiSqVec {P Q : X → ℝ} (hP : IsProbDist P)
    (hQ : IsStrictlyPositiveDist Q) :
    renyiDivVec 2 P Q = Real.log (1 + chiSqVec P Q) := by
  rw [renyiDivVec_def, alphaLiftPow_two_eq_one_add_chiSqVec hP hQ]
  ring

end LiftAndRenyiProperties

/-! ### Release mechanisms, Bayes channels, $\chi^2$-information, and Eq. `\eqref{mi-comparison}` -/

section MechanismsAndChiSqInfo

variable {X Y U : Type*}

/-- The Bayes channel kernel $P_{U|Y}(u|y) = p_u q_u(y) / P_Y(y)$ reconstructed from a posterior
mixture $(p_u, q_u)$ as in Eq. `\eqref{bayes-channel}`. -/
noncomputable def bayesChannel (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) : Matrix U Y ℝ :=
  Matrix.of fun u y ↦ p u * q u y / P_Y y

@[simp]
theorem bayesChannel_apply (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) (u : U) (y : Y) :
    bayesChannel P_Y p q u y = p u * q u y / P_Y y :=
  rfl

/-- Prior Bayes mean-square error $\mathbb{E}[(B_y - P_Y(y))^2] = P_Y(y)(1 - P_Y(y))$ for
estimating the indicator $B_y = \mathbf{1}\{Y = y\}$ without observing $U$. -/
def priorIndicatorMSE (P_Y : Y → ℝ) (y : Y) : ℝ :=
  P_Y y * (1 - P_Y y)

/-- A finite release mechanism represented in posterior-mixture coordinates $(p_u, q_u)_{u \in U}$
as in Eq. `\eqref{posterior-mixture}`: output weights $p \in \Delta_U$ and posteriors
$q_u \in \Delta_Y$ averaging to the prior $P_Y$. -/
@[ext]
structure PosteriorMixture (Y U : Type*) [Fintype Y] [Fintype U] (P_Y : Y → ℝ) where
  /-- Output probability distribution $p_u = P_U(u)$. -/
  p : U → ℝ
  /-- Posterior probability vectors $q_u = P_{Y|U=u}$. -/
  q : U → Y → ℝ
  /-- Output weights form a probability distribution on $U$. -/
  p_prob : IsProbDist p
  /-- Each posterior vector forms a probability distribution on $Y$. -/
  q_prob : ∀ u, IsProbDist (q u)
  /-- Law of total probability (barycenter constraint) $\sum_u p_u q_u = P_Y$. -/
  barycenter : ∀ y, ∑ u, p u * q u y = P_Y y

variable [Fintype Y] [Fintype U]

/-- Under the Markov chain $X - Y - U$, the induced $X$-posterior for output $u$ is
$P_{X|U=u} = A q_u$ (`\eqref{posterior-mixture}`). -/
def PosteriorMixture.posteriorX {P_Y : Y → ℝ} (M : PosteriorMixture Y U P_Y)
    (A : Matrix X Y ℝ) (u : U) : X → ℝ :=
  A *ᵥ M.q u

theorem PosteriorMixture.posteriorX_def {P_Y : Y → ℝ} (M : PosteriorMixture Y U P_Y)
    (A : Matrix X Y ℝ) (u : U) :
    M.posteriorX A u = A *ᵥ M.q u :=
  rfl

theorem PosteriorMixture.isProbDist_posteriorX [Fintype X] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (u : U) :
    IsProbDist (M.posteriorX A u) :=
  hA.isProbDist_mulVec (M.q_prob u)

theorem PosteriorMixture.barycenter_posteriorX {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) (A : Matrix X Y ℝ) {P_X : X → ℝ}
    (hAPY : A *ᵥ P_Y = P_X) (x : X) :
    ∑ u, M.p u * M.posteriorX A u x = P_X x := by
  calc ∑ u, M.p u * (A *ᵥ M.q u) x
      = ∑ u, M.p u * ∑ y, A x y * M.q u y := rfl
    _ = ∑ u, ∑ y, A x y * (M.p u * M.q u y) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y, A x y * ∑ u, M.p u * M.q u y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (A *ᵥ P_Y) x := by
          simp only [M.barycenter, Matrix.mulVec, dotProduct]
    _ = P_X x := congrFun hAPY x

/-- Any posterior mixture $(p_u, q_u)$ with strictly positive prior $P_Y$ induces a valid
column-stochastic channel $P_{U|Y}(u|y) = p_u q_u(y) / P_Y(y)$ whose marginal on $U$ is $p_u$ and
whose Bayes posterior is $q_u$. -/
theorem PosteriorMixture.isColumnStochastic_bayesChannel {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) (M : PosteriorMixture Y U P_Y) :
    IsColumnStochastic (bayesChannel P_Y M.p M.q) := by
  rw [isColumnStochastic_iff]
  refine ⟨fun u y ↦ div_nonneg (mul_nonneg (M.p_prob.1 u) ((M.q_prob u).1 y)) (hPY.nonneg y),
    fun y ↦ ?_⟩
  simp only [bayesChannel_apply, ← Finset.sum_div, M.barycenter y, div_self (hPY.ne_zero y)]

theorem PosteriorMixture.bayesChannel_mulVec_prior {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) (M : PosteriorMixture Y U P_Y) :
    bayesChannel P_Y M.p M.q *ᵥ P_Y = M.p := by
  ext u
  calc (bayesChannel P_Y M.p M.q *ᵥ P_Y) u
      = ∑ y, M.p u * M.q u y / P_Y y * P_Y y := rfl
    _ = ∑ y, M.p u * M.q u y :=
          Finset.sum_congr rfl fun y _ ↦ div_mul_cancel₀ _ (hPY.ne_zero y)
    _ = M.p u * ∑ y, M.q u y := (Finset.mul_sum _ _ _).symm
    _ = M.p u := by rw [(M.q_prob u).2, mul_one]

/-- Conversely, any column-stochastic channel $K = P_{U|Y}$ with strictly positive output weights
$p_u = (K P_Y)(u) > 0$ induces a `PosteriorMixture` with $q_u(y) = K(u|y) P_Y(y) / p_u$ whose
`bayesChannel` recovers $K$. -/
noncomputable def posteriorMixtureOfChannel {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {K : Matrix U Y ℝ} (hK : IsColumnStochastic K) (hp_pos : ∀ u, 0 < (K *ᵥ P_Y) u) :
    PosteriorMixture Y U P_Y where
  p := K *ᵥ P_Y
  q := fun u y ↦ K u y * P_Y y / (K *ᵥ P_Y) u
  p_prob := hK.isProbDist_mulVec hPY.1
  q_prob := fun u ↦ ⟨fun y ↦ div_nonneg (mul_nonneg (hK.nonneg u y) (hPY.nonneg y))
    (hp_pos u).le, by
      rw [← Finset.sum_div]
      exact div_self (hp_pos u).ne'⟩
  barycenter := fun y ↦ by
    calc ∑ u, (K *ᵥ P_Y) u * (K u y * P_Y y / (K *ᵥ P_Y) u)
        = ∑ u, K u y * P_Y y :=
            Finset.sum_congr rfl fun u _ ↦ mul_div_cancel₀ _ (hp_pos u).ne'
      _ = (∑ u, K u y) * P_Y y := (Finset.sum_mul _ _ _).symm
      _ = P_Y y := by rw [hK.col_sum y, one_mul]

/-- Bayes channel recovery: `bayesChannel` applied to `posteriorMixtureOfChannel` recovers `K`. -/
@[simp]
theorem bayesChannel_posteriorMixtureOfChannel {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {K : Matrix U Y ℝ} (hK : IsColumnStochastic K) (hp_pos : ∀ u, 0 < (K *ᵥ P_Y) u) :
    bayesChannel P_Y (posteriorMixtureOfChannel hPY hK hp_pos).p
      (posteriorMixtureOfChannel hPY hK hp_pos).q = K := by
  ext u y
  dsimp [bayesChannel, posteriorMixtureOfChannel]
  rw [mul_div_cancel₀ _ (hp_pos u).ne', mul_div_cancel_right₀ _ (hPY.ne_zero y)]

/-- Restriction of any column-stochastic channel $K = P_{U|Y}$ to its positive-probability output
symbols $\{u \in U : (K P_Y)(u) > 0\}$ (Section II, line 163), forming a `PosteriorMixture`. -/
noncomputable def posteriorMixtureOfChannelRestricted {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) {K : Matrix U Y ℝ} (hK : IsColumnStochastic K) :
    PosteriorMixture Y {u : U // 0 < (K *ᵥ P_Y) u} P_Y :=
  let _ : DecidablePred (fun u : U ↦ 0 < (K *ᵥ P_Y) u) := Classical.decPred _
  { p := fun u ↦ (K *ᵥ P_Y) u.1
    q := fun u y ↦ K u.1 y * P_Y y / (K *ᵥ P_Y) u.1
    p_prob := by
      have hp_nn : ∀ u : U, 0 ≤ (K *ᵥ P_Y) u := (hK.isProbDist_mulVec hPY.1).1
      refine ⟨fun u ↦ hp_nn u.1, ?_⟩
      have hsplit := Fintype.sum_subtype_add_sum_subtype
        (fun u : U ↦ 0 < (K *ᵥ P_Y) u) (fun u ↦ (K *ᵥ P_Y) u)
      have h0 : ∑ u : {u : U // ¬ 0 < (K *ᵥ P_Y) u}, (K *ᵥ P_Y) u.1 = 0 :=
        Finset.sum_eq_zero fun u _ ↦ le_antisymm (not_lt.mp u.2) (hp_nn u.1)
      linarith [hsplit, (hK.isProbDist_mulVec hPY.1).2]
    q_prob := fun u ↦ ⟨fun y ↦ div_nonneg (mul_nonneg (hK.nonneg u.1 y) (hPY.nonneg y)) u.2.le,
      by rw [← Finset.sum_div]; exact div_self u.2.ne'⟩
    barycenter := fun y ↦ by
      have h0 : ∀ u : U, ¬ 0 < (K *ᵥ P_Y) u → K u y = 0 := fun u hu ↦ by
        have hnn : 0 ≤ (K *ᵥ P_Y) u := (hK.isProbDist_mulVec hPY.1).1 u
        have heq0 : ∑ y', K u y' * P_Y y' = 0 := le_antisymm (not_lt.mp hu) hnn
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
          mul_nonneg (hK.nonneg u y') (hPY.nonneg y')).mp heq0 y (Finset.mem_univ y)
        exact (mul_eq_zero.mp hterm).resolve_right (hPY.ne_zero y)
      have hsum_pos :
          ∑ u : {u : U // 0 < (K *ᵥ P_Y) u}, (K *ᵥ P_Y) u.1 * (K u.1 y * P_Y y / (K *ᵥ P_Y) u.1) =
            ∑ u : {u : U // 0 < (K *ᵥ P_Y) u}, K u.1 y * P_Y y :=
        Finset.sum_congr rfl fun u _ ↦ mul_div_cancel₀ _ u.2.ne'
      have hsum_neg : ∑ u : {u : U // ¬ 0 < (K *ᵥ P_Y) u}, K u.1 y * P_Y y = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by rw [h0 u.1 u.2, zero_mul]
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun u : U ↦ 0 < (K *ᵥ P_Y) u)
        (fun u ↦ K u y * P_Y y)
      rw [hsum_pos]
      calc ∑ u : {u : U // 0 < (K *ᵥ P_Y) u}, K u.1 y * P_Y y
          = ∑ u : U, K u y * P_Y y := by linarith
        _ = (∑ u, K u y) * P_Y y := (Finset.sum_mul _ _ _).symm
        _ = P_Y y := by rw [hK.col_sum y, one_mul] }

/-- Bayes posterior recovery for a `PosteriorMixture`:
$P_{U|Y}(u|y) P_Y(y) / P_U(u) = q_u(y)$ whenever $P_U(u) > 0$ (`main.tex:1081`). -/
theorem bayesChannel_mul_prior_div_eq {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    (M : PosteriorMixture Y U P_Y) {u : U} (hpu : M.p u ≠ 0) (y : Y) :
    bayesChannel P_Y M.p M.q u y * P_Y y / M.p u = M.q u y := by
  rw [bayesChannel_apply, div_mul_cancel₀ _ (hPY.ne_zero y), mul_div_cancel_left₀ _ hpu]

/-- A column-stochastic channel `K : Matrix U Y ℝ` is $\alpha$-lift feasible if every positive-
probability output induces $P_{X|U=u} = A q_u$ with $\mathcal{L}^\alpha(X \to u) \le e^\epsilon$
(`main.tex:163`, Eq. `\eqref{local1}`). -/
def IsAlphaLiftFeasibleChannel [Fintype X] (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ)
    (α ε : ℝ) (K : Matrix U Y ℝ) : Prop :=
  ∀ u : {u : U // 0 < (K *ᵥ P_Y) u},
    alphaLift (A *ᵥ (fun y ↦ K u.1 y * P_Y y / (K *ᵥ P_Y) u.1)) P_X α ≤ Real.exp ε

/-- Pearson $\chi^2$-information $\chi^2(Y; U) = \sum_u P_U(u) \chi^2(P_{Y|U=u} \Vert P_Y)$. -/
noncomputable def chiSqInfo (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) : ℝ :=
  ∑ u, p u * chiSqVec (q u) P_Y

/-- Definitional expansion of `chiSqInfo`. -/
theorem chiSqInfo_def (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) :
    chiSqInfo P_Y p q = ∑ u, p u * chiSqVec (q u) P_Y :=
  rfl

/-- Channel $\chi^2$-information $\chi^2(Y; U)$ for an arbitrary column-stochastic channel `K`
restricted to its positive-probability outputs (`main.tex:163–167`). -/
noncomputable def channelChiSqInfo {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {K : Matrix U Y ℝ} (hK : IsColumnStochastic K) : ℝ :=
  chiSqInfo P_Y (posteriorMixtureOfChannelRestricted hPY hK).p
    (posteriorMixtureOfChannelRestricted hPY hK).q

/-- Posterior variance $\mathrm{Var}(P_{Y|U}(y|U)) = \sum_u P_U(u) (P_{Y|U}(y|u) - P_Y(y))^2$ of
symbol $y \in Y$. -/
def posteriorVar (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) (y : Y) : ℝ :=
  ∑ u, p u * (q u y - P_Y y) ^ 2

/-- Variance representation $\chi^2(Y; U) = \sum_y \mathrm{Var}(P_{Y|U}(y|U)) / P_Y(y)$
(Section II, lines 169–176). -/
theorem chiSqInfo_eq_sum_var_div {P_Y : Y → ℝ} (_hPY : IsStrictlyPositiveDist P_Y)
    (p : U → ℝ) (q : U → Y → ℝ) :
    chiSqInfo P_Y p q = ∑ y, posteriorVar P_Y p q y / P_Y y := by
  simp only [chiSqInfo, chiSqVec_def, posteriorVar, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Posterior Bayes mean-square error $\mathbb{E}[(B_y - P_{Y|U}(y|U))^2] =
\sum_u P_U(u) q_u(y)(1 - q_u(y))$ for estimating $B_y = \mathbf{1}\{Y = y\}$ from $U$. -/
def posteriorIndicatorMSE (p : U → ℝ) (q : U → Y → ℝ) (y : Y) : ℝ :=
  ∑ u, p u * (q u y * (1 - q u y))

/-- **Bayes MSE reduction interpretation of $\chi^2$-information** (Section II, lines 170–177):
$\chi^2(Y; U) = \sum_y \frac{1}{P_Y(y)} (\mathbb{E}[(B_y - P_Y(y))^2] -
\mathbb{E}[(B_y - P_{Y|U}(y|U))^2])$. -/
theorem chiSqInfo_eq_sum_mse_reduction {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    (M : PosteriorMixture Y U P_Y) :
    chiSqInfo P_Y M.p M.q =
      ∑ y, (priorIndicatorMSE P_Y y - posteriorIndicatorMSE M.p M.q y) / P_Y y := by
  rw [chiSqInfo_eq_sum_var_div hPY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  have h1 : ∑ u, M.p u * (M.q u y - P_Y y) ^ 2 =
      ∑ u, M.p u * (M.q u y) ^ 2 - 2 * P_Y y * ∑ u, M.p u * M.q u y +
        (P_Y y) ^ 2 * ∑ u, M.p u := by
    calc ∑ u, M.p u * (M.q u y - P_Y y) ^ 2
        = ∑ u, (M.p u * (M.q u y) ^ 2 - 2 * P_Y y * (M.p u * M.q u y) +
            (P_Y y) ^ 2 * M.p u) := Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u, M.p u * (M.q u y) ^ 2 - 2 * P_Y y * ∑ u, M.p u * M.q u y +
            (P_Y y) ^ 2 * ∑ u, M.p u := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
  have h2 : posteriorIndicatorMSE M.p M.q y =
      ∑ u, M.p u * M.q u y - ∑ u, M.p u * (M.q u y) ^ 2 := by
    calc ∑ u, M.p u * (M.q u y * (1 - M.q u y))
        = ∑ u, (M.p u * M.q u y - M.p u * (M.q u y) ^ 2) :=
            Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u, M.p u * M.q u y - ∑ u, M.p u * (M.q u y) ^ 2 :=
            Finset.sum_sub_distrib _ _
  dsimp [posteriorVar, priorIndicatorMSE]
  rw [h1, h2, M.barycenter y, M.p_prob.2]
  ring

/-- Nonnegativity of $\chi^2$-information. -/
theorem chiSqInfo_nonneg {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {p : U → ℝ} (hp : IsProbDist p) (q : U → Y → ℝ) :
    0 ≤ chiSqInfo P_Y p q :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (hp.1 u) (chiSqVec_nonneg hPY (q u))

/-- Nonnegativity and vanishing characterization of $\chi^2(Y; U)$ (Section II, line 177):
$\chi^2(Y; U) = 0$ if and only if every positive-probability posterior equals $P_Y$. -/
theorem chiSqInfo_eq_zero_iff {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {p : U → ℝ} (hp : IsProbDist p) {q : U → Y → ℝ} :
    chiSqInfo P_Y p q = 0 ↔ ∀ u, 0 < p u → q u = P_Y := by
  rw [chiSqInfo, Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ ↦ mul_nonneg (hp.1 u) (chiSqVec_nonneg hPY (q u)))]
  refine ⟨fun h u hpu ↦ ?_, fun h u _ ↦ ?_⟩
  · have hu := mul_eq_zero.mp (h u (Finset.mem_univ u))
    rcases hu with hpu0 | hchi
    · exact False.elim (hpu.ne' hpu0)
    · exact (chiSqVec_eq_zero_iff hPY).mp hchi
  · rcases (hp.1 u).eq_or_lt with hpu0 | hpu_pos
    · simp [← hpu0]
    · simp [h u hpu_pos]

/-- Shannon mutual information $I(Y; U) = \sum_u P_U(u) D(P_{Y|U=u} \Vert P_Y)$ of a posterior
mixture. -/
noncomputable def mutualInfoMix (P_Y : Y → ℝ) (p : U → ℝ) (q : U → Y → ℝ) : ℝ :=
  ∑ u, p u * klDivVec (q u) P_Y

/-- Joint probability measure $P_{YU} = \sum_{y, u} p_u q_u(y) \delta_{(y, u)}$ on $Y \times U$
induced by a posterior mixture $(p_u, q_u)$. -/
noncomputable def jointMixtureMeasure [MeasurableSpace Y] [MeasurableSpace U]
    (p : U → ℝ) (q : U → Y → ℝ) : Measure (Y × U) :=
  ∑ z : Y × U, ENNReal.ofReal (p z.2 * q z.2 z.1) • Measure.dirac z

private lemma jointMixtureMeasure_singleton [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    (p : U → ℝ) (q : U → Y → ℝ) (z : Y × U) :
    jointMixtureMeasure p q {z} = ENNReal.ofReal (p z.2 * q z.2 z.1) := by
  classical
  have haux : ∀ s : Finset (Y × U),
      (∑ b ∈ s, ENNReal.ofReal (p b.2 * q b.2 b.1) • Measure.dirac b) {z} =
        if z ∈ s then ENNReal.ofReal (p z.2 * q z.2 z.1) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton z)]
      by_cases hza : z = a
      · subst hza; simp [ha]
      · simp [Set.mem_singleton_iff, hza, Ne.symm hza]
  simpa [jointMixtureMeasure] using haux Finset.univ

/-- A `PosteriorMixture` induces a probability measure `jointMixtureMeasure M.p M.q` on
$Y \times U$. -/
theorem isProbabilityMeasure_jointMixtureMeasure [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    {p : U → ℝ} (hp : IsProbDist p) {q : U → Y → ℝ} (hq : ∀ u, IsProbDist (q u)) :
    IsProbabilityMeasure (jointMixtureMeasure p q) := by
  constructor
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [jointMixtureMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg (hp.1 z.2) ((hq z.2).1 z.1))]
  have hsum : ∑ z : Y × U, p z.2 * q z.2 z.1 = 1 := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ u : U, ∑ y : Y, p u * q u y
        = ∑ u : U, p u * ∑ y : Y, q u y :=
            Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [(hq _).2, hp.2]
  rw [hsum, ENNReal.ofReal_one]

private lemma jointMixtureMeasure_fst [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    {P_Y : Y → ℝ} {p : U → ℝ} (hp : IsProbDist p) {q : U → Y → ℝ} (hq : ∀ u, IsProbDist (q u))
    (hbary : ∀ y, ∑ u, p u * q u y = P_Y y) :
    (jointMixtureMeasure p q).fst = pmfMeasure P_Y := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.fst_apply (MeasurableSet.singleton y), pmfMeasure_apply_singleton]
  have hset : Prod.fst ⁻¹' {y} =
      ((Finset.univ.image (fun u : U ↦ (y, u)) : Finset (Y × U)) : Set (Y × U)) := by
    ext z; simp only [mem_preimage, mem_singleton_iff, Finset.coe_image, Finset.mem_coe,
      Finset.mem_univ, true_and, mem_image]
    exact ⟨fun hz ↦ ⟨z.2, Prod.ext hz.symm rfl⟩, fun ⟨u, hu⟩ ↦ (congrArg Prod.fst hu).symm⟩
  rw [hset, ← sum_measure_singleton, Finset.sum_image (fun u₁ _ u₂ _ h ↦ (Prod.mk.inj h).2)]
  simp only [jointMixtureMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ mul_nonneg (hp.1 u) ((hq u).1 y)), hbary y]

private lemma jointMixtureMeasure_snd [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    {p : U → ℝ} (hp : IsProbDist p) {q : U → Y → ℝ} (hq : ∀ u, IsProbDist (q u)) :
    (jointMixtureMeasure p q).snd = pmfMeasure p := by
  classical
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [Measure.snd_apply (MeasurableSet.singleton u), pmfMeasure_apply_singleton]
  have hset : Prod.snd ⁻¹' {u} =
      ((Finset.univ.image (fun y : Y ↦ (y, u)) : Finset (Y × U)) : Set (Y × U)) := by
    ext z; simp only [mem_preimage, mem_singleton_iff, Finset.coe_image, Finset.mem_coe,
      Finset.mem_univ, true_and, mem_image]
    exact ⟨fun hz ↦ ⟨z.1, Prod.ext rfl hz.symm⟩, fun ⟨y, hy⟩ ↦ (congrArg Prod.snd hy).symm⟩
  rw [hset, ← sum_measure_singleton, Finset.sum_image (fun y₁ _ y₂ _ h ↦ (Prod.mk.inj h).1)]
  simp only [jointMixtureMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (hp.1 u) ((hq u).1 y)),
    ← Finset.mul_sum, (hq u).2, mul_one]

/-- Exact measure-theoretic bridge equating `mutualInfoMix` with `InformationTheory.mutualInfo`
on the joint measure `jointMixtureMeasure M.p M.q`. -/
theorem ofReal_mutualInfoMix_eq_mutualInfo [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) (M : PosteriorMixture Y U P_Y) :
    ENNReal.ofReal (mutualInfoMix P_Y M.p M.q) =
      InformationTheory.mutualInfo (jointMixtureMeasure M.p M.q) := by
  classical
  have : IsProbabilityMeasure (jointMixtureMeasure M.p M.q) :=
    isProbabilityMeasure_jointMixtureMeasure M.p_prob M.q_prob
  have : IsProbabilityMeasure (pmfMeasure P_Y) := isProbabilityMeasure_pmfMeasure hPY.1
  have : IsProbabilityMeasure (pmfMeasure M.p) := isProbabilityMeasure_pmfMeasure M.p_prob
  rw [InformationTheory.mutualInfo_def, jointMixtureMeasure_fst M.p_prob M.q_prob M.barycenter,
    jointMixtureMeasure_snd M.p_prob M.q_prob]
  let Pmat : Matrix Y U ℝ := Matrix.of (fun y u ↦ M.p u * M.q u y)
  let Kmat : Matrix Y U ℝ := Matrix.of (fun y u ↦ P_Y y * M.p u)
  have hpi : ∀ y u, (jointMixtureMeasure M.p M.q).real {(y, u)} = Pmat y u := fun y u ↦ by
    rw [Measure.real, jointMixtureMeasure_singleton,
      ENNReal.toReal_ofReal (mul_nonneg (M.p_prob.1 u) ((M.q_prob u).1 y))]; rfl
  have hR : ∀ y u, ((pmfMeasure P_Y).prod (pmfMeasure M.p)).real {(y, u)} = Kmat y u :=
    fun y u ↦ by
      rw [Measure.real, Set.singleton_prod_singleton.symm, Measure.prod_prod,
        pmfMeasure_apply_singleton, pmfMeasure_apply_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hPY.nonneg y), ENNReal.toReal_ofReal (M.p_prob.1 u)]; rfl
  have hPK : ∀ y u, Kmat y u = 0 → Pmat y u = 0 := fun y u hK ↦ by
    dsimp [Kmat, Pmat] at hK ⊢
    rcases mul_eq_zero.mp hK with hPYy | hpu
    · exact False.elim (hPY.ne_zero y hPYy)
    · simp [hpu]
  rw [Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton _ _ Pmat Kmat
    hpi hR hPK]
  have hmass :
      Pmat.relEntropy Kmat + ((pmfMeasure P_Y).prod (pmfMeasure M.p)).real Set.univ -
        (jointMixtureMeasure M.p M.q).real Set.univ = Pmat.relEntropy Kmat := by
    simp [Measure.real]
  rw [hmass]
  congr 1
  simp only [mutualInfoMix, klDivVec_def, Finset.mul_sum]
  rw [Matrix.relEntropy_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [Pmat, Kmat]
  rcases (M.p_prob.1 u).eq_or_lt with hpu0 | hpu_pos
  · simp [← hpu0]
  · rcases ((M.q_prob u).1 y).eq_or_lt with hqy0 | hqy_pos
    · simp [← hqy0]
    · have hlog : Real.log (M.q u y / P_Y y) =
          Real.log (M.p u * M.q u y) - Real.log (P_Y y * M.p u) := by
        rw [Real.log_mul hpu_pos.ne' hqy_pos.ne', Real.log_mul (hPY.ne_zero y) hpu_pos.ne',
          Real.log_div hqy_pos.ne' (hPY.ne_zero y)]
        ring
      rw [hlog]; ring

/-- Exact measure-theoretic bridge equating `chiSqInfo` with
`InformationTheory.chiSqDiv (jointMixtureMeasure M.p M.q) ((pmfMeasure P_Y).prod (pmfMeasure M.p))`
(`main.tex:166`). -/
theorem ofReal_chiSqInfo_eq_chiSqDiv [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) (M : PosteriorMixture Y U P_Y) :
    ENNReal.ofReal (chiSqInfo P_Y M.p M.q) =
      InformationTheory.chiSqDiv (jointMixtureMeasure M.p M.q)
        ((pmfMeasure P_Y).prod (pmfMeasure M.p)) := by
  classical
  have : IsProbabilityMeasure (jointMixtureMeasure M.p M.q) :=
    isProbabilityMeasure_jointMixtureMeasure M.p_prob M.q_prob
  have : IsProbabilityMeasure (pmfMeasure P_Y) := isProbabilityMeasure_pmfMeasure hPY.1
  have : IsProbabilityMeasure (pmfMeasure M.p) := isProbabilityMeasure_pmfMeasure M.p_prob
  let R : Measure (Y × U) := (pmfMeasure P_Y).prod (pmfMeasure M.p)
  have hR_sing : ∀ z : Y × U, R {z} = ENNReal.ofReal (P_Y z.1 * M.p z.2) := fun z ↦ by
    dsimp [R]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      pmfMeasure_apply_singleton, pmfMeasure_apply_singleton,
      ← ENNReal.ofReal_mul (hPY.nonneg z.1)]
  have hac : jointMixtureMeasure M.p M.q ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hRs ↦ ?_
    have hs_fin : s = ((Finset.univ.filter (· ∈ s) : Finset (Y × U)) : Set (Y × U)) := by
      ext z; simp
    rw [hs_fin, ← sum_measure_singleton]
    rw [hs_fin, ← sum_measure_singleton, Finset.sum_eq_zero_iff] at hRs
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hRz0 := hRs z hz
    rw [hR_sing z, ENNReal.ofReal_eq_zero] at hRz0
    have hmul0 : P_Y z.1 * M.p z.2 = 0 :=
      le_antisymm hRz0 (mul_nonneg (hPY.nonneg z.1) (M.p_prob.1 z.2))
    have hp0 : M.p z.2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (hPY.ne_zero z.1)
    simp [jointMixtureMeasure_singleton, hp0]
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype, Fintype.sum_prod_type_right,
    chiSqInfo, ENNReal.ofReal_sum_of_nonneg
      (fun u _ ↦ mul_nonneg (M.p_prob.1 u) (chiSqVec_nonneg hPY (M.q u)))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases (M.p_prob.1 u).eq_or_lt with hpu0 | hpu_pos
  · simp only [← hpu0, zero_mul, ENNReal.ofReal_zero]
    symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hRy : R {(y, u)} = 0 := by simp [hR_sing (y, u), ← hpu0]
    simp [hRy]
  · have hRne : ∀ y : Y, R {(y, u)} ≠ 0 := fun y ↦ by
      rw [hR_sing (y, u)]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (hPY.pos y) hpu_pos)).ne'
    have hrn : ∀ y : Y,
        ((jointMixtureMeasure M.p M.q).rnDeriv R (y, u)).toReal = M.q u y / P_Y y := fun y ↦ by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hRne y) (measure_ne_top _ _),
        jointMixtureMeasure_singleton, hR_sing (y, u), ENNReal.toReal_div,
        ENNReal.toReal_ofReal (mul_nonneg hpu_pos.le ((M.q_prob u).1 y)),
        ENNReal.toReal_ofReal (mul_nonneg (hPY.nonneg y) hpu_pos.le)]
      field_simp [hpu_pos.ne', hPY.ne_zero y]
    rw [chiSqVec_def, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
        mul_nonneg hpu_pos.le (div_nonneg (sq_nonneg _) (hPY.nonneg y)))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hrn y, hR_sing (y, u), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hPy : P_Y y ≠ 0 := hPY.ne_zero y
    field_simp [hPy]

/-- **Local mutual-information comparison (Eq. `\eqref{mi-comparison}`)**: if
$g_u(y) = q_u(y)/P_Y(y) - 1$ satisfies $|g_u(y)| \le \delta < 1$ for all $u, y$, then
$|I(Y; U) - \frac{1}{2}\chi^2(Y; U)| \le \frac{\delta}{6(1 - \delta)^2}\chi^2(Y; U)$. -/
theorem abs_mutualInfoMix_sub_half_chiSqInfo_le {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    (M : PosteriorMixture Y U P_Y) {δ : ℝ} (hδ1 : δ < 1)
    (hg : ∀ u y, |M.q u y / P_Y y - 1| ≤ δ) :
    |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q| ≤
      δ / (6 * (1 - δ) ^ 2) * chiSqInfo P_Y M.p M.q := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t)
  let f₁ : ℝ → ℝ := fun t ↦ Real.log (1 + t) + 1
  let f₂ : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let f₃ : ℝ → ℝ := fun t ↦ -((1 + t) ^ 2)⁻¹
  have h_pos_on : ∀ s ∈ Icc (-δ) δ, 0 < 1 + s := fun s hs ↦ by linarith [hs.1]
  have hf₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt f (f₁ s) s := fun s hs ↦ by
    have hpos : 1 + s ≠ 0 := (h_pos_on s hs).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
      h1.log hpos
    convert h1.mul h2 using 1
    dsimp [f₁]
    field_simp [hpos]
  have hf₂ : ∀ s ∈ Icc (-δ) δ, HasDerivAt f₁ (f₂ s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
      h1.log (h_pos_on s hs).ne'
    simpa [f₁, f₂, one_div] using h2.add_const 1
  have hf₃ : ∀ s ∈ Icc (-δ) δ, HasDerivAt f₂ (f₃ s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    convert h1.inv (h_pos_on s hs).ne' using 1
    dsimp [f₃]
    ring
  have hbound : ∀ s ∈ Icc (-δ) δ, |f₃ s| ≤ ((1 - δ) ^ 2)⁻¹ := fun s hs ↦ by
    dsimp [f₃]
    rw [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg _)]
    exact inv_anti₀ (sq_pos_of_pos h1δ)
      (pow_le_pow_left₀ h1δ.le (by linarith [hs.1]) 2)
  have h_per_u : ∀ u, |klDivVec (M.q u) P_Y - 1 / 2 * chiSqVec (M.q u) P_Y| ≤
      δ / (6 * (1 - δ) ^ 2) * chiSqVec (M.q u) P_Y := by
    intro u
    let g : Y → ℝ := fun y ↦ M.q u y / P_Y y - 1
    have h_sum_g : ∑ y, P_Y y * g y = 0 := by
      calc ∑ y, P_Y y * (M.q u y / P_Y y - 1)
          = ∑ y, (M.q u y - P_Y y) := Finset.sum_congr rfl fun y _ ↦ by
              rw [mul_sub, mul_div_cancel₀ _ (hPY.ne_zero y), mul_one]
        _ = ∑ y, M.q u y - ∑ y, P_Y y := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [(M.q_prob u).2, hPY.sum_eq_one, sub_self]
    have h_sum_g2 : ∑ y, P_Y y * (g y) ^ 2 = chiSqVec (M.q u) P_Y := by
      rw [chiSqVec_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [g]
      have hPy : P_Y y ≠ 0 := hPY.ne_zero y
      field_simp [hPy]
    have h_kl : klDivVec (M.q u) P_Y = ∑ y, P_Y y * f (g y) := by
      rw [klDivVec_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [f, g]
      rw [add_sub_cancel, ← mul_assoc, mul_div_cancel₀ _ (hPY.ne_zero y)]
    have h_diff : klDivVec (M.q u) P_Y - 1 / 2 * chiSqVec (M.q u) P_Y =
        ∑ y, P_Y y * (f (g y) - (g y + 1 / 2 * (g y) ^ 2)) := by
      rw [h_kl, ← h_sum_g2]
      calc ∑ y, P_Y y * f (g y) - 1 / 2 * ∑ y, P_Y y * (g y) ^ 2
          = ∑ y, P_Y y * f (g y) - ∑ y, P_Y y * g y - 1 / 2 * ∑ y, P_Y y * (g y) ^ 2 := by
              rw [h_sum_g, sub_zero]
        _ = ∑ y, P_Y y * (f (g y) - (g y + 1 / 2 * (g y) ^ 2)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h_diff, ← h_sum_g2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [abs_mul, abs_of_pos (hPY.pos y), ← mul_assoc, mul_comm (δ / _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hPY.nonneg y)
    have hgy_mem : g y ∈ Icc (-δ) δ := abs_le.mp (hg u y)
    have htaylor := abs_sub_taylor2_le_of_abs_deriv3_le hf₁ hf₂ hf₃ hbound hgy_mem
    have hf0 : f 0 + f₁ 0 * g y + f₂ 0 / 2 * (g y) ^ 2 = g y + 1 / 2 * (g y) ^ 2 := by
      simp [f, f₁, f₂]
    rw [hf0] at htaylor
    calc |f (g y) - (g y + 1 / 2 * (g y) ^ 2)|
        ≤ ((1 - δ) ^ 2)⁻¹ / 6 * |g y| ^ 3 := htaylor
      _ = ((1 - δ) ^ 2)⁻¹ / 6 * |g y| * (g y) ^ 2 := by
          rw [pow_three, ← sq_abs (g y), sq]
          ring
      _ ≤ ((1 - δ) ^ 2)⁻¹ / 6 * δ * (g y) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hg u y) (by positivity)) (sq_nonneg _)
      _ = δ / (6 * (1 - δ) ^ 2) * (g y) ^ 2 := by
          field_simp [h1δ.ne']
  calc |mutualInfoMix P_Y M.p M.q - 1 / 2 * chiSqInfo P_Y M.p M.q|
      = |∑ u, M.p u * (klDivVec (M.q u) P_Y - 1 / 2 * chiSqVec (M.q u) P_Y)| := by
          dsimp [mutualInfoMix, chiSqInfo]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ ∑ u, |M.p u * (klDivVec (M.q u) P_Y - 1 / 2 * chiSqVec (M.q u) P_Y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, M.p u * (δ / (6 * (1 - δ) ^ 2) * chiSqVec (M.q u) P_Y) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (M.p_prob.1 u)]
          exact mul_le_mul_of_nonneg_left (h_per_u u) (M.p_prob.1 u)
    _ = δ / (6 * (1 - δ) ^ 2) * chiSqInfo P_Y M.p M.q := by
          dsimp [chiSqInfo]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring

end MechanismsAndChiSqInfo

/-! ### The $\alpha$-lift privacy constraint and design problem `\eqref{problem}` -/

section ProblemFormulation

variable {X Y U : Type*} [Fintype X] [Fintype Y]

/-- The convex potential $\Phi_\alpha(q) = \sum_x P_X(x) ((Aq)(x)/P_X(x))^\alpha =
(\mathcal{L}^\alpha(X \to u))^\alpha$ for a posterior $q \in \Delta_Y$ under leakage matrix
$A = P_{X|Y}$. -/
noncomputable def phiAlpha (P_X : X → ℝ) (A : Matrix X Y ℝ) (α : ℝ) (q : Y → ℝ) : ℝ :=
  alphaLiftPow (A *ᵥ q) P_X α

/-- Definitional expansion of `phiAlpha`. -/
theorem phiAlpha_eq_alphaLiftPow (P_X : X → ℝ) (A : Matrix X Y ℝ) (α : ℝ) (q : Y → ℝ) :
    phiAlpha P_X A α q = alphaLiftPow (A *ᵥ q) P_X α :=
  rfl

/-- Sum formula for `phiAlpha`. -/
theorem phiAlpha_def (P_X : X → ℝ) (A : Matrix X Y ℝ) (α : ℝ) (q : Y → ℝ) :
    phiAlpha P_X A α q = ∑ x, P_X x * ((A *ᵥ q) x / P_X x) ^ α :=
  rfl

/-- The exact feasible-posterior set
$\mathcal{Q}_\epsilon = \{q \in \Delta_Y : \Phi_\alpha(q) \le e^{\alpha \epsilon}\}$
from Proposition 1 and Section III.D (`\mathcal{Q}_\epsilon^{\mathrm{ex}}`). -/
def feasiblePosteriors (P_X : X → ℝ) (A : Matrix X Y ℝ) (α ε : ℝ) : Set (Y → ℝ) :=
  {q | IsProbDist q ∧ phiAlpha P_X A α q ≤ Real.exp (α * ε)}

/-- Membership characterization of `feasiblePosteriors`. -/
@[simp]
theorem mem_feasiblePosteriors_iff {P_X : X → ℝ} {A : Matrix X Y ℝ} {α ε : ℝ} {q : Y → ℝ} :
    q ∈ feasiblePosteriors P_X A α ε ↔
      IsProbDist q ∧ phiAlpha P_X A α q ≤ Real.exp (α * ε) :=
  Iff.rfl

/-- Equivalence between `alphaLift (A *ᵥ q) P_X α ≤ Real.exp ε` and
`phiAlpha P_X A α q ≤ Real.exp (α * ε)` for `1 < α`. -/
theorem alphaLift_le_exp_iff_phiAlpha_le {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) {q : Y → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    alphaLift (A *ᵥ q) P_X α ≤ Real.exp ε ↔ phiAlpha P_X A α q ≤ Real.exp (α * ε) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hAq : IsProbDist (A *ᵥ q) := hA.isProbDist_mulVec hq
  have hL_pos : 0 < alphaLift (A *ᵥ q) P_X α := alphaLift_pos hAq hPX hα
  rw [← Real.rpow_le_rpow_iff hL_pos.le (Real.exp_pos ε).le hα0,
    alphaLift_rpow_eq_alphaLiftPow hAq hPX hα, ← Real.exp_mul, mul_comm ε α]
  rfl

/-- A posterior mixture `M : PosteriorMixture Y U P_Y` satisfies the point-wise $\alpha$-lift
constraint `\eqref{local1}` if $\mathcal{L}^\alpha(X \to u) \le e^\epsilon$ for all $u \in U$. -/
def IsAlphaLiftFeasible [Fintype U] {P_Y : Y → ℝ} (P_X : X → ℝ) (A : Matrix X Y ℝ) (α ε : ℝ)
    (M : PosteriorMixture Y U P_Y) : Prop :=
  ∀ u, alphaLift (M.posteriorX A u) P_X α ≤ Real.exp ε

/-- A column-stochastic channel `K` is $\alpha$-lift feasible iff its positive-output mixture
`posteriorMixtureOfChannelRestricted hPY hK` is $\alpha$-lift feasible. -/
theorem isAlphaLiftFeasibleChannel_iff [Fintype U] {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {P_X : X → ℝ} {A : Matrix X Y ℝ} {α ε : ℝ} {K : Matrix U Y ℝ}
    (_hK : IsColumnStochastic K) :
    IsAlphaLiftFeasibleChannel P_X P_Y A α ε K ↔
      IsAlphaLiftFeasible P_X A α ε (posteriorMixtureOfChannelRestricted hPY _hK) :=
  Iff.rfl

/-- Point-wise $\alpha$-lift feasibility of `M` is equivalent to every posterior `M.q u` lying in
`feasiblePosteriors P_X A α ε`. -/
theorem isAlphaLiftFeasible_iff_mem_feasiblePosteriors [Fintype U] {P_Y : Y → ℝ} {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {A : Matrix X Y ℝ} (hA : IsColumnStochastic A)
    {α : ℝ} (hα : 1 < α) (ε : ℝ) (M : PosteriorMixture Y U P_Y) :
    IsAlphaLiftFeasible P_X A α ε M ↔ ∀ u, M.q u ∈ feasiblePosteriors P_X A α ε := by
  refine ⟨fun h u ↦ ⟨M.q_prob u, ?_⟩, fun h u ↦ ?_⟩
  · exact (alphaLift_le_exp_iff_phiAlpha_le hPX hA (M.q_prob u) hα ε).mp (h u)
  · exact (alphaLift_le_exp_iff_phiAlpha_le hPX hA (M.q_prob u) hα ε).mpr (h u).2

/-- General measurable posterior law feasibility on the posterior simplex $\Delta_Y$: a Borel
probability measure $\mu$ on `Y → ℝ` is $\alpha$-lift feasible for prior $P_Y$ if $\mu$-almost every
posterior $q$ lies in $\Delta_Y$ and satisfies $\mathcal{L}^\alpha(A q \Vert P_X) \le e^\epsilon$,
with barycenter $\int q\,d\mu(q) = P_Y$ (covering arbitrary finite and infinite output alphabets as
in `main.tex:246–251`). -/
def IsAlphaLiftFeasibleLaw (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ) (α ε : ℝ)
    (μ : Measure (Y → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ᵐ q ∂μ, IsProbDist q ∧ alphaLift (A *ᵥ q) P_X α ≤ Real.exp ε) ∧
    (∫ q, q ∂μ) = P_Y

/-- The $\chi^2$-utility $\int \chi^2(q \Vert P_Y)\,d\mu(q)$ of a posterior law `μ`. -/
noncomputable def lawChiSqUtility (P_Y : Y → ℝ) (μ : Measure (Y → ℝ)) : ℝ :=
  ∫ q, chiSqVec q P_Y ∂μ

/-- Borel posterior law $\sum_u M.p(u) \delta_{M.q(u)}$ induced on `Y → ℝ` by a finite
`PosteriorMixture Y U P_Y`. -/
noncomputable def posteriorMeasureOfMixture [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) : Measure (Y → ℝ) :=
  ∑ u : U, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)

/-- A finite `PosteriorMixture` induces a Borel probability measure
`posteriorMeasureOfMixture M`. -/
theorem isProbabilityMeasure_posteriorMeasureOfMixture [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) :
    IsProbabilityMeasure (posteriorMeasureOfMixture M) := by
  constructor
  have haux : ∀ s : Finset U,
      (∑ u ∈ s, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) univ =
        ENNReal.ofReal (∑ u ∈ s, M.p u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
        ENNReal.ofReal_add (M.p_prob.1 a) (Finset.sum_nonneg fun u _ ↦ M.p_prob.1 u)]
      simp
  simpa [posteriorMeasureOfMixture, M.p_prob.2] using haux Finset.univ

private lemma continuous_chiSqVec (P_Y : Y → ℝ) :
    Continuous (fun q : Y → ℝ ↦ chiSqVec q P_Y) := by
  have heq : (fun q : Y → ℝ ↦ chiSqVec q P_Y) =
      fun q ↦ ∑ y, (q y - P_Y y) ^ 2 / P_Y y := rfl
  rw [heq]
  refine continuous_finsetSum Finset.univ fun y _ ↦ ?_
  have hsub : Continuous (fun q : Y → ℝ ↦ (q y - P_Y y) ^ 2) :=
    ((continuous_apply y).sub continuous_const).pow 2
  exact hsub.div_const (P_Y y)

/-- Integration against `posteriorMeasureOfMixture M` reduces to weighted summation over `U`. -/
theorem integral_posteriorMeasureOfMixture [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (Y → ℝ) → E) :
    ∫ q, f q ∂(posteriorMeasureOfMixture M) = ∑ u : U, M.p u • f (M.q u) := by
  classical
  have haux : ∀ s : Finset U,
      ∫ q, f q ∂(∑ u ∈ s, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) =
        ∑ u ∈ s, M.p u • f (M.q u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfin1 : IsFiniteMeasure (ENNReal.ofReal (M.p a) • Measure.dirac (M.q a)) := by
        constructor; simp [ENNReal.ofReal_lt_top]
      have hfin2 : IsFiniteMeasure (∑ u ∈ s, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) := by
        constructor
        have hlt : ∀ u ∈ s, (ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) univ < ⊤ :=
          fun u _ ↦ by simp [ENNReal.ofReal_lt_top]
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.sum_insert hb, add_apply]
          exact ENNReal.add_lt_top.mpr ⟨hlt b (Finset.mem_insert_self _ _),
            iht (fun u hu ↦ hlt u (Finset.mem_insert_of_mem hu))⟩
      have hint1 : Integrable f (ENNReal.ofReal (M.p a) • Measure.dirac (M.q a)) :=
        Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
      have hint2 : Integrable f (∑ u ∈ s, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) := by
        clear ha ih hfin1 hfin2
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact Integrable.add_measure
            (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
            iht
      rw [integral_add_measure hint1 hint2, ih,
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (M.p_prob.1 a)]
  exact haux Finset.univ

/-- Utility invariance under embedding a finite mixture into Borel posterior laws:
`lawChiSqUtility P_Y (posteriorMeasureOfMixture M) = chiSqInfo P_Y M.p M.q`. -/
theorem lawChiSqUtility_posteriorMeasureOfMixture_eq [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) :
    lawChiSqUtility P_Y (posteriorMeasureOfMixture M) = chiSqInfo P_Y M.p M.q :=
  integral_posteriorMeasureOfMixture M (fun q ↦ chiSqVec q P_Y)

/-- An $\alpha$-lift feasible finite `PosteriorMixture` embeds into an $\alpha$-lift feasible Borel
posterior law `posteriorMeasureOfMixture M`. -/
theorem isAlphaLiftFeasibleLaw_posteriorMeasureOfMixture [Fintype U] {P_X : X → ℝ}
    {P_Y : Y → ℝ} {A : Matrix X Y ℝ} {α ε : ℝ} (M : PosteriorMixture Y U P_Y)
    (hM : IsAlphaLiftFeasible P_X A α ε M) :
    IsAlphaLiftFeasibleLaw P_X P_Y A α ε (posteriorMeasureOfMixture M) := by
  classical
  refine ⟨isProbabilityMeasure_posteriorMeasureOfMixture M, ?_, ?_⟩
  · let P : (Y → ℝ) → Prop := fun q ↦ IsProbDist q ∧ alphaLift (A *ᵥ q) P_X α ≤ Real.exp ε
    have hP : ∀ u : U, P (M.q u) := fun u ↦ ⟨M.q_prob u, hM u⟩
    have hsub : {q | ¬ P q} ⊆ (Finset.image M.q Finset.univ : Finset (Y → ℝ))ᶜ := by
      intro q hq hmem
      simp only [Finset.coe_image, Finset.mem_coe, Finset.mem_univ, Set.mem_image,
        true_and] at hmem
      obtain ⟨u, rfl⟩ := hmem
      exact hq (hP u)
    let S : Set (Y → ℝ) := (Finset.image M.q Finset.univ : Finset (Y → ℝ))
    have hfin_compl : (posteriorMeasureOfMixture M) Sᶜ = 0 := by
      have haux : ∀ s : Finset U,
          (∀ u ∈ s, M.q u ∈ S) →
          (∑ u ∈ s, ENNReal.ofReal (M.p u) • Measure.dirac (M.q u)) Sᶜ = 0 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha iht =>
          rw [Finset.sum_insert ha, add_apply,
            iht (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)), add_zero,
            smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
          have ha_mem : M.q a ∈ S := hs a (Finset.mem_insert_self _ _)
          have ha_not : M.q a ∉ Sᶜ := fun hc ↦ hc ha_mem
          rw [Set.indicator_of_notMem ha_not, mul_zero]
      exact haux Finset.univ fun u _ ↦ by
        simp [S]
    rw [ae_iff]
    exact measure_mono_null hsub hfin_compl
  · change ∫ q, (fun x ↦ x) q ∂(posteriorMeasureOfMixture M) = P_Y
    rw [integral_posteriorMeasureOfMixture M (fun x ↦ x)]
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.barycenter y]

/-- The optimal $\chi^2$-utility $V_{\chi^2}(\epsilon, \alpha)$ of Problem `\eqref{problem}`,
defined over all $\alpha$-lift feasible Borel posterior laws $\mu$ on $Y \to \mathbb{R}$ (and hence
without restricting the output alphabet cardinality). -/
noncomputable def optimalChiSqUtility (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ)
    (ε α : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ : Measure (Y → ℝ),
    IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ ∧ v = lawChiSqUtility P_Y μ}

/-- Helper bounding `lawChiSqUtility P_Y μ ≤ B` from an a.e. pointwise upper bound
`chiSqVec q P_Y ≤ B` over `IsProbDist` posteriors under a probability measure `μ`. -/
theorem lawChiSqUtility_le_of_ae {P_Y : Y → ℝ} {μ : Measure (Y → ℝ)}
    (hprob : IsProbabilityMeasure μ) (hμ_prob : ∀ᵐ q ∂μ, IsProbDist q) {B : ℝ}
    (hB : ∀ᵐ q ∂μ, chiSqVec q P_Y ≤ B) :
    lawChiSqUtility P_Y μ ≤ B := by
  have hcomp : IsCompact {q : Y → ℝ | IsProbDist q} :=
    PaperLib.Optimization.SimplexMixture.isCompact_isProbDist
  obtain ⟨C, hC⟩ := (hcomp.image (continuous_chiSqVec P_Y)).isBounded.subset_closedBall 0
  have hint : Integrable (fun q ↦ chiSqVec q P_Y) μ := by
    refine Integrable.of_bound (continuous_chiSqVec P_Y).aestronglyMeasurable C
      (hμ_prob.mono fun q hq ↦ ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (mem_image_of_mem _ hq)
  calc lawChiSqUtility P_Y μ = ∫ q, chiSqVec q P_Y ∂μ := rfl
    _ ≤ ∫ _, B ∂μ := integral_mono_ae hint (integrable_const _) hB
    _ = B := by simp

/-- Upper bound $\chi^2(P \Vert P_Y) \le \sum_y (P_Y(y))^{-1}$ on the compact simplex
$\Delta_Y$, ensuring `BddAbove` for the feasible utility set. -/
theorem chiSqVec_le_sum_inv {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {q : Y → ℝ} (hq : IsProbDist q) :
    chiSqVec q P_Y ≤ ∑ y, (P_Y y)⁻¹ := by
  have h_le_one : ∀ y, |q y - P_Y y| ≤ 1 := fun y ↦ by
    have hq1 : q y ≤ 1 := hq.le_one y
    have hPY1 : P_Y y ≤ 1 := hPY.isProbDist.le_one y
    rw [abs_le]
    exact ⟨by linarith [hq.1 y], by linarith [hPY.nonneg y]⟩
  rw [chiSqVec_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hsq : (q y - P_Y y) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [h_le_one y, abs_nonneg (q y - P_Y y)]
  calc (q y - P_Y y) ^ 2 / P_Y y
      ≤ 1 / P_Y y := div_le_div_of_nonneg_right hsq (hPY.nonneg y)
    _ = (P_Y y)⁻¹ := one_div (P_Y y)

/-- Uniform upper bound $\chi^2(Y; U) \le \sum_y P_Y(y)^{-1}$ for any `PosteriorMixture`. -/
theorem chiSqInfo_le_sum_inv [Fintype U] {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    (M : PosteriorMixture Y U P_Y) :
    chiSqInfo P_Y M.p M.q ≤ ∑ y, (P_Y y)⁻¹ := by
  calc chiSqInfo P_Y M.p M.q
      ≤ ∑ u, M.p u * (∑ y, (P_Y y)⁻¹) :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (chiSqVec_le_sum_inv hPY (M.q_prob u)) (M.p_prob.1 u)
    _ = (∑ u, M.p u) * ∑ y, (P_Y y)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = ∑ y, (P_Y y)⁻¹ := by rw [M.p_prob.2, one_mul]

/-- The feasible law-utility set in `optimalChiSqUtility` is bounded above by
$\sum_y P_Y(y)^{-1}$. -/
theorem bddAbove_feasibleUtilitySet {P_X : X → ℝ} {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) (A : Matrix X Y ℝ) (ε α : ℝ) :
    BddAbove {v : ℝ | ∃ μ : Measure (Y → ℝ),
      IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ ∧ v = lawChiSqUtility P_Y μ} := by
  refine ⟨∑ y, (P_Y y)⁻¹, ?_⟩
  rintro v ⟨μ, ⟨hprob, hμq, -⟩, rfl⟩
  exact lawChiSqUtility_le_of_ae hprob (hμq.mono fun _ h ↦ h.1)
    (hμq.mono fun _ h ↦ chiSqVec_le_sum_inv hPY h.1)

/-- Every $\alpha$-lift feasible finite mixture `M : PosteriorMixture Y U P_Y` (for arbitrary finite
output alphabet `U`) satisfies $\chi^2(Y; U)_M \le V_{\chi^2}(\epsilon, \alpha)$ once the
feasible law utility set is `BddAbove` (`hPY : IsStrictlyPositiveDist P_Y`). -/
theorem chiSqInfo_le_optimalChiSqUtility [Fintype U] {P_X : X → ℝ} {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ} {α ε : ℝ}
    (M : PosteriorMixture Y U P_Y) (hM : IsAlphaLiftFeasible P_X A α ε M) :
    chiSqInfo P_Y M.p M.q ≤ optimalChiSqUtility P_X P_Y A ε α :=
  le_csSup (bddAbove_feasibleUtilitySet hPY A ε α)
    ⟨posteriorMeasureOfMixture M,
      isAlphaLiftFeasibleLaw_posteriorMeasureOfMixture M hM,
      (lawChiSqUtility_posteriorMeasureOfMixture_eq M).symm⟩

/-- The trivial (constant) release mechanism on output alphabet $Y$ where every posterior equals
$P_Y$ and $p = P_Y$. -/
def trivialPosteriorMixture {P_Y : Y → ℝ} (hPY : IsProbDist P_Y) :
    PosteriorMixture Y Y P_Y where
  p := P_Y
  q := fun _ ↦ P_Y
  p_prob := hPY
  q_prob := fun _ ↦ hPY
  barycenter := fun y ↦ by
    rw [← Finset.sum_mul, hPY.2, one_mul]

/-- The trivial mechanism `trivialPosteriorMixture hPY` is $\alpha$-lift feasible whenever
$A P_Y = P_X$ and $\epsilon \ge 0$. -/
theorem isAlphaLiftFeasible_trivialPosteriorMixture {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsProbDist P_Y)
    {A : Matrix X Y ℝ} (hAPY : A *ᵥ P_Y = P_X) (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsAlphaLiftFeasible P_X A α ε (trivialPosteriorMixture hPY) := by
  intro u
  dsimp [PosteriorMixture.posteriorX, trivialPosteriorMixture]
  rw [hAPY, alphaLift_self hPX]
  exact Real.one_le_exp hε

/-- The feasible law-utility set in `optimalChiSqUtility` is nonempty whenever $A P_Y = P_X$ and
$\epsilon \ge 0$ (witnessed by the trivial mixture on `Y`). -/
theorem nonempty_feasibleUtilitySet {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ}
    (hAPY : A *ᵥ P_Y = P_X) (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    {v : ℝ | ∃ μ : Measure (Y → ℝ),
      IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ ∧ v = lawChiSqUtility P_Y μ}.Nonempty :=
  ⟨chiSqInfo P_Y (trivialPosteriorMixture hPY.1).p (trivialPosteriorMixture hPY.1).q,
    posteriorMeasureOfMixture (trivialPosteriorMixture hPY.1),
    isAlphaLiftFeasibleLaw_posteriorMeasureOfMixture (trivialPosteriorMixture hPY.1)
      (isAlphaLiftFeasible_trivialPosteriorMixture hPX hPY.1 hAPY α hε),
    (lawChiSqUtility_posteriorMeasureOfMixture_eq (trivialPosteriorMixture hPY.1)).symm⟩

/-- **Remark 3 (Anti-monotonicity of optimal utility in $\alpha$)**: increasing $\alpha$ imposes a
more stringent privacy constraint, so $V_{\chi^2}(\epsilon, \beta) \le V_{\chi^2}(\epsilon, \alpha)$
for $1 < \alpha \le \beta$. -/
theorem optimalChiSqUtility_antitone_alpha {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) {ε : ℝ} (hε : 0 ≤ ε)
    {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) :
    optimalChiSqUtility P_X P_Y A ε β ≤ optimalChiSqUtility P_X P_Y A ε α := by
  refine csSup_le_csSup (bddAbove_feasibleUtilitySet hPY A ε α)
    (nonempty_feasibleUtilitySet hPX hPY hAPY β hε) ?_
  rintro v ⟨μ, ⟨hprob, hμq, hbary⟩, rfl⟩
  refine ⟨μ, ⟨hprob, hμq.mono fun q ⟨hq, hq_lift⟩ ↦ ⟨hq, ?_⟩, hbary⟩, rfl⟩
  exact (alphaLift_mono (hA.isProbDist_mulVec hq) hPX hα hαβ).trans hq_lift

end ProblemFormulation

end Papers.arxiv_2610_13685

