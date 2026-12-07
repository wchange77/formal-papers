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

public import Papers.arxiv_2610_13685.LineSearch
public import Papers.arxiv_2610_13685.GeneralLeakage

import Mathlib.Analysis.Complex.Exponential

/-!
# Point-wise Rényi-Divergence Privacy and Numerical Examples

This module formalizes Section III.B (`\label{subsec:renyi}`, lines 795–942) and Section III.C
(`\label{subsec:numerical}`, lines 943–1026) of `arXiv:2610.13685v1`:
* **Section III.B (Point-wise Rényi-divergence privacy)**:
  exact budget conversions $\epsilon = \frac{\beta - 1}{\beta} \eta$ (`\eqref{renyi-substitution}`)
  and $\eta = \frac{\beta}{\beta - 1} \epsilon$, the point-wise Rényi constraint
  $D_\beta(P_{X|U=u} \Vert P_X) \le \eta$ (`\eqref{renyiconstraint}`) over arbitrary Borel
  posterior laws, the defining lift–Rényi identity
  $e^{(\beta - 1) D_\beta(P_{X|U=u} \Vert P_X)} = (\mathcal{L}^\beta(X \to u))^\beta$
  (`\eqref{renyilift}`), exact equality of feasible posterior sets and optimal utility
  $V_{\mathrm{R}}(\eta, \beta) = V_{\chi^2}(\frac{\beta - 1}{\beta} \eta, \beta)$
  (`\eqref{renyiequiv}`), direct Rényi-budget parameters (`\eqref{renyimax}`,
  `\eqref{renyiradius}`), **Corollary 2 (`\label{cor:renyi}`, Eqs. `\eqref{renyiradius}`–
  `\eqref{renyigap}`)**, computable Rényi auxiliary radius selection
  (`prop_renyi_rho_choice_nonempty_iff`, `prop_renyi_rho_choice`), and general leakage matrix
  Rényi equivalence (`thm_baghal5_renyi_equivalence`).
* **Section III.C (Numerical examples, separation, and intended-domain non-vacuity)**:
  **Example 1 (`\label{ex:medical}`, Medical disclosure)** and **Example 2
  (`\label{ex:smart-meter}`, Smart-meter disclosure)** on `Fin 3`—including the exact
  $LDL^T$ certificate $\sigma_{\max}^2(W) \le 3.9$, separation of the symmetric directional line
  search and quadratic surrogate $V_0$ from $V_{\chi^2}$ at $\epsilon = 0.02, \alpha = 3$
  (`example_medical_separation`), general antitonicity of `lineSearchScale` in $\alpha$ and
  exact $\alpha = 2$ coincidence (`lineSearchScale_antitone_alpha`, `lineSearchScale_two_eq`,
  `example_smartMeter_lineSearch_antitone`)—together with a concrete rank-deficient leakage witness
  on `Fin 2` instantiating Proposition 4.

## Main declarations

* `Papers.arxiv_2610_13685.renyiToLiftEpsilon`, `Papers.arxiv_2610_13685.liftToRenyiEta`,
  `Papers.arxiv_2610_13685.IsRenyiFeasible`, `Papers.arxiv_2610_13685.IsRenyiFeasibleLaw`,
  `Papers.arxiv_2610_13685.feasibleRenyiPosteriors`,
  `Papers.arxiv_2610_13685.feasibleRenyiUtilitySet`,
  `Papers.arxiv_2610_13685.optimalRenyiUtility`,
  `Papers.arxiv_2610_13685.exp_mul_renyiDivVec_eq_alphaLiftPow`,
  `Papers.arxiv_2610_13685.renyiDivVec_le_iff_alphaLift_le`,
  `Papers.arxiv_2610_13685.renyi_lift_equivalence`
* `Papers.arxiv_2610_13685.renyiBudgetB`, `Papers.arxiv_2610_13685.renyiSurrogateRadiusSq`,
  `Papers.arxiv_2610_13685.renyiSurrogateRadius`, `Papers.arxiv_2610_13685.renyiDeltaZero`,
  `Papers.arxiv_2610_13685.renyiSurrogateValue`, `Papers.arxiv_2610_13685.renyiDeltaBar`,
  `Papers.arxiv_2610_13685.renyiEtaDir`, `Papers.arxiv_2610_13685.renyiEtaRem`,
  `Papers.arxiv_2610_13685.renyiEtaMax`, `Papers.arxiv_2610_13685.renyiSafeRadiusSq`,
  `Papers.arxiv_2610_13685.renyiSafeRadius`, `Papers.arxiv_2610_13685.renyiGapFactorMinus`,
  `Papers.arxiv_2610_13685.renyiGapFactorPlus`
* `Papers.arxiv_2610_13685.cor_renyi_feasible_mechanism`,
  `Papers.arxiv_2610_13685.cor_renyi_sandwich`, `Papers.arxiv_2610_13685.cor_renyi_gap`,
  `Papers.arxiv_2610_13685.cor_renyi_asymptotic_orders`,
  `Papers.arxiv_2610_13685.cor_renyi_beta2_exact`,
  `Papers.arxiv_2610_13685.renyiRhoEta`, `Papers.arxiv_2610_13685.renyiAdmissibleRadii`,
  `Papers.arxiv_2610_13685.renyiGapCertificateE`,
  `Papers.arxiv_2610_13685.prop_renyi_rho_choice_nonempty_iff`,
  `Papers.arxiv_2610_13685.prop_renyi_rho_choice`,
  `Papers.arxiv_2610_13685.thm_baghal5_renyi_equivalence`
* `Papers.arxiv_2610_13685.epsilonMax_pos`, `Papers.arxiv_2610_13685.renyiEtaMax_pos`,
  `Papers.arxiv_2610_13685.medicalPX`, `Papers.arxiv_2610_13685.medicalPXY`,
  `Papers.arxiv_2610_13685.medicalPY`, `Papers.arxiv_2610_13685.medicalDir17`,
  `Papers.arxiv_2610_13685.medicalAsymmetricMixture`,
  `Papers.arxiv_2610_13685.maxSingularValueW_sq_medical_le`,
  `Papers.arxiv_2610_13685.lineSearch_utility_le_surrogateValue_three`,
  `Papers.arxiv_2610_13685.example_medical_nonvacuity`,
  `Papers.arxiv_2610_13685.example_medical_separation`,
  `Papers.arxiv_2610_13685.lineSearchScale_antitone_alpha`,
  `Papers.arxiv_2610_13685.directionalLiftF_two`,
  `Papers.arxiv_2610_13685.lineSearchScale_two_eq`,
  `Papers.arxiv_2610_13685.smartMeterPX`, `Papers.arxiv_2610_13685.smartMeterPXY`,
  `Papers.arxiv_2610_13685.smartMeterPY`,
  `Papers.arxiv_2610_13685.example_smartMeter_nonvacuity`,
  `Papers.arxiv_2610_13685.example_smartMeter_lineSearch_antitone`,
  `Papers.arxiv_2610_13685.rankDeficientDist`,
  `Papers.arxiv_2610_13685.rankDeficientLeakageA`,
  `Papers.arxiv_2610_13685.rankDeficientNullZ`,
  `Papers.arxiv_2610_13685.example_rankDeficient_perfect_privacy`

## Source correspondence

* Section III.B (`\label{subsec:renyi}`, Corollary 2 `\label{cor:renyi}`, lines 795–942) and
  Section III.C (`\label{subsec:numerical}`, Example 1 `\label{ex:medical}`, Example 2
  `\label{ex:smart-meter}`, lines 943–1026) in `main.tex`
  (`arXiv:2610.13685v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Section III.B: Point-wise Rényi-divergence privacy and exact lift equivalence -/

section RenyiEquivalenceAndParameters

variable {X Y U K : Type*} [Fintype X] [Fintype Y] [Fintype K]

/-- Rényi-to-lift map $\epsilon = \frac{\beta - 1}{\beta} \eta$ (`\eqref{renyi-substitution}`). -/
noncomputable def renyiToLiftEpsilon (β η : ℝ) : ℝ := ((β - 1) / β) * η
/-- Inverse lift-to-Rényi budget conversion $\eta = \frac{\beta}{\beta - 1} \epsilon$. -/
noncomputable def liftToRenyiEta (β ε : ℝ) : ℝ := (β / (β - 1)) * ε

/-- Identity $\beta \cdot \mathrm{renyiToLiftEpsilon}(\beta, \eta) = (\beta - 1) \eta$ for
$\beta \ne 0$. -/
theorem mul_renyiToLiftEpsilon {β : ℝ} (hβ : β ≠ 0) (η : ℝ) :
    β * renyiToLiftEpsilon β η = (β - 1) * η := by
  dsimp [renyiToLiftEpsilon]; field_simp [hβ]

/-- Left-inverse identity for `liftToRenyiEta` and `renyiToLiftEpsilon` when $\beta > 1$. -/
theorem liftToRenyiEta_renyiToLiftEpsilon {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    liftToRenyiEta β (renyiToLiftEpsilon β η) = η := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'; have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  dsimp [liftToRenyiEta, renyiToLiftEpsilon]; field_simp [hβ0, hβ1]

/-- Right-inverse identity for `renyiToLiftEpsilon` and `liftToRenyiEta` when $\beta > 1$. -/
theorem renyiToLiftEpsilon_liftToRenyiEta {β : ℝ} (hβ : 1 < β) (ε : ℝ) :
    renyiToLiftEpsilon β (liftToRenyiEta β ε) = ε := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'; have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  dsimp [liftToRenyiEta, renyiToLiftEpsilon]; field_simp [hβ0, hβ1]

/-- Nonnegativity of `renyiToLiftEpsilon β η` for $\beta > 1$ and $\eta \ge 0$. -/
theorem renyiToLiftEpsilon_nonneg {β η : ℝ} (hβ : 1 < β) (hη : 0 ≤ η) :
    0 ≤ renyiToLiftEpsilon β η :=
  mul_nonneg (div_nonneg (sub_pos.mpr hβ).le (zero_lt_one.trans hβ).le) hη

/-- Strict positivity of `renyiToLiftEpsilon β η` for $\beta > 1$ and $\eta > 0$. -/
theorem renyiToLiftEpsilon_pos {β η : ℝ} (hβ : 1 < β) (hη : 0 < η) :
    0 < renyiToLiftEpsilon β η :=
  mul_pos (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ)) hη

/-- Upper bound `renyiToLiftEpsilon β η ≤ η` for $\beta > 1$ and $\eta \ge 0$. -/
theorem renyiToLiftEpsilon_le_self {β η : ℝ} (hβ : 1 < β) (hη : 0 ≤ η) :
    renyiToLiftEpsilon β η ≤ η := by
  have hdiv : (β - 1) / β ≤ 1 := (div_le_one (zero_lt_one.trans hβ)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right hdiv hη).trans_eq (one_mul η)

/-- Point-wise Rényi bound $D_\beta(P_{X|U=u} \Vert P_X) \le \eta$ (`\eqref{renyiconstraint}`)
for a finite posterior mixture. -/
def IsRenyiFeasible [Fintype U] {P_Y : Y → ℝ} (P_X : X → ℝ) (A : Matrix X Y ℝ) (β η : ℝ)
    (M : PosteriorMixture Y U P_Y) : Prop :=
  ∀ u, renyiDivVec β (M.posteriorX A u) P_X ≤ η

/-- Point-wise Rényi feasibility of an arbitrary Borel posterior law $\mu$ on `Y → ℝ`
(`\eqref{renyiconstraint}`), covering arbitrary finite and infinite output alphabets. -/
def IsRenyiFeasibleLaw (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ) (β η : ℝ)
    (μ : Measure (Y → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ᵐ q ∂μ, IsProbDist q ∧ renyiDivVec β (A *ᵥ q) P_X ≤ η) ∧
    (∫ q, q ∂μ) = P_Y

/-- Set of Rényi-feasible $Y$-posteriors $\{q \in \Delta_Y : D_\beta(A q \Vert P_X) \le \eta\}$. -/
def feasibleRenyiPosteriors (P_X : X → ℝ) (A : Matrix X Y ℝ) (β η : ℝ) : Set (Y → ℝ) :=
  {q : Y → ℝ | IsProbDist q ∧ renyiDivVec β (A *ᵥ q) P_X ≤ η}

/-- Achievable $\chi^2$-utilities under point-wise Rényi privacy (`\eqref{renyiconstraint}`) over
arbitrary Borel posterior laws $\mu$ on `Y → ℝ`. -/
def feasibleRenyiUtilitySet (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ) (η β : ℝ) : Set ℝ :=
  {v : ℝ | ∃ μ : Measure (Y → ℝ),
    IsRenyiFeasibleLaw P_X P_Y A β η μ ∧ v = lawChiSqUtility P_Y μ}

/-- Optimal $\chi^2$-utility $V_{\mathrm{R}}(\eta, \beta)$ under point-wise Rényi privacy over
arbitrary Borel posterior laws. -/
noncomputable def optimalRenyiUtility (P_X : X → ℝ) (P_Y : Y → ℝ) (A : Matrix X Y ℝ)
    (η β : ℝ) : ℝ :=
  sSup (feasibleRenyiUtilitySet P_X P_Y A η β)

/-- **Equation `\eqref{renyilift}` (Defining lift–Rényi identity)**:
$e^{(\beta - 1) D_\beta(P \Vert P_X)} = \sum_x P_X(x) (P(x)/P_X(x))^\beta =
(\mathcal{L}^\beta(P \Vert P_X))^\beta$. -/
theorem exp_mul_renyiDivVec_eq_alphaLiftPow {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {β : ℝ} (hβ : 1 < β) :
    Real.exp ((β - 1) * renyiDivVec β P P_X) = alphaLiftPow P P_X β ∧
      Real.exp ((β - 1) * renyiDivVec β P P_X) = alphaLift P P_X β ^ β := by
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have h1 : Real.exp ((β - 1) * renyiDivVec β P P_X) = alphaLiftPow P P_X β := by
    rw [renyiDivVec_def, ← mul_assoc, mul_inv_cancel₀ hβ1, one_mul,
      Real.exp_log (alphaLiftPow_pos hP hPX hβ)]
  exact ⟨h1, h1.trans (alphaLift_rpow_eq_alphaLiftPow hP hPX hβ).symm⟩

/-- Point-wise Rényi-divergence bound equivalence:
$D_\beta(P \Vert P_X) \le \eta \iff
\mathcal{L}^\beta(P \Vert P_X) \le e^{(\beta - 1)\eta / \beta}$. -/
theorem renyiDivVec_le_iff_alphaLift_le {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiDivVec β P P_X ≤ η ↔ alphaLift P P_X β ≤ Real.exp (renyiToLiftEpsilon β η) := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'; have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [alphaLift_le_exp_iff_renyiDivVec_le hP hPX hβ (renyiToLiftEpsilon β η)]
  have h_eq : β * renyiToLiftEpsilon β η / (β - 1) = η := by
    dsimp [renyiToLiftEpsilon]; field_simp [hβ0, hβ1]
  rw [h_eq]

/-- Exact equivalence of finite mechanism feasibility under Rényi budget $\eta$ and $\alpha$-lift
budget $\epsilon = \frac{\beta - 1}{\beta} \eta$. -/
theorem isRenyiFeasible_iff_isAlphaLiftFeasible [Fintype U] {P_Y : Y → ℝ} {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {A : Matrix X Y ℝ} (hA : IsColumnStochastic A)
    {β : ℝ} (hβ : 1 < β) (η : ℝ) (M : PosteriorMixture Y U P_Y) :
    IsRenyiFeasible P_X A β η M ↔ IsAlphaLiftFeasible P_X A β (renyiToLiftEpsilon β η) M :=
  forall_congr' fun u ↦ renyiDivVec_le_iff_alphaLift_le (M.isProbDist_posteriorX hA u) hPX hβ η

/-- Exact equivalence of Borel posterior-law feasibility under Rényi budget $\eta$ and
$\alpha$-lift budget $\epsilon = \frac{\beta - 1}{\beta} \eta$. -/
theorem isRenyiFeasibleLaw_iff_isAlphaLiftFeasibleLaw {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P_Y : Y → ℝ) {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) {β : ℝ} (hβ : 1 < β) (η : ℝ) (μ : Measure (Y → ℝ)) :
    IsRenyiFeasibleLaw P_X P_Y A β η μ ↔
      IsAlphaLiftFeasibleLaw P_X P_Y A β (renyiToLiftEpsilon β η) μ := by
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with q ⟨hq, hq_renyi⟩
    exact ⟨hq, (renyiDivVec_le_iff_alphaLift_le (hA.isProbDist_mulVec hq) hPX hβ η).mp hq_renyi⟩
  · filter_upwards [h] with q ⟨hq, hq_lift⟩
    exact ⟨hq, (renyiDivVec_le_iff_alphaLift_le (hA.isProbDist_mulVec hq) hPX hβ η).mpr hq_lift⟩

/-- Exact equality of the Rényi-feasible and $\alpha$-lift-feasible posterior sets. -/
theorem feasibleRenyiPosteriors_eq_feasiblePosteriors {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {A : Matrix X Y ℝ} (hA : IsColumnStochastic A)
    {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    feasibleRenyiPosteriors P_X A β η = feasiblePosteriors P_X A β (renyiToLiftEpsilon β η) := by
  ext q
  change IsProbDist q ∧ renyiDivVec β (A *ᵥ q) P_X ≤ η ↔
    IsProbDist q ∧ phiAlpha P_X A β q ≤ Real.exp (β * renyiToLiftEpsilon β η)
  refine and_congr_right fun hq ↦ ?_
  rw [renyiDivVec_le_iff_alphaLift_le (hA.isProbDist_mulVec hq) hPX hβ η,
    alphaLift_le_exp_iff_phiAlpha_le hPX hA hq hβ]

/-- **Equation `\eqref{renyiequiv}` (Exact optimal utility equivalence)**:
$V_{\mathrm{R}}(\eta, \beta) = V_{\chi^2}(\frac{\beta - 1}{\beta} \eta, \beta)$ over arbitrary
Borel posterior laws. -/
theorem renyi_lift_equivalence {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (P_Y : Y → ℝ) {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    optimalRenyiUtility P_X P_Y A η β =
      optimalChiSqUtility P_X P_Y A (renyiToLiftEpsilon β η) β := by
  change sSup (feasibleRenyiUtilitySet P_X P_Y A η β) =
    sSup {v : ℝ | ∃ μ : Measure (Y → ℝ),
      IsAlphaLiftFeasibleLaw P_X P_Y A β (renyiToLiftEpsilon β η) μ ∧
        v = lawChiSqUtility P_Y μ}
  congr 1; ext val; refine exists_congr fun μ ↦ and_congr_left fun _ ↦ ?_
  exact isRenyiFeasibleLaw_iff_isAlphaLiftFeasibleLaw hPX P_Y hA hβ η μ

/-- Rényi budget parameter $b_\eta^{\mathrm{R}} \triangleq e^{(\beta - 1)\eta} - 1$. -/
noncomputable def renyiBudgetB (β η : ℝ) : ℝ := Real.exp ((β - 1) * η) - 1
/-- Squared Rényi surrogate radius $(r_{0, \mathrm{R}})^2 = b_\eta^{\mathrm{R}} / A_\beta$. -/
noncomputable def renyiSurrogateRadiusSq (β η : ℝ) : ℝ := renyiBudgetB β η / quadCoeffA β
/-- Rényi surrogate radius $r_{0, \mathrm{R}} = \sqrt{(r_{0, \mathrm{R}})^2}$. -/
noncomputable def renyiSurrogateRadius (β η : ℝ) : ℝ := √(renyiSurrogateRadiusSq β η)
/-- Rényi surrogate $\ell_\infty$ scale $\delta_{0,\mathrm{R}} = \kappa_\star r_{0,\mathrm{R}}$. -/
noncomputable def renyiDeltaZero [Nonempty K] (P_X v : K → ℝ) (β η : ℝ) : ℝ :=
  kappaStar P_X v * renyiSurrogateRadius β η
/-- Rényi surrogate value $V_{0, \mathrm{R}} = (r_{0, \mathrm{R}})^2 \sigma_{\max}^2(W)$. -/
noncomputable def renyiSurrogateValue [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (η β : ℝ) : ℝ :=
  renyiSurrogateRadiusSq β η * maxSingularValueW P_X P_Y A ^ 2
/-- Rényi outer $\ell_\infty$ likelihood-ratio bound $\bar\delta_\eta^{\mathrm{R}}$. -/
noncomputable def renyiDeltaBar [Nonempty K] (P_X : K → ℝ) (β η : ℝ) : ℝ :=
  if 2 ≤ β then √((Real.exp η - 1) / minPriorX P_X) else (minPriorX P_X)⁻¹ * √(2 * η)
/-- Rényi directional budget threshold $\eta_{\mathrm{dir}}^{\mathrm{R}}$ (`\eqref{renyimax}`). -/
noncomputable def renyiEtaDir [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (β ρ : ℝ) : ℝ :=
  (β - 1)⁻¹ * Real.log (1 + quadCoeffA β * mRho P_X P_Y A v ρ ^ 2)
/-- Rényi remainder budget threshold $\eta_{\mathrm{rem}}^{\mathrm{R}}$ (`\eqref{renyimax}`). -/
noncomputable def renyiEtaRem [Nonempty K] (P_X : K → ℝ) (β ρ : ℝ) : ℝ :=
  if 2 ≤ β then Real.log (1 + minPriorX P_X * cRho β ρ ^ 2)
  else (1 / 2 : ℝ) * minPriorX P_X ^ 2 * cRho β ρ ^ 2
/-- Certified Rényi privacy budget $\eta_{\max}^{\mathrm{R}}(\rho)$ (`\eqref{renyimax}`). -/
noncomputable def renyiEtaMax [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (β ρ : ℝ) : ℝ :=
  min (renyiEtaDir P_X P_Y A v β ρ) (renyiEtaRem P_X β ρ)
/-- Squared Rényi safe perturbation radius $(r_{-, \mathrm{R}})^2$ (`\eqref{renyiradius}`). -/
noncomputable def renyiSafeRadiusSq [Nonempty K] (P_X v : K → ℝ) (β η ρ : ℝ) : ℝ :=
  renyiBudgetB β η / (quadCoeffA β + taylorCoeffK β ρ * renyiDeltaZero P_X v β η)
/-- Rényi safe perturbation radius $r_{-, \mathrm{R}}$ (Eq. `\eqref{renyiradius}`). -/
noncomputable def renyiSafeRadius [Nonempty K] (P_X v : K → ℝ) (β η ρ : ℝ) : ℝ :=
  √(renyiSafeRadiusSq P_X v β η ρ)
/-- Rényi lower gap factor $G_{-, \mathrm{R}}$. -/
noncomputable def renyiGapFactorMinus [Nonempty K] (P_X v : K → ℝ) (β η ρ : ℝ) : ℝ :=
  taylorCoeffK β ρ * renyiDeltaZero P_X v β η /
    (quadCoeffA β * (quadCoeffA β + taylorCoeffK β ρ * renyiDeltaZero P_X v β η))
/-- Rényi upper gap factor $G_{+, \mathrm{R}}$. -/
noncomputable def renyiGapFactorPlus [Nonempty K] (P_X : K → ℝ) (β η ρ : ℝ) : ℝ :=
  taylorCoeffK β ρ * renyiDeltaBar P_X β η /
    (quadCoeffA β * (quadCoeffA β - taylorCoeffK β ρ * renyiDeltaBar P_X β η))

/-- Equality $b_\eta^{\mathrm{R}} = b_{\epsilon}$ under `\eqref{renyi-substitution}`. -/
theorem renyiBudgetB_eq_liftBudgetB {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiBudgetB β η = liftBudgetB β (renyiToLiftEpsilon β η) := by
  change Real.exp ((β - 1) * η) - 1 = Real.exp (β * renyiToLiftEpsilon β η) - 1
  rw [mul_renyiToLiftEpsilon (zero_lt_one.trans hβ).ne' η]

/-- Equality $(r_{0, \mathrm{R}})^2 = r_0(\epsilon)^2$ under `\eqref{renyi-substitution}`. -/
theorem renyiSurrogateRadiusSq_eq {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiSurrogateRadiusSq β η = surrogateRadiusSq β (renyiToLiftEpsilon β η) := by
  change renyiBudgetB β η / quadCoeffA β = liftBudgetB β (renyiToLiftEpsilon β η) / quadCoeffA β
  rw [renyiBudgetB_eq_liftBudgetB hβ η]

/-- Equality $r_{0, \mathrm{R}} = r_0(\epsilon)$ under `\eqref{renyi-substitution}`. -/
theorem renyiSurrogateRadius_eq {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiSurrogateRadius β η = surrogateRadius β (renyiToLiftEpsilon β η) :=
  congrArg Real.sqrt (renyiSurrogateRadiusSq_eq hβ η)

/-- Equality $\delta_{0, \mathrm{R}} = \delta_0(\epsilon)$ under `\eqref{renyi-substitution}`. -/
theorem renyiDeltaZero_eq [Nonempty K] (P_X v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiDeltaZero P_X v β η = deltaZero P_X v β (renyiToLiftEpsilon β η) := by
  change kappaStar P_X v * renyiSurrogateRadius β η =
    kappaStar P_X v * surrogateRadius β (renyiToLiftEpsilon β η)
  rw [renyiSurrogateRadius_eq hβ η]

/-- Equality $V_{0, \mathrm{R}}(\eta, \beta) = V_0(\epsilon, \beta)$ under
`\eqref{renyi-substitution}`. -/
theorem renyiSurrogateValue_eq [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiSurrogateValue P_X P_Y A η β =
      surrogateValue P_X P_Y A (renyiToLiftEpsilon β η) β := by
  change renyiSurrogateRadiusSq β η * maxSingularValueW P_X P_Y A ^ 2 =
    surrogateRadiusSq β (renyiToLiftEpsilon β η) * maxSingularValueW P_X P_Y A ^ 2
  rw [renyiSurrogateRadiusSq_eq hβ η]

/-- Explicit closed form $V_{0, \mathrm{R}} = \frac{2(e^{(\beta - 1)\eta} - 1)}{\beta(\beta - 1)}
\sigma_{\max}^2(W)$ for $\beta \ne 0, 1$. -/
theorem renyiSurrogateValue_eq_explicit [DecidableEq K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (η : ℝ) {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    renyiSurrogateValue P_X P_Y A η β =
      2 * (Real.exp ((β - 1) * η) - 1) / (β * (β - 1)) * maxSingularValueW P_X P_Y A ^ 2 := by
  have hβ_sub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  change (Real.exp ((β - 1) * η) - 1) / (β * (β - 1) / 2) * maxSingularValueW P_X P_Y A ^ 2 = _
  field_simp [hβ0, hβ_sub]

/-- Equality $\bar\delta_\eta^{\mathrm{R}} = \bar\delta_\epsilon$ under
`\eqref{renyi-substitution}`. -/
theorem renyiDeltaBar_eq [Nonempty K] (P_X : K → ℝ) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiDeltaBar P_X β η = deltaBar P_X β (renyiToLiftEpsilon β η) := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'; have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have h1 : β * renyiToLiftEpsilon β η / (β - 1) = η := by
    dsimp [renyiToLiftEpsilon]; field_simp [hβ0, hβ1]
  have h2 : 2 * β * renyiToLiftEpsilon β η / (β - 1) = 2 * η := by
    dsimp [renyiToLiftEpsilon]; field_simp [hβ0, hβ1]
  change (if 2 ≤ β then √((Real.exp η - 1) / minPriorX P_X) else (minPriorX P_X)⁻¹ * √(2 * η)) =
    if 2 ≤ β then √((Real.exp (β * renyiToLiftEpsilon β η / (β - 1)) - 1) / minPriorX P_X)
    else (minPriorX P_X)⁻¹ * √(2 * β * renyiToLiftEpsilon β η / (β - 1))
  rw [h1, h2]

/-- Equality $(r_{-, \mathrm{R}})^2 = r_-^2(\epsilon; \rho)$ under `\eqref{renyi-substitution}`. -/
theorem renyiSafeRadiusSq_eq [Nonempty K] (P_X v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    renyiSafeRadiusSq P_X v β η ρ = safeRadiusSq P_X v β (renyiToLiftEpsilon β η) ρ := by
  change renyiBudgetB β η / (quadCoeffA β + taylorCoeffK β ρ * renyiDeltaZero P_X v β η) =
    liftBudgetB β (renyiToLiftEpsilon β η) /
      (quadCoeffA β + taylorCoeffK β ρ * deltaZero P_X v β (renyiToLiftEpsilon β η))
  rw [renyiBudgetB_eq_liftBudgetB hβ η, renyiDeltaZero_eq P_X v hβ η]

/-- Equality $r_{-, \mathrm{R}} = r_-(\epsilon; \rho)$ under `\eqref{renyi-substitution}`. -/
theorem renyiSafeRadius_eq [Nonempty K] (P_X v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    renyiSafeRadius P_X v β η ρ = safeRadius P_X v β (renyiToLiftEpsilon β η) ρ :=
  congrArg Real.sqrt (renyiSafeRadiusSq_eq P_X v hβ η ρ)

/-- Equality $G_{-, \mathrm{R}} = G_-$ under `\eqref{renyi-substitution}`. -/
theorem renyiGapFactorMinus_eq [Nonempty K] (P_X v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    renyiGapFactorMinus P_X v β η ρ = gapFactorMinus P_X v β (renyiToLiftEpsilon β η) ρ := by
  change taylorCoeffK β ρ * renyiDeltaZero P_X v β η /
      (quadCoeffA β * (quadCoeffA β + taylorCoeffK β ρ * renyiDeltaZero P_X v β η)) =
    taylorCoeffK β ρ * deltaZero P_X v β (renyiToLiftEpsilon β η) /
      (quadCoeffA β *
        (quadCoeffA β + taylorCoeffK β ρ * deltaZero P_X v β (renyiToLiftEpsilon β η)))
  rw [renyiDeltaZero_eq P_X v hβ η]

/-- Equality $G_{+, \mathrm{R}} = G_+$ under `\eqref{renyi-substitution}`. -/
theorem renyiGapFactorPlus_eq [Nonempty K] (P_X : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    renyiGapFactorPlus P_X β η ρ = gapFactorPlus P_X β (renyiToLiftEpsilon β η) ρ := by
  change taylorCoeffK β ρ * renyiDeltaBar P_X β η /
      (quadCoeffA β * (quadCoeffA β - taylorCoeffK β ρ * renyiDeltaBar P_X β η)) =
    taylorCoeffK β ρ * deltaBar P_X β (renyiToLiftEpsilon β η) /
      (quadCoeffA β * (quadCoeffA β - taylorCoeffK β ρ * deltaBar P_X β (renyiToLiftEpsilon β η)))
  rw [renyiDeltaBar_eq P_X hβ η]

/-- Conversion of directional Rényi budget $\eta_{\mathrm{dir}}^{\mathrm{R}}$ to
$\epsilon_{\mathrm{dir}}$. -/
theorem renyiToLiftEpsilon_renyiEtaDir [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {β : ℝ} (hβ : 1 < β) (ρ : ℝ) :
    renyiToLiftEpsilon β (renyiEtaDir P_X P_Y A v β ρ) = epsilonDir P_X P_Y A v β ρ := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'; have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  change ((β - 1) / β) * ((β - 1)⁻¹ * Real.log (1 + quadCoeffA β * mRho P_X P_Y A v ρ ^ 2)) =
    β⁻¹ * Real.log (1 + quadCoeffA β * mRho P_X P_Y A v ρ ^ 2)
  field_simp [hβ0, hβ1]

/-- Conversion of remainder Rényi budget $\eta_{\mathrm{rem}}^{\mathrm{R}}$ to
$\epsilon_{\mathrm{rem}}$. -/
theorem renyiToLiftEpsilon_renyiEtaRem [Nonempty K] (P_X : K → ℝ) {β : ℝ} (hβ : 1 < β) (ρ : ℝ) :
    renyiToLiftEpsilon β (renyiEtaRem P_X β ρ) = epsilonRem P_X β ρ := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  change ((β - 1) / β) *
      (if 2 ≤ β then Real.log (1 + minPriorX P_X * cRho β ρ ^ 2)
       else (1 / 2 : ℝ) * minPriorX P_X ^ 2 * cRho β ρ ^ 2) =
    if 2 ≤ β then ((β - 1) / β) * Real.log (1 + minPriorX P_X * cRho β ρ ^ 2)
    else (β - 1) * minPriorX P_X ^ 2 * cRho β ρ ^ 2 / (2 * β)
  split_ifs with hβ2 <;> field_simp [hβ0]

/-- Conversion of certified Rényi budget $\eta_{\max}^{\mathrm{R}}(\rho)$ to
$\epsilon_{\max}(\rho)$. -/
theorem renyiToLiftEpsilon_renyiEtaMax [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {β : ℝ} (hβ : 1 < β) (ρ : ℝ) :
    renyiToLiftEpsilon β (renyiEtaMax P_X P_Y A v β ρ) = epsilonMax P_X P_Y A v β ρ := by
  have hpos : 0 ≤ (β - 1) / β := div_nonneg (sub_pos.mpr hβ).le (zero_lt_one.trans hβ).le
  change renyiToLiftEpsilon β (min (renyiEtaDir P_X P_Y A v β ρ) (renyiEtaRem P_X β ρ)) =
    min (epsilonDir P_X P_Y A v β ρ) (epsilonRem P_X β ρ)
  rw [← renyiToLiftEpsilon_renyiEtaDir P_X P_Y A v hβ ρ,
    ← renyiToLiftEpsilon_renyiEtaRem P_X hβ ρ]
  exact mul_min_of_nonneg _ _ hpos

/-- Equivalence of $\eta \le \eta_{\max}^{\mathrm{R}}(\rho)$ and
$\epsilon \le \epsilon_{\max}(\rho)$ under `\eqref{renyi-substitution}`. -/
theorem le_renyiEtaMax_iff_le_epsilonMax [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    η ≤ renyiEtaMax P_X P_Y A v β ρ ↔
      renyiToLiftEpsilon β η ≤ epsilonMax P_X P_Y A v β ρ := by
  have hpos : 0 < (β - 1) / β := div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ)
  rw [← renyiToLiftEpsilon_renyiEtaMax P_X P_Y A v hβ ρ]
  exact (mul_le_mul_iff_right₀ hpos).symm

end RenyiEquivalenceAndParameters

/-! ### 2. Corollary 2, Rényi choice of $\rho$, and general leakage -/

section Corollary2RenyiDesign

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

/-- **Corollary 2 (`\label{cor:renyi}`, Feasible Rényi-private binary mechanism, lines 865–873)**:
for $\beta > 1$, $\rho \in [0, 1)$, and $0 \le \eta \le \eta_{\max}^{\mathrm{R}}(\rho)$, the
equiprobable binary directional mechanism with radius $r_{-, \mathrm{R}}$ is a valid channel
satisfying the point-wise Rényi constraint `\eqref{renyiconstraint}` exactly and achieving
$\chi^2$-utility $(r_{-, \mathrm{R}})^2 \sigma_{\max}^2(W)$. -/
theorem cor_renyi_feasible_mechanism [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {β η ρ : ℝ} (hβ : 1 < β) (hη0 : 0 ≤ η)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : η ≤ renyiEtaMax P_X P_Y A v β ρ) :
    ∃ M : PosteriorMixture K (Fin 2) P_Y, M.p = binaryEquiprobable ∧
      M.q = binaryDirPosteriorY P_X P_Y A v (renyiSafeRadius P_X v β η ρ) ∧
      (∀ u, M.posteriorX A u = binaryDirPosteriorX P_X v (renyiSafeRadius P_X v β η ρ) u) ∧
      IsColumnStochastic (bayesChannel P_Y M.p M.q) ∧ IsRenyiFeasible P_X A β η M ∧
      chiSqInfo P_Y M.p M.q = renyiSafeRadiusSq P_X v β η ρ * maxSingularValueW P_X P_Y A ^ 2 := by
  have hε0 := renyiToLiftEpsilon_nonneg hβ hη0
  have hε := (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ).mp hη
  let M := binarySafeMechanism hPX hPY hA hAdet hv hβ hε0 hρ0 hρ1 hε
  have ⟨hpostX, hstoch, hfeas, hutil⟩ :=
    thm_feasible_channel_valid_and_private hPX hPY hA hAPY hAdet hv hβ hε0 hρ0 hρ1 hε
  refine ⟨M, rfl, ?_, fun u ↦ ?_, hstoch,
    (isRenyiFeasible_iff_isAlphaLiftFeasible hPX hA hβ η M).mpr hfeas, ?_⟩
  · change binaryDirPosteriorY P_X P_Y A v (safeRadius P_X v β (renyiToLiftEpsilon β η) ρ) = _
    rw [renyiSafeRadius_eq P_X v hβ η ρ]
  · rw [hpostX u, renyiSafeRadius_eq P_X v hβ η ρ]
  · rw [hutil, renyiSafeRadiusSq_eq P_X v hβ η ρ]

/-- **Corollary 2, Eq. `\eqref{renyisandwich}` (Rényi sandwich bounds, lines 875–880)**. -/
theorem cor_renyi_sandwich [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {β η ρ : ℝ} (hβ : 1 < β) (hη0 : 0 ≤ η)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : η ≤ renyiEtaMax P_X P_Y A v β ρ) :
    renyiBudgetB β η * maxSingularValueW P_X P_Y A ^ 2 /
        (quadCoeffA β + taylorCoeffK β ρ * renyiDeltaZero P_X v β η) ≤
      optimalRenyiUtility P_X P_Y A η β ∧
    optimalRenyiUtility P_X P_Y A η β ≤
      renyiBudgetB β η * maxSingularValueW P_X P_Y A ^ 2 /
        (quadCoeffA β - taylorCoeffK β ρ * renyiDeltaBar P_X β η) := by
  have hε0 := renyiToLiftEpsilon_nonneg hβ hη0
  have hε := (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ).mp hη
  rw [renyi_lift_equivalence hPX P_Y hA hβ η, renyiBudgetB_eq_liftBudgetB hβ η,
    renyiDeltaZero_eq P_X v hβ η, renyiDeltaBar_eq P_X hβ η]
  exact thm_feasible_sandwich hPX hPY hA hAPY hAdet hv hβ hε0 hρ0 hρ1 hε

/-- **Corollary 2, Eq. `\eqref{renyigap}` (Rényi surrogate gap bound, lines 892–896)**. -/
theorem cor_renyi_gap [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {β η ρ : ℝ} (hβ : 1 < β) (hη0 : 0 ≤ η)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : η ≤ renyiEtaMax P_X P_Y A v β ρ) :
    |optimalRenyiUtility P_X P_Y A η β - renyiSurrogateValue P_X P_Y A η β| ≤
      renyiBudgetB β η * maxSingularValueW P_X P_Y A ^ 2 *
        max (renyiGapFactorMinus P_X v β η ρ) (renyiGapFactorPlus P_X β η ρ) := by
  have hε0 := renyiToLiftEpsilon_nonneg hβ hη0
  have hε := (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ).mp hη
  rw [renyi_lift_equivalence hPX P_Y hA hβ η, renyiSurrogateValue_eq P_X P_Y A hβ η,
    renyiBudgetB_eq_liftBudgetB hβ η, renyiGapFactorMinus_eq P_X v hβ η ρ,
    renyiGapFactorPlus_eq P_X hβ η ρ]
  exact thm_feasible_gap hPX hPY hA hAPY hAdet hv hβ hε0 hρ0 hρ1 hε

/-- **Corollary 2 (Asymptotic Rényi gap orders $O(\eta^{3/2})$ and $O(\sqrt{\eta})$, line 898)**. -/
theorem cor_renyi_asymptotic_orders [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {β ρ : ℝ}
    (hβ : 1 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ η, 0 < η → η ≤ renyiEtaMax P_X P_Y A v β ρ →
      |optimalRenyiUtility P_X P_Y A η β - renyiSurrogateValue P_X P_Y A η β| ≤
        C * η ^ ((3 : ℝ) / 2) ∧
      |optimalRenyiUtility P_X P_Y A η β - renyiSurrogateValue P_X P_Y A η β| /
        renyiSurrogateValue P_X P_Y A η β ≤ C * √η := by
  obtain ⟨C, hC_pos, hC⟩ := thm_feasible_asymptotic_orders hPX hPY hA hAPY hAdet hv hβ hρ0 hρ1
  refine ⟨C, hC_pos, fun η hη_pos hη_le ↦ ?_⟩
  have hε_pos := renyiToLiftEpsilon_pos hβ hη_pos
  have hε_le := (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ).mp hη_le
  have hε_η := renyiToLiftEpsilon_le_self hβ hη_pos.le
  have ⟨habs, hrel⟩ := hC (renyiToLiftEpsilon β η) hε_pos hε_le
  rw [renyi_lift_equivalence hPX P_Y hA hβ η, renyiSurrogateValue_eq P_X P_Y A hβ η]
  exact ⟨habs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hε_pos.le hε_η (by norm_num)) hC_pos.le),
    hrel.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε_η) hC_pos.le)⟩

/-- **Corollary 2 (Exact quadratic optimum for $\beta = 2$, lines 898–903)**:
for $\beta = 2$ and $0 \le \eta \le \log(1 + (r_{\mathrm{val}}^\star)^2)$,
$V_{\mathrm{R}}(\eta, 2) = (e^\eta - 1) \sigma_{\max}^2(W)$. -/
theorem cor_renyi_beta2_exact [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_range : η ≤ Real.log (1 + radiusValStar P_X P_Y A v ^ 2)) :
    renyiSurrogateRadius 2 η = √(Real.exp η - 1) ∧
      renyiSurrogateRadius 2 η ≤ radiusValStar P_X P_Y A v ∧
      ∃ M : PosteriorMixture K (Fin 2) P_Y, M.p = binaryEquiprobable ∧
        M.q = binaryDirPosteriorY P_X P_Y A v (renyiSurrogateRadius 2 η) ∧
        IsRenyiFeasible P_X A 2 η M ∧
        chiSqInfo P_Y M.p M.q = (Real.exp η - 1) * maxSingularValueW P_X P_Y A ^ 2 ∧
        optimalRenyiUtility P_X P_Y A η 2 =
          (Real.exp η - 1) * maxSingularValueW P_X P_Y A ^ 2 := by
  have hε0 := renyiToLiftEpsilon_nonneg one_lt_two hη0
  have h2ε : 2 * renyiToLiftEpsilon 2 η = η := by dsimp [renyiToLiftEpsilon]; ring
  have hε_range : renyiToLiftEpsilon 2 η ≤
      (1 / 2 : ℝ) * Real.log (1 + radiusValStar P_X P_Y A v ^ 2) := by
    dsimp [renyiToLiftEpsilon]; linarith
  obtain ⟨hr0_eq, hr0_le, M, hMp, hMq, hM_feas, hM_util, hopt⟩ :=
    cor_alpha2_exact_optimum hPX hPY hA hAPY hAdet hv hε0 hε_range
  rw [h2ε] at hr0_eq hM_util hopt; rw [← renyiSurrogateRadius_eq one_lt_two η] at hr0_eq hr0_le hMq
  exact ⟨hr0_eq, hr0_le, M, hMp, hMq,
    (isRenyiFeasible_iff_isAlphaLiftFeasible hPX hA one_lt_two η M).mpr hM_feas,
    hM_util, (renyi_lift_equivalence hPX P_Y hA one_lt_two η).trans hopt⟩

/-- Canonical Rényi auxiliary radius $\rho_\eta^{\mathrm{R}} \triangleq
\max\{\delta_{0, \mathrm{R}}, \bar\delta_\eta^{\mathrm{R}}\}$. -/
noncomputable def renyiRhoEta [Nonempty K] (P_X v : K → ℝ) (β η : ℝ) : ℝ :=
  max (renyiDeltaZero P_X v β η) (renyiDeltaBar P_X β η)

/-- Admissible Rényi radius set $\mathcal{R}_\eta^{\mathrm{R}} \triangleq
\{\rho \in (0, 1) : \eta \le \eta_{\max}^{\mathrm{R}}(\rho)\}$. -/
def renyiAdmissibleRadii [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (v : K → ℝ) (β η : ℝ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ρ < 1 ∧ η ≤ renyiEtaMax P_X P_Y A v β ρ}

/-- Rényi gap certificate $E_\rho^{\mathrm{R}}(\eta, \beta) \triangleq
b_\eta^{\mathrm{R}} \sigma_{\max}^2(W) \max\{G_{-, \mathrm{R}}(\rho), G_{+, \mathrm{R}}(\rho)\}$. -/
noncomputable def renyiGapCertificateE [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) (β η ρ : ℝ) : ℝ :=
  renyiBudgetB β η * maxSingularValueW P_X P_Y A ^ 2 *
    max (renyiGapFactorMinus P_X v β η ρ) (renyiGapFactorPlus P_X β η ρ)

/-- Equality $\rho_\eta^{\mathrm{R}} = \rho_\epsilon$ under `\eqref{renyi-substitution}`. -/
theorem renyiRhoEta_eq [Nonempty K] (P_X v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiRhoEta P_X v β η = rhoEpsilon P_X v β (renyiToLiftEpsilon β η) := by
  change max (renyiDeltaZero P_X v β η) (renyiDeltaBar P_X β η) =
    max (deltaZero P_X v β (renyiToLiftEpsilon β η)) (deltaBar P_X β (renyiToLiftEpsilon β η))
  rw [renyiDeltaZero_eq P_X v hβ η, renyiDeltaBar_eq P_X hβ η]

/-- Equality of admissible radius sets $\mathcal{R}_\eta^{\mathrm{R}} = \mathcal{R}_\epsilon$
under `\eqref{renyi-substitution}`. -/
theorem renyiAdmissibleRadii_eq [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η : ℝ) :
    renyiAdmissibleRadii P_X P_Y A v β η =
      admissibleRadii P_X P_Y A v β (renyiToLiftEpsilon β η) := by
  ext ρ
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ

/-- Equality $E_\rho^{\mathrm{R}}(\eta, \beta) = E_\rho(\epsilon, \beta)$ under
`\eqref{renyi-substitution}`. -/
theorem renyiGapCertificateE_eq [DecidableEq K] [Nonempty K] (P_X P_Y : K → ℝ)
    (A : Matrix K K ℝ) (v : K → ℝ) {β : ℝ} (hβ : 1 < β) (η ρ : ℝ) :
    renyiGapCertificateE P_X P_Y A v β η ρ =
      gapCertificateE P_X P_Y A v β (renyiToLiftEpsilon β η) ρ := by
  change renyiBudgetB β η * maxSingularValueW P_X P_Y A ^ 2 *
      max (renyiGapFactorMinus P_X v β η ρ) (renyiGapFactorPlus P_X β η ρ) =
    liftBudgetB β (renyiToLiftEpsilon β η) * maxSingularValueW P_X P_Y A ^ 2 *
      max (gapFactorMinus P_X v β (renyiToLiftEpsilon β η) ρ)
        (gapFactorPlus P_X β (renyiToLiftEpsilon β η) ρ)
  rw [renyiBudgetB_eq_liftBudgetB hβ η, renyiGapFactorMinus_eq P_X v hβ η ρ,
    renyiGapFactorPlus_eq P_X hβ η ρ]

/-- **Proposition 3 under Rényi substitution (Admissibility test)**:
$\mathcal{R}_\eta^{\mathrm{R}}$ is nonempty if and only if $\rho_\eta^{\mathrm{R}} < 1$,
$r_{0, \mathrm{R}} \le r_Y^\star$, and
$K_{\beta, \rho_\eta^{\mathrm{R}}} \bar\delta_\eta^{\mathrm{R}} \le A_\beta / 2$. -/
theorem prop_renyi_rho_choice_nonempty_iff [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {β η : ℝ}
    (hβ : 1 < β) (hη : 0 < η) :
    (renyiAdmissibleRadii P_X P_Y A v β η).Nonempty ↔
      renyiRhoEta P_X v β η < 1 ∧ renyiSurrogateRadius β η ≤ radiusYStar P_X P_Y A v ∧
        taylorCoeffK β (renyiRhoEta P_X v β η) * renyiDeltaBar P_X β η ≤ quadCoeffA β / 2 := by
  have hε := renyiToLiftEpsilon_pos hβ hη
  rw [renyiAdmissibleRadii_eq P_X P_Y A v hβ η, renyiRhoEta_eq P_X v hβ η,
    renyiSurrogateRadius_eq hβ η, renyiDeltaBar_eq P_X hβ η]
  exact prop_rho_choice_nonempty_iff hPX hPY hAdet hv_norm hβ hε

/-- **Proposition 3 under Rényi substitution**:
taking $\rho_\eta^{\mathrm{R}} = \max\{\delta_{0, \mathrm{R}}, \bar\delta_\eta^{\mathrm{R}}\}$ and
testing $\rho_\eta^{\mathrm{R}} < 1$, $r_{0, \mathrm{R}} \le r_Y^\star$, and
$K_{\beta, \rho_\eta^{\mathrm{R}}} \bar\delta_\eta^{\mathrm{R}} \le A_\beta / 2$ yields
$\rho_\eta^{\mathrm{R}} \in \mathcal{R}_\eta^{\mathrm{R}}$ and minimizes the Rényi gap
certificate `\eqref{renyigap}` (including exact infimum equality) over all
$\rho \in \mathcal{R}_\eta^{\mathrm{R}}$. -/
theorem prop_renyi_rho_choice [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {β η : ℝ} (hβ : 1 < β) (hη : 0 < η)
    (hρ1 : renyiRhoEta P_X v β η < 1)
    (hrY : renyiSurrogateRadius β η ≤ radiusYStar P_X P_Y A v)
    (hKδ : taylorCoeffK β (renyiRhoEta P_X v β η) * renyiDeltaBar P_X β η ≤ quadCoeffA β / 2) :
    renyiRhoEta P_X v β η ∈ renyiAdmissibleRadii P_X P_Y A v β η ∧
      |optimalRenyiUtility P_X P_Y A η β - renyiSurrogateValue P_X P_Y A η β| ≤
        renyiGapCertificateE P_X P_Y A v β η (renyiRhoEta P_X v β η) ∧
      (∀ ρ ∈ renyiAdmissibleRadii P_X P_Y A v β η,
        renyiGapCertificateE P_X P_Y A v β η (renyiRhoEta P_X v β η) ≤
          renyiGapCertificateE P_X P_Y A v β η ρ) ∧
      sInf (renyiGapCertificateE P_X P_Y A v β η '' renyiAdmissibleRadii P_X P_Y A v β η) =
        renyiGapCertificateE P_X P_Y A v β η (renyiRhoEta P_X v β η) := by
  have hε := renyiToLiftEpsilon_pos hβ hη
  rw [renyiRhoEta_eq P_X v hβ η] at hρ1 hKδ ⊢
  rw [renyiSurrogateRadius_eq hβ η] at hrY; rw [renyiDeltaBar_eq P_X hβ η] at hKδ
  have ⟨hmem, hgap, hmin, h_sInf⟩ :=
    prop_rho_choice_mem_and_min hPX hPY hA hAPY hAdet hv hβ hε hρ1 hrY hKδ
  refine ⟨⟨hmem.1, hmem.2.1,
    (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η _).mpr hmem.2.2⟩, ?_, ?_, ?_⟩
  · rw [renyi_lift_equivalence hPX P_Y hA hβ η, renyiSurrogateValue_eq P_X P_Y A hβ η,
      renyiGapCertificateE_eq P_X P_Y A v hβ η]
    exact hgap
  · rintro ρ ⟨hρ0, hρ_lt1, hη_le⟩
    rw [renyiGapCertificateE_eq P_X P_Y A v hβ η, renyiGapCertificateE_eq P_X P_Y A v hβ η]
    exact hmin ρ ⟨hρ0, hρ_lt1, (le_renyiEtaMax_iff_le_epsilonMax P_X P_Y A v hβ η ρ).mp hη_le⟩
  · have himg :
        renyiGapCertificateE P_X P_Y A v β η '' renyiAdmissibleRadii P_X P_Y A v β η =
          gapCertificateE P_X P_Y A v β (renyiToLiftEpsilon β η) ''
            admissibleRadii P_X P_Y A v β (renyiToLiftEpsilon β η) := by
      rw [renyiAdmissibleRadii_eq P_X P_Y A v hβ η]
      ext y
      simp only [Set.mem_image, renyiGapCertificateE_eq P_X P_Y A v hβ η]
    rw [himg, renyiGapCertificateE_eq P_X P_Y A v hβ η]
    exact h_sInf

/-- **Theorem 2 under Rényi privacy**:
for any column-stochastic leakage matrix $A$, the Rényi-feasible posterior set equals
$\{q \in \Delta_Y : \Phi_\beta(q) \le e^{(\beta - 1)\eta}\}$, and there exists an optimal mechanism
`M : PosteriorMixture Y Y P_Y` attaining $V_{\mathrm{R}}(\eta, \beta)$ supported on the extreme
points of `feasibleRenyiPosteriors P_X A β η`. -/
theorem thm_baghal5_renyi_equivalence {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) {β : ℝ} (hβ : 1 < β) {η : ℝ}
    (hη : 0 ≤ η) :
    feasibleRenyiPosteriors P_X A β η =
        {q : Y → ℝ | IsProbDist q ∧ phiAlpha P_X A β q ≤ Real.exp ((β - 1) * η)} ∧
      ∃ M : PosteriorMixture Y Y P_Y, IsRenyiFeasible P_X A β η M ∧
        (∀ u, M.q u ∈ (feasibleRenyiPosteriors P_X A β η).extremePoints ℝ) ∧
        chiSqInfo P_Y M.p M.q = optimalRenyiUtility P_X P_Y A η β := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hset : feasibleRenyiPosteriors P_X A β η =
      {q : Y → ℝ | IsProbDist q ∧ phiAlpha P_X A β q ≤ Real.exp ((β - 1) * η)} := by
    rw [feasibleRenyiPosteriors_eq_feasiblePosteriors hPX hA hβ η]
    change {q : Y → ℝ | IsProbDist q ∧
      phiAlpha P_X A β q ≤ Real.exp (β * renyiToLiftEpsilon β η)} = _
    rw [mul_renyiToLiftEpsilon hβ0 η]
  refine ⟨hset, ?_⟩
  obtain ⟨M, hM_feas, hM_ext, hM_opt⟩ :=
    thm_baghal5_exists_extreme_point_optimizer hPX hPY hA hAPY hβ
      (renyiToLiftEpsilon_nonneg hβ hη)
  refine ⟨M, (isRenyiFeasible_iff_isAlphaLiftFeasible hPX hA hβ η M).mpr hM_feas, ?_, ?_⟩
  · intro u; rw [feasibleRenyiPosteriors_eq_feasiblePosteriors hPX hA hβ η]; exact hM_ext u
  · rw [renyi_lift_equivalence hPX P_Y hA hβ η]; exact hM_opt

end Corollary2RenyiDesign

/-! ### 3. Section III.C: Numerical examples and intended-domain non-vacuity -/

section NumericalExamples

variable {K : Type*} [Fintype K]

/-- For any strictly positive priors $P_X, P_Y$, invertible leakage matrix $A$, unit vector $v$,
$\alpha > 1$, and $\rho \in (0, 1)$, the certified budget $\epsilon_{\max}(\rho)$ is strictly
positive. -/
theorem epsilonMax_pos [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {α ρ : ℝ}
    (hα : 1 < α) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    0 < epsilonMax P_X P_Y A v α ρ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hA_pos := quadCoeffA_pos hα; have hpmin := minPriorX_pos hPX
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

/-- The certified Rényi budget $\eta_{\max}^{\mathrm{R}}(\rho)$ is strictly positive for
$\beta > 1$ and $\rho \in (0, 1)$. -/
theorem renyiEtaMax_pos [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ}
    (hAdet : IsUnit A.det) {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1) {β ρ : ℝ}
    (hβ : 1 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < renyiEtaMax P_X P_Y A v β ρ := by
  have hpos := epsilonMax_pos hPX hPY hAdet hv_norm hβ hρ0 hρ1
  rw [← renyiToLiftEpsilon_renyiEtaMax P_X P_Y A v hβ ρ] at hpos
  exact pos_of_mul_pos_right hpos (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ)).le

/-- **Example 1 (`\label{ex:medical}`, Medical disclosure)**:
sensitive diagnosis prior $P_X = [0.2, 0.3, 0.5]^T$ on `Fin 3`. -/
noncomputable def medicalPX : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]
/-- **Example 1 (`\label{ex:medical}`, Medical disclosure)**:
conditional leakage matrix $P_{X|Y}$ on `Fin 3`. -/
noncomputable def medicalPXY : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![17 / 20, 1 / 10, 3 / 20], ![1 / 10, 4 / 5, 3 / 20], ![1 / 20, 1 / 10, 7 / 10]]
/-- **Example 1 (`\label{ex:medical}`, Medical disclosure)**:
exact rational triage-risk prior $P_Y = P_{X|Y}^{-1} P_X = [16/181, 43/181, 122/181]^T$. -/
noncomputable def medicalPY : Fin 3 → ℝ := ![16 / 181, 43 / 181, 122 / 181]

/-- Strict positivity of the medical diagnosis prior `medicalPX`. -/
theorem isStrictlyPositiveDist_medicalPX : IsStrictlyPositiveDist medicalPX := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [medicalPX], by
    simp [Fin.sum_univ_three, medicalPX]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [medicalPX]⟩

/-- Strict positivity of the medical triage-risk prior `medicalPY`. -/
theorem isStrictlyPositiveDist_medicalPY : IsStrictlyPositiveDist medicalPY := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [medicalPY], by
    simp [Fin.sum_univ_three, medicalPY]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [medicalPY]⟩

/-- Column-stochasticity of the medical leakage matrix `medicalPXY`. -/
theorem isColumnStochastic_medicalPXY : IsColumnStochastic medicalPXY := by
  rw [isColumnStochastic_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [medicalPXY],
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, medicalPXY] <;> norm_num⟩

/-- Exact determinant `181 / 400` of `medicalPXY`. -/
theorem det_medicalPXY : medicalPXY.det = 181 / 400 := by
  rw [Matrix.det_fin_three]; simp [medicalPXY]; norm_num

/-- Invertibility of `medicalPXY`. -/
theorem isUnit_det_medicalPXY : IsUnit medicalPXY.det := by
  rw [det_medicalPXY]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Forward prior consistency `medicalPXY *ᵥ medicalPY = medicalPX`. -/
theorem medicalPXY_mulVec_medicalPY : medicalPXY *ᵥ medicalPY = medicalPX := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, medicalPXY, medicalPY, medicalPX] <;>
    norm_num

private noncomputable def medicalPXYInv : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![218 / 181, -22 / 181, -42 / 181], ![-25 / 181, 235 / 181, -45 / 181],
    ![-12 / 181, -32 / 181, 268 / 181]]

private lemma medicalPXY_inv_eq : medicalPXY⁻¹ = medicalPXYInv := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [medicalPXY, medicalPXYInv] <;> norm_num

private lemma medical_ldl_identity (u : Fin 3 → ℝ) :
    (39 / 10 : ℝ) * ∑ x : Fin 3, u x ^ 2 / medicalPX x -
        ∑ y : Fin 3, (medicalPXYInv *ᵥ u) y ^ 2 / medicalPY y =
      (31507 / 10492 : ℝ) *
          (u 0 + (25113 / 31507 : ℝ) * u 1 + (33183 / 31507 : ℝ) * u 2) ^ 2 +
        (238389 / 63014 : ℝ) * (u 1 - (68863 / 238389 : ℝ) * u 2) ^ 2 +
        (37526 / 1191945 : ℝ) * u 2 ^ 2 := by
  simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, medicalPX, medicalPY, medicalPXYInv]
  ring

/-- Exact $LDL^T$ spectral-norm certificate showing
$\sigma_{\max}^2(W_{\mathrm{med}}) \le 39 / 10$ for the medical disclosure model. -/
theorem maxSingularValueW_sq_medical_le :
    maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 ≤ 39 / 10 := by
  let W := whitenedInverseW medicalPX medicalPY medicalPXY
  have hPX := isStrictlyPositiveDist_medicalPX
  have hPY := isStrictlyPositiveDist_medicalPY
  have h_op : ∀ z : EuclideanSpace ℝ (Fin 3), ‖W.toEuclideanLin z‖ ≤ √(39 / 10) * ‖z‖ := by
    intro z
    let u : Fin 3 → ℝ := fun x ↦ √(medicalPX x) * z.ofLp x
    have hu_eq : diagSqrt medicalPX *ᵥ z.ofLp = u := by ext x; simp [u]
    have hW_norm_sq : ‖W.toEuclideanLin z‖ ^ 2 =
        ∑ y : Fin 3, (medicalPXYInv *ᵥ u) y ^ 2 / medicalPY y := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcoord : (W.toEuclideanLin z).ofLp y =
          (√(medicalPY y))⁻¹ * (medicalPXYInv *ᵥ u) y := by
        change ((diagInvSqrt medicalPY * medicalPXY⁻¹ * diagSqrt medicalPX) *ᵥ z.ofLp) y = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagInvSqrt_mulVec,
          medicalPXY_inv_eq, hu_eq]
      rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (hPY.nonneg y), div_eq_inv_mul]
    have hz_norm_sq : ‖z‖ ^ 2 = ∑ x : Fin 3, u x ^ 2 / medicalPX x := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hne : medicalPX x ≠ 0 := hPX.ne_zero x
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (hPX.nonneg x)]
      field_simp [hne]
    have hdiff_nn : 0 ≤ (39 / 10 : ℝ) * ‖z‖ ^ 2 - ‖W.toEuclideanLin z‖ ^ 2 := by
      rw [hz_norm_sq, hW_norm_sq, medical_ldl_identity u]
      positivity
    have hsq : ‖W.toEuclideanLin z‖ ^ 2 ≤ (√(39 / 10) * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hspec : maxSingularValueW medicalPX medicalPY medicalPXY ≤ √(39 / 10) := by
    rw [maxSingularValueW_eq_spectralNorm]
    exact (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr h_op
  have hsq := pow_le_pow_left₀ (maxSingularValueW_nonneg _ _ _) hspec 2
  exact hsq.trans_eq (Real.sq_sqrt (by norm_num))

private lemma exp_three_fiftieths_bounds :
    (1061836 / 1000000 : ℝ) ≤ Real.exp (3 / 50) ∧
      Real.exp (3 / 50) ≤ 1061872 / 1000000 := by
  have hlow := Real.sum_le_exp_of_nonneg (x := (3 / 50 : ℝ)) (by norm_num) 5
  have hhigh := Real.exp_bound' (x := (3 / 50 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero] at hlow hhigh
  exact ⟨by linarith, by linarith⟩

/-- Zero-sum perturbation vector $[17, -3, -14]^T$ on `Fin 3` used in
`medicalAsymmetricMixture`. -/
noncomputable def medicalDir17 : Fin 3 → ℝ := ![17, -3, -14]

/-- Explicit feasible 2-point asymmetric posterior mixture on `Fin 3`
with weights $p = (73/141, 68/141)$ and posteriors $P_Y + \frac{1}{219}[17,-3,-14]^T$ and
$P_Y - \frac{1}{204}[17,-3,-14]^T$, separating the unrestricted optimum from both $V_0$ and the
symmetric directional line search at $\epsilon = 0.02, \alpha = 3$. -/
noncomputable def medicalAsymmetricMixture : PosteriorMixture (Fin 3) (Fin 2) medicalPY where
  p := fun u ↦ if u = 0 then 73 / 141 else 68 / 141
  q := fun u y ↦
    if u = 0 then medicalPY y + (1 / 219 : ℝ) * medicalDir17 y
    else medicalPY y - (1 / 204 : ℝ) * medicalDir17 y
  p_prob := ⟨fun u ↦ by fin_cases u <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  q_prob := fun u ↦ by
    fin_cases u
    · refine ⟨fun y ↦ by fin_cases y <;> norm_num [medicalPY, medicalDir17], by
        simp [Fin.sum_univ_three, medicalPY, medicalDir17]; norm_num⟩
    · refine ⟨fun y ↦ by fin_cases y <;> norm_num [medicalPY, medicalDir17], by
        simp [Fin.sum_univ_three, medicalPY, medicalDir17]; norm_num⟩
  barycenter := fun y ↦ by
    rw [Fin.sum_univ_two]
    fin_cases y <;> simp [medicalPY, medicalDir17] <;> norm_num

/-- At $\alpha = 3$, the exact symmetric directional line search utility
$t_\epsilon^2 \sigma_{\max}^2(W)$ never exceeds the quadratic surrogate $V_0(\epsilon, 3)$, since
$F_{\max}(r) = 1 + 3 r^2 + |m_3| r^3 \ge 1 + 3 r^2$ for all $r \ge 0$. -/
theorem lineSearch_utility_le_surrogateValue_three [DecidableEq K] [Nonempty K]
    {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {ε : ℝ} (hε0 : 0 ≤ ε) :
    lineSearchScale P_X P_Y A v 3 ε ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ≤
      surrogateValue P_X P_Y A ε 3 := by
  let t := lineSearchScale P_X P_Y A v 3 ε
  have ht_mem := (lem_line_search_sublevel_eq_Icc hPX hPY hAdet hv (by norm_num : (1 : ℝ) ≤ 3)
    hε0).1
  have ht0 : 0 ≤ t := ht_mem.1.1
  have ht_le : directionalLiftMax P_X v 3 t ≤ Real.exp (3 * ε) := ht_mem.2
  rw [(directionalLiftF_three hPX hv.1 hv.2.1 (Or.inl rfl) t).2 ht0] at ht_le
  have hm3_nn : 0 ≤ |skewnessM3 P_X v| * t ^ 3 :=
    mul_nonneg (abs_nonneg _) (pow_nonneg ht0 3)
  have ht_sq : t ^ 2 ≤ surrogateRadiusSq 3 ε := by
    change t ^ 2 ≤ (Real.exp (3 * ε) - 1) / quadCoeffA 3
    have hA3 : quadCoeffA 3 = 3 := by change (3 : ℝ) * (3 - 1) / 2 = 3; norm_num
    rw [hA3]
    linarith
  change t ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ≤
    surrogateRadiusSq 3 ε * maxSingularValueW P_X P_Y A ^ 2
  exact mul_le_mul_of_nonneg_right ht_sq (sq_nonneg _)

/-- **Example 1 (`\label{ex:medical}`, Joint intended-domain non-vacuity for $\alpha = 3,
\rho = 9/10$)**: instantiates Lemma 2, Theorem 1 (`thm_feasible_sandwich`, `thm_feasible_gap`),
Lemma 3 (`lem_line_search_valid_and_utility`), Corollary 2 (`cor_renyi_sandwich`), Proposition 1
(`prop_car1_maximum_attained`), and Theorem 2 (`thm_baghal5_exists_extreme_point_optimizer`) on the
medical disclosure model `(medicalPX, medicalPY, medicalPXY)`. -/
theorem example_medical_nonvacuity :
    ∃ v : Fin 3 → ℝ, IsDominantCenteredSingularVector medicalPX medicalPY medicalPXY v ∧
      0 < epsilonMax medicalPX medicalPY medicalPXY v 3 (9 / 10) ∧
      0 < renyiEtaMax medicalPX medicalPY medicalPXY v 3 (9 / 10) ∧
      (∀ ε, 0 ≤ ε → ε ≤ epsilonMax medicalPX medicalPY medicalPXY v 3 (9 / 10) →
        (liftBudgetB 3 ε * maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 /
            (quadCoeffA 3 + taylorCoeffK 3 (9 / 10) * deltaZero medicalPX v 3 ε) ≤
          optimalChiSqUtility medicalPX medicalPY medicalPXY ε 3 ∧
        optimalChiSqUtility medicalPX medicalPY medicalPXY ε 3 ≤
          liftBudgetB 3 ε * maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 /
            (quadCoeffA 3 - taylorCoeffK 3 (9 / 10) * deltaBar medicalPX 3 ε)) ∧
        |optimalChiSqUtility medicalPX medicalPY medicalPXY ε 3 -
            surrogateValue medicalPX medicalPY medicalPXY ε 3| ≤
          liftBudgetB 3 ε * maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 *
            max (gapFactorMinus medicalPX v 3 ε (9 / 10)) (gapFactorPlus medicalPX 3 ε (9 / 10)) ∧
        safeRadius medicalPX v 3 ε (9 / 10) ≤ lineSearchScale medicalPX medicalPY medicalPXY v 3 ε ∧
        (∃ M : PosteriorMixture (Fin 3) (Fin 3) medicalPY,
          IsAlphaLiftFeasible medicalPX medicalPXY 3 ε M ∧
          (∀ u, M.q u ∈ (feasiblePosteriors medicalPX medicalPXY 3 ε).extremePoints ℝ) ∧
          chiSqInfo medicalPY M.p M.q = optimalChiSqUtility medicalPX medicalPY medicalPXY ε 3)) ∧
      (∀ η, 0 ≤ η → η ≤ renyiEtaMax medicalPX medicalPY medicalPXY v 3 (9 / 10) →
        renyiBudgetB 3 η * maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 /
            (quadCoeffA 3 + taylorCoeffK 3 (9 / 10) * renyiDeltaZero medicalPX v 3 η) ≤
          optimalRenyiUtility medicalPX medicalPY medicalPXY η 3 ∧
        optimalRenyiUtility medicalPX medicalPY medicalPXY η 3 ≤
          renyiBudgetB 3 η * maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 /
            (quadCoeffA 3 - taylorCoeffK 3 (9 / 10) * renyiDeltaBar medicalPX 3 η)) := by
  have hPX := isStrictlyPositiveDist_medicalPX; have hPY := isStrictlyPositiveDist_medicalPY
  have hA := isColumnStochastic_medicalPXY; have hAPY := medicalPXY_mulVec_medicalPY
  have hAdet := isUnit_det_medicalPXY
  obtain ⟨v, hv⟩ := lem_coordinates_exists_dominant_centered_singular_vector (by decide)
    hPX hPY hA hAPY hAdet
  have hα : (1 : ℝ) < 3 := by norm_num
  have hρ0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hρ1 : (9 / 10 : ℝ) < 1 := by norm_num
  refine ⟨v, hv, epsilonMax_pos hPX hPY hAdet hv.1 hα hρ0 hρ1,
    renyiEtaMax_pos hPX hPY hAdet hv.1 hα hρ0 hρ1,
    fun ε hε0 hε ↦ ⟨thm_feasible_sandwich hPX hPY hA hAPY hAdet hv hα hε0 hρ0.le hρ1 hε,
      thm_feasible_gap hPX hPY hA hAPY hAdet hv hα hε0 hρ0.le hρ1 hε,
      (lem_line_search_valid_and_utility hPX hPY hA hAPY hAdet hv hα hε0).2.2.2
        (9 / 10) hρ0.le hρ1 hε,
      thm_baghal5_exists_extreme_point_optimizer hPX hPY hA hAPY hα hε0⟩,
    fun η hη0 hη ↦ cor_renyi_sandwich hPX hPY hA hAPY hAdet hv hα hη0 hρ0.le hρ1 hη⟩

/-- **Example 1 (`\label{ex:medical}`, Non-optimality of symmetric line search and $V_0$)**:
at $\epsilon = 1 / 50$ and $\alpha = 3$, the asymmetric mixture `medicalAsymmetricMixture` is
strictly $\alpha$-lift feasible and attains $\chi^2$-utility strictly greater than
$V_0(1/50, 3) \le 804336 / 10000000$, demonstrating both that $V_0$ is not an upper bound on
$V_{\chi^2}$ and that every symmetric directional line-search mechanism is strictly suboptimal. -/
theorem example_medical_separation :
    surrogateValue medicalPX medicalPY medicalPXY (1 / 50) 3 <
        optimalChiSqUtility medicalPX medicalPY medicalPXY (1 / 50) 3 ∧
      (∀ v, IsDominantCenteredSingularVector medicalPX medicalPY medicalPXY v →
        lineSearchScale medicalPX medicalPY medicalPXY v 3 (1 / 50) ^ 2 *
            maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 ≤
          surrogateValue medicalPX medicalPY medicalPXY (1 / 50) 3 ∧
        lineSearchScale medicalPX medicalPY medicalPXY v 3 (1 / 50) ^ 2 *
            maxSingularValueW medicalPX medicalPY medicalPXY ^ 2 <
          optimalChiSqUtility medicalPX medicalPY medicalPXY (1 / 50) 3) ∧
      ∃ M : PosteriorMixture (Fin 3) (Fin 2) medicalPY,
        IsAlphaLiftFeasible medicalPX medicalPXY 3 (1 / 50) M ∧
        surrogateValue medicalPX medicalPY medicalPXY (1 / 50) 3 < chiSqInfo medicalPY M.p M.q ∧
        chiSqInfo medicalPY M.p M.q ≤
          optimalChiSqUtility medicalPX medicalPY medicalPXY (1 / 50) 3 := by
  have hPX := isStrictlyPositiveDist_medicalPX
  have hPY := isStrictlyPositiveDist_medicalPY
  have hA := isColumnStochastic_medicalPXY
  have hAdet := isUnit_det_medicalPXY
  obtain ⟨hexp_lb, hexp_ub⟩ := exp_three_fiftieths_bounds
  have hV0_le : surrogateValue medicalPX medicalPY medicalPXY (1 / 50) 3 ≤
      804336 / 10000000 := by
    rw [surrogateValue_eq medicalPX medicalPY medicalPXY (1 / 50) (by norm_num) (by norm_num)]
    have hcoeff : 2 * (Real.exp (3 * (1 / 50)) - 1) / (3 * (3 - 1)) ≤
        (1061872 / 1000000 - 1) / 3 := by
      rw [show (3 : ℝ) * (1 / 50) = 3 / 50 by norm_num]
      linarith
    have hcoeff_nn : 0 ≤ 2 * (Real.exp (3 * (1 / 50)) - 1) / (3 * (3 - 1)) := by
      have h1 : 1 ≤ Real.exp (3 * (1 / 50)) := Real.one_le_exp (by norm_num)
      linarith
    have hmul := mul_le_mul hcoeff maxSingularValueW_sq_medical_le (sq_nonneg _) (by norm_num)
    exact hmul.trans_eq (by norm_num)
  have hM_feas : IsAlphaLiftFeasible medicalPX medicalPXY 3 (1 / 50) medicalAsymmetricMixture := by
    rw [isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA (by norm_num : (1 : ℝ) < 3)
      (1 / 50) medicalAsymmetricMixture]
    intro u
    refine ⟨medicalAsymmetricMixture.q_prob u, ?_⟩
    rw [phiAlpha_def]
    have hmul_eq : (3 : ℝ) * (1 / 50) = 3 / 50 := by norm_num
    have hrpow (a : ℝ) : a ^ (3 : ℝ) = a ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hmul_eq]
    simp_rw [hrpow]
    obtain rfl | rfl : u = 0 ∨ u = 1 := by fin_cases u <;> decide
    · have hphi0 : ∑ x, medicalPX x *
          ((medicalPXY *ᵥ medicalAsymmetricMixture.q 0) x / medicalPX x) ^ 3 =
          6422619149 / 6049992384 := by
        simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, medicalPX, medicalPY, medicalPXY,
          medicalDir17, medicalAsymmetricMixture]
        norm_num
      rw [hphi0]; linarith
    · have hphi1 : ∑ x, medicalPX x *
          ((medicalPXY *ᵥ medicalAsymmetricMixture.q 1) x / medicalPX x) ^ 3 =
          305428175 / 287649792 := by
        simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, medicalPX, medicalPY, medicalPXY,
          medicalDir17, medicalAsymmetricMixture]
        norm_num
      rw [hphi1]; linarith
  have hM_chi : chiSqInfo medicalPY medicalAsymmetricMixture.p medicalAsymmetricMixture.q =
      16777795 / 208329152 := by
    simp [chiSqInfo_def, chiSqVec_def, Fin.sum_univ_two, Fin.sum_univ_three, medicalPY,
      medicalDir17, medicalAsymmetricMixture]
    norm_num
  have hV0_lt_M : surrogateValue medicalPX medicalPY medicalPXY (1 / 50) 3 <
      chiSqInfo medicalPY medicalAsymmetricMixture.p medicalAsymmetricMixture.q := by
    rw [hM_chi]; linarith
  have hM_le_opt : chiSqInfo medicalPY medicalAsymmetricMixture.p medicalAsymmetricMixture.q ≤
      optimalChiSqUtility medicalPX medicalPY medicalPXY (1 / 50) 3 :=
    chiSqInfo_le_optimalChiSqUtility hPY medicalAsymmetricMixture hM_feas
  have hV0_lt_opt := hV0_lt_M.trans_le hM_le_opt
  refine ⟨hV0_lt_opt, fun v hv ↦ ?_,
    ⟨medicalAsymmetricMixture, hM_feas, hV0_lt_M, hM_le_opt⟩⟩
  have hls := lineSearch_utility_le_surrogateValue_three hPX hPY hAdet hv
    (by norm_num : (0 : ℝ) ≤ 1 / 50)
  exact ⟨hls, hls.trans_lt hV0_lt_opt⟩

/-- **Example 2 (`\label{ex:smart-meter}`, Smart-meter disclosure)**:
household-type prior $P_X = [0.25, 0.35, 0.40]^T$ on `Fin 3`. -/
noncomputable def smartMeterPX : Fin 3 → ℝ := ![1 / 4, 7 / 20, 2 / 5]
/-- **Example 2 (`\label{ex:smart-meter}`, Smart-meter disclosure)**:
conditional leakage matrix $P_{X|Y}$ on `Fin 3`. -/
noncomputable def smartMeterPXY : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![4 / 5, 3 / 20, 1 / 10], ![3 / 20, 7 / 10, 1 / 5], ![1 / 20, 3 / 20, 7 / 10]]
/-- **Example 2 (`\label{ex:smart-meter}`, Smart-meter disclosure)**:
exact rational load-pattern prior $P_Y = P_{X|Y}^{-1} P_X = [9/47, 15/47, 23/47]^T$. -/
noncomputable def smartMeterPY : Fin 3 → ℝ := ![9 / 47, 15 / 47, 23 / 47]

/-- Strict positivity of the smart-meter household prior `smartMeterPX`. -/
theorem isStrictlyPositiveDist_smartMeterPX : IsStrictlyPositiveDist smartMeterPX := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [smartMeterPX], by
    simp [Fin.sum_univ_three, smartMeterPX]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [smartMeterPX]⟩

/-- Strict positivity of the smart-meter load-pattern prior `smartMeterPY`. -/
theorem isStrictlyPositiveDist_smartMeterPY : IsStrictlyPositiveDist smartMeterPY := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [smartMeterPY], by
    simp [Fin.sum_univ_three, smartMeterPY]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [smartMeterPY]⟩

/-- Column-stochasticity of the smart-meter leakage matrix `smartMeterPXY`. -/
theorem isColumnStochastic_smartMeterPXY : IsColumnStochastic smartMeterPXY := by
  rw [isColumnStochastic_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [smartMeterPXY],
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, smartMeterPXY] <;> norm_num⟩

/-- Exact determinant `141 / 400` of `smartMeterPXY`. -/
theorem det_smartMeterPXY : smartMeterPXY.det = 141 / 400 := by
  rw [Matrix.det_fin_three]; simp [smartMeterPXY]; norm_num

/-- Invertibility of `smartMeterPXY`. -/
theorem isUnit_det_smartMeterPXY : IsUnit smartMeterPXY.det := by
  rw [det_smartMeterPXY]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Forward prior consistency `smartMeterPXY *ᵥ smartMeterPY = smartMeterPX`. -/
theorem smartMeterPXY_mulVec_smartMeterPY : smartMeterPXY *ᵥ smartMeterPY = smartMeterPX := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, smartMeterPXY, smartMeterPY,
      smartMeterPX] <;> norm_num

/-- Each directional $X$-posterior `binaryDirPosteriorX P_X v r u` is a probability distribution
whenever $v \perp \sqrt{P_X}$ and $|r| \le \kappa_\star^{-1}$. -/
theorem isProbDist_binaryDirPosteriorX [Nonempty K] {P_X : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {v : K → ℝ}
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {r : ℝ}
    (hr : |r| ≤ (kappaStar P_X v)⁻¹) (u : Fin 2) :
    IsProbDist (binaryDirPosteriorX P_X v r u) := by
  let s : ℝ := if u = 0 then 1 else -1
  have hs : |s| ≤ 1 := by dsimp [s]; split_ifs <;> norm_num
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hsqrt_ne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
    have hsq : √(P_X x) * √(P_X x) = P_X x := Real.mul_self_sqrt (hPX.nonneg x)
    have hfactor : binaryDirPosteriorX P_X v r u x = P_X x * (1 + s * r * (v x / √(P_X x))) := by
      change (if u = 0 then P_X x + r * √(P_X x) * v x else P_X x - r * √(P_X x) * v x) =
        P_X x * (1 + (if u = 0 then (1 : ℝ) else -1) * r * (v x / √(P_X x)))
      split_ifs
      · calc P_X x + r * √(P_X x) * v x
            = P_X x + r * (√(P_X x) * √(P_X x)) * (v x / √(P_X x)) := by field_simp [hsqrt_ne]
          _ = P_X x * (1 + 1 * r * (v x / √(P_X x))) := by rw [hsq]; ring
      · calc P_X x - r * √(P_X x) * v x
            = P_X x - r * (√(P_X x) * √(P_X x)) * (v x / √(P_X x)) := by field_simp [hsqrt_ne]
          _ = P_X x * (1 + (-1) * r * (v x / √(P_X x))) := by rw [hsq]; ring
    rw [hfactor]
    exact mul_nonneg (hPX.nonneg x) (one_add_mul_div_sqrt_nonneg hPX hs hr x)
  · have horth := sum_sqrt_mul_eq_zero_of_inner_eq_zero hv_orth
    change ∑ x, (if u = 0 then P_X x + r * √(P_X x) * v x
      else P_X x - r * √(P_X x) * v x) = 1
    split_ifs
    · have hterm (x : K) : P_X x + r * √(P_X x) * v x = P_X x + r * (√(P_X x) * v x) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hPX.sum_eq_one, horth, mul_zero,
        add_zero]
    · have hterm (x : K) : P_X x - r * √(P_X x) * v x = P_X x - r * (√(P_X x) * v x) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hPX.sum_eq_one, horth, mul_zero,
        sub_zero]

/-- **Antitonicity of the fixed-direction line-search mechanism in $\alpha$**: for any strictly
positive priors $P_X, P_Y$, invertible $A$, centered
unit vector $v$, $\epsilon \ge 0$, and $1 < \alpha \le \beta$, increasing $\alpha$ tightens the
point-wise lift constraint so that $t_\epsilon(\beta) \le t_\epsilon(\alpha)$ and
$t_\epsilon(\beta)^2 \sigma_{\max}^2(W) \le t_\epsilon(\alpha)^2 \sigma_{\max}^2(W)$. -/
theorem lineSearchScale_antitone_alpha [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv_norm : ‖WithLp.toLp 2 v‖ = 1)
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0)
    {α β ε : ℝ} (hα : 1 < α) (hαβ : α ≤ β) (hε0 : 0 ≤ ε) :
    lineSearchScale P_X P_Y A v β ε ≤ lineSearchScale P_X P_Y A v α ε ∧
      lineSearchScale P_X P_Y A v β ε ^ 2 * maxSingularValueW P_X P_Y A ^ 2 ≤
        lineSearchScale P_X P_Y A v α ε ^ 2 * maxSingularValueW P_X P_Y A ^ 2 := by
  have hβ : 1 < β := hα.trans_le hαβ
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hr_val_pos : 0 < radiusValStar P_X P_Y A v := radiusValStar_pos hPX hPY hAdet hv_norm
  have h0_mem_β : (0 : ℝ) ∈ lineSearchFeasibleSet P_X P_Y A v β ε :=
    ⟨⟨le_rfl, hr_val_pos.le⟩, by
      rw [directionalLiftMax_zero hPX.1]
      exact Real.one_le_exp (mul_nonneg hβ0.le hε0)⟩
  have h_bdd_α : BddAbove (lineSearchFeasibleSet P_X P_Y A v α ε) :=
    ⟨radiusValStar P_X P_Y A v, fun _ hr ↦ hr.1.2⟩
  have hsub :
      lineSearchFeasibleSet P_X P_Y A v β ε ⊆ lineSearchFeasibleSet P_X P_Y A v α ε := by
    rintro r ⟨⟨hr0, hr_val⟩, hF_β⟩
    refine ⟨⟨hr0, hr_val⟩, ?_⟩
    have hr_κ : |r| ≤ (kappaStar P_X v)⁻¹ := by
      rw [abs_of_nonneg hr0]; exact hr_val.trans (min_le_left _ _)
    have hu_le (u : Fin 2) :
        directionalLiftF P_X v α (if u = 0 then 1 else -1) r ≤ Real.exp (α * ε) := by
      have hP : IsProbDist (binaryDirPosteriorX P_X v r u) :=
        isProbDist_binaryDirPosteriorX hPX hv_orth hr_κ u
      have hpow_β : alphaLiftPow (binaryDirPosteriorX P_X v r u) P_X β ≤ Real.exp (β * ε) := by
        rw [alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF hPX v β r u]
        fin_cases u
        · exact (le_max_left _ _).trans hF_β
        · exact (le_max_right _ _).trans hF_β
      have hL_β : alphaLift (binaryDirPosteriorX P_X v r u) P_X β ≤ Real.exp ε := by
        rw [← Real.rpow_le_rpow_iff (alphaLift_pos hP hPX hβ).le (Real.exp_pos ε).le hβ0,
          alphaLift_rpow_eq_alphaLiftPow hP hPX hβ, ← Real.exp_mul, mul_comm ε β]
        exact hpow_β
      have hL_α : alphaLift (binaryDirPosteriorX P_X v r u) P_X α ≤ Real.exp ε :=
        (alphaLift_mono hP hPX hα hαβ).trans hL_β
      have hpow_α : alphaLiftPow (binaryDirPosteriorX P_X v r u) P_X α ≤ Real.exp (α * ε) := by
        rw [← alphaLift_rpow_eq_alphaLiftPow hP hPX hα, mul_comm α ε, Real.exp_mul]
        exact Real.rpow_le_rpow (alphaLift_pos hP hPX hα).le hL_α hα0.le
      rwa [alphaLiftPow_binaryDirPosteriorX_eq_directionalLiftF hPX v α r u] at hpow_α
    exact max_le (by simpa using hu_le 0) (by simpa using hu_le 1)
  have hle : lineSearchScale P_X P_Y A v β ε ≤ lineSearchScale P_X P_Y A v α ε :=
    csSup_le_csSup h_bdd_α ⟨0, h0_mem_β⟩ hsub
  have htβ_nn : 0 ≤ lineSearchScale P_X P_Y A v β ε :=
    le_csSup ⟨radiusValStar P_X P_Y A v, fun _ hr ↦ hr.1.2⟩ h0_mem_β
  exact ⟨hle, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htβ_nn hle 2) (sq_nonneg _)⟩

/-- Quadratic specialization of `directionalLiftF` and `directionalLiftMax` at $\alpha = 2$:
$F_s(r) = 1 + r^2$ and $\max_{s \in \{-1, +1\}} F_s(r) = 1 + r^2$. -/
theorem directionalLiftF_two {P_X : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {v : K → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1)
    (hv_orth : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (r : ℝ) :
    directionalLiftF P_X v 2 s r = 1 + r ^ 2 ∧ directionalLiftMax P_X v 2 r = 1 + r ^ 2 := by
  have hnorm_sq : ∑ x, (v x) ^ 2 = 1 := by
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  have horth_sum : ∑ x, √(P_X x) * v x = 0 := sum_sqrt_mul_eq_zero_of_inner_eq_zero hv_orth
  have hF (s' : ℝ) (hs' : s' = 1 ∨ s' = -1) : directionalLiftF P_X v 2 s' r = 1 + r ^ 2 := by
    have hs'_sq : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
    have hpt (x : K) : P_X x * (1 + s' * r * (v x / √(P_X x))) ^ (2 : ℝ) =
        P_X x + 2 * s' * r * (√(P_X x) * v x) + s' ^ 2 * r ^ 2 * v x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : √(P_X x) * √(P_X x) = P_X x := Real.mul_self_sqrt (hPX.nonneg x)
      have hne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
      calc P_X x * (1 + s' * r * (v x / √(P_X x))) ^ 2
          = (√(P_X x) * √(P_X x)) * (1 + s' * r * (v x / √(P_X x))) ^ 2 := by rw [hsq]
        _ = (√(P_X x) * √(P_X x)) + 2 * s' * r * (√(P_X x) * v x) +
              s' ^ 2 * r ^ 2 * v x ^ 2 := by field_simp [hne]; ring
        _ = P_X x + 2 * s' * r * (√(P_X x) * v x) + s' ^ 2 * r ^ 2 * v x ^ 2 := by rw [hsq]
    change ∑ x, P_X x * (1 + s' * r * (v x / √(P_X x))) ^ (2 : ℝ) = 1 + r ^ 2
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hPX.sum_eq_one, horth_sum, hnorm_sq,
      hs'_sq]
    ring
  refine ⟨hF s hs, ?_⟩
  change max (directionalLiftF P_X v 2 1 r) (directionalLiftF P_X v 2 (-1) r) = 1 + r ^ 2
  rw [hF 1 (Or.inl rfl), hF (-1) (Or.inr rfl), max_self]

/-- Exact coincidence of the fixed-direction line search with both the quadratic surrogate $V_0$
and the optimal utility $V_{\chi^2}$ at $\alpha = 2$ throughout
$0 \le \epsilon \le \frac{1}{2} \log(1 + (r_{\mathrm{val}}^\star)^2)$. -/
theorem lineSearchScale_two_eq [DecidableEq K] [Nonempty K] {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_range : ε ≤ (1 / 2 : ℝ) * Real.log (1 + radiusValStar P_X P_Y A v ^ 2)) :
    lineSearchScale P_X P_Y A v 2 ε = √(Real.exp (2 * ε) - 1) ∧
      lineSearchScale P_X P_Y A v 2 ε ^ 2 * maxSingularValueW P_X P_Y A ^ 2 =
        surrogateValue P_X P_Y A ε 2 ∧
      lineSearchScale P_X P_Y A v 2 ε ^ 2 * maxSingularValueW P_X P_Y A ^ 2 =
        optimalChiSqUtility P_X P_Y A ε 2 := by
  obtain ⟨hr0_eq, hr0_le, _, _, _, _, _, hopt⟩ :=
    cor_alpha2_exact_optimum hPX hPY hA hAPY hAdet hv hε0 hε_range
  let r₀ : ℝ := √(Real.exp (2 * ε) - 1)
  have hr0_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr0_val : r₀ ≤ radiusValStar P_X P_Y A v := hr0_eq.symm.trans_le hr0_le
  have hr0_sq : r₀ ^ 2 = Real.exp (2 * ε) - 1 :=
    Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  have hS_eq : lineSearchFeasibleSet P_X P_Y A v 2 ε = Icc 0 r₀ := by
    ext r; constructor
    · rintro ⟨⟨hr_nn, _⟩, hr_F⟩
      rw [(directionalLiftF_two hPX hv.1 hv.2.1 (Or.inl rfl) r).2] at hr_F
      refine ⟨hr_nn, ?_⟩
      rw [← Real.sqrt_sq hr_nn]
      exact Real.sqrt_le_sqrt (by linarith)
    · rintro ⟨hr_nn, hr_r0⟩
      refine ⟨⟨hr_nn, hr_r0.trans hr0_val⟩, ?_⟩
      rw [(directionalLiftF_two hPX hv.1 hv.2.1 (Or.inl rfl) r).2]
      have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr_nn hr_r0 2
      linarith
  have ht_eq : lineSearchScale P_X P_Y A v 2 ε = r₀ := by
    change sSup (lineSearchFeasibleSet P_X P_Y A v 2 ε) = r₀
    rw [hS_eq]
    exact le_antisymm (csSup_le (Set.nonempty_Icc.mpr hr0_nn) fun _ h ↦ h.2)
      (le_csSup bddAbove_Icc (Set.right_mem_Icc.mpr hr0_nn))
  have hV0_eq : surrogateValue P_X P_Y A ε 2 =
      (Real.exp (2 * ε) - 1) * maxSingularValueW P_X P_Y A ^ 2 := by
    rw [surrogateValue_eq P_X P_Y A ε (by norm_num) (by norm_num)]
    ring
  refine ⟨ht_eq, ?_, ?_⟩
  · rw [ht_eq, hr0_sq, hV0_eq]
  · rw [ht_eq, hr0_sq, hopt]

/-- **Example 2 (`\label{ex:smart-meter}`, Joint intended-domain non-vacuity and exact $\alpha = 2$
coincidence with the quadratic surrogate)**: instantiates Lemma 2, Corollary 1
(`cor_alpha2_exact_optimum`), Corollary 2 (`cor_renyi_beta2_exact`), Lemma 3
(`lem_line_search_valid_and_utility`), and Remark 3 (`optimalChiSqUtility_antitone_alpha`) on the
smart-meter disclosure model `(smartMeterPX, smartMeterPY, smartMeterPXY)`. -/
theorem example_smartMeter_nonvacuity :
    ∃ v : Fin 3 → ℝ, IsDominantCenteredSingularVector smartMeterPX smartMeterPY smartMeterPXY v ∧
      0 < radiusValStar smartMeterPX smartMeterPY smartMeterPXY v ∧
      (∀ ε, 0 ≤ ε →
        ε ≤ (1 / 2 : ℝ) * Real.log (1 +
          radiusValStar smartMeterPX smartMeterPY smartMeterPXY v ^ 2) →
        optimalChiSqUtility smartMeterPX smartMeterPY smartMeterPXY ε 2 =
          (Real.exp (2 * ε) - 1) * maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2) ∧
      (∀ η, 0 ≤ η →
        η ≤ Real.log (1 + radiusValStar smartMeterPX smartMeterPY smartMeterPXY v ^ 2) →
        optimalRenyiUtility smartMeterPX smartMeterPY smartMeterPXY η 2 =
          (Real.exp η - 1) * maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2) ∧
      (∀ {α β ε : ℝ}, 0 ≤ ε → 1 < α → α ≤ β →
        optimalChiSqUtility smartMeterPX smartMeterPY smartMeterPXY ε β ≤
          optimalChiSqUtility smartMeterPX smartMeterPY smartMeterPXY ε α) := by
  have hPX := isStrictlyPositiveDist_smartMeterPX; have hPY := isStrictlyPositiveDist_smartMeterPY
  have hA := isColumnStochastic_smartMeterPXY; have hAPY := smartMeterPXY_mulVec_smartMeterPY
  have hAdet := isUnit_det_smartMeterPXY
  obtain ⟨v, hv⟩ := lem_coordinates_exists_dominant_centered_singular_vector (by decide)
    hPX hPY hA hAPY hAdet
  refine ⟨v, hv, radiusValStar_pos hPX hPY hAdet hv.1,
    fun ε hε0 hε ↦
      (cor_alpha2_exact_optimum hPX hPY hA hAPY hAdet hv hε0 hε).2.2.choose_spec.2.2.2.2,
    fun η hη0 hη ↦
      (cor_renyi_beta2_exact hPX hPY hA hAPY hAdet hv hη0 hη).2.2.choose_spec.2.2.2.2,
    fun hε0 hα hαβ ↦ optimalChiSqUtility_antitone_alpha hPX hPY hA hAPY hε0 hα hαβ⟩

/-- **Example 2 (`\label{ex:smart-meter}`, Monotonicity in $\alpha$ and $\alpha = 2$ coincidence
of the exact line search)**: instantiates `lineSearchScale_antitone_alpha` (in particular across
$\alpha \in \{2, 3, 5, 10\}$) and `lineSearchScale_two_eq` on the smart-meter disclosure model
`(smartMeterPX, smartMeterPY, smartMeterPXY)`. -/
theorem example_smartMeter_lineSearch_antitone :
    ∃ v : Fin 3 → ℝ, IsDominantCenteredSingularVector smartMeterPX smartMeterPY smartMeterPXY v ∧
      (∀ {α β ε : ℝ}, 0 ≤ ε → 1 < α → α ≤ β →
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v β ε ≤
          lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v α ε ∧
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v β ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ≤
          lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v α ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2) ∧
      (∀ ε, 0 ≤ ε →
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 10 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ≤
          lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 5 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ∧
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 5 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ≤
          lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 3 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ∧
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 3 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 ≤
          lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 2 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2) ∧
      (∀ ε, 0 ≤ ε →
        ε ≤ (1 / 2 : ℝ) * Real.log (1 +
          radiusValStar smartMeterPX smartMeterPY smartMeterPXY v ^ 2) →
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 2 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 =
          surrogateValue smartMeterPX smartMeterPY smartMeterPXY ε 2 ∧
        lineSearchScale smartMeterPX smartMeterPY smartMeterPXY v 2 ε ^ 2 *
            maxSingularValueW smartMeterPX smartMeterPY smartMeterPXY ^ 2 =
          optimalChiSqUtility smartMeterPX smartMeterPY smartMeterPXY ε 2) := by
  have hPX := isStrictlyPositiveDist_smartMeterPX
  have hPY := isStrictlyPositiveDist_smartMeterPY
  have hA := isColumnStochastic_smartMeterPXY
  have hAPY := smartMeterPXY_mulVec_smartMeterPY
  have hAdet := isUnit_det_smartMeterPXY
  obtain ⟨v, hv⟩ := lem_coordinates_exists_dominant_centered_singular_vector (by decide)
    hPX hPY hA hAPY hAdet
  refine ⟨v, hv,
    fun hε0 hα hαβ ↦ lineSearchScale_antitone_alpha hPX hPY hAdet hv.1 hv.2.1 hα hαβ hε0,
    fun ε hε0 ↦ ⟨(lineSearchScale_antitone_alpha hPX hPY hAdet hv.1 hv.2.1
        (by norm_num : (1 : ℝ) < 5) (by norm_num : (5 : ℝ) ≤ 10) hε0).2,
      (lineSearchScale_antitone_alpha hPX hPY hAdet hv.1 hv.2.1
        (by norm_num : (1 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 5) hε0).2,
      (lineSearchScale_antitone_alpha hPX hPY hAdet hv.1 hv.2.1
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3) hε0).2⟩,
    fun ε hε0 hε ↦ (lineSearchScale_two_eq hPX hPY hA hAPY hAdet hv hε0 hε).2⟩

/-- Uniform prior $P_X = P_Y = [1/2, 1/2]^T$ on `Fin 2` for the rank-deficient leakage witness of
Proposition 4. -/
noncomputable def rankDeficientDist : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Rank-1 column-stochastic leakage matrix $A$ with all entries $1/2$ on `Fin 2`. -/
noncomputable def rankDeficientLeakageA : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
/-- Nonzero null-space direction $z = [1/2, -1/2]^T \in \mathrm{null}(A)$ with $\bm{1}^T z = 0$. -/
noncomputable def rankDeficientNullZ : Fin 2 → ℝ := ![1 / 2, -1 / 2]

/-- Strict positivity of the uniform prior `rankDeficientDist`. -/
theorem isStrictlyPositiveDist_rankDeficientDist : IsStrictlyPositiveDist rankDeficientDist := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [rankDeficientDist], by
    simp [Fin.sum_univ_two, rankDeficientDist]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [rankDeficientDist]⟩

/-- Column-stochasticity of the rank-1 leakage matrix `rankDeficientLeakageA`. -/
theorem isColumnStochastic_rankDeficientLeakageA : IsColumnStochastic rankDeficientLeakageA := by
  rw [isColumnStochastic_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [rankDeficientLeakageA],
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two, rankDeficientLeakageA] <;> norm_num⟩

/-- Prior consistency `rankDeficientLeakageA *ᵥ rankDeficientDist = rankDeficientDist`. -/
theorem rankDeficientLeakageA_mulVec_dist :
    rankDeficientLeakageA *ᵥ rankDeficientDist = rankDeficientDist := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankDeficientLeakageA, rankDeficientDist] <;>
    norm_num

/-- Non-vanishing of the null-space vector `rankDeficientNullZ`. -/
theorem rankDeficientNullZ_ne_zero : rankDeficientNullZ ≠ 0 := by
  intro h; have h0 : rankDeficientNullZ 0 = 0 := congrFun h 0; norm_num [rankDeficientNullZ] at h0

/-- Null-space membership `rankDeficientLeakageA *ᵥ rankDeficientNullZ = 0`. -/
theorem rankDeficientLeakageA_mulVec_nullZ : rankDeficientLeakageA *ᵥ rankDeficientNullZ = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankDeficientLeakageA,
      rankDeficientNullZ] <;> norm_num

/-- Zero-sum property `∑ y, rankDeficientNullZ y = 0`. -/
theorem sum_rankDeficientNullZ : ∑ y : Fin 2, rankDeficientNullZ y = 0 := by
  simp [Fin.sum_univ_two, rankDeficientNullZ]; norm_num

/-- **Intended-domain non-vacuity for Proposition 4**:
instantiates `prop_null_space_perfect_privacy_achievable` and
`exists_positive_utility_perfect_privacy_iff_null_ne_zero` on the concrete rank-deficient leakage
model `(rankDeficientDist, rankDeficientLeakageA, rankDeficientNullZ)` to witness strictly positive
$\chi^2$-utility at perfect privacy ($\epsilon = 0$). -/
theorem example_rankDeficient_perfect_privacy {α : ℝ} (hα : 1 < α) :
    0 < optimalChiSqUtility rankDeficientDist rankDeficientDist rankDeficientLeakageA 0 α ∧
      ∃ M : PosteriorMixture (Fin 2) (Fin 2) rankDeficientDist,
        (∀ u, M.posteriorX rankDeficientLeakageA u = rankDeficientDist) ∧
        (∀ u, alphaLift (M.posteriorX rankDeficientLeakageA u) rankDeficientDist α = 1) ∧
        IsAlphaLiftFeasible rankDeficientDist rankDeficientLeakageA α 0 M ∧
        0 < chiSqInfo rankDeficientDist M.p M.q := by
  have hP := isStrictlyPositiveDist_rankDeficientDist
  have hA := isColumnStochastic_rankDeficientLeakageA
  have hAPY := rankDeficientLeakageA_mulVec_dist
  have hpos_opt := (exists_positive_utility_perfect_privacy_iff_null_ne_zero hP hP hA hAPY hα).mpr
    ⟨rankDeficientNullZ, rankDeficientNullZ_ne_zero, rankDeficientLeakageA_mulVec_nullZ⟩
  have h_pos : ∀ y : Fin 2, 0 ≤ rankDeficientDist y + 1 * rankDeficientNullZ y := fun y ↦ by
    fin_cases y <;> norm_num [rankDeficientDist, rankDeficientNullZ]
  have h_neg : ∀ y : Fin 2, 0 ≤ rankDeficientDist y - 1 * rankDeficientNullZ y := fun y ↦ by
    fin_cases y <;> norm_num [rankDeficientDist, rankDeficientNullZ]
  have hach := prop_null_space_perfect_privacy_achievable hP hP hAPY rankDeficientNullZ_ne_zero
    rankDeficientLeakageA_mulVec_nullZ sum_rankDeficientNullZ zero_lt_one h_pos h_neg α
  exact ⟨hpos_opt, nullSpaceBinaryMixture hP.1 sum_rankDeficientNullZ h_pos h_neg,
    hach.1, hach.2.1, hach.2.2.1, hach.2.2.2.2⟩

end NumericalExamples

end Papers.arxiv_2610_13685
