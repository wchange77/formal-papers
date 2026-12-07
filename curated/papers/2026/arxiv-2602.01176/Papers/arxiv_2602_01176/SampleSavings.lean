module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01176.Defs
public import Papers.arxiv_2602_01176.KernelRidgeRisk

import Mathlib.Analysis.MeanInequalities

/-!
# High-Fidelity Sample Savings for Residual Multi-Fidelity Learning

Formalization of Corollary 4.2 of `arXiv:2602.01176`. Under the polynomial
effective-dimension capacity condition $\mathrm{df}(\lambda) \le C \lambda^{-\gamma}$ for
$\lambda \in (0, 1]$, we characterize the global minimizer
$\lambda^\star = (\gamma b / A)^{1 / (1 + \gamma)}$ of
$\lambda \mapsto A \lambda + b \lambda^{-\gamma}$ on $(0, \infty)$ via weighted AM-GM / Young's
inequality, show that setting $N = N(\varepsilon; f)$ achieves optimal upper-bound risk
$\varepsilon$, deduce the fixed-design risk guarantee `fixedDesignRisk H P z epsNoise f hlam ≤ eps`
at the optimal regularization $\lambda^\star(N)$ for any $N \ge N(\varepsilon; f)$ whenever
$\lambda^\star(N) \in (0, 1]$ (including the residual learner $u_{\mathrm{LF}} + \hat\delta_\lambda$
on $u_{\mathrm{HF}} - u_{\mathrm{LF}}$), and prove the sample-complexity savings ratio
$N(\varepsilon; u_{\mathrm{HF}} - u_{\mathrm{LF}}) / N(\varepsilon; u_{\mathrm{HF}})
= \kappa^{2\gamma}$.

## Main theorems

- `Papers.arxiv_2602_01176.optimalLambda_pos`: positivity of $\lambda^\star$.
- `Papers.arxiv_2602_01176.optimalLambda_le_one_iff`,
  `Papers.arxiv_2602_01176.optimalLambda_le_one_of_sampleBound_le`: characterization
  $\lambda^\star \le 1 \iff \gamma b \le A$ and sufficiency of $N \ge N(\varepsilon; f)$ with
  $4\gamma\varepsilon \le (1 + \gamma)\|f\|_{\mathcal{H}}^2$.
- `Papers.arxiv_2602_01176.optimalLambda_min`: global optimality of $\lambda^\star$ on
  $(0, \infty)$ via weighted AM-GM.
- `Papers.arxiv_2602_01176.optimalLambda_at_sampleBound`,
  `Papers.arxiv_2602_01176.optimal_bound_eq_eps`: exact evaluation of $\lambda^\star$ and the
  risk upper bound at $N = N(\varepsilon; f)$.
- `Papers.arxiv_2602_01176.cor_savings_bound`,
  `Papers.arxiv_2602_01176.cor_savings_bound_opt`: risk upper bound $\le \varepsilon$ at
  $\lambda^\star(N_0)$ and at the actual $N$-dependent minimizer $\lambda^\star(N)$ when
  $N \ge N(\varepsilon; f)$ and $\lambda^\star \in (0, 1]$.
- `Papers.arxiv_2602_01176.cor_savings_fixedDesignRisk`,
  `Papers.arxiv_2602_01176.cor_savings_fixedDesignRisk_at_optimal`,
  `Papers.arxiv_2602_01176.cor_savings_residual_risk`: fixed-design RKHS risk guarantee
  $R_N(f, \lambda^\star(N)) \le \varepsilon$ wired to `thm_krr` and specialized to the residual
  learner $u_{\mathrm{LF}} + \hat\delta_{\lambda^\star(N)}$.
- `Papers.arxiv_2602_01176.cor_savings_ratio`,
  `Papers.arxiv_2602_01176.cor_savings_lt_one_iff`,
  `Papers.arxiv_2602_01176.cor_savings_gt_one_iff`: sample-complexity ratio $\kappa^{2\gamma}$ and
  criterion $\kappa < 1$ (respectively $\kappa > 1$) for sample savings (respectively degradation).
-/

public section

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real

section OptimalRegularization

/-- Positivity of the sample-complexity prefactor $C_\gamma$ when $C > 0$ and $\gamma > 0$. -/
theorem savingsPrefactor_pos {C gamma : ℝ} (hC : 0 < C) (hgamma : 0 < gamma) :
    0 < savingsPrefactor C gamma := by
  rw [savingsPrefactor_def]
  have h1 : 0 < 1 + gamma := by linarith
  positivity

/-- Positivity of the sample bound $N(\varepsilon; f)$ for nonzero $f$ and positive parameters. -/
theorem sampleBound_pos {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {f : H} (hf : f ≠ 0) :
    0 < sampleBound C sigma gamma eps f := by
  rw [sampleBound_def]
  have hpref : 0 < savingsPrefactor C gamma := savingsPrefactor_pos hC hgamma
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  positivity

/-- For $A > 0$, $b > 0$, and $\gamma > 0$, the optimal regularization parameter
$\lambda^\star = (\gamma b / A)^{1 / (1 + \gamma)}$ is strictly positive. -/
theorem optimalLambda_pos {A b gamma : ℝ} (hA : 0 < A) (hb : 0 < b) (hgamma : 0 < gamma) :
    0 < optimalLambda A b gamma := by
  rw [optimalLambda_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- For $A > 0$, $b > 0$, and $\gamma > 0$, $\lambda^\star \le 1$ if and only if
$\gamma b \le A$. -/
theorem optimalLambda_le_one_iff {A b gamma : ℝ} (hA : 0 < A) (hb : 0 < b) (hgamma : 0 < gamma) :
    optimalLambda A b gamma ≤ 1 ↔ gamma * b ≤ A := by
  rw [optimalLambda_def]
  have hexp : 0 < (1 + gamma)⁻¹ := inv_pos.mpr (by linarith)
  rw [Real.rpow_le_one_iff_of_pos (by positivity)]
  constructor
  · rintro (⟨_, hle0⟩ | ⟨hle1, _⟩)
    · linarith
    · exact (div_le_one hA).mp hle1
  · intro hle
    exact Or.inr ⟨(div_le_one hA).mpr hle, hexp.le⟩

/-- Exact value of the objective $\phi(\lambda) = A \lambda + b \lambda^{-\gamma}$ at
$\lambda^\star = (\gamma b / A)^{1 / (1 + \gamma)}$:
$\phi(\lambda^\star) = (1 + \gamma) \gamma^{-\gamma / (1 + \gamma)}
A^{\gamma / (1 + \gamma)} b^{1 / (1 + \gamma)}$. -/
theorem optimalLambda_val {A b gamma : ℝ} (hA : 0 < A) (hb : 0 < b) (hgamma : 0 < gamma) :
    A * optimalLambda A b gamma + b * (optimalLambda A b gamma) ^ (-gamma) =
      (1 + gamma) * gamma ^ (-gamma / (1 + gamma)) *
        A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
  have hg1 : 0 < 1 + gamma := by linarith
  have hg1_ne : 1 + gamma ≠ 0 := hg1.ne'
  have hbase : 0 < gamma * b / A := by positivity
  rw [optimalLambda_def]
  have hpow1 : (gamma * b / A) ^ ((1 + gamma)⁻¹) =
      gamma ^ ((1 + gamma)⁻¹) * b ^ ((1 + gamma)⁻¹) * A ^ (-(1 + gamma)⁻¹) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hgamma.le hb.le, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
  have hpow2 : ((gamma * b / A) ^ ((1 + gamma)⁻¹)) ^ (-gamma) =
      gamma ^ (-gamma / (1 + gamma)) * b ^ (-gamma / (1 + gamma)) *
        A ^ (gamma / (1 + gamma)) := by
    rw [← Real.rpow_mul hbase.le]
    have hexp : (1 + gamma)⁻¹ * (-gamma) = -gamma / (1 + gamma) := by ring
    rw [hexp, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hgamma.le hb.le, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
    have hneg : -(-gamma / (1 + gamma)) = gamma / (1 + gamma) := by ring
    rw [hneg]
  have hA_term : A * (gamma * b / A) ^ ((1 + gamma)⁻¹) =
      gamma ^ ((1 + gamma)⁻¹) * A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
    rw [hpow1]
    have hA_comb : A * A ^ (-(1 + gamma)⁻¹) = A ^ (gamma / (1 + gamma)) := by
      calc
        A * A ^ (-(1 + gamma)⁻¹)
          = A ^ (1 : ℝ) * A ^ (-(1 + gamma)⁻¹) := by rw [Real.rpow_one]
        _ = A ^ (1 + -(1 + gamma)⁻¹) := by rw [← Real.rpow_add hA]
        _ = A ^ (gamma / (1 + gamma)) := by
          congr 1
          field_simp
          ring
    calc
      A * (gamma ^ ((1 + gamma)⁻¹) * b ^ ((1 + gamma)⁻¹) * A ^ (-(1 + gamma)⁻¹))
        = gamma ^ ((1 + gamma)⁻¹) * (A * A ^ (-(1 + gamma)⁻¹)) * b ^ ((1 + gamma)⁻¹) := by ring
      _ = gamma ^ ((1 + gamma)⁻¹) * A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
        rw [hA_comb]
  have hb_term : b * ((gamma * b / A) ^ ((1 + gamma)⁻¹)) ^ (-gamma) =
      gamma ^ (-gamma / (1 + gamma)) * A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
    rw [hpow2]
    have hb_comb : b * b ^ (-gamma / (1 + gamma)) = b ^ ((1 + gamma)⁻¹) := by
      calc
        b * b ^ (-gamma / (1 + gamma))
          = b ^ (1 : ℝ) * b ^ (-gamma / (1 + gamma)) := by rw [Real.rpow_one]
        _ = b ^ (1 + -gamma / (1 + gamma)) := by rw [← Real.rpow_add hb]
        _ = b ^ ((1 + gamma)⁻¹) := by
          congr 1
          field_simp
          ring
    calc
      b * (gamma ^ (-gamma / (1 + gamma)) * b ^ (-gamma / (1 + gamma)) *
          A ^ (gamma / (1 + gamma)))
        = gamma ^ (-gamma / (1 + gamma)) * A ^ (gamma / (1 + gamma)) *
            (b * b ^ (-gamma / (1 + gamma))) := by ring
      _ = gamma ^ (-gamma / (1 + gamma)) * A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
        rw [hb_comb]
  have hgamma_comb : gamma ^ ((1 + gamma)⁻¹) = gamma * gamma ^ (-gamma / (1 + gamma)) := by
    calc
      gamma ^ ((1 + gamma)⁻¹)
        = gamma ^ (1 + -gamma / (1 + gamma)) := by
          congr 1
          field_simp
          ring
      _ = gamma ^ (1 : ℝ) * gamma ^ (-gamma / (1 + gamma)) := Real.rpow_add hgamma _ _
      _ = gamma * gamma ^ (-gamma / (1 + gamma)) := by rw [Real.rpow_one]
  rw [hA_term, hb_term, hgamma_comb]
  ring

/-- Global optimality of $\lambda^\star = (\gamma b / A)^{1 / (1 + \gamma)}$ on $(0, \infty)$:
for every $\lambda > 0$,
$A \lambda^\star + b (\lambda^\star)^{-\gamma} \le A \lambda + b \lambda^{-\gamma}$.
Proved via the weighted AM-GM / Young inequality with weights
$w_1 = \gamma / (1 + \gamma)$ and $w_2 = 1 / (1 + \gamma)$. -/
theorem optimalLambda_min {A b gamma lam : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hgamma : 0 < gamma) (hlam : 0 < lam) :
    A * optimalLambda A b gamma + b * (optimalLambda A b gamma) ^ (-gamma) ≤
      A * lam + b * lam ^ (-gamma) := by
  have hg1 : 0 < 1 + gamma := by linarith
  have hg1_ne : 1 + gamma ≠ 0 := hg1.ne'
  have hgamma_ne : gamma ≠ 0 := hgamma.ne'
  let w1 : ℝ := gamma / (1 + gamma)
  let w2 : ℝ := (1 + gamma)⁻¹
  let p1 : ℝ := ((1 + gamma) / gamma) * A * lam
  let p2 : ℝ := (1 + gamma) * b * lam ^ (-gamma)
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hp1 : 0 ≤ p1 := by positivity
  have hp2 : 0 ≤ p2 := by positivity
  have hw_sum : w1 + w2 = 1 := by
    dsimp [w1, w2]
    field_simp
    ring
  have harith : w1 * p1 + w2 * p2 = A * lam + b * lam ^ (-gamma) := by
    dsimp [w1, w2, p1, p2]
    field_simp
  have hgeom : p1 ^ w1 * p2 ^ w2 =
      (1 + gamma) * gamma ^ (-gamma / (1 + gamma)) *
        A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
    have hp1_pow : p1 ^ w1 =
        (1 + gamma) ^ w1 * gamma ^ (-w1) * A ^ w1 * lam ^ w1 := by
      dsimp [p1]
      rw [Real.mul_rpow (by positivity) hlam.le, Real.mul_rpow (by positivity) hA.le,
        div_eq_mul_inv, Real.mul_rpow hg1.le (by positivity),
        Real.inv_rpow hgamma.le, ← Real.rpow_neg hgamma.le]
    have hp2_pow : p2 ^ w2 =
        (1 + gamma) ^ w2 * b ^ w2 * (lam ^ (-gamma)) ^ w2 := by
      dsimp [p2]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlam.le _),
        Real.mul_rpow hg1.le hb.le]
    have hg1_pow : (1 + gamma) ^ w1 * (1 + gamma) ^ w2 = 1 + gamma := by
      rw [← Real.rpow_add hg1, hw_sum, Real.rpow_one]
    have hlam_pow : lam ^ w1 * (lam ^ (-gamma)) ^ w2 = 1 := by
      rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      have hexp : w1 + -gamma * w2 = 0 := by
        dsimp [w1, w2]
        field_simp
        ring
      rw [hexp, Real.rpow_zero]
    rw [hp1_pow, hp2_pow]
    calc
      (1 + gamma) ^ w1 * gamma ^ (-w1) * A ^ w1 * lam ^ w1 *
          ((1 + gamma) ^ w2 * b ^ w2 * (lam ^ (-gamma)) ^ w2)
        = ((1 + gamma) ^ w1 * (1 + gamma) ^ w2) * gamma ^ (-w1) * A ^ w1 * b ^ w2 *
            (lam ^ w1 * (lam ^ (-gamma)) ^ w2) := by ring
      _ = (1 + gamma) * gamma ^ (-gamma / (1 + gamma)) *
            A ^ (gamma / (1 + gamma)) * b ^ ((1 + gamma)⁻¹) := by
        rw [hg1_pow, hlam_pow, mul_one]
        have hneg_w1 : -w1 = -gamma / (1 + gamma) := by
          dsimp [w1]
          ring
        rw [hneg_w1]
  rw [optimalLambda_val hA hb hgamma, ← hgeom, ← harith]
  exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 hp2 hw_sum

end OptimalRegularization

section SampleBoundEvaluation

/-- Closed-form expression for the optimal regularization parameter
$\lambda^\star = \frac{4 \gamma \varepsilon}{(1 + \gamma) \|f\|_{\mathcal{H}}^2}$
when evaluated at $N_0 = N(\varepsilon; f)$ with $A = \|f\|_{\mathcal{H}}^2 / 4$ and
$b = C \sigma^2 / N_0$. -/
theorem optimalLambda_at_sampleBound {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {f : H} (hf : f ≠ 0) :
    let N0 := sampleBound C sigma gamma eps f
    let A := ‖f‖ ^ 2 / 4
    let b := C * sigma ^ 2 / N0
    optimalLambda A b gamma = 4 * gamma * eps / ((1 + gamma) * ‖f‖ ^ 2) := by
  intro N0 A b
  have hg1 : 0 < 1 + gamma := by linarith
  have hg1_ne : 1 + gamma ≠ 0 := hg1.ne'
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN0_pos : 0 < N0 := sampleBound_pos hC hsigma hgamma heps hf
  have hrhs_pos : 0 < 4 * gamma * eps / ((1 + gamma) * ‖f‖ ^ 2) := by positivity
  have hratio : gamma * b / A =
      (4 * gamma * eps / ((1 + gamma) * ‖f‖ ^ 2)) ^ (1 + gamma) := by
    have hN0_eq : N0 = C * (1 + gamma) ^ (1 + gamma) * gamma ^ (-gamma) * (4 : ℝ) ^ (-gamma) *
        sigma ^ 2 * ‖f‖ ^ (2 * gamma) * eps ^ (-(1 + gamma)) := by
      dsimp [N0]
      rw [sampleBound_def, savingsPrefactor_def]
    have h4 : (4 : ℝ) / (4 : ℝ) ^ (-gamma) = (4 : ℝ) ^ (1 + gamma) := by
      rw [Real.rpow_neg (by norm_num), div_inv_eq_mul,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    have hg : gamma / gamma ^ (-gamma) = gamma ^ (1 + gamma) := by
      rw [Real.rpow_neg hgamma.le, div_inv_eq_mul, Real.rpow_add hgamma, Real.rpow_one]
    have he : (eps ^ (-(1 + gamma)))⁻¹ = eps ^ (1 + gamma) := by
      rw [Real.rpow_neg heps.le, inv_inv]
    have hf_pow : (‖f‖ ^ (2 * gamma) * ‖f‖ ^ 2)⁻¹ = ((‖f‖ ^ 2) ^ (1 + gamma))⁻¹ := by
      congr 1
      rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_add hfnorm, ← Real.rpow_mul hfnorm.le]
      congr 1
      push_cast
      ring
    have hg1_inv : ((1 + gamma) ^ (1 + gamma))⁻¹ = ((1 + gamma)⁻¹) ^ (1 + gamma) := by
      rw [Real.inv_rpow hg1.le]
    have hnum : gamma * b / A =
        (4 / (4 : ℝ) ^ (-gamma)) * (gamma / gamma ^ (-gamma)) *
          (eps ^ (-(1 + gamma)))⁻¹ * ((1 + gamma) ^ (1 + gamma))⁻¹ *
          (‖f‖ ^ (2 * gamma) * ‖f‖ ^ 2)⁻¹ := by
      dsimp [A, b]
      rw [hN0_eq]
      have hC_ne : C ≠ 0 := hC.ne'
      have hs_ne : sigma ≠ 0 := hsigma.ne'
      have h4_ne : (4 : ℝ) ^ (-gamma) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hg_ne : gamma ^ (-gamma) ≠ 0 := (Real.rpow_pos_of_pos hgamma _).ne'
      have hg1p_ne : (1 + gamma) ^ (1 + gamma) ≠ 0 := (Real.rpow_pos_of_pos hg1 _).ne'
      have he_ne : eps ^ (-(1 + gamma)) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
      have hf_ne : ‖f‖ ≠ 0 := hfnorm.ne'
      have hfg_ne : ‖f‖ ^ (2 * gamma) ≠ 0 := (Real.rpow_pos_of_pos hfnorm _).ne'
      field_simp
    rw [hnum, h4, hg, he, hf_pow, hg1_inv]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) heps.le, Real.mul_rpow (by norm_num) hgamma.le,
      mul_inv_rev, Real.mul_rpow (by positivity) (by positivity),
      ← Real.inv_rpow (sq_nonneg ‖f‖)]
    ring
  rw [optimalLambda_def, hratio, ← Real.rpow_mul hrhs_pos.le, mul_inv_cancel₀ hg1_ne, Real.rpow_one]

/-- At $N_0 = N(\varepsilon; f)$ with $A = \|f\|_{\mathcal{H}}^2 / 4$ and
$b = C \sigma^2 / N_0$, the minimized risk upper bound equals $\varepsilon$. -/
theorem optimal_bound_eq_eps {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {f : H} (hf : f ≠ 0) :
    let N0 := sampleBound C sigma gamma eps f
    let A := ‖f‖ ^ 2 / 4
    let b := C * sigma ^ 2 / N0
    A * optimalLambda A b gamma + b * (optimalLambda A b gamma) ^ (-gamma) = eps := by
  intro N0 A b
  have hg1 : 0 < 1 + gamma := by linarith
  have hg1_ne : 1 + gamma ≠ 0 := hg1.ne'
  have hgamma_ne : gamma ≠ 0 := hgamma.ne'
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN0_pos : 0 < N0 := sampleBound_pos hC hsigma hgamma heps hf
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let lamStar := optimalLambda A b gamma
  have hlam_pos : 0 < lamStar := optimalLambda_pos hA_pos hb_pos hgamma
  have hlam_pow : lamStar ^ (1 + gamma) = gamma * b / A := by
    dsimp [lamStar]
    rw [optimalLambda_def, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hg1_ne, Real.rpow_one]
  have hb_eq : b = (A / gamma) * lamStar ^ (1 + gamma) := by
    rw [hlam_pow]
    field_simp
  have hlam_val : lamStar = 4 * gamma * eps / ((1 + gamma) * ‖f‖ ^ 2) :=
    optimalLambda_at_sampleBound hC hsigma hgamma heps hf
  calc
    A * lamStar + b * lamStar ^ (-gamma)
      = A * lamStar + (A / gamma) * (lamStar ^ (1 + gamma) * lamStar ^ (-gamma)) := by
        rw [hb_eq]; ring
    _ = A * lamStar + (A / gamma) * lamStar := by
        rw [← Real.rpow_add hlam_pos]
        have hexp : 1 + gamma + -gamma = 1 := by ring
        rw [hexp, Real.rpow_one]
    _ = A * lamStar * ((1 + gamma) / gamma) := by
        field_simp
        ring
    _ = eps := by
        rw [hlam_val]
        dsimp [A]
        have hf_ne : ‖f‖ ≠ 0 := hfnorm.ne'
        field_simp

end SampleBoundEvaluation

section CorollarySavings

/-- **Corollary 4.2 (HF-sample savings, risk bound).**
Suppose the effective-dimension capacity condition $\mathrm{df}(\lambda) \le C \lambda^{-\gamma}$
holds for all $\lambda \in (0, 1]$ (assumed in the paper for $\gamma \in (0, 1]$ and valid here for
all $\gamma > 0$). For any sample size $N \ge N(\varepsilon; f)$ and target $f \neq 0$ satisfying
$4 \gamma \varepsilon \le (1 + \gamma) \|f\|_{\mathcal{H}}^2$ (so $\lambda^\star \in (0, 1]$),
evaluating the risk upper bound of Theorem 4.1 at $\lambda^\star$ guarantees risk at most
$\varepsilon$. -/
theorem cor_savings_bound {H : Type*} [NormedAddCommGroup H]
    {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {f : H} (hf : f ≠ 0)
    (hN : sampleBound C sigma gamma eps f ≤ (N : ℝ))
    (hlam1 : 4 * gamma * eps ≤ (1 + gamma) * ‖f‖ ^ 2)
    (hcap : ∀ lam ∈ Set.Ioc 0 1, effectiveDim K lam ≤ C * lam ^ (-gamma)) :
    let N0 := sampleBound C sigma gamma eps f
    let A := ‖f‖ ^ 2 / 4
    let lamStar := optimalLambda A (C * sigma ^ 2 / N0) gamma
    (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar ≤ eps := by
  intro N0 A lamStar
  have hg1 : 0 < 1 + gamma := by linarith
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN0_pos : 0 < N0 := sampleBound_pos hC hsigma hgamma heps hf
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hb_pos : 0 < C * sigma ^ 2 / N0 := by positivity
  have hlam_pos : 0 < lamStar := optimalLambda_pos hA_pos hb_pos hgamma
  have hlam_eq : lamStar = 4 * gamma * eps / ((1 + gamma) * ‖f‖ ^ 2) :=
    optimalLambda_at_sampleBound hC hsigma hgamma heps hf
  have hlam_le_one : lamStar ≤ 1 := by
    rw [hlam_eq, div_le_one (by positivity)]
    exact hlam1
  have hdf : effectiveDim K lamStar ≤ C * lamStar ^ (-gamma) :=
    hcap lamStar ⟨hlam_pos, hlam_le_one⟩
  have hvar1 : (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar ≤
      (sigma ^ 2 / (N : ℝ)) * (C * lamStar ^ (-gamma)) :=
    mul_le_mul_of_nonneg_left hdf (by positivity)
  have hvar2 : (sigma ^ 2 / (N : ℝ)) * (C * lamStar ^ (-gamma)) ≤
      (sigma ^ 2 / N0) * (C * lamStar ^ (-gamma)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg sigma) hN0_pos hN
  have hopt : A * lamStar + (C * sigma ^ 2 / N0) * lamStar ^ (-gamma) = eps :=
    optimal_bound_eq_eps hC hsigma hgamma heps hf
  calc
    (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar
      ≤ (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / N0) * (C * lamStar ^ (-gamma)) := by
        linarith
    _ = A * lamStar + (C * sigma ^ 2 / N0) * lamStar ^ (-gamma) := by
        dsimp [A]; ring
    _ = eps := hopt

/-- **Corollary 4.2 (Sample-complexity savings ratio, Eq. (4)).**
For any nonzero high-fidelity field $u_{\mathrm{HF}}$ and low-fidelity predictor
$u_{\mathrm{LF}}$, the ratio of the sample bound for the discrepancy
$\delta = u_{\mathrm{HF}} - u_{\mathrm{LF}}$ to that for $u_{\mathrm{HF}}$ equals
$\kappa^{2\gamma}$, where $\kappa = \|u_{\mathrm{HF}} - u_{\mathrm{LF}}\|_{\mathcal{H}} /
\|u_{\mathrm{HF}}\|_{\mathcal{H}}$. -/
theorem cor_savings_ratio {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {uHF : H} (huHF : uHF ≠ 0) (uLF : H) :
    sampleBound C sigma gamma eps (uHF - uLF) / sampleBound C sigma gamma eps uHF =
      (complexityRatio uHF uLF) ^ (2 * gamma) := by
  have hpref_ne : savingsPrefactor C gamma ≠ 0 := (savingsPrefactor_pos hC hgamma).ne'
  have hsigma_ne : sigma ≠ 0 := hsigma.ne'
  have heps_ne : eps ^ (-(1 + gamma)) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
  rw [sampleBound_def, sampleBound_def, complexityRatio_def,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  field_simp

/-- Residual learning strictly reduces the sample-complexity bound compared to direct learning
($N(\varepsilon; u_{\mathrm{HF}} - u_{\mathrm{LF}}) < N(\varepsilon; u_{\mathrm{HF}})$) if and
only if the discrepancy has strictly smaller RKHS norm than the high-fidelity field
($\kappa < 1$). -/
theorem cor_savings_lt_one_iff {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {uHF : H} (huHF : uHF ≠ 0) (uLF : H) :
    sampleBound C sigma gamma eps (uHF - uLF) < sampleBound C sigma gamma eps uHF ↔
      complexityRatio uHF uLF < 1 := by
  have hdenom_pos : 0 < sampleBound C sigma gamma eps uHF :=
    sampleBound_pos hC hsigma hgamma heps huHF
  have hkappa_nonneg : 0 ≤ complexityRatio uHF uLF := by
    rw [complexityRatio_def]
    positivity
  rw [← div_lt_one hdenom_pos, cor_savings_ratio hC hsigma hgamma heps huHF uLF]
  rcases eq_or_lt_of_le hkappa_nonneg with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
  · rw [Real.rpow_lt_one_iff_of_pos hpos]
    constructor
    · rintro (⟨_, hlt0⟩ | ⟨hlt1, _⟩)
      · linarith
      · exact hlt1
    · intro hlt1
      exact Or.inr ⟨hlt1, by positivity⟩

/-- Conversely, a misleading low-fidelity model with $\kappa > 1$ strictly increases the
sample-complexity bound ($N(\varepsilon; u_{\mathrm{HF}} - u_{\mathrm{LF}}) >
N(\varepsilon; u_{\mathrm{HF}})$). -/
theorem cor_savings_gt_one_iff {H : Type*} [NormedAddCommGroup H]
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {uHF : H} (huHF : uHF ≠ 0) (uLF : H) :
    sampleBound C sigma gamma eps uHF < sampleBound C sigma gamma eps (uHF - uLF) ↔
      1 < complexityRatio uHF uLF := by
  have hdenom_pos : 0 < sampleBound C sigma gamma eps uHF :=
    sampleBound_pos hC hsigma hgamma heps huHF
  have hkappa_nonneg : 0 ≤ complexityRatio uHF uLF := by
    rw [complexityRatio_def]
    positivity
  rw [← one_lt_div hdenom_pos, cor_savings_ratio hC hsigma hgamma heps huHF uLF]
  rcases eq_or_lt_of_le hkappa_nonneg with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
  · rw [Real.one_lt_rpow_iff_of_pos hpos]
    constructor
    · rintro (⟨hgt1, _⟩ | ⟨_, hlt0⟩)
      · exact hgt1
      · linarith
    · intro hgt1
      exact Or.inl ⟨hgt1, by positivity⟩

end CorollarySavings

section WiredCorollarySavings

/-- For $N \ge N(\varepsilon; f)$ and $4 \gamma \varepsilon \le (1 + \gamma) \|f\|_{\mathcal{H}}^2$,
the optimal regularization parameter $\lambda^\star(N) = (\gamma (C \sigma^2 / N) /
(\|f\|_{\mathcal{H}}^2 / 4))^{1 / (1 + \gamma)}$ satisfies $\lambda^\star(N) \le 1$. -/
theorem optimalLambda_le_one_of_sampleBound_le {H : Type*} [NormedAddCommGroup H]
    {N : ℕ} [NeZero N] {C sigma gamma eps : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma) (heps : 0 < eps)
    {f : H} (hf : f ≠ 0)
    (hN : sampleBound C sigma gamma eps f ≤ (N : ℝ))
    (hlam1 : 4 * gamma * eps ≤ (1 + gamma) * ‖f‖ ^ 2) :
    optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma ≤ 1 := by
  have hg1 : 0 < 1 + gamma := by linarith
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN0_pos : 0 < sampleBound C sigma gamma eps f := sampleBound_pos hC hsigma hgamma heps hf
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [optimalLambda_le_one_iff (by positivity) (by positivity) hgamma]
  have hstep1 : gamma * (C * sigma ^ 2 / (N : ℝ)) ≤
      gamma * (C * sigma ^ 2 / sampleBound C sigma gamma eps f) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hN0_pos hN) hgamma.le
  have hstep2 : gamma * (C * sigma ^ 2 / sampleBound C sigma gamma eps f) ≤ ‖f‖ ^ 2 / 4 := by
    rw [← optimalLambda_le_one_iff (by positivity) (by positivity) hgamma,
      optimalLambda_at_sampleBound hC hsigma hgamma heps hf, div_le_one (by positivity)]
    exact hlam1
  exact hstep1.trans hstep2

/-- **Corollary 4.2 (Risk upper bound at the optimal regularization $\lambda^\star(N)$).**
Under the effective-dimension capacity condition $\mathrm{df}(\lambda) \le C \lambda^{-\gamma}$
on $(0, 1]$, for any sample size $N \ge N(\varepsilon; f)$ with $\lambda^\star(N) \le 1$, the risk
upper bound evaluated at $\lambda^\star(N)$ is at most $\varepsilon$. -/
theorem cor_savings_bound_opt {H : Type*} [NormedAddCommGroup H]
    {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    {C sigma gamma eps : ℝ} (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma)
    (heps : 0 < eps) {f : H} (hf : f ≠ 0)
    (hN : sampleBound C sigma gamma eps f ≤ (N : ℝ))
    (hlam_le : optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma ≤ 1)
    (hcap : ∀ lam ∈ Set.Ioc 0 1, effectiveDim K lam ≤ C * lam ^ (-gamma)) :
    let lamStar := optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma
    (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar ≤ eps := by
  intro lamStar
  set N0 := sampleBound C sigma gamma eps f
  set A := ‖f‖ ^ 2 / 4
  set bN := C * sigma ^ 2 / (N : ℝ)
  set b0 := C * sigma ^ 2 / N0
  have hg1 : 0 < 1 + gamma := by linarith
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN0_pos : 0 < N0 := sampleBound_pos hC hsigma hgamma heps hf
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hbN_pos : 0 < bN := by dsimp [bN]; positivity
  have hb0_pos : 0 < b0 := by dsimp [b0]; positivity
  have hlam_pos : 0 < lamStar := optimalLambda_pos hA_pos hbN_pos hgamma
  have hdf : effectiveDim K lamStar ≤ C * lamStar ^ (-gamma) :=
    hcap lamStar ⟨hlam_pos, hlam_le⟩
  have hstep1 : (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar ≤
      A * lamStar + bN * lamStar ^ (-gamma) := by
    have hmul : (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar ≤
        (sigma ^ 2 / (N : ℝ)) * (C * lamStar ^ (-gamma)) :=
      mul_le_mul_of_nonneg_left hdf (by positivity)
    calc (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim K lamStar
        ≤ (lamStar / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * (C * lamStar ^ (-gamma)) := by
          linarith
      _ = A * lamStar + bN * lamStar ^ (-gamma) := by
          dsimp [A, bN]; ring
  have hb_le : bN ≤ b0 := div_le_div_of_nonneg_left (by positivity) hN0_pos hN
  have hrpow_le : bN ^ ((1 + gamma)⁻¹) ≤ b0 ^ ((1 + gamma)⁻¹) :=
    Real.rpow_le_rpow hbN_pos.le hb_le (inv_nonneg.mpr hg1.le)
  have hval_le : A * lamStar + bN * lamStar ^ (-gamma) ≤
      A * optimalLambda A b0 gamma + b0 * (optimalLambda A b0 gamma) ^ (-gamma) := by
    rw [optimalLambda_val hA_pos hbN_pos hgamma, optimalLambda_val hA_pos hb0_pos hgamma]
    exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  exact (hstep1.trans hval_le).trans_eq (optimal_bound_eq_eps hC hsigma hgamma heps hf)

/-- **Corollary 4.2 (Fixed-design RKHS risk guarantee at $\lambda^\star(N)$).**
Combining `thm_krr` with `cor_savings_bound_opt`, whenever $N \ge N(\varepsilon; f)$ and
$\lambda^\star(N) \le 1$, the fixed-design squared prediction risk at the optimal regularization
$\lambda^\star(N)$ satisfies $R_N(f, \lambda^\star(N)) \le \varepsilon$. -/
theorem cor_savings_fixedDesignRisk_at_optimal {Z H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (epsNoise : Fin N → Ω → ℝ) (f : H)
    {C sigma gamma eps : ℝ}
    (hint1 : ∀ i, Integrable (epsNoise i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (epsNoise i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, epsNoise i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (epsNoise i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (epsNoise i) (epsNoise j) P))
    (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma) (heps : 0 < eps)
    (hf : f ≠ 0)
    (hN : sampleBound C sigma gamma eps f ≤ (N : ℝ))
    (hlam_le : optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma ≤ 1)
    (hcap : ∀ lam ∈ Set.Ioc 0 1, effectiveDim (rkhsScaledKernel H z) lam ≤ C * lam ^ (-gamma)) :
    fixedDesignRisk H P z epsNoise f
      (optimalLambda_pos
        (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (by norm_num : (0 : ℝ) < 4))
        (div_pos (mul_pos hC (sq_pos_of_pos hsigma)) (Nat.cast_pos.mpr (NeZero.pos N)))
        hgamma) ≤ eps :=
  (thm_krr P z epsNoise f _ sigma hint1 hint2 hmean hvar hindep).trans
    (cor_savings_bound_opt (rkhsScaledKernel H z) hC hsigma hgamma heps hf hN hlam_le hcap)

/-- Existential form of Corollary 4.2: whenever $N \ge N(\varepsilon; f)$
and $\lambda^\star(N) \le 1$, there exists $\lambda \in (0, 1]$ (witnessed by
$\lambda^\star(N)$) achieving $R_N(f, \lambda) \le \varepsilon$. -/
theorem cor_savings_fixedDesignRisk {Z H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (epsNoise : Fin N → Ω → ℝ) (f : H)
    {C sigma gamma eps : ℝ}
    (hint1 : ∀ i, Integrable (epsNoise i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (epsNoise i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, epsNoise i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (epsNoise i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (epsNoise i) (epsNoise j) P))
    (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma) (heps : 0 < eps)
    (hf : f ≠ 0)
    (hN : sampleBound C sigma gamma eps f ≤ (N : ℝ))
    (hlam_le : optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma ≤ 1)
    (hcap : ∀ lam ∈ Set.Ioc 0 1, effectiveDim (rkhsScaledKernel H z) lam ≤ C * lam ^ (-gamma)) :
    ∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧ fixedDesignRisk H P z epsNoise f hlam ≤ eps :=
  ⟨optimalLambda (‖f‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma,
    optimalLambda_pos
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (by norm_num : (0 : ℝ) < 4))
      (div_pos (mul_pos hC (sq_pos_of_pos hsigma)) (Nat.cast_pos.mpr (NeZero.pos N)))
      hgamma,
    hlam_le,
    cor_savings_fixedDesignRisk_at_optimal P z epsNoise f
      hint1 hint2 hmean hvar hindep hC hsigma hgamma heps hf hN hlam_le hcap⟩

/-- **Corollary 4.2 (Residual learner fixed-design risk guarantee).**
Whenever $N \ge N(\varepsilon; u_{\mathrm{HF}} - u_{\mathrm{LF}})$ and the residual optimal
regularization satisfies $\lambda^\star(N) \le 1$, the residual KRR predictor
$u_{\mathrm{LF}} + \hat\delta_{\lambda^\star(N)}$ achieves expected fixed-design squared
prediction error at most $\varepsilon$. -/
theorem cor_savings_residual_risk {Z H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (epsNoise : Fin N → Ω → ℝ) (uHF uLF : H)
    {C sigma gamma eps : ℝ}
    (hint1 : ∀ i, Integrable (epsNoise i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (epsNoise i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, epsNoise i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (epsNoise i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (epsNoise i) (epsNoise j) P))
    (hC : 0 < C) (hsigma : 0 < sigma) (hgamma : 0 < gamma) (heps : 0 < eps)
    (hdiff : uHF - uLF ≠ 0)
    (hN : sampleBound C sigma gamma eps (uHF - uLF) ≤ (N : ℝ))
    (hlam_le : optimalLambda (‖uHF - uLF‖ ^ 2 / 4) (C * sigma ^ 2 / (N : ℝ)) gamma ≤ 1)
    (hcap : ∀ lam ∈ Set.Ioc 0 1, effectiveDim (rkhsScaledKernel H z) lam ≤ C * lam ^ (-gamma)) :
    let hlam := optimalLambda_pos
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hdiff)) (by norm_num : (0 : ℝ) < 4))
      (div_pos (mul_pos hC (sq_pos_of_pos hsigma)) (Nat.cast_pos.mpr (NeZero.pos N)))
      hgamma
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ((uLF (z i) +
          RKHS.krrEstimator H z (fun j ↦ (uHF (z j) + epsNoise j ω) - uLF (z j)) hlam (z i)) -
        uHF (z i)) ^ 2 ∂P) ≤ eps := by
  intro hlam
  exact (thm_krr_residual_learner P z epsNoise uHF uLF hlam sigma
      hint1 hint2 hmean hvar hindep).trans
    (cor_savings_bound_opt (rkhsScaledKernel H z) hC hsigma hgamma heps hdiff hN hlam_le hcap)

end WiredCorollarySavings

end Papers.arxiv_2602_01176
