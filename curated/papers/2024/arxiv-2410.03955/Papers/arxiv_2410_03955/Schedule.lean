module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.Convergence

/-!
# Explicit Hyperparameter Schedule and Iteration-Complexity Bounds (Theorem 1)

This module defines the explicit hyperparameter schedule (`paperBeta`, `paperTheta`,
`paperGamma`, `paperEta`, `paperIterations`) and problem-dependent polynomial complexity
prefactors (`paperThetaInvConst`, `paperGammaInvConst`, `paperScaledComplexityConst`,
`paperComplexityConst`, `paperUnitBetaScale`, `paperUnitComplexityConst`) for Theorem 1 of
`arXiv:2410.03955v1` under standard Lean axioms, and proves positivity,
step-size admissibility, noise-variance domination, and $O(\varepsilon^{-7} \delta^{-3})$
iteration-count bounds.

## Main declarations

* `Papers.arxiv_2410_03955.paperBeta`, `Papers.arxiv_2410_03955.paperTheta`,
  `Papers.arxiv_2410_03955.paperGamma`, `Papers.arxiv_2410_03955.paperEta`,
  `Papers.arxiv_2410_03955.paperInitLyapBound`, `Papers.arxiv_2410_03955.paperIterations`:
  explicit penalty, moving-average, step-size, initial Lyapunov potential, and iteration-count
  formulas.
* `Papers.arxiv_2410_03955.paperThetaInvConst`, `Papers.arxiv_2410_03955.paperGammaInvConst`,
  `Papers.arxiv_2410_03955.paperScaledComplexityConst`,
  `Papers.arxiv_2410_03955.paperComplexityConst`, `Papers.arxiv_2410_03955.paperUnitBetaScale`,
  `Papers.arxiv_2410_03955.paperUnitComplexityConst`: problem-dependent polynomial complexity
  prefactors independent of `ε` and `δ` (except `paperUnitBetaScale` on `δ`).
* `Papers.arxiv_2410_03955.paperEta_admissible`, `Papers.arxiv_2410_03955.paperNoise_le`,
  `Papers.arxiv_2410_03955.paperIterations_le`, `Papers.arxiv_2410_03955.paperUnitBetaScale_le`,
  `Papers.arxiv_2410_03955.paperComplexityConst_nonneg`,
  `Papers.arxiv_2410_03955.paperScaledComplexityConst_le_mul_cube`: admissibility of `paperEta`,
  uniform $\varepsilon^2 / 30$ noise-budget bounds, $O(\varepsilon^{-7} \delta^{-3})$ upper bound on
  `paperIterations`, and scaling estimates for `paperUnitBetaScale` and
  `paperScaledComplexityConst`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Theorem 1 (`\label{theorem}`, lines 826--834, 2084--2094) and Appendix B.3
    (`\label{proof_thm}`, lines 2181--2280): `paperBeta`, `paperTheta`, `paperGamma`,
    `paperEta`, `paperIterations`, `paperNoise_le`, `paperIterations_le`.

## Formalization notes

* Uses the repaired tracking constants (`10`, `6`, `8`, $L_{\nabla f} = \tau / c_g^2$, bounded
  $C_h$) and carries both the exact `c_β = 1` schedule (`paperComplexityConst`) and the scaled
  penalty schedule (`paperUnitBetaScale`, `paperUnitComplexityConst`); see
  `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Explicit Hyperparameter Schedule and Complexity Prefactors -/

section HyperparameterSchedule

/-- Penalty parameter $\beta = c_\beta / (\varepsilon \delta)$. -/
noncomputable def paperBeta (c_β ε δ : ℝ) : ℝ :=
  c_β / (ε * δ)

theorem paperBeta_def (c_β ε δ : ℝ) : paperBeta c_β ε δ = c_β / (ε * δ) := by rfl

/-- Positivity of `paperBeta` whenever `0 < c_β`, `0 < ε`, and `0 < δ`. -/
theorem paperBeta_pos {c_β ε δ : ℝ} (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < paperBeta c_β ε δ :=
  div_pos hcβ (mul_pos hε hδ)

/-- Moving-average gradient momentum parameter $\theta = \Theta(\varepsilon^4 \delta^2)$ chosen
to keep all noise-variance contributions of order $\varepsilon^2 / 30$ and ensure
$\theta \le 1/3$. -/
noncomputable def paperTheta (b₀ b₁ b₂ bc b_k : ℕ)
    (τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ : ℝ) : ℝ :=
  let L_f := τ / c_g
  let B_g : ℝ := (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)
  let B_h : ℝ := (Nat.min bc b_k : ℝ)
  let D₁ : ℝ := 23040 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1
  let D₃ : ℝ := 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1
  min (1 / 3) (min (ε ^ 2 * B_g / D₁) (ε ^ 4 * δ ^ 2 * B_h / D₃))

/-- Moving-average function-value momentum parameter
$\gamma_1 = \gamma_2 = \Theta(\varepsilon^4 \delta^2)$ ensuring $\gamma \le 1/5$,
$\gamma \le \frac{5 n_0 \theta}{3 b_0}$, $\gamma \le \frac{5 m \theta}{3 b_c}$, and
$\varepsilon^2 / 30$ value-tracking noise terms. -/
noncomputable def paperGamma (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) : ℝ :=
  let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_dh := σ_dh + L_h
  let B_12 : ℝ := (Nat.min b₁ b₂ : ℝ)
  let D₂ : ℝ := 460800 * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 + 1
  let D₄ : ℝ := 115200 * c_β ^ 2 * σ_h ^ 2 * C_dh ^ 2 + 1
  min (1 / 5)
    (min (5 * (n₀ : ℝ) * θ / (3 * (b₀ : ℝ)))
      (min (5 * (m : ℝ) * θ / (3 * (bc : ℝ)))
        (min (ε ^ 2 * B_12 / D₂) (ε ^ 4 * δ ^ 2 * (b_k : ℝ) / D₄))))

/-- Primal step size $\eta = \Theta(\varepsilon^5 \delta^3)$ satisfying all smoothness,
descent, and tracking stability inequalities together with $\eta \le \min(\theta, \gamma)$. -/
noncomputable def paperEta (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) : ℝ :=
  let β := paperBeta c_β ε δ
  let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
  let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  let L_f := τ / c_g
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_dh := σ_dh + L_h
  let L_F := 2 * (L_dg * L_f + L_df * L_g ^ 2)
  let L_H := L_dh * C_h + L_h ^ 2
  min (1 / (12 * (L_F + β * L_H) + 1))
    (min (θ / (8 * √3 * L_F + 1))
      (min (θ / (8 * √3 * β * L_H + 1))
        (min (γ * (b₀ : ℝ) / (80 * √6 * L_g * L_df * C_dg * (n₀ : ℝ) + 1))
          (min (γ * (bc : ℝ) / (40 * √6 * β * L_h * C_dh * (m : ℝ) + 1))
            (min θ γ)))))

/-- Uniform upper bound on $\mathbb{E}[Y(\mathrm{init})] + C_F$ at a feasible initialization $w^0$
when $\eta \le \min(\theta, \gamma)$, independent of $\beta, \varepsilon, \delta, T$. -/
noncomputable def paperInitLyapBound (n₀ b₀ : ℕ)
    (τ L_g c_g C_g σ_dg initVarF : ℝ) : ℝ :=
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_F := max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)
  2 * C_F + 4 * initVarF +
    (320 * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (b₀ : ℝ)) * (C_g - c_g) ^ 2

theorem paperInitLyapBound_def (n₀ b₀ : ℕ) (τ L_g c_g C_g σ_dg initVarF : ℝ) :
    paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF =
      2 * max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) + 4 * initVarF +
        (320 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (b₀ : ℝ)) *
          (C_g - c_g) ^ 2 := by rfl

/-- Explicit iteration count $T = \max(1, \lceil 720 \cdot \mathrm{InitBound} / (\eta \varepsilon^2)
\rceil)$ ensuring $\frac{24}{\eta T} (\mathbb{E}[Y(\mathrm{init})] + C_F) \le \varepsilon^2 / 30$.
-/
noncomputable def paperIterations (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ) : ℕ :=
  let η := paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  let I₀ := paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF
  max 1 (Nat.ceil (720 * I₀ / (η * ε ^ 2)))

theorem paperIterations_def (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ) :
    paperIterations n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF =
      max 1 (Nat.ceil (720 * paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF /
        (paperEta n₀ b₀ m bc b₁ b₂ b_k
            τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ * ε ^ 2))) := by rfl

/-- Auxiliary constant bounding $\theta^{-1} / (\max(1, \varepsilon^{-1})^4 \max(1,
\delta^{-1})^2)$. -/
noncomputable def paperThetaInvConst (b₀ b₁ b₂ bc b_k : ℕ)
    (τ L_g c_g L_h C_h σ_dg σ_dh c_β : ℝ) : ℝ :=
  let L_f := τ / c_g
  let B_g : ℝ := (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)
  let B_h : ℝ := (Nat.min bc b_k : ℝ)
  let D₁ : ℝ := 23040 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1
  let D₃ : ℝ := 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1
  3 + D₁ / B_g + D₃ / B_h

/-- Auxiliary constant bounding $\gamma^{-1} / (\max(1, \varepsilon^{-1})^4 \max(1,
\delta^{-1})^2)$. -/
noncomputable def paperGammaInvConst (b₀ b₁ b₂ bc b_k : ℕ)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β : ℝ) : ℝ :=
  let C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_dh := σ_dh + L_h
  let B_12 : ℝ := (Nat.min b₁ b₂ : ℝ)
  let D₂ : ℝ := 460800 * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 + 1
  let D₄ : ℝ := 115200 * c_β ^ 2 * σ_h ^ 2 * C_dh ^ 2 + 1
  5 + C_θ + D₂ / B_12 + D₄ / (b_k : ℝ)

/-- Explicit polynomial prefactor $C$ (independent of $\varepsilon, \delta$) such that
$T \le C \max(1, \varepsilon^{-1})^7 \max(1, \delta^{-1})^3 + 1$. -/
noncomputable def paperScaledComplexityConst (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF : ℝ) : ℝ :=
  let L_f := τ / c_g
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_dh := σ_dh + L_h
  let L_F := 2 * (L_dg * L_f + L_df * L_g ^ 2)
  let L_H := L_dh * C_h + L_h ^ 2
  let C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
  let C_γ := paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β
  let I₀ := paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF
  let K_η :=
    (12 * L_F + 12 * c_β * L_H + 1) +
    (8 * √3 * L_F + 1) * C_θ +
    (8 * √3 * c_β * L_H + 1) * C_θ +
    ((80 * √6 * L_g * L_df * C_dg * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ +
    ((40 * √6 * c_β * L_h * C_dh * (m : ℝ) + 1) / (bc : ℝ)) * C_γ +
    C_θ + C_γ
  720 * I₀ * K_η

/-- Complexity prefactor for the paper's exact $\beta = 1 / (\varepsilon \delta)$ (`c_β = 1`)
schedule. -/
noncomputable def paperComplexityConst (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF : ℝ) : ℝ :=
  paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 initVarF

theorem paperComplexityConst_def (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF : ℝ) :
    paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF =
      paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 initVarF := by rfl

/-- Penalty scale factor achieving literal $\le \varepsilon$ feasibility and complementarity
residuals when `0 < ε ≤ 1`. -/
noncomputable def paperUnitBetaScale (m : ℕ) (τ L_g c_g δ : ℝ) : ℝ :=
  let G_F := 2 * (τ / c_g) * L_g
  max 1 (max (√(2 * (G_F ^ 2 + 1)) * (m : ℝ)) (2 * (m : ℝ) * (G_F ^ 2 + 1) / δ))

/-- Problem-dependent complexity prefactor (independent of $\varepsilon, \delta$) for the scaled
unit-constant $\le \varepsilon$ guarantee $T \le C_{\mathrm{unit}} \varepsilon^{-7} \delta^{-6} + 1$
when `0 < ε ≤ 1` and `0 < δ ≤ 1`. -/
noncomputable def paperUnitComplexityConst (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF : ℝ) : ℝ :=
  let G_F := 2 * (τ / c_g) * L_g
  let K_β := max 1 (max (√(2 * (G_F ^ 2 + 1)) * (m : ℝ)) (2 * (m : ℝ) * (G_F ^ 2 + 1)))
  paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF * K_β ^ 3

theorem paperUnitComplexityConst_def (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF : ℝ) :
    paperUnitComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF =
      let G_F := 2 * (τ / c_g) * L_g
      let K_β := max 1 (max (√(2 * (G_F ^ 2 + 1)) * (m : ℝ)) (2 * (m : ℝ) * (G_F ^ 2 + 1)))
      paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF * K_β ^ 3 := by rfl

end HyperparameterSchedule

/-! ### 2. Positivity, Admissibility, Noise, and Iteration-Bound Lemmas -/

section ScheduleLemmas

private lemma min_nat3_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (1 : ℝ) ≤ (Nat.min a (Nat.min b c) : ℝ) := by
  exact_mod_cast le_min ha (le_min hb hc)

private lemma min_nat2_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 : ℝ) ≤ (Nat.min a b : ℝ) := by
  exact_mod_cast le_min ha hb

private lemma eps_delta_cap_bounds (ε δ : ℝ) :
    1 ≤ max 1 ε⁻¹ ∧ 1 ≤ max 1 δ⁻¹ ∧ ε⁻¹ ≤ max 1 ε⁻¹ ∧ δ⁻¹ ≤ max 1 δ⁻¹ :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_right _ _, le_max_right _ _⟩

/-- Positivity of `paperTheta` for positive batch sizes and tolerances. -/
theorem paperTheta_pos {b₀ b₁ b₂ bc b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k) (τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    0 < paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ := by
  dsimp only [paperTheta]
  have hBg : (1 : ℝ) ≤ (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := min_nat3_pos hb₀1 hb₁ hb₂
  have hBh : (1 : ℝ) ≤ (Nat.min bc b_k : ℝ) := min_nat2_pos hbc1 hbk
  refine lt_min (by norm_num) (lt_min ?_ ?_)
  · exact div_pos (mul_pos (pow_pos hε 2) (by linarith)) (by positivity)
  · exact div_pos (mul_pos (mul_pos (pow_pos hε 4) (pow_pos hδ 2)) (by linarith)) (by positivity)

/-- Upper bound `paperTheta ≤ 1 / 3` required by Lemma 5 and Lemma 8. -/
theorem paperTheta_le_third (b₀ b₁ b₂ bc b_k : ℕ)
    (τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ : ℝ) :
    paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ ≤ 1 / 3 :=
  min_le_left _ _

/-- Positivity of `paperGamma` for positive batch sizes and tolerances. -/
theorem paperGamma_pos {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ := by
  dsimp only [paperGamma]
  have hθ0 := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  have hn₀ : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hb₀1.trans hb₀n
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbc1.trans hbcm
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hB12 : (1 : ℝ) ≤ (Nat.min b₁ b₂ : ℝ) := min_nat2_pos hb₁ hb₂
  have hbkR : (1 : ℝ) ≤ (b_k : ℝ) := by exact_mod_cast hbk
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hθ0) (by linarith)
  · exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hθ0) (by linarith)
  · exact div_pos (mul_pos (pow_pos hε 2) (by linarith)) (by positivity)
  · exact div_pos (mul_pos (mul_pos (pow_pos hε 4) (pow_pos hδ 2)) (by linarith)) (by positivity)

/-- Upper bound `paperGamma ≤ 1 / 5` required by Lemmas 6, 7, and 9. -/
theorem paperGamma_le_fifth (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) :
    paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ ≤ 1 / 5 :=
  min_le_left _ _

/-- Coupling constraint `paperGamma ≤ 5 * n₀ * paperTheta / (3 * b₀)`. -/
theorem paperGamma_le_theta_n0 (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) :
    paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ ≤
      5 * (n₀ : ℝ) * paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ /
        (3 * (b₀ : ℝ)) :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Coupling constraint `paperGamma ≤ 5 * m * paperTheta / (3 * bc)`. -/
theorem paperGamma_le_theta_m (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) :
    paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ ≤
      5 * (m : ℝ) * paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ /
        (3 * (bc : ℝ)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- Positivity of `paperEta` under valid regularity constants and positive tolerances. -/
theorem paperEta_pos {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh)
    (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ := by
  dsimp only [paperEta]
  have hβ0 := paperBeta_pos hcβ hε hδ
  have hθ0 := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  have hγ0 := paperGamma_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_g σ_dg σ_h
    σ_dh c_β ε δ hε hδ
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hLF : 0 ≤ 2 * (L_dg * (τ / c_g) + τ / c_g ^ 2 * L_g ^ 2) := by positivity
  have hLH : 0 ≤ L_dh * C_h + L_h ^ 2 := by positivity
  have hCdg : 0 ≤ σ_dg + L_g := add_nonneg hσ_dg hL_g
  have hCdh : 0 ≤ σ_dh + L_h := add_nonneg hσ_dh hL_h
  refine lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos hθ0 (by positivity))
      (lt_min (div_pos hθ0 (by positivity))
        (lt_min (div_pos (mul_pos hγ0 (by linarith)) (by positivity))
          (lt_min (div_pos (mul_pos hγ0 (by linarith)) (by positivity))
            (lt_min hθ0 hγ0)))))

private lemma mul_div_add_one_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ b / (a + 1)) :
    a * x ≤ b := by
  have ha1 : 0 < a + 1 := by linarith
  have h1 : a * x ≤ a * (b / (a + 1)) := mul_le_mul_of_nonneg_left hx ha
  have h2 : a * (b / (a + 1)) = b * (a / (a + 1)) := by ring
  have h3 : a / (a + 1) ≤ 1 := (div_le_one ha1).mpr (by linarith)
  exact h1.trans (h2 ▸ mul_le_of_le_one_right hb h3)

/-- Step size `paperEta` is bounded above by `paperTheta`. -/
theorem paperEta_le_theta {n₀ b₀ m bc b₁ b₂ b_k : ℕ}
    (τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) :
    paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ ≤
      paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))

/-- Step size `paperEta` is bounded above by `paperGamma`. -/
theorem paperEta_le_gamma {n₀ b₀ m bc b₁ b₂ b_k : ℕ}
    (τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) :
    paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ ≤
      paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))

/-- The explicit step size `paperEta` satisfies all five Lyapunov-descent admissibility
inequalities required by `penaltyRun_kkt_convergence`. -/
theorem paperEta_admissible {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh) (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    let β := paperBeta c_β ε δ
    let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    let η := paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    12 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) + β * (L_dh * C_h + L_h ^ 2)) * η ≤ 1 ∧
    8 * √3 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)) * η ≤ θ ∧
    8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) * η ≤ θ ∧
    80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) * η ≤ γ * (b₀ : ℝ) ∧
    40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) * η ≤ γ * (bc : ℝ) := by
  intro β θ γ η
  have hβ0 : 0 < β := paperBeta_pos hcβ hε hδ
  have hθ0 : 0 < θ := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    hε hδ
  have hγnn : 0 ≤ γ := by
    dsimp only [γ, paperGamma]
    exact le_min (by norm_num) (le_min (by positivity) (le_min (by positivity) (le_min
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hε.le 4) (sq_nonneg _))
        (Nat.cast_nonneg _)) (by positivity)))))
  have hCdg : 0 ≤ σ_dg + L_g := add_nonneg hσ_dg hL_g
  have hCdh : 0 ≤ σ_dh + L_h := add_nonneg hσ_dh hL_h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine mul_div_add_one_le (by positivity) zero_le_one ?_
    exact min_le_left _ _
  · refine mul_div_add_one_le (by positivity) hθ0.le ?_
    exact (min_le_right _ _).trans (min_le_left _ _)
  · have hrew : 8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) =
        8 * √3 * β * (L_dh * C_h + L_h ^ 2) := by ring
    rw [hrew]
    refine mul_div_add_one_le (by positivity) hθ0.le ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · refine mul_div_add_one_le (by positivity) (mul_nonneg hγnn (Nat.cast_nonneg _)) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · refine mul_div_add_one_le (by positivity) (mul_nonneg hγnn (Nat.cast_nonneg _)) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

/-- Total stochastic noise budget under `paperTheta` and `paperGamma` is bounded by
`4 * (ε ^ 2 / 30)`. -/
theorem paperNoise_le {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ}
    (hL_g : 0 ≤ L_g) (hL_h : 0 ≤ L_h) (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh)
    (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    let β := paperBeta c_β ε δ
    let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    768 * θ * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
      15360 * γ * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 / (Nat.min b₁ b₂ : ℝ) +
      192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
      3840 * γ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 / (b_k : ℝ) ≤ 4 * (ε ^ 2 / 30) := by
  intro β θ γ
  have hBg : (0 : ℝ) < (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := by
    have := min_nat3_pos hb₀1 hb₁ hb₂; linarith
  have hB12 : (0 : ℝ) < (Nat.min b₁ b₂ : ℝ) := by
    have := min_nat2_pos hb₁ hb₂; linarith
  have hBh : (0 : ℝ) < (Nat.min bc b_k : ℝ) := by
    have := min_nat2_pos hbc1 hbk; linarith
  have hbkR : (0 : ℝ) < (b_k : ℝ) := Nat.cast_pos.mpr hbk
  have hCdg : 0 ≤ σ_dg + L_g := add_nonneg hσ_dg hL_g
  have hCdh : 0 ≤ σ_dh + L_h := add_nonneg hσ_dh hL_h
  have hθ_1 : θ ≤ ε ^ 2 * (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) /
      (23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hθ_3 : θ ≤ ε ^ 4 * δ ^ 2 * (Nat.min bc b_k : ℝ) /
      (5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hγ_2 : γ ≤ ε ^ 2 * (Nat.min b₁ b₂ : ℝ) /
      (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_4 : γ ≤ ε ^ 4 * δ ^ 2 * (b_k : ℝ) /
      (115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have ht1 : 768 * θ * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) /
      (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) ≤ ε ^ 2 / 30 := by
    have hm : 23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) * θ ≤
        ε ^ 2 * (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) :=
      mul_div_add_one_le (by positivity) (by positivity) hθ_1
    rw [div_le_iff₀ hBg]
    nlinarith
  have ht2 : 15360 * γ * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 /
      (Nat.min b₁ b₂ : ℝ) ≤ ε ^ 2 / 30 := by
    have hm : 460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * γ ≤
        ε ^ 2 * (Nat.min b₁ b₂ : ℝ) :=
      mul_div_add_one_le (by positivity) (by positivity) hγ_2
    rw [div_le_iff₀ hB12]
    nlinarith
  have ht3 : 192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) /
      (Nat.min bc b_k : ℝ) ≤ ε ^ 2 / 30 := by
    have hm : 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) * θ ≤
        ε ^ 4 * δ ^ 2 * (Nat.min bc b_k : ℝ) :=
      mul_div_add_one_le (by positivity) (by positivity) hθ_3
    have hmul : 5760 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) ≤
        ε ^ 2 * (Nat.min bc b_k : ℝ) := by
      have hden : 0 < ε ^ 2 * δ ^ 2 := by positivity
      have hscaled : (5760 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2)) * (ε ^ 2 * δ ^ 2) =
          5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) * θ := by
        dsimp only [β, paperBeta]; field_simp
      rw [← mul_le_mul_iff_left₀ hden, hscaled]
      calc 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) * θ
          ≤ ε ^ 4 * δ ^ 2 * (Nat.min bc b_k : ℝ) := hm
        _ = (ε ^ 2 * (Nat.min bc b_k : ℝ)) * (ε ^ 2 * δ ^ 2) := by ring
    rw [div_le_iff₀ hBh]
    linarith
  have ht4 : 3840 * γ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 / (b_k : ℝ) ≤ ε ^ 2 / 30 := by
    have hm : 115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 * γ ≤
        ε ^ 4 * δ ^ 2 * (b_k : ℝ) :=
      mul_div_add_one_le (by positivity) (by positivity) hγ_4
    have hmul : 115200 * γ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 ≤ ε ^ 2 * (b_k : ℝ) := by
      have hden : 0 < ε ^ 2 * δ ^ 2 := by positivity
      have hscaled : (115200 * γ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2) * (ε ^ 2 * δ ^ 2) =
          115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 * γ := by
        dsimp only [β, paperBeta]; field_simp
      rw [← mul_le_mul_iff_left₀ hden, hscaled]
      calc 115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 * γ
          ≤ ε ^ 4 * δ ^ 2 * (b_k : ℝ) := hm
        _ = (ε ^ 2 * (b_k : ℝ)) * (ε ^ 2 * δ ^ 2) := by ring
    rw [div_le_iff₀ hbkR]
    linarith
  linarith

private lemma paperTheta_inv_le {b₀ b₁ b₂ bc b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    (τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ)⁻¹ ≤
      paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β *
        (max 1 ε⁻¹) ^ 4 * (max 1 δ⁻¹) ^ 2 := by
  set M_ε := max 1 ε⁻¹
  set M_δ := max 1 δ⁻¹
  obtain ⟨hMε1, hMδ1, hεM, hδM⟩ := eps_delta_cap_bounds ε δ
  have hMM : 1 ≤ M_ε ^ 4 * M_δ ^ 2 :=
    (one_le_pow₀ hMε1).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hMδ1))
  have hθ0 := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  set C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
  have hBg : (1 : ℝ) ≤ (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := min_nat3_pos hb₀1 hb₁ hb₂
  have hBh : (1 : ℝ) ≤ (Nat.min bc b_k : ℝ) := min_nat2_pos hbc1 hbk
  set B_g : ℝ := (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)
  set B_h : ℝ := (Nat.min bc b_k : ℝ)
  set D₁ : ℝ := 23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1
  set D₃ : ℝ := 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₃ : 0 < D₃ := by dsimp [D₃]; positivity
  have hCθ_pos : 0 < C_θ := by dsimp [C_θ, paperThetaInvConst]; positivity
  have hRHS_pos : 0 < C_θ * M_ε ^ 4 * M_δ ^ 2 := by positivity
  rw [inv_le_comm₀ hθ0 hRHS_pos, inv_eq_one_div]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [div_le_div_iff₀ hRHS_pos (by norm_num)]
    have h3C : (3 : ℝ) ≤ C_θ := by
      dsimp only [C_θ, paperThetaInvConst]
      have hd1 : 0 ≤ D₁ / B_g := div_nonneg hD₁.le (by linarith)
      have hd3 : 0 ≤ D₃ / B_h := div_nonneg hD₃.le (by linarith)
      linarith
    nlinarith [mul_le_mul h3C hMM zero_le_one (by positivity)]
  · rw [div_le_div_iff₀ hRHS_pos hD₁]
    have hD1C : D₁ / B_g ≤ C_θ := by
      dsimp only [C_θ, paperThetaInvConst]
      have hd3 : 0 ≤ D₃ / B_h := div_nonneg hD₃.le (by linarith)
      linarith
    have hε2 : ε⁻¹ ^ 2 ≤ M_ε ^ 4 * M_δ ^ 2 := by
      calc ε⁻¹ ^ 2 ≤ M_ε ^ 2 := pow_le_pow_left₀ (by positivity) hεM 2
        _ ≤ M_ε ^ 4 := pow_le_pow_right₀ hMε1 (by decide)
        _ ≤ M_ε ^ 4 * M_δ ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hMδ1)
    have hmul : (D₁ / B_g) * ε⁻¹ ^ 2 ≤ C_θ * M_ε ^ 4 * M_δ ^ 2 := by
      calc (D₁ / B_g) * ε⁻¹ ^ 2 ≤ C_θ * (M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul hD1C hε2 (by positivity) hCθ_pos.le
        _ = C_θ * M_ε ^ 4 * M_δ ^ 2 := by ring
    have hBpos : 0 < B_g := by linarith
    have hε2_eq : D₁ = (D₁ / B_g) * ε⁻¹ ^ 2 * (ε ^ 2 * B_g) := by field_simp
    calc 1 * D₁ = (D₁ / B_g) * ε⁻¹ ^ 2 * (ε ^ 2 * B_g) := by rw [one_mul]; exact hε2_eq
      _ ≤ (C_θ * M_ε ^ 4 * M_δ ^ 2) * (ε ^ 2 * B_g) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ε ^ 2 * B_g * (C_θ * M_ε ^ 4 * M_δ ^ 2) := by ring
  · rw [div_le_div_iff₀ hRHS_pos hD₃]
    have hD3C : D₃ / B_h ≤ C_θ := by
      dsimp only [C_θ, paperThetaInvConst]
      have hd1 : 0 ≤ D₁ / B_g := div_nonneg hD₁.le (by linarith)
      linarith
    have hε4δ2 : ε⁻¹ ^ 4 * δ⁻¹ ^ 2 ≤ M_ε ^ 4 * M_δ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hεM 4)
        (pow_le_pow_left₀ (by positivity) hδM 2) (by positivity) (by positivity)
    have hmul : (D₃ / B_h) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) ≤ C_θ * M_ε ^ 4 * M_δ ^ 2 := by
      calc (D₃ / B_h) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) ≤ C_θ * (M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul hD3C hε4δ2 (by positivity) hCθ_pos.le
        _ = C_θ * M_ε ^ 4 * M_δ ^ 2 := by ring
    have hBpos : 0 < B_h := by linarith
    have hε4_eq : D₃ = (D₃ / B_h) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) * (ε ^ 4 * δ ^ 2 * B_h) := by
      field_simp
    calc 1 * D₃ = (D₃ / B_h) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) * (ε ^ 4 * δ ^ 2 * B_h) := by
          rw [one_mul]; exact hε4_eq
      _ ≤ (C_θ * M_ε ^ 4 * M_δ ^ 2) * (ε ^ 4 * δ ^ 2 * B_h) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ε ^ 4 * δ ^ 2 * B_h * (C_θ * M_ε ^ 4 * M_δ ^ 2) := by ring

private lemma paperGamma_inv_le {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    (τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ)⁻¹ ≤
      paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β *
        (max 1 ε⁻¹) ^ 4 * (max 1 δ⁻¹) ^ 2 := by
  set M_ε := max 1 ε⁻¹
  set M_δ := max 1 δ⁻¹
  obtain ⟨hMε1, hMδ1, hεM, hδM⟩ := eps_delta_cap_bounds ε δ
  have hMM : 1 ≤ M_ε ^ 4 * M_δ ^ 2 :=
    (one_le_pow₀ hMε1).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hMδ1))
  have hθ0 := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  have hγ0 := paperGamma_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_g σ_dg σ_h
    σ_dh c_β ε δ hε hδ
  have hθ_inv := paperTheta_inv_le hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    hε hδ
  set θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
  set C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
  set C_γ := paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hn₀R : (b₀ : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hb₀n
  have hmR : (bc : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbcm
  have hB12 : (1 : ℝ) ≤ (Nat.min b₁ b₂ : ℝ) := min_nat2_pos hb₁ hb₂
  have hbkR : (1 : ℝ) ≤ (b_k : ℝ) := by exact_mod_cast hbk
  set B_12 : ℝ := (Nat.min b₁ b₂ : ℝ)
  set D₂ : ℝ := 460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1
  set D₄ : ℝ := 115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1
  have hD₂ : 0 < D₂ := by dsimp [D₂]; positivity
  have hD₄ : 0 < D₄ := by dsimp [D₄]; positivity
  have hCθ_pos : 0 < C_θ := by dsimp [C_θ, paperThetaInvConst]; positivity
  have hCγ_pos : 0 < C_γ := by dsimp [C_γ, paperGammaInvConst]; positivity
  have hRHS_pos : 0 < C_γ * M_ε ^ 4 * M_δ ^ 2 := by positivity
  have hCθ_le_Cγ : C_θ ≤ C_γ := by
    dsimp only [C_γ, paperGammaInvConst]
    have h1 : 0 ≤ D₂ / B_12 := div_nonneg hD₂.le (by linarith)
    have h2 : 0 ≤ D₄ / (b_k : ℝ) := div_nonneg hD₄.le (by linarith)
    linarith
  rw [inv_le_comm₀ hγ0 hRHS_pos, inv_eq_one_div]
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
  · rw [div_le_div_iff₀ hRHS_pos (by norm_num)]
    have h5C : (5 : ℝ) ≤ C_γ := by
      dsimp only [C_γ, paperGammaInvConst]
      have h1 : 0 ≤ D₂ / B_12 := div_nonneg hD₂.le (by linarith)
      have h2 : 0 ≤ D₄ / (b_k : ℝ) := div_nonneg hD₄.le (by linarith)
      linarith
    nlinarith [mul_le_mul h5C hMM zero_le_one (by positivity)]
  · rw [div_le_div_iff₀ hRHS_pos (by linarith)]
    have hinv_le : θ⁻¹ ≤ C_γ * M_ε ^ 4 * M_δ ^ 2 :=
      hθ_inv.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCθ_le_Cγ (by positivity))
          (by positivity))
    calc 1 * (3 * (b₀ : ℝ)) ≤ 5 * (n₀ : ℝ) := by linarith
      _ = 5 * (n₀ : ℝ) * (θ * θ⁻¹) := by rw [mul_inv_cancel₀ hθ0.ne', mul_one]
      _ = (5 * (n₀ : ℝ) * θ) * θ⁻¹ := by ring
      _ ≤ (5 * (n₀ : ℝ) * θ) * (C_γ * M_ε ^ 4 * M_δ ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  · rw [div_le_div_iff₀ hRHS_pos (by linarith)]
    have hinv_le : θ⁻¹ ≤ C_γ * M_ε ^ 4 * M_δ ^ 2 :=
      hθ_inv.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCθ_le_Cγ (by positivity))
          (by positivity))
    calc 1 * (3 * (bc : ℝ)) ≤ 5 * (m : ℝ) := by linarith
      _ = 5 * (m : ℝ) * (θ * θ⁻¹) := by rw [mul_inv_cancel₀ hθ0.ne', mul_one]
      _ = (5 * (m : ℝ) * θ) * θ⁻¹ := by ring
      _ ≤ (5 * (m : ℝ) * θ) * (C_γ * M_ε ^ 4 * M_δ ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  · rw [div_le_div_iff₀ hRHS_pos hD₂]
    have hD2C : D₂ / B_12 ≤ C_γ := by
      dsimp only [C_γ, paperGammaInvConst]
      have h2 : 0 ≤ D₄ / (b_k : ℝ) := div_nonneg hD₄.le (by linarith)
      linarith
    have hε2 : ε⁻¹ ^ 2 ≤ M_ε ^ 4 * M_δ ^ 2 := by
      calc ε⁻¹ ^ 2 ≤ M_ε ^ 2 := pow_le_pow_left₀ (by positivity) hεM 2
        _ ≤ M_ε ^ 4 := pow_le_pow_right₀ hMε1 (by decide)
        _ ≤ M_ε ^ 4 * M_δ ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hMδ1)
    have hmul : (D₂ / B_12) * ε⁻¹ ^ 2 ≤ C_γ * M_ε ^ 4 * M_δ ^ 2 := by
      calc (D₂ / B_12) * ε⁻¹ ^ 2 ≤ C_γ * (M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul hD2C hε2 (by positivity) hCγ_pos.le
        _ = C_γ * M_ε ^ 4 * M_δ ^ 2 := by ring
    have hBpos : 0 < B_12 := by linarith
    have hε2_eq : D₂ = (D₂ / B_12) * ε⁻¹ ^ 2 * (ε ^ 2 * B_12) := by field_simp
    calc 1 * D₂ = (D₂ / B_12) * ε⁻¹ ^ 2 * (ε ^ 2 * B_12) := by rw [one_mul]; exact hε2_eq
      _ ≤ (C_γ * M_ε ^ 4 * M_δ ^ 2) * (ε ^ 2 * B_12) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ε ^ 2 * B_12 * (C_γ * M_ε ^ 4 * M_δ ^ 2) := by ring
  · rw [div_le_div_iff₀ hRHS_pos hD₄]
    have hD4C : D₄ / (b_k : ℝ) ≤ C_γ := by
      dsimp only [C_γ, paperGammaInvConst]
      have h1 : 0 ≤ D₂ / B_12 := div_nonneg hD₂.le (by linarith)
      linarith
    have hε4δ2 : ε⁻¹ ^ 4 * δ⁻¹ ^ 2 ≤ M_ε ^ 4 * M_δ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hεM 4)
        (pow_le_pow_left₀ (by positivity) hδM 2) (by positivity) (by positivity)
    have hmul : (D₄ / (b_k : ℝ)) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) ≤ C_γ * M_ε ^ 4 * M_δ ^ 2 := by
      calc (D₄ / (b_k : ℝ)) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) ≤ C_γ * (M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul hD4C hε4δ2 (by positivity) hCγ_pos.le
        _ = C_γ * M_ε ^ 4 * M_δ ^ 2 := by ring
    have hBpos : 0 < (b_k : ℝ) := by linarith
    have hε4_eq : D₄ = (D₄ / (b_k : ℝ)) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) * (ε ^ 4 * δ ^ 2 * (b_k : ℝ)) := by
      field_simp
    calc 1 * D₄ = (D₄ / (b_k : ℝ)) * (ε⁻¹ ^ 4 * δ⁻¹ ^ 2) * (ε ^ 4 * δ ^ 2 * (b_k : ℝ)) := by
          rw [one_mul]; exact hε4_eq
      _ ≤ (C_γ * M_ε ^ 4 * M_δ ^ 2) * (ε ^ 4 * δ ^ 2 * (b_k : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ε ^ 4 * δ ^ 2 * (b_k : ℝ) * (C_γ * M_ε ^ 4 * M_δ ^ 2) := by ring

private lemma paperEta_inv_le {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh) (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    let L_F := 2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)
    let L_H := L_dh * C_h + L_h ^ 2
    let C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
    let C_γ := paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β
    let K_η := (12 * L_F + 12 * c_β * L_H + 1) + (8 * √3 * L_F + 1) * C_θ +
      (8 * √3 * c_β * L_H + 1) * C_θ +
      ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ +
      ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ + C_θ + C_γ
    (paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ)⁻¹ ≤
      K_η * (max 1 ε⁻¹) ^ 5 * (max 1 δ⁻¹) ^ 3 := by
  intro L_F L_H C_θ C_γ K_η
  set M_ε := max 1 ε⁻¹
  set M_δ := max 1 δ⁻¹
  obtain ⟨hMε1, hMδ1, hεM, hδM⟩ := eps_delta_cap_bounds ε δ
  have hMε_4_5 : M_ε ^ 4 ≤ M_ε ^ 5 := pow_le_pow_right₀ hMε1 (by decide)
  have hMδ_2_3 : M_δ ^ 2 ≤ M_δ ^ 3 := pow_le_pow_right₀ hMδ1 (by decide)
  have hMM_15 : M_ε * M_δ ≤ M_ε ^ 5 * M_δ ^ 3 :=
    mul_le_mul (le_self_pow₀ hMε1 (by decide)) (le_self_pow₀ hMδ1 (by decide))
      (by positivity) (by positivity)
  have hMM_45 : M_ε ^ 4 * M_δ ^ 2 ≤ M_ε ^ 5 * M_δ ^ 3 :=
    mul_le_mul hMε_4_5 hMδ_2_3 (by positivity) (by positivity)
  have hη0 := paperEta_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk (σ_g := σ_g) (σ_h := σ_h)
    hτ hc_g hL_g hL_dg hL_h hL_dh hC_h hσ_dg hσ_dh hcβ hε hδ
  have hθ0 := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  have hγ0 := paperGamma_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_g σ_dg σ_h
    σ_dh c_β ε δ hε hδ
  have hθ_inv := paperTheta_inv_le hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    hε hδ
  have hγ_inv := paperGamma_inv_le hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_g σ_dg
    σ_h σ_dh c_β ε δ hε hδ
  set β := paperBeta c_β ε δ
  set θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
  set γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  set η := paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hLF : 0 ≤ L_F := by dsimp [L_F]; positivity
  have hLH : 0 ≤ L_H := by dsimp [L_H]; positivity
  have hCdg : 0 ≤ σ_dg + L_g := add_nonneg hσ_dg hL_g
  have hCdh : 0 ≤ σ_dh + L_h := add_nonneg hσ_dh hL_h
  have hCθ : 0 < C_θ := by dsimp [C_θ, paperThetaInvConst]; positivity
  have hCγ : 0 < C_γ := by dsimp [C_γ, paperGammaInvConst]; positivity
  have hp1 : 0 < 12 * L_F + 12 * c_β * L_H + 1 := by positivity
  have hp2 : 0 ≤ (8 * √3 * L_F + 1) * C_θ := by positivity
  have hp3 : 0 ≤ (8 * √3 * c_β * L_H + 1) * C_θ := by positivity
  have hp4 : 0 ≤ ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) /
      (b₀ : ℝ)) * C_γ := by positivity
  have hp5 : 0 ≤ ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ := by
    positivity
  have hKη : 0 < K_η := by dsimp only [K_η]; linarith
  have hRHS_pos : 0 < K_η * M_ε ^ 5 * M_δ ^ 3 := by positivity
  have hk1_le : 12 * L_F + 12 * c_β * L_H + 1 ≤ K_η := by dsimp only [K_η]; linarith
  have hk2_le : (8 * √3 * L_F + 1) * C_θ ≤ K_η := by dsimp only [K_η]; linarith
  have hk3_le : (8 * √3 * c_β * L_H + 1) * C_θ ≤ K_η := by dsimp only [K_η]; linarith
  have hk4_le : ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) *
      C_γ ≤ K_η := by dsimp only [K_η]; linarith
  have hk5_le : ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ ≤
      K_η := by dsimp only [K_η]; linarith
  have hk6_le : C_θ ≤ K_η := by dsimp only [K_η]; linarith
  have hk7_le : C_γ ≤ K_η := by dsimp only [K_η]; linarith
  have hβ_le : β ≤ c_β * (M_ε * M_δ) := by
    have heq : β = c_β * (ε⁻¹ * δ⁻¹) := by dsimp [β, paperBeta]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hεM hδM (by positivity) (by positivity)) hcβ.le
  rw [inv_le_comm₀ hη0 hRHS_pos, inv_eq_one_div]
  dsimp only [η, paperEta]
  change 1 / (K_η * M_ε ^ 5 * M_δ ^ 3) ≤
    min (1 / (12 * (L_F + β * L_H) + 1))
      (min (θ / (8 * √3 * L_F + 1))
        (min (θ / (8 * √3 * β * L_H + 1))
          (min (γ * (b₀ : ℝ) / (80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1))
            (min (γ * (bc : ℝ) / (40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) + 1))
              (min θ γ)))))
  have hβ0 : 0 < β := paperBeta_pos hcβ hε hδ
  have hMM1 : 1 ≤ M_ε * M_δ := hMε1.trans (le_mul_of_one_le_right (by positivity) hMδ1)
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))))
  · rw [div_le_div_iff₀ hRHS_pos (by positivity)]
    have h1 : 12 * (L_F + β * L_H) + 1 ≤ (12 * L_F + 12 * c_β * L_H + 1) * (M_ε * M_δ) := by
      have hLH_step : β * L_H ≤ c_β * (M_ε * M_δ) * L_H :=
        mul_le_mul_of_nonneg_right hβ_le hLH
      have h12LF : 0 ≤ 12 * L_F + 1 := by positivity
      calc 12 * (L_F + β * L_H) + 1
          ≤ 12 * (L_F + (c_β * (M_ε * M_δ)) * L_H) + 1 := by linarith only [hLH_step]
        _ = (12 * L_F + 1) * 1 + (12 * c_β * L_H) * (M_ε * M_δ) := by ring
        _ ≤ (12 * L_F + 1) * (M_ε * M_δ) + (12 * c_β * L_H) * (M_ε * M_δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hMM1 h12LF) le_rfl
        _ = (12 * L_F + 12 * c_β * L_H + 1) * (M_ε * M_δ) := by ring
    calc 1 * (12 * (L_F + β * L_H) + 1)
        ≤ (12 * L_F + 12 * c_β * L_H + 1) * (M_ε * M_δ) := by linarith only [h1]
      _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) :=
          mul_le_mul hk1_le hMM_15 (by positivity) hKη.le
      _ = 1 * (K_η * M_ε ^ 5 * M_δ ^ 3) := by ring
  · rw [div_le_div_iff₀ hRHS_pos (by positivity)]
    have hmul : (8 * √3 * L_F + 1) * θ⁻¹ ≤ K_η * M_ε ^ 5 * M_δ ^ 3 :=
      calc (8 * √3 * L_F + 1) * θ⁻¹
          ≤ (8 * √3 * L_F + 1) * (C_θ * M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul_of_nonneg_left hθ_inv (by positivity)
        _ = ((8 * √3 * L_F + 1) * C_θ) * (M_ε ^ 4 * M_δ ^ 2) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) := mul_le_mul hk2_le hMM_45 (by positivity) hKη.le
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring
    calc 1 * (8 * √3 * L_F + 1) = (8 * √3 * L_F + 1) * (θ * θ⁻¹) := by
          rw [mul_inv_cancel₀ hθ0.ne', mul_one, one_mul]
      _ = θ * ((8 * √3 * L_F + 1) * θ⁻¹) := by ring
      _ ≤ θ * (K_η * M_ε ^ 5 * M_δ ^ 3) := mul_le_mul_of_nonneg_left hmul hθ0.le
  · rw [div_le_div_iff₀ hRHS_pos (by positivity)]
    have h1 : 8 * √3 * β * L_H + 1 ≤ (8 * √3 * c_β * L_H + 1) * (M_ε * M_δ) := by
      have hstep : 8 * √3 * L_H * β ≤ 8 * √3 * L_H * (c_β * (M_ε * M_δ)) :=
        mul_le_mul_of_nonneg_left hβ_le (by positivity)
      calc 8 * √3 * β * L_H + 1
          ≤ 8 * √3 * (c_β * (M_ε * M_δ)) * L_H + 1 := by linarith only [hstep]
        _ = 1 * 1 + (8 * √3 * c_β * L_H) * (M_ε * M_δ) := by ring
        _ ≤ 1 * (M_ε * M_δ) + (8 * √3 * c_β * L_H) * (M_ε * M_δ) := by linarith only [hMM1]
        _ = (8 * √3 * c_β * L_H + 1) * (M_ε * M_δ) := by ring
    have hmul : (8 * √3 * β * L_H + 1) * θ⁻¹ ≤ K_η * M_ε ^ 5 * M_δ ^ 3 :=
      calc (8 * √3 * β * L_H + 1) * θ⁻¹
          ≤ ((8 * √3 * c_β * L_H + 1) * (M_ε * M_δ)) * (C_θ * M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul h1 hθ_inv (by positivity) (by positivity)
        _ = ((8 * √3 * c_β * L_H + 1) * C_θ) * (M_ε ^ 5 * M_δ ^ 3) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) :=
            mul_le_mul_of_nonneg_right hk3_le (by positivity)
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring
    calc 1 * (8 * √3 * β * L_H + 1) = (8 * √3 * β * L_H + 1) * (θ * θ⁻¹) := by
          rw [mul_inv_cancel₀ hθ0.ne', mul_one, one_mul]
      _ = θ * ((8 * √3 * β * L_H + 1) * θ⁻¹) := by ring
      _ ≤ θ * (K_η * M_ε ^ 5 * M_δ ^ 3) := mul_le_mul_of_nonneg_left hmul hθ0.le
  · rw [div_le_div_iff₀ hRHS_pos (by positivity)]
    set N₄ := 80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1
    have hmul : (N₄ / (b₀ : ℝ)) * γ⁻¹ ≤ K_η * M_ε ^ 5 * M_δ ^ 3 :=
      calc (N₄ / (b₀ : ℝ)) * γ⁻¹
          ≤ (N₄ / (b₀ : ℝ)) * (C_γ * M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul_of_nonneg_left hγ_inv (by dsimp [N₄]; positivity)
        _ = ((N₄ / (b₀ : ℝ)) * C_γ) * (M_ε ^ 4 * M_δ ^ 2) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) := mul_le_mul hk4_le hMM_45 (by positivity) hKη.le
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring
    have hdiv_eq : N₄ = (N₄ / (b₀ : ℝ)) * γ⁻¹ * (γ * (b₀ : ℝ)) := by
      have hb0 : (b₀ : ℝ) ≠ 0 := by linarith
      field_simp
    calc 1 * N₄ = (N₄ / (b₀ : ℝ)) * γ⁻¹ * (γ * (b₀ : ℝ)) := by rw [one_mul]; exact hdiv_eq
      _ ≤ (K_η * M_ε ^ 5 * M_δ ^ 3) * (γ * (b₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg hγ0.le (by linarith))
      _ = γ * (b₀ : ℝ) * (K_η * M_ε ^ 5 * M_δ ^ 3) := by ring
  · rw [div_le_div_iff₀ hRHS_pos (by positivity)]
    set N₅ := 40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) + 1
    have h1 : N₅ ≤ (40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) * (M_ε * M_δ) := by
      dsimp only [N₅]
      have hstep := mul_le_mul_of_nonneg_left hβ_le
        (by positivity : 0 ≤ 40 * √6 * L_h * (σ_dh + L_h) * (m : ℝ))
      calc 40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) + 1
          ≤ 40 * √6 * (c_β * (M_ε * M_δ)) * L_h * (σ_dh + L_h) * (m : ℝ) + 1 := by
            linarith only [hstep]
        _ = 1 * 1 + (40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ)) * (M_ε * M_δ) := by ring
        _ ≤ 1 * (M_ε * M_δ) + (40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ)) *
              (M_ε * M_δ) := by linarith only [hMM1]
        _ = (40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) * (M_ε * M_δ) := by ring
    have hmul : (N₅ / (bc : ℝ)) * γ⁻¹ ≤ K_η * M_ε ^ 5 * M_δ ^ 3 :=
      calc (N₅ / (bc : ℝ)) * γ⁻¹
          ≤ (((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) * (M_ε * M_δ)) / (bc : ℝ)) *
              (C_γ * M_ε ^ 4 * M_δ ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (by linarith)) hγ_inv (by positivity)
              (by positivity)
        _ = (((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ) *
              (M_ε ^ 5 * M_δ ^ 3) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) :=
            mul_le_mul_of_nonneg_right hk5_le (by positivity)
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring
    have hdiv_eq : N₅ = (N₅ / (bc : ℝ)) * γ⁻¹ * (γ * (bc : ℝ)) := by
      have hbc0 : (bc : ℝ) ≠ 0 := by linarith
      field_simp
    calc 1 * N₅ = (N₅ / (bc : ℝ)) * γ⁻¹ * (γ * (bc : ℝ)) := by rw [one_mul]; exact hdiv_eq
      _ ≤ (K_η * M_ε ^ 5 * M_δ ^ 3) * (γ * (bc : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg hγ0.le (by linarith))
      _ = γ * (bc : ℝ) * (K_η * M_ε ^ 5 * M_δ ^ 3) := by ring
  · rw [one_div, inv_le_comm₀ hRHS_pos hθ0]
    exact hθ_inv.trans (by
      calc C_θ * M_ε ^ 4 * M_δ ^ 2 = C_θ * (M_ε ^ 4 * M_δ ^ 2) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) := mul_le_mul hk6_le hMM_45 (by positivity) hKη.le
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring)
  · rw [one_div, inv_le_comm₀ hRHS_pos hγ0]
    exact hγ_inv.trans (by
      calc C_γ * M_ε ^ 4 * M_δ ^ 2 = C_γ * (M_ε ^ 4 * M_δ ^ 2) := by ring
        _ ≤ K_η * (M_ε ^ 5 * M_δ ^ 3) := mul_le_mul hk7_le hMM_45 (by positivity) hKη.le
        _ = K_η * M_ε ^ 5 * M_δ ^ 3 := by ring)

/-- `paperIterations` is always strictly positive (`1 ≤ T`). -/
theorem paperIterations_pos (n₀ b₀ m bc b₁ b₂ b_k : ℕ)
    (τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ) :
    0 < paperIterations n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Explicit $O(\max(1, \varepsilon^{-1})^7 \max(1, \delta^{-1})^3)$ upper bound on
`paperIterations` with a polynomial prefactor independent of $\varepsilon$ and $\delta$. -/
theorem paperIterations_le {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh) (hinit : 0 ≤ initVarF)
    (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ) :
    (paperIterations n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ) ≤
      paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
          τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF *
        (max 1 ε⁻¹) ^ 7 * (max 1 δ⁻¹) ^ 3 + 1 := by
  set M_ε := max 1 ε⁻¹
  set M_δ := max 1 δ⁻¹
  obtain ⟨_, _, hεM, _⟩ := eps_delta_cap_bounds ε δ
  set η := paperEta n₀ b₀ m bc b₁ b₂ b_k τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  set I₀ := paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF
  set C := paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hI₀ : 0 ≤ I₀ := by
    dsimp only [I₀, paperInitLyapBound]
    have h1 : 0 ≤ max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) :=
      le_max_of_le_left (mul_nonneg hτ (abs_nonneg _))
    positivity
  have hη0 : 0 < η := paperEta_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk hτ hc_g hL_g hL_dg hL_h hL_dh
    hC_h hσ_dg hσ_dh hcβ hε hδ
  have hceil_arg : 0 ≤ 720 * I₀ / (η * ε ^ 2) := by positivity
  have hT_le : (paperIterations n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF : ℝ) ≤
      720 * I₀ / (η * ε ^ 2) + 1 := by
    dsimp only [paperIterations]
    change ((max 1 (Nat.ceil (720 * I₀ / (η * ε ^ 2))) : ℕ) : ℝ) ≤ 720 * I₀ / (η * ε ^ 2) + 1
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hceil_arg).le
  have hη_inv := paperEta_inv_le hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk (σ_g := σ_g) (σ_h := σ_h)
    hτ hc_g hL_g hL_dg hL_h hL_dh hC_h hσ_dg hσ_dh hcβ hε hδ
  have hε2 : ε⁻¹ ^ 2 ≤ M_ε ^ 2 := pow_le_pow_left₀ (by positivity) hεM 2
  have hbound : 720 * I₀ / (η * ε ^ 2) ≤ C * M_ε ^ 7 * M_δ ^ 3 := by
    have hrew : 720 * I₀ / (η * ε ^ 2) = (720 * I₀) * (η⁻¹ * ε⁻¹ ^ 2) := by field_simp
    rw [hrew]
    have hRHS_nn := (inv_nonneg.mpr hη0.le).trans hη_inv
    have hη_mul := mul_le_mul hη_inv hε2 (sq_nonneg _) hRHS_nn
    have h720I₀ : 0 ≤ 720 * I₀ := mul_nonneg (by norm_num) hI₀
    have hbound0 := mul_le_mul_of_nonneg_left hη_mul h720I₀
    refine hbound0.trans_eq ?_
    dsimp only [C, paperScaledComplexityConst, I₀]
    ring
  linarith

/-- `1 ≤ paperUnitBetaScale m τ L_g c_g δ`. -/
theorem one_le_paperUnitBetaScale (m : ℕ) (τ L_g c_g δ : ℝ) :
    1 ≤ paperUnitBetaScale m τ L_g c_g δ :=
  le_max_left _ _

/-- Lower bound `√(2 * (G_F ^ 2 + 1)) * m ≤ paperUnitBetaScale m τ L_g c_g δ`. -/
theorem sqrt_le_paperUnitBetaScale (m : ℕ) (τ L_g c_g δ : ℝ) :
    √(2 * ((2 * (τ / c_g) * L_g) ^ 2 + 1)) * (m : ℝ) ≤
      paperUnitBetaScale m τ L_g c_g δ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound `2 * m * (G_F ^ 2 + 1) / δ ≤ paperUnitBetaScale m τ L_g c_g δ`. -/
theorem comp_le_paperUnitBetaScale (m : ℕ) (τ L_g c_g δ : ℝ) :
    2 * (m : ℝ) * ((2 * (τ / c_g) * L_g) ^ 2 + 1) / δ ≤
      paperUnitBetaScale m τ L_g c_g δ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Upper bound `paperUnitBetaScale m τ L_g c_g δ ≤ K_β * δ⁻¹` when `0 < δ ≤ 1`. -/
theorem paperUnitBetaScale_le (m : ℕ) (τ L_g c_g : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let G_F := 2 * (τ / c_g) * L_g
    let K_β := max 1 (max (√(2 * (G_F ^ 2 + 1)) * (m : ℝ)) (2 * (m : ℝ) * (G_F ^ 2 + 1)))
    paperUnitBetaScale m τ L_g c_g δ ≤ K_β * δ⁻¹ := by
  intro G_F K_β
  have hδ_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hK_1 : 1 ≤ K_β := le_max_left _ _
  have hK_2 : √(2 * (G_F ^ 2 + 1)) * (m : ℝ) ≤ K_β :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK_3 : 2 * (m : ℝ) * (G_F ^ 2 + 1) ≤ K_β :=
    (le_max_right _ _).trans (le_max_right _ _)
  dsimp only [paperUnitBetaScale]
  refine max_le (hK_1.trans (le_mul_of_one_le_right (by positivity) hδ_ge1)) (max_le ?_ ?_)
  · exact hK_2.trans (le_mul_of_one_le_right (by positivity) hδ_ge1)
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hK_3 (inv_nonneg.mpr hδ.le)

/-- Nonnegativity of `paperComplexityConst` under valid batch sizes and nonnegative initial
variance. -/
theorem paperComplexityConst_nonneg {n₀ b₀ m bc b₁ b₂ b_k : ℕ}
    (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh)
    (hinit : 0 ≤ initVarF) :
    0 ≤ paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF := by
  dsimp only [paperComplexityConst, paperScaledComplexityConst, paperInitLyapBound,
    paperThetaInvConst, paperGammaInvConst]
  have hcf : 0 ≤ max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) :=
    le_max_of_le_left (mul_nonneg hτ (abs_nonneg _))
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hBg : (1 : ℝ) ≤ (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := min_nat3_pos hb₀1 hb₁ hb₂
  have hB12 : (1 : ℝ) ≤ (Nat.min b₁ b₂ : ℝ) := min_nat2_pos hb₁ hb₂
  have hBh : (1 : ℝ) ≤ (Nat.min bc b_k : ℝ) := min_nat2_pos hbc1 hbk
  have hbkR : (1 : ℝ) ≤ (b_k : ℝ) := by exact_mod_cast hbk
  positivity

/-- Cubic scaling of `paperScaledComplexityConst` in the penalty scale `1 ≤ c_β` relative to
`paperComplexityConst`. -/
theorem paperScaledComplexityConst_le_mul_cube {n₀ b₀ m bc b₁ b₂ b_k : ℕ}
    (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hbk : 1 ≤ b_k)
    {τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF : ℝ}
    (hτ : 0 ≤ τ) (hc_g : 0 < c_g) (hL_g : 0 ≤ L_g) (hL_dg : 0 ≤ L_dg)
    (hL_h : 0 ≤ L_h) (hL_dh : 0 ≤ L_dh) (hC_h : 0 ≤ C_h)
    (hσ_dg : 0 ≤ σ_dg) (hσ_dh : 0 ≤ σ_dh)
    (hinit : 0 ≤ initVarF) (hcβ : 1 ≤ c_β) :
    paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF ≤
      paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF * c_β ^ 3 := by
  have hcβ2 : 1 ≤ c_β ^ 2 := one_le_pow₀ hcβ
  have hcβ3 : 1 ≤ c_β ^ 3 := one_le_pow₀ hcβ
  have hcβ13 : c_β ≤ c_β ^ 3 := le_self_pow₀ hcβ (by decide)
  have hcβ23 : c_β ^ 2 ≤ c_β ^ 3 := pow_le_pow_right₀ hcβ (by decide)
  have hBg : (1 : ℝ) ≤ (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := min_nat3_pos hb₀1 hb₁ hb₂
  have hB12 : (1 : ℝ) ≤ (Nat.min b₁ b₂ : ℝ) := min_nat2_pos hb₁ hb₂
  have hBh : (1 : ℝ) ≤ (Nat.min bc b_k : ℝ) := min_nat2_pos hbc1 hbk
  have hbkR : (1 : ℝ) ≤ (b_k : ℝ) := by exact_mod_cast hbk
  have hb₀R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀1
  have hbcR : (1 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc1
  have hθ_le : paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ≤
      paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1 * c_β ^ 2 := by
    dsimp only [paperThetaInvConst]
    have hD1 : 0 ≤ (23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1) /
        (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := by positivity
    have hD3 : (5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1) / (Nat.min bc b_k : ℝ) ≤
        ((5760 * (1 : ℝ) ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1) / (Nat.min bc b_k : ℝ)) *
          c_β ^ 2 := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1
          ≤ 5760 * c_β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + c_β ^ 2 := by linarith only [hcβ2]
        _ = (5760 * (1 : ℝ) ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) + 1) * c_β ^ 2 := by ring
    have h3 : (3 : ℝ) + (23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1) /
          (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) ≤
        (3 + (23040 * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) + 1) /
          (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)) * c_β ^ 2 :=
      le_mul_of_one_le_right (by linarith only [hD1]) hcβ2
    refine (add_le_add h3 hD3).trans_eq ?_
    ring
  have hγ_le : paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ≤
      paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 * c_β ^ 2 := by
    dsimp only [paperGammaInvConst]
    have hD2 : 0 ≤ (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) /
        (Nat.min b₁ b₂ : ℝ) := by positivity
    have hD4 : (115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ) ≤
        ((115200 * (1 : ℝ) ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ)) * c_β ^ 2 := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1
          ≤ 115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + c_β ^ 2 := by linarith only [hcβ2]
        _ = (115200 * (1 : ℝ) ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) * c_β ^ 2 := by ring
    have h52 : (5 : ℝ) + (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) /
          (Nat.min b₁ b₂ : ℝ) ≤
        (5 + (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) /
          (Nat.min b₁ b₂ : ℝ)) * c_β ^ 2 :=
      le_mul_of_one_le_right (by linarith only [hD2]) hcβ2
    calc 5 + paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β +
          (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) / (Nat.min b₁ b₂ : ℝ) +
          (115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ)
        = (5 + (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) /
              (Nat.min b₁ b₂ : ℝ)) +
            paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β +
            (115200 * c_β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ) := by ring
      _ ≤ (5 + (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) /
              (Nat.min b₁ b₂ : ℝ)) * c_β ^ 2 +
            paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1 * c_β ^ 2 +
            ((115200 * (1 : ℝ) ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ)) * c_β ^ 2 :=
          add_le_add (add_le_add h52 hθ_le) hD4
      _ = (5 + paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1 +
            (460800 * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 + 1) / (Nat.min b₁ b₂ : ℝ) +
            (115200 * (1 : ℝ) ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 + 1) / (b_k : ℝ)) * c_β ^ 2 := by
          ring
  set C_θ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β
  set C_θ₁ := paperThetaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1
  set C_γ := paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β
  set C_γ₁ := paperGammaInvConst b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1
  have hCθ₁ : 0 ≤ C_θ₁ := by dsimp [C_θ₁, paperThetaInvConst]; positivity
  have hCγ₁ : 0 ≤ C_γ₁ := by
    dsimp [C_γ₁, paperGammaInvConst, paperThetaInvConst]; positivity
  have hθ_3 : C_θ ≤ C_θ₁ * c_β ^ 3 :=
    hθ_le.trans (mul_le_mul_of_nonneg_left hcβ23 hCθ₁)
  have hγ_3 : C_γ ≤ C_γ₁ * c_β ^ 3 :=
    hγ_le.trans (mul_le_mul_of_nonneg_left hcβ23 hCγ₁)
  set L_F := 2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)
  set L_H := L_dh * C_h + L_h ^ 2
  have hLF : 0 ≤ L_F := by dsimp [L_F]; positivity
  have hLH : 0 ≤ L_H := by dsimp [L_H]; positivity
  have ht1 : 12 * L_F + 12 * c_β * L_H + 1 ≤ (12 * L_F + 12 * 1 * L_H + 1) * c_β ^ 3 := by
    have ha : (12 * L_F + 1) ≤ (12 * L_F + 1) * c_β ^ 3 :=
      le_mul_of_one_le_right (by positivity) hcβ3
    have hb : 12 * c_β * L_H ≤ (12 * 1 * L_H) * c_β ^ 3 := by
      calc 12 * c_β * L_H = (12 * L_H) * c_β := by ring
        _ ≤ (12 * L_H) * c_β ^ 3 := mul_le_mul_of_nonneg_left hcβ13 (by positivity)
        _ = (12 * 1 * L_H) * c_β ^ 3 := by ring
    calc 12 * L_F + 12 * c_β * L_H + 1
        = (12 * L_F + 1) + 12 * c_β * L_H := by ring
      _ ≤ (12 * L_F + 1) * c_β ^ 3 + (12 * 1 * L_H) * c_β ^ 3 := add_le_add ha hb
      _ = (12 * L_F + 12 * 1 * L_H + 1) * c_β ^ 3 := by ring
  have ht2 : (8 * √3 * L_F + 1) * C_θ ≤ ((8 * √3 * L_F + 1) * C_θ₁) * c_β ^ 3 := by
    calc (8 * √3 * L_F + 1) * C_θ
        ≤ (8 * √3 * L_F + 1) * (C_θ₁ * c_β ^ 3) :=
          mul_le_mul_of_nonneg_left hθ_3 (by positivity)
      _ = ((8 * √3 * L_F + 1) * C_θ₁) * c_β ^ 3 := by ring
  have ht3 : (8 * √3 * c_β * L_H + 1) * C_θ ≤ ((8 * √3 * 1 * L_H + 1) * C_θ₁) * c_β ^ 3 := by
    have hpre : 8 * √3 * c_β * L_H + 1 ≤ (8 * √3 * 1 * L_H + 1) * c_β := by
      calc 8 * √3 * c_β * L_H + 1
          ≤ 8 * √3 * c_β * L_H + c_β := by linarith only [hcβ]
        _ = (8 * √3 * 1 * L_H + 1) * c_β := by ring
    have hCθ_nn : 0 ≤ C_θ := by dsimp [C_θ, paperThetaInvConst]; positivity
    calc (8 * √3 * c_β * L_H + 1) * C_θ
        ≤ ((8 * √3 * 1 * L_H + 1) * c_β) * (C_θ₁ * c_β ^ 2) :=
          mul_le_mul hpre hθ_le hCθ_nn (by positivity)
      _ = ((8 * √3 * 1 * L_H + 1) * C_θ₁) * c_β ^ 3 := by ring
  have ht4 : ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ ≤
      (((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ₁) *
        c_β ^ 3 := by
    calc ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ
        ≤ ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) *
            (C_γ₁ * c_β ^ 3) :=
          mul_le_mul_of_nonneg_left hγ_3 (by positivity)
      _ = (((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) *
            C_γ₁) * c_β ^ 3 := by ring
  have ht5 : ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ ≤
      (((40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ₁) * c_β ^ 3 := by
    have hpre : (40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ) ≤
        ((40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * c_β := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1
          ≤ 40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + c_β := by linarith only [hcβ]
        _ = (40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) * c_β := by ring
    have hCγ_nn : 0 ≤ C_γ := by
      dsimp [C_γ, paperGammaInvConst, paperThetaInvConst]; positivity
    calc ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ
        ≤ (((40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * c_β) *
            (C_γ₁ * c_β ^ 2) :=
          mul_le_mul hpre hγ_le hCγ_nn (by positivity)
      _ = (((40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ₁) * c_β ^ 3 := by
          ring
  have hI₀ : 0 ≤ 720 * paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF := by
    dsimp only [paperInitLyapBound]
    have h1 : 0 ≤ max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) :=
      le_max_of_le_left (mul_nonneg hτ (abs_nonneg _))
    positivity
  have hsum :
      (12 * L_F + 12 * c_β * L_H + 1) + (8 * √3 * L_F + 1) * C_θ +
        (8 * √3 * c_β * L_H + 1) * C_θ +
        ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ +
        ((40 * √6 * c_β * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ +
        C_θ + C_γ ≤
      ((12 * L_F + 12 * 1 * L_H + 1) + (8 * √3 * L_F + 1) * C_θ₁ +
        (8 * √3 * 1 * L_H + 1) * C_θ₁ +
        ((80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) + 1) / (b₀ : ℝ)) * C_γ₁ +
        ((40 * √6 * 1 * L_h * (σ_dh + L_h) * (m : ℝ) + 1) / (bc : ℝ)) * C_γ₁ +
        C_θ₁ + C_γ₁) * c_β ^ 3 := by
    have hadd := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add ht1 ht2) ht3) ht4) ht5) hθ_3) hγ_3
    refine hadd.trans_eq ?_
    ring
  dsimp only [paperScaledComplexityConst, paperComplexityConst]
  refine (mul_le_mul_of_nonneg_left hsum hI₀).trans_eq ?_
  ring

end ScheduleLemmas

end Papers.arxiv_2410_03955
