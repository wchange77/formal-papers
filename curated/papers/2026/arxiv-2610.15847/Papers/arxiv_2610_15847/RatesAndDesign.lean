module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15847.Generalization

/-!
# Rate Classification, Polynomial Regimes, and Inverse Leakage Design

This module formalizes the asymptotic rate classification (Proposition 4, Section VI and Appendix
H), explicit polynomial privacy, task-compression, and adaptive update-horizon regimes (Appendix
M), and exact inverse leakage and sample-size design thresholds (Corollary 2, Section VII and
Appendix P) for general standard Borel hypothesis spaces $\mathcal{W}$ from Amirreza Zamani,
Parastoo Sadeghi, and Mikael Skoglund, *"Residual-Information Generalization Bounds Under
Selective Privacy: Extended Version"* (`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `prop_rates_tendsto_limit`, `prop_rates_vanish_iff`, `prop_rates_compression_vanish`: limiting
  behavior and necessary and sufficient vanishing conditions for the selective-privacy and combined
  task-compression certificates.
- `poly_privacy_gen_le`, `poly_compression_gen_le`, `poly_update_gen_le`: explicit polynomial-regime
  generalization bounds for general standard Borel learners under polynomial privacy, direct task
  compression, and adaptive update-horizon budgets.
- `infoTolerance`, `infoTolerance_nonneg`, `infoTolerance_pos`,
  `privacy_cert_le_iff_add_div_le_infoTolerance`, `cor_inverse_design_privacy_iff`,
  `cor_inverse_design_combined_iff`, `cor_inverse_design_sample_iff`,
  `cor_inverse_design_impossible`: information tolerance $\tau_\gamma = \gamma^2 / (2\sigma^2)$ and
  exact inverse-design thresholds for selective privacy, combined privacy and task compression,
  minimum sample size, and infeasibility below the residual floor.

## Source correspondence

- `\label{prop:rates}`, `\label{eq:app-update-rate}`:
  `prop_rates_tendsto_limit`, `prop_rates_vanish_iff`, `prop_rates_compression_vanish`,
  `poly_privacy_gen_le`, `poly_compression_gen_le`, `poly_update_gen_le`.
- `\label{eq:tau-gamma}`, `\label{eq:app-inverse-one}`:
  `infoTolerance`, `privacy_cert_le_iff_add_div_le_infoTolerance`,
  `cor_inverse_design_privacy_iff`, `cor_inverse_design_combined_iff`,
  `cor_inverse_design_sample_iff`, `cor_inverse_design_impossible`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2610_15847

section RatesAndPolynomialRegimes
variable {Ω W X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Limiting behavior of the selective-privacy certificate: if $a_n \to a$, then
$\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + a_n\}} \to
\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + a\}}$. -/
theorem prop_rates_tendsto_limit [Fintype X] [Fintype Y] (P_XY : Measure (X × Y)) (σSq : ℝ≥0)
    {a_seq : ℕ → ℝ} {a : ℝ} (ha : Tendsto a_seq atTop (nhds a)) :
    Tendsto (fun n ↦ Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + a_seq n)))
      atTop
      (nhds (Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + a)))) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (2 * (σSq : ℝ) *
      min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + u))) := by
    fun_prop
  exact (hcont.tendsto a).comp ha

/-- Necessary and sufficient condition for a vanishing privacy-only certificate: assuming
$H(Y) > 0$, $\sigma^2 > 0$, and $a_n \ge 0$, the selective-privacy certificate
$\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + a_n\}}$ converges to $0$ as $n \to \infty$ if and only
if $H(Y \mid X) = 0$ and $a_n \to 0$. -/
theorem prop_rates_vanish_iff [Fintype X] [Fintype Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY]
    {σSq : ℝ≥0} {a_seq : ℕ → ℝ}
    (hHY : 0 < shannonEntropyReal P_XY.snd) (hσ : 0 < σSq) (ha_nonneg : ∀ n, 0 ≤ a_seq n) :
    Tendsto (fun n ↦ Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + a_seq n)))
      atTop (nhds 0) ↔
      condEntropyReal (P_XY.map Prod.swap) = 0 ∧ Tendsto a_seq atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨hcond, ha⟩ ↦ ?_⟩
  · have hσ_pos : 0 < (2 * (σSq : ℝ)) := by exact_mod_cast mul_pos two_pos hσ
    let b_seq : ℕ → ℝ := fun n ↦
      min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + a_seq n)
    have hcond_nn : 0 ≤ condEntropyReal (P_XY.map Prod.swap) :=
      condEntropyReal_nonneg (P_XY.map Prod.swap)
    have hb_nn : ∀ n, 0 ≤ b_seq n := fun n ↦
      le_min hHY.le (add_nonneg hcond_nn (ha_nonneg n))
    have hb_tendsto : Tendsto b_seq atTop (nhds 0) := by
      have hsq : Tendsto (fun n ↦ (Real.sqrt (2 * (σSq : ℝ) * b_seq n)) ^ 2 / (2 * (σSq : ℝ)))
          atTop (nhds (0 ^ 2 / (2 * (σSq : ℝ)))) :=
        ((continuous_pow 2).tendsto 0 |>.comp h).div_const (2 * (σSq : ℝ))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hsq
      refine hsq.congr fun n ↦ ?_
      rw [Real.sq_sqrt (mul_nonneg hσ_pos.le (hb_nn n)), mul_div_cancel_left₀ _ hσ_pos.ne']
    have hmin_le : ∀ n,
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap)) ≤ b_seq n :=
      fun n ↦ min_le_min_left _ (le_add_of_nonneg_right (ha_nonneg n))
    have hmin_zero :
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap)) ≤ 0 :=
      ge_of_tendsto hb_tendsto (Filter.Eventually.of_forall hmin_le)
    have hcond_zero : condEntropyReal (P_XY.map Prod.swap) = 0 := by
      rcases min_cases (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap)) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · linarith
      · linarith
    refine ⟨hcond_zero, ?_⟩
    have hb_lt : ∀ᶠ n in atTop, b_seq n < shannonEntropyReal P_XY.snd :=
      hb_tendsto.eventually (gt_mem_nhds hHY)
    refine hb_tendsto.congr' (hb_lt.mono fun n hn ↦ ?_)
    dsimp only [b_seq] at hn ⊢
    rw [hcond_zero, zero_add] at hn ⊢
    exact min_eq_right ((not_le.1 fun hle ↦ hn.ne (min_eq_left hle)).le)
  · have hlim := prop_rates_tendsto_limit P_XY σSq ha
    have h0 : Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + 0)) = 0 := by
      rw [hcond, zero_add, min_eq_right hHY.le, mul_zero, Real.sqrt_zero]
    rwa [h0] at hlim

/-- Under a sublinear task-compression budget $\rho_n / n \to 0$, the combined selective-privacy and
task-compression certificate converges to $0$ as $n \to \infty$ regardless of the residual
conditional entropy $H(Y \mid X)$. -/
theorem prop_rates_compression_vanish [Fintype X] [Fintype Y]
    (P_XY : Measure (X × Y)) (σSq : ℝ≥0) (a_seq : ℕ → ℝ) {ρ_seq : ℕ → ℝ}
    (hρ : Tendsto (fun n : ℕ ↦ ρ_seq n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (σSq : ℝ) *
        min (ρ_seq n / (n : ℝ))
          (min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + a_seq n))))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (σSq : ℝ) * (ρ_seq n / (n : ℝ))))
      atTop (nhds 0) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (2 * (σSq : ℝ) * u)) := by fun_prop
    have h0 := (hcont.tendsto 0).comp hρ
    rwa [mul_zero, Real.sqrt_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ Real.sqrt_nonneg _) (fun n ↦ Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

private lemma sqrt_two_mul_rpow_div_nat {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0) {c γ : ℝ}
    (hc : 0 ≤ c) :
    Real.sqrt (2 * (σSq : ℝ) * (c * (n : ℝ) ^ γ / (n : ℝ))) =
      Real.sqrt (2 * (σSq : ℝ) * c) * (n : ℝ) ^ ((γ - 1) / 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_eq : c * (n : ℝ) ^ γ / (n : ℝ) = c * (n : ℝ) ^ (γ - 1) := by
    rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne' γ]
  rw [hpow_eq, ← mul_assoc, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow ((n : ℝ) ^ (γ - 1)), ← Real.rpow_mul hn_pos.le]
  ring_nf

/-- Polynomial selective-privacy rate in the deterministic regime: for any standard Borel learner
space $W$, if $H(Y \mid X) = 0$ and $I(W; X^n) \le c n^\alpha$ ($c \ge 0$, $n > 0$), then
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \sqrt{2\sigma^2 c}\, n^{(\alpha - 1) / 2}$. -/
theorem poly_privacy_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {c α : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0) (hc : 0 ≤ c)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P (c * (n : ℝ) ^ α))
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * c) * (n : ℝ) ^ ((α - 1) / 2) := by
  refine (thm_main_gen_le hn hW hX hY hXY hpriv hℓ hsubG).trans ?_
  rw [hdet, zero_add]
  refine (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans_eq ?_
  exact sqrt_two_mul_rpow_div_nat hn σSq hc

/-- Polynomial task-compression rate: for any standard Borel learner space $W$ under a direct
polynomial task budget $I(W; Y^n) \le d n^\beta$ ($d \ge 0$, $n > 0$),
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \sqrt{2\sigma^2 d}\, n^{(\beta - 1) / 2}$ without any
residual condition. -/
theorem poly_compression_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_Y : Measure Y}
    [IsProbabilityMeasure P_Y] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {d β : ℝ}
    (hW : AEMeasurable W_rv P)
    (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY_iid : IsIIDSample Y_seq P P_Y) (hd : 0 ≤ d)
    (htask : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ d * (n : ℝ) ^ β)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    |∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * d) * (n : ℝ) ^ ((β - 1) / 2) := by
  refine (abs_integral_genError_le_sqrt_mutualInfoRV hn hW hY hY_iid hℓ hsubG).trans ?_
  have hle : Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal) ≤
      Real.sqrt (2 * (σSq : ℝ) * (d * (n : ℝ) ^ β / (n : ℝ))) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htask (by positivity)) (Nat.cast_nonneg n)
  exact hle.trans_eq (sqrt_two_mul_rpow_div_nat hn σSq hd)

/-- Polynomial adaptive update-horizon rate in the deterministic regime: for any standard Borel
learner space $W$, when $H(Y \mid X) = 0$ and the cumulative private leakage over $K_n = n^\kappa$
updates satisfies $I(W; X^n) \le e_0 n^\kappa$ ($e_0 \ge 0$, $n > 0$),
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \sqrt{2\sigma^2 e_0}\, n^{(\kappa - 1) / 2}$. -/
theorem poly_update_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {e₀ κ : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0) (he₀ : 0 ≤ e₀)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P (e₀ * (n : ℝ) ^ κ))
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * e₀) * (n : ℝ) ^ ((κ - 1) / 2) :=
  poly_privacy_gen_le hn hW hX hY hXY hdet he₀ hpriv hℓ hsubG

end RatesAndPolynomialRegimes

section InverseDesign
variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- Per-sample information tolerance $\tau_\gamma = \gamma^2 / (2\sigma^2)$ associated with a
target generalization gap $\gamma$ and sub-Gaussian parameter $\sigma^2$. -/
def infoTolerance (σSq : ℝ≥0) (γ : ℝ) : ℝ :=
  γ ^ 2 / (2 * (σSq : ℝ))

/-- Definitional unfolding of `infoTolerance`. -/
theorem infoTolerance_def (σSq : ℝ≥0) (γ : ℝ) :
    infoTolerance σSq γ = γ ^ 2 / (2 * (σSq : ℝ)) := by
  unfold infoTolerance; rfl

/-- The information tolerance $\tau_\gamma$ is always nonnegative. -/
theorem infoTolerance_nonneg (σSq : ℝ≥0) (γ : ℝ) :
    0 ≤ infoTolerance σSq γ := by
  rw [infoTolerance_def]
  positivity

/-- For $\sigma^2 > 0$ and $\gamma > 0$, the information tolerance $\tau_\gamma$ is strictly
positive. -/
theorem infoTolerance_pos {σSq : ℝ≥0} {γ : ℝ} (hσ : 0 < σSq) (hγ : 0 < γ) :
    0 < infoTolerance σSq γ := by
  rw [infoTolerance_def]
  have hσ_real : 0 < (σSq : ℝ) := by exact_mod_cast hσ
  positivity

private lemma sqrt_two_mul_le_iff_le_infoTolerance {σSq : ℝ≥0} {γ u : ℝ}
    (hσ : 0 < σSq) (hγ : 0 ≤ γ) :
    Real.sqrt (2 * (σSq : ℝ) * u) ≤ γ ↔ u ≤ infoTolerance σSq γ := by
  have hσ_pos : 0 < 2 * (σSq : ℝ) := by
    have : 0 < (σSq : ℝ) := by exact_mod_cast hσ
    positivity
  rw [Real.sqrt_le_left hγ, infoTolerance_def, le_div_iff₀' hσ_pos]

/-- Below the entropy cap ($\tau_\gamma < H(Y)$), the selective-privacy certificate is at most
$\gamma$ if and only if $H(Y \mid X) + \epsilon_n / n \le \tau_\gamma$. -/
theorem privacy_cert_le_iff_add_div_le_infoTolerance
    (P_XY : Measure (X × Y)) {n : ℕ} {σSq : ℝ≥0} {γ ε_n : ℝ}
    (hσ : 0 < σSq) (hγ : 0 ≤ γ)
    (hτ : infoTolerance σSq γ < shannonEntropyReal P_XY.snd) :
    Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) ≤ γ ↔
      condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ) ≤ infoTolerance σSq γ := by
  rw [sqrt_two_mul_le_iff_le_infoTolerance hσ hγ, min_le_iff,
    or_iff_right (not_le.mpr hτ)]

/-- Inverse leakage design for the selective-privacy route: for $\gamma \ge 0$ with
$\tau_\gamma < H(Y)$, $n > 0$, $\sigma^2 > 0$, and $\epsilon_n \ge 0$, the selective-privacy
certificate satisfies
$\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + \epsilon_n / n\}} \le \gamma$ if and only if
$H(Y \mid X) \le \tau_\gamma$ and $\epsilon_n \le n (\tau_\gamma - H(Y \mid X))$. -/
theorem cor_inverse_design_privacy_iff
    (P_XY : Measure (X × Y)) {n : ℕ} (hn : 0 < n)
    {σSq : ℝ≥0} {γ ε_n : ℝ} (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hε : 0 ≤ ε_n)
    (hτ : infoTolerance σSq γ < shannonEntropyReal P_XY.snd) :
    Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) ≤ γ ↔
      condEntropyReal (P_XY.map Prod.swap) ≤ infoTolerance σSq γ ∧
        ε_n ≤ (n : ℝ) * (infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [privacy_cert_le_iff_add_div_le_infoTolerance P_XY hσ hγ hτ]
  refine ⟨fun h ↦ ⟨by linarith [div_nonneg hε hn_pos.le], ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [← div_le_iff₀' hn_pos]; linarith
  · rw [← div_le_iff₀' hn_pos] at h; linarith

/-- Inverse design for the combined selective-privacy and task-compression certificate: for
$\gamma \ge 0$ with $\tau_\gamma < H(Y)$, $n > 0$, $\sigma^2 > 0$, and $\epsilon_n \ge 0$, the
combined certificate is at most $\gamma$ if and only if either
$(H(Y \mid X) \le \tau_\gamma \land \epsilon_n \le n (\tau_\gamma - H(Y \mid X)))$ or
$\rho_n \le n \tau_\gamma$. -/
theorem cor_inverse_design_combined_iff
    (P_XY : Measure (X × Y)) {n : ℕ} (hn : 0 < n)
    {σSq : ℝ≥0} {γ ε_n ρ_n : ℝ} (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hε : 0 ≤ ε_n)
    (hτ : infoTolerance σSq γ < shannonEntropyReal P_XY.snd) :
    Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n))) ≤ γ ↔
      (condEntropyReal (P_XY.map Prod.swap) ≤ infoTolerance σSq γ ∧
        ε_n ≤ (n : ℝ) * (infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap))) ∨
      ρ_n ≤ (n : ℝ) * infoTolerance σSq γ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * shannonEntropyReal P_XY.snd) =
      shannonEntropyReal P_XY.snd := inv_mul_cancel_left₀ hn_ne _
  have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n) =
      condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ) := by field_simp
  have hrew : (2 * (σSq : ℝ) / (n : ℝ)) *
        min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n)) =
      2 * (σSq : ℝ) * min (ρ_n / (n : ℝ))
        (min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) := by
    rw [show (2 * (σSq : ℝ) / (n : ℝ)) *
          min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
            ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n)) =
        2 * (σSq : ℝ) * ((n : ℝ)⁻¹ *
          min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
            ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n))) by ring,
      mul_min_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le),
      mul_min_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le), h1, h2,
      show (n : ℝ)⁻¹ * ρ_n = ρ_n / (n : ℝ) from inv_mul_eq_div _ _]
  rw [hrew, sqrt_two_mul_le_iff_le_infoTolerance hσ hγ, min_le_iff, min_le_iff,
    or_iff_right (not_le.mpr hτ), or_comm, div_le_iff₀' hn_pos]
  refine or_congr_left ?_
  refine ⟨fun h ↦ ⟨by linarith [div_nonneg hε hn_pos.le], ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [← div_le_iff₀' hn_pos]; linarith
  · rw [← div_le_iff₀' hn_pos] at h; linarith

/-- Sample-size threshold for a fixed selective-privacy budget $\epsilon \ge 0$: when
$H(Y \mid X) < \tau_\gamma < H(Y)$, $n > 0$, and $\sigma^2 > 0$, the selective-privacy certificate
is at most $\gamma$ if and only if
$\lceil \epsilon / (\tau_\gamma - H(Y \mid X)) \rceil \le n$. -/
theorem cor_inverse_design_sample_iff
    (P_XY : Measure (X × Y)) {n : ℕ} (hn : 0 < n)
    {σSq : ℝ≥0} {γ ε : ℝ} (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hτ_gt : condEntropyReal (P_XY.map Prod.swap) < infoTolerance σSq γ)
    (hτ_lt : infoTolerance σSq γ < shannonEntropyReal P_XY.snd) :
    Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε / (n : ℝ))) ≤ γ ↔
      Nat.ceil (ε / (infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap))) ≤ n := by
  have hdiff_pos : 0 < infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap) :=
    sub_pos.mpr hτ_gt
  rw [cor_inverse_design_privacy_iff P_XY hn hσ hγ hε hτ_lt, and_iff_right hτ_gt.le,
    Nat.ceil_le, div_le_iff₀ hdiff_pos]

/-- Impossibility of privacy-only certification below the residual floor: when
$\tau_\gamma \le H(Y \mid X)$, $\tau_\gamma < H(Y)$, and $\epsilon > 0$, no positive sample size
$n > 0$ can make the selective-privacy certificate at most $\gamma$. -/
theorem cor_inverse_design_impossible
    (P_XY : Measure (X × Y)) {n : ℕ} (hn : 0 < n)
    {σSq : ℝ≥0} {γ ε : ℝ} (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hτ_le : infoTolerance σSq γ ≤ condEntropyReal (P_XY.map Prod.swap))
    (hτ_lt : infoTolerance σSq γ < shannonEntropyReal P_XY.snd) :
    γ < Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε / (n : ℝ))) := by
  refine lt_of_not_ge fun hle ↦ ?_
  have ⟨_, hε_le⟩ := (cor_inverse_design_privacy_iff P_XY hn hσ hγ hε.le hτ_lt).1 hle
  have hdiff_nonpos : infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap) ≤ 0 :=
    sub_nonpos.mpr hτ_le
  have hmul_nonpos :
      (n : ℝ) * (infoTolerance σSq γ - condEntropyReal (P_XY.map Prod.swap)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hdiff_nonpos
  linarith

end InverseDesign

end Papers.arxiv_2610_15847

end
