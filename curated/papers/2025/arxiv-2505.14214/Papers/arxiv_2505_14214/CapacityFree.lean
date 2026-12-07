module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14214.Defs
public import Papers.arxiv_2505_14214.FukNagaev
public import Papers.arxiv_2505_14214.RidgeEstimates
import Papers.arxiv_2505_14214.CovarianceConcentration
import Papers.arxiv_2505_14214.MiscInequalities
import PaperLib.Probability.Concentration.HilbertPinelis

/-!
# Capacity-Free Excess Risk Bounds and Confidence Regimes

Formalization of Section 3 (`content.tex:644–898`, `appendix.tex:36–414`) and Appendix B
(`appendix.tex:878–980`) of Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, and Arthur Gretton,
*"Regularized least squares learning with heavy-tailed noise is minimax optimal"*,
`arXiv:2505.14214v1`.

Main declarations: constants and regimes (`alphaChoiceC`, `capacityFreeEta`,
`diamondConstTilde`, `diamondConst`, `effectiveSampleSize`, `subgaussianRegime`,
`polynomialRegime`), regime equivalence (`mem_subgaussianRegime_iff_ge_effectiveSampleSize`,
`polynomialRegime_nonempty`), Proposition 3.1 (`capacityFree_excess_risk_bound`,
`capacityFree_excess_risk_bound_exact`, `exists_counterexample_literal_prop_excess_risk_bound`),
Corollary 3.2 and Remark 3.3 (`subgaussian_regime_excess_risk_bound`,
`subgaussian_regime_convergence_rate`), and Appendix B (`polynomialRegimeAlpha`,
`polynomial_regime_excess_risk_bound`, `polynomial_regime_excess_risk_bound_small_alpha`).
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### 1. Constants, Confidence Regimes, and Regime Equivalence -/

section RegimesAndConstants

/-- Regularization threshold prefactor `C_κ = 2 (1 + √κ) max {1, κ²}`. -/
noncomputable def alphaChoiceC (κ : ℝ) : ℝ := 2 * (1 + √κ) * max 1 (κ ^ 2)

/-- Definitional formula for `alphaChoiceC`. -/
theorem alphaChoiceC_def (κ : ℝ) : alphaChoiceC κ = 2 * (1 + √κ) * max 1 (κ ^ 2) := by rfl

/-- Strict positivity of `alphaChoiceC κ` for `κ ≥ 0`. -/
theorem alphaChoiceC_pos {κ : ℝ} (_hκ : 0 ≤ κ) : 0 < alphaChoiceC κ := by
  rw [alphaChoiceC_def]
  exact mul_pos (mul_pos two_pos (by positivity)) (zero_lt_one.trans_le (le_max_left _ _))

/-- Capacity-free Fuk–Nagaev tail error term `η(δ, n)`. -/
noncomputable def capacityFreeEta (σ Q : ℝ) (q n : ℕ) (δ : ℝ) : ℝ :=
  max ((Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)))
    (σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)))

/-- Definitional formula for `capacityFreeEta`. -/
theorem capacityFreeEta_def (σ Q : ℝ) (q n : ℕ) (δ : ℝ) :
    capacityFreeEta σ Q q n δ =
      max ((Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)))
        (σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ))) := by rfl

private lemma capacityFreeEta_nonneg {σ Q : ℝ} {q n : ℕ} {δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 < δ) :
    0 ≤ capacityFreeEta σ Q q n δ :=
  capacityFreeEta_def σ Q q n δ ▸ le_max_of_le_left (by positivity)

/-- Intermediate constant `C̃_◇` in the Bennett bound for `Δ₁`. -/
noncomputable def diamondConstTilde (κ ν R M_inf : ℝ) : ℝ :=
  2 * κ * max (M_inf + R * κ ^ (2 * ν)) R

/-- Definitional formula for `diamondConstTilde`. -/
theorem diamondConstTilde_def (κ ν R M_inf : ℝ) :
    diamondConstTilde κ ν R M_inf = 2 * κ * max (M_inf + R * κ ^ (2 * ν)) R := by rfl

private lemma diamondConstTilde_nonneg {κ ν R M_inf : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) :
    0 ≤ diamondConstTilde κ ν R M_inf :=
  diamondConstTilde_def κ ν R M_inf ▸ mul_nonneg (by linarith) (hR.trans (le_max_right _ _))

/-- Composite variance constant `C_◇` in Proposition 3.1. -/
noncomputable def diamondConst (κ ν R M_inf : ℝ) (q : ℕ) : ℝ :=
  2 * √2 * max (diamondConstTilde κ ν R M_inf)
    (κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q)))

/-- Definitional formula for `diamondConst`. -/
theorem diamondConst_def (κ ν R M_inf : ℝ) (q : ℕ) :
    diamondConst κ ν R M_inf q =
      2 * √2 * max (diamondConstTilde κ ν R M_inf)
        (κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q))) := by rfl

private lemma diamondConst_nonneg {κ ν R M_inf : ℝ} (q : ℕ) (hκ : 0 ≤ κ) (hR : 0 ≤ R) :
    0 ≤ diamondConst κ ν R M_inf q :=
  diamondConst_def κ ν R M_inf q ▸
    mul_nonneg (by positivity) (le_max_of_le_left (diamondConstTilde_nonneg hκ hR))

private lemma diamondConst_pos {κ ν R M_inf : ℝ} (q : ℕ) (hκ : 0 < κ) :
    0 < diamondConst κ ν R M_inf q :=
  diamondConst_def κ ν R M_inf q ▸ mul_pos (by positivity) (lt_max_of_lt_right (mul_pos hκ
    (lt_max_of_lt_right (one_div_pos.mpr (Real.sqrt_pos.mpr (fukNagaevC2_pos q))))))

/-- Effective sample size `n₀(δ)` governing the transition to the subgaussian regime. -/
noncomputable def effectiveSampleSize (σ Q : ℝ) (q : ℕ) (δ : ℝ) : ℝ :=
  (Q ^ 2 / σ ^ (2 * q)) ^ ((1 : ℝ) / ((q : ℝ) - 2)) * δ ^ (-(2 / ((q : ℝ) - 2))) *
    (Real.log (6 * fukNagaevC1 q / δ)) ^ (-((q : ℝ) / ((q : ℝ) - 2)))

/-- Definitional formula for `effectiveSampleSize`. -/
theorem effectiveSampleSize_def (σ Q : ℝ) (q : ℕ) (δ : ℝ) :
    effectiveSampleSize σ Q q δ =
      (Q ^ 2 / σ ^ (2 * q)) ^ ((1 : ℝ) / ((q : ℝ) - 2)) * δ ^ (-(2 / ((q : ℝ) - 2))) *
        (Real.log (6 * fukNagaevC1 q / δ)) ^ (-((q : ℝ) / ((q : ℝ) - 2))) := by rfl

/-- Subgaussian confidence regime `D₁(n, q) ⊆ (0, 1)`. -/
def subgaussianRegime (σ Q : ℝ) (q n : ℕ) : Set ℝ :=
  {δ | δ ∈ Set.Ioo (0 : ℝ) 1 ∧
    capacityFreeEta σ Q q n δ = σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ))}

/-- Definitional formula for `subgaussianRegime`. -/
theorem subgaussianRegime_def (σ Q : ℝ) (q n : ℕ) :
    subgaussianRegime σ Q q n =
      {δ | δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        capacityFreeEta σ Q q n δ = σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ))} := by rfl

/-- Membership characterization for `subgaussianRegime`. -/
@[simp, grind =]
theorem mem_subgaussianRegime_iff (σ Q : ℝ) (q n : ℕ) (δ : ℝ) :
    δ ∈ subgaussianRegime σ Q q n ↔
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        capacityFreeEta σ Q q n δ = σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) := by rfl

/-- Polynomial confidence regime `D₂(n, q) = (0, 1) \ D₁(n, q)`. -/
def polynomialRegime (σ Q : ℝ) (q n : ℕ) : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 \ subgaussianRegime σ Q q n

/-- Definitional formula for `polynomialRegime`. -/
theorem polynomialRegime_def (σ Q : ℝ) (q n : ℕ) :
    polynomialRegime σ Q q n = Set.Ioo (0 : ℝ) 1 \ subgaussianRegime σ Q q n := by rfl

/-- Membership characterization for `polynomialRegime`. -/
@[simp, grind =]
theorem mem_polynomialRegime_iff (σ Q : ℝ) (q n : ℕ) (δ : ℝ) :
    δ ∈ polynomialRegime σ Q q n ↔ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∉ subgaussianRegime σ Q q n := by
  rfl

private lemma log_six_c1_div_pos {q : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.log (6 * fukNagaevC1 q / δ) := by
  apply Real.log_pos; rw [one_lt_div hδ.1]; nlinarith [one_le_fukNagaevC1 q, hδ.2]

private lemma ess_inner_eq {σ Q δ L : ℝ} {q : ℕ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    (Q ^ 2 / σ ^ (2 * q)) * δ ^ (-2 : ℝ) * L ^ (-(q : ℝ)) =
      Q ^ 2 / (σ ^ (2 * q) * δ ^ 2 * L ^ q) := by
  rw [Real.rpow_neg hδ, Real.rpow_two, Real.rpow_neg hL, Real.rpow_natCast]; ring

private lemma effectiveSampleSize_eq_rpow {σ Q : ℝ} {q : ℕ} {δ : ℝ}
    (hσ : 0 < σ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    effectiveSampleSize σ Q q δ = ((Q ^ 2 / σ ^ (2 * q)) * δ ^ (-2 : ℝ) *
      Real.log (6 * fukNagaevC1 q / δ) ^ (-(q : ℝ))) ^ ((1 : ℝ) / ((q : ℝ) - 2)) := by
  have hδ1 := hδ.1; have hlog := (log_six_c1_div_pos (q := q) hδ).le
  rw [effectiveSampleSize_def, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ1.le, ← Real.rpow_mul hlog,
    show -(2 / ((q : ℝ) - 2)) = (-2 : ℝ) * ((1 : ℝ) / ((q : ℝ) - 2)) by ring,
    show -((q : ℝ) / ((q : ℝ) - 2)) = -(q : ℝ) * ((1 : ℝ) / ((q : ℝ) - 2)) by ring]

/-- Equivalence between the subgaussian confidence regime `D₁(n, q)` and the effective sample size
threshold `n₀(δ) ≤ n` (`\label{eq:D1}`). -/
theorem mem_subgaussianRegime_iff_ge_effectiveSampleSize {σ Q : ℝ} {q n : ℕ} {δ : ℝ}
    (hσ : 0 < σ) (hQ : 0 < Q) (hq : 3 ≤ q) (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    δ ∈ subgaussianRegime σ Q q n ↔ effectiveSampleSize σ Q q δ ≤ (n : ℝ) := by
  have hδ1 := hδ.1; have hlog := log_six_c1_div_pos (q := q) hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm2_pos : (0 : ℝ) < (q : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < q))
  let L : ℝ := Real.log (6 * fukNagaevC1 q / δ)
  let A : ℝ := (Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ))
  let B : ℝ := σ * √(L / (n : ℝ))
  have hbase_nn : 0 ≤ Q / (δ * (n : ℝ) ^ (q - 1)) := by positivity
  have hmem : δ ∈ subgaussianRegime σ Q q n ↔ A ≤ B := by
    rw [mem_subgaussianRegime_iff, capacityFreeEta_def]
    exact ⟨fun h ↦ max_eq_right_iff.mp h.2, fun h ↦ ⟨hδ, max_eq_right h⟩⟩
  have hpow : A ≤ B ↔ A ^ (2 * q) ≤ B ^ (2 * q) :=
    (pow_le_pow_iff_left₀ (Real.rpow_nonneg hbase_nn _)
      (mul_nonneg hσ.le (Real.sqrt_nonneg _)) (by omega)).symm
  have hAq : A ^ (2 * q) = Q ^ 2 / (δ ^ 2 * (n : ℝ) ^ (2 * (q - 1))) := by
    have h1 : A ^ q = Q / (δ * (n : ℝ) ^ (q - 1)) := by
      dsimp [A]; rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hbase_nn,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    rw [mul_comm 2 q, pow_mul, h1, div_pow, mul_pow, ← pow_mul, mul_comm (q - 1) 2]
  have hBq : B ^ (2 * q) = σ ^ (2 * q) * L ^ q / (n : ℝ) ^ q := by
    dsimp [B, L]; rw [pow_mul, mul_pow, Real.sq_sqrt (div_pos hlog hn_pos).le, mul_pow, div_pow,
      ← pow_mul]; ring
  have hdiv_iff : A ^ (2 * q) ≤ B ^ (2 * q) ↔
      Q ^ 2 / (σ ^ (2 * q) * δ ^ 2 * L ^ q) ≤ (n : ℝ) ^ (q - 2) := by
    have hnp : 0 < (n : ℝ) ^ q := pow_pos hn_pos q
    rw [hAq, hBq, show 2 * (q - 1) = q + (q - 2) by omega, pow_add,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hδ1) (mul_pos hnp (pow_pos hn_pos _))) hnp,
      show σ ^ (2 * q) * L ^ q * (δ ^ 2 * ((n : ℝ) ^ q * (n : ℝ) ^ (q - 2))) =
        ((n : ℝ) ^ (q - 2) * (σ ^ (2 * q) * δ ^ 2 * L ^ q)) * (n : ℝ) ^ q by ring,
      mul_le_mul_iff_left₀ hnp, div_le_iff₀ (by positivity)]
  have hX_nn : 0 ≤ (Q ^ 2 / σ ^ (2 * q)) * δ ^ (-2 : ℝ) * L ^ (-(q : ℝ)) := by positivity
  rw [hmem, hpow, hdiv_iff, ← ess_inner_eq hδ1.le hlog.le, effectiveSampleSize_eq_rpow hσ hδ,
    ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hX_nn _) hn_pos.le hqm2_pos,
    ← Real.rpow_mul hX_nn, one_div_mul_cancel hqm2_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast (n : ℝ) (q - 2), Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- Equivalence between the polynomial confidence regime `D₂(n, q)` and `n < n₀(δ)`. -/
theorem mem_polynomialRegime_iff_lt_effectiveSampleSize {σ Q : ℝ} {q n : ℕ} {δ : ℝ}
    (hσ : 0 < σ) (hQ : 0 < Q) (hq : 3 ≤ q) (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    δ ∈ polynomialRegime σ Q q n ↔ (n : ℝ) < effectiveSampleSize σ Q q δ := by
  rw [mem_polynomialRegime_iff, mem_subgaussianRegime_iff_ge_effectiveSampleSize hσ hQ hq hn hδ]
  exact ⟨fun ⟨_, h⟩ ↦ lt_of_not_ge h, fun h ↦ ⟨hδ, not_le.mpr h⟩⟩

/-- Nonemptiness of the polynomial confidence regime `D₂(n, q)` for every `n > 0` and `q ≥ 3`. -/
theorem polynomialRegime_nonempty {σ Q : ℝ} {q n : ℕ} (hσ : 0 < σ) (hQ : 0 < Q) (hq : 3 ≤ q)
    (hn : 0 < n) : (polynomialRegime σ Q q n).Nonempty := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm2_pos : (0 : ℝ) < (q : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < q))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let C : ℝ := 6 * fukNagaevC1 q * (q : ℝ) ^ q
  have hC_pos : 0 < C := mul_pos (mul_pos (by norm_num) (fukNagaevC1_pos q)) (pow_pos hq_pos q)
  have hden_pos : 0 < 2 * σ ^ (2 * q) * C * (n : ℝ) ^ (q - 2) := by positivity
  let δ₀ : ℝ := min (1 / 2 : ℝ) (Q ^ 2 / (2 * σ ^ (2 * q) * C * (n : ℝ) ^ (q - 2)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (sq_pos_of_pos hQ) hden_pos)
  have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ₀_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δ₀, (mem_polynomialRegime_iff_lt_effectiveSampleSize hσ hQ hq hn hδ₀_mem).mpr ?_⟩
  let u : ℝ := 6 * fukNagaevC1 q / δ₀
  have hlog_pos := log_six_c1_div_pos (q := q) hδ₀_mem
  have hu_pos : 0 < u := div_pos (mul_pos (by norm_num) (fukNagaevC1_pos q)) hδ₀_pos
  have hlog_pow : Real.log u ^ q * δ₀ ≤ C := by
    have hlog_le : Real.log u ≤ (q : ℝ) * u ^ ((1 : ℝ) / (q : ℝ)) := by
      rw [show Real.log u = (q : ℝ) * Real.log (u ^ ((1 : ℝ) / (q : ℝ))) by
        rw [Real.log_rpow hu_pos]; field_simp [hq_pos.ne']]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / q))])
        hq_pos.le
    have h1 := Real.rpow_le_rpow hlog_pos.le hlog_le hq_pos.le
    rw [Real.rpow_natCast, Real.mul_rpow hq_pos.le (by positivity), ← Real.rpow_mul hu_pos.le,
      one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_natCast] at h1
    exact ((mul_le_mul_of_nonneg_right (h1.trans_eq (by dsimp [C, u]; ring) :
      Real.log u ^ q ≤ C * δ₀⁻¹) hδ₀_pos.le).trans_eq (by field_simp [hδ₀_pos.ne']))
  have hδ₀_mul : δ₀ * (2 * σ ^ (2 * q) * C * (n : ℝ) ^ (q - 2)) ≤ Q ^ 2 :=
    (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  have hrhs_nn : 0 ≤ (Q ^ 2 / σ ^ (2 * q)) * δ₀ ^ (-2 : ℝ) * Real.log u ^ (-(q : ℝ)) := by
    positivity
  rw [effectiveSampleSize_eq_rpow hσ hδ₀_mem, ← Real.rpow_lt_rpow_iff hn_pos.le
    (Real.rpow_nonneg hrhs_nn _) hqm2_pos, ← Real.rpow_mul hrhs_nn, one_div_mul_cancel hqm2_pos.ne',
    Real.rpow_one, ess_inner_eq hδ₀_pos.le hlog_pos.le, lt_div_iff₀ (by positivity),
    show (n : ℝ) ^ ((q : ℝ) - 2) = (n : ℝ) ^ (q - 2) by
      rw [← Real.rpow_natCast (n : ℝ) (q - 2), Nat.cast_sub (by omega), Nat.cast_ofNat]]
  have h1 : (n : ℝ) ^ (q - 2) * (σ ^ (2 * q) * δ₀ ^ 2 * Real.log u ^ q) ≤
      (n : ℝ) ^ (q - 2) * σ ^ (2 * q) * δ₀ * C := (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hlog_pow (by positivity))
  have hprod_pos : 0 < (n : ℝ) ^ (q - 2) * σ ^ (2 * q) * δ₀ * C := by positivity
  linarith

end RegimesAndConstants

/-! ### 2. Shared Variance Concentration Helpers (`Δ₁` Bennett & `Δ₂` Fuk–Nagaev) -/

section VarianceErrorHelpers

private lemma one_le_log_six_div {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : 1 ≤ Real.log (6 / δ) := by
  have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by norm_num, Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)])
  have hexp1 : Real.exp 1 < 6 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hδ.1]; nlinarith [hδ.1, hδ.2])

private lemma log_six_div_le_log_six_c1_div {q : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (6 / δ) ≤ Real.log (6 * fukNagaevC1 q / δ) :=
  Real.log_le_log (div_pos (by norm_num) hδ.1)
    (div_le_div_of_nonneg_right (by nlinarith [one_le_fukNagaevC1 q]) hδ.1.le)

private lemma sqrt_rpow_mul_le_of_le_sq {κ α m y x : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α)
    (hα_le : α ≤ κ ^ 2) (hm : 0 ≤ m) (hy : 0 ≤ y) (hyx : y ≤ x) :
    √(α ^ (2 * m) * y) ≤ κ ^ (2 * m) * √x := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.rpow_nonneg hκ _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (hy.trans hyx), ← Real.rpow_two (κ ^ (2 * m)), ← Real.rpow_mul hκ,
    mul_comm (2 * m) 2, Real.rpow_mul hκ, Real.rpow_two]
  exact mul_le_mul (Real.rpow_le_rpow hα.le hα_le (by linarith)) hyx hy
    (Real.rpow_nonneg (sq_nonneg κ) _)

private lemma sampleMeasure_eval_setup {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ) {φ : X → E} (hφ : AEMeasurable φ μ) :
    (∀ i : Fin n, MeasurePreserving (Function.eval i) (sampleMeasure μ n) μ) ∧
      iIndepFun (fun i (xs : Fin n → X) ↦ φ (xs i)) (sampleMeasure μ n) ∧
      (∀ i : Fin n, AEMeasurable (fun xs : Fin n → X ↦ φ (xs i)) (sampleMeasure μ n)) := by
  rw [sampleMeasure_def]
  have hev : ∀ i : Fin n, MeasurePreserving (Function.eval i) (Measure.pi fun _ ↦ μ) μ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ μ) i
  exact ⟨hev, iIndepFun_pi (fun _ ↦ hφ),
    fun i ↦ hφ.comp_quasiMeasurePreserving (hev i).quasiMeasurePreserving⟩

private lemma integral_eval_pi {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ}
    {φ : X → E} (hφ : AEStronglyMeasurable φ μ) (i : Fin n) :
    ∫ xs : Fin n → X, φ (xs i) ∂(sampleMeasure μ n) = ∫ x, φ x ∂μ := by
  have heval : MeasurePreserving (Function.eval i) (sampleMeasure μ n) μ :=
    sampleMeasure_def μ n ▸ measurePreserving_eval (fun _ : Fin n ↦ μ) i
  exact (integral_map heval.measurable.aemeasurable (heval.map_eq.symm ▸ hφ)).symm.trans
    (by rw [heval.map_eq])

private lemma bennett_delta1_bound {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {n : ℕ} (hn : 0 < n) {δ' α : ℝ}
    (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    let fα := popRidgeSol H π hK (hS.memLp_two.toLp fStar) α
    let m := ((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα
    let τ := diamondConstTilde κ ν R (eLpNorm fStar ⊤ π).toReal *
      (Real.log (2 / δ') / (n : ℝ) + √(α ^ (2 * min ν 1) * Real.log (2 / δ') / (n : ℝ)))
    NullMeasurableSet
        {xs : Fin n → X | ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ}
        (sampleMeasure π n) ∧
      1 - δ' ≤ (sampleMeasure π n).real
        {xs : Fin n → X | ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ} := by
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  intro fα m τ
  let M_inf : ℝ := (eLpNorm fStar ⊤ π).toReal
  let g : X → H := fun x ↦ (fStar x - fα x) • featureMap H x
  let ξ : Fin n → (Fin n → X) → H := fun i xs ↦ g (xs i)
  have hg_asm : AEStronglyMeasurable g π :=
    (hS.memLp_two.aestronglyMeasurable.sub (hK.aestronglyMeasurable_apply fα)).smul
      hK.aestronglyMeasurable_featureMap
  obtain ⟨heval, hξ_indep, hξ_meas⟩ := sampleMeasure_eval_setup n hg_asm.aemeasurable
  have hξ_mean (i : Fin n) : ∫ xs, ξ i xs ∂sampleMeasure π n = m :=
    (integral_eval_pi hg_asm i).trans (integral_sub_smul_featureMap_eq hK hS.memLp_two fα)
  let L₁ : ℝ := κ * (M_inf + R * κ ^ (2 * ν))
  have hM_nn : 0 ≤ M_inf + R * κ ^ (2 * ν) :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg hS.R_pos.le (Real.rpow_nonneg hK.kappa_nonneg _))
  have hg_bound : ∀ᵐ x ∂π, ‖g x‖ ≤ L₁ := by
    have hess := MeasureTheory.ae_le_eLpNormEssSup (μ := π) (f := fStar)
    rw [← MeasureTheory.eLpNorm_exponent_top hS.memLp_two.aestronglyMeasurable] at hess
    filter_upwards [hK.ae_norm_featureMap_le, hess, ae_abs_popRidgeSol_apply_le hS hα]
      with x hφ hx hf_α
    have hf_s : |fStar x| ≤ M_inf := by
      simpa [Real.norm_eq_abs, M_inf] using ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
        (hx.trans_eq (ENNReal.ofReal_toReal hS.memLp_top.eLpNorm_ne_top).symm)
    exact ((mul_le_mul ((abs_sub (fStar x) (fα x)).trans (add_le_add hf_s hf_α)) hφ
      (norm_nonneg _) hM_nn).trans_eq' (by dsimp [g]; rw [norm_smul, Real.norm_eq_abs])).trans_eq
      (mul_comm _ _)
  have hq_nn : 0 ≤ R * qualFactor κ ν := mul_nonneg hS.R_pos.le (qualFactor_pos κ ν).le
  let σ₁ : ℝ := κ * (R * qualFactor κ ν * α ^ min ν 1)
  have hξ_sq (i : Fin n) : ∫ xs, ‖ξ i xs‖ ^ 2 ∂sampleMeasure π n ≤ σ₁ ^ 2 := by
    rw [integral_eval_pi (φ := fun x ↦ ‖g x‖ ^ 2) (hg_asm.norm.pow 2) i]
    let u : Lp ℝ 2 π := inclusionOp H π hK fα - hS.memLp_two.toLp fStar
    have hmono : ∀ᵐ x ∂π, ‖g x‖ ^ 2 ≤ κ ^ 2 * (u x) ^ 2 := by
      filter_upwards [hK.ae_norm_featureMap_le, Lp.coeFn_sub (inclusionOp H π hK fα)
        (hS.memLp_two.toLp fStar), inclusionOp_ae_eq hK fα, hS.memLp_two.coeFn_toLp]
        with x hφ hsub hinc hf_eq
      rw [show ‖g x‖ ^ 2 = (u x) ^ 2 * ‖featureMap H x‖ ^ 2 by
        dsimp [g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsub, Pi.sub_apply, hinc,
          hf_eq]; ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
        (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hint_mono := integral_mono_ae (Integrable.of_bound (hg_asm.norm.pow 2) (L₁ ^ 2)
      (hg_bound.mono fun x hx ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) hx 2))
      ((Lp.memLp u).integrable_sq.const_mul _) hmono
    have hu_eq : ∫ x, κ ^ 2 * (u x) ^ 2 ∂π = κ ^ 2 * ‖u‖ ^ 2 := by
      rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact congrArg (κ ^ 2 * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]))
    exact (hint_mono.trans_eq hu_eq).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (norm_inclusionOp_popRidgeSol_sub_le hS hα) 2) (sq_nonneg _)).trans_eq
      (by dsimp [σ₁]; ring))
  have hbenn := hξ_indep.one_sub_le_measureReal_norm_average_sub_mean_le_bennett hn hξ_meas
    hξ_mean (fun i ↦ (heval i).quasiMeasurePreserving.ae hg_bound) hξ_sq
    (mul_nonneg hK.kappa_nonneg hM_nn)
    (mul_nonneg hK.kappa_nonneg (mul_nonneg hq_nn (Real.rpow_nonneg hα.le _))) hδ'.1 hδ'.2
  have hsum_asm :
      AEStronglyMeasurable (fun xs ↦ (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m) (sampleMeasure π n) :=
    (((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hξ_meas i).aestronglyMeasurable).congr (Filter.Eventually.of_forall fun xs ↦
        Finset.sum_apply xs Finset.univ ξ)).const_smul (n : ℝ)⁻¹).sub aestronglyMeasurable_const
  have hdiff_eq (xs : Fin n → X) :
      (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m = empInclusionAdj H xs fStar - empCovOp H xs fα - m :=
    congrArg (· - m) (empInclusionAdj_sub_empCovOp_eq xs fStar fα).symm
  have hnull : NullMeasurableSet
      {xs : Fin n → X | ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ}
      (sampleMeasure π n) := by
    rw [show {xs : Fin n → X | ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ} =
        {xs : Fin n → X | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m‖ ≤ τ} by
      ext xs; simp only [Set.mem_ofPred_eq, hdiff_eq xs]]
    exact nullMeasurableSet_norm_le hsum_asm τ
  refine ⟨hnull, hbenn.trans (measureReal_mono fun xs hxs ↦ ?_)⟩
  change ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m‖ ≤
    2 * L₁ * Real.log (2 / δ') / (n : ℝ) + √(2 * σ₁ ^ 2 * Real.log (2 / δ') / (n : ℝ)) at hxs
  rw [hdiff_eq xs] at hxs
  have hqual : R * qualFactor κ ν ≤ max (M_inf + R * κ ^ (2 * ν)) R := by
    have hmul := mul_le_mul_of_nonneg_left (qualFactor_le_max_rpow hK.kappa_nonneg hS.nu_ge_half)
      hS.R_pos.le
    rw [mul_max_of_nonneg _ _ hS.R_pos.le, mul_one] at hmul
    have hmnn : (0 : ℝ) ≤ M_inf := ENNReal.toReal_nonneg
    exact hmul.trans (max_le (by linarith [le_max_left (M_inf + R * κ ^ (2 * ν)) R])
      (le_max_right _ _))
  have hterm1 : 2 * L₁ * Real.log (2 / δ') / (n : ℝ) ≤
      diamondConstTilde κ ν R M_inf * (Real.log (2 / δ') / (n : ℝ)) := by
    rw [mul_div_assoc, diamondConstTilde_def, mul_assoc 2 κ]; dsimp only [L₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_left _ _) hK.kappa_nonneg) zero_le_two) (div_nonneg
      (Real.log_pos (by rw [one_lt_div hδ'.1]; linarith [hδ'.2])).le (Nat.cast_nonneg _))
  have hterm2 : √(2 * σ₁ ^ 2 * Real.log (2 / δ') / (n : ℝ)) ≤
      diamondConstTilde κ ν R M_inf * √(α ^ (2 * min ν 1) * Real.log (2 / δ') / (n : ℝ)) := by
    have hrew : 2 * σ₁ ^ 2 * Real.log (2 / δ') / (n : ℝ) =
        (√2 * κ * (R * qualFactor κ ν)) ^ 2 * (α ^ (2 * min ν 1) * Real.log (2 / δ') / (n : ℝ)) :=
      by simp only [σ₁, mul_pow, Real.sq_sqrt zero_le_two,
        show (α ^ min ν 1) ^ 2 = α ^ (2 * min ν 1) by rw [← Real.rpow_two, ← Real.rpow_mul hα.le,
          mul_comm]]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK.kappa_nonneg) hq_nn),
      diamondConstTilde_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_left zero_le_two]; norm_num) hK.kappa_nonneg) hqual hq_nn
      (by linarith [hK.kappa_nonneg])) (Real.sqrt_nonneg _)
  change ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ
  dsimp [τ]; rw [mul_add]; linarith

private lemma fukNagaev_delta2_bound {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {κ σ Q : ℝ} {q n : ℕ} (hK : KernelAssumption H π κ)
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π) (hn : 0 < n)
    {δ δ' : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_le : δ / 3 ≤ δ') :
    let τ := κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q)) *
      capacityFreeEta σ Q q n δ
    NullMeasurableSet
        {ω : Fin n → Ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖ ≤ τ}
        (sampleMeasure P n) ∧
      1 - δ' ≤ (sampleMeasure P n).real
        {ω : Fin n → Ω |
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖ ≤ τ} := by
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  intro τ
  let v : Ω → H := fun ω₀ ↦ ε ω₀ • featureMap H (covar ω₀)
  let ζ : Fin n → (Fin n → Ω) → H := fun i ω ↦ v (ω i)
  have hv_asm := aestronglyMeasurable_noise_smul hMom hmap hK.aestronglyMeasurable_featureMap
  obtain ⟨heval, hζ_indep, hζ_meas⟩ := sampleMeasure_eval_setup n hv_asm.aemeasurable
  have hζ_mean (i : Fin n) : ∫ ω, ζ i ω ∂sampleMeasure P n = 0 :=
    (integral_eval_pi hv_asm i).trans (integral_noise_smul_eq_zero hMom hmap
      hK.aestronglyMeasurable_featureMap hK.ae_norm_featureMap_le)
  let σ₂ : ℝ := κ * σ; let Q₂ : ℝ := κ ^ q * Q
  have hσ₂_nn : 0 ≤ σ₂ := mul_nonneg hK.kappa_nonneg hMom.sigma_pos.le
  have hQ₂_nn : 0 ≤ Q₂ := mul_nonneg (pow_nonneg hK.kappa_nonneg q) hMom.Q_pos.le
  have hζ_sq (i : Fin n) : ∫ ω, ‖ζ i ω‖ ^ 2 ∂sampleMeasure P n ≤ σ₂ ^ 2 := by
    rw [integral_eval_pi (φ := fun ω₀ ↦ ‖v ω₀‖ ^ 2) (hv_asm.norm.pow 2) i]
    have h2 : ∫ x, ‖featureMap H x‖ ^ 2 ∂π ≤ κ ^ 2 := by
      simpa using integral_mono_ae hK.integrable_featureMap_norm_sq (integrable_const _)
        (hK.ae_kernel_diag_le.mono fun x hx ↦ by dsimp only; rwa [norm_featureMap_sq])
    exact ((integral_norm_noise_smul_sq_le hMom hmap hK.aestronglyMeasurable_featureMap
      hK.ae_norm_featureMap_le).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans_eq
      (by dsimp [σ₂]; ring)
  have hζ_q (i : Fin n) : ∫ ω, ‖ζ i ω‖ ^ q ∂sampleMeasure P n ≤ Q₂ := by
    rw [integral_eval_pi (φ := fun ω₀ ↦ ‖v ω₀‖ ^ q) (hv_asm.norm.pow q) i]
    have h2 : ∫ x, ‖featureMap H x‖ ^ q ∂π ≤ κ ^ q := by
      simpa using integral_mono_ae (Integrable.of_bound
        (hK.aestronglyMeasurable_featureMap.norm.pow q) (κ ^ q) (hK.ae_norm_featureMap_le.mono
          fun x hx ↦ by simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)] using
            pow_le_pow_left₀ (norm_nonneg _) hx q))
        (integrable_const (κ ^ q)) (hK.ae_norm_featureMap_le.mono fun x hx ↦
          pow_le_pow_left₀ (norm_nonneg _) hx q)
    exact ((integral_norm_noise_smul_pow_le hMom hmap hK.aestronglyMeasurable_featureMap
      hK.ae_norm_featureMap_le).trans (mul_le_mul_of_nonneg_left h2 hMom.Q_pos.le)).trans_eq
      (by dsimp [Q₂]; ring)
  have hfn := hilbert_fukNagaev_confidence_of_nonneg hn hMom.three_le_q hζ_indep hζ_meas
    (fun i ↦ (memLp_noise_smul hMom hmap hK.aestronglyMeasurable_featureMap
      hK.ae_norm_featureMap_le).comp_measurePreserving (heval i))
    hζ_mean hσ₂_nn hQ₂_nn hδ' hζ_sq hζ_q
  have hsum_asm :
      AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ζ i ω) (sampleMeasure P n) :=
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hζ_meas i).aestronglyMeasurable).congr (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_apply ω Finset.univ ζ)).const_smul (n : ℝ)⁻¹
  refine ⟨nullMeasurableSet_norm_le hsum_asm τ, hfn.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  change ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ζ i ω‖ ≤
    max ((2 * fukNagaevC1 q * Q₂ / (δ' * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
      (σ₂ * √(Real.log (2 * fukNagaevC1 q / δ') / (fukNagaevC2 q * (n : ℝ)))) at hω
  change ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ζ i ω‖ ≤ τ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by have := hMom.three_le_q; exact_mod_cast (by omega : 0 < q)
  have hc1_pos := fukNagaevC1_pos q; have hc2_pos := fukNagaevC2_pos q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ1 := hδ.1; have hδ'1 := hδ'.1; have hκ := hK.kappa_nonneg
  have hQ := hMom.Q_pos; have hσ := hMom.sigma_pos
  have hterm1 : (2 * fukNagaevC1 q * Q₂ / (δ' * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q) ≤ τ := by
    have h6c1_nn : 0 ≤ 6 * fukNagaevC1 q := mul_nonneg (by norm_num) hc1_pos.le
    have hbase_nn : 0 ≤ Q / (δ * (n : ℝ) ^ (q - 1)) := by positivity
    have hfrac : 2 * fukNagaevC1 q * Q₂ / (δ' * (n : ℝ) ^ (q - 1)) ≤
        (κ ^ q) * ((6 * fukNagaevC1 q) * (Q / (δ * (n : ℝ) ^ (q - 1)))) := by
      have hdiv : 2 / δ' ≤ 6 / δ :=
        (div_le_div_of_nonneg_left zero_le_two (by linarith) hδ_le).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hdiv (div_nonneg (mul_nonneg (pow_nonneg hκ q)
        (mul_nonneg hc1_pos.le hQ.le)) (pow_nonneg hn_pos.le (q - 1)))).trans_eq'
        (by dsimp [Q₂]; ring) |>.trans_eq (by ring)
    have hpow := Real.rpow_le_rpow (by positivity) hfrac (div_nonneg zero_le_one hq_pos.le)
    rw [Real.mul_rpow (pow_nonneg hκ q) (mul_nonneg h6c1_nn hbase_nn),
      Real.mul_rpow h6c1_nn hbase_nn, ← Real.rpow_natCast κ q, ← Real.rpow_mul hκ,
      mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
    refine (hpow.trans_eq (mul_assoc _ _ _).symm).trans ?_; dsimp [τ]; rw [capacityFreeEta_def]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hκ)
      (le_max_left _ _) (Real.rpow_nonneg hbase_nn _) (by positivity)
  have hterm2 : σ₂ * √(Real.log (2 * fukNagaevC1 q / δ') / (fukNagaevC2 q * (n : ℝ))) ≤ τ := by
    have hlog_le := Real.log_le_log (div_pos (mul_pos two_pos hc1_pos) hδ'1)
      ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hc1_pos.le) (by linarith)
        hδ_le).trans_eq (show 2 * fukNagaevC1 q / (δ / 3) = 6 * fukNagaevC1 q / δ by ring))
    have hsqrt_le : √(Real.log (2 * fukNagaevC1 q / δ') / (fukNagaevC2 q * (n : ℝ))) ≤
        (1 / √(fukNagaevC2 q)) * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) := by
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hc2_pos.le),
        show (fukNagaevC2 q)⁻¹ * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) =
          Real.log (6 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ)) by ring]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le (mul_pos hc2_pos hn_pos).le)
    refine (mul_le_mul_of_nonneg_left hsqrt_le hσ₂_nn).trans ?_
    rw [show σ₂ * ((1 / √(fukNagaevC2 q)) * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ))) =
      κ * (1 / √(fukNagaevC2 q)) * (σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ))) by
        dsimp [σ₂]; ring]; dsimp [τ]; rw [capacityFreeEta_def]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hκ)
      (le_max_right _ _) (by positivity) (by positivity)
  exact hω.trans (max_le hterm1 hterm2)

private lemma excess_risk_of_good_event_var_bound {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q n : ℕ} {δ α δ_A δ' C_var : ℝ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_le : δ / 3 ≤ δ') (hδ_sum : δ_A + 2 * δ' ≤ δ) (hα : 0 < α) (hC_var : 0 ≤ C_var)
    {A : Set (Fin n → Ω)} (hA_prob : 1 - δ_A ≤ (sampleMeasure P n).real A)
    (hvar : ∀ ω ∈ A, ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α -
        popRidgeSol H π hK (hS.memLp_two.toLp fStar) α)‖ ≤
      C_var * (‖empInclusionAdj H (sampleCovars covar ω) fStar -
        empCovOp H (sampleCovars covar ω) (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α) -
        (((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) -
          covOp H π hK (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α))‖ +
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖)) :
    1 - δ ≤ (sampleMeasure P n).real {ω |
      ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        R * qualFactor κ ν * α ^ min ν 1 +
          C_var * max (diamondConstTilde κ ν R (eLpNorm fStar ⊤ π).toReal)
            (κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q))) *
            (Real.log (6 / δ) / (n : ℝ) + √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) +
              capacityFreeEta σ Q q n δ)} := by
  let fα := popRidgeSol H π hK (hS.memLp_two.toLp fStar) α
  let m := ((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα
  let τ₁ : ℝ := diamondConstTilde κ ν R (eLpNorm fStar ⊤ π).toReal *
    (Real.log (2 / δ') / (n : ℝ) + √(α ^ (2 * min ν 1) * Real.log (2 / δ') / (n : ℝ)))
  let τ₂ : ℝ := κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q)) *
    capacityFreeEta σ Q q n δ
  obtain ⟨hB_null, hB_prob_xs⟩ := bennett_delta1_bound hK hS hn hδ' hα
  have hB_prob := le_measureReal_preimage_sampleCovars hMom.measurable_covar hmap hB_null hB_prob_xs
  obtain ⟨hC_null, hC_prob⟩ := fukNagaev_delta2_bound hK hMom hmap hn hδ hδ' hδ_le
  have hinter : 1 - δ ≤ (sampleMeasure P n).real (A ∩ (sampleCovars covar ⁻¹'
      {xs : Fin n → X | ‖empInclusionAdj H xs fStar - empCovOp H xs fα - m‖ ≤ τ₁}) ∩
      {ω : Fin n → Ω |
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖ ≤ τ₂}) := by
    have hB_null' := hB_null.preimage
      (measurePreserving_sampleCovars hMom.measurable_covar hmap n).quasiMeasurePreserving
    linarith [one_sub_le_measureReal_inter_three hB_null' hC_null hA_prob hB_prob hC_prob]
  refine hinter.trans (measureReal_mono fun ω ⟨⟨hA, hB⟩, hC⟩ ↦ ?_)
  let D : ℝ := max (diamondConstTilde κ ν R (eLpNorm fStar ⊤ π).toReal)
    (κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q)))
  have hlog_nn : 0 ≤ Real.log (2 / δ') :=
    (Real.log_pos (by rw [one_lt_div hδ'.1]; linarith [hδ'.2])).le
  have hlog_le : Real.log (2 / δ') ≤ Real.log (6 / δ) :=
    Real.log_le_log (div_pos two_pos hδ'.1)
      ((div_le_div_of_nonneg_left zero_le_two (by linarith [hδ.1]) hδ_le).trans_eq (by ring))
  have hB' : _ ≤ D * (Real.log (6 / δ) / (n : ℝ) +
      √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ))) :=
    (hB : _ ≤ τ₁).trans (mul_le_mul (le_max_left _ _) (by gcongr) (by positivity)
      ((diamondConstTilde_nonneg hK.kappa_nonneg hS.R_pos.le).trans (le_max_left _ _)))
  have hC' : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖ ≤
      D * capacityFreeEta σ Q q n δ :=
    (hC : _ ≤ τ₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (capacityFreeEta_nonneg hMom.Q_pos.le hδ.1))
  have hvar' := (hvar ω hA).trans ((mul_le_mul_of_nonneg_left ((add_le_add hB' hC').trans_eq
    (mul_add D _ _).symm) hC_var).trans_eq (mul_assoc _ _ _).symm)
  change ‖_‖ ≤ _
  rw [show inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
      (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar =
    inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
      (sampleResponses covar fStar ε ω) α - fα) +
      (inclusionOp H π hK fα - hS.memLp_two.toLp fStar) by rw [map_sub]; abel]
  exact ((norm_add_le _ _).trans
    (add_le_add hvar' (norm_inclusionOp_popRidgeSol_sub_le hS hα))).trans_eq (add_comm _ _)

end VarianceErrorHelpers

/-! ### 3. Proposition 3.1 and Counterexample to the Literal Statement -/

section PropExcessRiskBound

/-- Factored capacity-free excess risk bound parameterized by an arbitrary `1 - δ / 3` empirical
inverse-product concentration hypothesis at level `4`. -/
theorem capacityFree_excess_risk_bound_of_inv_prod {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q n : ℕ} {δ α : ℝ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hinv : 1 - δ / 3 ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4}) :
    1 - δ ≤ (sampleMeasure P n).real {ω |
      ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        R * qualFactor κ ν * α ^ min ν 1 +
          (diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q / √α) *
            (Real.log (6 / δ) / (n : ℝ) +
              √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) +
              capacityFreeEta σ Q q n δ)} := by
  have hδ3 : δ / 3 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  let A_xs : Set (Fin n → X) := {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^
    (-1 : ℝ)) ∘L (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4}
  have hA_xs_null := nullMeasurableSet_empCovOp_inv_prod_le hK (n := n) hα
    (covOp H π hK + α • ContinuousLinearMap.id ℝ H) 4
  have hres := excess_risk_of_good_event_var_bound hK hMom hS hmap hn hδ hδ3 le_rfl
    (δ_A := δ / 3) (by linarith) hα (C_var := 2 * √2 / √α)
    (div_nonneg (by positivity) (Real.sqrt_nonneg α))
    (le_measureReal_preimage_sampleCovars hMom.measurable_covar hmap hA_xs_null hinv)
    (A := sampleCovars covar ⁻¹' A_xs) (fun ω hA ↦ ?_)
  · simpa only [show ∀ D : ℝ, (2 * √2 / √α) * D = (2 * √2 * D) / √α by intro _; ring,
      ← diamondConst_def] using hres
  · let xs := sampleCovars covar ω; let ys := sampleResponses covar fStar ε ω
    let fα := popRidgeSol H π hK (hS.memLp_two.toLp fStar) α
    let m := ((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα
    let Δ₁ := empInclusionAdj H xs fStar - empCovOp H xs fα - m
    let Δ₂ := (n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))
    have hdecomp := empRidgeSol_sub_popRidgeSol_eq hK hS.memLp_two xs ys (fun i ↦ ε (ω i)) hα
      (fun i ↦ (sampleResponses_apply covar fStar ε ω i).trans
        (by dsimp [xs]; rw [sampleCovars_apply]))
    dsimp only at hdecomp; rw [show (n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (xs i) = Δ₂
      by simp only [Δ₂, xs, sampleCovars_apply]] at hdecomp
    let B_op := empCovOp H xs + α • ContinuousLinearMap.id ℝ H
    have h2 := norm_covOp_rpow_le_of_inv_prod_le (covOp_nonneg hK) (empCovOp_nonneg H xs) hα
      (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hA ((B_op ^ (-1 : ℝ)) (Δ₁ + Δ₂))
    have hB_comp : (B_op ^ (1 / 2 : ℝ)) ((B_op ^ (-1 : ℝ)) (Δ₁ + Δ₂)) =
        (B_op ^ (-(1 / 2 : ℝ))) (Δ₁ + Δ₂) := by
      change ((B_op ^ (1 / 2 : ℝ)) * (B_op ^ (-1 : ℝ))) _ = _
      rw [← CFC.rpow_add (isStrictlyPositive_add_smul_id (empCovOp_nonneg H xs) hα).isUnit,
        show (1 / 2 : ℝ) + (-1 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    rw [hB_comp, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
    have hB_inv_norm : ‖(B_op ^ (-(1 / 2 : ℝ))) (Δ₁ + Δ₂)‖ ≤ (1 / √α) * (‖Δ₁‖ + ‖Δ₂‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
        (norm_rpow_neg_add_smul_id_le (empCovOp_nonneg H xs) hα (s := 1 / 2) (by norm_num))
        (norm_add_le Δ₁ Δ₂) (norm_nonneg _) (Real.rpow_nonneg hα.le _)).trans_eq
        (by rw [Real.rpow_neg hα.le, ← Real.sqrt_eq_rpow, one_div]))
    have hinc : ‖inclusionOp H π hK (empRidgeSol H xs ys α - fα)‖ ≤ (2 / √α) * (‖Δ₁‖ + ‖Δ₂‖) := by
      dsimp only [B_op, Δ₁, Δ₂] at h2 hB_inv_norm ⊢
      rw [hdecomp, norm_inclusionOp_apply_eq_norm_covOp_sqrt]
      exact h2.trans ((mul_le_mul_of_nonneg_left hB_inv_norm zero_le_two).trans_eq (by ring))
    have hsqrt2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact hinc.trans (by gcongr; linarith)

/-- **Capacity-free excess risk bound** (repaired Proposition 3.1,
`\label{prop:excess_risk_bound}`): under `KernelAssumption`, `MomentCondition`, and
`SourceCondition`, whenever `alphaChoiceC κ * log (6 / δ) ≤ α * √n`, the empirical ridge estimator
satisfies the high-probability excess risk bound with sharp bias factor
`R * qualFactor κ ν * α ^ min ν 1` and verbatim variance prefactor `diamondConst`. -/
theorem capacityFree_excess_risk_bound {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q n : ℕ} {δ α : ℝ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : alphaChoiceC κ * Real.log (6 / δ) ≤ α * √(n : ℝ)) :
    1 - δ ≤ (sampleMeasure P n).real {ω |
      ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        R * qualFactor κ ν * α ^ min ν 1 +
          (diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q / √α) *
            (Real.log (6 / δ) / (n : ℝ) +
              √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) +
              capacityFreeEta σ Q q n δ)} :=
  capacityFree_excess_risk_bound_of_inv_prod hK hMom hS hmap hn hδ hα
    (empCovOp_inv_prod_le_four_of_alphaChoice hK hn ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hα
      (by simpa only [alphaChoiceC_def, show (2 : ℝ) / (δ / 3) = 6 / δ by ring] using hcond))

/-- **Verbatim Proposition 3.1** (`\label{prop:excess_risk_bound}`) when `ν ≤ 1 ∨ κ ≤ 1`:
the qualification factor simplifies to `1`, recovering the exact bound with bias `R * α ^ min ν 1`.
-/
theorem capacityFree_excess_risk_bound_exact {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q n : ℕ} {δ α : ℝ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : alphaChoiceC κ * Real.log (6 / δ) ≤ α * √(n : ℝ)) (h_exact : ν ≤ 1 ∨ κ ≤ 1) :
    1 - δ ≤ (sampleMeasure P n).real {ω |
      ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        R * α ^ min ν 1 +
          (diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q / √α) *
            (Real.log (6 / δ) / (n : ℝ) +
              √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) +
              capacityFreeEta σ Q q n δ)} := by
  simpa only [qualFactor_eq_one_of_nu_le_one_or_kappa_le_one hK.kappa_nonneg h_exact, mul_one]
    using capacityFree_excess_risk_bound hK hMom hS hmap hn hδ hα hcond

section Counterexample

/-- **Counterexample to literal Proposition 3.1 when `ν > 1` and `κ > 1`**: on a concrete
one-dimensional RKHS over `Unit` with `k((), ()) = 4` (`κ = 2`), `f_* ≡ 16` lies in `Ω(2, 1)`,
yet for `α = 1`, `δ = 1 / 2`, and `n` sufficiently large, the literal bound with `R * α ^ min ν 1`
holds with probability `0 < 1 - δ`. -/
theorem exists_counterexample_literal_prop_excess_risk_bound :
    ∃ (H X Ω : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H X ℝ)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Ω)
      (π : Measure X) (P : Measure Ω) (_ : IsProbabilityMeasure π)
      (_ : IsProbabilityMeasure P) (covar : Ω → X) (ε : Ω → ℝ) (fStar : X → ℝ)
      (κ σ Q ν R : ℝ) (q n : ℕ) (δ α : ℝ)
      (hK : KernelAssumption H π κ) (_ : MomentCondition P covar ε σ Q q)
      (hS : SourceCondition H π hK fStar ν R),
      1 < ν ∧ 1 < κ ∧ Measure.map covar P = π ∧ 0 < n ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < α ∧ alphaChoiceC κ * Real.log (6 / δ) ≤ α * √(n : ℝ) ∧
        (sampleMeasure P n).real {ω |
          ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
              (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
            R * α ^ min ν 1 +
              (diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q / √α) *
                (Real.log (6 / δ) / (n : ℝ) +
                  √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) +
                  capacityFreeEta σ Q q n δ)} < 1 - δ := by
  let instRKHS : RKHS ℝ ℝ Unit ℝ :=
    { coeCLM :=
        { toFun := fun f _ ↦ 2 * f
          map_add' := fun _ _ ↦ by ext _; simp; ring
          map_smul' := fun _ _ ↦ by ext _; simp [smul_eq_mul]; ring
          cont := continuous_pi fun _ ↦ continuous_const.mul continuous_id }
      coeCLM_injective := fun _ _ h ↦ by have h0 := congr_fun h (); dsimp at h0; linarith }
  let _ : RKHS ℝ ℝ Unit ℝ := instRKHS
  let π : Measure Unit := Measure.dirac (); let fStar : Unit → ℝ := fun _ ↦ 16
  have hfeature (u : Unit) : featureMap ℝ u = 2 := by
    have h1 : ⟪(1 : ℝ), featureMap ℝ u⟫_ℝ = featureMap ℝ u := by simp
    rw [← h1, inner_featureMap]; exact show (2 : ℝ) * 1 = 2 by norm_num
  have hker : RKHS.kernel ℝ () () 1 = 4 := by
    rw [← featureMap_apply (H := ℝ) () (), hfeature ()]; exact show (2 : ℝ) * 2 = 4 by norm_num
  have hK : KernelAssumption ℝ π 2 := (kernelAssumption_iff _ _ _).mpr ⟨by norm_num,
    Filter.Eventually.of_forall fun _ ↦ measurable_of_finite _,
    Filter.Eventually.of_forall fun x ↦ by cases x; rw [hker]; norm_num⟩
  have hMom : MomentCondition π id 0 (1 / 1000) (1 / 1000) 3 :=
    (momentCondition_iff _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num, le_rfl, measurable_id,
      MemLp.zero, by simp, by simp, by simp⟩
  have hL2_const (c : ℝ) (g : Lp ℝ 2 π) (hg : ∀ᵐ x ∂π, g x = c) : ‖g‖ = |c| := by
    have h1 : ∀ᵐ x ∂π, ⟪g x, g x⟫_ℝ = c ^ 2 := hg.mono fun _ hx ↦ by
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hsq : ‖g‖ ^ 2 = |c| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae h1]; simp [π]
    nlinarith [norm_nonneg g, abs_nonneg c]
  have hintegralOp : integralOp ℝ π hK = (4 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ 2 π) := by
    ext1 g; refine Lp.ext (Filter.Eventually.of_forall fun u ↦ ?_)
    have hpt := (MeasureTheory.ae_dirac_iff MeasurableSet.of_discrete).mp (integralOp_ae_eq hK g)
    have hsm := (MeasureTheory.ae_dirac_iff MeasurableSet.of_discrete).mp (Lp.coeFn_smul (4 : ℝ) g)
    cases u; rw [hpt, integral_dirac, hker, smul_apply, ContinuousLinearMap.id_apply, hsm]
    simp [smul_eq_mul]
  have hf_mem2 : MemLp fStar 2 π := memLp_const 16
  have hS : SourceCondition ℝ π hK fStar 2 1 := by
    refine (sourceCondition_iff _ _ _ _).mpr ⟨by norm_num, by norm_num, hf_mem2, ?_⟩
    have hg₀_mem : MemLp (fun _ : Unit ↦ (1 : ℝ)) 2 π := memLp_const 1
    let g₀ : Lp ℝ 2 π := hg₀_mem.toLp (fun _ ↦ (1 : ℝ))
    refine (mem_sourceSet_iff _).mpr ⟨g₀, (hL2_const 1 g₀ hg₀_mem.coeFn_toLp).le.trans_eq
      (by norm_num), ?_⟩
    rw [show integralOp ℝ π hK ^ (2 : ℝ) = ((4 ^ (2 : ℝ) : ℝ)) •
        ContinuousLinearMap.id ℝ (Lp ℝ 2 π) by
      rw [hintegralOp, show (4 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ 2 π) =
        algebraMap ℝ≥0 (Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π) (4 : ℝ≥0) from rfl, CFC.rpow_algebraMap]; rfl]
    refine Lp.ext ?_
    filter_upwards [hf_mem2.coeFn_toLp, Lp.coeFn_smul ((4 : ℝ) ^ (2 : ℝ)) g₀,
      hg₀_mem.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, smul_apply, ContinuousLinearMap.id_apply, hx2, Pi.smul_apply, hx3, smul_eq_mul]
    norm_num [fStar]
  let D : ℝ := diamondConst 2 2 1 (eLpNorm fStar ⊤ π).toReal 3
  have hD_pos : 0 < D := diamondConst_pos 3 (by norm_num)
  have hδ_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let C₁ : ℝ := D * (Real.log (6 / (1 / 2)) + √(Real.log (6 / (1 / 2))) + 1 +
    (1 / 1000) * √(Real.log (6 * fukNagaevC1 3 / (1 / 2))))
  let M : ℝ := max (max (alphaChoiceC 2 * Real.log (6 / (1 / 2))) 1) (C₁ + 1)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (M ^ 2)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) :=
    (one_le_pow₀ ((le_max_right _ _).trans (le_max_left _ _))).trans_lt hn_gt
  have hn_pos : 0 < n := by exact_mod_cast (zero_lt_one.trans hn_gt1)
  have hM_lt_sqrt : M < √(n : ℝ) := (Real.sqrt_sq (zero_le_one.trans
    ((le_max_right _ _).trans (le_max_left _ _)))).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt)
  have hcond : alphaChoiceC 2 * Real.log (6 / (1 / 2)) ≤ 1 * √(n : ℝ) := by
    simpa using ((le_max_left _ 1).trans (le_max_left _ (C₁ + 1))).trans hM_lt_sqrt.le
  have hrhs_lt : 1 * (1 : ℝ) ^ min (2 : ℝ) 1 + (D / √1) * (Real.log (6 / (1 / 2)) / (n : ℝ) +
        √((1 : ℝ) ^ (2 * min (2 : ℝ) 1) * Real.log (6 / (1 / 2)) / (n : ℝ)) +
        capacityFreeEta (1 / 1000) (1 / 1000) 3 n (1 / 2)) < 16 / 5 := by
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans hn_gt1)
    have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have heta_le : capacityFreeEta (1 / 1000) (1 / 1000) 3 n (1 / 2) ≤
        (1 + (1 / 1000) * √(Real.log (6 * fukNagaevC1 3 / (1 / 2)))) / √(n : ℝ) := by
      rw [capacityFreeEta_def]; refine max_le ?_ ?_
      · have h1 : (1 / 1000 : ℝ) / ((1 / 2) * (n : ℝ) ^ (3 - 1)) ≤ (√(n : ℝ))⁻¹ ^ 3 := by
          rw [show (1 / 1000 : ℝ) / ((1 / 2) * (n : ℝ) ^ (3 - 1)) = 1 / (500 * (n : ℝ) ^ 2) by ring,
            inv_pow, ← one_div]
          refine one_div_le_one_div_of_le (pow_pos hsqrt_pos 3) ?_
          have h3 : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
            rw [pow_succ, Real.sq_sqrt (by linarith)]
          nlinarith
        exact ((Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / (3 : ℕ))).trans_eq
          (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (inv_nonneg.mpr hsqrt_pos.le),
            show ((3 : ℕ) : ℝ) * ((1 : ℝ) / (3 : ℕ)) = 1 by norm_num, Real.rpow_one,
            inv_eq_one_div])).trans (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hsqrt_pos.le)
      · rw [Real.sqrt_div (log_six_c1_div_pos (q := 3) hδ_mem).le, mul_div_assoc']
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hsqrt_pos.le
    have hlog_n := div_le_div_of_nonneg_left (Real.log_pos (by norm_num : (1 : ℝ) < 6 / (1 / 2))).le
      hsqrt_pos hsqrt_le_n
    have hsqrt_t : √((1 : ℝ) ^ (2 * min (2 : ℝ) 1) * Real.log (6 / (1 / 2)) / (n : ℝ)) ≤
        √(Real.log (6 / (1 / 2))) / √(n : ℝ) := by
      rw [Real.one_rpow, one_mul, Real.sqrt_div (Real.log_pos (by norm_num)).le]
    have hsum1 : _ ≤ C₁ / D / √(n : ℝ) :=
      (add_le_add (add_le_add hlog_n hsqrt_t) heta_le).trans_eq
        (by dsimp [C₁]; field_simp [hD_pos.ne']; ring)
    have hsum_bound := (mul_le_mul_of_nonneg_left hsum1 hD_pos.le).trans_eq
      (show D * (C₁ / D / √(n : ℝ)) = C₁ / √(n : ℝ) by field_simp [hD_pos.ne'])
    have hC1_lt : C₁ / √(n : ℝ) < 1 :=
      (div_lt_one hsqrt_pos).mpr (by linarith [(le_max_right _ (C₁ + 1)).trans_lt hM_lt_sqrt])
    rw [Real.sqrt_one, div_one]; norm_num at *; linarith
  have hnorm_eq : ∀ ω : Fin n → Unit,
      ‖inclusionOp ℝ π hK (empRidgeSol ℝ (sampleCovars id ω)
          (sampleResponses id fStar 0 ω) 1) - hS.memLp_two.toLp fStar‖ = 16 / 5 := by
    intro ω; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hempCov : empCovOp ℝ (sampleCovars id ω) = (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [empCovOp_apply, empInclusionAdj_apply, smul_apply, ContinuousLinearMap.id_apply]
      simp only [smul_eq_mul, Finset.sum_congr rfl fun i _ ↦
        show f (sampleCovars id ω i) * featureMap ℝ (sampleCovars id ω i) = 4 * f by
          rw [hfeature]; exact show (2 * f) * 2 = 4 * f by ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]
    have hempRhs : empRhs ℝ (sampleCovars id ω) (sampleResponses id fStar 0 ω) = 32 := by
      rw [empRhs_apply]; simp only [sampleResponses_apply, sampleCovars_apply, Pi.zero_apply,
        add_zero, fStar, hfeature, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]; norm_num
    have hempSol : empRidgeSol ℝ (sampleCovars id ω) (sampleResponses id fStar 0 ω) 1 = 32 / 5 := by
      rw [empRidgeSol_def, hempCov, hempRhs,
        show (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ =
          algebraMap ℝ≥0 (ℝ →L[ℝ] ℝ) (5 : ℝ≥0) from by rw [← add_smul]; norm_num; rfl,
        CFC.rpow_algebraMap]
      change (5 : ℝ) ^ (-1 : ℝ) * 32 = 32 / 5; norm_num
    rw [hempSol]; refine (hL2_const (-16 / 5) _ ?_).trans (by norm_num)
    filter_upwards [Lp.coeFn_sub (inclusionOp ℝ π hK (32 / 5)) (hS.memLp_two.toLp fStar),
      inclusionOp_ae_eq hK (32 / 5), hS.memLp_two.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; exact show (2 : ℝ) * (32 / 5) - 16 = -16 / 5 by norm_num
  refine ⟨ℝ, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    instRKHS, inferInstance, inferInstance, π, π, inferInstance, inferInstance, id, 0,
    fStar, 2, 1 / 1000, 1 / 1000, 2, 1, 3, n, 1 / 2, 1, hK, hMom, hS, by norm_num, by norm_num,
    by simp, hn_pos, by norm_num, by norm_num, hcond, ?_⟩
  rw [show {ω : Fin n → Unit | _ ≤ _} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hnorm_eq ω]; exact hrhs_lt, measureReal_empty]
  norm_num

end Counterexample

end PropExcessRiskBound

/-! ### 4. Corollary 3.2 and Remark 3.3 (Subgaussian Confidence Regime) -/

section SubgaussianRegime

/-- **Subgaussian confidence regime excess risk bound** (Corollary 3.2,
`\label{cor:low_confidence}`): for `δ ∈ D₁(n, q)` and regularization
`α₁(n, δ) = c̃₂ (log(6 c₁ / δ) / n)^{1 / (2 min{ν, 1} + 1)}` satisfying `α₁(n, δ) ≤ κ²`, the
empirical ridge estimator attains the minimax-optimal capacity-free rate
`(log(6 c₁ / δ) / n)^{min{ν, 1} / (2 min{ν, 1} + 1)}` with probability at least `1 - δ`. -/
theorem subgaussian_regime_excess_risk_bound {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q : ℕ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π) :
    ∃ c1_tilde > 0, ∃ c2_tilde > 0, ∀ (n : ℕ) (δ : ℝ), 0 < n →
      δ ∈ subgaussianRegime σ Q q n →
      c2_tilde * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^ (1 / (2 * min ν 1 + 1)) ≤
        κ ^ 2 →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω)
            (c2_tilde * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^
              (1 / (2 * min ν 1 + 1)))) -
          hS.memLp_two.toLp fStar‖ ≤
          c1_tilde * R *
            (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^ (min ν 1 / (2 * min ν 1 + 1))} := by
  rcases hK.kappa_nonneg.eq_or_lt with hκ0 | hκ_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n δ hn hδ hα_le ↦ ?_⟩
    have := Real.rpow_pos_of_pos (div_pos (log_six_c1_div_pos (q := q)
      ((mem_subgaussianRegime_iff ..).mp hδ).1) (Nat.cast_pos.mpr hn)) (1 / (2 * min ν 1 + 1))
    rw [← hκ0, zero_pow two_ne_zero, one_mul] at hα_le; linarith
  · let m : ℝ := min ν 1; have hm_ge : (1 / 2 : ℝ) ≤ m := le_min hS.nu_ge_half (by norm_num)
    have h2mp1_pos : 0 < 2 * m + 1 := by linarith
    let D : ℝ := diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q
    let c_3 : ℝ := 3 * D * max (κ ^ (2 * m)) σ
    have hc3_pos : 0 < c_3 := mul_pos (mul_pos (by norm_num) (diamondConst_pos q hκ_pos))
      (lt_of_lt_of_le hMom.sigma_pos (le_max_right _ _))
    let c_4 : ℝ := (c_3 / (R * qualFactor κ ν)) ^ (1 / (m + 1 / 2))
    have hc4_pos : 0 < c_4 :=
      Real.rpow_pos_of_pos (div_pos hc3_pos (mul_pos hS.R_pos (qualFactor_pos κ ν))) _
    let c2_tilde : ℝ := max (max 1 (κ ^ 2)) (max (4 * √2 * κ ^ 2) c_4)
    have hc2_ge1 : 1 ≤ c2_tilde := (le_max_left _ _).trans (le_max_left _ _)
    have hc2_pos : 0 < c2_tilde := zero_lt_one.trans_le hc2_ge1
    let c1_tilde : ℝ := 2 * qualFactor κ ν * c2_tilde ^ m
    refine ⟨c1_tilde, mul_pos (mul_pos zero_lt_two (qualFactor_pos κ ν))
      (Real.rpow_pos_of_pos hc2_pos _), c2_tilde, hc2_pos, fun n δ hn hδ hα_le ↦ ?_⟩
    rcases (mem_subgaussianRegime_iff ..).mp hδ with ⟨hδ_mem, heta_eq⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let x : ℝ := Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ); let y : ℝ := Real.log (6 / δ) / (n : ℝ)
    have hx_pos : 0 < x := div_pos (log_six_c1_div_pos (q := q) hδ_mem) hn_pos
    have hy_pos : 0 < y :=
      div_pos (Real.log_pos (by rw [one_lt_div hδ_mem.1]; linarith [hδ_mem.2])) hn_pos
    have hy_le_x : y ≤ x :=
      div_le_div_of_nonneg_right (log_six_div_le_log_six_c1_div hδ_mem) hn_pos.le
    let α₁ : ℝ := c2_tilde * x ^ (1 / (2 * m + 1)); have hα₁_pos : 0 < α₁ := by positivity
    have hx_le1 : x ≤ 1 := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) (le_of_mul_le_mul_left
        (hα_le.trans (((le_max_right _ _).trans (le_max_left _ _)).trans_eq (mul_one _).symm))
        hc2_pos) h2mp1_pos.le
      rwa [← Real.rpow_mul hx_pos.le, one_div_mul_cancel h2mp1_pos.ne', Real.rpow_one,
        Real.one_rpow] at hpow
    have h_hoeff_cond : 4 * √2 * κ ^ 2 * √(Real.log (2 / (δ / 3)) / (n : ℝ)) ≤ α₁ := by
      rw [show (2 : ℝ) / (δ / 3) = 6 / δ by ring]
      exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        ((Real.sqrt_le_sqrt hy_le_x).trans ((Real.sqrt_eq_rpow x).trans_le
          (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1
            (one_div_le_one_div_of_le (by positivity) (by linarith)))))
        (Real.sqrt_nonneg _) hc2_pos.le
    have hinv_four : 1 - δ / 3 ≤ (sampleMeasure π n).real
        {xs | ‖((empCovOp H xs + α₁ • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
            (covOp H π hK + α₁ • ContinuousLinearMap.id ℝ H)‖ ≤ 4} :=
      (empCovOp_inv_prod_le_two_of_hoeffding hK hn ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
        hα₁_pos h_hoeff_cond).trans (measureReal_mono fun _ hxs ↦ (show ‖_‖ ≤ 2 from hxs).trans
        (by norm_num))
    refine (capacityFree_excess_risk_bound_of_inv_prod hK hMom hS hmap hn hδ_mem hα₁_pos
      hinv_four).trans (measureReal_mono fun ω hω ↦ ?_)
    have hx_le_αm : x ≤ α₁ ^ (2 * m) := by
      have h1 : x ^ (1 / (2 * m)) ≤ α₁ := (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1
        (one_div_le_one_div_of_le (by linarith) (by linarith))).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) hc2_ge1)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) h1 (by linarith : 0 ≤ 2 * m)
      rwa [← Real.rpow_mul hx_pos.le, one_div_mul_cancel (by linarith : 2 * m ≠ 0),
        Real.rpow_one] at h2
    have hterm2 : √(α₁ ^ (2 * m) * y) ≤ κ ^ (2 * m) * √x :=
      sqrt_rpow_mul_le_of_le_sq hκ_pos.le hα₁_pos hα_le (by linarith) hy_pos.le hy_le_x
    have hterm1 : y ≤ κ ^ (2 * m) * √x := by
      rw [← Real.sqrt_sq hy_pos.le, sq]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hy_le_x.trans hx_le_αm)
        hy_pos.le)).trans hterm2
    have hvar_sum : y + √(α₁ ^ (2 * m) * y) + capacityFreeEta σ Q q n δ ≤
        3 * max (κ ^ (2 * m)) σ * √x := by
      rw [heta_eq]; linarith [mul_le_mul_of_nonneg_right (le_max_left (κ ^ (2 * m)) σ)
        (Real.sqrt_nonneg x), mul_le_mul_of_nonneg_right (le_max_right (κ ^ (2 * m)) σ)
        (Real.sqrt_nonneg x)]
    have hvar_le : (D / √α₁) * (y + √(α₁ ^ (2 * m) * y) + capacityFreeEta σ Q q n δ) ≤
        R * qualFactor κ ν * α₁ ^ m := by
      have h1 : (D / √α₁) * (y + √(α₁ ^ (2 * m) * y) + capacityFreeEta σ Q q n δ) ≤
          c_3 * √x / √α₁ :=
        (mul_le_mul_of_nonneg_left hvar_sum
          (div_nonneg (diamondConst_pos q hκ_pos).le (Real.sqrt_nonneg _))).trans_eq
          (by dsimp [c_3, D]; ring)
      have hpow_ge := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _) : c_4 ≤ c2_tilde)
        (Real.rpow_nonneg hx_pos.le (1 / (2 * m + 1)))) (by linarith : 0 ≤ m + 1 / 2)
      rw [Real.mul_rpow hc4_pos.le (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_mul (div_pos hc3_pos (mul_pos hS.R_pos (qualFactor_pos κ ν))).le,
        ← Real.rpow_mul hx_pos.le, one_div_mul_cancel (by linarith : m + 1 / 2 ≠ 0),
        show 1 / (2 * m + 1) * (m + 1 / 2) = 1 / 2 by field_simp [h2mp1_pos.ne'], Real.rpow_one,
        ← Real.sqrt_eq_rpow x, Real.rpow_add hα₁_pos, ← Real.sqrt_eq_rpow α₁] at hpow_ge
      have h2 := mul_le_mul_of_nonneg_left hpow_ge (mul_pos hS.R_pos (qualFactor_pos κ ν)).le
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hS.R_pos (qualFactor_pos κ ν)).ne',
        ← mul_assoc] at h2
      exact h1.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hα₁_pos)).mpr h2)
    have heq : 2 * (R * qualFactor κ ν * α₁ ^ m) = c1_tilde * R * x ^ (m / (2 * m + 1)) := by
      dsimp [α₁, c1_tilde]; rw [Real.mul_rpow hc2_pos.le (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_mul hx_pos.le, show 1 / (2 * m + 1) * m = m / (2 * m + 1) by ring]; ring
    change ‖_‖ ≤ c1_tilde * R * x ^ (m / (2 * m + 1))
    have hω' : ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
        (sampleResponses covar fStar ε ω) α₁) - hS.memLp_two.toLp fStar‖ ≤
      R * qualFactor κ ν * α₁ ^ m +
        (D / √α₁) * (y + √(α₁ ^ (2 * m) * y) + capacityFreeEta σ Q q n δ) := by
      dsimp only [m, D, y]; rw [← mul_div_assoc]; exact hω
    linarith

/-- **Subgaussian-regime convergence rates** (Remark 3.3, `content.tex:842–868`): for every fixed
confidence parameter `δ ∈ (0, 1)`, there exists an explicit sample-size threshold `n₀` such that
for all `n ≥ n₀`, the subgaussian-regime minimax convergence rate holds with probability at least
`1 - δ`. -/
theorem subgaussian_regime_convergence_rate {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q : ℕ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π) :
    ∃ c1_tilde > 0, ∃ c2_tilde > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω)
            (c2_tilde * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^
              (1 / (2 * min ν 1 + 1)))) -
          hS.memLp_two.toLp fStar‖ ≤
          c1_tilde * R *
            (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^ (min ν 1 / (2 * min ν 1 + 1))} := by
  rcases hK.kappa_nonneg.eq_or_lt with hκ0 | hκ_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun δ hδ ↦ ⟨1, fun n _ _ ↦ ?_⟩⟩
    have hinc0 : inclusionOp H π hK = 0 :=
      norm_le_zero_iff.mp (by simpa [← hκ0] using norm_inclusionOp_le hK)
    have hint0 : integralOp H π hK = 0 :=
      norm_le_zero_iff.mp (by simpa [← hκ0] using norm_integralOp_le hK)
    have hf0 : hS.memLp_two.toLp fStar = 0 := by
      obtain ⟨_, _, hg_eq⟩ := (mem_sourceSet_iff hK).mp
        ((sourceCondition_iff hK fStar ν R).mp hS).2.2.2
      rw [hg_eq, hint0, ← CFC.rpow_eq_pow, CFC.zero_rpow (by linarith [hS.nu_ge_half]), zero_apply]
    have huniv : {ω : Fin n → Ω | ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) (1 * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^
            (1 / (2 * min ν 1 + 1)))) - hS.memLp_two.toLp fStar‖ ≤
          1 * R * (Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ^
            (min ν 1 / (2 * min ν 1 + 1))} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hinc0, zero_apply, hf0,
        sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one hS.R_pos.le) (Real.rpow_nonneg (div_nonneg
        (log_six_c1_div_pos (q := q) hδ).le (Nat.cast_nonneg n)) _)
    rw [huniv, probReal_univ]; linarith [hδ.1]
  · obtain ⟨c1_tilde, hc1_pos, c2_tilde, hc2_pos, hcor⟩ :=
      subgaussian_regime_excess_risk_bound hK hMom hS hmap
    refine ⟨c1_tilde, hc1_pos, c2_tilde, hc2_pos, fun δ hδ ↦ ?_⟩
    have h2mp1_pos : 0 < 2 * min ν 1 + 1 := by
      linarith [le_min hS.nu_ge_half (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (effectiveSampleSize σ Q q δ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge
      ((c2_tilde / κ ^ 2) ^ (2 * min ν 1 + 1) * Real.log (6 * fukNagaevC1 q / δ))
    refine ⟨max 1 (max n₁ n₂), fun n hn_ge hn_pos ↦ ?_⟩
    have hmem_D1 : δ ∈ subgaussianRegime σ Q q n :=
      (mem_subgaussianRegime_iff_ge_effectiveSampleSize hMom.sigma_pos hMom.Q_pos
        hMom.three_le_q hn_pos hδ).mpr (hn₁.trans (by exact_mod_cast
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge))))
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdiv_le : Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ) ≤
        (κ ^ 2 / c2_tilde) ^ (2 * min ν 1 + 1) := by
      have hratio_pos : 0 < c2_tilde / κ ^ 2 := div_pos hc2_pos (sq_pos_of_pos hκ_pos)
      rw [div_le_iff₀ hn_rpos, show (κ ^ 2 / c2_tilde) ^ (2 * min ν 1 + 1) =
        ((c2_tilde / κ ^ 2) ^ (2 * min ν 1 + 1))⁻¹ by rw [← Real.inv_rpow hratio_pos.le, inv_div],
        ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hratio_pos _)]
      exact (hn₂.trans (by exact_mod_cast (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hn_ge)))).trans_eq' (mul_comm _ _)
    have hpow := Real.rpow_le_rpow (div_pos (log_six_c1_div_pos (q := q) hδ) hn_rpos).le hdiv_le
      (div_nonneg zero_le_one h2mp1_pos.le)
    rw [← Real.rpow_mul (div_pos (sq_pos_of_pos hκ_pos) hc2_pos).le,
      mul_one_div_cancel h2mp1_pos.ne', Real.rpow_one] at hpow
    exact hcor n δ hn_pos hmem_D1 ((mul_le_mul_of_nonneg_left hpow hc2_pos.le).trans_eq
      (mul_div_cancel₀ _ hc2_pos.ne'))

end SubgaussianRegime

/-! ### 5. Appendix B: Polynomial Confidence Regime (Corollary B.1) -/

section PolynomialRegime

/-- Regularization schedule `α₂(n, δ)` for the polynomial confidence regime
(`\label{cor:high_confidence}`, `appendix.tex:897–898`). -/
noncomputable def polynomialRegimeAlpha (κ ν : ℝ) (q n : ℕ) (δ : ℝ) : ℝ :=
  max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))))
    (max (Real.log (6 / δ) / √(n : ℝ)) (κ ^ 2))

/-- Definitional formula for `polynomialRegimeAlpha`. -/
theorem polynomialRegimeAlpha_def (κ ν : ℝ) (q n : ℕ) (δ : ℝ) :
    polynomialRegimeAlpha κ ν q n δ =
      max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))))
        (max (Real.log (6 / δ) / √(n : ℝ)) (κ ^ 2)) := by rfl

private lemma poly_term1_le {n : ℕ} {δ ν α : ℝ} (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hν : (1 / 2 : ℝ) ≤ ν) (hα : 0 < α) (hα_log : Real.log (6 / δ) / √(n : ℝ) ≤ α) :
    (1 / √α) * (Real.log (6 / δ) / (n : ℝ)) ≤ α ^ min ν 1 := by
  let m : ℝ := min ν 1; have hm_ge : (1 / 2 : ℝ) ≤ m := le_min hν (by norm_num)
  have hm_le : m ≤ 1 := min_le_right _ _; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ge1 := one_le_log_six_div hδ
  have hprod_ge : 1 ≤ Real.log (6 / δ) ^ (m - 1 / 2) * (n : ℝ) ^ (1 - (m + 1 / 2) / 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlog_ge1 (by linarith))
      (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
  have hlog_eq : Real.log (6 / δ) * Real.log (6 / δ) ^ (m - 1 / 2) =
      Real.log (6 / δ) ^ (m + 1 / 2) := by
    conv_lhs => lhs; rw [← Real.rpow_one (Real.log (6 / δ))]
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hn_eq : (n : ℝ) ^ (1 - (m + 1 / 2) / 2) / (n : ℝ) = ((n : ℝ) ^ (1 / 2 * (m + 1 / 2)))⁻¹ := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; ring
  have heq : (Real.log (6 / δ) / √(n : ℝ)) ^ (m + 1 / 2) = (Real.log (6 / δ) / (n : ℝ)) *
      (Real.log (6 / δ) ^ (m - 1 / 2) * (n : ℝ) ^ (1 - (m + 1 / 2) / 2)) := by
    rw [Real.div_rpow (by linarith) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, ← hlog_eq, ← hn_eq]; ring
  have hrpow := Real.rpow_le_rpow (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hα_log
    (by linarith : 0 ≤ m + 1 / 2)
  have hle : Real.log (6 / δ) / (n : ℝ) ≤ √α * α ^ m :=
    ((le_mul_of_one_le_right (div_nonneg (by linarith) hn_pos.le) hprod_ge).trans_eq
      heq.symm).trans (hrpow.trans_eq (by rw [Real.rpow_add hα, Real.sqrt_eq_rpow, mul_comm]))
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hα)]; linarith

private lemma poly_eta_and_inv_le {σ Q : ℝ} {q n : ℕ} {δ ν α : ℝ} (hQ : 0 < Q) (hq : 3 ≤ q)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hν : (1 / 2 : ℝ) ≤ ν) (hα : 0 < α)
    (hδ_poly : δ ∈ polynomialRegime σ Q q n)
    (hα_poly : (1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))) ≤ α) :
    (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) / √α ≤ α ^ min ν 1 ∧
      (1 / √α) * capacityFreeEta σ Q q n δ ≤ Q ^ ((1 : ℝ) / (q : ℝ)) * α ^ min ν 1 ∧
      σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ≤
        Q ^ ((1 : ℝ) / (q : ℝ)) * (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) := by
  let m : ℝ := min ν 1; have hm_ge : (1 / 2 : ℝ) ≤ m := le_min hν (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hδ1 := hδ.1; have hinv_nn : 0 ≤ 1 / (δ * (n : ℝ) ^ (q - 1)) := by positivity
  have hinv_div : (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) / √α ≤ α ^ m := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hinv_nn _) hα_poly
      (by linarith : 0 ≤ m + 1 / 2)
    rw [← Real.rpow_mul hinv_nn, show 2 / ((q : ℝ) * (2 * m + 1)) * (m + 1 / 2) = (1 : ℝ) / (q : ℝ)
        by field_simp [hq_pos.ne', (by linarith : 2 * m + 1 ≠ 0)],
      Real.rpow_add hα, ← Real.sqrt_eq_rpow, mul_comm, mul_comm ((n : ℝ) ^ (q - 1)) δ] at hpow
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hα)).mpr hpow
  have hne : capacityFreeEta σ Q q n δ ≠ σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) :=
    fun h ↦ ((mem_polynomialRegime_iff ..).mp hδ_poly).2
      ((mem_subgaussianRegime_iff ..).mpr ⟨hδ, h⟩)
  rw [capacityFreeEta_def] at hne ⊢
  have hlt : σ * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) <
      (Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) := by
    by_contra hle; push Not at hle; exact hne (max_eq_right hle)
  have hmul_eq : (Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) =
      Q ^ ((1 : ℝ) / (q : ℝ)) * (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) := by
    rw [show Q / (δ * (n : ℝ) ^ (q - 1)) = Q * (1 / (δ * (n : ℝ) ^ (q - 1))) by ring,
      Real.mul_rpow hQ.le hinv_nn]
  refine ⟨hinv_div, ?_, hlt.le.trans_eq hmul_eq⟩
  rw [(max_eq_left hlt.le).trans hmul_eq]
  exact (mul_le_mul_of_nonneg_left hinv_div (Real.rpow_nonneg hQ.le _)).trans_eq' (by ring)

/-- **Polynomial confidence regime excess risk bound** (Corollary B.1,
`\label{cor:high_confidence}`): for every `δ ∈ D₂(n, q)` (which is nonempty for all `n > 0` and
`q ≥ 3`), with `α₂(n, δ) := polynomialRegimeAlpha κ ν q n δ`, the empirical ridge estimator
satisfies `‖I_π f̂_{α₂} - f_*‖_{L²(π)} ≤ c * α₂(n, δ)^{min{ν, 1}}` with probability at least
`1 - δ`. -/
theorem polynomial_regime_excess_risk_bound {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q : ℕ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π) :
    ∃ c > 0, ∀ (n : ℕ) (δ : ℝ), 0 < n → δ ∈ polynomialRegime σ Q q n →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω) (polynomialRegimeAlpha κ ν q n δ)) -
          hS.memLp_two.toLp fStar‖ ≤
          c * (polynomialRegimeAlpha κ ν q n δ) ^ min ν 1} := by
  let D : ℝ := max (diamondConstTilde κ ν R (eLpNorm fStar ⊤ π).toReal)
    (κ * max ((6 * fukNagaevC1 q) ^ ((1 : ℝ) / (q : ℝ))) (1 / √(fukNagaevC2 q)))
  have hD_nn : 0 ≤ D :=
    (diamondConstTilde_nonneg hK.kappa_nonneg hS.R_pos.le).trans (le_max_left _ _)
  let c : ℝ := R * qualFactor κ ν + D * (2 + Q ^ ((1 : ℝ) / (q : ℝ)))
  refine ⟨c, add_pos_of_pos_of_nonneg (mul_pos hS.R_pos (qualFactor_pos κ ν))
    (mul_nonneg hD_nn (add_nonneg zero_le_two (Real.rpow_nonneg hMom.Q_pos.le _))),
    fun n δ hn hδ_poly ↦ ?_⟩
  have hδ_mem := (mem_polynomialRegime_iff σ Q q n δ).mp hδ_poly |>.1
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
  let α : ℝ := polynomialRegimeAlpha κ ν q n δ
  have hκ2_le_α : κ ^ 2 ≤ α := (le_max_right _ _).trans (le_max_right _ _)
  have hlog_ge1 := one_le_log_six_div hδ_mem
  have hα_log : Real.log (6 / δ) / √(n : ℝ) ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have hα_pos : 0 < α :=
    (div_pos (by linarith) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).trans_le hα_log
  have hres := excess_risk_of_good_event_var_bound hK hMom hS hmap hn hδ_mem hδ2
    (by linarith [hδ_mem.1]) (δ_A := 0) (by linarith) hα_pos (C_var := 1 / √α)
    (one_div_nonneg.mpr (Real.sqrt_nonneg α))
    (by rw [probReal_univ]; linarith) (A := Set.univ) (fun ω _ ↦ ?_)
  · rw [show (1 / √α) * D = D / √α by ring] at hres
    refine hres.trans (measureReal_mono fun ω hω ↦ ?_)
    let m : ℝ := min ν 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hterm1 := poly_term1_le hn hδ_mem hS.nu_ge_half hα_pos hα_log
    have hterm2 : (1 / √α) * √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) ≤ α ^ m := by
      have hlog_div_le : Real.log (6 / δ) / ((n : ℝ) * α) ≤ 1 := by
        have h1 := ((le_of_eq (by rw [div_div, Real.mul_self_sqrt hn_pos.le])).trans
          (div_le_div_of_nonneg_right hα_log (Real.sqrt_nonneg _))).trans
          (div_le_self hα_pos.le (by rw [Real.one_le_sqrt]; exact_mod_cast hn))
        exact (div_le_one (mul_pos hn_pos hα_pos)).mpr (by linarith [(div_le_iff₀ hn_pos).mp h1])
      rw [← show (α ^ m) ^ 2 = α ^ (2 * m) by rw [← Real.rpow_two, ← Real.rpow_mul hα_pos.le,
        mul_comm], mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Real.rpow_nonneg hα_pos.le _),
        show (1 / √α) * (α ^ m * √(Real.log (6 / δ) / (n : ℝ))) =
          α ^ m * (√(Real.log (6 / δ) / (n : ℝ)) / √α) by ring,
        ← Real.sqrt_div (div_nonneg (by linarith) hn_pos.le) α, div_div]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hα_pos.le _) (Real.sqrt_le_one.mpr hlog_div_le)
    have hterm3 := (poly_eta_and_inv_le hMom.Q_pos hMom.three_le_q hδ_mem hS.nu_ge_half hα_pos
      hδ_poly (le_max_left _ _)).2.1
    have h1 : (1 / √α) * (Real.log (6 / δ) / (n : ℝ) +
          √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) ≤
        (2 + Q ^ ((1 : ℝ) / (q : ℝ))) * α ^ m := by rw [mul_add, mul_add]; linarith
    have hbr : (D / √α) * (Real.log (6 / δ) / (n : ℝ) +
          √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) ≤
        D * (2 + Q ^ ((1 : ℝ) / (q : ℝ))) * α ^ m := by
      rw [show D / √α = D * (1 / √α) by ring, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 hD_nn).trans_eq (by ring)
    have hω' : ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        R * qualFactor κ ν * α ^ m + (D / √α) * (Real.log (6 / δ) / (n : ℝ) +
          √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) := by
      simpa [m, D, α] using hω
    have htot : R * qualFactor κ ν * α ^ m + D * (2 + Q ^ ((1 : ℝ) / (q : ℝ))) * α ^ m =
        c * α ^ m := by dsimp [c]; ring
    change ‖_‖ ≤ c * α ^ m
    exact hω'.trans ((add_le_add_right hbr _).trans_eq htot)
  · let xs := sampleCovars covar ω; let ys := sampleResponses covar fStar ε ω
    let fα := popRidgeSol H π hK (hS.memLp_two.toLp fStar) α
    have hdecomp := empRidgeSol_sub_popRidgeSol_eq hK hS.memLp_two xs ys (fun i ↦ ε (ω i)) hα_pos
      (fun i ↦ (sampleResponses_apply covar fStar ε ω i).trans
        (by dsimp [xs]; rw [sampleCovars_apply]))
    dsimp only at hdecomp; simp only [xs, sampleCovars_apply] at hdecomp
    have hinv := norm_rpow_neg_add_smul_id_le (empCovOp_nonneg H xs) hα_pos zero_le_one
    rw [Real.rpow_neg_one] at hinv
    have hκ_div : κ / α ≤ 1 / √α := by
      have hκ_le_sqrt := (Real.sqrt_sq hK.kappa_nonneg).symm.trans_le (Real.sqrt_le_sqrt hκ2_le_α)
      rw [div_le_div_iff₀ hα_pos (Real.sqrt_pos.mpr hα_pos), one_mul]
      exact (mul_le_mul_of_nonneg_right hκ_le_sqrt (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hα_pos.le)
    have hnorm : ‖inclusionOp H π hK (empRidgeSol H xs ys α - fα)‖ ≤ κ * (α⁻¹ *
        ‖empInclusionAdj H xs fStar - empCovOp H xs fα -
          (((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα) +
          (n : ℝ)⁻¹ • ∑ i : Fin n, (ε (ω i)) • featureMap H (covar (ω i))‖) := by
      refine (norm_inclusionOp_apply_le hK _).trans (mul_le_mul_of_nonneg_left ?_ hK.kappa_nonneg)
      rw [hdecomp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
    exact (hnorm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (inv_nonneg.mpr hα_pos.le)) hK.kappa_nonneg)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hκ_div (by positivity)))

/-- **Sharpened small-`α` polynomial-regime bound** (`appendix.tex:965–978`): when `α ≤ κ²` for
`α = c₁₁ max {(1 / (δ n^{q-1}))^{2 / (q (2 min{ν, 1} + 1))}, log(6 / δ) / √n}`, Proposition 3.1
yields `‖I_π f̂_α - f_*‖_{L²(π)} ≤ c * α^{min{ν, 1}}` with probability at least `1 - δ`. -/
theorem polynomial_regime_excess_risk_bound_small_alpha {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {π : Measure X} {P : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P] {covar : Ω → X} {ε : Ω → ℝ}
    {fStar : X → ℝ} {κ σ Q ν R : ℝ} {q : ℕ}
    (hK : KernelAssumption H π κ) (hMom : MomentCondition P covar ε σ Q q)
    (hS : SourceCondition H π hK fStar ν R) (hmap : Measure.map covar P = π) :
    ∃ c > 0, ∃ c11 > 0, ∀ (n : ℕ) (δ : ℝ), 0 < n → δ ∈ polynomialRegime σ Q q n →
      let α := c11 * max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))))
        (Real.log (6 / δ) / √(n : ℝ))
      α ≤ κ ^ 2 →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
          c * α ^ min ν 1} := by
  let m : ℝ := min ν 1; have hm_ge : (1 / 2 : ℝ) ≤ m := le_min hS.nu_ge_half (by norm_num)
  let D : ℝ := diamondConst κ ν R (eLpNorm fStar ⊤ π).toReal q
  have hD_nn : 0 ≤ D := diamondConst_nonneg q hK.kappa_nonneg hS.R_pos.le
  let c_mid : ℝ := κ ^ (2 * m) * Q ^ ((1 : ℝ) / (q : ℝ)) / σ
  have hc_mid_nn : 0 ≤ c_mid := div_nonneg (mul_nonneg (Real.rpow_nonneg hK.kappa_nonneg _)
    (Real.rpow_nonneg hMom.Q_pos.le _)) hMom.sigma_pos.le
  let c : ℝ := R * qualFactor κ ν + D * (1 + Q ^ ((1 : ℝ) / (q : ℝ)) + c_mid)
  let c11 : ℝ := max 1 (alphaChoiceC κ)
  have hc11_ge1 : 1 ≤ c11 := le_max_left _ _
  have hc11_pos : 0 < c11 := zero_lt_one.trans_le hc11_ge1
  refine ⟨c, add_pos_of_pos_of_nonneg (mul_pos hS.R_pos (qualFactor_pos κ ν)) (mul_nonneg hD_nn
    (by linarith [Real.rpow_nonneg hMom.Q_pos.le ((1 : ℝ) / (q : ℝ))])), c11, hc11_pos,
    fun n δ hn hδ_poly ↦ ?_⟩
  dsimp only; intro hα_le
  let α : ℝ := c11 * max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))))
    (Real.log (6 / δ) / √(n : ℝ))
  have hδ_mem := (mem_polynomialRegime_iff σ Q q n δ).mp hδ_poly |>.1
  have hlog_ge1 := one_le_log_six_div hδ_mem
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hmax_pos : 0 < max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ (2 / ((q : ℝ) * (2 * min ν 1 + 1))))
      (Real.log (6 / δ) / √(n : ℝ)) :=
    lt_of_lt_of_le (div_pos (by linarith) hsqrt_n_pos) (le_max_right _ _)
  have hα_pos : 0 < α := mul_pos hc11_pos hmax_pos
  have hcond : alphaChoiceC κ * Real.log (6 / δ) ≤ α * √(n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (div_nonneg (by linarith) hsqrt_n_pos.le) hc11_pos.le :
      alphaChoiceC κ * (Real.log (6 / δ) / √(n : ℝ)) ≤ α) hsqrt_n_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hsqrt_n_pos.ne'] at h2
  have hterm1 := poly_term1_le hn hδ_mem hS.nu_ge_half hα_pos
    ((le_max_right _ _).trans (le_mul_of_one_le_left hmax_pos.le hc11_ge1))
  obtain ⟨hinv_le, hterm3, heta_ub⟩ := poly_eta_and_inv_le hMom.Q_pos hMom.three_le_q hδ_mem
    hS.nu_ge_half hα_pos hδ_poly ((le_max_left _ _).trans (le_mul_of_one_le_left hmax_pos.le
      hc11_ge1))
  have hterm2 : (1 / √α) * √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) ≤ c_mid * α ^ m := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_mid : √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) ≤
        κ ^ (2 * m) * √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) := by
      rw [mul_div_assoc]
      exact sqrt_rpow_mul_le_of_le_sq hK.kappa_nonneg hα_pos hα_le (by linarith)
        (div_nonneg (by linarith) hn_pos.le)
        (div_le_div_of_nonneg_right (log_six_div_le_log_six_c1_div hδ_mem) hn_pos.le)
    have hsqrt_eta : √(Real.log (6 * fukNagaevC1 q / δ) / (n : ℝ)) ≤
        (Q ^ ((1 : ℝ) / (q : ℝ)) / σ) * (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) :=
      ((div_le_div_of_nonneg_right heta_ub hMom.sigma_pos.le).trans_eq'
        (by rw [mul_div_cancel_left₀ _ hMom.sigma_pos.ne'])).trans_eq (by ring)
    have hcomb : √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) ≤
        c_mid * (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) :=
      hsqrt_mid.trans ((mul_le_mul_of_nonneg_left hsqrt_eta
        (Real.rpow_nonneg hK.kappa_nonneg _)).trans_eq (by dsimp [c_mid]; ring))
    exact (mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.mpr (Real.sqrt_nonneg _))).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hinv_le hc_mid_nn))
  have h1 : (1 / √α) * (Real.log (6 / δ) / (n : ℝ) +
        √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) ≤
      (1 + Q ^ ((1 : ℝ) / (q : ℝ)) + c_mid) * α ^ m := by rw [mul_add, mul_add]; linarith
  have hbr : (D / √α) * (Real.log (6 / δ) / (n : ℝ) +
        √(α ^ (2 * m) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) ≤
      D * (1 + Q ^ ((1 : ℝ) / (q : ℝ)) + c_mid) * α ^ m := by
    rw [show D / √α = D * (1 / √α) by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hD_nn).trans_eq (by ring)
  have htot : R * qualFactor κ ν * α ^ min ν 1 + (D / √α) * (Real.log (6 / δ) / (n : ℝ) +
        √(α ^ (2 * min ν 1) * Real.log (6 / δ) / (n : ℝ)) + capacityFreeEta σ Q q n δ) ≤
      c * α ^ min ν 1 := by
    change R * qualFactor κ ν * α ^ m + _ ≤ (R * qualFactor κ ν + _) * α ^ m; linarith
  exact (capacityFree_excess_risk_bound hK hMom hS hmap hn hδ_mem hα_pos hcond).trans
    (measureReal_mono fun _ hω ↦ hω.trans htot)

end PolynomialRegime

end Papers.arxiv_2505_14214
end
