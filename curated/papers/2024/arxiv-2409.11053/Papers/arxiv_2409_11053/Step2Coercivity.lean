module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.EmpiricalProcess

/-!
# Functional Adaptive Huber Linear Regression: Massart Tail & Combined Step 2 Coercivity

Formalizes the Massart exponential tail bound (`flr_step2_emp_proc_massart`) for the truncated
empirical process over the $(\Gamma + \lambda I)^{1/2}$-ball (`manuscript.tex:292-302`) and the
combined Step 1 + Step 2 empirical coercivity lower bounds (`flr_step2_empirical_coercivity`,
`flr_step2_coercivity_of_opNorm_le`) (`manuscript.tex:255-302`).

## Main declarations

* `Papers.arxiv_2409_11053.flrStep2MassartEps`,
  `Papers.arxiv_2409_11053.flrStep2MassartEps_def`,
  `Papers.arxiv_2409_11053.flrStep2MassartEps_pos`,
  `Papers.arxiv_2409_11053.flrStep2MassartEps_le_one`.
* `Papers.arxiv_2409_11053.flr_step2_emp_proc_massart`.
* `Papers.arxiv_2409_11053.flr_step2_coercivity_of_opNorm_le`,
  `Papers.arxiv_2409_11053.flr_step2_empirical_coercivity`.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 255–302 (Step 2 empirical coercivity lower bound and exponential-tail contraction).
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Massart exponential tail bound for the truncated empirical process -/

section MassartStep2

/-- Explicit positive smallness threshold for the Step 2 Massart empirical-process bound. -/
@[expose] noncomputable def flrStep2MassartEps (C_A opNormΓ : ℝ) : ℝ :=
  ((27 / 4096 : ℝ) / (2 * (max C_A 1) ^ 10 *
    (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1))) ^ 2

/-- Definitional formula for `flrStep2MassartEps`. -/
theorem flrStep2MassartEps_def (C_A opNormΓ : ℝ) :
    flrStep2MassartEps C_A opNormΓ =
      ((27 / 4096 : ℝ) / (2 * (max C_A 1) ^ 10 *
        (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1))) ^ 2 := rfl

/-- Strict positivity of `flrStep2MassartEps`. -/
theorem flrStep2MassartEps_pos (C_A opNormΓ : ℝ) : 0 < flrStep2MassartEps C_A opNormΓ := by
  rw [flrStep2MassartEps_def]; positivity

/-- Upper bound `flrStep2MassartEps ≤ 1`. -/
theorem flrStep2MassartEps_le_one (C_A opNormΓ : ℝ) : flrStep2MassartEps C_A opNormΓ ≤ 1 := by
  rw [flrStep2MassartEps_def]
  have hC : (1 : ℝ) ≤ max C_A 1 := le_max_right _ _
  have hG : (1 : ℝ) ≤ max opNormΓ 1 := le_max_right _ _
  have hden : (1 : ℝ) ≤ 2 * (max C_A 1) ^ 10 *
      (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1) := by
    have h1 : (1 : ℝ) ≤ (max C_A 1) ^ 10 := one_le_pow₀ hC
    have h2 : (1 : ℝ) ≤ 134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1 := by
      linarith [Real.sqrt_nonneg (max opNormΓ 1)]
    nlinarith
  have hfrac : (27 / 4096 : ℝ) / (2 * (max C_A 1) ^ 10 *
      (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  exact pow_le_one₀ (by positivity) hfrac

variable {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [BorelSpace H] in
private lemma measurable_empiricalSupDiscrepancy_eval' {n : ℕ} {P₀ : Measure (H × ℝ)}
    {ℱ : Set (H × ℝ → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i)) :
    Measurable (fun ω ↦ empiricalSupDiscrepancy P₀ ℱ (fun i ↦ (X i ω, ε i ω))) :=
  (measurable_empiricalSupDiscrepancy P₀ hcount hm).comp
    (measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hε i))

omit [SecondCountableTopology H] in
private lemma integrable_inner_pow_four' {P : Measure Ω₀} {X₀ : Ω₀ → H} {C_A : ℝ}
    (hA : IsFLRAssumpA P X₀ C_A) (u : H) :
    Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4) P := by
  refine ((hA.2.1.inner_const (𝕜 := ℝ) u).integrable_norm_pow (by norm_num)).congr
    (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

omit [SecondCountableTopology H] in
private lemma integrable_inner_pow_two' {P : Measure Ω₀} [IsFiniteMeasure P] {X₀ : Ω₀ → H}
    {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A) (u : H) :
    Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 2) P := by
  refine ((hA.memLp_two.inner_const (𝕜 := ℝ) u).integrable_norm_pow (by norm_num)).congr
    (ae_of_all P fun ω ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

private lemma flr_massart_thresh_le {C_A opNormΓ effDim lam γ R δ a σsq Z_exp : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hlt : lam < opNormΓ) (hγ : 0 < γ) (hR : 0 < R)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hCA1 : 1 ≤ C_A)
    (heff_half : (1 / 2 : ℝ) < effDim) (heff_nn : 0 ≤ effDim)
    (heps : effDim / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrStep2MassartEps C_A opNormΓ)
    (hZ_sum_exp : Z_exp ≤ 32 * C_A ^ 2 * min R γ * R * n * Real.sqrt (effDim / n))
    (hσ_sqrt_le : Real.sqrt σsq ≤ Real.sqrt n * C_A ^ 2 * min R γ * R)
    (ha_eq : a = 16 * C_A ^ 4 * min R γ * R) :
    (1 + (1 : ℝ)) * Z_exp +
      Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) +
      (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ) ≤
    (n : ℝ) * ((1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R) := by
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2_lt : (2 : ℝ) < (n : ℝ) / δ := by rw [lt_div_iff₀ hδ₀]; nlinarith
  have hhalf_log : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) := by
    have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr <| by
      rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    exact hlog2.trans (Real.log_lt_log two_pos h2_lt)
  let θ : ℝ := effDim / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2
  have hθ_nn : 0 ≤ θ := mul_nonneg (div_nonneg heff_nn (by positivity)) (sq_nonneg _)
  have hθ_le_1 : θ ≤ 1 := heps.trans (flrStep2MassartEps_le_one C_A opNormΓ)
  have hθ_le_sqrt : θ ≤ Real.sqrt θ := by
    have h1 := Real.sqrt_le_sqrt (by nlinarith [hθ_nn, hθ_le_1] : θ ^ 2 ≤ θ)
    rwa [Real.sqrt_sq hθ_nn] at h1
  have hG_pos : 0 < opNormΓ := hlam.trans hlt
  have hN_div : effDim / n ≤ opNormΓ * (effDim / (n * lam)) := by
    rw [show effDim / (n : ℝ) = lam * (effDim / ((n : ℝ) * lam)) by field_simp [hlam.ne']]
    exact mul_le_mul_of_nonneg_right hlt.le (div_nonneg heff_nn (by positivity))
  have h1_log : (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) / δ) := by linarith
  have h1_log_sq : (1 : ℝ) ≤ 4 * Real.log ((n : ℝ) / δ) ^ 2 := by nlinarith
  have h_N_n : effDim / n ≤ 4 * opNormΓ * θ := by
    calc effDim / n
        ≤ opNormΓ * (effDim / (n * lam)) * 1 := by linarith
      _ ≤ opNormΓ * (effDim / (n * lam)) * (4 * Real.log ((n : ℝ) / δ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1_log_sq (by positivity)
      _ = 4 * opNormΓ * θ := by dsimp only [θ]; ring
  have h_log_n : Real.log ((n : ℝ) / δ) / n ≤ 4 * opNormΓ * θ := by
    have hN2 : (1 : ℝ) ≤ 2 * effDim := by linarith
    have hstep : Real.log ((n : ℝ) / δ) ≤
        (2 * effDim) * Real.log ((n : ℝ) / δ) * (2 * Real.log ((n : ℝ) / δ)) := by
      have h1 : Real.log ((n : ℝ) / δ) ≤ (2 * effDim) * Real.log ((n : ℝ) / δ) :=
        le_mul_of_one_le_left (by linarith) hN2
      exact h1.trans (le_mul_of_one_le_right (by positivity) h1_log)
    calc Real.log ((n : ℝ) / δ) / n
        ≤ (4 * effDim * Real.log ((n : ℝ) / δ) ^ 2) / n :=
          div_le_div_of_nonneg_right (hstep.trans_eq (by ring)) hn_r.le
      _ = 4 * (effDim / n) * Real.log ((n : ℝ) / δ) ^ 2 := by ring
      _ ≤ 4 * (opNormΓ * (effDim / (n * lam))) * Real.log ((n : ℝ) / δ) ^ 2 := by gcongr
      _ = 4 * opNormΓ * θ := by dsimp only [θ]; ring
  have h_sqrt_t1 : Real.sqrt (effDim / n) ≤ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ := by
    have h_N_n' : effDim / n ≤ 4 * max opNormΓ 1 * θ :=
      h_N_n.trans (by gcongr; exact le_max_left _ _)
    refine (Real.sqrt_le_sqrt h_N_n').trans_eq ?_
    rw [show 4 * max opNormΓ 1 * θ = 2 ^ 2 * (max opNormΓ 1 * θ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two, Real.sqrt_mul (by positivity)]
    ring
  have h_sqrt_t2 : Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n) ≤
      6 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ := by
    have h8 : 8 * Real.log ((n : ℝ) / δ) / n ≤ 36 * max opNormΓ 1 * θ := by
      have hle_max : 4 * opNormΓ * θ ≤ 4 * max opNormΓ 1 * θ := by gcongr; exact le_max_left _ _
      have hnonneg : 0 ≤ max opNormΓ 1 * θ := mul_nonneg (by positivity) hθ_nn
      calc 8 * Real.log ((n : ℝ) / δ) / n
          = 8 * (Real.log ((n : ℝ) / δ) / n) := by ring
        _ ≤ 8 * (4 * opNormΓ * θ) := mul_le_mul_of_nonneg_left h_log_n (by norm_num)
        _ ≤ 8 * (4 * max opNormΓ 1 * θ) := mul_le_mul_of_nonneg_left hle_max (by norm_num)
        _ ≤ 36 * max opNormΓ 1 * θ := by linarith
    refine (Real.sqrt_le_sqrt h8).trans_eq ?_
    rw [show 36 * max opNormΓ 1 * θ = 6 ^ 2 * (max opNormΓ 1 * θ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), Real.sqrt_mul (by positivity)]
    ring
  have h_sqrtθ_le : Real.sqrt θ ≤ (27 / 4096 : ℝ) / (2 * (max C_A 1) ^ 10 *
      (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1)) := by
    refine (Real.sqrt_le_sqrt heps).trans_eq ?_
    rw [flrStep2MassartEps_def, Real.sqrt_sq (by positivity)]
  have hmin_nn : 0 ≤ min R γ * R := mul_nonneg (le_min hR.le hγ.le) hR.le
  have h_t1 : (1 + (1 : ℝ)) * Z_exp ≤
      (n : ℝ) * (min R γ * R) * (128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ) := by
    calc (1 + (1 : ℝ)) * Z_exp
        ≤ 2 * (32 * C_A ^ 2 * min R γ * R * n * Real.sqrt (effDim / n)) := by
          linarith [hZ_sum_exp]
      _ ≤ 2 * (32 * C_A ^ 2 * min R γ * R * n *
            (2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ)) := by gcongr
      _ = (n : ℝ) * (min R γ * R) * (128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ) := by
          ring
  have h_t2 : Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) ≤
      (n : ℝ) * (min R γ * R) * (6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ) := by
    have h_eq_rt : Real.sqrt n * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) =
        n * Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n) := by
      calc Real.sqrt n * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ))
          = Real.sqrt n * Real.sqrt (n * (8 * Real.log ((n : ℝ) / δ) / n)) := by
            congr 2; field_simp [hn_r.ne']; ring
        _ = Real.sqrt n * (Real.sqrt n * Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n)) := by
            rw [Real.sqrt_mul hn_r.le]
        _ = (Real.sqrt n * Real.sqrt n) * Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n) := by ring
        _ = n * Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n) := by rw [Real.mul_self_sqrt hn_r.le]
    calc Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ))
        ≤ (Real.sqrt n * C_A ^ 2 * min R γ * R) *
            Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) := by gcongr
      _ = (min R γ * R) * C_A ^ 2 *
            (Real.sqrt n * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ))) := by ring
      _ = (n : ℝ) * (min R γ * R) * C_A ^ 2 * Real.sqrt (8 * Real.log ((n : ℝ) / δ) / n) := by
          rw [h_eq_rt]; ring
      _ ≤ (n : ℝ) * (min R γ * R) * C_A ^ 2 * (6 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ) := by
          gcongr
      _ = (n : ℝ) * (min R γ * R) * (6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ) := by
          ring
  have h_t3 : (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ) ≤
      (n : ℝ) * (min R γ * R) * (2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ) := by
    calc (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ)
        = 552 * C_A ^ 4 * (n : ℝ) * (min R γ * R) * (Real.log ((n : ℝ) / δ) / n) := by
          rw [ha_eq]; field_simp [hn_r.ne']; ring
      _ ≤ 552 * C_A ^ 4 * (n : ℝ) * (min R γ * R) * (4 * opNormΓ * θ) := by gcongr
      _ ≤ 552 * C_A ^ 4 * (n : ℝ) * (min R γ * R) * (4 * max opNormΓ 1 * Real.sqrt θ) := by
          gcongr; exact le_max_left _ _
      _ = (n : ℝ) * (min R γ * R) * (2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ) := by ring
  have h_coeff : 128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
      6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
      2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ ≤
      (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) := by
    have hCA_eq : max C_A 1 = C_A := max_eq_left hCA1
    have hCA2_le4 : C_A ^ 2 ≤ C_A ^ 4 := by
      have h1 : 1 ≤ C_A ^ 2 := one_le_pow₀ hCA1
      exact (le_mul_of_one_le_right (sq_nonneg C_A) h1).trans_eq (by ring)
    have h_lin : 128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
        6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
        2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ ≤
        C_A ^ 4 * (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1) *
          Real.sqrt θ := by
      have h1 : 134 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) ≤
          134 * C_A ^ 4 * Real.sqrt (max opNormΓ 1) := by gcongr
      have h2 : 134 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ ≤
          134 * C_A ^ 4 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg θ)
      have h3 : 0 ≤ C_A ^ 4 * Real.sqrt θ :=
        mul_nonneg (pow_nonneg (by linarith only [hCA1]) 4) (Real.sqrt_nonneg θ)
      linarith only [h2, h3]
    have hD_pos : 0 < 134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1 := by
      linarith only [Real.sqrt_nonneg (max opNormΓ 1), le_max_right opNormΓ 1]
    have hCA_ne : C_A ≠ 0 := by linarith only [hCA1]
    have h_prod_nn : 0 ≤ C_A ^ 4 * (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1) :=
      mul_nonneg (pow_nonneg (by linarith only [hCA1]) 4) hD_pos.le
    calc 128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
          6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
          2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ
        ≤ C_A ^ 4 * (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1) * Real.sqrt θ :=
          h_lin
      _ ≤ C_A ^ 4 * (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1) *
            ((27 / 4096 : ℝ) / (2 * (max C_A 1) ^ 10 *
              (134 * Real.sqrt (max opNormΓ 1) + 2208 * max opNormΓ 1 + 1))) :=
          mul_le_mul_of_nonneg_left h_sqrtθ_le h_prod_nn
      _ = (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) := by
          rw [hCA_eq]
          field_simp [hCA_ne, hD_pos.ne']
  calc (1 + (1 : ℝ)) * Z_exp +
        Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) +
        (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ)
      ≤ (n : ℝ) * (min R γ * R) *
          (128 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
            6 * C_A ^ 2 * Real.sqrt (max opNormΓ 1) * Real.sqrt θ +
            2208 * C_A ^ 4 * max opNormΓ 1 * Real.sqrt θ) := by linarith only [h_t1, h_t2, h_t3]
    _ ≤ (n : ℝ) * (min R γ * R) * ((1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6)) :=
        mul_le_mul_of_nonneg_left h_coeff (mul_nonneg hn_r.le hmin_nn)
    _ = (n : ℝ) * ((1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R) := by ring

/-- **Step 2 Massart exponential tail bound**: under Assumption (A) and (D), for `2 ≤ n`,
`0 < lam < ‖Γ‖`, `0 < δ < 1`, and `Γ.effectiveDimension lam / (n * lam) * log(n / δ)^2 ≤ eps`,
the truncated empirical process supremum over `D ⊆ B_R` is at most
`(1 / 2) * ((27 / 4096) / C_A ^ 6) * min R γ * R` with probability at least `1 - δ / n`. -/
theorem flr_step2_emp_proc_massart {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P' : Measure Ω} [IsProbabilityMeasure P'] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ lam γ R δ : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hn : 2 ≤ n) (hlam : 0 < lam)
    (hlt : lam < ‖centeredCovarianceOperator (P₀.map X₀)‖)
    (hγ : 0 < γ) (hR : 0 < R) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) *
        Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrStep2MassartEps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∀ {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ},
      (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
      iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P' →
      (∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
      ∀ {D : Set H}, D.Countable → D.Nonempty →
        D ⊆ {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R} →
        let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
        let M : ℝ := 4 * C_A ^ 2 * R
        let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ M) '' D
        1 - δ / n ≤ P'.real {ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ≤
          (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R} := by
  intro Γ X ε hX hε hindep hmap D hDc hDne hDsub μ₀ M ℱ
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCA1 : 1 ≤ C_A := one_le_assumpA_const_of_opNorm_pos hA (hlam.trans hlt)
  have hM : 0 < M := by dsimp [M]; positivity
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have heff_half : (1 / 2 : ℝ) < Γ.effectiveDimension lam :=
    flr_half_lt_effectiveDimension_of_lt_opNorm hΓ_nn hA.traceClass_cov hlam hlt
  have h2_lt : (2 : ℝ) < (n : ℝ) / δ := by rw [lt_div_iff₀ hδ₀]; nlinarith
  have hhalf_log : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) := by
    have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr <| by
      rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    exact hlog2.trans (Real.log_lt_log two_pos h2_lt)
  obtain ⟨hZ_int, hZ_exp⟩ :=
    flr_step2_emp_proc_expect hA hD hCA1 hn_pos hlam hγ hR hX hε hindep hmap hDc hDne hDsub
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hDne.to_subtype
  let X_pair : Fin n → Ω → H × ℝ := fun i ω ↦ (X i ω, ε i ω)
  have hXp_meas (i : Fin n) : Measurable (X_pair i) := (hX i).prodMk (hε i)
  let c₀ (d : D) : ℝ := ∫ p, flrEmpProcTest γ M d.1 p ∂μ₀
  let f (d : D) (p : H × ℝ) : ℝ := flrEmpProcTest γ M d.1 p - c₀ d
  have hf_meas (d : D) : Measurable (f d) :=
    (measurable_flrEmpProcTest hγ.le hM.le d.1).sub measurable_const
  have hX₀ε₀_meas : AEMeasurable (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)) P₀ :=
    hA.2.1.aestronglyMeasurable.aemeasurable.prodMk
      ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.2.2.1.aestronglyMeasurable.aemeasurable
  have hc₀_eq (d : D) : c₀ d = ∫ ω₀, flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀) ∂P₀ := by
    dsimp only [c₀, μ₀]
    exact integral_map hX₀ε₀_meas (measurable_flrEmpProcTest hγ.le hM.le d.1).aestronglyMeasurable
  have hf_mean (d : D) (i : Fin n) : ∫ ω, f d (X_pair i ω) ∂P' = 0 := by
    have hgi : ∫ ω, flrEmpProcTest γ M d.1 (X_pair i ω) ∂P' = c₀ d := by
      have hm := measurable_flrEmpProcTest hγ.le hM.le d.1
      have h1 : ∫ ω, flrEmpProcTest γ M d.1 (X_pair i ω) ∂P' =
          ∫ p, flrEmpProcTest γ M d.1 p ∂(P'.map (X_pair i)) :=
        (integral_map (hXp_meas i).aemeasurable hm.aestronglyMeasurable).symm
      rw [h1, hmap i]
    have hi_int : Integrable (fun ω ↦ flrEmpProcTest γ M d.1 (X_pair i ω)) P' :=
      (integrable_const (min (γ / 2) M * M)).mono'
        ((measurable_flrEmpProcTest hγ.le hM.le d.1).comp (hXp_meas i)).aestronglyMeasurable
        (ae_of_all P' fun ω ↦ by
          rw [Real.norm_of_nonneg (flrEmpProcTest_nonneg hγ.le hM.le d.1 _)]
          exact flrEmpProcTest_le_bound hγ.le hM.le d.1 _)
    rw [integral_sub hi_int (integrable_const (c₀ d)), hgi, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hmin_le : min (γ / 2) M ≤ 4 * C_A ^ 2 * min R γ := by
    rcases le_total R γ with hRγ | hγR
    · rw [min_eq_left hRγ]; exact min_le_right _ _
    · rw [min_eq_right hγR]
      refine (min_le_left _ _).trans ?_
      have : (1 / 2 : ℝ) ≤ 4 * C_A ^ 2 := by nlinarith
      nlinarith
  let a : ℝ := 16 * C_A ^ 4 * min R γ * R
  have ha_pos : 0 < a := by have := lt_min hR hγ; dsimp only [a]; positivity
  have h_env : min (γ / 2) M * M ≤ a := by
    have h1 := mul_le_mul_of_nonneg_right hmin_le hM.le
    have h2 : (4 * C_A ^ 2 * min R γ) * M = a := by dsimp only [M, a]; ring
    exact h1.trans_eq h2
  have hbound (d : D) (p : H × ℝ) : |f d p| ≤ a := by
    have hp1 : 0 ≤ flrEmpProcTest γ M d.1 p := flrEmpProcTest_nonneg hγ.le hM.le d.1 p
    have hp2 : flrEmpProcTest γ M d.1 p ≤ a :=
      (flrEmpProcTest_le_bound hγ.le hM.le d.1 p).trans h_env
    have hd_int : Integrable (fun ω₀ ↦ flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) P₀ :=
      (integrable_const a).mono'
        ((measurable_flrEmpProcTest hγ.le hM.le d.1).comp_aemeasurable
          hX₀ε₀_meas).aestronglyMeasurable
        (ae_of_all P₀ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (flrEmpProcTest_nonneg hγ.le hM.le d.1 _)]
          exact (flrEmpProcTest_le_bound hγ.le hM.le d.1 _).trans h_env)
    have hc1 : 0 ≤ c₀ d := by
      rw [hc₀_eq d]; exact integral_nonneg fun ω₀ ↦ flrEmpProcTest_nonneg hγ.le hM.le d.1 _
    have hc2 : c₀ d ≤ a := by
      rw [hc₀_eq d]
      exact (integral_mono hd_int (integrable_const a) fun ω₀ ↦
        (flrEmpProcTest_le_bound hγ.le hM.le d.1 _).trans h_env).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_emp_eq (ω : Ω) :
      empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) =
        (n : ℝ)⁻¹ * (⨆ d : D, |∑ i : Fin n, f d (X_pair i ω)|) := by
    have hpt (d : D) :
        |empiricalExpectation (fun i ↦ X_pair i ω) (flrEmpProcTest γ M d.1) -
            ∫ p, flrEmpProcTest γ M d.1 p ∂μ₀| =
          (n : ℝ)⁻¹ * |∑ i : Fin n, f d (X_pair i ω)| := by
      have heq : empiricalExpectation (fun i ↦ X_pair i ω) (flrEmpProcTest γ M d.1) -
            ∫ p, flrEmpProcTest γ M d.1 p ∂μ₀ =
          (n : ℝ)⁻¹ * ∑ i : Fin n, f d (X_pair i ω) := by
        rw [empiricalExpectation_def, Fintype.card_fin]
        simp only [f, c₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        congr 1; field_simp [hn_r.ne']
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_r.le)]
    have himg : (fun g ↦ |empiricalExpectation (fun i ↦ X_pair i ω) g - ∫ p, g p ∂μ₀|) '' ℱ =
        Set.range (fun d : D ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, f d (X_pair i ω)|) := by
      ext y; constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨⟨d, hd⟩, (hpt ⟨d, hd⟩).symm⟩
      · rintro ⟨d, rfl⟩; exact ⟨_, ⟨d.1, d.2, rfl⟩, hpt d⟩
    have hbdd_sup : BddAbove (Set.range (fun d : D ↦ |∑ i : Fin n, f d (X_pair i ω)|)) :=
      ⟨n * a, by
        rintro _ ⟨d, rfl⟩
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hbound d (X_pair i ω)).trans_eq (by simp))⟩
    have hbdd_scaled :
        BddAbove (Set.range (fun d : D ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, f d (X_pair i ω)|)) := by
      refine ⟨(n : ℝ)⁻¹ * (n * a), ?_⟩
      rintro _ ⟨d, rfl⟩
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hbound d (X_pair i ω)).trans_eq (by simp)))
        (inv_nonneg.mpr hn_r.le)
    rw [empiricalSupDiscrepancy_def, himg]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨d, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_ciSup hbdd_sup d) (inv_nonneg.mpr hn_r.le)
    · rw [← le_div_iff₀' (inv_pos.mpr hn_r)]
      refine ciSup_le fun d ↦ ?_
      rw [le_div_iff₀' (inv_pos.mpr hn_r)]
      exact le_csSup hbdd_scaled ⟨d, rfl⟩
  let Z_sum : Ω → ℝ := fun ω ↦ ⨆ d : D, |∑ i : Fin n, f d (X_pair i ω)|
  have hZ_sum_eq (ω : Ω) :
      Z_sum ω = (n : ℝ) * empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) := by
    rw [h_emp_eq ω, ← mul_assoc, mul_inv_cancel₀ hn_r.ne', one_mul]
  have hZ_sum_exp : ∫ ω, Z_sum ω ∂P' ≤
      32 * C_A ^ 2 * min R γ * R * n * Real.sqrt (Γ.effectiveDimension lam / n) := by
    rw [show Z_sum = fun ω ↦ (n : ℝ) * empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) from
      funext hZ_sum_eq, integral_const_mul]
    calc (n : ℝ) * ∫ ω, empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) ∂P'
        ≤ (n : ℝ) * (32 * C_A ^ 2 * min R γ * R * Real.sqrt (Γ.effectiveDimension lam / n)) :=
          mul_le_mul_of_nonneg_left hZ_exp hn_r.le
      _ = 32 * C_A ^ 2 * min R γ * R * n * Real.sqrt (Γ.effectiveDimension lam / n) := by ring
  have hvar_bd (d : D) (i : Fin n) :
      ∫ ω, (f d (X_pair i ω)) ^ 2 ∂P' ≤ C_A ^ 4 * (min R γ * R) ^ 2 := by
    have hf_int2 : Integrable (fun ω ↦ (f d (X_pair i ω)) ^ 2) P' :=
      (integrable_const (a ^ 2)).mono'
        (((hf_meas d).comp (hXp_meas i)).pow_const 2).aestronglyMeasurable
        (ae_of_all P' fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbound d (X_pair i ω)) 2)
    have hg_int2 : Integrable (fun ω ↦ (flrEmpProcTest γ M d.1 (X_pair i ω)) ^ 2) P' :=
      (integrable_const (a ^ 2)).mono'
        ((((measurable_flrEmpProcTest hγ.le hM.le d.1).comp (hXp_meas i)).pow_const 2)
          |>.aestronglyMeasurable)
        (ae_of_all P' fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |flrEmpProcTest γ M d.1 (X_pair i ω)| ≤ a := by
            rw [abs_of_nonneg (flrEmpProcTest_nonneg hγ.le hM.le d.1 _)]
            exact (flrEmpProcTest_le_bound hγ.le hM.le d.1 _).trans h_env
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
    have hsub_le : ∫ ω, (f d (X_pair i ω)) ^ 2 ∂P' ≤
        ∫ ω, (flrEmpProcTest γ M d.1 (X_pair i ω)) ^ 2 ∂P' := by
      have hg_int : Integrable (fun ω ↦ flrEmpProcTest γ M d.1 (X_pair i ω)) P' :=
        (integrable_const a).mono'
          ((measurable_flrEmpProcTest hγ.le hM.le d.1).comp (hXp_meas i)).aestronglyMeasurable
          (ae_of_all P' fun ω ↦ by
            rw [Real.norm_of_nonneg (flrEmpProcTest_nonneg hγ.le hM.le d.1 _)]
            exact (flrEmpProcTest_le_bound hγ.le hM.le d.1 _).trans h_env)
      have hgi : ∫ ω, flrEmpProcTest γ M d.1 (X_pair i ω) ∂P' = c₀ d := by
        have hm := measurable_flrEmpProcTest hγ.le hM.le d.1
        rw [(integral_map (hXp_meas i).aemeasurable hm.aestronglyMeasurable).symm, hmap i]
      have h_eq : ∫ ω, (f d (X_pair i ω)) ^ 2 ∂P' =
          ∫ ω, (flrEmpProcTest γ M d.1 (X_pair i ω)) ^ 2 ∂P' - c₀ d ^ 2 := by
        have hpt (ω : Ω) : (f d (X_pair i ω)) ^ 2 =
            (flrEmpProcTest γ M d.1 (X_pair i ω)) ^ 2 -
              (2 * c₀ d * flrEmpProcTest γ M d.1 (X_pair i ω) - c₀ d ^ 2) := by
          dsimp only [f]; ring
        have hsub2 : Integrable (fun ω ↦ 2 * c₀ d * flrEmpProcTest γ M d.1 (X_pair i ω) -
            c₀ d ^ 2) P' := (hg_int.const_mul _).sub (integrable_const _)
        rw [integral_congr_ae (ae_of_all P' hpt), integral_sub hg_int2 hsub2,
          integral_sub (hg_int.const_mul _) (integrable_const _), integral_const_mul, hgi,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      linarith [sq_nonneg (c₀ d)]
    have hmap_sq : ∫ ω, (flrEmpProcTest γ M d.1 (X_pair i ω)) ^ 2 ∂P' =
        ∫ ω₀, (flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) ^ 2 ∂P₀ := by
      have hm := (measurable_flrEmpProcTest hγ.le hM.le d.1).pow_const 2
      rw [(integral_map (hXp_meas i).aemeasurable hm.aestronglyMeasurable).symm, hmap i,
        ← integral_map hX₀ε₀_meas hm.aestronglyMeasurable]
    have hnorm_d : ‖CFC.sqrt Γ d.1‖ ≤ R := by
      exact (ContinuousLinearMap.norm_cfcSqrt_le_cfcSqrt_add_smul hΓ_nn hlam.le d.1).trans
        (hDsub d.2)
    have h2_d : ∫ ω₀, ⟪X₀ ω₀, d.1⟫_ℝ ^ 2 ∂P₀ ≤ R ^ 2 := by
      rw [integral_inner_sq_eq_norm_sq_cfcSqrt hA.memLp_two hA.2.2.1 d.1]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_d 2
    refine hsub_le.trans (hmap_sq ▸ ?_)
    rcases le_or_gt R γ with hRγ | hγR
    · have h4_int : Integrable (fun ω₀ ↦ ⟪X₀ ω₀, d.1⟫_ℝ ^ 4) P₀ :=
        integrable_inner_pow_four' hA d.1
      have h_pt (ω₀ : Ω₀) :
          (flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) ^ 2 ≤ ⟪X₀ ω₀, d.1⟫_ℝ ^ 4 := by
        have h1 : flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀) ≤ ⟪X₀ ω₀, d.1⟫_ℝ ^ 2 := by
          rw [flrEmpProcTest_def]
          have hI : (if |ε₀ ω₀| ≤ γ / 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          refine (mul_le_of_le_one_left (flrSymmTrunc_nonneg hγ.le hM.le _) hI).trans ?_
          rw [flrSymmTrunc_def, ← sq_abs ⟪X₀ ω₀, d.1⟫_ℝ, sq]
          exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min (abs_nonneg _) hM.le) (abs_nonneg _)
        exact (pow_le_pow_left₀ (flrEmpProcTest_nonneg hγ.le hM.le d.1 _) h1 2).trans_eq (by ring)
      have h_g0_int : Integrable (fun ω₀ ↦ (flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) ^ 2) P₀ := by
        have hm := (measurable_flrEmpProcTest hγ.le hM.le d.1).pow_const 2
        exact (integrable_map_measure hm.aestronglyMeasurable hX₀ε₀_meas).mp (hmap i ▸
          (integrable_map_measure hm.aestronglyMeasurable (hXp_meas i).aemeasurable).mpr hg_int2)
      refine (integral_mono h_g0_int h4_int h_pt).trans ?_
      calc ∫ ω₀, ⟪X₀ ω₀, d.1⟫_ℝ ^ 4 ∂P₀
          ≤ C_A ^ 4 * (∫ ω₀, ⟪X₀ ω₀, d.1⟫_ℝ ^ 2 ∂P₀) ^ 2 :=
            hA.integral_inner_pow_four_le d.1
        _ ≤ C_A ^ 4 * (R ^ 2) ^ 2 := by gcongr
        _ = C_A ^ 4 * (min R γ * R) ^ 2 := by rw [min_eq_left hRγ]; ring
    · have h2_int : Integrable (fun ω₀ ↦ ⟪X₀ ω₀, d.1⟫_ℝ ^ 2) P₀ :=
        integrable_inner_pow_two' hA d.1
      have h_pt (ω₀ : Ω₀) :
          (flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) ^ 2 ≤ γ ^ 2 * ⟪X₀ ω₀, d.1⟫_ℝ ^ 2 := by
        have h1 : flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀) ≤ γ * |⟪X₀ ω₀, d.1⟫_ℝ| := by
          rw [flrEmpProcTest_def]
          have hI : (if |ε₀ ω₀| ≤ γ / 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          refine (mul_le_of_le_one_left (flrSymmTrunc_nonneg hγ.le hM.le _) hI).trans ?_
          exact (flrSymmTrunc_le_min_abs_half hγ.le hM.le _).trans
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) (abs_nonneg _))
        exact (pow_le_pow_left₀ (flrEmpProcTest_nonneg hγ.le hM.le d.1 _) h1 2).trans_eq
          (by rw [mul_pow, sq_abs])
      have h_g0_int : Integrable (fun ω₀ ↦ (flrEmpProcTest γ M d.1 (X₀ ω₀, ε₀ ω₀)) ^ 2) P₀ := by
        have hm := (measurable_flrEmpProcTest hγ.le hM.le d.1).pow_const 2
        exact (integrable_map_measure hm.aestronglyMeasurable hX₀ε₀_meas).mp (hmap i ▸
          (integrable_map_measure hm.aestronglyMeasurable (hXp_meas i).aemeasurable).mpr hg_int2)
      refine (integral_mono h_g0_int (h2_int.const_mul _) h_pt).trans ?_
      rw [integral_const_mul]
      have hCA4 : 1 ≤ C_A ^ 4 := one_le_pow₀ hCA1
      calc γ ^ 2 * ∫ ω₀, ⟪X₀ ω₀, d.1⟫_ℝ ^ 2 ∂P₀
          ≤ γ ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left h2_d (sq_nonneg _)
        _ ≤ C_A ^ 4 * (γ ^ 2 * R ^ 2) := le_mul_of_one_le_left (by positivity) hCA4
        _ = C_A ^ 4 * (min R γ * R) ^ 2 := by rw [min_eq_right hγR.le]; ring
  let σsq : ℝ := ⨆ d : D, ∑ i : Fin n, ∫ ω, (f d (X_pair i ω)) ^ 2 ∂P'
  have hσsq_le : σsq ≤ (n : ℝ) * C_A ^ 4 * (min R γ * R) ^ 2 :=
    ciSup_le fun d ↦ (Finset.sum_le_sum fun i _ ↦ hvar_bd d i).trans_eq (by simp; ring)
  have hσ_sqrt_le : Real.sqrt σsq ≤ Real.sqrt n * C_A ^ 2 * min R γ * R := by
    have hmin_nn : 0 ≤ min R γ * R := mul_nonneg (le_min hR.le hγ.le) hR.le
    refine (Real.sqrt_le_sqrt hσsq_le).trans_eq ?_
    rw [mul_assoc (n : ℝ), Real.sqrt_mul hn_r.le,
      show C_A ^ 4 * (min R γ * R) ^ 2 = (C_A ^ 2 * (min R γ * R)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hmin_nn)]
    ring
  have h_mass_thresh := flr_massart_thresh_le hn hlam hlt hγ hR hδ₀ hδ₁ hCA1 heff_half
    (Γ.effectiveDimension_nonneg lam) heps hZ_sum_exp hσ_sqrt_le rfl
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := by linarith only [hhalf_log]
  have hmass : P'.real {ω | (1 + (1 : ℝ)) * ∫ ω', Z_sum ω' ∂P' +
        Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) +
        (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ) ≤ Z_sum ω} ≤
      Real.exp (-Real.log ((n : ℝ) / δ)) :=
    ProbabilityTheory.measureReal_iSup_abs_sum_ge_le_massart hXp_meas hindep hf_meas
      ha_pos hbound hf_mean zero_lt_one hlog_nn
  have hexp_eq : Real.exp (-Real.log ((n : ℝ) / δ)) = δ / n := by
    rw [Real.exp_neg, Real.exp_log (div_pos hn_r hδ₀), inv_div]
  let thresh : ℝ := (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R
  have htail_sub : {ω | thresh < empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω)} ⊆
      {ω | (1 + (1 : ℝ)) * ∫ ω', Z_sum ω' ∂P' +
        Real.sqrt σsq * Real.sqrt (2 * 4 * Real.log ((n : ℝ) / δ)) +
        (2.5 + 32 / (1 : ℝ)) * a * Real.log ((n : ℝ) / δ) ≤ Z_sum ω} := fun ω hω ↦ by
    have hlt' : n * thresh < Z_sum ω := by
      rw [hZ_sum_eq ω]; exact mul_lt_mul_of_pos_left hω hn_r
    exact h_mass_thresh.trans hlt'.le
  have htail : P'.real {ω | thresh < empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω)} ≤
      δ / n :=
    (measureReal_mono htail_sub (measure_ne_top P' _)).trans (hmass.trans_eq hexp_eq)
  have hdisc_meas : Measurable (fun ω ↦ empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω)) :=
    measurable_empiricalSupDiscrepancy_eval' (hDc.image _)
      (fun _ ⟨_, _, h⟩ ↦ h ▸ measurable_flrEmpProcTest hγ.le hM.le _) hX hε
  have hc := measureReal_compl₀ (hdisc_meas.aemeasurable.nullMeasurable measurableSet_Iic :
    NullMeasurableSet {ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) ≤ thresh} P')
  change P'.real ({ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) ≤ thresh})ᶜ =
      P'.real Set.univ -
        P'.real {ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) ≤ thresh} at hc
  rw [show ({ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω) ≤ thresh})ᶜ =
      {ω | thresh < empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ X_pair i ω)} by ext; simp [not_le],
    probReal_univ] at hc
  linarith only [hc, htail]

end MassartStep2

/-! ### 2. Combined Step 1 + Step 2 empirical coercivity bounds -/

section CombinedCoercivity

variable {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableSpace Ω] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- **Large-regularization Step 1 + Step 2 coercivity lower bound** (`‖Γ‖ ≤ lam`):
when `0 ≤ Γ` and `R ≤ ‖(Γ + lam • 1)^{1/2} (fhat - f₀)‖` (`0 < R`), the contraction point
`u = flrContractPt Γ lam fhat f₀ R - f₀` directly satisfies
`R ^ 2 ≤ -2 λ ⟨f₀, u⟩ + n⁻¹ ∑ ψ_γ(ε_i) ⟨X_i, u⟩` without any `min R γ` truncation. -/
theorem flr_step2_coercivity_of_opNorm_le (Γ : H →L[ℝ] H) (hΓ : 0 ≤ Γ) {lam γ R : ℝ}
    {n : ℕ} (hlam : 0 < lam) (hγ : 0 ≤ γ) (hR : 0 < R) (hle : ‖Γ‖ ≤ lam)
    (X : Fin n → Ω → H) (ε y : Fin n → Ω → ℝ) (f₀ : H) (ω : Ω)
    (hy : ∀ i : Fin n, y i ω = ⟪f₀, X i ω⟫_ℝ + ε i ω)
    (h_big : R ≤ ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖) :
    let u := flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀
    R ^ 2 ≤ -(2 * lam) * ⟪f₀, u⟫_ℝ +
      (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ := by
  intro u
  have hu_eq : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ = R :=
    norm_cfcSqrt_flrContractPt_sub_eq Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR h_big
  have hstep1 := flr_step1_contraction Γ hγ hlam hR X ε y f₀ ω hy
  change (n : ℝ)⁻¹ * ∑ i : Fin n,
      (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ +
    (2 * lam / flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R) * ‖u‖ ^ 2 ≤
      -(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ at hstep1
  have h_sum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ by
        simpa only [sub_sub_cancel] using
          huberDeriv_sub_mul_nonneg γ (ε i ω) (ε i ω - ⟪X i ω, u⟫_ℝ))
  have hv_pos : 0 < flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R :=
    flrContractCoeff_pos Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR
  have hv_le : flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R ≤ 1 :=
    flrContractCoeff_le_one Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR.le
  have hpen_ge : 2 * lam * ‖u‖ ^ 2 ≤
      (2 * lam / flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R) * ‖u‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (le_div_iff₀ hv_pos).mpr (mul_le_of_le_one_right (by positivity) hv_le)
  have hR2 : R ^ 2 ≤ 2 * lam * ‖u‖ ^ 2 := by
    have h1 := flr_case_lam_ge_opNorm hΓ hlam.le hle u
    rwa [hu_eq] at h1
  linarith

omit [MeasurableSpace Ω] in
/-- **Combined Step 1 + Step 2 empirical coercivity bound**: on any sample outcome `ω` where
`R ≤ ‖(Γ + lam • 1)^{1/2} (fhat - f₀)‖` (`0 < R`) and either `‖Γ‖ ≤ lam` or the truncated
empirical discrepancy on `D` is at most `(1 / 2) * ((27 / 4096) / C_A ^ 6) * min R γ * R`,
the contraction point `u = flrContractPt Γ lam fhat f₀ R - f₀` satisfies
`((27 / 8192) / C_A ^ 6) * min R γ * R ≤ -2 λ ⟨f₀, u⟩ + n⁻¹ ∑ ψ_γ(ε_i) ⟨X_i, u⟩`. -/
theorem flr_step2_empirical_coercivity {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A κ v_κ lam γ R : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hlam : 0 < lam) (hR : 0 < R)
    (hγ_ge : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    {D : Set H}
    (hDense : {u : H | ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀) +
      lam • (1 : H →L[ℝ] H)) u‖ ≤ R} ⊆ closure D)
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H} (ω : Ω)
    (hy : ∀ i : Fin n, y i ω = ⟪f₀, X i ω⟫_ℝ + ε i ω)
    (h_big : R ≤ ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀) +
      lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖)
    (h_emp : ‖centeredCovarianceOperator (P₀.map X₀)‖ ≤ lam ∨
      empiricalSupDiscrepancy (P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
        ((flrEmpProcTest γ (4 * C_A ^ 2 * R)) '' D) (fun i ↦ (X i ω, ε i ω)) ≤
          (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let u := flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀
    ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R ≤
      -(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ := by
  intro Γ u
  have hv' : 0 < flrMomentBound κ v_κ :=
    flrMomentBound_pos ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv') _)) hγ_ge
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hNontriv : Nontrivial H := by
    refine ⟨⟨flrHuberEstimator γ lam X y ω - f₀, 0, fun h0 ↦ ?_⟩⟩
    rw [h0, map_zero, norm_zero] at h_big
    linarith
  have hΓ_norm_pos : 0 < ‖Γ‖ := by
    by_contra h0
    push Not at h0
    have hΓ0 : Γ = 0 := norm_le_zero_iff.mp h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hker : x ∈ LinearMap.ker (Γ : H →ₗ[ℝ] H) := by simp [hΓ0]
    rw [((isFLRAssumpA_def P₀ X₀ C_A).mp hA).2.2.2.1, Submodule.mem_bot] at hker
    exact hx hker
  have hCA1 : 1 ≤ C_A := one_le_assumpA_const_of_opNorm_pos hA hΓ_norm_pos
  have hu_eq : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ = R :=
    norm_cfcSqrt_flrContractPt_sub_eq Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR h_big
  have hstep1 := flr_step1_contraction Γ hγ_pos.le hlam hR X ε y f₀ ω hy
  change (n : ℝ)⁻¹ * ∑ i : Fin n,
      (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ +
    (2 * lam / flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R) * ‖u‖ ^ 2 ≤
      -(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ at hstep1
  have h_sum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ by
        simpa only [sub_sub_cancel] using
          huberDeriv_sub_mul_nonneg γ (ε i ω) (ε i ω - ⟪X i ω, u⟫_ℝ))
  have hv_pos : 0 < flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R :=
    flrContractCoeff_pos Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR
  have hv_le : flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R ≤ 1 :=
    flrContractCoeff_le_one Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR.le
  have hpen_ge : 2 * lam * ‖u‖ ^ 2 ≤
      (2 * lam / flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R) * ‖u‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (le_div_iff₀ hv_pos).mpr (mul_le_of_le_one_right (by positivity) hv_le)
  have hc_le_1 : (27 / 8192 : ℝ) / C_A ^ 6 ≤ 1 := by
    have : (1 : ℝ) ≤ C_A ^ 6 := one_le_pow₀ hCA1
    rw [div_le_one (by positivity)]; linarith
  have hmin_le_R2 : ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R ≤ R ^ 2 := by
    have hmin_nn : 0 ≤ min R γ := le_min hR.le hγ_pos.le
    calc ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R
        ≤ 1 * min R γ * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_1 hmin_nn) hR.le
      _ ≤ R * R := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (min_le_left R γ) hR.le
      _ = R ^ 2 := (sq R).symm
  by_cases h_big_norm : ‖Γ‖ ≤ lam
  · have hR2 := flr_step2_coercivity_of_opNorm_le Γ hΓ_nn hlam hγ_pos.le hR h_big_norm X ε y f₀ ω
      hy h_big
    exact hmin_le_R2.trans hR2
  · push Not at h_big_norm
    rcases h_emp with hle_lam | hdisc
    · exact absurd hle_lam (not_le_of_gt h_big_norm)
    · by_cases h_small : ‖CFC.sqrt Γ u‖ < R / Real.sqrt 2
      · have hR2 : R ^ 2 ≤ 2 * lam * ‖u‖ ^ 2 := by
          have h1 := flr_coercivity_small_cfcSqrt hΓ_nn hlam.le hu_eq h_small
          linarith
        linarith
      · push Not at h_small
        let M : ℝ := 4 * C_A ^ 2 * R
        have hM : 0 < M := by dsimp [M]; positivity
        have hpop : (27 / 4096 : ℝ) / C_A ^ 6 * min R γ * R ≤
            ∫ ω₀, flrEmpProcTest γ M u (X₀ ω₀, ε₀ ω₀) ∂P₀ := by
          refine (integral_flrSymmTrunc_indicator_ge hA hD hγ_ge hR h_small).trans_eq ?_
          exact integral_congr_ae (ae_of_all P₀ fun ω₀ ↦ by
            dsimp only [M]; exact (flrEmpProcTest_def γ M u (X₀ ω₀, ε₀ ω₀)).symm)
        have hu_ball : u ∈ {v : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) v‖ ≤ R} :=
          hu_eq.le
        have hdev := abs_empiricalExpectation_flrEmpProcTest_sub_le
          hA.2.1.aestronglyMeasurable.aemeasurable
          ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.2.2.1.aestronglyMeasurable.aemeasurable
          hγ_pos.le hM.le hDense (fun i ↦ (X i ω, ε i ω)) hu_ball
        have h_emp_ge : ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R ≤
            empiricalExpectation (fun i ↦ (X i ω, ε i ω)) (flrEmpProcTest γ M u) := by
          have ha := (abs_sub_le_iff.mp hdev).2
          have h1 : (27 / 4096 : ℝ) / C_A ^ 6 * min R γ * R -
              (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R ≤
              empiricalExpectation (fun i ↦ (X i ω, ε i ω)) (flrEmpProcTest γ M u) := by
            linarith only [hdisc, hpop, ha]
          have h_half : (27 / 4096 : ℝ) / C_A ^ 6 * min R γ * R -
              (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R =
              ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R := by ring
          linarith only [h1, h_half]
        have h_emp_le_huber :
            empiricalExpectation (fun i ↦ (X i ω, ε i ω)) (flrEmpProcTest γ M u) ≤
              (n : ℝ)⁻¹ * ∑ i : Fin n,
                (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) *
                  ⟪X i ω, u⟫_ℝ := by
          rw [empiricalExpectation_def, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact indicator_mul_flrSymmTrunc_le_huberDeriv_sub_mul hγ_pos.le hM.le
            (ε i ω) ⟪X i ω, u⟫_ℝ
        have hpen_nn : 0 ≤
            (2 * lam / flrContractCoeff Γ lam (flrHuberEstimator γ lam X y ω) f₀ R) * ‖u‖ ^ 2 :=
          mul_nonneg (div_nonneg (by positivity) hv_pos.le) (sq_nonneg _)
        linarith

end CombinedCoercivity

end Papers.arxiv_2409_11053
