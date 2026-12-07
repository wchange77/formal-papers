module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14474.Convergence
public import Papers.arxiv_2507_14474.UniformTruncation

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unconditional Global Convergence Theorems (Theorems 4.1–4.4)

Callback-free formalization of Section 4 (Theorems 4.1–4.4 of `arXiv:2507.14474`) proving
uniform second-order global error bounds and convergence as $N \to \infty$ for MQ-RK2, MQ-RK3,
IMQ-RK2, and IMQ-RK3 solely from smoothness and Lipschitz continuity of $f$, the ODE $u' = f(t, u)$,
bounded shape parameters on $[a, b]$, and the classical Butcher order conditions.

## Main declarations

- `theorem_4_1_mqRK2_order_two`, `theorem_4_1_mqRK2_convergence`: Theorem 4.1 for MQ-RK2.
- `theorem_4_2_mqRK3_order_two`, `theorem_4_2_mqRK3_convergence`: Theorem 4.2 for MQ-RK3.
- `theorem_4_3_imqRK2_order_two`, `theorem_4_3_imqRK2_convergence`: Theorem 4.3 for IMQ-RK2.
- `theorem_4_4_imqRK3_order_two`, `theorem_4_4_imqRK3_convergence`: Theorem 4.4 for IMQ-RK3.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 4):
  - Theorem 4.1 (`IJCMmanuscript.tex` lines 671–742), Theorem 4.2 (lines 743–818),
    Theorem 4.3 (lines 819–894), Theorem 4.4 (lines 895–994).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Uniform Radial Bounds and Unconditional Theorems 4.1–4.4 -/

section UnconditionalConvergence

private lemma abs_mqRadialFactor_sub_one_le {σ M c h : ℝ}
    (hσ : |σ| ≤ M) (hsmall : M * c ^ 2 * h ^ 2 ≤ 1 / 2) :
    |mqRadialFactor σ c h - 1| ≤ M * c ^ 2 * h ^ 2 := by
  have hrad : 0 ≤ 1 + σ * c ^ 2 * h ^ 2 := by
    have hneg : -M ≤ σ := (abs_le.mp hσ).1
    have hmul : (-M) * (c ^ 2 * h ^ 2) ≤ σ * (c ^ 2 * h ^ 2) :=
      mul_le_mul_of_nonneg_right hneg (mul_nonneg (sq_nonneg c) (sq_nonneg h))
    linarith
  set s := mqRadialFactor σ c h
  have hs : 0 ≤ s := mqRadialFactor_nonneg σ c h
  have hsq : (s - 1) * (s + 1) = σ * c ^ 2 * h ^ 2 := by
    nlinarith [mqRadialFactor_sq hrad]
  have hmul : |s - 1| * |s + 1| = |σ| * c ^ 2 * h ^ 2 := by
    rw [← abs_mul, hsq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c),
      abs_of_nonneg (sq_nonneg h)]
  have hbd : |s - 1| * 1 ≤ M * c ^ 2 * h ^ 2 := by
    calc |s - 1| * 1 ≤ |s - 1| * |s + 1| :=
          mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith)
            (abs_nonneg _)
      _ = |σ| * c ^ 2 * h ^ 2 := hmul
      _ ≤ M * c ^ 2 * h ^ 2 := by gcongr
  linarith

private lemma abs_inv_mqRadialFactor_sub_one_le {σ M c h δ : ℝ}
    (hσ : |σ| ≤ M) (hδ_pos : 0 < δ) (hδ : δ ≤ 1 + σ * c ^ 2 * h ^ 2) :
    |1 / mqRadialFactor σ c h - 1| ≤ (M * c ^ 2 / Real.sqrt δ) * h ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg σ).trans hσ
  set s := mqRadialFactor σ c h
  have hs_lo : Real.sqrt δ ≤ s := sqrt_le_mqRadialFactor hδ
  have hs_pos : 0 < s := (Real.sqrt_pos.mpr hδ_pos).trans_le hs_lo
  have hsq : (s - 1) * (s + 1) = σ * c ^ 2 * h ^ 2 := by
    nlinarith [mqRadialFactor_sq (hδ_pos.le.trans hδ)]
  have hs1 : |s - 1| ≤ M * c ^ 2 * h ^ 2 := by
    have hmul : |s - 1| * |s + 1| = |σ| * c ^ 2 * h ^ 2 := by
      rw [← abs_mul, hsq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c),
        abs_of_nonneg (sq_nonneg h)]
    have hbd : |s - 1| * 1 ≤ M * c ^ 2 * h ^ 2 := by
      calc |s - 1| * 1 ≤ |s - 1| * |s + 1| :=
            mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith)
              (abs_nonneg _)
        _ = |σ| * c ^ 2 * h ^ 2 := hmul
        _ ≤ M * c ^ 2 * h ^ 2 := by gcongr
    linarith
  rw [show 1 / s - 1 = (1 - s) / s by field_simp [hs_pos.ne'], abs_div,
    abs_of_pos hs_pos, abs_sub_comm]
  calc |s - 1| / s ≤ (M * c ^ 2 * h ^ 2) / Real.sqrt δ :=
        div_le_div₀ (by positivity) hs1 (Real.sqrt_pos.mpr hδ_pos) hs_lo
    _ = (M * c ^ 2 / Real.sqrt δ) * h ^ 2 := by ring

private lemma mqStage_bounds {u : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    {a b M_σ R_u : ℝ} (c R_q : ℝ) {N₀ : ℕ} (hab : a ≤ b) (hN₀ : 0 < N₀)
    (hRu : 0 ≤ R_u) (hRq : 0 ≤ R_q)
    (hu_bd : ∀ t ∈ Set.Icc a b, |u t| ≤ R_u)
    (hq_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b → |q t h| ≤ R_q)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hsmall : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → max M_σ 0 * c ^ 2 * h ^ 2 ≤ 1 / 2) :
    ∃ K_rad ≥ 0, ∃ K_y ≥ 0,
      ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
        |(u t + h * q t h) * mqRadialFactor (σ t) c h - (u t + h * q t h)| ≤ K_rad * h ^ 2 ∧
        |(u t + h * q t h) * mqRadialFactor (σ t) c h - u t| ≤ K_y * h := by
  have hB : 0 ≤ b - a := sub_nonneg.mpr hab
  set M_σ' := max M_σ 0
  have hMσ' : 0 ≤ M_σ' := le_max_right _ _
  set K_rad := (R_u + (b - a) * R_q) * (M_σ' * c ^ 2)
  set K_y := K_rad * (b - a) + R_q
  refine ⟨K_rad, by positivity, K_y, by positivity, fun t h hh hh_max ht ↦ ?_⟩
  have hh_B : h ≤ b - a := hh_max.trans (div_le_self hB (Nat.one_le_cast.mpr hN₀))
  have hrad := abs_mqRadialFactor_sub_one_le (c := c)
    ((hσ t ht).trans (le_max_left M_σ 0)) (hsmall h hh hh_max)
  have harg : |u t + h * q t h| ≤ R_u + (b - a) * R_q := by
    calc |u t + h * q t h| ≤ |u t| + |h * q t h| := abs_add_le _ _
      _ = |u t| + h * |q t h| := by rw [abs_mul, abs_of_nonneg hh]
      _ ≤ R_u + (b - a) * R_q := add_le_add (hu_bd t ht)
          (mul_le_mul hh_B (hq_bd t h hh hh_max ht) (abs_nonneg _) hB)
  have hdiff : |(u t + h * q t h) * mqRadialFactor (σ t) c h - (u t + h * q t h)| ≤
      K_rad * h ^ 2 := by
    rw [show (u t + h * q t h) * mqRadialFactor (σ t) c h - (u t + h * q t h) =
        (u t + h * q t h) * (mqRadialFactor (σ t) c h - 1) by ring, abs_mul]
    exact (mul_le_mul harg hrad (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbd : |(u t + h * q t h) * mqRadialFactor (σ t) c h - u t| ≤ K_y * h := by
    have hsp : (u t + h * q t h) * mqRadialFactor (σ t) c h - u t =
        ((u t + h * q t h) * mqRadialFactor (σ t) c h - (u t + h * q t h)) +
          h * q t h := by ring
    calc _ ≤ _ := hsp ▸ abs_add_le _ _
      _ ≤ K_rad * h ^ 2 + h * R_q := by
          rw [abs_mul, abs_of_nonneg hh]
          exact add_le_add hdiff (mul_le_mul_of_nonneg_left (hq_bd t h hh hh_max ht) hh)
      _ = K_rad * h * h + R_q * h := by ring
      _ ≤ K_rad * (b - a) * h + R_q * h := by gcongr
      _ = K_y * h := by ring
  exact ⟨hdiff, hbd⟩

private lemma imqStage_bounds {u : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    {a b M_σ R_u : ℝ} (c R_q : ℝ) {N₀ : ℕ} (hab : a ≤ b) (hN₀ : 0 < N₀)
    (hRu : 0 ≤ R_u) (hRq : 0 ≤ R_q)
    (hu_bd : ∀ t ∈ Set.Icc a b, |u t| ≤ R_u)
    (hq_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b → |q t h| ≤ R_q)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hsmall : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → max M_σ 0 * c ^ 2 * h ^ 2 ≤ 1 / 2)
    (hδ : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      1 / 2 ≤ 1 + σ t * c ^ 2 * h ^ 2) :
    ∃ K_rad ≥ 0, ∃ K_y ≥ 0,
      ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
        |(mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) -
          (u t + h * q t h)| ≤ K_rad * h ^ 2 ∧
        |(mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) - u t| ≤
          K_y * h := by
  have hB : 0 ≤ b - a := sub_nonneg.mpr hab
  set M_σ' := max M_σ 0
  have hMσ' : 0 ≤ M_σ' := le_max_right _ _
  set K_rad := (M_σ' * c ^ 2) * (b - a) * R_q + R_u * (M_σ' * c ^ 2 / Real.sqrt (1 / 2))
  set K_y := K_rad * (b - a) + R_q
  refine ⟨K_rad, by positivity, K_y, by positivity, fun t h hh hh_max ht ↦ ?_⟩
  have hh_B : h ≤ b - a := hh_max.trans (div_le_self hB (Nat.one_le_cast.mpr hN₀))
  have hσt : |σ t| ≤ M_σ' := (hσ t ht).trans (le_max_left M_σ 0)
  have hrad := abs_mqRadialFactor_sub_one_le (c := c) hσt (hsmall h hh hh_max)
  have hinv := abs_inv_mqRadialFactor_sub_one_le hσt (by positivity : (0 : ℝ) < 1 / 2)
    (hδ t h hh hh_max ht)
  have hdiff : |(mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) -
      (u t + h * q t h)| ≤ K_rad * h ^ 2 := by
    have hsp : (mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) -
        (u t + h * q t h) = (mqRadialFactor (σ t) c h - 1) * h * q t h +
          u t * (1 / mqRadialFactor (σ t) c h - 1) := by ring
    have t1 : |(mqRadialFactor (σ t) c h - 1) * h * q t h| ≤
        (M_σ' * c ^ 2) * (b - a) * R_q * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      have hq := hq_bd t h hh hh_max ht
      calc _ ≤ (M_σ' * c ^ 2 * h ^ 2) * (b - a) * R_q := by gcongr
        _ = _ := by ring
    have t2 : |u t * (1 / mqRadialFactor (σ t) c h - 1)| ≤
        R_u * (M_σ' * c ^ 2 / Real.sqrt (1 / 2)) * h ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hu_bd t ht) hinv (abs_nonneg _) hRu).trans_eq (by ring)
    calc _ ≤ _ := hsp ▸ abs_add_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ = K_rad * h ^ 2 := by ring
  have hbd : |(mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) - u t| ≤
      K_y * h := by
    have hsp : (mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) - u t =
        ((mqRadialFactor (σ t) c h * h * q t h + u t / mqRadialFactor (σ t) c h) -
          (u t + h * q t h)) + h * q t h := by ring
    calc _ ≤ _ := hsp ▸ abs_add_le _ _
      _ ≤ K_rad * h ^ 2 + h * R_q := by
          rw [abs_mul, abs_of_nonneg hh]
          exact add_le_add hdiff (mul_le_mul_of_nonneg_left (hq_bd t h hh hh_max ht) hh)
      _ = K_rad * h * h + R_q * h := by ring
      _ ≤ K_rad * (b - a) * h + R_q * h := by gcongr
      _ = K_y * h := by ring
  exact ⟨hdiff, hbd⟩

private lemma stage_f_bound_of_cont {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {y : ℝ → ℝ → ℝ}
    {a b R_u K_y : ℝ} (c : ℝ) {N₀ : ℕ} (hab : a ≤ b) (hN₀ : 0 < N₀)
    (hf_cont : Continuous (Function.uncurry f)) (hKy : 0 ≤ K_y)
    (hu_bd : ∀ t ∈ Set.Icc a b, |u t| ≤ R_u)
    (hy_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y t h - u t| ≤ K_y * h) :
    ∃ R_k ≥ 0, ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |f (t + c * h) (y t h)| ≤ R_k := by
  have hB : 0 ≤ b - a := sub_nonneg.mpr hab
  set K_box : Set (ℝ × ℝ) :=
    Set.Icc (a - |c| * (b - a)) (b + |c| * (b - a)) ×ˢ
      Set.Icc (-(R_u + K_y * (b - a))) (R_u + K_y * (b - a))
  obtain ⟨R_k, hRk⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact K_box).exists_bound_of_continuousOn
      hf_cont.continuousOn
  refine ⟨max R_k 0, le_max_right _ _, fun t h hh hh_max ht ↦ ?_⟩
  have hh_B : h ≤ b - a := hh_max.trans (div_le_self hB (Nat.one_le_cast.mpr hN₀))
  have ht_ch : |c * h| ≤ |c| * (b - a) := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hh_B (abs_nonneg c)
  have hy1 : |y t h| ≤ |u t| + |y t h - u t| := by
    simpa only [add_sub_cancel] using abs_add_le (u t) (y t h - u t)
  have hy_abs : |y t h| ≤ R_u + K_y * (b - a) :=
    hy1.trans (add_le_add (hu_bd t ht)
      ((hy_bd t h hh hh_max ht).trans (mul_le_mul_of_nonneg_left hh_B hKy)))
  have hmem : (t + c * h, y t h) ∈ K_box :=
    ⟨⟨by linarith [ht.1, (abs_le.mp ht_ch).1], by linarith [ht.2, (abs_le.mp ht_ch).2]⟩,
     ⟨(abs_le.mp hy_abs).1, (abs_le.mp hy_abs).2⟩⟩
  exact (hRk _ hmem).trans (le_max_left _ _)

private lemma imq_step_cutoff (M_σ c a b : ℝ) :
    let N₀ := Nat.ceil (2 * max M_σ 0 * c ^ 2 * (b - a) ^ 2) + 1
    0 < N₀ ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → max M_σ 0 * c ^ 2 * h ^ 2 ≤ 1 / 2) ∧
      (∀ s h : ℝ, |s| ≤ M_σ → 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
        1 / 2 ≤ 1 + s * c ^ 2 * h ^ 2) := by
  set N₀ := Nat.ceil (2 * max M_σ 0 * c ^ 2 * (b - a) ^ 2) + 1
  have hsmall : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
      max M_σ 0 * c ^ 2 * h ^ 2 ≤ 1 / 2 := fun h hh hh_max ↦ by
    have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hN_sq : (N₀ : ℝ) ≤ (N₀ : ℝ) ^ 2 := le_self_pow₀ hN1 (by decide)
    have hceil : 2 * max M_σ 0 * c ^ 2 * (b - a) ^ 2 ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hh_sq : h ^ 2 ≤ (b - a) ^ 2 / (N₀ : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ hh hh_max 2
      rwa [div_pow] at hsq
    have hMσ' : 0 ≤ max M_σ 0 := le_max_right _ _
    calc max M_σ 0 * c ^ 2 * h ^ 2
        ≤ max M_σ 0 * c ^ 2 * ((b - a) ^ 2 / (N₀ : ℝ) ^ 2) := by gcongr
      _ = (2 * max M_σ 0 * c ^ 2 * (b - a) ^ 2) / (2 * (N₀ : ℝ) ^ 2) := by ring
      _ ≤ (N₀ : ℝ) ^ 2 / (2 * (N₀ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hceil.trans hN_sq) (by positivity)
      _ = 1 / 2 := by have := hN_pos.ne'; field_simp
  refine ⟨Nat.succ_pos _, hsmall, fun s h hs hh hh_max ↦ ?_⟩
  have hbound := hsmall h hh hh_max
  have hneg : -max M_σ 0 ≤ s := by linarith [(abs_le.mp hs).1, le_max_left M_σ 0]
  have hmul : (-max M_σ 0) * (c ^ 2 * h ^ 2) ≤ s * (c ^ 2 * h ^ 2) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  linarith

private lemma rbfRKGridIterate_zero_step {step : ℝ → ℝ → ℝ → ℝ}
    (hstep0 : ∀ t v : ℝ, step t 0 v = v) (a v₀ : ℝ) (n : ℕ) :
    rbfRKGridIterate step a 0 v₀ n = v₀ := by
  induction n with | zero => simp | succ n ih => simp [ih, hstep0]

private lemma tendsto_inv_nat_sq_zero (B : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (B / (N : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ B / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using h1.pow 2

/-- **Theorem 4.1 (`arXiv:2507.14474`, global $\mathcal{O}(h^2)$ bound for MQ-RK2)**:
if $f \in C^2(\mathbb{R}^2)$ is globally Lipschitz in $u$, $u'(t) = f(t, u(t))$ on $[a, b]$,
$|\sigma(t)| \le M_\sigma$ on $[a, b]$, and $a_{21} = c_2$, $b_1 + b_2 = 1$, $b_2 c_2 = 1/2$,
then there exist $N_0 > 0$ (ensuring $1 + \sigma(t_m) c_2^2 h^2 \ge 1/2$) and $C \ge 0$ such that
$|u(t_n) - v_n| \le C ((b - a) / N)^2$ uniformly for all $N \ge N_0$ and $0 \le n \le N$. -/
theorem theorem_4_1_mqRK2_order_two {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 2 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hnc : a₂₁ = c₂) (hb : b₁ + b₂ = 1) (h1 : b₂ * c₂ = 1 / 2) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
          a ((b - a) / (N : ℝ)) (u a) n| ≤ C * ((b - a) / (N : ℝ)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, Nat.one_pos, 0, le_rfl, fun N _ n _ ↦ ?_⟩
    simp only [sub_self, zero_div, uniformGridPoint_def, mul_zero, add_zero]
    rw [rbfRKGridIterate_zero_step (fun t v ↦ by simp [mqRK2Step_apply])]
    simp
  set N₀ := Nat.ceil (2 * max M_σ 0 * a₂₁ ^ 2 * (b - a) ^ 2) + 1
  obtain ⟨hN₀, hsmall, _⟩ := imq_step_cutoff M_σ a₂₁ a b
  obtain ⟨R_u, hRu, R_f, _, hu_bd⟩ := uniform_u_bounds hu_ode hf_smooth.continuous
  let y₂ : ℝ → ℝ → ℝ := fun t h ↦ (u t + h * (a₂₁ * f t (u t))) * mqRadialFactor (σ t) a₂₁ h
  obtain ⟨K_rad, hK_rad, K_y, hK_y, hy_stg⟩ := mqStage_bounds (q := fun t _ ↦ a₂₁ * f t (u t))
    a₂₁ (|a₂₁| * R_f) hab_lt.le hN₀ hRu (by positivity)
    (fun t ht ↦ (hu_bd t ht).1)
    (fun t _ _ _ ht ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
    hσ hsmall
  obtain ⟨C_τ, hC_τ, hloc⟩ := rk2_uniform_truncation_core
    (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v) y₂
    hab_lt hN₀ hf_smooth hu_ode hnc hb h1 hK_rad hK_y
    (fun t h hh_pos _ ↦ by
      rw [mqRK2Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_pos.ne']
      simp [y₂, mul_assoc])
    (fun t h hh hh_max ht ↦ by
      simpa only [y₂, mul_assoc] using (hy_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by
      simpa only [y₂, mul_assoc] using (hy_stg t h hh hh_max ht).2)
  refine ⟨N₀, hN₀, (b - a) * Real.exp (mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b * (b - a)) * C_τ,
    by have : 0 ≤ b - a := sub_nonneg.mpr hab_lt.le; positivity, fun N hN_ge n hn ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  let τ : ℕ → ℝ := fun _ ↦ C_τ * ((b - a) / (N : ℝ)) ^ 2
  refine mqRK2_global_error_le_of_order (τ := τ) (p := 2) hab_lt.le hN hn hL hf_lip
    (fun m hm ↦ hσ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm)) hC_τ ?_
    (fun m _ ↦ by
      dsimp only [τ]
      rw [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))])
  intro m hm
  have hm_bd := hloc N hN_ge m hm
  dsimp only [τ]
  rwa [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))]

/-- **Theorem 4.1 (`arXiv:2507.14474`, uniform convergence of MQ-RK2)**:
under the hypotheses of `theorem_4_1_mqRK2_order_two`, the global error tends to `0` as
`N → ∞`. -/
theorem theorem_4_1_mqRK2_convergence {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 2 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hnc : a₂₁ = c₂) (hb : b₁ + b₂ = 1) (h1 : b₂ * c₂ = 1 / 2)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) := by
  obtain ⟨N₀, _, C, _, hbd⟩ :=
    theorem_4_1_mqRK2_order_two hab hL hf_smooth hf_lip hu_ode hσ hnc hb h1
  refine tendsto_zero_of_eventually_le_const_mul C (fun _ ↦ abs_nonneg _) ?_
    (tendsto_inv_nat_sq_zero (b - a))
  filter_upwards [Filter.eventually_ge_atTop N₀, hn] with N hN hnN
  exact hbd N hN (n N) hnN

/-- **Theorem 4.2 (`arXiv:2507.14474`, global $\mathcal{O}(h^2)$ bound for MQ-RK3)**:
if $f \in C^3(\mathbb{R}^2)$ is globally Lipschitz in $u$, $u'(t) = f(t, u(t))$ on $[a, b]$,
$|\sigma_2(t)|, |\sigma_3(t)| \le M_\sigma$ on $[a, b]$, and the third-order Butcher conditions
(`a₂₁ = c₂`, `a₃₁ + a₃₂ = c₃`, `∑ b = 1`, `∑ b c = 1/2`, `∑ b c² = 1/3`, `a₃₂ b₃ c₂ = 1/6`) hold,
then there exist $N_0 > 0$ (ensuring $1 + \sigma_k(t_m) c_k^2 h^2 \ge 1/2$) and $C \ge 0$ such
that $|u(t_n) - v_n| \le C ((b - a) / N)^2$ uniformly for all $N \ge N_0$ and $0 \le n \le N$. -/
theorem theorem_4_2_mqRK3_order_two {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 3 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
        rbfRKGridIterate
          (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
          a ((b - a) / (N : ℝ)) (u a) n| ≤ C * ((b - a) / (N : ℝ)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, Nat.one_pos, 0, le_rfl, fun N _ n _ ↦ ?_⟩
    simp only [sub_self, zero_div, uniformGridPoint_def, mul_zero, add_zero]
    rw [rbfRKGridIterate_zero_step (fun t v ↦ by simp [mqRK3Step_apply])]
    simp
  set c_max := max |c₂| |c₃|
  have hc_max_nn : 0 ≤ c_max := le_max_of_le_left (abs_nonneg c₂)
  set N₀ := Nat.ceil (2 * max M_σ 0 * c_max ^ 2 * (b - a) ^ 2) + 1
  obtain ⟨hN₀, hsmall_max, _⟩ := imq_step_cutoff M_σ c_max a b
  have hsmall₂ : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
      max M_σ 0 * c₂ ^ 2 * h ^ 2 ≤ 1 / 2 := fun h hh hh_max ↦ by
    have hc₂ : c₂ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_left |c₂| |c₃|)
    have hbd := hsmall_max h hh hh_max
    have hM : 0 ≤ max M_σ 0 := le_max_right _ _
    have hhh : 0 ≤ h ^ 2 := sq_nonneg h
    exact (by gcongr : max M_σ 0 * c₂ ^ 2 * h ^ 2 ≤ max M_σ 0 * c_max ^ 2 * h ^ 2).trans hbd
  have hsmall₃ : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
      max M_σ 0 * c₃ ^ 2 * h ^ 2 ≤ 1 / 2 := fun h hh hh_max ↦ by
    have hc₃ : c₃ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_right |c₂| |c₃|)
    have hbd := hsmall_max h hh hh_max
    have hM : 0 ≤ max M_σ 0 := le_max_right _ _
    have hhh : 0 ≤ h ^ 2 := sq_nonneg h
    exact (by gcongr : max M_σ 0 * c₃ ^ 2 * h ^ 2 ≤ max M_σ 0 * c_max ^ 2 * h ^ 2).trans hbd
  obtain ⟨R_u, hRu, R_f, _, hu_bd⟩ := uniform_u_bounds hu_ode hf_smooth.continuous
  let y₂ : ℝ → ℝ → ℝ := fun t h ↦ (u t + h * (a₂₁ * f t (u t))) * mqRadialFactor (σ₂ t) c₂ h
  obtain ⟨K_rad2, hK_rad2, K_y2, hK_y2, hy₂_stg⟩ :=
    mqStage_bounds (q := fun t _ ↦ a₂₁ * f t (u t)) c₂ (|a₂₁| * R_f) hab_lt.le hN₀
      hRu (by positivity) (fun t ht ↦ (hu_bd t ht).1)
      (fun t _ _ _ ht ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
      hσ₂ hsmall₂
  obtain ⟨R_k2, _, hk₂_bd⟩ := stage_f_bound_of_cont (y := y₂) c₂ hab_lt.le hN₀
    hf_smooth.continuous hK_y2 (fun t ht ↦ (hu_bd t ht).1)
    (fun t h hh hh_max ht ↦ (hy₂_stg t h hh hh_max ht).2)
  let q₃ : ℝ → ℝ → ℝ := fun t h ↦ a₃₁ * f t (u t) + a₃₂ * f (t + c₂ * h) (y₂ t h)
  let y₃ : ℝ → ℝ → ℝ := fun t h ↦ (u t + h * q₃ t h) * mqRadialFactor (σ₃ t) c₃ h
  have hq₃_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |q₃ t h| ≤ |a₃₁| * R_f + |a₃₂| * R_k2 := fun t h hh hh_max ht ↦ by
    dsimp only [q₃]
    calc |a₃₁ * f t (u t) + a₃₂ * f (t + c₂ * h) (y₂ t h)|
        ≤ |a₃₁| * |f t (u t)| + |a₃₂| * |f (t + c₂ * h) (y₂ t h)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a₃₁| * R_f + |a₃₂| * R_k2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hk₂_bd t h hh hh_max ht) (abs_nonneg _))
  obtain ⟨K_rad3, hK_rad3, K_y3, hK_y3, hy₃_stg⟩ :=
    mqStage_bounds (q := q₃) c₃ (|a₃₁| * R_f + |a₃₂| * R_k2) hab_lt.le hN₀
      hRu (by positivity) (fun t ht ↦ (hu_bd t ht).1) hq₃_bd hσ₃ hsmall₃
  obtain ⟨C_τ, hC_τ, hloc⟩ := rk3_uniform_truncation_core
    (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v) y₂ y₃
    hab_lt hN₀ hf_smooth hu_ode hnc₂ hnc₃ hb h1 h2 h3 hK_rad2 hK_rad3 hK_y2 hK_y3
    (fun t h hh_pos _ ↦ by
      rw [mqRK3Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_pos.ne']
      simp [y₂, y₃, q₃, mul_assoc])
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy₂_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by simpa only [y₃, q₃, mul_assoc] using (hy₃_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy₂_stg t h hh hh_max ht).2)
    (fun t h hh hh_max ht ↦ by simpa only [y₃, q₃, mul_assoc] using (hy₃_stg t h hh hh_max ht).2)
  refine ⟨N₀, hN₀, (b - a) *
      Real.exp (mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b * (b - a)) * C_τ,
    by have : 0 ≤ b - a := sub_nonneg.mpr hab_lt.le; positivity, fun N hN_ge n hn ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  let τ : ℕ → ℝ := fun _ ↦ C_τ * ((b - a) / (N : ℝ)) ^ 2
  refine mqRK3_global_error_le_of_order (τ := τ) (p := 2) hab_lt.le hN hn hL hf_lip
    (fun m hm ↦ hσ₂ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm))
    (fun m hm ↦ hσ₃ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm)) hC_τ ?_
    (fun m _ ↦ by dsimp only [τ]; rw [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))])
  intro m hm
  have hm_bd := hloc N hN_ge m hm
  dsimp only [τ]
  rwa [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))]

/-- **Theorem 4.2 (`arXiv:2507.14474`, uniform convergence of MQ-RK3)**:
under the hypotheses of `theorem_4_2_mqRK3_order_two`, the global error tends to `0` as
`N → ∞`. -/
theorem theorem_4_2_mqRK3_convergence {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 3 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate
        (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) := by
  obtain ⟨N₀, _, C, _, hbd⟩ := theorem_4_2_mqRK3_order_two hab hL hf_smooth hf_lip hu_ode hσ₂ hσ₃
    hnc₂ hnc₃ hb h1 h2 h3
  refine tendsto_zero_of_eventually_le_const_mul C (fun _ ↦ abs_nonneg _) ?_
    (tendsto_inv_nat_sq_zero (b - a))
  filter_upwards [Filter.eventually_ge_atTop N₀, hn] with N hN hnN
  exact hbd N hN (n N) hnN

/-- **Theorem 4.3 (`arXiv:2507.14474`, global $\mathcal{O}(h^2)$ bound for IMQ-RK2)**:
if $f \in C^2(\mathbb{R}^2)$ is globally Lipschitz in $u$, $u'(t) = f(t, u(t))$ on $[a, b]$,
$|\sigma(t)| \le M_\sigma$ on $[a, b]$, and $a_{21} = c_2$, $b_1 + b_2 = 1$, $b_2 c_2 = 1/2$,
then there exists $N_0 > 0$ and $C \ge 0$ such that
$|u(t_n) - v_n| \le C ((b - a) / N)^2$ uniformly for all $N \ge N_0$ and $0 \le n \le N$. -/
theorem theorem_4_3_imqRK2_order_two {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 2 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hnc : a₂₁ = c₂) (hb : b₁ + b₂ = 1) (h1 : b₂ * c₂ = 1 / 2) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
          a ((b - a) / (N : ℝ)) (u a) n| ≤ C * ((b - a) / (N : ℝ)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, Nat.one_pos, 0, le_rfl, fun N _ n _ ↦ ?_⟩
    simp only [sub_self, zero_div, uniformGridPoint_def, mul_zero, add_zero]
    rw [rbfRKGridIterate_zero_step (fun t v ↦ by simp [imqRK2Step_apply])]
    simp
  set N₀ := Nat.ceil (2 * max M_σ 0 * a₂₁ ^ 2 * (b - a) ^ 2) + 1
  obtain ⟨hN₀, hsmall, hcut⟩ := imq_step_cutoff M_σ a₂₁ a b
  obtain ⟨R_u, hRu, R_f, _, hu_bd⟩ := uniform_u_bounds hu_ode hf_smooth.continuous
  let y₂ : ℝ → ℝ → ℝ := fun t h ↦
    mqRadialFactor (σ t) a₂₁ h * h * (a₂₁ * f t (u t)) + u t / mqRadialFactor (σ t) a₂₁ h
  obtain ⟨K_rad, hK_rad, K_y, hK_y, hy_stg⟩ :=
    imqStage_bounds (q := fun t _ ↦ a₂₁ * f t (u t)) a₂₁ (|a₂₁| * R_f) hab_lt.le hN₀ hRu
      (by positivity) (fun t ht ↦ (hu_bd t ht).1)
      (fun t _ _ _ ht ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
      hσ hsmall (fun t h hh hh_max ht ↦ hcut (σ t) h (hσ t ht) hh hh_max)
  obtain ⟨C_τ, hC_τ, hloc⟩ := rk2_uniform_truncation_core
    (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v) y₂
    hab_lt hN₀ hf_smooth hu_ode hnc hb h1 hK_rad hK_y
    (fun t h hh_pos _ ↦ by
      rw [imqRK2Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_pos.ne']
      simp [y₂, mul_assoc])
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy_stg t h hh hh_max ht).2)
  refine ⟨N₀, hN₀,
    (b - a) * Real.exp (imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ (1 / 2) a b * (b - a)) * C_τ,
    by have : 0 ≤ b - a := sub_nonneg.mpr hab_lt.le; positivity, fun N hN_ge n hn ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hh_max : (b - a) / (N : ℝ) ≤ (b - a) / (N₀ : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (Nat.cast_pos.mpr hN₀)
      (Nat.cast_le.mpr hN_ge)
  let τ : ℕ → ℝ := fun _ ↦ C_τ * ((b - a) / (N : ℝ)) ^ 2
  refine imqRK2_global_error_le_of_order (τ := τ) (p := 2) hab_lt.le hN hn hL hf_lip
    (fun m hm ↦ hσ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm)) (by positivity)
    (fun m hm ↦ hcut _ _ (hσ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm))
      (grid_step_properties hab_lt.le hN).1 hh_max) hC_τ ?_
    (fun m _ ↦ by dsimp only [τ]; rw [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))])
  intro m hm
  have hm_bd := hloc N hN_ge m hm
  dsimp only [τ]
  rwa [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))]

/-- **Theorem 4.3 (`arXiv:2507.14474`, uniform convergence of IMQ-RK2)**:
under the hypotheses of `theorem_4_3_imqRK2_order_two`, the global error tends to `0` as
`N → ∞`. -/
theorem theorem_4_3_imqRK2_convergence {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 2 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hnc : a₂₁ = c₂) (hb : b₁ + b₂ = 1) (h1 : b₂ * c₂ = 1 / 2)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) := by
  obtain ⟨N₀, _, C, _, hbd⟩ := theorem_4_3_imqRK2_order_two hab hL hf_smooth hf_lip hu_ode hσ
    hnc hb h1
  refine tendsto_zero_of_eventually_le_const_mul C (fun _ ↦ abs_nonneg _) ?_
    (tendsto_inv_nat_sq_zero (b - a))
  filter_upwards [Filter.eventually_ge_atTop N₀, hn] with N hN hnN
  exact hbd N hN (n N) hnN

/-- **Theorem 4.4 (`arXiv:2507.14474`, global $\mathcal{O}(h^2)$ bound for IMQ-RK3)**:
if $f \in C^3(\mathbb{R}^2)$ is globally Lipschitz in $u$, $u'(t) = f(t, u(t))$ on $[a, b]$,
$|\sigma_2(t)|, |\sigma_3(t)| \le M_\sigma$ on $[a, b]$, and the third-order Butcher conditions
(`a₂₁ = c₂`, `a₃₁ + a₃₂ = c₃`, `∑ b = 1`, `∑ b c = 1/2`, `∑ b c² = 1/3`, `a₃₂ b₃ c₂ = 1/6`) hold,
then there exists $N_0 > 0$ and $C \ge 0$ such that
$|u(t_n) - v_n| \le C ((b - a) / N)^2$ uniformly for all $N \ge N_0$ and $0 \le n \le N$. -/
theorem theorem_4_4_imqRK3_order_two {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 3 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
        rbfRKGridIterate
          (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
          a ((b - a) / (N : ℝ)) (u a) n| ≤ C * ((b - a) / (N : ℝ)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, Nat.one_pos, 0, le_rfl, fun N _ n _ ↦ ?_⟩
    simp only [sub_self, zero_div, uniformGridPoint_def, mul_zero, add_zero]
    rw [rbfRKGridIterate_zero_step (fun t v ↦ by simp [imqRK3Step_apply])]
    simp
  set c_max := max |c₂| |c₃|
  have hc_max_nn : 0 ≤ c_max := le_max_of_le_left (abs_nonneg c₂)
  set N₀ := Nat.ceil (2 * max M_σ 0 * c_max ^ 2 * (b - a) ^ 2) + 1
  obtain ⟨hN₀, hsmall_max, hcut⟩ := imq_step_cutoff M_σ c_max a b
  have hsmall₂ : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
      max M_σ 0 * c₂ ^ 2 * h ^ 2 ≤ 1 / 2 := fun h hh hh_max ↦ by
    have hc₂ : c₂ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_left |c₂| |c₃|)
    have hbd := hsmall_max h hh hh_max
    have hM : 0 ≤ max M_σ 0 := le_max_right _ _
    have hhh : 0 ≤ h ^ 2 := sq_nonneg h
    exact (by gcongr : max M_σ 0 * c₂ ^ 2 * h ^ 2 ≤ max M_σ 0 * c_max ^ 2 * h ^ 2).trans hbd
  have hsmall₃ : ∀ h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) →
      max M_σ 0 * c₃ ^ 2 * h ^ 2 ≤ 1 / 2 := fun h hh hh_max ↦ by
    have hc₃ : c₃ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_right |c₂| |c₃|)
    have hbd := hsmall_max h hh hh_max
    have hM : 0 ≤ max M_σ 0 := le_max_right _ _
    have hhh : 0 ≤ h ^ 2 := sq_nonneg h
    exact (by gcongr : max M_σ 0 * c₃ ^ 2 * h ^ 2 ≤ max M_σ 0 * c_max ^ 2 * h ^ 2).trans hbd
  have hδ₂ : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      1 / 2 ≤ 1 + σ₂ t * c₂ ^ 2 * h ^ 2 := fun t h hh hh_max ht ↦ by
    have hc₂ : c₂ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_left |c₂| |c₃|)
    have hs := hcut (σ₂ t) h (hσ₂ t ht) hh hh_max
    by_cases hneg : 0 ≤ σ₂ t
    · have : 0 ≤ σ₂ t * c₂ ^ 2 * h ^ 2 :=
        mul_nonneg (mul_nonneg hneg (sq_nonneg c₂)) (sq_nonneg h)
      linarith
    · have hlt : σ₂ t ≤ 0 := le_of_not_ge hneg
      have hsq_le : c₂ ^ 2 * h ^ 2 ≤ c_max ^ 2 * h ^ 2 :=
        mul_le_mul_of_nonneg_right hc₂ (sq_nonneg h)
      have hmul : σ₂ t * c_max ^ 2 * h ^ 2 ≤ σ₂ t * c₂ ^ 2 * h ^ 2 := by nlinarith
      linarith
  have hδ₃ : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      1 / 2 ≤ 1 + σ₃ t * c₃ ^ 2 * h ^ 2 := fun t h hh hh_max ht ↦ by
    have hc₃ : c₃ ^ 2 ≤ c_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc_max_nn]; exact le_max_right |c₂| |c₃|)
    have hs := hcut (σ₃ t) h (hσ₃ t ht) hh hh_max
    by_cases hneg : 0 ≤ σ₃ t
    · have : 0 ≤ σ₃ t * c₃ ^ 2 * h ^ 2 :=
        mul_nonneg (mul_nonneg hneg (sq_nonneg c₃)) (sq_nonneg h)
      linarith
    · have hlt : σ₃ t ≤ 0 := le_of_not_ge hneg
      have hsq_le : c₃ ^ 2 * h ^ 2 ≤ c_max ^ 2 * h ^ 2 :=
        mul_le_mul_of_nonneg_right hc₃ (sq_nonneg h)
      have hmul : σ₃ t * c_max ^ 2 * h ^ 2 ≤ σ₃ t * c₃ ^ 2 * h ^ 2 := by nlinarith
      linarith
  obtain ⟨R_u, hRu, R_f, _, hu_bd⟩ := uniform_u_bounds hu_ode hf_smooth.continuous
  let y₂ : ℝ → ℝ → ℝ := fun t h ↦
    mqRadialFactor (σ₂ t) c₂ h * h * (a₂₁ * f t (u t)) + u t / mqRadialFactor (σ₂ t) c₂ h
  obtain ⟨K_rad2, hK_rad2, K_y2, hK_y2, hy₂_stg⟩ :=
    imqStage_bounds (q := fun t _ ↦ a₂₁ * f t (u t)) c₂ (|a₂₁| * R_f) hab_lt.le hN₀ hRu
      (by positivity) (fun t ht ↦ (hu_bd t ht).1)
      (fun t _ _ _ ht ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
      hσ₂ hsmall₂ hδ₂
  obtain ⟨R_k2, _, hk₂_bd⟩ := stage_f_bound_of_cont (y := y₂) c₂ hab_lt.le hN₀
    hf_smooth.continuous hK_y2 (fun t ht ↦ (hu_bd t ht).1)
    (fun t h hh hh_max ht ↦ (hy₂_stg t h hh hh_max ht).2)
  let q₃ : ℝ → ℝ → ℝ := fun t h ↦ a₃₁ * f t (u t) + a₃₂ * f (t + c₂ * h) (y₂ t h)
  let y₃ : ℝ → ℝ → ℝ := fun t h ↦
    mqRadialFactor (σ₃ t) c₃ h * h * q₃ t h + u t / mqRadialFactor (σ₃ t) c₃ h
  have hq₃_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |q₃ t h| ≤ |a₃₁| * R_f + |a₃₂| * R_k2 := fun t h hh hh_max ht ↦ by
    dsimp only [q₃]
    calc |a₃₁ * f t (u t) + a₃₂ * f (t + c₂ * h) (y₂ t h)|
        ≤ |a₃₁| * |f t (u t)| + |a₃₂| * |f (t + c₂ * h) (y₂ t h)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a₃₁| * R_f + |a₃₂| * R_k2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu_bd t ht).2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hk₂_bd t h hh hh_max ht) (abs_nonneg _))
  obtain ⟨K_rad3, hK_rad3, K_y3, hK_y3, hy₃_stg⟩ :=
    imqStage_bounds (q := q₃) c₃ (|a₃₁| * R_f + |a₃₂| * R_k2) hab_lt.le hN₀ hRu
      (by positivity) (fun t ht ↦ (hu_bd t ht).1) hq₃_bd hσ₃ hsmall₃ hδ₃
  obtain ⟨C_τ, hC_τ, hloc⟩ := rk3_uniform_truncation_core
    (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v) y₂ y₃
    hab_lt hN₀ hf_smooth hu_ode hnc₂ hnc₃ hb h1 h2 h3 hK_rad2 hK_rad3 hK_y2 hK_y3
    (fun t h hh_pos _ ↦ by
      rw [imqRK3Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_pos.ne']
      simp [y₂, y₃, q₃, mul_assoc])
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy₂_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by simpa only [y₃, q₃, mul_assoc] using (hy₃_stg t h hh hh_max ht).1)
    (fun t h hh hh_max ht ↦ by simpa only [y₂, mul_assoc] using (hy₂_stg t h hh hh_max ht).2)
    (fun t h hh hh_max ht ↦ by simpa only [y₃, q₃, mul_assoc] using (hy₃_stg t h hh hh_max ht).2)
  refine ⟨N₀, hN₀,
    (b - a) *
      Real.exp (imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ (1 / 2) a b * (b - a)) *
      C_τ, by have : 0 ≤ b - a := sub_nonneg.mpr hab_lt.le; positivity, fun N hN_ge n hn ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hh_max : (b - a) / (N : ℝ) ≤ (b - a) / (N₀ : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (Nat.cast_pos.mpr hN₀)
      (Nat.cast_le.mpr hN_ge)
  let τ : ℕ → ℝ := fun _ ↦ C_τ * ((b - a) / (N : ℝ)) ^ 2
  refine imqRK3_global_error_le_of_order (τ := τ) (p := 2) hab_lt.le hN hn hL hf_lip
    (fun m hm ↦ hσ₂ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm))
    (fun m hm ↦ hσ₃ _ (uniformGridPoint_mem_Icc hab_lt.le hN hm)) (by positivity)
    (fun m hm ↦ hδ₂ _ _ (grid_step_properties hab_lt.le hN).1 hh_max
      (uniformGridPoint_mem_Icc hab_lt.le hN hm))
    (fun m hm ↦ hδ₃ _ _ (grid_step_properties hab_lt.le hN).1 hh_max
      (uniformGridPoint_mem_Icc hab_lt.le hN hm)) hC_τ ?_
    (fun m _ ↦ by dsimp only [τ]; rw [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))])
  intro m hm
  have hm_bd := hloc N hN_ge m hm
  dsimp only [τ]
  rwa [abs_of_nonneg (mul_nonneg hC_τ (sq_nonneg _))]

/-- **Theorem 4.4 (`arXiv:2507.14474`, uniform convergence of IMQ-RK3)**:
under the hypotheses of `theorem_4_4_imqRK3_order_two`, the global error tends to `0` as
`N → ∞`. -/
theorem theorem_4_4_imqRK3_convergence {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf_smooth : ContDiff ℝ 3 (Function.uncurry f))
    (hf_lip : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hu_ode : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate
        (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) := by
  obtain ⟨N₀, _, C, _, hbd⟩ := theorem_4_4_imqRK3_order_two hab hL hf_smooth hf_lip hu_ode hσ₂ hσ₃
    hnc₂ hnc₃ hb h1 h2 h3
  refine tendsto_zero_of_eventually_le_const_mul C (fun _ ↦ abs_nonneg _) ?_
    (tendsto_inv_nat_sq_zero (b - a))
  filter_upwards [Filter.eventually_ge_atTop N₀, hn] with N hN hnN
  exact hbd N hN (n N) hnN

end UnconditionalConvergence

end Papers.arxiv_2507_14474
