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
public import Papers.arxiv_2507_14474.UniformTaylor

/-!
# Uniform Local Truncation Cores for Explicit Two- and Three-Stage RBF-RK Methods

Uniform grid local truncation residual bounds $\mathcal{O}(h^2)$ for two- and three-stage
Runge–Kutta-type steps whose stages are $\mathcal{O}(h^2)$ radial perturbations of classical
explicit RK2 and RK3 stages, supporting Theorems 4.1–4.4 of `arXiv:2507.14474`.

## Main declarations

- `uniform_u_bounds`: uniform bounds on $|u(t)|$ and $|f(t, u(t))|$ over $[a, b]$.
- `rk2_uniform_truncation_core`: uniform $\mathcal{O}(h^2)$ truncation bound for two-stage
  perturbed RK2 schemes on $[a, b]$.
- `rk3_uniform_truncation_core`: uniform $\mathcal{O}(h^2)$ truncation bound for three-stage
  perturbed RK3 schemes on $[a, b]$.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 4):
  - Local truncation bounds for MQ-RK2/3 and IMQ-RK2/3 (`IJCMmanuscript.tex` lines 669–994).
-/

public section

namespace Papers.arxiv_2507_14474

open scoped ContDiff

/-! ### Uniform Solution Bounds and Perturbed RK2/RK3 Truncation Cores -/

section UniformTruncation

/-- Uniform bounds on $|u(t)|$ and $|f(t, u(t))|$ for an ODE solution on $[a, b]$. -/
theorem uniform_u_bounds {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hf_cont : Continuous (Function.uncurry f)) :
    ∃ R_u ≥ 0, ∃ R_f ≥ 0, ∀ t ∈ Set.Icc a b, |u t| ≤ R_u ∧ |f t (u t)| ≤ R_f := by
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hf_comp : ContinuousOn (fun t ↦ f t (u t)) (Set.Icc a b) :=
    hf_cont.comp_continuousOn (continuousOn_id.prodMk hu_cont)
  obtain ⟨R_u, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨R_f, hRf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_comp
  refine ⟨max R_u 0, le_max_right _ _, max R_f 0, le_max_right _ _, fun t ht ↦
    ⟨(hRu t ht).trans (le_max_left _ _), (hRf t ht).trans (le_max_left _ _)⟩⟩

/-- Uniform $\mathcal{O}(h^2)$ local truncation bound for a two-stage perturbed RK2 method
satisfying $a_{21} = c_2$, $b_1 + b_2 = 1$, $b_2 c_2 = 1/2$, and $\mathcal{O}(h^2)$ radial
stage perturbation. -/
theorem rk2_uniform_truncation_core {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (step : ℝ → ℝ → ℝ → ℝ) (y₂ : ℝ → ℝ → ℝ)
    {a b a₂₁ b₁ b₂ c₂ K_rad K_y : ℝ} {N₀ : ℕ} (hab : a < b) (hN₀ : 0 < N₀)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hnc : a₂₁ = c₂) (hb : b₁ + b₂ = 1) (h1 : b₂ * c₂ = 1 / 2)
    (hK_rad : 0 ≤ K_rad) (hK_y : 0 ≤ K_y)
    (hstep : ∀ t h : ℝ, 0 < h → t ∈ Set.Icc a b →
      (step t h (u t) - u t) / h = b₁ * f t (u t) + b₂ * f (t + c₂ * h) (y₂ t h))
    (hy_diff : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₂ t h - (u t + h * a₂₁ * f t (u t))| ≤ K_rad * h ^ 2)
    (hy_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₂ t h - u t| ≤ K_y * h) :
    ∃ C_τ ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ m < N,
      let h := (b - a) / (N : ℝ)
      let t_m := uniformGridPoint a h m
      |step t_m h (u t_m) - u (uniformGridPoint a h (m + 1))| ≤ h * (C_τ * h ^ 2) := by
  set F := Function.uncurry f
  obtain ⟨C_u, hCu, hode⟩ := uniform_ode_taylor2 hab hf hu
  obtain ⟨R_u, _, R_f, _, hu_bd⟩ := uniform_u_bounds hu hf.continuous
  set t_lo := a - |c₂| * (b - a)
  set t_hi := b + |c₂| * (b - a)
  set u_lo := -(R_u + K_y * (b - a))
  set u_hi := R_u + K_y * (b - a)
  obtain ⟨M₂, hM₂, hF⟩ := uniform_stage_taylor1 hf t_lo t_hi u_lo u_hi
  have hD_fu : Continuous (fun z ↦ fderiv ℝ F z (0, 1)) :=
    (contDiff_fderiv_apply (n := 1) hf (0, 1)).continuous
  obtain ⟨M_fu, hM_fu⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi)).exists_bound_of_continuousOn
    hD_fu.continuousOn
  set C_fu := max M_fu 0
  set C_τ := C_u + |b₂| * (K_rad * C_fu + M₂ * (|c₂| + K_y) ^ 2)
  refine ⟨C_τ, by positivity, fun N hN_ge m hm ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  obtain ⟨hh, hh_le, _⟩ := grid_step_properties hab.le hN
  have hh_max : (b - a) / (N : ℝ) ≤ (b - a) / (N₀ : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (Nat.cast_pos.mpr hN₀)
      (Nat.cast_le.mpr hN_ge)
  have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  set h := (b - a) / (N : ℝ)
  set t_m := uniformGridPoint a h m
  have ht_m : t_m ∈ Set.Icc a b := uniformGridPoint_mem_Icc hab.le hN hm
  have ht_next : t_m + h ∈ Set.Icc a b := by
    rw [← uniformGridPoint_succ, uniformGridPoint_def]
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (m + 1)) hh],
      by have hm1 : ((m + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hm
         linarith [mul_le_mul_of_nonneg_right hm1 hh]⟩
  have hbox₀ : (t_m, u t_m) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi :=
    ⟨⟨by linarith [ht_m.1, mul_nonneg (abs_nonneg c₂) (sub_pos.mpr hab).le],
      by linarith [ht_m.2, mul_nonneg (abs_nonneg c₂) (sub_pos.mpr hab).le]⟩,
     ⟨by linarith [(abs_le.mp (hu_bd t_m ht_m).1).1, mul_nonneg hK_y (sub_pos.mpr hab).le],
      by linarith [(abs_le.mp (hu_bd t_m ht_m).1).2, mul_nonneg hK_y (sub_pos.mpr hab).le]⟩⟩
  set Δt := c₂ * h
  set Δy := y₂ t_m h - u t_m
  have hΔt : |Δt| ≤ |c₂| * (b - a) := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hh_le (abs_nonneg c₂)
  have hΔy_bd : |Δy| ≤ K_y * h := hy_bd t_m h hh hh_max ht_m
  have hbox₁ : (t_m + Δt, u t_m + Δy) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi :=
    ⟨⟨by linarith [ht_m.1, (abs_le.mp hΔt).1], by linarith [ht_m.2, (abs_le.mp hΔt).2]⟩,
     ⟨by linarith [(abs_le.mp (hu_bd t_m ht_m).1).1, (abs_le.mp hΔy_bd).1,
          mul_le_mul_of_nonneg_left hh_le hK_y],
      by linarith [(abs_le.mp (hu_bd t_m ht_m).1).2, (abs_le.mp hΔy_bd).2,
          mul_le_mul_of_nonneg_left hh_le hK_y]⟩⟩
  have hstage := hF t_m (u t_m) Δt Δy hbox₀ hbox₁
  have hΔy_rad : |Δy - h * a₂₁ * f t_m (u t_m)| ≤ K_rad * h ^ 2 := by
    rw [show Δy - h * a₂₁ * f t_m (u t_m) = y₂ t_m h - (u t_m + h * a₂₁ * f t_m (u t_m)) by
      dsimp only [Δy]; ring]
    exact hy_diff t_m h hh hh_max ht_m
  set ft := fderiv ℝ F (t_m, u t_m) (1, 0)
  set fu := fderiv ℝ F (t_m, u t_m) (0, 1)
  set f₀ := f t_m (u t_m)
  have hfu_bd : |fu| ≤ C_fu := (hM_fu (t_m, u t_m) hbox₀).trans (le_max_left _ _)
  have hk₂_bd : |f (t_m + c₂ * h) (y₂ t_m h) - (f₀ + h * c₂ * (ft + f₀ * fu))| ≤
      (K_rad * C_fu + M₂ * (|c₂| + K_y) ^ 2) * h ^ 2 := by
    have hsplit : f (t_m + c₂ * h) (y₂ t_m h) - (f₀ + h * c₂ * (ft + f₀ * fu)) =
        (f (t_m + Δt) (u t_m + Δy) - (f₀ + Δt * ft + Δy * fu)) +
          (Δy - h * a₂₁ * f₀) * fu := by
      dsimp only [Δt, Δy, f₀]; rw [hnc, add_sub_cancel]; ring
    have hrem1 : |f (t_m + Δt) (u t_m + Δy) - (f₀ + Δt * ft + Δy * fu)| ≤
        M₂ * (|c₂| + K_y) ^ 2 * h ^ 2 := by
      refine hstage.trans ?_
      have hsum : |Δt| + |Δy| ≤ (|c₂| + K_y) * h := by
        calc |Δt| + |Δy| = |c₂| * h + |Δy| := by rw [abs_mul, abs_of_nonneg hh]
          _ ≤ |c₂| * h + K_y * h := add_le_add le_rfl hΔy_bd
          _ = (|c₂| + K_y) * h := by ring
      have hsq : (|Δt| + |Δy|) ^ 2 ≤ ((|c₂| + K_y) * h) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
      exact (mul_le_mul_of_nonneg_left hsq hM₂).trans_eq (by ring)
    have hrem2 : |(Δy - h * a₂₁ * f₀) * fu| ≤ K_rad * C_fu * h ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hΔy_rad hfu_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc _ ≤ _ := hsplit ▸ abs_add_le _ _
      _ ≤ M₂ * (|c₂| + K_y) ^ 2 * h ^ 2 + K_rad * C_fu * h ^ 2 := add_le_add hrem1 hrem2
      _ = (K_rad * C_fu + M₂ * (|c₂| + K_y) ^ 2) * h ^ 2 := by ring
  have hode_m : |(u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * (ft + f₀ * fu))| ≤
      C_u * h ^ 2 := by
    have ho := hode t_m h hh ht_m ht_next
    have hid : (u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * (ft + f₀ * fu)) =
        (u (t_m + h) - (u t_m + h * f t_m (u t_m) +
          (1 / 2 : ℝ) * h ^ 2 * odeFlowD F F (t_m, u t_m))) / h := by
      rw [odeFlowD_apply]
      dsimp only [F, Function.uncurry_apply_pair, ft, fu, f₀]
      field_simp [hh_pos.ne']
      ring
    rw [hid, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    exact ho.trans_eq (by ring)
  have hid_alg : (f₀ + (1 / 2 : ℝ) * h * (ft + f₀ * fu)) -
      (b₁ * f₀ + b₂ * (f₀ + h * c₂ * (ft + f₀ * fu))) = 0 := by
    have hb' : 1 - (b₁ + b₂) = 0 := by linarith
    have h1' : 1 / 2 - b₂ * c₂ = 0 := by linarith
    calc _ = (1 - (b₁ + b₂)) * f₀ + (1 / 2 - b₂ * c₂) * h * (ft + f₀ * fu) := by ring
      _ = 0 := by rw [hb', h1']; ring
  have hres : |(u (t_m + h) - u t_m) / h -
      (step t_m h (u t_m) - u t_m) / h| ≤ C_τ * h ^ 2 := by
    rw [hstep t_m h hh_pos ht_m]
    have hsplit : (u (t_m + h) - u t_m) / h - (b₁ * f₀ + b₂ * f (t_m + c₂ * h) (y₂ t_m h)) =
        ((u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * (ft + f₀ * fu))) -
          b₂ * (f (t_m + c₂ * h) (y₂ t_m h) - (f₀ + h * c₂ * (ft + f₀ * fu))) := by
      rw [← sub_eq_zero] at hid_alg ⊢; rw [← hid_alg]; ring
    calc _ ≤ |(u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * (ft + f₀ * fu))| +
          |b₂ * (f (t_m + c₂ * h) (y₂ t_m h) - (f₀ + h * c₂ * (ft + f₀ * fu)))| :=
          hsplit ▸ abs_sub _ _
      _ ≤ C_u * h ^ 2 + |b₂| * ((K_rad * C_fu + M₂ * (|c₂| + K_y) ^ 2) * h ^ 2) := by
          rw [abs_mul]; exact add_le_add hode_m (mul_le_mul_of_nonneg_left hk₂_bd (abs_nonneg _))
      _ = C_τ * h ^ 2 := by ring
  dsimp only
  rw [uniformGridPoint_succ]
  rw [show step t_m h (u t_m) - u (t_m + h) =
      -(h * ((u (t_m + h) - u t_m) / h - (step t_m h (u t_m) - u t_m) / h)) by
    field_simp [hh_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hh_pos]
  exact mul_le_mul_of_nonneg_left hres hh_pos.le

private lemma exists_nonneg_bound_on {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∃ C ≥ 0, ∀ z ∈ K, |g z| ≤ C := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩

private lemma rk_stage_quad_remainder {f_stage f₀ ft fu ftt ftu fuu coeff₂ c Δt Δy e η h B
    M₃ R_f K_y K_e K_eta C_fu C_ftu C_fuu : ℝ} (hh : 0 ≤ h) (hh_le : h ≤ B)
    (hM₃ : 0 ≤ M₃) (hRf : 0 ≤ R_f) (hKy : 0 ≤ K_y) (hKe : 0 ≤ K_e) (hKeta : 0 ≤ K_eta)
    (hΔt_eq : Δt = c * h) (he_eq : e = Δy - h * c * f₀ - h ^ 2 * coeff₂)
    (hη_eq : η = Δy - h * c * f₀)
    (htay : |f_stage - (f₀ + (Δt * ft + Δy * fu) +
      (1 / 2 : ℝ) * (Δt ^ 2 * ftt + 2 * Δt * Δy * ftu + Δy ^ 2 * fuu))| ≤ M₃ * (|Δt| + |Δy|) ^ 3)
    (hΔy : |Δy| ≤ K_y * h) (he : |e| ≤ K_e * h ^ 2) (hη : |η| ≤ K_eta * h ^ 2)
    (hf₀ : |f₀| ≤ R_f) (hfu : |fu| ≤ C_fu) (hftu : |ftu| ≤ C_ftu) (hfuu : |fuu| ≤ C_fuu) :
    |f_stage - (f₀ + h * c * (ft + f₀ * fu) +
      h ^ 2 * (coeff₂ * fu + (1 / 2 : ℝ) * c ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)))| ≤
      (M₃ * (|c| + K_y) ^ 3 * B + K_e * C_fu +
        |c| * K_eta * C_ftu * B + (K_y + |c| * R_f) * K_eta * C_fuu * B) * h ^ 2 := by
  have hB : 0 ≤ B := hh.trans hh_le
  have hsplit : f_stage - (f₀ + h * c * (ft + f₀ * fu) +
      h ^ 2 * (coeff₂ * fu + (1 / 2 : ℝ) * c ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu))) =
      (f_stage - (f₀ + (Δt * ft + Δy * fu) +
        (1 / 2 : ℝ) * (Δt ^ 2 * ftt + 2 * Δt * Δy * ftu + Δy ^ 2 * fuu))) +
      e * fu + Δt * η * ftu + (1 / 2 : ℝ) * (Δy + h * c * f₀) * η * fuu := by
    rw [hΔt_eq, he_eq, hη_eq]
    ring
  have t1 : |f_stage - (f₀ + (Δt * ft + Δy * fu) +
      (1 / 2 : ℝ) * (Δt ^ 2 * ftt + 2 * Δt * Δy * ftu + Δy ^ 2 * fuu))| ≤
      M₃ * (|c| + K_y) ^ 3 * B * h ^ 2 := by
    have hsum : |Δt| + |Δy| ≤ (|c| + K_y) * h := by
      rw [hΔt_eq, abs_mul, abs_of_nonneg hh]
      linarith
    have h3' := pow_le_pow_left₀ (by positivity) hsum 3
    calc _ ≤ M₃ * ((|c| + K_y) * h) ^ 3 := htay.trans (mul_le_mul_of_nonneg_left h3' hM₃)
      _ = M₃ * (|c| + K_y) ^ 3 * h * h ^ 2 := by ring
      _ ≤ M₃ * (|c| + K_y) ^ 3 * B * h ^ 2 := by
          have h0 : 0 ≤ M₃ * (|c| + K_y) ^ 3 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le h0) (sq_nonneg h)
  have t2 : |e * fu| ≤ K_e * C_fu * h ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul he hfu (abs_nonneg _) (mul_nonneg hKe (sq_nonneg h))).trans_eq (by ring)
  have t3 : |Δt * η * ftu| ≤ |c| * K_eta * C_ftu * B * h ^ 2 := by
    rw [abs_mul, abs_mul, hΔt_eq, abs_mul, abs_of_nonneg hh]
    have hch : |c| * h ≤ |c| * B := mul_le_mul_of_nonneg_left hh_le (abs_nonneg c)
    have h1' : |c| * h * |η| ≤ |c| * B * (K_eta * h ^ 2) :=
      mul_le_mul hch hη (abs_nonneg _) (mul_nonneg (abs_nonneg c) hB)
    exact (mul_le_mul h1' hftu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have t4 : |(1 / 2 : ℝ) * (Δy + h * c * f₀) * η * fuu| ≤
      (K_y + |c| * R_f) * K_eta * C_fuu * B * h ^ 2 := by
    have hsum : |Δy + h * c * f₀| ≤ (K_y + |c| * R_f) * B := by
      calc |Δy + h * c * f₀| ≤ |Δy| + |h * c * f₀| := abs_add_le _ _
        _ ≤ K_y * h + h * |c| * R_f := by
            rw [abs_mul, abs_mul, abs_of_nonneg hh]
            exact add_le_add hΔy
              (mul_le_mul_of_nonneg_left hf₀ (mul_nonneg hh (abs_nonneg c)))
        _ = (K_y + |c| * R_f) * h := by ring
        _ ≤ (K_y + |c| * R_f) * B := mul_le_mul_of_nonneg_left hh_le (by positivity)
    rw [abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hhalf : (1 / 2 : ℝ) * |Δy + h * c * f₀| ≤ (K_y + |c| * R_f) * B := by
      linarith [abs_nonneg (Δy + h * c * f₀)]
    have h1' : (1 / 2 : ℝ) * |Δy + h * c * f₀| * |η| ≤
        (K_y + |c| * R_f) * B * (K_eta * h ^ 2) :=
      mul_le_mul hhalf hη (abs_nonneg _) (by positivity)
    exact (mul_le_mul h1' hfuu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htri : ∀ x y z w : ℝ, |x + y + z + w| ≤ |x| + |y| + |z| + |w| := fun _ _ _ _ ↦
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (hsplit ▸ htri _ _ _ _).trans ?_
  calc _ ≤ M₃ * (|c| + K_y) ^ 3 * B * h ^ 2 + K_e * C_fu * h ^ 2 +
        |c| * K_eta * C_ftu * B * h ^ 2 + (K_y + |c| * R_f) * K_eta * C_fuu * B * h ^ 2 :=
        add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by ring

private lemma rk3_alg_identity {f₀ u₂ fu ftt ftu fuu h a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ}
    (hb : b₁ + b₂ + b₃ = 1) (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2)
    (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3) (h3 : a₃₂ * b₃ * c₂ = 1 / 6) :
    (f₀ + (1 / 2 : ℝ) * h * u₂ +
      (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂)) -
      (b₁ * f₀ +
        b₂ * (f₀ + h * c₂ * u₂ +
          (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)) +
        b₃ * (f₀ + h * c₃ * u₂ +
          h ^ 2 * (a₃₂ * c₂ * u₂ * fu +
            (1 / 2 : ℝ) * c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)))) = 0 := by
  have hb' : 1 - (b₁ + b₂ + b₃) = 0 := by linarith
  have h1' : 1 / 2 - (b₂ * c₂ + b₃ * c₃) = 0 := by linarith
  have h2' : 1 / 6 - (b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2) / 2 = 0 := by linarith
  have h3' : 1 / 6 - a₃₂ * b₃ * c₂ = 0 := by linarith
  calc _ = (1 - (b₁ + b₂ + b₃)) * f₀ + (1 / 2 - (b₂ * c₂ + b₃ * c₃)) * h * u₂ +
        (1 / 6 - (b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2) / 2) * h ^ 2 *
          (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
        (1 / 6 - a₃₂ * b₃ * c₂) * h ^ 2 * (u₂ * fu) := by ring
    _ = 0 := by rw [hb', h1', h2', h3']; ring

private lemma exists_rk3_deriv_bounds {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 3 (Function.uncurry f)) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C_ft ≥ 0, ∃ C_fu ≥ 0, ∃ C_ftt ≥ 0, ∃ C_ftu ≥ 0, ∃ C_fuu ≥ 0,
      ∀ z ∈ K,
        |fderiv ℝ (Function.uncurry f) z (1, 0)| ≤ C_ft ∧
        |fderiv ℝ (Function.uncurry f) z (0, 1)| ≤ C_fu ∧
        |fderiv ℝ (fderiv ℝ (Function.uncurry f)) z (1, 0) (1, 0)| ≤ C_ftt ∧
        |fderiv ℝ (fderiv ℝ (Function.uncurry f)) z (1, 0) (0, 1)| ≤ C_ftu ∧
        |fderiv ℝ (fderiv ℝ (Function.uncurry f)) z (0, 1) (0, 1)| ≤ C_fuu := by
  set F := Function.uncurry f
  have hD_ft : Continuous (fun z ↦ fderiv ℝ F z (1, 0)) :=
    (contDiff_fderiv_apply (n := 2) hf (1, 0)).continuous
  have hD_fu : Continuous (fun z ↦ fderiv ℝ F z (0, 1)) :=
    (contDiff_fderiv_apply (n := 2) hf (0, 1)).continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  have hD_ftt : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) :=
    (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hD_ftu : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)) :=
    (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hD_fuu : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) :=
    (hD2.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨C_ft, hCft, h1⟩ := exists_nonneg_bound_on hK hD_ft
  obtain ⟨C_fu, hCfu, h2⟩ := exists_nonneg_bound_on hK hD_fu
  obtain ⟨C_ftt, hCftt, h3⟩ := exists_nonneg_bound_on hK hD_ftt
  obtain ⟨C_ftu, hCftu, h4⟩ := exists_nonneg_bound_on hK hD_ftu
  obtain ⟨C_fuu, hCfuu, h5⟩ := exists_nonneg_bound_on hK hD_fuu
  exact ⟨C_ft, hCft, C_fu, hCfu, C_ftt, hCftt, C_ftu, hCftu, C_fuu, hCfuu,
    fun z hz ↦ ⟨h1 z hz, h2 z hz, h3 z hz, h4 z hz, h5 z hz⟩⟩

private lemma rk3_ode_m_bound {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b C_u h t_m : ℝ}
    (hf : ContDiff ℝ 3 (Function.uncurry f)) (hCu : 0 ≤ C_u) (hh : 0 ≤ h) (hh_pos : 0 < h)
    (hh_le : h ≤ b - a)
    (hode : ∀ t₀ h' : ℝ, 0 ≤ h' → t₀ ∈ Set.Icc a b → t₀ + h' ∈ Set.Icc a b →
      |u (t₀ + h') - (u t₀ + h' * f t₀ (u t₀) +
        (1 / 2 : ℝ) * h' ^ 2 * odeFlowD (Function.uncurry f) (Function.uncurry f) (t₀, u t₀) +
        (1 / 6 : ℝ) * h' ^ 3 *
          odeFlowD (Function.uncurry f)
            (odeFlowD (Function.uncurry f) (Function.uncurry f)) (t₀, u t₀))| ≤ C_u * h' ^ 4)
    (ht_m : t_m ∈ Set.Icc a b) (ht_next : t_m + h ∈ Set.Icc a b) :
    let F := Function.uncurry f; let z := (t_m, u t_m); let f₀ := f t_m (u t_m)
    let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
    let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
    let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
    let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
    let u₂ := ft + f₀ * fu
    |(u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * u₂ +
      (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂))| ≤
      C_u * (b - a) * h ^ 2 := by
  dsimp only
  set F := Function.uncurry f; set z := (t_m, u t_m); set f₀ := f t_m (u t_m)
  set ft := fderiv ℝ F z (1, 0); set fu := fderiv ℝ F z (0, 1)
  set ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
  set ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
  set fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
  set u₂ := ft + f₀ * fu
  have ho := hode t_m h hh ht_m ht_next
  have hsq_flow : odeFlowD F (odeFlowD F F) z =
      (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂ := by
    simpa only [F, z, Function.uncurry_apply_pair, f₀, ft, fu, ftt, ftu, fuu, u₂] using
      odeFlowD_sq_eq (hf.of_le (by norm_num)) z
  have hid : (u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * u₂ +
      (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂)) =
      (u (t_m + h) - (u t_m + h * f t_m (u t_m) +
        (1 / 2 : ℝ) * h ^ 2 * odeFlowD F F (t_m, u t_m) +
        (1 / 6 : ℝ) * h ^ 3 * odeFlowD F (odeFlowD F F) (t_m, u t_m))) / h := by
    rw [hsq_flow, odeFlowD_apply]
    dsimp only [F, z, Function.uncurry_apply_pair, ft, fu, f₀, u₂]
    field_simp [hh_pos.ne']
    ring
  rw [hid, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
  have hmul : C_u * h ^ 4 ≤ C_u * (b - a) * h ^ 2 * h := by
    rw [show C_u * h ^ 4 = C_u * h * h ^ 3 by ring,
      show C_u * (b - a) * h ^ 2 * h = C_u * (b - a) * h ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh_le hCu) (pow_nonneg hh 3)
  exact ho.trans hmul

private lemma rk3_stage2_bounds {f₀ ft fu ftt ftu fuu y₂ u_m h B c₂ M₃ R_f K_y2 K_rad2
    C_fu C_ftt C_ftu C_fuu f_stage₂ : ℝ}
    (hh : 0 ≤ h) (hh_le : h ≤ B) (hM₃ : 0 ≤ M₃) (hRf : 0 ≤ R_f) (hKy2 : 0 ≤ K_y2)
    (hKrad2 : 0 ≤ K_rad2)
    (htay : |f_stage₂ - (f₀ + (c₂ * h * ft + (y₂ - u_m) * fu) +
      (1 / 2 : ℝ) * ((c₂ * h) ^ 2 * ftt + 2 * (c₂ * h) * (y₂ - u_m) * ftu +
        (y₂ - u_m) ^ 2 * fuu))| ≤ M₃ * (|c₂ * h| + |y₂ - u_m|) ^ 3)
    (hΔy₂ : |y₂ - u_m| ≤ K_y2 * h) (he₂ : |y₂ - (u_m + h * c₂ * f₀)| ≤ K_rad2 * h ^ 2)
    (hf₀ : |f₀| ≤ R_f) (hfu : |fu| ≤ C_fu) (hftt : |ftt| ≤ C_ftt)
    (hftu : |ftu| ≤ C_ftu) (hfuu : |fuu| ≤ C_fuu) :
    let u₂ := ft + f₀ * fu
    let E₂ := M₃ * (|c₂| + K_y2) ^ 3 * B + K_rad2 * C_fu +
      |c₂| * K_rad2 * C_ftu * B + (K_y2 + |c₂| * R_f) * K_rad2 * C_fuu * B
    let E₂_quad := (1 / 2 : ℝ) * c₂ ^ 2 * (C_ftt + 2 * R_f * C_ftu + R_f ^ 2 * C_fuu)
    |f_stage₂ - (f₀ + h * c₂ * u₂ +
      (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu))| ≤ E₂ * h ^ 2 ∧
    |f_stage₂ - (f₀ + h * c₂ * u₂)| ≤ (E₂ + E₂_quad) * h ^ 2 := by
  dsimp only
  set u₂ := ft + f₀ * fu
  set E₂ := M₃ * (|c₂| + K_y2) ^ 3 * B + K_rad2 * C_fu +
    |c₂| * K_rad2 * C_ftu * B + (K_y2 + |c₂| * R_f) * K_rad2 * C_fuu * B
  set E₂_quad := (1 / 2 : ℝ) * c₂ ^ 2 * (C_ftt + 2 * R_f * C_ftu + R_f ^ 2 * C_fuu)
  have he₂' : |y₂ - u_m - h * c₂ * f₀| ≤ K_rad2 * h ^ 2 := by
    rwa [show y₂ - u_m - h * c₂ * f₀ = y₂ - (u_m + h * c₂ * f₀) by ring]
  have hrem_raw := rk_stage_quad_remainder (f₀ := f₀) (coeff₂ := 0) (c := c₂)
    hh hh_le hM₃ hRf hKy2 hKrad2 hKrad2 rfl (by ring) rfl
    htay hΔy₂ he₂' he₂' hf₀ hfu hftu hfuu
  have hk₂_rem : |f_stage₂ - (f₀ + h * c₂ * u₂ +
      (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu))| ≤ E₂ * h ^ 2 := by
    simpa only [zero_mul, zero_add, show f₀ + h * c₂ * u₂ +
        (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) =
        f₀ + h * c₂ * (ft + f₀ * fu) +
          h ^ 2 * (1 / 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)) by
      dsimp only [u₂]; ring] using hrem_raw
  have hk₂_lin : |f_stage₂ - (f₀ + h * c₂ * u₂)| ≤ (E₂ + E₂_quad) * h ^ 2 := by
    have hsp : f_stage₂ - (f₀ + h * c₂ * u₂) =
        (f_stage₂ - (f₀ + h * c₂ * u₂ +
          (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu))) +
        (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) := by ring
    have hquad : |(1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)| ≤
        E₂_quad * h ^ 2 := by
      have hq1 : |2 * f₀ * ftu| ≤ 2 * R_f * C_ftu := by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hf₀ zero_lt_two.le) hftu
          (abs_nonneg _) (by positivity)
      have hq2 : |f₀ ^ 2 * fuu| ≤ R_f ^ 2 * C_fuu := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hf₀ 2) hfuu
          (abs_nonneg _) (by positivity)
      have hq : |ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu| ≤
          C_ftt + 2 * R_f * C_ftu + R_f ^ 2 * C_fuu := by
        linarith [abs_add_le (ftt + 2 * f₀ * ftu) (f₀ ^ 2 * fuu), abs_add_le ftt (2 * f₀ * ftu)]
      rw [abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        abs_of_nonneg (sq_nonneg h), abs_of_nonneg (sq_nonneg c₂)]
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by dsimp only [E₂_quad]; ring)
    calc _ ≤ _ := hsp ▸ abs_add_le _ _
      _ ≤ E₂ * h ^ 2 + E₂_quad * h ^ 2 := add_le_add hk₂_rem hquad
      _ = (E₂ + E₂_quad) * h ^ 2 := by ring
  exact ⟨hk₂_rem, hk₂_lin⟩

private lemma rk3_stage3_bounds {f₀ ft fu ftt ftu fuu y₃ u_m h B a₃₁ a₃₂ c₂ c₃ M₃ R_f
    K_y3 K_rad3 C_ft C_fu C_ftu C_fuu E₂_lin f_stage₂ f_stage₃ : ℝ}
    (hh : 0 ≤ h) (hh_le : h ≤ B) (hM₃ : 0 ≤ M₃) (hRf : 0 ≤ R_f) (hKy3 : 0 ≤ K_y3)
    (hKrad3 : 0 ≤ K_rad3) (hE2lin : 0 ≤ E₂_lin) (hCft : 0 ≤ C_ft) (hCfu : 0 ≤ C_fu)
    (hnc₃ : a₃₁ + a₃₂ = c₃)
    (htay : |f_stage₃ - (f₀ + (c₃ * h * ft + (y₃ - u_m) * fu) +
      (1 / 2 : ℝ) * ((c₃ * h) ^ 2 * ftt + 2 * (c₃ * h) * (y₃ - u_m) * ftu +
        (y₃ - u_m) ^ 2 * fuu))| ≤ M₃ * (|c₃ * h| + |y₃ - u_m|) ^ 3)
    (hΔy₃ : |y₃ - u_m| ≤ K_y3 * h)
    (hy₃_diff : |y₃ - (u_m + h * (a₃₁ * f₀ + a₃₂ * f_stage₂))| ≤ K_rad3 * h ^ 2)
    (hk₂_lin : |f_stage₂ - (f₀ + h * c₂ * (ft + f₀ * fu))| ≤ E₂_lin * h ^ 2)
    (hf₀ : |f₀| ≤ R_f) (hft : |ft| ≤ C_ft) (hfu : |fu| ≤ C_fu)
    (hftu : |ftu| ≤ C_ftu) (hfuu : |fuu| ≤ C_fuu) :
    let u₂ := ft + f₀ * fu
    let K_rad3' := K_rad3 + |a₃₂| * E₂_lin * B
    let K_eta := K_rad3' + |a₃₂| * |c₂| * (C_ft + R_f * C_fu)
    let E₃ := M₃ * (|c₃| + K_y3) ^ 3 * B + K_rad3' * C_fu +
      |c₃| * K_eta * C_ftu * B + (K_y3 + |c₃| * R_f) * K_eta * C_fuu * B
    |f_stage₃ - (f₀ + h * c₃ * u₂ + h ^ 2 * (a₃₂ * c₂ * u₂ * fu +
      (1 / 2 : ℝ) * c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)))| ≤ E₃ * h ^ 2 := by
  dsimp only
  have hB : 0 ≤ B := hh.trans hh_le
  set u₂ := ft + f₀ * fu
  set K_rad3' := K_rad3 + |a₃₂| * E₂_lin * B
  set K_eta := K_rad3' + |a₃₂| * |c₂| * (C_ft + R_f * C_fu)
  have hK_rad3' : 0 ≤ K_rad3' := by positivity
  have hK_eta : 0 ≤ K_eta := by positivity
  set Δy₃ := y₃ - u_m
  set e₃ := Δy₃ - (h * c₃ * f₀ + h ^ 2 * a₃₂ * c₂ * u₂)
  set η := e₃ + h ^ 2 * a₃₂ * c₂ * u₂
  have hu₂_bd : |u₂| ≤ C_ft + R_f * C_fu := by
    calc |u₂| ≤ |ft| + |f₀ * fu| := abs_add_le _ _
      _ ≤ C_ft + R_f * C_fu := by
          rw [abs_mul]
          exact add_le_add hft (mul_le_mul hf₀ hfu (abs_nonneg _) hRf)
  have he₃_bd : |e₃| ≤ K_rad3' * h ^ 2 := by
    have hsp : e₃ = (y₃ - (u_m + h * (a₃₁ * f₀ + a₃₂ * f_stage₂))) +
        h * a₃₂ * (f_stage₂ - (f₀ + h * c₂ * u₂)) := by
      have hnc₃' : c₃ = a₃₁ + a₃₂ := hnc₃.symm
      dsimp only [e₃, Δy₃]; rw [hnc₃']; ring
    have h2' : |h * a₃₂ * (f_stage₂ - (f₀ + h * c₂ * u₂))| ≤ |a₃₂| * E₂_lin * B * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      have ha32 : h * |a₃₂| ≤ B * |a₃₂| := mul_le_mul_of_nonneg_right hh_le (abs_nonneg _)
      exact (mul_le_mul ha32 hk₂_lin (abs_nonneg _) (mul_nonneg hB (abs_nonneg _))).trans_eq
        (by ring)
    calc _ ≤ _ := hsp ▸ abs_add_le _ _
      _ ≤ K_rad3 * h ^ 2 + |a₃₂| * E₂_lin * B * h ^ 2 := add_le_add hy₃_diff h2'
      _ = K_rad3' * h ^ 2 := by dsimp only [K_rad3']; ring
  have hη_bd : |η| ≤ K_eta * h ^ 2 := by
    have hprod : |h ^ 2 * a₃₂ * c₂ * u₂| ≤ |a₃₂| * |c₂| * (C_ft + R_f * C_fu) * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      exact (mul_le_mul_of_nonneg_left hu₂_bd (by positivity)).trans_eq (by ring)
    calc |η| ≤ |e₃| + |h ^ 2 * a₃₂ * c₂ * u₂| := abs_add_le _ _
      _ ≤ K_rad3' * h ^ 2 + |a₃₂| * |c₂| * (C_ft + R_f * C_fu) * h ^ 2 :=
          add_le_add he₃_bd hprod
      _ = K_eta * h ^ 2 := by dsimp only [K_eta, K_rad3']; ring
  have hrem := rk_stage_quad_remainder (f₀ := f₀) (coeff₂ := a₃₂ * c₂ * u₂) (c := c₃)
    hh hh_le hM₃ hRf hKy3 hK_rad3' hK_eta rfl
    (by dsimp only [e₃]; ring) (by dsimp only [η, e₃]; ring)
    htay hΔy₃ he₃_bd hη_bd hf₀ hfu hftu hfuu
  simpa only [show f₀ + h * c₃ * u₂ + h ^ 2 * (a₃₂ * c₂ * u₂ * fu +
      (1 / 2 : ℝ) * c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)) =
      f₀ + h * c₃ * (ft + f₀ * fu) + h ^ 2 * (a₃₂ * c₂ * u₂ * fu +
        1 / 2 * c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)) by
    dsimp only [u₂]] using hrem

/-- Uniform $\mathcal{O}(h^2)$ local truncation bound for a three-stage perturbed RK3 method
satisfying the classical third-order Butcher conditions and $\mathcal{O}(h^2)$ radial stage
perturbations. -/
theorem rk3_uniform_truncation_core {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (step : ℝ → ℝ → ℝ → ℝ) (y₂ : ℝ → ℝ → ℝ) (y₃ : ℝ → ℝ → ℝ)
    {a b a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ K_rad2 K_rad3 K_y2 K_y3 : ℝ} {N₀ : ℕ}
    (hab : a < b) (hN₀ : 0 < N₀)
    (hf : ContDiff ℝ 3 (Function.uncurry f))
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6)
    (hK_rad2 : 0 ≤ K_rad2) (hK_rad3 : 0 ≤ K_rad3) (hK_y2 : 0 ≤ K_y2) (hK_y3 : 0 ≤ K_y3)
    (hstep : ∀ t h : ℝ, 0 < h → t ∈ Set.Icc a b →
      (step t h (u t) - u t) / h =
        b₁ * f t (u t) + b₂ * f (t + c₂ * h) (y₂ t h) + b₃ * f (t + c₃ * h) (y₃ t h))
    (hy₂_diff : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₂ t h - (u t + h * a₂₁ * f t (u t))| ≤ K_rad2 * h ^ 2)
    (hy₃_diff : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₃ t h - (u t + h * (a₃₁ * f t (u t) + a₃₂ * f (t + c₂ * h) (y₂ t h)))| ≤ K_rad3 * h ^ 2)
    (hy₂_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₂ t h - u t| ≤ K_y2 * h)
    (hy₃_bd : ∀ t h : ℝ, 0 ≤ h → h ≤ (b - a) / (N₀ : ℝ) → t ∈ Set.Icc a b →
      |y₃ t h - u t| ≤ K_y3 * h) :
    ∃ C_τ ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ m < N,
      let h := (b - a) / (N : ℝ)
      let t_m := uniformGridPoint a h m
      |step t_m h (u t_m) - u (uniformGridPoint a h (m + 1))| ≤ h * (C_τ * h ^ 2) := by
  obtain ⟨C_u, hCu, hode⟩ := uniform_ode_taylor3 hab hf hu
  obtain ⟨R_u, _, R_f, hRf, hu_bd⟩ := uniform_u_bounds hu hf.continuous
  set c_max := max |c₂| |c₃|
  set K_max := max K_y2 K_y3
  have hcmax : 0 ≤ c_max := by positivity
  have hKmax : 0 ≤ K_max := by positivity
  set t_lo := a - c_max * (b - a)
  set t_hi := b + c_max * (b - a)
  set u_lo := -(R_u + K_max * (b - a))
  set u_hi := R_u + K_max * (b - a)
  set K_box : Set (ℝ × ℝ) := Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi
  obtain ⟨M₃, hM₃, hF⟩ := uniform_stage_taylor2 hf t_lo t_hi u_lo u_hi
  obtain ⟨C_ft, hCft, C_fu, hCfu, C_ftt, _, C_ftu, _, C_fuu, _, hM_all⟩ :=
    exists_rk3_deriv_bounds hf (isCompact_Icc.prod isCompact_Icc)
  set B := b - a
  have hB : 0 ≤ B := (sub_pos.mpr hab).le
  set E₂ := M₃ * (|c₂| + K_y2) ^ 3 * B + K_rad2 * C_fu +
    |c₂| * K_rad2 * C_ftu * B + (K_y2 + |c₂| * R_f) * K_rad2 * C_fuu * B
  set E₂_quad := (1 / 2 : ℝ) * c₂ ^ 2 * (C_ftt + 2 * R_f * C_ftu + R_f ^ 2 * C_fuu)
  set E₂_lin := E₂ + E₂_quad
  set K_rad3' := K_rad3 + |a₃₂| * E₂_lin * B
  set K_eta := K_rad3' + |a₃₂| * |c₂| * (C_ft + R_f * C_fu)
  set E₃ := M₃ * (|c₃| + K_y3) ^ 3 * B + K_rad3' * C_fu +
    |c₃| * K_eta * C_ftu * B + (K_y3 + |c₃| * R_f) * K_eta * C_fuu * B
  have hE₂ : 0 ≤ E₂ := by positivity
  have hE₂_quad : 0 ≤ E₂_quad := by positivity
  have hE₂_lin : 0 ≤ E₂_lin := by positivity
  have hE₃ : 0 ≤ E₃ := by positivity
  set C_τ := C_u * B + |b₂| * E₂ + |b₃| * E₃
  refine ⟨C_τ, by positivity, fun N hN_ge m hm ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  obtain ⟨hh, hh_le, _⟩ := grid_step_properties hab.le hN
  have hh_max : (b - a) / (N : ℝ) ≤ (b - a) / (N₀ : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (Nat.cast_pos.mpr hN₀)
      (Nat.cast_le.mpr hN_ge)
  have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  set h := (b - a) / (N : ℝ)
  set t_m := uniformGridPoint a h m
  have ht_m : t_m ∈ Set.Icc a b := uniformGridPoint_mem_Icc hab.le hN hm
  have ht_next : t_m + h ∈ Set.Icc a b := by
    rw [← uniformGridPoint_succ, uniformGridPoint_def]
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (m + 1)) hh],
      by have hm1 : ((m + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hm
         linarith [mul_le_mul_of_nonneg_right hm1 hh]⟩
  have hbox₀ : (t_m, u t_m) ∈ K_box :=
    ⟨⟨by linarith [ht_m.1, mul_nonneg hcmax hB], by linarith [ht_m.2, mul_nonneg hcmax hB]⟩,
     ⟨by linarith [(abs_le.mp (hu_bd t_m ht_m).1).1, mul_nonneg hKmax hB],
      by linarith [(abs_le.mp (hu_bd t_m ht_m).1).2, mul_nonneg hKmax hB]⟩⟩
  obtain ⟨hM_ft, hM_fu, hM_ftt, hM_ftu, hM_fuu⟩ := hM_all (t_m, u t_m) hbox₀
  set ft := fderiv ℝ (Function.uncurry f) (t_m, u t_m) (1, 0)
  set fu := fderiv ℝ (Function.uncurry f) (t_m, u t_m) (0, 1)
  set ftt := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t_m, u t_m) (1, 0) (1, 0)
  set ftu := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t_m, u t_m) (1, 0) (0, 1)
  set fuu := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t_m, u t_m) (0, 1) (0, 1)
  set f₀ := f t_m (u t_m)
  set u₂ := ft + f₀ * fu
  have hbox_stage : ∀ {c : ℝ} {y_val : ℝ}, |c| ≤ c_max → |y_val - u t_m| ≤ K_max * B →
      (t_m + c * h, u t_m + (y_val - u t_m)) ∈ K_box := fun {c y_val} hc hy_b ↦ by
    have h1' : |c * h| ≤ c_max * B := by
      rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul hc hh_le hh hcmax
    exact ⟨⟨by linarith [ht_m.1, (abs_le.mp h1').1], by linarith [ht_m.2, (abs_le.mp h1').2]⟩,
      ⟨by linarith [(abs_le.mp (hu_bd t_m ht_m).1).1, (abs_le.mp hy_b).1],
       by linarith [(abs_le.mp (hu_bd t_m ht_m).1).2, (abs_le.mp hy_b).2]⟩⟩
  have hΔy₂_bd : |y₂ t_m h - u t_m| ≤ K_y2 * h := hy₂_bd t_m h hh hh_max ht_m
  have hbox₂ := hbox_stage (le_max_left |c₂| |c₃|)
    (hΔy₂_bd.trans (mul_le_mul (le_max_left K_y2 K_y3) hh_le hh hKmax))
  have hk₂_tay := hF t_m (u t_m) (c₂ * h) (y₂ t_m h - u t_m) hbox₀ hbox₂
  rw [add_sub_cancel] at hk₂_tay
  obtain ⟨hk₂_rem, hk₂_lin⟩ := rk3_stage2_bounds hh hh_le hM₃ hRf hK_y2 hK_rad2 hk₂_tay
    hΔy₂_bd (by simpa only [hnc₂] using hy₂_diff t_m h hh hh_max ht_m)
    (hu_bd t_m ht_m).2 hM_fu hM_ftt hM_ftu hM_fuu
  have hΔy₃_bd : |y₃ t_m h - u t_m| ≤ K_y3 * h := hy₃_bd t_m h hh hh_max ht_m
  have hbox₃ := hbox_stage (le_max_right |c₂| |c₃|)
    (hΔy₃_bd.trans (mul_le_mul (le_max_right K_y2 K_y3) hh_le hh hKmax))
  have hk₃_tay := hF t_m (u t_m) (c₃ * h) (y₃ t_m h - u t_m) hbox₀ hbox₃
  rw [add_sub_cancel] at hk₃_tay
  have hk₃_rem := rk3_stage3_bounds hh hh_le hM₃ hRf hK_y3 hK_rad3 hE₂_lin hCft hCfu hnc₃
    hk₃_tay hΔy₃_bd (hy₃_diff t_m h hh hh_max ht_m) hk₂_lin (hu_bd t_m ht_m).2
    hM_ft hM_fu hM_ftu hM_fuu
  have hode_m := rk3_ode_m_bound hf hCu hh hh_pos hh_le hode ht_m ht_next
  dsimp only at hode_m
  set P₂ := f₀ + h * c₂ * u₂ + (1 / 2 : ℝ) * h ^ 2 * c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu)
  set P₃ := f₀ + h * c₃ * u₂ +
    h ^ 2 * (a₃₂ * c₂ * u₂ * fu + (1 / 2 : ℝ) * c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu))
  have hid_alg : (f₀ + (1 / 2 : ℝ) * h * u₂ +
      (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂)) -
      (b₁ * f₀ + b₂ * P₂ + b₃ * P₃) = 0 :=
    rk3_alg_identity hb h1 h2 h3
  have hres : |(u (t_m + h) - u t_m) / h -
      (step t_m h (u t_m) - u t_m) / h| ≤ C_τ * h ^ 2 := by
    rw [hstep t_m h hh_pos ht_m]
    have hsplit : (u (t_m + h) - u t_m) / h -
        (b₁ * f₀ + b₂ * f (t_m + c₂ * h) (y₂ t_m h) + b₃ * f (t_m + c₃ * h) (y₃ t_m h)) =
        ((u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * u₂ +
          (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂))) -
          b₂ * (f (t_m + c₂ * h) (y₂ t_m h) - P₂) -
          b₃ * (f (t_m + c₃ * h) (y₃ t_m h) - P₃) := by
      rw [← sub_eq_zero] at hid_alg ⊢; rw [← hid_alg]; ring
    have htri3 : ∀ x y z : ℝ, |x - y - z| ≤ |x| + |y| + |z| := fun x y z ↦
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    calc _ ≤ |(u (t_m + h) - u t_m) / h - (f₀ + (1 / 2 : ℝ) * h * u₂ +
            (1 / 6 : ℝ) * h ^ 2 * ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂))| +
          |b₂ * (f (t_m + c₂ * h) (y₂ t_m h) - P₂)| +
          |b₃ * (f (t_m + c₃ * h) (y₃ t_m h) - P₃)| := hsplit ▸ htri3 _ _ _
      _ ≤ C_u * B * h ^ 2 + |b₂| * (E₂ * h ^ 2) + |b₃| * (E₃ * h ^ 2) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (add_le_add hode_m (mul_le_mul_of_nonneg_left hk₂_rem (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hk₃_rem (abs_nonneg _))
      _ = C_τ * h ^ 2 := by dsimp only [C_τ]; ring
  dsimp only
  rw [uniformGridPoint_succ]
  rw [show step t_m h (u t_m) - u (t_m + h) =
      -(h * ((u (t_m + h) - u t_m) / h - (step t_m h (u t_m) - u t_m) / h)) by
    field_simp [hh_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hh_pos]
  exact mul_le_mul_of_nonneg_left hres hh_pos.le

end UniformTruncation

end Papers.arxiv_2507_14474
