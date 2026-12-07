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

public import Papers.arxiv_2507_14474.Defs

/-!
# Convergence Analysis of Explicit MQ-RBF and IMQ-RBF Runge–Kutta Methods

Global convergence analysis (Section 4, Theorems 4.1–4.4 of `arXiv:2507.14474`) for two- and
three-stage explicit multiquadric (MQ) and inverse multiquadric (IMQ) radial basis function
Runge–Kutta methods on uniform grids $t_n = a + n h$, $h = (b - a) / N$.

## Main declarations

- `maxTruncationError`: maximum truncation residual $\max_{0 \le m < N} |\tau_m|$ over $N$ steps.
- `abs_rbfRKGridIterate_sub_le_geom_sum`, `abs_rbfRKGridIterate_sub_le_gronwallEnvelope`,
  `abs_rbfRKGridIterate_sub_le`: discrete Grönwall global error bounds on $t_n = a + n h$.
- `mqRK2LipschitzRate`, `mqRK2Step_sub_le`, `mqRK3LipschitzRate`, `mqRK3Step_sub_le`,
  `imqRK2LipschitzRate`, `imqRK2Step_sub_le`, `imqRK3LipschitzRate`, `imqRK3Step_sub_le`: explicit
  one-step Lipschitz constants and contraction bounds for MQ-RK2/3 and IMQ-RK2/3.
- `mqRK2_global_error_le_of_truncation`, `mqRK2_global_error_le_of_order`,
  `mqRK2_tendsto_of_truncation` (and analogous declarations for `mqRK3`, `imqRK2`, `imqRK3`):
  discrete Grönwall global error and asymptotic convergence reductions from one-step truncation
  residuals, instantiated unconditionally in `UniformConvergence.lean` for Theorems 4.1–4.4.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 4):
  - Theorem 4.1 (`IJCMmanuscript.tex` lines 671–742), Theorem 4.2 (lines 743–818),
    Theorem 4.3 (lines 819–894), Theorem 4.4 (lines 895–994).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Discrete Grönwall Global Error Accumulation on Uniform Grids -/

section DiscreteGronwall

/-- Maximum local truncation error magnitude $\max_{0 \le m < N} |\tau_m|$ over $N$ steps. -/
def maxTruncationError (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => max (maxTruncationError τ N) |τ N|

/-- Base value of `maxTruncationError` at $N = 0$. -/
@[simp, grind =] lemma maxTruncationError_zero (τ : ℕ → ℝ) :
    maxTruncationError τ 0 = 0 := by rw [maxTruncationError]

/-- Recursive step of `maxTruncationError` at $N + 1$. -/
@[simp, grind =] lemma maxTruncationError_succ (τ : ℕ → ℝ) (N : ℕ) :
    maxTruncationError τ (N + 1) = max (maxTruncationError τ N) |τ N| := by rw [maxTruncationError]

/-- Nonnegativity of `maxTruncationError`. -/
theorem maxTruncationError_nonneg (τ : ℕ → ℝ) (N : ℕ) : 0 ≤ maxTruncationError τ N := by
  induction N with | zero => simp | succ N ih => simp [le_max_of_le_left ih]

/-- Every step residual `|τ m|` for `m < N` is bounded by `maxTruncationError τ N`. -/
theorem abs_le_maxTruncationError {τ : ℕ → ℝ} {N m : ℕ} (hm : m < N) :
    |τ m| ≤ maxTruncationError τ N := by
  induction N with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    rw [maxTruncationError_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · exact le_max_of_le_left (ih hm')
    · exact le_max_right _ _

/-- If `|τ m| ≤ C` for all `m < N` with `0 ≤ C`, then `maxTruncationError τ N ≤ C`. -/
theorem maxTruncationError_le {τ : ℕ → ℝ} {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m < N, |τ m| ≤ C) : maxTruncationError τ N ≤ C := by
  induction N with
  | zero => simp [hC]
  | succ N ih =>
    rw [maxTruncationError_succ]
    exact max_le (ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm)) (h N (Nat.lt_succ_self N))

private lemma mul_geom_sum_le_gronwallEnvelope {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ ((n : ℝ) * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos; · simp [mul_comm]
  rcases hh.eq_or_lt with rfl | hh_pos; · simp
  rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
  have h1 : 1 + h * Λ ≤ Real.exp (h * Λ) := by linarith [Real.add_one_le_exp (h * Λ)]
  have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * ((n : ℝ) * h)) :=
    (pow_le_pow_left₀ (by positivity) h1 n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) = ((1 + h * Λ) ^ n - 1) / Λ := by
    have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
  rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

private lemma gronwallEnvelope_le_mul_exp {Λ t : ℝ} (hΛ : 0 ≤ Λ) :
    gronwallEnvelope Λ t ≤ t * Real.exp (Λ * t) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos; · simp
  rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', div_le_iff₀ hΛ_pos]
  have hexp : 1 - Λ * t ≤ Real.exp (-(Λ * t)) := by linarith [Real.add_one_le_exp (-(Λ * t))]
  have hmul : (1 - Λ * t) * Real.exp (Λ * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  linarith [show (1 - Λ * t) * Real.exp (Λ * t) = Real.exp (Λ * t) - t * Real.exp (Λ * t) * Λ
    by ring]

/-- Equivalence between $u(t_{m+1}) = \Phi(t_m, h, u(t_m)) + h \tau_m$ and
$|\Phi(t_m, h, u(t_m)) - u(t_{m+1})| \le h |\tau_m|$ for $0 \le h$. -/
theorem abs_step_sub_of_eq_add_mul {step : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a h τ_m : ℝ} {m : ℕ}
    (hh : 0 ≤ h) (heq : u (uniformGridPoint a h (m + 1)) =
      step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) + h * τ_m) :
    |step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) -
      u (uniformGridPoint a h (m + 1))| ≤ h * |τ_m| := by
  rw [show step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) -
      u (uniformGridPoint a h (m + 1)) = -(h * τ_m) by linarith, abs_neg, abs_mul,
    abs_of_nonneg hh]

/-- Discrete Grönwall global error bound on $t_n = a + n h$ in finite geometric-sum form. -/
theorem abs_rbfRKGridIterate_sub_le_geom_sum {step : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a h Λ M_τ : ℝ} {n : ℕ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hstab : ∀ m < n, ∀ x y : ℝ,
      |step (uniformGridPoint a h m) h x - step (uniformGridPoint a h m) h y| ≤
        (1 + h * Λ) * |x - y|)
    (hloc : ∀ m < n, |step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) -
      u (uniformGridPoint a h (m + 1))| ≤ h * |τ m|) (hτ : ∀ m < n, |τ m| ≤ M_τ) :
    |u (uniformGridPoint a h n) - rbfRKGridIterate step a h (u a) n| ≤
      h * M_τ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ih := ih (fun k hk ↦ hstab k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hτ k (Nat.lt_succ_of_lt hk))
    rw [rbfRKGridIterate_succ]
    set t_m := uniformGridPoint a h m; set v_m := rbfRKGridIterate step a h (u a) m
    have hsplit : u (uniformGridPoint a h (m + 1)) - step t_m h v_m =
        (u (uniformGridPoint a h (m + 1)) - step t_m h (u t_m)) +
          (step t_m h (u t_m) - step t_m h v_m) := by ring
    have hloc_m : |u (uniformGridPoint a h (m + 1)) - step t_m h (u t_m)| ≤ h * M_τ := by
      rw [abs_sub_comm]
      exact (hloc m (Nat.lt_succ_self m)).trans
        (mul_le_mul_of_nonneg_left (hτ m (Nat.lt_succ_self m)) hh)
    calc |u (uniformGridPoint a h (m + 1)) - step t_m h v_m|
        ≤ |u (uniformGridPoint a h (m + 1)) - step t_m h (u t_m)| +
            |step t_m h (u t_m) - step t_m h v_m| := hsplit ▸ abs_add_le _ _
      _ ≤ h * M_τ + (1 + h * Λ) * |u t_m - v_m| :=
          add_le_add hloc_m (hstab m (Nat.lt_succ_self m) (u t_m) v_m)
      _ ≤ h * M_τ + (1 + h * Λ) * (h * M_τ * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_ih (by positivity))
      _ = h * M_τ * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring

/-- Discrete Grönwall global error bound on $t_n = a + n h$ in `gronwallEnvelope` form. -/
theorem abs_rbfRKGridIterate_sub_le_gronwallEnvelope {step : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    {τ : ℕ → ℝ} {a h Λ M_τ : ℝ} {n : ℕ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M_τ)
    (hstab : ∀ m < n, ∀ x y : ℝ,
      |step (uniformGridPoint a h m) h x - step (uniformGridPoint a h m) h y| ≤
        (1 + h * Λ) * |x - y|)
    (hloc : ∀ m < n, |step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) -
      u (uniformGridPoint a h (m + 1))| ≤ h * |τ m|) (hτ : ∀ m < n, |τ m| ≤ M_τ) :
    |u (uniformGridPoint a h n) - rbfRKGridIterate step a h (u a) n| ≤
      M_τ * gronwallEnvelope Λ ((n : ℝ) * h) :=
  ((abs_rbfRKGridIterate_sub_le_geom_sum hh hΛ hstab hloc hτ).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwallEnvelope hh hΛ n) hM)

/-- Discrete Grönwall global error bound on a uniform mesh $t_n = a + n h$ with $N h = b - a$:
$|u(t_n) - v_n| \le (b - a) e^{\Lambda (b - a)} \max_{0 \le m < N} |\tau_m|$ for $n \le N$. -/
theorem abs_rbfRKGridIterate_sub_le {step : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a b h Λ : ℝ} {N n : ℕ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hN : (N : ℝ) * h = b - a) (hn : n ≤ N)
    (hstab : ∀ m < N, ∀ x y : ℝ,
      |step (uniformGridPoint a h m) h x - step (uniformGridPoint a h m) h y| ≤
        (1 + h * Λ) * |x - y|)
    (hloc : ∀ m < N, |step (uniformGridPoint a h m) h (u (uniformGridPoint a h m)) -
      u (uniformGridPoint a h (m + 1))| ≤ h * |τ m|) :
    |u (uniformGridPoint a h n) - rbfRKGridIterate step a h (u a) n| ≤
      (b - a) * Real.exp (Λ * (b - a)) * maxTruncationError τ N := by
  have henv := abs_rbfRKGridIterate_sub_le_gronwallEnvelope hh hΛ (maxTruncationError_nonneg τ N)
    (fun m hm ↦ hstab m (lt_of_lt_of_le hm hn)) (fun m hm ↦ hloc m (lt_of_lt_of_le hm hn))
    (fun m hm ↦ abs_le_maxTruncationError (lt_of_lt_of_le hm hn))
  have hnh_le : (n : ℝ) * h ≤ b - a :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh).trans_eq hN
  have hexp_le : (n : ℝ) * h * Real.exp (Λ * ((n : ℝ) * h)) ≤ (b - a) * Real.exp (Λ * (b - a)) :=
    mul_le_mul hnh_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnh_le hΛ))
      (Real.exp_pos _).le ((mul_nonneg (Nat.cast_nonneg n) hh).trans hnh_le)
  exact ((henv.trans (mul_le_mul_of_nonneg_left (gronwallEnvelope_le_mul_exp hΛ)
    (maxTruncationError_nonneg τ N))).trans (mul_le_mul_of_nonneg_left hexp_le
      (maxTruncationError_nonneg τ N))).trans_eq (by ring)

end DiscreteGronwall

/-! ### One-Step Lipschitz Stability Bounds for MQ-RK and IMQ-RK Methods -/

section OneStepLipschitz

private lemma mqRadialFactor_le_of_abs_le_of_le {σ M : ℝ} (c : ℝ) {h T : ℝ}
    (hσ : |σ| ≤ M) (hh : 0 ≤ h) (hT : h ≤ T) :
    mqRadialFactor σ c h ≤ Real.sqrt (1 + M * c ^ 2 * T ^ 2) := by
  refine (mqRadialFactor_le_of_abs_le hσ).trans (Real.sqrt_le_sqrt ?_)
  have hM : 0 ≤ M := (abs_nonneg σ).trans hσ
  have hh2 : h ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hh, abs_of_nonneg (hh.trans hT)])
  have hMc : 0 ≤ M * c ^ 2 := by positivity
  nlinarith

private lemma mqStageArg_sub_le {σ M : ℝ} (c : ℝ) {h T x y d₁ d₂ B : ℝ}
    (hσ : |σ| ≤ M) (hh : 0 ≤ h) (hhT : h ≤ T) (hB : |d₁ - d₂| ≤ B) :
    |(x + h * d₁) * mqRadialFactor σ c h - (y + h * d₂) * mqRadialFactor σ c h| ≤
      Real.sqrt (1 + M * c ^ 2 * T ^ 2) * (|x - y| + T * B) := by
  set s := mqRadialFactor σ c h
  rw [show (x + h * d₁) * s - (y + h * d₂) * s = s * ((x - y) + h * (d₁ - d₂)) by ring,
    abs_mul, abs_of_nonneg (mqRadialFactor_nonneg σ c h)]
  refine mul_le_mul (mqRadialFactor_le_of_abs_le_of_le c hσ hh hhT) ?_ (abs_nonneg _)
    (Real.sqrt_nonneg _)
  calc |(x - y) + h * (d₁ - d₂)| ≤ |x - y| + h * |d₁ - d₂| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hh])
    _ ≤ |x - y| + T * B := add_le_add le_rfl (mul_le_mul hhT hB (abs_nonneg _) (hh.trans hhT))

private lemma imqStageArg_sub_le {σ M : ℝ} (c : ℝ) {h T δ x y d₁ d₂ B : ℝ}
    (hσ : |σ| ≤ M) (hδ_pos : 0 < δ) (hδ : δ ≤ 1 + σ * c ^ 2 * h ^ 2)
    (hh : 0 ≤ h) (hhT : h ≤ T) (hB : |d₁ - d₂| ≤ B) :
    |(mqRadialFactor σ c h * h * d₁ + x / mqRadialFactor σ c h) -
      (mqRadialFactor σ c h * h * d₂ + y / mqRadialFactor σ c h)| ≤
      Real.sqrt (1 + M * c ^ 2 * T ^ 2) * T * B + (1 / Real.sqrt δ) * |x - y| := by
  set s := mqRadialFactor σ c h
  have hs := mqRadialFactor_nonneg σ c h
  have hinv : 1 / s ≤ 1 / Real.sqrt δ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ_pos) (sqrt_le_mqRadialFactor hδ)
  rw [show (s * h * d₁ + x / s) - (s * h * d₂ + y / s) = s * h * (d₁ - d₂) + (x - y) / s by ring]
  refine ((abs_add_le _ _).trans (add_le_add ?_ ?_)).trans
    (add_le_add (mul_le_mul (mul_le_mul (mqRadialFactor_le_of_abs_le_of_le c hσ hh hhT) hhT hh
      (Real.sqrt_nonneg _)) hB (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hh.trans hhT)))
      (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)))
  · rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hh]
  · rw [abs_div, abs_of_nonneg hs, one_div_mul_eq_div]

private lemma linearComb2_sub_le (a₁ a₂ d₁ d₂ B₁ B₂ : ℝ) (h₁ : |d₁| ≤ B₁) (h₂ : |d₂| ≤ B₂) :
    |a₁ * d₁ + a₂ * d₂| ≤ |a₁| * B₁ + |a₂| * B₂ :=
  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add (by gcongr) (by gcongr))

private lemma twoStage_sub_le {f : ℝ → ℝ → ℝ} {arg₂ : ℝ → ℝ → ℝ} {b₁ b₂ c₂ L K₂ t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|) (hh : 0 ≤ h)
    (harg₂ : |arg₂ x (f t x) - arg₂ y (f t y)| ≤ K₂ * |x - y|) :
    |(x + h * (b₁ * f t x + b₂ * f (t + c₂ * h) (arg₂ x (f t x)))) -
      (y + h * (b₁ * f t y + b₂ * f (t + c₂ * h) (arg₂ y (f t y))))| ≤
      (1 + h * (L * (|b₁| + |b₂| * K₂))) * |x - y| := by
  have hk₁ : |f t x - f t y| ≤ L * |x - y| := hf t x y
  have hk₂ : |f (t + c₂ * h) (arg₂ x (f t x)) - f (t + c₂ * h) (arg₂ y (f t y))| ≤ L * K₂ *
      |x - y| := (hf _ _ _).trans ((mul_le_mul_of_nonneg_left harg₂ hL).trans_eq (by ring))
  rw [show (x + h * (b₁ * f t x + b₂ * f (t + c₂ * h) (arg₂ x (f t x)))) -
      (y + h * (b₁ * f t y + b₂ * f (t + c₂ * h) (arg₂ y (f t y)))) =
      (x - y) + h * (b₁ * (f t x - f t y) +
        b₂ * (f (t + c₂ * h) (arg₂ x (f t x)) - f (t + c₂ * h) (arg₂ y (f t y)))) by ring]
  calc _ ≤ |x - y| + h * (|b₁| * (L * |x - y|) + |b₂| * (L * K₂ * |x - y|)) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (linearComb2_sub_le b₁ b₂ _ _ _ _ hk₁ hk₂) hh
    _ = (1 + h * (L * (|b₁| + |b₂| * K₂))) * |x - y| := by ring

private lemma threeStage_sub_le {f : ℝ → ℝ → ℝ} {arg₂ : ℝ → ℝ → ℝ} {arg₃ : ℝ → ℝ → ℝ → ℝ}
    {b₁ b₂ b₃ c₂ c₃ L K₂ K₃ t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|) (hh : 0 ≤ h)
    (harg₂ : |arg₂ x (f t x) - arg₂ y (f t y)| ≤ K₂ * |x - y|)
    (harg₃ : ∀ {k₂x k₂y}, |k₂x - k₂y| ≤ L * K₂ * |x - y| →
      |arg₃ x (f t x) k₂x - arg₃ y (f t y) k₂y| ≤ K₃ * |x - y|) :
    |(x + h * (b₁ * f t x + b₂ * f (t + c₂ * h) (arg₂ x (f t x)) +
        b₃ * f (t + c₃ * h) (arg₃ x (f t x) (f (t + c₂ * h) (arg₂ x (f t x)))))) -
      (y + h * (b₁ * f t y + b₂ * f (t + c₂ * h) (arg₂ y (f t y)) +
        b₃ * f (t + c₃ * h) (arg₃ y (f t y) (f (t + c₂ * h) (arg₂ y (f t y))))))| ≤
      (1 + h * (L * (|b₁| + |b₂| * K₂ + |b₃| * K₃))) * |x - y| := by
  set k₁x := f t x; set k₁y := f t y
  set k₂x := f (t + c₂ * h) (arg₂ x k₁x); set k₂y := f (t + c₂ * h) (arg₂ y k₁y)
  set k₃x := f (t + c₃ * h) (arg₃ x k₁x k₂x); set k₃y := f (t + c₃ * h) (arg₃ y k₁y k₂y)
  have hk₁ : |k₁x - k₁y| ≤ L * |x - y| := hf t x y
  have hk₂ : |k₂x - k₂y| ≤ L * K₂ * |x - y| :=
    (hf _ _ _).trans ((mul_le_mul_of_nonneg_left harg₂ hL).trans_eq (by ring))
  have hk₃ : |k₃x - k₃y| ≤ L * K₃ * |x - y| :=
    (hf _ _ _).trans ((mul_le_mul_of_nonneg_left (harg₃ hk₂) hL).trans_eq (by ring))
  rw [show (x + h * (b₁ * k₁x + b₂ * k₂x + b₃ * k₃x)) -
      (y + h * (b₁ * k₁y + b₂ * k₂y + b₃ * k₃y)) =
    (x - y) + h * (b₁ * (k₁x - k₁y) + b₂ * (k₂x - k₂y) + b₃ * (k₃x - k₃y)) by ring]
  calc _ ≤ |x - y| + h * (|b₁| * (L * |x - y|) + |b₂| * (L * K₂ * |x - y|) +
          |b₃| * (L * K₃ * |x - y|)) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg hh]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (linearComb2_sub_le b₁ b₂ _ _ _ _ hk₁ hk₂)
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk₃ (abs_nonneg _)))) hh
    _ = (1 + h * (L * (|b₁| + |b₂| * K₂ + |b₃| * K₃))) * |x - y| := by ring

/-- Explicit Lipschitz growth rate $\Lambda_{\mathrm{MQ2}}$ for two-stage MQ-RK2:
`L * (|b₁| + |b₂| * (1 + |a₂₁| * (b - a) * L) * √(1 + M_σ * a₂₁^2 * (b - a)^2))`. -/
noncomputable def mqRK2LipschitzRate (a₂₁ b₁ b₂ L M_σ a b : ℝ) : ℝ :=
  L * (|b₁| + |b₂| * (1 + |a₂₁| * (b - a) * L) * Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2))

/-- Definitional unfolding of `mqRK2LipschitzRate`. -/
lemma mqRK2LipschitzRate_def (a₂₁ b₁ b₂ L M_σ a b : ℝ) :
    mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b =
      L * (|b₁| + |b₂| * (1 + |a₂₁| * (b - a) * L) *
        Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2)) := by rw [mqRK2LipschitzRate]

/-- Nonnegativity of `mqRK2LipschitzRate` for $0 \le L$ and $a \le b$. -/
theorem mqRK2LipschitzRate_nonneg {a₂₁ b₁ b₂ L M_σ a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) :
    0 ≤ mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b := by
  rw [mqRK2LipschitzRate_def]; have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity

private lemma scaled_sub_le {f : ℝ → ℝ → ℝ} {a L t x y : ℝ}
    (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|) :
    |a * f t x - a * f t y| ≤ |a| * (L * |x - y|) := by
  rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hf t x y) (abs_nonneg _)

private lemma stage3_comb_sub_le {f : ℝ → ℝ → ℝ} {a₃₁ a₃₂ L K₂ t x y k₂x k₂y : ℝ}
    (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|) (hk₂ : |k₂x - k₂y| ≤ L * K₂ * |x - y|) :
    |(a₃₁ * f t x + a₃₂ * k₂x) - (a₃₁ * f t y + a₃₂ * k₂y)| ≤
      (|a₃₁| * L + |a₃₂| * L * K₂) * |x - y| := by
  rw [show (a₃₁ * f t x + a₃₂ * k₂x) - (a₃₁ * f t y + a₃₂ * k₂y) =
    a₃₁ * (f t x - f t y) + a₃₂ * (k₂x - k₂y) by ring]
  exact (linearComb2_sub_le _ _ _ _ _ _ (hf t x y) hk₂).trans_eq (by ring)

/-- One-step Lipschitz stability bound for MQ-RK2 (`mqRK2Step`). -/
theorem mqRK2Step_sub_le {f : ℝ → ℝ → ℝ} {a₂₁ b₁ b₂ c₂ σ L M_σ a b t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|)
    (hσ : |σ| ≤ M_σ) (hh : 0 ≤ h) (hhb : h ≤ b - a) :
    |mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h x - mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h y| ≤
      (1 + h * mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b) * |x - y| := by
  rw [mqRK2Step_apply, mqRK2Step_apply, mqRK2LipschitzRate_def]
  set S₁ := Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2)
  have harg₂ : |(x + h * a₂₁ * f t x) * mqRadialFactor σ a₂₁ h -
      (y + h * a₂₁ * f t y) * mqRadialFactor σ a₂₁ h| ≤
      ((1 + |a₂₁| * (b - a) * L) * S₁) * |x - y| := by
    rw [show (x + h * a₂₁ * f t x) * mqRadialFactor σ a₂₁ h -
        (y + h * a₂₁ * f t y) * mqRadialFactor σ a₂₁ h = (x + h * (a₂₁ * f t x)) *
        mqRadialFactor σ a₂₁ h - (y + h * (a₂₁ * f t y)) * mqRadialFactor σ a₂₁ h by ring]
    exact (mqStageArg_sub_le a₂₁ hσ hh hhb (scaled_sub_le hf)).trans_eq (by ring)
  simpa only [mul_assoc] using
    twoStage_sub_le (arg₂ := fun w k ↦ (w + h * a₂₁ * k) * mqRadialFactor σ a₂₁ h)
      (b₁ := b₁) (b₂ := b₂) (c₂ := c₂) (K₂ := (1 + |a₂₁| * (b - a) * L) * S₁) hL hf hh harg₂

/-- Explicit Lipschitz growth rate $\Lambda_{\mathrm{MQ3}}$ for three-stage MQ-RK3. -/
noncomputable def mqRK3LipschitzRate (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ) : ℝ :=
  let S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
  let S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
  let K₂ := (1 + |a₂₁| * (b - a) * L) * S₂
  let K₃ := (1 + |a₃₁| * (b - a) * L + |a₃₂| * (b - a) * L * K₂) * S₃
  L * (|b₁| + |b₂| * K₂ + |b₃| * K₃)

/-- Definitional unfolding of `mqRK3LipschitzRate`. -/
lemma mqRK3LipschitzRate_def (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ) :
    mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b =
      let S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
      let S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
      let K₂ := (1 + |a₂₁| * (b - a) * L) * S₂
      let K₃ := (1 + |a₃₁| * (b - a) * L + |a₃₂| * (b - a) * L * K₂) * S₃
      L * (|b₁| + |b₂| * K₂ + |b₃| * K₃) := by rw [mqRK3LipschitzRate]

/-- Nonnegativity of `mqRK3LipschitzRate` for $0 \le L$ and $a \le b$. -/
theorem mqRK3LipschitzRate_nonneg {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ}
    (hL : 0 ≤ L) (hab : a ≤ b) :
    0 ≤ mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b := by
  rw [mqRK3LipschitzRate_def]; have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity

/-- One-step Lipschitz stability bound for MQ-RK3 (`mqRK3Step`). -/
theorem mqRK3Step_sub_le {f : ℝ → ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ L M_σ a b t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|)
    (hσ₂ : |σ₂| ≤ M_σ) (hσ₃ : |σ₃| ≤ M_σ) (hh : 0 ≤ h) (hhb : h ≤ b - a) :
    |mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h x -
      mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h y| ≤
      (1 + h * mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b) * |x - y| := by
  rw [mqRK3Step_apply, mqRK3Step_apply, mqRK3LipschitzRate_def]
  set S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
  set S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
  set K₂ := (1 + |a₂₁| * (b - a) * L) * S₂
  set K₃ := (1 + |a₃₁| * (b - a) * L + |a₃₂| * (b - a) * L * K₂) * S₃
  have harg₂ : |(x + h * a₂₁ * f t x) * mqRadialFactor σ₂ c₂ h -
      (y + h * a₂₁ * f t y) * mqRadialFactor σ₂ c₂ h| ≤ K₂ * |x - y| := by
    rw [show (x + h * a₂₁ * f t x) * mqRadialFactor σ₂ c₂ h -
        (y + h * a₂₁ * f t y) * mqRadialFactor σ₂ c₂ h = (x + h * (a₂₁ * f t x)) *
        mqRadialFactor σ₂ c₂ h - (y + h * (a₂₁ * f t y)) * mqRadialFactor σ₂ c₂ h by ring]
    exact (mqStageArg_sub_le c₂ hσ₂ hh hhb (scaled_sub_le hf)).trans_eq (by ring)
  exact threeStage_sub_le (arg₂ := fun w k ↦ (w + h * a₂₁ * k) * mqRadialFactor σ₂ c₂ h)
    (arg₃ := fun w k₁ k₂ ↦ (w + h * (a₃₁ * k₁ + a₃₂ * k₂)) * mqRadialFactor σ₃ c₃ h)
    (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (c₂ := c₂) (c₃ := c₃) (K₂ := K₂) (K₃ := K₃) hL hf hh harg₂
    fun hk₂ ↦ (mqStageArg_sub_le c₃ hσ₃ hh hhb (stage3_comb_sub_le hf hk₂)).trans_eq (by ring)

/-- Explicit Lipschitz growth rate $\Lambda_{\mathrm{IMQ2}}$ for two-stage IMQ-RK2
with $0 < \delta \le 1 + \sigma a_{21}^2 h^2$. -/
noncomputable def imqRK2LipschitzRate (a₂₁ b₁ b₂ L M_σ δ a b : ℝ) : ℝ :=
  L * (|b₁| + |b₂| * (|a₂₁| * (b - a) * L * Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2) +
    1 / Real.sqrt δ))

/-- Definitional unfolding of `imqRK2LipschitzRate`. -/
lemma imqRK2LipschitzRate_def (a₂₁ b₁ b₂ L M_σ δ a b : ℝ) :
    imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b = L * (|b₁| + |b₂| * (|a₂₁| * (b - a) * L *
      Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2) + 1 / Real.sqrt δ)) := by
  rw [imqRK2LipschitzRate]

/-- Nonnegativity of `imqRK2LipschitzRate` for $0 \le L$ and $a \le b$. -/
theorem imqRK2LipschitzRate_nonneg {a₂₁ b₁ b₂ L M_σ δ a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) :
    0 ≤ imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b := by
  rw [imqRK2LipschitzRate_def]; have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity

/-- One-step Lipschitz stability bound for IMQ-RK2 (`imqRK2Step`). -/
theorem imqRK2Step_sub_le {f : ℝ → ℝ → ℝ} {a₂₁ b₁ b₂ c₂ σ L M_σ δ a b t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|)
    (hσ : |σ| ≤ M_σ) (hδ_pos : 0 < δ) (hδ : δ ≤ 1 + σ * a₂₁ ^ 2 * h ^ 2)
    (hh : 0 ≤ h) (hhb : h ≤ b - a) :
    |imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h x - imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h y| ≤
      (1 + h * imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b) * |x - y| := by
  rw [imqRK2Step_apply, imqRK2Step_apply, imqRK2LipschitzRate_def]
  set S₁ := Real.sqrt (1 + M_σ * a₂₁ ^ 2 * (b - a) ^ 2)
  have harg₂ : |(mqRadialFactor σ a₂₁ h * h * a₂₁ * f t x + x / mqRadialFactor σ a₂₁ h) -
      (mqRadialFactor σ a₂₁ h * h * a₂₁ * f t y + y / mqRadialFactor σ a₂₁ h)| ≤
      (|a₂₁| * (b - a) * L * S₁ + 1 / Real.sqrt δ) * |x - y| := by
    rw [show (mqRadialFactor σ a₂₁ h * h * a₂₁ * f t x + x / mqRadialFactor σ a₂₁ h) -
        (mqRadialFactor σ a₂₁ h * h * a₂₁ * f t y + y / mqRadialFactor σ a₂₁ h) =
      (mqRadialFactor σ a₂₁ h * h * (a₂₁ * f t x) + x / mqRadialFactor σ a₂₁ h) -
        (mqRadialFactor σ a₂₁ h * h * (a₂₁ * f t y) + y / mqRadialFactor σ a₂₁ h) by ring]
    exact (imqStageArg_sub_le a₂₁ hσ hδ_pos hδ hh hhb (scaled_sub_le hf)).trans_eq (by ring)
  exact twoStage_sub_le
    (arg₂ := fun w k ↦ mqRadialFactor σ a₂₁ h * h * a₂₁ * k + w / mqRadialFactor σ a₂₁ h)
    (b₁ := b₁) (b₂ := b₂) (c₂ := c₂) (K₂ := |a₂₁| * (b - a) * L * S₁ + 1 / Real.sqrt δ)
    hL hf hh harg₂

/-- Explicit Lipschitz growth rate $\Lambda_{\mathrm{IMQ3}}$ for three-stage IMQ-RK3
with $0 < \delta \le 1 + \sigma_k c_k^2 h^2$. -/
noncomputable def imqRK3LipschitzRate (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b : ℝ) : ℝ :=
  let S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
  let S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
  let K₂ := |a₂₁| * (b - a) * L * S₂ + 1 / Real.sqrt δ
  let K₃ := S₃ * (b - a) * (|a₃₁| * L + |a₃₂| * L * K₂) + 1 / Real.sqrt δ
  L * (|b₁| + |b₂| * K₂ + |b₃| * K₃)

/-- Definitional unfolding of `imqRK3LipschitzRate`. -/
lemma imqRK3LipschitzRate_def (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b : ℝ) :
    imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b =
      let S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
      let S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
      let K₂ := |a₂₁| * (b - a) * L * S₂ + 1 / Real.sqrt δ
      let K₃ := S₃ * (b - a) * (|a₃₁| * L + |a₃₂| * L * K₂) + 1 / Real.sqrt δ
      L * (|b₁| + |b₂| * K₂ + |b₃| * K₃) := by rw [imqRK3LipschitzRate]

/-- Nonnegativity of `imqRK3LipschitzRate` for $0 \le L$ and $a \le b$. -/
theorem imqRK3LipschitzRate_nonneg {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b : ℝ}
    (hL : 0 ≤ L) (hab : a ≤ b) :
    0 ≤ imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b := by
  rw [imqRK3LipschitzRate_def]; have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity

/-- One-step Lipschitz stability bound for IMQ-RK3 (`imqRK3Step`). -/
theorem imqRK3Step_sub_le {f : ℝ → ℝ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ L M_σ δ a b t h x y : ℝ}
    (hL : 0 ≤ L) (hf : ∀ s u v, |f s u - f s v| ≤ L * |u - v|)
    (hσ₂ : |σ₂| ≤ M_σ) (hσ₃ : |σ₃| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ₂ : δ ≤ 1 + σ₂ * c₂ ^ 2 * h ^ 2) (hδ₃ : δ ≤ 1 + σ₃ * c₃ ^ 2 * h ^ 2)
    (hh : 0 ≤ h) (hhb : h ≤ b - a) :
    |imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h x -
      imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h y| ≤
      (1 + h * imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b) * |x - y| := by
  rw [imqRK3Step_apply, imqRK3Step_apply, imqRK3LipschitzRate_def]
  set S₂ := Real.sqrt (1 + M_σ * c₂ ^ 2 * (b - a) ^ 2)
  set S₃ := Real.sqrt (1 + M_σ * c₃ ^ 2 * (b - a) ^ 2)
  set K₂ := |a₂₁| * (b - a) * L * S₂ + 1 / Real.sqrt δ
  set K₃ := S₃ * (b - a) * (|a₃₁| * L + |a₃₂| * L * K₂) + 1 / Real.sqrt δ
  have harg₂ : |(mqRadialFactor σ₂ c₂ h * h * a₂₁ * f t x + x / mqRadialFactor σ₂ c₂ h) -
      (mqRadialFactor σ₂ c₂ h * h * a₂₁ * f t y + y / mqRadialFactor σ₂ c₂ h)| ≤ K₂ * |x - y| := by
    rw [show (mqRadialFactor σ₂ c₂ h * h * a₂₁ * f t x + x / mqRadialFactor σ₂ c₂ h) -
        (mqRadialFactor σ₂ c₂ h * h * a₂₁ * f t y + y / mqRadialFactor σ₂ c₂ h) =
      (mqRadialFactor σ₂ c₂ h * h * (a₂₁ * f t x) + x / mqRadialFactor σ₂ c₂ h) -
        (mqRadialFactor σ₂ c₂ h * h * (a₂₁ * f t y) + y / mqRadialFactor σ₂ c₂ h) by ring]
    exact (imqStageArg_sub_le c₂ hσ₂ hδ_pos hδ₂ hh hhb (scaled_sub_le hf)).trans_eq (by ring)
  exact threeStage_sub_le
    (arg₂ := fun w k ↦ mqRadialFactor σ₂ c₂ h * h * a₂₁ * k + w / mqRadialFactor σ₂ c₂ h)
    (arg₃ := fun w k₁ k₂ ↦
      mqRadialFactor σ₃ c₃ h * h * (a₃₁ * k₁ + a₃₂ * k₂) + w / mqRadialFactor σ₃ c₃ h)
    (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (c₂ := c₂) (c₃ := c₃) (K₂ := K₂) (K₃ := K₃) hL hf hh harg₂
    fun hk₂ ↦ (imqStageArg_sub_le c₃ hσ₃ hδ_pos hδ₃ hh hhb
      (stage3_comb_sub_le hf hk₂)).trans_eq (by ring)

end OneStepLipschitz

/-! ### Global Convergence Reductions from Local Truncation Bounds -/

section ConvergenceReductions

/-- If $0 \le e_N \le C \tau_N$ eventually and $\tau_N \to 0$, then $e_N \to 0$. -/
theorem tendsto_zero_of_eventually_le_const_mul {err normTau : ℕ → ℝ} (C : ℝ)
    (h0 : ∀ N, 0 ≤ err N) (hle : ∀ᶠ N in Filter.atTop, err N ≤ C * normTau N)
    (hlim : Filter.Tendsto normTau Filter.atTop (nhds 0)) :
    Filter.Tendsto err Filter.atTop (nhds 0) :=
  squeeze_zero' (Filter.Eventually.of_forall h0) hle (by simpa using hlim.const_mul C)

/-- Uniform step size $h = (b - a) / N$ satisfies $0 \le h \le b - a$ and $N h = b - a$. -/
lemma grid_step_properties {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 0 < N) :
    0 ≤ (b - a) / (N : ℝ) ∧ (b - a) / (N : ℝ) ≤ b - a ∧ (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := by
  have hab' : 0 ≤ b - a := sub_nonneg.mpr hab
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact ⟨div_nonneg hab' hN_pos.le,
    (div_le_div_of_nonneg_left hab' zero_lt_one (Nat.one_le_cast.mpr hN)).trans_eq (div_one _),
    mul_div_cancel₀ (b - a) hN_pos.ne'⟩

/-- Every grid node $t_m = a + m (b - a) / N$ with $m < N$ lies in $[a, b]$. -/
lemma uniformGridPoint_mem_Icc {a b : ℝ} {N m : ℕ} (hab : a ≤ b) (hN : 0 < N)
    (hm : m < N) : uniformGridPoint a ((b - a) / (N : ℝ)) m ∈ Set.Icc a b := by
  obtain ⟨hh, _, hNh⟩ := grid_step_properties hab hN; rw [uniformGridPoint_def]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg m) hh],
    by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hh]⟩

private lemma global_order_bound {err : ℝ} {τ : ℕ → ℝ} {A C_τ h : ℝ} {N p : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ C_τ) (hh : 0 ≤ h)
    (hconv : err ≤ A * maxTruncationError τ N) (hτ : ∀ m < N, |τ m| ≤ C_τ * h ^ p) :
    err ≤ A * C_τ * h ^ p :=
  (hconv.trans (mul_le_mul_of_nonneg_left
    (maxTruncationError_le (mul_nonneg hC (pow_nonneg hh p)) hτ) hA)).trans_eq (by ring)

/-- Global error bound for MQ-RK2 in terms of $\max_{0 \le m < N} |\tau_m|$. -/
theorem mqRK2_global_error_le_of_truncation {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} {N n : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ : ∀ m < N, |σ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hloc : ∀ m < N, |mqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
        (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤ (b - a) *
      Real.exp (mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b * (b - a)) * maxTruncationError τ N :=
  let ⟨hh, hhb, hNh⟩ := grid_step_properties hab hN
  abs_rbfRKGridIterate_sub_le hh (mqRK2LipschitzRate_nonneg hL hab) hNh hn
    (fun m hm _ _ ↦ mqRK2Step_sub_le hL hf (hσ m hm) hh hhb) hloc

/-- Global $\mathcal{O}(h^p)$ error bound for MQ-RK2 from an $\mathcal{O}(h^p)$ truncation bound. -/
theorem mqRK2_global_error_le_of_order {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ C_τ a b : ℝ} {N n p : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ : ∀ m < N, |σ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hC : 0 ≤ C_τ)
    (hloc : ∀ m < N, |mqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
        (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|)
    (hτ : ∀ m < N, |τ m| ≤ C_τ * ((b - a) / (N : ℝ)) ^ p) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤ (b - a) *
      Real.exp (mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b * (b - a)) * C_τ *
        ((b - a) / (N : ℝ)) ^ p :=
  global_order_bound (mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le) hC
    (grid_step_properties hab hN).1 (mqRK2_global_error_le_of_truncation hab hN hn hL hf hσ hloc)
    hτ

/-- Asymptotic convergence of MQ-RK2 as $N \to \infty$ from vanishing max truncation error. -/
theorem mqRK2_tendsto_of_truncation {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|) (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N)
    (hloc : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      |mqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
          (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
        u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ N m|)
    (hτ : Filter.Tendsto (fun N : ℕ ↦ maxTruncationError (τ N) N) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) :=
  tendsto_zero_of_eventually_le_const_mul
    ((b - a) * Real.exp (mqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ a b * (b - a)))
    (fun _ ↦ abs_nonneg _) (by
      filter_upwards [Filter.eventually_gt_atTop 0, hn, hloc] with N hN hnN hlocN
      exact mqRK2_global_error_le_of_truncation hab hN hnN hL hf
        (fun _ hm ↦ hσ _ (uniformGridPoint_mem_Icc hab hN hm)) hlocN) hτ

/-- Global error bound for MQ-RK3 in terms of $\max_{0 \le m < N} |\tau_m|$. -/
theorem mqRK3_global_error_le_of_truncation {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} {N n : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ m < N, |σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hσ₃ : ∀ m < N, |σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hloc : ∀ m < N, |mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃
        (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)) (uniformGridPoint a ((b - a) / (N : ℝ)) m)
        ((b - a) / (N : ℝ)) (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤
      (b - a) * Real.exp (mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b * (b - a)) *
        maxTruncationError τ N :=
  let ⟨hh, hhb, hNh⟩ := grid_step_properties hab hN
  abs_rbfRKGridIterate_sub_le hh (mqRK3LipschitzRate_nonneg hL hab) hNh hn
    (fun m hm _ _ ↦ mqRK3Step_sub_le hL hf (hσ₂ m hm) (hσ₃ m hm) hh hhb) hloc

/-- Global $\mathcal{O}(h^p)$ error bound for MQ-RK3 from an $\mathcal{O}(h^p)$ truncation bound. -/
theorem mqRK3_global_error_le_of_order {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ C_τ a b : ℝ} {N n p : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ m < N, |σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hσ₃ : ∀ m < N, |σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hC : 0 ≤ C_τ)
    (hloc : ∀ m < N, |mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃
        (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)) (uniformGridPoint a ((b - a) / (N : ℝ)) m)
        ((b - a) / (N : ℝ)) (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|)
    (hτ : ∀ m < N, |τ m| ≤ C_τ * ((b - a) / (N : ℝ)) ^ p) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤
      (b - a) * Real.exp (mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b * (b - a)) *
        C_τ * ((b - a) / (N : ℝ)) ^ p :=
  global_order_bound (mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le) hC
    (grid_step_properties hab hN).1
    (mqRK3_global_error_le_of_truncation hab hN hn hL hf hσ₂ hσ₃ hloc) hτ

/-- Asymptotic convergence of MQ-RK3 as $N \to \infty$ from vanishing max truncation error. -/
theorem mqRK3_tendsto_of_truncation {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N)
    (hloc : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      |mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
          (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
        u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ N m|)
    (hτ : Filter.Tendsto (fun N : ℕ ↦ maxTruncationError (τ N) N) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) :=
  tendsto_zero_of_eventually_le_const_mul
    ((b - a) * Real.exp (mqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ a b * (b - a)))
    (fun _ ↦ abs_nonneg _) (by
      filter_upwards [Filter.eventually_gt_atTop 0, hn, hloc] with N hN hnN hlocN
      exact mqRK3_global_error_le_of_truncation hab hN hnN hL hf
        (fun _ hm ↦ hσ₂ _ (uniformGridPoint_mem_Icc hab hN hm))
        (fun _ hm ↦ hσ₃ _ (uniformGridPoint_mem_Icc hab hN hm)) hlocN) hτ

/-- Global error bound for IMQ-RK2 in terms of $\max_{0 \le m < N} |\tau_m|$. -/
theorem imqRK2_global_error_le_of_truncation {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ δ a b : ℝ} {N n : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ : ∀ m < N, |σ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ : ∀ m < N,
      δ ≤ 1 + σ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * a₂₁ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hloc : ∀ m < N, |imqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
        (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤ (b - a) *
      Real.exp (imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b * (b - a)) * maxTruncationError τ N :=
  let ⟨hh, hhb, hNh⟩ := grid_step_properties hab hN
  abs_rbfRKGridIterate_sub_le hh (imqRK2LipschitzRate_nonneg hL hab) hNh hn
    (fun m hm _ _ ↦ imqRK2Step_sub_le hL hf (hσ m hm) hδ_pos (hδ m hm) hh hhb) hloc

/-- Global $\mathcal{O}(h^p)$ error bound for IMQ-RK2 from an $\mathcal{O}(h^p)$ residual. -/
theorem imqRK2_global_error_le_of_order {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ δ C_τ a b : ℝ} {N n p : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ : ∀ m < N, |σ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ : ∀ m < N,
      δ ≤ 1 + σ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * a₂₁ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hC : 0 ≤ C_τ)
    (hloc : ∀ m < N, |imqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
        (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|)
    (hτ : ∀ m < N, |τ m| ≤ C_τ * ((b - a) / (N : ℝ)) ^ p) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤ (b - a) *
      Real.exp (imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b * (b - a)) * C_τ *
        ((b - a) / (N : ℝ)) ^ p :=
  global_order_bound (mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le) hC
    (grid_step_properties hab hN).1
    (imqRK2_global_error_le_of_truncation hab hN hn hL hf hσ hδ_pos hδ hloc) hτ

/-- Asymptotic convergence of IMQ-RK2 as $N \to \infty$ from vanishing max truncation error. -/
theorem imqRK2_tendsto_of_truncation {f : ℝ → ℝ → ℝ} {σ u : ℝ → ℝ} {τ : ℕ → ℕ → ℝ}
    {a₂₁ b₁ b₂ c₂ L M_σ δ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ : ∀ t ∈ Set.Icc a b, |σ t| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      δ ≤ 1 + σ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * a₂₁ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N)
    (hloc : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      |imqRK2Step f a₂₁ b₁ b₂ c₂ (σ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
          (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
        u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ N m|)
    (hτ : Filter.Tendsto (fun N : ℕ ↦ maxTruncationError (τ N) N) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ (σ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) :=
  tendsto_zero_of_eventually_le_const_mul
    ((b - a) * Real.exp (imqRK2LipschitzRate a₂₁ b₁ b₂ L M_σ δ a b * (b - a)))
    (fun _ ↦ abs_nonneg _) (by
      filter_upwards [Filter.eventually_gt_atTop 0, hδ, hn, hloc] with N hN hδN hnN hlocN
      exact imqRK2_global_error_le_of_truncation hab hN hnN hL hf
        (fun _ hm ↦ hσ _ (uniformGridPoint_mem_Icc hab hN hm)) hδ_pos hδN hlocN) hτ

/-- Global error bound for IMQ-RK3 in terms of $\max_{0 \le m < N} |\tau_m|$. -/
theorem imqRK3_global_error_le_of_truncation {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b : ℝ} {N n : ℕ} (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N)
    (hL : 0 ≤ L) (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ m < N, |σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hσ₃ : ∀ m < N, |σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ₂ : ∀ m < N,
      δ ≤ 1 + σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₂ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hδ₃ : ∀ m < N,
      δ ≤ 1 + σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₃ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hloc : ∀ m < N, |imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃
        (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)) (uniformGridPoint a ((b - a) / (N : ℝ)) m)
        ((b - a) / (N : ℝ)) (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤
      (b - a) * Real.exp (imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b * (b - a)) *
        maxTruncationError τ N :=
  let ⟨hh, hhb, hNh⟩ := grid_step_properties hab hN
  abs_rbfRKGridIterate_sub_le hh (imqRK3LipschitzRate_nonneg hL hab) hNh hn
    (fun m hm _ _ ↦ imqRK3Step_sub_le hL hf (hσ₂ m hm) (hσ₃ m hm) hδ_pos (hδ₂ m hm) (hδ₃ m hm)
      hh hhb) hloc

/-- Global $\mathcal{O}(h^p)$ error bound for IMQ-RK3 from an $\mathcal{O}(h^p)$ residual. -/
theorem imqRK3_global_error_le_of_order {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ C_τ a b : ℝ} {N n p : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hn : n ≤ N) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ m < N, |σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ)
    (hσ₃ : ∀ m < N, |σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)| ≤ M_σ) (hδ_pos : 0 < δ)
    (hδ₂ : ∀ m < N,
      δ ≤ 1 + σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₂ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hδ₃ : ∀ m < N,
      δ ≤ 1 + σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₃ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hC : 0 ≤ C_τ)
    (hloc : ∀ m < N, |imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃
        (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
        (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m)) (uniformGridPoint a ((b - a) / (N : ℝ)) m)
        ((b - a) / (N : ℝ)) (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
      u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ m|)
    (hτ : ∀ m < N, |τ m| ≤ C_τ * ((b - a) / (N : ℝ)) ^ p) :
    |u (uniformGridPoint a ((b - a) / (N : ℝ)) n) -
      rbfRKGridIterate (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) n| ≤
      (b - a) * Real.exp (imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b * (b - a)) *
        C_τ * ((b - a) / (N : ℝ)) ^ p :=
  global_order_bound (mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le) hC
    (grid_step_properties hab hN).1
    (imqRK3_global_error_le_of_truncation hab hN hn hL hf hσ₂ hσ₃ hδ_pos hδ₂ hδ₃ hloc) hτ

/-- Asymptotic convergence of IMQ-RK3 as $N \to \infty$ from vanishing max truncation error. -/
theorem imqRK3_tendsto_of_truncation {f : ℝ → ℝ → ℝ} {σ₂ σ₃ u : ℝ → ℝ} {τ : ℕ → ℕ → ℝ}
    {a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b : ℝ} {n : ℕ → ℕ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ s x y, |f s x - f s y| ≤ L * |x - y|)
    (hσ₂ : ∀ t ∈ Set.Icc a b, |σ₂ t| ≤ M_σ) (hσ₃ : ∀ t ∈ Set.Icc a b, |σ₃ t| ≤ M_σ)
    (hδ_pos : 0 < δ)
    (hδ₂ : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      δ ≤ 1 + σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₂ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hδ₃ : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      δ ≤ 1 + σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m) * c₃ ^ 2 * ((b - a) / (N : ℝ)) ^ 2)
    (hn : ∀ᶠ (N : ℕ) in Filter.atTop, n N ≤ N)
    (hloc : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m < N,
      |imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (σ₃ (uniformGridPoint a ((b - a) / (N : ℝ)) m))
          (uniformGridPoint a ((b - a) / (N : ℝ)) m) ((b - a) / (N : ℝ))
          (u (uniformGridPoint a ((b - a) / (N : ℝ)) m)) -
        u (uniformGridPoint a ((b - a) / (N : ℝ)) (m + 1))| ≤ ((b - a) / (N : ℝ)) * |τ N m|)
    (hτ : Filter.Tendsto (fun N : ℕ ↦ maxTruncationError (τ N) N) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ |u (uniformGridPoint a ((b - a) / (N : ℝ)) (n N)) -
      rbfRKGridIterate (fun t h v ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ (σ₂ t) (σ₃ t) t h v)
        a ((b - a) / (N : ℝ)) (u a) (n N)|) Filter.atTop (nhds 0) :=
  tendsto_zero_of_eventually_le_const_mul
    ((b - a) * Real.exp (imqRK3LipschitzRate a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ L M_σ δ a b * (b - a)))
    (fun _ ↦ abs_nonneg _) (by
      filter_upwards [Filter.eventually_gt_atTop 0, hδ₂, hδ₃, hn, hloc] with
        N hN hδ₂N hδ₃N hnN hlocN
      exact imqRK3_global_error_le_of_truncation hab hN hnN hL hf
        (fun _ hm ↦ hσ₂ _ (uniformGridPoint_mem_Icc hab hN hm))
        (fun _ hm ↦ hσ₃ _ (uniformGridPoint_mem_Icc hab hN hm)) hδ_pos hδ₂N hδ₃N hlocN) hτ

end ConvergenceReductions

end Papers.arxiv_2507_14474
