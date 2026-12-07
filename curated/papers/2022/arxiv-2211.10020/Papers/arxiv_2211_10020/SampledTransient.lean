module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.SampledStability

/-!
# Sampled-Data Matrix Recurrence and Theorem 1 Transient Bound

This module formalizes Appendix A Part 2 (lines 807–908) and Theorem 1 (`\label{thm:main-result}`,
Eq. (11), `\eqref{eq:transient_sampled}`, lines 553–577) of Cothren, Bianchin, Dean, and
Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`). Counterexamples for the minor repairable source
discrepancies are proved in `Papers/arxiv_2211_10020/ErrataWitnesses.lean` and documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2211_10020.Vec2Le`,
  `Papers.arxiv_2211_10020.omegaVec`,
  `Papers.arxiv_2211_10020.part2_matrix_recurrence`,
  `Papers.arxiv_2211_10020.vec2Le_iterated_matrix_recurrence`,
  `Papers.arxiv_2211_10020.exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`,
  `Papers.arxiv_2211_10020.part2_omega_norm_bound`: Appendix A Part 2 vector recurrence,
  elementary Schur power-decay theorem, and geometric-series norm bound
  (Eqs. (19)–(27), `\eqref{eq:matrix-summary}`–`\eqref{eq:MIN_5}`, lines 817–867).
- `Papers.arxiv_2211_10020.m1_m2_equilibrium_norm_bounds`,
  `Papers.arxiv_2211_10020.m1_m2_shifted_tracking_norm_bounds`,
  `Papers.arxiv_2211_10020.perception_state_error_bound`,
  `Papers.arxiv_2211_10020.thm1_sampled_transient_bound_of_schur`,
  `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`: Lyapunov comparability bounds
  (Eq. (28), `\eqref{eq:m1m2Bounds}`, lines 870–882), perception error decomposition (lines
  901–908), and Theorem 1 (`\label{thm:main-result}`, Eq. (11), `\eqref{eq:transient_sampled}`,
  lines 553–577).
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

/-! ### Appendix Part 2: Matrix Recurrence and Theorem 1 (`\label{thm:main-result}`) -/

section AppendixPart2

/-- Componentwise inequality `v \le w` on `\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)`
used in the vector recurrence `\eqref{eq:matrix-summary}` (lines 796–804). -/
def Vec2Le (v w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v 0 ≤ w 0 ∧ v 1 ≤ w 1

theorem vec2Le_def (v w : EuclideanSpace ℝ (Fin 2)) :
    Vec2Le v w = (v 0 ≤ w 0 ∧ v 1 ≤ w 1) := by
  rfl

@[simp] theorem vec2Le_iff {v w : EuclideanSpace ℝ (Fin 2)} :
    Vec2Le v w ↔ v 0 ≤ w 0 ∧ v 1 ≤ w 1 :=
  Iff.rfl

/-- State-Lyapunov vector `\omega_k := [\|u_k - u_k^*\|, W_k]^\top \in \mathbb{R}^2`
(`main-corrected-2.tex`, lines 807–812). -/
def omegaVec (u_err W_k : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => u_err
    | 1 => W_k

theorem omegaVec_def (u_err W_k : ℝ) :
    omegaVec u_err W_k =
      WithLp.toLp 2 fun i ↦
        match i with
        | 0 => u_err
        | 1 => W_k := by
  rfl

@[simp] theorem omegaVec_zero (u_err W_k : ℝ) : omegaVec u_err W_k 0 = u_err := by
  rfl

@[simp] theorem omegaVec_one (u_err W_k : ℝ) : omegaVec u_err W_k 1 = W_k := by
  rfl

@[simp] theorem norm_omegaVec_sq (u_err W_k : ℝ) :
    ‖omegaVec u_err W_k‖ ^ 2 = u_err ^ 2 + W_k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma toEuclideanRectCLM_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanRectCLM v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanRectCLM_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanRectCLM v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For non-negative `2`-vectors `0 \le v \le w`, the Euclidean norm is monotone:
`\|v\| \le \|w\|` (`main-corrected-2.tex`, line 832). -/
theorem norm_le_of_vec2Le {v w : EuclideanSpace ℝ (Fin 2)}
    (hv0 : 0 ≤ v 0) (hv1 : 0 ≤ v 1) (hle : Vec2Le v w) :
    ‖v‖ ≤ ‖w‖ := by
  rw [vec2Le_iff] at hle
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg w)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **Appendix Part 2 one-step matrix recurrence** (`\eqref{eq:matrix-summary}`, lines 781–798,
repaired for post-update `W_k`): combining the coupled one-step bounds for `\|u_{k+1} - u_{k+1}^*\|`
and `W_{k+1}` with `c_P \le 1` yields
`\omega_{k+1} \le \widetilde M_1 \omega_k + \widetilde M_2 \nu_k`
`+ \sigma_w'(\bar w) \widetilde M_3`. -/
theorem part2_matrix_recurrence
    {u_err_next W_next u_err_k W_k du_diff e_err σ_prime c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ}
    (hc_P_le : c_P ≤ 1) (hdu_nonneg : 0 ≤ du_diff)
    (h_u : u_err_next ≤
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) *
          (Real.exp (-d₃ * τ / 2) * W_k + Real.sqrt τ * σ_prime) +
        η * ℓ_x * ℓ_hu * e_err + c_P * (du_diff + u_err_k))
    (h_W : W_next ≤
      lyapunovDecayFactor d₁ d₂ d₃ τ * (1 + η * ℓ_x * ℓ_hu ^ 2) * W_k +
        Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * ℓ_hu ^ 2) * σ_prime +
        Real.sqrt d₂ * ℓ_hu * (c_P + 1) * u_err_k +
        Real.sqrt d₂ * ℓ_hu * η * ℓ_x * ℓ_hu * e_err +
        Real.sqrt d₂ * ℓ_hu * (c_P + 1) * du_diff) :
    Vec2Le (omegaVec u_err_next W_next)
      ((repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu).toEuclideanRectCLM
          (omegaVec u_err_k W_k) +
        (repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu).toEuclideanRectCLM
          (omegaVec du_diff e_err) +
        σ_prime • repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x ℓ_hu) := by
  rw [vec2Le_iff]
  constructor
  · simp only [omegaVec_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toEuclideanRectCLM_apply_zero, repairedStabilityMatrixM1_zero_zero,
      repairedStabilityMatrixM1_zero_one, repairedStabilityMatrixM2_zero_zero,
      repairedStabilityMatrixM2_zero_one, repairedStabilityVectorM3_zero, omegaVec_one]
    have h_cp_du : c_P * du_diff ≤ 1 * du_diff :=
      mul_le_mul_of_nonneg_right hc_P_le hdu_nonneg
    have h_alg :
        (η * ℓ_x * ℓ_hu / Real.sqrt d₁) *
            (Real.exp (-d₃ * τ / 2) * W_k + Real.sqrt τ * σ_prime) =
          (η * ℓ_x * ℓ_hu * Real.exp (-d₃ * τ / 2) / Real.sqrt d₁) * W_k +
            σ_prime * (η * ℓ_x * ℓ_hu / Real.sqrt d₁ * Real.sqrt τ) := by
      ring
    linarith
  · simp only [omegaVec_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toEuclideanRectCLM_apply_one, repairedStabilityMatrixM1_one_zero,
      repairedStabilityMatrixM1_one_one, repairedStabilityMatrixM2_one_zero,
      repairedStabilityMatrixM2_one_one, repairedStabilityVectorM3_one, omegaVec_zero]
    linarith

/-- Non-negative `2 \times 2` matrix preserves `Vec2Le`: if all entries of `A` are non-negative
and `Vec2Le v w`, then `Vec2Le (A v) (A w)`. -/
theorem vec2Le_toEuclideanRectCLM {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v w : EuclideanSpace ℝ (Fin 2)} (hle : Vec2Le v w) :
    Vec2Le (A.toEuclideanRectCLM v) (A.toEuclideanRectCLM w) := by
  rw [vec2Le_iff] at hle ⊢
  rcases hle with ⟨h0, h1⟩
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  rw [toEuclideanRectCLM_apply_zero, toEuclideanRectCLM_apply_zero,
    toEuclideanRectCLM_apply_one, toEuclideanRectCLM_apply_one]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Componentwise unrolling of `\omega_{s+1} \le M_1 \omega_s + f_s` over a finite horizon
`0 \le s < k` (`\eqref{eq:matrix-summary-k+1-times}`, lines 801–804): if all entries of `M_1` are
non-negative, then `\omega_k \le M_1^k \omega_0 + \sum_{s=0}^{k-1} M_1^{k-1-s} f_s`. -/
theorem vec2Le_iterated_matrix_recurrence
    {M₁ : Matrix (Fin 2) (Fin 2) ℝ} (hM₁ : ∀ i j, 0 ≤ M₁ i j)
    {ω f : ℕ → EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hstep : ∀ s < k, Vec2Le (ω (s + 1)) (M₁.toEuclideanRectCLM (ω s) + f s)) :
    Vec2Le (ω k)
      ((M₁ ^ k).toEuclideanRectCLM (ω 0) +
        ∑ s ∈ Finset.range k, (M₁ ^ (k - 1 - s)).toEuclideanRectCLM (f s)) := by
  have h_mul_apply : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (A * B).toEuclideanRectCLM v = A.toEuclideanRectCLM (B.toEuclideanRectCLM v) := by
    intro A B v
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  induction k with
  | zero =>
      rw [vec2Le_iff]
      simp
  | succ k ih =>
      have h_ih := ih (fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs))
      have h_ih_mul := vec2Le_toEuclideanRectCLM hM₁ h_ih
      have h_step_k := hstep k (Nat.lt_succ_self k)
      rw [vec2Le_iff] at h_ih_mul h_step_k ⊢
      have h_sum_eq : M₁.toEuclideanRectCLM
          ((M₁ ^ k).toEuclideanRectCLM (ω 0) +
            ∑ s ∈ Finset.range k, (M₁ ^ (k - 1 - s)).toEuclideanRectCLM (f s)) + f k =
          (M₁ ^ (k + 1)).toEuclideanRectCLM (ω 0) +
            ∑ s ∈ Finset.range (k + 1), (M₁ ^ (k - s)).toEuclideanRectCLM (f s) := by
        rw [map_add, map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero]
        have h_id : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanRectCLM (f k) = f k := by
          ext i
          fin_cases i <;> simp
        rw [h_id, pow_succ', h_mul_apply, add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_lt : s < k := Finset.mem_range.mp hs
        have h_sub : k - s = (k - 1 - s) + 1 := by omega
        rw [h_sub, pow_succ', h_mul_apply]
      simp only [Nat.add_sub_cancel]
      rw [← h_sum_eq]
      exact ⟨le_trans h_step_k.1 (add_le_add_left h_ih_mul.1 _),
        le_trans h_step_k.2 (add_le_add_left h_ih_mul.2 _)⟩

/-- Operator-norm bound for `Matrix.toEuclideanRectCLM`:
`\|A v\| \le \mathrm{l2OpNorm}(A) \|v\|`. -/
theorem norm_toEuclideanRectCLM_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖A.toEuclideanRectCLM v‖ ≤ Matrix.l2OpNorm A * ‖v‖ := by
  rw [Matrix.l2OpNorm_def]
  exact ContinuousLinearMap.le_opNorm A.toEuclideanRectCLM v

private lemma matrix_pow_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ k : ℕ, ∀ i j, 0 ≤ (A ^ k) i j
  | 0, i, j => by
      by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
      rw [pow_succ']
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact add_nonneg
        (mul_nonneg (hA i 0) (matrix_pow_nonneg hA k 0 j))
        (mul_nonneg (hA i 1) (matrix_pow_nonneg hA k 1 j))

/-- **Elementary Perron–Frobenius Schur power-decay theorem** (`main-corrected-2.tex`, lines
827–831):
if `A \in \mathbb{R}^{2 \times 2}` has non-negative entries, `A_{11} < 1`, and satisfies the Jury
condition `\mathrm{tr}(A) < 1 + \det(A)`, then there exist constants `r > 0` and `c \in (0, 1)`
such that `\|A^k\|_2 \le r c^k` for all `k \in \mathbb{N}`. -/
theorem exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h11 : A 1 1 < 1) (htr : A.trace < 1 + A.det) :
    ∃ r > 0, ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, Matrix.l2OpNorm (A ^ k) ≤ r * c ^ k := by
  set a := A 0 0
  set b := A 0 1
  set c₀ := A 1 0
  set d := A 1 1
  have ha0 : 0 ≤ a := hA 0 0
  have hb0 : 0 ≤ b := hA 0 1
  have hc0 : 0 ≤ c₀ := hA 1 0
  have hd0 : 0 ≤ d := hA 1 1
  have htr' : a + d < 1 + (a * d - b * c₀) := by
    simpa [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, a, b, c₀, d] using htr
  have hgap : 0 < (1 - a) * (1 - d) - b * c₀ := by nlinarith
  have h1d_pos : 0 < 1 - d := by linarith
  set δ := ((1 - a) * (1 - d) - b * c₀) / (2 * (b + 1))
  have hδ_pos : 0 < δ := div_pos hgap (by linarith)
  set v₀ : ℝ := 1
  set v₁ : ℝ := (c₀ + δ) / (1 - d)
  have hv₀_pos : 0 < v₀ := zero_lt_one
  have hv₁_pos : 0 < v₁ := div_pos (by linarith) h1d_pos
  have hrow0 : a * v₀ + b * v₁ < v₀ := by
    have hbδ : b * δ < (1 - a) * (1 - d) - b * c₀ := by
      have hfrac : b / (2 * (b + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have heq : b * δ = (b / (2 * (b + 1))) * ((1 - a) * (1 - d) - b * c₀) := by
        dsimp [δ]; ring
      rw [heq]
      nlinarith
    have hmul : b * (c₀ + δ) < (1 - a) * (1 - d) := by linarith
    have hdiv : b * v₁ < 1 - a := by
      dsimp [v₁]
      rw [← mul_div_assoc, div_lt_iff₀ h1d_pos]
      exact hmul
    dsimp [v₀]
    linarith
  have hrow1 : c₀ * v₀ + d * v₁ < v₁ := by
    have hnum : c₀ * (1 - d) + d * (c₀ + δ) < c₀ + δ := by nlinarith
    have hEq : c₀ * v₀ + d * v₁ = (c₀ * (1 - d) + d * (c₀ + δ)) / (1 - d) := by
      have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
      dsimp [v₀, v₁]
      field_simp [h1d_ne]
    rw [hEq]
    exact div_lt_div_of_pos_right hnum h1d_pos
  set θ := max (max ((a * v₀ + b * v₁) / v₀) ((c₀ * v₀ + d * v₁) / v₁)) (1 / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hθ_lt : θ < 1 := by
    refine max_lt (max_lt ?_ ?_) (by norm_num)
    · exact (div_lt_one hv₀_pos).mpr hrow0
    · exact (div_lt_one hv₁_pos).mpr hrow1
  set v : EuclideanSpace ℝ (Fin 2) := omegaVec v₀ v₁
  have hv_step : Vec2Le (A.toEuclideanRectCLM v) (θ • v) := by
    rw [vec2Le_iff]
    constructor
    · rw [toEuclideanRectCLM_apply_zero, PiLp.smul_apply, smul_eq_mul, omegaVec_zero, omegaVec_one]
      have h1 : (a * v₀ + b * v₁) / v₀ ≤ θ :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      exact (div_le_iff₀ hv₀_pos).mp h1
    · rw [toEuclideanRectCLM_apply_one, PiLp.smul_apply, smul_eq_mul, omegaVec_zero, omegaVec_one]
      have h1 : (c₀ * v₀ + d * v₁) / v₁ ≤ θ :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact (div_le_iff₀ hv₁_pos).mp h1
  have h_mul_apply : ∀ (B C : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (B * C).toEuclideanRectCLM u = B.toEuclideanRectCLM (C.toEuclideanRectCLM u) := by
    intro B C u
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_pow : ∀ k : ℕ, Vec2Le ((A ^ k).toEuclideanRectCLM v) ((θ ^ k) • v) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, pow_zero, one_smul, vec2Le_iff]
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanRectCLM v = v := by
          ext i; fin_cases i <;> simp
        rw [h1]
        exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
        rw [pow_succ', h_mul_apply, pow_succ']
        have h1 := vec2Le_toEuclideanRectCLM hA ih
        rw [map_smul] at h1
        rw [vec2Le_iff] at h1 hv_step ⊢
        have hθk : 0 ≤ θ ^ k := pow_nonneg (le_of_lt hθ_pos) k
        constructor
        · calc A.toEuclideanRectCLM ((A ^ k).toEuclideanRectCLM v) 0
              ≤ θ ^ k * A.toEuclideanRectCLM v 0 := by
                simpa [PiLp.smul_apply, smul_eq_mul] using h1.1
            _ ≤ θ ^ k * (θ * v 0) :=
                mul_le_mul_of_nonneg_left
                  (by simpa [PiLp.smul_apply, smul_eq_mul] using hv_step.1) hθk
            _ = ((θ * θ ^ k) • v) 0 := by simp [PiLp.smul_apply, smul_eq_mul]; ring
        · calc A.toEuclideanRectCLM ((A ^ k).toEuclideanRectCLM v) 1
              ≤ θ ^ k * A.toEuclideanRectCLM v 1 := by
                simpa [PiLp.smul_apply, smul_eq_mul] using h1.2
            _ ≤ θ ^ k * (θ * v 1) :=
                mul_le_mul_of_nonneg_left
                  (by simpa [PiLp.smul_apply, smul_eq_mul] using hv_step.2) hθk
            _ = ((θ * θ ^ k) • v) 1 := by simp [PiLp.smul_apply, smul_eq_mul]; ring
  set vmin := min v₀ v₁
  set vmax := max v₀ v₁
  have hvmin_pos : 0 < vmin := lt_min hv₀_pos hv₁_pos
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le hv₀_pos (le_max_left v₀ v₁)
  set r := Real.sqrt 2 * (vmax / vmin)
  have hr_pos : 0 < r := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (div_pos hvmax_pos hvmin_pos)
  refine ⟨r, hr_pos, θ, ⟨hθ_pos, hθ_lt⟩, fun k ↦ ?_⟩
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_of_lt hr_pos)
    (pow_nonneg (le_of_lt hθ_pos) k)) fun x ↦ ?_
  have hx_bound : ∀ j : Fin 2, |x j| ≤ (‖x‖ / vmin) * v j := by
    intro j
    have hj_le : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hvj_ge : vmin ≤ v j := by
      fin_cases j
      · exact min_le_left v₀ v₁
      · exact min_le_right v₀ v₁
    have h1 : 1 ≤ v j / vmin := (one_le_div hvmin_pos).mpr hvj_ge
    calc |x j| ≤ ‖x‖ := hj_le
      _ ≤ ‖x‖ * (v j / vmin) := le_mul_of_one_le_right (norm_nonneg x) h1
      _ = (‖x‖ / vmin) * v j := by ring
  have hcomp : ∀ i : Fin 2,
      |(A ^ k).toEuclideanRectCLM x i| ≤ (vmax / vmin) * θ ^ k * ‖x‖ := by
    intro i
    have hAk := matrix_pow_nonneg hA k
    have h_abs : |(A ^ k).toEuclideanRectCLM x i| ≤
        (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| := by
      have heq : (A ^ k).toEuclideanRectCLM x i = (A ^ k) i 0 * x 0 + (A ^ k) i 1 * x 1 := by
        fin_cases i
        · exact toEuclideanRectCLM_apply_zero (A ^ k) x
        · exact toEuclideanRectCLM_apply_one (A ^ k) x
      rw [heq]
      calc |(A ^ k) i 0 * x 0 + (A ^ k) i 1 * x 1|
          ≤ |(A ^ k) i 0 * x 0| + |(A ^ k) i 1 * x 1| := abs_add_le _ _
        _ = (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hAk i 0), abs_of_nonneg (hAk i 1)]
    have h_v_mul : (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| ≤
        (‖x‖ / vmin) * (A ^ k).toEuclideanRectCLM v i := by
      have heqv : (A ^ k).toEuclideanRectCLM v i = (A ^ k) i 0 * v 0 + (A ^ k) i 1 * v 1 := by
        fin_cases i
        · exact toEuclideanRectCLM_apply_zero (A ^ k) v
        · exact toEuclideanRectCLM_apply_one (A ^ k) v
      rw [heqv]
      have h0 := mul_le_mul_of_nonneg_left (hx_bound 0) (hAk i 0)
      have h1 := mul_le_mul_of_nonneg_left (hx_bound 1) (hAk i 1)
      linarith
    have h_pow_i : (A ^ k).toEuclideanRectCLM v i ≤ θ ^ k * v i := by
      have hp := (vec2Le_iff.mp (hv_pow k))
      fin_cases i
      · simpa [PiLp.smul_apply, smul_eq_mul] using hp.1
      · simpa [PiLp.smul_apply, smul_eq_mul] using hp.2
    have hvi_le : v i ≤ vmax := by
      fin_cases i
      · exact le_max_left v₀ v₁
      · exact le_max_right v₀ v₁
    have hθk : 0 ≤ θ ^ k := pow_nonneg (le_of_lt hθ_pos) k
    calc |(A ^ k).toEuclideanRectCLM x i|
        ≤ (‖x‖ / vmin) * (A ^ k).toEuclideanRectCLM v i := le_trans h_abs h_v_mul
      _ ≤ (‖x‖ / vmin) * (θ ^ k * v i) :=
          mul_le_mul_of_nonneg_left h_pow_i (div_nonneg (norm_nonneg x) (le_of_lt hvmin_pos))
      _ ≤ (‖x‖ / vmin) * (θ ^ k * vmax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvi_le hθk)
            (div_nonneg (norm_nonneg x) (le_of_lt hvmin_pos))
      _ = (vmax / vmin) * θ ^ k * ‖x‖ := by ring
  set M := (vmax / vmin) * θ ^ k * ‖x‖
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hvmax_pos) (le_of_lt hvmin_pos))
      (pow_nonneg (le_of_lt hθ_pos) k)) (norm_nonneg x)
  have h0_sq : |(A ^ k).toEuclideanRectCLM x 0| ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hcomp 0) 2
  have h1_sq : |(A ^ k).toEuclideanRectCLM x 1| ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hcomp 1) 2
  have h_rhs_eq : r * θ ^ k * ‖x‖ = Real.sqrt 2 * M := by
    dsimp [r, M]; ring
  rw [h_rhs_eq, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hM_nonneg)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
  simp only [Real.norm_eq_abs]
  linarith

/-- **Appendix Part 2 geometric-series norm bound** (`\eqref{eq:matrix-summary-normed}` to
`\eqref{eq:MIN_5}`, lines 811–846): if `\omega_k \ge 0` satisfies the unrolled matrix recurrence
`\eqref{eq:matrix-summary-k+1-times}` and `\|M_1^j\| \le r_{M_1} c_{M_1}^j` with
`0 \le c_{M_1} < 1`, then
`\|\omega_k\| \le r_{M_1} c_{M_1}^k \|\omega_0\|`
`+ \frac{r_{M_1}}{1 - c_{M_1}} (\|M_2\| \bar\nu + \|M_3\| \bar\sigma)`. -/
theorem part2_omega_norm_bound
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ} {M₃ : EuclideanSpace ℝ (Fin 2)}
    {ω ν : ℕ → EuclideanSpace ℝ (Fin 2)} {σ : ℕ → ℝ}
    {r_M1 c_M1 ν_bar σ_bar : ℝ}
    (hr_M1 : 0 ≤ r_M1) (hc_M1_nonneg : 0 ≤ c_M1) (hc_M1_lt : c_M1 < 1)
    (hν_bar : 0 ≤ ν_bar) (hσ_bar : 0 ≤ σ_bar)
    (hSchur : ∀ j : ℕ, Matrix.l2OpNorm (M₁ ^ j) ≤ r_M1 * c_M1 ^ j)
    {k : ℕ} (hω_nonneg : 0 ≤ ω k 0 ∧ 0 ≤ ω k 1)
    (hν_le : ∀ s < k, ‖ν s‖ ≤ ν_bar)
    (hσ_le : ∀ s < k, |σ s| ≤ σ_bar)
    (hiter : Vec2Le (ω k)
      ((M₁ ^ k).toEuclideanRectCLM (ω 0) +
        ∑ s ∈ Finset.range k,
          (M₁ ^ (k - 1 - s)).toEuclideanRectCLM
            (M₂.toEuclideanRectCLM (ν s) + σ s • M₃))) :
    ‖ω k‖ ≤
      r_M1 * c_M1 ^ k * ‖ω 0‖ +
        (r_M1 / (1 - c_M1)) * (Matrix.l2OpNorm M₂ * ν_bar + ‖M₃‖ * σ_bar) := by
  have h1 := norm_le_of_vec2Le hω_nonneg.1 hω_nonneg.2 hiter
  have h_tri : ‖(M₁ ^ k).toEuclideanRectCLM (ω 0) +
        ∑ s ∈ Finset.range k,
          (M₁ ^ (k - 1 - s)).toEuclideanRectCLM
            (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖ ≤
      ‖(M₁ ^ k).toEuclideanRectCLM (ω 0)‖ +
        ∑ s ∈ Finset.range k,
          ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
            (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖ :=
    (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  have h_hom : ‖(M₁ ^ k).toEuclideanRectCLM (ω 0)‖ ≤ r_M1 * c_M1 ^ k * ‖ω 0‖ :=
    (norm_toEuclideanRectCLM_le (M₁ ^ k) (ω 0)).trans
      (mul_le_mul_of_nonneg_right (hSchur k) (norm_nonneg _))
  set B := Matrix.l2OpNorm M₂ * ν_bar + ‖M₃‖ * σ_bar
  have hB_nonneg : 0 ≤ B :=
    add_nonneg (mul_nonneg (Matrix.l2OpNorm_nonneg M₂) hν_bar)
      (mul_nonneg (norm_nonneg M₃) hσ_bar)
  have h_term : ∀ s ∈ Finset.range k,
      ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
        (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖ ≤
        r_M1 * c_M1 ^ (k - 1 - s) * B := by
    intro s hs
    have hs_lt : s < k := Finset.mem_range.mp hs
    have h_in : ‖M₂.toEuclideanRectCLM (ν s) + σ s • M₃‖ ≤ B := by
      calc ‖M₂.toEuclideanRectCLM (ν s) + σ s • M₃‖
          ≤ ‖M₂.toEuclideanRectCLM (ν s)‖ + ‖σ s • M₃‖ := norm_add_le _ _
        _ ≤ Matrix.l2OpNorm M₂ * ‖ν s‖ + |σ s| * ‖M₃‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (norm_toEuclideanRectCLM_le M₂ (ν s)) le_rfl
        _ ≤ Matrix.l2OpNorm M₂ * ν_bar + σ_bar * ‖M₃‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hν_le s hs_lt) (Matrix.l2OpNorm_nonneg M₂))
              (mul_le_mul_of_nonneg_right (hσ_le s hs_lt) (norm_nonneg M₃))
        _ = B := by dsimp [B]; ring
    calc ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
            (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖
        ≤ Matrix.l2OpNorm (M₁ ^ (k - 1 - s)) *
            ‖M₂.toEuclideanRectCLM (ν s) + σ s • M₃‖ :=
          norm_toEuclideanRectCLM_le _ _
      _ ≤ (r_M1 * c_M1 ^ (k - 1 - s)) * B :=
          mul_le_mul (hSchur (k - 1 - s)) h_in (norm_nonneg _)
            (mul_nonneg hr_M1 (pow_nonneg hc_M1_nonneg _))
  have h_sum_le : (∑ s ∈ Finset.range k,
      ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
        (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖) ≤
      (r_M1 / (1 - c_M1)) * B := by
    have h_step1 : (∑ s ∈ Finset.range k,
        ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
          (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖) ≤
        ∑ s ∈ Finset.range k, r_M1 * c_M1 ^ (k - 1 - s) * B :=
      Finset.sum_le_sum h_term
    have h_reindex : (∑ s ∈ Finset.range k, r_M1 * c_M1 ^ (k - 1 - s) * B) =
        r_M1 * (∑ j ∈ Finset.range k, c_M1 ^ j) * B := by
      rw [Finset.sum_range_reflect (fun j ↦ r_M1 * c_M1 ^ j * B) k]
      simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have h_geom : ∑ j ∈ Finset.range k, c_M1 ^ j ≤ 1 / (1 - c_M1) := by
      rw [geom_sum_eq (ne_of_lt hc_M1_lt)]
      have h_pos : 0 < 1 - c_M1 := by linarith
      have h_pow_nonneg : 0 ≤ c_M1 ^ k := pow_nonneg hc_M1_nonneg k
      have h_eq : (c_M1 ^ k - 1) / (c_M1 - 1) = (1 - c_M1 ^ k) / (1 - c_M1) := by
        rw [← neg_div_neg_eq]
        ring
      rw [h_eq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h_pos)
    calc (∑ s ∈ Finset.range k,
            ‖(M₁ ^ (k - 1 - s)).toEuclideanRectCLM
              (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)‖)
        ≤ ∑ s ∈ Finset.range k, r_M1 * c_M1 ^ (k - 1 - s) * B := h_step1
      _ = r_M1 * (∑ j ∈ Finset.range k, c_M1 ^ j) * B := h_reindex
      _ ≤ r_M1 * (1 / (1 - c_M1)) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_geom hr_M1) hB_nonneg
      _ = (r_M1 / (1 - c_M1)) * B := by ring
  linarith

variable {E_x E_u E_w E_z : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Appendix Part 2 Lyapunov norm equivalence relative to the instantaneous equilibrium**
(`\eqref{eq:m1m2Bounds}`, lines 849–861): if
`d_1 \|x_k - h(u_k, w_k)\|^2 \le W_k^2 \le d_2 \|x_k - h(u_k, w_k)\|^2`, then with
`m_1 := \min(1, \sqrt{d_1})` and `m_2 := \max(1, \sqrt{d_2})`,
`m_1 \|(x_k - h(u_k, w_k), u_k - u_k^*)\| \le \|\omega_k\|`
and `\|\omega_k\| \le m_2 \|(x_k - h(u_k, w_k), u_k - u_k^*)\|`. -/
theorem m1_m2_equilibrium_norm_bounds
    {x_eq_err : E_x} {u_err : E_u} {W_k d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hlow : d₁ * ‖x_eq_err‖ ^ 2 ≤ W_k ^ 2)
    (hhigh : W_k ^ 2 ≤ d₂ * ‖x_eq_err‖ ^ 2) :
    min 1 (Real.sqrt d₁) * ‖WithLp.toLp 2 (x_eq_err, u_err)‖ ≤ ‖omegaVec ‖u_err‖ W_k‖ ∧
      ‖omegaVec ‖u_err‖ W_k‖ ≤ max 1 (Real.sqrt d₂) * ‖WithLp.toLp 2 (x_eq_err, u_err)‖ := by
  set m₁ := min 1 (Real.sqrt d₁)
  set m₂ := max 1 (Real.sqrt d₂)
  have hm₁_pos : 0 < m₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr hd₁)
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.sqrt d₂))
  have hm₁_sq_one : m₁ ^ 2 ≤ 1 := by
    have h1 : m₁ ≤ 1 := min_le_left 1 (Real.sqrt d₁)
    nlinarith
  have hm₁_sq_d1 : m₁ ^ 2 ≤ d₁ := by
    have h1 : m₁ ≤ Real.sqrt d₁ := min_le_right 1 (Real.sqrt d₁)
    have h2 : m₁ ^ 2 ≤ Real.sqrt d₁ ^ 2 := pow_le_pow_left₀ (le_of_lt hm₁_pos) h1 2
    rwa [Real.sq_sqrt (le_of_lt hd₁)] at h2
  have hm₂_sq_one : 1 ≤ m₂ ^ 2 := by
    have h1 : 1 ≤ m₂ := le_max_left 1 (Real.sqrt d₂)
    nlinarith
  have hm₂_sq_d2 : d₂ ≤ m₂ ^ 2 := by
    have h1 : Real.sqrt d₂ ≤ m₂ := le_max_right 1 (Real.sqrt d₂)
    have h2 : Real.sqrt d₂ ^ 2 ≤ m₂ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg d₂) h1 2
    rwa [Real.sq_sqrt (le_of_lt hd₂)] at h2
  have h_prod_sq : ‖WithLp.toLp 2 (x_eq_err, u_err)‖ ^ 2 = ‖x_eq_err‖ ^ 2 + ‖u_err‖ ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  constructor
  · rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hm₁_pos) (norm_nonneg _)),
      ← Real.sqrt_sq (norm_nonneg (omegaVec ‖u_err‖ W_k))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, h_prod_sq, norm_omegaVec_sq]
    nlinarith [sq_nonneg ‖x_eq_err‖, sq_nonneg ‖u_err‖]
  · rw [← Real.sqrt_sq (norm_nonneg (omegaVec ‖u_err‖ W_k)),
      ← Real.sqrt_sq (mul_nonneg (le_of_lt hm₂_pos) (norm_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, h_prod_sq, norm_omegaVec_sq]
    nlinarith [sq_nonneg ‖x_eq_err‖, sq_nonneg ‖u_err‖]

private lemma prod_norm_shift_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a ≤ b + c) :
    Real.sqrt (a ^ 2 + d ^ 2) ≤ Real.sqrt (b ^ 2 + d ^ 2) + c := by
  have h_rhs_nonneg : 0 ≤ Real.sqrt (b ^ 2 + d ^ 2) + c :=
    add_nonneg (Real.sqrt_nonneg _) hc
  rw [← Real.sqrt_sq h_rhs_nonneg]
  apply Real.sqrt_le_sqrt
  have h_b_le : b ≤ Real.sqrt (b ^ 2 + d ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hb]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg d])
  have h_a_sq : a ^ 2 ≤ (b + c) ^ 2 := pow_le_pow_left₀ ha habc 2
  have h_sq_eq : Real.sqrt (b ^ 2 + d ^ 2) ^ 2 = b ^ 2 + d ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg b) (sq_nonneg d))
  nlinarith

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Appendix Part 2 shifted tracking-error comparability bound** (`\eqref{eq:m1m2Bounds}`,
lines 849–861): for any `\ell_{h_u} \ge 0`, if `x_k^* = h(u_k^*, w_k)` and
`\|h(u_k, w_k) - h(u_k^*, w_k)\| \le \ell_{h_u} \|u_k - u_k^*\|`, then with
`m_1 := \min(1, \sqrt{d_1})` and `m_2 := \max(1, \sqrt{d_2})`,
`\|z_k\| \le \frac{1 + \ell_{h_u}}{m_1} \|\omega_k\|` and
`\|\omega_k\| \le m_2 (1 + \ell_{h_u}) \|z_k\|`. -/
theorem m1_m2_shifted_tracking_norm_bounds
    {x_k x_star_k h_uk : E_x} {u_k u_star_k : E_u} {W_k d₁ d₂ ℓ_hu : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hℓ_hu : 0 ≤ ℓ_hu)
    (hlow : d₁ * ‖x_k - h_uk‖ ^ 2 ≤ W_k ^ 2)
    (hhigh : W_k ^ 2 ≤ d₂ * ‖x_k - h_uk‖ ^ 2)
    (hh_lip : ‖h_uk - x_star_k‖ ≤ ℓ_hu * ‖u_k - u_star_k‖) :
    ‖WithLp.toLp 2 (x_k - x_star_k, u_k - u_star_k)‖ ≤
        ((1 + ℓ_hu) / min 1 (Real.sqrt d₁)) * ‖omegaVec ‖u_k - u_star_k‖ W_k‖ ∧
      ‖omegaVec ‖u_k - u_star_k‖ W_k‖ ≤
        max 1 (Real.sqrt d₂) * (1 + ℓ_hu) *
          ‖WithLp.toLp 2 (x_k - x_star_k, u_k - u_star_k)‖ := by
  have heq := m1_m2_equilibrium_norm_bounds (u_err := u_k - u_star_k) hd₁ hd₂ hlow hhigh
  set z := WithLp.toLp 2 (x_k - x_star_k, u_k - u_star_k)
  set z_eq := WithLp.toLp 2 (x_k - h_uk, u_k - u_star_k)
  set m₁ := min 1 (Real.sqrt d₁)
  set m₂ := max 1 (Real.sqrt d₂)
  have hm₁_pos : 0 < m₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr hd₁)
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.sqrt d₂))
  have hz_eq : ‖z‖ = Real.sqrt (‖x_k - x_star_k‖ ^ 2 + ‖u_k - u_star_k‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    simp [z, WithLp.prod_norm_sq_eq_of_L2]
  have hzeq_eq : ‖z_eq‖ = Real.sqrt (‖x_k - h_uk‖ ^ 2 + ‖u_k - u_star_k‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z_eq)]
    congr 1
    simp [z_eq, WithLp.prod_norm_sq_eq_of_L2]
  have h_u_le_z : ‖u_k - u_star_k‖ ≤ ‖z‖ := by
    nth_rw 1 [← Real.sqrt_sq (norm_nonneg (u_k - u_star_k))]
    rw [hz_eq]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x_k - x_star_k‖])
  have h_u_le_zeq : ‖u_k - u_star_k‖ ≤ ‖z_eq‖ := by
    nth_rw 1 [← Real.sqrt_sq (norm_nonneg (u_k - u_star_k))]
    rw [hzeq_eq]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x_k - h_uk‖])
  have h_z_le_zeq : ‖z‖ ≤ (1 + ℓ_hu) * ‖z_eq‖ := by
    have h_tri : ‖x_k - x_star_k‖ ≤ ‖x_k - h_uk‖ + ‖h_uk - x_star_k‖ :=
      norm_sub_le_norm_sub_add_norm_sub x_k h_uk x_star_k
    have h_shift : ‖z‖ ≤ ‖z_eq‖ + ‖h_uk - x_star_k‖ := by
      rw [hz_eq, hzeq_eq]
      exact prod_norm_shift_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h_tri
    calc ‖z‖
        ≤ ‖z_eq‖ + ‖h_uk - x_star_k‖ := h_shift
      _ ≤ ‖z_eq‖ + ℓ_hu * ‖u_k - u_star_k‖ := add_le_add_right hh_lip _
      _ ≤ ‖z_eq‖ + ℓ_hu * ‖z_eq‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left h_u_le_zeq hℓ_hu) _
      _ = (1 + ℓ_hu) * ‖z_eq‖ := by ring
  have h_zeq_le_z : ‖z_eq‖ ≤ (1 + ℓ_hu) * ‖z‖ := by
    have h_tri : ‖x_k - h_uk‖ ≤ ‖x_k - x_star_k‖ + ‖h_uk - x_star_k‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub x_k x_star_k h_uk
      rwa [norm_sub_rev x_star_k h_uk] at h1
    have h_shift : ‖z_eq‖ ≤ ‖z‖ + ‖h_uk - x_star_k‖ := by
      rw [hzeq_eq, hz_eq]
      exact prod_norm_shift_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h_tri
    calc ‖z_eq‖
        ≤ ‖z‖ + ‖h_uk - x_star_k‖ := h_shift
      _ ≤ ‖z‖ + ℓ_hu * ‖u_k - u_star_k‖ := add_le_add_right hh_lip _
      _ ≤ ‖z‖ + ℓ_hu * ‖z‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left h_u_le_z hℓ_hu) _
      _ = (1 + ℓ_hu) * ‖z‖ := by ring
  constructor
  · have h_zeq_omega : ‖z_eq‖ ≤ (1 / m₁) * ‖omegaVec ‖u_k - u_star_k‖ W_k‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀' hm₁_pos]
      exact heq.1
    calc ‖z‖
        ≤ (1 + ℓ_hu) * ‖z_eq‖ := h_z_le_zeq
      _ ≤ (1 + ℓ_hu) * ((1 / m₁) * ‖omegaVec ‖u_k - u_star_k‖ W_k‖) :=
          mul_le_mul_of_nonneg_left h_zeq_omega (by linarith)
      _ = ((1 + ℓ_hu) / m₁) * ‖omegaVec ‖u_k - u_star_k‖ W_k‖ := by ring
  · calc ‖omegaVec ‖u_k - u_star_k‖ W_k‖
        ≤ m₂ * ‖z_eq‖ := heq.2
      _ ≤ m₂ * ((1 + ℓ_hu) * ‖z‖) := mul_le_mul_of_nonneg_left h_zeq_le_z (le_of_lt hm₂_pos)
      _ = m₂ * (1 + ℓ_hu) * ‖z‖ := by ring

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Appendix Part 2 state estimation error decomposition** (lines 883–889):
under Assumption 4 (`IsPerceptionObservationPair X q p ε_bar`), if `x_k \in X`,
`\zeta_k = q(x_k) \in \mathcal{Q}`, and
`\|\hat p(\zeta) - p(\zeta)\| \le e_{\mathrm{NN}}` for all `\zeta \in \mathcal{Q}`, then
`\|\hat p(\zeta_k) - x_k\| \le e_{\mathrm{NN}} + \bar\varepsilon`. -/
theorem perception_state_error_bound [TopologicalSpace E_z]
    {X : Set E_x} {Q : Set E_z} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {ε_bar e_NN : ℝ}
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN)
    {x_k : E_x} (hx_k : x_k ∈ X) (hq_mem : q x_k ∈ Q) :
    ‖p_hat (q x_k) - x_k‖ ≤ e_NN + ε_bar := by
  rw [isPerceptionObservationPair_iff] at hp
  calc ‖p_hat (q x_k) - x_k‖
      = ‖(p_hat (q x_k) - p (q x_k)) + (p (q x_k) - x_k)‖ := by congr 1; abel
    _ ≤ ‖p_hat (q x_k) - p (q x_k)‖ + ‖p (q x_k) - x_k‖ := norm_add_le _ _
    _ ≤ e_NN + ε_bar := add_le_add (hNN (q x_k) hq_mem) (hp.2.2 x_k hx_k)

/-- **Theorem 1 (explicit Schur constants form)** (`\label{thm:main-result}`,
`\eqref{eq:transient_sampled}`, lines 535–560): end-to-end transient tracking error bound for the
sampled-time perception-based closed-loop system `\eqref{eq:closedloop_sampled}` derived directly
from `IsSampledClosedLoopSequence`, Assumptions 1–5, `\eta \in (0, 2\mu/\ell^2)`, and any Schur
decay constants `r_{M_1} > 0, c_{M_1} \in [0, 1)` for `\widetilde M_1`. -/
theorem thm1_sampled_transient_bound_of_schur
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN r_M1 c_M1 w_bar Δu_bar : ℝ}
    {σ_w : ℝ → ℝ}
    {w w' : ℝ → E_w} {x_seq x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (hsamp : IsSampledClosedLoopSequence f X U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x_seq u_seq ζ_seq)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hw_sig : IsCompactDisturbanceSignal W W_c w)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ico 0 1)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    {k : ℕ}
    (hw_bar : 0 ≤ w_bar)
    (hw_deriv : ∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar)
    (hQ_mem : ∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X)
    (hu_star : ∀ j ≤ k,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j) ∧
        x_star j = h (u_star j) (w (samplingTime τ j)))
    (hΔu_le : ∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar) :
    let c_P := projGradContractionFactor η μ ℓ
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    let b := r_M1 / (m₁ * (1 - c_M1))
    ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ≤
      (r_M1 * m₂ / m₁) * c_M1 ^ k * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
        b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
        b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ := by
  intro c_P M₂ M₃ m₁ m₂ b
  rcases isSampledClosedLoopSequence_iff.mp hsamp with ⟨hτ, hη_pos, hu0_mem, hflows, hζ_eq, hu_rec⟩
  rcases isCompactDisturbanceSignal_iff.mp hw_sig with ⟨hW_sub, _, hw_cont_Ici, hw_in_Wc⟩
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, hσ, _, hquad, _⟩
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, hℓ_x, hℓ_hu, hμ, _, _, _, hUc_sub, hUc_conv, _⟩
  have hc_P_Ico := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  have h_rad : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2) := by
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hμ hμℓ
    have hcomp : 1 - η * (2 * μ - η * ℓ ^ 2) = (1 - η * μ) ^ 2 + η ^ 2 * (ℓ ^ 2 - μ ^ 2) := by
      ring
    have hdiff : 0 ≤ ℓ ^ 2 - μ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - η * μ), mul_nonneg (sq_nonneg η) hdiff]
  have hu_seq_mem : ∀ j : ℕ, u_seq j ∈ U_c := by
    intro j
    cases j with
    | zero => exact hu0_mem
    | succ s =>
        rw [hu_rec s]
        exact projectedGradStep_mem hU_ne hU_closed hUc_conv _ _ _ _ _ _ _ _
  have hx_seq_mem : ∀ j : ℕ, x_seq j ∈ X ∧ w (samplingTime τ j) ∈ W := by
    intro j
    rcases isIntervalPlantFlow_iff.mp (hflows j) with ⟨sol, hsol0, _, _, hsol_mem, _⟩
    have hm := hsol_mem (samplingTime τ j) (left_mem_Icc.mpr (le_add_of_nonneg_right (le_of_lt hτ)))
    rwa [hsol0] at hm
  let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦
    omegaVec ‖u_seq j - u_star j‖
      (Real.sqrt (V (x_seq j - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j))))
  let ν : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    omegaVec ‖u_star (s + 1) - u_star s‖
      ‖p_hat (q (x_seq (s + 1))) - x_seq (s + 1)‖
  let σ : ℕ → ℝ := fun _ ↦ Real.sqrt (σ_w w_bar)
  set M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_pos) hℓ_x hℓ_hu
  have hstep : ∀ s < k,
      Vec2Le (ω (s + 1))
        (M₁.toEuclideanRectCLM (ω s) + (M₂.toEuclideanRectCLM (ν s) + σ s • M₃)) := by
    intro s hs
    have hs1_le : s + 1 ≤ k := hs
    have hs_nonneg : 0 ≤ samplingTime τ s := by
      rw [samplingTime_def]
      exact mul_nonneg (Nat.cast_nonneg s) (le_of_lt hτ)
    have hIcc_sub : Icc (samplingTime τ s) (samplingTime τ s + τ) ⊆ Ici 0 :=
      fun t ht ↦ le_trans hs_nonneg ht.1
    have hIoo_sub : Ioo (samplingTime τ s) (samplingTime τ s + τ) ⊆ Ioo 0 (samplingTime τ k) := by
      intro t ht
      refine ⟨lt_of_le_of_lt hs_nonneg ht.1, ?_⟩
      have hle : samplingTime τ s + τ ≤ samplingTime τ k := by
        rw [← samplingTime_succ, samplingTime_def, samplingTime_def]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs1_le) (le_of_lt hτ)
      exact lt_of_lt_of_le ht.2 hle
    have hu_star_s1 := (hu_star (s + 1) hs1_le).1
    have hu_star_fp : projectedGradStep U_c grad_ϕ grad_ψ H τ η (s + 1)
        (u_star (s + 1)) (h (u_star (s + 1)) (w (samplingTime τ (s + 1)))) = u_star (s + 1) := by
      rw [projectedGradStep_def, sampledGradMap_def, ← trueCompositeGrad_def]
      exact (isVariationalInequalitySol_iff_metricProj_eq hU_ne hU_closed hUc_conv hη_pos).mp
        hu_star_s1
    have hu_star_mem : u_star (s + 1) ∈ U := hUc_sub hu_star_s1.1
    have h1d := part1d_postUpdate_summary_bounds (u_star_k := u_star s)
      hh hV hcost hlip (le_of_lt hτ) (le_of_lt hη_pos) h_rad hw_bar
      (hUc_sub (hu_seq_mem s)) (hUc_sub (hu_seq_mem (s + 1))) hu_star_mem
      (hQ_mem (s + 1) hs1_le).2 (hflows s) (hw_cont_Ici.mono hIcc_sub)
      (fun t ht ↦ hw_deriv t (hIoo_sub ht)) (fun t ht ↦ hw_bound t (hIoo_sub ht))
      (by rw [hu_rec s, hζ_eq (s + 1)]) hu_star_fp
    have hrec := part2_matrix_recurrence (le_of_lt hc_P_Ico.2) (norm_nonneg _) h1d.1 h1d.2
    simpa only [ω, ν, σ, M₁, M₂, M₃, add_assoc] using hrec
  have hiter := vec2Le_iterated_matrix_recurrence hM₁_nonneg hstep
  have hν_le : ∀ s < k, ‖ν s‖ ≤ ‖omegaVec Δu_bar (e_NN + ε_bar)‖ := by
    intro s hs
    apply norm_le_of_vec2Le (norm_nonneg _) (norm_nonneg _)
    rw [vec2Le_iff]
    refine ⟨hΔu_le s hs, ?_⟩
    exact perception_state_error_bound hp hNN (hx_seq_mem (s + 1)).1 (hQ_mem (s + 1) hs).1
  have hσ_le : ∀ s < k, |σ s| ≤ Real.sqrt (σ_w w_bar) := by
    intro s _
    dsimp [σ]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h_omega_bound := part2_omega_norm_bound
    (M₁ := M₁) (M₂ := M₂) (M₃ := M₃) (ω := ω) (ν := ν) (σ := σ)
    (le_of_lt hr_M1) hc_M1.1 hc_M1.2 (norm_nonneg _) (Real.sqrt_nonneg _) hSchur
    ⟨norm_nonneg _, Real.sqrt_nonneg _⟩ hν_le hσ_le hiter
  have h_comp : ∀ j ≤ k,
      ‖sampledTrackingError x_seq x_star u_seq u_star j‖ ≤ (1 / m₁) * ‖ω j‖ ∧
        ‖ω j‖ ≤ m₂ * ‖sampledTrackingError x_seq x_star u_seq u_star j‖ := by
    intro j hj
    have hxj := (hx_seq_mem j).1
    have hwj := (hx_seq_mem j).2
    have huj := hUc_sub (hu_seq_mem j)
    have hqj := hquad (x_seq j) hxj (u_seq j) huj (w (samplingTime τ j)) hwj
    have hV_nonneg : 0 ≤ V (x_seq j - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j)) :=
      le_trans (mul_nonneg (le_of_lt hd₁) (sq_nonneg _)) hqj.1
    have hW_sq : Real.sqrt (V (x_seq j - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j))) ^ 2 =
        V (x_seq j - h (u_seq j) (w (samplingTime τ j))) (u_seq j) (w (samplingTime τ j)) :=
      Real.sq_sqrt hV_nonneg
    have hlow_j : d₁ * ‖x_seq j - h (u_seq j) (w (samplingTime τ j))‖ ^ 2 ≤
        Real.sqrt (V (x_seq j - h (u_seq j) (w (samplingTime τ j)))
          (u_seq j) (w (samplingTime τ j))) ^ 2 := by
      rw [hW_sq]; exact hqj.1
    have hhigh_j : Real.sqrt (V (x_seq j - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j))) ^ 2 ≤
        d₂ * ‖x_seq j - h (u_seq j) (w (samplingTime τ j))‖ ^ 2 := by
      rw [hW_sq]; exact hqj.2
    have hhlip_j : ‖h (u_seq j) (w (samplingTime τ j)) - x_star j‖ ≤
        (ℓ_hu : ℝ) * ‖u_seq j - u_star j‖ := by
      rw [(hu_star j hj).2]
      exact hh.norm_sub_left_le huj (hUc_sub (hu_star j hj).1.1) hwj
    have hshift := m1_m2_shifted_tracking_norm_bounds hd₁ hd₂ hℓ_hu hlow_j hhigh_j hhlip_j
    rw [← sampledTrackingError_def] at hshift
    refine ⟨?_, hshift.2⟩
    calc ‖sampledTrackingError x_seq x_star u_seq u_star j‖
        ≤ ((1 + (ℓ_hu : ℝ)) / min 1 (Real.sqrt d₁)) * ‖ω j‖ := hshift.1
      _ = (1 / m₁) * ‖ω j‖ := by
          dsimp [m₁]
          rw [one_div_div]
  have hm₁_pos : 0 < m₁ :=
    div_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hd₁)) (by linarith)
  have h_zk := (h_comp k le_rfl).1
  have h_z0 := (h_comp 0 (Nat.zero_le k)).2
  have h_hom_z0 : r_M1 * c_M1 ^ k * ‖ω 0‖ ≤
      r_M1 * c_M1 ^ k * (m₂ * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖) :=
    mul_le_mul_of_nonneg_left h_z0
      (mul_nonneg (le_of_lt hr_M1) (pow_nonneg hc_M1.1 k))
  calc ‖sampledTrackingError x_seq x_star u_seq u_star k‖
      ≤ (1 / m₁) * ‖ω k‖ := h_zk
    _ ≤ (1 / m₁) *
          (r_M1 * c_M1 ^ k * ‖ω 0‖ +
            (r_M1 / (1 - c_M1)) *
              (Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ +
                ‖M₃‖ * Real.sqrt (σ_w w_bar))) :=
        mul_le_mul_of_nonneg_left h_omega_bound (by positivity)
    _ ≤ (1 / m₁) *
          (r_M1 * c_M1 ^ k * (m₂ * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖) +
            (r_M1 / (1 - c_M1)) *
              (Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ +
                ‖M₃‖ * Real.sqrt (σ_w w_bar))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h_hom_z0 _) (by positivity)
    _ = (r_M1 * m₂ / m₁) * c_M1 ^ k * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
          b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
          b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ := by
        dsimp [b]
        rw [div_mul_eq_div_div]
        ring

/-- **Theorem 1** (`\label{thm:main-result}`, `\eqref{eq:transient_sampled}`, lines 535–560):
under Assumptions 1–5, the step-size and sampling-period condition `\eqref{eq:conditions_thm1}`,
and the small-gain condition `2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`, there exist
parameter-dependent constants `r_{M_1} > 0` and `c_{M_1} \in (0, 1)` with
`\|\widetilde M_1^j\|_2 \le r_{M_1} c_{M_1}^j` such that every sampled-time closed-loop trajectory
`\eqref{eq:closedloop_sampled}` satisfies the exponential transient tracking bound at all `k`. -/
theorem thm1_sampled_transient_bound
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN : ℝ} {σ_w : ℝ → ℝ}
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) :
    let c_P := projGradContractionFactor η μ ℓ
    let M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    ∃ r_M1 > 0, ∃ c_M1 ∈ Ioo (0 : ℝ) 1,
      (∀ j : ℕ, Matrix.l2OpNorm (M₁ ^ j) ≤ r_M1 * c_M1 ^ j) ∧
      ∀ {w w' : ℝ → E_w} {x_seq x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
        {k : ℕ} {w_bar Δu_bar : ℝ},
        IsSampledClosedLoopSequence f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x_seq u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ w_bar →
        (∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar) →
        (∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) →
        (∀ j ≤ k,
          GameTheory.IsVariationalInequalitySol U_c
            (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
            (u_star j) ∧
            x_star j = h (u_star j) (w (samplingTime τ j))) →
        (∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar) →
        let b := r_M1 / (m₁ * (1 - c_M1))
        ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ≤
          (r_M1 * m₂ / m₁) * c_M1 ^ k * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
            b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
            b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ := by
  intro c_P M₁ M₂ M₃ m₁ m₂
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, _, _, _, _⟩
  rcases isStronglyMonotoneCostPair_iff.mp hcost with ⟨_, hℓ_x, hℓ_hu, hμ, _, _, _, _, _, _⟩
  rcases satisfiesThm1Conditions_iff.mp hcond with ⟨hτ_cond, hη_cond⟩
  have hc_w_lt : lyapunovDecayFactor d₁ d₂ d₃ τ < 1 :=
    (lyapunovDecayFactor_lt_one_iff hd₁ hd₂ hd₃).mpr hτ_cond
  have hc_P_Ico : c_P ∈ Ico 0 1 := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_cond.1) hℓ_x hℓ_hu
  have hM₁_11 : M₁ 1 1 < 1 := by
    simp only [M₁, repairedStabilityMatrixM1_one_one]
    have h1 : 0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 := by
      have hcw0 := lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ
      have hη0 := le_of_lt hη_cond.1
      positivity
    nlinarith [hc_P_Ico.1, hc_w_lt]
  have hM₁_tr : M₁.trace < 1 + M₁.det :=
    (trace_lt_one_add_det_repairedStabilityMatrixM1_iff hd₁ hd₂).mpr hsg
  rcases exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det hM₁_nonneg hM₁_11 hM₁_tr with
    ⟨r_M1, hr_M1, c_M1, hc_M1, hSchur⟩
  refine ⟨r_M1, hr_M1, c_M1, hc_M1, hSchur, ?_⟩
  intro w w' x_seq x_star u_seq u_star ζ_seq k w_bar Δu_bar
    hsamp hw_sig hw_bar hw_deriv hw_bound hQ_mem hu_star hΔu_le
  exact thm1_sampled_transient_bound_of_schur hsamp hU_ne hU_closed hh hw_sig hV hp hcost hlip
    hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hNN hSchur hw_bar hw_deriv hw_bound hQ_mem
    hu_star hΔu_le

end AppendixPart2

end Papers.arxiv_2211_10020
