module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03811.Trajectory

import Papers.arxiv_2209_03811.Auxiliary
import Papers.arxiv_2209_03811.Consensus
import Papers.arxiv_2209_03811.Descent

/-!
# Lyapunov Sequence and One-Step / Unrolled Contraction (`arXiv:2209.03811v1`, Lemma 5)

Step-size ratio bridges, scalar unrolling recurrences, the Lyapunov sequence `lyapSeq`, and
`Lemma 5` (`main.tex:560-570`, Eq. (25) at `main.tex:563`, Eq. (26) at `main.tex:567`) from Qiang
Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and
Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* Step-size bridges & scalar unrolling: `Papers.arxiv_2209_03811.stepSizeRatioSq_of_unit_cbrt`,
  `Papers.arxiv_2209_03811.linearRatio_p1_of_sq`, `Papers.arxiv_2209_03811.le_stepMix_props`,
  `Papers.arxiv_2209_03811.scalar_lya_unroll`, `Papers.arxiv_2209_03811.scalar_geom_unroll`.
* Lyapunov sequence & `Lemma 5`: `Papers.arxiv_2209_03811.lyapSeq`,
  `Papers.arxiv_2209_03811.lyapSeq_def`,
  `Papers.arxiv_2209_03811.lyapSeq_zero`, `Papers.arxiv_2209_03811.lyapSeq_succ`,
  `Papers.arxiv_2209_03811.integral_avgIterate_sub_sq_le_lyapSeq`,
  `Papers.arxiv_2209_03811.lyapSeq_one_step`, `Papers.arxiv_2209_03811.lyapSeq_unroll`.

## Source correspondence

* Section 3.1 (`Lemma 5`, `main.tex:560-570`, Eq. (25) and Eq. (26)) and Appendix D
  (`main.tex:1134-1168`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

section StepSizeAlgebra

/-- Helper bridging the literal `(2, 3)` step-size ratio bounds (`L467`) with `γ 1 ≤ 1` and
non-increasing `γ` to the quadratic linear-ratio condition `γ j ^ 2 ≤ (1 + c * γ (j + 1)) *
γ (j + 1) ^ 2`. -/
theorem stepSizeRatioSq_of_unit_cbrt {c : ℝ} (hc : 0 ≤ c) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1 : γ 1 ≤ 1)
    (hcbrt : ∀ j ≥ 1, γ j ^ 3 ≤ (1 + c * γ (j + 1) ^ 3) * γ (j + 1) ^ 3) :
    ∀ j ≥ 1, γ j ^ 2 ≤ (1 + c * γ (j + 1)) * γ (j + 1) ^ 2 := by
  have hγ_le1 : ∀ k ≥ 1, γ k ≤ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact hγ1
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  intro j hj
  have hj1_nn : 0 ≤ γ (j + 1) := hγ_nn (j + 1) (by omega)
  have hj1_le1 : γ (j + 1) ≤ 1 := hγ_le1 (j + 1) (by omega)
  have h1 : (1 + c * γ (j + 1) ^ 3) ^ 2 ≤ (1 + c * γ (j + 1)) ^ 3 := by
    have hpow : γ (j + 1) ^ 3 ≤ γ (j + 1) := pow_le_of_le_one hj1_nn hj1_le1 (by omega)
    have hpow6 : γ (j + 1) ^ 6 ≤ γ (j + 1) ^ 2 := by
      have heq : γ (j + 1) ^ 6 = (γ (j + 1) ^ 3) ^ 2 := by ring
      rw [heq]
      exact pow_le_pow_left₀ (pow_nonneg hj1_nn 3) hpow 2
    have hlhs : (1 + c * γ (j + 1) ^ 3) ^ 2 =
        1 + 2 * (c * γ (j + 1) ^ 3) + c ^ 2 * γ (j + 1) ^ 6 := by ring
    have hrhs : (1 + c * γ (j + 1)) ^ 3 =
        1 + 3 * (c * γ (j + 1)) + 3 * (c ^ 2 * γ (j + 1) ^ 2) + c ^ 3 * γ (j + 1) ^ 3 := by ring
    have hc_pow : c * γ (j + 1) ^ 3 ≤ c * γ (j + 1) := mul_le_mul_of_nonneg_left hpow hc
    have hle1 : 2 * (c * γ (j + 1) ^ 3) ≤ 3 * (c * γ (j + 1)) := by
      have hcg_nn : 0 ≤ c * γ (j + 1) := mul_nonneg hc hj1_nn
      linarith only [hc_pow, hcg_nn]
    have hle2 : c ^ 2 * γ (j + 1) ^ 6 ≤ 3 * (c ^ 2 * γ (j + 1) ^ 2) := by
      have hmul : c ^ 2 * γ (j + 1) ^ 6 ≤ c ^ 2 * γ (j + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow6 (sq_nonneg c)
      have hnn : 0 ≤ c ^ 2 * γ (j + 1) ^ 2 := by positivity
      linarith only [hmul, hnn]
    have hle3 : 0 ≤ c ^ 3 * γ (j + 1) ^ 3 := by positivity
    linarith only [hlhs, hrhs, hle1, hle2, hle3]
  have hcube : (γ j ^ 2) ^ 3 ≤ ((1 + c * γ (j + 1)) * γ (j + 1) ^ 2) ^ 3 := by
    have heq1 : (γ j ^ 2) ^ 3 = (γ j ^ 3) ^ 2 := by ring
    have heq2 : ((1 + c * γ (j + 1)) * γ (j + 1) ^ 2) ^ 3 =
        (1 + c * γ (j + 1)) ^ 3 * (γ (j + 1) ^ 3) ^ 2 := by ring
    rw [heq1, heq2]
    have hsq := pow_le_pow_left₀ (pow_nonneg (hγ_nn j hj) 3) (hcbrt j hj) 2
    rw [mul_pow] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- Reducing a non-increasing sequence's quadratic step-size ratio bound to the `p = 1`
linear ratio bound. -/
theorem linearRatio_p1_of_sq {c : ℝ} (_hc : 0 ≤ c) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hratio : ∀ j ≥ 1, γ j ^ 2 ≤ (1 + c * γ (j + 1)) * γ (j + 1) ^ 2) :
    ∀ j ≥ 1, γ j ≤ (1 + c * γ (j + 1)) * γ (j + 1) := by
  intro j hj
  rcases eq_or_lt_of_le (hγ_nn (j + 1) (by omega)) with h0 | hpos
  · have hsq := hratio j hj
    rw [← h0] at hsq
    have hrhs0 : (1 + c * 0) * (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hrhs0] at hsq
    have h0' : γ j = 0 := by
      have hj0 : γ j ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp hj0
    rw [h0', ← h0, mul_zero]
  · have hanti : γ (j + 1) ≤ γ j := hγ_anti j hj
    have hmul : γ j * γ (j + 1) ≤ γ j ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hanti (hγ_nn j hj)
    have h1 : γ j * γ (j + 1) ≤ ((1 + c * γ (j + 1)) * γ (j + 1)) * γ (j + 1) := by
      linarith only [hmul, hratio j hj]
    exact le_of_mul_le_mul_right h1 hpos

/-- Algebraic consequences of `γ ≤ ρ * c₁ / (4 * μtilde * c₁ + ρ * c₂)`. -/
theorem le_stepMix_props {ρ μtilde c₁ c₂ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hμ : 0 < μtilde) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ_nn : 0 ≤ γ)
    (hγ : γ ≤ ρ * c₁ / (4 * μtilde * c₁ + ρ * c₂)) :
    γ ≤ 4 / μtilde ∧ γ ≤ 2 / μtilde ∧
      (μtilde / 2) * γ + (c₂ * ρ / (8 * c₁)) * γ ≤ ρ / 8 := by
  have hden : 0 < 4 * μtilde * c₁ + ρ * c₂ := by positivity
  have hmul : (4 * μtilde * c₁ + ρ * c₂) * γ ≤ ρ * c₁ := by
    linarith only [(le_div_iff₀ hden).mp hγ]
  have h1 : 4 * μtilde * c₁ * γ ≤ ρ * c₁ := by
    have hpos : 0 ≤ ρ * c₂ * γ := by positivity
    linarith only [hmul, hpos]
  have h4μγ : 4 * μtilde * γ ≤ ρ :=
    le_of_mul_le_mul_right (by linarith only [h1]) hc₁
  have h2_le : γ ≤ 2 / μtilde := by
    rw [le_div_iff₀ hμ]
    nlinarith only [h4μγ, hρ1, hμ, hγ_nn]
  have h4_le : γ ≤ 4 / μtilde := by
    rw [le_div_iff₀ hμ]
    nlinarith only [h4μγ, hρ1, hμ, hγ_nn]
  have hmix : (μtilde / 2) * γ + (c₂ * ρ / (8 * c₁)) * γ ≤ ρ / 8 := by
    have hmul8 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1 / (8 * c₁))
    have heq1 : 1 / (8 * c₁) * ((4 * μtilde * c₁ + ρ * c₂) * γ) =
        (μtilde / 2) * γ + (c₂ * ρ / (8 * c₁)) * γ := by
      field_simp [hc₁.ne']
      ring
    have heq2 : 1 / (8 * c₁) * (ρ * c₁) = ρ / 8 := by
      field_simp [hc₁.ne']
    rw [heq1, heq2] at hmul8
    exact hmul8
  exact ⟨h4_le, h2_le, hmix⟩

/-- Unrolling a scalar linear contraction `s₁ (k + 1) ≤ (1 - a * d (k + 1)) * s₁ k + s₂ (k + 1)`
from `k = 0` to `t + 1`. -/
theorem scalar_lya_unroll {a : ℝ} {d s₁ s₂ : ℕ → ℝ} (D : ℝ) (hD0 : s₁ 0 = D)
    (hs1 : ∀ k, s₁ (k + 1) ≤ (1 - a * d (k + 1)) * s₁ k + s₂ (k + 1))
    (hfac : ∀ k ≥ 1, 0 ≤ 1 - a * d k) (t : ℕ) :
    s₁ (t + 1) ≤ (∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * d i)) * D +
      ∑ s ∈ Finset.Icc 1 (t + 1), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - a * d i) := by
  induction t with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.prod_empty, mul_one]
    simpa only [hD0] using hs1 0
  | succ t ih =>
    have hstep : s₁ (t + 2) ≤ (1 - a * d (t + 2)) * s₁ (t + 1) + s₂ (t + 2) := hs1 (t + 1)
    have hnn : 0 ≤ 1 - a * d (t + 2) := hfac (t + 2) (by omega)
    have hmul_ih := mul_le_mul_of_nonneg_left ih hnn
    have h1 : s₁ (t + 2) ≤ (1 - a * d (t + 2)) *
        ((∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * d i)) * D +
          ∑ s ∈ Finset.Icc 1 (t + 1), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - a * d i)) +
        s₂ (t + 2) := by
      linarith only [hstep, hmul_ih]
    have hsplit_p : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_s : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := hsplit_p
    have hprod_eq : (1 - a * d (t + 2)) * ∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * d i) =
        ∏ i ∈ Finset.Icc 1 (t + 2), (1 - a * d i) := by
      rw [hsplit_p, Finset.prod_insert (by simp)]
    have hsum_eq : (1 - a * d (t + 2)) *
          (∑ s ∈ Finset.Icc 1 (t + 1), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - a * d i)) +
          s₂ (t + 2) =
        ∑ s ∈ Finset.Icc 1 (t + 2), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 2), (1 - a * d i) := by
      rw [hsplit_s, Finset.sum_insert (by simp),
        Finset.Icc_eq_empty_of_lt (by omega : t + 2 < t + 2 + 1),
        Finset.prod_empty, mul_one, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ t + 1 := (Finset.mem_Icc.mp hs).2
      have hIcc : Finset.Icc (s + 1) (t + 2) = insert (t + 2) (Finset.Icc (s + 1) (t + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      ring
    change s₁ (t + 2) ≤ (∏ i ∈ Finset.Icc 1 (t + 2), (1 - a * d i)) * D +
      ∑ s ∈ Finset.Icc 1 (t + 2), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 2), (1 - a * d i)
    calc s₁ (t + 2)
        ≤ (1 - a * d (t + 2)) *
            ((∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * d i)) * D +
              ∑ s ∈ Finset.Icc 1 (t + 1), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - a * d i)) +
            s₂ (t + 2) := h1
      _ = ((1 - a * d (t + 2)) * ∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * d i)) * D +
            ((1 - a * d (t + 2)) *
              ∑ s ∈ Finset.Icc 1 (t + 1), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - a * d i) +
              s₂ (t + 2)) := by ring
      _ = (∏ i ∈ Finset.Icc 1 (t + 2), (1 - a * d i)) * D +
            ∑ s ∈ Finset.Icc 1 (t + 2), s₂ s * ∏ i ∈ Finset.Icc (s + 1) (t + 2), (1 - a * d i) := by
          rw [hprod_eq, hsum_eq]

/-- Unrolling a scalar geometric contraction `u (k + 1) ≤ q * u k + b (k + 1)`. -/
theorem scalar_geom_unroll {q : ℝ} (hq : 0 ≤ q) {u b : ℕ → ℝ}
    (hu : ∀ k, u (k + 1) ≤ q * u k + b (k + 1)) (t : ℕ) :
    u (t + 1) ≤ q ^ (t + 1) * u 0 + ∑ s ∈ Finset.Icc 1 (t + 1), q ^ (t + 1 - s) * b s := by
  induction t with
  | zero =>
    simp only [zero_add, pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul]
    exact hu 0
  | succ t ih =>
    have hstep : u (t + 2) ≤ q * u (t + 1) + b (t + 2) := hu (t + 1)
    have hmul_ih := mul_le_mul_of_nonneg_left ih hq
    have h1 : u (t + 2) ≤ q * (q ^ (t + 1) * u 0 +
        ∑ s ∈ Finset.Icc 1 (t + 1), q ^ (t + 1 - s) * b s) + b (t + 2) := by
      linarith only [hstep, hmul_ih]
    have hsplit : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_eq : q * (∑ s ∈ Finset.Icc 1 (t + 1), q ^ (t + 1 - s) * b s) + b (t + 2) =
        ∑ s ∈ Finset.Icc 1 (t + 2), q ^ (t + 2 - s) * b s := by
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ t + 1 := (Finset.mem_Icc.mp hs).2
      rw [show t + 2 - s = (t + 1 - s) + 1 by omega, pow_succ']
      ring
    have hpow : q * (q ^ (t + 1) * u 0) = q ^ (t + 2) * u 0 := by rw [pow_succ']; ring
    change u (t + 2) ≤ q ^ (t + 2) * u 0 + ∑ s ∈ Finset.Icc 1 (t + 2), q ^ (t + 2 - s) * b s
    calc u (t + 2)
        ≤ q * (q ^ (t + 1) * u 0 + ∑ s ∈ Finset.Icc 1 (t + 1), q ^ (t + 1 - s) * b s) +
            b (t + 2) := h1
      _ = q * (q ^ (t + 1) * u 0) +
            (q * ∑ s ∈ Finset.Icc 1 (t + 1), q ^ (t + 1 - s) * b s + b (t + 2)) := by ring
      _ = q ^ (t + 2) * u 0 + ∑ s ∈ Finset.Icc 1 (t + 2), q ^ (t + 2 - s) * b s := by
          rw [hpow, hsum_eq]

end StepSizeAlgebra

section LyapunovLemma

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- Lyapunov energy sequence `L_t` (`L557`, `L569`):
`L_0 = E[‖θ̄_0 - θps‖^2] + γ_1 * (8 * c₁ / (ρ * n)) * E[‖Θ_o^0‖^2]` (`D`), and for `t ≥ 1`,
`L_t = E[‖θ̄_t - θps‖^2] + γ_t * (8 * c₁ / (ρ * n)) * E[‖Θ_o^t‖^2]`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapSeq [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ) (ρ : ℝ) (t : ℕ) : ℝ :=
  ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
    γ (max t 1) * (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ρ) *
      ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P)

/-- Definitional unfolding of `lyapSeq`. -/
theorem lyapSeq_def [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ) (ρ : ℝ) (t : ℕ) :
    lyapSeq P γ θ θps L δ ε ρ t =
      ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        γ (max t 1) * (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) := by rfl

/-- Unfolding `lyapSeq` at `t = 0` (`D` in `L482` and `L569`). -/
theorem lyapSeq_zero [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ) (ρ : ℝ) :
    lyapSeq P γ θ θps L δ ε ρ 0 =
      ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P +
        γ 1 * (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) := by
  simp only [lyapSeq, Nat.zero_max]

/-- Unfolding `lyapSeq` at `t + 1`. -/
theorem lyapSeq_succ [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ) (ρ : ℝ) (t : ℕ) :
    lyapSeq P γ θ θps L δ ε ρ (t + 1) =
      ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P +
        γ (t + 1) * (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P) := by
  simp only [lyapSeq, Nat.max_eq_left (Nat.succ_pos t)]

/-- Upper bound on the expected iterate error from `lyapSeq`. -/
theorem integral_avgIterate_sub_sq_le_lyapSeq [NeZero n] (P : Measure Ω)
    {γ : ℕ → ℝ} (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) {L δ ρ : ℝ} {ε : Fin n → ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hε : ∀ i, 0 < ε i) (hρ : 0 < ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (t : ℕ) :
    ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P ≤ lyapSeq P γ θ θps L δ ε ρ t := by
  rw [lyapSeq]
  have hc₁ : 0 < repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) :=
    repairedC1_pos hL hδ (avgSensitivity_pos hε) (maxSensitivity_pos hε).le
  have hγ : 0 ≤ γ (max t 1) := hγ_nn (max t 1) (le_max_right t 1)
  have hint : 0 ≤ ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hterm : 0 ≤ γ (max t 1) *
      (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ρ) *
      ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) := by
    positivity
  linarith only [hterm]

/-- **Lemma 5, Part 1 (`main.tex:560`, Eq. (25) at `main.tex:563`)**: one-step contraction of
`lyapSeq`. -/
theorem lyapSeq_one_step [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L ρ σ ς δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ_c2 : γ (t + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ_c3 : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hγ_quad : 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) *
      γ (t + 1) ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hγ_mix : γ (t + 1) ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε))) :
    lyapSeq P γ θ θps L δ ε ρ (t + 1) ≤
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1) / 2) *
          lyapSeq P γ θ θps L δ ε ρ t +
        72 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 *
          γ (t + 1) ^ 3 +
        2 * σ ^ 2 / (n : ℝ) * γ (t + 1) ^ 2 := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  have hμt_pos : 0 < μtilde := by
    dsimp [μtilde]
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hρ0 : 0 < ρ := hW.2.1
  have hρ1 : ρ ≤ 1 := hW.2.2.1
  have hγt1_nn : 0 ≤ γ (t + 1) := hγ_nn (t + 1) (by omega)
  have hdes := descent_lemma_expectation hgrad hsc hsmooth hsens hmom htraj hθps hδ hε_lt.le
    hW.1 hγt1_nn hγ_c2
  have hcons := consensus_lemma_expectation hgrad hsmooth hsens hmom hhet htraj hW hγt1_nn hγ_c3
  let EΔ := ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P
  let EΘ := (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P
  have hEΔ_nn : 0 ≤ EΔ := integral_nonneg fun _ ↦ sq_nonneg _
  have hEΘ_nn : 0 ≤ EΘ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hscale_cons := mul_le_mul_of_nonneg_left hcons
    (by positivity : 0 ≤ γ (t + 1) * (8 * c₁ / ρ))
  have hsum := add_le_add hdes hscale_cons
  have hrew : (1 - μtilde * γ (t + 1)) * EΔ +
        (c₁ * γ (t + 1) + c₂ * γ (t + 1) ^ 2) * EΘ + 2 * σ ^ 2 / (n : ℝ) * γ (t + 1) ^ 2 +
        γ (t + 1) * (8 * c₁ / ρ) * ((1 - ρ / 2) * EΘ +
          12 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) * EΔ +
          9 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ)) =
      (1 - μtilde * γ (t + 1) + 96 * c₁ / ρ ^ 2 * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 3) * EΔ +
        2 * σ ^ 2 / (n : ℝ) * γ (t + 1) ^ 2 +
        72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 3 +
        ((c₁ * γ (t + 1) + c₂ * γ (t + 1) ^ 2) +
          γ (t + 1) * (8 * c₁ / ρ) * (1 - ρ / 2)) * EΘ := by
    field_simp [hρ0.ne']
    ring
  have hΔ_coef : 1 - μtilde * γ (t + 1) + 96 * c₁ / ρ ^ 2 * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 3 ≤
      1 - μtilde * γ (t + 1) / 2 := by
    have hmul_div : 96 * c₁ / ρ ^ 2 * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 3 ≤
        μtilde * γ (t + 1) / 2 := by
      have h1 : (96 * c₁ * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 2) * γ (t + 1) ≤
          (ρ ^ 2 * μtilde / 2) * γ (t + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hγ_quad]) hγt1_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ρ))
      have heq1 : (ρ ^ 2)⁻¹ * ((96 * c₁ * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 2) * γ (t + 1)) =
          96 * c₁ / ρ ^ 2 * (σ ^ 2 + ς ^ 2) * γ (t + 1) ^ 3 := by
        field_simp [hρ0.ne']
      have heq2 : (ρ ^ 2)⁻¹ * ((ρ ^ 2 * μtilde / 2) * γ (t + 1)) = μtilde * γ (t + 1) / 2 := by
        field_simp [hρ0.ne']
      rw [heq1, heq2] at h2
      exact h2
    linarith only [hmul_div]
  have hγ_le_prev : γ (t + 1) ≤ γ (max t 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · rw [Nat.max_eq_left ht_pos]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht_pos
      exact hγ_anti (k + 1) (by omega)
  have hmix_props := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos hγt1_nn hγ_mix
  have hΘ_coef : (c₁ * γ (t + 1) + c₂ * γ (t + 1) ^ 2) +
        γ (t + 1) * (8 * c₁ / ρ) * (1 - ρ / 2) ≤
      (1 - μtilde * γ (t + 1) / 2) * (γ (max t 1) * (8 * c₁ / ρ)) := by
    have hinner : (1 - ρ / 2) + ρ / 8 + c₂ * ρ / (8 * c₁) * γ (t + 1) ≤
        1 - μtilde * γ (t + 1) / 2 := by
      linarith only [hmix_props.2.2, hρ0]
    have hmul_scale := mul_le_mul_of_nonneg_left hinner
      (by positivity : 0 ≤ γ (t + 1) * (8 * c₁ / ρ))
    have hleft : γ (t + 1) * (8 * c₁ / ρ) *
          ((1 - ρ / 2) + ρ / 8 + c₂ * ρ / (8 * c₁) * γ (t + 1)) =
        (c₁ * γ (t + 1) + c₂ * γ (t + 1) ^ 2) + γ (t + 1) * (8 * c₁ / ρ) * (1 - ρ / 2) := by
      field_simp [hρ0.ne', hc₁_pos.ne']
      ring
    have hright : γ (t + 1) * (8 * c₁ / ρ) * (1 - μtilde * γ (t + 1) / 2) =
        (1 - μtilde * γ (t + 1) / 2) * (γ (t + 1) * (8 * c₁ / ρ)) := by
      ring
    have hright_fac : 0 ≤ 1 - μtilde * γ (t + 1) / 2 := by
      have := mul_le_mul_of_nonneg_left hmix_props.2.1 hμt_pos.le
      rw [mul_div_cancel₀ _ hμt_pos.ne'] at this
      linarith only [this]
    have hle_prev : (1 - μtilde * γ (t + 1) / 2) * (γ (t + 1) * (8 * c₁ / ρ)) ≤
        (1 - μtilde * γ (t + 1) / 2) * (γ (max t 1) * (8 * c₁ / ρ)) := by
      gcongr
    rw [hleft, hright] at hmul_scale
    exact hmul_scale.trans hle_prev
  have h1 := mul_le_mul_of_nonneg_right hΔ_coef hEΔ_nn
  have h2 := mul_le_mul_of_nonneg_right hΘ_coef hEΘ_nn
  have hlyap_t1 : lyapSeq P γ θ θps L δ ε ρ (t + 1) =
      ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P +
        γ (t + 1) * (8 * c₁ / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P) :=
    lyapSeq_succ P γ θ θps L δ ε ρ t
  have hlyap_t : lyapSeq P γ θ θps L δ ε ρ t =
      EΔ + γ (max t 1) * (8 * c₁ / ρ) * EΘ := by
    dsimp [lyapSeq, EΔ, EΘ, c₁]
  rw [hlyap_t1, hlyap_t]
  linarith only [hsum, hrew, h1, h2]

/-- **Lemma 5, Part 2 (`main.tex:560`, Eq. (26) at `main.tex:567`)**: unrolled non-asymptotic
bound on `lyapSeq` under non-increasing step sizes satisfying the step-size conditions of `Lemma 5`
and `γ j ^ 2 ≤ (1 + μ̃ / 4 * γ (j + 1)) * γ (j + 1) ^ 2`. -/
theorem lyapSeq_unroll [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L ρ σ ς δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, IsMixingMatrix (W s) ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : γ 1 ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hγ1_quad : 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) *
      γ 1 ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hγ1_mix : γ 1 ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε)))
    (hratio : ∀ j ≥ 1,
      γ j ^ 2 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ (j + 1)) * γ (j + 1) ^ 2)
    (t : ℕ) :
    lyapSeq P γ θ θps L δ ε ρ (t + 1) ≤
      (∏ i ∈ Finset.Icc 1 (t + 1),
          (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) *
        lyapSeq P γ θ θps L δ ε ρ 0 +
        288 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) /
          (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
        8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * (n : ℝ)) * γ (t + 1) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  have hμt_pos : 0 < μtilde := by
    dsimp [μtilde]
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hρ0 : 0 < ρ := (hW 0).2.1
  have hρ1 : ρ ≤ 1 := (hW 0).2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have ha_pos : 0 < μtilde / 2 := half_pos hμt_pos
  have hmix1 := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos (hγ_nn 1 le_rfl) hγ1_mix
  have hstep : ∀ k, lyapSeq P γ θ θps L δ ε ρ (k + 1) ≤
      (1 - (μtilde / 2) * γ (k + 1)) * lyapSeq P γ θ θps L δ ε ρ k +
        (72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (k + 1) ^ 3 +
          2 * σ ^ 2 / (n : ℝ) * γ (k + 1) ^ 2) := fun k ↦ by
    have hk_le1 : γ (k + 1) ≤ γ 1 := hγ_le_first (k + 1) (by omega)
    have hk_quad : 192 * c₁ * (σ ^ 2 + ς ^ 2) * γ (k + 1) ^ 2 ≤ ρ ^ 2 * μtilde := by
      have hsq : γ (k + 1) ^ 2 ≤ γ 1 ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (k + 1) (by omega)) hk_le1 2
      have hc : 0 ≤ 192 * c₁ * (σ ^ 2 + ς ^ 2) := by positivity
      exact (mul_le_mul_of_nonneg_left hsq hc).trans hγ1_quad
    have h1 := lyapSeq_one_step hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt
      (hW k) hγ_nn hγ_anti (hk_le1.trans hγ1_c2) (hk_le1.trans hγ1_c3) hk_quad
      (hk_le1.trans hγ1_mix)
    linarith only [h1]
  have hfac : ∀ k ≥ 1, 0 ≤ 1 - (μtilde / 2) * γ k := fun k hk ↦ by
    have hk_le : γ k ≤ 2 / μtilde := (hγ_le_first k hk).trans hmix1.2.1
    have hmul := mul_le_mul_of_nonneg_left hk_le hμt_pos.le
    rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul
    linarith only [hmul]
  have hunroll := scalar_lya_unroll (a := μtilde / 2) (d := γ)
    (s₁ := lyapSeq P γ θ θps L δ ε ρ)
    (s₂ := fun j ↦ 72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ j ^ 3 + 2 * σ ^ 2 / (n : ℝ) * γ j ^ 2)
    (lyapSeq P γ θ θps L δ ε ρ 0) rfl hstep hfac t
  have hratio_p1 : ∀ j ≥ 1, γ j ≤ (1 + (μtilde / 2) / 2 * γ (j + 1)) * γ (j + 1) := fun j hj ↦
    (linearRatio_p1_of_sq (c := μtilde / 4) (by positivity) hγ_nn hγ_anti
      (fun k hk ↦ hratio k hk) j hj).trans_eq (by ring)
  have hmix1_4 : γ 1 ≤ 2 / (μtilde / 2) := hmix1.1.trans_eq (by ring)
  have hmix1_2 : γ 1 ≤ 1 / (μtilde / 2) := hmix1.2.1.trans_eq (by ring)
  have hp1 := (stepSizeProdSum_le_p1 ha_pos hγ_nn hγ_anti hmix1_4 hratio_p1
    (Nat.succ_pos t)).2
  have hp2 := stepSizeProdSum_le_linearRatio ha_pos (p := 2) (by norm_num) hγ_nn hγ_anti
    hmix1_2 (fun j hj ↦ (hratio j hj).trans_eq (by ring)) (Nat.succ_pos t)
  have hsum_split :
      ∑ s ∈ Finset.Icc 1 (t + 1),
          (72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ s ^ 3 + 2 * σ ^ 2 / (n : ℝ) * γ s ^ 2) *
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * γ i) =
        (72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2) *
            (∑ s ∈ Finset.Icc 1 (t + 1),
              γ s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - γ i * (μtilde / 2))) +
          (2 * σ ^ 2 / (n : ℝ)) *
            (∑ s ∈ Finset.Icc 1 (t + 1),
              γ s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - γ i * (μtilde / 2))) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      · have hp : ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * γ i) =
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - γ i * (μtilde / 2)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hp]
        ring
  have hterm1 : (72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2) *
        (∑ s ∈ Finset.Icc 1 (t + 1),
          γ s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - γ i * (μtilde / 2))) ≤
      288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (t + 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (by positivity : 0 ≤ 72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2)
    have hid : 72 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * (2 / (μtilde / 2) * γ (t + 1) ^ 2) =
        288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (t + 1) ^ 2 := by
      field_simp [hρ0.ne', hμt_pos.ne']
      ring
    exact hmul.trans_eq hid
  have hterm2 : (2 * σ ^ 2 / (n : ℝ)) *
        (∑ s ∈ Finset.Icc 1 (t + 1),
          γ s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - γ i * (μtilde / 2))) ≤
      8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (t + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * σ ^ 2 / (n : ℝ))
    have hid : 2 * σ ^ 2 / (n : ℝ) * (2 / (μtilde / 2) * γ (t + 1)) =
        8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (t + 1) := by
      field_simp [hμt_pos.ne', hn_pos.ne']
      ring
    exact hmul.trans_eq hid
  have hprod_id : ∏ i ∈ Finset.Icc 1 (t + 1), (1 - (μtilde / 2) * γ i) =
      ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hprod_id, hsum_split] at hunroll
  linarith only [hunroll, hterm1, hterm2]

end LyapunovLemma

end Papers.arxiv_2209_03811
