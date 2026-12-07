module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.MatrixBernstein
public import Papers.arxiv_2106_16078.RolloutAssumptions

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generic Matrix Bernstein, Gram-Pseudoinverse, and Least-Squares Concentration Bounds

This module extracts the index-polymorphic concentration, covering-number inversion, and
three-term least-squares perturbation machinery shared by Stage-1 nominal identification
(Appendix F) and Stage-2 covariance identification (Appendix G) in Yu Xing, Benjamin Gravell,
Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification of Linear Systems with
Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_16078.bernsteinTail`, `Papers.arxiv_2106_16078.antitoneOn_bernsteinTail`,
  `Papers.arxiv_2106_16078.epsBernstein`,
  `Papers.arxiv_2106_16078.bernsteinTail_epsBernstein_eq`,
  `Papers.arxiv_2106_16078.epsBernstein_le_rate`, `Papers.arxiv_2106_16078.rate_log_bound`.
* `Papers.arxiv_2106_16078.gramCovFactor`, `Papers.arxiv_2106_16078.gramDelta0`,
  `Papers.arxiv_2106_16078.gramDeltaM`, `Papers.arxiv_2106_16078.gramDeltaInv`,
  `Papers.arxiv_2106_16078.gram_posDef_and_eigen_pos`,
  `Papers.arxiv_2106_16078.gram_pinv_sub_inv_prob_le`,
  `Papers.arxiv_2106_16078.gramEps0`, `Papers.arxiv_2106_16078.gramEps1`,
  `Papers.arxiv_2106_16078.gramEps2`, `Papers.arxiv_2106_16078.gramEpsInv`,
  `Papers.arxiv_2106_16078.gramDelta0_gramEps0_eq`,
  `Papers.arxiv_2106_16078.gramDeltaInv_gramEpsInv_le`,
  `Papers.arxiv_2106_16078.gramEpsInv_le_of_upper`.
* `Papers.arxiv_2106_16078.leastSquares_est_sub_prob_le_of_cases`,
  `Papers.arxiv_2106_16078.leastSquares_est_sub_prob_le_local`,
  `Papers.arxiv_2106_16078.leastSquares_est_sub_prob_le`,
  `Papers.arxiv_2106_16078.one_sub_le_measureReal_of_bad`,
  `Papers.arxiv_2106_16078.horizon_two_le`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_16078

/-! ### 1. Generic Rectangular Matrix Bernstein Tail and Rate Inversion -/

/-- Generic Matrix Bernstein tail `(dim + ℓ) exp(-(3/2) nr ε² / (3 ℓ c² + ε √(ℓ c²)))`. -/
def bernsteinTail (dim ℓ nr : ℕ) (c ε : ℝ) : ℝ :=
  (dim + ℓ : ℝ) * Real.exp (-(3 / 2 : ℝ) * ((nr : ℝ) * ε ^ 2) /
    (3 * (ℓ : ℝ) * c ^ 2 + ε * Real.sqrt ((ℓ : ℝ) * c ^ 2)))

/-- Definitional unfolding of `bernsteinTail`. -/
theorem bernsteinTail_def (dim ℓ nr : ℕ) (c ε : ℝ) :
    bernsteinTail dim ℓ nr c ε = (dim + ℓ : ℝ) * Real.exp (-(3 / 2 : ℝ) * ((nr : ℝ) * ε ^ 2) /
      (3 * (ℓ : ℝ) * c ^ 2 + ε * Real.sqrt ((ℓ : ℝ) * c ^ 2))) := by rfl

/-- `bernsteinTail` is nonnegative for all arguments. -/
theorem bernsteinTail_nonneg (dim ℓ nr : ℕ) (c ε : ℝ) : 0 ≤ bernsteinTail dim ℓ nr c ε := by
  rw [bernsteinTail_def]; exact mul_nonneg (by positivity) (Real.exp_nonneg _)

/-- `bernsteinTail dim ℓ nr c` is antitone on `[0, ∞)`. -/
theorem antitoneOn_bernsteinTail (dim ℓ nr : ℕ) (c : ℝ) :
    AntitoneOn (bernsteinTail dim ℓ nr c) (Set.Ici 0) := by
  intro u hu v hv huv; change 0 ≤ u at hu; change 0 ≤ v at hv
  rw [bernsteinTail_def, bernsteinTail_def]
  set s : ℝ := (ℓ : ℝ) * c ^ 2
  have hs : 0 ≤ s := by positivity
  rcases hs.eq_or_lt with hs0 | hs_pos
  · have hs_eq : 3 * (ℓ : ℝ) * c ^ 2 = 3 * s := by simp [s]; ring
    rw [show 3 * (ℓ : ℝ) * c ^ 2 + u * Real.sqrt s = 0 by rw [hs_eq, ← hs0]; simp,
      show 3 * (ℓ : ℝ) * c ^ 2 + v * Real.sqrt s = 0 by rw [hs_eq, ← hs0]; simp,
      div_zero, div_zero]
  · set M : ℝ := Real.sqrt s
    have hM_pos : 0 < M := Real.sqrt_pos.mpr hs_pos
    have h3M : 3 * (ℓ : ℝ) * c ^ 2 = 3 * M ^ 2 := by
      calc 3 * (ℓ : ℝ) * c ^ 2 = 3 * s := by simp [s]; ring
        _ = 3 * M ^ 2 := by rw [Real.sq_sqrt hs]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [h3M]
    have hfrac : u ^ 2 / (3 * M ^ 2 + u * M) ≤ v ^ 2 / (3 * M ^ 2 + v * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : v ^ 2 * (3 * M ^ 2 + u * M) - u ^ 2 * (3 * M ^ 2 + v * M) =
          (v - u) * (3 * M ^ 2 * (v + u) + u * v * M) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr huv)
        (by positivity : 0 ≤ 3 * M ^ 2 * (v + u) + u * v * M), hdiff]
    have hscale := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (3 / 2 : ℝ) * (nr : ℝ))
    linarith [show -(3 / 2 : ℝ) * ((nr : ℝ) * u ^ 2) / (3 * M ^ 2 + u * M) =
        -((3 / 2 : ℝ) * (nr : ℝ) * (u ^ 2 / (3 * M ^ 2 + u * M))) by ring,
      show -(3 / 2 : ℝ) * ((nr : ℝ) * v ^ 2) / (3 * M ^ 2 + v * M) =
        -((3 / 2 : ℝ) * (nr : ℝ) * (v ^ 2 / (3 * M ^ 2 + v * M))) by ring]

/-- Inverted Matrix Bernstein radius `ε(δ)` solving `bernsteinTail dim ℓ nr c ε = δ`. -/
def epsBernstein (dim ℓ nr : ℕ) (c δ : ℝ) : ℝ :=
  Real.sqrt ((ℓ : ℝ) * c ^ 2) * Real.log ((dim + ℓ : ℝ) / δ) / (3 * (nr : ℝ)) +
    Real.sqrt ((ℓ : ℝ) * c ^ 2 * Real.log ((dim + ℓ : ℝ) / δ) ^ 2 / (9 * (nr : ℝ) ^ 2) +
      2 * (ℓ : ℝ) * c ^ 2 * Real.log ((dim + ℓ : ℝ) / δ) / (nr : ℝ))

/-- Definitional unfolding of `epsBernstein`. -/
theorem epsBernstein_def (dim ℓ nr : ℕ) (c δ : ℝ) :
    epsBernstein dim ℓ nr c δ =
      Real.sqrt ((ℓ : ℝ) * c ^ 2) * Real.log ((dim + ℓ : ℝ) / δ) / (3 * (nr : ℝ)) +
        Real.sqrt ((ℓ : ℝ) * c ^ 2 * Real.log ((dim + ℓ : ℝ) / δ) ^ 2 / (9 * (nr : ℝ) ^ 2) +
          2 * (ℓ : ℝ) * c ^ 2 * Real.log ((dim + ℓ : ℝ) / δ) / (nr : ℝ)) := by rfl

/-- Exact inversion identity `bernsteinTail dim ℓ nr c (epsBernstein dim ℓ nr c δ) = δ`. -/
theorem bernsteinTail_epsBernstein_eq {dim ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < dim + ℓ) :
    bernsteinTail dim ℓ nr c (epsBernstein dim ℓ nr c δ) = δ ∧
      0 < epsBernstein dim ℓ nr c δ := by
  have hnr_pos : (0 : ℝ) < nr := Nat.cast_pos.mpr hnr
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  set s : ℝ := (ℓ : ℝ) * c ^ 2
  have hs_pos : 0 < s := by positivity
  set M : ℝ := Real.sqrt s
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hs_pos
  have hM_sq : M ^ 2 = s := Real.sq_sqrt hs_pos.le
  set L : ℝ := Real.log ((dim + ℓ : ℝ) / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set rad : ℝ :=
    (ℓ : ℝ) * c ^ 2 * L ^ 2 / (9 * (nr : ℝ) ^ 2) + 2 * (ℓ : ℝ) * c ^ 2 * L / (nr : ℝ)
  have hrad_pos : 0 < rad := by positivity
  set e : ℝ := epsBernstein dim ℓ nr c δ
  have he_pos : 0 < e := add_pos (by positivity) (Real.sqrt_pos.mpr hrad_pos)
  have hsub : e - M * L / (3 * (nr : ℝ)) = Real.sqrt rad := by
    simp only [e, epsBernstein_def, M, s, L, rad]; ring
  have hsq : (e - M * L / (3 * (nr : ℝ))) ^ 2 =
      M ^ 2 * L ^ 2 / (9 * (nr : ℝ) ^ 2) + 2 * M ^ 2 * L / (nr : ℝ) := by
    rw [hsub, Real.sq_sqrt hrad_pos.le, hM_sq]; simp only [rad, s]; ring
  have hid : (3 / 2 : ℝ) * ((nr : ℝ) * e ^ 2) - (3 * M ^ 2 + e * M) * L =
      (3 / 2 : ℝ) * (nr : ℝ) * ((e - M * L / (3 * (nr : ℝ))) ^ 2 -
        (M ^ 2 * L ^ 2 / (9 * (nr : ℝ) ^ 2) + 2 * M ^ 2 * L / (nr : ℝ))) := by
    field_simp [hnr_pos.ne']; ring
  have hnum : (3 / 2 : ℝ) * ((nr : ℝ) * e ^ 2) = (3 * s + e * M) * L := by
    have hid0 := hid; rw [hsq, sub_self, mul_zero, hM_sq] at hid0; linarith
  have hden_pos : 0 < 3 * s + e * M := by positivity
  have hexp_arg : -(3 / 2 : ℝ) * ((nr : ℝ) * e ^ 2) / (3 * (ℓ : ℝ) * c ^ 2 + e * M) = -L := by
    rw [show 3 * (ℓ : ℝ) * c ^ 2 = 3 * s by simp [s]; ring, neg_mul, hnum,
      neg_div, mul_div_cancel_left₀ L hden_pos.ne']
  refine ⟨?_, he_pos⟩
  rw [bernsteinTail_def, hexp_arg, Real.exp_neg,
    Real.exp_log (by positivity : 0 < (dim + ℓ : ℝ) / δ)]
  field_simp [(by positivity : (0 : ℝ) < dim + ℓ).ne', hδ0.ne']

/-- Non-asymptotic square-root rate upper bound for `epsBernstein`. -/
theorem epsBernstein_le_rate {dim ℓ nr : ℕ} (hnr : 1 ≤ nr) {c d α L0 : ℝ}
    (hdiv1 : 1 ≤ (dim + ℓ : ℝ) / d) (hα : 0 < α)
    (hlog : Real.log ((dim + ℓ : ℝ) / d) ≤ α * L0) (hnr_ge : α * L0 ≤ nr) :
    0 ≤ epsBernstein dim ℓ nr c d ∧
      epsBernstein dim ℓ nr c d ≤ 3 * |c| * Real.sqrt α * Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ)) := by
  have hnr_pos : (0 : ℝ) < nr := Nat.cast_pos.mpr hnr
  set Ld : ℝ := Real.log ((dim + ℓ : ℝ) / d)
  have hLd_nn : 0 ≤ Ld := Real.log_nonneg hdiv1
  have he_nn : 0 ≤ epsBernstein dim ℓ nr c d := by rw [epsBernstein_def]; positivity
  set t : ℝ := Ld / (nr : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hLd_nn hnr_pos.le
  have ht1 : t ≤ 1 := (div_le_one hnr_pos).mpr (hlog.trans hnr_ge)
  have ht_sqrt : t ≤ Real.sqrt t := by
    simpa only [Real.sqrt_sq ht0] using Real.sqrt_le_sqrt (by nlinarith : t ^ 2 ≤ t)
  set M : ℝ := Real.sqrt ((ℓ : ℝ) * c ^ 2)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = (ℓ : ℝ) * c ^ 2 := Real.sq_sqrt (by positivity)
  have hterm1 : M * Ld / (3 * (nr : ℝ)) ≤ M * Real.sqrt t := by
    rw [show M * Ld / (3 * (nr : ℝ)) = (M / 3) * t by simp only [t]; ring]; nlinarith
  have hterm2 : Real.sqrt ((ℓ : ℝ) * c ^ 2 * Ld ^ 2 / (9 * (nr : ℝ) ^ 2) +
      2 * (ℓ : ℝ) * c ^ 2 * Ld / (nr : ℝ)) ≤ 2 * M * Real.sqrt t := by
    have hrad_le : (ℓ : ℝ) * c ^ 2 * Ld ^ 2 / (9 * (nr : ℝ) ^ 2) +
        2 * (ℓ : ℝ) * c ^ 2 * Ld / (nr : ℝ) ≤ (2 * M * Real.sqrt t) ^ 2 := by
      have heq : (ℓ : ℝ) * c ^ 2 * Ld ^ 2 / (9 * (nr : ℝ) ^ 2) +
          2 * (ℓ : ℝ) * c ^ 2 * Ld / (nr : ℝ) = (ℓ : ℝ) * c ^ 2 * (t ^ 2 / 9 + 2 * t) := by
        simp only [t]; field_simp [hnr_pos.ne']
      have ht_quad : t ^ 2 / 9 + 2 * t ≤ 4 * t := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left ht_quad (by positivity : 0 ≤ (ℓ : ℝ) * c ^ 2)
      rw [heq, mul_pow, Real.sq_sqrt ht0, mul_pow, hM_sq]; linarith
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * M * Real.sqrt t)] using
      Real.sqrt_le_sqrt hrad_le
  have he_3M : epsBernstein dim ℓ nr c d ≤ 3 * M * Real.sqrt t := by rw [epsBernstein_def]; linarith
  have ht_le : Real.sqrt t ≤ Real.sqrt (α * L0 / (nr : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog hnr_pos.le)
  have hM_eq : M = Real.sqrt ℓ * |c| := by
    dsimp only [M]; rw [Real.sqrt_mul (Nat.cast_nonneg ℓ), Real.sqrt_sq_eq_abs]
  have hprod_eq : Real.sqrt ℓ * Real.sqrt (α * L0 / (nr : ℝ)) =
      Real.sqrt α * Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg ℓ), ← Real.sqrt_mul hα.le]; congr 1; ring
  have h3M_le : 3 * M * Real.sqrt t ≤
      3 * |c| * Real.sqrt α * Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ)) :=
    calc 3 * M * Real.sqrt t
        ≤ 3 * (Real.sqrt ℓ * |c|) * Real.sqrt (α * L0 / (nr : ℝ)) := by
          rw [hM_eq]; exact mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = 3 * |c| * (Real.sqrt ℓ * Real.sqrt (α * L0 / (nr : ℝ))) := by ring
      _ = 3 * |c| * Real.sqrt α * Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ)) := by rw [hprod_eq]; ring
  exact ⟨he_nn, he_3M.trans h3M_le⟩

/-- Logarithmic domination helper `log ((dim + ℓ) / d) ≤ α * log (ℓ / δ)` for `δ ∈ (0, 1)`. -/
theorem rate_log_bound {dim ℓ : ℕ} (h2ℓ : 2 ≤ ℓ) {δ Kdiv d : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK1 : 1 ≤ Kdiv) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd_ge : δ / Kdiv ≤ d) :
    let Λ : ℝ := Kdiv * (dim + ℓ : ℝ) / (ℓ : ℝ)
    let α : ℝ := Real.log Λ / Real.log 2 + 1
    1 ≤ (dim + ℓ : ℝ) / d ∧ Real.log ((dim + ℓ : ℝ) / d) ≤ α * Real.log ((ℓ : ℝ) / δ) := by
  intro Λ α
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hdiv_le : (dim + ℓ : ℝ) / d ≤ Λ * ((ℓ : ℝ) / δ) := by
    calc (dim + ℓ : ℝ) / d ≤ (dim + ℓ : ℝ) / (δ / Kdiv) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd_ge
      _ = Λ * ((ℓ : ℝ) / δ) := by
          simp only [Λ]; field_simp [hℓ_pos.ne', hδ0.ne', (by positivity : 0 < Kdiv).ne']
  have hΛ1 : 1 ≤ Λ := (one_le_div hℓ_pos).mpr (by nlinarith)
  have hL0_ge : Real.log 2 ≤ Real.log ((ℓ : ℝ) / δ) :=
    Real.log_le_log zero_lt_two <| by
      rw [le_div_iff₀ hδ0]; nlinarith [show (2 : ℝ) ≤ ℓ by exact_mod_cast h2ℓ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_mul := (Real.log_le_log (by positivity) hdiv_le).trans_eq
    (Real.log_mul (by positivity) (by positivity))
  have hΛL0 : Real.log Λ ≤ (Real.log Λ / Real.log 2) * Real.log ((ℓ : ℝ) / δ) := by
    have := mul_le_mul_of_nonneg_left hL0_ge (div_nonneg (Real.log_nonneg hΛ1) hlog2.le)
    rwa [div_mul_cancel₀ _ hlog2.ne'] at this
  have hdl : (2 : ℝ) ≤ dim + ℓ := by exact_mod_cast (by omega : 2 ≤ dim + ℓ)
  exact ⟨(one_le_div hd0).mpr (by linarith),
    by have : α * Real.log ((ℓ : ℝ) / δ) =
         (Real.log Λ / Real.log 2) * Real.log ((ℓ : ℝ) / δ) + Real.log ((ℓ : ℝ) / δ) := by
         simp [α]; ring
       linarith⟩

/-! ### 2. Index-Polymorphic Gram-Pseudoinverse Concentration and Inversion -/

/-- Index-polymorphic unit-sphere covering multiplier `9^d + (16 λ_max/λ_min + 1)^d`. -/
def gramCovFactor {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) : ℝ :=
  9 ^ Fintype.card d + (16 * (G * Gᵀ).lambdaMax / (G * Gᵀ).lambdaMin + 1) ^ Fintype.card d

/-- Definitional unfolding of `gramCovFactor`. -/
theorem gramCovFactor_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) : gramCovFactor G =
      9 ^ Fintype.card d +
        (16 * (G * Gᵀ).lambdaMax / (G * Gᵀ).lambdaMin + 1) ^ Fintype.card d := by rfl

/-- `1 ≤ gramCovFactor G` for all `G`. -/
theorem one_le_gramCovFactor {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) : 1 ≤ gramCovFactor G := by
  rw [gramCovFactor_def]
  have hmax := (posSemidef_mul_transpose_self G).lambdaMax_nonneg
  have hmin := (posSemidef_mul_transpose_self G).lambdaMin_nonneg
  have : (1 : ℝ) ≤ 9 ^ Fintype.card d := one_le_pow₀ (by norm_num)
  have : 0 ≤ (16 * (G * Gᵀ).lambdaMax / (G * Gᵀ).lambdaMin + 1) ^ Fintype.card d := by positivity
  linarith

/-- Index-polymorphic auto-Gram concentration tail `δ_0(ε)` for `G : Matrix d T ℝ`. -/
def gramDelta0 {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε : ℝ) : ℝ :=
  δG (Real.sqrt ((G * Gᵀ).lambdaMax + ε) - Real.sqrt (G * Gᵀ).lambdaMax)

/-- Definitional unfolding of `gramDelta0`. -/
theorem gramDelta0_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε : ℝ) :
    gramDelta0 G δG ε =
      δG (Real.sqrt ((G * Gᵀ).lambdaMax + ε) - Real.sqrt (G * Gᵀ).lambdaMax) := by rfl

/-- Index-polymorphic unit-sphere covering tail `δ_m(ε)` for minimum-eigenvalue concentration. -/
def gramDeltaM {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε : ℝ) : ℝ :=
  gramCovFactor G * gramDelta0 G δG ε

/-- Definitional unfolding of `gramDeltaM`. -/
theorem gramDeltaM_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε : ℝ) :
    gramDeltaM G δG ε = gramCovFactor G * gramDelta0 G δG ε := by rfl

/-- Index-polymorphic Gram-pseudoinverse concentration tail `δ_{GG}(ε, ε_max)`. -/
def gramDeltaInv {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε εmax : ℝ) : ℝ :=
  gramDelta0 G δG ((1 / 2 : ℝ) * (G * Gᵀ).lambdaMin ^ 2 * (1 - ε / εmax) * ε) +
    gramDeltaM G δG
      (ε * (G * Gᵀ).lambdaMin / (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax)))

/-- Definitional unfolding of `gramDeltaInv`. -/
theorem gramDeltaInv_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (δG : ℝ → ℝ) (ε εmax : ℝ) :
    gramDeltaInv G δG ε εmax =
      gramDelta0 G δG ((1 / 2 : ℝ) * (G * Gᵀ).lambdaMin ^ 2 * (1 - ε / εmax) * ε) +
        gramDeltaM G δG
          (ε * (G * Gᵀ).lambdaMin / (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax))) := by
  rfl

/-- `gramDelta0` is nonnegative whenever `δG` is nonnegative. -/
theorem gramDelta0_nonneg {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hδG : ∀ u, 0 ≤ δG u) (ε : ℝ) : 0 ≤ gramDelta0 G δG ε :=
  hδG _

/-- `gramDeltaM` is nonnegative whenever `δG` is nonnegative. -/
theorem gramDeltaM_nonneg {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hδG : ∀ u, 0 ≤ δG u) (ε : ℝ) : 0 ≤ gramDeltaM G δG ε := by
  rw [gramDeltaM_def]
  exact mul_nonneg (zero_le_one.trans (one_le_gramCovFactor G)) (gramDelta0_nonneg G hδG ε)

/-- `gramDeltaInv` is nonnegative whenever `δG` is nonnegative. -/
theorem gramDeltaInv_nonneg {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hδG : ∀ u, 0 ≤ δG u) (ε εmax : ℝ) :
    0 ≤ gramDeltaInv G δG ε εmax :=
  add_nonneg (gramDelta0_nonneg G hδG _) (gramDeltaM_nonneg G hδG _)

/-- `gramDelta0 G δG` is antitone on `[0, ∞)` whenever `δG` is antitone on `[0, ∞)`. -/
theorem antitoneOn_gramDelta0 {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hanti : AntitoneOn δG (Set.Ici 0)) :
    AntitoneOn (gramDelta0 G δG) (Set.Ici 0) := by
  intro u hu v _ huv; change 0 ≤ u at hu
  set a : ℝ := (G * Gᵀ).lambdaMax
  have h1 : 0 ≤ Real.sqrt (a + u) - Real.sqrt a :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have h2 : Real.sqrt (a + u) - Real.sqrt a ≤ Real.sqrt (a + v) - Real.sqrt a :=
    sub_le_sub_right (Real.sqrt_le_sqrt (by linarith)) _
  exact hanti h1 (h1.trans h2) h2

/-- `gramDeltaM G δG` is antitone on `[0, ∞)` whenever `δG` is antitone on `[0, ∞)`. -/
theorem antitoneOn_gramDeltaM {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hanti : AntitoneOn δG (Set.Ici 0)) :
    AntitoneOn (gramDeltaM G δG) (Set.Ici 0) := by
  intro u hu v hv huv; rw [gramDeltaM_def, gramDeltaM_def]
  exact mul_le_mul_of_nonneg_left (antitoneOn_gramDelta0 G hanti hu hv huv)
    (zero_le_one.trans (one_le_gramCovFactor G))

/-- `gramDeltaInv G δG · εmax` is antitone on `[0, εmax / 2]` whenever `δG` is antitone on `[0, ∞)`.
-/
theorem antitoneOn_gramDeltaInv {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} (hanti : AntitoneOn δG (Set.Ici 0))
    {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ gramDeltaInv G δG ε εmax) (Set.Icc 0 (εmax / 2)) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ huv; dsimp only
  rw [gramDeltaInv_def, gramDeltaInv_def]
  have hmax : 0 ≤ (G * Gᵀ).lambdaMax := (posSemidef_mul_transpose_self G).lambdaMax_nonneg
  have hmin : 0 ≤ (G * Gᵀ).lambdaMin := (posSemidef_mul_transpose_self G).lambdaMin_nonneg
  have hquad_le : (1 - u / εmax) * u ≤ (1 - v / εmax) * v := by
    have hdiff : (1 - v / εmax) * v - (1 - u / εmax) * u =
        (v - u) * (1 - (u + v) / εmax) := by field_simp [hεmax.ne']; ring
    have h1uv : 0 ≤ 1 - (u + v) / εmax := sub_nonneg.mpr ((div_le_one hεmax).mpr (by linarith))
    linarith [mul_nonneg (sub_nonneg.mpr huv) h1uv, hdiff]
  have ha1_u : 0 ≤ (1 / 2 : ℝ) * (G * Gᵀ).lambdaMin ^ 2 * (1 - u / εmax) * u := by
    have h1 : 0 ≤ (1 - u / εmax) * u :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hεmax).mpr (by linarith))) hu0
    nlinarith [sq_nonneg (G * Gᵀ).lambdaMin]
  have ha1_le : (1 / 2 : ℝ) * (G * Gᵀ).lambdaMin ^ 2 * (1 - u / εmax) * u ≤
      (1 / 2 : ℝ) * (G * Gᵀ).lambdaMin ^ 2 * (1 - v / εmax) * v := by
    nlinarith [sq_nonneg (G * Gᵀ).lambdaMin]
  have hc2 : 0 ≤ (G * Gᵀ).lambdaMin / (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax)) := by
    positivity
  have ha2_u : 0 ≤ u * (G * Gᵀ).lambdaMin /
      (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax)) := by positivity
  have ha2_le : u * (G * Gᵀ).lambdaMin /
      (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax)) ≤
      v * (G * Gᵀ).lambdaMin / (εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax)) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right huv hc2
  exact add_le_add (antitoneOn_gramDelta0 G hanti ha1_u (ha1_u.trans ha1_le) ha1_le)
    (antitoneOn_gramDeltaM G hanti ha2_u (ha2_u.trans ha2_le) ha2_le)

/-- Invertibility of `G * Gᵀ` implies strict positive definiteness. -/
theorem posDef_mul_transpose_self_of_isUnit {d T : Type*} [Fintype d] [DecidableEq d]
    [Fintype T] {G : Matrix d T ℝ} (hUnit : IsUnit (G * Gᵀ)) : (G * Gᵀ).PosDef := by
  have hpsd := posSemidef_mul_transpose_self G
  have hH := hpsd.isHermitian
  have hdet : IsUnit (G * Gᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ (hpsd.eigenvalues_nonneg i).lt_of_ne' fun h0 ↦ ?_
  let u := (hH.eigenvectorBasis i).ofLp
  have hu_norm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hu_eig : (G * Gᵀ) *ᵥ u = 0 := by simpa [u, h0] using hH.mulVec_eigenvectorBasis i
  have hu0 : u = 0 := by
    calc u = ((G * Gᵀ)⁻¹ * (G * Gᵀ)) *ᵥ u := by rw [(G * Gᵀ).nonsing_inv_mul hdet, one_mulVec]
      _ = (G * Gᵀ)⁻¹ *ᵥ ((G * Gᵀ) *ᵥ u) := (mulVec_mulVec u _ _).symm
      _ = 0 := by rw [hu_eig, mulVec_zero]
  simp [WithLp.ofLp_injective 2 hu0] at hu_norm

/-- Positivity of `lambdaMin` and `lambdaMax` for a nonsingular Gram matrix `G * Gᵀ`. -/
theorem gram_posDef_and_eigen_pos {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    [Nonempty d] {G : Matrix d T ℝ} (hUnit : IsUnit (G * Gᵀ)) :
    (G * Gᵀ).PosDef ∧ 0 < (G * Gᵀ).lambdaMin ∧ 0 < (G * Gᵀ).lambdaMax := by
  have hPD : (G * Gᵀ).PosDef := posDef_mul_transpose_self_of_isUnit hUnit
  have hmin : 0 < (G * Gᵀ).lambdaMin := posDef_lambdaMin_pos hPD
  have hmax : 0 < (G * Gᵀ).lambdaMax :=
    hmin.trans_le (isSymm_mul_transpose_self G).lambdaMin_le_lambdaMax
  exact ⟨hPD, hmin, hmax⟩

private lemma inner_toLp_mulVec_eq_dotProduct {d : Type*} [Fintype d]
    (A : Matrix d d ℝ) (v : EuclideanSpace ℝ d) :
    inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma inner_posSemidef_nonneg {d : Type*} [Fintype d] {A : Matrix d d ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ d) : 0 ≤ inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) := by
  rw [inner_toLp_mulVec_eq_dotProduct]
  simpa only [RCLike.re_to_real] using hA.re_dotProduct_nonneg v.ofLp

private lemma lambdaMin_le_inner_of_norm_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsSymm) {v : EuclideanSpace ℝ d} (hv : ‖v‖ = 1) :
    A.lambdaMin ≤ inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) := by
  have hle : A.lambdaMin • (1 : Matrix d d ℝ) ≤ A :=
    (hA.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h0 := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, hv] at h0
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using h0
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v.ofLp
  simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hdot, mul_one, sub_nonneg] at hq
  rwa [inner_toLp_mulVec_eq_dotProduct]

/-- **Index-polymorphic Gram-pseudoinverse concentration bound** (reusable across Lemma 6 for
Stage-1 nominal regressors `Z` and Lemma 9 for Stage-2 second-moment regressors `D`). -/
theorem gram_pinv_sub_inv_prob_le {Ω d T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype d] [DecidableEq d] [Fintype T] [DecidableEq T]
    {G : Matrix d T ℝ} {Ghat : Ω → Matrix d T ℝ} {δG : ℝ → ℝ}
    (hUnit : IsUnit (G * Gᵀ)) (hδG_nonneg : ∀ u, 0 ≤ δG u)
    (hTail : ∀ u > 0, μ.real {ω | u ≤ ‖Ghat ω - G‖} ≤ δG u)
    {ε εmax : ℝ} (hε : 0 < ε) (hεmax : ε < εmax) :
    μ.real {ω | ε ≤ ‖(Ghat ω * (Ghat ω)ᵀ).pinv - (G * Gᵀ)⁻¹‖} ≤
      gramDeltaInv G δG ε εmax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    set M := G * Gᵀ
    set Mhat := fun ω ↦ Ghat ω * (Ghat ω)ᵀ
    obtain ⟨hPD, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnit
    set lamMin := M.lambdaMin
    set lamMax := M.lambdaMax
    have hlamMax_norm : lamMax = ‖M‖ := (posSemidef_mul_transpose_self G).lambdaMax_eq_norm
    have hlamMax_sq : lamMax = ‖G‖ ^ 2 := hlamMax_norm.trans (l2_opNorm_mul_transpose_self G)
    have hsqrt_lamMax : Real.sqrt lamMax = ‖G‖ := by rw [hlamMax_sq, Real.sqrt_sq (norm_nonneg G)]
    have hεmax_pos : 0 < εmax := hε.trans hεmax
    have hgram_prob (u : ℝ) (hu : 0 < u) :
        μ.real {ω | u ≤ ‖Mhat ω - M‖} ≤ gramDelta0 G δG u := by
      have hsub : {ω | u ≤ ‖Mhat ω - M‖} ⊆
          {ω | Real.sqrt (lamMax + u) - Real.sqrt lamMax ≤ ‖Ghat ω - G‖} := fun ω hω ↦ by
        have h1 := hω.trans (l2_opNorm_self_mul_transpose_sub_le G (Ghat ω))
        have h2 : lamMax + u ≤ (‖Ghat ω - G‖ + ‖G‖) ^ 2 := by rw [hlamMax_sq]; nlinarith
        have h3 : Real.sqrt (lamMax + u) ≤ ‖Ghat ω - G‖ + ‖G‖ := by
          simpa only [Real.sqrt_sq (by positivity : 0 ≤ ‖Ghat ω - G‖ + ‖G‖)] using
            Real.sqrt_le_sqrt h2
        change _ ≤ ‖Ghat ω - G‖; rw [hsqrt_lamMax]; linarith
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans
        (hTail _ (sub_pos.mpr (Real.sqrt_lt_sqrt hlamMax_pos.le (by linarith))))
    have hmax_prob (u : ℝ) (hu : 0 < u) :
        μ.real {ω | 2 * (lamMax + u) ≤ ‖Mhat ω‖} ≤ 9 ^ Fintype.card d * gramDelta0 G δG u := by
      obtain ⟨N₁, hN₁_sph, hN₁_cov, hN₁_card⟩ :=
        exists_finset_unitSphere_net (d := d) (γ := 1 / 4) (by norm_num)
      have hcard₁ : (N₁.card : ℝ) ≤ 9 ^ Fintype.card d := hN₁_card.trans_eq (by norm_num)
      have hquad_sub (v : EuclideanSpace ℝ d) (hv : ‖v‖ = 1) :
          {ω | lamMax + u ≤ inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp))} ⊆
            {ω | u ≤ ‖Mhat ω - M‖} := fun ω hω ↦ by
        change lamMax + u ≤ _ at hω
        have hvM : inner ℝ v (toLp 2 (M *ᵥ v.ofLp)) ≤ lamMax := by
          have := abs_inner_mulVec_self_le M v
          rw [hv, one_pow, mul_one, ← hlamMax_norm] at this; exact (le_abs_self _).trans this
        have hlin : inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) - inner ℝ v (toLp 2 (M *ᵥ v.ofLp)) =
            inner ℝ v (toLp 2 ((Mhat ω - M) *ᵥ v.ofLp)) := by
          rw [← inner_sub_right]; congr 1; apply WithLp.ofLp_injective 2; simp [sub_mulVec]
        have hdiff : inner ℝ v (toLp 2 ((Mhat ω - M) *ᵥ v.ofLp)) ≤ ‖Mhat ω - M‖ := by
          have := abs_inner_mulVec_self_le (Mhat ω - M) v
          rw [hv, one_pow, mul_one] at this; exact (le_abs_self _).trans this
        change u ≤ ‖Mhat ω - M‖; linarith
      have hnet_sub : {ω | 2 * (lamMax + u) ≤ ‖Mhat ω‖} ⊆
          ⋃ v ∈ N₁, {ω | lamMax + u ≤ inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp))} := fun ω hω ↦ by
        obtain ⟨v, hvN, hv_ge⟩ := exists_mem_unitSphere_net_ge_of_le_l2_opNorm
          (isSymm_mul_transpose_self (Ghat ω)) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
          hN₁_sph hN₁_cov hω
        rw [abs_of_nonneg (inner_posSemidef_nonneg (posSemidef_mul_transpose_self (Ghat ω)) v)]
          at hv_ge
        change _ ≤ inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) at hv_ge
        rw [show (1 - 2 * (1 / 4 : ℝ)) * (2 * (lamMax + u)) = lamMax + u by ring] at hv_ge
        exact Set.mem_iUnion₂.mpr ⟨v, hvN, hv_ge⟩
      calc μ.real {ω | 2 * (lamMax + u) ≤ ‖Mhat ω‖}
          ≤ ∑ v ∈ N₁, μ.real {ω | lamMax + u ≤ inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp))} :=
            (measureReal_mono hnet_sub (measure_ne_top μ _)).trans
              (measureReal_biUnion_finset_le N₁ _)
        _ ≤ ∑ _v ∈ N₁, gramDelta0 G δG u := Finset.sum_le_sum fun v hvN ↦
            (measureReal_mono (hquad_sub v (hN₁_sph v hvN)) (measure_ne_top μ _)).trans
              (hgram_prob u hu)
        _ ≤ 9 ^ Fintype.card d * gramDelta0 G δG u := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard₁ (gramDelta0_nonneg G hδG_nonneg u)
    set τ : ℝ := ε / εmax
    have h1subτ : 0 < 1 - τ := sub_pos.mpr ((div_lt_one hεmax_pos).mpr hεmax)
    set u₁ : ℝ := (1 / 2 : ℝ) * lamMin ^ 2 * (1 - τ) * ε
    set u₂ : ℝ := ε * lamMin / (εmax * (2 + lamMin / lamMax))
    have hu₁_pos : 0 < u₁ := by positivity
    have hu₂_pos : 0 < u₂ := by positivity
    set γ₂ : ℝ := lamMin / (8 * lamMax)
    obtain ⟨N₂, hN₂_sph, hN₂_cov, hN₂_card⟩ :=
      exists_finset_unitSphere_net (d := d) (show 0 < γ₂ by positivity)
    have hcard₂ : (N₂.card : ℝ) ≤ (16 * lamMax / lamMin + 1) ^ Fintype.card d := by
      refine hN₂_card.trans_eq ?_; congr 1; simp only [γ₂]
      field_simp [hlamMin_pos.ne', hlamMax_pos.ne']; ring
    have hlow_sub (v : EuclideanSpace ℝ d) (hv : ‖v‖ = 1) :
        {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂} ⊆
          {ω | u₂ ≤ ‖Mhat ω - M‖} := fun ω hω ↦ by
      change inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂ at hω
      have hvM := lambdaMin_le_inner_of_norm_eq_one (isSymm_mul_transpose_self G) hv
      have hlin : inner ℝ v (toLp 2 (M *ᵥ v.ofLp)) - inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) =
          inner ℝ v (toLp 2 ((M - Mhat ω) *ᵥ v.ofLp)) := by
        rw [← inner_sub_right]; congr 1; apply WithLp.ofLp_injective 2; simp [sub_mulVec]
      have hdiff : inner ℝ v (toLp 2 ((M - Mhat ω) *ᵥ v.ofLp)) ≤ ‖Mhat ω - M‖ := by
        have := abs_inner_mulVec_self_le (M - Mhat ω) v
        rw [hv, one_pow, mul_one, norm_sub_rev M (Mhat ω)] at this
        exact (le_abs_self _).trans this
      change u₂ ≤ ‖Mhat ω - M‖; linarith
    have hthr_eq : (1 / 2 : ℝ) * lamMin - (1 + lamMin / (2 * lamMax)) * u₂ =
        ((1 - τ) / 2) * lamMin := by
      simp only [u₂, τ]
      have hden : 2 * lamMax + lamMin ≠ 0 := by positivity
      field_simp [hεmax_pos.ne', hlamMax_pos.ne', hden]
    have hsub_main : {ω | ε ≤ ‖(Mhat ω).pinv - M⁻¹‖} ⊆ {ω | u₁ ≤ ‖Mhat ω - M‖} ∪
        ({ω | 2 * (lamMax + u₂) ≤ ‖Mhat ω‖} ∪
          ⋃ v ∈ N₂, {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂}) := by
      intro ω hω; change ε ≤ _ at hω
      by_cases hlam : ((1 - τ) / 2) * lamMin ≤ (Mhat ω).lambdaMin
      · refine Or.inl ?_
        have hMhat_lam_pos : 0 < (Mhat ω).lambdaMin :=
          (by positivity : 0 < ((1 - τ) / 2) * lamMin).trans_le hlam
        have hMhat_pd : (Mhat ω).PosDef :=
          isSymm_posDef_of_lambdaMin_pos (isSymm_mul_transpose_self (Ghat ω)) hMhat_lam_pos
        rw [Matrix.IsUnit.pinv_eq_inv hMhat_pd.isUnit] at hω
        have hinv := hω.trans (l2_opNorm_inv_sub_inv_le hMhat_pd.isUnit hUnit)
        rw [l2_opNorm_inv_eq_inv_lambdaMin hMhat_pd, l2_opNorm_inv_eq_inv_lambdaMin hPD,
          norm_sub_rev M (Mhat ω)] at hinv
        have hprod_le : ε * ((Mhat ω).lambdaMin * lamMin) ≤ ‖Mhat ω - M‖ := by
          refine (mul_le_mul_of_nonneg_right hinv
            (by positivity : 0 ≤ (Mhat ω).lambdaMin * lamMin)).trans_eq ?_
          have hM_pos : 0 < (G * Gᵀ).lambdaMin := hlamMin_pos
          simp only [lamMin, M]; field_simp [hMhat_lam_pos.ne', hM_pos.ne']
        have hu₁_le : u₁ ≤ ε * ((Mhat ω).lambdaMin * lamMin) := by
          rw [show u₁ = ε * ((((1 - τ) / 2) * lamMin) * lamMin) by simp only [u₁]; ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlam hlamMin_pos.le) hε.le
        exact hu₁_le.trans hprod_le
      · refine Or.inr ?_
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
          not_le, not_lt] at hnot
        have hge := lambdaMin_ge_of_unitSphere_net (isSymm_mul_transpose_self (Ghat ω))
          hN₂_sph hN₂_cov hnot.2
        have hmul : 2 * γ₂ * ‖Mhat ω‖ < 2 * γ₂ * (2 * (lamMax + u₂)) :=
          mul_lt_mul_of_pos_left hnot.1 (by positivity)
        have hident : (lamMin - u₂) - 2 * γ₂ * (2 * (lamMax + u₂)) =
            (1 / 2 : ℝ) * lamMin - (1 + lamMin / (2 * lamMax)) * u₂ := by
          simp only [γ₂]; field_simp [hlamMax_pos.ne']; ring
        linarith [hthr_eq]
    have hu2 : μ.real (⋃ v ∈ N₂,
        {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂}) ≤
        (16 * lamMax / lamMin + 1) ^ Fintype.card d * gramDelta0 G δG u₂ := by
      calc μ.real (⋃ v ∈ N₂, {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂})
          ≤ ∑ v ∈ N₂, μ.real {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂} :=
            measureReal_biUnion_finset_le N₂ _
        _ ≤ ∑ _v ∈ N₂, gramDelta0 G δG u₂ := Finset.sum_le_sum fun v hvN ↦
            (measureReal_mono (hlow_sub v (hN₂_sph v hvN)) (measure_ne_top μ _)).trans
              (hgram_prob u₂ hu₂_pos)
        _ ≤ (16 * lamMax / lamMin + 1) ^ Fintype.card d * gramDelta0 G δG u₂ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard₂ (gramDelta0_nonneg G hδG_nonneg u₂)
    calc μ.real {ω | ε ≤ ‖(Mhat ω).pinv - M⁻¹‖}
        ≤ μ.real {ω | u₁ ≤ ‖Mhat ω - M‖} + (μ.real {ω | 2 * (lamMax + u₂) ≤ ‖Mhat ω‖} +
            μ.real (⋃ v ∈ N₂, {ω | inner ℝ v (toLp 2 (Mhat ω *ᵥ v.ofLp)) < lamMin - u₂})) :=
          (measureReal_mono hsub_main (measure_ne_top μ _)).trans <|
            (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ gramDelta0 G δG u₁ + (9 ^ Fintype.card d * gramDelta0 G δG u₂ +
            (16 * lamMax / lamMin + 1) ^ Fintype.card d * gramDelta0 G δG u₂) :=
          add_le_add (hgram_prob u₁ hu₁_pos) (add_le_add (hmax_prob u₂ hu₂_pos) hu2)
      _ = gramDeltaInv G δG ε εmax := by
          rw [gramDeltaInv_def, gramDeltaM_def, gramCovFactor_def, add_mul]
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hset : {ω | ε ≤ ‖(Ghat ω * (Ghat ω)ᵀ).pinv - (G * Gᵀ)⁻¹‖} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω; change ε ≤ _ at hω
      rw [Subsingleton.elim ((Ghat ω * (Ghat ω)ᵀ).pinv - (G * Gᵀ)⁻¹) 0, norm_zero] at hω
      linarith
    rw [hset, measureReal_empty]
    exact gramDeltaInv_nonneg G hδG_nonneg ε εmax

/-- Index-polymorphic auto-Gram error radius `r² + 2 √λ_max(G Gᵀ) r`. -/
def gramEps0 {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (r : ℝ) : ℝ :=
  r ^ 2 + 2 * Real.sqrt (G * Gᵀ).lambdaMax * r

/-- Definitional unfolding of `gramEps0`. -/
theorem gramEps0_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (r : ℝ) :
    gramEps0 G r = r ^ 2 + 2 * Real.sqrt (G * Gᵀ).lambdaMax * r := by rfl

/-- First Gram-pseudoinverse error radius component `ε₁`. -/
def gramEps1 {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax v₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * εmax *
    (1 - Real.sqrt (1 - 8 * v₀ / (εmax * (G * Gᵀ).lambdaMin ^ 2)))

/-- Definitional unfolding of `gramEps1`. -/
theorem gramEps1_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax v₀ : ℝ) : gramEps1 G εmax v₀ =
      (1 / 2 : ℝ) * εmax * (1 - Real.sqrt (1 - 8 * v₀ / (εmax * (G * Gᵀ).lambdaMin ^ 2))) := by
  rfl

/-- Second Gram-pseudoinverse error radius component `ε₂`. -/
def gramEps2 {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax vM : ℝ) : ℝ :=
  εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax) / (G * Gᵀ).lambdaMin * vM

/-- Definitional unfolding of `gramEps2`. -/
theorem gramEps2_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax vM : ℝ) : gramEps2 G εmax vM =
      εmax * (2 + (G * Gᵀ).lambdaMin / (G * Gᵀ).lambdaMax) / (G * Gᵀ).lambdaMin * vM := by rfl

/-- Combined Gram-pseudoinverse error radius `max ε₁ ε₂`. -/
def gramEpsInv {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax v₀ vM : ℝ) : ℝ :=
  max (gramEps1 G εmax v₀) (gramEps2 G εmax vM)

/-- Definitional unfolding of `gramEpsInv`. -/
theorem gramEpsInv_def {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) (εmax v₀ vM : ℝ) :
    gramEpsInv G εmax v₀ vM = max (gramEps1 G εmax v₀) (gramEps2 G εmax vM) := by rfl

/-- Exact inversion of `gramDelta0` via `gramEps0`. -/
theorem gramDelta0_gramEps0_eq {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    (G : Matrix d T ℝ) {δG : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    gramDelta0 G δG (gramEps0 G r) = δG r ∧ 0 < gramEps0 G r := by
  set a : ℝ := Real.sqrt (G * Gᵀ).lambdaMax
  have ha_sq : a ^ 2 = (G * Gᵀ).lambdaMax :=
    Real.sq_sqrt (posSemidef_mul_transpose_self G).lambdaMax_nonneg
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have he0_pos : 0 < gramEps0 G r := by rw [gramEps0_def]; positivity
  have harg : Real.sqrt ((G * Gᵀ).lambdaMax + gramEps0 G r) - a = r := by
    rw [show (G * Gᵀ).lambdaMax + gramEps0 G r = (r + a) ^ 2 by
      rw [← ha_sq, gramEps0_def]; ring, Real.sqrt_sq (by positivity)]; ring
  exact ⟨by rw [gramDelta0_def]; exact congrArg δG harg, he0_pos⟩

/-- Reusable Gram-pseudoinverse inversion inequality `gramDeltaInv G δG (gramEpsInv ...) εmax ≤ δ`.
-/
theorem gramDeltaInv_gramEpsInv_le {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    [Nonempty d] {G : Matrix d T ℝ} {δG : ℝ → ℝ} {εmax v₀ vM δ : ℝ}
    (hUnit : IsUnit (G * Gᵀ)) (hanti : AntitoneOn δG (Set.Ici 0)) (hεmax : 0 < εmax)
    (hv0_pos : 0 < v₀) (hvM_pos : 0 < vM)
    (hd0_le : gramDelta0 G δG v₀ ≤ δ / 2) (hdM_le : gramDeltaM G δG vM ≤ δ / 2)
    (he0 : 8 * v₀ ≤ εmax * (G * Gᵀ).lambdaMin ^ 2)
    (heZZ : gramEpsInv G εmax v₀ vM ≤ εmax / 2) :
    gramDeltaInv G δG (gramEpsInv G εmax v₀ vM) εmax ≤ δ ∧ 0 < gramEpsInv G εmax v₀ vM := by
  obtain ⟨_, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnit
  set lamMin := (G * Gᵀ).lambdaMin
  set lamMax := (G * Gᵀ).lambdaMax
  set r : ℝ := 8 * v₀ / (εmax * lamMin ^ 2)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := (div_le_one (by positivity)).mpr he0
  set s : ℝ := Real.sqrt (1 - r)
  have hs_sq : s ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr_le)
  have hs_lt1 : s < 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (sub_nonneg.mpr hr_le) (by linarith [hr_pos] : 1 - r < 1)
  set eZ1 := gramEps1 G εmax v₀
  set eZ2 := gramEps2 G εmax vM
  set eZZ := gramEpsInv G εmax v₀ vM
  have heZ1_eq : eZ1 = (1 / 2 : ℝ) * εmax * (1 - s) := by simp [eZ1, gramEps1_def, s, r, lamMin]
  have heZ2_eq : eZ2 = εmax * (2 + lamMin / lamMax) / lamMin * vM := by
    simp [eZ2, gramEps2_def, lamMin, lamMax]
  have heZ1_pos : 0 < eZ1 := by rw [heZ1_eq]; exact mul_pos (by positivity) (sub_pos.mpr hs_lt1)
  have heZ1_le : eZ1 ≤ eZZ := le_max_left eZ1 eZ2
  have heZ2_le : eZ2 ≤ eZZ := le_max_right eZ1 eZ2
  have heZZ_pos : 0 < eZZ := heZ1_pos.trans_le heZ1_le
  have heZ1_arg : (1 / 2 : ℝ) * lamMin ^ 2 * (1 - eZ1 / εmax) * eZ1 = v₀ := by
    have h1 : 1 - eZ1 / εmax = (1 / 2 : ℝ) * (1 + s) := by
      rw [heZ1_eq]; field_simp [hεmax.ne']; ring
    calc (1 / 2 : ℝ) * lamMin ^ 2 * (1 - eZ1 / εmax) * eZ1
        = (1 / 8 : ℝ) * εmax * lamMin ^ 2 * (1 - s ^ 2) := by rw [h1, heZ1_eq]; ring
      _ = v₀ := by rw [hs_sq]; simp only [r]; field_simp [hεmax.ne', hlamMin_pos.ne']; ring
  have heZ2_arg : eZ2 * lamMin / (εmax * (2 + lamMin / lamMax)) = vM := by
    rw [heZ2_eq]; have hden : 2 + lamMin / lamMax ≠ 0 := by positivity
    field_simp [hεmax.ne', hlamMin_pos.ne', hden]
  have h1le : (1 - eZ1 / εmax) * eZ1 ≤ (1 - eZZ / εmax) * eZZ := by
    have hdiff : (1 - eZZ / εmax) * eZZ - (1 - eZ1 / εmax) * eZ1 =
        (eZZ - eZ1) * (1 - (eZ1 + eZZ) / εmax) := by field_simp [hεmax.ne']; ring
    have hsum : 0 ≤ 1 - (eZ1 + eZZ) / εmax :=
      sub_nonneg.mpr ((div_le_one hεmax).mpr (by linarith [heZ1_le, heZZ]))
    linarith [mul_nonneg (sub_nonneg.mpr heZ1_le) hsum, hdiff]
  have harg1_le : v₀ ≤ (1 / 2 : ℝ) * lamMin ^ 2 * (1 - eZZ / εmax) * eZZ := by
    rw [← heZ1_arg]; nlinarith [sq_nonneg lamMin]
  have harg2_le : vM ≤ eZZ * lamMin / (εmax * (2 + lamMin / lamMax)) := by
    rw [← heZ2_arg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heZ2_le hlamMin_pos.le)
      (by positivity)
  have ht1 : gramDelta0 G δG ((1 / 2 : ℝ) * lamMin ^ 2 * (1 - eZZ / εmax) * eZZ) ≤ δ / 2 :=
    (antitoneOn_gramDelta0 G hanti hv0_pos.le (hv0_pos.le.trans harg1_le) harg1_le).trans hd0_le
  have ht2 : gramDeltaM G δG (eZZ * lamMin / (εmax * (2 + lamMin / lamMax))) ≤ δ / 2 :=
    (antitoneOn_gramDeltaM G hanti hvM_pos.le (hvM_pos.le.trans harg2_le) harg2_le).trans hdM_le
  refine ⟨?_, heZZ_pos⟩
  rw [gramDeltaInv_def]; linarith

/-- Linear upper bound on `gramEpsInv G 1 v₀ vM` when `v₀, vM ≤ k0 * u`. -/
theorem gramEpsInv_le_of_upper {d T : Type*} [Fintype d] [DecidableEq d] [Fintype T]
    [Nonempty d] {G : Matrix d T ℝ} (hUnit : IsUnit (G * Gᵀ)) {v₀ vM k0 u : ℝ}
    (hu0 : 0 ≤ u) (hv0_nn : 0 ≤ v₀) (hv0_le : v₀ ≤ k0 * u) (hvM_nn : 0 ≤ vM) (hvM_le : vM ≤ k0 * u)
    (hu_e0 : 8 * k0 * u ≤ (G * Gᵀ).lambdaMin ^ 2) :
    let lamMin := (G * Gᵀ).lambdaMin
    let lamMax := (G * Gᵀ).lambdaMax
    let kGG := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
    8 * v₀ ≤ 1 * lamMin ^ 2 ∧ 0 ≤ gramEpsInv G 1 v₀ vM ∧ gramEpsInv G 1 v₀ vM ≤ kGG * u := by
  obtain ⟨_, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnit
  set lamMin := (G * Gᵀ).lambdaMin
  set lamMax := (G * Gᵀ).lambdaMax
  set kGG : ℝ := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
  have he0_cond : 8 * v₀ ≤ 1 * lamMin ^ 2 := by nlinarith
  have he1_le : gramEps1 G 1 v₀ ≤ kGG * u := by
    set r : ℝ := 8 * v₀ / (1 * lamMin ^ 2)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr he0_cond
    have hsqrt : 1 - r ≤ Real.sqrt (1 - r) := by
      simpa only [Real.sqrt_sq (by linarith : 0 ≤ 1 - r)] using
        Real.sqrt_le_sqrt (by nlinarith : (1 - r) ^ 2 ≤ 1 - r)
    have hle_r : gramEps1 G 1 v₀ ≤ 4 * v₀ / lamMin ^ 2 := by
      rw [gramEps1_def]; change (1 / 2 : ℝ) * 1 * (1 - Real.sqrt (1 - r)) ≤ _
      have : (1 / 2 : ℝ) * r = 4 * v₀ / lamMin ^ 2 := by simp only [r]; ring
      linarith
    have hk : 4 * v₀ / lamMin ^ 2 ≤ (4 * k0 / lamMin ^ 2) * u := by
      calc 4 * v₀ / lamMin ^ 2 ≤ 4 * (k0 * u) / lamMin ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (4 * k0 / lamMin ^ 2) * u := by ring
    exact (hle_r.trans hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0)
  have he2_nn : 0 ≤ gramEps2 G 1 vM := by rw [gramEps2_def]; positivity
  have he2_le : gramEps2 G 1 vM ≤ kGG * u := by
    rw [gramEps2_def, one_mul]
    calc (2 + lamMin / lamMax) / lamMin * vM
        ≤ (2 + lamMin / lamMax) / lamMin * (k0 * u) :=
          mul_le_mul_of_nonneg_left hvM_le (by positivity)
      _ = ((2 + lamMin / lamMax) / lamMin * k0) * u := by ring
      _ ≤ kGG * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu0
  exact ⟨he0_cond, he2_nn.trans (le_max_right _ _), max_le he1_le he2_le⟩

/-! ### 3. Index-Polymorphic Least-Squares Concentration and Horizon/Measure Helpers -/

/-- Localized three-term least-squares concentration handling the degenerate `Y = 0` case cleanly.
-/
theorem leastSquares_est_sub_prob_le_of_cases {Ω p d T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype p] [DecidableEq p] [Fintype d] [DecidableEq d]
    [Nonempty d] [Fintype T] {Y : Matrix p T ℝ} {Z : Matrix d T ℝ} {Θ : Matrix p d ℝ}
    {Yhat : Ω → Matrix p T ℝ} {Zhat : Ω → Matrix d T ℝ} {δYZ : ℝ → ℝ} {δZZ : ℝ → ℝ → ℝ}
    (hYZ : Y = Θ * Z) (hUnit : IsUnit (Z * Zᵀ))
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε) (hε_sq : ε < 3 * εmax ^ 2)
    (hε_L : Y ≠ 0 → ε < 3 * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))
    (hTailYZ : ∀ u, 0 < u →
      u ≤ max ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) (Real.sqrt (ε / 3)) →
      μ.real {ω | u ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖} ≤ δYZ u)
    (hTailZZ : ∀ u, 0 < u → u < εmax →
      μ.real {ω | u ≤ ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} ≤ δZZ u εmax) :
    μ.real {ω | ε ≤ ‖Yhat ω * (Zhat ω)ᵀ * (Zhat ω * (Zhat ω)ᵀ).pinv - Θ‖} ≤
      δYZ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) + δYZ (Real.sqrt (ε / 3)) +
        (if Y = 0 then 0
          else δZZ (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax) +
        δZZ (Real.sqrt (ε / 3)) εmax := by
  classical
  set L : ℝ := Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)
  obtain ⟨hPD, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnit
  have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
    (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
  have hZ_max : (Z * Zᵀ).lambdaMax = ‖Z‖ ^ 2 :=
    (posSemidef_mul_transpose_self Z).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Z)
  have hL_eq : L = ‖Y‖ * ‖Z‖ := by
    simp only [L, hY_max, hZ_max, ← mul_pow]; exact Real.sqrt_sq (by positivity)
  let term₁ : Ω → Matrix p d ℝ := fun ω ↦ (Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ) * (Z * Zᵀ)⁻¹
  let term₂ : Ω → Matrix p d ℝ := fun ω ↦ Y * Zᵀ * ((Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹)
  let term₃ : Ω → Matrix p d ℝ :=
    fun ω ↦ (Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ) * ((Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹)
  have hsub3 : {ω | ε ≤ ‖Yhat ω * (Zhat ω)ᵀ * (Zhat ω * (Zhat ω)ᵀ).pinv - Θ‖} ⊆
      ({ω | ε / 3 ≤ ‖term₁ ω‖} ∪ {ω | ε / 3 ≤ ‖term₂ ω‖}) ∪ {ω | ε / 3 ≤ ‖term₃ ω‖} := by
    intro ω hω; change ε ≤ _ at hω
    rw [leastSquares_error_three_term_decomp hYZ hUnit ((Zhat ω * (Zhat ω)ᵀ).pinv)] at hω
    have htri : ‖term₁ ω + term₂ ω + term₃ ω‖ ≤ ‖term₁ ω‖ + ‖term₂ ω‖ + ‖term₃ ω‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hnot.1.1, hnot.1.2, hnot.2]
  have hterm1 : μ.real {ω | ε / 3 ≤ ‖term₁ ω‖} ≤
      δYZ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) := by
    have hsub1 : {ω | ε / 3 ≤ ‖term₁ ω‖} ⊆
        {ω | (1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖} := fun ω hω ↦ by
      have h1 := hω.trans (l2_opNorm_mul_le _ _)
      rw [l2_opNorm_inv_eq_inv_lambdaMin hPD] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 hlamMin_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hlamMin_pos.ne', mul_one] at hmul
      change (1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε ≤ _; linarith
    exact (measureReal_mono hsub1 (measure_ne_top μ _)).trans
      (hTailYZ _ (by positivity) (le_max_left _ _))
  have hterm2 : μ.real {ω | ε / 3 ≤ ‖term₂ ω‖} ≤
      (if Y = 0 then 0 else δZZ (ε / (3 * L)) εmax) := by
    by_cases hY0 : Y = 0
    · simp only [hY0, ↓reduceIte]
      rw [show {ω | ε / 3 ≤ ‖term₂ ω‖} = ∅ by
        ext ω; simp [term₂, hY0, show ¬ (ε / 3 ≤ 0) by linarith], measureReal_empty]
    · simp only [hY0, ↓reduceIte]
      have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
      have hZ_pos : 0 < ‖Z‖ := by nlinarith [norm_nonneg Z]
      have hL_pos : 0 < L := by rw [hL_eq]; positivity
      have hsub2 : {ω | ε / 3 ≤ ‖term₂ ω‖} ⊆
          {ω | ε / (3 * L) ≤ ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} := fun ω hω ↦ by
        have hYZ_norm : ‖Y * Zᵀ‖ ≤ L :=
          (l2_opNorm_mul_le Y Zᵀ).trans_eq (by rw [l2_opNorm_transpose, hL_eq])
        have h1 : ε / 3 ≤ L * ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖ :=
          (hω.trans (l2_opNorm_mul_le _ _)).trans
            (mul_le_mul_of_nonneg_right hYZ_norm (norm_nonneg _))
        change ε / (3 * L) ≤ _; rw [div_le_iff₀ (by positivity : 0 < 3 * L)]; linarith
      have hu3_lt : ε / (3 * L) < εmax := by
        rw [div_lt_iff₀ (by positivity : 0 < 3 * L)]; linarith [hε_L hY0]
      exact (measureReal_mono hsub2 (measure_ne_top μ _)).trans (hTailZZ _ (by positivity) hu3_lt)
  have hterm3 : μ.real {ω | ε / 3 ≤ ‖term₃ ω‖} ≤
      δYZ (Real.sqrt (ε / 3)) + δZZ (Real.sqrt (ε / 3)) εmax := by
    have hsub_mul : {ω | ε / 3 ≤ ‖term₃ ω‖} ⊆
        {ω | ε / 3 ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖ *
          ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} := fun _ hω ↦ hω.trans (l2_opNorm_mul_le _ _)
    have hsqrt_pos : 0 < Real.sqrt (ε / 3) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_lt : Real.sqrt (ε / 3) < εmax := by
      simpa only [Real.sqrt_sq hεmax.le] using
        Real.sqrt_lt_sqrt (by positivity) (by linarith : ε / 3 < εmax ^ 2)
    calc μ.real {ω | ε / 3 ≤ ‖term₃ ω‖}
        ≤ μ.real {ω | Real.sqrt (ε / 3) ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖} +
            μ.real {ω | Real.sqrt (ε / 3) ≤ ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} :=
          (measureReal_mono hsub_mul (measure_ne_top μ _)).trans <|
            measureReal_mul_ge_le_sqrt μ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
              (by positivity)
      _ ≤ δYZ (Real.sqrt (ε / 3)) + δZZ (Real.sqrt (ε / 3)) εmax :=
          add_le_add (hTailYZ _ hsqrt_pos (le_max_right _ _)) (hTailZZ _ hsqrt_pos hsqrt_lt)
  have hunion := (measureReal_mono hsub3 (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

/-- Localized index-polymorphic three-term least-squares concentration bound requiring `hTailYZ`
only up to `max ((1 / 3) * (Z * Zᵀ).lambdaMin * ε) (Real.sqrt (ε / 3))` and `hTailZZ` only at the
fixed `εmax`. -/
theorem leastSquares_est_sub_prob_le_local {Ω p d T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype p] [DecidableEq p] [Fintype d] [DecidableEq d] [Fintype T]
    {Y : Matrix p T ℝ} {Z : Matrix d T ℝ} {Θ : Matrix p d ℝ}
    {Yhat : Ω → Matrix p T ℝ} {Zhat : Ω → Matrix d T ℝ} {δYZ : ℝ → ℝ} {δZZ : ℝ → ℝ → ℝ}
    (hYZ : Y = Θ * Z) (hUnit : IsUnit (Z * Zᵀ))
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < 3 * εmax * min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) εmax)
    (hTailYZ : ∀ u, 0 < u →
      u ≤ max ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) (Real.sqrt (ε / 3)) →
      μ.real {ω | u ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖} ≤ δYZ u)
    (hTailZZ : ∀ u, 0 < u → u < εmax →
      μ.real {ω | u ≤ ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} ≤ δZZ u εmax) :
    μ.real {ω | ε ≤ ‖Yhat ω * (Zhat ω)ᵀ * (Zhat ω * (Zhat ω)ᵀ).pinv - Θ‖} ≤
      δYZ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) + δYZ (Real.sqrt (ε / 3)) +
        δZZ (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax +
        δZZ (Real.sqrt (ε / 3)) εmax := by
  set L : ℝ := Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)
  have hmin_pos : 0 < min L εmax := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3 * εmax) hle]
  have hL_pos : 0 < L := (lt_min_iff.mp hmin_pos).1
  have hd : Nonempty d := by
    by_contra hnot
    have : IsEmpty d := not_nonempty_iff.mp hnot
    simp [L, Matrix.lambdaMax_empty] at hL_pos
  have : Nonempty d := hd
  have hY_ne : Y ≠ 0 := by rintro rfl; simp [L] at hL_pos
  have h := leastSquares_est_sub_prob_le_of_cases hYZ hUnit hεmax hε
    (by nlinarith [min_le_right L εmax]) (fun _ ↦ by nlinarith [min_le_left L εmax])
    hTailYZ hTailZZ
  simpa only [hY_ne, ↓reduceIte] using h

/-- **Index-polymorphic three-term least-squares concentration bound** (reusable across Theorem 2
restated for `[A B]` and Theorem 3 restated for `[\tilde{Σ}_A' \tilde{Σ}_B']`). -/
theorem leastSquares_est_sub_prob_le {Ω p d T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype p] [DecidableEq p] [Fintype d] [DecidableEq d] [Fintype T]
    {Y : Matrix p T ℝ} {Z : Matrix d T ℝ} {Θ : Matrix p d ℝ}
    {Yhat : Ω → Matrix p T ℝ} {Zhat : Ω → Matrix d T ℝ} {δYZ : ℝ → ℝ} {δZZ : ℝ → ℝ → ℝ}
    (hYZ : Y = Θ * Z) (hUnit : IsUnit (Z * Zᵀ))
    (hTailYZ : ∀ u > 0, μ.real {ω | u ≤ ‖Yhat ω * (Zhat ω)ᵀ - Y * Zᵀ‖} ≤ δYZ u)
    (hTailZZ : ∀ εmax > 0, ∀ u, 0 < u → u < εmax →
      μ.real {ω | u ≤ ‖(Zhat ω * (Zhat ω)ᵀ).pinv - (Z * Zᵀ)⁻¹‖} ≤ δZZ u εmax)
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < 3 * εmax * min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) εmax) :
    μ.real {ω | ε ≤ ‖Yhat ω * (Zhat ω)ᵀ * (Zhat ω * (Zhat ω)ᵀ).pinv - Θ‖} ≤
      δYZ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) + δYZ (Real.sqrt (ε / 3)) +
        δZZ (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax +
        δZZ (Real.sqrt (ε / 3)) εmax :=
  leastSquares_est_sub_prob_le_local hYZ hUnit hεmax hε hε_lt
    (fun u hu _ ↦ hTailYZ u hu) (hTailZZ εmax hεmax)

/-- Complement probability lower bound `1 - δ ≤ μ.real G` when `Set.univ ⊆ G ∪ B` and
`μ.real B ≤ δ`. -/
theorem one_sub_le_measureReal_of_bad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} {δ : ℝ} (hcov : Set.univ ⊆ G ∪ B) (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real G := by
  have h1 : 1 ≤ μ.real G + μ.real B := by
    simpa only [probReal_univ] using
      (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le G B)
  linarith

/-- Lower bound `2 ≤ ℓ` derived from the Assumption 1 horizon inequality when `n, m ≠ 0`. -/
theorem horizon_two_le {n m ℓ : ℕ} [NeZero n] [NeZero m]
    (h : (n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ) : 2 ≤ ℓ := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h4 : 4 ≤ n * (n + 1) + m * (m + 1) := by nlinarith
  omega

end Papers.arxiv_2106_16078

end

end
