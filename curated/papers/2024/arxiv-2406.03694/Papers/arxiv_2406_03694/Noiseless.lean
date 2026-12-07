module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic

import PaperLib.Statistics.HighDimensional.BernoulliDesign
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.LocalExtr
import Papers.arxiv_2406_03694.Concentration
import Papers.arxiv_2406_03694.Estimates

/-!
# Noise-Free DIP-SCI Recovery Guarantees and Mask Optimization

High-probability recovery error bounds, frame-count scaling, and optimal Bernoulli mask density
analysis for noise-free Snapshot Compressive Imaging (SCI) with untrained neural networks
(DIP-SCI), proved under standard Lean axioms following `arXiv:2406.03694v1`.

## Main declarations

* `noiseless_recovery_bound`: high-probability $\ell_2$ reconstruction error bound for noise-free
  DIP-SCI under i.i.d. $\mathrm{Bernoulli}(p)$ masks.
* `noiselessFrameBoundSeq`, `noiselessFrameBoundSeq_def`, `noiselessFrameBoundSeq_le`,
  `noiselessFrameBoundSeq_isBigO`, `noiseless_frame_bound_corollary`: $p$-independent residual
  sequence $c_n = O((\log_2 n)^{-1/4})$ and frame-count scaling corollary under
  $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$.
* `noiselessUpperBound`, `noiselessUpperBound_def`, `hasDerivAt_noiselessUpperBound`,
  `noiseless_bound_minimized_lt_half`: derivative and existence of a global minimizer
  $p^* \in (0, 1/2)$ of the noise-free upper bound over $p \in (0, 1)$.

## Source correspondence

Corresponds to `main.tex`:

* Section 3.2.1 (Theorem 3.1, Equation (4)) and Section 6.2: `noiseless_recovery_bound`.
* Section 3.2.1 (Corollary 3.2, Equation (5)): `noiselessFrameBoundSeq`,
  `noiselessFrameBoundSeq_le`, `noiselessFrameBoundSeq_isBigO`, `noiseless_frame_bound_corollary`.
* Section 3.2.1 (Corollary 3.3) and Section 6.3:
  `noiselessUpperBound`, `hasDerivAt_noiselessUpperBound`, `noiseless_bound_minimized_lt_half`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Noise-Free DIP-SCI Recovery Bound -/

section NoiselessRecovery

private lemma sciForward_sub {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward D u - sciForward D v = sciForward D (u - v) := by
  ext j
  simp only [PiLp.sub_apply, sciForward_apply, ← Finset.sum_sub_distrib, ← mul_sub]

private lemma norm_sum_cubeVecEquiv_symm_sq_le {B n : ℕ}
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 ≤ (B : ℝ) * ‖u‖ ^ 2 := by
  have heq : (∑ i : Fin B, (cubeVecEquiv B n).symm u i) =
      WithLp.toLp 2 (fun j : Fin n ↦ ∑ i : Fin B, u (i, j)) := by
    ext j
    have hs : ∀ s : Finset (Fin B),
        (∑ i ∈ s, (cubeVecEquiv B n).symm u i) j = ∑ i ∈ s, u (i, j) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hs Finset.univ
  rw [heq]
  exact norm_sum_frames_sq_le u

private lemma fourth_root_half_add_three_halves_le_two :
    (0.5 : ℝ) ^ ((1 : ℝ) / 4) + (1.5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
  have h1 : (0.5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 17 / 20 := by
    refine le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (n := 4) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (1.5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 111 / 100 := by
    refine le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (n := 4) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma sqrt_eps_le_rpow_quarter {B n k q : ℕ} (hn : 3 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hq : (q : ℝ) * (Real.log 2 / 2) ≤ Real.logb 2 (Real.logb 2 n)) :
    √((B : ℝ) * √(η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)))) ≤
      η ^ ((1 : ℝ) / 4) *
        ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ⟨_, hloglog_pos⟩ := logb_two_logb_two_pos hn
  let M : ℝ := (k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n
  have hM_nn : 0 ≤ M := by positivity
  have h_in : η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)) ≤
      η * ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) := by
    rw [show η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)) =
      η * ((k : ℝ) * ((q : ℝ) * (Real.log 2 / 2)) / n) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg k)) hn_pos.le) hη
  have hε_le : (B : ℝ) * √(η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ))) ≤ √(η * M) := by
    calc (B : ℝ) * √(η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)))
        ≤ √((B : ℝ) ^ 2) * √(η * ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n)) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg B)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_in) (Nat.cast_nonneg B)
      _ = √(η * M) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
          congr 1; dsimp [M]; ring
  calc √((B : ℝ) * √(η * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ))))
      ≤ √(√(η * M)) := Real.sqrt_le_sqrt hε_le
    _ = (η * M) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        norm_num
    _ = η ^ ((1 : ℝ) / 4) * M ^ ((1 : ℝ) / 4) := Real.mul_rpow hη hM_nn

private lemma two_rpow_neg_ceil_logb_le {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) ≤ 1 / Real.logb 2 n := by
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  calc (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ))
      ≤ (2 : ℝ) ^ (-Real.logb 2 (Real.logb 2 n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.le_ceil _))
    _ = ((2 : ℝ) ^ (Real.logb 2 (Real.logb 2 n)))⁻¹ := Real.rpow_neg (by norm_num) _
    _ = 1 / Real.logb 2 n := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hlog_pos, one_div]

private lemma measurable_sciForward_norm_sq {Ω : Type*} [MeasurableSpace Ω] {B n : ℕ}
    {D' : Fin B → Fin n → Ω → ℝ} (hD' : ∀ i j, Measurable (D' i j))
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    Measurable (fun ω ↦ ‖sciForward (fun i j ↦ D' i j ω) u‖ ^ 2) := by
  have heq : (fun ω ↦ ‖sciForward (fun i j ↦ D' i j ω) u‖ ^ 2) =
      fun ω ↦ ∑ j : Fin n, (∑ i : Fin B, D' i j ω * u (i, j)) ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sciForward_apply, Real.norm_eq_abs]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦
    (Finset.measurable_sum _ fun i _ ↦ (hD' i j).mul_const _).pow_const 2

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Deterministic recovery bound on the intersection of the binary-mask event and the upper/lower
concentration events for a fixed `q`-bit quantization resolution. -/
private lemma noiseless_deterministic_step {B n k : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (q : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Dmat : Fin B → Fin n → ℝ} (hD_bin : ∀ i j, Dmat i j = 0 ∨ Dmat i j = 1)
    {x xtilde xhat_ω : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ ε₁ ε₂ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hxtilde_mem : ∃ θtilde ∈ EuclideanSpace.unitCube k, xtilde = g θtilde)
    (hdip : (1 / √((n : ℝ) * B)) * ‖x - xtilde‖ ≤ δ)
    (hxhat : IsDipSciMinimizer (sciForward Dmat x) Dmat g xhat_ω)
    (hE₁ : (1 / (n : ℝ)) * ‖sciForward Dmat (x - xtilde)‖ ^ 2 ≤
      (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xtilde) i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖x - xtilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * ε₁)
    (hE₂ : ∀ idx : Fin k → Fin (2 ^ q),
      (p ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 - (B : ℝ) * ρ ^ 2 * ε₂ ≤
        (1 / (n : ℝ)) * ‖sciForward Dmat (x - g (quantizeCube q idx))‖ ^ 2) :
    (1 / √((n : ℝ) * B)) * ‖x - xhat_ω‖ ≤
      √(1 + (B : ℝ) * p / (1 - p)) * δ +
        (ρ / √(p * (1 - p))) * (√ε₁ + √ε₂) +
        L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) *
          ((B : ℝ) / √(p * (1 - p)) + 1) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnB_pos : (0 : ℝ) < (n : ℝ) * B := mul_pos hn_pos hB_pos
  have hsqrt_nB_pos : 0 < √((n : ℝ) * B) := Real.sqrt_pos.mpr hnB_pos
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
  obtain ⟨θtilde, hθtilde, rfl⟩ := hxtilde_mem
  rw [isDipSciMinimizer_iff] at hxhat
  obtain ⟨θhat, hθhat, rfl, hmin⟩ := hxhat
  have h_opt : ‖sciForward Dmat (x - g θhat)‖ ≤ ‖sciForward Dmat (x - g θtilde)‖ := by
    simpa only [sciForward_sub] using hmin θtilde hθtilde
  obtain ⟨idx, hidx_dist⟩ := exists_quantizeCube_close q hθhat
  let θq := quantizeCube q idx
  have hθq_mem : θq ∈ EuclideanSpace.unitCube k := quantizeCube_mem_unitCube q idx
  have h_quant_err : ‖g θq - g θhat‖ ≤ L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) := by
    have hlip := hg_lip.dist_le_mul θq hθq_mem θhat hθhat
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL, norm_sub_rev θq θhat] at hlip
    exact hlip.trans (by linarith [mul_le_mul_of_nonneg_left hidx_dist hL])
  have h_H_quant : ‖sciForward Dmat (g θq - g θhat)‖ ≤
      (B : ℝ) * (L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ)) :=
    (norm_sciMatrix_mulVec_le_mul hB hD_bin _).trans
      (mul_le_mul_of_nonneg_left h_quant_err hB_pos.le)
  have h_H_tri : ‖sciForward Dmat (x - g θq)‖ ≤
      ‖sciForward Dmat (g θq - g θhat)‖ + ‖sciForward Dmat (x - g θtilde)‖ := by
    have hdecomp : sciForward Dmat (x - g θq) =
        sciForward Dmat (x - g θhat) - sciForward Dmat (g θq - g θhat) := by
      rw [sciForward_sub, sub_sub_sub_cancel_right]
    rw [hdecomp]
    linarith [norm_sub_le (sciForward Dmat (x - g θhat)) (sciForward Dmat (g θq - g θhat)), h_opt]
  have h_dip_sq : ‖x - g θtilde‖ ^ 2 ≤ (n : ℝ) * (B : ℝ) * δ ^ 2 := by
    have hmul : ‖x - g θtilde‖ ≤ δ * √((n : ℝ) * B) := by
      rw [← div_le_iff₀ hsqrt_nB_pos]
      simpa [one_div, div_eq_mul_inv, mul_comm] using hdip
    calc ‖x - g θtilde‖ ^ 2
        ≤ (δ * √((n : ℝ) * B)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
      _ = (n : ℝ) * (B : ℝ) * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt hnB_pos.le]; ring
  have hcoeff_nn : 0 ≤ p + ((B : ℝ) - 1) * p ^ 2 := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [sq_nonneg p]
  have h_E₁_norm : ‖sciForward Dmat (x - g θtilde)‖ ≤
      √((n : ℝ) * B) * (√(p + ((B : ℝ) - 1) * p ^ 2) * δ + ρ * √ε₁) := by
    have hcs := norm_sum_cubeVecEquiv_symm_sq_le (x - g θtilde)
    have hmul_n := mul_le_mul_of_nonneg_left hE₁ hn_pos.le
    have hsq : ‖sciForward Dmat (x - g θtilde)‖ ^ 2 ≤
        ((n : ℝ) * B) * ((p + ((B : ℝ) - 1) * p ^ 2) * δ ^ 2 + ρ ^ 2 * ε₁) := by
      have h1 : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward Dmat (x - g θtilde)‖ ^ 2) =
          ‖sciForward Dmat (x - g θtilde)‖ ^ 2 := by field_simp [hn_pos.ne']
      have h2 : (n : ℝ) * ((p ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θtilde) i‖ ^ 2 +
          ((p - p ^ 2) / n) * ‖x - g θtilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * ε₁) =
          p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θtilde) i‖ ^ 2 +
            (p - p ^ 2) * ‖x - g θtilde‖ ^ 2 + (n : ℝ) * (B : ℝ) * ρ ^ 2 * ε₁ := by
        field_simp [hn_pos.ne']
      have h3 : p ^ 2 * ((B : ℝ) * ‖x - g θtilde‖ ^ 2) + (p - p ^ 2) * ‖x - g θtilde‖ ^ 2 ≤
          (p + ((B : ℝ) - 1) * p ^ 2) * ((n : ℝ) * (B : ℝ) * δ ^ 2) := by
        rw [show p ^ 2 * ((B : ℝ) * ‖x - g θtilde‖ ^ 2) + (p - p ^ 2) * ‖x - g θtilde‖ ^ 2 =
          (p + ((B : ℝ) - 1) * p ^ 2) * ‖x - g θtilde‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left h_dip_sq hcoeff_nn
      nlinarith [sq_nonneg p]
    calc ‖sciForward Dmat (x - g θtilde)‖
        = √(‖sciForward Dmat (x - g θtilde)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((n : ℝ) * B) * √((p + ((B : ℝ) - 1) * p ^ 2) * δ ^ 2 + ρ ^ 2 * ε₁) :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hnB_pos.le _)
      _ ≤ √((n : ℝ) * B) * (√((p + ((B : ℝ) - 1) * p ^ 2) * δ ^ 2) + √(ρ ^ 2 * ε₁)) :=
          mul_le_mul_of_nonneg_left (sqrt_add_le (by positivity) (by positivity)) hsqrt_nB_pos.le
      _ = √((n : ℝ) * B) * (√(p + ((B : ℝ) - 1) * p ^ 2) * δ + ρ * √ε₁) := by
          rw [Real.sqrt_mul hcoeff_nn, Real.sqrt_sq hδ, Real.sqrt_mul (sq_nonneg ρ),
            Real.sqrt_sq hρ]
  have h_E₂_norm : √(p * (1 - p)) * ‖x - g θq‖ ≤
      ‖sciForward Dmat (x - g θq)‖ + √((n : ℝ) * B) * ρ * √ε₂ := by
    have hmul_n := mul_le_mul_of_nonneg_left (hE₂ idx) hn_pos.le
    have hsq : p * (1 - p) * ‖x - g θq‖ ^ 2 ≤
        ‖sciForward Dmat (x - g θq)‖ ^ 2 + ((n : ℝ) * B) * (ρ ^ 2 * ε₂) := by
      have h1 : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward Dmat (x - g θq)‖ ^ 2) =
          ‖sciForward Dmat (x - g θq)‖ ^ 2 := by field_simp [hn_pos.ne']
      have h2 : (n : ℝ) * ((p ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θq) i‖ ^ 2 +
          ((p - p ^ 2) / n) * ‖x - g θq‖ ^ 2 - (B : ℝ) * ρ ^ 2 * ε₂) =
          p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θq) i‖ ^ 2 +
            p * (1 - p) * ‖x - g θq‖ ^ 2 - (n : ℝ) * (B : ℝ) * ρ ^ 2 * ε₂ := by
        field_simp [hn_pos.ne']
      linarith [show 0 ≤ p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θq) i‖ ^ 2 by
        positivity]
    calc √(p * (1 - p)) * ‖x - g θq‖
        = √(p * (1 - p) * ‖x - g θq‖ ^ 2) := by
          rw [Real.sqrt_mul hp_prod.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √(‖sciForward Dmat (x - g θq)‖ ^ 2) + √(((n : ℝ) * B) * (ρ ^ 2 * ε₂)) :=
          (Real.sqrt_le_sqrt hsq).trans (sqrt_add_le (sq_nonneg _) (by positivity))
      _ = ‖sciForward Dmat (x - g θq)‖ + √((n : ℝ) * B) * ρ * √ε₂ := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hnB_pos.le,
            Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]; ring
  have hsqrt_p_pos : 0 < √(p * (1 - p)) := Real.sqrt_pos.mpr hp_prod
  have hratio : √(p + ((B : ℝ) - 1) * p ^ 2) / √(p * (1 - p)) =
      √(1 + (B : ℝ) * p / (1 - p)) := by
    rw [← Real.sqrt_div hcoeff_nn]; congr 1; field_simp [hp0.ne', hp_sub.ne']; ring
  have h_eq16 : ‖x - g θq‖ ≤
      √((n : ℝ) * B) * (√(1 + (B : ℝ) * p / (1 - p)) * δ +
        (ρ / √(p * (1 - p))) * (√ε₁ + √ε₂)) +
        L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) * ((B : ℝ) / √(p * (1 - p))) := by
    have hcomb : √(p * (1 - p)) * ‖x - g θq‖ ≤
        (B : ℝ) * (L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ)) +
          √((n : ℝ) * B) * (√(p + ((B : ℝ) - 1) * p ^ 2) * δ + ρ * (√ε₁ + √ε₂)) := by
      linarith [h_E₂_norm, h_H_tri, h_H_quant, h_E₁_norm]
    refine ((le_div_iff₀' hsqrt_p_pos).mpr hcomb).trans_eq ?_
    rw [← hratio]; field_simp [hsqrt_p_pos.ne']; ring
  have h_total : ‖x - g θhat‖ ≤
      √((n : ℝ) * B) * (√(1 + (B : ℝ) * p / (1 - p)) * δ +
        (ρ / √(p * (1 - p))) * (√ε₁ + √ε₂)) +
        L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) * ((B : ℝ) / √(p * (1 - p)) + 1) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x (g θq) (g θhat), h_eq16, h_quant_err]
  refine (mul_le_mul_of_nonneg_left h_total (by positivity : 0 ≤ 1 / √((n : ℝ) * B))).trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg k)]
  field_simp [hsqrt_nB_pos.ne']

/-- High-probability $\ell_2$ reconstruction error bound for noise-free DIP-SCI recovery under
independent $\mathrm{Bernoulli}(p)$ sensing masks. -/
theorem noiseless_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D : Fin B → Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer (sciForward (fun i j ↦ D i j ω) x) (fun i j ↦ D i j ω) g
      (xhat ω)) :
    1 - (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 1) <
      μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
        √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) * δ +
          (2 * ρ / √((p : ℝ) * (1 - (p : ℝ)))) *
            ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
          (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
            ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨_, hloglog_pos⟩ := logb_two_logb_two_pos hn
  obtain ⟨θtilde, hθtilde, hdip_bound⟩ := hdip
  let q : ℕ := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.one_le_ceil_iff.mpr hloglog_pos)
  let ε₁ : ℝ := (B : ℝ) * √((0.5 : ℝ) * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)))
  let ε₂ : ℝ := (B : ℝ) * √((1.5 : ℝ) * (q : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)))
  have hε₁_pos : 0 < ε₁ := mul_pos hB_pos (Real.sqrt_pos.mpr (by positivity))
  have hε₂_pos : 0 < ε₂ := mul_pos hB_pos (Real.sqrt_pos.mpr (by positivity))
  let D' : Fin B → Fin n → Ω → ℝ := fun i j ↦ (hD_law i j).aemeasurable.mk (D i j)
  have hD'_meas : ∀ i j, Measurable (D' i j) := fun i j ↦ (hD_law i j).aemeasurable.measurable_mk
  have hD_ae_all : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = D' i j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hD_law i j).aemeasurable.ae_eq_mk
  let EqSet : Set Ω := {ω | ∀ i j, D i j ω = D' i j ω}
  let Bin' : Set Ω := {ω | ∀ i j, D' i j ω = 0 ∨ D' i j ω = 1}
  have hBin'_meas : MeasurableSet Bin' := by
    change MeasurableSet {ω | ∀ i : Fin B, ∀ j : Fin n, D' i j ω = 0 ∨ D' i j ω = 1}
    simp only [Set.ofPred_forall, Set.ofPred_or]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      ((hD'_meas i j) (measurableSet_singleton 0)).union
        ((hD'_meas i j) (measurableSet_singleton 1))
  have hBin'_compl_zero : μ.real Bin'ᶜ = 0 := by
    have h01 : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = 0 ∨ D i j ω = 1 :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hD_law i j)
    have hae : ∀ᵐ ω ∂μ, ω ∈ Bin' := by
      filter_upwards [h01, hD_ae_all] with ω h1 h2 i j
      exact h2 i j ▸ h1 i j
    have hnull : μ Bin'ᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun _ hω hnot ↦ hnot hω)
    simp [measureReal_def, hnull]
  let utilde := x - g θtilde
  have hutilde_bdd : ∀ i j, |utilde (i, j)| ≤ ρ := fun i j ↦
    (abs_sub _ _).trans ((add_le_add (hx_bdd i j) (hg_bdd θtilde hθtilde i j)).trans_eq (by ring))
  let c₁ : ℝ := ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm utilde i‖ ^ 2 +
      (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖utilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * ε₁
  let Bad₁ : Set Ω := {ω | c₁ < (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) utilde‖ ^ 2}
  let Bad₁' : Set Ω := {ω | c₁ < (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D' i j ω) utilde‖ ^ 2}
  have hBad₁'_meas : MeasurableSet Bad₁' :=
    measurableSet_lt measurable_const
      (measurable_const.mul (measurable_sciForward_norm_sq hD'_meas utilde))
  have hBad₁'_lt : μ.real Bad₁' < (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ)) := by
    have hcongr : μ.real Bad₁' = μ.real Bad₁ := measureReal_congr <| by
      filter_upwards [hD_ae_all] with ω hω
      have hfun : (fun i j ↦ D' i j ω) = (fun i j ↦ D i j ω) :=
        funext fun i ↦ funext fun j ↦ (hω i j).symm
      simp [Bad₁, Bad₁', hfun]
    rw [hcongr]
    refine (sciForward_norm_sq_upper_tail_lt hB hn1 hD_indep hD_law utilde
      hρ hε₁_pos hutilde_bdd).trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp [ε₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hB_pos.ne', hn_pos.ne']
  let ugrid : (Fin k → Fin (2 ^ q)) → EuclideanSpace ℝ (Fin B × Fin n) :=
    fun idx ↦ x - g (quantizeCube q idx)
  let c₂ : (Fin k → Fin (2 ^ q)) → ℝ := fun idx ↦
    ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (ugrid idx) i‖ ^ 2 +
      (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖ugrid idx‖ ^ 2 - (B : ℝ) * ρ ^ 2 * ε₂
  let Bad₂ : (Fin k → Fin (2 ^ q)) → Set Ω := fun idx ↦
    {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) (ugrid idx)‖ ^ 2 < c₂ idx}
  let Bad₂' : (Fin k → Fin (2 ^ q)) → Set Ω := fun idx ↦
    {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D' i j ω) (ugrid idx)‖ ^ 2 < c₂ idx}
  have hBad₂'_meas : ∀ idx, MeasurableSet (Bad₂' idx) := fun idx ↦
    measurableSet_lt (measurable_const.mul (measurable_sciForward_norm_sq hD'_meas (ugrid idx)))
      measurable_const
  have hBad₂'_lt : ∀ idx : Fin k → Fin (2 ^ q),
      μ.real (Bad₂' idx) < (2 : ℝ) ^ (-(1.5 : ℝ) * (q : ℝ) * (k : ℝ)) := fun idx ↦ by
    have hu_bdd : ∀ i j, |ugrid idx (i, j)| ≤ ρ := fun i j ↦
      (abs_sub _ _).trans ((add_le_add (hx_bdd i j)
        (hg_bdd _ (quantizeCube_mem_unitCube q idx) i j)).trans_eq (by ring))
    have hcongr : μ.real (Bad₂' idx) = μ.real (Bad₂ idx) := measureReal_congr <| by
      filter_upwards [hD_ae_all] with ω hω
      have hfun : (fun i j ↦ D' i j ω) = (fun i j ↦ D i j ω) :=
        funext fun i ↦ funext fun j ↦ (hω i j).symm
      simp [Bad₂, Bad₂', hfun]
    rw [hcongr]
    refine (sciForward_norm_sq_lower_tail_lt hB hn1 hD_indep hD_law (ugrid idx)
      hρ hε₂_pos hu_bdd).trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp [ε₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hB_pos.ne', hn_pos.ne']
  let BadUnion' : Set Ω := Bin'ᶜ ∪ (Bad₁' ∪ ⋃ idx : Fin k → Fin (2 ^ q), Bad₂' idx)
  have hBadUnion'_meas : MeasurableSet BadUnion' :=
    hBin'_meas.compl.union (hBad₁'_meas.union (MeasurableSet.iUnion hBad₂'_meas))
  have hBadUnion'_lt :
      μ.real BadUnion' < (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 1) := by
    have h1 : μ.real BadUnion' ≤ μ.real Bin'ᶜ + μ.real Bad₁' +
        ∑ idx : Fin k → Fin (2 ^ q), μ.real (Bad₂' idx) := by
      linarith [measureReal_union_le (μ := μ) Bin'ᶜ (Bad₁' ∪ ⋃ idx, Bad₂' idx),
        measureReal_union_le (μ := μ) Bad₁' (⋃ idx, Bad₂' idx),
        measureReal_iUnion_fintype_le (μ := μ) Bad₂']
    have hnonempty : (Finset.univ : Finset (Fin k → Fin (2 ^ q))).Nonempty :=
      ⟨fun _ ↦ ⟨0, by positivity⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ idx : Fin k → Fin (2 ^ q), μ.real (Bad₂' idx) <
        (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ)) := by
      calc ∑ idx : Fin k → Fin (2 ^ q), μ.real (Bad₂' idx)
          < ∑ _idx : Fin k → Fin (2 ^ q), (2 : ℝ) ^ (-(1.5 : ℝ) * (q : ℝ) * (k : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hnonempty fun idx _ ↦ hBad₂'_lt idx
        _ = (2 : ℝ) ^ ((q : ℝ) * (k : ℝ)) *
              (2 : ℝ) ^ (-(1.5 : ℝ) * (q : ℝ) * (k : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul]
            congr 1
            rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
        _ = (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2 : μ.real BadUnion' < (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ) + 1) := by
      have htwo : (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ)) +
          (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ (-(0.5 : ℝ) * (q : ℝ) * (k : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      linarith [hBin'_compl_zero, hBad₁'_lt, hsum_lt, h1]
    refine h2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hceil : Real.logb 2 (Real.logb 2 n) ≤ (q : ℝ) := Nat.le_ceil _
    nlinarith
  let Good : Set Ω := BadUnion'ᶜ ∩ EqSet
  have hGood_meas_eq : μ.real Good = 1 - μ.real BadUnion' := by
    have hcongr : μ.real Good = μ.real BadUnion'ᶜ := measureReal_congr <| by
      filter_upwards [hD_ae_all] with ω hω
      simp [Good, EqSet, hω]
    rw [hcongr, probReal_compl_eq_one_sub hBadUnion'_meas]
  let M : ℝ := (k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n
  have hM_nn : 0 ≤ M := by positivity
  have hε_sum : √ε₁ + √ε₂ ≤ 2 * M ^ ((1 : ℝ) / 4) := by
    have hq_log := ceil_logb_two_logb_two_mul_log_two_div_two_le hn
    have hs1 := sqrt_eps_le_rpow_quarter (B := B) (k := k) hn (by norm_num : (0 : ℝ) ≤ 0.5) hq_log
    have hs2 := sqrt_eps_le_rpow_quarter (B := B) (k := k) hn (by norm_num : (0 : ℝ) ≤ 1.5) hq_log
    calc √ε₁ + √ε₂
        ≤ ((0.5 : ℝ) ^ ((1 : ℝ) / 4) + (1.5 : ℝ) ^ ((1 : ℝ) / 4)) * M ^ ((1 : ℝ) / 4) := by
          dsimp [ε₁, ε₂, M] at hs1 hs2 ⊢; linarith
      _ ≤ 2 * M ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right fourth_root_half_add_three_halves_le_two
            (Real.rpow_nonneg hM_nn _)
  have hGood_sub : Good ⊆ {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
      √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) * δ +
        (2 * ρ / √((p : ℝ) * (1 - (p : ℝ)))) *
          ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
          ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1)} := by
    intro ω ⟨hnot_bad, hDeq⟩
    simp only [BadUnion', mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists,
      not_not] at hnot_bad
    obtain ⟨hbin', hnot1', hnot2'⟩ := hnot_bad
    have hfun : (fun i j ↦ D' i j ω) = (fun i j ↦ D i j ω) :=
      funext fun i ↦ funext fun j ↦ (hDeq i j).symm
    have hbin : ∀ i j, D i j ω = 0 ∨ D i j ω = 1 := fun i j ↦ hDeq i j ▸ hbin' i j
    have hE₁_ω : (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) utilde‖ ^ 2 ≤ c₁ := by
      have hle : (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D' i j ω) utilde‖ ^ 2 ≤ c₁ :=
        not_lt.mp hnot1'
      rwa [hfun] at hle
    have hE₂_ω : ∀ idx : Fin k → Fin (2 ^ q),
        c₂ idx ≤ (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) (ugrid idx)‖ ^ 2 := fun idx ↦ by
      have hle : c₂ idx ≤ (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D' i j ω) (ugrid idx)‖ ^ 2 :=
        not_lt.mp (hnot2' idx)
      rwa [hfun] at hle
    have hstep := noiseless_deterministic_step hB hn1 q hp0 hp1 hbin hL hρ hδ
      hε₁_pos.le hε₂_pos.le hg_lip ⟨θtilde, hθtilde, rfl⟩ hdip_bound (hxhat ω) hE₁_ω hE₂_ω
    have hp_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have h_term2 : (ρ / √((p : ℝ) * (1 - (p : ℝ)))) * (√ε₁ + √ε₂) ≤
        (2 * ρ / √((p : ℝ) * (1 - (p : ℝ)))) * M ^ ((1 : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_left hε_sum (by positivity)).trans_eq (by ring)
    have h_term3 : L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) *
          ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1) ≤
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
          ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1) := by
      have hLq : L * (2 : ℝ) ^ (-(q : ℝ)) ≤ L / Real.logb 2 n := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (two_rpow_neg_ceil_logb_le hn) hL
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLq (by positivity)) (by positivity)
    simp only [mem_ofPred_eq]
    exact hstep.trans (by linarith)
  calc 1 - (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 1)
      < 1 - μ.real BadUnion' := by linarith
    _ = μ.real Good := hGood_meas_eq.symm
    _ ≤ _ := measureReal_mono hGood_sub

end NoiselessRecovery

/-! ### 2. Frame-Count Scaling Corollary -/

section FrameBoundCorollary

/-- Explicit $p$-independent residual sequence $c_n$ governing the variance/quantization error in
noise-free DIP-SCI recovery. -/
def noiselessFrameBoundSeq (ρ L : ℝ) (B k n : ℕ) : ℝ :=
  2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2)

lemma noiselessFrameBoundSeq_def (ρ L : ℝ) (B k n : ℕ) :
    noiselessFrameBoundSeq ρ L B k n =
      2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2) := by
  rfl

/-- Under $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$, `noiselessFrameBoundSeq` is bounded
explicitly by $(2\rho + 2L) (\log_2 n)^{-1/4}$ uniformly for all $n \ge 3$. -/
theorem noiselessFrameBoundSeq_le {ρ L : ℝ} {B k n : ℕ}
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noiselessFrameBoundSeq ρ L B k n ≤
      (2 * ρ + 2 * L) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hloglog_ge : (3 : ℝ) / 5 ≤ Real.logb 2 (Real.logb 2 n) := by
    have hceil1 : (1 : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) := by
      exact_mod_cast Nat.one_le_ceil_iff.mpr hloglog_pos
    linarith [(div_le_iff₀ hloglog_pos).mp (ceil_logb_two_logb_two_div_le hn)]
  have hB_sq : (B : ℝ) ^ 2 ≤
      (n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) :=
    (pow_le_pow_left₀ hB_pos.le hB_le 2).trans_eq (Real.sq_sqrt (by positivity))
  have hmul_B := (le_div_iff₀ (by positivity :
    0 < (k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))).mp hB_sq
  have h_arg1 : (k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n ≤ 1 / Real.logb 2 n := by
    rw [div_le_div_iff₀ hn_pos hlog_pos]; linarith
  have h_term1 :
      2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) ≤
        2 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4)
        ≤ (1 / Real.logb 2 n) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) h_arg1 (by norm_num)
      _ = (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
          rw [one_div, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]; ring_nf
  have hkB_div : (k : ℝ) * (B : ℝ) / n ≤ (4 / 3 : ℝ) ^ 2 := by
    have hle_sq : (k : ℝ) * (B : ℝ) / n ≤ (k : ℝ) * (B : ℝ) ^ 2 / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hk_pos.le) hn_pos.le
    have hkB2 : (k : ℝ) * (B : ℝ) ^ 2 / n ≤
        1 / (Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
    have hinv_le : 1 / (Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) ≤ 5 / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [show (5 : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ 2 by norm_num]
  have hsqrt_prod : √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2) ≤ 2 := by
    have hrew : √((k : ℝ) / ((n : ℝ) * B)) * ((3 / 2 : ℝ) * B) =
        (3 / 2 : ℝ) * √((k : ℝ) * (B : ℝ) / n) := by
      calc √((k : ℝ) / ((n : ℝ) * B)) * ((3 / 2 : ℝ) * B)
          = (3 / 2 : ℝ) * (√((k : ℝ) / ((n : ℝ) * B)) * √((B : ℝ) ^ 2)) := by
            rw [Real.sqrt_sq hB_pos.le]; ring
        _ = (3 / 2 : ℝ) * √((k : ℝ) * (B : ℝ) / n) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 2; field_simp [hB_pos.ne', hn_pos.ne']
    have hsqrt_le : √((k : ℝ) * (B : ℝ) / n) ≤ 4 / 3 :=
      (Real.sqrt_le_sqrt hkB_div).trans_eq (Real.sqrt_sq (by norm_num))
    calc √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2)
        ≤ √((k : ℝ) / ((n : ℝ) * B)) * ((3 / 2 : ℝ) * B) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 / 2 : ℝ) * √((k : ℝ) * (B : ℝ) / n) := hrew
      _ ≤ 2 := by linarith
  have hlog_inv_le : 1 / Real.logb 2 n ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  have h_term2 :
      (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2) ≤
        2 * L * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    calc (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2)
        = (L * (1 / Real.logb 2 n)) * (√((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2)) := by ring
      _ ≤ (L * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_inv_le hL) hsqrt_prod
            (by positivity) (by positivity)
      _ = 2 * L * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by ring
  rw [noiselessFrameBoundSeq_def]
  linarith

/-- Asymptotic $O((\log_2 n)^{-1/4})$ decay of `noiselessFrameBoundSeq` along any frame-count
schedule $B_n$ satisfying $1 \le B_n \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noiselessFrameBoundSeq_isBigO (ρ L : ℝ) {k : ℕ} (hk : 1 ≤ k) (B : ℕ → ℕ)
    (hB : ∀ᶠ n in atTop,
      1 ≤ B n ∧
        (B n : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    (fun n : ℕ ↦ noiselessFrameBoundSeq ρ L (B n) k n) =O[atTop]
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  rw [isBigO_iff]
  refine ⟨2 * |ρ| + 2 * |L|, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 3] with n ⟨hBn1, hBn_le⟩ hn3
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn3
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have habs_le : ‖noiselessFrameBoundSeq ρ L (B n) k n‖ ≤
      noiselessFrameBoundSeq |ρ| |L| (B n) k n := by
    rw [Real.norm_eq_abs, noiselessFrameBoundSeq_def, noiselessFrameBoundSeq_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    · have hBnhalf : (0 : ℝ) ≤ (B n : ℝ) + 1 / 2 := by positivity
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hlog_pos,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hBnhalf]
  have hbound := noiselessFrameBoundSeq_le (abs_nonneg ρ) (abs_nonneg L) hBn1 hn3 hk hBn_le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
  exact habs_le.trans hbound

/-- Frame-count scaling corollary for noise-free DIP-SCI recovery: when
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$, the $p$-independent sequence
`noiselessFrameBoundSeq` satisfies $c_n \le (2\rho + 2L)(\log_2 n)^{-1/4}$ and bounds the
reconstruction error with probability strictly exceeding
$1 - 2^{-0.5 k \log_2 \log_2 n + 1}$. -/
theorem noiseless_frame_bound_corollary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D : Fin B → Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer (sciForward (fun i j ↦ D i j ω) x) (fun i j ↦ D i j ω) g
      (xhat ω)) :
    noiselessFrameBoundSeq ρ L B k n ≤
        (2 * ρ + 2 * L) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) ∧
      1 - (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 1) <
        μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
          √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) * δ +
            noiselessFrameBoundSeq ρ L B k n / √((p : ℝ) * (1 - (p : ℝ)))} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  refine ⟨noiselessFrameBoundSeq_le hρ hL hB hn hk hB_le, ?_⟩
  have hmain := noiseless_recovery_bound hB hn hk hp0 hp1 hD_indep hD_law hL hρ hδ
    hx_bdd hg_bdd hg_lip hdip hxhat
  refine hmain.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  have hp_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hsqrt_pos : 0 < √((p : ℝ) * (1 - (p : ℝ))) := Real.sqrt_pos.mpr (mul_pos hp0 hp_sub)
  have hamgm : (p : ℝ) * (1 - (p : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 := by
    linarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hsqrt_le_half : √((p : ℝ) * (1 - (p : ℝ))) ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt hamgm).trans_eq (Real.sqrt_sq (by norm_num))
  have hone_le : 1 ≤ (1 / 2 : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) :=
    (le_div_iff₀ hsqrt_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  have hcoeff_nn : 0 ≤ (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by positivity
  have hadd : (B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1 ≤
      ((B : ℝ) + 1 / 2) / √((p : ℝ) * (1 - (p : ℝ))) := by rw [add_div]; linarith
  have hterm3 : (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
        ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1) ≤
      ((L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * ((B : ℝ) + 1 / 2)) /
        √((p : ℝ) * (1 - (p : ℝ))) :=
    (mul_le_mul_of_nonneg_left hadd hcoeff_nn).trans_eq (mul_div_assoc _ _ _).symm
  have hterm2 : (2 * ρ / √((p : ℝ) * (1 - (p : ℝ)))) *
        ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) =
      (2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4)) /
        √((p : ℝ) * (1 - (p : ℝ))) := div_mul_eq_mul_div _ _ _
  rw [noiselessFrameBoundSeq_def, add_div]
  linarith

end FrameBoundCorollary

/-! ### 3. Optimal Mask Density Below One-Half -/

section MaskOptimization

/-- Noise-free DIP-SCI upper bound viewed as a function of the Bernoulli mask density
$p \in (0, 1)$. -/
def noiselessUpperBound (B n k : ℕ) (δ ρ L p : ℝ) : ℝ :=
  √(1 + (B : ℝ) * p / (1 - p)) * δ +
    (2 * ρ / √(p * (1 - p))) *
      ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
      ((B : ℝ) / √(p * (1 - p)) + 1)

lemma noiselessUpperBound_def (B n k : ℕ) (δ ρ L p : ℝ) :
    noiselessUpperBound B n k δ ρ L p =
      √(1 + (B : ℝ) * p / (1 - p)) * δ +
        (2 * ρ / √(p * (1 - p))) *
          ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
          ((B : ℝ) / √(p * (1 - p)) + 1) := by
  rfl

/-- Derivative of `noiselessUpperBound` on $p \in (0, 1)$. -/
theorem hasDerivAt_noiselessUpperBound {B n k : ℕ} (δ ρ L : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (noiselessUpperBound B n k δ ρ L)
      ((1 / 2) * (1 + (B : ℝ) * p / (1 - p)) ^ (-(1 / 2 : ℝ)) *
          ((B : ℝ) * δ / (1 - p) ^ 2) -
        (1 / 2) * (1 - 2 * p) * (p - p ^ 2) ^ (-(3 / 2 : ℝ)) *
          (2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
            (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ))) p := by
  obtain ⟨hp0, hp1⟩ := hp
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
  have hq1_pos : 0 < 1 + (B : ℝ) * p / (1 - p) :=
    add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  let υ₁ : ℝ := 2 * ρ *
      ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ)
  let υ₂ : ℝ := (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B))
  have hfun_eq : noiselessUpperBound B n k δ ρ L =
      fun x ↦ √(1 + (B : ℝ) * x / (1 - x)) * δ + υ₁ / √(x * (1 - x)) + υ₂ := by
    ext x; rw [noiselessUpperBound_def]; dsimp [υ₁, υ₂]; ring
  rw [hfun_eq]
  have hd_num : HasDerivAt (fun x : ℝ ↦ (B : ℝ) * x) (B : ℝ) p :=
    ((hasDerivAt_id p).const_mul (B : ℝ)).congr_deriv (mul_one _)
  have hd_den : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_rat : HasDerivAt (fun x : ℝ ↦ 1 + (B : ℝ) * x / (1 - x))
      ((B : ℝ) / (1 - p) ^ 2) p := by
    refine ((hasDerivAt_const p (1 : ℝ)).add (hd_num.div hd_den hp_sub.ne')).congr_deriv ?_
    field_simp [hp_sub.ne']; ring
  have hd_term1 : HasDerivAt (fun x : ℝ ↦ √(1 + (B : ℝ) * x / (1 - x)) * δ)
      ((1 / 2) * (1 + (B : ℝ) * p / (1 - p)) ^ (-(1 / 2 : ℝ)) *
        ((B : ℝ) * δ / (1 - p) ^ 2)) p := by
    refine ((hd_rat.sqrt hq1_pos.ne').mul_const δ).congr_deriv ?_
    rw [Real.rpow_neg hq1_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hq1_pos.ne', (Real.sqrt_pos.mpr hq1_pos).ne']
  have hd_quad : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * p) p := by
    refine ((hasDerivAt_id p).mul hd_den).congr_deriv ?_
    dsimp only [id]; ring
  have hd_term2 : HasDerivAt (fun x : ℝ ↦ υ₁ / √(x * (1 - x)))
      (-(1 / 2) * (1 - 2 * p) * (p - p ^ 2) ^ (-(3 / 2 : ℝ)) * υ₁) p := by
    have hdiv := (hasDerivAt_const p υ₁).div (hd_quad.sqrt hp_prod.ne')
      (Real.sqrt_pos.mpr hp_prod).ne'
    refine hdiv.congr_deriv ?_
    have hrpow : (p * (1 - p)) ^ (-(3 / 2 : ℝ)) = ((p * (1 - p)) * √(p * (1 - p)))⁻¹ := by
      rw [Real.rpow_neg hp_prod.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hp_prod, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [show p - p ^ 2 = p * (1 - p) by ring, hrpow, Real.sq_sqrt hp_prod.le]
    field_simp [hp_prod.ne', (Real.sqrt_pos.mpr hp_prod).ne']
    ring
  refine ((hd_term1.add hd_term2).add (hasDerivAt_const p υ₂)).congr_deriv ?_
  dsimp [υ₁]; ring

/-- In the noise-free regime with positive representation distortion $\delta > 0$ and nontrivial
signal/generator bound ($\rho > 0 \lor L > 0$), the DIP-SCI recovery upper bound achieves its
global minimum over $p \in (0, 1)$ at a mask probability $p^* \in (0, 1/2)$. -/
theorem noiseless_bound_minimized_lt_half {B n k : ℕ}
    (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    {δ ρ L : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hρL : 0 < ρ ∨ 0 < L) :
    ∃ p_star ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        noiselessUpperBound B n k δ ρ L p_star ≤ noiselessUpperBound B n k δ ρ L p := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  let f := noiselessUpperBound B n k δ ρ L
  let υ₁ : ℝ := 2 * ρ *
      ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ)
  let υ₂ : ℝ := (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B))
  have hf_eq : ∀ p : ℝ, f p = √(1 + (B : ℝ) * p / (1 - p)) * δ + υ₁ / √(p * (1 - p)) + υ₂ := by
    intro p; dsimp [f]; rw [noiselessUpperBound_def]; dsimp [υ₁, υ₂]; ring
  have hυ₁_pos : 0 < υ₁ := by
    rcases hρL with hρ_pos | hL_pos
    · have h1 : 0 < 2 * ρ *
          ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) := by
        positivity
      have h2 : 0 ≤ (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ) := by positivity
      dsimp [υ₁]; linarith
    · have h1 : 0 ≤ 2 * ρ *
          ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) := by
        positivity
      have h2 : 0 < (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ) := by positivity
      dsimp [υ₁]; linarith
  have hυ₂_nn : 0 ≤ υ₂ := by dsimp [υ₂]; positivity
  have h_ge_half : ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, f (1 / 2) ≤ f p := by
    intro p ⟨hp_half, hp1⟩
    have hp0 : 0 < p := by linarith
    have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
    have hrat : 1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2) ≤ 1 + (B : ℝ) * p / (1 - p) := by
      have h1 : (1 : ℝ) ≤ p / (1 - p) := (le_div_iff₀ hp_sub).mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
      norm_num
      linarith [show (B : ℝ) * (p / (1 - p)) = (B : ℝ) * p / (1 - p) by ring]
    have hterm1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrat) hδ.le
    have hprod_le : p * (1 - p) ≤ (1 / 2 : ℝ) * (1 - 1 / 2) := by
      linarith [sq_nonneg (p - 1 / 2)]
    have hterm2 := div_le_div_of_nonneg_left hυ₁_pos.le
      (Real.sqrt_pos.mpr (mul_pos hp0 hp_sub)) (Real.sqrt_le_sqrt hprod_le)
    rw [hf_eq (1 / 2), hf_eq p]; linarith
  have hf_half_nn : 0 ≤ f (1 / 2) := by rw [hf_eq (1 / 2)]; positivity
  let a : ℝ := min (1 / 4) ((υ₁ / (f (1 / 2) + 1)) ^ 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (sq_pos_of_pos (div_pos hυ₁_pos (by positivity)))
  have ha_le_quarter : a ≤ 1 / 4 := min_le_left _ _
  have h_near_zero : ∀ p ∈ Set.Ioo (0 : ℝ) a, f (1 / 2) < f p := by
    intro p ⟨hp0, hpa⟩
    have hp_sub : 0 < 1 - p := by linarith
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
    have hprod_lt : p * (1 - p) < (υ₁ / (f (1 / 2) + 1)) ^ 2 := by
      calc p * (1 - p) < p * 1 := mul_lt_mul_of_pos_left (by linarith) hp0
        _ < a := by simpa using hpa
        _ ≤ (υ₁ / (f (1 / 2) + 1)) ^ 2 := min_le_right _ _
    have hsqrt_lt : √(p * (1 - p)) < υ₁ / (f (1 / 2) + 1) :=
      (Real.sqrt_lt_sqrt hp_prod.le hprod_lt).trans_eq
        (Real.sqrt_sq (div_nonneg hυ₁_pos.le (by positivity)))
    have hdiv_gt : f (1 / 2) + 1 < υ₁ / √(p * (1 - p)) :=
      (lt_div_iff₀' (Real.sqrt_pos.mpr hp_prod)).mpr
        ((lt_div_iff₀ (by positivity : 0 < f (1 / 2) + 1)).mp hsqrt_lt)
    rw [hf_eq p]
    linarith [show 0 ≤ √(1 + (B : ℝ) * p / (1 - p)) * δ by positivity]
  have hsub_Ioo : Set.Icc a (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ⟨hpa, hp_half⟩ ↦
    ⟨lt_of_lt_of_le ha_pos hpa, by linarith⟩
  have hcont_Ioo : ContinuousOn f (Set.Ioo (0 : ℝ) 1) := fun _ hp ↦
    (hasDerivAt_noiselessUpperBound δ ρ L hp).continuousAt.continuousWithinAt
  obtain ⟨p_star, hp_star_Icc, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn
    ⟨1 / 2, ⟨ha_le_quarter.trans (by norm_num), le_rfl⟩⟩ (hcont_Ioo.mono hsub_Ioo)
  have hp_star_le_half : f p_star ≤ f (1 / 2) :=
    isMinOn_iff.mp hmin_Icc (1 / 2) ⟨ha_le_quarter.trans (by norm_num), le_rfl⟩
  have hmin_Ioo : IsMinOn f (Set.Ioo (0 : ℝ) 1) p_star := by
    rw [isMinOn_iff]
    intro p ⟨hp0, hp1⟩
    by_cases hpa : p < a
    · exact hp_star_le_half.trans (h_near_zero p ⟨hp0, hpa⟩).le
    · by_cases hphalf : p ≤ 1 / 2
      · exact isMinOn_iff.mp hmin_Icc p ⟨not_lt.mp hpa, hphalf⟩
      · exact hp_star_le_half.trans (h_ge_half p ⟨(not_le.mp hphalf).le, hp1⟩)
  have hp_star_ne_half : p_star ≠ 1 / 2 := by
    intro heq
    rw [heq] at hmin_Ioo
    have hloc : IsLocalMin f (1 / 2) :=
      hmin_Ioo.isLocalMin (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hderiv_half := hasDerivAt_noiselessUpperBound (B := B) (n := n) (k := k) δ ρ L
      (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    have hzero := hloc.hasDerivAt_eq_zero hderiv_half
    have hpos : 0 < (1 / 2) * (1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2)) ^ (-(1 / 2 : ℝ)) *
          ((B : ℝ) * δ / (1 - 1 / 2) ^ 2) -
        (1 / 2) * (1 - 2 * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) *
          (2 * ρ * ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
            (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) * (B : ℝ)) := by
      rw [show (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 by norm_num]
      simp only [mul_zero, zero_mul, sub_zero]
      have hbase_pos : 0 < 1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2) := by positivity
      positivity
    linarith
  exact ⟨p_star, ⟨lt_of_lt_of_le ha_pos hp_star_Icc.1,
    lt_of_le_of_ne hp_star_Icc.2 hp_star_ne_half⟩, isMinOn_iff.mp hmin_Ioo⟩

end MaskOptimization

end Papers.arxiv_2406_03694
