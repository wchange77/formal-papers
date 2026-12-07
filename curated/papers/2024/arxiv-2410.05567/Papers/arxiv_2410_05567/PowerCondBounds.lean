module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import Papers.arxiv_2410_05567.PowerTools

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2410_05567.BerryEsseenTools
import Papers.arxiv_2410_05567.RegressionDecomposition
import Papers.arxiv_2410_05567.SelfNormalized
import Papers.arxiv_2410_05567.SpectralEventBounds
import Papers.arxiv_2410_05567.SubgaussianMatrix

/-!
# Conditional Power Approximation Bounds (Lemmas S.20--S.22)

Formalizes the three conditional estimates needed in the proof of **Theorem 3.1** on the
good-$w$ events $\mathcal{E}_{\mathrm{prop}}$, $\mathcal{E}_3$, and
$\mathcal{E}_1 \cap \mathcal{E}_2$
(`ArxivVersionFinal.tex`, `arXiv:2410.05567v1`, Supplementary
Materials Section C).

## Main declarations

- `propPowerEta1`, `propPowerEta2Const`, `propPowerEta2`, `prob_power_approx_events_le`:
  **Lemma S.20**, conditional $Z$-probability
  bounds on $\mathcal{E}_{\eta_1}^w$ and $\mathcal{E}_{\eta_2}^w$ for
  $w_0 \in \mathcal{E}_{\mathrm{prop}}$.
- `condBerryEsseenPowerConst`, `cond_berryEsseen_of_selfNormBound`: **Lemma S.21**, conditional
  Berry--Esseen rate for $\Delta_w$ given $w_0 \in \mathcal{E}_3$.
- `gamma_bound_of_mem_E1_E2`: **Lemma S.22**, uniform
  tail-difference bound on $\Gamma_{w, \eta_1, \eta_2}(h)$ for $h \ge 0$ and
  $w_0 \in \mathcal{E}_1 \cap \mathcal{E}_2$.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 2744--2975 (Lemmas S.20--S.22).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixPCB {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Conditional Event Probabilities for $Z$ Given $w_0 \in \mathcal{E}_{\mathrm{prop}}$
(Lemma S.20) -/

section LemmaS20

/-- First perturbation threshold $\eta_1 = (C_5 + 1) \max(\sqrt{d}, \gamma) / \sqrt{n}$ in
Lemma S.20 (`arXiv:2410.05567v1` line 2747), with $C_5 + 1 = \widetilde{C}(K_z) + 4$. -/
noncomputable def propPowerEta1 (K_w K_z : ℝ) (n d : ℕ) : ℝ :=
  (matSingValConst K_z + 4) * max (Real.sqrt d) (propWGamma n K_w K_z) / Real.sqrt n

lemma propPowerEta1_def (K_w K_z : ℝ) (n d : ℕ) :
    propPowerEta1 K_w K_z n d =
      (matSingValConst K_z + 4) * max (Real.sqrt d) (propWGamma n K_w K_z) / Real.sqrt n := rfl

lemma propPowerEta1_nonneg (K_w K_z : ℝ) (n d : ℕ) : 0 ≤ propPowerEta1 K_w K_z n d := by
  rw [propPowerEta1_def]
  have hCt := matSingValConst_pos K_z
  exact div_nonneg (mul_nonneg (by linarith) (le_max_of_le_left (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)

/-- Dimensionless constant $C_2 + 1 = 6\sqrt{2}(\widetilde{C}(K_z) + 1) + 4$ for $\eta_2$ in
Lemma S.20 (`arXiv:2410.05567v1` line 2748). -/
noncomputable def propPowerEta2Const (K_z : ℝ) : ℝ :=
  6 * Real.sqrt 2 * (matSingValConst K_z + 1) + 4

lemma propPowerEta2Const_def (K_z : ℝ) :
    propPowerEta2Const K_z = 6 * Real.sqrt 2 * (matSingValConst K_z + 1) + 4 := rfl

lemma propPowerEta2Const_pos (K_z : ℝ) : 0 < propPowerEta2Const K_z := by
  rw [propPowerEta2Const_def]
  have hCt := matSingValConst_pos K_z
  positivity

/-- Second perturbation threshold $\eta_2 = (C_2 + 1) \max(d, \gamma^2) / \sqrt{n}$ in
Lemma S.20 (`arXiv:2410.05567v1` line 2748). -/
noncomputable def propPowerEta2 (K_w K_z : ℝ) (n d : ℕ) : ℝ :=
  propPowerEta2Const K_z * max (d : ℝ) (propWGamma n K_w K_z ^ 2) / Real.sqrt n

lemma propPowerEta2_def (K_w K_z : ℝ) (n d : ℕ) :
    propPowerEta2 K_w K_z n d =
      propPowerEta2Const K_z * max (d : ℝ) (propWGamma n K_w K_z ^ 2) / Real.sqrt n := rfl

lemma propPowerEta2_nonneg (K_w K_z : ℝ) (n d : ℕ) : 0 ≤ propPowerEta2 K_w K_z n d := by
  rw [propPowerEta2_def]
  have hc := propPowerEta2Const_pos K_z
  exact div_nonneg (mul_nonneg hc.le (le_max_of_le_left (Nat.cast_nonneg _)))
    (Real.sqrt_nonneg _)

private lemma max_sq_eq_sq_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ ha hab 2)]
  · rw [max_eq_left hba, max_eq_left (pow_le_pow_left₀ hb hba 2)]

private lemma inv_sqrt_one_sub_le_one_add {r : ℝ} (hr0 : 0 ≤ r) (hr12 : r ≤ 1 / 2) :
    (Real.sqrt (1 - r))⁻¹ ≤ 1 + r := by
  have hpos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  rw [← one_div, div_le_iff₀ hpos, mul_comm]
  have hsq : 1 ≤ (1 + r) ^ 2 * (1 - r) := by
    have hfac : (1 + r) ^ 2 * (1 - r) - 1 = r * (1 - r - r ^ 2) := by ring
    have hnn : 0 ≤ 1 - r - r ^ 2 := by nlinarith
    linarith [mul_nonneg hr0 hnn]
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 + r) ^ 2 * (1 - r)) := Real.sqrt_le_sqrt hsq
    _ = (1 + r) * Real.sqrt (1 - r) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    _ = Real.sqrt (1 - r) * (1 + r) := mul_comm _ _

private lemma eta_power_scalar_ineqs {n d : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {C_tilde γ : ℝ} (hCt : 0 < C_tilde) (hγ : 0 ≤ γ)
    (hδ_low : (C_tilde * Real.sqrt d + γ) / Real.sqrt n ≤ 1 / 4)
    (hdk_le : ((d : ℝ) + γ * max (Real.sqrt d) γ) / (n : ℝ) ≤ 1 / 16) :
    let δ_low := (C_tilde * Real.sqrt d + γ) / Real.sqrt n
    let L := Real.sqrt n - C_tilde * Real.sqrt d - γ
    let κ := γ * max (Real.sqrt d) γ
    let r := ((d : ℝ) + κ) / L ^ 2
    let m := max (Real.sqrt d) γ
    0 < L ∧ r ≤ 1 / 4 ∧
      (∀ p q : ℝ, 1 - r ≤ p → p ≤ 1 → 1 - δ_low ≤ q → q ≤ 1 + δ_low →
        |(Real.sqrt p)⁻¹ * q - 1| < (C_tilde + 4) * m / Real.sqrt n) ∧
      (6 * δ_low + 3 * r + (d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) <
        (6 * Real.sqrt 2 * (C_tilde + 1) + 4) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
  dsimp only
  set δ_low := (C_tilde * Real.sqrt d + γ) / Real.sqrt n
  set L := Real.sqrt n - C_tilde * Real.sqrt d - γ
  set κ := γ * max (Real.sqrt d) γ
  set r := ((d : ℝ) + κ) / L ^ 2
  set m := max (Real.sqrt d) γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.sqrt_pos.mpr hd_pos) (le_max_left _ _)
  have hm_sq : m ^ 2 = max (d : ℝ) (γ ^ 2) := by
    rw [show m = max (Real.sqrt d) γ from rfl, max_sq_eq_sq_max (Real.sqrt_nonneg _) hγ,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hκ0 : 0 ≤ κ := mul_nonneg hγ (le_max_of_le_right hγ)
  have hdk_nn : 0 ≤ (d : ℝ) + κ := add_nonneg hd_pos.le hκ0
  have hκ_le : κ ≤ m ^ 2 := by
    dsimp only [κ, m]
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_of_le_right hγ)
  have hdk_max : (d : ℝ) + κ ≤ 2 * max (d : ℝ) (γ ^ 2) := by
    have hd_m : (d : ℝ) ≤ max (d : ℝ) (γ ^ 2) := le_max_left _ _
    linarith [hm_sq]
  have hdk_sqrt_m : Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt 2 * m := by
    have hm_nn : 0 ≤ m := hm_pos.le
    calc
      Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt (2 * m ^ 2) :=
        Real.sqrt_le_sqrt (hdk_max.trans_eq (by rw [← hm_sq]))
      _ = Real.sqrt 2 * m := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hm_nn]
  have hdk_sqrt_n : Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt n / 4 := by
    have h1 : (d : ℝ) + κ ≤ (n : ℝ) / 16 := ((div_le_iff₀ hn_pos).1 hdk_le).trans_eq (by ring)
    calc
      Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt n / 4 := by
          rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hL_ge : (3 / 4 : ℝ) * Real.sqrt n ≤ L := by
    have h1 := (div_le_iff₀ hsn_pos).1 hδ_low
    dsimp only [L]
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hL2_ge : (9 / 16 : ℝ) * (n : ℝ) ≤ L ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at this
    linarith
  have hr_nn : 0 ≤ r := div_nonneg hdk_nn (sq_nonneg L)
  have hr_le_dk : r ≤ 16 / 9 * ((d : ℝ) + κ) / (n : ℝ) := by
    dsimp only [r]
    exact (div_le_div_of_nonneg_left hdk_nn (by positivity) hL2_ge).trans_eq (by ring)
  have hr_le14 : r ≤ 1 / 4 :=
    hr_le_dk.trans (by
      linarith [show 16 / 9 * ((d : ℝ) + κ) / (n : ℝ) =
        16 / 9 * (((d : ℝ) + κ) / (n : ℝ)) by ring])
  have hr_le_max : r ≤ (32 / 9 : ℝ) * max (d : ℝ) (γ ^ 2) / (n : ℝ) := by
    refine hr_le_dk.trans ?_
    have hnum : 16 / 9 * ((d : ℝ) + κ) ≤ 32 / 9 * max (d : ℝ) (γ ^ 2) := by linarith [hdk_max]
    exact div_le_div_of_nonneg_right hnum hn_pos.le
  have hm_n_le : m / Real.sqrt n ≤ 1 / 4 := by
    have hmsq_n : m ^ 2 ≤ (n : ℝ) / 16 := by
      have hdk : (d : ℝ) + κ ≤ (n : ℝ) / 16 := ((div_le_iff₀ hn_pos).1 hdk_le).trans_eq (by ring)
      have hmax_le : max (d : ℝ) (γ ^ 2) ≤ (d : ℝ) + κ := by
        refine max_le (by linarith) ?_
        have hγ_le_κ : γ ^ 2 ≤ κ := by
          dsimp only [κ]; rw [sq]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hγ
        linarith
      linarith [hm_sq]
    have hm_le : m ≤ Real.sqrt n / 4 := by
      calc
        m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_pos.le).symm
        _ ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt hmsq_n
        _ = Real.sqrt n / 4 := by
            rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    exact (div_le_iff₀ hsn_pos).mpr (by linarith)
  have hr_le_m : r ≤ m / Real.sqrt n := by
    have hmsq_div : max (d : ℝ) (γ ^ 2) / (n : ℝ) = (m / Real.sqrt n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, hm_sq]
    have h1 : r ≤ (32 / 9 : ℝ) * (m / Real.sqrt n) ^ 2 := by
      refine hr_le_max.trans_eq ?_
      rw [mul_div_assoc, hmsq_div]
    have h2 : (32 / 9 : ℝ) * (m / Real.sqrt n) ^ 2 ≤
        (32 / 9 : ℝ) * (1 / 4) * (m / Real.sqrt n) := by
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm_n_le (div_nonneg hm_pos.le hsn_pos.le)) (by positivity)
    linarith [show 0 ≤ m / Real.sqrt n by positivity]
  have hδ_le_m : δ_low ≤ (C_tilde + 1) * m / Real.sqrt n := by
    dsimp only [δ_low, m]
    have h1 : C_tilde * Real.sqrt d + γ ≤ (C_tilde + 1) * max (Real.sqrt d) γ := by
      have ha : Real.sqrt d ≤ max (Real.sqrt d) γ := le_max_left _ _
      have hb : γ ≤ max (Real.sqrt d) γ := le_max_right _ _
      nlinarith
    exact div_le_div_of_nonneg_right h1 hsn_pos.le
  refine ⟨hL_pos, hr_le14, ?_, ?_⟩
  · intro p q hp_lo hp_hi hq_lo hq_hi
    have hδ_nn : 0 ≤ δ_low := div_nonneg (by positivity) hsn_pos.le
    have hp_pos : 0 < p := by linarith
    have hinv_p_lo : 1 ≤ (Real.sqrt p)⁻¹ :=
      one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr hp_pos, Real.sqrt_le_one.mpr hp_hi⟩
    have hinv_p_hi : (Real.sqrt p)⁻¹ ≤ 1 + r :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr hp_pos) (Real.sqrt_pos.mpr (by linarith))).2
        (Real.sqrt_le_sqrt hp_lo) |>.trans (inv_sqrt_one_sub_le_one_add hr_nn (by linarith))
    have hq_pos : 0 < q := by linarith
    have hA_lo : 1 - δ_low ≤ (Real.sqrt p)⁻¹ * q := by
      calc
        1 - δ_low = 1 * (1 - δ_low) := (one_mul _).symm
        _ ≤ (Real.sqrt p)⁻¹ * q := mul_le_mul hinv_p_lo hq_lo (by linarith) (by positivity)
    have hA_hi : (Real.sqrt p)⁻¹ * q ≤ 1 + δ_low + 2 * r := by
      calc
        (Real.sqrt p)⁻¹ * q ≤ (1 + r) * (1 + δ_low) :=
          mul_le_mul hinv_p_hi hq_hi hq_pos.le (by linarith)
        _ = 1 + δ_low + r + r * δ_low := by ring
        _ ≤ 1 + δ_low + 2 * r := by nlinarith [mul_le_mul_of_nonneg_left hδ_low hr_nn]
    have habs : |(Real.sqrt p)⁻¹ * q - 1| ≤ δ_low + 2 * r :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hgap : 0 < m / Real.sqrt n := div_pos hm_pos hsn_pos
    calc
      |(Real.sqrt p)⁻¹ * q - 1| ≤ δ_low + 2 * r := habs
      _ ≤ (C_tilde + 1) * m / Real.sqrt n + 2 * (m / Real.sqrt n) :=
          add_le_add hδ_le_m (mul_le_mul_of_nonneg_left hr_le_m zero_le_two)
      _ = (C_tilde + 3) * (m / Real.sqrt n) := by ring
      _ < (C_tilde + 4) * (m / Real.sqrt n) := by linarith
      _ = (C_tilde + 4) * m / Real.sqrt n := by ring
  · have hsqrt_div_n : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
      rw [div_eq_mul_inv]
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsn_pos.ne', one_mul]
    have h6 : 6 * δ_low * Real.sqrt ((d : ℝ) + κ) ≤
        6 * Real.sqrt 2 * (C_tilde + 1) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
      calc
        6 * δ_low * Real.sqrt ((d : ℝ) + κ)
            ≤ 6 * ((C_tilde + 1) * m / Real.sqrt n) * (Real.sqrt 2 * m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hδ_le_m (by norm_num)) hdk_sqrt_m
                (Real.sqrt_nonneg _) (by positivity)
        _ = 6 * Real.sqrt 2 * (C_tilde + 1) * m ^ 2 / Real.sqrt n := by ring
        _ = 6 * Real.sqrt 2 * (C_tilde + 1) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by rw [hm_sq]
    have h3 : 3 * r * Real.sqrt ((d : ℝ) + κ) ≤
        (8 / 3 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
      calc
        3 * r * Real.sqrt ((d : ℝ) + κ)
            ≤ 3 * ((32 / 9 : ℝ) * max (d : ℝ) (γ ^ 2) / (n : ℝ)) * (Real.sqrt n / 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_le_max (by norm_num)) hdk_sqrt_n
                (Real.sqrt_nonneg _) (by positivity)
        _ = (8 / 3 : ℝ) * max (d : ℝ) (γ ^ 2) * (Real.sqrt n / (n : ℝ)) := by ring
        _ = (8 / 3 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by rw [hsqrt_div_n]; ring
    have hd_term : ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) ≤
        (1 / 4 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
      calc
        ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ)
            ≤ (max (d : ℝ) (γ ^ 2) / n) * (Real.sqrt n / 4) :=
              mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
                hdk_sqrt_n (Real.sqrt_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * max (d : ℝ) (γ ^ 2) * (Real.sqrt n / (n : ℝ)) := by ring
        _ = (1 / 4 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by rw [hsqrt_div_n]; ring
    have hmax_pos : 0 < max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
      rw [← hm_sq]; exact div_pos (sq_pos_of_pos hm_pos) hsn_pos
    have hcomb :
        6 * δ_low * Real.sqrt ((d : ℝ) + κ) + 3 * r * Real.sqrt ((d : ℝ) + κ) +
          ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) ≤
        (6 * Real.sqrt 2 * (C_tilde + 1) + 8 / 3 + 1 / 4) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
      have hrw : (6 * Real.sqrt 2 * (C_tilde + 1) + 8 / 3 + 1 / 4) * max (d : ℝ) (γ ^ 2) /
            Real.sqrt n =
          6 * Real.sqrt 2 * (C_tilde + 1) * max (d : ℝ) (γ ^ 2) / Real.sqrt n +
            (8 / 3 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n +
            (1 / 4 : ℝ) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by ring
      linarith
    calc
      (6 * δ_low + 3 * r + (d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ)
          = 6 * δ_low * Real.sqrt ((d : ℝ) + κ) + 3 * r * Real.sqrt ((d : ℝ) + κ) +
              ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) := by ring
      _ ≤ (6 * Real.sqrt 2 * (C_tilde + 1) + 8 / 3 + 1 / 4) * max (d : ℝ) (γ ^ 2) /
            Real.sqrt n := hcomb
      _ < (6 * Real.sqrt 2 * (C_tilde + 1) + 4) * max (d : ℝ) (γ ^ 2) / Real.sqrt n := by
            have hdiff : (6 * Real.sqrt 2 * (C_tilde + 1) + 4) * max (d : ℝ) (γ ^ 2) /
                  Real.sqrt n -
                (6 * Real.sqrt 2 * (C_tilde + 1) + 8 / 3 + 1 / 4) * max (d : ℝ) (γ ^ 2) /
                  Real.sqrt n =
                (13 / 12 : ℝ) * (max (d : ℝ) (γ ^ 2) / Real.sqrt n) := by ring
            have hgap : 0 < (13 / 12 : ℝ) * (max (d : ℝ) (γ ^ 2) / Real.sqrt n) :=
              mul_pos (by norm_num) hmax_pos
            linarith

private lemma tendsto_log_div_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr
    (f₂ := fun x : ℝ ↦ Real.log x / x) fun x ↦ by simp).comp tendsto_natCast_atTop_atTop

private lemma tendsto_div_natCast_of_o_sqrt {d : ℕ → ℕ}
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hm : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt n * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using hd.mul h_inv
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hn_pos.le, ← div_eq_mul_inv]

private lemma prob_power_approx_events_le_aux {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n)
    (hδ_low : (matSingValConst K_z * Real.sqrt (d n) + propWGamma n K_w K_z) /
      Real.sqrt n ≤ 1 / 4)
    (hdk_le : ((d n : ℝ) + propWGamma n K_w K_z *
      max (Real.sqrt (d n)) (propWGamma n K_w K_z)) / (n : ℝ) ≤ 1 / 16)
    (hdn : (d n : ℝ) / (n : ℝ) ≤ 1 / 4)
    {w₀ : Fin n → ℝ}
    (hw₀ : w₀ ∈ propWEvent (V n) (σ n) K_w K_z V_lo V_up
      ((h.V_posDef n hn).isHermitian.minEigenvalue))
    (j : Fin (d n)) {h_alt : ℝ} (hh : 0 < h_alt) (β : Fin (d n) → ℝ)
    (hβj : β j = h_alt * Real.sqrt (σ n ^ 2 * (SigmaX n)⁻¹ j j / ((n : ℝ) - (d n : ℝ)))) :
    let η₁ := propPowerEta1 K_w K_z n (d n)
    let η₂ := propPowerEta2 K_w K_z n (d n)
    (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} ≤
        5 / Real.sqrt n ∧
      (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} ≤
        5 / Real.sqrt n := by
  dsimp only
  have : NeZero (d n) := ⟨(h.d_pos n hn).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hd_lt := h.d_lt hn
  have hV := h.V_posDef n hn
  have hSigma := h.SigmaX_posDef n hn
  have hσ := h.σ_pos n hn
  have hε₀ : σ n • (CFC.sqrt (V n) *ᵥ w₀) ≠ 0 :=
    eps_ne_zero_of_mem_propWEvent hn1 hV hσ.ne' hw₀
  set v₀ := selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀))
  have hv₀_norm : ‖WithLp.toLp 2 v₀‖ = 1 := norm_selfNormErrorVec hε₀
  set C_tilde := matSingValConst K_z
  set c₁ := matSingValExpConst K_z
  set c₂ := vtZZtvExpConst K_z
  set γ := propWGamma n K_w K_z
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  have hc₁_pos : 0 < c₁ := matSingValExpConst_pos K_z
  have hc₂_pos : 0 < c₂ := vtZZtvExpConst_pos K_z
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hγ_lt : γ < Real.sqrt n - C_tilde * Real.sqrt (d n) := by
    have := (div_le_iff₀ hsn_pos).1 hδ_low; linarith
  have hbadZ := prob_goodZ_compl_le hn1 h.K_z_pos (h.Z_meas n hn) (h.Z_indep n hn)
    (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn) (h.gramZ_nonsing_ae n hn) hv₀_norm hγ_nn
    hγ_lt
  have hγ_sq : γ ^ 2 = propWC5 K_w K_z * Real.log n :=
    Real.sq_sqrt (mul_nonneg (propWC5_pos K_w K_z).le hlog_nn)
  have hc₅_lb : 1 / (2 * min c₁ c₂) ≤ propWC5 K_w K_z := le_max_left _ _
  have hexp_le_inv (c : ℝ) (hc : min c₁ c₂ ≤ c) : Real.exp (-c * γ ^ 2) ≤ (Real.sqrt n)⁻¹ := by
    have hexp_sqn : Real.exp (-((1 / 2 : ℝ) * Real.log n)) = (Real.sqrt n)⁻¹ := by
      rw [show -((1 / 2 : ℝ) * Real.log n) = Real.log n * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    rw [← hexp_sqn]
    refine Real.exp_le_exp.mpr ?_
    have h2m : 0 < 2 * min c₁ c₂ := by positivity
    have hmin_nn : 0 ≤ min c₁ c₂ := (lt_min hc₁_pos hc₂_pos).le
    have h12 : 1 / 2 ≤ c * propWC5 K_w K_z := by
      calc
        1 / 2 = min c₁ c₂ * (1 / (2 * min c₁ c₂)) := by field_simp [h2m.ne']
        _ ≤ c * propWC5 K_w K_z :=
            mul_le_mul hc hc₅_lb (by positivity) (hmin_nn.trans hc)
    rw [hγ_sq]
    nlinarith
  have hbadZ_5 :
      (P n).real {ω | ¬ (IsUnit (ProbabilityTheory.gramMatrix (Z n ω)) ∧
          (Real.sqrt n + C_tilde * Real.sqrt (d n) + γ) ^ (-2 : ℝ) ≤
            (isHermitian_inv_gramMatrix (Z n ω)).minEigenvalue ∧
          (isHermitian_inv_gramMatrix (Z n ω)).maxEigenvalue ≤
            (Real.sqrt n - C_tilde * Real.sqrt (d n) - γ) ^ (-2 : ℝ) ∧
          v₀ ⬝ᵥ ((Z n ω * (Z n ω)ᵀ) *ᵥ v₀) ≤ (d n : ℝ) + γ * max (Real.sqrt (d n)) γ)} ≤
        5 / Real.sqrt n := by
    have he1 := hexp_le_inv c₁ (min_le_left _ _)
    have he2 := hexp_le_inv c₂ (min_le_right _ _)
    rw [div_eq_mul_inv]
    linarith
  obtain ⟨hL_pos, hr_le, hA_lt, hT_lt⟩ := eta_power_scalar_ineqs (h.d_pos n hn) hn1 hCt_pos
    hγ_nn hδ_low hdk_le
  set η₁ := propPowerEta1 K_w K_z n (d n)
  set η₂ := propPowerEta2 K_w K_z n (d n)
  set goodZ : Set (Matrix (Fin n) (Fin (d n)) ℝ) :=
    {Z₀ | IsUnit (ProbabilityTheory.gramMatrix Z₀) ∧
      (Real.sqrt n + C_tilde * Real.sqrt (d n) + γ) ^ (-2 : ℝ) ≤
        (isHermitian_inv_gramMatrix Z₀).minEigenvalue ∧
      (isHermitian_inv_gramMatrix Z₀).maxEigenvalue ≤
        (Real.sqrt n - C_tilde * Real.sqrt (d n) - γ) ^ (-2 : ℝ) ∧
      v₀ ⬝ᵥ ((Z₀ * Z₀ᵀ) *ᵥ v₀) ≤ (d n : ℝ) + γ * max (Real.sqrt (d n)) γ}
  have hδ_pos : 0 < errorQuadStat (V n) w₀ := by
    have hlam_pos := hV.minEigenvalue_pos
    have hw_nn : 0 < w₀ ⬝ᵥ w₀ := lt_of_lt_of_le (by positivity) hw₀.1.le
    have hquad := hV.isHermitian.minEigenvalue_mul_dotProduct_le w₀
    rw [errorQuadStat_def]
    exact div_pos (lt_of_lt_of_le (mul_pos hlam_pos hw_nn) hquad) hn_pos
  have hsub₁ : {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} ⊆
      {ω | Z n ω ∉ goodZ} := by
    intro ω hmem hgood
    rcases hgood with ⟨hZ_unit, hmin_eig, hmax_eig, hvtZZtv⟩
    have hgb := goodZ_approx_bounds hd_lt hSigma hZ_unit hε₀ j hCt_pos.le hγ_nn
      (mul_nonneg hγ_nn (le_max_of_le_right hγ_nn)) hL_pos hδ_low hr_le hdn hmin_eig hmax_eig
      hvtZZtv
    dsimp only at hgb
    have hres_nz : v₀ ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v₀) ≠ 0 := by
      have := hgb.1; linarith
    have hβ_dec := beta_div_olsStdErr_eq_decomp hd_lt hSigma hZ_unit hV hσ hε₀ hres_nz β j h_alt
      hβj
    dsimp only at hβ_dec
    set A := (Real.sqrt (v₀ ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v₀)))⁻¹ *
      (Real.sqrt ((n : ℝ) *
        (unitCovariateDir (SigmaX n) j ⬝ᵥ ((ProbabilityTheory.gramMatrix (Z n ω))⁻¹ *ᵥ
          unitCovariateDir (SigmaX n) j))))⁻¹
    have hdiff_eq :
        β j / olsStdErr (Z n ω * CFC.sqrt (SigmaX n))
            ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w₀)) j -
          h_alt / Real.sqrt (errorQuadStat (V n) w₀) =
        (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) * (A - 1) := by
      rw [hβ_dec]
      dsimp only [A, v₀]
      ring
    have hA_b := hA_lt (v₀ ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v₀))
      (Real.sqrt ((n : ℝ) *
        (unitCovariateDir (SigmaX n) j ⬝ᵥ ((ProbabilityTheory.gramMatrix (Z n ω))⁻¹ *ᵥ
          unitCovariateDir (SigmaX n) j))))⁻¹
      hgb.1 hgb.2.1 hgb.2.2.1 hgb.2.2.2.1
    have hhs_pos : 0 < h_alt / Real.sqrt (errorQuadStat (V n) w₀) :=
      div_pos hh (Real.sqrt_pos.mpr hδ_pos)
    have hmem' : η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) ≤
        (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) * |A - 1| := by
      rw [← abs_of_pos hhs_pos, ← abs_mul, ← hdiff_eq]
      rw [abs_of_pos hhs_pos]
      exact hmem
    have hA_ge : η₁ ≤ |A - 1| := by nlinarith
    have : |A - 1| < η₁ := hA_b
    linarith
  have hsub₂ : {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} ⊆
      {ω | Z n ω ∉ goodZ} := by
    intro ω hmem hgood
    rcases hgood with ⟨hZ_unit, hmin_eig, hmax_eig, hvtZZtv⟩
    have hgb := goodZ_approx_bounds hd_lt hSigma hZ_unit hε₀ j hCt_pos.le hγ_nn
      (mul_nonneg hγ_nn (le_max_of_le_right hγ_nn)) hL_pos hδ_low hr_le hdn hmin_eig hmax_eig
      hvtZZtv
    dsimp only at hgb
    have hres_nz : v₀ ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v₀) ≠ 0 := by
      have := hgb.1; linarith
    have hT_eq := olsTStat_eq_decomp hd_lt hSigma hZ_unit hε₀ hres_nz β j
    dsimp only at hT_eq
    have hmem' : η₂ ≤ |olsTStat (Z n ω * CFC.sqrt (SigmaX n))
        ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w₀)) β j -
      unitCovariateDir (SigmaX n) j ⬝ᵥ ((Z n ω)ᵀ *ᵥ v₀)| := hmem
    rw [hT_eq] at hmem'
    have hTS_le := hgb.2.2.2.2
    have hlt : (6 * ((C_tilde * Real.sqrt (d n) + γ) / Real.sqrt n) +
        3 * (((d n : ℝ) + γ * max (Real.sqrt (d n)) γ) /
          (Real.sqrt n - C_tilde * Real.sqrt (d n) - γ) ^ 2) + (d n : ℝ) / n) *
        Real.sqrt ((d n : ℝ) + γ * max (Real.sqrt (d n)) γ) < η₂ := hT_lt
    linarith
  have heq_bad : {ω | Z n ω ∉ goodZ} = {ω | ¬ (IsUnit (ProbabilityTheory.gramMatrix (Z n ω)) ∧
      (Real.sqrt n + C_tilde * Real.sqrt (d n) + γ) ^ (-2 : ℝ) ≤
        (isHermitian_inv_gramMatrix (Z n ω)).minEigenvalue ∧
      (isHermitian_inv_gramMatrix (Z n ω)).maxEigenvalue ≤
        (Real.sqrt n - C_tilde * Real.sqrt (d n) - γ) ^ (-2 : ℝ) ∧
      v₀ ⬝ᵥ ((Z n ω * (Z n ω)ᵀ) *ᵥ v₀) ≤ (d n : ℝ) + γ * max (Real.sqrt (d n)) γ)} := rfl
  rw [← heq_bad] at hbadZ_5
  exact ⟨(measureReal_mono hsub₁ (measure_ne_top _ _)).trans hbadZ_5,
    (measureReal_mono hsub₂ (measure_ne_top _ _)).trans hbadZ_5⟩

/-- **Lemma S.20** (`\label{lemma: E_delta1^w adn E_delta1^w given w}`, `arXiv:2410.05567v1`
lines 2744--2863): under Assumption 1 (`RegularityConditions`), there exists $N \ge n_0$ such
that for all $n \ge N$, $w_0 \in \mathcal{E}_{\mathrm{prop}}$, $j$, and $h > 0$, both conditional
$Z$-events $\mathcal{E}_{\eta_1}^{w_0}$ and $\mathcal{E}_{\eta_2}^{w_0}$ have probability at most
$5 / \sqrt{n}$. -/
theorem prob_power_approx_events_le {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) :
    ∃ N : ℕ, ∃ hN : n₀ ≤ N, ∀ (n : ℕ) [NeZero n] (hn : N ≤ n),
      ∀ {w₀ : Fin n → ℝ},
        w₀ ∈ propWEvent (V n) (σ n) K_w K_z V_lo V_up
          ((h.V_posDef n (hN.trans hn)).isHermitian.minEigenvalue) →
        ∀ (j : Fin (d n)) {h_alt : ℝ}, 0 < h_alt → ∀ (β : Fin (d n) → ℝ),
          β j = h_alt * Real.sqrt (σ n ^ 2 * (SigmaX n)⁻¹ j j / ((n : ℝ) - (d n : ℝ))) →
          let η₁ := propPowerEta1 K_w K_z n (d n)
          let η₂ := propPowerEta2 K_w K_z n (d n)
          (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} ≤
              5 / Real.sqrt n ∧
            (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} ≤
              5 / Real.sqrt n := by
  set C_tilde := matSingValConst K_z
  set c₅ := propWC5 K_w K_z
  have hc₅_pos : 0 < c₅ := propWC5_pos K_w K_z
  have ht_d := h.d_o_sqrt
  have ht_log := tendsto_log_div_natCast_atTop
  have ht_dn := tendsto_div_natCast_of_o_sqrt ht_d
  have ht_lg : Tendsto (fun n : ℕ ↦ Real.sqrt (c₅ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht_log)
  have ht_sum : Tendsto (fun n : ℕ ↦
      C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n) +
        Real.sqrt (c₅ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht_d))
    simpa using h1.add ht_lg
  have ht_dk : Tendsto (fun n : ℕ ↦
      (d n : ℝ) / (n : ℝ) + Real.sqrt (c₅ * (Real.log n / (n : ℝ))) *
        max (Real.sqrt ((d n : ℝ) / (n : ℝ))) (Real.sqrt (c₅ * (Real.log n / (n : ℝ)))))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((d n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_dn
    simpa [max_self] using ht_dn.add (ht_lg.mul (hsq.max ht_lg))
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (ht_sum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (ht_dk.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.1 (ht_dn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let N : ℕ := max n₀ (max N₁ (max N₂ N₃))
  refine ⟨N, le_max_left _ _, fun n _ hn w₀ hw₀ j h_alt hh β hβj ↦ ?_⟩
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  set γ := propWGamma n K_w K_z
  have hδ_low : (C_tilde * Real.sqrt (d n) + γ) / Real.sqrt n ≤ 1 / 4 := by
    have h1_step := hN₁ n (by omega)
    have hrew : (C_tilde * Real.sqrt (d n) + γ) / Real.sqrt n =
        C_tilde * Real.sqrt ((d n : ℝ) / n) + Real.sqrt (c₅ * (Real.log n / (n : ℝ))) := by
      rw [add_div, mul_div_assoc, ← Real.sqrt_div (Nat.cast_nonneg (d n)) n,
        show γ = Real.sqrt (c₅ * Real.log n) from rfl,
        ← Real.sqrt_div (mul_nonneg hc₅_pos.le hlog_nn) n, mul_div_assoc]
    have hdn_le : (d n : ℝ) / n ≤ (d n : ℝ) / Real.sqrt n := by
      have : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith only [this]⟩
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsn_pos this
    calc
      (C_tilde * Real.sqrt (d n) + γ) / Real.sqrt n
          = C_tilde * Real.sqrt ((d n : ℝ) / n) + Real.sqrt (c₅ * (Real.log n / (n : ℝ))) := hrew
      _ ≤ C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n) +
            Real.sqrt (c₅ * (Real.log n / (n : ℝ))) := by gcongr
      _ ≤ 1 / 4 := h1_step.le
  have hdk_le : ((d n : ℝ) + γ * max (Real.sqrt (d n)) γ) / (n : ℝ) ≤ 1 / 16 := by
    have h2_step := hN₂ n (by omega)
    have hrew : ((d n : ℝ) + γ * max (Real.sqrt (d n)) γ) / (n : ℝ) =
        (d n : ℝ) / (n : ℝ) + Real.sqrt (c₅ * (Real.log n / (n : ℝ))) *
          max (Real.sqrt ((d n : ℝ) / (n : ℝ))) (Real.sqrt (c₅ * (Real.log n / (n : ℝ)))) := by
      have hγ_eq : γ / Real.sqrt n = Real.sqrt (c₅ * (Real.log n / (n : ℝ))) := by
        dsimp only [γ]
        rw [propWGamma_def, ← Real.sqrt_div (mul_nonneg hc₅_pos.le hlog_nn) n, mul_div_assoc]
      have hd_eq : Real.sqrt (d n) / Real.sqrt n = Real.sqrt ((d n : ℝ) / (n : ℝ)) :=
        (Real.sqrt_div (Nat.cast_nonneg (d n)) n).symm
      have hmax_div : max (Real.sqrt (d n)) γ / Real.sqrt n =
          max (Real.sqrt (d n) / Real.sqrt n) (γ / Real.sqrt n) := by
        rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hsn_pos.le),
          ← div_eq_mul_inv, ← div_eq_mul_inv]
      rw [add_div, show γ * max (Real.sqrt (d n)) γ / (n : ℝ) =
          (γ / Real.sqrt n) * (max (Real.sqrt (d n)) γ / Real.sqrt n) by
        rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le], hmax_div, hγ_eq, hd_eq]
    rw [hrew]; exact h2_step.le
  have hdn : (d n : ℝ) / (n : ℝ) ≤ 1 / 4 := (hN₃ n (by omega)).le
  exact prob_power_approx_events_le_aux h ((le_max_left n₀ _).trans hn)
    hδ_low hdk_le hdn hw₀ j hh β hβj

end LemmaS20

/-! ### 2. Conditional Berry--Esseen Bound $\Delta_w$ on $\mathcal{E}_3$ (Lemma S.21) -/

section LemmaS21

/-- Leading constant for the conditional Berry--Esseen bound on $\Delta_w$ in Lemma S.21. -/
noncomputable def condBerryEsseenPowerConst (K_w K_z V_lo V_up : ℝ) : ℝ :=
  81 * (Real.sqrt 48 * K_z) ^ 3 * (3 / (2 * selfNormTailConst K_w V_lo V_up)) ^ (3 / 2 : ℝ)

lemma condBerryEsseenPowerConst_def (K_w K_z V_lo V_up : ℝ) :
    condBerryEsseenPowerConst K_w K_z V_lo V_up =
      81 * (Real.sqrt 48 * K_z) ^ 3 *
        (3 / (2 * selfNormTailConst K_w V_lo V_up)) ^ (3 / 2 : ℝ) := rfl

lemma condBerryEsseenPowerConst_pos {K_w K_z V_lo V_up : ℝ} (hKw : 0 < K_w) (hKz : 0 < K_z)
    (hVlo : 0 < V_lo) (hVup : 0 < V_up) : 0 < condBerryEsseenPowerConst K_w K_z V_lo V_up := by
  have hc := selfNormTailConst_pos hKw hVlo hVup
  rw [condBerryEsseenPowerConst_def]
  positivity

/-- **Lemma S.21** (`\label{lemma: berry esseen bd conditional on E_2^c}`, `arXiv:2410.05567v1`
lines 2867--2883): for $w_0 \ne 0$ satisfying $w_0 \in \mathcal{E}_3$, the conditional
Berry--Esseen supremum $\Delta_{w_0}$ satisfies
$\Delta_{w_0} \le C_{\Delta} \lambda_{\min}^{-3/2}(V_n) (\log n)^{3/2} n^{-1/2}$. -/
theorem cond_berryEsseen_of_selfNormBound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) (j : Fin (d n)) {w₀ : Fin n → ℝ}
    (hw₀_ne : w₀ ≠ 0)
    (hw₀_E3 : ∀ i : Fin n, |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀)) i| ≤
      Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up *
        (h.V_posDef n hn).isHermitian.minEigenvalue)) * Real.sqrt (Real.log n / n)) :
    condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ ≤
      condBerryEsseenPowerConst K_w K_z V_lo V_up *
        (h.V_posDef n hn).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
        (Real.log n) ^ (3 / 2 : ℝ) * (Real.sqrt n)⁻¹ := by
  have : IsProbabilityMeasure (P n) := h.prob n hn
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hV := h.V_posDef n hn
  have hSigma := h.SigmaX_posDef n hn
  have hσ := h.σ_pos n hn
  have hKz := h.K_z_pos
  have hε₀ : σ n • (CFC.sqrt (V n) *ᵥ w₀) ≠ 0 := by
    intro h0
    apply hw₀_ne
    have hmul := (smul_eq_zero.mp h0).resolve_left hσ.ne'
    have hS_unit : IsUnit (CFC.sqrt (V n)) := hV.posDef_cfc_sqrt.isUnit
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hS_unit)
      (by simpa [Matrix.mulVec_zero] using hmul)
  set c := selfNormTailConst K_w V_lo V_up
  set lamMin := hV.isHermitian.minEigenvalue
  have hc_pos : 0 < c := selfNormTailConst_pos h.K_w_pos h.V_lo_pos h.V_up_pos
  have hlam_pos : 0 < lamMin := hV.minEigenvalue_pos
  have hbe := deltaBerryEsseenBound_of_vec hKz (h.Z_meas n hn) (h.Z_indep n hn)
    (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn) (norm_unitCovariateDir hSigma j)
    (norm_selfNormErrorVec hε₀)
  change condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ ≤ _ at hbe
  set B := Real.sqrt (3 / (2 * c * lamMin)) * Real.sqrt (Real.log n / n)
  have hcube_term (i : Fin n) :
      |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀)) i| ^ 3 ≤ B ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (hw₀_E3 i) 3
  have hB_cube :
      B ^ 3 = (3 / (2 * c)) ^ (3 / 2 : ℝ) * lamMin ^ (-(3 / 2 : ℝ)) *
        (Real.log n) ^ (3 / 2 : ℝ) * ((n : ℝ) * Real.sqrt n)⁻¹ := by
    have hrpow3 (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
      norm_num
    have hsplit : 3 / (2 * c * lamMin) = (3 / (2 * c)) * lamMin⁻¹ := by
      field_simp [hc_pos.ne', hlam_pos.ne']
    have hinv_lam : (lamMin⁻¹) ^ (3 / 2 : ℝ) = lamMin ^ (-(3 / 2 : ℝ)) := by
      rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
    have h_n32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    rw [show B = Real.sqrt (3 / (2 * c * lamMin)) * Real.sqrt (Real.log n / n) from rfl,
      mul_pow, hrpow3 _ (by positivity), hrpow3 _ (by positivity), hsplit,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hlam_pos.le),
      hinv_lam, Real.div_rpow hlog_nn hn_pos.le, h_n32]
    ring
  have hsum :
      ∑ i : Fin n, |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀)) i| ^ 3 ≤
        (3 / (2 * c)) ^ (3 / 2 : ℝ) * lamMin ^ (-(3 / 2 : ℝ)) *
          (Real.log n) ^ (3 / 2 : ℝ) * (Real.sqrt n)⁻¹ := by
    calc
      ∑ i : Fin n, |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀)) i| ^ 3
          ≤ ∑ _i : Fin n, B ^ 3 := Finset.sum_le_sum fun i _ ↦ hcube_term i
      _ = (n : ℝ) * B ^ 3 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (3 / (2 * c)) ^ (3 / 2 : ℝ) * lamMin ^ (-(3 / 2 : ℝ)) *
            (Real.log n) ^ (3 / 2 : ℝ) * (Real.sqrt n)⁻¹ := by
          rw [hB_cube]
          field_simp [hn_pos.ne', hsn_pos.ne']
  refine hbe.trans ?_
  calc
    81 * (Real.sqrt 48 * K_z) ^ 3 *
        ∑ i : Fin n, |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀)) i| ^ 3
        ≤ 81 * (Real.sqrt 48 * K_z) ^ 3 *
            ((3 / (2 * c)) ^ (3 / 2 : ℝ) * lamMin ^ (-(3 / 2 : ℝ)) *
              (Real.log n) ^ (3 / 2 : ℝ) * (Real.sqrt n)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = condBerryEsseenPowerConst K_w K_z V_lo V_up *
          lamMin ^ (-(3 / 2 : ℝ)) * (Real.log n) ^ (3 / 2 : ℝ) * (Real.sqrt n)⁻¹ := by
          rw [condBerryEsseenPowerConst_def]; ring

end LemmaS21

/-! ### 3. Bounding $\Gamma_{w, \eta_1, \eta_2}(h)$ on $\mathcal{E}_1 \cap \mathcal{E}_2$
(Lemma S.22) -/

section LemmaS22

private lemma gamma_bound_of_mem_E1_E2_aux {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) (hn3 : 3 ≤ n)
    {w₀ : Fin n → ℝ}
    (hw₀_E1 : (n : ℝ) / 2 < w₀ ⬝ᵥ w₀)
    (hw₀_E2 : w₀ ⬝ᵥ (V n *ᵥ w₀) - (n : ℝ) < propWGamma n K_w K_z ^ 2 * (n : ℝ))
    {zα : ℝ} (hza_log : 0 ≤ zα + Real.sqrt (Real.log n))
    (h_eta1_le : propPowerEta1 K_w K_z n (d n) ≤ 1 / 2)
    (h_eta2_le : propPowerEta2 K_w K_z n (d n) ≤ max (Real.sqrt (d n)) (propWGamma n K_w K_z))
    {h_alt : ℝ} (hh : 0 ≤ h_alt) :
    let γ := propWGamma n K_w K_z
    let η₁ := propPowerEta1 K_w K_z n (d n)
    let η₂ := propPowerEta2 K_w K_z n (d n)
    let lamMin := (h.V_posDef n hn).isHermitian.minEigenvalue
    gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀ ≤
      Real.sqrt (2 / π) *
        (2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
          (zα + Real.sqrt (Real.log n) + max (Real.sqrt (d n)) γ) * η₁ + η₂) := by
  dsimp only
  set γ := propWGamma n K_w K_z
  set η₁ := propPowerEta1 K_w K_z n (d n)
  set η₂ := propPowerEta2 K_w K_z n (d n)
  set lamMin := (h.V_posDef n hn).isHermitian.minEigenvalue
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr NeZero.one_le
  have hlog_ge : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hexp : Real.exp 1 ≤ n := le_trans (by linarith [Real.exp_one_lt_d9]) h3
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).2 hexp
  have hlog_nn : 0 ≤ Real.log n := zero_le_one.trans hlog_ge
  have hslog_ge : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr hlog_ge
  have hslog_pos : 0 < Real.sqrt (Real.log n) := by linarith
  have hV := h.V_posDef n hn
  have hlam_pos : 0 < lamMin := hV.minEigenvalue_pos
  have hδ_lo : lamMin / 2 < errorQuadStat (V n) w₀ := by
    have hquad := hV.isHermitian.minEigenvalue_mul_dotProduct_le w₀
    rw [errorQuadStat_def]
    calc
      lamMin / 2 = lamMin * ((n : ℝ) / 2) / n := by field_simp [hn_pos.ne']
      _ < lamMin * (w₀ ⬝ᵥ w₀) / n :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hw₀_E1 hlam_pos) hn_pos
      _ ≤ (w₀ ⬝ᵥ (V n *ᵥ w₀)) / n := div_le_div_of_nonneg_right hquad hn_pos.le
  have hδ_pos : 0 < errorQuadStat (V n) w₀ := lt_trans (half_pos hlam_pos) hδ_lo
  have hδ_hi : errorQuadStat (V n) w₀ < 1 + γ ^ 2 := by
    rw [errorQuadStat_def, div_lt_iff₀ hn_pos]
    linarith
  have hsqrt_δ_hi : Real.sqrt (errorQuadStat (V n) w₀) < Real.sqrt (1 + γ ^ 2) :=
    Real.sqrt_lt_sqrt hδ_pos.le hδ_hi
  have hsqrt_δ_lo : Real.sqrt (lamMin / 2) < Real.sqrt (errorQuadStat (V n) w₀) :=
    Real.sqrt_lt_sqrt (by positivity) hδ_lo
  set m := max (Real.sqrt (d n)) γ
  have hm_nn : 0 ≤ m := le_max_of_le_left (Real.sqrt_nonneg _)
  have hlin_nn : 0 ≤ zα + Real.sqrt (Real.log n) + m := add_nonneg hza_log hm_nn
  set τ := 2 * Real.sqrt (1 + γ ^ 2) * (zα + Real.sqrt (Real.log n) + m)
  have hτ_nn : 0 ≤ τ := mul_nonneg (by positivity) hlin_nn
  rcases le_or_gt τ h_alt with h_big | h_small
  · have hs_ge : (1 / 2 : ℝ) * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) ≥
        zα + Real.sqrt (Real.log n) + m := by
      have h2 : zα + Real.sqrt (Real.log n) + m ≤ h_alt / (2 * Real.sqrt (1 + γ ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [τ] at h_big
        linarith
      have h3 : h_alt / (2 * Real.sqrt (1 + γ ^ 2)) ≤
          h_alt / (2 * Real.sqrt (errorQuadStat (V n) w₀)) :=
        div_le_div_of_nonneg_left hh (by positivity) (by linarith)
      linarith [show (1 / 2 : ℝ) * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) =
        h_alt / (2 * Real.sqrt (errorQuadStat (V n) w₀)) by ring]
    have hη₁_s : (1 - η₁) * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) ≥
        (1 / 2 : ℝ) * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hh (Real.sqrt_nonneg _))
    have harg : zα - h_alt / Real.sqrt (errorQuadStat (V n) w₀) +
        η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) + η₂ ≤ -Real.sqrt (Real.log n) := by
      linarith
    have hΓ_le : gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀ ≤
        stdNormalTail (Real.sqrt (Real.log n)) := by
      rw [gammaPowerTerm_def]
      have h1 : stdNormalTail (zα - h_alt / Real.sqrt (errorQuadStat (V n) w₀) -
          η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) - η₂) ≤ 1 := stdNormalTail_le_one _
      have h2 : stdNormalTail (-Real.sqrt (Real.log n)) ≤
          stdNormalTail (zα - h_alt / Real.sqrt (errorQuadStat (V n) w₀) +
            η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) w₀)) + η₂) :=
        antitone_stdNormalTail harg
      have h3 : 1 - stdNormalTail (-Real.sqrt (Real.log n)) =
          stdNormalTail (Real.sqrt (Real.log n)) := by
        rw [stdNormalTail_neg, stdNormalTail_def]
      linarith
    have hmills := stdNormalTail_le_div_mul_pdf hslog_pos
    have hpdf : stdNormalPdf (Real.sqrt (Real.log n)) =
        (Real.sqrt (2 * π))⁻¹ * (Real.sqrt n)⁻¹ := by
      rw [stdNormalPdf_def, gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [Real.sq_sqrt hlog_nn, show -Real.log n / 2 = Real.log n * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    have htail_bd : stdNormalTail (Real.sqrt (Real.log n)) ≤ Real.sqrt (2 / π) * η₂ := by
      rw [hpdf] at hmills
      have h2pi_pos : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
      have h_coef : (1 / Real.sqrt (Real.log n)) * (Real.sqrt (2 * π))⁻¹ ≤
          Real.sqrt (2 / π) := by
        have h_1 : 1 / Real.sqrt (Real.log n) ≤ 1 := div_le_one_of_le₀ hslog_ge (by positivity)
        have h_2 : (Real.sqrt (2 * π))⁻¹ ≤ Real.sqrt (2 / π) := by
          rw [Real.sqrt_mul zero_le_two, mul_inv, Real.sqrt_div zero_le_two]
          have h2le : (Real.sqrt 2)⁻¹ ≤ Real.sqrt 2 := by
            rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr zero_lt_two),
              Real.mul_self_sqrt zero_le_two]
            norm_num
          exact mul_le_mul_of_nonneg_right h2le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        calc
          (1 / Real.sqrt (Real.log n)) * (Real.sqrt (2 * π))⁻¹
              ≤ 1 * (Real.sqrt (2 * π))⁻¹ := mul_le_mul_of_nonneg_right h_1 (by positivity)
          _ = (Real.sqrt (2 * π))⁻¹ := one_mul _
          _ ≤ Real.sqrt (2 / π) := h_2
      have hη₂_ge : (Real.sqrt n)⁻¹ ≤ η₂ := by
        dsimp only [η₂, propPowerEta2]
        have hc_ge : 1 ≤ propPowerEta2Const K_z := by
          rw [propPowerEta2Const_def]
          linarith [show 0 ≤ 6 * Real.sqrt 2 * (matSingValConst K_z + 1)
            by positivity [matSingValConst_pos K_z]]
        have hd_ge : 1 ≤ (d n : ℝ) := by exact_mod_cast h.d_pos n hn
        have hm_ge : 1 ≤ max (d n : ℝ) (γ ^ 2) := le_max_of_le_left hd_ge
        calc
          (Real.sqrt n)⁻¹ = 1 * (Real.sqrt n)⁻¹ := (one_mul _).symm
          _ ≤ (propPowerEta2Const K_z * max (d n : ℝ) (γ ^ 2)) * (Real.sqrt n)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (one_le_mul_of_one_le_of_one_le hc_ge hm_ge) (by positivity)
          _ = propPowerEta2Const K_z * max (d n : ℝ) (γ ^ 2) / Real.sqrt n := by rw [div_eq_mul_inv]
      calc
        stdNormalTail (Real.sqrt (Real.log n))
            ≤ (1 / Real.sqrt (Real.log n)) * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt n)⁻¹) := hmills
        _ = ((1 / Real.sqrt (Real.log n)) * (Real.sqrt (2 * π))⁻¹) * (Real.sqrt n)⁻¹ := by ring
        _ ≤ Real.sqrt (2 / π) * η₂ := mul_le_mul h_coef hη₂_ge (by positivity) (Real.sqrt_nonneg _)
    have hnn1 : 0 ≤ 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
        (zα + Real.sqrt (Real.log n) + m) * η₁ := by
      have hη₁_nn := propPowerEta1_nonneg K_w K_z n (d n)
      positivity
    refine hΓ_le.trans (htail_bd.trans ?_)
    nlinarith [Real.sqrt_nonneg (2 / π)]
  · rw [gammaPowerTerm_def]
    set s := h_alt / Real.sqrt (errorQuadStat (V n) w₀)
    have hsub_le := (le_abs_self _).trans (abs_stdNormalTail_sub_le
      (zα - s - η₁ * s - η₂) (zα - s + η₁ * s + η₂))
    have hη₁_nn : 0 ≤ η₁ := propPowerEta1_nonneg K_w K_z n (d n)
    have hs_nn : 0 ≤ s := div_nonneg hh (Real.sqrt_nonneg _)
    have harg_abs : |(zα - s - η₁ * s - η₂) - (zα - s + η₁ * s + η₂)| = 2 * (s * η₁ + η₂) := by
      have hη₂_nn : 0 ≤ η₂ := propPowerEta2_nonneg K_w K_z n (d n)
      rw [show (zα - s - η₁ * s - η₂) - (zα - s + η₁ * s + η₂) = -(2 * (s * η₁ + η₂)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have h_mvt : stdNormalTail (zα - s - η₁ * s - η₂) - stdNormalTail (zα - s + η₁ * s + η₂) ≤
        Real.sqrt (2 / π) * (s * η₁ + η₂) := by
      rw [harg_abs] at hsub_le
      refine hsub_le.trans_eq ?_
      have h2eq : (2 : ℝ) / Real.sqrt (2 * π) = Real.sqrt (2 / π) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
        have hsq2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
        conv_lhs => lhs; rw [hsq2]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
          (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [show 2 * (s * η₁ + η₂) / Real.sqrt (2 * π) =
          (2 / Real.sqrt (2 * π)) * (s * η₁ + η₂) by ring, h2eq]
    have hs_le : s ≤ 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
        (zα + Real.sqrt (Real.log n) + m) := by
      have hinv_lo : (Real.sqrt (errorQuadStat (V n) w₀))⁻¹ ≤ Real.sqrt 2 / Real.sqrt lamMin := by
        have hpos_l : 0 < Real.sqrt (lamMin / 2) := Real.sqrt_pos.mpr (half_pos hlam_pos)
        have h1 := (inv_le_inv₀ (Real.sqrt_pos.mpr hδ_pos) hpos_l).2 hsqrt_δ_lo.le
        refine h1.trans_eq ?_
        rw [Real.sqrt_div hlam_pos.le, inv_div]
      calc
        s = h_alt * (Real.sqrt (errorQuadStat (V n) w₀))⁻¹ := div_eq_mul_inv _ _
        _ ≤ τ * (Real.sqrt 2 / Real.sqrt lamMin) :=
            mul_le_mul h_small.le hinv_lo (inv_nonneg.mpr (Real.sqrt_nonneg _)) hτ_nn
        _ = 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
              (zα + Real.sqrt (Real.log n) + m) := by dsimp only [τ]; ring
    refine h_mvt.trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hs_le hη₁_nn) le_rfl) (Real.sqrt_nonneg _)

/-- **Lemma S.22** (`\label{lemma: Gamma_w,eta1,eta2 bd}`, `arXiv:2410.05567v1` lines 2887--2975):
under Assumption 1 (`RegularityConditions`), there exist an absolute constant $C_6 > 0$ and
$N \ge n_0$ such that for all $n \ge N$, all $w_0 \in \mathcal{E}_1 \cap \mathcal{E}_2$, and all
$h \ge 0$, the tail difference $\Gamma_{w_0, \eta_1, \eta_2}(h)$ is bounded by
$\sqrt{2 / \pi} \bigl( (2\sqrt{2} / \sqrt{\lambda_{\min}(V_n)}) \sqrt{1 + \gamma^2}
(z_\alpha + \sqrt{\log n} + C_6 \max(\sqrt{d}, \gamma)) \eta_1 + \eta_2 \bigr)$. -/
theorem gamma_bound_of_mem_E1_E2 {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) (zα : ℝ) :
    ∃ C₆ > 0, ∃ N : ℕ, ∃ hN : n₀ ≤ N, ∀ (n : ℕ) [NeZero n] (hn : N ≤ n),
      ∀ {w₀ : Fin n → ℝ},
        (n : ℝ) / 2 < w₀ ⬝ᵥ w₀ →
        w₀ ⬝ᵥ (V n *ᵥ w₀) - (n : ℝ) < propWGamma n K_w K_z ^ 2 * (n : ℝ) →
        ∀ (h_alt : ℝ), 0 ≤ h_alt →
          let γ := propWGamma n K_w K_z
          let η₁ := propPowerEta1 K_w K_z n (d n)
          let η₂ := propPowerEta2 K_w K_z n (d n)
          let lamMin := (h.V_posDef n (hN.trans hn)).isHermitian.minEigenvalue
          gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀ ≤
            Real.sqrt (2 / π) *
              (2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
                (zα + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁ + η₂) := by
  set C_tilde := matSingValConst K_z
  set c₅ := propWC5 K_w K_z
  set C_e2 := propPowerEta2Const K_z
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  have hc₅_pos : 0 < c₅ := propWC5_pos K_w K_z
  have hCe2_pos : 0 < C_e2 := propPowerEta2Const_pos K_z
  have ht_max : Tendsto (fun n : ℕ ↦
      max (Real.sqrt ((d n : ℝ) / Real.sqrt n)) (Real.sqrt (c₅ * (Real.log n / (n : ℝ)))))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((d n : ℝ) / Real.sqrt n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h.d_o_sqrt
    have hlg : Tendsto (fun n : ℕ ↦ Real.sqrt (c₅ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul tendsto_log_div_natCast_atTop)
    simpa [max_self] using hsq.max hlg
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (ht_max.eventually
      (gt_mem_nhds (div_pos one_pos
        (lt_of_lt_of_le hCe2_pos (le_max_right (2 * (C_tilde + 4)) C_e2)))))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (Real.exp (zα ^ 2))))
  let N : ℕ := max n₀ (max 3 (max N₁ N₂))
  refine ⟨1, zero_lt_one, N, le_max_left _ _, fun n _ hn w₀ hw₀_E1 hw₀_E2 h_alt hh ↦ ?_⟩
  dsimp only
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hza_log : 0 ≤ zα + Real.sqrt (Real.log n) := by
    have hexp : Real.exp (zα ^ 2) ≤ (n : ℝ) := hN₂ n (by omega)
    have hsq_le : zα ^ 2 ≤ Real.log n := by
      simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos _) hn_pos).2 hexp
    have habs : |zα| ≤ Real.sqrt (Real.log n) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    linarith [neg_le_of_abs_le habs]
  set γ := propWGamma n K_w K_z
  have hmax_le : max (Real.sqrt (d n)) γ / Real.sqrt n ≤
      1 / max (2 * (C_tilde + 4)) C_e2 := by
    have h1_step := hN₁ n (by omega)
    have hγ_eq : γ / Real.sqrt n = Real.sqrt (c₅ * (Real.log n / (n : ℝ))) := by
      dsimp only [γ]
      rw [propWGamma_def, ← Real.sqrt_div (mul_nonneg hc₅_pos.le hlog_nn) n, mul_div_assoc]
    have hd_eq : Real.sqrt (d n) / Real.sqrt n = Real.sqrt ((d n : ℝ) / n) :=
      (Real.sqrt_div (Nat.cast_nonneg (d n)) n).symm
    have hdn_le : (d n : ℝ) / n ≤ (d n : ℝ) / Real.sqrt n := by
      have : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith only [this]⟩
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsn_pos this
    have hmax_div : max (Real.sqrt (d n)) γ / Real.sqrt n =
        max (Real.sqrt ((d n : ℝ) / n)) (Real.sqrt (c₅ * (Real.log n / (n : ℝ)))) := by
      rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hsn_pos.le),
        ← div_eq_mul_inv, ← div_eq_mul_inv, hd_eq, hγ_eq]
    rw [hmax_div]
    exact (max_le ((Real.sqrt_le_sqrt hdn_le).trans (le_max_left _ _))
      (le_max_right _ _)).trans h1_step.le
  have h_eta1_le : propPowerEta1 K_w K_z n (d n) ≤ 1 / 2 := by
    rw [propPowerEta1_def]
    have h1 : (C_tilde + 4) * (max (Real.sqrt (d n)) γ / Real.sqrt n) ≤
        (C_tilde + 4) * (1 / max (2 * (C_tilde + 4)) C_e2) :=
      mul_le_mul_of_nonneg_left hmax_le (by positivity)
    have h2 : (C_tilde + 4) * (1 / max (2 * (C_tilde + 4)) C_e2) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith only [le_max_left (2 * (C_tilde + 4)) C_e2]
    linarith only [h1, h2, show (C_tilde + 4) * max (Real.sqrt (d n)) γ / Real.sqrt n =
      (C_tilde + 4) * (max (Real.sqrt (d n)) γ / Real.sqrt n) by ring]
  have h_eta2_le : propPowerEta2 K_w K_z n (d n) ≤ max (Real.sqrt (d n)) γ := by
    rw [propPowerEta2_def]
    have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
    have hm_sq : max (Real.sqrt (d n)) γ ^ 2 = max (d n : ℝ) (γ ^ 2) := by
      rw [max_sq_eq_sq_max (Real.sqrt_nonneg _) hγ_nn, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← hm_sq, sq, show C_e2 * (max (Real.sqrt (d n)) γ * max (Real.sqrt (d n)) γ) /
        Real.sqrt n =
      (C_e2 * (max (Real.sqrt (d n)) γ / Real.sqrt n)) * max (Real.sqrt (d n)) γ by ring]
    have h1 : C_e2 * (max (Real.sqrt (d n)) γ / Real.sqrt n) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hmax_le hCe2_pos.le).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_max_right _ _
    exact mul_le_of_le_one_left (le_max_of_le_left (Real.sqrt_nonneg _)) h1
  simpa only [one_mul] using
    gamma_bound_of_mem_E1_E2_aux h ((le_max_left n₀ _).trans hn) hn3 hw₀_E1 hw₀_E2
      hza_log h_eta1_le h_eta2_le hh

end LemmaS22

end Papers.arxiv_2410_05567
