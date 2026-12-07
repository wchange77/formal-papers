module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neriah Ben David, Ori Meir, Or Ordentlich,
   "OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization",
   arXiv:2610.08231 (v1), https://arxiv.org/abs/2610.08231. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2610_08231.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Smoothed FP4 Quantization Error and Plateau Optimality (`arXiv:2610.08231v1`)

Decision boundaries, tie-breaking invariance, `MeasureTheory.pdf.IsUniform` expectation formulas,
logarithmic integral representation, continuity at `0`, deterministic scale derandomization,
infinite-exponent `E∞M1` dominance, plateau sharpness on `I_FP4 = [7/4, 7]`, and closed-form
evaluation `φ_min = 1 - 24 / (35 log 2)` for the dithered FP4 E2M1 quantizer (`arXiv:2610.08231v1`).

## Main declarations
- `monotone_qFP4`, `measurable_qFP4`, `qFP4_eq_*`, `qInfty_zpow_two_mul`, `periodic_gInfty`,
  `qInfty_eq_round_of_mem_Ico`, `qInfty_eq_qFP4_of_mem_Ico`, `gInfty_eq_gFP4_of_rpow_mem_Icc`.
- `sq_sub_mul_eq_sq_sub_mul_qFP4`, `sq_mul_phi_eq_expectation`, `phiMin_eq_expectation`,
  `phi_two_rpow_eq_intervalIntegral`, `continuous_phi`.
- `exists_beta_deterministic_fp4_mse_le`, `exists_gamma_weighted_fp4_mse_le`, `phiMin_le_phi`,
  `isLeast_range_phi`, `phi_eq_phiMin_iff`, `phiMin_eq_closed_form`, `abs_phiMin_sub_approx_lt`.

## Source correspondence
- `\label{eq:CscaleDef}`–`\label{eq:QtDef}` (`OSFP4_Arxiv_main.tex:92-108`),
  `\label{prop:phi-log-integral}` (`:330-349`), `\label{lem:randFP4props}` (`:110-119`, `:351-390`),
  `\label{eq:gammafinalRTN}` (`:261-265`, `:519-522`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2610_08231

open MeasureTheory

/-! ### Section 1: Decision boundaries and structural properties of `qFP4` and `qInfty` -/

private lemma abs_sub_le_abs_sub_iff (x c c' : ℝ) :
    |x - c| ≤ |x - c'| ↔ 0 ≤ (c' - c) * (c' + c - 2 * x) := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith
private lemma abs_sub_lt_abs_sub_iff (x c c' : ℝ) :
    |x - c| < |x - c'| ↔ 0 < (c' - c) * (c' + c - 2 * x) := by
  rw [← sq_lt_sq]; constructor <;> intro h <;> nlinarith
private lemma monotone_of_isNearestPoint {S : Set ℝ} {q : ℝ → ℝ}
    (hq : ∀ x, IsNearestPoint S x (q x)) : Monotone q := by
  intro x y hxy; by_contra hlt; push Not at hlt
  rcases eq_or_lt_of_le hxy with rfl | _
  · exact lt_irrefl _ hlt
  · rcases (isNearestPoint_iff _ _ _).mp (hq x) with ⟨hqx_mem, hqx_le⟩
    rcases (isNearestPoint_iff _ _ _).mp (hq y) with ⟨hqy_mem, hqy_le⟩
    nlinarith [(abs_sub_le_abs_sub_iff x (q x) (q y)).mp (hqx_le (q y) hqy_mem),
      (abs_sub_le_abs_sub_iff y (q y) (q x)).mp (hqy_le (q x) hqx_mem)]

/-- Deterministic FP4 nearest-neighbor quantization `qFP4` is monotone on `ℝ`. -/
theorem monotone_qFP4 : Monotone qFP4 := monotone_of_isNearestPoint isNearestPoint_qFP4

/-- Deterministic FP4 nearest-neighbor quantization `qFP4` is Borel-measurable on `ℝ`. -/
theorem measurable_qFP4 : Measurable qFP4 := monotone_qFP4.measurable

private lemma measurable_qInfty : Measurable qInfty :=
  (monotone_of_isNearestPoint isNearestPoint_qInfty).measurable
private lemma fp4_mem_cases {P : ℝ → Prop} {c : ℝ} (hc : c ∈ (fp4Constellation : Set ℝ))
    (h0 : P 0) (hp1 : P (1 / 2)) (hn1 : P (-(1 / 2))) (hp2 : P 1) (hn2 : P (-1))
    (hp3 : P (3 / 2)) (hn3 : P (-(3 / 2))) (hp4 : P 2) (hn4 : P (-2))
    (hp5 : P 3) (hn5 : P (-3)) (hp6 : P 4) (hn6 : P (-4)) (hp7 : P 6) (hn7 : P (-6)) : P c := by
  rw [Finset.mem_coe, fp4Constellation_def] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption
private abbrev IsFP4NeighborTriple (c_prev c c_next : ℝ) : Prop :=
  0 ≤ c_prev ∧ c_prev < c ∧ c < c_next ∧
  (c = 1 / 2 ∨ c = 1 ∨ c = 3 / 2 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6) ∧
  (1 / 2 ≤ c_prev ∨ 1 / 2 = c ∨ c_next ≤ 1 / 2) ∧ (1 ≤ c_prev ∨ 1 = c ∨ c_next ≤ 1) ∧
  (3 / 2 ≤ c_prev ∨ 3 / 2 = c ∨ c_next ≤ 3 / 2) ∧ (2 ≤ c_prev ∨ 2 = c ∨ c_next ≤ 2) ∧
  (3 ≤ c_prev ∨ 3 = c ∨ c_next ≤ 3) ∧ (4 ≤ c_prev ∨ 4 = c ∨ c_next ≤ 4) ∧
  (6 ≤ c_prev ∨ 6 = c ∨ c_next ≤ 6)
private lemma qFP4_eq_of_neighbors {c_prev c c_next a b x : ℝ}
    (htriple : IsFP4NeighborTriple c_prev c c_next)
    (hab : (c_prev + c) / 2 ≤ a ∧ b ≤ (c + c_next) / 2) (hx : x ∈ Set.Ico a b) : qFP4 x = c := by
  rcases htriple with ⟨hc0, hprev, hnext, hc_mem, h1, h2, h3, h4, h5, h6, h7⟩
  have hc : c ∈ (fp4Constellation : Set ℝ) := by
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [Finset.mem_coe, fp4Constellation_def]; simp)
  have hneg : ∀ w : ℝ, w ≤ 0 → w ≤ c_prev ∨ w = c ∨ c_next ≤ w := fun _ hw ↦ Or.inl (hw.trans hc0)
  have hgap : ∀ z ∈ (fp4Constellation : Set ℝ), z ≤ c_prev ∨ z = c ∨ c_next ≤ z := fun _ hz ↦
    fp4_mem_cases (P := fun w ↦ w ≤ c_prev ∨ w = c ∨ c_next ≤ w) hz (hneg 0 le_rfl) h1
      (hneg _ (by norm_num)) h2 (hneg _ (by norm_num)) h3 (hneg _ (by norm_num)) h4
      (hneg _ (by norm_num)) h5 (hneg _ (by norm_num)) h6 (hneg _ (by norm_num)) h7
      (hneg _ (by norm_num))
  have hx_lo := hab.1.trans hx.1; have hx_hi := hx.2.trans_le hab.2
  apply qFP4_eq_of_isTieAwayNearestPoint; rw [isTieAwayNearestPoint_iff, isNearestPoint_iff]
  refine ⟨⟨hc, fun c' hc' ↦ ?_⟩, fun c' hc' hle ↦ ?_⟩
  · rw [abs_sub_le_abs_sub_iff]; rcases hgap c' hc' with h | rfl | h <;> nlinarith
  · have hle' := (abs_sub_le_abs_sub_iff x c' c).mp hle
    rcases hgap c' hc' with h | rfl | h
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ c'), abs_of_pos (hc0.trans_lt hprev)]; nlinarith
    · exact le_rfl
    · exfalso; nlinarith

/-- For `|x| < 1 / 4`, `qFP4 x = 0`. -/
theorem qFP4_eq_zero_of_abs_lt_quarter {x : ℝ} (hx : |x| < 1 / 4) : qFP4 x = 0 := by
  apply qFP4_eq_of_isTieAwayNearestPoint; rw [isTieAwayNearestPoint_iff, isNearestPoint_iff]
  have hx' := abs_lt.mp hx
  have hstrict (c' : ℝ) (hc' : c' ∈ (fp4Constellation : Set ℝ)) (hne : c' ≠ 0) :
      |x - 0| < |x - c'| := by
    refine fp4_mem_cases (P := fun z ↦ z ≠ 0 → |x - 0| < |x - z|) hc'
      (fun h ↦ absurd rfl h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hne
    all_goals intro _; rw [abs_sub_lt_abs_sub_iff]; linarith
  exact ⟨⟨zero_mem_fp4Constellation, fun c' hc' ↦
    if h0 : c' = 0 then by simp [h0] else (hstrict c' hc' h0).le⟩, fun c' hc' hle ↦
    if h0 : c' = 0 then by simp [h0] else absurd hle (not_le_of_gt (hstrict c' hc' h0))⟩

/-- On `[0, 1 / 4)`, `qFP4` evaluates to `0`. -/
theorem qFP4_eq_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / 4)) : qFP4 x = 0 :=
  qFP4_eq_zero_of_abs_lt_quarter (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)

/-- On `[1 / 4, 3 / 4)`, `qFP4` evaluates to `1 / 2`. -/
theorem qFP4_eq_half_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)) : qFP4 x = 1 / 2 :=
  qFP4_eq_of_neighbors (c_prev := 0) (c_next := 1) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[3 / 4, 5 / 4)`, `qFP4` evaluates to `1`. -/
theorem qFP4_eq_one_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (3 / 4 : ℝ) (5 / 4)) : qFP4 x = 1 :=
  qFP4_eq_of_neighbors (c_prev := 1 / 2) (c_next := 3 / 2) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[5 / 4, 7 / 4)`, `qFP4` evaluates to `3 / 2`. -/
theorem qFP4_eq_three_halves_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (5 / 4 : ℝ) (7 / 4)) :
    qFP4 x = 3 / 2 :=
  qFP4_eq_of_neighbors (c_prev := 1) (c_next := 2) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[7 / 4, 5 / 2)`, `qFP4` evaluates to `2`. -/
theorem qFP4_eq_two_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (7 / 4 : ℝ) (5 / 2)) : qFP4 x = 2 :=
  qFP4_eq_of_neighbors (c_prev := 3 / 2) (c_next := 3) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[5 / 2, 7 / 2)`, `qFP4` evaluates to `3`. -/
theorem qFP4_eq_three_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (5 / 2 : ℝ) (7 / 2)) : qFP4 x = 3 :=
  qFP4_eq_of_neighbors (c_prev := 2) (c_next := 4) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[7 / 2, 5)`, `qFP4` evaluates to `4`. -/
theorem qFP4_eq_four_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (7 / 2 : ℝ) 5) : qFP4 x = 4 :=
  qFP4_eq_of_neighbors (c_prev := 3) (c_next := 6) (by norm_num [IsFP4NeighborTriple])
    (by norm_num) hx

/-- On `[5, ∞)`, `qFP4` saturates at `6`. -/
theorem qFP4_eq_six_of_mem_Ici {x : ℝ} (hx : x ∈ Set.Ici (5 : ℝ)) : qFP4 x = 6 := by
  change 5 ≤ x at hx; apply qFP4_eq_of_isTieAwayNearestPoint
  rw [isTieAwayNearestPoint_iff, isNearestPoint_iff]
  refine ⟨⟨six_mem_fp4Constellation, fun c' hc' ↦ ?_⟩, fun c' hc' _ ↦ ?_⟩
  · refine fp4_mem_cases (P := fun z ↦ |x - 6| ≤ |x - z|) hc'
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [abs_sub_le_abs_sub_iff]; linarith
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 6)] using abs_le_six_of_mem_fp4Constellation hc'

/-- Odd symmetry of the infinite-exponent quantizer `qInfty`. -/
@[simp] theorem qInfty_neg (x : ℝ) : qInfty (-x) = -qInfty x := by
  apply qInfty_eq_of_isTieAwayNearestPoint; have h := isTieAwayNearestPoint_qInfty x
  rw [isTieAwayNearestPoint_iff, isNearestPoint_iff] at h ⊢
  have hsym (a b : ℝ) : |-a - b| = |a - -b| := by rw [← abs_neg]; ring_nf
  refine ⟨⟨neg_mem_eInftyM1Constellation_iff.mpr h.1.1, fun c' hc' ↦ ?_⟩, fun c' hc' hle ↦ ?_⟩
  · rw [hsym x (-qInfty x), neg_neg, hsym x c']
    exact h.1.2 (-c') (neg_mem_eInftyM1Constellation_iff.mpr hc')
  · rw [hsym x c', hsym x (-qInfty x), neg_neg] at hle
    simpa using h.2 (-c') (neg_mem_eInftyM1Constellation_iff.mpr hc') hle

/-- `qInfty` maps `0` to `0`. -/
@[simp] theorem qInfty_zero : qInfty 0 = 0 := by
  have h := qInfty_neg 0; rw [neg_zero] at h; linarith

/-- Dyadic scale covariance `Q_∞(2^z x) = 2^z Q_∞(x)` for all `z ∈ ℤ` and `x ∈ ℝ`. -/
theorem qInfty_zpow_two_mul (z : ℤ) (x : ℝ) :
    qInfty ((2 : ℝ) ^ z * x) = (2 : ℝ) ^ z * qInfty x := by
  apply qInfty_eq_of_isTieAwayNearestPoint; have h := isTieAwayNearestPoint_qInfty x
  rw [isTieAwayNearestPoint_iff, isNearestPoint_iff] at h ⊢
  have hz_pos : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z
  have hz_abs : |(2 : ℝ) ^ z| = (2 : ℝ) ^ z := abs_of_pos hz_pos
  have hscale (c' : ℝ) : |(2 : ℝ) ^ z * x - c'| = (2 : ℝ) ^ z * |x - (2 : ℝ) ^ (-z) * c'| := by
    have hd : (2 : ℝ) ^ z * x - c' = (2 : ℝ) ^ z * (x - (2 : ℝ) ^ (-z) * c') := by
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    rw [hd, abs_mul, hz_abs]
  refine ⟨⟨zpow_two_mul_mem_eInftyM1Constellation h.1.1 z, fun c' hc' ↦ ?_⟩, fun c' hc' hle ↦ ?_⟩
  · rw [← mul_sub, abs_mul, hz_abs, hscale c']
    exact mul_le_mul_of_nonneg_left
      (h.1.2 _ (zpow_two_mul_mem_eInftyM1Constellation hc' (-z))) hz_pos.le
  · rw [hscale c', ← mul_sub, abs_mul, hz_abs] at hle
    have hle' := le_of_mul_le_mul_left hle hz_pos
    have hc'_eq : c' = (2 : ℝ) ^ z * ((2 : ℝ) ^ (-z) * c') := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    calc |c'| = (2 : ℝ) ^ z * |(2 : ℝ) ^ (-z) * c'| := by conv_lhs => rw [hc'_eq, abs_mul, hz_abs]
      _ ≤ (2 : ℝ) ^ z * |qInfty x| := mul_le_mul_of_nonneg_left
          (h.2 _ (zpow_two_mul_mem_eInftyM1Constellation hc' (-z)) hle') hz_pos.le
      _ = |(2 : ℝ) ^ z * qInfty x| := by rw [abs_mul, hz_abs]

/-- Integer shift invariance `2^{-(v + z)} Q_∞(2^{v + z}) = 2^{-v} Q_∞(2^v)` in log coordinates. -/
theorem two_rpow_neg_add_int_mul_qInfty (v : ℝ) (z : ℤ) :
    (2 : ℝ) ^ (-(v + (z : ℝ))) * qInfty ((2 : ℝ) ^ (v + (z : ℝ))) =
      (2 : ℝ) ^ (-v) * qInfty ((2 : ℝ) ^ v) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_intCast, mul_comm ((2 : ℝ) ^ v), neg_add,
    Real.rpow_add (by norm_num), ← Int.cast_neg, Real.rpow_intCast, qInfty_zpow_two_mul]
  calc (2 : ℝ) ^ (-v) * (2 : ℝ) ^ (-z) * ((2 : ℝ) ^ z * qInfty ((2 : ℝ) ^ v))
      = (2 : ℝ) ^ (-v) * ((2 : ℝ) ^ (-z) * (2 : ℝ) ^ z) * qInfty ((2 : ℝ) ^ v) := by ring
    _ = (2 : ℝ) ^ (-v) * qInfty ((2 : ℝ) ^ v) := by
        rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-- The infinite-exponent logarithmic error integrand `gInfty` is periodic with period `1`. -/
theorem periodic_gInfty : Function.Periodic gInfty 1 := fun v ↦ by
  rw [gInfty_def, gInfty_def]
  simpa using congrArg (fun t ↦ (1 - t) ^ 2) (two_rpow_neg_add_int_mul_qInfty v 1)

private lemma mem_eInftyM1Constellation_window {c : ℝ} (hc : c ∈ eInftyM1Constellation) :
    c ≤ 1 / 2 ∨ c = 3 / 4 ∨ c ∈ (fp4Constellation : Set ℝ) ∨ 8 ≤ c := by
  rw [mem_eInftyM1Constellation_iff] at hc; rcases hc with rfl | ⟨k, rfl | rfl | rfl | rfl⟩
  · exact Or.inl (by norm_num)
  · by_cases hk_le : k ≤ -1
    · exact Or.inl ((zpow_le_zpow_right₀ (by norm_num) hk_le).trans_eq (by norm_num))
    · by_cases hk_ge : 3 ≤ k
      · exact Or.inr (Or.inr (Or.inr ((by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ)).trans_le
          (zpow_le_zpow_right₀ (by norm_num) hk_ge))))
      · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        right; right; left; rw [Finset.mem_coe, fp4Constellation_def]
        rcases hk with rfl | rfl | rfl <;> norm_num
  · exact Or.inl (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
  · by_cases hk_le : k ≤ -2
    · have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      norm_num at hp; exact Or.inl (by linarith)
    · by_cases hk_ge : 3 ≤ k
      · have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_ge
        norm_num at hp; exact Or.inr (Or.inr (Or.inr (by linarith)))
      · have hk : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (by norm_num))
        all_goals right; right; left; rw [Finset.mem_coe, fp4Constellation_def]; norm_num
  · exact Or.inl (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])

/-- On `[7 / 8, 7)`, `qInfty` and `qFP4` agree pointwise. -/
theorem qInfty_eq_qFP4_of_mem_Ico {y : ℝ} (hy : y ∈ Set.Ico (7 / 8 : ℝ) 7) :
    qInfty y = qFP4 y := by
  apply qInfty_eq_of_isTieAwayNearestPoint; have hfp := isTieAwayNearestPoint_qFP4 y
  rw [isTieAwayNearestPoint_iff, isNearestPoint_iff] at hfp ⊢
  have h1_mem : (1 : ℝ) ∈ (fp4Constellation : Set ℝ) := by
    rw [Finset.mem_coe, fp4Constellation_def]; simp
  have h1_le_q : 1 ≤ qFP4 y := (qFP4_eq_one_of_mem_Ico ⟨le_rfl, by norm_num⟩).symm.trans_le
    (monotone_qFP4 (by linarith [hy.1]))
  have hboth (c' : ℝ) (hc' : c' ∈ eInftyM1Constellation) :
      |y - qFP4 y| ≤ |y - c'| ∧ (|y - c'| ≤ |y - qFP4 y| → |c'| ≤ |qFP4 y|) := by
    rcases mem_eInftyM1Constellation_window hc' with hle_half | rfl | hmem | hge8
    · have hlt := (abs_sub_lt_abs_sub_iff y 1 c').mpr (by nlinarith [hy.1])
      exact ⟨(hfp.1.2 1 h1_mem).trans hlt.le,
        fun hle ↦ absurd (hle.trans (hfp.1.2 1 h1_mem)) (not_le_of_gt hlt)⟩
    · refine ⟨(hfp.1.2 1 h1_mem).trans ((abs_sub_le_abs_sub_iff y 1 (3 / 4)).mpr
        (by linarith [hy.1])), fun _ ↦ ?_⟩
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), abs_of_nonneg (by linarith)]; linarith
    · exact ⟨hfp.1.2 c' hmem, hfp.2 c' hmem⟩
    · have hlt := (abs_sub_lt_abs_sub_iff y 6 c').mpr (by nlinarith [hy.2])
      exact ⟨(hfp.1.2 6 six_mem_fp4Constellation).trans hlt.le,
        fun hle ↦ absurd (hle.trans (hfp.1.2 6 six_mem_fp4Constellation)) (not_le_of_gt hlt)⟩
  exact ⟨⟨fp4Constellation_subset_eInftyM1Constellation hfp.1.1, fun c' hc' ↦ (hboth c' hc').1⟩,
    fun c' hc' ↦ (hboth c' hc').2⟩

/-- On `[2, 4)`, `qInfty` agrees pointwise with integer rounding `round`. -/
theorem qInfty_eq_round_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (2 : ℝ) 4) :
    qInfty x = (round x : ℝ) := by
  rw [qInfty_eq_qFP4_of_mem_Ico ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  by_cases h1 : x < 5 / 2
  · have hr : round x = 2 := round_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
    rw [qFP4_eq_two_of_mem_Ico ⟨by linarith [hx.1], h1⟩, hr]; norm_num
  · by_cases h2 : x < 7 / 2
    · have hr : round x = 3 := round_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [qFP4_eq_three_of_mem_Ico ⟨by linarith, h2⟩, hr]; norm_num
    · have hr : round x = 4 := round_eq_iff.mpr ⟨by linarith, by linarith [hx.2]⟩
      rw [qFP4_eq_four_of_mem_Ico ⟨by linarith, by linarith [hx.2]⟩, hr]; norm_num

/-- On `[1, 2)`, `gInfty v = (1 - 2^{-v} round(2^v))²`. -/
theorem gInfty_eq_round_of_mem_Ico {v : ℝ} (hv : v ∈ Set.Ico (1 : ℝ) 2) :
    gInfty v = (1 - (2 : ℝ) ^ (-v) * (round ((2 : ℝ) ^ v) : ℝ)) ^ 2 := by
  rw [gInfty_def, qInfty_eq_round_of_mem_Ico ⟨(by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.1),
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hv.2).trans_eq (by norm_num)⟩]

/-- On `[7 / 8, 7]`, the absolute quantization errors `|y - qInfty y|` and `|y - qFP4 y|` match. -/
theorem abs_sub_qInfty_eq_abs_sub_qFP4_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (7 / 8 : ℝ) 7) :
    |y - qInfty y| = |y - qFP4 y| := by
  rcases lt_or_eq_of_le hy.2 with hlt | rfl
  · rw [qInfty_eq_qFP4_of_mem_Ico ⟨hy.1, hlt⟩]
  · have hle : |7 - qInfty 7| ≤ 1 := (abs_sub_qInfty_le (c := 8)
      (mem_eInftyM1Constellation_iff.mpr (Or.inr ⟨3, Or.inl (by norm_num)⟩))).trans_eq (by norm_num)
    have hge : 1 ≤ |7 - qInfty 7| := by
      rcases mem_eInftyM1Constellation_window (qInfty_mem 7) with h | heq | hmem | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [heq]; norm_num
      · have h6 := le_six_of_mem_fp4Constellation hmem; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]; linarith
    rw [qFP4_eq_six_of_mem_Ici (by norm_num : (5 : ℝ) ≤ 7)]
    linarith [le_antisymm hle hge, (by norm_num : |(7 : ℝ) - 6| = 1)]

private lemma one_sub_rpow_neg_mul_sq (v c : ℝ) :
    (1 - (2 : ℝ) ^ (-v) * c) ^ 2 = ((2 : ℝ) ^ (-v)) ^ 2 * ((2 : ℝ) ^ v - c) ^ 2 := by
  have h : (2 : ℝ) ^ (-v) * (2 : ℝ) ^ v = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  calc (1 - (2 : ℝ) ^ (-v) * c) ^ 2
      = ((2 : ℝ) ^ (-v) * (2 : ℝ) ^ v - (2 : ℝ) ^ (-v) * c) ^ 2 := by rw [h]
    _ = ((2 : ℝ) ^ (-v)) ^ 2 * ((2 : ℝ) ^ v - c) ^ 2 := by ring

/-- Whenever `2^v ∈ [7 / 8, 7]`, the logarithmic integrands `gInfty v` and `gFP4 v` coincide. -/
theorem gInfty_eq_gFP4_of_rpow_mem_Icc {v : ℝ} (hv : (2 : ℝ) ^ v ∈ Set.Icc (7 / 8 : ℝ) 7) :
    gInfty v = gFP4 v := by
  rw [gInfty_def, gFP4_def, one_sub_rpow_neg_mul_sq, one_sub_rpow_neg_mul_sq,
    ← sq_abs ((2 : ℝ) ^ v - qInfty _), ← sq_abs ((2 : ℝ) ^ v - qFP4 _),
    abs_sub_qInfty_eq_abs_sub_qFP4_of_mem_Icc hv]

/-! ### Section 2: Tie-breaking invariance and `MeasureTheory.pdf.IsUniform` bridges -/

/-- Any nearest-neighbor selector `Q` into `fp4Constellation` induces the same scaled squared error
`(x - β Q(β⁻¹ x))²` as `qFP4`, regardless of tie-breaking rule. -/
theorem sq_sub_mul_eq_sq_sub_mul_qFP4 {Q : ℝ → ℝ}
    (hQ : ∀ y, IsNearestPoint (fp4Constellation : Set ℝ) y (Q y)) (x β : ℝ) :
    (x - β * Q (β⁻¹ * x)) ^ 2 = (x - β * qFP4 (β⁻¹ * x)) ^ 2 := by
  by_cases hβ : β = 0; · simp [hβ]
  have h1 : x - β * Q (β⁻¹ * x) = β * (β⁻¹ * x - Q (β⁻¹ * x)) := by field_simp [hβ]
  have h2 : x - β * qFP4 (β⁻¹ * x) = β * (β⁻¹ * x - qFP4 (β⁻¹ * x)) := by field_simp [hβ]
  rw [h1, h2, mul_pow, mul_pow, (hQ (β⁻¹ * x)).sq_sub_eq (isNearestPoint_qFP4 (β⁻¹ * x))]

/-- Any nearest-neighbor selector `Q` into `fp4Constellation` induces the same smoothed normalized
MSE `phi` under multiplicative dither `U ∼ Uniform([0, 1))`. -/
theorem normalized_mse_eq_phi_of_isNearestPoint {Q : ℝ → ℝ}
    (hQ : ∀ y, IsNearestPoint (fp4Constellation : Set ℝ) y (Q y)) (x : ℝ) :
    (if x = 0 then 1
      else (∫ u in Set.Ico (0 : ℝ) 1, (x - (2 : ℝ) ^ u * Q ((2 : ℝ) ^ (-u) * x)) ^ 2) / x ^ 2) =
      phi x := by
  rw [phi_def]; split_ifs with hx; · rfl
  congr 1; refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
  simpa [qTildeFP4_def, (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) u).symm] using
    sq_sub_mul_eq_sq_sub_mul_qFP4 hQ x ((2 : ℝ) ^ u)

private lemma integral_comp_isUniform_Ico {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MeasureTheory.pdf.IsUniform U (Set.Ico (0 : ℝ) 1) P)
    {f : ℝ → ℝ} (hf : Measurable f) : (∫ ω, f (U ω) ∂P) = ∫ u in Set.Ico (0 : ℝ) 1, f u := by
  have hcond : ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
    ext t ht; rw [ProbabilityTheory.cond_apply' ht, Measure.restrict_apply ht, Real.volume_Ico]
    norm_num [Set.inter_comm]
  have hmap : P.map U = volume.restrict (Set.Ico (0 : ℝ) 1) := hU.map_eq.trans hcond
  rw [← integral_map hU.aemeasurable (hmap ▸ hf.aestronglyMeasurable), hmap]
private lemma measurable_sq_sub_qTildeFP4 (x : ℝ) :
    Measurable (fun u : ℝ ↦ (x - qTildeFP4 u x) ^ 2) := by
  have h1 := (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).measurable
  have h2 := ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
    continuous_neg).measurable.mul_const x
  rw [funext fun u ↦ congrArg (fun t ↦ (x - t) ^ 2) (qTildeFP4_def u x)]
  exact (measurable_const.sub (h1.mul (measurable_qFP4.comp h2))).pow_const 2
private lemma integrableOn_sq_sub_qTildeFP4 (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (x - qTildeFP4 u x) ^ 2) (Set.Ico (0 : ℝ) 1) := by
  refine (integrableOn_const (C := x ^ 2) (hs := by rw [Real.volume_Ico]; norm_num)).mono'
    (measurable_sq_sub_qTildeFP4 x).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  change ‖(x - qTildeFP4 u x) ^ 2‖ ≤ x ^ 2; rw [Real.norm_of_nonneg (sq_nonneg _), qTildeFP4_def]
  have hprod : (2 : ℝ) ^ u * ((2 : ℝ) ^ (-u) * x) = x := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  have hdiff : x - (2 : ℝ) ^ u * qFP4 ((2 : ℝ) ^ (-u) * x) =
      (2 : ℝ) ^ u * ((2 : ℝ) ^ (-u) * x - qFP4 ((2 : ℝ) ^ (-u) * x)) := by rw [mul_sub, hprod]
  have hsq := sq_le_sq.mpr (abs_sub_qFP4_le (x := (2 : ℝ) ^ (-u) * x) zero_mem_fp4Constellation)
  rw [sub_zero] at hsq; rw [hdiff, mul_pow]
  exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by rw [← mul_pow, hprod])
private lemma sq_mul_phi_eq_setIntegral (x : ℝ) :
    x ^ 2 * phi x = ∫ u in Set.Ico (0 : ℝ) 1, (x - qTildeFP4 u x) ^ 2 := by
  by_cases hx : x = 0; · subst hx; simp
  rw [phi_of_ne_zero hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

/-- For `U ∼ Uniform([0, 1))`, `𝔼[(x - Q̃_FP4(x))²] = x² φ(x)` for all `x ∈ ℝ`. -/
theorem sq_mul_phi_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : MeasureTheory.pdf.IsUniform U (Set.Ico (0 : ℝ) 1) P) (x : ℝ) :
    x ^ 2 * phi x = ∫ ω, (x - randQFP4 U x ω) ^ 2 ∂P := by
  rw [sq_mul_phi_eq_setIntegral]
  simpa only [randQFP4_apply] using
    (integral_comp_isUniform_Ico hU (measurable_sq_sub_qTildeFP4 x)).symm

/-- For `x ≠ 0` and `U ∼ Uniform([0, 1))`, `φ(x) = 𝔼[(x - Q̃_FP4(x))²] / x²`. -/
theorem phi_eq_expectation_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : MeasureTheory.pdf.IsUniform U (Set.Ico (0 : ℝ) 1) P) {x : ℝ} (hx : x ≠ 0) :
    phi x = (∫ ω, (x - randQFP4 U x ω) ^ 2 ∂P) / x ^ 2 := by
  rw [← sq_mul_phi_eq_expectation hU x, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)]

/-- For `U ∼ Uniform([0, 1))`, `phiMin = 𝔼[(1 - 2^{-(U + 1)} round(2^{U + 1}))²]`. -/
theorem phiMin_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : MeasureTheory.pdf.IsUniform U (Set.Ico (0 : ℝ) 1) P) :
    phiMin = ∫ ω, (1 - (2 : ℝ) ^ (-(U ω + 1)) * (round ((2 : ℝ) ^ (U ω + 1)) : ℝ)) ^ 2 ∂P := by
  have hm_round : Measurable (fun x : ℝ ↦ (round x : ℝ)) := Monotone.measurable fun _ _ hab ↦ by
    rw [Int.cast_le, round_eq, round_eq]; exact Int.floor_mono (by linarith)
  have hc : Continuous (fun u : ℝ ↦ u + 1) := continuous_id.add continuous_const
  rw [phiMin_def]; symm; exact integral_comp_isUniform_Ico hU
    (f := fun u ↦ (1 - (2 : ℝ) ^ (-(u + 1)) * (round ((2 : ℝ) ^ (u + 1)) : ℝ)) ^ 2)
    ((measurable_const.sub (((Real.continuous_const_rpow (by norm_num)).comp hc.neg).measurable.mul
      (hm_round.comp ((Real.continuous_const_rpow (by norm_num)).comp hc).measurable))).pow_const 2)

/-! ### Section 3: Logarithmic-coordinate integral formula and continuity of `phi` -/

private lemma measurable_log_err {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (fun v : ℝ ↦ (1 - (2 : ℝ) ^ (-v) * q ((2 : ℝ) ^ v)) ^ 2) :=
  (measurable_const.sub (((Real.continuous_const_rpow (by norm_num)).comp
    continuous_neg).measurable.mul
      (hq.comp (Real.continuous_const_rpow (by norm_num)).measurable))).pow_const 2
private lemma gFP4_le_one (v : ℝ) : gFP4 v ≤ 1 := by
  rw [gFP4_def, one_sub_rpow_neg_mul_sq]
  have h := sq_le_sq.mpr (abs_sub_qFP4_le (x := (2 : ℝ) ^ v) zero_mem_fp4Constellation)
  rw [sub_zero] at h; refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_pow]
private lemma intervalIntegrable_gFP4 (a b : ℝ) : IntervalIntegrable gFP4 volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (by rw [funext gFP4_def]; exact (measurable_log_err measurable_qFP4).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  change ‖gFP4 v‖ ≤ 1
  rw [Real.norm_of_nonneg (by rw [gFP4_def]; exact sq_nonneg _)]; exact gFP4_le_one v

/-- Integral representation `φ(2^t) = ∫_{t - 1}^t g(v) dv` in logarithmic coordinates. -/
theorem phi_two_rpow_eq_intervalIntegral (t : ℝ) :
    phi ((2 : ℝ) ^ t) = ∫ v in (t - 1)..t, gFP4 v := by
  have ht_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  rw [phi_of_ne_zero ht_pos.ne']
  have hpoint (u : ℝ) : ((2 : ℝ) ^ t - qTildeFP4 u ((2 : ℝ) ^ t)) ^ 2 =
      ((2 : ℝ) ^ t) ^ 2 * gFP4 (t - u) := by
    rw [qTildeFP4_def, gFP4_def]
    have h1 : (2 : ℝ) ^ (-u) * (2 : ℝ) ^ t = (2 : ℝ) ^ (t - u) := by
      rw [← Real.rpow_add (by norm_num), neg_add_eq_sub]
    have h2 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t - u)) = (2 : ℝ) ^ u := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [h1, ← h2]; ring
  simp_rw [hpoint]; rw [integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht_pos.ne'),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp [intervalIntegral.integral_comp_sub_left gFP4 t]

/-- Nonnegativity `0 ≤ φ(x)` for all `x ∈ ℝ`. -/
theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  rw [phi_def]; split_ifs with hx; · norm_num
  exact div_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ sq_nonneg _) (sq_nonneg x)

/-- Odd-quantizer symmetry implies `φ(-x) = φ(x)` for all `x ∈ ℝ`. -/
@[simp] theorem phi_neg (x : ℝ) : phi (-x) = phi x := by
  by_cases hx : x = 0; · simp [hx]
  rw [phi_of_ne_zero (neg_ne_zero.mpr hx), phi_of_ne_zero hx, neg_sq]
  congr 1; refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
  rw [qTildeFP4_def, qTildeFP4_def, mul_neg, qFP4_neg]; ring

/-- The smoothed FP4 relative MSE `phi` is an even function on `ℝ`. -/
theorem phi_even : Function.Even phi := phi_neg

private lemma phi_abs (x : ℝ) : phi |x| = phi x := by
  rcases le_or_gt 0 x with hx | hx; · rw [abs_of_nonneg hx]
  rw [abs_of_neg hx, phi_neg]

/-- On `|x| < 1 / 4`, every dithered sample quantizes to `0`, so `φ(x) = 1` identically. -/
theorem phi_eq_one_of_abs_lt_quarter {x : ℝ} (hx : |x| < 1 / 4) : phi x = 1 := by
  by_cases hx0 : x = 0; · simp [hx0]
  rw [phi_of_ne_zero hx0]
  have hcongr : ∫ u in Set.Ico (0 : ℝ) 1, (x - qTildeFP4 u x) ^ 2 =
      ∫ _ in Set.Ico (0 : ℝ) 1, x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ico fun u hu ↦ by
      have hle1 : (2 : ℝ) ^ (-u) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hu.1] : -u ≤ 0)).trans_eq
          (Real.rpow_zero 2)
      have habs : |(2 : ℝ) ^ (-u) * x| < 1 / 4 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) (-u))]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg x) hle1) hx
      rw [qTildeFP4_def, qFP4_eq_zero_of_abs_lt_quarter habs, mul_zero, sub_zero]
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ico]
  norm_num [div_self (pow_ne_zero 2 hx0)]

private lemma continuousAt_phi_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) : ContinuousAt phi x₀ := by
  have hprim := intervalIntegral.continuous_primitive intervalIntegrable_gFP4 0
  have hlog : ContinuousAt (Real.logb 2) x₀ :=
    show ContinuousAt (fun y : ℝ ↦ Real.log y / Real.log 2) x₀ from
      (Real.continuousAt_log hx₀.ne').div_const _
  have hrhs : ContinuousAt (fun x : ℝ ↦ (∫ v in (0 : ℝ)..Real.logb 2 x, gFP4 v) -
      ∫ v in (0 : ℝ)..(Real.logb 2 x - 1), gFP4 v) x₀ :=
    (hprim.continuousAt.comp hlog).sub (hprim.continuousAt.comp (hlog.sub continuousAt_const))
  refine hrhs.congr ?_; filter_upwards [Ioi_mem_nhds hx₀] with x hx
  symm; conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hx,
    phi_two_rpow_eq_intervalIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_gFP4 (Real.logb 2 x - 1) 0)
    (intervalIntegrable_gFP4 0 (Real.logb 2 x)), intervalIntegral.integral_symm]; ring

/-- Global continuity of `phi : ℝ → ℝ`, confirming `φ(0) = 1` is the continuous extension at `0`. -/
theorem continuous_phi : Continuous phi := by
  rw [continuous_iff_continuousAt]; intro x₀; rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · have hneg : ContinuousAt (fun x : ℝ ↦ phi (-x)) x₀ :=
      (continuousAt_phi_of_pos (neg_pos.mpr hx₀)).comp continuous_neg.continuousAt
    simpa only [phi_neg] using hneg
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact (phi_eq_one_of_abs_lt_quarter hx).symm
  · exact continuousAt_phi_of_pos hx₀

/-! ### Section 4: Deterministic dither-derandomization and `I_FP4` plateau optimality -/

private lemma exists_beta_weighted_fp4_mse_le_aux {n : ℕ} (w x : Fin n → ℝ) :
    ∃ β ∈ Set.Ico (1 : ℝ) 2, ∑ i : Fin n, w i * (x i - β * qFP4 (β⁻¹ * x i)) ^ 2 ≤
      ∑ i : Fin n, w i * (x i) ^ 2 * phi (x i) := by
  let F : ℝ → ℝ := fun u ↦ ∑ i : Fin n, w i * (x i - qTildeFP4 u (x i)) ^ 2
  let C : ℝ := ∑ i : Fin n, w i * (x i) ^ 2 * phi (x i)
  have hint_i (i : Fin n) := (integrableOn_sq_sub_qTildeFP4 (x i)).const_mul (w i)
  have hint_F : IntegrableOn F (Set.Ico (0 : ℝ) 1) := integrable_finsetSum _ fun i _ ↦ hint_i i
  have hint_eq : ∫ u in Set.Ico (0 : ℝ) 1, F u = C := by
    dsimp [F, C]; rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, ← sq_mul_phi_eq_setIntegral (x i), mul_assoc]
  have hexists_u : ∃ u ∈ Set.Ico (0 : ℝ) 1, F u ≤ C := by
    by_contra h_all; push Not at h_all
    have hc : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ico (0 : ℝ) 1) :=
      integrableOn_const (hs := by rw [Real.volume_Ico]; norm_num)
    have h0 : ∫ u in Set.Ico (0 : ℝ) 1, (F u - C) = 0 := by
      rw [integral_sub hint_F hc, hint_eq, setIntegral_const, Measure.real, Real.volume_Ico]
      norm_num
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
          exact sub_nonneg.mpr (h_all u hu).le) (hint_F.sub hc)).mp h0
    have hf : ∀ᵐ _ ∂volume.restrict (Set.Ico (0 : ℝ) 1), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ico, hae] with u hu hu0
      exact (sub_pos.mpr (h_all u hu)).ne' hu0
    have hvol : (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ = 0 := by simpa using ae_iff.mp hf
    rw [Measure.restrict_apply_univ, Real.volume_Ico] at hvol; norm_num at hvol
  obtain ⟨u, hu, hFu⟩ := hexists_u
  refine ⟨(2 : ℝ) ^ u, ⟨(by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu.1),
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu.2).trans_eq (by norm_num)⟩, ?_⟩
  simpa only [F, C, qTildeFP4_def, (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) u).symm] using hFu

/-- For every `x ∈ ℝⁿ`, there exists `β ∈ [1, 2)` with deterministic FP4 squared Euclidean error at
most `∑_i x_i² φ(x_i)`. -/
theorem exists_beta_deterministic_fp4_mse_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ β ∈ Set.Ico (1 : ℝ) 2,
      ‖x - β • qFP4Vec (β⁻¹ • x)‖ ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 * phi (x i) := by
  obtain ⟨β, hβ, hle⟩ :=
    exists_beta_weighted_fp4_mse_le_aux (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ x i)
  refine ⟨β, hβ, ?_⟩; rw [EuclideanSpace.norm_sq_eq]
  refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)).trans (by simpa only [one_mul] using hle)
  rw [Real.norm_eq_abs, sq_abs]; simp [qFP4Vec_apply]

/-- Weighted, smoothed, scaled corollary of deterministic dither-derandomization on
`[γ, 2γ) ⊆ [γ / 1.2, γ / 0.3]`. -/
theorem exists_gamma_weighted_fp4_mse_le {n : ℕ} (w y α : Fin n → ℝ)
    (hα : ∀ r, α r ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ γ' ∈ Set.Ico γ (2 * γ), γ' ∈ Set.Icc (γ / 1.2) (γ / 0.3) ∧
      ∑ r : Fin n, w r * (y r - γ' * α r * qFP4 (y r / (γ' * α r))) ^ 2 ≤
        ∑ r : Fin n, w r * (y r) ^ 2 * phi (y r / (γ * α r)) := by
  obtain ⟨β, hβ, hle⟩ := exists_beta_weighted_fp4_mse_le_aux
    (fun r ↦ w r * (γ * α r) ^ 2) (fun r ↦ y r / (γ * α r))
  have hlo : γ / 1.2 ≤ γ := by
    rw [div_le_iff₀ (by norm_num)]; linarith [(by norm_num : (1.2 : ℝ) = 6 / 5)]
  have hhi : 2 * γ ≤ γ / 0.3 := by
    rw [le_div_iff₀ (by norm_num)]; linarith [(by norm_num : (0.3 : ℝ) = 3 / 10)]
  refine ⟨γ * β, ⟨by nlinarith [hβ.1], by nlinarith [hβ.2]⟩,
    ⟨by nlinarith [hβ.1], by nlinarith [hβ.2]⟩, ?_⟩
  have hβ_ne : β ≠ 0 := by linarith [hβ.1]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  refine (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)).trans
    (hle.trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)))
  · have hαr := hα r
    have harg : y r / ((γ * β) * α r) = β⁻¹ * (y r / (γ * α r)) := by
      field_simp [hγ_ne, hβ_ne, hαr]
    rw [harg]; field_simp [hγ_ne, hαr]
  · have hαr := hα r; field_simp [hγ_ne, hαr]

/-- Pointwise dominance `gInfty v ≤ gFP4 v` from `fp4Constellation ⊆ eInftyM1Constellation`. -/
theorem gInfty_le_gFP4 (v : ℝ) : gInfty v ≤ gFP4 v := by
  rw [gInfty_def, gFP4_def, one_sub_rpow_neg_mul_sq, one_sub_rpow_neg_mul_sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    (abs_sub_qInfty_le (fp4Constellation_subset_eInftyM1Constellation (qFP4_mem _)))) (sq_nonneg _)

private lemma intervalIntegrable_gInfty (a b : ℝ) : IntervalIntegrable gInfty volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (by rw [funext gInfty_def]; exact (measurable_log_err measurable_qInfty).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  change ‖gInfty v‖ ≤ 1; rw [Real.norm_of_nonneg (by rw [gInfty_def]; exact sq_nonneg _)]
  exact (gInfty_le_gFP4 v).trans (gFP4_le_one v)
private lemma gInfty_le_one_sixteenth (v : ℝ) : gInfty v ≤ 1 / 16 := by
  let z : ℤ := ⌊v⌋ - 1; let w : ℝ := v - (z : ℝ)
  have hw_mem : w ∈ Set.Ico (1 : ℝ) 2 := by
    change 1 ≤ v - ((⌊v⌋ - 1 : ℤ) : ℝ) ∧ v - ((⌊v⌋ - 1 : ℤ) : ℝ) < 2
    push_cast; exact ⟨by linarith [Int.floor_le v], by linarith [Int.lt_floor_add_one v]⟩
  have hper : gInfty v = gInfty w := by simpa [w] using periodic_gInfty.int_mul z w
  rw [hper, gInfty_eq_round_of_mem_Ico hw_mem, one_sub_rpow_neg_mul_sq]
  have hy_ge : (2 : ℝ) ≤ (2 : ℝ) ^ w := (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_mem.1)
  have hinv : (2 : ℝ) ^ (-w) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), one_div]; exact inv_anti₀ (by norm_num) hy_ge
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hinv 2
  have h2 : ((2 : ℝ) ^ w - (round ((2 : ℝ) ^ w) : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
  exact (mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- For every `t ∈ ℝ`, `(∫ v in (t - 1)..t, gInfty v) = phiMin`. -/
theorem intervalIntegral_gInfty_eq_phiMin (t : ℝ) : (∫ v in (t - 1)..t, gInfty v) = phiMin := by
  have hper := periodic_gInfty.intervalIntegral_add_eq (t - 1) 1
  rw [(by ring : (t - 1) + 1 = t), (by norm_num : (1 : ℝ) + 1 = 2)] at hper
  rw [hper, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico fun _ hv ↦ gInfty_eq_round_of_mem_Ico hv,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  let h : ℝ → ℝ := fun v ↦ (1 - (2 : ℝ) ^ (-v) * (round ((2 : ℝ) ^ v) : ℝ)) ^ 2
  have hshift : (∫ u in (0 : ℝ)..1, h (u + 1)) = ∫ v in (1 : ℝ)..2, h v := by
    rw [intervalIntegral.integral_comp_add_right h 1]; norm_num
  rw [← hshift, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    phiMin_def]

private lemma phiMin_le_one_sixteenth : phiMin ≤ 1 / 16 := by
  rw [← intervalIntegral_gInfty_eq_phiMin 1]
  simpa using intervalIntegral.integral_mono_on (by norm_num : (1 - 1 : ℝ) ≤ 1)
    (intervalIntegrable_gInfty _ _) intervalIntegrable_const fun v _ ↦ gInfty_le_one_sixteenth v

/-- Global lower bound `phiMin ≤ phi x` for all `x ∈ ℝ`. -/
theorem phiMin_le_phi (x : ℝ) : phiMin ≤ phi x := by
  rw [← phi_abs]; rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hx
  · rw [← h0, phi_zero]; linarith [phiMin_le_one_sixteenth]
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hx,
      phi_two_rpow_eq_intervalIntegral, ← intervalIntegral_gInfty_eq_phiMin (Real.logb 2 |x|)]
    exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_gInfty _ _)
      (intervalIntegrable_gFP4 _ _) fun v _ ↦ gInfty_le_gFP4 v

/-- For every `x ∈ I_FP4 = [7 / 4, 7]`, the smoothed relative MSE `φ(x)` attains `phiMin`. -/
theorem phi_eq_phiMin_of_mem_fp4PlateauInterval {x : ℝ} (hx : x ∈ fp4PlateauInterval) :
    phi x = phiMin := by
  rw [mem_fp4PlateauInterval_iff] at hx; let t : ℝ := Real.logb 2 x
  have h2t : (2 : ℝ) ^ t = x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hx.1])
  have h2t1 : (2 : ℝ) ^ (t - 1) = x / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), h2t]; norm_num [div_eq_mul_inv]
  rw [← h2t, phi_two_rpow_eq_intervalIntegral, ← intervalIntegral_gInfty_eq_phiMin t]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_; rw [Set.uIcc_of_le (by linarith)] at hv
  exact (gInfty_eq_gFP4_of_rpow_mem_Icc ⟨(by linarith [hx.1] : (7 / 8 : ℝ) ≤ x / 2).trans
    (h2t1.symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.1)),
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.2).trans (h2t.trans_le hx.2)⟩).symm

/-- `phiMin` is the minimum value (`IsLeast`) of the range of `phi` on `ℝ`. -/
theorem isLeast_range_phi : IsLeast (Set.range phi) phiMin :=
  ⟨⟨2, phi_eq_phiMin_of_mem_fp4PlateauInterval (by rw [mem_fp4PlateauInterval_iff]; norm_num)⟩,
    fun _ ⟨x, hx⟩ ↦ hx ▸ phiMin_le_phi x⟩

private lemma intervalIntegral_split_three {f : ℝ → ℝ}
    (hf : ∀ p q, IntervalIntegrable f volume p q) (x a b y : ℝ) :
    (∫ v in x..y, f v) = ((∫ v in x..a, f v) + ∫ v in a..b, f v) + ∫ v in b..y, f v := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hf x a) (hf a b),
    intervalIntegral.integral_add_adjacent_intervals (hf x b) (hf b y)]
private lemma logb_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.logb 2 x ≤ Real.logb 2 y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  exact (Real.logb_lt_logb (by norm_num) hx hlt).le
private lemma phiMin_lt_phi_of_dyadic_subinterval {y y₁ y₂ δ : ℝ}
    (hy : 0 < y) (hy₁ : y / 2 ≤ y₁) (h12 : y₁ < y₂) (hy₂ : y₂ ≤ y) (hδ : 0 < δ)
    (hgap : ∀ v, y₁ ≤ (2 : ℝ) ^ v → (2 : ℝ) ^ v ≤ y₂ → gInfty v + δ ≤ gFP4 v) :
    phiMin < phi y := by
  let t : ℝ := Real.logb 2 y; let a : ℝ := Real.logb 2 y₁; let b : ℝ := Real.logb 2 y₂
  have hy₁_pos : 0 < y₁ := by linarith
  have hy₂_pos : 0 < y₂ := by linarith
  have ht_sub : t - 1 = Real.logb 2 (y / 2) := by
    dsimp [t]; rw [Real.logb_div hy.ne' two_ne_zero, Real.logb_self_eq_one (by norm_num)]
  have ha : t - 1 ≤ a := ht_sub ▸ logb_mono (by linarith) hy₁
  have hab : a < b := Real.logb_lt_logb (by norm_num) hy₁_pos h12
  have hb : b ≤ t := logb_mono hy₂_pos hy₂
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hy,
    ← intervalIntegral_gInfty_eq_phiMin t, phi_two_rpow_eq_intervalIntegral,
    intervalIntegral_split_three intervalIntegrable_gInfty (t - 1) a b t,
    intervalIntegral_split_three intervalIntegrable_gFP4 (t - 1) a b t]
  have hleft := intervalIntegral.integral_mono_on ha (intervalIntegrable_gInfty _ _)
    (intervalIntegrable_gFP4 _ _) fun v _ ↦ gInfty_le_gFP4 v
  have hright := intervalIntegral.integral_mono_on hb (intervalIntegrable_gInfty _ _)
    (intervalIntegrable_gFP4 _ _) fun v _ ↦ gInfty_le_gFP4 v
  have hmid : (∫ v in a..b, gInfty v) + δ * (b - a) ≤ ∫ v in a..b, gFP4 v := by
    rw [(by simp [mul_comm] : δ * (b - a) = ∫ _ in a..b, δ),
      ← intervalIntegral.integral_add (intervalIntegrable_gInfty _ _) intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on hab.le
      ((intervalIntegrable_gInfty _ _).add intervalIntegrable_const) (intervalIntegrable_gFP4 _ _)
      fun v hv ↦ hgap v
        ((Real.rpow_logb (by norm_num) (by norm_num) hy₁_pos).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.1))
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.2).trans_eq
          (Real.rpow_logb (by norm_num) (by norm_num) hy₂_pos))
  linarith [mul_pos hδ (sub_pos.mpr hab)]
private lemma rpow_neg_sq_ge_one_of_le_one {v : ℝ} (hz_hi : (2 : ℝ) ^ v ≤ 1) :
    1 ≤ ((2 : ℝ) ^ (-v)) ^ 2 := by
  have hv_le : v ≤ 0 := by
    by_contra hv_pos
    linarith [(by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith : (0 : ℝ) < v))]
  have h1 : 1 ≤ (2 : ℝ) ^ (-v) := (by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  nlinarith
private lemma gInfty_add_le_gFP4_of_witness {v c_inf c_fp4 r δ : ℝ}
    (hmem : c_inf ∈ eInftyM1Constellation) (hq : qFP4 ((2 : ℝ) ^ v) = c_fp4)
    (hr_le : r ≤ ((2 : ℝ) ^ (-v)) ^ 2)
    (hd : 0 ≤ ((2 : ℝ) ^ v - c_fp4) ^ 2 - ((2 : ℝ) ^ v - c_inf) ^ 2)
    (hgap : δ ≤ r * (((2 : ℝ) ^ v - c_fp4) ^ 2 - ((2 : ℝ) ^ v - c_inf) ^ 2)) :
    gInfty v + δ ≤ gFP4 v := by
  rw [gInfty_def, gFP4_def, one_sub_rpow_neg_mul_sq, one_sub_rpow_neg_mul_sq, hq]
  have hsq := sq_le_sq.mpr (abs_sub_qInfty_le (x := (2 : ℝ) ^ v) hmem)
  linarith [mul_le_mul_of_nonneg_right hr_le hd,
    mul_le_mul_of_nonneg_left hsq (sq_nonneg ((2 : ℝ) ^ (-v)))]
private lemma phiMin_lt_phi_of_pos_notMem {y : ℝ} (hy : 0 < y) (hnot : y ∉ fp4PlateauInterval) :
    phiMin < phi y := by
  rw [mem_fp4PlateauInterval_iff] at hnot; by_cases hy_lt : y < 7 / 4
  · by_cases hy1 : y ≤ 3 / 8
    · refine phiMin_lt_phi_of_dyadic_subinterval hy le_rfl
        (lt_min (by linarith) (by linarith) : y / 2 < min y (1 / 5)) (min_le_left _ _)
        (by norm_num : (0 : ℝ) < 15 / 16) fun v _ hz_hi ↦ ?_
      have hz_lt : |(2 : ℝ) ^ v| < 1 / 4 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) v)]
        exact lt_of_le_of_lt (hz_hi.trans (min_le_right _ _)) (by norm_num)
      rw [gFP4_def, qFP4_eq_zero_of_abs_lt_quarter hz_lt, mul_zero, sub_zero, one_pow]
      linarith [gInfty_le_one_sixteenth v]
    · by_cases hy2 : y ≤ 3 / 4
      · refine phiMin_lt_phi_of_dyadic_subinterval hy (by linarith : y / 2 ≤ 3 / 8)
          (lt_min (by linarith) (by norm_num) : (3 / 8 : ℝ) < min y (13 / 32)) (min_le_left _ _)
          (by norm_num : (0 : ℝ) < 1 / 128) fun v hz_lo hz_hi ↦ ?_
        have hz_hi' : (2 : ℝ) ^ v ≤ 13 / 32 := hz_hi.trans (min_le_right _ _)
        exact gInfty_add_le_gFP4_of_witness (c_inf := 3 / 8) (c_fp4 := 1 / 2) (r := 1)
          (by rw [mem_eInftyM1Constellation_iff]; exact Or.inr ⟨-2, by norm_num⟩)
          (qFP4_eq_half_of_mem_Ico ⟨by linarith, by linarith⟩)
          (rpow_neg_sq_ge_one_of_le_one (by linarith)) (by linarith) (by linarith)
      · let y₁ : ℝ := max (y / 2) (3 / 4); let R₀ : ℝ := min y (7 / 8)
        set y₂ : ℝ := (y₁ + R₀) / 2 with hy₂_def
        have hy₁_lt : y₁ < R₀ := max_lt (lt_min (by linarith) (by linarith))
          (lt_min (by linarith) (by norm_num))
        have hy₂_lt : y₂ < 7 / 8 := lt_of_lt_of_le (by linarith : y₂ < R₀) (min_le_right _ _)
        have hy₁_ge : (3 / 4 : ℝ) ≤ y₁ := le_max_right _ _
        refine phiMin_lt_phi_of_dyadic_subinterval (y₁ := y₁) (y₂ := y₂) hy (le_max_left _ _)
          (by linarith) ((by linarith : y₂ ≤ R₀).trans (min_le_left _ _))
          (by linarith : (0 : ℝ) < (7 / 8 - y₂) / 2) fun v hz_lo hz_hi ↦ ?_
        exact gInfty_add_le_gFP4_of_witness (c_inf := 3 / 4) (c_fp4 := 1) (r := 1)
          (by rw [mem_eInftyM1Constellation_iff]; exact Or.inr ⟨-1, by norm_num⟩)
          (qFP4_eq_one_of_mem_Ico ⟨by linarith, by linarith⟩)
          (rpow_neg_sq_ge_one_of_le_one (by linarith)) (by linarith) (by linarith)
  · have hy_gt7 : 7 < y := by by_contra hle7; exact hnot ⟨by linarith, by linarith⟩
    set y₁ : ℝ := (max (y / 2) 7 + y) / 2 with hy₁_def
    have hy₁_gt7 : 7 < y₁ := by linarith [le_max_right (y / 2) 7]
    have hδ_pos : 0 < (y⁻¹) ^ 2 * (4 * (y₁ - 7)) :=
      mul_pos (pow_pos (inv_pos.mpr hy) 2) (by linarith)
    refine phiMin_lt_phi_of_dyadic_subinterval (y₁ := y₁) (y₂ := y) hy
      (by linarith [le_max_left (y / 2) 7])
      (by linarith [max_lt (by linarith : y / 2 < y) hy_gt7]) le_rfl hδ_pos fun v hz_lo hz_hi ↦ ?_
    have hr_le : (y⁻¹) ^ 2 ≤ ((2 : ℝ) ^ (-v)) ^ 2 := by
      rw [Real.rpow_neg (by norm_num)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hy.le)
        (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) v) hz_hi) 2
    exact gInfty_add_le_gFP4_of_witness (c_inf := 8) (c_fp4 := 6) (r := (y⁻¹) ^ 2)
      (by rw [mem_eInftyM1Constellation_iff]; exact Or.inr ⟨3, Or.inl (by norm_num)⟩)
      (qFP4_eq_six_of_mem_Ici (show (5 : ℝ) ≤ (2 : ℝ) ^ v by linarith)) hr_le (by linarith)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

/-- Exact characterization of the minimum locus: `φ(x) = φ_min ↔ |x| ∈ I_FP4 = [7 / 4, 7]`. -/
theorem phi_eq_phiMin_iff {x : ℝ} : phi x = phiMin ↔ |x| ∈ fp4PlateauInterval := by
  rw [← phi_abs]; refine ⟨fun heq ↦ ?_, phi_eq_phiMin_of_mem_fp4PlateauInterval⟩
  by_contra hnot; rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, phi_zero] at heq; linarith [phiMin_le_one_sixteenth]
  · exact (phiMin_lt_phi_of_pos_notMem hpos hnot).ne' heq

/-! ### Exact closed-form evaluation and numerical approximation of `phiMin` -/

private noncomputable def binadePrimitive (c v : ℝ) : ℝ :=
  v + 2 * c / Real.log 2 * (2 : ℝ) ^ (-v) - c ^ 2 / (2 * Real.log 2) * (2 : ℝ) ^ (-(2 * v))
private lemma hasDerivAt_binadePrimitive (c v : ℝ) :
    HasDerivAt (binadePrimitive c) ((1 - (2 : ℝ) ^ (-v) * c) ^ 2) v := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (-x)) (Real.log 2 * (-1) * (2 : ℝ) ^ (-v)) v :=
    HasDerivAt.const_rpow (by norm_num) (hasDerivAt_id v).neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (-(2 * x)))
      (Real.log 2 * (-(2 * 1)) * (2 : ℝ) ^ (-(2 * v))) v :=
    HasDerivAt.const_rpow (by norm_num) ((hasDerivAt_id v).const_mul 2).neg
  have hd : HasDerivAt (binadePrimitive c)
      (1 + 2 * c / Real.log 2 * (Real.log 2 * (-1) * (2 : ℝ) ^ (-v)) -
        c ^ 2 / (2 * Real.log 2) * (Real.log 2 * (-(2 * 1)) * (2 : ℝ) ^ (-(2 * v)))) v := by
    unfold binadePrimitive
    exact ((hasDerivAt_id v).add (hd1.const_mul (2 * c / Real.log 2))).sub
      (hd2.const_mul (c ^ 2 / (2 * Real.log 2)))
  have hpow2 : (2 : ℝ) ^ (-(2 * v)) = ((2 : ℝ) ^ (-v)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  convert hd using 1
  rw [hpow2]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
private lemma intervalIntegral_gInfty_piece (n : ℤ) (a b : ℝ) (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hb2 : b ≤ 2) (hlo : (n : ℝ) - 1 / 2 ≤ (2 : ℝ) ^ a) (hhi : (2 : ℝ) ^ b ≤ (n : ℝ) + 1 / 2) :
    (∫ v in a..b, gInfty v) = binadePrimitive (n : ℝ) b - binadePrimitive (n : ℝ) a := by
  have hcongr : ∫ v in Set.Ico a b, gInfty v =
      ∫ v in Set.Ico a b, (1 - (2 : ℝ) ^ (-v) * (n : ℝ)) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ico fun v hv ↦ by
      have hr : round ((2 : ℝ) ^ v) = n := round_eq_iff.mpr
        ⟨hlo.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv.1),
          (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hv.2).trans_le hhi⟩
      rw [gInfty_eq_round_of_mem_Ico ⟨ha1.trans hv.1, hv.2.trans_le hb2⟩, hr]
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc, hcongr,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun v : ℝ ↦ (1 - (2 : ℝ) ^ (-v) * (n : ℝ)) ^ 2) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hasDerivAt_binadePrimitive (n : ℝ) v) (hcont.intervalIntegrable a b)
private lemma rpow_neg_and_neg_two {v r : ℝ} (hv : (2 : ℝ) ^ v = r) :
    (2 : ℝ) ^ (-v) = r⁻¹ ∧ (2 : ℝ) ^ (-(2 * v)) = (r⁻¹) ^ 2 := by
  have h1 : (2 : ℝ) ^ (-v) = r⁻¹ := by rw [Real.rpow_neg (by norm_num), hv]
  refine ⟨h1, ?_⟩; have heq : -(2 * v) = (-v) * (2 : ℕ) := by push_cast; ring
  rw [heq, Real.rpow_mul (by norm_num), Real.rpow_natCast, h1]

/-- Exact closed form `φ_min = 1 - 24 / (35 log 2)` obtained by integrating `g_∞` on `[1, 2]`. -/
theorem phiMin_eq_closed_form : phiMin = 1 - 24 / (35 * Real.log 2) := by
  rw [← intervalIntegral_gInfty_eq_phiMin 2, (by norm_num : (2 : ℝ) - 1 = 1)]
  let v₁ : ℝ := Real.logb 2 (5 / 2); let v₂ : ℝ := Real.logb 2 (7 / 2)
  have hv₁_pow : (2 : ℝ) ^ v₁ = 5 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hv₂_pow : (2 : ℝ) ^ v₂ = 7 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hv₁_gt : 1 < v₁ := (Real.logb_self_eq_one (b := 2) (by norm_num)).symm ▸
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hv₁₂ : v₁ < v₂ := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hv₂_lt : v₂ < 2 := by
    have h2 : (2 : ℝ) = Real.logb 2 4 := by
      rw [(by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    exact h2 ▸ Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral_split_three intervalIntegrable_gInfty 1 v₁ v₂ 2,
    intervalIntegral_gInfty_piece 2 1 v₁ le_rfl hv₁_gt.le (hv₁₂.le.trans hv₂_lt.le)
      (by norm_num) (by rw [hv₁_pow]; norm_num),
    intervalIntegral_gInfty_piece 3 v₁ v₂ hv₁_gt.le hv₁₂.le hv₂_lt.le
      (by rw [hv₁_pow]; norm_num) (by rw [hv₂_pow]; norm_num),
    intervalIntegral_gInfty_piece 4 v₂ 2 (hv₁_gt.le.trans hv₁₂.le) hv₂_lt.le le_rfl
      (by rw [hv₂_pow]; norm_num) (by norm_num)]
  rcases rpow_neg_and_neg_two hv₁_pow with ⟨h1a, h1b⟩
  rcases rpow_neg_and_neg_two hv₂_pow with ⟨h2a, h2b⟩
  norm_num [binadePrimitive, h1a, h1b, h2a, h2b]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring

/-- Six-decimal-place numerical accuracy `|φ_min - 0.010723| < 10⁻⁶` matching `φ_min ≈ 0.010723`. -/
theorem abs_phiMin_sub_approx_lt : |phiMin - 0.010723| < 1 / 1000000 := by
  rw [phiMin_eq_closed_form, abs_lt]
  have hgt := Real.log_two_gt_d9; have hlt := Real.log_two_lt_d9
  have hpos : 0 < 35 * Real.log 2 := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : 24 / (35 * Real.log 2) < 1 - 0.010723 + 1 / 1000000 :=
      (div_lt_iff₀ hpos).mpr (by linarith)
    linarith
  · have h2 : 1 - 0.010723 - 1 / 1000000 < 24 / (35 * Real.log 2) :=
      (lt_div_iff₀ hpos).mpr (by linarith)
    linarith

end Papers.arxiv_2610_08231
