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

public import Papers.arxiv_2106_16078.RolloutExpectations

/-!
# Almost-Sure State, Deviation, and Second-Moment Bounds for Multiplicative-Noise Rollouts

This module formalizes Assumption 2, Proposition 5, and Lemma 1 (Section 3.3 and Appendix D) of
Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification
of Linear Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`),
under standard Lean axioms:

1. **Exact Lemma 1 constants and affine-recurrence induction**: `constCA`, `constCB`, `constCM`,
   `constCN`, `constCW`, `constCFX`, `constCFU`, `constCFXU`, `constCF`, nonnegativity lemmas,
   and finite-horizon affine-recurrence bounds (`affine_rec_le`, `affine_rec_le_sup`).
2. **Proposition 5 (`arxiv.tex`, lines 724–758)** and the three-term outer-product deviation bound
   `outerMat_dev_ae_le_three_mul` (`3 * cU * cν`, lines 1591–1599).
3. **Lemma 1 (`lem:bounded_system`, lines 779–808 and Appendix D, lines 1472–1700)**: all six
   almost-sure trajectory bounds (`lemma1_state_ae_le`, `lemma1_stateDev_ae_le`,
   `lemma1_stateOuter_ae_le`, `lemma1_stateDevOuter_ae_le`, `lemma1_crossOuterDev_ae_le`,
   `lemma1_stateOuterDev_ae_le`), `lemma1_crossOuterDev_ae_le_of_le`, and the bundled
   `lemma1_bounded_system`.

## Main declarations

* `Papers.arxiv_2106_16078.constCA`, `Papers.arxiv_2106_16078.constCB`,
  `Papers.arxiv_2106_16078.constCM`, `Papers.arxiv_2106_16078.constCN`,
  `Papers.arxiv_2106_16078.constCW`, `Papers.arxiv_2106_16078.constCFX`,
  `Papers.arxiv_2106_16078.constCFU`, `Papers.arxiv_2106_16078.constCFXU`,
  `Papers.arxiv_2106_16078.constCF`, `Papers.arxiv_2106_16078.affine_rec_le`,
  `Papers.arxiv_2106_16078.affine_rec_le_sup`.
* `Papers.arxiv_2106_16078.prop5_initStateDev_ae_le`,
  `Papers.arxiv_2106_16078.prop5_initOuterDev_ae_le`,
  `Papers.arxiv_2106_16078.prop5_inputDev_ae_le`,
  `Papers.arxiv_2106_16078.prop5_noiseKronDev_ae_le`,
  `Papers.arxiv_2106_16078.prop5_noiseKronDev_integral_ae_le`,
  `Papers.arxiv_2106_16078.outerMat_dev_ae_le_three_mul`.
* `Papers.arxiv_2106_16078.rolloutTrajectory_eucNorm_le`,
  `Papers.arxiv_2106_16078.lemma1_state_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_stateDev_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_stateOuter_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_stateDevOuter_ae_le`,
  `Papers.arxiv_2106_16078.crossOuterDev_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_crossOuterDev_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_crossOuterDev_ae_le_of_le`,
  `Papers.arxiv_2106_16078.lemma1_stateOuterDev_ae_le`,
  `Papers.arxiv_2106_16078.lemma1_bounded_system`.

## Source correspondence

* Section 3.3 (`arxiv.tex`, lines 661–821): Assumption 2, Proposition 5 (lines 724–758), Lemma 1
  (`\label{lem:bounded_system}`, lines 779–808).
* Appendix D (`arxiv.tex`, lines 1472–1700): proof of Lemma 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_16078

/-! ### 1. Exact Constants of Lemma 1 and Affine-Recurrence Induction -/

section Lemma1Constants

/-- Constant `c_A := ‖A‖₂ + c_{\bar{A}}` from Lemma 1 (`arxiv.tex`, line 801). -/
def constCA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (cAbar : ℝ) : ℝ := ‖A‖ + cAbar

theorem constCA_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (cAbar : ℝ) :
    constCA A cAbar = ‖A‖ + cAbar := by rfl

theorem constCA_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {cAbar : ℝ} (h : 0 ≤ cAbar) :
    0 ≤ constCA A cAbar := by rw [constCA_def]; exact add_nonneg (norm_nonneg A) h

/-- Constant `c_B := ‖B‖₂ + c_{\bar{B}}` from Lemma 1 (`arxiv.tex`, line 802). -/
def constCB {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (cBbar : ℝ) : ℝ := ‖B‖ + cBbar

theorem constCB_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (cBbar : ℝ) :
    constCB B cBbar = ‖B‖ + cBbar := by rfl

theorem constCB_nonneg {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) {cBbar : ℝ} (h : 0 ≤ cBbar) :
    0 ≤ constCB B cBbar := by rw [constCB_def]; exact add_nonneg (norm_nonneg B) h

/-- State norm bound `c_M` from Lemma 1 (`arxiv.tex`, line 794). -/
def constCM {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar : ℝ) : ℝ :=
  (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
    constCA A cAbar ^ t * cX + ∑ i ∈ Finset.range t, constCA A cAbar ^ i * (constCB B cBbar * cU)

theorem constCM_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar : ℝ) :
    constCM A B ℓ cX cU cAbar cBbar =
      (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
        constCA A cAbar ^ t * cX +
          ∑ i ∈ Finset.range t, constCA A cAbar ^ i * (constCB B cBbar * cU) := by rfl

theorem le_constCM_self {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar : ℝ) : cX ≤ constCM A B ℓ cX cU cAbar cBbar := by
  rw [constCM_def]
  have h := Finset.le_sup' (f := fun t ↦ constCA A cAbar ^ t * cX +
      ∑ i ∈ Finset.range t, constCA A cAbar ^ i * (constCB B cBbar * cU))
    (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))
  simpa only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero] using h

theorem constCM_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) {cX : ℝ} (hcX : 0 ≤ cX) (cU cAbar cBbar : ℝ) :
    0 ≤ constCM A B ℓ cX cU cAbar cBbar := hcX.trans (le_constCM_self A B ℓ cX cU cAbar cBbar)

/-- State-deviation norm bound `c_N` from Lemma 1 (`arxiv.tex`, line 795). -/
def constCN {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) : ℝ :=
  (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
    ‖A‖ ^ t * cμ + ∑ i ∈ Finset.range t,
      ‖A‖ ^ i * (‖B‖ * cν + cAbar * constCM A B ℓ cX cU cAbar cBbar + cBbar * cU)

theorem constCN_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) :
    constCN A B ℓ cX cU cAbar cBbar cμ cν =
      (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
        ‖A‖ ^ t * cμ + ∑ i ∈ Finset.range t,
          ‖A‖ ^ i * (‖B‖ * cν + cAbar * constCM A B ℓ cX cU cAbar cBbar + cBbar * cU) := by rfl

theorem le_constCN_self {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) : cμ ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν := by
  rw [constCN_def]
  have h := Finset.le_sup' (f := fun t ↦ ‖A‖ ^ t * cμ + ∑ i ∈ Finset.range t,
      ‖A‖ ^ i * (‖B‖ * cν + cAbar * constCM A B ℓ cX cU cAbar cBbar + cBbar * cU))
    (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))
  simpa only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero] using h

theorem constCN_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar : ℝ) {cμ : ℝ} (hcμ : 0 ≤ cμ) (cν : ℝ) :
    0 ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν :=
  hcμ.trans (le_constCN_self A B ℓ cX cU cAbar cBbar cμ cν)

/-- Cross-outer-product deviation bound `c_W := c_N c_U + c_M c_ν` (`arxiv.tex`, line 797). -/
def constCW {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) : ℝ :=
  constCN A B ℓ cX cU cAbar cBbar cμ cν * cU + constCM A B ℓ cX cU cAbar cBbar * cν

theorem constCW_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) :
    constCW A B ℓ cX cU cAbar cBbar cμ cν =
      constCN A B ℓ cX cU cAbar cBbar cμ cν * cU + constCM A B ℓ cX cU cAbar cBbar * cν := by rfl

theorem constCW_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) {cX cU : ℝ} (hcX : 0 ≤ cX) (hcU : 0 ≤ cU) (cAbar cBbar : ℝ)
    {cμ cν : ℝ} (hcμ : 0 ≤ cμ) (hcν : 0 ≤ cν) : 0 ≤ constCW A B ℓ cX cU cAbar cBbar cμ cν := by
  rw [constCW_def]
  exact add_nonneg (mul_nonneg (constCN_nonneg A B ℓ cX cU cAbar cBbar hcμ cν) hcU)
    (mul_nonneg (constCM_nonneg A B ℓ hcX cU cAbar cBbar) hcν)

/-- Constant `c_{FX} := (2 ‖A‖₂ c_{\bar{A}} + c_{\Sigma_A'}) c_M^2` (`arxiv.tex`, line 803). -/
def constCFX {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cSigmaA' : ℝ) : ℝ :=
  (2 * ‖A‖ * cAbar + cSigmaA') * constCM A B ℓ cX cU cAbar cBbar ^ 2

theorem constCFX_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cSigmaA' : ℝ) :
    constCFX A B ℓ cX cU cAbar cBbar cSigmaA' =
      (2 * ‖A‖ * cAbar + cSigmaA') * constCM A B ℓ cX cU cAbar cBbar ^ 2 := by rfl

/-- Constant `c_{FU}` (`arxiv.tex`, line 804). -/
def constCFU {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) (cU cBbar cν cSigmaB' : ℝ) : ℝ :=
  3 * (‖B‖ ^ 2 + ‖SigmaB'‖) * cU * cν + (2 * ‖B‖ * cBbar + cSigmaB') * cU ^ 2

theorem constCFU_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) (cU cBbar cν cSigmaB' : ℝ) :
    constCFU B SigmaB' cU cBbar cν cSigmaB' =
      3 * (‖B‖ ^ 2 + ‖SigmaB'‖) * cU * cν + (2 * ‖B‖ * cBbar + cSigmaB') * cU ^ 2 := by rfl

/-- Constant `c_{FXU}` (`arxiv.tex`, line 805). -/
def constCFXU {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) : ℝ :=
  2 * ‖A‖ * ‖B‖ * constCW A B ℓ cX cU cAbar cBbar cμ cν +
    (2 * ‖A‖ * cBbar + 2 * ‖B‖ * cAbar + 2 * cAbar * cBbar) *
      constCM A B ℓ cX cU cAbar cBbar * cU

theorem constCFXU_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cν : ℝ) :
    constCFXU A B ℓ cX cU cAbar cBbar cμ cν =
      2 * ‖A‖ * ‖B‖ * constCW A B ℓ cX cU cAbar cBbar cμ cν +
        (2 * ‖A‖ * cBbar + 2 * ‖B‖ * cAbar + 2 * cAbar * cBbar) *
          constCM A B ℓ cX cU cAbar cBbar * cU := by rfl

/-- State outer-product deviation bound `c_F` from Lemma 1 (`arxiv.tex`, line 796). -/
def constCF {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ) : ℝ :=
  (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
    (‖A‖ ^ 2 + ‖SigmaA'‖) ^ t * cDeltaX + ∑ i ∈ Finset.range t, (‖A‖ ^ 2 + ‖SigmaA'‖) ^ i *
      (constCFX A B ℓ cX cU cAbar cBbar cSigmaA' + constCFU B SigmaB' cU cBbar cν cSigmaB' +
        constCFXU A B ℓ cX cU cAbar cBbar cμ cν)

theorem constCF_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ) :
    constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' =
      (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one fun t ↦
        (‖A‖ ^ 2 + ‖SigmaA'‖) ^ t * cDeltaX + ∑ i ∈ Finset.range t, (‖A‖ ^ 2 + ‖SigmaA'‖) ^ i *
          (constCFX A B ℓ cX cU cAbar cBbar cSigmaA' + constCFU B SigmaB' cU cBbar cν cSigmaB' +
            constCFXU A B ℓ cX cU cAbar cBbar cμ cν) := by rfl

theorem le_constCF_self {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ) :
    cDeltaX ≤ constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' := by
  rw [constCF_def]
  have h := Finset.le_sup' (f := fun t ↦ (‖A‖ ^ 2 + ‖SigmaA'‖) ^ t * cDeltaX +
      ∑ i ∈ Finset.range t, (‖A‖ ^ 2 + ‖SigmaA'‖) ^ i *
        (constCFX A B ℓ cX cU cAbar cBbar cSigmaA' + constCFU B SigmaB' cU cBbar cν cSigmaB' +
          constCFXU A B ℓ cX cU cAbar cBbar cμ cν))
    (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))
  simpa only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero] using h

theorem constCF_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (ℓ : ℕ) (cX cU cAbar cBbar cμ : ℝ) {cDeltaX : ℝ} (hcDeltaX : 0 ≤ cDeltaX)
    (cν cSigmaA' cSigmaB' : ℝ) :
    0 ≤ constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' :=
  hcDeltaX.trans (le_constCF_self A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν
    cSigmaA' cSigmaB')

/-- Finite-horizon affine recurrence bound for `0 ≤ t ≤ ℓ`. -/
theorem affine_rec_le {ℓ : ℕ} {a b c₀ : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ}
    (h0 : f 0 ≤ c₀) (hstep : ∀ t < ℓ, f (t + 1) ≤ a * f t + b) :
    ∀ t ≤ ℓ, f t ≤ a ^ t * c₀ + ∑ i ∈ Finset.range t, a ^ i * b := by
  intro t ht
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have ht_lt : t < ℓ := Nat.lt_of_succ_le ht
    have hprev := mul_le_mul_of_nonneg_left (ih ht_lt.le) ha
    calc f (t + 1) ≤ a * f t + b := hstep t ht_lt
      _ ≤ a * (a ^ t * c₀ + ∑ i ∈ Finset.range t, a ^ i * b) + b := by linarith
      _ = a ^ (t + 1) * c₀ + ((∑ i ∈ Finset.range t, a ^ (i + 1) * b) + a ^ 0 * b) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
          simp_rw [← mul_assoc, ← pow_succ']; ring
      _ = a ^ (t + 1) * c₀ + ∑ i ∈ Finset.range (t + 1), a ^ i * b := by rw [Finset.sum_range_succ']

/-- Uniform maximum form of `affine_rec_le` over `0 ≤ t ≤ ℓ`. -/
theorem affine_rec_le_sup {ℓ : ℕ} {a b c₀ : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ}
    (h0 : f 0 ≤ c₀) (hstep : ∀ t < ℓ, f (t + 1) ≤ a * f t + b) :
    ∀ t ≤ ℓ, f t ≤ (Finset.range (ℓ + 1)).sup' Finset.nonempty_range_add_one
        (fun s ↦ a ^ s * c₀ + ∑ i ∈ Finset.range s, a ^ i * b) := fun t ht ↦
  (affine_rec_le ha h0 hstep t ht).trans
    (Finset.le_sup' (f := fun s ↦ a ^ s * c₀ + ∑ i ∈ Finset.range s, a ^ i * b)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))

end Lemma1Constants

/-! ### 2. Proposition 5 — Almost-Sure Deviation Bounds -/

section Proposition5

/-- **Proposition 5(i)** (`arxiv.tex`, lines 726–729): `eucNorm (x₀ ω - 𝔼[x₀]) ≤ 2 * cX`. -/
theorem prop5_initStateDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x₀ : Ω → Fin n → ℝ} {cX : ℝ}
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX) :
    ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ 2 * cX := by
  have hmean : eucNorm (∫ ω', x₀ ω' ∂μ) ≤ cX := eucNorm_integral_le hx₀
  filter_upwards [hx₀] with ω hω
  linarith [eucNorm_sub_le (x₀ ω) (∫ ω', x₀ ω' ∂μ)]

/-- **Proposition 5(ii)** (`arxiv.tex`, lines 730–733, 747–751):
`eucNorm (vec (x₀ x₀ᵀ - 𝔼[x₀ x₀ᵀ])) ≤ 2 * cX ^ 2`. -/
theorem prop5_initOuterDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x₀ : Ω → Fin n → ℝ} {cX : ℝ}
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX) :
    ∀ᵐ ω ∂μ, eucNorm (Matrix.vec (outerMat (x₀ ω) (x₀ ω) -
        ∫ ω', outerMat (x₀ ω') (x₀ ω') ∂μ)) ≤ 2 * cX ^ 2 := by
  have hvec : ∀ᵐ ω ∂μ, eucNorm (Matrix.vec (outerMat (x₀ ω) (x₀ ω))) ≤ cX ^ 2 := by
    filter_upwards [hx₀] with ω hω
    rw [eucNorm_vec_outerMat, ← sq]; exact pow_le_pow_left₀ (eucNorm_nonneg _) hω 2
  have hmean : eucNorm (∫ ω', Matrix.vec (outerMat (x₀ ω') (x₀ ω')) ∂μ) ≤ cX ^ 2 :=
    eucNorm_integral_le hvec
  filter_upwards [hvec] with ω hω
  rw [Matrix.vec_sub, vec_integral]
  linarith [eucNorm_sub_le (Matrix.vec (outerMat (x₀ ω) (x₀ ω)))
    (∫ ω', Matrix.vec (outerMat (x₀ ω') (x₀ ω')) ∂μ)]

/-- **Proposition 5(iii)** (`arxiv.tex`, lines 734–737): `eucNorm (u ω - 𝔼[u]) ≤ 2 * cU`. -/
theorem prop5_inputDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → Fin m → ℝ} {cU : ℝ}
    (hu : ∀ᵐ ω ∂μ, eucNorm (u ω) ≤ cU) :
    ∀ᵐ ω ∂μ, eucNorm (u ω - ∫ ω', u ω' ∂μ) ≤ 2 * cU :=
  prop5_initStateDev_ae_le hu

/-- **Proposition 5(iv)** (`arxiv.tex`, lines 738–742, 754–755):
`‖M ω ⊗ₖ M ω - Sigma'‖ ≤ cM ^ 2 + ‖Sigma'‖`. -/
theorem prop5_noiseKronDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin m) ℝ}
    (Sigma' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) {cM : ℝ}
    (hM : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ cM) :
    ∀ᵐ ω ∂μ, ‖M ω ⊗ₖ M ω - Sigma'‖ ≤ cM ^ 2 + ‖Sigma'‖ := by
  filter_upwards [hM] with ω hω
  have hsq : ‖M ω ⊗ₖ M ω‖ ≤ cM ^ 2 := by
    rw [l2_opNorm_kronecker, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  linarith [norm_sub_le (M ω ⊗ₖ M ω) Sigma']

/-- Companion bound to Proposition 5(iv): `‖M ω ⊗ₖ M ω - 𝔼[M ⊗ M]‖ ≤ 2 * cM ^ 2`. -/
theorem prop5_noiseKronDev_integral_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin n) (Fin m) ℝ} {cM : ℝ}
    (hM : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ cM) :
    ∀ᵐ ω ∂μ, ‖M ω ⊗ₖ M ω - ∫ ω', M ω' ⊗ₖ M ω' ∂μ‖ ≤ 2 * cM ^ 2 := by
  have hkron : ∀ᵐ ω ∂μ, ‖M ω ⊗ₖ M ω‖ ≤ cM ^ 2 := by
    filter_upwards [hM] with ω hω
    rw [l2_opNorm_kronecker, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hmean : ‖∫ ω', M ω' ⊗ₖ M ω' ∂μ‖ ≤ cM ^ 2 := l2_opNorm_integral_le hkron
  filter_upwards [prop5_noiseKronDev_ae_le (∫ ω', M ω' ⊗ₖ M ω' ∂μ) hM] with ω hω; linarith

/-- Three-term outer-product deviation bound (`arxiv.tex`, lines 1591–1599):
`eucNorm (vec (u uᵀ - 𝔼[u uᵀ])) ≤ 3 * cU * cν`. -/
theorem outerMat_dev_ae_le_three_mul {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → Fin m → ℝ} {cU cν : ℝ}
    (hu_meas : AEMeasurable u μ) (hu_bdd : ∀ᵐ ω ∂μ, eucNorm (u ω) ≤ cU)
    (hd_bdd : ∀ᵐ ω ∂μ, eucNorm (u ω - ∫ ω', u ω' ∂μ) ≤ cν) :
    ∀ᵐ ω ∂μ, eucNorm (Matrix.vec (outerMat (u ω) (u ω) -
        ∫ ω', outerMat (u ω') (u ω') ∂μ)) ≤ 3 * cU * cν := by
  set μu : Fin m → ℝ := ∫ ω', u ω' ∂μ
  have hμu : eucNorm μu ≤ cU := eucNorm_integral_le hu_bdd
  have hcU : 0 ≤ cU := (eucNorm_nonneg μu).trans hμu
  have hu_int : Integrable u μ := integrable_of_ae_eucNorm_le hu_meas hu_bdd
  have huu_int : Integrable (fun ω ↦ outerMat (u ω) (u ω)) μ := by
    have hc : Continuous fun v : Fin m → ℝ ↦ outerMat v v :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).mul (continuous_apply j)
    refine integrable_of_ae_l2_opNorm_le (C := cU ^ 2) (hc.measurable.comp_aemeasurable hu_meas) ?_
    filter_upwards [hu_bdd] with ω hω
    rw [l2_opNorm_outerMat_self]; exact pow_le_pow_left₀ (eucNorm_nonneg _) hω 2
  let Rμ : (Fin m → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ outerMat v μu, map_add' := fun v₁ v₂ ↦ outerMat_add_left v₁ v₂ μu
      map_smul' := fun c v ↦ by ext i j; simp [outerMat_apply, mul_assoc] }
  have hint_ud : (∫ ω', outerMat (u ω') (u ω' - μu) ∂μ) =
      (∫ ω', outerMat (u ω') (u ω') ∂μ) - outerMat μu μu := by
    have hRu : Integrable (fun ω' ↦ Rμ (u ω')) μ := Rμ.integrable_comp hu_int
    have hf : (fun ω' ↦ outerMat (u ω') (u ω' - μu)) =
        fun ω' ↦ outerMat (u ω') (u ω') - Rμ (u ω') := by
      funext ω'; ext i j; change u ω' i * (u ω' j - μu j) = u ω' i * u ω' j - u ω' i * μu j; ring
    rw [hf, integral_sub huu_int hRu, Rμ.integral_comp_comm hu_int]; rfl
  have hmean_ud : eucNorm (∫ ω', Matrix.vec (outerMat (u ω') (u ω' - μu)) ∂μ) ≤ cU * cν := by
    refine eucNorm_integral_le ?_
    filter_upwards [hu_bdd, hd_bdd] with ω hω hdω
    rw [eucNorm_vec_outerMat]; exact mul_le_mul hω hdω (eucNorm_nonneg _) hcU
  filter_upwards [hu_bdd, hd_bdd] with ω hω hdω
  have hdec : outerMat (u ω) (u ω) - ∫ ω', outerMat (u ω') (u ω') ∂μ =
      outerMat (u ω) (u ω - μu) + outerMat (u ω - μu) μu -
        ∫ ω', outerMat (u ω') (u ω' - μu) ∂μ := by
    rw [hint_ud]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, outerMat_apply,
      Pi.sub_apply]; ring
  rw [hdec, Matrix.vec_sub, Matrix.vec_add, vec_integral]
  have h1 : eucNorm (Matrix.vec (outerMat (u ω) (u ω - μu))) ≤ cU * cν := by
    rw [eucNorm_vec_outerMat]; exact mul_le_mul hω hdω (eucNorm_nonneg _) hcU
  have h2 : eucNorm (Matrix.vec (outerMat (u ω - μu) μu)) ≤ cU * cν := by
    rw [eucNorm_vec_outerMat, mul_comm]; exact mul_le_mul hμu hdω (eucNorm_nonneg _) hcU
  linarith [eucNorm_sub_le (Matrix.vec (outerMat (u ω) (u ω - μu)) +
      Matrix.vec (outerMat (u ω - μu) μu)) (∫ ω', Matrix.vec (outerMat (u ω') (u ω' - μu)) ∂μ),
    eucNorm_add_le (Matrix.vec (outerMat (u ω) (u ω - μu)))
      (Matrix.vec (outerMat (u ω - μu) μu))]

end Proposition5

/-! ### 3. Lemma 1 (`lem:bounded_system`, Appendix D) — All Six Almost-Sure Bounds -/

section Lemma1

private lemma kronecker_add_both_sq {p q r s : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (C D : Matrix (Fin r) (Fin s) ℝ) :
    (A + B) ⊗ₖ (C + D) = A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C + B ⊗ₖ D := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.add_apply, Matrix.kronecker_apply]; ring

/-- Deterministic pointwise state-norm bound along a rollout trajectory (`arxiv.tex`,
lines 1473–1494). -/
theorem rolloutTrajectory_eucNorm_le {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → Matrix (Fin n) (Fin n) ℝ) (Bbar : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) {ℓ : ℕ} {cX cU cAbar cBbar : ℝ}
    (hx₀ : eucNorm x₀ ≤ cX) (hu : ∀ s < ℓ, eucNorm (u s) ≤ cU)
    (hAbar : ∀ s < ℓ, ‖Abar s‖ ≤ cAbar) (hBbar : ∀ s < ℓ, ‖Bbar s‖ ≤ cBbar) :
    ∀ t ≤ ℓ, eucNorm (rolloutTrajectory A B Abar Bbar x₀ u t) ≤
      constCM A B ℓ cX cU cAbar cBbar := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · intro t ht; obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact hx₀.trans (le_constCM_self A B 0 cX cU cAbar cBbar)
  · have hcAbar : 0 ≤ cAbar := (norm_nonneg (Abar 0)).trans (hAbar 0 hℓ_pos)
    have hcBbar : 0 ≤ cBbar := (norm_nonneg (Bbar 0)).trans (hBbar 0 hℓ_pos)
    rw [constCM_def]
    refine affine_rec_le_sup (constCA_nonneg A hcAbar) hx₀ fun t ht ↦ ?_
    rw [rolloutTrajectory_succ]
    change eucNorm ((A + Abar t) *ᵥ _ + (B + Bbar t) *ᵥ _) ≤ _
    have hA_le : ‖A + Abar t‖ ≤ constCA A cAbar := by
      rw [constCA_def]; linarith [norm_add_le A (Abar t), hAbar t ht]
    have hB_le : ‖B + Bbar t‖ ≤ constCB B cBbar := by
      rw [constCB_def]; linarith [norm_add_le B (Bbar t), hBbar t ht]
    have h1 := mul_le_mul_of_nonneg_right hA_le
      (eucNorm_nonneg (rolloutTrajectory A B Abar Bbar x₀ u t))
    have h2 := mul_le_mul hB_le (hu t ht) (eucNorm_nonneg (u t)) (constCB_nonneg B hcBbar)
    linarith [eucNorm_add_le ((A + Abar t) *ᵥ rolloutTrajectory A B Abar Bbar x₀ u t)
        ((B + Bbar t) *ᵥ u t),
      eucNorm_mulVec_le (A + Abar t) (rolloutTrajectory A B Abar Bbar x₀ u t),
      eucNorm_mulVec_le (B + Bbar t) (u t)]

private lemma ae_forall_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} {ℓ : ℕ} (h : ∀ s < ℓ, ∀ᵐ ω ∂μ, P s ω) :
    ∀ᵐ ω ∂μ, ∀ s < ℓ, P s ω := by
  rw [ae_all_iff]; intro s
  by_cases hs : s < ℓ
  · filter_upwards [h s hs] with ω hω _ using hω
  · exact Filter.Eventually.of_forall fun _ hlt ↦ (hs hlt).elim

/-- **Lemma 1, Claim 1** (`arxiv.tex`, lines 782, 1473–1494): `eucNorm (x_t) ≤ c_M`. -/
theorem lemma1_state_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar : ℝ}
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX) (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      eucNorm (rolloutState A B Abar Bbar x₀ u t ω) ≤ constCM A B ℓ cX cU cAbar cBbar := by
  filter_upwards [hx₀, ae_forall_lt hu, ae_forall_lt hAbar, ae_forall_lt hBbar] with
    ω h0 huω hAω hBω
  exact rolloutTrajectory_eucNorm_le A B _ _ _ _ h0 huω hAω hBω

/-- **Lemma 1, Claim 2** (`arxiv.tex`, lines 783, 1496–1521): `eucNorm (x_t - 𝔼[x_t]) ≤ c_N`. -/
theorem lemma1_stateDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cν : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s < ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      eucNorm (rolloutState A B Abar Bbar x₀ u t ω -
        ∫ ω', rolloutState A B Abar Bbar x₀ u t ω' ∂μ) ≤
        constCN A B ℓ cX cU cAbar cBbar cμ cν := by
  let x := rolloutState A B Abar Bbar x₀ u
  have hmean := expected_rolloutTrajectory_eq A B (integrable_of_ae_eucNorm_le hx₀_meas hx₀)
    (fun s hs ↦ integrable_of_ae_eucNorm_le (hu_meas s hs) (hu s hs))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hAbar_meas s hs) (hAbar s hs))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hBbar_meas s hs) (hBbar s hs))
    hIndA hIndB hAbar0 hBbar0
  have hx_bdd := lemma1_state_ae_le A B hx₀ hu hAbar hBbar
  filter_upwards [he₀, hx_bdd, ae_forall_lt hu, ae_forall_lt hd, ae_forall_lt hAbar,
    ae_forall_lt hBbar] with ω he₀ω hxω huω hdω hAω hBω
  rw [constCN_def]
  refine affine_rec_le_sup (norm_nonneg A) he₀ω fun t ht ↦ ?_
  have hstep_mean : (∫ ω', x (t + 1) ω' ∂μ) = A *ᵥ (∫ ω', x t ω' ∂μ) + B *ᵥ (∫ ω', u t ω' ∂μ) := by
    rw [hmean (t + 1) ht, hmean t ht.le]; rfl
  have he_step : x (t + 1) ω - ∫ ω', x (t + 1) ω' ∂μ =
      A *ᵥ (x t ω - ∫ ω', x t ω' ∂μ) + B *ᵥ (u t ω - ∫ ω', u t ω' ∂μ) +
        Abar t ω *ᵥ x t ω + Bbar t ω *ᵥ u t ω := by
    rw [hstep_mean]
    change (A + Abar t ω) *ᵥ x t ω + (B + Bbar t ω) *ᵥ u t ω - _ = _
    ext i; simp only [Pi.add_apply, Pi.sub_apply, add_mulVec, mulVec_sub]; ring
  rw [he_step]
  have h1 := mul_le_mul_of_nonneg_left (hdω t ht) (norm_nonneg B)
  have h2 := mul_le_mul (hAω t ht) (hxω t ht.le) (eucNorm_nonneg _)
    ((norm_nonneg (Abar t ω)).trans (hAω t ht))
  have h3 := mul_le_mul (hBω t ht) (huω t ht) (eucNorm_nonneg _)
    ((norm_nonneg (Bbar t ω)).trans (hBω t ht))
  linarith [eucNorm_add_le (A *ᵥ (x t ω - ∫ ω', x t ω' ∂μ) + B *ᵥ (u t ω - ∫ ω', u t ω' ∂μ) +
      Abar t ω *ᵥ x t ω) (Bbar t ω *ᵥ u t ω),
    eucNorm_add_le (A *ᵥ (x t ω - ∫ ω', x t ω' ∂μ) + B *ᵥ (u t ω - ∫ ω', u t ω' ∂μ))
      (Abar t ω *ᵥ x t ω),
    eucNorm_add_le (A *ᵥ (x t ω - ∫ ω', x t ω' ∂μ)) (B *ᵥ (u t ω - ∫ ω', u t ω' ∂μ)),
    eucNorm_mulVec_le A (x t ω - ∫ ω', x t ω' ∂μ), eucNorm_mulVec_le B (u t ω - ∫ ω', u t ω' ∂μ),
    eucNorm_mulVec_le (Abar t ω) (x t ω), eucNorm_mulVec_le (Bbar t ω) (u t ω)]

/-- **Lemma 1, Claim 3** (`arxiv.tex`, lines 784, 1523–1528): `‖x_t x_tᵀ‖₂ ≤ c_M ^ 2`. -/
theorem lemma1_stateOuter_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar : ℝ}
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX) (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      ‖outerMat (rolloutState A B Abar Bbar x₀ u t ω)
          (rolloutState A B Abar Bbar x₀ u t ω)‖ ≤ constCM A B ℓ cX cU cAbar cBbar ^ 2 := by
  filter_upwards [lemma1_state_ae_le A B hx₀ hu hAbar hBbar] with ω hω t ht
  rw [l2_opNorm_outerMat_self]; exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω t ht) 2

/-- **Lemma 1, Claim 4** (`arxiv.tex`, lines 785, 1523–1528): `‖e_t e_tᵀ‖₂ ≤ c_N ^ 2`. -/
theorem lemma1_stateDevOuter_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cν : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s < ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      ‖outerMat (rolloutState A B Abar Bbar x₀ u t ω -
            ∫ ω', rolloutState A B Abar Bbar x₀ u t ω' ∂μ)
          (rolloutState A B Abar Bbar x₀ u t ω -
            ∫ ω', rolloutState A B Abar Bbar x₀ u t ω' ∂μ)‖ ≤
        constCN A B ℓ cX cU cAbar cBbar cμ cν ^ 2 := by
  filter_upwards [lemma1_stateDev_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hAbar0 hBbar0] with ω hω t ht
  rw [l2_opNorm_outerMat_self]; exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω t ht) 2

/-- Single-step cross-outer-product deviation bound (`arxiv.tex`, lines 1600–1612). -/
theorem crossOuterDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → Fin n → ℝ} {u : Ω → Fin m → ℝ} {cM cN cU cν : ℝ}
    (hind : IndepFun x u μ) (hx_int : Integrable x μ) (hu_int : Integrable u μ)
    (hx_bdd : ∀ᵐ ω ∂μ, eucNorm (x ω) ≤ cM) (he_bdd : ∀ᵐ ω ∂μ, eucNorm (x ω - ∫ ω', x ω' ∂μ) ≤ cN)
    (hu_bdd : ∀ᵐ ω ∂μ, eucNorm (u ω) ≤ cU) (hd_bdd : ∀ᵐ ω ∂μ, eucNorm (u ω - ∫ ω', u ω' ∂μ) ≤ cν) :
    ∀ᵐ ω ∂μ, eucNorm (Matrix.vec (outerMat (x ω) (u ω) -
        ∫ ω', outerMat (x ω') (u ω') ∂μ)) ≤ cN * cU + cM * cν := by
  have hmean_x : eucNorm (∫ ω', x ω' ∂μ) ≤ cM := eucNorm_integral_le hx_bdd
  have hcM : 0 ≤ cM := (eucNorm_nonneg _).trans hmean_x
  have hcN : 0 ≤ cN := by obtain ⟨ω₀, hω₀⟩ := he_bdd.exists; exact (eucNorm_nonneg _).trans hω₀
  have hmean_xu := integral_outerMat_of_indepFun hind hx_int hu_int
  filter_upwards [he_bdd, hu_bdd, hd_bdd] with ω heω huω hdω
  have hdec : outerMat (x ω) (u ω) - ∫ ω', outerMat (x ω') (u ω') ∂μ =
      outerMat (x ω - ∫ ω', x ω' ∂μ) (u ω) + outerMat (∫ ω', x ω' ∂μ) (u ω - ∫ ω', u ω' ∂μ) := by
    rw [hmean_xu]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, outerMat_apply,
      Pi.sub_apply]; ring
  rw [hdec, Matrix.vec_add]
  have h1 := mul_le_mul heω huω (eucNorm_nonneg _) hcN
  have h2 := mul_le_mul hmean_x hdω (eucNorm_nonneg _) hcM
  have ht := eucNorm_add_le (Matrix.vec (outerMat (x ω - ∫ ω', x ω' ∂μ) (u ω)))
    (Matrix.vec (outerMat (∫ ω', x ω' ∂μ) (u ω - ∫ ω', u ω' ∂μ)))
  rw [eucNorm_vec_outerMat, eucNorm_vec_outerMat] at ht; linarith

/-- **Lemma 1, Claim 6** (`arxiv.tex`, lines 790, 1600–1612): almost surely for all `t < ℓ`,
`eucNorm (vec (x_t u_tᵀ - 𝔼[x_t u_tᵀ])) ≤ c_W`. -/
theorem lemma1_crossOuterDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cν : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s < ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ)
    (hStateInput : ∀ s < ℓ, IndepFun (rolloutState A B Abar Bbar x₀ u s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t < ℓ,
      eucNorm (Matrix.vec (outerMat (rolloutState A B Abar Bbar x₀ u t ω) (u t ω) -
        ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω') (u t ω') ∂μ)) ≤
        constCW A B ℓ cX cU cAbar cBbar cμ cν := by
  have hx_int := integrable_rolloutTrajectory A B (integrable_of_ae_eucNorm_le hx₀_meas hx₀)
    (fun s hs ↦ integrable_of_ae_eucNorm_le (hu_meas s hs) (hu s hs))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hAbar_meas s hs) (hAbar s hs))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hBbar_meas s hs) (hBbar s hs)) hIndA hIndB
  have hx_bdd := lemma1_state_ae_le A B hx₀ hu hAbar hBbar
  have he_bdd := lemma1_stateDev_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hAbar0 hBbar0
  refine ae_forall_lt fun t ht ↦ ?_
  rw [constCW_def]
  exact crossOuterDev_ae_le (hStateInput t ht) (hx_int t ht.le)
    (integrable_of_ae_eucNorm_le (hu_meas t ht) (hu t ht))
    (hx_bdd.mono fun ω hω ↦ hω t ht.le) (he_bdd.mono fun ω hω ↦ hω t ht.le) (hu t ht) (hd t ht)

/-- **Lemma 1, Claim 6 extended to `t ≤ ℓ`** when an input `u ℓ` is also given at step `ℓ`. -/
theorem lemma1_crossOuterDev_ae_le_of_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cν : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s ≤ ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hu : ∀ s ≤ ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s ≤ ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ)
    (hStateInput : ∀ s ≤ ℓ, IndepFun (rolloutState A B Abar Bbar x₀ u s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      eucNorm (Matrix.vec (outerMat (rolloutState A B Abar Bbar x₀ u t ω) (u t ω) -
        ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω') (u t ω') ∂μ)) ≤
        constCW A B ℓ cX cU cAbar cBbar cμ cν := by
  have hx_int := integrable_rolloutTrajectory A B (integrable_of_ae_eucNorm_le hx₀_meas hx₀)
    (fun s hs ↦ integrable_of_ae_eucNorm_le (hu_meas s hs.le) (hu s hs.le))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hAbar_meas s hs) (hAbar s hs))
    (fun s hs ↦ integrable_of_ae_l2_opNorm_le (hBbar_meas s hs) (hBbar s hs)) hIndA hIndB
  have hx_bdd := lemma1_state_ae_le A B hx₀ (fun s hs ↦ hu s hs.le) hAbar hBbar
  have he_bdd := lemma1_stateDev_ae_le A B hx₀_meas (fun s hs ↦ hu_meas s hs.le)
    hAbar_meas hBbar_meas hx₀ he₀ (fun s hs ↦ hu s hs.le) (fun s hs ↦ hd s hs.le)
    hAbar hBbar hIndA hIndB hAbar0 hBbar0
  have hlt : ∀ᵐ ω ∂μ, ∀ t < ℓ + 1,
      eucNorm (Matrix.vec (outerMat (rolloutState A B Abar Bbar x₀ u t ω) (u t ω) -
        ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω') (u t ω') ∂μ)) ≤
        constCW A B ℓ cX cU cAbar cBbar cμ cν :=
    ae_forall_lt fun t ht ↦ by
      have htle := Nat.lt_succ_iff.mp ht
      rw [constCW_def]
      exact crossOuterDev_ae_le (hStateInput t htle) (hx_int t htle)
        (integrable_of_ae_eucNorm_le (hu_meas t htle) (hu t htle))
        (hx_bdd.mono fun ω hω ↦ hω t htle) (he_bdd.mono fun ω hω ↦ hω t htle)
        (hu t htle) (hd t htle)
  filter_upwards [hlt] with ω hω t ht using hω t (Nat.lt_succ_of_le ht)

private lemma integrable_kronecker_self_of_ae {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix (Fin p) (Fin q) ℝ} {C : ℝ}
    (hM_meas : AEMeasurable M μ) (hM_bdd : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ C) :
    Integrable (fun ω ↦ M ω ⊗ₖ M ω) μ := by
  have hc : Continuous fun N : Matrix (Fin p) (Fin q) ℝ ↦ N ⊗ₖ N :=
    continuous_pi fun r ↦ continuous_pi fun c ↦
      ((continuous_apply c.1).comp (continuous_apply r.1)).mul
        ((continuous_apply c.2).comp (continuous_apply r.2))
  refine integrable_of_ae_l2_opNorm_le (C := C ^ 2) (hc.measurable.comp_aemeasurable hM_meas) ?_
  filter_upwards [hM_bdd] with ω hω
  rw [l2_opNorm_kronecker, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integrable_vec_outerMat_self_of_ae {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Fin p → ℝ} {C : ℝ}
    (hv_meas : AEMeasurable v μ) (hv_bdd : ∀ᵐ ω ∂μ, eucNorm (v ω) ≤ C) :
    Integrable (fun ω ↦ Matrix.vec (outerMat (v ω) (v ω))) μ := by
  have hc : Continuous fun x : Fin p → ℝ ↦ Matrix.vec (outerMat x x) :=
    continuous_pi fun ij ↦ (continuous_apply ij.2).mul (continuous_apply ij.1)
  refine integrable_of_ae_eucNorm_le (C := C ^ 2) (hc.measurable.comp_aemeasurable hv_meas) ?_
  filter_upwards [hv_bdd] with ω hω
  rw [eucNorm_vec_outerMat, ← sq]; exact pow_le_pow_left₀ (eucNorm_nonneg _) hω 2

private lemma eucNorm_kronecker_self_dev_le {p q : ℕ}
    (M Mbar : Matrix (Fin p) (Fin q) ℝ) (Sigma' : Matrix (Fin p × Fin p) (Fin q × Fin q) ℝ)
    (v : Fin q → ℝ) (Vbar : Fin q × Fin q → ℝ) :
    eucNorm (((M + Mbar) ⊗ₖ (M + Mbar)) *ᵥ Matrix.vec (outerMat v v) -
        (M ⊗ₖ M + Sigma') *ᵥ Vbar) ≤
      (‖M‖ ^ 2 + ‖Sigma'‖) * eucNorm (Matrix.vec (outerMat v v) - Vbar) +
        (2 * ‖M‖ * ‖Mbar‖ + ‖Mbar ⊗ₖ Mbar - Sigma'‖) * eucNorm v ^ 2 := by
  let V : Fin q × Fin q → ℝ := Matrix.vec (outerMat v v)
  have hdec : ((M + Mbar) ⊗ₖ (M + Mbar)) *ᵥ V - (M ⊗ₖ M + Sigma') *ᵥ Vbar =
      (M ⊗ₖ M) *ᵥ (V - Vbar) + (M ⊗ₖ Mbar) *ᵥ V + (Mbar ⊗ₖ M) *ᵥ V +
        (Mbar ⊗ₖ Mbar - Sigma') *ᵥ V + Sigma' *ᵥ (V - Vbar) := by
    rw [kronecker_add_both_sq]; ext r
    simp only [Pi.add_apply, Pi.sub_apply, add_mulVec, sub_mulVec, mulVec_sub]; ring
  rw [hdec]
  have hV : eucNorm V = eucNorm v ^ 2 := by
    change eucNorm (Matrix.vec (outerMat v v)) = eucNorm v ^ 2; rw [eucNorm_vec_outerMat, sq]
  have h1 := eucNorm_mulVec_le (M ⊗ₖ M) (V - Vbar)
  have h2 := eucNorm_mulVec_le (M ⊗ₖ Mbar) V; have h3 := eucNorm_mulVec_le (Mbar ⊗ₖ M) V
  have h4 := eucNorm_mulVec_le (Mbar ⊗ₖ Mbar - Sigma') V
  have h5 := eucNorm_mulVec_le Sigma' (V - Vbar)
  rw [l2_opNorm_kronecker] at h1 h2 h3; rw [hV] at h2 h3 h4
  linarith [eucNorm_add_le ((M ⊗ₖ M) *ᵥ (V - Vbar) + (M ⊗ₖ Mbar) *ᵥ V + (Mbar ⊗ₖ M) *ᵥ V +
      (Mbar ⊗ₖ Mbar - Sigma') *ᵥ V) (Sigma' *ᵥ (V - Vbar)),
    eucNorm_add_le ((M ⊗ₖ M) *ᵥ (V - Vbar) + (M ⊗ₖ Mbar) *ᵥ V + (Mbar ⊗ₖ M) *ᵥ V)
      ((Mbar ⊗ₖ Mbar - Sigma') *ᵥ V),
    eucNorm_add_le ((M ⊗ₖ M) *ᵥ (V - Vbar) + (M ⊗ₖ Mbar) *ᵥ V) ((Mbar ⊗ₖ M) *ᵥ V),
    eucNorm_add_le ((M ⊗ₖ M) *ᵥ (V - Vbar)) ((M ⊗ₖ Mbar) *ᵥ V)]

private lemma eucNorm_kronecker_cross_dev_le {p q₁ q₂ : ℕ}
    (M₁ M₁bar : Matrix (Fin p) (Fin q₁) ℝ) (M₂ M₂bar : Matrix (Fin p) (Fin q₂) ℝ)
    (v₁ : Fin q₂ → ℝ) (v₂ : Fin q₁ → ℝ) (Wbar : Fin q₁ × Fin q₂ → ℝ) :
    eucNorm (((M₁ + M₁bar) ⊗ₖ (M₂ + M₂bar)) *ᵥ Matrix.vec (outerMat v₁ v₂) -
        (M₁ ⊗ₖ M₂) *ᵥ Wbar) ≤
      ‖M₁‖ * ‖M₂‖ * eucNorm (Matrix.vec (outerMat v₁ v₂) - Wbar) +
        (‖M₁‖ * ‖M₂bar‖ + ‖M₁bar‖ * ‖M₂‖ + ‖M₁bar‖ * ‖M₂bar‖) * (eucNorm v₁ * eucNorm v₂) := by
  let W : Fin q₁ × Fin q₂ → ℝ := Matrix.vec (outerMat v₁ v₂)
  have hdec : ((M₁ + M₁bar) ⊗ₖ (M₂ + M₂bar)) *ᵥ W - (M₁ ⊗ₖ M₂) *ᵥ Wbar =
      (M₁ ⊗ₖ M₂) *ᵥ (W - Wbar) + (M₁ ⊗ₖ M₂bar) *ᵥ W +
        (M₁bar ⊗ₖ M₂) *ᵥ W + (M₁bar ⊗ₖ M₂bar) *ᵥ W := by
    rw [kronecker_add_both_sq]; ext r
    simp only [Pi.add_apply, Pi.sub_apply, add_mulVec, mulVec_sub]; ring
  rw [hdec]
  have hW : eucNorm W = eucNorm v₁ * eucNorm v₂ := eucNorm_vec_outerMat v₁ v₂
  have h1 := eucNorm_mulVec_le (M₁ ⊗ₖ M₂) (W - Wbar)
  have h2 := eucNorm_mulVec_le (M₁ ⊗ₖ M₂bar) W
  have h3 := eucNorm_mulVec_le (M₁bar ⊗ₖ M₂) W; have h4 := eucNorm_mulVec_le (M₁bar ⊗ₖ M₂bar) W
  rw [l2_opNorm_kronecker] at h1 h2 h3 h4; rw [hW] at h2 h3 h4
  linarith [eucNorm_add_le ((M₁ ⊗ₖ M₂) *ᵥ (W - Wbar) + (M₁ ⊗ₖ M₂bar) *ᵥ W + (M₁bar ⊗ₖ M₂) *ᵥ W)
      ((M₁bar ⊗ₖ M₂bar) *ᵥ W),
    eucNorm_add_le ((M₁ ⊗ₖ M₂) *ᵥ (W - Wbar) + (M₁ ⊗ₖ M₂bar) *ᵥ W) ((M₁bar ⊗ₖ M₂) *ᵥ W),
    eucNorm_add_le ((M₁ ⊗ₖ M₂) *ᵥ (W - Wbar)) ((M₁ ⊗ₖ M₂bar) *ᵥ W)]

/-- **Lemma 1, Claim 5** (`arxiv.tex`, lines 789, 1613–1699): almost surely for all `t ≤ ℓ`,
`eucNorm (vec (x_t x_tᵀ - 𝔼[x_t x_tᵀ])) ≤ c_F`. -/
theorem lemma1_stateOuterDev_ae_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s < ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hΔX₀ : ∀ᵐ ω ∂μ,
      eucNorm (Matrix.vec (outerMat (x₀ ω) (x₀ ω) - ∫ ω', outerMat (x₀ ω') (x₀ ω') ∂μ)) ≤ cDeltaX)
    (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hSigA_bdd : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω ⊗ₖ Abar s ω - SigmaA'‖ ≤ cSigmaA')
    (hSigB_bdd : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω ⊗ₖ Bbar s ω - SigmaB'‖ ≤ cSigmaB')
    (hNoiseStep : ∀ s < ℓ, IndepFun (fun ω ↦ (Abar s ω, Bbar s ω))
      (fun ω ↦ (rolloutState A B Abar Bbar x₀ u s ω, u s ω)) μ)
    (hNoiseAB : ∀ s < ℓ, IndepFun (Abar s) (Bbar s) μ)
    (hStateInput : ∀ s < ℓ, IndepFun (rolloutState A B Abar Bbar x₀ u s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0)
    (hSigA : ∀ s < ℓ, (∫ ω, Abar s ω ⊗ₖ Abar s ω ∂μ) = SigmaA')
    (hSigB : ∀ s < ℓ, (∫ ω, Bbar s ω ⊗ₖ Bbar s ω ∂μ) = SigmaB') :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      eucNorm (Matrix.vec (outerMat (rolloutState A B Abar Bbar x₀ u t ω)
          (rolloutState A B Abar Bbar x₀ u t ω) -
        ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω')
          (rolloutState A B Abar Bbar x₀ u t ω') ∂μ)) ≤
        constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' := by
  let x := rolloutState A B Abar Bbar x₀ u
  have hIndA : ∀ s < ℓ, IndepFun (Abar s) (x s) μ := fun s hs ↦
    (hNoiseStep s hs).comp measurable_fst measurable_fst
  have hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ := fun s hs ↦
    (hNoiseStep s hs).comp measurable_snd measurable_snd
  have hx_bdd := lemma1_state_ae_le A B hx₀ hu hAbar hBbar
  have hW_bdd := lemma1_crossOuterDev_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hStateInput hAbar0 hBbar0
  have hΔU_bdd : ∀ s < ℓ, ∀ᵐ ω ∂μ,
      eucNorm (Matrix.vec (outerMat (u s ω) (u s ω) - ∫ ω', outerMat (u s ω') (u s ω') ∂μ)) ≤
        3 * cU * cν := fun s hs ↦ outerMat_dev_ae_le_three_mul (hu_meas s hs) (hu s hs) (hd s hs)
  have hx_meas : ∀ t ≤ ℓ, AEMeasurable (x t) μ := fun t ht ↦
    aemeasurable_rolloutTrajectory A B hx₀_meas (fun s hs ↦ hu_meas s (lt_of_lt_of_le hs ht))
      (fun s hs ↦ hAbar_meas s (lt_of_lt_of_le hs ht))
      (fun s hs ↦ hBbar_meas s (lt_of_lt_of_le hs ht))
  have hx_int : ∀ t ≤ ℓ, Integrable (x t) μ := fun t ht ↦
    integrable_of_ae_eucNorm_le (hx_meas t ht) (hx_bdd.mono fun ω hω ↦ hω t ht)
  have hu_int : ∀ s < ℓ, Integrable (u s) μ := fun s hs ↦
    integrable_of_ae_eucNorm_le (hu_meas s hs) (hu s hs)
  have hfull_exp : ∀ t < ℓ,
      (∫ ω, Matrix.vec (outerMat (x (t + 1) ω) (x (t + 1) ω)) ∂μ) =
        (A ⊗ₖ A + SigmaA') *ᵥ (∫ ω, Matrix.vec (outerMat (x t ω) (x t ω)) ∂μ) +
          (B ⊗ₖ B + SigmaB') *ᵥ (∫ ω, Matrix.vec (outerMat (u t ω) (u t ω)) ∂μ) +
          (B ⊗ₖ A) *ᵥ (∫ ω, Matrix.vec (outerMat (x t ω) (u t ω)) ∂μ) +
          (A ⊗ₖ B) *ᵥ (∫ ω, Matrix.vec (outerMat (u t ω) (x t ω)) ∂μ) := fun t ht ↦
    (expected_vec_outerMat_rollout_step A B SigmaA' SigmaB' (hx_int t ht.le)
      (integrable_vec_outerMat_self_of_ae (hx_meas t ht.le) (hx_bdd.mono fun ω hω ↦ hω t ht.le))
      (hu_int t ht) (integrable_vec_outerMat_self_of_ae (hu_meas t ht) (hu t ht))
      (integrable_of_ae_l2_opNorm_le (hAbar_meas t ht) (hAbar t ht))
      (integrable_of_ae_l2_opNorm_le (hBbar_meas t ht) (hBbar t ht))
      (integrable_kronecker_self_of_ae (hAbar_meas t ht) (hAbar t ht))
      (integrable_kronecker_self_of_ae (hBbar_meas t ht) (hBbar t ht))
      (hNoiseStep t ht) (hNoiseAB t ht) (hStateInput t ht)
      (hAbar0 t ht) (hBbar0 t ht) (hSigA t ht) (hSigB t ht)).2
  let trCLM : Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  filter_upwards [hΔX₀, hx_bdd, hW_bdd, ae_forall_lt hu, ae_forall_lt hAbar, ae_forall_lt hBbar,
    ae_forall_lt hSigA_bdd, ae_forall_lt hSigB_bdd, ae_forall_lt hΔU_bdd] with
    ω hΔX₀ω hxω hWω huω hAω hBω hSigAω hSigBω hΔUω
  rw [constCF_def]
  refine affine_rec_le_sup (add_nonneg (sq_nonneg ‖A‖) (norm_nonneg SigmaA')) hΔX₀ω fun t ht ↦ ?_
  have hcAbar : 0 ≤ cAbar := (norm_nonneg (Abar t ω)).trans (hAω t ht)
  have hcBbar : 0 ≤ cBbar := (norm_nonneg (Bbar t ω)).trans (hBω t ht)
  have hcSigA : 0 ≤ cSigmaA' := (norm_nonneg (Abar t ω ⊗ₖ Abar t ω - SigmaA')).trans (hSigAω t ht)
  have hcSigB : 0 ≤ cSigmaB' := (norm_nonneg (Bbar t ω ⊗ₖ Bbar t ω - SigmaB')).trans (hSigBω t ht)
  have hcM : 0 ≤ constCM A B ℓ cX cU cAbar cBbar := (eucNorm_nonneg (x t ω)).trans (hxω t ht.le)
  have htr : (∫ ω', outerMat (u t ω') (x t ω') ∂μ) = (∫ ω', outerMat (x t ω') (u t ω') ∂μ)ᵀ := by
    have hInt := integrable_outerMat_of_indepFun (hStateInput t ht) (hx_int t ht.le) (hu_int t ht)
    have hfn : (fun ω' ↦ outerMat (u t ω') (x t ω')) =
        fun ω' ↦ trCLM (outerMat (x t ω') (u t ω')) :=
      funext fun ω' ↦ (transpose_outerMat (x t ω') (u t ω')).symm
    rw [hfn, trCLM.integral_comp_comm hInt]; rfl
  let s1 := ((A + Abar t ω) ⊗ₖ (A + Abar t ω)) *ᵥ Matrix.vec (outerMat (x t ω) (x t ω)) -
    (A ⊗ₖ A + SigmaA') *ᵥ ∫ ω', Matrix.vec (outerMat (x t ω') (x t ω')) ∂μ
  let s4 := ((B + Bbar t ω) ⊗ₖ (B + Bbar t ω)) *ᵥ Matrix.vec (outerMat (u t ω) (u t ω)) -
    (B ⊗ₖ B + SigmaB') *ᵥ ∫ ω', Matrix.vec (outerMat (u t ω') (u t ω')) ∂μ
  let s2 := ((B + Bbar t ω) ⊗ₖ (A + Abar t ω)) *ᵥ Matrix.vec (outerMat (x t ω) (u t ω)) -
    (B ⊗ₖ A) *ᵥ ∫ ω', Matrix.vec (outerMat (x t ω') (u t ω')) ∂μ
  let s3 := ((A + Abar t ω) ⊗ₖ (B + Bbar t ω)) *ᵥ Matrix.vec (outerMat (u t ω) (x t ω)) -
    (A ⊗ₖ B) *ᵥ ∫ ω', Matrix.vec (outerMat (u t ω') (x t ω')) ∂μ
  have hB3_eq_B2 : eucNorm s3 = eucNorm s2 := by
    dsimp only [s3, s2]
    rw [← vec_integral, ← vec_integral, htr,
      Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
      Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
      ← Matrix.vec_sub, ← Matrix.vec_sub, ← transpose_outerMat (x t ω) (u t ω)]
    have htmat : (B + Bbar t ω) * (outerMat (x t ω) (u t ω))ᵀ * (A + Abar t ω)ᵀ -
        B * (∫ ω', outerMat (x t ω') (u t ω') ∂μ)ᵀ * Aᵀ =
        ((A + Abar t ω) * outerMat (x t ω) (u t ω) * (B + Bbar t ω)ᵀ -
          A * (∫ ω', outerMat (x t ω') (u t ω') ∂μ) * Bᵀ)ᵀ := by
      simp [transpose_sub, transpose_mul, Matrix.mul_assoc]
    rw [htmat, eucNorm_vec_transpose]
  have h4box :
      Matrix.vec (outerMat (x (t + 1) ω) (x (t + 1) ω) -
        ∫ ω', outerMat (x (t + 1) ω') (x (t + 1) ω') ∂μ) = s1 + s4 + s2 + s3 := by
    rw [Matrix.vec_sub, vec_integral, hfull_exp t ht]
    have hstep := vec_outerMat_systemStep A B (Abar t ω) (Bbar t ω) (x t ω) (u t ω)
    change Matrix.vec (outerMat (systemStep A B (Abar t ω) (Bbar t ω) (x t ω) (u t ω))
      (systemStep A B (Abar t ω) (Bbar t ω) (x t ω) (u t ω))) - _ = s1 + s4 + s2 + s3
    rw [hstep]
    ext r; simp only [s1, s4, s2, s3, Pi.add_apply, Pi.sub_apply]; ring
  have hB1 : eucNorm s1 ≤
      (‖A‖ ^ 2 + ‖SigmaA'‖) * eucNorm (Matrix.vec (outerMat (x t ω) (x t ω) -
          ∫ ω', outerMat (x t ω') (x t ω') ∂μ)) + constCFX A B ℓ cX cU cAbar cBbar cSigmaA' := by
    dsimp only [s1]
    rw [Matrix.vec_sub, vec_integral, constCFX_def]
    have h := eucNorm_kronecker_self_dev_le A (Abar t ω) SigmaA' (x t ω)
      (∫ ω', Matrix.vec (outerMat (x t ω') (x t ω')) ∂μ)
    have hA2 : 2 * ‖A‖ * ‖Abar t ω‖ ≤ 2 * ‖A‖ * cAbar :=
      mul_le_mul_of_nonneg_left (hAω t ht) (by positivity)
    have hm := mul_le_mul (add_le_add hA2 (hSigAω t ht))
      (pow_le_pow_left₀ (eucNorm_nonneg _) (hxω t ht.le) 2) (sq_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg A)) hcAbar) hcSigA)
    linarith
  have hB4 : eucNorm s4 ≤ constCFU B SigmaB' cU cBbar cν cSigmaB' := by
    dsimp only [s4]
    rw [constCFU_def]
    have h := eucNorm_kronecker_self_dev_le B (Bbar t ω) SigmaB' (u t ω)
      (∫ ω', Matrix.vec (outerMat (u t ω') (u t ω')) ∂μ)
    have hΔUt : eucNorm (Matrix.vec (outerMat (u t ω) (u t ω)) -
        ∫ ω', Matrix.vec (outerMat (u t ω') (u t ω')) ∂μ) ≤ 3 * cU * cν := by
      simpa only [Matrix.vec_sub, vec_integral] using hΔUω t ht
    have h1 := mul_le_mul_of_nonneg_left hΔUt (add_nonneg (sq_nonneg ‖B‖) (norm_nonneg SigmaB'))
    have hB2 : 2 * ‖B‖ * ‖Bbar t ω‖ ≤ 2 * ‖B‖ * cBbar :=
      mul_le_mul_of_nonneg_left (hBω t ht) (by positivity)
    have h2 := mul_le_mul (add_le_add hB2 (hSigBω t ht))
      (pow_le_pow_left₀ (eucNorm_nonneg _) (huω t ht) 2) (sq_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg B)) hcBbar) hcSigB)
    linarith
  have hB2 : eucNorm s2 ≤
      ‖A‖ * ‖B‖ * constCW A B ℓ cX cU cAbar cBbar cμ cν +
        (‖A‖ * cBbar + ‖B‖ * cAbar + cAbar * cBbar) * constCM A B ℓ cX cU cAbar cBbar * cU := by
    dsimp only [s2]
    have h := eucNorm_kronecker_cross_dev_le B (Bbar t ω) A (Abar t ω) (x t ω) (u t ω)
      (∫ ω', Matrix.vec (outerMat (x t ω') (u t ω')) ∂μ)
    have hsub : Matrix.vec (outerMat (x t ω) (u t ω)) -
        ∫ ω', Matrix.vec (outerMat (x t ω') (u t ω')) ∂μ =
        Matrix.vec (outerMat (x t ω) (u t ω) - ∫ ω', outerMat (x t ω') (u t ω') ∂μ) := by
      rw [Matrix.vec_sub, vec_integral]
    rw [hsub] at h
    have h1 := mul_le_mul_of_nonneg_left (hWω t ht) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    have hcoeff : ‖B‖ * ‖Abar t ω‖ + ‖Bbar t ω‖ * ‖A‖ + ‖Bbar t ω‖ * ‖Abar t ω‖ ≤
        ‖A‖ * cBbar + ‖B‖ * cAbar + cAbar * cBbar := by
      have := mul_le_mul_of_nonneg_left (hAω t ht) (norm_nonneg B)
      have := mul_le_mul_of_nonneg_right (hBω t ht) (norm_nonneg A)
      have := mul_le_mul (hBω t ht) (hAω t ht) (norm_nonneg _) hcBbar; linarith
    have h2 := mul_le_mul hcoeff (mul_le_mul (hxω t ht.le) (huω t ht) (eucNorm_nonneg _) hcM)
      (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)) (by positivity)
    linarith
  rw [h4box, constCFXU_def]
  have htri1 := eucNorm_add_le (s1 + s4 + s2) s3
  have htri2 := eucNorm_add_le (s1 + s4) s2
  have htri3 := eucNorm_add_le s1 s4
  linarith [hB1, hB4, hB2, hB3_eq_B2]

/-- **Lemma 1 (`lem:bounded_system`, `arxiv.tex`, lines 779–808)** — combined statement bundling all
six almost-sure trajectory, deviation, outer-product, and cross-outer-product bounds. -/
theorem lemma1_bounded_system {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (hx₀_meas : AEMeasurable x₀ μ) (hu_meas : ∀ s < ℓ, AEMeasurable (u s) μ)
    (hAbar_meas : ∀ s < ℓ, AEMeasurable (Abar s) μ) (hBbar_meas : ∀ s < ℓ, AEMeasurable (Bbar s) μ)
    (hx₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω) ≤ cX)
    (he₀ : ∀ᵐ ω ∂μ, eucNorm (x₀ ω - ∫ ω', x₀ ω' ∂μ) ≤ cμ)
    (hΔX₀ : ∀ᵐ ω ∂μ,
      eucNorm (Matrix.vec (outerMat (x₀ ω) (x₀ ω) - ∫ ω', outerMat (x₀ ω') (x₀ ω') ∂μ)) ≤ cDeltaX)
    (hu : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω) ≤ cU)
    (hd : ∀ s < ℓ, ∀ᵐ ω ∂μ, eucNorm (u s ω - ∫ ω', u s ω' ∂μ) ≤ cν)
    (hAbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω‖ ≤ cAbar)
    (hBbar : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω‖ ≤ cBbar)
    (hSigA_bdd : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Abar s ω ⊗ₖ Abar s ω - SigmaA'‖ ≤ cSigmaA')
    (hSigB_bdd : ∀ s < ℓ, ∀ᵐ ω ∂μ, ‖Bbar s ω ⊗ₖ Bbar s ω - SigmaB'‖ ≤ cSigmaB')
    (hNoiseStep : ∀ s < ℓ, IndepFun (fun ω ↦ (Abar s ω, Bbar s ω))
      (fun ω ↦ (rolloutState A B Abar Bbar x₀ u s ω, u s ω)) μ)
    (hNoiseAB : ∀ s < ℓ, IndepFun (Abar s) (Bbar s) μ)
    (hStateInput : ∀ s < ℓ, IndepFun (rolloutState A B Abar Bbar x₀ u s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0)
    (hSigA : ∀ s < ℓ, (∫ ω, Abar s ω ⊗ₖ Abar s ω ∂μ) = SigmaA')
    (hSigB : ∀ s < ℓ, (∫ ω, Bbar s ω ⊗ₖ Bbar s ω ∂μ) = SigmaB') :
    ∀ᵐ ω ∂μ,
      (∀ t ≤ ℓ,
        let xt := rolloutState A B Abar Bbar x₀ u t ω
        let et := xt - ∫ ω', rolloutState A B Abar Bbar x₀ u t ω' ∂μ
        eucNorm xt ≤ constCM A B ℓ cX cU cAbar cBbar ∧
        eucNorm et ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν ∧
        ‖outerMat xt xt‖ ≤ constCM A B ℓ cX cU cAbar cBbar ^ 2 ∧
        ‖outerMat et et‖ ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν ^ 2 ∧
        eucNorm (Matrix.vec (outerMat xt xt -
          ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω')
            (rolloutState A B Abar Bbar x₀ u t ω') ∂μ)) ≤
          constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ∧
      (∀ t < ℓ,
        eucNorm (Matrix.vec (outerMat (rolloutState A B Abar Bbar x₀ u t ω) (u t ω) -
          ∫ ω', outerMat (rolloutState A B Abar Bbar x₀ u t ω') (u t ω') ∂μ)) ≤
          constCW A B ℓ cX cU cAbar cBbar cμ cν) := by
  have hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ := fun s hs ↦
    (hNoiseStep s hs).comp measurable_fst measurable_fst
  have hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ := fun s hs ↦
    (hNoiseStep s hs).comp measurable_snd measurable_snd
  have h1 := lemma1_state_ae_le A B hx₀ hu hAbar hBbar
  have h2 := lemma1_stateDev_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hAbar0 hBbar0
  have h3 := lemma1_stateOuter_ae_le A B hx₀ hu hAbar hBbar
  have h4 := lemma1_stateDevOuter_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hAbar0 hBbar0
  have h5 := lemma1_stateOuterDev_ae_le A B SigmaA' SigmaB' hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hΔX₀ hu hd hAbar hBbar hSigA_bdd hSigB_bdd hNoiseStep hNoiseAB hStateInput
    hAbar0 hBbar0 hSigA hSigB
  have h6 := lemma1_crossOuterDev_ae_le A B hx₀_meas hu_meas hAbar_meas hBbar_meas
    hx₀ he₀ hu hd hAbar hBbar hIndA hIndB hStateInput hAbar0 hBbar0
  filter_upwards [h1, h2, h3, h4, h5, h6] with ω h1ω h2ω h3ω h4ω h5ω h6ω
  exact ⟨fun t ht ↦ ⟨h1ω t ht, h2ω t ht, h3ω t ht, h4ω t ht, h5ω t ht⟩, h6ω⟩

end Lemma1

end Papers.arxiv_2106_16078
