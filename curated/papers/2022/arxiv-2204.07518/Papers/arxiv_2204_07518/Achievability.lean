module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2204_07518.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Hierarchical Local Decoder and Achievability (Section V, Theorem 4)

Formalization of Section V and Theorem 4
of *Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`):
- Hierarchical multi-level compression parameters: level rate slack
  $\varepsilon_\ell = \varepsilon_0 / 2^\ell$, sub-block count $b_\ell = 16^\ell b_0$, blocklength
  $n_\ell = 4^{\ell(\ell+1)} b_0^{\ell+1} = b_\ell n_{\ell-1}$, level-$0$ compressed bit lengths
  $k_0^{(1)}, k_0^{(2)}$, and level-$\ell$ hash lengths $k_\ell^{(1)}, k_\ell^{(2)}$.
- **Lemma 5**: upper bound on the worst-case number of
  compressed bits probed up to decoding level $\ell_d$,
  $r^{\mathrm{wc}}(\ell_d) \le b_0^{\ell_d+1} 4^{\ell_d(\ell_d+1)} (R_1 + R_2 + \gamma_1
  \varepsilon_0) \le 2^{\gamma_2 \ell_d^2}$.
- Iterative refinement local decoder (`refineLevelDec`) from level $\ell - 1$ to level $\ell$,
  decomposition of decoding error into events $\mathcal{E}_1$, $\mathcal{E}_2^A \mid
  \mathcal{E}_1^c$, and $\mathcal{E}_2^B \mid \mathcal{E}_1^c$, and **Lemma 6**:
  $P_e^{(\ell_d)} \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}}$.
- **Theorem 4**: for any rate pair $(R_1, R_2)$ in the interior of
  the Slepian–Wolf rate region and any rate slack $\delta > 0$, choosing the decoding level
  $\ell_d$ according to any target error $\eta \in (0, 1)$ achieves $P_e^{(\ell_d)} \le \eta$
  while probing $r^{\mathrm{wc}}(\ell_d) = \mathrm{poly}(\log(1 / \eta))$ compressed bits.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Section V.A: Hierarchical Compression Parameters -/

section HierarchicalParameters

/-- Level-$\ell$ slack parameter $\varepsilon_\ell = \varepsilon_0 / 2^\ell$
(, Section V, line 674). -/
def epsLevel (ε₀ : ℝ) (ℓ : ℕ) : ℝ :=
  ε₀ / (2 : ℝ) ^ ℓ

@[simp]
theorem epsLevel_zero (ε₀ : ℝ) : epsLevel ε₀ 0 = ε₀ := by simp [epsLevel]

theorem epsLevel_succ (ε₀ : ℝ) (ℓ : ℕ) :
    epsLevel ε₀ (ℓ + 1) = epsLevel ε₀ ℓ / 2 := by
  simp only [epsLevel, pow_succ]; ring

theorem epsLevel_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ℓ : ℕ) : 0 < epsLevel ε₀ ℓ :=
  div_pos hε₀ (by positivity)

theorem epsLevel_nonneg {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ℓ : ℕ) : 0 ≤ epsLevel ε₀ ℓ :=
  div_nonneg hε₀ (by positivity)

/-- Number of sub-blocks $b_\ell = 16^\ell b_0$ at level $\ell$
(, Section V, line 675). -/
def subBlocks (b₀ ℓ : ℕ) : ℕ :=
  16 ^ ℓ * b₀

theorem subBlocks_def (b₀ ℓ : ℕ) : subBlocks b₀ ℓ = 16 ^ ℓ * b₀ := rfl

@[simp]
theorem subBlocks_zero (b₀ : ℕ) : subBlocks b₀ 0 = b₀ := by simp [subBlocks]

theorem subBlocks_succ (b₀ ℓ : ℕ) :
    subBlocks b₀ (ℓ + 1) = 16 * subBlocks b₀ ℓ := by
  simp only [subBlocks, pow_succ']; ring

theorem subBlocks_pos {b₀ : ℕ} (hb₀ : 0 < b₀) (ℓ : ℕ) : 0 < subBlocks b₀ ℓ :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hb₀

theorem epsLevel_mul_subBlocks (ε₀ : ℝ) (b₀ ℓ : ℕ) :
    epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) = (ε₀ * (b₀ : ℝ)) * (8 : ℝ) ^ ℓ := by
  simp only [epsLevel, subBlocks, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h16 : (16 : ℝ) ^ ℓ = (2 : ℝ) ^ ℓ * (8 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  rw [h16]; field_simp [h2ne]

/-- Level-$\ell$ blocklength $n_\ell = 4^{\ell(\ell+1)} b_0^{\ell+1}$
(, , Section V, lines 663 and 676). -/
def blockLen (b₀ ℓ : ℕ) : ℕ :=
  4 ^ (ℓ * (ℓ + 1)) * b₀ ^ (ℓ + 1)

theorem blockLen_def (b₀ ℓ : ℕ) : blockLen b₀ ℓ = 4 ^ (ℓ * (ℓ + 1)) * b₀ ^ (ℓ + 1) := rfl

@[simp]
theorem blockLen_zero (b₀ : ℕ) : blockLen b₀ 0 = b₀ := by simp [blockLen]

/-- Exact recursive blocklength identity $n_{\ell+1} = b_{\ell+1} n_\ell$
(, Section V, line 676). -/
theorem blockLen_succ (b₀ ℓ : ℕ) :
    blockLen b₀ (ℓ + 1) = subBlocks b₀ (ℓ + 1) * blockLen b₀ ℓ := by
  simp only [blockLen, subBlocks]
  have h16 : 16 ^ (ℓ + 1) = 4 ^ (2 * (ℓ + 1)) := by
    rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_mul]
  have hexp : (ℓ + 1) * (ℓ + 1 + 1) = 2 * (ℓ + 1) + ℓ * (ℓ + 1) := by ring
  rw [hexp, pow_add, pow_succ', h16]; ring

theorem blockLen_eq_subBlocks_mul_pred (b₀ : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    blockLen b₀ ℓ = subBlocks b₀ ℓ * blockLen b₀ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp [blockLen_succ]

theorem blockLen_pos {b₀ : ℕ} (hb₀ : 0 < b₀) (ℓ : ℕ) : 0 < blockLen b₀ ℓ :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hb₀)

theorem b₀_dvd_blockLen (b₀ ℓ : ℕ) : b₀ ∣ blockLen b₀ ℓ := by
  unfold blockLen; rw [pow_succ']; exact ⟨4 ^ (ℓ * (ℓ + 1)) * b₀ ^ ℓ, by ring⟩

theorem blockLen_dvd_blockLen (b₀ : ℕ) {ℓ ℓ_d : ℕ} (h : ℓ ≤ ℓ_d) :
    blockLen b₀ ℓ ∣ blockLen b₀ ℓ_d := by
  induction ℓ_d, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => rw [blockLen_succ]; exact dvd_mul_of_dvd_right ih (subBlocks b₀ (k + 1))

/-- Level-$0$ compressed bit length $k_0 = \lceil (R + \varepsilon_0) b_0 \rceil$
(, Section V, line 667). -/
def kZero (R ε₀ : ℝ) (b₀ : ℕ) : ℕ :=
  ⌈(R + ε₀) * (b₀ : ℝ)⌉₊

theorem kZero_def (R ε₀ : ℝ) (b₀ : ℕ) : kZero R ε₀ b₀ = ⌈(R + ε₀) * (b₀ : ℝ)⌉₊ := rfl

/-- Real-valued level-$\ell$ hash length formula
$k_\ell = \varepsilon_\ell n_\ell (\beta + |\mathcal{A}| + \frac{b_\ell}{n_\ell}
\log_2 \frac{e 2^\ell}{\varepsilon_0})$ (, Section V, lines 677–678). -/
def kLevelReal (ε₀ β : ℝ) (cardAlph b₀ ℓ : ℕ) : ℝ :=
  epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) *
    (β + (cardAlph : ℝ) +
      (subBlocks b₀ ℓ : ℝ) / (blockLen b₀ ℓ : ℝ) *
        Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀))

/-- Integer level-$\ell$ hash length $k_\ell = \lceil k_\ell^{\mathrm{real}} \rceil$
(, Section V, lines 677–678). -/
def kLevel (ε₀ β : ℝ) (cardAlph b₀ ℓ : ℕ) : ℕ :=
  ⌈kLevelReal ε₀ β cardAlph b₀ ℓ⌉₊

theorem kLevelReal_le_kLevel (ε₀ β : ℝ) (cardAlph b₀ ℓ : ℕ) :
    kLevelReal ε₀ β cardAlph b₀ ℓ ≤ (kLevel ε₀ β cardAlph b₀ ℓ : ℝ) :=
  Nat.le_ceil _

end HierarchicalParameters

/-! ### Section V.B: Local Decodability Bit-Probe Bound (Lemma 5) -/

section LocalDecodabilityBound

/-- Real-valued total compressed bits probed up to decoding level $\ell_d$
(, Section V, line 713). -/
def probedBitsReal (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ ℓ_d : ℕ) : ℝ :=
  (blockLen b₀ ℓ_d : ℝ) / (b₀ : ℝ) * ((R₁ + ε₀) * (b₀ : ℝ) + (R₂ + ε₀) * (b₀ : ℝ)) +
    ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
      ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
        (kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ)

/-- Integer total compressed bits $r^{\mathrm{wc}}(\ell_d)$ probed up to decoding level $\ell_d$
(, Section V, line 713). -/
def probedBitsNat (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ ℓ_d : ℕ) : ℕ :=
  (blockLen b₀ ℓ_d / b₀) * (kZero R₁ ε₀ b₀ + kZero R₂ ε₀ b₀) +
    ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
      (blockLen b₀ ℓ_d / blockLen b₀ ℓ) *
        (kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ)

theorem probedBitsNat_def (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ ℓ_d : ℕ) :
    probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d =
      (blockLen b₀ ℓ_d / b₀) * (kZero R₁ ε₀ b₀ + kZero R₂ ε₀ b₀) +
        ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
          (blockLen b₀ ℓ_d / blockLen b₀ ℓ) *
            (kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ) := rfl

/-- Explicit constant $\gamma_1 > 0$ in Lemma 5, depending
only on $|\mathcal{X}|$, $|\mathcal{Y}|$, and $\beta$. -/
def achGamma1 (β : ℝ) (cardX cardY : ℕ) : ℝ :=
  2 * β + (cardX : ℝ) + (cardY : ℝ) + 12

theorem achGamma1_def (β : ℝ) (cardX cardY : ℕ) :
    achGamma1 β cardX cardY = 2 * β + (cardX : ℝ) + (cardY : ℝ) + 12 := rfl

theorem achGamma1_pos {β : ℝ} (hβ : 0 ≤ β) (cardX cardY : ℕ) :
    0 < achGamma1 β cardX cardY := by
  unfold achGamma1; positivity

/-- Explicit integer exponent constant $\gamma_2 \in \mathbb{N}$ in Lemma 5. -/
def achGamma2Nat (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ : ℕ) : ℕ :=
  2 * b₀ + 5 + ⌈R₁ + R₂ + achGamma1 β cardX cardY * ε₀⌉₊

/-- Explicit constant $\gamma_2 > 0$ in Lemma 5. -/
def achGamma2 (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ : ℕ) : ℝ :=
  (achGamma2Nat R₁ R₂ ε₀ β cardX cardY b₀ : ℝ)

theorem achGamma2_def (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ : ℕ) :
    achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ = (achGamma2Nat R₁ R₂ ε₀ β cardX cardY b₀ : ℝ) := rfl

theorem achGamma2_pos (R₁ R₂ ε₀ β : ℝ) (cardX cardY b₀ : ℕ) :
    0 < achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ := by
  unfold achGamma2 achGamma2Nat; positivity

theorem logb_two_exp_mul_two_pow_div_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ℓ : ℕ) :
    Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) ≤ (ℓ : ℝ) + 2 / ε₀ := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  have h1 : Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀ = (Real.exp 1 * (2 : ℝ) ^ ℓ) * (1 / ε₀) :=
    div_eq_mul_one_div _ _
  have hlog_eq : Real.log (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) =
      1 + (ℓ : ℝ) * Real.log 2 + Real.log (1 / ε₀) := by
    rw [h1, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
  have hlog_inv : Real.log (1 / ε₀) ≤ 1 / ε₀ - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hε₀)
  have h2 : 1 / ε₀ ≤ (2 / ε₀) * Real.log 2 := by
    calc
      1 / ε₀ = (2 / ε₀) * (1 / 2) := by ring
      _ ≤ (2 / ε₀) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  linarith

private lemma add_one_le_four_pow_mul_succ (k : ℕ) : k + 1 ≤ 4 ^ (k * (k + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 + 1 ≤ 4 * (m + 1) := by omega
    have h2 : 4 * (m + 1) ≤ 4 * 4 ^ (m * (m + 1)) := Nat.mul_le_mul_left 4 ih
    have h3 : 4 * 4 ^ (m * (m + 1)) ≤ 4 ^ ((m + 1) * (m + 1 + 1)) := by
      rw [show 4 * 4 ^ (m * (m + 1)) = 4 ^ (1 + m * (m + 1)) by rw [pow_add, pow_one]]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact h1.trans (h2.trans h3)

private lemma mul_b₀_le_blockLen_pred {b₀ ℓ : ℕ} (hb₀ : 1 ≤ b₀) (hℓ : 1 ≤ ℓ) :
    ℓ * b₀ ≤ blockLen b₀ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp only [Nat.add_sub_cancel, blockLen]
  refine Nat.mul_le_mul (add_one_le_four_pow_mul_succ k) ?_
  simpa using Nat.pow_le_pow_right hb₀ (Nat.le_add_left 1 k)

private lemma subBlocks_div_blockLen_mul_logb_le {ε₀ : ℝ} {b₀ ℓ : ℕ}
    (hε₀ : 0 < ε₀) (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hℓ : 1 ≤ ℓ) :
    (subBlocks b₀ ℓ : ℝ) / (blockLen b₀ ℓ : ℝ) *
      Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) ≤ 3 := by
  have hpred_pos : (0 : ℝ) < (blockLen b₀ (ℓ - 1) : ℝ) :=
    Nat.cast_pos.mpr (blockLen_pos hb₀ (ℓ - 1))
  have hsub_pos : (0 : ℝ) < (subBlocks b₀ ℓ : ℝ) :=
    Nat.cast_pos.mpr (subBlocks_pos hb₀ ℓ)
  have hratio : (subBlocks b₀ ℓ : ℝ) / (blockLen b₀ ℓ : ℝ) =
      1 / (blockLen b₀ (ℓ - 1) : ℝ) := by
    rw [blockLen_eq_subBlocks_mul_pred b₀ hℓ, Nat.cast_mul]
    field_simp [hsub_pos.ne', hpred_pos.ne']
  have hinv : 1 / ε₀ ≤ (b₀ : ℝ) := by rw [div_le_iff₀ hε₀]; linarith
  have hℓ_ge : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hb_ge : (1 : ℝ) ≤ (b₀ : ℝ) := Nat.one_le_cast.mpr hb₀
  have h1 := logb_two_exp_mul_two_pow_div_le hε₀ ℓ
  have h2 : 2 / ε₀ ≤ 2 * (b₀ : ℝ) := by
    calc
      2 / ε₀ = 2 * (1 / ε₀) := by ring
      _ ≤ 2 * (b₀ : ℝ) := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have h3 : (ℓ : ℝ) + 2 * (b₀ : ℝ) ≤ 3 * ((ℓ : ℝ) * (b₀ : ℝ)) := by nlinarith
  have h4 : (ℓ : ℝ) * (b₀ : ℝ) ≤ (blockLen b₀ (ℓ - 1) : ℝ) := by
    exact_mod_cast mul_b₀_le_blockLen_pred hb₀ hℓ
  rw [hratio, one_div_mul_eq_div, div_le_iff₀ hpred_pos]
  linarith

private lemma sum_Icc_epsLevel_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ℓ_d : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 ℓ_d, epsLevel ε₀ ℓ ≤ ε₀ := by
  have hsum : ∀ m : ℕ, ∑ ℓ ∈ Finset.Icc 1 m, (1 / (2 : ℝ) ^ ℓ) = 1 - 1 / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, pow_succ]; ring
  have hfactor : ∑ ℓ ∈ Finset.Icc 1 ℓ_d, epsLevel ε₀ ℓ =
      ε₀ * ∑ ℓ ∈ Finset.Icc 1 ℓ_d, (1 / (2 : ℝ) ^ ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold epsLevel; ring
  rw [hfactor, hsum ℓ_d]
  have hpos : 0 ≤ 1 / (2 : ℝ) ^ ℓ_d := by positivity
  nlinarith

private lemma one_le_epsLevel_mul_blockLen {ε₀ : ℝ} {b₀ : ℕ}
    (hε₀ : 0 < ε₀) (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (ℓ : ℕ) :
    1 ≤ epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) := by
  have h2pow : (2 : ℝ) ^ ℓ * (b₀ : ℝ) ≤ (blockLen b₀ ℓ : ℝ) := by
    unfold blockLen; push_cast
    have h4 : (2 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ (ℓ * (ℓ + 1)) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right ℓ (Nat.succ_pos ℓ)))
    have hb : (b₀ : ℝ) ≤ (b₀ : ℝ) ^ (ℓ + 1) :=
      le_self_pow₀ (Nat.one_le_cast.mpr hb₀) (Nat.succ_ne_zero ℓ)
    exact mul_le_mul h4 hb (by positivity) (by positivity)
  have hdiv : epsLevel ε₀ ℓ * ((2 : ℝ) ^ ℓ * (b₀ : ℝ)) = ε₀ * (b₀ : ℝ) := by
    unfold epsLevel
    have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [h2ne]
  calc
    1 ≤ ε₀ * (b₀ : ℝ) := hεb
    _ = epsLevel ε₀ ℓ * ((2 : ℝ) ^ ℓ * (b₀ : ℝ)) := hdiv.symm
    _ ≤ epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left h2pow (epsLevel_nonneg hε₀.le ℓ)

theorem probedBitsReal_le (R₁ R₂ : ℝ) {ε₀ β : ℝ} {cardX cardY b₀ : ℕ}
    (hε₀ : 0 < ε₀) (hβ : 0 ≤ β) (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (ℓ_d : ℕ) :
    probedBitsReal R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d ≤
      (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
        (R₁ + R₂ + achGamma1 β cardX cardY * ε₀) := by
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
  have hblk : (blockLen b₀ ℓ_d : ℝ) =
      (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) := by
    unfold blockLen; push_cast; ring
  have h0 : (blockLen b₀ ℓ_d : ℝ) / (b₀ : ℝ) *
      ((R₁ + ε₀) * (b₀ : ℝ) + (R₂ + ε₀) * (b₀ : ℝ)) =
      (blockLen b₀ ℓ_d : ℝ) * (R₁ + R₂ + 2 * ε₀) := by
    field_simp [hb₀_pos.ne']; ring
  have hterm : ∀ ℓ ∈ Finset.Icc 1 ℓ_d,
      ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
        (kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ) ≤
      (blockLen b₀ ℓ_d : ℝ) *
        ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * epsLevel ε₀ ℓ) := by
    intro ℓ hℓ_mem
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
    have hn_pos : (0 : ℝ) < (blockLen b₀ ℓ : ℝ) := Nat.cast_pos.mpr (blockLen_pos hb₀ ℓ)
    have hlog := subBlocks_div_blockLen_mul_logb_le hε₀ hb₀ hεb hℓ1
    have hk : ∀ c : ℕ, kLevelReal ε₀ β c b₀ ℓ ≤
        epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (β + (c : ℝ) + 3) := fun c ↦ by
      unfold kLevelReal
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (epsLevel_nonneg hε₀.le ℓ) hn_pos.le)
    have hsum_k : kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ ≤
        (blockLen b₀ ℓ : ℝ) *
          ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * epsLevel ε₀ ℓ) := by
      linarith [hk cardX, hk cardY]
    calc
      ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
          (kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ)
        ≤ ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
            ((blockLen b₀ ℓ : ℝ) *
              ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * epsLevel ε₀ ℓ)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (blockLen b₀ ℓ_d : ℝ) *
            ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * epsLevel ε₀ ℓ) := by
          field_simp [hn_pos.ne']
  have hsum_le :
      ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
        ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
          (kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ) ≤
      (blockLen b₀ ℓ_d : ℝ) *
        ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * ε₀) := by
    calc
      ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
          ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
            (kLevelReal ε₀ β cardX b₀ ℓ + kLevelReal ε₀ β cardY b₀ ℓ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
            (blockLen b₀ ℓ_d : ℝ) *
              ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * epsLevel ε₀ ℓ) :=
          Finset.sum_le_sum hterm
      _ = (blockLen b₀ ℓ_d : ℝ) *
            ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) *
              ∑ ℓ ∈ Finset.Icc 1 ℓ_d, epsLevel ε₀ ℓ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (blockLen b₀ ℓ_d : ℝ) * ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 6) * ε₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (sum_Icc_epsLevel_le hε₀.le ℓ_d) (by positivity)
  unfold probedBitsReal achGamma1
  rw [← hblk, h0]
  have hnd_nn : (0 : ℝ) ≤ (blockLen b₀ ℓ_d : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem probedBitsNat_le {R₁ R₂ ε₀ β : ℝ} {cardX cardY b₀ : ℕ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hε₀ : 0 < ε₀) (hβ : 0 ≤ β)
    (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (ℓ_d : ℕ) :
    (probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d : ℝ) ≤
      (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
        (R₁ + R₂ + achGamma1 β cardX cardY * ε₀) := by
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
  have hblk : (blockLen b₀ ℓ_d : ℝ) =
      (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) := by
    unfold blockLen; push_cast; ring
  have hceil_lt_add_one : ∀ x : ℝ, 0 ≤ x → (⌈x⌉₊ : ℝ) ≤ x + 1 := fun x hx ↦
    (Nat.ceil_lt_add_one hx).le
  have hdiv0 : ((blockLen b₀ ℓ_d / b₀ : ℕ) : ℝ) = (blockLen b₀ ℓ_d : ℝ) / (b₀ : ℝ) :=
    Nat.cast_div (b₀_dvd_blockLen b₀ ℓ_d) hb₀_pos.ne'
  have hk0 : ((kZero R₁ ε₀ b₀ + kZero R₂ ε₀ b₀ : ℕ) : ℝ) ≤
      (R₁ + R₂ + 4 * ε₀) * (b₀ : ℝ) := by
    push_cast; unfold kZero
    have h1 := hceil_lt_add_one ((R₁ + ε₀) * (b₀ : ℝ)) (by positivity)
    have h2 := hceil_lt_add_one ((R₂ + ε₀) * (b₀ : ℝ)) (by positivity)
    linarith
  have h0 : (((blockLen b₀ ℓ_d / b₀) * (kZero R₁ ε₀ b₀ + kZero R₂ ε₀ b₀) : ℕ) : ℝ) ≤
      (blockLen b₀ ℓ_d : ℝ) * (R₁ + R₂ + 4 * ε₀) := by
    rw [Nat.cast_mul, hdiv0]
    calc
      (blockLen b₀ ℓ_d : ℝ) / (b₀ : ℝ) * ((kZero R₁ ε₀ b₀ + kZero R₂ ε₀ b₀ : ℕ) : ℝ)
        ≤ (blockLen b₀ ℓ_d : ℝ) / (b₀ : ℝ) * ((R₁ + R₂ + 4 * ε₀) * (b₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hk0 (by positivity)
      _ = (blockLen b₀ ℓ_d : ℝ) * (R₁ + R₂ + 4 * ε₀) := by field_simp [hb₀_pos.ne']
  have hterm : ∀ ℓ ∈ Finset.Icc 1 ℓ_d,
      (((blockLen b₀ ℓ_d / blockLen b₀ ℓ) *
        (kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ) : ℕ) : ℝ) ≤
      (blockLen b₀ ℓ_d : ℝ) *
        ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * epsLevel ε₀ ℓ) := by
    intro ℓ hℓ_mem
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
    have hℓ_le : ℓ ≤ ℓ_d := (Finset.mem_Icc.mp hℓ_mem).2
    have hn_pos : (0 : ℝ) < (blockLen b₀ ℓ : ℝ) := Nat.cast_pos.mpr (blockLen_pos hb₀ ℓ)
    have hdivℓ : ((blockLen b₀ ℓ_d / blockLen b₀ ℓ : ℕ) : ℝ) =
        (blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ) :=
      Nat.cast_div (blockLen_dvd_blockLen b₀ hℓ_le) hn_pos.ne'
    have hlog := subBlocks_div_blockLen_mul_logb_le hε₀ hb₀ hεb hℓ1
    have h1_le := one_le_epsLevel_mul_blockLen hε₀ hb₀ hεb ℓ
    have hk_ceil : ∀ c : ℕ, (kLevel ε₀ β c b₀ ℓ : ℝ) ≤
        epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (β + (c : ℝ) + 4) := fun c ↦ by
      unfold kLevel
      by_cases hnn : 0 ≤ kLevelReal ε₀ β c b₀ ℓ
      · have hc1 := hceil_lt_add_one (kLevelReal ε₀ β c b₀ ℓ) hnn
        have hc2 : kLevelReal ε₀ β c b₀ ℓ ≤
            epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (β + (c : ℝ) + 3) := by
          unfold kLevelReal
          exact mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (epsLevel_nonneg hε₀.le ℓ) hn_pos.le)
        linarith
      · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hnn), Nat.cast_zero]; positivity
    have hsum_k : ((kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ : ℕ) : ℝ) ≤
        (blockLen b₀ ℓ : ℝ) *
          ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * epsLevel ε₀ ℓ) := by
      push_cast; linarith [hk_ceil cardX, hk_ceil cardY]
    rw [Nat.cast_mul, hdivℓ]
    calc
      ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
          ((kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ : ℕ) : ℝ)
        ≤ ((blockLen b₀ ℓ_d : ℝ) / (blockLen b₀ ℓ : ℝ)) *
            ((blockLen b₀ ℓ : ℝ) *
              ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * epsLevel ε₀ ℓ)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (blockLen b₀ ℓ_d : ℝ) *
            ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * epsLevel ε₀ ℓ) := by
          field_simp [hn_pos.ne']
  unfold probedBitsNat achGamma1
  push_cast
  rw [← hblk]
  have hsum_le :
      ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
        (((blockLen b₀ ℓ_d / blockLen b₀ ℓ) *
          (kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ) : ℕ) : ℝ) ≤
      (blockLen b₀ ℓ_d : ℝ) *
        ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * ε₀) := by
    calc
      ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
          (((blockLen b₀ ℓ_d / blockLen b₀ ℓ) *
            (kLevel ε₀ β cardX b₀ ℓ + kLevel ε₀ β cardY b₀ ℓ) : ℕ) : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
            (blockLen b₀ ℓ_d : ℝ) *
              ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * epsLevel ε₀ ℓ) :=
          Finset.sum_le_sum hterm
      _ = (blockLen b₀ ℓ_d : ℝ) *
            ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) *
              ∑ ℓ ∈ Finset.Icc 1 ℓ_d, epsLevel ε₀ ℓ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (blockLen b₀ ℓ_d : ℝ) * ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * ε₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (sum_Icc_epsLevel_le hε₀.le ℓ_d) (by positivity)
  have h0' : ((blockLen b₀ ℓ_d / b₀ : ℕ) : ℝ) *
      ((kZero R₁ ε₀ b₀ : ℝ) + (kZero R₂ ε₀ b₀ : ℝ)) ≤
      (blockLen b₀ ℓ_d : ℝ) * (R₁ + R₂ + 4 * ε₀) := by exact_mod_cast h0
  have hsum_le' :
      ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
        ((blockLen b₀ ℓ_d / blockLen b₀ ℓ : ℕ) : ℝ) *
          ((kLevel ε₀ β cardX b₀ ℓ : ℝ) + (kLevel ε₀ β cardY b₀ ℓ : ℝ)) ≤
      (blockLen b₀ ℓ_d : ℝ) *
        ((2 * β + (cardX : ℝ) + (cardY : ℝ) + 8) * ε₀) := by exact_mod_cast hsum_le
  linarith

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

theorem probedBitsUpper_le_two_rpow {R₁ R₂ ε₀ β : ℝ} (cardX cardY b₀ : ℕ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hε₀ : 0 < ε₀) (hβ : 0 ≤ β) {ℓ_d : ℕ} (hℓ_d : 1 ≤ ℓ_d) :
    (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
      (R₁ + R₂ + achGamma1 β cardX cardY * ε₀) ≤
      (2 : ℝ) ^ (achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ * (ℓ_d : ℝ) ^ 2) := by
  have hsq : 1 ≤ ℓ_d ^ 2 := by nlinarith
  have h_ld1 : ℓ_d + 1 ≤ 2 * ℓ_d ^ 2 := by nlinarith
  have hb_pow : (b₀ : ℝ) ^ (ℓ_d + 1) ≤ (2 : ℝ) ^ ((2 * b₀) * ℓ_d ^ 2) := by
    calc
      (b₀ : ℝ) ^ (ℓ_d + 1) ≤ ((2 : ℝ) ^ b₀) ^ (ℓ_d + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg b₀) (nat_le_two_pow b₀) (ℓ_d + 1)
      _ = (2 : ℝ) ^ (b₀ * (ℓ_d + 1)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ ((2 * b₀) * ℓ_d ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h4_pow : (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) ≤ (2 : ℝ) ^ (4 * ℓ_d ^ 2) := by
    calc
      (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) = ((2 : ℝ) ^ 2) ^ (ℓ_d * (ℓ_d + 1)) := by norm_num
      _ = (2 : ℝ) ^ (2 * (ℓ_d * (ℓ_d + 1))) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (4 * ℓ_d ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  let M : ℕ := ⌈R₁ + R₂ + achGamma1 β cardX cardY * ε₀⌉₊
  have hR_le : R₁ + R₂ + achGamma1 β cardX cardY * ε₀ ≤ (2 : ℝ) ^ ((M + 1) * ℓ_d ^ 2) := by
    calc
      R₁ + R₂ + achGamma1 β cardX cardY * ε₀ ≤ (M : ℝ) := Nat.le_ceil _
      _ ≤ (2 : ℝ) ^ M := nat_le_two_pow M
      _ ≤ (2 : ℝ) ^ ((M + 1) * ℓ_d ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hR_nn : 0 ≤ R₁ + R₂ + achGamma1 β cardX cardY * ε₀ := by
    have hγ := achGamma1_pos hβ cardX cardY
    positivity
  have hrpow : (2 : ℝ) ^ (achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ * (ℓ_d : ℝ) ^ 2) =
      (2 : ℝ) ^ ((2 * b₀) * ℓ_d ^ 2 + 4 * ℓ_d ^ 2 + (M + 1) * ℓ_d ^ 2) := by
    unfold achGamma2 achGamma2Nat
    have hexp : ((2 * b₀ + 5 + M : ℕ) : ℝ) * (ℓ_d : ℝ) ^ 2 =
        (((2 * b₀) * ℓ_d ^ 2 + 4 * ℓ_d ^ 2 + (M + 1) * ℓ_d ^ 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  calc
    (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
        (R₁ + R₂ + achGamma1 β cardX cardY * ε₀)
      ≤ ((2 : ℝ) ^ ((2 * b₀) * ℓ_d ^ 2) * (2 : ℝ) ^ (4 * ℓ_d ^ 2)) *
          (2 : ℝ) ^ ((M + 1) * ℓ_d ^ 2) :=
        mul_le_mul (mul_le_mul hb_pow h4_pow (by positivity) (by positivity))
          hR_le hR_nn (by positivity)
    _ = (2 : ℝ) ^ ((2 * b₀) * ℓ_d ^ 2 + 4 * ℓ_d ^ 2 + (M + 1) * ℓ_d ^ 2) := by
        rw [← pow_add, ← pow_add]
    _ = (2 : ℝ) ^ (achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ * (ℓ_d : ℝ) ^ 2) := hrpow.symm

/-- **Lemma 5** (, Section V, lines 703–718):
There exist $\gamma_1 > 0$ (depending only on $|\mathcal{X}|, |\mathcal{Y}|, \beta$) and
$\gamma_2 > 0$ (depending on $R_1, R_2, \varepsilon_0, \beta, |\mathcal{X}|, |\mathcal{Y}|, b_0$)
such that the total number of compressed bits probed up to decoding level $\ell_d$ satisfies
$$r^{\mathrm{wc}}(\ell_d) \le b_0^{\ell_d+1} 4^{\ell_d(\ell_d+1)} (R_1 + R_2 + \gamma_1
\varepsilon_0) \le 2^{\gamma_2 \ell_d^2}.$$ -/
theorem lemma_ach_localdecodability {R₁ R₂ ε₀ β : ℝ} {cardX cardY b₀ : ℕ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hε₀ : 0 < ε₀) (hβ : 0 ≤ β)
    (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) :
    0 < achGamma1 β cardX cardY ∧
    0 < achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ ∧
    (∀ ℓ_d : ℕ,
      probedBitsReal R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d ≤
        (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
          (R₁ + R₂ + achGamma1 β cardX cardY * ε₀) ∧
      (probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d : ℝ) ≤
        (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
          (R₁ + R₂ + achGamma1 β cardX cardY * ε₀)) ∧
    (∀ ℓ_d : ℕ, 1 ≤ ℓ_d →
      (b₀ : ℝ) ^ (ℓ_d + 1) * (4 : ℝ) ^ (ℓ_d * (ℓ_d + 1)) *
        (R₁ + R₂ + achGamma1 β cardX cardY * ε₀) ≤
        (2 : ℝ) ^ (achGamma2 R₁ R₂ ε₀ β cardX cardY b₀ * (ℓ_d : ℝ) ^ 2)) :=
  ⟨achGamma1_pos hβ cardX cardY, achGamma2_pos R₁ R₂ ε₀ β cardX cardY b₀,
    fun ℓ_d ↦ ⟨probedBitsReal_le R₁ R₂ hε₀ hβ hb₀ hεb ℓ_d,
      probedBitsNat_le hR₁ hR₂ hε₀ hβ hb₀ hεb ℓ_d⟩,
    fun _ hℓ_d ↦ probedBitsUpper_le_two_rpow cardX cardY b₀ hR₁ hR₂ hε₀ hβ hℓ_d⟩

end LocalDecodabilityBound

/-! ### Section V.C: Hierarchical Encoder, Iterative Local Decoder, and Lemma 6 -/

section IterativeLocalDecoderAndPe

/-- Sub-block Hamming mismatch count between two sequences of $b$ sub-blocks
(Section V, line 698). -/
def subBlockDist {b : ℕ} {α : Type*} [DecidableEq α] (x y : Fin b → α) : ℕ :=
  (Finset.univ.filter fun j : Fin b ↦ x j ≠ y j).card

@[simp]
theorem subBlockDist_self {b : ℕ} {α : Type*} [DecidableEq α] (x : Fin b → α) :
    subBlockDist x x = 0 := by simp [subBlockDist]

/-- Candidate set of sequence pairs $(x', y')$ at level $\ell$ matching the observed hashes
$(u, v)$ and differing from the level-$(\ell-1)$ estimates $(\hat{x}, \hat{y})$ on at most $t$
sub-blocks (Section V, line 698). -/
def refineCandidateSet {b k₁ k₂ : ℕ} {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    (h₁ : (Fin b → α) → (Fin k₁ → Bool)) (h₂ : (Fin b → γ) → (Fin k₂ → Bool))
    (t : ℕ) (xHat : Fin b → α) (yHat : Fin b → γ)
    (u : Fin k₁ → Bool) (v : Fin k₂ → Bool) : Finset ((Fin b → α) × (Fin b → γ)) :=
  Finset.univ.filter fun xy ↦
    h₁ xy.1 = u ∧ h₂ xy.2 = v ∧ subBlockDist xy.1 xHat ≤ t ∧ subBlockDist xy.2 yHat ≤ t

/-- Level-$\ell$ iterative refinement decoder (`Section V`, line 698): outputs the unique pair
$(x', y')$ matching the level-$\ell$ hashes $(u, v)$ and differing from the level-$(\ell-1)$
estimates $(\hat{x}, \hat{y})$ on at most $t = \lfloor \varepsilon_\ell b_\ell \rfloor$ sub-blocks,
or the default zero sequence if no unique pair exists. -/
def refineLevelDec {b k₁ k₂ : ℕ} {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    (defaultX : Fin b → α) (defaultY : Fin b → γ)
    (h₁ : (Fin b → α) → (Fin k₁ → Bool)) (h₂ : (Fin b → γ) → (Fin k₂ → Bool))
    (t : ℕ) (xHat : Fin b → α) (yHat : Fin b → γ)
    (u : Fin k₁ → Bool) (v : Fin k₂ → Bool) : (Fin b → α) × (Fin b → γ) :=
  let S := refineCandidateSet h₁ h₂ t xHat yHat u v
  if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else (defaultX, defaultY)

/-- When neither $\mathcal{E}_1$, $\mathcal{E}_2^A$, nor $\mathcal{E}_2^B$ occurs, the level-$\ell$
refinement decoder recovers $(x, y)$ exactly (Section V, lines 734–742). -/
theorem refineLevelDec_eq_of_no_error {b k₁ k₂ : ℕ} {α γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (defaultX : Fin b → α) (defaultY : Fin b → γ)
    (h₁ : (Fin b → α) → (Fin k₁ → Bool)) (h₂ : (Fin b → γ) → (Fin k₂ → Bool))
    (t : ℕ) (x xHat : Fin b → α) (y yHat : Fin b → γ)
    (hE1X : subBlockDist x xHat ≤ t) (hE1Y : subBlockDist y yHat ≤ t)
    (hE2A : ∀ x', x' ≠ x → subBlockDist x' xHat ≤ t → h₁ x' ≠ h₁ x)
    (hE2B : ∀ y', y' ≠ y → subBlockDist y' yHat ≤ t → h₂ y' ≠ h₂ y) :
    refineLevelDec defaultX defaultY h₁ h₂ t xHat yHat (h₁ x) (h₂ y) = (x, y) := by
  have hS : refineCandidateSet h₁ h₂ t xHat yHat (h₁ x) (h₂ y) = {(x, y)} := by
    ext ⟨x', y'⟩
    simp only [refineCandidateSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hh1, hh2, hd1, hd2⟩ ↦ ⟨?_, ?_⟩, ?_⟩
    · by_contra hne; exact hE2A x' hne hd1 hh1
    · by_contra hne; exact hE2B y' hne hd2 hh2
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hE1X, hE1Y⟩
  have hcard : (refineCandidateSet h₁ h₂ t xHat yHat (h₁ x) (h₂ y)).card = 1 := by
    rw [hS, Finset.card_singleton]
  simp only [refineLevelDec, hcard, ↓reduceDIte]
  have hspec := (Finset.card_eq_one.mp hcard).choose_spec
  exact Finset.singleton_inj.mp (hspec.symm.trans hS)

/-- Error event decomposition for Lemma 6 (, Section V, lines 734–742):
any level-$\ell$ refinement decoding failure implies $\mathcal{E}_1$ (more than $t$ sub-blocks
failed at level $\ell - 1$), $\mathcal{E}_2^A \cap \mathcal{E}_1^c$ (an incorrect $x' \neq x$
within $t$ sub-blocks of $\hat{x}$ collides under $h_1$), or $\mathcal{E}_2^B \cap \mathcal{E}_1^c$
(an incorrect $y' \neq y$ within $t$ sub-blocks of $\hat{y}$ collides under $h_2$). -/
theorem refineLevelDec_ne_imp_events {b k₁ k₂ : ℕ} {α γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (defaultX : Fin b → α) (defaultY : Fin b → γ)
    (h₁ : (Fin b → α) → (Fin k₁ → Bool)) (h₂ : (Fin b → γ) → (Fin k₂ → Bool))
    (t : ℕ) (x xHat : Fin b → α) (y yHat : Fin b → γ)
    (herr : refineLevelDec defaultX defaultY h₁ h₂ t xHat yHat (h₁ x) (h₂ y) ≠ (x, y)) :
    (t < subBlockDist x xHat ∨ t < subBlockDist y yHat) ∨
    (subBlockDist x xHat ≤ t ∧ ∃ x', x' ≠ x ∧ subBlockDist x' xHat ≤ t ∧ h₁ x' = h₁ x) ∨
    (subBlockDist y yHat ≤ t ∧ ∃ y', y' ≠ y ∧ subBlockDist y' yHat ≤ t ∧ h₂ y' = h₂ y) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨h1X, h1Y⟩, h2A, h2B⟩
  exact herr (refineLevelDec_eq_of_no_error defaultX defaultY h₁ h₂ t x xHat y yHat h1X h1Y
    (h2A h1X) (h2B h1Y))

private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    Nat.choose n r * r.factorial ≤ n ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp
    | succ m =>
      calc
        Nat.choose (m + 1) (r + 1) * (r + 1).factorial
          = (m + 1) * (Nat.choose m r * r.factorial) := by
              rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq]; ring
        _ ≤ (m + 1) * m ^ r := Nat.mul_le_mul_left (m + 1) (ih m)
        _ ≤ (m + 1) * (m + 1) ^ r :=
              Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) r)
        _ = (m + 1) ^ (r + 1) := by ring

private lemma pow_le_exp_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (Real.exp 1) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hexp1 : (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp 1 := by
        calc
          (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (r : ℝ))]) r
          _ = Real.exp ((r : ℝ) * (1 / (r : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hr_pos.ne']
      have hdiv : ((r + 1 : ℕ) : ℝ) / (r : ℝ) = 1 + 1 / (r : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      have hpow_div : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r ≤ Real.exp 1 := hdiv ▸ hexp1
      rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hpow_div
      calc
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r := pow_succ' _ r
        _ ≤ ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (r : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hpow_div (Nat.cast_nonneg _)
        _ = (Real.exp 1 * ((r + 1 : ℕ) : ℝ)) * (r : ℝ) ^ r := by ring
        _ ≤ (Real.exp 1 * ((r + 1 : ℕ) : ℝ)) * ((Real.exp 1) ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (Real.exp 1) ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, pow_succ']; push_cast; ring

/-- Standard binomial upper bound $\binom{n}{r} \le (e n / r)^r$ used in Lemma 6
(, Section V, lines 746 and 762). -/
theorem choose_cast_le_exp_mul_div_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (Nat.choose n r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [div_pow, le_div_iff₀ (pow_pos hr_pos r)]
  calc
    (Nat.choose n r : ℝ) * (r : ℝ) ^ r
      ≤ (Nat.choose n r : ℝ) * ((Real.exp 1) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (pow_le_exp_pow_mul_factorial r) (Nat.cast_nonneg _)
    _ = (Real.exp 1) ^ r * ((Nat.choose n r * r.factorial : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (Real.exp 1) ^ r * ((n ^ r : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast choose_mul_factorial_le_pow n r)
          (by positivity)
    _ = (Real.exp 1 * (n : ℝ)) ^ r := by push_cast; ring

private lemma cast_le_two_pow_pred_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ - 1) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp only [Nat.add_sub_cancel]
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact_mod_cast h1.trans h2

/-- **Lemma 6, Event $\mathcal{E}_1$ Bound** (, Section V, lines 744–756):
The probability that more than $\varepsilon_\ell b_\ell$ of the $b_\ell$ independent sub-blocks
fail at level $\ell - 1$ is bounded by
$$\binom{b_\ell}{t_\ell} (P_e^{(\ell-1)})^{t_\ell}
  \le \left(\frac{e P_e^{(\ell-1)}}{\varepsilon_\ell}\right)^{\varepsilon_\ell b_\ell}
  \le \frac{1}{2} 2^{-\beta (\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}.$$ -/
theorem lemma_ach_pe_event1 {ε₀ β P_e_prev : ℝ} {b₀ ℓ t_ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hε₀ : 0 < ε₀) (hβ : 0 < β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (ht_pos : 1 ≤ t_ℓ) (ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))
    (hPe_nn : 0 ≤ P_e_prev)
    (hPe_le : P_e_prev ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2))) :
    (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) * P_e_prev ^ t_ℓ ≤
      (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) ∧
    (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 2 := by
  have heps_pos : 0 < epsLevel ε₀ ℓ := epsLevel_pos hε₀ ℓ
  have hsub_pos : (0 : ℝ) < (subBlocks b₀ ℓ : ℝ) := Nat.cast_pos.mpr (subBlocks_pos hb₀ ℓ)
  have hdiv_eq : Real.exp 1 * (subBlocks b₀ ℓ : ℝ) / (t_ℓ : ℝ) =
      Real.exp 1 / epsLevel ε₀ ℓ := by
    rw [ht_eq]; field_simp [heps_pos.ne', hsub_pos.ne']
  have hpart1 : (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) * P_e_prev ^ t_ℓ ≤
      (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) := by
    calc
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) * P_e_prev ^ t_ℓ
        ≤ (Real.exp 1 * (subBlocks b₀ ℓ : ℝ) / (t_ℓ : ℝ)) ^ t_ℓ * P_e_prev ^ t_ℓ :=
          mul_le_mul_of_nonneg_right (choose_cast_le_exp_mul_div_pow (subBlocks b₀ ℓ) ht_pos)
            (pow_nonneg hPe_nn t_ℓ)
      _ = (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ t_ℓ := by
          rw [hdiv_eq, ← mul_pow, div_mul_eq_mul_div]
      _ = (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) := by
          rw [← ht_eq, Real.rpow_natCast]
  refine ⟨hpart1, ?_⟩
  have hexp_eps : Real.exp 1 / epsLevel ε₀ ℓ = Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀ := by
    unfold epsLevel
    have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [hε₀.ne', h2ne]
  have hlog_le : Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) ≤
      (1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2) := by
    have h1 := logb_two_exp_mul_two_pow_div_le hε₀ ℓ
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have h2 : (ℓ : ℝ) + 2 / ε₀ ≤ (ℓ : ℝ) * (1 + 2 / ε₀) := by
      have : 0 < 2 / ε₀ := by positivity
      nlinarith
    have h4 : (ε₀ * (b₀ : ℝ)) ≤ (ε₀ * (b₀ : ℝ)) ^ ℓ :=
      le_self_pow₀ hεb (Nat.pos_iff_ne_zero.mp hℓ)
    have h5 : (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ - 1) ^ 2) := cast_le_two_pow_pred_sq hℓ
    calc
      Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) ≤ (ℓ : ℝ) * (1 + 2 / ε₀) := h1.trans h2
      _ ≤ (2 : ℝ) ^ ((ℓ - 1) ^ 2) * ((1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ) := by
          refine mul_le_mul h5 ?_ (by positivity) (by positivity)
          linarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 / 2) * β by positivity)]
      _ = (1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2) := by ring
  have hbase_le : Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ ≤
      (2 : ℝ) ^ (-(1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) := by
    have hratio_le : Real.exp 1 / epsLevel ε₀ ℓ ≤
        (2 : ℝ) ^ ((1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) := by
      rw [hexp_eps, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by positivity : 0 < Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    calc
      Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ = (Real.exp 1 / epsLevel ε₀ ℓ) * P_e_prev := by ring
      _ ≤ (2 : ℝ) ^ ((1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) *
            (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) :=
          mul_le_mul hratio_le hPe_le hPe_nn (by positivity)
      _ = (2 : ℝ) ^ (-(1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hexp_bound :
      (-(1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) *
        (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) ≤
      -β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 1 := by
    rw [epsLevel_mul_subBlocks]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    simp only [Nat.add_sub_cancel]
    have h8 : (8 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (3 * k + 2) := by
      calc
        (8 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ 3) ^ (k + 1) := by norm_num
        _ = (2 : ℝ) ^ (3 * (k + 1)) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (1 + (3 * k + 2)) := by ring_nf
        _ = 2 * (2 : ℝ) ^ (3 * k + 2) := by rw [pow_add, pow_one]
    have hpow_combine : (1 / 2 : ℝ) * (2 : ℝ) ^ (k ^ 2) * (8 : ℝ) ^ (k + 1) =
        (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) := by
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ (k ^ 2) * (8 : ℝ) ^ (k + 1)
          = (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (3 * k + 2) := by rw [h8]; ring
        _ = (2 : ℝ) ^ (k ^ 2 + (3 * k + 2)) := (pow_add 2 (k ^ 2) (3 * k + 2)).symm
        _ = (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) := by ring_nf
    have hpow_ge : 2 * (2 : ℝ) ^ ((k + 1) ^ 2) ≤ (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h1_le_term : 1 ≤ β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ ((k + 1) ^ 2) := by
      have hβ1 : 2 ≤ β * (ε₀ * (b₀ : ℝ)) := by
        have : 0 < 2 / ε₀ := by positivity
        linarith
      have hpow_εb : ε₀ * (b₀ : ℝ) ≤ (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) := le_self_pow₀ hεb (by omega)
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hpow_εb hβ.le]
    have hmain :
        (1 / 2 : ℝ) * β * (ε₀ * (b₀ : ℝ)) ^ (k + 1) * (2 : ℝ) ^ (k ^ 2) *
          (ε₀ * (b₀ : ℝ) * (8 : ℝ) ^ (k + 1)) =
        β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) := by
      rw [← hpow_combine, pow_succ]; ring
    have hge2 :
        2 * (β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ ((k + 1) ^ 2)) ≤
        β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) := by
      calc
        2 * (β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ ((k + 1) ^ 2))
          = β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 * (2 : ℝ) ^ ((k + 1) ^ 2)) := by ring
        _ ≤ β * (ε₀ * (b₀ : ℝ)) ^ (k + 1 + 1) * (2 : ℝ) ^ (k ^ 2 + 3 * k + 2) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    linarith
  calc
    (Real.exp 1 * P_e_prev / epsLevel ε₀ ℓ) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))
      ≤ ((2 : ℝ) ^ (-(1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2))) ^
          (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    _ = (2 : ℝ) ^
          ((-(1 / 2) * β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2)) *
            (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound
    _ = (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

/-- **Lemma 6, Event $\mathcal{E}_2^A$ Bound** (, Section V, lines 758–767):
Conditioned on $\mathcal{E}_1^c$, the probability over a uniform random hash $h_1$ of length
$k_\ell^{(1)}$ that an incorrect candidate within $t_\ell = \varepsilon_\ell b_\ell$ sub-blocks
collides with the true sequence is bounded by
$$\binom{b_\ell}{t_\ell} |\mathcal{X}|^{\varepsilon_\ell n_\ell} 2^{-k_\ell^{(1)}}
  \le 2^{-\beta \varepsilon_\ell n_\ell}
  \le \frac{1}{4} 2^{-\beta (\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}.$$ -/
theorem lemma_ach_pe_event2A {ε₀ β : ℝ} {cardX b₀ ℓ t_ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβεb : 1 ≤ β * (ε₀ * (b₀ : ℝ)))
    (hcardX : 1 ≤ cardX) (ht_pos : 1 ≤ t_ℓ)
    (ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) :
    (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
      (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
      (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ∧
    (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 4 := by
  have heps_pos : 0 < epsLevel ε₀ ℓ := epsLevel_pos hε₀ ℓ
  have hsub_pos : (0 : ℝ) < (subBlocks b₀ ℓ : ℝ) := Nat.cast_pos.mpr (subBlocks_pos hb₀ ℓ)
  have hblk_pos : (0 : ℝ) < (blockLen b₀ ℓ : ℝ) := Nat.cast_pos.mpr (blockLen_pos hb₀ ℓ)
  have hdiv_eq : Real.exp 1 * (subBlocks b₀ ℓ : ℝ) / (t_ℓ : ℝ) =
      Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀ := by
    rw [ht_eq]; unfold epsLevel
    have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [hε₀.ne', h2ne, hsub_pos.ne']
  have hchoose_rpow :
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) ≤
      (2 : ℝ) ^
        (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) *
          Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀)) := by
    calc
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ)
        ≤ (Real.exp 1 * (subBlocks b₀ ℓ : ℝ) / (t_ℓ : ℝ)) ^ t_ℓ :=
          choose_cast_le_exp_mul_div_pow (subBlocks b₀ ℓ) ht_pos
      _ = (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀) ^ (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) := by
          rw [hdiv_eq, ← ht_eq, Real.rpow_natCast]
      _ = ((2 : ℝ) ^ (Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀))) ^
            (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) := by
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
            (by positivity)]
      _ = (2 : ℝ) ^
            (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) *
              Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hcard_rpow :
      (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (cardX : ℝ)) := by
    have h1 : (cardX : ℝ) ≤ (2 : ℝ) ^ (cardX : ℝ) := by
      rw [Real.rpow_natCast]; exact nat_le_two_pow cardX
    calc
      (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ))
        ≤ ((2 : ℝ) ^ (cardX : ℝ)) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = (2 : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (cardX : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hk_rpow :
      (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-kLevelReal ε₀ β cardX b₀ ℓ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (kLevelReal_le_kLevel ε₀ β cardX b₀ ℓ))
  have hpart1 :
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
        (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
        (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := by
    have hcard_pos : (0 : ℝ) < (cardX : ℝ) := Nat.cast_pos.mpr hcardX
    calc
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
          (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
          (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ))
        ≤ (2 : ℝ) ^
            (epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) *
              Real.logb 2 (Real.exp 1 * (2 : ℝ) ^ ℓ / ε₀)) *
          (2 : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) * (cardX : ℝ)) *
          (2 : ℝ) ^ (-kLevelReal ε₀ β cardX b₀ ℓ) :=
          mul_le_mul (mul_le_mul hchoose_rpow hcard_rpow (by positivity) (by positivity))
            hk_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; unfold kLevelReal; field_simp [hblk_pos.ne']; ring
  refine ⟨hpart1, ?_⟩
  have h4_ge : 4 * (2 : ℝ) ^ (ℓ ^ 2) * (2 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ (ℓ * (ℓ + 1)) := by
    calc
      4 * (2 : ℝ) ^ (ℓ ^ 2) * (2 : ℝ) ^ ℓ
        = (2 : ℝ) ^ (2 + ℓ ^ 2 + ℓ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (2 * (ℓ * (ℓ + 1))) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = (4 : ℝ) ^ (ℓ * (ℓ + 1)) := by rw [pow_mul]; norm_num
  have hε_pow : ε₀ ^ (ℓ + 1) ≤ ε₀ := by
    simpa using pow_le_pow_of_le_one hε₀.le hε₀_le (Nat.le_add_left 1 ℓ)
  have h4_mul :
      4 * ((ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) ≤
      epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) := by
    unfold epsLevel blockLen; push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
    calc
      4 * ((ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) * (2 : ℝ) ^ ℓ
        = ε₀ ^ (ℓ + 1) * ((4 * (2 : ℝ) ^ (ℓ ^ 2) * (2 : ℝ) ^ ℓ) * (b₀ : ℝ) ^ (ℓ + 1)) := by
          rw [mul_pow]; ring
      _ ≤ ε₀ * ((4 : ℝ) ^ (ℓ * (ℓ + 1)) * (b₀ : ℝ) ^ (ℓ + 1)) :=
          mul_le_mul hε_pow (mul_le_mul_of_nonneg_right h4_ge (by positivity))
            (by positivity) hε₀.le
  have hexp_bound :
      -β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) ≤
      -β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 2 := by
    have hpow_εb : ε₀ * (b₀ : ℝ) ≤ (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) :=
      le_self_pow₀ hεb (Nat.succ_ne_zero ℓ)
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ ^ 2) := one_le_pow₀ (by norm_num)
    have hβ4 := mul_le_mul_of_nonneg_left h4_mul hβ.le
    nlinarith [mul_le_mul_of_nonneg_left hpow_εb hβ.le]
  calc
    (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ))
      ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound
    _ = (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 4 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- **Lemma 6, Event $\mathcal{E}_2^B$ Bound** (, Section V, lines 768–771):
Symmetric hash collision bound for source $Y$ under a uniform random hash $h_2$ of length
$k_\ell^{(2)}$. -/
theorem lemma_ach_pe_event2B {ε₀ β : ℝ} {cardY b₀ ℓ t_ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβεb : 1 ≤ β * (ε₀ * (b₀ : ℝ)))
    (hcardY : 1 ≤ cardY) (ht_pos : 1 ≤ t_ℓ)
    (ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) :
    (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
      (cardY : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
      (2 : ℝ) ^ (-(kLevel ε₀ β cardY b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ∧
    (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 4 :=
  lemma_ach_pe_event2A hℓ hε₀ hε₀_le hβ hb₀ hεb hβεb hcardY ht_pos ht_eq

/-- Single-level inductive step of Lemma 6 (, Section V, lines 772–776):
combining $\Pr[\mathcal{E}_1] \le \frac{1}{2} 2^{-\beta (\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}$,
$\Pr[\mathcal{E}_2^A \mid \mathcal{E}_1^c] \le \frac{1}{4} 2^{-\beta (\varepsilon_0 b_0)^{\ell+1}
2^{\ell^2}}$, and $\Pr[\mathcal{E}_2^B \mid \mathcal{E}_1^c] \le \frac{1}{4} 2^{-\beta
(\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}$ yields
$P_e^{(\ell)} \le 2^{-\beta (\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}$. -/
theorem lemma_ach_pe_step {ε₀ β P_e_prev : ℝ} {cardX cardY b₀ ℓ t_ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (hcardX : 1 ≤ cardX) (hcardY : 1 ≤ cardY)
    (ht_pos : 1 ≤ t_ℓ) (ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))
    (hPe_nn : 0 ≤ P_e_prev)
    (hPe_le : P_e_prev ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2))) :
    (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) * P_e_prev ^ t_ℓ +
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
        (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
        (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ)) +
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
        (cardY : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
        (2 : ℝ) ^ (-(kLevel ε₀ β cardY b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) := by
  have hβεb : 1 ≤ β * (ε₀ * (b₀ : ℝ)) := by
    have : 0 < 2 / ε₀ := by positivity
    linarith
  have hE1 := lemma_ach_pe_event1 hℓ hε₀ hβ hb₀ hεb hβ_large ht_pos ht_eq hPe_nn hPe_le
  have hE2A := lemma_ach_pe_event2A hℓ hε₀ hε₀_le hβ hb₀ hεb hβεb hcardX ht_pos ht_eq
  have hE2B := lemma_ach_pe_event2B hℓ hε₀ hε₀_le hβ hb₀ hεb hβεb hcardY ht_pos ht_eq
  linarith [hE1.1.trans hE1.2, hE2A.1.trans hE2A.2, hE2B.1.trans hE2B.2]

/-- **Lemma 6** (, Section V, lines 720–778):
By induction across levels $\ell = 0, 1, \ldots, \ell_d$, any hierarchical decoding error sequence
$P_e^{(\ell)}$ satisfying the level-$0$ Slepian–Wolf bound
$P_e^{(0)} \le 2^{-\beta \varepsilon_0 b_0}$ and the level-$\ell$ union bound over events
$\mathcal{E}_1$, $\mathcal{E}_2^A \mid \mathcal{E}_1^c$, and $\mathcal{E}_2^B \mid \mathcal{E}_1^c$
satisfies
$$P_e^{(\ell_d)} \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}}.$$ -/
theorem lemma_ach_pe {ε₀ β : ℝ} {cardX cardY b₀ : ℕ} {t : ℕ → ℕ} {P_e : ℕ → ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (hcardX : 1 ≤ cardX) (hcardY : 1 ≤ cardY)
    (ht_pos : ∀ ℓ, 1 ≤ ℓ → 1 ≤ t ℓ)
    (ht_eq : ∀ ℓ, 1 ≤ ℓ → (t ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))
    (hPe_nn : ∀ ℓ, 0 ≤ P_e ℓ)
    (hPe_zero : P_e 0 ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))))
    (hPe_rec : ∀ ℓ, 1 ≤ ℓ →
      P_e ℓ ≤
        (Nat.choose (subBlocks b₀ ℓ) (t ℓ) : ℝ) * (P_e (ℓ - 1)) ^ (t ℓ) +
        (Nat.choose (subBlocks b₀ ℓ) (t ℓ) : ℝ) *
          (cardX : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
          (2 : ℝ) ^ (-(kLevel ε₀ β cardX b₀ ℓ : ℝ)) +
        (Nat.choose (subBlocks b₀ ℓ) (t ℓ) : ℝ) *
          (cardY : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
          (2 : ℝ) ^ (-(kLevel ε₀ β cardY b₀ ℓ : ℝ)))
    (ℓ_d : ℕ) :
    P_e ℓ_d ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) := by
  induction ℓ_d with
  | zero => simpa using hPe_zero
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hrec := hPe_rec (k + 1) hk1
    simp only [Nat.add_sub_cancel] at hrec
    exact hrec.trans (lemma_ach_pe_step hk1 hε₀ hε₀_le hβ hb₀ hεb hβ_large hcardX hcardY
      (ht_pos (k + 1) hk1) (ht_eq (k + 1) hk1) (hPe_nn k) (by simpa using ih))

end IterativeLocalDecoderAndPe

/-! ### Section V.D: Main Achievability Theorem (Theorem 4) -/

section MainAchievabilityTheorem

/-- Target decoding level $\ell_d \ge 1$ selected for target error $\eta \in (0, 1)$, defined as
the smallest integer $\ell \ge 1$ such that $\log_2(1 / \eta) \le 2^{\ell^2}$
(Section V, lines 690–695). -/
def targetDecodingLevel (η : ℝ) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ Real.logb 2 (1 / η) ≤ (2 : ℝ) ^ (ℓ ^ 2) then
    Nat.find h
  else 1

private lemma exists_level_for_eta (η : ℝ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ Real.logb 2 (1 / η) ≤ (2 : ℝ) ^ (ℓ ^ 2) := by
  let m : ℕ := ⌈Real.logb 2 (1 / η)⌉₊ + 1
  refine ⟨m, Nat.le_add_left 1 _, ?_⟩
  calc
    Real.logb 2 (1 / η) ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (1 / η))]
    _ ≤ (2 : ℝ) ^ m := nat_le_two_pow m
    _ ≤ (2 : ℝ) ^ (m ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem targetDecodingLevel_spec (η : ℝ) :
    1 ≤ targetDecodingLevel η ∧
      Real.logb 2 (1 / η) ≤ (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) := by
  classical
  have hex := exists_level_for_eta η
  simp only [targetDecodingLevel, hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem two_pow_targetDecodingLevel_sq_le {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) ≤ (Real.logb 2 (1 / η) + 2) ^ 4 := by
  classical
  have hex := exists_level_for_eta η
  have hL_pos : 0 < Real.logb 2 (1 / η) :=
    Real.logb_pos (by norm_num) (one_lt_div hη₀ |>.mpr hη₁)
  by_cases h1 : targetDecodingLevel η = 1
  · rw [h1, one_pow, pow_one]
    calc
      (2 : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (Real.logb 2 (1 / η) + 2) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  · have hge1 : 1 ≤ targetDecodingLevel η := (targetDecodingLevel_spec η).1
    let k : ℕ := targetDecodingLevel η - 1
    have hk1 : 1 ≤ k := by omega
    have hk_lt : k < Nat.find hex := by
      have : targetDecodingLevel η = Nat.find hex := by
        simp only [targetDecodingLevel, hex, ↓reduceDIte]
      omega
    have hmin := Nat.find_min hex hk_lt
    push Not at hmin
    have hprev : (2 : ℝ) ^ (k ^ 2) < Real.logb 2 (1 / η) := hmin hk1
    have hsq : (targetDecodingLevel η) ^ 2 ≤ 4 * k ^ 2 := by
      have : targetDecodingLevel η = k + 1 := by omega
      rw [this]; nlinarith
    calc
      (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)
        ≤ (2 : ℝ) ^ (4 * k ^ 2) := pow_le_pow_right₀ (by norm_num) hsq
      _ = ((2 : ℝ) ^ (k ^ 2)) ^ 4 := by rw [mul_comm 4 (k ^ 2), pow_mul]
      _ ≤ (Real.logb 2 (1 / η) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4

private lemma exists_maxHierarchyLevel {M b₀ : ℕ} (hM : 1 ≤ M) (hb₀ : 1 ≤ b₀) (n : ℕ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ n < M * blockLen b₀ (ℓ + 1) := by
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
  have h1 : n < (n + 1) + 1 := Nat.lt_succ_of_lt (Nat.lt_succ_self n)
  have h2 : (n + 1) + 1 ≤ 4 ^ ((n + 1) * ((n + 1) + 1)) := add_one_le_four_pow_mul_succ (n + 1)
  have h2' : 4 ^ ((n + 1) * ((n + 1) + 1)) ≤ 4 ^ (((n + 1) + 1) * (((n + 1) + 1) + 1)) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h3 : 4 ^ (((n + 1) + 1) * (((n + 1) + 1) + 1)) ≤ blockLen b₀ ((n + 1) + 1) := by
    rw [blockLen_def]
    exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ b₀ hb₀)
  have h4 : blockLen b₀ ((n + 1) + 1) ≤ M * blockLen b₀ ((n + 1) + 1) :=
    le_mul_of_one_le_left (Nat.zero_le _) hM
  exact h1.trans_le (h2.trans (h2'.trans (h3.trans h4)))

/-- Maximum supported hierarchy level $\ell_{\max}(n) \ge 1$ at blocklength $n$ with block-count
multiplier $M \ge 1$ (Section V, lines 658, 672–690), defined as the largest integer $\ell \ge 1$
such that $M \cdot n_\ell \le n$. -/
def maxHierarchyLevel (M b₀ n : ℕ) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ n < M * blockLen b₀ (ℓ + 1) then
    Nat.find h
  else 1

theorem maxHierarchyLevel_spec {M b₀ n : ℕ} (hM : 1 ≤ M) (hb₀ : 1 ≤ b₀)
    (hn : M * blockLen b₀ 1 ≤ n) :
    1 ≤ maxHierarchyLevel M b₀ n ∧
      M * blockLen b₀ (maxHierarchyLevel M b₀ n) ≤ n ∧
      n < M * blockLen b₀ (maxHierarchyLevel M b₀ n + 1) := by
  classical
  have hex := exists_maxHierarchyLevel hM hb₀ n
  have hfind : maxHierarchyLevel M b₀ n = Nat.find hex := by
    simp only [maxHierarchyLevel, hex, ↓reduceDIte]
  obtain ⟨hge1, hlt⟩ := Nat.find_spec hex
  refine ⟨hfind ▸ hge1, ?_, hfind ▸ hlt⟩
  by_cases h1 : maxHierarchyLevel M b₀ n = 1
  · rwa [h1]
  · let k : ℕ := maxHierarchyLevel M b₀ n - 1
    have hk1 : 1 ≤ k := by omega
    have hk_lt : k < Nat.find hex := by omega
    have hmin := Nat.find_min hex hk_lt
    push Not at hmin
    have hle := hmin hk1
    have hkeq : k + 1 = maxHierarchyLevel M b₀ n := by omega
    rwa [hkeq] at hle

theorem mul_blockLen_succ_le_two_pow_sq (M b₀ : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    M * blockLen b₀ (ℓ + 1) ≤ (2 ^ (ℓ ^ 2)) ^ (M + 3 * b₀ + 12) := by
  have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
  have hM_le : M ≤ (2 ^ (ℓ ^ 2)) ^ M := by
    rw [← pow_mul, mul_comm]
    exact Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right M hℓ2))
  have hb₀_le : b₀ ^ (ℓ + 2) ≤ (2 ^ (ℓ ^ 2)) ^ (3 * b₀) := by
    calc
      b₀ ^ (ℓ + 2) ≤ (2 ^ b₀) ^ (ℓ + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le (ℓ + 2)
      _ = 2 ^ (b₀ * (ℓ + 2)) := (pow_mul 2 b₀ (ℓ + 2)).symm
      _ ≤ 2 ^ (b₀ * (3 * ℓ ^ 2)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b₀ (by nlinarith))
      _ = (2 ^ (ℓ ^ 2)) ^ (3 * b₀) := by rw [← pow_mul]; congr 1; ring
  have h4_le : 4 ^ ((ℓ + 1) * (ℓ + 2)) ≤ (2 ^ (ℓ ^ 2)) ^ 12 := by
    have h4eq : 4 ^ ((ℓ + 1) * (ℓ + 2)) = 2 ^ (2 * ((ℓ + 1) * (ℓ + 2))) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4eq, ← pow_mul, mul_comm (ℓ ^ 2) 12]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    M * blockLen b₀ (ℓ + 1)
      = M * (4 ^ ((ℓ + 1) * (ℓ + 2)) * b₀ ^ (ℓ + 2)) := by rw [blockLen_def]
    _ ≤ (2 ^ (ℓ ^ 2)) ^ M * ((2 ^ (ℓ ^ 2)) ^ 12 * (2 ^ (ℓ ^ 2)) ^ (3 * b₀)) :=
        Nat.mul_le_mul hM_le (Nat.mul_le_mul h4_le hb₀_le)
    _ = (2 ^ (ℓ ^ 2)) ^ (M + 3 * b₀ + 12) := by
        rw [← pow_add, ← pow_add]; congr 1; ring

theorem two_rpow_logb_eq_rpow {n : ℕ} (hn : 1 ≤ n) (c' : ℝ) :
    (2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ c' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_comm c', Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

theorem targetDecodingLevel_le_maxHierarchyLevel {M b₀ n : ℕ}
    (hM : 1 ≤ M) (hb₀ : 1 ≤ b₀) (hn : M * blockLen b₀ 1 ≤ n)
    {η : ℝ} (hη₀ : 0 < η)
    (hη_lo : (2 : ℝ) ^ (-(n : ℝ) ^ (1 / ((M + 3 * b₀ + 12 : ℕ) : ℝ))) ≤ η) :
    targetDecodingLevel η ≤ maxHierarchyLevel M b₀ n := by
  classical
  obtain ⟨hℓ_max1, _, hn_lt⟩ := maxHierarchyLevel_spec hM hb₀ hn
  let ℓ_max := maxHierarchyLevel M b₀ n
  let K : ℕ := M + 3 * b₀ + 12
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hn_le_pow : (n : ℝ) ≤ ((2 : ℝ) ^ (ℓ_max ^ 2)) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hn_lt.le.trans (mul_blockLen_succ_le_two_pow_sq M b₀ hℓ_max1)
  have hnc_le : (n : ℝ) ^ (1 / (K : ℝ)) ≤ (2 : ℝ) ^ (ℓ_max ^ 2) := by
    calc
      (n : ℝ) ^ (1 / (K : ℝ))
        ≤ (((2 : ℝ) ^ (ℓ_max ^ 2)) ^ (K : ℝ)) ^ (1 / (K : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_pow (by positivity)
      _ = (2 : ℝ) ^ (ℓ_max ^ 2) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hK_pos.ne', Real.rpow_one]
  have hinv_le : 1 / η ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ_max ^ 2)) := by
    have hpow_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) ^ (1 / (K : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    calc
      1 / η ≤ 1 / ((2 : ℝ) ^ (-(n : ℝ) ^ (1 / (K : ℝ)))) :=
        one_div_le_one_div_of_le hpow_pos hη_lo
      _ = (2 : ℝ) ^ ((n : ℝ) ^ (1 / (K : ℝ))) := by
        rw [one_div, Real.rpow_neg (by norm_num), inv_inv]
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ_max ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hnc_le
  have hlog_le : Real.logb 2 (1 / η) ≤ (2 : ℝ) ^ (ℓ_max ^ 2) :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hη₀)).mpr hinv_le
  have hex := exists_level_for_eta η
  simp only [targetDecodingLevel, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hℓ_max1, hlog_le⟩

/-- **Section V Parameter Selection Lemma**:
For any rate pair $(R_1, R_2)$ in the interior of the Slepian–Wolf rate region and any rate slack
$\delta > 0$, there exist hierarchical compression parameters $(\varepsilon_0, b_0, \beta, \gamma_1,
\gamma_2)$ with total rate overhead $\gamma_1 \varepsilon_0 \le \delta$ and polynomial degree
$C_2 \in \mathbb{N}$ such that for every target error $\eta \in (0, 1)$, setting
$\ell_d = \mathrm{targetDecodingLevel}(\eta)$ bounds
$$r^{\mathrm{wc}}(\ell_d) \le 2^{\gamma_2 \ell_d^2} \le (\log_2(1 / \eta) + 2)^{C_2}
  = \mathrm{poly}(\log(1 / \eta))$$
and
$$2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}} \le \eta.$$ -/
theorem lemma_ach_parameter_bounds {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ δ : ℝ}
    (hSW : InSlepianWolfInterior p R₁ R₂) (hδ : 0 < δ) :
    ∃ (ε₀ : ℝ) (b₀ : ℕ) (β γ₁ γ₂ : ℝ) (C₂ : ℕ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < β ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      γ₁ * ε₀ ≤ δ ∧
      1 ≤ ε₀ * (b₀ : ℝ) ∧ 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)) ∧
      (∀ ℓ : ℕ, ∃ t_ℓ : ℕ, 1 ≤ t_ℓ ∧
        (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        let ℓ_d := targetDecodingLevel η
        1 ≤ ℓ_d ∧
        (probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ ℓ_d : ℝ) ≤
          (2 : ℝ) ^ (γ₂ * (ℓ_d : ℝ) ^ 2) ∧
        (probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ ℓ_d : ℝ) ≤
          (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ≤ η := by
  have hR₁ : 0 ≤ R₁ := (condEntropyXGivenY_nonneg p).trans hSW.1.le
  have hR₂ : 0 ≤ R₂ := (condEntropyYGivenX_nonneg p).trans hSW.2.1.le
  let β : ℝ := 1
  have hβ : 0 < β := zero_lt_one
  let γ₁ : ℝ := achGamma1 β (Fintype.card 𝒳) (Fintype.card 𝒴)
  have hγ₁ : 0 < γ₁ := achGamma1_pos hβ.le (Fintype.card 𝒳) (Fintype.card 𝒴)
  let N : ℕ := ⌈γ₁ / δ⌉₊ + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let ε₀ : ℝ := 1 / (N : ℝ)
  have hε₀ : 0 < ε₀ := one_div_pos.mpr hN_cast_pos
  have hε₀_le : ε₀ ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN_pos) hN_cast_pos.le
  have hγ₁_ε₀ : γ₁ * ε₀ ≤ δ := by
    have h1 : γ₁ / δ ≤ (⌈γ₁ / δ⌉₊ : ℝ) := Nat.le_ceil (γ₁ / δ)
    have h2 : γ₁ ≤ (⌈γ₁ / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    dsimp [ε₀, N]
    rw [mul_one_div, div_le_iff₀ hN_cast_pos]
    dsimp [N]; push_cast; linarith
  let m : ℕ := 2 * (1 + 2 * N)
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  let b₀ : ℕ := m * N
  have hb₀ : 1 ≤ b₀ := Nat.mul_pos hm_pos hN_pos
  have hεb_eq : ε₀ * (b₀ : ℝ) = (m : ℝ) := by
    dsimp [ε₀, b₀]; push_cast; field_simp [hN_cast_pos.ne']
  have hεb : 1 ≤ ε₀ * (b₀ : ℝ) := by rw [hεb_eq]; exact Nat.one_le_cast.mpr hm_pos
  have hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)) := by
    rw [hεb_eq]; dsimp [β, m, ε₀]
    have hdivN : 2 / (1 / (N : ℝ)) = 2 * (N : ℝ) := by field_simp [hN_cast_pos.ne']
    rw [hdivN]; push_cast; linarith
  let γ₂_nat : ℕ := achGamma2Nat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  let γ₂ : ℝ := achGamma2 R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  have hγ₂ : 0 < γ₂ := achGamma2_pos R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  refine ⟨ε₀, b₀, β, γ₁, γ₂, 4 * γ₂_nat, hε₀, hε₀_le, hb₀, hβ, hγ₁, hγ₂,
    hγ₁_ε₀, hεb, hβ_large, ?_, ?_⟩
  · intro ℓ
    refine ⟨m * 8 ^ ℓ, Nat.mul_pos hm_pos (Nat.pow_pos (by decide)), ?_⟩
    rw [epsLevel_mul_subBlocks, hεb_eq]; push_cast; rfl
  · intro η hη₀ hη₁
    dsimp only
    have hspec := targetDecodingLevel_spec η
    have hℓ_d : 1 ≤ targetDecodingLevel η := hspec.1
    have hprobe1 :=
      (probedBitsNat_le hR₁ hR₂ hε₀ hβ.le hb₀ hεb (targetDecodingLevel η)).trans
        (probedBitsUpper_le_two_rpow (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ hR₁ hR₂ hε₀ hβ.le hℓ_d)
    have hprobe2 :
        (2 : ℝ) ^ (γ₂ * (targetDecodingLevel η : ℝ) ^ 2) ≤
        (Real.logb 2 (1 / η) + 2) ^ (4 * γ₂_nat) := by
      have hexp : γ₂ * (targetDecodingLevel η : ℝ) ^ 2 =
          ((γ₂_nat * (targetDecodingLevel η) ^ 2 : ℕ) : ℝ) := by
        dsimp [γ₂, achGamma2, γ₂_nat]; push_cast; ring
      rw [hexp, Real.rpow_natCast, mul_comm γ₂_nat ((targetDecodingLevel η) ^ 2), pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (two_pow_targetDecodingLevel_sq_le hη₀ hη₁) γ₂_nat
    have herr :
        (2 : ℝ) ^
          (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
            (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)) ≤ η := by
      have h1_le : 1 ≤ β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) := by
        dsimp [β]; rw [one_mul]; exact one_le_pow₀ hεb
      have hspec2 : Real.logb 2 (1 / η) ≤ 1 * (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) := by
        simpa using hspec.2
      have hL_le : Real.logb 2 (1 / η) ≤
          β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
            (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) :=
        hspec2.trans (mul_le_mul_of_nonneg_right h1_le (by positivity))
      calc
        (2 : ℝ) ^
            (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
              (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2))
          ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / η)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ (Real.logb 2 (1 / η)))⁻¹ := Real.rpow_neg (by norm_num) _
        _ = (1 / η)⁻¹ := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
              (one_div_pos.mpr hη₀)]
        _ = η := by rw [one_div, inv_inv]
    exact ⟨hℓ_d, hprobe1, hprobe1.trans hprobe2, herr⟩

end MainAchievabilityTheorem

end Papers.arxiv_2204_07518

end
