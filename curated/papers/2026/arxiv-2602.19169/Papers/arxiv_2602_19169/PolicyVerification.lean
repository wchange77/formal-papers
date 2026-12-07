module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Virtual Parameter
   Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement",
   arXiv:2602.19169 (v1), https://arxiv.org/abs/2602.19169v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19169.Method

/-!
# Virtual Parameter Sharpening: Adaptive Policy, Multi-Objective Verification, and Refinement

This module formalizes Section 3.5–3.7 and Appendix A.2 of
*Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning
Enhancement* (`arXiv:2602.19169v1`), including:

1. **Activation Energy and Saturating Nonlinearity (Section 3.5.1, Equations 9–10)**:
   Batch activation energy $E = \frac{1}{N d_{\mathrm{out}}} \sum_{i,j} H_{ij}^2 =
   \frac{\|H\|_F^2}{N d_{\mathrm{out}}}$ and scale factor $\sigma = 1 - e^{-E} \in [0, 1)$.
2. **Token Entropy and Entropy-Aware Scaling (Section 3.5.2, Equations 11–12)**:
   Softmax token distribution $p = \mathrm{softmax}(z)$, Shannon token entropy
   $\mathcal{H}(z) = -\sum_{v=1}^V p_v \log p_v \in [0, \log V]$, and entropy-adjusted scale
   factor $\sigma \gets \max(\sigma, \min(1, \mathcal{H}(z)/3))$.
3. **Adaptive Hyperparameters and Improvement History (Section 3.5.3–3.5.4, Equations 13–16,
   Algorithm 5)**: Linear and floor-interpolated scheduling of $r$, $\gamma$, and $k$ within
   configured bounds, sliding-window improvement rate $\rho$, and `VPSPolicy.decide`.
4. **Multi-Objective Verification (Section 3.6, Definition 3.3, Equations 17–21)**:
   Composite verification loss $\mathcal{L}(\hat{y}, y^*) = \sum_i w_i \ell_i(\hat{y}, y^*)$
   comprising numeric squared-error loss $\ell_{\mathrm{num}}$, dimensional unit-consistency loss
   $\ell_{\mathrm{unit}}$, symbolic algebraic-form loss $\ell_{\mathrm{alg}}$, and normalized
   self-consistency variance loss $\ell_{\mathrm{sc}}$.
5. **Iterative Refinement Loop (Section 3.7, Algorithm 3)**:
   Multi-pass inference loop updating policy entropy and improvement history across $T$ passes.

## Main declarations

* `Papers.arxiv_2602_19169.batchEnergy`, `Papers.arxiv_2602_19169.energyScale`:
  Batch activation energy and saturating scale factor (Equations 9–10).
* `Papers.arxiv_2602_19169.softmaxVec`, `Papers.arxiv_2602_19169.tokenEntropy`,
  `Papers.arxiv_2602_19169.tokenEntropy_le_log`,
  `Papers.arxiv_2602_19169.entropyAdjustedScale`: Softmax, Shannon token entropy bounds, and
  entropy-adjusted scale factor (Equations 11–12).
* `Papers.arxiv_2602_19169.adaptiveIntParam`, `Papers.arxiv_2602_19169.adaptiveGamma`,
  `Papers.arxiv_2602_19169.improvedIndicator`, `Papers.arxiv_2602_19169.improvementRate`,
  `Papers.arxiv_2602_19169.vpsPolicyDecide`: Adaptive hyperparameter interpolation, improvement
  history rate, and policy decision procedure (Equations 13–16 and Algorithm 5).
* `Papers.arxiv_2602_19169.compositeVerificationLoss`,
  `Papers.arxiv_2602_19169.numericLoss`, `Papers.arxiv_2602_19169.unitConsistencyLoss`,
  `Papers.arxiv_2602_19169.algebraicFormLoss`, `Papers.arxiv_2602_19169.selfConsistencyLoss`:
  Multi-objective verification losses and zero characterizations (Definition 3.3, Equations 17–21).
* `Papers.arxiv_2602_19169.vpsIterativeRefinement`: Iterative refinement loop (Algorithm 3).

## Source correspondence

* `sec:policy` (`vps_arxiv_paper.tex:290-344`)
* `sec:verification`, `alg:vps_iter`
  (`vps_arxiv_paper.tex:345-408`)
* `alg:policy_full` (`vps_arxiv_paper.tex:879-898`)

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2602_19169

noncomputable section

/-! ### 1. Activation Energy and Saturating Nonlinearity (Section 3.5.1, Equations 9–10) -/

section ActivationEnergy

variable {N d_out : ℕ}

/-- Batch activation energy $E = \frac{1}{N \cdot d_{\mathrm{out}}} \sum_{i,j} H_{ij}^2$
(Section 3.5.1, Equation 9 and Algorithm 5 Line 2). -/
def batchEnergy (H : Matrix (Fin N) (Fin d_out) ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin d_out, (H i j) ^ 2) / ((N : ℝ) * (d_out : ℝ))

lemma batchEnergy_def (H : Matrix (Fin N) (Fin d_out) ℝ) :
    batchEnergy H =
      (∑ i : Fin N, ∑ j : Fin d_out, (H i j) ^ 2) / ((N : ℝ) * (d_out : ℝ)) := rfl

/-- **Equation (9) Frobenius Identity**: The batch activation energy equals
$\frac{\|H\|_F^2}{N \cdot d_{\mathrm{out}}}$. -/
theorem batchEnergy_eq_frobeniusNorm_sq (H : Matrix (Fin N) (Fin d_out) ℝ) :
    batchEnergy H = (frobeniusNorm H) ^ 2 / ((N : ℝ) * (d_out : ℝ)) := by
  rw [batchEnergy, frobeniusNorm_sq]

@[simp]
theorem batchEnergy_nonneg (H : Matrix (Fin N) (Fin d_out) ℝ) :
    0 ≤ batchEnergy H := by
  rw [batchEnergy_eq_frobeniusNorm_sq]
  positivity

@[simp]
theorem batchEnergy_zero :
    batchEnergy (0 : Matrix (Fin N) (Fin d_out) ℝ) = 0 := by
  simp [batchEnergy_eq_frobeniusNorm_sq]

/-- For positive batch and output dimensions ($N > 0, d_{\mathrm{out}} > 0$), the batch energy
vanishes if and only if $H = 0$. -/
theorem batchEnergy_eq_zero_iff (hN : 0 < N) (hd : 0 < d_out)
    (H : Matrix (Fin N) (Fin d_out) ℝ) :
    batchEnergy H = 0 ↔ H = 0 := by
  have hdenom : ((N : ℝ) * (d_out : ℝ)) ≠ 0 := by positivity
  rw [batchEnergy, div_eq_zero_iff, or_iff_left hdenom,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H i j))]
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _), ← Matrix.ext_iff]

/-- Saturating nonlinearity $\sigma(E) = 1 - e^{-E}$ mapping activation energy $E \in [0, \infty)$
to a scale factor $\sigma \in [0, 1)$ (Section 3.5.1, Equation 10 and Algorithm 5 Line 3). -/
def energyScale (E : ℝ) : ℝ :=
  1 - Real.exp (-E)

lemma energyScale_def (E : ℝ) :
    energyScale E = 1 - Real.exp (-E) := rfl

@[simp]
theorem energyScale_zero : energyScale 0 = 0 := by
  simp [energyScale]

/-- For $E \geq 0$, $\sigma(E) \geq 0$. -/
theorem energyScale_nonneg {E : ℝ} (hE : 0 ≤ E) : 0 ≤ energyScale E := by
  rw [energyScale, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- For all $E \in \mathbb{R}$, $\sigma(E) < 1$. -/
theorem energyScale_lt_one (E : ℝ) : energyScale E < 1 := by
  rw [energyScale, sub_lt_self_iff]
  exact Real.exp_pos (-E)

/-- **Section 3.5.1 Range Property**: The saturating nonlinearity maps $E \in [0, \infty)$ into
$[0, 1)$. -/
theorem energyScale_mem_Ico {E : ℝ} (hE : 0 ≤ E) :
    energyScale E ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨energyScale_nonneg hE, energyScale_lt_one E⟩

/-- The energy scale factor $\sigma(E) = 1 - e^{-E}$ is strictly increasing on $\mathbb{R}$. -/
theorem energyScale_strictMono : StrictMono energyScale := by
  intro a b hab
  dsimp [energyScale]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

end ActivationEnergy

/-! ### 2. Token Entropy and Entropy-Adjusted Scale Factor (Section 3.5.2, Equations 11–12) -/

section TokenEntropy

variable {V : ℕ}

/-- Softmax probability distribution $p = \mathrm{softmax}(z) \in \mathbb{R}^V$ over vocabulary
logits $z \in \mathbb{R}^V$ (Section 3.5.2, Equation 11):
$p_v = \frac{e^{z_v}}{\sum_{u=1}^V e^{z_u}}$. -/
def softmaxVec (z : Fin V → ℝ) (v : Fin V) : ℝ :=
  Real.exp (z v) / ∑ u : Fin V, Real.exp (z u)

lemma softmaxVec_def (z : Fin V → ℝ) (v : Fin V) :
    softmaxVec z v = Real.exp (z v) / ∑ u : Fin V, Real.exp (z u) := rfl

/-- The denominator $\sum_{u=1}^V e^{z_u}$ of softmax is strictly positive when $V > 0$. -/
lemma sum_exp_pos (hV : 0 < V) (z : Fin V → ℝ) :
    0 < ∑ u : Fin V, Real.exp (z u) := by
  have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp hV
  exact Finset.sum_pos (fun u _ ↦ Real.exp_pos (z u)) Finset.univ_nonempty

/-- Every softmax probability $p_v$ is strictly positive when $V > 0$. -/
theorem softmaxVec_pos (hV : 0 < V) (z : Fin V → ℝ) (v : Fin V) :
    0 < softmaxVec z v :=
  div_pos (Real.exp_pos (z v)) (sum_exp_pos hV z)

@[simp]
theorem softmaxVec_nonneg (z : Fin V → ℝ) (v : Fin V) :
    0 ≤ softmaxVec z v :=
  div_nonneg (Real.exp_pos (z v)).le (Finset.sum_nonneg fun u _ ↦ (Real.exp_pos (z u)).le)

/-- For $V > 0$, the softmax probabilities sum to $1$: $\sum_{v=1}^V p_v = 1$. -/
@[simp]
theorem sum_softmaxVec (hV : 0 < V) (z : Fin V → ℝ) :
    (∑ v : Fin V, softmaxVec z v) = 1 := by
  simp only [softmaxVec, ← Finset.sum_div]
  exact div_self (sum_exp_pos hV z).ne'

/-- Every softmax probability $p_v$ is at most $1$. -/
theorem softmaxVec_le_one (z : Fin V → ℝ) (v : Fin V) :
    softmaxVec z v ≤ 1 := by
  by_cases hV : 0 < V
  · rw [softmaxVec, div_le_one (sum_exp_pos hV z)]
    exact Finset.single_le_sum (fun u _ ↦ (Real.exp_pos (z u)).le) (Finset.mem_univ v)
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hV ▸ v)

/-- Softmax is invariant under adding a constant shift $c$ to all logits. -/
theorem softmaxVec_add_const (z : Fin V → ℝ) (c : ℝ) :
    softmaxVec (fun v ↦ z v + c) = softmaxVec z := by
  ext v
  simp only [softmaxVec, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- On constant (uniform) logits $z_v = c$, $\mathrm{softmax}(z)_v = 1 / V$. -/
theorem softmaxVec_const (c : ℝ) (v : Fin V) :
    softmaxVec (fun _ : Fin V ↦ c) v = 1 / (V : ℝ) := by
  have hpos : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  rw [softmaxVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_mul_eq_div_div_swap, div_self hpos]

/-- Token-level Shannon entropy $\mathcal{H}(z) = -\sum_{v=1}^V p_v \log p_v$ where
$p = \mathrm{softmax}(z)$ (Section 3.5.2, Equation 11). -/
def tokenEntropy (z : Fin V → ℝ) : ℝ :=
  -∑ v : Fin V, softmaxVec z v * Real.log (softmaxVec z v)

lemma tokenEntropy_def (z : Fin V → ℝ) :
    tokenEntropy z = -∑ v : Fin V, softmaxVec z v * Real.log (softmaxVec z v) := rfl

/-- Token entropy is always nonnegative: $\mathcal{H}(z) \geq 0$. -/
theorem tokenEntropy_nonneg (z : Fin V → ℝ) :
    0 ≤ tokenEntropy z := by
  rw [tokenEntropy, neg_nonneg]
  refine Finset.sum_nonpos fun v _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (softmaxVec_nonneg z v)
    (Real.log_nonpos (softmaxVec_nonneg z v) (softmaxVec_le_one z v))

/-- On constant (uniform) logits $z_v = c$ with $V > 0$, the token entropy equals $\log V$. -/
theorem tokenEntropy_const (hV : 0 < V) (c : ℝ) :
    tokenEntropy (fun _ : Fin V ↦ c) = Real.log (V : ℝ) := by
  have hV' : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  simp only [tokenEntropy, softmaxVec_const, one_div, Real.log_inv, mul_neg,
    Finset.sum_neg_distrib, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV', one_mul]

/-- **Maximum Entropy Bound for Token Entropy**: For $V > 0$ and any logit vector
$z \in \mathbb{R}^V$, $\mathcal{H}(z) \leq \log V$. -/
theorem tokenEntropy_le_log (hV : 0 < V) (z : Fin V → ℝ) :
    tokenEntropy z ≤ Real.log (V : ℝ) := by
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hsum_p : (∑ v : Fin V, softmaxVec z v) = 1 := sum_softmaxVec hV z
  have hterm : ∀ v : Fin V,
      -softmaxVec z v * Real.log (softmaxVec z v) ≤
        softmaxVec z v * Real.log (V : ℝ) + (1 / (V : ℝ) - softmaxVec z v) := by
    intro v
    have hp : 0 < softmaxVec z v := softmaxVec_pos hV z v
    have hq : 0 < (1 / (V : ℝ)) / softmaxVec z v := div_pos (by positivity) hp
    have hlog := Real.log_le_sub_one_of_pos hq
    have hlog_eq : Real.log ((1 / (V : ℝ)) / softmaxVec z v) =
        -Real.log (V : ℝ) - Real.log (softmaxVec z v) := by
      rw [Real.log_div (by positivity) hp.ne', one_div, Real.log_inv]
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp.le
    have hcancel : softmaxVec z v * ((1 / (V : ℝ)) / softmaxVec z v - 1) =
        1 / (V : ℝ) - softmaxVec z v := by
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
    linarith
  calc
    tokenEntropy z = ∑ v : Fin V, (-softmaxVec z v * Real.log (softmaxVec z v)) := by
      simp [tokenEntropy, ← Finset.sum_neg_distrib]
    _ ≤ ∑ v : Fin V,
          (softmaxVec z v * Real.log (V : ℝ) + (1 / (V : ℝ) - softmaxVec z v)) :=
      Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (∑ v : Fin V, softmaxVec z v) * Real.log (V : ℝ) +
          ((∑ _v : Fin V, (1 / (V : ℝ))) - ∑ v : Fin V, softmaxVec z v) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    _ = Real.log (V : ℝ) := by
      rw [hsum_p, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div_cancel hVpos.ne', sub_self, add_zero]

/-- Entropy-adjusted scale factor
$\sigma_{\mathrm{ent}}(\sigma, \mathcal{H}) =
\max\left(\sigma, \min\left(1, \frac{\mathcal{H}}{3}\right)\right)$
(Section 3.5.2, Equation 12 and Algorithm 5 Line 5). -/
def entropyAdjustedScale (σ H : ℝ) : ℝ :=
  max σ (min 1 (H / 3))

lemma entropyAdjustedScale_def (σ H : ℝ) :
    entropyAdjustedScale σ H = max σ (min 1 (H / 3)) := rfl

/-- Adjusting the scale factor with token entropy never decreases $\sigma$. -/
@[simp]
theorem le_entropyAdjustedScale (σ H : ℝ) :
    σ ≤ entropyAdjustedScale σ H :=
  le_max_left σ _

/-- If $\sigma \in [0, 1]$, then the entropy-adjusted scale factor remains in $[0, 1]$. -/
theorem entropyAdjustedScale_mem_Icc {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : ℝ) :
    entropyAdjustedScale σ H ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_trans hσ0 (le_max_left σ _), max_le hσ1 (min_le_left 1 _)⟩

end TokenEntropy

/-! ### 3. Adaptive Hyperparameters and Improvement History (Section 3.5.3–3.5.4, Algorithm 5) -/

section AdaptivePolicy

/-- Integer-valued hyperparameter interpolation
$p(\sigma) = p_{\mathrm{lo}} + \lfloor (p_{\mathrm{hi}} - p_{\mathrm{lo}}) \cdot \sigma \rfloor$
used for rank $r$ and top-$k$ parameter $k$ (Section 3.5.3, Equation 13 and Algorithm 5
Lines 8 and 10). -/
def adaptiveIntParam (p_lo p_hi : ℕ) (σ : ℝ) : ℤ :=
  (p_lo : ℤ) + ⌊((p_hi : ℝ) - (p_lo : ℝ)) * σ⌋

lemma adaptiveIntParam_def (p_lo p_hi : ℕ) (σ : ℝ) :
    adaptiveIntParam p_lo p_hi σ = (p_lo : ℤ) + ⌊((p_hi : ℝ) - (p_lo : ℝ)) * σ⌋ := rfl

@[simp]
theorem adaptiveIntParam_zero (p_lo p_hi : ℕ) :
    adaptiveIntParam p_lo p_hi 0 = (p_lo : ℤ) := by
  simp [adaptiveIntParam]

@[simp]
theorem adaptiveIntParam_one (p_lo p_hi : ℕ) :
    adaptiveIntParam p_lo p_hi 1 = (p_hi : ℤ) := by
  rw [adaptiveIntParam, mul_one,
    show ((p_hi : ℝ) - (p_lo : ℝ)) = (((p_hi : ℤ) - (p_lo : ℤ) : ℤ) : ℝ) by push_cast; ring,
    Int.floor_intCast]
  ring

/-- For $p_{\mathrm{lo}} \leq p_{\mathrm{hi}}$ and $\sigma \in [0, 1]$, the interpolated integer
hyperparameter lies in $[p_{\mathrm{lo}}, p_{\mathrm{hi}}]$. -/
theorem adaptiveIntParam_mem_Icc {p_lo p_hi : ℕ} (hp : p_lo ≤ p_hi)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    adaptiveIntParam p_lo p_hi σ ∈ Set.Icc (p_lo : ℤ) (p_hi : ℤ) := by
  have hdiff : 0 ≤ (p_hi : ℝ) - (p_lo : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hp)
  refine ⟨?_, ?_⟩
  · rw [adaptiveIntParam, le_add_iff_nonneg_right]
    exact Int.floor_nonneg.mpr (mul_nonneg hdiff hσ0)
  · have hle : ((p_hi : ℝ) - (p_lo : ℝ)) * σ ≤ (((p_hi : ℤ) - (p_lo : ℤ) : ℤ) : ℝ) := by
      calc
        ((p_hi : ℝ) - (p_lo : ℝ)) * σ ≤ ((p_hi : ℝ) - (p_lo : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hσ1 hdiff
        _ = (((p_hi : ℤ) - (p_lo : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have hfl : ⌊((p_hi : ℝ) - (p_lo : ℝ)) * σ⌋ ≤ (p_hi : ℤ) - (p_lo : ℤ) :=
      Int.floor_le_iff.mpr (lt_of_le_of_lt hle (lt_add_one _))
    rw [adaptiveIntParam]
    linarith

/-- For $p_{\mathrm{lo}} \leq p_{\mathrm{hi}}$, `adaptiveIntParam p_lo p_hi` is monotone in
$\sigma$. -/
theorem adaptiveIntParam_mono {p_lo p_hi : ℕ} (hp : p_lo ≤ p_hi) :
    Monotone (adaptiveIntParam p_lo p_hi) := by
  intro σ₁ σ₂ hσ
  have hdiff : 0 ≤ (p_hi : ℝ) - (p_lo : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hp)
  rw [adaptiveIntParam, adaptiveIntParam]
  exact add_le_add_right (Int.floor_mono (mul_le_mul_of_nonneg_left hσ hdiff)) _

/-- Continuous scaling coefficient interpolation
$\gamma(\sigma) = \gamma_{\mathrm{lo}} + (\gamma_{\mathrm{hi}} - \gamma_{\mathrm{lo}}) \cdot \sigma$
(Section 3.5.3, Equation 14 and Algorithm 5 Line 9). -/
def adaptiveGamma (γ_lo γ_hi σ : ℝ) : ℝ :=
  γ_lo + (γ_hi - γ_lo) * σ

lemma adaptiveGamma_def (γ_lo γ_hi σ : ℝ) :
    adaptiveGamma γ_lo γ_hi σ = γ_lo + (γ_hi - γ_lo) * σ := rfl

@[simp]
theorem adaptiveGamma_zero (γ_lo γ_hi : ℝ) :
    adaptiveGamma γ_lo γ_hi 0 = γ_lo := by
  simp [adaptiveGamma]

@[simp]
theorem adaptiveGamma_one (γ_lo γ_hi : ℝ) :
    adaptiveGamma γ_lo γ_hi 1 = γ_hi := by
  rw [adaptiveGamma]
  ring

/-- For $\gamma_{\mathrm{lo}} \leq \gamma_{\mathrm{hi}}$ and $\sigma \in [0, 1]$,
$\gamma(\sigma) \in [\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$. -/
theorem adaptiveGamma_mem_Icc {γ_lo γ_hi σ : ℝ} (hγ : γ_lo ≤ γ_hi)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    adaptiveGamma γ_lo γ_hi σ ∈ Set.Icc γ_lo γ_hi := by
  have hdiff : 0 ≤ γ_hi - γ_lo := sub_nonneg.mpr hγ
  refine ⟨?_, ?_⟩
  · rw [adaptiveGamma]
    nlinarith
  · rw [adaptiveGamma]
    nlinarith

/-- For $\gamma_{\mathrm{lo}} \leq \gamma_{\mathrm{hi}}$, `adaptiveGamma γ_lo γ_hi` is monotone in
$\sigma$. -/
theorem adaptiveGamma_mono {γ_lo γ_hi : ℝ} (hγ : γ_lo ≤ γ_hi) :
    Monotone (adaptiveGamma γ_lo γ_hi) := by
  intro σ₁ σ₂ hσ
  dsimp [adaptiveGamma]
  have hdiff : 0 ≤ γ_hi - γ_lo := sub_nonneg.mpr hγ
  nlinarith

/-- Improvement indicator $\mathrm{improved}_t = \mathbf{1}[\mathcal{L}_t < \mathcal{L}_{t-1}]$
(Section 3.5.4, Equation 15). -/
def improvedIndicator (L_curr L_prev : ℝ) : ℝ :=
  if L_curr < L_prev then 1 else 0

lemma improvedIndicator_def (L_curr L_prev : ℝ) :
    improvedIndicator L_curr L_prev = if L_curr < L_prev then 1 else 0 := rfl

theorem improvedIndicator_mem_Icc (L_curr L_prev : ℝ) :
    improvedIndicator L_curr L_prev ∈ Set.Icc (0 : ℝ) 1 := by
  rw [improvedIndicator]
  split_ifs <;> constructor <;> norm_num

/-- Sliding-window improvement proportion
$\rho = \frac{1}{|\mathcal{W}|} \sum_{t \in \mathcal{W}} \mathrm{improved}_t$
(Section 3.5.4, Equation 16). -/
def improvementRate {W : ℕ} (improved : Fin W → ℝ) : ℝ :=
  (∑ t : Fin W, improved t) / (W : ℝ)

lemma improvementRate_def {W : ℕ} (improved : Fin W → ℝ) :
    improvementRate improved = (∑ t : Fin W, improved t) / (W : ℝ) := rfl

/-- For a nonempty sliding window ($W > 0$) of indicators in $[0, 1]$, the improvement rate
$\rho$ lies in $[0, 1]$. -/
theorem improvementRate_mem_Icc {W : ℕ} (hW : 0 < W) (improved : Fin W → ℝ)
    (h0 : ∀ t, 0 ≤ improved t) (h1 : ∀ t, improved t ≤ 1) :
    improvementRate improved ∈ Set.Icc (0 : ℝ) 1 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ h0 t) hWpos.le, ?_⟩
  rw [improvementRate, div_le_one hWpos]
  calc
    (∑ t : Fin W, improved t) ≤ ∑ _t : Fin W, (1 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ h1 t
    _ = (W : ℝ) := by simp

/-- Hyperparameter bounds configuration for `VPSPolicy.decide`
(Appendix A.2, Algorithm 5 and Appendix B, Table 2). -/
@[ext]
structure PolicyBounds where
  /-- Lower bound $r_{\mathrm{lo}}$ on perturbation rank. -/
  r_lo : ℕ
  /-- Upper bound $r_{\mathrm{hi}}$ on perturbation rank. -/
  r_hi : ℕ
  /-- Lower bound $\gamma_{\mathrm{lo}}$ on perturbation scale. -/
  γ_lo : ℝ
  /-- Upper bound $\gamma_{\mathrm{hi}}$ on perturbation scale. -/
  γ_hi : ℝ
  /-- Lower bound $k_{\mathrm{lo}}$ on top-$k$ feature count. -/
  k_lo : ℕ
  /-- Upper bound $k_{\mathrm{hi}}$ on top-$k$ feature count. -/
  k_hi : ℕ

/-- Output decision record `LayerPolicy(r, \gamma, k, \sigma)` returned by `VPSPolicy.decide`
(Appendix A.2, Algorithm 5 Line 11). -/
@[ext]
structure LayerPolicy where
  /-- Effective scale factor $\sigma$. -/
  σ : ℝ
  /-- Scheduled perturbation rank $r$. -/
  r : ℤ
  /-- Scheduled perturbation scaling coefficient $\gamma$. -/
  γ : ℝ
  /-- Scheduled top-$k$ selection count $k$. -/
  k : ℤ

/-- **Appendix A.2, Algorithm 5 (`VPSPolicy.decide(h)`)**: Computes the batch energy $E$, applies
the saturating nonlinearity $\sigma = 1 - e^{-E}$, incorporates optional token entropy
$\mathcal{H}$, and interpolates $(r, \gamma, k)$. -/
def vpsPolicyDecide {N d : ℕ} (h : Matrix (Fin N) (Fin d) ℝ)
    (bounds : PolicyBounds) (tokenEnt : Option ℝ) : LayerPolicy :=
  let E := batchEnergy h
  let σ₀ := energyScale E
  let σ := match tokenEnt with
    | some H => entropyAdjustedScale σ₀ H
    | none => σ₀
  { σ := σ
    r := adaptiveIntParam bounds.r_lo bounds.r_hi σ
    γ := adaptiveGamma bounds.γ_lo bounds.γ_hi σ
    k := adaptiveIntParam bounds.k_lo bounds.k_hi σ }

lemma vpsPolicyDecide_def {N d : ℕ} (h : Matrix (Fin N) (Fin d) ℝ)
    (bounds : PolicyBounds) (tokenEnt : Option ℝ) :
    vpsPolicyDecide h bounds tokenEnt =
      let σ₀ := energyScale (batchEnergy h)
      let σ := match tokenEnt with
        | some H => entropyAdjustedScale σ₀ H
        | none => σ₀
      { σ := σ
        r := adaptiveIntParam bounds.r_lo bounds.r_hi σ
        γ := adaptiveGamma bounds.γ_lo bounds.γ_hi σ
        k := adaptiveIntParam bounds.k_lo bounds.k_hi σ } := rfl

/-- The scale factor $\sigma$ decided by `vpsPolicyDecide` always lies in $[0, 1]$, and all
scheduled hyperparameters $(r, \gamma, k)$ lie within their configured bounds. -/
theorem vpsPolicyDecide_within_bounds {N d : ℕ} (h : Matrix (Fin N) (Fin d) ℝ)
    (bounds : PolicyBounds) (tokenEnt : Option ℝ)
    (hr : bounds.r_lo ≤ bounds.r_hi) (hγ : bounds.γ_lo ≤ bounds.γ_hi)
    (hk : bounds.k_lo ≤ bounds.k_hi) :
    (vpsPolicyDecide h bounds tokenEnt).σ ∈ Set.Icc (0 : ℝ) 1 ∧
      (vpsPolicyDecide h bounds tokenEnt).r ∈ Set.Icc (bounds.r_lo : ℤ) (bounds.r_hi : ℤ) ∧
      (vpsPolicyDecide h bounds tokenEnt).γ ∈ Set.Icc bounds.γ_lo bounds.γ_hi ∧
      (vpsPolicyDecide h bounds tokenEnt).k ∈ Set.Icc (bounds.k_lo : ℤ) (bounds.k_hi : ℤ) := by
  have hE : 0 ≤ batchEnergy h := batchEnergy_nonneg h
  have hσ₀ : energyScale (batchEnergy h) ∈ Set.Ico (0 : ℝ) 1 := energyScale_mem_Ico hE
  have hσ : (vpsPolicyDecide h bounds tokenEnt).σ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [vpsPolicyDecide]
    cases tokenEnt with
    | none => exact ⟨hσ₀.1, hσ₀.2.le⟩
    | some H => exact entropyAdjustedScale_mem_Icc hσ₀.1 hσ₀.2.le H
  refine ⟨hσ, ?_, ?_, ?_⟩
  · exact adaptiveIntParam_mem_Icc hr hσ.1 hσ.2
  · exact adaptiveGamma_mem_Icc hγ hσ.1 hσ.2
  · exact adaptiveIntParam_mem_Icc hk hσ.1 hσ.2

end AdaptivePolicy

/-! ### 4. Multi-Objective Verification (Section 3.6, Definition 3.3, Equations 17–21) -/

section Verification

/-- **Definition 3.3 (Composite Verification Loss, Equation 17)**:
$\mathcal{L}(\hat{y}, y^*) = \sum_i w_i \cdot \ell_i(\hat{y}, y^*)$. -/
def compositeVerificationLoss {m : ℕ} (w : Fin m → ℝ) (losses : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, w i * losses i

lemma compositeVerificationLoss_def {m : ℕ} (w : Fin m → ℝ) (losses : Fin m → ℝ) :
    compositeVerificationLoss w losses = ∑ i : Fin m, w i * losses i := rfl

/-- When all objective weights $w_i \geq 0$ and component losses $\ell_i \geq 0$, the composite
verification loss is nonnegative. -/
theorem compositeVerificationLoss_nonneg {m : ℕ} {w losses : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hℓ : ∀ i, 0 ≤ losses i) :
    0 ≤ compositeVerificationLoss w losses :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hℓ i)

/-- When all objective weights $w_i > 0$ and component losses $\ell_i \geq 0$, the composite
verification loss vanishes if and only if every component loss vanishes. -/
theorem compositeVerificationLoss_eq_zero_iff {m : ℕ} {w losses : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hℓ : ∀ i, 0 ≤ losses i) :
    compositeVerificationLoss w losses = 0 ↔ ∀ i, losses i = 0 := by
  rw [compositeVerificationLoss,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw i).le (hℓ i))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).resolve_left (hw i).ne'

/-- **Equation (18) — Numeric Loss**:
$\ell_{\mathrm{num}}(\hat{y}, y^*) = (\mathrm{extract}(\hat{y}) - \mathrm{extract}(y^*))^2$. -/
def numericLoss {Y : Type*} (extract : Y → ℝ) (yHat yStar : Y) : ℝ :=
  (extract yHat - extract yStar) ^ 2

lemma numericLoss_def {Y : Type*} (extract : Y → ℝ) (yHat yStar : Y) :
    numericLoss extract yHat yStar = (extract yHat - extract yStar) ^ 2 := rfl

@[simp]
theorem numericLoss_nonneg {Y : Type*} (extract : Y → ℝ) (yHat yStar : Y) :
    0 ≤ numericLoss extract yHat yStar :=
  sq_nonneg _

@[simp]
theorem numericLoss_eq_zero_iff {Y : Type*} (extract : Y → ℝ) (yHat yStar : Y) :
    numericLoss extract yHat yStar = 0 ↔ extract yHat = extract yStar := by
  rw [numericLoss, sq_eq_zero_iff, sub_eq_zero]

/-- **Equation (19) — Unit Consistency Loss**:
$\ell_{\mathrm{unit}}(\hat{y}, y^*) = \mathbf{1}[\mathrm{dim}(\hat{y}) \neq \mathrm{dim}(y^*)]$. -/
def unitConsistencyLoss {Y D : Type*} [DecidableEq D] (dim : Y → D) (yHat yStar : Y) : ℝ :=
  if dim yHat ≠ dim yStar then 1 else 0

lemma unitConsistencyLoss_def {Y D : Type*} [DecidableEq D] (dim : Y → D) (yHat yStar : Y) :
    unitConsistencyLoss dim yHat yStar = if dim yHat ≠ dim yStar then 1 else 0 := rfl

@[simp]
theorem unitConsistencyLoss_nonneg {Y D : Type*} [DecidableEq D] (dim : Y → D) (yHat yStar : Y) :
    0 ≤ unitConsistencyLoss dim yHat yStar := by
  rw [unitConsistencyLoss]
  split_ifs <;> norm_num

@[simp]
theorem unitConsistencyLoss_eq_zero_iff {Y D : Type*} [DecidableEq D]
    (dim : Y → D) (yHat yStar : Y) :
    unitConsistencyLoss dim yHat yStar = 0 ↔ dim yHat = dim yStar := by
  rw [unitConsistencyLoss]
  split_ifs with h <;> simp_all

/-- **Equation (20) — Algebraic Form Loss**:
$\ell_{\mathrm{alg}}(\hat{y}, y^*) =
\mathbf{1}[\mathrm{simplify}(\hat{y} - y^*) \neq 0]$. -/
def algebraicFormLoss {Y E : Type*} [Sub Y] [Zero E] [DecidableEq E]
    (simplify : Y → E) (yHat yStar : Y) : ℝ :=
  if simplify (yHat - yStar) ≠ 0 then 1 else 0

lemma algebraicFormLoss_def {Y E : Type*} [Sub Y] [Zero E] [DecidableEq E]
    (simplify : Y → E) (yHat yStar : Y) :
    algebraicFormLoss simplify yHat yStar = if simplify (yHat - yStar) ≠ 0 then 1 else 0 := rfl

@[simp]
theorem algebraicFormLoss_nonneg {Y E : Type*} [Sub Y] [Zero E] [DecidableEq E]
    (simplify : Y → E) (yHat yStar : Y) :
    0 ≤ algebraicFormLoss simplify yHat yStar := by
  rw [algebraicFormLoss]
  split_ifs <;> norm_num

@[simp]
theorem algebraicFormLoss_eq_zero_iff {Y E : Type*} [Sub Y] [Zero E] [DecidableEq E]
    (simplify : Y → E) (yHat yStar : Y) :
    algebraicFormLoss simplify yHat yStar = 0 ↔ simplify (yHat - yStar) = 0 := by
  rw [algebraicFormLoss]
  split_ifs with h <;> simp_all

/-- Sample mean $\bar{y} = \frac{1}{n} \sum_{i=1}^n \hat{y}_i$ of $n$ sampled responses
(Section 3.6, Equation 21). -/
def sampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, y i) / (n : ℝ)

lemma sampleMean_def {n : ℕ} (y : Fin n → ℝ) :
    sampleMean y = (∑ i : Fin n, y i) / (n : ℝ) := rfl

/-- **Equation (21) — Self-Consistency Loss**:
$\ell_{\mathrm{sc}} = \frac{1}{n} \sum_{i=1}^n (\hat{y}_i - \bar{y})^2 / (\bar{y}^2 + \epsilon)$. -/
def selfConsistencyLoss {n : ℕ} (y : Fin n → ℝ) (ε : ℝ) : ℝ :=
  ((∑ i : Fin n, (y i - sampleMean y) ^ 2) / (n : ℝ)) / ((sampleMean y) ^ 2 + ε)

lemma selfConsistencyLoss_def {n : ℕ} (y : Fin n → ℝ) (ε : ℝ) :
    selfConsistencyLoss y ε =
      ((∑ i : Fin n, (y i - sampleMean y) ^ 2) / (n : ℝ)) / ((sampleMean y) ^ 2 + ε) := rfl

/-- For $\epsilon > 0$, the denominator $\bar{y}^2 + \epsilon$ of `selfConsistencyLoss` is strictly
positive. -/
theorem sampleMean_sq_add_pos {n : ℕ} (y : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < (sampleMean y) ^ 2 + ε :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hε

/-- For $\epsilon > 0$, the self-consistency loss is nonnegative. -/
theorem selfConsistencyLoss_nonneg {n : ℕ} (y : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ selfConsistencyLoss y ε := by
  rw [selfConsistencyLoss]
  exact div_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg n))
    (sampleMean_sq_add_pos y hε).le

/-- For $n > 0$ and $\epsilon > 0$, the self-consistency loss vanishes if and only if all sampled
responses equal the sample mean $\bar{y}$. -/
theorem selfConsistencyLoss_eq_zero_iff {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    selfConsistencyLoss y ε = 0 ↔ ∀ i : Fin n, y i = sampleMean y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (sampleMean y) ^ 2 + ε ≠ 0 := (sampleMean_sq_add_pos y hε).ne'
  rw [selfConsistencyLoss, div_eq_zero_iff, or_iff_left hden,
    div_eq_zero_iff, or_iff_left hn',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end Verification

/-! ### 5. Iterative Refinement Loop (Section 3.7, Algorithm 3) -/

section IterativeRefinement

/-- State of the iterative refinement loop after step $t$ (Section 3.7, Algorithm 3). -/
@[ext]
structure RefinementState (Y : Type*) where
  /-- Current generated prediction $\hat{y}_t$. -/
  prediction : Y
  /-- Verification loss $\mathcal{L}_{\mathrm{prev}} = \mathcal{L}_t$ of the current prediction. -/
  prevLoss : ℝ
  /-- Whether the most recent iteration strictly reduced the verification loss
  ($\mathcal{L}_t < \mathcal{L}_{t-1}$, Algorithm 3 Line 13). -/
  improved : Bool

/-- Single refinement step of Algorithm 3 (Lines 7–15): given current state, token entropy
$\mathcal{H}_t$, a generation function conditioned on entropy and improvement history, and a
verifier $\mathrm{Verify}(\cdot, y^*)$, produces the updated state. -/
def refinementStep {Y : Type*} (generate : ℝ → Bool → Y) (verify : Y → Y → ℝ)
    (yStar : Y) (st : RefinementState Y) (H_t : ℝ) : RefinementState Y :=
  let yHat := generate H_t st.improved
  let L_t := verify yHat yStar
  let imp := decide (L_t < st.prevLoss)
  { prediction := yHat
    prevLoss := L_t
    improved := imp }

lemma refinementStep_def {Y : Type*} (generate : ℝ → Bool → Y) (verify : Y → Y → ℝ)
    (yStar : Y) (st : RefinementState Y) (H_t : ℝ) :
    refinementStep generate verify yStar st H_t =
      let yHat := generate H_t st.improved
      let L_t := verify yHat yStar
      { prediction := yHat
        prevLoss := L_t
        improved := decide (L_t < st.prevLoss) } := rfl

/-- The `improved` flag of `refinementStep` is `true` if and only if the new verification loss
is strictly smaller than the previous verification loss (Algorithm 3 Line 13). -/
@[simp]
theorem refinementStep_improved_iff {Y : Type*} (generate : ℝ → Bool → Y)
    (verify : Y → Y → ℝ) (yStar : Y) (st : RefinementState Y) (H_t : ℝ) :
    (refinementStep generate verify yStar st H_t).improved = true ↔
      (refinementStep generate verify yStar st H_t).prevLoss < st.prevLoss := by
  simp [refinementStep]

/-- **Section 3.7, Algorithm 3 (`\label{alg:vps_iter}` — VPS Inference with Iterative Refinement)**:
Returns the baseline generation $\hat{y}_0$ when ground truth $y^*$ is absent (`none`) or
$T < 2$ (Lines 3–5), and otherwise executes $T - 1$ verification-guided refinement iterations
(Lines 6–16). -/
def vpsIterativeRefinement {Y : Type*} (yHat0 : Y) (yStar : Option Y) (T : ℕ)
    (initialLoss : ℝ) (generate : ℝ → Bool → Y) (verify : Y → Y → ℝ)
    (entropies : List ℝ) : Y :=
  match yStar with
  | none => yHat0
  | some yTarget =>
      if T < 2 then
        yHat0
      else
        let initState : RefinementState Y :=
          { prediction := yHat0, prevLoss := initialLoss, improved := false }
        let finalState :=
          (entropies.take (T - 1)).foldl (refinementStep generate verify yTarget) initState
        finalState.prediction

/-- **Algorithm 3 Early-Exit Property (No Ground Truth)**: When $y^* = \emptyset$ (`none`),
`vpsIterativeRefinement` immediately returns the baseline prediction $\hat{y}_0$. -/
@[simp]
theorem vpsIterativeRefinement_none {Y : Type*} (yHat0 : Y) (T : ℕ)
    (initialLoss : ℝ) (generate : ℝ → Bool → Y) (verify : Y → Y → ℝ)
    (entropies : List ℝ) :
    vpsIterativeRefinement yHat0 none T initialLoss generate verify entropies = yHat0 := rfl

/-- **Algorithm 3 Early-Exit Property ($T < 2$)**: When the iteration budget satisfies $T < 2$,
`vpsIterativeRefinement` immediately returns the baseline prediction $\hat{y}_0$. -/
@[simp]
theorem vpsIterativeRefinement_of_lt_two {Y : Type*} (yHat0 : Y) (yStar : Option Y)
    {T : ℕ} (hT : T < 2) (initialLoss : ℝ) (generate : ℝ → Bool → Y)
    (verify : Y → Y → ℝ) (entropies : List ℝ) :
    vpsIterativeRefinement yHat0 yStar T initialLoss generate verify entropies = yHat0 := by
  cases yStar with
  | none => rfl
  | some yTarget => simp [vpsIterativeRefinement, hT]

end IterativeRefinement

end

end Papers.arxiv_2602_19169
