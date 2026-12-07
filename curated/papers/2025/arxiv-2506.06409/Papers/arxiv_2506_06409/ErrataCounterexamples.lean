module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06409.BinaryWater
public import Papers.arxiv_2506_06409.Defs
public import Papers.arxiv_2506_06409.SimplexWater
public import Papers.arxiv_2506_06409.SpikeReduction
public import TauCeti.Probability.Quantile

/-!
# Counterexamples for Source Discrepancies in `arXiv:2506.06409v1`

This module provides compiling, `sorry`-free counterexamples on canonical carriers (`Fin`, `ZMod 2`,
`PMF`, `TauCeti.TransportMatrix`, `MeasureTheory.Measure`, `ProbabilityTheory.cdf`, and
`MeasureTheory.Measure.quantile`) witnessing five discrepancies in the verbatim compiled statements
of Tsur et al., `arXiv:2506.06409v1`, documented in `README.md#formalization-notes`.

## Main declarations

- `prop1_counterexample_lt`: for $(m, k, \lambda) = (2, 3, 1/2)$,
  $D_{\mathrm{gap}}(2, 3, 1/2, \mathcal{F}_{\mathsf{bin}}) = 1/3$, whereas the verbatim Hamming
  formula of Proposition 1 (`equivalent`, `neurips_2025.tex:950-957`) evaluates to $1/2 > 1/3$.
- `thm1_and_prop1_counterexample_gt`: for $(m, k, \lambda) = (3, 3, 3/4)$ with the $3 \times 3$
  identity score `idScore3`, $D_{\mathrm{gap}}(3, 3, 3/4, \mathcal{F}_{\mathsf{bin}}) = 1/4$,
  strictly exceeding both the verbatim Theorem 1 bound $3/16$ (`eq:ub_binary`,
  `neurips_2025.tex:976-981`) and the verbatim Proposition 1 maximum $1/6$.
- `thm2_simplexWater_strictly_suboptimal`, `thm2_simplexWater_r2_half`: for every $r \ge 1$ and
  every $\lambda \in [1/2, 1)$, the raw binary Simplex score `simplexCodeScore r` falls strictly
  below the Plotkin bound of Theorem 2 (`ach`, `neurips_2025.tex:1010-1020`), with explicit
  witness $1/6 < 1/3$ at $r = 2, \lambda = 1/2$.
- `appendix_edge_case1_nonzero`, `appendix_edge_case2_nonzero`: for $(m, k, \lambda) = (2, 3, 1/2)$,
  the explicit score `edgeCase1Score` satisfies $m_+^{0,1} = 2 > k \lambda = 3/2$ (Case 1,
  `appendix.tex:328-343`) and, for the reversed pair $(1, 0)$, satisfies
  $m_+^{1,0} = 1 \le 3/2$ with $m_+^{1,0} + m_-^{1,0} = 3 = k$ (Case 2, `appendix.tex:345-358`),
  yet has detection gap $1/3 \neq 0$ in both cases, disproving the zero-gap conclusions of
  Appendix B.1.1 Cases 1 and 2.
- `tail_order_iff_quantile_order`, `appendix_tail_order_sign_counterexample`,
  `appendix_tail_order_sign_eventually_counterexample`: refutes the reversed survival-function
  inequality $1 - F_2(x) \le 1 - F_1(x)$ in `appendix.tex:895` both pointwise (via
  `Measure.dirac 0` and `Measure.dirac 1` at $x = 1/2$) and asymptotically for all large $x$
  (via `Measure.dirac 0` and a geometric-tail discrete probability measure on $\mathbb{N}_{>0}$).

## Source correspondence

- `neurips_2025.tex` Section 3: Proposition 1 (`prop:simplified_HD`), Theorem 1
  (`thm:converse_upperbound_binary`), Theorem 2 (`ach`).
- `appendix.tex` Section B.1.1 (`edge_case`, lines 328–358) and Section B.5 (line 895).
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory TauCeti

/-! ### Counterexample 1: Proposition 1 strict inequality ($m = 2, k = 3, \lambda = 1/2$) -/

section Prop1Counterexample

private def balancedScore23 : Fin 2 → Fin 3 → Bool :=
  fun i s ↦ decide (i.1 = s.1)

private def constantScore23 : Fin 2 → Fin 3 → Bool :=
  fun i _ ↦ decide (i = 0)

/-- Counterexample to Proposition 1 (`prop:simplified_HD`, `neurips_2025.tex:950-957`) at
$m = 2, k = 3, \lambda = 1/2$: the true minimax binary detection gap is $1/3$, whereas the
verbatim Hamming expression attains $1/2 > 1/3$. -/
theorem prop1_counterexample_lt :
    maxBinaryDetectionGap (Fin 2) (Fin 3) (1 / 2) = 1 / 3 ∧
      ∃ f : Fin 2 → Fin 3 → Bool,
        ∀ i j : Fin 2, i ≠ j →
          (1 - (1 / 2 : ℝ)) * hammingDist (f i) (f j) / 3 = 1 / 2 := by
  refine ⟨?_, constantScore23, ?_⟩
  · apply le_antisymm
    · rw [maxBinaryDetectionGap_le_iff]
      intro f
      have hle := worstCaseDetectionGap_binary_le f (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by decide : (0 : Fin 2) ≠ 1)
      have hsum := posDiffCount_add_negDiffCount_le_card f 0 1
      rw [Fintype.card_fin] at hle hsum
      set mP := posDiffCount f 0 1
      set mN := negDiffCount f 0 1
      refine hle.trans ?_
      rw [binaryPairGap_def]
      by_cases h2 : mP + mN ≤ 2
      · refine (min_le_left _ _).trans ?_
        have h2R : (mP : ℝ) + mN ≤ 2 := by exact_mod_cast h2
        linarith
      · by_cases hmP : 2 ≤ mP
        · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
          have hdiff : (1 : ℝ) ≤ (mP : ℝ) - mN := by
            have : mN + 1 ≤ mP := by omega
            have hR : (mN : ℝ) + 1 ≤ mP := by exact_mod_cast this
            linarith
          linarith
        · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
          have hdiff : (1 : ℝ) ≤ (mN : ℝ) - mP := by
            have : mP + 1 ≤ mN := by omega
            have hR : (mP : ℝ) + 1 ≤ mN := by exact_mod_cast this
            linarith
          linarith
    · refine le_trans ?_ (worstCaseDetectionGap_le_maxBinaryDetectionGap balancedScore23 (1 / 2))
      rw [le_worstCaseDetectionGap_binary_iff balancedScore23 (by norm_num) (by norm_num)]
      intro i j hij
      have hPN : posDiffCount balancedScore23 i j = 1 ∧
          negDiffCount balancedScore23 i j = 1 := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      rw [hPN.1, hPN.2, Fintype.card_fin, binaryPairGap_def]
      norm_num
  · intro i j hij
    have hd : hammingDist (constantScore23 i) (constantScore23 j) = 3 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rw [hd]
    norm_num

end Prop1Counterexample

/-! ### Counterexample 2: Theorem 1 and Proposition 1 ($m = 3, k = 3, \lambda = 3/4$) -/

section Thm1Counterexample

/-- The $3 \times 3$ identity binary score function `fun i s ↦ decide (i = s)`. -/
def idScore3 : Fin 3 → Fin 3 → Bool :=
  fun i s ↦ decide (i = s)

lemma idScore3_def : idScore3 = fun i s : Fin 3 ↦ decide (i = s) := rfl

/-- Counterexample to verbatim Theorem 1 (`eq:ub_binary`, `neurips_2025.tex:976-981`) for
$\lambda = 3/4 > 1/2$ and to Proposition 1 (`equivalent`) in the opposite direction:
with `idScore3` on $m = 3, k = 3$, the minimax gap is at least $1/4$ (in fact equal to $1/4$),
strictly exceeding both the Theorem 1 bound $3/16$ and the Proposition 1 maximum $1/6$. -/
theorem thm1_and_prop1_counterexample_gt :
    (1 / 4 : ℝ) ≤ maxBinaryDetectionGap (Fin 3) (Fin 3) (3 / 4) ∧
      (3 : ℝ) * (1 - 3 / 4) / (2 * (3 - 1)) = 3 / 16 ∧
      (3 / 16 : ℝ) < 1 / 4 ∧
      (∀ g : Fin 3 → Fin 3 → Bool, ∃ i j : Fin 3, i ≠ j ∧
        (1 - (3 / 4 : ℝ)) * hammingDist (g i) (g j) / 3 ≤ 1 / 6) ∧
      (1 / 6 : ℝ) < 1 / 4 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num⟩
  · refine le_trans ?_ (worstCaseDetectionGap_le_maxBinaryDetectionGap idScore3 (3 / 4))
    rw [le_worstCaseDetectionGap_binary_iff idScore3 (by norm_num) (by norm_num)]
    intro i j hij
    have hPN : posDiffCount idScore3 i j = 1 ∧ negDiffCount idScore3 i j = 1 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rw [hPN.1, hPN.2, Fintype.card_fin, binaryPairGap_def]
    norm_num
  · intro g
    obtain ⟨i, j, hij, hplot⟩ := exists_pair_hammingDist_le_plotkin g
    rw [Fintype.card_fin] at hplot
    have hd_le : hammingDist (g i) (g j) ≤ 2 := by
      have hdR : (hammingDist (g i) (g j) : ℝ) < 3 := by linarith
      have hdN : hammingDist (g i) (g j) < 3 := by exact_mod_cast hdR
      omega
    have hdR2 : (hammingDist (g i) (g j) : ℝ) ≤ 2 := by exact_mod_cast hd_le
    refine ⟨i, j, hij, ?_⟩
    linarith

end Thm1Counterexample

/-! ### Counterexample 3: Raw `SimplexWater` strict suboptimality (Theorem 2) -/

section Thm2Counterexample

/-- For every $r \ge 1$ and $\lambda \in [1/2, 1)$, the raw binary Simplex score
`simplexCodeScore r` has worst-case detection gap strictly below the verbatim Theorem 2 target
$\frac{2^r (1 - \lambda)}{2(2^r - 1)}$ (`neurips_2025.tex:1010-1020`, `appendix.tex:384-398`). -/
theorem thm2_simplexWater_strictly_suboptimal (r : ℕ) [NeZero r] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam < 1) :
    worstCaseDetectionGap (boolScore (simplexCodeScore r)) lam <
      (2 ^ r : ℝ) * (1 - lam) / (2 * ((2 ^ r : ℝ) - 1)) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h2r_ge2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
    have : 2 ≤ 2 ^ r := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    exact_mod_cast this
  rw [worstCaseDetectionGap_simplexCodeScore r hlo hhi.le]
  refine div_lt_div_of_pos_right ?_ (by linarith)
  nlinarith

/-- Concrete witness at $r = 2, \lambda = 1/2$: raw `simplexCodeScore 2` achieves detection gap
$1/6 < 1/3$, whereas `balancedSimplexScore 2` achieves the optimal bound $1/3$. -/
theorem thm2_simplexWater_r2_half :
    worstCaseDetectionGap (boolScore (simplexCodeScore 2)) (1 / 2) = 1 / 6 ∧
      (1 / 6 : ℝ) < 1 / 3 ∧
      (2 ^ 2 : ℝ) * (1 - 1 / 2) / (2 * ((2 ^ 2 : ℝ) - 1)) = 1 / 3 := by
  rw [worstCaseDetectionGap_simplexCodeScore 2 (by norm_num) (by norm_num)]
  norm_num

end Thm2Counterexample

/-! ### Counterexample 4: Appendix B.1.1 Case 1 non-zero detection gap -/

section EdgeCase1Counterexample

/-- Binary score on `Fin 2 × Fin 3` with `f 0 = (true, true, false)` and
`f 1 = (false, false, true)`. -/
def edgeCase1Score : Fin 2 → Fin 3 → Bool :=
  fun i s ↦ if i = 0 then decide (s.1 < 2) else decide (s.1 = 2)

lemma edgeCase1Score_def :
    edgeCase1Score = fun i : Fin 2 ↦ fun s : Fin 3 ↦
      if i = 0 then decide (s.1 < 2) else decide (s.1 = 2) := rfl

/-- Counterexample to Appendix B.1.1 Case 1 (`appendix.tex:328-343`): `edgeCase1Score` satisfies
$m_+^{0,1} = 2 > k \lambda = 3/2$ at $(m, k, \lambda) = (2, 3, 1/2)$, yet its detection gap at
$p^{1/2}_{0,1}$ is $1/3 \neq 0$. -/
theorem appendix_edge_case1_nonzero :
    posDiffCount edgeCase1Score 0 1 = 2 ∧
      (Fintype.card (Fin 3) : ℝ) * (1 / 2) < posDiffCount edgeCase1Score 0 1 ∧
      detectionGapAt (boolScore edgeCase1Score)
        (spikeDist (0 : Fin 2) 1 (by decide) (1 / 2) (by norm_num) (by norm_num)) = 1 / 3 ∧
      (1 / 3 : ℝ) ≠ 0 := by
  have hP : posDiffCount edgeCase1Score 0 1 = 2 := by decide
  have hN : negDiffCount edgeCase1Score 0 1 = 1 := by decide
  refine ⟨hP, ?_, ?_, by norm_num⟩
  · rw [hP, Fintype.card_fin]
    norm_num
  · rw [detectionGapAt_spike_binary edgeCase1Score (by decide) (by norm_num) (by norm_num),
      hP, hN, Fintype.card_fin, binaryPairGap_def]
    norm_num

/-- Counterexample to Appendix B.1.1 Case 2 (`appendix.tex:345-358`): for the reversed pair
$(1, 0)$ of `edgeCase1Score` at $(m, k, \lambda) = (2, 3, 1/2)$, we have
$m_+^{1,0} = 1 \le 3/2 = k \lambda$ and $m_+^{1,0} + m_-^{1,0} = 3 = k$, yet the detection gap at
$p^{1/2}_{1,0}$ is $1/3 \neq 0$. -/
theorem appendix_edge_case2_nonzero :
    posDiffCount edgeCase1Score 1 0 = 1 ∧
      (posDiffCount edgeCase1Score 1 0 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) * (1 / 2) ∧
      posDiffCount edgeCase1Score 1 0 + negDiffCount edgeCase1Score 1 0 = Fintype.card (Fin 3) ∧
      detectionGapAt (boolScore edgeCase1Score)
        (spikeDist (1 : Fin 2) 0 (by decide) (1 / 2) (by norm_num) (by norm_num)) = 1 / 3 ∧
      (1 / 3 : ℝ) ≠ 0 := by
  have hP : posDiffCount edgeCase1Score 1 0 = 1 := by decide
  have hN : negDiffCount edgeCase1Score 1 0 = 2 := by decide
  refine ⟨hP, ?_, ?_, ?_, by norm_num⟩
  · rw [hP, Fintype.card_fin]
    norm_num
  · rw [hP, hN, Fintype.card_fin]
  · rw [detectionGapAt_spike_binary edgeCase1Score (by decide) (by norm_num) (by norm_num),
      hP, hN, Fintype.card_fin, binaryPairGap_def]
    norm_num

end EdgeCase1Counterexample

/-! ### Counterexample 5: Reversed survival-tail inequality in `appendix.tex:895` -/

section TailOrderCounterexample

private lemma cdf_dirac_apply (a x : ℝ) :
    cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def]
  by_cases h : a ≤ x <;> simp [Measure.dirac_apply' _ measurableSet_Iic, h]

/-- Repaired survival-tail vs. quantile-order equivalence: pointwise quantile domination
$Q_\mu(u) \le Q_\nu(u)$ on $(0, 1)$ is equivalent to $1 - F_\mu(x) \le 1 - F_\nu(x)$ (not the
reversed inequality $1 - F_\nu(x) \le 1 - F_\mu(x)$ printed in `appendix.tex:895`). -/
theorem tail_order_iff_quantile_order (μ ν : Measure ℝ) :
    (∀ x : ℝ, 1 - cdf μ x ≤ 1 - cdf ν x) ↔
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ≤ ν.quantile u := by
  have hiff : (∀ x : ℝ, 1 - cdf μ x ≤ 1 - cdf ν x) ↔ ∀ x : ℝ, cdf ν x ≤ cdf μ x :=
    forall_congr' fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, Measure.cdf_le_iff_quantile_le]
  exact ⟨fun h u hu ↦ h u hu.1 hu.2, fun h u h0 h1 ↦ h u ⟨h0, h1⟩⟩

/-- Pointwise counterexample to the reversed survival-tail inequality in `appendix.tex:895`:
`Measure.dirac 1` dominates `Measure.dirac 0` at every quantile $u \in (0, 1)$, yet at $x = 1/2$
we have $1 - F_1(1/2) = 0 < 1 = 1 - F_2(1/2)$. -/
theorem appendix_tail_order_sign_counterexample :
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (Measure.dirac (0 : ℝ)).quantile u ≤ (Measure.dirac (1 : ℝ)).quantile u) ∧
      1 - cdf (Measure.dirac (0 : ℝ)) (1 / 2) = 0 ∧
      1 - cdf (Measure.dirac (1 : ℝ)) (1 / 2) = 1 ∧
      1 - cdf (Measure.dirac (0 : ℝ)) (1 / 2) < 1 - cdf (Measure.dirac (1 : ℝ)) (1 / 2) := by
  have hcdf : ∀ x : ℝ, cdf (Measure.dirac (1 : ℝ)) x ≤ cdf (Measure.dirac (0 : ℝ)) x := by
    intro x
    rw [cdf_dirac_apply, cdf_dirac_apply]
    split_ifs <;> linarith
  have hquant : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (Measure.dirac (0 : ℝ)).quantile u ≤ (Measure.dirac (1 : ℝ)).quantile u := by
    intro u hu
    exact (Measure.cdf_le_iff_quantile_le (Measure.dirac 0) (Measure.dirac 1)).mp hcdf u hu.1 hu.2
  have h0 : 1 - cdf (Measure.dirac (0 : ℝ)) (1 / 2) = 0 := by
    rw [cdf_dirac_apply]; norm_num
  have h1 : 1 - cdf (Measure.dirac (1 : ℝ)) (1 / 2) = 1 := by
    rw [cdf_dirac_apply]; norm_num
  exact ⟨hquant, h0, h1, by linarith⟩

/-- Asymptotic counterexample to the reversed "for all large $x$" survival inequality in
`appendix.tex:895`: taking $F_1 = \delta_0$ and $F_2 = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{n+1}$,
we have $Q_{F_1}(u) \le Q_{F_2}(u)$ for all $u \in (0, 1)$ while $1 - F_2(x) > 0 = 1 - F_1(x)$
for every $x \ge 0$ (hence $\neg\, \forall^{\infty} x,\, 1 - F_2(x) \le 1 - F_1(x)$). -/
theorem appendix_tail_order_sign_eventually_counterexample :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Measure.dirac (0 : ℝ)).quantile u ≤ ν.quantile u) ∧
      (∀ x : ℝ, 0 ≤ x → 1 - cdf (Measure.dirac (0 : ℝ)) x < 1 - cdf ν x) ∧
      ¬ ∀ᶠ x : ℝ in atTop, 1 - cdf ν x ≤ 1 - cdf (Measure.dirac (0 : ℝ)) x := by
  let ν : Measure ℝ := Measure.sum fun n : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((n + 1 : ℕ) : ℝ)
  have hsum_one : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
    have hpow : ∀ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n :=
      fun n ↦ pow_succ' _ n
    simp_rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_one, hhalf, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      hsum_one]
  have hcdf_le : ∀ x : ℝ, cdf ν x ≤ cdf (Measure.dirac (0 : ℝ)) x := by
    intro x
    rw [cdf_dirac_apply]
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte]
      exact cdf_le_one ν x
    · simp only [hx, ↓reduceIte]
      have hzero : ν (Set.Iic x) = 0 := by
        simp only [ν, Measure.sum_apply _ measurableSet_Iic, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ measurableSet_Iic]
        refine tsum_eq_zero_iff.mpr fun n ↦ ?_
        have hnot : ((n + 1 : ℕ) : ℝ) ∉ Set.Iic x := by
          simp only [Set.mem_Iic, not_le]
          have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero]
  have hquant : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Measure.dirac (0 : ℝ)).quantile u ≤ ν.quantile u := by
    intro u hu
    exact (Measure.cdf_le_iff_quantile_le (Measure.dirac 0) ν).mp hcdf_le u hu.1 hu.2
  have hstrict : ∀ x : ℝ, 0 ≤ x → 1 - cdf (Measure.dirac (0 : ℝ)) x < 1 - cdf ν x := by
    intro x hx
    rw [cdf_dirac_apply]
    simp only [hx, ↓reduceIte, sub_self, sub_pos]
    rw [cdf_eq_real, measureReal_def]
    have hlt_one : ν (Set.Iic x) < 1 := by
      let N : ℕ := Nat.floor x + 1
      have hN_gt : x < ((N + 1 : ℕ) : ℝ) := by
        have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        have hcast : ((N + 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) + 2 := by
          simp [N]
          ring
        linarith
      have hcompl_pos : 0 < ν (Set.Iic x)ᶜ := by
        have hmem : ((N + 1 : ℕ) : ℝ) ∈ (Set.Iic x)ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
          exact hN_gt
        have hle_term : (2 : ℝ≥0∞)⁻¹ ^ (N + 1) ≤ ν (Set.Iic x)ᶜ := by
          simp only [ν, Measure.sum_apply _ measurableSet_Iic.compl]
          refine le_trans ?_ (le_tsum (f := fun n : ℕ ↦
            (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((n + 1 : ℕ) : ℝ)) (Set.Iic x)ᶜ) N)
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic.compl,
            Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        have hterm_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (N + 1) := ENNReal.pow_pos (by simp) _
        exact lt_of_lt_of_le hterm_pos hle_term
      have hadd : ν (Set.Iic x) + ν (Set.Iic x)ᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_Iic, measure_univ]
      by_contra hge
      push Not at hge
      have hle1 : ν (Set.Iic x) ≤ 1 := by
        calc ν (Set.Iic x) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have heq1 : ν (Set.Iic x) = 1 := le_antisymm hle1 hge
      rw [heq1] at hadd
      have hc0 : ν (Set.Iic x)ᶜ = 0 := by
        have h := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top ν _), ENNReal.toReal_one] at h
        have htr0 : (ν (Set.Iic x)ᶜ).toReal = 0 := by linarith
        exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right (measure_ne_top ν _)
      exact hcompl_pos.ne' hc0
    exact (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.one_ne_top).mpr hlt_one |>.trans_eq
      ENNReal.toReal_one
  refine ⟨ν, hprob, hquant, hstrict, ?_⟩
  intro hev
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  have hx := hstrict (max M 0) (le_max_right M 0)
  have hle := hM (max M 0) (le_max_left M 0)
  linarith

end TailOrderCounterexample

end Papers.arxiv_2506_06409
