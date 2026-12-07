module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00079.EmpiricalPredictiveness

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Safe Pruning Under Estimation Error (Theorem 3.3)

Formalizes Theorem 3.3 (`thm:safe-pruning`, Section 3.2 and Appendix A.3) together with explicit
non-vacuity witnesses for Definition 3.3 and Theorem 3.3 of Hai Huang, *"Directed Information
$\gamma$-covering: An Information-Theoretic Framework for Context Engineering"*
(`arXiv:2510.00079v1`):

- **Theorem 3.3 (`thm:safe-pruning`, `main.tex` L193–209 & Appendix A.3)**:
  pointwise bound `safe_pruning_pointwise`, high-probability bound `safe_pruning_high_prob`, and
  empirical pruning corollary `empirical_pruning_rule_high_prob`.
- **Non-vacuity witnesses**: `exists_nontrivial_consistency_and_safe_pruning`,
  `exists_nontrivial_safe_pruning_high_prob`, and
  `exists_nontrivial_empirical_pruning_rule_high_prob`.

## Main declarations

- `Papers.arxiv_2510_00079.safe_pruning_pointwise`,
  `Papers.arxiv_2510_00079.safe_pruning_high_prob`,
  `Papers.arxiv_2510_00079.empirical_pruning_rule_high_prob`,
  `Papers.arxiv_2510_00079.exists_nontrivial_consistency_and_safe_pruning`,
  `Papers.arxiv_2510_00079.exists_nontrivial_safe_pruning_high_prob`,
  `Papers.arxiv_2510_00079.exists_nontrivial_empirical_pruning_rule_high_prob`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

/-! ### 1. Theorem 3.3: Safe Pruning Under Estimation Error -/

section SafePruning

variable {Ω V₁ V₂ α : Type*} [MeasurableSpace Ω]
  [Fintype V₁] [Fintype V₂] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
  [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
  [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Deterministic safe pruning inequality (`main.tex` Appendix A.3 L594–599)**:
when the four estimation tolerances $\delta_i, \delta_j, \eta_j, \epsilon_{ij}$ hold,
$$\widehat{\mathrm{PMI}}(q; C_j) \le \widehat{\mathrm{PMI}}(q; C_i) + \hat{H}(C_j) -
\hat{w}_{i \to j} + (\delta_i + \delta_j + \eta_j + \epsilon_{ij}).$$ -/
theorem safe_pruning_pointwise {T₁ T₂ : ℕ} {Q : Ω → α}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    {pmiHatI pmiHatJ hHatJ wHatIJ δ_i δ_j η_j ε_ij : ℝ}
    (hδi : |pmiHatI - taskPMI Q C₁ P| ≤ δ_i)
    (hδj : |pmiHatJ - taskPMI Q C₂ P| ≤ δ_j)
    (hηj : |hHatJ - shannonEntropyRVReal C₂ P| ≤ η_j)
    (hεij : |wHatIJ - directedInfo C₁ C₂ P| ≤ ε_ij) :
    pmiHatJ ≤ pmiHatI + hHatJ - wHatIJ + (δ_i + δ_j + η_j + ε_ij) := by
  have hcoupl := taskPMI_le_add_shannonEntropy_sub_directedInfo hQ h₁ h₂
  linarith [(abs_le.mp hδi).1, (abs_le.mp hδj).2, (abs_le.mp hηj).1, (abs_le.mp hεij).2]

/-- **Theorem 3.3 (`thm:safe-pruning`, High-probability form, `main.tex` L193–209)**:
if the four simultaneous estimation bounds hold with probability at least $1 - \alpha$, then
$$\widehat{\mathrm{PMI}}(q; C_j) \le \widehat{\mathrm{PMI}}(q; C_i) + \hat{H}(C_j) -
\hat{w}_{i \to j} + (\delta_i + \delta_j + \eta_j + \epsilon_{ij})$$
holds with probability at least $1 - \alpha$. -/
theorem safe_pruning_high_prob {Ω_est : Type*} [MeasurableSpace Ω_est] {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    {pmiHatI pmiHatJ hHatJ wHatIJ : Ω_est → ℝ} {δ_i δ_j η_j ε_ij α_prob : ℝ}
    (hProb : 1 - α_prob ≤ P_est.real {ω' |
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij}) :
    1 - α_prob ≤ P_est.real {ω' |
      pmiHatJ ω' ≤ pmiHatI ω' + hHatJ ω' - wHatIJ ω' + (δ_i + δ_j + η_j + ε_ij)} := by
  refine hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ ?_))
  rcases hω' with ⟨hδi, hδj, hηj, hεij⟩
  exact safe_pruning_pointwise hQ h₁ h₂ hδi hδj hηj hεij

/-- **Empirical pruning rule under estimation error**:
if $\widehat{\mathrm{PMI}}(q; C_i) \le \tau$ and $\hat{w}_{i \to j} \ge \hat{H}(C_j) - \gamma$
simultaneously with the estimation bounds at probability $\ge 1 - \alpha$, then with probability
$\ge 1 - \alpha$, $\widehat{\mathrm{PMI}}(q; C_j) \le \tau + \gamma +
(\delta_i + \delta_j + \eta_j + \epsilon_{ij})$. -/
theorem empirical_pruning_rule_high_prob {Ω_est : Type*} [MeasurableSpace Ω_est] {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    {pmiHatI pmiHatJ hHatJ wHatIJ : Ω_est → ℝ} {τ γ δ_i δ_j η_j ε_ij α_prob : ℝ}
    (hProb : 1 - α_prob ≤ P_est.real {ω' |
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij ∧
      pmiHatI ω' ≤ τ ∧
      hHatJ ω' - γ ≤ wHatIJ ω'}) :
    1 - α_prob ≤ P_est.real {ω' |
      pmiHatJ ω' ≤ τ + γ + (δ_i + δ_j + η_j + ε_ij)} := by
  refine hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ ?_))
  rcases hω' with ⟨hδi, hδj, hηj, hεij, hτ, hγ⟩
  have hsp := safe_pruning_pointwise hQ h₁ h₂ hδi hδj hηj hεij
  calc
    pmiHatJ ω' ≤ pmiHatI ω' + hHatJ ω' - wHatIJ ω' + (δ_i + δ_j + η_j + ε_ij) := hsp
    _ ≤ τ + (wHatIJ ω' + γ) - wHatIJ ω' + (δ_i + δ_j + η_j + ε_ij) := by linarith [hτ, hγ]
    _ = τ + γ + (δ_i + δ_j + η_j + ε_ij) := by ring

end SafePruning

/-! ### 2. Non-Vacuity Witnesses -/

section NonVacuity

private lemma uniformFin4_three_fourths (S : Set (Fin 4))
    (h0 : (0 : Fin 4) ∈ S) (h1 : (1 : Fin 4) ∈ S) (h2 : (2 : Fin 4) ∈ S) :
    (3 / 4 : ℝ) ≤ ((PMF.uniformFintype (Fin 4)).toMeasure).real S := by
  let P_est := (PMF.uniformFintype (Fin 4)).toMeasure
  have hsub : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆ S := by
    intro ω hω
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hsing : ∀ ω : Fin 4, (P_est {ω}).toReal = (4 : ℝ)⁻¹ := fun ω ↦ by
    dsimp only [P_est]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), PMF.uniformFintype_apply]
    simp
  have hmass : P_est.real (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 3 / 4 := by
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P_est _]
    simp_rw [hsing]
    rw [Finset.sum_const, show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide, nsmul_eq_mul]
    norm_num
  exact hmass.symm.trans_le (measureReal_mono hsub (measure_ne_top P_est S))

/-- **Joint non-vacuity of empirical predictiveness and pointwise safe pruning**:
on the uniform `Bool` probability space with $Q = \mathrm{id}$, $C_1 = \mathrm{earlyBitChunk}$,
and $C_2 = \mathrm{delayedBitChunk}$, `empiricalPredictiveness_eq_avg_perTokenLogRatio`,
`avg_integral_refPerTokenLogRatio_eq_directedInfo_rate` (rate $\frac{1}{2}\log 2$), and
`safe_pruning_pointwise` hold jointly for perturbed empirical estimates
($\widehat{\mathrm{PMI}}_i = \mathrm{PMI}^\star_i + \frac{1}{8}$,
$\widehat{\mathrm{PMI}}_j = \mathrm{PMI}^\star_j + \frac{1}{8}$,
$\hat{H}_j = H^\star_j - \frac{1}{8}$, $\hat{w}_{i \to j} = \mathrm{DI}_{i \to j} + \frac{1}{8}$)
with nonzero empirical tolerances $\delta_i = \delta_j = \eta_j = \epsilon_{ij} = \frac{1}{4}$. -/
theorem exists_nontrivial_consistency_and_safe_pruning :
    let P := (PMF.uniformFintype Bool).toMeasure
    let pCond := refTokenCondProb delayedBitChunk P
    let pCondGiven := refTokenCondProbGiven earlyBitChunk delayedBitChunk P
    let pmiHatI := taskPMI (id : Bool → Bool) earlyBitChunk P + 1 / 8
    let pmiHatJ := taskPMI (id : Bool → Bool) delayedBitChunk P + 1 / 8
    let hHatJ := shannonEntropyRVReal delayedBitChunk P - 1 / 8
    let wHatIJ := directedInfo earlyBitChunk delayedBitChunk P + 1 / 8
    let δ_i : ℝ := 1 / 4
    let δ_j : ℝ := 1 / 4
    let η_j : ℝ := 1 / 4
    let ε_ij : ℝ := 1 / 4
    (∀ ω : Bool,
      empiricalPredictiveness pCond pCondGiven (earlyBitChunk ω) (delayedBitChunk ω) =
        (2 : ℝ)⁻¹ * ∑ t : Fin 2, refPerTokenLogRatio earlyBitChunk delayedBitChunk P t ω) ∧
    ((2 : ℝ)⁻¹ * ∑ t : Fin 2, ∫ ω, refPerTokenLogRatio earlyBitChunk delayedBitChunk P t ω ∂P =
      Real.log 2 / 2) ∧
    (0 < δ_i ∧ 0 < δ_j ∧ 0 < η_j ∧ 0 < ε_ij ∧
      pmiHatJ ≤ pmiHatI + hHatJ - wHatIJ + (δ_i + δ_j + η_j + ε_ij)) := by
  intro P pCond pCondGiven pmiHatI pmiHatJ hHatJ wHatIJ δ_i δ_j η_j ε_ij
  have hQ : AEMeasurable (id : Bool → Bool) P := aemeasurable_id
  have h1 : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable delayedBitChunk P := Measurable.of_discrete.aemeasurable
  refine ⟨fun ω ↦ empiricalPredictiveness_eq_avg_perTokenLogRatio pCond pCondGiven _ _, ?_, ?_⟩
  · have hrate := avg_integral_refPerTokenLogRatio_eq_directedInfo_rate h1 h2
    change (2 : ℝ)⁻¹ * ∑ t : Fin 2,
        ∫ ω, refPerTokenLogRatio earlyBitChunk delayedBitChunk P t ω ∂P =
      (2 : ℝ)⁻¹ * directedInfo earlyBitChunk delayedBitChunk P at hrate
    rw [hrate, directedInfo_earlyBitChunk_delayedBitChunk]
    ring
  · have hδi : |pmiHatI - taskPMI (id : Bool → Bool) earlyBitChunk P| ≤ δ_i := by
      dsimp only [pmiHatI, δ_i]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hδj : |pmiHatJ - taskPMI (id : Bool → Bool) delayedBitChunk P| ≤ δ_j := by
      dsimp only [pmiHatJ, δ_j]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hηj : |hHatJ - shannonEntropyRVReal delayedBitChunk P| ≤ η_j := by
      dsimp only [hHatJ, η_j]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hεij : |wHatIJ - directedInfo earlyBitChunk delayedBitChunk P| ≤ ε_ij := by
      dsimp only [wHatIJ, ε_ij]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨by dsimp only [δ_i]; norm_num, by dsimp only [δ_j]; norm_num,
      by dsimp only [η_j]; norm_num, by dsimp only [ε_ij]; norm_num,
      safe_pruning_pointwise hQ h1 h2 hδi hδj hηj hεij⟩

/-- **Non-trivial high-probability witness for Theorem 3.3 (`safe_pruning_high_prob`)**:
on `Ω = Bool` with `Q = id`, `C₁ = earlyBitChunk`, `C₂ = delayedBitChunk`
($\mathrm{DI}_{1 \to 2} = \log 2 > 0$) and estimator space `Ω_est = Fin 4` under uniform measure
with $\alpha = 1/4$ and positive tolerances $\delta_i = \delta_j = \eta_j = \epsilon_{ij} = 1/4$,
non-constant estimators stay within tolerance on `ω'.val < 3` (probability $3/4 = 1 - \alpha$)
and exceed tolerance at `ω' = 3`, witnessing `safe_pruning_high_prob`. -/
theorem exists_nontrivial_safe_pruning_high_prob :
    let P := (PMF.uniformFintype Bool).toMeasure
    let P_est := (PMF.uniformFintype (Fin 4)).toMeasure
    let Q : Bool → Bool := id
    let C₁ := earlyBitChunk
    let C₂ := delayedBitChunk
    let α_prob : ℝ := 1 / 4
    let δ_i : ℝ := 1 / 4
    let δ_j : ℝ := 1 / 4
    let η_j : ℝ := 1 / 4
    let ε_ij : ℝ := 1 / 4
    let pmiHatI : Fin 4 → ℝ := fun ω' ↦
      taskPMI Q C₁ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let pmiHatJ : Fin 4 → ℝ := fun ω' ↦
      taskPMI Q C₂ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let hHatJ : Fin 4 → ℝ := fun ω' ↦
      shannonEntropyRVReal C₂ P - if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let wHatIJ : Fin 4 → ℝ := fun ω' ↦
      directedInfo C₁ C₂ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    0 < directedInfo C₁ C₂ P ∧
    0 < α_prob ∧ α_prob < 1 ∧
    0 < δ_i ∧ 0 < δ_j ∧ 0 < η_j ∧ 0 < ε_ij ∧
    (pmiHatI 0 ≠ pmiHatI 3 ∧ pmiHatJ 0 ≠ pmiHatJ 3 ∧
      hHatJ 0 ≠ hHatJ 3 ∧ wHatIJ 0 ≠ wHatIJ 3) ∧
    (∀ ω' : Fin 4, ω'.val < 3 →
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij) ∧
    (δ_i < |pmiHatI 3 - taskPMI Q C₁ P| ∧
      δ_j < |pmiHatJ 3 - taskPMI Q C₂ P| ∧
      η_j < |hHatJ 3 - shannonEntropyRVReal C₂ P| ∧
      ε_ij < |wHatIJ 3 - directedInfo C₁ C₂ P|) ∧
    1 - α_prob ≤ P_est.real {ω' |
      pmiHatJ ω' ≤ pmiHatI ω' + hHatJ ω' - wHatIJ ω' + (δ_i + δ_j + η_j + ε_ij)} := by
  intro P P_est Q C₁ C₂ α_prob δ_i δ_j η_j ε_ij pmiHatI pmiHatJ hHatJ wHatIJ
  have hQ : AEMeasurable Q P := aemeasurable_id
  have h1 : AEMeasurable C₁ P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable C₂ P := Measurable.of_discrete.aemeasurable
  have hDI_pos : 0 < directedInfo C₁ C₂ P := by
    dsimp only [C₁, C₂, P]
    rw [directedInfo_earlyBitChunk_delayedBitChunk]
    exact Real.log_pos one_lt_two
  have hgood : ∀ ω' : Fin 4, ω'.val < 3 →
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij := by
    intro ω' hω'
    have hle : (ω'.val : ℝ) ≤ 2 := by
      have hcast : (ω'.val : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega : ω'.val ≤ 2)
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hcast
      exact hcast
    have hnn : (0 : ℝ) ≤ (ω'.val : ℝ) := Nat.cast_nonneg _
    dsimp only [pmiHatI, pmiHatJ, hHatJ, wHatIJ, δ_i, δ_j, η_j, ε_ij]
    simp only [hω', ↓reduceIte]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hbad : δ_i < |pmiHatI 3 - taskPMI Q C₁ P| ∧
      δ_j < |pmiHatJ 3 - taskPMI Q C₂ P| ∧
      η_j < |hHatJ 3 - shannonEntropyRVReal C₂ P| ∧
      ε_ij < |wHatIJ 3 - directedInfo C₁ C₂ P| := by
    have hnot : ¬ ((3 : Fin 4).val < 3) := by decide
    dsimp only [pmiHatI, pmiHatJ, hHatJ, wHatIJ, δ_i, δ_j, η_j, ε_ij]
    simp only [hnot, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show taskPMI Q C₁ P + 1 - taskPMI Q C₁ P = (1 : ℝ) by ring]; norm_num
    · rw [show taskPMI Q C₂ P + 1 - taskPMI Q C₂ P = (1 : ℝ) by ring]; norm_num
    · rw [show shannonEntropyRVReal C₂ P - 1 - shannonEntropyRVReal C₂ P = (-1 : ℝ) by ring]
      norm_num
    · rw [show directedInfo C₁ C₂ P + 1 - directedInfo C₁ C₂ P = (1 : ℝ) by ring]; norm_num
  have hneq : pmiHatI 0 ≠ pmiHatI 3 ∧ pmiHatJ 0 ≠ pmiHatJ 3 ∧
      hHatJ 0 ≠ hHatJ 3 ∧ wHatIJ 0 ≠ wHatIJ 3 := by
    have h0lt : (0 : Fin 4).val < 3 := by decide
    have h3lt : ¬ ((3 : Fin 4).val < 3) := by decide
    have hval0 : ((0 : Fin 4).val : ℝ) / 16 = 0 := by
      rw [show (0 : Fin 4).val = 0 from rfl]
      norm_num
    dsimp only [pmiHatI, pmiHatJ, hHatJ, wHatIJ]
    simp only [h0lt, h3lt, ↓reduceIte, hval0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  have hProb : 1 - α_prob ≤ P_est.real {ω' |
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij} := by
    have h34 := uniformFin4_three_fourths {ω' : Fin 4 |
        |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
        |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
        |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
        |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij}
      (hgood 0 (by decide)) (hgood 1 (by decide)) (hgood 2 (by decide))
    dsimp only [α_prob, P_est]
    linarith
  refine ⟨hDI_pos, by dsimp only [α_prob]; norm_num, by dsimp only [α_prob]; norm_num,
    by dsimp only [δ_i]; norm_num, by dsimp only [δ_j]; norm_num,
    by dsimp only [η_j]; norm_num, by dsimp only [ε_ij]; norm_num,
    hneq, hgood, hbad, safe_pruning_high_prob hQ h1 h2 hProb⟩

/-- **Non-trivial high-probability witness for the empirical pruning rule
(`empirical_pruning_rule_high_prob`)**:
on `Ω = Bool` with `Q = id`, `C₁ = earlyBitChunk`, `C₂ = delayedBitChunk` and `Ω_est = Fin 4`
under uniform measure with $\alpha = 1/4$, positive tolerances
$\delta_i = \delta_j = \eta_j = \epsilon_{ij} = 1/4$,
$\tau = \mathrm{PMI}^\star(Q; C_1) + 1/4$, and $\gamma = 1/2 > 0$, non-constant estimators satisfy
all four tolerance bounds and the empirical pruning conditions on `ω'.val < 3` (probability
$3/4 = 1 - \alpha$) while exceeding tolerance at `ω' = 3`, witnessing
`empirical_pruning_rule_high_prob`. -/
theorem exists_nontrivial_empirical_pruning_rule_high_prob :
    let P := (PMF.uniformFintype Bool).toMeasure
    let P_est := (PMF.uniformFintype (Fin 4)).toMeasure
    let Q : Bool → Bool := id
    let C₁ := earlyBitChunk
    let C₂ := delayedBitChunk
    let α_prob : ℝ := 1 / 4
    let δ_i : ℝ := 1 / 4
    let δ_j : ℝ := 1 / 4
    let η_j : ℝ := 1 / 4
    let ε_ij : ℝ := 1 / 4
    let τ : ℝ := taskPMI (id : Bool → Bool) earlyBitChunk P + 1 / 4
    let γ : ℝ := 1 / 2
    let pmiHatI : Fin 4 → ℝ := fun ω' ↦
      taskPMI Q C₁ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let pmiHatJ : Fin 4 → ℝ := fun ω' ↦
      taskPMI Q C₂ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let hHatJ : Fin 4 → ℝ := fun ω' ↦
      shannonEntropyRVReal C₂ P - if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    let wHatIJ : Fin 4 → ℝ := fun ω' ↦
      directedInfo C₁ C₂ P + if ω'.val < 3 then (ω'.val : ℝ) / 16 else 1
    0 < directedInfo C₁ C₂ P ∧
    0 < α_prob ∧ α_prob < 1 ∧
    0 < δ_i ∧ 0 < δ_j ∧ 0 < η_j ∧ 0 < ε_ij ∧ 0 < γ ∧
    (pmiHatI 0 ≠ pmiHatI 3 ∧ pmiHatJ 0 ≠ pmiHatJ 3 ∧
      hHatJ 0 ≠ hHatJ 3 ∧ wHatIJ 0 ≠ wHatIJ 3) ∧
    (∀ ω' : Fin 4, ω'.val < 3 →
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij ∧
      pmiHatI ω' ≤ τ ∧
      hHatJ ω' - γ ≤ wHatIJ ω') ∧
    (δ_i < |pmiHatI 3 - taskPMI Q C₁ P| ∧ τ < pmiHatI 3) ∧
    1 - α_prob ≤ P_est.real {ω' |
      pmiHatJ ω' ≤ τ + γ + (δ_i + δ_j + η_j + ε_ij)} := by
  intro P P_est Q C₁ C₂ α_prob δ_i δ_j η_j ε_ij τ γ pmiHatI pmiHatJ hHatJ wHatIJ
  have hQ : AEMeasurable Q P := aemeasurable_id
  have h1 : AEMeasurable C₁ P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable C₂ P := Measurable.of_discrete.aemeasurable
  have hDI : directedInfo earlyBitChunk delayedBitChunk P = Real.log 2 :=
    directedInfo_earlyBitChunk_delayedBitChunk
  have hH2 : shannonEntropyRVReal delayedBitChunk P = Real.log 2 :=
    shannonEntropyRVReal_delayedBitChunk
  have hDI_pos : 0 < directedInfo C₁ C₂ P := by
    dsimp only [C₁, C₂]
    rw [hDI]
    exact Real.log_pos one_lt_two
  have hgood : ∀ ω' : Fin 4, ω'.val < 3 →
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij ∧
      pmiHatI ω' ≤ τ ∧
      hHatJ ω' - γ ≤ wHatIJ ω' := by
    intro ω' hω'
    have hle : (ω'.val : ℝ) ≤ 2 := by
      have hcast : (ω'.val : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega : ω'.val ≤ 2)
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hcast
      exact hcast
    have hnn : (0 : ℝ) ≤ (ω'.val : ℝ) := Nat.cast_nonneg _
    dsimp only [pmiHatI, pmiHatJ, hHatJ, wHatIJ, δ_i, δ_j, η_j, ε_ij, τ, γ, Q, C₁, C₂]
    simp only [hω', ↓reduceIte]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      by linarith, ?_⟩
    rw [hH2, hDI]
    linarith
  have hbad : δ_i < |pmiHatI 3 - taskPMI Q C₁ P| ∧ τ < pmiHatI 3 := by
    have hnot : ¬ ((3 : Fin 4).val < 3) := by decide
    dsimp only [pmiHatI, δ_i, τ, Q, C₁]
    simp only [hnot, ↓reduceIte]
    refine ⟨?_, by linarith⟩
    rw [show taskPMI (id : Bool → Bool) earlyBitChunk P + 1 -
        taskPMI (id : Bool → Bool) earlyBitChunk P = (1 : ℝ) by ring]
    norm_num
  have hneq : pmiHatI 0 ≠ pmiHatI 3 ∧ pmiHatJ 0 ≠ pmiHatJ 3 ∧
      hHatJ 0 ≠ hHatJ 3 ∧ wHatIJ 0 ≠ wHatIJ 3 := by
    have h0lt : (0 : Fin 4).val < 3 := by decide
    have h3lt : ¬ ((3 : Fin 4).val < 3) := by decide
    have hval0 : ((0 : Fin 4).val : ℝ) / 16 = 0 := by
      rw [show (0 : Fin 4).val = 0 from rfl]
      norm_num
    dsimp only [pmiHatI, pmiHatJ, hHatJ, wHatIJ]
    simp only [h0lt, h3lt, ↓reduceIte, hval0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  have hProb : 1 - α_prob ≤ P_est.real {ω' |
      |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
      |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
      |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
      |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij ∧
      pmiHatI ω' ≤ τ ∧
      hHatJ ω' - γ ≤ wHatIJ ω'} := by
    have h34 := uniformFin4_three_fourths {ω' : Fin 4 |
        |pmiHatI ω' - taskPMI Q C₁ P| ≤ δ_i ∧
        |pmiHatJ ω' - taskPMI Q C₂ P| ≤ δ_j ∧
        |hHatJ ω' - shannonEntropyRVReal C₂ P| ≤ η_j ∧
        |wHatIJ ω' - directedInfo C₁ C₂ P| ≤ ε_ij ∧
        pmiHatI ω' ≤ τ ∧
        hHatJ ω' - γ ≤ wHatIJ ω'}
      (hgood 0 (by decide)) (hgood 1 (by decide)) (hgood 2 (by decide))
    dsimp only [α_prob, P_est]
    linarith
  refine ⟨hDI_pos, by dsimp only [α_prob]; norm_num, by dsimp only [α_prob]; norm_num,
    by dsimp only [δ_i]; norm_num, by dsimp only [δ_j]; norm_num,
    by dsimp only [η_j]; norm_num, by dsimp only [ε_ij]; norm_num,
    by dsimp only [γ]; norm_num, hneq, hgood, hbad,
    empirical_pruning_rule_high_prob hQ h1 h2 hProb⟩

end NonVacuity

end Papers.arxiv_2510_00079
