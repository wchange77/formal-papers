module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan Guo, Alexandre Sablayrolles, Maziar
   Sanjabi, "Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A
   Lesson From Fano", arXiv:2210.13662 (v2), https://arxiv.org/abs/2210.13662. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13662.DataReconstruction
public import Papers.arxiv_2210_13662.Fano

/-!
# Source Formalization Counterexamples and Non-Vacuity Witnesses (`arXiv:2210.13662v2`)

This module formalizes explicit counterexamples and non-vacuity witnesses under standard Lean
axioms for literal printed formulations in Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi,
*"Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From
Fano"* (`arXiv:2210.13662v2`) whose sharpened counterparts are proved in the companion modules:

1. **Reconstruction Robustness (ReRo) equality-indicator and $\eta \ge 0$ hypotheses (Section 3,
   `sections/data_reconstruction.tex:35`, `arXiv:2210.13662v2`)**:
   - `eqIndicatorLoss`, `eqIndicatorLoss_def`, `eqIndicatorLoss_self`, `eqIndicatorLoss_of_ne`:
     the literal equality-indicator loss $\ell_{\mathrm{eq}}(\mathbf{z}_k, \hat{\mathbf{z}}) =
     \mathds{1}(\hat{\mathbf{z}} = \mathbf{z}_k)$ printed in `sections/data_reconstruction.tex:35`.
   - `isReRo_eqIndicatorLoss_zero_not_implies_attackSuccessProb_le`: on the uniform binary
     identity game (`ι = Bool`, `p = PMF.uniformFintype Bool`, `κ = Kernel.id`, `z = id`,
     `gHat = id`, `η = 0`, `γ = 0`), all standing hypotheses hold and
     `IsReRo p κ id id eqIndicatorLoss 0 0` holds, yet `attackSuccessProb p κ id = 1` (so
     `¬ attackSuccessProb p κ id ≤ 0` and `attackAdvantage p κ id = 1`, whereas
     `advantageFromSuccess (baselineSuccessProb p) 0 = -1 < 1`).
   - `isReRo_zeroOneLoss_neg_eta_not_implies_advantage_le`: even under the repaired $0$-$1$ error
     loss `zeroOneLoss`, taking `η = -1 < 1` and `γ = 0` on the same uniform binary identity game
     satisfies `IsReRo p κ id id zeroOneLoss (-1) 0`, yet `attackAdvantage p κ id = 1` exceeds
     `advantageFromSuccess (baselineSuccessProb p) 0 = -1`, demonstrating that `0 ≤ η` is
     necessary in `attackAdvantage_le_of_isReRo`.
   - Sharp formulations (`isReRo_zeroOneLoss_iff_attackSuccessProb_le` and
     `attackAdvantage_le_of_isReRo`) are proved in `Papers.arxiv_2210_13662.DataReconstruction`.

2. **Reversed inequality in Fano error minimization (Section 4, `sections/fano.tex:56`,
   `arXiv:2210.13662v2`)**:
   - The printed text writes $t^* \le \min \{t \in [0, 1] : f_\mu(t) \le 0\}$ at
     `sections/fano.tex:56`.
   - `fanoMinError_lt_condFanoMinError_counterexample`: on the uniform binary constant-channel game
     (`ι = Fin 2`, `p = PMF.uniformFintype (Fin 2)`,
     `κ = Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure`,
     `ε = (1 / 2) * Real.log 2`), `0 < ε`, `ε < pmfShannonEntropyReal p`,
     `mutualInfoReal p κ = 0`, `IsMutualInfoDP κ p ε`,
     `condFanoMinError (pmfShannonEntropyReal p - mutualInfoReal p κ) 2 = 1 / 2`, and
     `fanoMinError (pmfShannonEntropyReal p) ε 2 <
       condFanoMinError (pmfShannonEntropyReal p - mutualInfoReal p κ) 2`, refuting
     $t^* \le \min \{t \in [0, 1] : f_\mu(t) \le 0\}$.
   - The valid bound (`fanoMinError_le_condFanoMinError`) is proved in
     `Papers.arxiv_2210_13662.Fano`.

3. **Reverse algebraic implication in uniform-prior logarithmic scaling (Section 5.1,
   `sections/bounds.tex:29-30`, `arXiv:2210.13662v2`)**:
   - `fano_log_scaling_rev_implication_witness` and `fano_log_scaling_rev_implication_false`: the
     algebraic display in `sections/bounds.tex:29-30` writes $\Leftrightarrow$ between Fano's
     inequality and its weakening $I(X; Y) \ge (1 - \mathbb{P}(E=1))\log M - \log 2$; at
     $M = 2$, $t = 0$, $I = \frac{1}{2}\log 2$, the weakened inequality holds while Fano's
     inequality fails, refuting the reverse algebraic implication.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### 1. Counterexamples for ReRo Equivalence and the $\eta \ge 0$ Hypothesis -/

section ReRoCounterexamples

variable {Z : Type*}

/-- Literal equality-indicator loss $\ell_{\mathrm{eq}}(z_1, z_2) = \mathds{1}(z_2 = z_1)$
printed in Section 3 (`sections/data_reconstruction.tex:35`, `arXiv:2210.13662v2`), assigning
value $1$ to exact reconstruction ($z_2 = z_1$) and $0$ to mismatch ($z_2 \ne z_1$). -/
noncomputable def eqIndicatorLoss [DecidableEq Z] (z₁ z₂ : Z) : ℝ :=
  if z₂ = z₁ then 1 else 0

/-- Definitional unfolding of `eqIndicatorLoss`. -/
lemma eqIndicatorLoss_def [DecidableEq Z] (z₁ z₂ : Z) :
    eqIndicatorLoss z₁ z₂ = if z₂ = z₁ then 1 else 0 := by rfl

/-- The equality-indicator loss evaluates to $1$ on identical records. -/
@[simp, grind =]
lemma eqIndicatorLoss_self [DecidableEq Z] (z : Z) : eqIndicatorLoss z z = 1 := by
  simp [eqIndicatorLoss_def]

/-- The equality-indicator loss vanishes on distinct records. -/
lemma eqIndicatorLoss_of_ne [DecidableEq Z] {z₁ z₂ : Z} (h : z₂ ≠ z₁) :
    eqIndicatorLoss z₁ z₂ = 0 := by
  simp [eqIndicatorLoss_def, h]

private lemma attackSuccessProb_uniform_bool_id :
    attackSuccessProb (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 := by
  rw [attackSuccessProb_eq_sum]
  simp [PMF.uniformFintype_apply, Kernel.id_apply]

private lemma attackErrorProb_uniform_bool_id :
    attackErrorProb (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 0 := by
  have hsum := attackSuccessProb_add_attackErrorProb_eq_one
    (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) measurable_id
  linarith [attackSuccessProb_uniform_bool_id]

/-- **Counterexample to the ReRo equivalence under equality-indicator loss**
(`sections/data_reconstruction.tex:35`, `arXiv:2210.13662v2`): on the uniform binary identity game
(`ι = Bool`, `p = PMF.uniformFintype Bool`, `κ = Kernel.id`, `z = id`, `gHat = id`, `η = 0`,
`γ = 0`), all standing hypotheses hold and `IsReRo p κ id id eqIndicatorLoss 0 0` holds, yet
`attackSuccessProb p κ id = 1` (so `¬ attackSuccessProb p κ id ≤ 0` and
`attackAdvantage p κ id = 1`, while `advantageFromSuccess (baselineSuccessProb p) 0 = -1 < 1`). -/
theorem isReRo_eqIndicatorLoss_zero_not_implies_attackSuccessProb_le :
    2 ≤ Fintype.card Bool ∧
      baselineSuccessProb (PMF.uniformFintype Bool) < 1 ∧
      IsReRo (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id id
        eqIndicatorLoss 0 0 ∧
      attackSuccessProb (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 ∧
      ¬ attackSuccessProb (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id ≤ 0 ∧
      attackAdvantage (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 ∧
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 = -1 ∧
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 < 1 := by
  have hcard : 2 ≤ Fintype.card Bool := by decide
  have hbase_eq : baselineSuccessProb (PMF.uniformFintype Bool) = 1 / 2 := by
    rw [baselineSuccessProb_uniformFintype, Fintype.card_bool]
    norm_num
  have hbase_lt : baselineSuccessProb (PMF.uniformFintype Bool) < 1 := by linarith
  have hrero :
      IsReRo (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id id
        eqIndicatorLoss 0 0 := by
    rw [isReRo_def]
    have hset :
        {ω : Bool × Bool | eqIndicatorLoss (id ω.1) (id ω.2) ≤ 0} =
          {ω : Bool × Bool | id ω.2 ≠ ω.1} := by
      ext ⟨a, b⟩
      by_cases h : b = a <;> simp [eqIndicatorLoss_def, h]
    rw [hset, ← attackErrorProb_def, attackErrorProb_uniform_bool_id]
  have hsuc :
      attackSuccessProb (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 :=
    attackSuccessProb_uniform_bool_id
  have hadv :
      attackAdvantage (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 := by
    rw [attackAdvantage_def, hsuc, hbase_eq]
    norm_num
  have hbound :
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 = -1 := by
    rw [advantageFromSuccess_def, hbase_eq]
    norm_num
  refine ⟨hcard, hbase_lt, hrero, hsuc, by linarith, hadv, hbound, by linarith⟩

/-- **Counterexample to the ReRo advantage bound when $\eta < 0$**
(`sections/data_reconstruction.tex:35`, `arXiv:2210.13662v2`): even with the repaired $0$-$1$
error loss `zeroOneLoss`, taking `η = -1 < 1` and `γ = 0` on the uniform binary identity game
satisfies `η < 1` and `IsReRo p κ id id zeroOneLoss (-1) 0`, yet `attackAdvantage p κ id = 1`
strictly exceeds `advantageFromSuccess (baselineSuccessProb p) 0 = -1`, showing that `0 ≤ η` is
necessary in `attackAdvantage_le_of_isReRo`. -/
theorem isReRo_zeroOneLoss_neg_eta_not_implies_advantage_le :
    (-1 : ℝ) < 1 ∧
      2 ≤ Fintype.card Bool ∧
      baselineSuccessProb (PMF.uniformFintype Bool) < 1 ∧
      IsReRo (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id id
        zeroOneLoss (-1) 0 ∧
      attackAdvantage (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 ∧
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 = -1 ∧
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 <
        attackAdvantage (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id := by
  have hcard : 2 ≤ Fintype.card Bool := by decide
  have hbase_eq : baselineSuccessProb (PMF.uniformFintype Bool) = 1 / 2 := by
    rw [baselineSuccessProb_uniformFintype, Fintype.card_bool]
    norm_num
  have hbase_lt : baselineSuccessProb (PMF.uniformFintype Bool) < 1 := by linarith
  have hrero :
      IsReRo (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id id
        zeroOneLoss (-1) 0 := by
    rw [isReRo_def]
    have hset : {ω : Bool × Bool | zeroOneLoss (id ω.1) (id ω.2) ≤ -1} = ∅ := by
      ext ⟨a, b⟩
      by_cases h : b = a <;> simp [zeroOneLoss_def, h]
    rw [hset]
    simp
  have hadv :
      attackAdvantage (PMF.uniformFintype Bool) (Kernel.id : Kernel Bool Bool) id = 1 := by
    rw [attackAdvantage_def, attackSuccessProb_uniform_bool_id, hbase_eq]
    norm_num
  have hbound :
      advantageFromSuccess (baselineSuccessProb (PMF.uniformFintype Bool)) 0 = -1 := by
    rw [advantageFromSuccess_def, hbase_eq]
    norm_num
  refine ⟨by norm_num, hcard, hbase_lt, hrero, hadv, hbound, by linarith⟩

end ReRoCounterexamples

/-! ### 2. Counterexample for Reversed Inequality in Fano Error Minimization -/

section FanoMinOrderCounterexample

private lemma pmfShannonEntropyReal_uniform_fin2 :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) = Real.log 2 := by
  simpa [Fintype.card_fin] using
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype (Fin 2))).2 rfl

/-- **Counterexample to the reversed inequality
$t^* \le \min \{t \in [0, 1] : f_\mu(t) \le 0\}$**
in Section 4 (`sections/fano.tex:56`, `arXiv:2210.13662v2`): on `ι = Fin 2` with uniform
prior `p = PMF.uniformFintype (Fin 2)`, constant channel
`κ = Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure`, and mutual-information budget
`ε = (1 / 2) * Real.log 2` (formalizing $\mu$), we have `0 < ε < pmfShannonEntropyReal p`,
`mutualInfoReal p κ = 0`, `IsMutualInfoDP κ p ε`,
`condFanoMinError (pmfShannonEntropyReal p - mutualInfoReal p κ) 2 = 1 / 2`, and
`fanoMinError (pmfShannonEntropyReal p) ε 2 <
  condFanoMinError (pmfShannonEntropyReal p - mutualInfoReal p κ) 2`. -/
theorem fanoMinError_lt_condFanoMinError_counterexample :
    0 < (1 / 2 : ℝ) * Real.log 2 ∧
      (1 / 2 : ℝ) * Real.log 2 <
        InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) ∧
      mutualInfoReal (PMF.uniformFintype (Fin 2))
        (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure) = 0 ∧
      IsMutualInfoDP (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)
        (PMF.uniformFintype (Fin 2)) ((1 / 2 : ℝ) * Real.log 2) ∧
      condFanoMinError
        (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) -
          mutualInfoReal (PMF.uniformFintype (Fin 2))
            (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)) 2 = 1 / 2 ∧
      fanoMinError (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)))
        ((1 / 2 : ℝ) * Real.log 2) 2 <
        condFanoMinError
          (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) -
            mutualInfoReal (PMF.uniformFintype (Fin 2))
              (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)) 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε_pos : 0 < (1 / 2 : ℝ) * Real.log 2 := by positivity
  have hε_lt :
      (1 / 2 : ℝ) * Real.log 2 <
        InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) := by
    rw [pmfShannonEntropyReal_uniform_fin2]
    linarith
  have hmi_eq :
      mutualInfoReal (PMF.uniformFintype (Fin 2))
        (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure) = 0 :=
    mutualInfoReal_const (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype (Fin 2)).toMeasure
  have hmi_dp :
      IsMutualInfoDP (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)
        (PMF.uniformFintype (Fin 2)) ((1 / 2 : ℝ) * Real.log 2) := by
    rw [isMutualInfoDP_iff_mutualInfoReal_le (channelMutualInfo_pmf_ne_top _ _) hε_pos.le,
      hmi_eq]
    exact hε_pos.le
  have hcond_eq :
      condFanoMinError
        (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) -
          mutualInfoReal (PMF.uniformFintype (Fin 2))
            (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)) 2 = 1 / 2 := by
    rw [hmi_eq, sub_zero, pmfShannonEntropyReal_uniform_fin2, condFanoMinError_def]
    refine fanoMinError_eq_of_fanoEpsFunc_eq_zero le_rfl ⟨by norm_num, by norm_num⟩ ?_
    have h12 : (1 / 2 : ℝ) = 1 - ((2 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h12, fanoEpsFunc_one_sub_inv (Real.log 2) 0 le_rfl]
    norm_num
  have hfano_lt :
      fanoMinError (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)))
        ((1 / 2 : ℝ) * Real.log 2) 2 <
        condFanoMinError
          (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) -
            mutualInfoReal (PMF.uniformFintype (Fin 2))
              (Kernel.const (Fin 2) (PMF.uniformFintype (Fin 2)).toMeasure)) 2 := by
    rw [hcond_eq, pmfShannonEntropyReal_uniform_fin2]
    have hb : Real.log 2 - (1 / 2 : ℝ) * Real.log 2 ≤ Real.log ((2 : ℕ) : ℝ) := by
      norm_num
      linarith
    have hmem := (fanoMinError_mem_Icc (M := 2) le_rfl hb).2
    have hle : fanoMinError (Real.log 2) ((1 / 2 : ℝ) * Real.log 2) 2 ≤ 1 / 2 := by
      norm_num at hmem
      exact hmem
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hf0 := fanoEpsFunc_fanoMinError_eq_zero (M := 2) le_rfl (by linarith) hb
    have h12 : (1 / 2 : ℝ) = 1 - ((2 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [heq, h12, fanoEpsFunc_one_sub_inv (Real.log 2) _ le_rfl, ← h12] at hf0
    norm_num at hf0
  exact ⟨hε_pos, hε_lt, hmi_eq, hmi_dp, hcond_eq, hfano_lt⟩

end FanoMinOrderCounterexample

/-! ### 3. Counterexample for Reverse Implication in `sections/bounds.tex:29-30` -/

section LogScalingRevImplicationCounterexample

/-- **Counterexample witness at $M = 2$, $t = 0$, $I = \frac{1}{2}\log 2$ for the reverse
algebraic implication in `sections/bounds.tex:29-30`** (`arXiv:2210.13662v2`): for $M = 2$,
$t = 0$, and $I = \frac{1}{2}\log 2 \in (0, \log 2)$, the weakened inequality
$(1 - t)\log M - \log 2 \le I$ holds while Fano's inequality
$\log M - I \le h_{\mathrm{bin}}(t) + t\log(M - 1)$ fails. -/
theorem fano_log_scaling_rev_implication_witness :
    0 < (1 / 2 : ℝ) * Real.log 2 ∧
      (1 / 2 : ℝ) * Real.log 2 < Real.log 2 ∧
      (1 - (0 : ℝ)) * Real.log 2 - Real.log 2 ≤ (1 / 2 : ℝ) * Real.log 2 ∧
      ¬ (Real.log 2 - (1 / 2 : ℝ) * Real.log 2 ≤
          Real.binEntropy 0 + 0 * Real.log (2 - 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨by positivity, by linarith, by linarith, ?_⟩
  rw [Real.binEntropy_zero, zero_mul, add_zero]
  linarith

/-- **Refutation of the reverse algebraic implication in `sections/bounds.tex:29-30`**
(`arXiv:2210.13662v2`): the weakened inequality
$I \ge (1 - t)\log M - \log 2$ (`sections/bounds.tex:30`) does not imply Fano's inequality
$\log M - I \le h_{\mathrm{bin}}(t) + t \log(M - 1)$ (`sections/bounds.tex:29`), even restricted to
$M \ge 2$, $t \in [0, 1]$, and $0 \le I \le \log M$, as witnessed at $M = 2$, $t = 0$, and
$I = \frac{1}{2}\log 2$ (`fano_log_scaling_rev_implication_witness`). -/
theorem fano_log_scaling_rev_implication_false :
    ¬ (∀ (M : ℕ) (t I : ℝ), 2 ≤ M → 0 ≤ t → t ≤ 1 → 0 ≤ I → I ≤ Real.log (M : ℝ) →
      (1 - t) * Real.log (M : ℝ) - Real.log 2 ≤ I →
      Real.log (M : ℝ) - I ≤ Real.binEntropy t + t * Real.log ((M : ℝ) - 1)) := by
  intro h
  obtain ⟨hI_pos, hI_lt, hweak, hnot⟩ := fano_log_scaling_rev_implication_witness
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hfano := h 2 0 ((1 / 2 : ℝ) * Real.log 2) le_rfl le_rfl zero_le_one
    hI_pos.le (by rw [h2]; exact hI_lt.le) (by rw [h2]; exact hweak)
  rw [h2] at hfano
  exact hnot hfano

end LogScalingRevImplicationCounterexample

end Papers.arxiv_2210_13662

end
