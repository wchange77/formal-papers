module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Nguyen, Hassan Tavakoli, An Vuong,
   Thinh Nguyen, Bella Bose, "Cross-Domain Lossy Compression via Constrained Minimum Entropy
   Coupling", arXiv:2605.09833 (v1), https://arxiv.org/abs/2605.09833. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09833.ClassificationReduction

/-!
# Exact Closed-Form Solution for Bernoulli Classification-Constrained MEC

Exact closed-form evaluation of `iMECBRCBernoulli4` (Eq. `\eqref{MEC_B_R_C}`) and
`iMECBRCCondU (bernPMF qX) (bernPMF qY) (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)`
across all parameter regimes $0 < q_X < 1$, $0 \le q_Y \le 1$, $0 \le q_{S_1} \le 1$, and
$R, C \in \mathbb{R}$, together with exact conditions reducing to unconstrained `iMECBR` when
$C \ge H_b(m)$ and to the positive branch of Theorem 3.

## Main declarations

- `Papers.arxiv_2605_09833.bernClassAlphaMin`: classification lower bound $a_{\min}(C)$ on
  active weight $p_0 + p_1$ (Appendix C, `\eqref{rate_common_constraint_3_DRC}`).
- `Papers.arxiv_2605_09833.bernClassAlphaPosMax`,
  `Papers.arxiv_2605_09833.bernClassAlphaNegMax`: positive- and negative-branch upper bounds
  $\alpha_{\mathrm{pos},\max}$ and $\alpha_{\mathrm{neg},\max}$.
- `Papers.arxiv_2605_09833.bernClassPosOptD`, `Papers.arxiv_2605_09833.bernClassNegOptE`,
  `Papers.arxiv_2605_09833.bernClassPosFeasible`,
  `Papers.arxiv_2605_09833.bernClassNegFeasible`,
  `Papers.arxiv_2605_09833.bernMECBRCExactClosedForm`: exact branch-wise optimizers,
  feasibility conditions, and global closed-form objective across all regimes (including when
  $a_{\min}(C) > \max(\alpha_{\mathrm{pos},\max}, \alpha_{\mathrm{neg},\max})$ requires both
  $p_0 > 0$ and $p_1 > 0$).
- `Papers.arxiv_2605_09833.iMECBRCBernoulli4_eq_exactClosedForm`,
  `Papers.arxiv_2605_09833.iMECBRCCondU_bernPMF_eq_exactClosedForm`: unconditional exact
  evaluation theorems for all $0 < q_X < 1$, $0 \le q_Y \le 1$, $0 \le q_{S_1} \le 1$, and
  $R, C \in \mathbb{R}$.
- `Papers.arxiv_2605_09833.bernClassPosOptD_eq_alphaPosMax_of_le`,
  `Papers.arxiv_2605_09833.bernClassNegOptE_eq_alphaNegMax_of_le`,
  `Papers.arxiv_2605_09833.iMECBRC_bernPMF_eq_iMECBR_of_entropy_le`,
  `Papers.arxiv_2605_09833.iMECBRC_bernPMF_eq_posClosedForm_of_large_rate_and_budget`:
  specializations to the unconstrained high-$C$ regime and Theorem 3's large-rate regime.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.B.1, Eq. `\eqref{eq:MEC_B_R_C}`, Theorem 3, and Appendix C.

## Formalization Notes

Appendix C evaluates $H(S \mid Y, U)$ while writing $H(S \mid Y)$, restricts to $p_U(2) = 0$ in
Part I and $p_U(1) = 0$ in Part II, and Eq. `\eqref{eq:MEC_B_R_C}` lists overlapping Branch 1/2
guards without `max`, sign-reversed and suboptimal Branches 3–4, an empty Branch 5 guard
$H_b(q_S) < C < H_b(m)$, and omits the $p_0, p_1 > 0$ regime. `bernMECBRCExactClosedForm`
resolves all regimes of `\eqref{MEC_B_R_C}` completely.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section ClosedFormDefinitions

/-- Minimum active mapping mass $a_{\min}(C) = \left[\frac{H_b(m) - C}{H_b(m) - H_b(q_{S_1})}
\right]_+$ required by the classification constraint $a H_b(q_{S_1}) + (1 - a) H_b(m) \le C$,
equal to $0$ when $H_b(m) = H_b(q_{S_1})$. -/
@[expose] def bernClassAlphaMin (qX qS1 C : ℝ) : ℝ :=
  let m := bernClassificationM qX qS1
  if Real.binEntropy m = Real.binEntropy qS1 then 0
  else max 0 ((Real.binEntropy m - C) / (Real.binEntropy m - Real.binEntropy qS1))

/-- Definitional unfolding of `bernClassAlphaMin`. -/
lemma bernClassAlphaMin_def (qX qS1 C : ℝ) :
    bernClassAlphaMin qX qS1 C =
      let m := bernClassificationM qX qS1
      if Real.binEntropy m = Real.binEntropy qS1 then 0
      else max 0 ((Real.binEntropy m - C) / (Real.binEntropy m - Real.binEntropy qS1)) := rfl

/-- Maximum unconstrained positive-branch parameter $\alpha_{\mathrm{pos},\max} =
\min\left\{1,\, \frac{R}{H_b(q_X)},\, \frac{q_Y}{q_X},\, \frac{1 - q_Y}{1 - q_X}\right\}$. -/
@[expose] def bernClassAlphaPosMax (qX qY R : ℝ) : ℝ :=
  min 1 (min (R / Real.binEntropy qX) (min (qY / qX) ((1 - qY) / (1 - qX))))

/-- Definitional unfolding of `bernClassAlphaPosMax`. -/
lemma bernClassAlphaPosMax_def (qX qY R : ℝ) :
    bernClassAlphaPosMax qX qY R =
      min 1 (min (R / Real.binEntropy qX) (min (qY / qX) ((1 - qY) / (1 - qX)))) := rfl

/-- Maximum unconstrained negative-branch parameter $\alpha_{\mathrm{neg},\max} =
\min\left\{1,\, \frac{R}{H_b(q_X)},\, \frac{q_Y}{1 - q_X},\, \frac{1 - q_Y}{q_X}\right\}$. -/
@[expose] def bernClassAlphaNegMax (qX qY R : ℝ) : ℝ :=
  min 1 (min (R / Real.binEntropy qX) (min (qY / (1 - qX)) ((1 - qY) / qX)))

/-- Definitional unfolding of `bernClassAlphaNegMax`. -/
lemma bernClassAlphaNegMax_def (qX qY R : ℝ) :
    bernClassAlphaNegMax qX qY R =
      min 1 (min (R / Real.binEntropy qX) (min (qY / (1 - qX)) ((1 - qY) / qX))) := rfl

/-- Exact maximum feasible value of $d = p_0 - p_1 \ge 0$ on the positive branch, accounting for
both $\alpha_{\mathrm{pos},\max}$ and the classification lower bound $a \ge a_{\min}(C)$ in
the linear constraints $p_2, p_3 \ge 0$. -/
@[expose] def bernClassPosOptD (qX qY qS1 R C : ℝ) : ℝ :=
  let aMin := bernClassAlphaMin qX qS1 C
  let aPos := bernClassAlphaPosMax qX qY R
  if qX < 2⁻¹ then min aPos ((2 * (1 - qY) - aMin) / (1 - 2 * qX))
  else if 2⁻¹ < qX then min aPos ((2 * qY - aMin) / (2 * qX - 1))
  else aPos

/-- Definitional unfolding of `bernClassPosOptD`. -/
lemma bernClassPosOptD_def (qX qY qS1 R C : ℝ) :
    bernClassPosOptD qX qY qS1 R C =
      let aMin := bernClassAlphaMin qX qS1 C
      let aPos := bernClassAlphaPosMax qX qY R
      if qX < 2⁻¹ then min aPos ((2 * (1 - qY) - aMin) / (1 - 2 * qX))
      else if 2⁻¹ < qX then min aPos ((2 * qY - aMin) / (2 * qX - 1))
      else aPos := rfl

/-- Exact maximum feasible value of $e = p_1 - p_0 \ge 0$ on the negative branch, accounting for
both $\alpha_{\mathrm{neg},\max}$ and the classification lower bound $a \ge a_{\min}(C)$. -/
@[expose] def bernClassNegOptE (qX qY qS1 R C : ℝ) : ℝ :=
  let aMin := bernClassAlphaMin qX qS1 C
  let aNeg := bernClassAlphaNegMax qX qY R
  if qX < 2⁻¹ then min aNeg ((2 * qY - aMin) / (1 - 2 * qX))
  else if 2⁻¹ < qX then min aNeg ((2 * (1 - qY) - aMin) / (2 * qX - 1))
  else aNeg

/-- Definitional unfolding of `bernClassNegOptE`. -/
lemma bernClassNegOptE_def (qX qY qS1 R C : ℝ) :
    bernClassNegOptE qX qY qS1 R C =
      let aMin := bernClassAlphaMin qX qS1 C
      let aNeg := bernClassAlphaNegMax qX qY R
      if qX < 2⁻¹ then min aNeg ((2 * qY - aMin) / (1 - 2 * qX))
      else if 2⁻¹ < qX then min aNeg ((2 * (1 - qY) - aMin) / (2 * qX - 1))
      else aNeg := rfl

/-- Exact feasibility condition for the positive branch ($p_1 \le p_0$) of `BernMECBRC4Feasible`. -/
@[expose] def bernClassPosFeasible (qX qY qS1 R C : ℝ) : Prop :=
  let aMin := bernClassAlphaMin qX qS1 C
  let dPos := bernClassPosOptD qX qY qS1 R C
  Real.binEntropy qS1 ≤ C ∧
  aMin ≤ min 1 (R / Real.binEntropy qX) ∧
  0 ≤ dPos ∧
  aMin ≤ 2 * qY + (1 - 2 * qX) * dPos ∧
  aMin ≤ 2 * (1 - qY) - (1 - 2 * qX) * dPos

/-- Definitional unfolding of `bernClassPosFeasible`. -/
lemma bernClassPosFeasible_def (qX qY qS1 R C : ℝ) :
    bernClassPosFeasible qX qY qS1 R C =
      (let aMin := bernClassAlphaMin qX qS1 C
       let dPos := bernClassPosOptD qX qY qS1 R C
       Real.binEntropy qS1 ≤ C ∧
       aMin ≤ min 1 (R / Real.binEntropy qX) ∧
       0 ≤ dPos ∧
       aMin ≤ 2 * qY + (1 - 2 * qX) * dPos ∧
       aMin ≤ 2 * (1 - qY) - (1 - 2 * qX) * dPos) := rfl

/-- Exact feasibility condition for the negative branch ($p_0 \le p_1$) of `BernMECBRC4Feasible`. -/
@[expose] def bernClassNegFeasible (qX qY qS1 R C : ℝ) : Prop :=
  let aMin := bernClassAlphaMin qX qS1 C
  let eNeg := bernClassNegOptE qX qY qS1 R C
  Real.binEntropy qS1 ≤ C ∧
  aMin ≤ min 1 (R / Real.binEntropy qX) ∧
  0 ≤ eNeg ∧
  aMin ≤ 2 * qY - (1 - 2 * qX) * eNeg ∧
  aMin ≤ 2 * (1 - qY) + (1 - 2 * qX) * eNeg

/-- Definitional unfolding of `bernClassNegFeasible`. -/
lemma bernClassNegFeasible_def (qX qY qS1 R C : ℝ) :
    bernClassNegFeasible qX qY qS1 R C =
      (let aMin := bernClassAlphaMin qX qS1 C
       let eNeg := bernClassNegOptE qX qY qS1 R C
       Real.binEntropy qS1 ≤ C ∧
       aMin ≤ min 1 (R / Real.binEntropy qX) ∧
       0 ≤ eNeg ∧
       aMin ≤ 2 * qY - (1 - 2 * qX) * eNeg ∧
       aMin ≤ 2 * (1 - qY) + (1 - 2 * qX) * eNeg) := rfl

/-- Exact global closed-form solution of the four-mapping Bernoulli classification program
`\eqref{MEC_B_R_C}` across all parameter regimes: maximizes over the positive and negative
branches whenever feasible, and returns `0` when the feasible set is empty. -/
@[expose] def bernMECBRCExactClosedForm (qX qY qS1 R C : ℝ) : ℝ := by
  classical
  exact
    let dPos := bernClassPosOptD qX qY qS1 R C
    let eNeg := bernClassNegOptE qX qY qS1 R C
    let posFeas := bernClassPosFeasible qX qY qS1 R C
    let negFeas := bernClassNegFeasible qX qY qS1 R C
    let valPos := Real.binEntropy qY - bernF qX qY dPos
    let valNeg := Real.binEntropy qY - bernF qX qY (-eNeg)
    if posFeas ∧ negFeas then max valPos valNeg
    else if posFeas then valPos
    else if negFeas then valNeg
    else 0

/-- Evaluation of `bernMECBRCExactClosedForm` when both branches are feasible. -/
lemma bernMECBRCExactClosedForm_of_pos_neg {qX qY qS1 R C : ℝ}
    (hpos : bernClassPosFeasible qX qY qS1 R C)
    (hneg : bernClassNegFeasible qX qY qS1 R C) :
    bernMECBRCExactClosedForm qX qY qS1 R C =
      max (Real.binEntropy qY - bernF qX qY (bernClassPosOptD qX qY qS1 R C))
        (Real.binEntropy qY - bernF qX qY (-bernClassNegOptE qX qY qS1 R C)) := by
  dsimp only [bernMECBRCExactClosedForm]
  simp only [hpos, hneg, and_self, ↓reduceIte]

/-- Evaluation of `bernMECBRCExactClosedForm` when only the positive branch is feasible. -/
lemma bernMECBRCExactClosedForm_of_pos_only {qX qY qS1 R C : ℝ}
    (hpos : bernClassPosFeasible qX qY qS1 R C)
    (hneg : ¬bernClassNegFeasible qX qY qS1 R C) :
    bernMECBRCExactClosedForm qX qY qS1 R C =
      Real.binEntropy qY - bernF qX qY (bernClassPosOptD qX qY qS1 R C) := by
  dsimp only [bernMECBRCExactClosedForm]
  simp only [hpos, hneg, and_false, ↓reduceIte]

/-- Evaluation of `bernMECBRCExactClosedForm` when only the negative branch is feasible. -/
lemma bernMECBRCExactClosedForm_of_neg_only {qX qY qS1 R C : ℝ}
    (hpos : ¬bernClassPosFeasible qX qY qS1 R C)
    (hneg : bernClassNegFeasible qX qY qS1 R C) :
    bernMECBRCExactClosedForm qX qY qS1 R C =
      Real.binEntropy qY - bernF qX qY (-bernClassNegOptE qX qY qS1 R C) := by
  dsimp only [bernMECBRCExactClosedForm]
  simp only [hpos, hneg, false_and, ↓reduceIte]

/-- Evaluation of `bernMECBRCExactClosedForm` when neither branch is feasible. -/
lemma bernMECBRCExactClosedForm_of_not_feas {qX qY qS1 R C : ℝ}
    (hpos : ¬bernClassPosFeasible qX qY qS1 R C)
    (hneg : ¬bernClassNegFeasible qX qY qS1 R C) :
    bernMECBRCExactClosedForm qX qY qS1 R C = 0 := by
  dsimp only [bernMECBRCExactClosedForm]
  simp only [hpos, hneg, false_and, ↓reduceIte]

end ClosedFormDefinitions

section PrivateBranchAnalysis

private lemma bernClassAlphaMin_nonneg (qX qS1 C : ℝ) :
    0 ≤ bernClassAlphaMin qX qS1 C := by
  rw [bernClassAlphaMin_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

private lemma bernClassAlphaMin_imp_class {qX qS1 C a : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hC : Real.binEntropy qS1 ≤ C) (ha_ge : bernClassAlphaMin qX qS1 C ≤ a) :
    a * Real.binEntropy qS1 + (1 - a) * Real.binEntropy (bernClassificationM qX qS1) ≤ C := by
  have hm_ge := bernEntropy_m_ge_binEntropy_qS1 hqX0 hqX1 hqS0 hqS1
  rw [bernClassAlphaMin_def] at ha_ge
  dsimp only at ha_ge
  split_ifs at ha_ge with heq
  · rw [heq]; linarith
  · have hpos : 0 < Real.binEntropy (bernClassificationM qX qS1) - Real.binEntropy qS1 :=
      sub_pos.2 (lt_of_le_of_ne hm_ge (Ne.symm heq))
    have hfrac : (Real.binEntropy (bernClassificationM qX qS1) - C) /
        (Real.binEntropy (bernClassificationM qX qS1) - Real.binEntropy qS1) ≤ a :=
      (le_max_right 0 _).trans ha_ge
    have hmul := (div_le_iff₀ hpos).1 hfrac
    linarith

private lemma bernClass_imp_alphaMin_le {qX qS1 C a : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) (ha0 : 0 ≤ a)
    (hclass : a * Real.binEntropy qS1 +
      (1 - a) * Real.binEntropy (bernClassificationM qX qS1) ≤ C) :
    bernClassAlphaMin qX qS1 C ≤ a := by
  have hm_ge := bernEntropy_m_ge_binEntropy_qS1 hqX0 hqX1 hqS0 hqS1
  rw [bernClassAlphaMin_def]
  dsimp only
  split_ifs with heq
  · exact ha0
  · refine max_le ha0 ?_
    have hpos : 0 < Real.binEntropy (bernClassificationM qX qS1) - Real.binEntropy qS1 :=
      sub_pos.2 (lt_of_le_of_ne hm_ge (Ne.symm heq))
    rw [div_le_iff₀ hpos]
    linarith

private lemma bernClassPosOptD_le_alphaPosMax (qX qY qS1 R C : ℝ) :
    bernClassPosOptD qX qY qS1 R C ≤ bernClassAlphaPosMax qX qY R := by
  rw [bernClassPosOptD_def]
  dsimp only
  split_ifs
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact le_rfl

private lemma bernClassNegOptE_le_alphaNegMax (qX qY qS1 R C : ℝ) :
    bernClassNegOptE qX qY qS1 R C ≤ bernClassAlphaNegMax qX qY R := by
  rw [bernClassNegOptE_def]
  dsimp only
  split_ifs
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact le_rfl

private lemma bernClassPosFeasible_witness {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hpos : bernClassPosFeasible qX qY qS1 R C) :
    ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
      bernMECBR4Obj qX qY p =
        Real.binEntropy qY - bernF qX qY (bernClassPosOptD qX qY qS1 R C) := by
  rcases hpos with ⟨hC, haMin_R, hd0, haMin_p3, haMin_p2⟩
  set d := bernClassPosOptD qX qY qS1 R C
  set aMin := bernClassAlphaMin qX qS1 C
  set a := max d aMin
  let p : Fin 4 → ℝ := ![(a + d) / 2, (a - d) / 2,
    1 - qY - a / 2 - (1 - 2 * qX) * d / 2, qY - a / 2 + (1 - 2 * qX) * d / 2]
  have hp0 : p 0 = (a + d) / 2 := rfl
  have hp1 : p 1 = (a - d) / 2 := rfl
  have hp2 : p 2 = 1 - qY - a / 2 - (1 - 2 * qX) * d / 2 := rfl
  have hp3 : p 3 = qY - a / 2 + (1 - 2 * qX) * d / 2 := rfl
  have hd_le_aPos : d ≤ bernClassAlphaPosMax qX qY R :=
    bernClassPosOptD_le_alphaPosMax qX qY qS1 R C
  have hd_R : d ≤ R / Real.binEntropy qX :=
    hd_le_aPos.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_qX : d ≤ qY / qX :=
    hd_le_aPos.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_1qX : d ≤ (1 - qY) / (1 - qX) :=
    hd_le_aPos.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1qX : 0 < 1 - qX := sub_pos.2 hqX1
  have hqXd : qX * d ≤ qY := (le_div_iff₀' hqX0).1 hd_qX
  have h1qXd : (1 - qX) * d ≤ 1 - qY := (le_div_iff₀' h1qX).1 hd_1qX
  have ha_R : a ≤ R / Real.binEntropy qX :=
    max_le hd_R (haMin_R.trans (min_le_right _ _))
  have hHpos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have hrate : Real.binEntropy qX * (p 0 + p 1) ≤ R := by
    have hp01 : p 0 + p 1 = a := by rw [hp0, hp1]; ring
    rw [hp01]; exact (le_div_iff₀' hHpos).1 ha_R
  have hmarg : qX * p 0 + (1 - qX) * p 1 + p 3 = qY := by
    rw [hp0, hp1, hp3]; ring
  have hclass : (p 0 + p 1) * Real.binEntropy qS1 +
      (p 2 + p 3) * Real.binEntropy (bernClassificationM qX qS1) ≤ C := by
    have hp01 : p 0 + p 1 = a := by rw [hp0, hp1]; ring
    have hp23 : p 2 + p 3 = 1 - a := by rw [hp2, hp3]; ring
    rw [hp01, hp23]
    exact bernClassAlphaMin_imp_class hqX0.le hqX1.le hqS0 hqS1 hC (le_max_right _ _)
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by
    rw [hp0, hp1, hp2, hp3]; ring
  have ha_ge_d : d ≤ a := le_max_left _ _
  have ha_p2 : a ≤ 2 * (1 - qY) - (1 - 2 * qX) * d := max_le (by linarith) haMin_p2
  have ha_p3 : a ≤ 2 * qY + (1 - 2 * qX) * d := max_le (by linarith) haMin_p3
  have hnonneg : ∀ i : Fin 4, 0 ≤ p i := by
    intro i
    fin_cases i
    · change 0 ≤ p 0; rw [hp0]; linarith
    · change 0 ≤ p 1; rw [hp1]; linarith
    · change 0 ≤ p 2; rw [hp2]; linarith
    · change 0 ≤ p 3; rw [hp3]; linarith
  have hobj : bernMECBR4Obj qX qY p = Real.binEntropy qY - bernF qX qY d := by
    rw [bernMECBR4Obj_eq_sub_bernF hmarg]
    have hd_eq : p 0 - p 1 = d := by rw [hp0, hp1]; ring
    rw [hd_eq]
  exact ⟨p, ⟨hrate, hmarg, hclass, hsum, hnonneg⟩, hobj⟩

private lemma bernClassNegFeasible_witness {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hneg : bernClassNegFeasible qX qY qS1 R C) :
    ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
      bernMECBR4Obj qX qY p =
        Real.binEntropy qY - bernF qX qY (-bernClassNegOptE qX qY qS1 R C) := by
  rcases hneg with ⟨hC, haMin_R, he0, haMin_p3, haMin_p2⟩
  set e := bernClassNegOptE qX qY qS1 R C
  set aMin := bernClassAlphaMin qX qS1 C
  set a := max e aMin
  let p : Fin 4 → ℝ := ![(a - e) / 2, (a + e) / 2,
    1 - qY - a / 2 + (1 - 2 * qX) * e / 2, qY - a / 2 - (1 - 2 * qX) * e / 2]
  have hp0 : p 0 = (a - e) / 2 := rfl
  have hp1 : p 1 = (a + e) / 2 := rfl
  have hp2 : p 2 = 1 - qY - a / 2 + (1 - 2 * qX) * e / 2 := rfl
  have hp3 : p 3 = qY - a / 2 - (1 - 2 * qX) * e / 2 := rfl
  have he_le_aNeg : e ≤ bernClassAlphaNegMax qX qY R :=
    bernClassNegOptE_le_alphaNegMax qX qY qS1 R C
  have he_R : e ≤ R / Real.binEntropy qX :=
    he_le_aNeg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_1qX : e ≤ qY / (1 - qX) :=
    he_le_aNeg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_qX : e ≤ (1 - qY) / qX :=
    he_le_aNeg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1qX : 0 < 1 - qX := sub_pos.2 hqX1
  have h1qXe : (1 - qX) * e ≤ qY := (le_div_iff₀' h1qX).1 he_1qX
  have hqXe : qX * e ≤ 1 - qY := (le_div_iff₀' hqX0).1 he_qX
  have ha_R : a ≤ R / Real.binEntropy qX :=
    max_le he_R (haMin_R.trans (min_le_right _ _))
  have hHpos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have hrate : Real.binEntropy qX * (p 0 + p 1) ≤ R := by
    have hp01 : p 0 + p 1 = a := by rw [hp0, hp1]; ring
    rw [hp01]; exact (le_div_iff₀' hHpos).1 ha_R
  have hmarg : qX * p 0 + (1 - qX) * p 1 + p 3 = qY := by
    rw [hp0, hp1, hp3]; ring
  have hclass : (p 0 + p 1) * Real.binEntropy qS1 +
      (p 2 + p 3) * Real.binEntropy (bernClassificationM qX qS1) ≤ C := by
    have hp01 : p 0 + p 1 = a := by rw [hp0, hp1]; ring
    have hp23 : p 2 + p 3 = 1 - a := by rw [hp2, hp3]; ring
    rw [hp01, hp23]
    exact bernClassAlphaMin_imp_class hqX0.le hqX1.le hqS0 hqS1 hC (le_max_right _ _)
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by
    rw [hp0, hp1, hp2, hp3]; ring
  have ha_ge_e : e ≤ a := le_max_left _ _
  have ha_p2 : a ≤ 2 * (1 - qY) + (1 - 2 * qX) * e := max_le (by linarith) haMin_p2
  have ha_p3 : a ≤ 2 * qY - (1 - 2 * qX) * e := max_le (by linarith) haMin_p3
  have hnonneg : ∀ i : Fin 4, 0 ≤ p i := by
    intro i
    fin_cases i
    · change 0 ≤ p 0; rw [hp0]; linarith
    · change 0 ≤ p 1; rw [hp1]; linarith
    · change 0 ≤ p 2; rw [hp2]; linarith
    · change 0 ≤ p 3; rw [hp3]; linarith
  have hobj : bernMECBR4Obj qX qY p = Real.binEntropy qY - bernF qX qY (-e) := by
    rw [bernMECBR4Obj_eq_sub_bernF hmarg]
    have hd_eq : p 0 - p 1 = -e := by rw [hp0, hp1]; ring
    rw [hd_eq]
  exact ⟨p, ⟨hrate, hmarg, hclass, hsum, hnonneg⟩, hobj⟩

private lemma pos_branch_upper {qX qY qS1 R C : ℝ} {p : Fin 4 → ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hfeas : BernMECBRC4Feasible qX qY qS1 R C p) (hp10 : p 1 ≤ p 0) :
    bernClassPosFeasible qX qY qS1 R C ∧
      bernMECBR4Obj qX qY p ≤
        Real.binEntropy qY - bernF qX qY (bernClassPosOptD qX qY qS1 R C) := by
  rcases hfeas with ⟨hR, hmarg, hC, hsum, hnonneg⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have hHpos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have h1qX : 0 < 1 - qX := sub_pos.2 hqX1
  have hm_ge := bernEntropy_m_ge_binEntropy_qS1 hqX0.le hqX1.le hqS0 hqS1
  set a := p 0 + p 1
  set d := p 0 - p 1
  set aMin := bernClassAlphaMin qX qS1 C
  set aPos := bernClassAlphaPosMax qX qY R
  set dPos := bernClassPosOptD qX qY qS1 R C
  have ha0 : 0 ≤ a := add_nonneg hp0 hp1
  have ha1 : a ≤ 1 := by linarith
  have haR : a ≤ R / Real.binEntropy qX := (le_div_iff₀' hHpos).2 hR
  have hp01_23 : p 0 + p 1 + (p 2 + p 3) = 1 := by linarith
  have hp23 : p 2 + p 3 = 1 - a := by simp only [a]; linarith
  have hC_ge : Real.binEntropy qS1 ≤ C := by
    have hprod : 0 ≤ (p 2 + p 3) *
        (Real.binEntropy (bernClassificationM qX qS1) - Real.binEntropy qS1) :=
      mul_nonneg (add_nonneg hp2 hp3) (sub_nonneg.2 hm_ge)
    have hid : Real.binEntropy qS1 =
        (p 0 + p 1) * Real.binEntropy qS1 + (p 2 + p 3) * Real.binEntropy qS1 := by
      calc Real.binEntropy qS1
        _ = 1 * Real.binEntropy qS1 := (one_mul _).symm
        _ = (p 0 + p 1 + (p 2 + p 3)) * Real.binEntropy qS1 := by rw [hp01_23]
        _ = _ := by ring
    linarith
  have haMin_le : aMin ≤ a := by
    refine bernClass_imp_alphaMin_le hqX0.le hqX1.le hqS0 hqS1 ha0 ?_
    rw [← hp23]
    exact hC
  have haMin_bound : aMin ≤ min 1 (R / Real.binEntropy qX) :=
    le_min (haMin_le.trans ha1) (haMin_le.trans haR)
  have hd0 : 0 ≤ d := sub_nonneg.2 hp10
  have hda : d ≤ a := by linarith
  have hd_qX : d ≤ qY / qX := (le_div_iff₀' hqX0).2 (by nlinarith)
  have hd_1qX : d ≤ (1 - qY) / (1 - qX) := (le_div_iff₀' h1qX).2 (by nlinarith)
  have hd_aPos : d ≤ aPos :=
    le_min (hda.trans ha1) (le_min (hda.trans haR) (le_min hd_qX hd_1qX))
  have ha_p2 : a ≤ 2 * (1 - qY) - (1 - 2 * qX) * d := by linarith
  have ha_p3 : a ≤ 2 * qY + (1 - 2 * qX) * d := by linarith
  have hd_dPos : d ≤ dPos := by
    change d ≤ bernClassPosOptD qX qY qS1 R C
    rw [bernClassPosOptD_def]
    dsimp only
    split_ifs with hlt hgt
    · refine le_min hd_aPos ?_
      rw [le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)]
      linarith
    · refine le_min hd_aPos ?_
      rw [le_div_iff₀' (by linarith : 0 < 2 * qX - 1)]
      linarith
    · exact hd_aPos
  have hdPos0 : 0 ≤ dPos := hd0.trans hd_dPos
  have hdPos_p3 : aMin ≤ 2 * qY + (1 - 2 * qX) * dPos := by
    by_cases hlt : qX < 2⁻¹
    · have hmul : (1 - 2 * qX) * d ≤ (1 - 2 * qX) * dPos :=
        mul_le_mul_of_nonneg_left hd_dPos (by linarith)
      linarith
    · by_cases hgt : 2⁻¹ < qX
      · have hdPos_le : dPos ≤ (2 * qY - aMin) / (2 * qX - 1) := by
          change bernClassPosOptD qX qY qS1 R C ≤ _
          rw [bernClassPosOptD_def]; dsimp only
          simp only [hlt, hgt, ↓reduceIte]
          exact min_le_right _ _
        have hmul := (le_div_iff₀' (by linarith : 0 < 2 * qX - 1)).1 hdPos_le
        linarith
      · have hqx_half : 1 - 2 * qX = 0 := by linarith
        rw [hqx_half] at ha_p3 ⊢
        linarith
  have hdPos_p2 : aMin ≤ 2 * (1 - qY) - (1 - 2 * qX) * dPos := by
    by_cases hlt : qX < 2⁻¹
    · have hdPos_le : dPos ≤ (2 * (1 - qY) - aMin) / (1 - 2 * qX) := by
        change bernClassPosOptD qX qY qS1 R C ≤ _
        rw [bernClassPosOptD_def]; dsimp only
        simp only [hlt, ↓reduceIte]
        exact min_le_right _ _
      have hmul := (le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)).1 hdPos_le
      linarith
    · by_cases hgt : 2⁻¹ < qX
      · have hmul : (2 * qX - 1) * d ≤ (2 * qX - 1) * dPos :=
          mul_le_mul_of_nonneg_left hd_dPos (by linarith)
        linarith
      · have hqx_half : 1 - 2 * qX = 0 := by linarith
        rw [hqx_half] at ha_p2 ⊢
        linarith
  have hd_mem : d ∈ {x : ℝ | 0 ≤ x ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have h1 : qY - qX * d = p 1 + p 3 := by linarith
    have h2 : qY + (1 - qX) * d = p 0 + p 3 := by linarith
    exact ⟨hd0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdPos_mem : dPos ∈ {x : ℝ | 0 ≤ x ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have hdPos_aPos : dPos ≤ aPos := bernClassPosOptD_le_alphaPosMax qX qY qS1 R C
    have hqXa : qX * dPos ≤ qY :=
      (le_div_iff₀' hqX0).1
        (hdPos_aPos.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h1qXa : (1 - qX) * dPos ≤ 1 - qY :=
      (le_div_iff₀' h1qX).1
        (hdPos_aPos.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    refine ⟨hdPos0, ⟨by linarith, by nlinarith⟩, ⟨by nlinarith, by linarith⟩⟩
  have hF_mono := bernF_antitoneOn_nonneg hqX0.le hqX1.le hqY0 hqY1 hd_mem hdPos_mem hd_dPos
  rw [bernMECBR4Obj_eq_sub_bernF hmarg]
  exact ⟨⟨hC_ge, haMin_bound, hdPos0, hdPos_p3, hdPos_p2⟩, by linarith⟩

private lemma neg_branch_upper {qX qY qS1 R C : ℝ} {p : Fin 4 → ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hfeas : BernMECBRC4Feasible qX qY qS1 R C p) (hp01 : p 0 ≤ p 1) :
    bernClassNegFeasible qX qY qS1 R C ∧
      bernMECBR4Obj qX qY p ≤
        Real.binEntropy qY - bernF qX qY (-bernClassNegOptE qX qY qS1 R C) := by
  rcases hfeas with ⟨hR, hmarg, hC, hsum, hnonneg⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have hHpos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have h1qX : 0 < 1 - qX := sub_pos.2 hqX1
  have hm_ge := bernEntropy_m_ge_binEntropy_qS1 hqX0.le hqX1.le hqS0 hqS1
  set a := p 0 + p 1
  set e := p 1 - p 0
  set aMin := bernClassAlphaMin qX qS1 C
  set aNeg := bernClassAlphaNegMax qX qY R
  set eNeg := bernClassNegOptE qX qY qS1 R C
  have ha0 : 0 ≤ a := add_nonneg hp0 hp1
  have ha1 : a ≤ 1 := by linarith
  have haR : a ≤ R / Real.binEntropy qX := (le_div_iff₀' hHpos).2 hR
  have hp01_23 : p 0 + p 1 + (p 2 + p 3) = 1 := by linarith
  have hp23 : p 2 + p 3 = 1 - a := by simp only [a]; linarith
  have hC_ge : Real.binEntropy qS1 ≤ C := by
    have hprod : 0 ≤ (p 2 + p 3) *
        (Real.binEntropy (bernClassificationM qX qS1) - Real.binEntropy qS1) :=
      mul_nonneg (add_nonneg hp2 hp3) (sub_nonneg.2 hm_ge)
    have hid : Real.binEntropy qS1 =
        (p 0 + p 1) * Real.binEntropy qS1 + (p 2 + p 3) * Real.binEntropy qS1 := by
      calc Real.binEntropy qS1
        _ = 1 * Real.binEntropy qS1 := (one_mul _).symm
        _ = (p 0 + p 1 + (p 2 + p 3)) * Real.binEntropy qS1 := by rw [hp01_23]
        _ = _ := by ring
    linarith
  have haMin_le : aMin ≤ a := by
    refine bernClass_imp_alphaMin_le hqX0.le hqX1.le hqS0 hqS1 ha0 ?_
    rw [← hp23]
    exact hC
  have haMin_bound : aMin ≤ min 1 (R / Real.binEntropy qX) :=
    le_min (haMin_le.trans ha1) (haMin_le.trans haR)
  have he0 : 0 ≤ e := sub_nonneg.2 hp01
  have hea : e ≤ a := by linarith
  have he_1qX : e ≤ qY / (1 - qX) := (le_div_iff₀' h1qX).2 (by nlinarith)
  have he_qX : e ≤ (1 - qY) / qX := (le_div_iff₀' hqX0).2 (by nlinarith)
  have he_aNeg : e ≤ aNeg :=
    le_min (hea.trans ha1) (le_min (hea.trans haR) (le_min he_1qX he_qX))
  have ha_p2 : a ≤ 2 * (1 - qY) + (1 - 2 * qX) * e := by linarith
  have ha_p3 : a ≤ 2 * qY - (1 - 2 * qX) * e := by linarith
  have he_eNeg : e ≤ eNeg := by
    change e ≤ bernClassNegOptE qX qY qS1 R C
    rw [bernClassNegOptE_def]
    dsimp only
    split_ifs with hlt hgt
    · refine le_min he_aNeg ?_
      rw [le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)]
      linarith
    · refine le_min he_aNeg ?_
      rw [le_div_iff₀' (by linarith : 0 < 2 * qX - 1)]
      linarith
    · exact he_aNeg
  have heNeg0 : 0 ≤ eNeg := he0.trans he_eNeg
  have heNeg_p3 : aMin ≤ 2 * qY - (1 - 2 * qX) * eNeg := by
    by_cases hlt : qX < 2⁻¹
    · have heNeg_le : eNeg ≤ (2 * qY - aMin) / (1 - 2 * qX) := by
        change bernClassNegOptE qX qY qS1 R C ≤ _
        rw [bernClassNegOptE_def]; dsimp only
        simp only [hlt, ↓reduceIte]
        exact min_le_right _ _
      have hmul := (le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)).1 heNeg_le
      linarith
    · by_cases hgt : 2⁻¹ < qX
      · have hmul : (2 * qX - 1) * e ≤ (2 * qX - 1) * eNeg :=
          mul_le_mul_of_nonneg_left he_eNeg (by linarith)
        linarith
      · have hqx_half : 1 - 2 * qX = 0 := by linarith
        rw [hqx_half] at ha_p3 ⊢
        linarith
  have heNeg_p2 : aMin ≤ 2 * (1 - qY) + (1 - 2 * qX) * eNeg := by
    by_cases hlt : qX < 2⁻¹
    · have hmul : (1 - 2 * qX) * e ≤ (1 - 2 * qX) * eNeg :=
        mul_le_mul_of_nonneg_left he_eNeg (by linarith)
      linarith
    · by_cases hgt : 2⁻¹ < qX
      · have heNeg_le : eNeg ≤ (2 * (1 - qY) - aMin) / (2 * qX - 1) := by
          change bernClassNegOptE qX qY qS1 R C ≤ _
          rw [bernClassNegOptE_def]; dsimp only
          simp only [hlt, hgt, ↓reduceIte]
          exact min_le_right _ _
        have hmul := (le_div_iff₀' (by linarith : 0 < 2 * qX - 1)).1 heNeg_le
        linarith
      · have hqx_half : 1 - 2 * qX = 0 := by linarith
        rw [hqx_half] at ha_p2 ⊢
        linarith
  have hneg_e_mem : (-e) ∈ {x : ℝ | x ≤ 0 ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have h1 : qY - qX * (-e) = p 1 + p 3 := by linarith
    have h2 : qY + (1 - qX) * (-e) = p 0 + p 3 := by linarith
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hneg_eNeg_mem : (-eNeg) ∈ {x : ℝ | x ≤ 0 ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have heNeg_aNeg : eNeg ≤ aNeg := bernClassNegOptE_le_alphaNegMax qX qY qS1 R C
    have h1qXe : (1 - qX) * eNeg ≤ qY :=
      (le_div_iff₀' h1qX).1
        (heNeg_aNeg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hqXe : qX * eNeg ≤ 1 - qY :=
      (le_div_iff₀' hqX0).1
        (heNeg_aNeg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    refine ⟨by linarith, ⟨by nlinarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
  have hF_mono := bernF_monotoneOn_nonpos hqX0.le hqX1.le hqY0 hqY1
    hneg_eNeg_mem hneg_e_mem (by linarith)
  rw [bernMECBR4Obj_eq_sub_bernF hmarg]
  have hd_eq : p 0 - p 1 = -e := by ring
  rw [hd_eq]
  exact ⟨⟨hC_ge, haMin_bound, heNeg0, heNeg_p3, heNeg_p2⟩, by linarith⟩

end PrivateBranchAnalysis

section MainExactClosedFormTheorems

/-- Exact closed-form evaluation of `iMECBRCBernoulli4` (Eq. `\eqref{MEC_B_R_C}`) for all
$0 < q_X < 1$, $0 \le q_Y \le 1$, $0 \le q_{S_1} \le 1$, and $R, C \in \mathbb{R}$. -/
theorem iMECBRCBernoulli4_eq_exactClosedForm {qX qY qS1 : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) (R C : ℝ) :
    iMECBRCBernoulli4 qX qY qS1 R C = bernMECBRCExactClosedForm qX qY qS1 R C := by
  classical
  rw [iMECBRCBernoulli4_def]
  set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
    v = bernMECBR4Obj qX qY p}
  have hbdd : BddAbove T := iMECBRCBernoulli4_bddAbove hqX0.le hqX1.le
  by_cases hpos : bernClassPosFeasible qX qY qS1 R C
  · obtain ⟨p_pos, hp_pos, hobj_pos⟩ :=
      bernClassPosFeasible_witness hqX0 hqX1 hqS0 hqS1 hpos
    by_cases hneg : bernClassNegFeasible qX qY qS1 R C
    · obtain ⟨p_neg, hp_neg, hobj_neg⟩ :=
        bernClassNegFeasible_witness hqX0 hqX1 hqS0 hqS1 hneg
      rw [bernMECBRCExactClosedForm_of_pos_neg hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_pos, hp_pos, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).2.trans
            (le_max_left _ _)
        · exact (neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).2.trans
            (le_max_right _ _)
      · refine max_le ?_ ?_
        · exact le_csSup hbdd ⟨p_pos, hp_pos, hobj_pos.symm⟩
        · exact le_csSup hbdd ⟨p_neg, hp_neg, hobj_neg.symm⟩
    · rw [bernMECBRCExactClosedForm_of_pos_only hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_pos, hp_pos, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).2
        · exact (hneg (neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).1).elim
      · exact le_csSup hbdd ⟨p_pos, hp_pos, hobj_pos.symm⟩
  · by_cases hneg : bernClassNegFeasible qX qY qS1 R C
    · obtain ⟨p_neg, hp_neg, hobj_neg⟩ :=
        bernClassNegFeasible_witness hqX0 hqX1 hqS0 hqS1 hneg
      rw [bernMECBRCExactClosedForm_of_neg_only hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_neg, hp_neg, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (hpos (pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).1).elim
        · exact (neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).2
      · exact le_csSup hbdd ⟨p_neg, hp_neg, hobj_neg.symm⟩
    · rw [bernMECBRCExactClosedForm_of_not_feas hpos hneg]
      have hemp : T = ∅ := by
        ext v
        simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p hp _
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact hpos (pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).1
        · exact hneg (neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).1
      rw [hemp, Real.sSup_empty]

/-- Exact closed-form evaluation of `iMECBRCCondU` on Bernoulli marginals and BSC label channel
for all $0 < q_X < 1$ and arbitrary $q_Y, q_{S_1} \in [0, 1]$, $R, C \in \mathbb{R}$. -/
theorem iMECBRCCondU_bernPMF_eq_exactClosedForm
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) < 1) (R C : ℝ) :
    iMECBRCCondU (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      bernMECBRCExactClosedForm (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
  (iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4 qX qY qS1 hqX0 hqX1 R C).trans
    (iMECBRCBernoulli4_eq_exactClosedForm hqX0 hqX1 qY.2.1 qY.2.2 qS1.2.1 qS1.2.2 R C)

/-- When $a_{\min}(C) \le \alpha_{\mathrm{pos},\max}$ and $C \ge H_b(q_{S_1})$, the exact
positive-branch parameter `bernClassPosOptD` simplifies to `bernClassAlphaPosMax` and
`bernClassPosFeasible` holds. -/
lemma bernClassPosOptD_eq_alphaPosMax_of_le {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hC : Real.binEntropy qS1 ≤ C)
    (hle : bernClassAlphaMin qX qS1 C ≤ bernClassAlphaPosMax qX qY R) :
    bernClassPosOptD qX qY qS1 R C = bernClassAlphaPosMax qX qY R ∧
      bernClassPosFeasible qX qY qS1 R C := by
  set aMin := bernClassAlphaMin qX qS1 C
  set aPos := bernClassAlphaPosMax qX qY R
  have haPos1 : aPos ≤ 1 := min_le_left _ _
  have haPosR : aPos ≤ R / Real.binEntropy qX := (min_le_right _ _).trans (min_le_left _ _)
  have haPos_qX : aPos ≤ qY / qX :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haPos_1qX : aPos ≤ (1 - qY) / (1 - qX) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqXa : qX * aPos ≤ qY := (le_div_iff₀' hqX0).1 haPos_qX
  have h1qXa : (1 - qX) * aPos ≤ 1 - qY := (le_div_iff₀' (sub_pos.2 hqX1)).1 haPos_1qX
  have haMin0 : 0 ≤ aMin := bernClassAlphaMin_nonneg qX qS1 C
  have haPos0 : 0 ≤ aPos := haMin0.trans hle
  have hd_eq : bernClassPosOptD qX qY qS1 R C = aPos := by
    rw [bernClassPosOptD_def]
    dsimp only
    split_ifs with hlt hgt
    · refine min_eq_left ?_
      rw [le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)]
      linarith
    · refine min_eq_left ?_
      rw [le_div_iff₀' (by linarith : 0 < 2 * qX - 1)]
      linarith
    · rfl
  refine ⟨hd_eq, ?_⟩
  rw [bernClassPosFeasible_def]
  dsimp only
  rw [hd_eq]
  exact ⟨hC, le_min (hle.trans haPos1) (hle.trans haPosR), haPos0, by linarith, by linarith⟩

/-- Symmetric simplification on the negative branch: when
$a_{\min}(C) \le \alpha_{\mathrm{neg},\max}$ and $C \ge H_b(q_{S_1})$,
`bernClassNegOptE` simplifies to `bernClassAlphaNegMax` and `bernClassNegFeasible` holds. -/
lemma bernClassNegOptE_eq_alphaNegMax_of_le {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hC : Real.binEntropy qS1 ≤ C)
    (hle : bernClassAlphaMin qX qS1 C ≤ bernClassAlphaNegMax qX qY R) :
    bernClassNegOptE qX qY qS1 R C = bernClassAlphaNegMax qX qY R ∧
      bernClassNegFeasible qX qY qS1 R C := by
  set aMin := bernClassAlphaMin qX qS1 C
  set aNeg := bernClassAlphaNegMax qX qY R
  have haNeg1 : aNeg ≤ 1 := min_le_left _ _
  have haNegR : aNeg ≤ R / Real.binEntropy qX := (min_le_right _ _).trans (min_le_left _ _)
  have haNeg_1qX : aNeg ≤ qY / (1 - qX) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haNeg_qX : aNeg ≤ (1 - qY) / qX :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1qXa : (1 - qX) * aNeg ≤ qY := (le_div_iff₀' (sub_pos.2 hqX1)).1 haNeg_1qX
  have hqXa : qX * aNeg ≤ 1 - qY := (le_div_iff₀' hqX0).1 haNeg_qX
  have haMin0 : 0 ≤ aMin := bernClassAlphaMin_nonneg qX qS1 C
  have haNeg0 : 0 ≤ aNeg := haMin0.trans hle
  have he_eq : bernClassNegOptE qX qY qS1 R C = aNeg := by
    rw [bernClassNegOptE_def]
    dsimp only
    split_ifs with hlt hgt
    · refine min_eq_left ?_
      rw [le_div_iff₀' (by linarith : 0 < 1 - 2 * qX)]
      linarith
    · refine min_eq_left ?_
      rw [le_div_iff₀' (by linarith : 0 < 2 * qX - 1)]
      linarith
    · rfl
  refine ⟨he_eq, ?_⟩
  rw [bernClassNegFeasible_def]
  dsimp only
  rw [he_eq]
  exact ⟨hC, le_min (hle.trans haNeg1) (hle.trans haNegR), haNeg0, by linarith, by linarith⟩

/-- In the high-budget regime $C \ge H_b(m)$ (where $H(S) = H_b(q_S) = H_b(m)$), every coupling
for `MECBRFeasible` automatically satisfies $H(S \mid Y) \le C$, so Definition 2's `iMECBRC`
reduces unconditionally to `iMECBR`. -/
theorem iMECBRC_bernPMF_eq_iMECBR_of_entropy_le
    (qX qY qS1 : unitInterval) {R C : ℝ}
    (hC : Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≤ C) :
    iMECBRC (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      iMECBR (bernPMF qX) (bernPMF qY) R := by
  classical
  let Kchan : DiscreteChannel Bool Bool := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  rw [iMECBRC_def, iMECBR_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun U ↦ exists_congr fun _ ↦ exists_congr fun Z ↦ exists_congr fun _ ↦
    exists_congr fun pUXZY ↦ and_congr_left fun _ ↦ ?_
  constructor
  · exact fun h ↦ h.1
  · intro hfeas
    refine ⟨hfeas, ?_⟩
    have hX := hfeas.1.1
    have hS_marg : (((extendWithLabel pUXZY Kchan).map
        (fun t ↦ (t.2.2.2.2, t.2.2.2.1))).map Prod.fst) =
        PMF.ofFintype (fun s : Bool ↦
          if s then ENNReal.ofReal (bscMarginalProb (qX : ℝ) (qS1 : ℝ))
          else ENNReal.ofReal (bernClassificationM (qX : ℝ) (qS1 : ℝ))) (by
          rw [Fintype.sum_bool, bscMarginalProb_eq_one_sub_m]
          simp only [↓reduceIte, Bool.false_eq_true]
          have hm := bernClassificationM_mem_Icc qX.2.1 qX.2.2 qS1.2.1 qS1.2.2
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hm.2) hm.1, sub_add_cancel,
            ENNReal.ofReal_one]) := by
      ext s
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype, PMF.ofFintype_apply]
      dsimp only [Function.comp_def]
      have hxs : ∀ x : Bool, pUXZY.map (fun t ↦ t.2.1) x = bernPMF qX x :=
        fun x ↦ DFunLike.congr_fun hX x
      have hsplit : (∑ t : U × Bool × Z × Bool × Bool,
          if s = t.2.2.2.2 then extendWithLabel pUXZY Kchan t else 0) =
          bernPMF qX true * Kchan true s + bernPMF qX false * Kchan false s := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, extendWithLabel_apply]
        have hstep : (∑ u : U, ∑ x : Bool, ∑ z : Z, ∑ y : Bool, ∑ s' : Bool,
            if s = s' then pUXZY (u, x, z, y) * Kchan x s' else 0) =
            ∑ x : Bool, (∑ u : U, ∑ z : Z, ∑ y : Bool, pUXZY (u, x, z, y)) *
              Kchan x s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Fintype.sum_bool]
          cases s <;> simp
        have hsum_x : ∀ x : Bool,
            (∑ u : U, ∑ z : Z, ∑ y : Bool, pUXZY (u, x, z, y)) = bernPMF qX x := by
          intro x
          rw [← hxs x, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          symm
          rw [Finset.sum_comm]
          refine (Finset.sum_eq_single x (fun a _ hxa ↦ Finset.sum_eq_zero fun u _ ↦
            Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y _ ↦ by
              simp [hxa.symm]) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦
            Finset.sum_congr rfl fun y _ ↦ by simp
        rw [hstep, Fintype.sum_bool, hsum_x true, hsum_x false]
      trans (bernPMF qX true * Kchan true s + bernPMF qX false * Kchan false s)
      · convert hsplit
      cases s
      · simp only [Kchan, Bool.false_eq_true, ↓reduceIte, bernPMF_true, bernPMF_false,
          binarySymmetricChannel_apply, bernClassificationM_def]
        rw [← ENNReal.ofReal_mul qX.2.1, ← ENNReal.ofReal_mul (sub_nonneg.2 qX.2.2),
          ← ENNReal.ofReal_add (mul_nonneg qX.2.1 qS1.2.1)
            (mul_nonneg (sub_nonneg.2 qX.2.2) (sub_nonneg.2 qS1.2.2))]
        congr 1; ring
      · simp only [Kchan, ↓reduceIte, bernPMF_true, bernPMF_false,
          binarySymmetricChannel_apply, Bool.true_eq_false, bscMarginalProb_def]
        rw [← ENNReal.ofReal_mul qX.2.1, ← ENNReal.ofReal_mul (sub_nonneg.2 qX.2.2),
          ← ENNReal.ofReal_add (mul_nonneg qX.2.1 (sub_nonneg.2 qS1.2.2))
            (mul_nonneg (sub_nonneg.2 qX.2.2) qS1.2.1)]
        congr 1; ring
    have hcond_le : pmfCondEntropy
        ((extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) ≤
        Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) := by
      refine (pmfCondEntropy_le_shannonEntropy _).trans ?_
      rw [hS_marg, pmfShannonEntropyReal_def, Fintype.sum_bool, PMF.ofFintype_apply,
        PMF.ofFintype_apply]
      have hm := bernClassificationM_mem_Icc qX.2.1 qX.2.2 qS1.2.1 qS1.2.2
      simp only [↓reduceIte, Bool.false_eq_true, bscMarginalProb_eq_one_sub_m]
      rw [ENNReal.toReal_ofReal (sub_nonneg.2 hm.2), ENNReal.toReal_ofReal hm.1,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    exact hcond_le.trans hC

/-- Theorem 3 large-rate regime: for $0 < q_X, q_Y \le 1/2$, when
$R \ge H_b(q_X) \min\{q_Y/q_X, (1 - q_Y)/(1 - q_X)\}$ and $C \ge H_b(m)$, both `iMECBRC` and
`iMECBRCCondU` equal the positive-branch closed form `bernMECBRPosClosedForm qX qY R` (matching
Branch 5's unconstrained formula in `\eqref{eq:MEC_B_R_C}`). -/
theorem iMECBRC_bernPMF_eq_posClosedForm_of_large_rate_and_budget
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) ≤ 2⁻¹)
    (hqY0 : 0 < (qY : ℝ)) (hqY1 : (qY : ℝ) ≤ 2⁻¹) {R C : ℝ}
    (hR : Real.binEntropy (qX : ℝ) *
      min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) ≤ R)
    (hC : Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≤ C) :
    iMECBRC (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R :=
  (iMECBRC_bernPMF_eq_iMECBR_of_entropy_le qX qY qS1 hC).trans
    (iMECBR_bernPMF_eq_posClosedForm_of_large_rate qX qY hqX0 hqX1 hqY0 hqY1 hR)

end MainExactClosedFormTheorems

end Papers.arxiv_2605_09833
