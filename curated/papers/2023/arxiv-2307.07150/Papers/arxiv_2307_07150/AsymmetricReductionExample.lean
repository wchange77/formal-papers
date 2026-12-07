module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Ashutosh Nayyar, "Optimal
   Symmetric Strategies in Multi-Agent Systems with Decentralized Information",
   arXiv:2307.07150 (v1), https://arxiv.org/abs/2307.07150. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07150.AsymmetricReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Section IV Example 2: Asymmetric Reduced Strategies from Symmetric Full-History Strategies

This module formalizes under standard Lean axioms the explicit two-stage binary two-agent
counterexample of Section IV, Example 2 showing that the conditional-probability reduction from
`infoP1b` to `infoP1c` applied to a symmetric full-history strategy pair $(g, g)$ can yield strictly
asymmetric reduced current-local-state strategies $(\bar{g}^1, \bar{g}^2)$.

## Main declarations

- `Papers.arxiv_2307_07150.example2Team`: two-stage binary-state binary-action team model.
- `Papers.arxiv_2307_07150.example2Strategy`: symmetric local-history behavioral strategy
  parameterized by $(\alpha, \beta) \in [0, 1]^2$.
- `Papers.arxiv_2307_07150.example2Comm₂`: stage $t = 1$ common history $C_2 = (a, b)$.
- `Papers.arxiv_2307_07150.example2_pos_agent1`, `Papers.arxiv_2307_07150.example2_pos_agent2`:
  strict positivity of the stage-$1$ conditioning events $(X^i_2 = 0, C_2 = (a, b))$ for
  $0 < \alpha + \beta < 2$.
- `Papers.arxiv_2307_07150.example2_reducedStrategy₁_toReal`,
  `Papers.arxiv_2307_07150.example2_reducedStrategy₂_toReal`: closed-form formulas
  $\frac{\alpha^2 + \beta^2}{\alpha + \beta}$ and
  $\frac{\alpha + \beta - \alpha^2 - \beta^2}{2 - \alpha - \beta}$.
- `Papers.arxiv_2307_07150.example2_reducedStrategy₁_quarter_half`,
  `Papers.arxiv_2307_07150.example2_reducedStrategy₂_quarter_half`,
  `Papers.arxiv_2307_07150.example2_reducedStrategy_ne_quarter_half`: explicit separation
  $5/12 \ne 7/20$ at $(\alpha, \beta) = (1/4, 1/2)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.07150v1`):

- Section IV, Example 2 & Equations (15)–(16) (`\eqref{eq:expresssion1}`,
  `\eqref{eq:expresssion2}`, `main.tex:580-620`): `example2Team`, `example2Strategy`,
  `example2Comm₂`, `example2_pos_agent1`, `example2_pos_agent2`,
  `example2_reducedStrategy₁_toReal`, `example2_reducedStrategy₂_toReal`,
  `example2_reducedStrategy₁_quarter_half`, `example2_reducedStrategy₂_quarter_half`,
  `example2_reducedStrategy_ne_quarter_half`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

section Example2

/-- Two-stage two-agent binary-state binary-action team with trivial shared state (`Unit`), binary
action space `Fin 2` (`0` representing $a$ and `1` representing $b$), and independent symmetric
$\mathrm{Bernoulli}(1/2)$ initial and stage local states. -/
@[simps]
noncomputable def example2Team : DecentralizedTeam Unit (Fin 2) (Fin 2) Unit (Fin 2) where
  initShared := PMF.pure ()
  initLocal := (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2)
    (by norm_num) (by norm_num)).toPMF
  distShared := PMF.pure ()
  distLocal := (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2)
    (by norm_num) (by norm_num)).toPMF
  stepShared _ _ _ _ := ()
  stepLocal _ _ _ _ w := w
  stageCost _ _ _ := 0

/-- Symmetric local-history behavioral strategy in `example2Team` over horizon $T = 2$: at $t = 0$,
action `0` ($a$) is chosen with probability $\alpha$ when $X^i_1 = 0$ and $\beta$ when $X^i_1 = 1$;
at $t = 1$, action `0` ($a$) is chosen with probability $\alpha$ when $X^i_1 = X^i_2$ and $\beta$
when $X^i_1 \ne X^i_2$. -/
noncomputable def example2Strategy (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    AgentStrategy (LocalHistory (Fin 2)) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2
  | ⟨0, _⟩, x₁, _ =>
      if x₁ = 0 then (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF
      else (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF
  | ⟨1, _⟩, (x₁, x₂), _ =>
      if x₁ = x₂ then (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF
      else (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF

/-- Common history realization $C_2 = (U^1_1, U^2_1) = (a, b)$ at stage $t = 1$ in `example2Team`.
-/
def example2Comm₂ : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) 1 :=
  ((), ((), (0, 1)))

private lemma example2Team_initLocal_apply (x : Fin 2) :
    example2Team.initLocal x = ENNReal.ofReal (1 / 2) := by
  rw [example2Team_initLocal, ProbabilityTheory.IsProbDist.toPMF_apply]
  fin_cases x
  · rw [Fin.zero_eta, ProbabilityTheory.binaryPrior_zero]
  · change ENNReal.ofReal (ProbabilityTheory.binaryPrior (1 / 2) 1) = _
    rw [ProbabilityTheory.binaryPrior_one]; norm_num

private lemma example2Team_distLocal_map_id_apply (x : Fin 2) :
    (example2Team.distLocal.map fun w : Fin 2 ↦ w) x = ENNReal.ofReal (1 / 2) := by
  change (example2Team.distLocal.map id) x = ENNReal.ofReal (1 / 2)
  rw [PMF.map_id, example2Team_distLocal, ProbabilityTheory.IsProbDist.toPMF_apply]
  fin_cases x
  · rw [Fin.zero_eta, ProbabilityTheory.binaryPrior_zero]
  · change ENNReal.ofReal (ProbabilityTheory.binaryPrior (1 / 2) 1) = _
    rw [ProbabilityTheory.binaryPrior_one]; norm_num

private lemma sharedWeight_example2Comm₂ :
    sharedWeight example2Team 1 example2Comm₂ = 1 := by
  rw [example2Comm₂, sharedWeight_succ, sharedWeight_zero, example2Team_initShared,
    PMF.pure_apply, ite_eq_left (hc := rfl)]
  have h1 : (example2Team.distShared.map
      (example2Team.stepShared 0
        (currentShared (t := 0) (R := fun _ ↦ Unit × (Fin 2 × Fin 2)) ()) (0, 1))) () = 1 := by
    rw [PMF.map_apply, tsum_fintype]
    simp [example2Team]
  rw [h1, mul_one]

private lemma example2_bin_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF 0 = ENNReal.ofReal p := by
  rw [ProbabilityTheory.IsProbDist.toPMF_apply, ProbabilityTheory.binaryPrior_zero]

private lemma example2_bin_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF 1 = ENNReal.ofReal (1 - p) := by
  rw [ProbabilityTheory.IsProbDist.toPMF_apply, ProbabilityTheory.binaryPrior_one]

private lemma example2Strategy_step0_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₁ : Fin 2) :
    example2Strategy α β hα0 hα1 hβ0 hβ1 ⟨0, by omega⟩ x₁ () 0 =
      ENNReal.ofReal (if x₁ = 0 then α else β) := by
  fin_cases x₁
  · change (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF 0 = _
    rw [example2_bin_zero α hα0 hα1]; rfl
  · change (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF 0 = _
    rw [example2_bin_zero β hβ0 hβ1]; rfl

private lemma example2Strategy_step0_one (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₁ : Fin 2) :
    example2Strategy α β hα0 hα1 hβ0 hβ1 ⟨0, by omega⟩ x₁ () 1 =
      ENNReal.ofReal (if x₁ = 0 then 1 - α else 1 - β) := by
  fin_cases x₁
  · change (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF 1 = _
    rw [example2_bin_one α hα0 hα1]; rfl
  · change (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF 1 = _
    rw [example2_bin_one β hβ0 hβ1]; rfl

private lemma example2Strategy_step1_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₁ x₂ : Fin 2) :
    example2Strategy α β hα0 hα1 hβ0 hβ1 ⟨1, by omega⟩ (x₁, x₂) example2Comm₂ 0 =
      ENNReal.ofReal (if x₁ = x₂ then α else β) := by
  by_cases h : x₁ = x₂
  · change (if x₁ = x₂ then (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF
      else (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF) 0 = _
    rw [ite_eq_left (hc := h), example2_bin_zero α hα0 hα1, ite_eq_left (hc := h)]
  · change (if x₁ = x₂ then (ProbabilityTheory.isProbDist_binaryPrior hα0 hα1).toPMF
      else (ProbabilityTheory.isProbDist_binaryPrior hβ0 hβ1).toPMF) 0 = _
    rw [ite_eq_right (hnc := h), example2_bin_zero β hβ0 hβ1, ite_eq_right (hnc := h)]

private lemma weightP1b₁_example2_step1 (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₁ x₂ : Fin 2) :
    weightP1b₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega)
        (x₁, x₂) example2Comm₂ =
      ENNReal.ofReal ((1 / 4) * if x₁ = 0 then α else β) := by
  rw [example2Comm₂, weightP1b₁_succ, weightP1b₁_zero, example2Team_initLocal_apply,
    example2Strategy_step0_zero]
  have hstep :
      (example2Team.distLocal.map
        (example2Team.stepLocal 0 (currentLocal (t := 0) x₁)
          (currentShared (t := 0) (R := fun _ ↦ Unit × (Fin 2 × Fin 2)) ()) (0, 1)))
        x₂ = ENNReal.ofReal (1 / 2) :=
    example2Team_distLocal_map_id_apply x₂
  rw [hstep]
  have hif : 0 ≤ if x₁ = 0 then α else β := by split_ifs <;> assumption
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma weightP1b₂_example2_step1 (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₁ x₂ : Fin 2) :
    weightP1b₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega)
        (x₁, x₂) example2Comm₂ =
      ENNReal.ofReal ((1 / 4) * if x₁ = 0 then 1 - α else 1 - β) := by
  rw [example2Comm₂, weightP1b₂_succ, weightP1b₂_zero, example2Team_initLocal_apply,
    example2Strategy_step0_one]
  have hstep :
      (example2Team.distLocal.map
        (example2Team.stepLocal 0 (currentLocal (t := 0) x₁)
          (currentShared (t := 0) (R := fun _ ↦ Unit × (Fin 2 × Fin 2)) ()) (0, 1)))
        x₂ = ENNReal.ofReal (1 / 2) :=
    example2Team_distLocal_map_id_apply x₂
  rw [hstep]
  have hif : 0 ≤ if x₁ = 0 then 1 - α else 1 - β := by split_ifs <;> linarith
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma sum_localHistory_one_eq_0 (f : LocalHistory (Fin 2) 1 → ℝ≥0∞) :
    (∑ p : LocalHistory (Fin 2) 1,
      @ite ℝ≥0∞ (currentLocal p = 0) (Classical.propDecidable _) (f p) 0) =
      f (0, 0) + f (1, 0) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue]
  have h00 : currentLocal (t := 1) ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have h01 : currentLocal (t := 1) ((0 : Fin 2), (1 : Fin 2)) = 1 := rfl
  have h10 : currentLocal (t := 1) ((1 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have h11 : currentLocal (t := 1) ((1 : Fin 2), (1 : Fin 2)) = 1 := rfl
  rw [h00, h01, h10, h11]
  simp

private lemma actionWeight₁_example2_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    actionWeight₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
      0 example2Comm₂ 0 = ENNReal.ofReal ((α ^ 2 + β ^ 2) / 4) := by
  classical
  rw [actionWeight₁_eq, tsum_fintype, sum_localHistory_one_eq_0]
  rw [weightP1b₁_example2_step1, weightP1b₁_example2_step1,
    example2Strategy_step1_zero, example2Strategy_step1_zero]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have hα' : 0 ≤ (1 / 4 : ℝ) * α := by nlinarith
  have hβ' : 0 ≤ (1 / 4 : ℝ) * β := by nlinarith
  rw [← ENNReal.ofReal_mul hα', ← ENNReal.ofReal_mul hβ',
    ← ENNReal.ofReal_add (mul_nonneg hα' hα0) (mul_nonneg hβ' hβ0)]
  congr 1; ring

private lemma tsum_actionWeight₁_example2_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑' u₁ : Fin 2,
      actionWeight₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
        0 example2Comm₂ u₁) = ENNReal.ofReal ((α + β) / 4) := by
  classical
  rw [tsum_actionWeight₁_eq, tsum_fintype, sum_localHistory_one_eq_0]
  rw [weightP1b₁_example2_step1, weightP1b₁_example2_step1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1; ring

private lemma actionWeight₂_example2_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    actionWeight₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
      0 example2Comm₂ 0 = ENNReal.ofReal ((α + β - α ^ 2 - β ^ 2) / 4) := by
  classical
  rw [actionWeight₂_eq, tsum_fintype, sum_localHistory_one_eq_0]
  rw [weightP1b₂_example2_step1, weightP1b₂_example2_step1,
    example2Strategy_step1_zero, example2Strategy_step1_zero]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have h1α : 0 ≤ (1 / 4 : ℝ) * (1 - α) := by nlinarith
  have h1β : 0 ≤ (1 / 4 : ℝ) * (1 - β) := by nlinarith
  rw [← ENNReal.ofReal_mul h1α, ← ENNReal.ofReal_mul h1β,
    ← ENNReal.ofReal_add (mul_nonneg h1α hα0) (mul_nonneg h1β hβ0)]
  congr 1; ring

private lemma tsum_actionWeight₂_example2_zero (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑' u₂ : Fin 2,
      actionWeight₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
        0 example2Comm₂ u₂) = ENNReal.ofReal ((2 - α - β) / 4) := by
  classical
  rw [tsum_actionWeight₂_eq, tsum_fintype, sum_localHistory_one_eq_0]
  rw [weightP1b₂_example2_step1, weightP1b₂_example2_step1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1; ring

private lemma example2_sum_weightP1b₁ (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ p₁ : LocalHistory (Fin 2) 1,
      weightP1b₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega) p₁
        example2Comm₂) = ENNReal.ofReal ((α + β) / 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue]
  rw [weightP1b₁_example2_step1, weightP1b₁_example2_step1,
    weightP1b₁_example2_step1, weightP1b₁_example2_step1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have hα' : 0 ≤ (1 / 4 : ℝ) * α := by nlinarith
  have hβ' : 0 ≤ (1 / 4 : ℝ) * β := by nlinarith
  rw [← ENNReal.ofReal_add hα' hα', ← ENNReal.ofReal_add hβ' hβ',
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma example2_sum_weightP1b₂ (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ p₂ : LocalHistory (Fin 2) 1,
      weightP1b₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega) p₂
        example2Comm₂) = ENNReal.ofReal ((2 - α - β) / 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue]
  rw [weightP1b₂_example2_step1, weightP1b₂_example2_step1,
    weightP1b₂_example2_step1, weightP1b₂_example2_step1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have h1α : 0 ≤ (1 / 4 : ℝ) * (1 - α) := by nlinarith
  have h1β : 0 ≤ (1 / 4 : ℝ) * (1 - β) := by nlinarith
  rw [← ENNReal.ofReal_add h1α h1α, ← ENNReal.ofReal_add h1β h1β,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma pmf_map_equiv_ex2 {α β γ : Type*} (p : PMF α) (e : γ × β ≃ α)
    (f : α → γ) (hf : ∀ x, f (e x) = x.1) (c : γ) :
    (p.map f) c = ∑' b : β, p (e (c, b)) := by
  classical
  rw [PMF.map_apply, ← e.tsum_eq (fun a ↦ if c = f a then p a else 0),
    tsum_prod' (f := fun x : γ × β ↦ if c = f (e x) then p (e x) else 0),
    tsum_eq_single c]
  · refine tsum_congr fun b ↦ ?_
    rw [hf (c, b), ite_eq_left (hc := rfl)]
  · intro g hg
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    rw [hf (g, b), ite_eq_right (hnc := hg.symm)]

private lemma example2_stage1_sum_u {x₁ x₂ : Fin 2}
    (p : LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1) (α β : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ u : Fin 2 × Fin 2,
      stageFullPMF example2Team (infoP1b example2Team)
        (example2Strategy α β hα0 hα1 hβ0 hβ1)
        (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
        (((), x₁, x₂), p, example2Comm₂, u)) =
      if currentLocal p.1 = x₁ ∧ currentLocal p.2 = x₂ then
        weightP1b₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega) p.1
          example2Comm₂ *
          weightP1b₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) 1 (by omega) p.2
            example2Comm₂ else 0 := by
  let g := example2Strategy α β hα0 hα1 hβ0 hβ1
  rcases p with ⟨p₁, p₂⟩
  rw [Fintype.sum_prod_type]
  by_cases hp : currentLocal p₁ = x₁ ∧ currentLocal p₂ = x₂
  · rcases hp with ⟨hp₁, hp₂⟩
    have heq_x :
        (((), x₁, x₂) = (currentShared example2Comm₂, currentLocal p₁, currentLocal p₂)) := by
      simp [hp₁, hp₂]
    simp only [hp₁, hp₂, and_self, ↓reduceIte]
    have hu₂ : ∑ x : Fin 2, g ⟨1, by omega⟩ p₂ example2Comm₂ x = 1 := by
      simpa using (g ⟨1, by omega⟩ p₂ example2Comm₂).tsum_coe
    have hu₁ : ∑ x : Fin 2, g ⟨1, by omega⟩ p₁ example2Comm₂ x = 1 := by
      simpa using (g ⟨1, by omega⟩ p₁ example2Comm₂).tsum_coe
    have hterm : ∀ u₁ u₂ : Fin 2,
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), x₁, x₂), (p₁, p₂), example2Comm₂, (u₁, u₂)) =
          (weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ *
            g ⟨1, by omega⟩ p₁ example2Comm₂ u₁) *
            (weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ *
              g ⟨1, by omega⟩ p₂ example2Comm₂ u₂) := fun u₁ u₂ ↦ by
      rw [stageFullPMF_apply, rollout_infoP1b_eq_mul]; dsimp only
      rw [sharedWeight_example2Comm₂, ite_eq_left (hc := heq_x), one_mul, one_mul]; ac_rfl
    have hsum : (∑ u₁ : Fin 2, ∑ u₂ : Fin 2,
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), x₁, x₂), (p₁, p₂), example2Comm₂, (u₁, u₂))) =
        ∑ u₁ : Fin 2, ∑ u₂ : Fin 2,
          (weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ *
            g ⟨1, by omega⟩ p₁ example2Comm₂ u₁) *
            (weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ *
              g ⟨1, by omega⟩ p₂ example2Comm₂ u₂) :=
      Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ hterm u₁ u₂
    rw [hsum]
    have hinner : ∀ u₁ : Fin 2,
        (∑ u₂ : Fin 2,
          (weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ *
            g ⟨1, by omega⟩ p₁ example2Comm₂ u₁) *
            (weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ *
              g ⟨1, by omega⟩ p₂ example2Comm₂ u₂)) =
          (weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ *
            g ⟨1, by omega⟩ p₁ example2Comm₂ u₁) *
            weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ := fun u₁ ↦ by
      simp_rw [← Finset.mul_sum, hu₂, mul_one]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [← Finset.mul_sum, hu₁, mul_one]
  · have hne_x : ¬ (((), x₁, x₂) =
        (currentShared example2Comm₂, currentLocal p₁, currentLocal p₂)) :=
      fun h ↦ hp ⟨(congrArg (fun q ↦ q.2.1) h).symm, (congrArg (fun q ↦ q.2.2) h).symm⟩
    rw [ite_eq_right (hnc := hp)]
    refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
    rw [stageFullPMF_apply, rollout_infoP1b_eq_mul]; dsimp only
    rw [ite_eq_right (hnc := hne_x), zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]

/-- When $0 < \alpha + \beta < 2$, the event $(X^1_2 = 0, C_2 = (a, b))$ at stage $t = 1$ has
strictly positive probability under `(example2Strategy α β ..., example2Strategy α β ...)`. -/
theorem example2_pos_agent1 (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpos : 0 < α + β) (hlt : α + β < 2) :
    ((stageFullPMF example2Team (infoP1b example2Team)
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩).map
        fun q ↦ (q.1.2.1, q.2.2.1)) (0, example2Comm₂) ≠ 0 := by
  let g := example2Strategy α β hα0 hα1 hβ0 hβ1
  have hmap := pmf_map_equiv_ex2
    (stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩)
    { toFun := fun q ↦ ((q.2.1, q.1.1, q.2.2.1), q.2.2.2.1, q.1.2, q.2.2.2.2)
      invFun := fun q ↦ ((q.1.2.1, q.2.2.1), (q.1.1, q.1.2.2, q.2.1, q.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ ↦ rfl }
    (fun q ↦ (q.1.2.1, q.2.2.1)) (fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl) (0, example2Comm₂)
  rw [hmap, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hrew : ∀ x₂ : Fin 2,
      (∑ y : (LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1) × (Fin 2 × Fin 2),
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), 0, x₂), y.1, example2Comm₂, y.2)) =
        ∑ p : LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1,
          if currentLocal p.1 = 0 ∧ currentLocal p.2 = x₂ then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0 := fun x₂ ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ example2_stage1_sum_u p α β hα0 hα1 hβ0 hβ1
  change (∑ x₂ : Fin 2,
      ∑ y : (LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1) × (Fin 2 × Fin 2),
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), 0, x₂), y.1, example2Comm₂, y.2)) ≠ 0
  simp_rw [hrew, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  have hcollapse :
      (∑ p : LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1,
        ((if currentLocal p.1 = 0 ∧ currentLocal p.2 = 0 then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0) +
          (if currentLocal p.1 = 0 ∧ currentLocal p.2 = 1 then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0))) =
        (∑ p₁ : LocalHistory (Fin 2) 1,
            if currentLocal p₁ = 0 then
              weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ else 0) *
          (∑ p₂ : LocalHistory (Fin 2) 1,
            weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_add_distrib]
    by_cases hp₁ : currentLocal p₁ = 0
    · simp only [hp₁, true_and, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨q₂, y₂⟩ _ ↦ ?_
      have hy : currentLocal (t := 1) (q₂, y₂) = y₂ := rfl
      rw [hy]
      fin_cases y₂ <;> simp
    · simp [hp₁]
  have hp₁_val :
      (∑ p₁ : LocalHistory (Fin 2) 1,
          if currentLocal p₁ = 0 then
            weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂ else 0) =
        ENNReal.ofReal ((α + β) / 4) := by
    simpa [tsum_fintype] using
      (tsum_actionWeight₁_eq example2Team g ⟨1, by omega⟩ 0 example2Comm₂).symm.trans
        (tsum_actionWeight₁_example2_zero α β hα0 hα1 hβ0 hβ1)
  rw [hcollapse, hp₁_val, example2_sum_weightP1b₂ α β hα0 hα1 hβ0 hβ1,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by linarith) (by linarith)))

/-- When $0 < \alpha + \beta < 2$, the event $(X^2_2 = 0, C_2 = (a, b))$ at stage $t = 1$ has
strictly positive probability under `(example2Strategy α β ..., example2Strategy α β ...)`. -/
theorem example2_pos_agent2 (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpos : 0 < α + β) (hlt : α + β < 2) :
    ((stageFullPMF example2Team (infoP1b example2Team)
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩).map
        fun q ↦ (q.1.2.2, q.2.2.1)) (0, example2Comm₂) ≠ 0 := by
  let g := example2Strategy α β hα0 hα1 hβ0 hβ1
  have hmap := pmf_map_equiv_ex2
    (stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩)
    { toFun := fun q ↦ ((q.2.1, q.2.2.1, q.1.1), q.2.2.2.1, q.1.2, q.2.2.2.2)
      invFun := fun q ↦ ((q.1.2.2, q.2.2.1), (q.1.1, q.1.2.1, q.2.1, q.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ ↦ rfl }
    (fun q ↦ (q.1.2.2, q.2.2.1)) (fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl) (0, example2Comm₂)
  rw [hmap, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hrew : ∀ x₁ : Fin 2,
      (∑ y : (LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1) × (Fin 2 × Fin 2),
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), x₁, 0), y.1, example2Comm₂, y.2)) =
        ∑ p : LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1,
          if currentLocal p.1 = x₁ ∧ currentLocal p.2 = 0 then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0 := fun x₁ ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ example2_stage1_sum_u p α β hα0 hα1 hβ0 hβ1
  change (∑ x₁ : Fin 2,
      ∑ y : (LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1) × (Fin 2 × Fin 2),
        stageFullPMF example2Team (infoP1b example2Team) g g ⟨1, by omega⟩
          (((), x₁, 0), y.1, example2Comm₂, y.2)) ≠ 0
  simp_rw [hrew, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  have hcollapse :
      (∑ p : LocalHistory (Fin 2) 1 × LocalHistory (Fin 2) 1,
        ((if currentLocal p.1 = 0 ∧ currentLocal p.2 = 0 then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0) +
          (if currentLocal p.1 = 1 ∧ currentLocal p.2 = 0 then
            weightP1b₁ example2Team g 1 (by omega) p.1 example2Comm₂ *
              weightP1b₂ example2Team g 1 (by omega) p.2 example2Comm₂ else 0))) =
        (∑ p₁ : LocalHistory (Fin 2) 1,
            weightP1b₁ example2Team g 1 (by omega) p₁ example2Comm₂) *
          (∑ p₂ : LocalHistory (Fin 2) 1,
            if currentLocal p₂ = 0 then
              weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨q₁, y₁⟩ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases h2 : currentLocal p₂ = 0
    · have hy : currentLocal (t := 1) (q₁, y₁) = y₁ := rfl
      change (if currentLocal (t := 1) (q₁, y₁) = 0 ∧ currentLocal p₂ = 0 then _ else 0) +
          (if currentLocal (t := 1) (q₁, y₁) = 1 ∧ currentLocal p₂ = 0 then _ else 0) = _
      rw [hy]
      fin_cases y₁ <;> simp [h2]
    · simp [h2]
  have hp₂_val :
      (∑ p₂ : LocalHistory (Fin 2) 1,
          if currentLocal p₂ = 0 then
            weightP1b₂ example2Team g 1 (by omega) p₂ example2Comm₂ else 0) =
        ENNReal.ofReal ((2 - α - β) / 4) := by
    simpa [tsum_fintype] using
      (tsum_actionWeight₂_eq example2Team g ⟨1, by omega⟩ 0 example2Comm₂).symm.trans
        (tsum_actionWeight₂_example2_zero α β hα0 hα1 hβ0 hβ1)
  rw [hcollapse, example2_sum_weightP1b₁ α β hα0 hα1 hβ0 hβ1, hp₂_val,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by linarith) (by linarith)))

/-- Closed-form conditional probability of action `0` ($a$) for agent $1$ at stage $t = 1$ given
$X^1_2 = 0$ and $C_2 = (a, b)$: for $0 < \alpha + \beta < 2$, this equals
$\frac{\alpha^2 + \beta^2}{\alpha + \beta}$. -/
theorem example2_reducedStrategy₁_toReal (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpos : 0 < α + β) (hlt : α + β < 2) :
    (reducedStrategy₁ example2Team
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      ⟨1, by omega⟩ 0 example2Comm₂ 0).toReal =
      (α ^ 2 + β ^ 2) / (α + β) := by
  let _ := hlt
  have hw0 :
      (∑' u₁ : Fin 2,
        actionWeight₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
          0 example2Comm₂ u₁) ≠ 0 := by
    rw [tsum_actionWeight₁_example2_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hnorm :
      reducedStrategy₁ example2Team
        (example2Strategy α β hα0 hα1 hβ0 hβ1)
        (example2Strategy α β hα0 hα1 hβ0 hβ1)
        ⟨1, by omega⟩ 0 example2Comm₂ =
        PMF.normalize
          (actionWeight₁ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
            0 example2Comm₂)
          hw0
          (tsum_actionWeight₁_ne_top example2Team
            (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩ 0 example2Comm₂) :=
    reducedStrategy₁_eq_normalize example2Team _ _ ⟨1, by omega⟩ 0 example2Comm₂ hw0
  rw [hnorm, PMF.normalize_apply, actionWeight₁_example2_zero,
    tsum_actionWeight₁_example2_zero, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))]
  field_simp

/-- Closed-form conditional probability of action `0` ($a$) for agent $2$ at stage $t = 1$ given
$X^2_2 = 0$ and $C_2 = (a, b)$: for $0 < \alpha + \beta < 2$, this equals
$\frac{\alpha + \beta - \alpha^2 - \beta^2}{2 - \alpha - \beta}$. -/
theorem example2_reducedStrategy₂_toReal (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpos : 0 < α + β) (hlt : α + β < 2) :
    (reducedStrategy₂ example2Team
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      (example2Strategy α β hα0 hα1 hβ0 hβ1)
      ⟨1, by omega⟩ 0 example2Comm₂ 0).toReal =
      (α + β - α ^ 2 - β ^ 2) / (2 - α - β) := by
  let _ := hpos
  have hw0 :
      (∑' u₂ : Fin 2,
        actionWeight₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
          0 example2Comm₂ u₂) ≠ 0 := by
    rw [tsum_actionWeight₂_example2_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hnorm :
      reducedStrategy₂ example2Team
        (example2Strategy α β hα0 hα1 hβ0 hβ1)
        (example2Strategy α β hα0 hα1 hβ0 hβ1)
        ⟨1, by omega⟩ 0 example2Comm₂ =
        PMF.normalize
          (actionWeight₂ example2Team (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩
            0 example2Comm₂)
          hw0
          (tsum_actionWeight₂_ne_top example2Team
            (example2Strategy α β hα0 hα1 hβ0 hβ1) ⟨1, by omega⟩ 0 example2Comm₂) :=
    reducedStrategy₂_eq_normalize example2Team _ _ ⟨1, by omega⟩ 0 example2Comm₂ hw0
  have hnum_nonneg : 0 ≤ (α + β - α ^ 2 - β ^ 2) / 4 := by nlinarith
  rw [hnorm, PMF.normalize_apply, actionWeight₂_example2_zero,
    tsum_actionWeight₂_example2_zero, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.toReal_ofReal (div_nonneg hnum_nonneg (by linarith))]
  field_simp

/-- At $\alpha = 1 / 4$ and $\beta = 1 / 2$, agent $1$'s reduced action probability at
$(X^1_2 = 0, C_2 = (a, b))$ equals $5 / 12$. -/
theorem example2_reducedStrategy₁_quarter_half :
    (reducedStrategy₁ example2Team
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ⟨1, by omega⟩ 0 example2Comm₂ 0).toReal = 5 / 12 := by
  rw [example2_reducedStrategy₁_toReal (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At $\alpha = 1 / 4$ and $\beta = 1 / 2$, agent $2$'s reduced action probability at
$(X^2_2 = 0, C_2 = (a, b))$ equals $7 / 20$. -/
theorem example2_reducedStrategy₂_quarter_half :
    (reducedStrategy₂ example2Team
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ⟨1, by omega⟩ 0 example2Comm₂ 0).toReal = 7 / 20 := by
  rw [example2_reducedStrategy₂_toReal (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At $\alpha = 1 / 4$ and $\beta = 1 / 2$, the reduced strategies $\bar{g}^1$ and $\bar{g}^2$
induced by the symmetric full-history strategy pair $(g, g)$ are distinct (`reducedStrategy₁ ≠
reducedStrategy₂`). -/
theorem example2_reducedStrategy_ne_quarter_half :
    reducedStrategy₁ example2Team
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ≠
    reducedStrategy₂ example2Team
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (example2Strategy (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) :=
  fun h ↦ by
    have hval := congrArg
      (fun s : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2 ↦
        (s ⟨1, by omega⟩ 0 example2Comm₂ 0).toReal) h
    rw [example2_reducedStrategy₁_quarter_half, example2_reducedStrategy₂_quarter_half] at hval
    norm_num at hval

end Example2

end Papers.arxiv_2307_07150
