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

public import Papers.arxiv_2307_07150.FactoredDP
public import Papers.arxiv_2307_07150.AsymmetricReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Specialized Uncontrolled i.i.d. Local Dynamics: Counterexample and Repaired Equivalences

This module formalizes under standard Lean axioms decentralized two-agent stochastic teams with
uncontrolled independent and identically distributed local states: an explicit $T = 2$
counterexample separating `infoP1b` from `infoP1c` under action-sharing, equivalence on `infoP1b`
and `infoP1c` for $T \le 1$, and product-belief prescription marginalization and dynamic-programming
equivalence under unobserved-action common information (`infoUnobsHist` vs `infoUnobsLocal`).

## Main declarations

- `Papers.arxiv_2307_07150.lemma5CounterexampleTeam`,
  `Papers.arxiv_2307_07150.lemma5_half_le_expectedCost_infoP1c`,
  `Papers.arxiv_2307_07150.lemma5OptStrategyP1c`,
  `Papers.arxiv_2307_07150.lemma5SymStrategyP1b`,
  `Papers.arxiv_2307_07150.lemma5_optimalExpectedCost_infoP1b_lt_infoP1c`,
  `Papers.arxiv_2307_07150.lemma5_not_isOptimalSymmetric_liftStrategyP1cToP1b`: $T = 2$ team
  separating `infoP1b` ($1/4$) from `infoP1c` ($1/2$).
- `Papers.arxiv_2307_07150.descendStrategyP1bToP1cOfLeOne`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_liftStrategyP1cToP1b_iff_of_le_one`,
  `Papers.arxiv_2307_07150.optimalExpectedCost_infoP1b_eq_infoP1c_of_le_one`: equivalence on
  `infoP1b` and `infoP1c` when $T \le 1$.
- `Papers.arxiv_2307_07150.iidHistoryPMF`, `Papers.arxiv_2307_07150.marginalizePresc`,
  `Papers.arxiv_2307_07150.liftPrescCurrentLocal`,
  `Papers.arxiv_2307_07150.mul_marginalizePresc_apply`,
  `Papers.arxiv_2307_07150.stepExpectedCost_iidHistoryPMF_eq_marginalizePresc`: product prior
  $\alpha^{1:t}$, division-free prescription marginalization, and stage cost preservation.
- `Papers.arxiv_2307_07150.infoUnobsHist`, `Papers.arxiv_2307_07150.infoUnobsLocal`,
  `Papers.arxiv_2307_07150.liftStrategyUnobsLocalToHist`,
  `Papers.arxiv_2307_07150.beliefUpdate_infoUnobsHist_iid`,
  `Papers.arxiv_2307_07150.dpValue_infoUnobsHist_eq_infoUnobsLocal`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff`,
  `Papers.arxiv_2307_07150.optimalExpectedCost_infoUnobsHist_eq_infoUnobsLocal`: unobserved-action
  common-information structures and repaired equivalences.

## Source correspondence

Source files: `main.tex` (`main.tex:813-828`, Section IV-A-2,
Lemma 5) and `appendix_dyn.tex`
(`appendix_dyn.tex:1-39`, Appendix IV, `arXiv:2307.07150v1`).

## Formalization Notes

In `arXiv:2307.07150v1`, Lemma 5 (`\label{theorem:sp_dyn}`, `main.tex:819-826`) and Appendix IV
(`appendix_dyn.tex:2`) treat the coordinator's belief on $X^i_{1:t}$ in Problem P1b under
uncontrolled i.i.d. local states with law $\alpha$ and no shared state as the product prior
$\alpha^{1:t}$. Because common information $C_t = (X^0_{1:t}, U_{1:t-1})$ in `infoP1b` and `infoP1c`
records past actions, informative stage-$1$ actions make the coordinator's posterior beliefs on
$X^1_1$ and $X^2_1$ asymmetric whenever $U^1_1 \ne U^2_1$, allowing symmetric strategies in
`infoP1b` to break symmetry at stage $2$ (`1/4 < 1/2` on `lemma5CounterexampleTeam`). Equivalence
holds for $T \le 1$ on `infoP1b`/`infoP1c` and for all $T$ when common information omits actions
(`infoUnobsHist` vs `infoUnobsLocal`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

private noncomputable def halfPMF : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF

private lemma toReal_halfPMF (x : Fin 2) : (halfPMF x).toReal = 1 / 2 := by
  fin_cases x <;> simp [halfPMF]
  norm_num

private lemma pmf_map_injective_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]; · simp
  · intro a' ha'; simp [hf.eq_iff, ha'.symm]

private lemma pmf_map_eq_zero_of_forall_ne {α β : Type*} (p : PMF α) {f : α → β} {b : β}
    (hb : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hb a)

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := p.map_const b

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → PMF β) (k : β → ℝ) :
    (∑ b : β, ((μ.bind f) b).toReal * k b) =
      ∑ a : α, (μ a).toReal * ∑ b : β, (f a b).toReal * k b := by
  have h1 : ∀ b : β, ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    · exact fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]

private lemma sum_toReal_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (k : β → ℝ) :
    (∑ b : β, ((μ.map f) b).toReal * k b) = ∑ a : α, (μ a).toReal * k (f a) := by
  classical
  rw [← PMF.bind_pure_comp, sum_toReal_bind_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg ((μ a).toReal * ·) ?_
  rw [Finset.sum_eq_single (f a)] <;> simp +contextual

/-! ### Part 1: Two-Stage Action-Shared Counterexample (`infoP1b` vs `infoP1c`) -/

/-- Binary-state, binary-action team with trivial shared state (`Unit`), uniform i.i.d. uncontrolled
local states on `Fin 2`, zero stage-$0$ cost, and stage-$1$ collision cost
$\mathbf{1}_{\{U^1_2 = U^2_2\}}$. -/
@[simps initShared distShared stepShared stepLocal]
noncomputable def lemma5CounterexampleTeam :
    DecentralizedTeam Unit (Fin 2) (Fin 2) Unit (Fin 2) where
  initShared := PMF.pure ()
  initLocal :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  distShared := PMF.pure ()
  distLocal :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  stepShared _ _ _ _ := ()
  stepLocal _ _ _ _ w := w
  stageCost
    | 0, _, _ => 0
    | _ + 1, _, u => if u.1 = u.2 then 1 else 0

@[simp, grind =] lemma lemma5CounterexampleTeam_stageCost_zero (x : Unit × Fin 2 × Fin 2)
    (u : Fin 2 × Fin 2) : lemma5CounterexampleTeam.stageCost 0 x u = 0 := rfl

@[simp, grind =] lemma lemma5CounterexampleTeam_stageCost_succ (t : ℕ) (x : Unit × Fin 2 × Fin 2)
    (u : Fin 2 × Fin 2) :
    lemma5CounterexampleTeam.stageCost (t + 1) x u = if u.1 = u.2 then 1 else 0 := rfl

/-- The shared state carrier `Unit` of `lemma5CounterexampleTeam` is a subsingleton. -/
theorem lemma5CounterexampleTeam_shared_subsingleton : Subsingleton Unit := inferInstance

/-- Local transitions of `lemma5CounterexampleTeam` are uncontrolled i.i.d. with law `initLocal`. -/
theorem lemma5CounterexampleTeam_iid_local (t : ℕ) (x : Fin 2) (x₀ : Unit) (u : Fin 2 × Fin 2) :
    lemma5CounterexampleTeam.distLocal.map (lemma5CounterexampleTeam.stepLocal t x x₀ u) =
      lemma5CounterexampleTeam.initLocal := PMF.map_id _

private lemma toReal_counterexample_distPMF (w : Unit × Fin 2 × Fin 2) :
    (lemma5CounterexampleTeam.distPMF w).toReal = 1 / 4 := by
  rcases w with ⟨⟨⟩, w₁, w₂⟩
  rw [DecentralizedTeam.distPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (PMF.pure () ()).toReal * (halfPMF w₁).toReal * (halfPMF w₂).toReal = 1 / 4
  rw [toReal_halfPMF, toReal_halfPMF]; simp; norm_num

private lemma toReal_counterexample_initStatePMF (x : Unit × Fin 2 × Fin 2) :
    (lemma5CounterexampleTeam.initStatePMF x).toReal = 1 / 4 := toReal_counterexample_distPMF x

private lemma counterexample_expectedCost_eq_stage1 {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} [∀ t, Fintype (Priv t)] [Fintype InitComm] [∀ t, Finite (Incr t)]
    (I : InfoStructure Unit (Fin 2) (Fin 2) Unit (Fin 2) Priv InitComm Incr)
    (g : AgentStrategy Priv InitComm Incr (Fin 2) 2) :
    expectedCost lemma5CounterexampleTeam I g g =
      ∑ q : (Unit × Fin 2 × Fin 2) × (Priv 0 × Priv 0) × HistoryPrefix InitComm Incr 0 ×
          (Fin 2 × Fin 2),
        (stageFullPMF lemma5CounterexampleTeam I g g 0 q).toReal *
          ∑ w : Unit × Fin 2 × Fin 2, (lemma5CounterexampleTeam.distPMF w).toReal *
            ∑ v₁ : Fin 2, (g 1 (I.stepPriv₁ 0 q.1 q.2.1 q.2.2.2 w)
                (q.2.2.1, I.stepIncr 0 q.1 q.2.1 q.2.2.2 w) v₁).toReal *
              ∑ v₂ : Fin 2, (g 1 (I.stepPriv₂ 0 q.1 q.2.1 q.2.2.2 w)
                  (q.2.2.1, I.stepIncr 0 q.1 q.2.1 q.2.2.2 w) v₂).toReal *
                (if v₁ = v₂ then 1 else 0) := by
  classical
  have hIncr : ∀ t, Fintype (Incr t) := fun t ↦ Fintype.ofFinite (Incr t)
  rw [expectedCost_def, Fin.sum_univ_two]; dsimp only [Fin.val_zero, Fin.val_one]
  have h0 : (∑ xu : (Unit × Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (stageStateActionPMF lemma5CounterexampleTeam I g g 0 xu).toReal *
        lemma5CounterexampleTeam.stageCost 0 xu.1 xu.2) = 0 := by simp
  rw [h0, zero_add, stageStateActionPMF_eq_rollout_bind]
  change (∑ xu : (Unit × Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (((rollout lemma5CounterexampleTeam I g g 1 (by decide)).bind fun ⟨x, p, c⟩ ↦
        (g 1 p.1 c).bind fun v₁ ↦ (g 1 p.2 c).map fun v₂ ↦ (x, (v₁, v₂))) xu).toReal *
        lemma5CounterexampleTeam.stageCost 1 xu.1 xu.2) = _
  rw [rollout_succ_eq_stageFullPMF_bind, PMF.bind_bind, sum_toReal_bind_mul]
  refine Finset.sum_congr rfl fun ⟨x, p, c, u⟩ _ ↦ congrArg (_ * ·) ?_
  rw [PMF.bind_map, sum_toReal_bind_mul]; refine Finset.sum_congr rfl fun w _ ↦ congrArg (_ * ·) ?_
  dsimp only [Function.comp_def]
  rw [sum_toReal_bind_mul]; refine Finset.sum_congr rfl fun v₁ _ ↦ congrArg (_ * ·) ?_
  rw [sum_toReal_map_mul]; rfl

private lemma counterexample_stage1_inner_infoP1c_ge_half
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2)
    (c₁ : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) 1) :
    1 / 2 ≤ ∑ w : Unit × Fin 2 × Fin 2, (lemma5CounterexampleTeam.distPMF w).toReal *
      ∑ v₁ : Fin 2, (h 1 w.2.1 c₁ v₁).toReal *
        ∑ v₂ : Fin 2, (h 1 w.2.2 c₁ v₂).toReal * (if v₁ = v₂ then 1 else 0) := by
  simp_rw [toReal_counterexample_distPMF]
  rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hs : ∀ x : Fin 2, (h 1 x c₁ 1).toReal = 1 - (h 1 x c₁ 0).toReal := fun x ↦ by
    have hsum := (h 1 x c₁).sum_toReal_eq_one; rw [Fin.sum_univ_two] at hsum; linarith
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero,
    zero_add, hs]
  nlinarith [sq_nonneg ((h 1 0 c₁ 0).toReal + (h 1 1 c₁ 0).toReal - 1)]

/-- Every symmetric strategy in `infoP1c` on `lemma5CounterexampleTeam` ($T = 2$) has expected cost
at least $1/2$. -/
theorem lemma5_half_le_expectedCost_infoP1c
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    1 / 2 ≤
      expectedCost lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam) (T := 2) h h := by
  rw [counterexample_expectedCost_eq_stage1]
  let μ := stageFullPMF lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam) h h 0
  calc (1 / 2 : ℝ) = ∑ q, (μ q).toReal * (1 / 2) := by
        rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
        (counterexample_stage1_inner_infoP1c_ge_half h (q.2.2.1, ((), q.2.2.2)))
        ENNReal.toReal_nonneg

/-- Uniform randomization strategy in `infoP1c` on `lemma5CounterexampleTeam` ($T = 2$). -/
noncomputable def lemma5OptStrategyP1c :
    AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2 :=
  fun _ _ _ ↦
    (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF

lemma lemma5OptStrategyP1c_def : lemma5OptStrategyP1c = fun _ _ _ ↦
    (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF := rfl

@[simp, grind =] lemma toReal_lemma5OptStrategyP1c_apply (t : Fin 2) (x : Fin 2)
    (c : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) t.val) (u : Fin 2) :
    (lemma5OptStrategyP1c t x c u).toReal = 1 / 2 := toReal_halfPMF u

/-- `lemma5OptStrategyP1c` achieves expected cost $1/2$ in `infoP1c` on `lemma5CounterexampleTeam`.
-/
theorem lemma5_expectedCost_optStrategyP1c :
    expectedCost lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam)
      lemma5OptStrategyP1c lemma5OptStrategyP1c = 1 / 2 := by
  rw [counterexample_expectedCost_eq_stage1]
  have hinner : ∀ c₁ : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) 1,
      (∑ w : Unit × Fin 2 × Fin 2, (lemma5CounterexampleTeam.distPMF w).toReal *
        ∑ v₁ : Fin 2, (lemma5OptStrategyP1c 1 w.2.1 c₁ v₁).toReal *
          ∑ v₂ : Fin 2, (lemma5OptStrategyP1c 1 w.2.2 c₁ v₂).toReal *
            (if v₁ = v₂ then 1 else 0)) = 1 / 2 := fun _ ↦ by
    simp_rw [toReal_counterexample_distPMF, toReal_lemma5OptStrategyP1c_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  simp only [infoP1c_stepPriv₁, infoP1c_stepPriv₂, infoP1c_stepIncr,
    lemma5CounterexampleTeam_stepLocal, lemma5CounterexampleTeam_stepShared, hinner]
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- `lemma5OptStrategyP1c` is optimal symmetric in `infoP1c` on `lemma5CounterexampleTeam`. -/
theorem lemma5_isOptimalSymmetric_optStrategyP1c :
    IsOptimalSymmetric lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam)
      lemma5OptStrategyP1c := fun h ↦ by
  rw [lemma5_expectedCost_optStrategyP1c]; exact lemma5_half_le_expectedCost_infoP1c h

/-- Symmetric full-history strategy in `infoP1b` on `lemma5CounterexampleTeam` ($T = 2$) reporting
$U^i_1 = X^i_1$ at stage $0$, playing $X^i_1$ at stage $1$ when $U^1_1 \ne U^2_1$, and randomizing
uniformly otherwise. -/
noncomputable def lemma5SymStrategyP1b :
    AgentStrategy (LocalHistory (Fin 2)) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2
  | ⟨0, _⟩, x₁, _ => PMF.pure x₁
  | ⟨1, _⟩, (x₁, _), (_, (_, (u₁, u₂))) =>
      if u₁ ≠ u₂ then PMF.pure x₁
      else (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2)
        (by norm_num) (by norm_num)).toPMF

@[simp, grind =] lemma lemma5SymStrategyP1b_zero (x₁ : Fin 2) (c : Unit) :
    lemma5SymStrategyP1b 0 x₁ c = PMF.pure x₁ := rfl

@[simp, grind =] lemma lemma5SymStrategyP1b_one (x₁ x₂ : Fin 2) (c₀ u₀ : Unit) (u₁ u₂ : Fin 2) :
    lemma5SymStrategyP1b 1 (x₁, x₂) (c₀, (u₀, (u₁, u₂))) =
      if u₁ ≠ u₂ then PMF.pure x₁
      else (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2)
        (by norm_num) (by norm_num)).toPMF := rfl

/-- `lemma5SymStrategyP1b` achieves expected cost $1/4$ in `infoP1b` on `lemma5CounterexampleTeam`.
-/
theorem lemma5_expectedCost_symStrategyP1b :
    expectedCost lemma5CounterexampleTeam (infoP1b lemma5CounterexampleTeam)
      lemma5SymStrategyP1b lemma5SymStrategyP1b = 1 / 4 := by
  rw [counterexample_expectedCost_eq_stage1]
  have hinner : ∀ (p₁ p₂ : Fin 2) (c₁ : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) 1),
      (∑ w : Unit × Fin 2 × Fin 2, (lemma5CounterexampleTeam.distPMF w).toReal *
        ∑ v₁ : Fin 2, (lemma5SymStrategyP1b 1 (p₁, w.2.1) c₁ v₁).toReal *
          ∑ v₂ : Fin 2, (lemma5SymStrategyP1b 1 (p₂, w.2.2) c₁ v₂).toReal *
            (if v₁ = v₂ then 1 else 0)) =
      ∑ v₁ : Fin 2, (lemma5SymStrategyP1b 1 (p₁, 0) c₁ v₁).toReal *
        ∑ v₂ : Fin 2, (lemma5SymStrategyP1b 1 (p₂, 0) c₁ v₂).toReal *
          (if v₁ = v₂ then 1 else 0) := fun p₁ p₂ c₁ ↦ by
    have h1 : ∀ x w : Fin 2, lemma5SymStrategyP1b 1 (x, w) c₁ = lemma5SymStrategyP1b 1 (x, 0) c₁ :=
      fun _ _ ↦ rfl
    simp_rw [h1, ← Finset.sum_mul, lemma5CounterexampleTeam.distPMF.sum_toReal_eq_one, one_mul]
  simp only [infoP1b_stepPriv₁, infoP1b_stepPriv₂, infoP1b_stepIncr,
    lemma5CounterexampleTeam_stepLocal, lemma5CounterexampleTeam_stepShared, hinner]
  rw [stageFullPMF_def]; dsimp only [Fin.val_zero]
  rw [rollout_zero, sum_toReal_bind_mul]
  simp_rw [sum_toReal_map_mul, sum_toReal_bind_mul, sum_toReal_map_mul]
  simp only [infoP1b_initPriv₁, infoP1b_initPriv₂, infoP1b_initComm,
    lemma5SymStrategyP1b_zero, toReal_counterexample_initStatePMF]
  change (∑ x : Unit × Fin 2 × Fin 2, (1 / 4 : ℝ) *
      ∑ u₁ : Fin 2, (PMF.pure x.2.1 u₁).toReal * ∑ u₂ : Fin 2, (PMF.pure x.2.2 u₂).toReal *
        ∑ v₁ : Fin 2, ((if u₁ ≠ u₂ then PMF.pure x.2.1 else halfPMF) v₁).toReal *
          ∑ v₂ : Fin 2, ((if u₁ ≠ u₂ then PMF.pure x.2.2 else halfPMF) v₂).toReal *
            (if v₁ = v₂ then 1 else 0)) = 1 / 4
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [PMF.pure_apply, toReal_halfPMF]

/-- Every optimal symmetric strategy in `infoP1b` achieves strictly lower expected cost than every
optimal symmetric strategy in `infoP1c` on `lemma5CounterexampleTeam` ($T = 2$). -/
theorem lemma5_optimalExpectedCost_infoP1b_lt_infoP1c
    {g_b : AgentStrategy (LocalHistory (Fin 2)) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2}
    {g_c : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2}
    (hg_b : IsOptimalSymmetric lemma5CounterexampleTeam (infoP1b lemma5CounterexampleTeam) g_b)
    (hg_c : IsOptimalSymmetric lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam) g_c) :
    expectedCost lemma5CounterexampleTeam (infoP1b lemma5CounterexampleTeam) g_b g_b <
      expectedCost lemma5CounterexampleTeam (infoP1c lemma5CounterexampleTeam) g_c g_c := by
  have hb := (hg_b lemma5SymStrategyP1b).trans_eq lemma5_expectedCost_symStrategyP1b
  have hc := (hg_c.expectedCost_eq lemma5_isOptimalSymmetric_optStrategyP1c).trans
    lemma5_expectedCost_optStrategyP1c
  linarith

/-- No strategy in `infoP1c` lifts to an optimal symmetric strategy in `infoP1b` on
`lemma5CounterexampleTeam` ($T = 2$). -/
theorem lemma5_not_isOptimalSymmetric_liftStrategyP1cToP1b_forall
    (g_c : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    ¬ IsOptimalSymmetric lemma5CounterexampleTeam (infoP1b lemma5CounterexampleTeam)
        (liftStrategyP1cToP1b g_c) := by
  intro hopt; have hle := hopt lemma5SymStrategyP1b
  rw [expectedCost_liftStrategyP1cToP1b_eq, lemma5_expectedCost_symStrategyP1b] at hle
  linarith [lemma5_half_le_expectedCost_infoP1c g_c]

/-- `liftStrategyP1cToP1b lemma5OptStrategyP1c` is not optimal symmetric in `infoP1b` on
`lemma5CounterexampleTeam` ($T = 2$). -/
theorem lemma5_not_isOptimalSymmetric_liftStrategyP1cToP1b :
    ¬ IsOptimalSymmetric lemma5CounterexampleTeam (infoP1b lemma5CounterexampleTeam)
        (liftStrategyP1cToP1b lemma5OptStrategyP1c) :=
  lemma5_not_isOptimalSymmetric_liftStrategyP1cToP1b_forall lemma5OptStrategyP1c

/-! ### Part 2.1: Horizon $T \le 1$ Equivalence on `infoP1b` and `infoP1c` -/

section HorizonLeOne

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Reinterprets a strategy in `infoP1b` over horizon $T \le 1$ as a strategy in `infoP1c`. -/
def descendStrategyP1bToP1cOfLeOne {T : ℕ} (hT : T ≤ 1)
    (g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T
  | ⟨0, h0⟩, x, c => g_b ⟨0, h0⟩ x c
  | ⟨_ + 1, hn⟩, _, _ => absurd hn (by omega)

@[simp, grind =] lemma descendStrategyP1bToP1cOfLeOne_zero {T : ℕ} (hT : T ≤ 1) (h0 : 0 < T)
    (g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (x : X) (c : X₀) :
    descendStrategyP1bToP1cOfLeOne hT g_b ⟨0, h0⟩ x c = g_b ⟨0, h0⟩ x c := rfl

@[simp, grind =] lemma liftStrategyP1cToP1b_descendStrategyP1bToP1cOfLeOne {T : ℕ} (hT : T ≤ 1)
    (g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    liftStrategyP1cToP1b (descendStrategyP1bToP1cOfLeOne hT g_b) = g_b := by
  ext ⟨n, hn⟩ p c; cases n with | zero => rfl | succ _ => omega

@[simp, grind =] lemma descendStrategyP1bToP1cOfLeOne_liftStrategyP1cToP1b {T : ℕ} (hT : T ≤ 1)
    (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    descendStrategyP1bToP1cOfLeOne hT (liftStrategyP1cToP1b g_c) = g_c := by
  ext ⟨n, hn⟩ x c; cases n with | zero => rfl | succ _ => omega

/-- For horizon $T \le 1$, lifting from `infoP1c` to `infoP1b` preserves and reflects symmetric
optimality. -/
theorem isOptimalSymmetric_liftStrategyP1cToP1b_iff_of_le_one
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (hT : T ≤ 1)
    (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    IsOptimalSymmetric M (infoP1b M) (liftStrategyP1cToP1b g_c) ↔
      IsOptimalSymmetric M (infoP1c M) g_c := by
  rw [isOptimalSymmetric_iff, isOptimalSymmetric_iff]
  refine ⟨fun hb h_c ↦ ?_, fun hc h_b ↦ ?_⟩
  · rw [← expectedCost_liftStrategyP1cToP1b_eq M g_c g_c,
      ← expectedCost_liftStrategyP1cToP1b_eq M h_c h_c]
    exact hb (liftStrategyP1cToP1b h_c)
  · rw [expectedCost_liftStrategyP1cToP1b_eq M g_c g_c,
      ← liftStrategyP1cToP1b_descendStrategyP1bToP1cOfLeOne hT h_b,
      expectedCost_liftStrategyP1cToP1b_eq M]
    exact hc (descendStrategyP1bToP1cOfLeOne hT h_b)

/-- For horizon $T \le 1$, optimal symmetric expected costs in `infoP1b` and `infoP1c` coincide. -/
theorem optimalExpectedCost_infoP1b_eq_infoP1c_of_le_one
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (hT : T ≤ 1)
    {g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hg_b : IsOptimalSymmetric M (infoP1b M) g_b)
    (hg_c : IsOptimalSymmetric M (infoP1c M) g_c) :
    expectedCost M (infoP1b M) g_b g_b = expectedCost M (infoP1c M) g_c g_c :=
  (hg_b.expectedCost_eq ((isOptimalSymmetric_liftStrategyP1cToP1b_iff_of_le_one M hT g_c).mpr
    hg_c)).trans (expectedCost_liftStrategyP1cToP1b_eq M g_c g_c)

end HorizonLeOne

/-! ### Part 2.2: Product Local-History Belief and Prescription Marginalization -/

section Marginalization

variable {X₀ X U W₀ W : Type*}

/-- Product distribution $\alpha^{1:t}$ on `LocalHistory X t` from $t + 1$ i.i.d. draws of $\alpha$.
-/
noncomputable def iidHistoryPMF (α : PMF X) : (t : ℕ) → PMF (LocalHistory X t)
  | 0 => α
  | t + 1 => (iidHistoryPMF α t).bind fun h ↦ α.map fun x ↦ (h, x)

@[simp, grind =] lemma iidHistoryPMF_zero (α : PMF X) : iidHistoryPMF α 0 = α := rfl

lemma iidHistoryPMF_succ (α : PMF X) (t : ℕ) :
    iidHistoryPMF α (t + 1) = (iidHistoryPMF α t).bind fun h ↦ α.map fun x ↦ (h, x) := rfl

@[grind =] lemma iidHistoryPMF_succ_apply (α : PMF X) (t : ℕ) (h : LocalHistory X t) (x : X) :
    iidHistoryPMF α (t + 1) (h, x) = iidHistoryPMF α t h * α x := by
  classical
  rw [iidHistoryPMF_succ, PMF.bind_apply, tsum_eq_single h]
  · exact congrArg _ (pmf_map_injective_apply α (fun _ _ hp ↦ (Prod.mk.inj hp).2) x)
  · intro h' hh'
    rw [pmf_map_eq_zero_of_forall_ne α fun _ hp ↦ hh' (Prod.mk.inj hp).1.symm, mul_zero]

/-- Marginalizes a local-history prescription $\gamma^b_t$ against $\alpha^{1:t-1}$ to obtain a
current-state prescription without division. -/
noncomputable def marginalizePresc (α : PMF X) :
    {t : ℕ} → Prescription (LocalHistory X) U t → Prescription (fun _ ↦ X) U t
  | 0, γb, x => γb x
  | t + 1, γb, x => (iidHistoryPMF α t).bind fun h ↦ γb (h, x)

@[simp, grind =] lemma marginalizePresc_zero (α : PMF X) (γb : Prescription (LocalHistory X) U 0)
    (x : X) : marginalizePresc (t := 0) α γb x = γb x := rfl

@[simp, grind =] lemma marginalizePresc_succ (α : PMF X) (t : ℕ)
    (γb : Prescription (LocalHistory X) U (t + 1)) (x : X) :
    marginalizePresc (t := t + 1) α γb x = (iidHistoryPMF α t).bind fun h ↦ γb (h, x) := rfl

/-- Lifts a current-state prescription $\gamma^c_t$ to `LocalHistory X t` via `currentLocal`. -/
def liftPrescCurrentLocal {t : ℕ} (γc : Prescription (fun _ ↦ X) U t) :
    Prescription (LocalHistory X) U t := fun p ↦ γc (currentLocal p)

lemma liftPrescCurrentLocal_def {t : ℕ} (γc : Prescription (fun _ ↦ X) U t) :
    liftPrescCurrentLocal γc = fun p ↦ γc (currentLocal p) := rfl

@[simp, grind =] lemma liftPrescCurrentLocal_apply {t : ℕ} (γc : Prescription (fun _ ↦ X) U t)
    (p : LocalHistory X t) : liftPrescCurrentLocal γc p = γc (currentLocal p) := rfl

@[simp, grind =] lemma marginalizePresc_liftPrescCurrentLocal (α : PMF X) {t : ℕ}
    (γc : Prescription (fun _ ↦ X) U t) :
    marginalizePresc α (liftPrescCurrentLocal γc) = γc := by
  cases t with
  | zero => rfl
  | succ _ => ext x u; simp [marginalizePresc_succ, liftPrescCurrentLocal_apply]

/-- Division-free marginalization equation
$\alpha(x)\,\gamma^c_t(x; u) = \sum_{p : \mathrm{currentLocal}(p) = x}
\alpha^{1:t}(p)\,\gamma^b_t(p; u)$ in `ℝ≥0∞`. -/
theorem mul_marginalizePresc_apply (α : PMF X) {t : ℕ} (γb : Prescription (LocalHistory X) U t)
    (x : X) (u : U) :
    α x * marginalizePresc α γb x u =
      ∑' p : LocalHistory X t,
        @ite ℝ≥0∞ (currentLocal p = x) (Classical.propDecidable _)
          (iidHistoryPMF α t p * γb p u) 0 := by
  classical
  cases t with
  | zero => rw [tsum_eq_single x] <;> simp +contextual
  | succ s =>
      rw [marginalizePresc_succ, PMF.bind_apply, ← ENNReal.tsum_mul_left,
        tsum_prod' (f := fun p : LocalHistory X s × X ↦
          if currentLocal (t := s + 1) p = x then iidHistoryPMF α (s + 1) p * γb p u else 0)]
      refine tsum_congr fun h ↦ ?_
      rw [tsum_eq_single x]
      · rw [currentLocal_succ, ite_eq_left (hc := rfl), iidHistoryPMF_succ_apply]; ac_rfl
      · intro y hy; simp [hy]

/-- Real-valued marginalization equation on finite local state spaces. -/
theorem toReal_mul_marginalizePresc_apply [Fintype X] (α : PMF X) {t : ℕ}
    (γb : Prescription (LocalHistory X) U t) (x : X) (u : U) :
    (α x).toReal * (marginalizePresc α γb x u).toReal =
      ∑ p : LocalHistory X t,
        @ite ℝ (currentLocal p = x) (Classical.propDecidable _)
          ((iidHistoryPMF α t p).toReal * (γb p u).toReal) 0 := by
  classical
  have h := congrArg ENNReal.toReal (mul_marginalizePresc_apply α γb x u)
  rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum] at h
  · refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_); split_ifs <;> simp [ENNReal.toReal_mul]
  · intro p _
    split_ifs
    · exact ENNReal.mul_ne_top ((iidHistoryPMF α t).apply_ne_top p) ((γb p).apply_ne_top u)
    · exact ENNReal.zero_ne_top

private lemma stepStateActionPMF_factoredAux {P : Type*} {t : ℕ} (loc : P → X) (x₀ : X₀)
    (π : PMF P) (γ : P → PMF U) :
    stepStateActionPMF (Priv := fun _ ↦ P) (t := t)
      (π.bind fun p₁ ↦ π.map fun p₂ ↦ ((x₀, loc p₁, loc p₂), (p₁, p₂))) γ =
      (π.bind fun p₁ ↦ (γ p₁).map fun u₁ ↦ (loc p₁, u₁)).bind fun xu₁ ↦
        (π.bind fun p₂ ↦ (γ p₂).map fun u₂ ↦ (loc p₂, u₂)).map fun xu₂ ↦
          ((x₀, xu₁.1, xu₂.1), (xu₁.2, xu₂.2)) := by
  rw [stepStateActionPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun p₁ ↦ PMF.bind_comm π (γ p₁) _)

/-- Under `iidHistoryPMF α t`, `stepStateActionPMF` for `γb` equals `stepStateActionPMF` under
`factoredBeliefLocal x₀ α α` for `marginalizePresc α γb`. -/
theorem stepStateActionPMF_iidHistoryPMF_eq_marginalizePresc (x₀ : X₀) (α : PMF X) {t : ℕ}
    (γb : Prescription (LocalHistory X) U t) :
    stepStateActionPMF (factoredBeliefHist x₀ (iidHistoryPMF α t) (iidHistoryPMF α t)) γb =
      stepStateActionPMF (factoredBeliefLocal (t := t) x₀ α α) (marginalizePresc α γb) := by
  cases t with
  | zero => rfl
  | succ s =>
      have hact : ((iidHistoryPMF α (s + 1)).bind fun p ↦
          (γb p).map fun u ↦ (currentLocal p, u)) =
          α.bind fun y ↦ (marginalizePresc α γb y).map fun u ↦ (y, u) := by
        rw [iidHistoryPMF_succ, PMF.bind_bind]
        simp_rw [PMF.bind_map, marginalizePresc_succ, PMF.map_bind]
        exact PMF.bind_comm _ _ _
      change stepStateActionPMF (Priv := fun _ ↦ LocalHistory X (s + 1)) (t := s + 1) _ γb =
        stepStateActionPMF (Priv := fun _ ↦ X) (t := s + 1) _ (marginalizePresc α γb)
      rw [factoredBeliefHist_def, factoredBeliefLocal_def,
        stepStateActionPMF_factoredAux (currentLocal (t := s + 1)) x₀,
        stepStateActionPMF_factoredAux (fun y : X ↦ y) x₀, hact]

/-- Stage expected cost preservation under `marginalizePresc` at `iidHistoryPMF M.initLocal t`. -/
theorem stepExpectedCost_iidHistoryPMF_eq_marginalizePresc [Fintype X₀] [Fintype X] [Fintype U]
    (M : DecentralizedTeam X₀ X U W₀ W) (x₀ : X₀) {t : ℕ}
    (γb : Prescription (LocalHistory X) U t) :
    stepExpectedCost M t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb =
    stepExpectedCost M t
      (factoredBeliefLocal x₀ M.initLocal M.initLocal) (marginalizePresc M.initLocal γb) := by
  simp only [stepExpectedCost_def, stepStateActionPMF_iidHistoryPMF_eq_marginalizePresc]

/-- Stage expected cost preservation under `liftPrescCurrentLocal` at `iidHistoryPMF M.initLocal t`.
-/
theorem stepExpectedCost_iidHistoryPMF_liftPrescCurrentLocal_eq
    [Fintype X₀] [Fintype X] [Fintype U] (M : DecentralizedTeam X₀ X U W₀ W) (x₀ : X₀) {t : ℕ}
    (γc : Prescription (fun _ ↦ X) U t) :
    stepExpectedCost M t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t))
      (liftPrescCurrentLocal γc) =
    stepExpectedCost M t (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc := by
  rw [stepExpectedCost_iidHistoryPMF_eq_marginalizePresc, marginalizePresc_liftPrescCurrentLocal]

end Marginalization

/-! ### Part 2.3: Unobserved-Action Common Information and Repaired Equivalence -/

/-- Unobserved-action full local-history information structure (`C_t = X^0_{1:t}`,
`P^i_t = X^i_{1:t}`). -/
@[simps] def infoUnobsHist {X₀ : Type u} {X U W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W) :
    InfoStructure X₀ X U W₀ W (LocalHistory X) X₀ (fun _ ↦ X₀) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := M.stepShared t x.1 u w.1
  stepPriv₁ t x p u w := (p.1, M.stepLocal t x.2.1 x.1 u w.2.1)
  stepPriv₂ t x p u w := (p.2, M.stepLocal t x.2.2 x.1 u w.2.2)

/-- Unobserved-action current-local-state information structure (`C_t = X^0_{1:t}`,
`P^i_t = X^i_t`). -/
@[simps] def infoUnobsLocal {X₀ : Type u} {X U W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W) :
    InfoStructure X₀ X U W₀ W (fun _ ↦ X) X₀ (fun _ ↦ X₀) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := M.stepShared t x.1 u w.1
  stepPriv₁ t x _ u w := M.stepLocal t x.2.1 x.1 u w.2.1
  stepPriv₂ t x _ u w := M.stepLocal t x.2.2 x.1 u w.2.2

/-- Lifts a strategy in `infoUnobsLocal` to `infoUnobsHist` via `currentLocal`. -/
def liftStrategyUnobsLocalToHist {X₀ : Type u} {X U : Type*} {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) :
    AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀) U T := fun t p c ↦ h t (currentLocal p) c

lemma liftStrategyUnobsLocalToHist_def {X₀ : Type u} {X U : Type*} {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) :
    liftStrategyUnobsLocalToHist h = fun t p c ↦ h t (currentLocal p) c := rfl

@[simp, grind =] lemma liftStrategyUnobsLocalToHist_apply {X₀ : Type u} {X U : Type*} {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) (t : Fin T) (p : LocalHistory X t.val)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀) t.val) :
    liftStrategyUnobsLocalToHist h t p c = h t (currentLocal p) c := rfl

section UnobservedDynamics

variable {X₀ : Type u} {X U W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Projecting local histories to current local states maps the `infoUnobsHist` rollout under lifted
strategies identically to the `infoUnobsLocal` rollout. -/
theorem rollout_liftStrategyUnobsLocalToHist_map {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) (t : ℕ) (ht : t ≤ T) :
    (rollout M (infoUnobsHist M)
      (liftStrategyUnobsLocalToHist h₁) (liftStrategyUnobsLocalToHist h₂) t ht).map
        (fun ⟨x, p, c⟩ ↦ (x, (currentLocal p.1, currentLocal p.2), c)) =
      rollout M (infoUnobsLocal M) h₁ h₂ t ht := by
  induction t with
  | zero => simp [PMF.map_comp, Function.comp_def]
  | succ s ih =>
      rw [rollout_succ, rollout_succ, ← ih (Nat.le_of_succ_le ht), PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun ⟨x, p, c⟩ ↦ by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def])

/-- `liftStrategyUnobsLocalToHist` preserves `stageStateActionPMF` for all teams. -/
@[simp, grind =] theorem stageStateActionPMF_liftStrategyUnobsLocalToHist_eq {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) (t : Fin T) :
    stageStateActionPMF M (infoUnobsHist M)
      (liftStrategyUnobsLocalToHist h₁) (liftStrategyUnobsLocalToHist h₂) t =
      stageStateActionPMF M (infoUnobsLocal M) h₁ h₂ t := by
  rw [stageStateActionPMF_eq_rollout_bind, stageStateActionPMF_eq_rollout_bind,
    ← rollout_liftStrategyUnobsLocalToHist_map M h₁ h₂ t.val (Nat.le_of_lt t.isLt), PMF.bind_map]
  rfl

/-- `liftStrategyUnobsLocalToHist` preserves `ennrealExpectedCost` on arbitrary discrete spaces. -/
@[simp, grind =] theorem ennrealExpectedCost_liftStrategyUnobsLocalToHist_eq {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) :
    ennrealExpectedCost M (infoUnobsHist M)
      (liftStrategyUnobsLocalToHist h₁) (liftStrategyUnobsLocalToHist h₂) =
      ennrealExpectedCost M (infoUnobsLocal M) h₁ h₂ := by simp [ennrealExpectedCost_def]

/-- `liftStrategyUnobsLocalToHist` preserves finite-space `expectedCost` for all teams. -/
@[simp, grind =] theorem expectedCost_liftStrategyUnobsLocalToHist_eq
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T) :
    expectedCost M (infoUnobsHist M)
      (liftStrategyUnobsLocalToHist h₁) (liftStrategyUnobsLocalToHist h₂) =
      expectedCost M (infoUnobsLocal M) h₁ h₂ :=
  expectedCost_eq_of_stageStateActionPMF_eq M (infoUnobsHist M) (infoUnobsLocal M)
    (liftStrategyUnobsLocalToHist h₁) (liftStrategyUnobsLocalToHist h₂) h₁ h₂
    (stageStateActionPMF_liftStrategyUnobsLocalToHist_eq M h₁ h₂)

private lemma initCommPMF_eq_initShared_aux {Priv : ℕ → Type*}
    (I : InfoStructure X₀ X U W₀ W Priv X₀ (fun _ ↦ X₀)) (hcomm : I.initComm = Prod.fst) :
    initCommPMF M I = M.initShared := by
  rw [initCommPMF_def, hcomm, DecentralizedTeam.initStatePMF_def, PMF.map_bind]
  have hconst : ∀ x₀ : X₀,
      ((M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₀, x₁, x₂)).map Prod.fst) =
        PMF.pure x₀ := fun x₀ ↦ by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const]
  simp_rw [hconst, PMF.bind_pure]

@[simp, grind =] lemma initCommPMF_infoUnobsHist : initCommPMF M (infoUnobsHist M) = M.initShared :=
  initCommPMF_eq_initShared_aux M (infoUnobsHist M) rfl

@[simp, grind =] lemma initCommPMF_infoUnobsLocal :
    initCommPMF M (infoUnobsLocal M) = M.initShared :=
  initCommPMF_eq_initShared_aux M (infoUnobsLocal M) rfl

private lemma initCoordBelief_unobs_apply {Priv : ℕ → Type*}
    (I : InfoStructure X₀ X U W₀ W Priv X₀ (fun _ ↦ X₀)) (e : Priv 0 ≃ X)
    (hcomm : ∀ x, I.initComm x = x.1)
    (hp₁ : ∀ x, I.initPriv₁ x = e.symm x.2.1) (hp₂ : ∀ x, I.initPriv₂ x = e.symm x.2.2)
    {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) (xp : BeliefState X₀ X Priv 0) :
    initCoordBelief M I c₀ xp =
      @ite ℝ≥0∞ (xp.1 = (c₀, e xp.2.1, e xp.2.2)) (Classical.propDecidable _)
        (M.initLocal (e xp.2.1) * M.initLocal (e xp.2.2)) 0 := by
  classical
  have hcomm_eq := initCommPMF_eq_initShared_aux M I (funext hcomm)
  have hc_ne : initCommPMF M I c₀ ≠ 0 := hcomm_eq ▸ (PMF.mem_support_iff _ _).mp hc₀
  rcases xp with ⟨x, p₁, p₂⟩
  rw [initCoordBelief_apply_of_ne_zero M I hc_ne, hcomm_eq]
  by_cases hx : x = (c₀, e p₁, e p₂)
  · subst hx; rw [ite_eq_left (hc := rfl), initBeliefCommPMF_def]
    have hinj : (M.initStatePMF.map fun y ↦ ((y, (I.initPriv₁ y, I.initPriv₂ y)), I.initComm y))
        (((c₀, e p₁, e p₂), (p₁, p₂)), c₀) = M.initStatePMF (c₀, e p₁, e p₂) := by
      rw [PMF.map_apply, tsum_eq_single (c₀, e p₁, e p₂)]
      · simp [hcomm, hp₁, hp₂]
      · intro y hy; simp [hy.symm]
    rw [hinj, DecentralizedTeam.initStatePMF_apply]
    calc (M.initShared c₀ * M.initLocal (e p₁) * M.initLocal (e p₂)) * (M.initShared c₀)⁻¹
        = (M.initShared c₀ * (M.initShared c₀)⁻¹) *
            (M.initLocal (e p₁) * M.initLocal (e p₂)) := by ac_rfl
      _ = M.initLocal (e p₁) * M.initLocal (e p₂) := by
          rw [ENNReal.mul_inv_cancel ((PMF.mem_support_iff _ _).mp hc₀)
            (M.initShared.apply_ne_top c₀), one_mul]
  · rw [ite_eq_right (hnc := hx), initBeliefCommPMF_def,
      pmf_map_eq_zero_of_forall_ne _ fun ⟨_, _, _⟩ h ↦ by
        simp only [hcomm, hp₁, hp₂, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, hp₁', hp₂'⟩, rfl⟩; exact hx (by rw [hp₁', hp₂']; simp), zero_mul]

/-- Initial coordinator belief at $t = 0$ under `infoUnobsLocal`. -/
theorem initCoordBelief_infoUnobsLocal_eq {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M (infoUnobsLocal M) c₀ =
      factoredBeliefLocal (t := 0) c₀ M.initLocal M.initLocal := by
  ext xp; rw [factoredBeliefLocal_apply]
  exact initCoordBelief_unobs_apply M (infoUnobsLocal M) (Equiv.refl X)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hc₀ xp

/-- Initial coordinator belief at $t = 0$ under `infoUnobsHist`. -/
theorem initCoordBelief_infoUnobsHist_eq {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M (infoUnobsHist M) c₀ =
      factoredBeliefHist (t := 0) c₀ M.initLocal M.initLocal := by
  ext xp; rw [factoredBeliefHist_apply]
  exact initCoordBelief_unobs_apply M (infoUnobsHist M) (Equiv.refl X)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hc₀ xp

private lemma distPMF_map_prod3 {α : Type*} (f₀ : W₀ → X₀) (f₁ f₂ : W → X) (G : X₀ → X → X → α) :
    M.distPMF.map (fun w ↦ G (f₀ w.1) (f₁ w.2.1) (f₂ w.2.2)) =
      (M.distShared.map f₀).bind fun z ↦
        (M.distLocal.map f₁).bind fun x₁' ↦ (M.distLocal.map f₂).map fun x₂' ↦ G z x₁' x₂' := by
  rw [DecentralizedTeam.distPMF_def]
  simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

private lemma stepNextPMF_unobs_iid_aux {Priv : ℕ → Type*}
    (I : InfoStructure X₀ X U W₀ W Priv X₀ (fun _ ↦ X₀))
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (loc : Priv t → X) (loc' : Priv (t + 1) → X)
    (stepP : Priv t → X → Priv (t + 1)) (hloc' : ∀ p x', loc' (stepP p x') = x')
    (hinc : ∀ x p u w, I.stepIncr t x p u w = M.stepShared t x.1 u w.1)
    (hp₁ : ∀ x p u w, I.stepPriv₁ t x p u w = stepP p.1 (M.stepLocal t x.2.1 x.1 u w.2.1))
    (hp₂ : ∀ x p u w, I.stepPriv₂ t x p u w = stepP p.2 (M.stepLocal t x.2.2 x.1 u w.2.2))
    (x₀ : X₀) (π : PMF (Priv t)) (γ : Prescription Priv U t) (u₀ : U × U) :
    let π' : PMF (Priv (t + 1)) := π.bind fun p ↦ M.initLocal.map (stepP p)
    stepNextPMF M I t (π.bind fun p₁ ↦ π.map fun p₂ ↦ ((x₀, loc p₁, loc p₂), (p₁, p₂))) γ =
      (M.distShared.map (M.stepShared t x₀ u₀)).bind fun z ↦
        (π'.bind fun q₁ ↦ π'.map fun q₂ ↦ ((z, loc' q₁, loc' q₂), (q₁, q₂))).map (·, z) := by
  dsimp only
  let μ := M.distShared.map (M.stepShared t x₀ u₀)
  have hdist : ∀ (p₁ p₂ : Priv t) (u : U × U),
      M.distPMF.map (stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) u) =
      μ.bind fun z ↦ M.initLocal.bind fun x₁' ↦ M.initLocal.map fun x₂' ↦
        (((z, x₁', x₂'), (stepP p₁ x₁', stepP p₂ x₂')), z) := fun p₁ p₂ u ↦ by
    have htuple : stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) u =
        fun w ↦ (((M.stepShared t x₀ u₀ w.1,
            M.stepLocal t (loc p₁) x₀ u w.2.1, M.stepLocal t (loc p₂) x₀ u w.2.2),
          (stepP p₁ (M.stepLocal t (loc p₁) x₀ u w.2.1),
            stepP p₂ (M.stepLocal t (loc p₂) x₀ u w.2.2))),
          M.stepShared t x₀ u₀ w.1) := by
      ext w <;> simp [stepTransitionTuple_def, DecentralizedTeam.nextJointState_def, hinc, hp₁,
        hp₂, hsh t x₀ u u₀]
    rw [htuple, distPMF_map_prod3 M (M.stepShared t x₀ u₀) (M.stepLocal t (loc p₁) x₀ u)
      (M.stepLocal t (loc p₂) x₀ u)
      (fun z x₁' x₂' ↦ (((z, x₁', x₂'), (stepP p₁ x₁', stepP p₂ x₂')), z)), hiid, hiid]
  calc stepNextPMF M I t (π.bind fun p₁ ↦ π.map fun p₂ ↦ ((x₀, loc p₁, loc p₂), (p₁, p₂))) γ
      = π.bind fun p₁ ↦ π.bind fun p₂ ↦ μ.bind fun z ↦
          M.initLocal.bind fun x₁' ↦ M.initLocal.map fun x₂' ↦
            (((z, x₁', x₂'), (stepP p₁ x₁', stepP p₂ x₂')), z) := by
          rw [stepNextPMF_def, PMF.bind_bind]
          simp_rw [PMF.bind_map, Function.comp_def, hdist, PMF.bind_const]
    _ = μ.bind fun z ↦ π.bind fun p₁ ↦ π.bind fun p₂ ↦
          M.initLocal.bind fun x₁' ↦ M.initLocal.map fun x₂' ↦
            (((z, x₁', x₂'), (stepP p₁ x₁', stepP p₂ x₂')), z) := by
          simp_rw [PMF.bind_comm π μ]
    _ = _ := by
          refine congrArg _ (funext fun z ↦ ?_)
          simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
            hloc']
          exact congrArg _ (funext fun _ ↦ PMF.bind_comm π M.initLocal _)

private lemma stepNextPMF_infoUnobsHist_iid_eq
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀) (γb : Prescription (LocalHistory X) U t) (u₀ : U × U) :
    stepNextPMF M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb =
      (M.distShared.map (M.stepShared t x₀ u₀)).bind fun z ↦
        (factoredBeliefHist z (iidHistoryPMF M.initLocal (t + 1))
          (iidHistoryPMF M.initLocal (t + 1))).map (·, z) := by
  rw [factoredBeliefHist_def]
  simpa [factoredBeliefHist_def, iidHistoryPMF_succ] using
    stepNextPMF_unobs_iid_aux M (infoUnobsHist M) hiid hsh t currentLocal currentLocal Prod.mk
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      x₀ (iidHistoryPMF M.initLocal t) γb u₀

private lemma stepNextPMF_infoUnobsLocal_iid_eq
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀) (γc : Prescription (fun _ ↦ X) U t) (u₀ : U × U) :
    stepNextPMF M (infoUnobsLocal M) t (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc =
      (M.distShared.map (M.stepShared t x₀ u₀)).bind fun z ↦
        (factoredBeliefLocal z M.initLocal M.initLocal).map (·, z) := by
  rw [factoredBeliefLocal_def]
  simpa [factoredBeliefLocal_def, PMF.bind_const, PMF.map_id, Function.comp_def] using
    stepNextPMF_unobs_iid_aux M (infoUnobsLocal M) hiid hsh t id id
      (fun _ ↦ id) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) x₀ M.initLocal γc u₀

/-- Under uncontrolled i.i.d. local states and uncontrolled shared state, `stepIncrPMF` on
`infoUnobsHist` at `iidHistoryPMF M.initLocal t` is independent of `γb`. -/
theorem stepIncrPMF_infoUnobsHist_congr
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀) (γb₁ γb₂ : Prescription (LocalHistory X) U t) :
    stepIncrPMF M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb₁ =
    stepIncrPMF M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb₂ := by
  let u₀ := (γb₁ (constLocalHistory t M.initLocal.support_nonempty.some)).support_nonempty.some
  rw [stepIncrPMF_def, stepIncrPMF_def,
    stepNextPMF_infoUnobsHist_iid_eq M hiid hsh t x₀ γb₁ (u₀, u₀),
    stepNextPMF_infoUnobsHist_iid_eq M hiid hsh t x₀ γb₂ (u₀, u₀)]

/-- Under uncontrolled i.i.d. local states and uncontrolled shared state, `stepIncrPMF` on
`infoUnobsHist` at `iidHistoryPMF M.initLocal t` equals `stepIncrPMF` on `infoUnobsLocal` at
`M.initLocal`. -/
theorem stepIncrPMF_infoUnobsHist_eq_infoUnobsLocal
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀)
    (γb : Prescription (LocalHistory X) U t) (γc : Prescription (fun _ ↦ X) U t) :
    stepIncrPMF M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb =
    stepIncrPMF M (infoUnobsLocal M) t (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc := by
  let u₀ := (γc M.initLocal.support_nonempty.some).support_nonempty.some
  rw [stepIncrPMF_def, stepIncrPMF_def,
    stepNextPMF_infoUnobsHist_iid_eq M hiid hsh t x₀ γb (u₀, u₀),
    stepNextPMF_infoUnobsLocal_iid_eq M hiid hsh t x₀ γc (u₀, u₀)]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const]

private lemma beliefUpdate_of_stepNext_bind {Priv : ℕ → Type*}
    (I : InfoStructure X₀ X U W₀ W Priv X₀ (fun _ ↦ X₀)) (t : ℕ)
    (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) (μ : PMF X₀)
    (target : X₀ → CoordBelief X₀ X Priv (t + 1))
    (hnext : stepNextPMF M I t π γ = μ.bind fun z ↦ (target z).map (·, z))
    {z : X₀} (hz : z ∈ (stepIncrPMF M I t π γ).support) :
    beliefUpdate M I t π γ z = target z := by
  classical
  have hincr : stepIncrPMF M I t π γ = μ := by
    rw [stepIncrPMF_def, hnext]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const]
  have hz_ne : stepIncrPMF M I t π γ z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
  have hμ_ne : μ z ≠ 0 := hincr ▸ hz_ne
  ext xp'
  rw [beliefUpdate_apply_of_ne_zero M I t π γ hz_ne, hnext, hincr, PMF.bind_apply, tsum_eq_single z]
  · rw [pmf_map_injective_apply (target z) (fun _ _ h ↦ (Prod.mk.inj h).1) xp',
      mul_comm (μ z), mul_assoc, ENNReal.mul_inv_cancel hμ_ne (μ.apply_ne_top z), mul_one]
  · intro z' hz'
    rw [pmf_map_eq_zero_of_forall_ne (target z') fun _ h ↦ hz' (Prod.mk.inj h).2.symm, mul_zero]

/-- Product-belief invariance on `infoUnobsHist` under uncontrolled i.i.d. local states and
uncontrolled shared state. -/
theorem beliefUpdate_infoUnobsHist_iid
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀) (γb : Prescription (LocalHistory X) U t) {z : X₀}
    (hz : z ∈ (stepIncrPMF M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t))
      γb).support) :
    beliefUpdate M (infoUnobsHist M) t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb z =
    factoredBeliefHist z (iidHistoryPMF M.initLocal (t + 1)) (iidHistoryPMF M.initLocal (t + 1)) :=
  let u₀ := (γb (constLocalHistory t M.initLocal.support_nonempty.some)).support_nonempty.some
  beliefUpdate_of_stepNext_bind M (infoUnobsHist M) t _ γb _ _
    (stepNextPMF_infoUnobsHist_iid_eq M hiid hsh t x₀ γb (u₀, u₀)) hz

/-- Belief invariance on `infoUnobsLocal` under uncontrolled i.i.d. local states and uncontrolled
shared state. -/
theorem beliefUpdate_infoUnobsLocal_iid
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (t : ℕ) (x₀ : X₀) (γc : Prescription (fun _ ↦ X) U t) {z : X₀}
    (hz : z ∈ (stepIncrPMF M (infoUnobsLocal M) t
      (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc).support) :
    beliefUpdate M (infoUnobsLocal M) t (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc z =
      factoredBeliefLocal z M.initLocal M.initLocal :=
  let u₀ := (γc M.initLocal.support_nonempty.some).support_nonempty.some
  beliefUpdate_of_stepNext_bind M (infoUnobsLocal M) t _ γc _ _
    (stepNextPMF_infoUnobsLocal_iid_eq M hiid hsh t x₀ γc (u₀, u₀)) hz

private lemma bellmanStep_infoUnobs_eq [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (rem t : ℕ) (x₀ : X₀) (γb : Prescription (LocalHistory X) U t)
    (hnext : ∀ z : X₀,
      dpValueAux M (infoUnobsHist M) rem (t + 1)
        (factoredBeliefHist z (iidHistoryPMF M.initLocal (t + 1))
          (iidHistoryPMF M.initLocal (t + 1))) =
      dpValueAux M (infoUnobsLocal M) rem (t + 1)
        (factoredBeliefLocal z M.initLocal M.initLocal)) :
    (let πH := factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)
     stepExpectedCost M t πH γb + ∑ z : X₀, (stepIncrPMF M (infoUnobsHist M) t πH γb z).toReal *
       dpValueAux M (infoUnobsHist M) rem (t + 1) (beliefUpdate M (infoUnobsHist M) t πH γb z)) =
    (let πL := factoredBeliefLocal (t := t) x₀ M.initLocal M.initLocal
     let γc := marginalizePresc M.initLocal γb
     stepExpectedCost M t πL γc + ∑ z : X₀, (stepIncrPMF M (infoUnobsLocal M) t πL γc z).toReal *
       dpValueAux M (infoUnobsLocal M) rem (t + 1)
         (beliefUpdate M (infoUnobsLocal M) t πL γc z)) := by
  dsimp only
  let πL := factoredBeliefLocal (t := t) x₀ M.initLocal M.initLocal
  let γc := marginalizePresc M.initLocal γb
  rw [stepExpectedCost_iidHistoryPMF_eq_marginalizePresc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
  have hinc := stepIncrPMF_infoUnobsHist_eq_infoUnobsLocal M hiid hsh t x₀ γb γc
  by_cases hz : stepIncrPMF M (infoUnobsLocal M) t πL γc z = 0
  · rw [DFunLike.congr_fun hinc z, hz, ENNReal.toReal_zero, zero_mul, zero_mul]
  · have hzL : z ∈ (stepIncrPMF M (infoUnobsLocal M) t πL γc).support :=
      (PMF.mem_support_iff _ _).mpr hz
    rw [DFunLike.congr_fun hinc z,
      beliefUpdate_infoUnobsHist_iid M hiid hsh t x₀ γb (hinc.symm ▸ hzL),
      beliefUpdate_infoUnobsLocal_iid M hiid hsh t x₀ γc hzL, hnext z]

private lemma dpValueAux_infoUnobsHist_eq_infoUnobsLocal [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀) :
    ∀ (rem t : ℕ) (x₀ : X₀),
      dpValueAux M (infoUnobsHist M) rem t
        (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) =
      dpValueAux M (infoUnobsLocal M) rem t (factoredBeliefLocal x₀ M.initLocal M.initLocal)
  | 0, _, _ => rfl
  | rem + 1, t, x₀ => by
      have hq := fun γb ↦ bellmanStep_infoUnobs_eq M hiid hsh rem t x₀ γb
        (dpValueAux_infoUnobsHist_eq_infoUnobsLocal hiid hsh rem (t + 1))
      rw [dpValueAux_succ, dpValueAux_succ]
      refine congrArg sInf (Set.ext fun v ↦ ⟨?_, ?_⟩)
      · rintro ⟨γb, rfl⟩; exact ⟨marginalizePresc M.initLocal γb, (hq γb).symm⟩
      · rintro ⟨γc, rfl⟩
        refine ⟨liftPrescCurrentLocal γc, (hq (liftPrescCurrentLocal γc)).trans ?_⟩
        dsimp only; rw [marginalizePresc_liftPrescCurrentLocal]

/-- Dynamic-programming value function equality between `infoUnobsHist` at $\alpha^{1:t}$ and
`infoUnobsLocal` at $\alpha$. -/
theorem dpValue_infoUnobsHist_eq_infoUnobsLocal [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (T t : ℕ) (x₀ : X₀) :
    dpValue M (infoUnobsHist M) T t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) =
    dpValue M (infoUnobsLocal M) T t (factoredBeliefLocal x₀ M.initLocal M.initLocal) :=
  dpValueAux_infoUnobsHist_eq_infoUnobsLocal M hiid hsh (T - t) t x₀

/-- Bellman `dpQ` equality under `marginalizePresc` between `infoUnobsHist` and `infoUnobsLocal`. -/
theorem dpQ_infoUnobsHist_eq_marginalizePresc [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (T t : ℕ) (x₀ : X₀) (γb : Prescription (LocalHistory X) U t) :
    dpQ M (infoUnobsHist M) T t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) γb =
    dpQ M (infoUnobsLocal M) T t
      (factoredBeliefLocal x₀ M.initLocal M.initLocal) (marginalizePresc M.initLocal γb) := by
  simp only [dpQ_def, dpValue_def]
  exact bellmanStep_infoUnobs_eq M hiid hsh (T - (t + 1)) t x₀ γb
    (dpValueAux_infoUnobsHist_eq_infoUnobsLocal M hiid hsh (T - (t + 1)) (t + 1))

/-- Bellman `dpQ` equality under `liftPrescCurrentLocal` between `infoUnobsHist` and
`infoUnobsLocal`. -/
theorem dpQ_infoUnobsHist_liftPrescCurrentLocal_eq [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    (T t : ℕ) (x₀ : X₀) (γc : Prescription (fun _ ↦ X) U t) :
    dpQ M (infoUnobsHist M) T t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t))
      (liftPrescCurrentLocal γc) =
    dpQ M (infoUnobsLocal M) T t (factoredBeliefLocal x₀ M.initLocal M.initLocal) γc := by
  rw [dpQ_infoUnobsHist_eq_marginalizePresc M hiid hsh T t x₀,
    marginalizePresc_liftPrescCurrentLocal]

/-- Equality of `initExpectedDPValue` between `infoUnobsHist` and `infoUnobsLocal`. -/
theorem initExpectedDPValue_infoUnobsHist_eq_infoUnobsLocal [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀) (T : ℕ) :
    initExpectedDPValue M (infoUnobsHist M) T = initExpectedDPValue M (infoUnobsLocal M) T := by
  rw [initExpectedDPValue_def, initExpectedDPValue_def, initCommPMF_infoUnobsHist,
    initCommPMF_infoUnobsLocal]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  by_cases hc₀ : M.initShared c₀ = 0
  · simp [hc₀]
  · have hsupp : c₀ ∈ M.initShared.support := (PMF.mem_support_iff _ _).mpr hc₀
    rw [initCoordBelief_infoUnobsHist_eq M hsupp, initCoordBelief_infoUnobsLocal_eq M hsupp]
    exact congrArg ((M.initShared c₀).toReal * ·)
      (dpValue_infoUnobsHist_eq_infoUnobsLocal M hiid hsh T 0 c₀)

/-- Repaired symmetric strategy optimality equivalence between `infoUnobsLocal` and
`infoUnobsHist`. -/
theorem isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀)
    {T : ℕ} {g : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T} :
    IsOptimalSymmetric M (infoUnobsLocal M) g ↔
      IsOptimalSymmetric M (infoUnobsHist M) (liftStrategyUnobsLocalToHist g) := by
  rw [isOptimalSymmetric_iff, isOptimalSymmetric_iff]
  refine ⟨fun hg h ↦ ?_, fun hLift h ↦ ?_⟩
  · cases T with
    | zero => simp [expectedCost_def]
    | succ k =>
        let x₀ := M.initShared.support_nonempty.some
        let x₁ := M.initLocal.support_nonempty.some
        have : Nonempty U := ⟨(g ⟨0, Nat.zero_lt_succ k⟩ x₁ x₀).support_nonempty.some⟩
        have hg_opt : IsOptimalSymmetric M (infoUnobsLocal M) g := isOptimalSymmetric_iff.mpr hg
        rw [expectedCost_liftStrategyUnobsLocalToHist_eq,
          hg_opt.expectedCost_eq_initExpectedDPValue,
          ← initExpectedDPValue_infoUnobsHist_eq_infoUnobsLocal M hiid hsh (k + 1),
          expectedCost_eq_coordExpectedCost_coordOfSym M (infoUnobsHist M) h]
        exact initExpectedDPValue_le_coordExpectedCost M (infoUnobsHist M) (coordOfSym h)
  · rw [← expectedCost_liftStrategyUnobsLocalToHist_eq M g g,
      ← expectedCost_liftStrategyUnobsLocalToHist_eq M h h]
    exact hLift (liftStrategyUnobsLocalToHist h)

/-- Repaired optimal symmetric expected-cost equivalence between `infoUnobsHist` and
`infoUnobsLocal`. -/
theorem optimalExpectedCost_infoUnobsHist_eq_infoUnobsLocal [Fintype X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    (hsh : ∀ t x₀ u₁ u₂ w₀, M.stepShared t x₀ u₁ w₀ = M.stepShared t x₀ u₂ w₀) {T : ℕ}
    {g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T}
    (hg_b : IsOptimalSymmetric M (infoUnobsHist M) g_b)
    (hg_c : IsOptimalSymmetric M (infoUnobsLocal M) g_c) :
    expectedCost M (infoUnobsHist M) g_b g_b = expectedCost M (infoUnobsLocal M) g_c g_c :=
  (hg_b.expectedCost_eq ((isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff M hiid hsh).mp
    hg_c)).trans (expectedCost_liftStrategyUnobsLocalToHist_eq M g_c g_c)

/-- No-shared-state (`Subsingleton X₀`) specialization of `dpValue_infoUnobsHist_eq_infoUnobsLocal`.
-/
theorem dpValue_infoUnobsHist_eq_infoUnobsLocal_of_subsingleton
    [Fintype X₀] [Subsingleton X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal) (T t : ℕ) (x₀ : X₀) :
    dpValue M (infoUnobsHist M) T t
      (factoredBeliefHist x₀ (iidHistoryPMF M.initLocal t) (iidHistoryPMF M.initLocal t)) =
    dpValue M (infoUnobsLocal M) T t (factoredBeliefLocal x₀ M.initLocal M.initLocal) :=
  dpValue_infoUnobsHist_eq_infoUnobsLocal M hiid (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) T t x₀

/-- No-shared-state (`Subsingleton X₀`) specialization of
`initExpectedDPValue_infoUnobsHist_eq_infoUnobsLocal`. -/
theorem initExpectedDPValue_infoUnobsHist_eq_infoUnobsLocal_of_subsingleton
    [Fintype X₀] [Subsingleton X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal) (T : ℕ) :
    initExpectedDPValue M (infoUnobsHist M) T = initExpectedDPValue M (infoUnobsLocal M) T :=
  initExpectedDPValue_infoUnobsHist_eq_infoUnobsLocal M hiid
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) T

/-- No-shared-state (`Subsingleton X₀`) specialization of
`isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff`. -/
theorem isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff_of_subsingleton
    [Fintype X₀] [Subsingleton X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal)
    {T : ℕ} {g : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T} :
    IsOptimalSymmetric M (infoUnobsLocal M) g ↔
      IsOptimalSymmetric M (infoUnobsHist M) (liftStrategyUnobsLocalToHist g) :=
  isOptimalSymmetric_liftStrategyUnobsLocalToHist_iff M hiid fun _ _ _ _ _ ↦ Subsingleton.elim _ _

/-- No-shared-state (`Subsingleton X₀`) specialization of
`optimalExpectedCost_infoUnobsHist_eq_infoUnobsLocal`. -/
theorem optimalExpectedCost_infoUnobsHist_eq_infoUnobsLocal_of_subsingleton
    [Fintype X₀] [Subsingleton X₀] [Fintype X] [Fintype U]
    (hiid : ∀ t x x₀ u, M.distLocal.map (M.stepLocal t x x₀ u) = M.initLocal) {T : ℕ}
    {g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀) U T}
    (hg_b : IsOptimalSymmetric M (infoUnobsHist M) g_b)
    (hg_c : IsOptimalSymmetric M (infoUnobsLocal M) g_c) :
    expectedCost M (infoUnobsHist M) g_b g_b = expectedCost M (infoUnobsLocal M) g_c g_c :=
  optimalExpectedCost_infoUnobsHist_eq_infoUnobsLocal M hiid
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) hg_b hg_c

end UnobservedDynamics

end Papers.arxiv_2307_07150
