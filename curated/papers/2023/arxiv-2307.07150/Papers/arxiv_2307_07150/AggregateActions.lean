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

public import Papers.arxiv_2307_07150.CoordinatorDP
public import Papers.arxiv_2307_07150.ConditionalIndependence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Aggregate Action Dynamics: Conditional Independence Failure and Coordinator Belief Update

This module formalizes under standard Lean axioms the aggregate-action decentralized team case
(`AggregateTeam` under `infoP1d`), establishing both the failure of conditional independence of
private states given common aggregate-action observations and the coordinator's factored belief
representation and strategy-independent Bayesian update over joint local states.

## Main declarations

- `Papers.arxiv_2307_07150.bernoulliHalfPMF`, `Papers.arxiv_2307_07150.appendixVIStep2PMF`,
  `Papers.arxiv_2307_07150.appendixVIExamplePMF`, `Papers.arxiv_2307_07150.appendixVIAggPMF`,
  `Papers.arxiv_2307_07150.appendixVIState2AggPMF`,
  `Papers.arxiv_2307_07150.appendixVICondJointPMF`,
  `Papers.arxiv_2307_07150.appendixVICond1PMF`,
  `Papers.arxiv_2307_07150.appendixVICond2PMF`: two-stage binary trajectory `PMF` with uniform
  initial states, stationary first agent, asymmetric $4/5$ persistence for the second agent, and
  summed aggregate action, together with its marginal and conditional distributions.
- `Papers.arxiv_2307_07150.toReal_appendixVIAggPMF_one`,
  `Papers.arxiv_2307_07150.toReal_appendixVICondJointPMF_one_zero_zero`,
  `Papers.arxiv_2307_07150.toReal_appendixVICond1PMF_one_zero`,
  `Papers.arxiv_2307_07150.toReal_appendixVICond2PMF_one_zero`,
  `Papers.arxiv_2307_07150.toReal_appendixVICondJointPMF_one_ne_mul`,
  `Papers.arxiv_2307_07150.appendixVICondJointPMF_one_ne_mul`: exact numerical evaluations
  ($1/2$, $1/10$, $1/2$, $1/2$) and strict non-factorization of the conditional joint probability.
- `Papers.arxiv_2307_07150.p1dCounterexampleTeam`, `Papers.arxiv_2307_07150.p1dIdStrategy`,
  `Papers.arxiv_2307_07150.commPMF_p1dCounterexample_ne_zero`,
  `Papers.arxiv_2307_07150.toReal_condJointPrivPMF_p1dCounterexample_zero_zero`,
  `Papers.arxiv_2307_07150.toReal_condPriv1PMF_p1dCounterexample_zero`,
  `Papers.arxiv_2307_07150.toReal_condPriv2PMF_p1dCounterexample_zero`,
  `Papers.arxiv_2307_07150.condJointPrivPMF_p1dCounterexample_ne_mul`,
  `Papers.arxiv_2307_07150.exists_infoP1d_condJointPrivPMF_ne_mul`: symmetric-dynamics
  `AggregateTeam` counterexample demonstrating directly on `infoP1d` that conditional independence
  of private states given common information fails under symmetric deterministic strategies.
- `Papers.arxiv_2307_07150.coordJointLocalP1d`, `Papers.arxiv_2307_07150.factoredBeliefP1d`,
  `Papers.arxiv_2307_07150.coordBelief_infoP1d_eq_factoredBeliefP1d`,
  `Papers.arxiv_2307_07150.coordBelief_infoP1d_state_apply`,
  `Papers.arxiv_2307_07150.coordBelief_infoP1d_map_fst_apply`: factorization of the coordinator's
  belief $\Pi_t$ into a Dirac point mass at $X^0_t$ and the joint local belief $\Pi^{1,2}_t$.
- `Papers.arxiv_2307_07150.etaP1dUnnorm`, `Papers.arxiv_2307_07150.etaP1dDenom`,
  `Papers.arxiv_2307_07150.etaP1d`,
  `Papers.arxiv_2307_07150.stepIncrPMF_infoP1d_factoredBeliefP1d_apply`,
  `Papers.arxiv_2307_07150.beliefUpdate_infoP1d_factoredBeliefP1d`,
  `Papers.arxiv_2307_07150.coordJointLocalP1d_succ_eq_etaP1d`,
  `Papers.arxiv_2307_07150.trackedJointLocalP1d`,
  `Papers.arxiv_2307_07150.coordJointLocalP1d_eq_trackedJointLocalP1d`: strategy-independent
  (and $X^0_{t+1}$-independent) update transformation $\eta_t(X^0_t, \Pi^{1,2}_t, \Gamma_t, A_t)$,
  cancellation of the shared-state transition factor in `beliefUpdate`, and almost-sure evolution
  of $\Pi^{1,2}_t$ on arbitrary discrete spaces.

## Source correspondence

Source files: `main.tex` and
`appendix_at.tex` (`arXiv:2307.07150v1`):

- Section II-B (`main.tex:343-348`) & Appendix VI, Equation `\eqref{eq:indepen}`
  (`appendix_at.tex:1-93`):
  - Two-stage numerical calculation (`appendix_at.tex:28-92`, Equations (62), (81), (90), (92)):
    `bernoulliHalfPMF`, `appendixVIStep2PMF`, `appendixVIExamplePMF`, `appendixVIAggPMF`,
    `appendixVIState2AggPMF`, `appendixVICondJointPMF`, `appendixVICond1PMF`, `appendixVICond2PMF`,
    `toReal_appendixVIAggPMF_one`, `appendixVIAggPMF_one`,
    `toReal_appendixVICondJointPMF_one_zero_zero`, `appendixVICondJointPMF_one_zero_zero`,
    `toReal_appendixVICond1PMF_one_zero`, `appendixVICond1PMF_one_zero`,
    `toReal_appendixVICond2PMF_one_zero`, `appendixVICond2PMF_one_zero`,
    `toReal_appendixVICondJointPMF_one_ne_mul`, `appendixVICondJointPMF_one_ne_mul`.
  - Symmetric-dynamics `AggregateTeam` counterexample on `infoP1d`:
    `p1dCounterexampleTeam`, `p1dIdStrategy`, `isDeterministicStrategy_p1dIdStrategy`,
    `commPMF_p1dCounterexample_ne_zero`, `toReal_commPMF_p1dCounterexample`,
    `commPMF_p1dCounterexample`, `toReal_condJointPrivPMF_p1dCounterexample_zero_zero`,
    `condJointPrivPMF_p1dCounterexample_zero_zero`, `toReal_condPriv1PMF_p1dCounterexample_zero`,
    `condPriv1PMF_p1dCounterexample_zero`, `toReal_condPriv2PMF_p1dCounterexample_zero`,
    `condPriv2PMF_p1dCounterexample_zero`, `toReal_condJointPrivPMF_p1dCounterexample_ne_mul`,
    `condJointPrivPMF_p1dCounterexample_ne_mul`, `exists_infoP1d_condJointPrivPMF_ne_mul`.
- Appendix VI, Lemma 8 (`\label{lemma:belief_update}`, `appendix_at.tex:96-127`, Equations (99)
  and (103)):
  `mem_support_coordRollout_infoP1d_eq`, `coordJointLocalP1d`, `factoredBeliefP1d`,
  `coordBelief_infoP1d_eq_factoredBeliefP1d`, `coordBelief_infoP1d_state_apply`,
  `coordBelief_infoP1d_map_fst_apply`, `initCommPMF_infoP1d`,
  `initCoordBelief_infoP1d_eq_factoredBeliefP1d`, `coordJointLocalP1d_zero_apply`,
  `etaP1dUnnorm`, `etaP1dDenom`, `etaP1d`, `stepIncrPMF_infoP1d_factoredBeliefP1d_apply`,
  `stepShared_ne_zero_of_mem_support_stepIncrPMF_infoP1d`,
  `beliefUpdate_infoP1d_factoredBeliefP1d`, `coordJointLocalP1d_succ_eq_etaP1d`,
  `coordBelief_infoP1d_succ_eq_factoredBeliefP1d_etaP1d`, `trackedJointLocalP1d`,
  `coordJointLocalP1d_eq_trackedJointLocalP1d`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2307_07150

universe u

/-! ### Private Summation, Normalization, and Finite-PMF Helpers -/

private lemma pmf_map_injective_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [hf.eq_iff, ha'.symm]

private lemma pmf_map_eq_zero_of_forall_ne {α β : Type*} (p : PMF α) {f : α → β} {b : β}
    (hb : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hb a)

private lemma pmf_eq_map_of_support {α : Type*} (p : PMF α) (f : α → α)
    (hf : ∀ a ∈ p.support, f a = a) : p = p.map f := by
  classical
  ext b
  rw [PMF.map_apply]
  have hcongr : ∀ a : α, (if b = f a then p a else 0) = if b = a then p a else 0 := fun a ↦ by
    by_cases ha : a ∈ p.support
    · rw [hf a ha]
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hp0]
  simp_rw [hcongr]
  rw [tsum_eq_single b]
  · simp
  · intro a ha; simp [ha.symm]

private lemma tripleBindMap_apply {α β γ δ : Type*} (pα : PMF α) (pβ : α → PMF β)
    (pγ : α → β → PMF γ) (e : α × β × γ ≃ δ) (a₀ : α) (b₀ : β) (c₀ : γ) :
    (pα.bind fun a ↦ (pβ a).bind fun b ↦ (pγ a b).map fun c ↦ e (a, b, c)) (e (a₀, b₀, c₀)) =
      pα a₀ * pβ a₀ b₀ * pγ a₀ b₀ c₀ := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · rw [PMF.bind_apply, tsum_eq_single b₀]
    · rw [PMF.map_apply, tsum_eq_single c₀]
      · simp [mul_assoc]
      · intro c hc; simp [e.injective.eq_iff, hc.symm]
    · intro b hb; simp [PMF.map_apply, e.injective.eq_iff, hb.symm]
  · intro a ha
    have hinner : ∀ b, (pγ a b).map (fun c ↦ e (a, b, c)) (e (a₀, b₀, c₀)) = 0 := fun b ↦ by
      simp [PMF.map_apply, e.injective.eq_iff, ha.symm]
    simp [PMF.bind_apply, hinner]

private lemma distPMF_tsum_ite_prod3 {X₀ X U W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) (f₀ : W₀ → X₀) (f₁ f₂ : W → X)
    (x₀' : X₀) (x₁' x₂' : X) {P : W₀ × W × W → Prop} [∀ w, Decidable (P w)]
    (hP : ∀ w, P w ↔ x₀' = f₀ w.1 ∧ x₁' = f₁ w.2.1 ∧ x₂' = f₂ w.2.2) :
    (∑' w : W₀ × W × W, if P w then M.distPMF w else 0) =
      (M.distShared.map f₀) x₀' * (M.distLocal.map f₁) x₁' * (M.distLocal.map f₂) x₂' := by
  classical
  have hcongr :
      (∑' w : W₀ × W × W, if P w then M.distPMF w else 0) =
        ∑' w : W₀ × W × W,
          (if x₀' = f₀ w.1 then M.distShared w.1 else 0) *
            ((if x₁' = f₁ w.2.1 then M.distLocal w.2.1 else 0) *
              (if x₂' = f₂ w.2.2 then M.distLocal w.2.2 else 0)) := by
    refine tsum_congr fun ⟨w₀, w₁, w₂⟩ ↦ ?_
    rw [DecentralizedTeam.distPMF_apply, mul_assoc]
    by_cases hw : P (w₀, w₁, w₂)
    · obtain ⟨h0, h1, h2⟩ := (hP (w₀, w₁, w₂)).mp hw
      simp [hw, h0, h1, h2]
    · have hnw : ¬ (x₀' = f₀ w₀ ∧ x₁' = f₁ w₁ ∧ x₂' = f₂ w₂) := fun h ↦
        hw ((hP (w₀, w₁, w₂)).mpr h)
      simp only [hw, ↓reduceIte]
      by_cases h0 : x₀' = f₀ w₀
      · by_cases h1 : x₁' = f₁ w₁
        · have h2 : x₂' ≠ f₂ w₂ := fun h2 ↦ hnw ⟨h0, h1, h2⟩
          simp [h2]
        · simp [h1]
      · simp [h0]
  rw [hcongr, tsum_prod']
  simp_rw [tsum_prod', ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← mul_assoc]
  simp_rw [PMF.map_apply]

private lemma dite_normalize_apply_of_ne_zero {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α)
    (h : s ≠ 0) (hs_eq : ∑' a, f a = s) (a : α) :
    (@dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt)) a = f a * s⁻¹ := by
  split_ifs
  rw [PMF.normalize_apply, hs_eq]

private lemma dite_normalize_of_eq_zero {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α) (h : s = 0) :
    @dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt) = dflt := by
  split_ifs with h0
  · exact absurd h h0
  · rfl

private lemma dite_normalize_mul {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α)
    (hs_eq : ∑' a, f a = s) (hs_top : s ≠ ∞) (a : α) :
    (@dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt)) a * s = f a := by
  by_cases h : s = 0
  · rw [dite_normalize_of_eq_zero f hs0 hstop dflt h, h, mul_zero,
      tsum_eq_zero_iff.mp (hs_eq.trans h) a]
  · rw [dite_normalize_apply_of_ne_zero f hs0 hstop dflt h hs_eq a, mul_assoc,
      ENNReal.inv_mul_cancel h hs_top, mul_one]

private lemma toReal_bind_fintype {α β : Type*} [Fintype α] (μ : PMF α) (f : α → PMF β)
    (b : β) : ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _; exact ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)

private lemma toReal_map_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : PMF α) (f : α → β) (b : β) :
    ((μ.map f) b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact μ.apply_ne_top a
    · exact ENNReal.zero_ne_top

private lemma eq_ennreal_div_of_toReal_eq {z : ℝ≥0∞} (hz : z ≠ ∞) {a b : ℕ} (hb : b ≠ 0)
    (h : z.toReal = (a : ℝ) / (b : ℝ)) : z = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  have hb' : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcoe : (a : ℝ) / (b : ℝ) = (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ) := by
    push_cast; rfl
  rw [← ENNReal.ofReal_toReal hz, h, hcoe, ENNReal.ofReal_coe_nnreal, ENNReal.coe_div hb',
    ENNReal.coe_natCast, ENNReal.coe_natCast]

private lemma eq_one_div_of_toReal_eq {z : ℝ≥0∞} (hz : z ≠ ∞) {b : ℕ} (hb : b ≠ 0)
    (h : z.toReal = 1 / (b : ℝ)) : z = 1 / (b : ℝ≥0∞) := by
  simpa using eq_ennreal_div_of_toReal_eq hz (a := 1) hb (by simpa using h)

private lemma eq_zero_of_toReal_eq_zero {z : ℝ≥0∞} (hz : z ≠ ∞) (h : z.toReal = 0) : z = 0 :=
  (ENNReal.toReal_eq_zero_iff z).mp h |>.resolve_right hz

private lemma ne_mul_of_toReal_ne_mul {p q r : ℝ≥0∞} (h : p.toReal ≠ q.toReal * r.toReal) :
    p ≠ q * r := fun heq ↦ h (by rw [heq, ENNReal.toReal_mul])

/-! ### Two-Stage Binary Trajectory Calculation Under Aggregate Action Observation -/

/-- Uniform binary probability mass function $\mathrm{Bernoulli}(1/2)$ on $\mathrm{Fin}\,2$. -/
noncomputable def bernoulliHalfPMF : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF

lemma bernoulliHalfPMF_def :
    bernoulliHalfPMF =
      (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF :=
  rfl

@[simp, grind =]
lemma toReal_bernoulliHalfPMF (x : Fin 2) : (bernoulliHalfPMF x).toReal = 1 / 2 := by
  rw [bernoulliHalfPMF_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  fin_cases x
  · simp [ProbabilityTheory.binaryPrior_zero]
  · simp [ProbabilityTheory.binaryPrior_one]
    norm_num

lemma bernoulliHalfPMF_apply (x : Fin 2) : bernoulliHalfPMF x = 1 / 2 :=
  eq_one_div_of_toReal_eq (bernoulliHalfPMF.apply_ne_top x) (b := 2) (by decide)
    (toReal_bernoulliHalfPMF x)

/-- Transition probability mass function on $\mathrm{Fin}\,2$ assigning probability $4/5$ to remain
at $x$ and probability $1/5$ to transition to $1 - x$. -/
noncomputable def appendixVIStep2PMF (x : Fin 2) : PMF (Fin 2) :=
  (by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · fin_cases x <;> fin_cases y <;> norm_num
    · fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num :
    ProbabilityTheory.IsProbDist (fun y : Fin 2 ↦ if y = x then (4 / 5 : ℝ) else 1 / 5)).toPMF

@[simp, grind =]
lemma toReal_appendixVIStep2PMF (x y : Fin 2) :
    (appendixVIStep2PMF x y).toReal = if y = x then 4 / 5 else 1 / 5 :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ y

lemma appendixVIStep2PMF_self (x : Fin 2) : appendixVIStep2PMF x x = 4 / 5 := by
  have h : (appendixVIStep2PMF x x).toReal = (4 : ℝ) / (5 : ℝ) := by simp
  simpa using eq_ennreal_div_of_toReal_eq ((appendixVIStep2PMF x).apply_ne_top x)
    (a := 4) (b := 5) (by decide) h

lemma appendixVIStep2PMF_one_sub (x : Fin 2) : appendixVIStep2PMF x (1 - x) = 1 / 5 := by
  have h : (appendixVIStep2PMF x (1 - x)).toReal = 1 / (5 : ℝ) := by
    rw [toReal_appendixVIStep2PMF]
    fin_cases x <;> simp
  exact eq_one_div_of_toReal_eq ((appendixVIStep2PMF x).apply_ne_top (1 - x))
    (b := 5) (by decide) h

/-- Joint two-stage trajectory `PMF` over $((X^1_1, X^2_1), (U^1_1, U^2_1), A_1, (X^1_2, X^2_2))$
with independent uniform initial states on $\mathrm{Fin}\,2$, deterministic identity actions
$U^i_1 = X^i_1$, additive aggregate action $A_1 = U^1_1 + U^2_1 \in \mathbb{N}$, stationary first
agent $X^1_2 = X^1_1$, and $4/5$-persistent second agent
$X^2_2 \sim \mathrm{appendixVIStep2PMF}(X^2_1)$. -/
noncomputable def appendixVIExamplePMF :
    PMF ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) × ℕ × (Fin 2 × Fin 2)) :=
  bernoulliHalfPMF.bind fun x₁ ↦
    bernoulliHalfPMF.bind fun x₂ ↦
      (appendixVIStep2PMF x₂).map fun x₂' ↦
        ((x₁, x₂), (x₁, x₂), x₁.val + x₂.val, (x₁, x₂'))

lemma appendixVIExamplePMF_def :
    appendixVIExamplePMF =
      bernoulliHalfPMF.bind fun x₁ ↦
        bernoulliHalfPMF.bind fun x₂ ↦
          (appendixVIStep2PMF x₂).map fun x₂' ↦
            ((x₁, x₂), (x₁, x₂), x₁.val + x₂.val, (x₁, x₂')) := rfl

/-- Marginal distribution of the stage-$1$ aggregate action $A_1$ under `appendixVIExamplePMF`. -/
noncomputable def appendixVIAggPMF : PMF ℕ :=
  appendixVIExamplePMF.map fun q ↦ q.2.2.1

lemma appendixVIAggPMF_def :
    appendixVIAggPMF = appendixVIExamplePMF.map fun q ↦ q.2.2.1 := rfl

/-- Joint marginal distribution of $((X^1_2, X^2_2), A_1)$ under `appendixVIExamplePMF`. -/
noncomputable def appendixVIState2AggPMF : PMF ((Fin 2 × Fin 2) × ℕ) :=
  appendixVIExamplePMF.map fun q ↦ (q.2.2.2, q.2.2.1)

lemma appendixVIState2AggPMF_def :
    appendixVIState2AggPMF = appendixVIExamplePMF.map fun q ↦ (q.2.2.2, q.2.2.1) := rfl

private lemma tsum_appendixVIState2AggPMF_eq (a : ℕ) :
    (∑' x' : Fin 2 × Fin 2, appendixVIState2AggPMF (x', a)) = appendixVIAggPMF a := by
  have hsnd : appendixVIState2AggPMF.map Prod.snd = appendixVIAggPMF := by
    simp [appendixVIState2AggPMF_def, appendixVIAggPMF_def, PMF.map_comp, Function.comp_def]
  rw [← PMF.map_snd_apply, hsnd]

/-- Conditional joint distribution of $(X^1_2, X^2_2)$ given $A_1 = a$ under
`appendixVIExamplePMF`, normalized when $\mathbb{P}(A_1 = a) \ne 0$. -/
noncomputable def appendixVICondJointPMF (a : ℕ) : PMF (Fin 2 × Fin 2) :=
  @dite (PMF (Fin 2 × Fin 2)) (appendixVIAggPMF a ≠ 0) (Classical.propDecidable _)
    (fun ha ↦ PMF.normalize (fun x' ↦ appendixVIState2AggPMF (x', a))
      (by rwa [tsum_appendixVIState2AggPMF_eq])
      (by rw [tsum_appendixVIState2AggPMF_eq]; exact appendixVIAggPMF.apply_ne_top a))
    (fun _ ↦ appendixVIState2AggPMF.map Prod.fst)

/-- Conditional marginal distribution of $X^1_2$ given $A_1 = a$ under `appendixVIExamplePMF`. -/
noncomputable def appendixVICond1PMF (a : ℕ) : PMF (Fin 2) :=
  (appendixVICondJointPMF a).map Prod.fst

/-- Conditional marginal distribution of $X^2_2$ given $A_1 = a$ under `appendixVIExamplePMF`. -/
noncomputable def appendixVICond2PMF (a : ℕ) : PMF (Fin 2) :=
  (appendixVICondJointPMF a).map Prod.snd

lemma appendixVICond1PMF_def (a : ℕ) :
    appendixVICond1PMF a = (appendixVICondJointPMF a).map Prod.fst := rfl

lemma appendixVICond2PMF_def (a : ℕ) :
    appendixVICond2PMF a = (appendixVICondJointPMF a).map Prod.snd := rfl

lemma appendixVICondJointPMF_apply_of_ne_zero {a : ℕ} (ha : appendixVIAggPMF a ≠ 0)
    (x' : Fin 2 × Fin 2) :
    appendixVICondJointPMF a x' =
      appendixVIState2AggPMF (x', a) * (appendixVIAggPMF a)⁻¹ :=
  dite_normalize_apply_of_ne_zero _ _ _ _ ha (tsum_appendixVIState2AggPMF_eq a) x'

private lemma appendixVIAggPMF_eq_bind :
    appendixVIAggPMF =
      bernoulliHalfPMF.bind fun x₁ ↦ bernoulliHalfPMF.map fun x₂ ↦ x₁.val + x₂.val := by
  rw [appendixVIAggPMF_def, appendixVIExamplePMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun x₁ ↦ ?_)
  rw [← PMF.bind_pure_comp]
  exact congrArg _ (funext fun x₂ ↦ (appendixVIStep2PMF x₂).map_const (x₁.val + x₂.val))

private lemma appendixVIState2AggPMF_eq_bind :
    appendixVIState2AggPMF =
      bernoulliHalfPMF.bind fun x₁ ↦
        bernoulliHalfPMF.bind fun x₂ ↦
          (appendixVIStep2PMF x₂).map fun x₂' ↦ ((x₁, x₂'), x₁.val + x₂.val) := by
  simp [appendixVIState2AggPMF_def, appendixVIExamplePMF_def, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

/-- Under `appendixVIExamplePMF`, the probability of observing aggregate action $A_1 = 1$ equals
$1/2$ in $\mathbb{R}$. -/
theorem toReal_appendixVIAggPMF_one : (appendixVIAggPMF 1).toReal = 1 / 2 := by
  rw [appendixVIAggPMF_eq_bind, toReal_bind_fintype, Fin.sum_univ_two]
  simp only [toReal_bernoulliHalfPMF, toReal_map_fintype, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one]
  norm_num

/-- Under `appendixVIExamplePMF`, the probability mass of $A_1 = 1$ equals $1/2$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem appendixVIAggPMF_one : appendixVIAggPMF 1 = 1 / 2 :=
  eq_one_div_of_toReal_eq (appendixVIAggPMF.apply_ne_top 1) (b := 2) (by decide)
    toReal_appendixVIAggPMF_one

lemma appendixVIAggPMF_one_ne_zero : appendixVIAggPMF 1 ≠ 0 := by
  intro h
  have h0 : (appendixVIAggPMF 1).toReal = 0 := by simp [h]
  linarith [toReal_appendixVIAggPMF_one]

private lemma toReal_appendixVIState2AggPMF_apply (x₁ x₂' : Fin 2) (a : ℕ) :
    (appendixVIState2AggPMF ((x₁, x₂'), a)).toReal =
      ∑ y₁ : Fin 2, (1 / 2 : ℝ) *
        ∑ y₂ : Fin 2, (1 / 2 : ℝ) *
          ∑ z₂ : Fin 2,
            if ((x₁, x₂'), a) = ((y₁, z₂), y₁.val + y₂.val) then
              (if z₂ = y₂ then (4 / 5 : ℝ) else 1 / 5)
            else 0 := by
  rw [appendixVIState2AggPMF_eq_bind, toReal_bind_fintype]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [toReal_bernoulliHalfPMF, toReal_bind_fintype]
  congr 1
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [toReal_bernoulliHalfPMF, toReal_map_fintype]
  congr 1
  exact Finset.sum_congr rfl fun z₂ _ ↦ by rw [toReal_appendixVIStep2PMF]

private lemma toReal_appendixVICondJointPMF_one_apply (x₁ x₂' : Fin 2) :
    (appendixVICondJointPMF 1 (x₁, x₂')).toReal =
      2 * (appendixVIState2AggPMF ((x₁, x₂'), 1)).toReal := by
  rw [appendixVICondJointPMF_apply_of_ne_zero appendixVIAggPMF_one_ne_zero, ENNReal.toReal_mul,
    ENNReal.toReal_inv, toReal_appendixVIAggPMF_one]
  ring

/-- Conditional joint probability $\mathbb{P}(X^1_2 = 0, X^2_2 = 0 \mid A_1 = 1) = 1/10$ in
$\mathbb{R}$ under `appendixVIExamplePMF`. -/
theorem toReal_appendixVICondJointPMF_one_zero_zero :
    (appendixVICondJointPMF 1 (0, 0)).toReal = 1 / 10 := by
  rw [toReal_appendixVICondJointPMF_one_apply, toReal_appendixVIState2AggPMF_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

/-- Conditional joint probability mass $\mathbb{P}(X^1_2 = 0, X^2_2 = 0 \mid A_1 = 1) = 1/10$ in
$\mathbb{R}_{\ge 0}^\infty$ under `appendixVIExamplePMF`. -/
theorem appendixVICondJointPMF_one_zero_zero :
    appendixVICondJointPMF 1 (0, 0) = 1 / 10 :=
  eq_one_div_of_toReal_eq ((appendixVICondJointPMF 1).apply_ne_top (0, 0)) (b := 10) (by decide)
    toReal_appendixVICondJointPMF_one_zero_zero

private lemma toReal_appendixVICondJointPMF_one_zero_one :
    (appendixVICondJointPMF 1 (0, 1)).toReal = 2 / 5 := by
  rw [toReal_appendixVICondJointPMF_one_apply, toReal_appendixVIState2AggPMF_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

private lemma toReal_appendixVICondJointPMF_one_one_zero :
    (appendixVICondJointPMF 1 (1, 0)).toReal = 2 / 5 := by
  rw [toReal_appendixVICondJointPMF_one_apply, toReal_appendixVIState2AggPMF_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

/-- Marginal conditional probability $\mathbb{P}(X^1_2 = 0 \mid A_1 = 1) = 1/2$ in $\mathbb{R}$
under `appendixVIExamplePMF`. -/
theorem toReal_appendixVICond1PMF_one_zero :
    (appendixVICond1PMF 1 0).toReal = 1 / 2 := by
  rw [appendixVICond1PMF_def, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun x₂ _ ↦ (appendixVICondJointPMF 1).apply_ne_top (0, x₂),
    Fin.sum_univ_two, toReal_appendixVICondJointPMF_one_zero_zero,
    toReal_appendixVICondJointPMF_one_zero_one]
  norm_num

/-- Marginal conditional probability mass $\mathbb{P}(X^1_2 = 0 \mid A_1 = 1) = 1/2$ in
$\mathbb{R}_{\ge 0}^\infty$ under `appendixVIExamplePMF`. -/
theorem appendixVICond1PMF_one_zero :
    appendixVICond1PMF 1 0 = 1 / 2 :=
  eq_one_div_of_toReal_eq ((appendixVICond1PMF 1).apply_ne_top 0) (b := 2) (by decide)
    toReal_appendixVICond1PMF_one_zero

/-- Marginal conditional probability $\mathbb{P}(X^2_2 = 0 \mid A_1 = 1) = 1/2$ in $\mathbb{R}$
under `appendixVIExamplePMF`. -/
theorem toReal_appendixVICond2PMF_one_zero :
    (appendixVICond2PMF 1 0).toReal = 1 / 2 := by
  rw [appendixVICond2PMF_def, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun x₁ _ ↦ (appendixVICondJointPMF 1).apply_ne_top (x₁, 0),
    Fin.sum_univ_two, toReal_appendixVICondJointPMF_one_zero_zero,
    toReal_appendixVICondJointPMF_one_one_zero]
  norm_num

/-- Marginal conditional probability mass $\mathbb{P}(X^2_2 = 0 \mid A_1 = 1) = 1/2$ in
$\mathbb{R}_{\ge 0}^\infty$ under `appendixVIExamplePMF`. -/
theorem appendixVICond2PMF_one_zero :
    appendixVICond2PMF 1 0 = 1 / 2 :=
  eq_one_div_of_toReal_eq ((appendixVICond2PMF 1).apply_ne_top 0) (b := 2) (by decide)
    toReal_appendixVICond2PMF_one_zero

/-- Strict non-factorization in $\mathbb{R}$ under `appendixVIExamplePMF`:
$\mathbb{P}(X^1_2 = 0, X^2_2 = 0 \mid A_1 = 1) \ne
\mathbb{P}(X^1_2 = 0 \mid A_1 = 1) \cdot \mathbb{P}(X^2_2 = 0 \mid A_1 = 1)$. -/
theorem toReal_appendixVICondJointPMF_one_ne_mul :
    (appendixVICondJointPMF 1 (0, 0)).toReal ≠
      (appendixVICond1PMF 1 0).toReal * (appendixVICond2PMF 1 0).toReal := by
  rw [toReal_appendixVICondJointPMF_one_zero_zero, toReal_appendixVICond1PMF_one_zero,
    toReal_appendixVICond2PMF_one_zero]
  norm_num

/-- Strict non-factorization in $\mathbb{R}_{\ge 0}^\infty$ under `appendixVIExamplePMF`:
$\mathbb{P}(X^1_2 = 0, X^2_2 = 0 \mid A_1 = 1) \ne
\mathbb{P}(X^1_2 = 0 \mid A_1 = 1) \cdot \mathbb{P}(X^2_2 = 0 \mid A_1 = 1)$. -/
theorem appendixVICondJointPMF_one_ne_mul :
    appendixVICondJointPMF 1 (0, 0) ≠
      appendixVICond1PMF 1 0 * appendixVICond2PMF 1 0 :=
  ne_mul_of_toReal_ne_mul toReal_appendixVICondJointPMF_one_ne_mul

/-! ### Symmetric-Dynamics `AggregateTeam` Counterexample to Conditional Independence -/

/-- Symmetric-dynamics `AggregateTeam` counterexample with trivial shared state `Unit`, binary local
states and actions $\mathrm{Fin}\,2$, uniform `bernoulliHalfPMF` initial local distributions,
stationary local transitions $x^i_{t+1} = x^i_t$ shared identically by both agents, and additive
action aggregation $a(u^1_t, u^2_t) = u^1_t + u^2_t \in \mathbb{N}$. -/
@[simps]
noncomputable def p1dCounterexampleTeam : AggregateTeam Unit (Fin 2) (Fin 2) ℕ Unit Unit where
  initShared := PMF.pure ()
  initLocal := bernoulliHalfPMF
  distShared := PMF.pure ()
  distLocal := PMF.pure ()
  agg u := u.1.val + u.2.val
  stepShared _ _ _ _ := ()
  stepLocal _ x _ _ _ := x
  stageCost _ _ _ := 0

/-- Deterministic symmetric behavioral strategy $U^i_t = X^i_t$ over horizon $T = 2$ for
`p1dCounterexampleTeam` under `infoP1d`. -/
noncomputable def p1dIdStrategy :
    AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × ℕ) (Fin 2) 2 :=
  deterministicStrategy fun _ x _ ↦ x

lemma p1dIdStrategy_def :
    p1dIdStrategy = deterministicStrategy fun _ x _ ↦ x := rfl

@[simp, grind =]
lemma p1dIdStrategy_apply (t : Fin 2) (x : Fin 2)
    (c : HistoryPrefix Unit (fun _ ↦ Unit × ℕ) t.val) :
    p1dIdStrategy t x c = PMF.pure x := rfl

lemma isDeterministicStrategy_p1dIdStrategy : IsDeterministicStrategy p1dIdStrategy :=
  isDeterministicStrategy_deterministicStrategy _

private lemma p1dCounterexample_initStatePMF :
    p1dCounterexampleTeam.toTeam.initStatePMF =
      bernoulliHalfPMF.bind fun x₁ ↦ bernoulliHalfPMF.map fun x₂ ↦ ((), x₁, x₂) := by
  rw [DecentralizedTeam.initStatePMF_def, AggregateTeam.toTeam_initShared,
    AggregateTeam.toTeam_initLocal, p1dCounterexampleTeam_initShared,
    p1dCounterexampleTeam_initLocal, PMF.pure_bind]

private lemma p1dCounterexample_distPMF :
    p1dCounterexampleTeam.toTeam.distPMF = PMF.pure ((), (), ()) := by
  rw [DecentralizedTeam.distPMF_def, AggregateTeam.toTeam_distShared,
    AggregateTeam.toTeam_distLocal, p1dCounterexampleTeam_distShared,
    p1dCounterexampleTeam_distLocal, PMF.pure_bind, PMF.pure_bind, PMF.pure_map]

private lemma rollout_p1dCounterexample_one (h1 : 1 ≤ 2) :
    rollout p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
        p1dIdStrategy p1dIdStrategy 1 h1 =
      bernoulliHalfPMF.bind fun x₁ ↦
        bernoulliHalfPMF.map fun x₂ ↦
          (((), x₁, x₂), (x₁, x₂), ((), ((), x₁.val + x₂.val))) := by
  rw [rollout_succ, rollout_zero, p1dCounterexample_initStatePMF, p1dCounterexample_distPMF]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    p1dIdStrategy_apply, PMF.pure_bind, PMF.pure_map, DecentralizedTeam.nextJointState_def,
    AggregateTeam.toTeam_stepShared, AggregateTeam.toTeam_stepLocal, infoP1d_initPriv₁,
    infoP1d_initPriv₂, infoP1d_initComm, infoP1d_stepPriv₁, infoP1d_stepPriv₂, infoP1d_stepIncr,
    p1dCounterexampleTeam_stepShared, p1dCounterexampleTeam_stepLocal, p1dCounterexampleTeam_agg]
  exact congrArg _ (funext fun x₁ ↦ rfl)

/-- At step $t = 1$ and common history $c_2 = ((), ((), 1))$ ($A_1 = 1$), the common-information
marginal probability in `p1dCounterexampleTeam` under `(p1dIdStrategy, p1dIdStrategy)` equals
$1/2$ in $\mathbb{R}$. -/
theorem toReal_commPMF_p1dCounterexample :
    (commPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))).toReal = 1 / 2 := by
  rw [commPMF_def, rollout_p1dCounterexample_one]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [toReal_bind_fintype, Fin.sum_univ_two]
  simp only [toReal_bernoulliHalfPMF, toReal_map_fintype, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Prod.mk.injEq]
  norm_num

/-- At step $t = 1$ and common history $c_2 = ((), ((), 1))$, `commPMF` evaluates to $1/2$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem commPMF_p1dCounterexample :
    commPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) = 1 / 2 :=
  eq_one_div_of_toReal_eq
    ((commPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega)).apply_ne_top _)
    (b := 2) (by decide) toReal_commPMF_p1dCounterexample

/-- Common history $c_2 = ((), ((), 1))$ has strictly positive probability under
`(p1dIdStrategy, p1dIdStrategy)` in `p1dCounterexampleTeam`. -/
theorem commPMF_p1dCounterexample_ne_zero :
    commPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) ≠ 0 := by
  intro h
  have h0 : (commPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))).toReal = 0 := by simp [h]
  linarith [toReal_commPMF_p1dCounterexample]

private lemma toReal_condJointPrivPMF_p1dCounterexample_apply (p₁ p₂ : Fin 2) :
    (condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (p₁, p₂)).toReal =
      2 * ∑ x : Unit × Fin 2 × Fin 2,
        ∑ y₁ : Fin 2, (1 / 2 : ℝ) *
          ∑ y₂ : Fin 2,
            if (x, (p₁, p₂), ((), ((), 1))) =
                (((), y₁, y₂), (y₁, y₂), ((), ((), y₁.val + y₂.val))) then
              (1 / 2 : ℝ)
            else 0 := by
  rw [condJointPrivPMF_apply_of_ne_zero p1dCounterexampleTeam.toTeam
      (infoP1d p1dCounterexampleTeam) p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))
      commPMF_p1dCounterexample_ne_zero (p₁, p₂),
    tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_commPMF_p1dCounterexample,
    ENNReal.toReal_sum]
  · have hterm : ∀ x : Unit × Fin 2 × Fin 2,
        (rollout p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
          p1dIdStrategy p1dIdStrategy 1 (by omega) (x, (p₁, p₂), ((), ((), 1)))).toReal =
          ∑ y₁ : Fin 2, (1 / 2 : ℝ) *
            ∑ y₂ : Fin 2,
              if (x, (p₁, p₂), ((), ((), 1))) =
                  (((), y₁, y₂), (y₁, y₂), ((), ((), y₁.val + y₂.val))) then
                (1 / 2 : ℝ)
              else 0 := fun x ↦ by
      rw [rollout_p1dCounterexample_one, toReal_bind_fintype]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [toReal_bernoulliHalfPMF, toReal_map_fintype]
      congr 1
      exact Finset.sum_congr rfl fun y₂ _ ↦ by rw [toReal_bernoulliHalfPMF]
    simp_rw [hterm]
    ring
  · intro x _
    exact (rollout _ _ _ _ 1 _).apply_ne_top _

/-- In `p1dCounterexampleTeam` under `infoP1d` and `(p1dIdStrategy, p1dIdStrategy)`, the conditional
joint probability of $(X^1_2, X^2_2) = (0, 0)$ given $A_1 = 1$ equals $0$ in $\mathbb{R}$. -/
theorem toReal_condJointPrivPMF_p1dCounterexample_zero_zero :
    (condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (0, 0)).toReal = 0 := by
  rw [toReal_condJointPrivPMF_p1dCounterexample_apply]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

/-- In `p1dCounterexampleTeam` under `infoP1d`, `condJointPrivPMF` at $(0, 0)$ given $A_1 = 1$
equals $0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem condJointPrivPMF_p1dCounterexample_zero_zero :
    condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (0, 0) = 0 :=
  eq_zero_of_toReal_eq_zero
    ((condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))).apply_ne_top (0, 0))
    toReal_condJointPrivPMF_p1dCounterexample_zero_zero

private lemma toReal_condJointPrivPMF_p1dCounterexample_zero_one :
    (condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (0, 1)).toReal = 1 / 2 := by
  rw [toReal_condJointPrivPMF_p1dCounterexample_apply]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

private lemma toReal_condJointPrivPMF_p1dCounterexample_one_zero :
    (condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (1, 0)).toReal = 1 / 2 := by
  rw [toReal_condJointPrivPMF_p1dCounterexample_apply]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Prod.mk.injEq]
  norm_num

/-- In `p1dCounterexampleTeam` under `infoP1d`, agent $1$'s marginal conditional probability
$\mathbb{P}(X^1_2 = 0 \mid A_1 = 1)$ equals $1/2$ in $\mathbb{R}$. -/
theorem toReal_condPriv1PMF_p1dCounterexample_zero :
    (condPriv1PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0).toReal = 1 / 2 := by
  rw [condPriv1PMF_def, PMF.map_fst_apply_fintype, ENNReal.toReal_sum]
  · rw [Fin.sum_univ_two, toReal_condJointPrivPMF_p1dCounterexample_zero_zero,
      toReal_condJointPrivPMF_p1dCounterexample_zero_one]
    norm_num
  · intro x₂ _
    exact PMF.apply_ne_top _ (0, x₂)

/-- In `p1dCounterexampleTeam` under `infoP1d`, agent $1$'s marginal conditional probability mass
$\mathbb{P}(X^1_2 = 0 \mid A_1 = 1)$ equals $1/2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem condPriv1PMF_p1dCounterexample_zero :
    condPriv1PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0 = 1 / 2 :=
  eq_one_div_of_toReal_eq
    ((condPriv1PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))).apply_ne_top 0)
    (b := 2) (by decide) toReal_condPriv1PMF_p1dCounterexample_zero

/-- In `p1dCounterexampleTeam` under `infoP1d`, agent $2$'s marginal conditional probability
$\mathbb{P}(X^2_2 = 0 \mid A_1 = 1)$ equals $1/2$ in $\mathbb{R}$. -/
theorem toReal_condPriv2PMF_p1dCounterexample_zero :
    (condPriv2PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0).toReal = 1 / 2 := by
  rw [condPriv2PMF_def, PMF.map_snd_apply_fintype, ENNReal.toReal_sum]
  · rw [Fin.sum_univ_two, toReal_condJointPrivPMF_p1dCounterexample_zero_zero,
      toReal_condJointPrivPMF_p1dCounterexample_one_zero]
    norm_num
  · intro x₁ _
    exact PMF.apply_ne_top _ (x₁, 0)

/-- In `p1dCounterexampleTeam` under `infoP1d`, agent $2$'s marginal conditional probability mass
$\mathbb{P}(X^2_2 = 0 \mid A_1 = 1)$ equals $1/2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem condPriv2PMF_p1dCounterexample_zero :
    condPriv2PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0 = 1 / 2 :=
  eq_one_div_of_toReal_eq
    ((condPriv2PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1))).apply_ne_top 0)
    (b := 2) (by decide) toReal_condPriv2PMF_p1dCounterexample_zero

/-- Failure of conditional independence in $\mathbb{R}$ for `p1dCounterexampleTeam` under
`infoP1d`: at $t = 1$ and $c_2 = ((), ((), 1))$, the conditional joint probability of $(0, 0)$ does
not equal the product of the conditional marginals. -/
theorem toReal_condJointPrivPMF_p1dCounterexample_ne_mul :
    (condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (0, 0)).toReal ≠
      (condPriv1PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
        p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0).toReal *
      (condPriv2PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
        p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0).toReal := by
  rw [toReal_condJointPrivPMF_p1dCounterexample_zero_zero,
    toReal_condPriv1PMF_p1dCounterexample_zero, toReal_condPriv2PMF_p1dCounterexample_zero]
  norm_num

/-- Failure of conditional independence in $\mathbb{R}_{\ge 0}^\infty$ for `p1dCounterexampleTeam`
under `infoP1d`: at $t = 1$ and $c_2 = ((), ((), 1))$, `condJointPrivPMF` at $(0, 0)$ differs from
the product of `condPriv1PMF` and `condPriv2PMF`. -/
theorem condJointPrivPMF_p1dCounterexample_ne_mul :
    condJointPrivPMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
      p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) (0, 0) ≠
      condPriv1PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
        p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0 *
      condPriv2PMF p1dCounterexampleTeam.toTeam (infoP1d p1dCounterexampleTeam)
        p1dIdStrategy p1dIdStrategy 1 (by omega) ((), ((), 1)) 0 :=
  ne_mul_of_toReal_ne_mul toReal_condJointPrivPMF_p1dCounterexample_ne_mul

/-- Existential witness on `AggregateTeam` under `infoP1d` showing that even for symmetric
deterministic strategies, private local states need not be conditionally independent given a
positive-probability common aggregate-action history. -/
theorem exists_infoP1d_condJointPrivPMF_ne_mul :
    ∃ (M : AggregateTeam Unit (Fin 2) (Fin 2) ℕ Unit Unit)
      (g : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × ℕ) (Fin 2) 2)
      (t : ℕ) (ht : t ≤ 2) (c : HistoryPrefix Unit (fun _ ↦ Unit × ℕ) t)
      (x₁ x₂ : Fin 2),
      IsDeterministicStrategy g ∧
        commPMF M.toTeam (infoP1d M) g g t ht c ≠ 0 ∧
        condJointPrivPMF M.toTeam (infoP1d M) g g t ht c (x₁, x₂) ≠
          condPriv1PMF M.toTeam (infoP1d M) g g t ht c x₁ *
            condPriv2PMF M.toTeam (infoP1d M) g g t ht c x₂ :=
  ⟨p1dCounterexampleTeam, p1dIdStrategy, 1, by omega, ((), ((), 1)), 0, 0,
    isDeterministicStrategy_p1dIdStrategy, commPMF_p1dCounterexample_ne_zero,
    condJointPrivPMF_p1dCounterexample_ne_mul⟩

/-! ### Coordinator Belief Factorization and Strategy-Independent Update for `infoP1d` -/

section CoordinatorBeliefP1d

variable {X₀ A : Type u} {X U W₀ W : Type*}

/-- Along the `coordRollout` support of `M.toTeam` under `infoP1d M`, private observations equal the
current local states and `currentShared` of the common history equals the current shared state. -/
lemma mem_support_coordRollout_infoP1d_eq (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (X × X) ×
      HistoryPrefix X₀ (fun _ ↦ X₀ × A) t × PrescHistory (fun _ ↦ X) U t}
    (hq : q ∈ (coordRollout M.toTeam (infoP1d M) d t ht).support) :
    q.2.1.1 = q.1.2.1 ∧ q.2.1.2 = q.1.2.2 ∧ currentShared q.2.2.1 = q.1.1 :=
  coordRollout_support_invariant M.toTeam (infoP1d M) d
    (fun _ x p c ↦ p.1 = x.2.1 ∧ p.2 = x.2.2 ∧ currentShared c = x.1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) ht hq

/-- Coordinator's conditional joint local belief $\Pi^{1,2}_t \in \Delta(\mathcal{X} \times
\mathcal{X})$ in `infoP1d`, obtained by projecting the private/local state pair from `coordBelief`.
-/
noncomputable def coordJointLocalP1d (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t) (γs : PrescHistory (fun _ ↦ X) U t) :
    PMF (X × X) :=
  (coordBelief M.toTeam (infoP1d M) d t ht c γs).map fun xp ↦ xp.2

lemma coordJointLocalP1d_def (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t) (γs : PrescHistory (fun _ ↦ X) U t) :
    coordJointLocalP1d M d t ht c γs =
      (coordBelief M.toTeam (infoP1d M) d t ht c γs).map fun xp ↦ xp.2 := rfl

/-- Embeds a known shared state $x_0 \in \mathcal{X}^0$ and a joint local belief
$\pi_{12} \in \Delta(\mathcal{X} \times \mathcal{X})$ into the full coordinator belief space
`CoordBelief X₀ X (fun _ ↦ X) t` supported on $\{((x_0, x_1, x_2), (x_1, x_2))\}$. -/
noncomputable def factoredBeliefP1d {t : ℕ} (x₀ : X₀) (π₁₂ : PMF (X × X)) :
    CoordBelief X₀ X (fun _ ↦ X) t :=
  π₁₂.map fun ⟨x₁, x₂⟩ ↦ ((x₀, x₁, x₂), (x₁, x₂))

lemma factoredBeliefP1d_def {t : ℕ} (x₀ : X₀) (π₁₂ : PMF (X × X)) :
    factoredBeliefP1d (t := t) x₀ π₁₂ =
      π₁₂.map fun ⟨x₁, x₂⟩ ↦ ((x₀, x₁, x₂), (x₁, x₂)) := rfl

@[simp, grind =]
lemma factoredBeliefP1d_apply_diag {t : ℕ} (x₀ : X₀) (π₁₂ : PMF (X × X)) (x₁ x₂ : X) :
    factoredBeliefP1d (t := t) x₀ π₁₂ ((x₀, x₁, x₂), (x₁, x₂)) = π₁₂ (x₁, x₂) :=
  pmf_map_injective_apply π₁₂
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h ⊢
      exact h.2)
    (x₁, x₂)

lemma factoredBeliefP1d_apply_of_ne {t : ℕ} (x₀ : X₀) (π₁₂ : PMF (X × X))
    {xp : BeliefState X₀ X (fun _ ↦ X) t} (hne : xp.1 ≠ (x₀, xp.2.1, xp.2.2)) :
    factoredBeliefP1d (t := t) x₀ π₁₂ xp = 0 :=
  pmf_map_eq_zero_of_forall_ne π₁₂ fun ⟨x₁, x₂⟩ h ↦ by
    rcases xp with ⟨⟨y₀, y₁, y₂⟩, ⟨p₁, p₂⟩⟩
    dsimp only at h hne
    simp only [ne_eq, Prod.mk.injEq] at h hne
    exact hne ⟨h.1.1, h.1.2.1.trans h.2.1.symm, h.1.2.2.trans h.2.2.symm⟩

@[simp, grind =]
lemma factoredBeliefP1d_map_snd {t : ℕ} (x₀ : X₀) (π₁₂ : PMF (X × X)) :
    (factoredBeliefP1d (t := t) x₀ π₁₂).map (fun xp ↦ xp.2) = π₁₂ := by
  rw [factoredBeliefP1d_def, PMF.map_comp]
  exact PMF.map_id π₁₂

lemma factoredBeliefP1d_map_state_apply {t : ℕ} (x₀_curr : X₀) (π₁₂ : PMF (X × X))
    (x₀ : X₀) (x₁ x₂ : X) :
    ((factoredBeliefP1d (t := t) x₀_curr π₁₂).map (fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)))
        (x₀, x₁, x₂) =
      PMF.pure x₀_curr x₀ * π₁₂ (x₁, x₂) := by
  rw [factoredBeliefP1d_def, PMF.map_comp]
  change (π₁₂.map fun p : X × X ↦ (x₀_curr, p.1, p.2)) (x₀, x₁, x₂) = _
  by_cases hx₀ : x₀ = x₀_curr
  · subst hx₀
    rw [PMF.pure_apply_self, one_mul]
    exact pmf_map_injective_apply π₁₂
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h ⊢
        exact h.2)
      (x₁, x₂)
  · rw [PMF.pure_apply_of_ne x₀_curr x₀ hx₀, zero_mul]
    exact pmf_map_eq_zero_of_forall_ne π₁₂ fun ⟨_, _⟩ h ↦ hx₀ (Prod.mk.inj h).1

lemma factoredBeliefP1d_map_fst_apply {t : ℕ} (x₀_curr : X₀) (π₁₂ : PMF (X × X))
    (x₀ : X₀) (x₁ x₂ : X) :
    ((factoredBeliefP1d (t := t) x₀_curr π₁₂).map Prod.fst) (x₀, x₁, x₂) =
      PMF.pure x₀_curr x₀ * π₁₂ (x₁, x₂) := by
  have hcomp :
      (factoredBeliefP1d (t := t) x₀_curr π₁₂).map Prod.fst =
        (factoredBeliefP1d (t := t) x₀_curr π₁₂).map (fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)) := by
    simp [factoredBeliefP1d_def, PMF.map_comp, Function.comp_def]
  rw [hcomp, factoredBeliefP1d_map_state_apply]

/-- For any coordination strategy `d` and any reachable coordinator observation
$(c, \gamma_s) \in \mathrm{support}(\mathrm{coordObsPMF})$ in `infoP1d`, the full coordinator belief
`coordBelief` factors as `factoredBeliefP1d (currentShared c) (coordJointLocalP1d M d t ht c γs)`.
-/
theorem coordBelief_infoP1d_eq_factoredBeliefP1d (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M.toTeam (infoP1d M) d t ht).support) :
    coordBelief M.toTeam (infoP1d M) d t ht c γs =
      factoredBeliefP1d (currentShared c) (coordJointLocalP1d M d t ht c γs) := by
  have hobs : coordObsPMF M.toTeam (infoP1d M) d t ht (c, γs) ≠ 0 :=
    (PMF.mem_support_iff _ _).mp hsupp
  rw [factoredBeliefP1d_def, coordJointLocalP1d_def, PMF.map_comp]
  refine pmf_eq_map_of_support _ _ fun xp hxp ↦ ?_
  have hroll : (xp.1, xp.2, c, γs) ∈ (coordRollout M.toTeam (infoP1d M) d t ht).support :=
    (mem_support_coordBelief_iff M.toTeam (infoP1d M) d t ht hobs xp).mp hxp
  obtain ⟨hp₁, hp₂, hx₀⟩ := mem_support_coordRollout_infoP1d_eq M d ht hroll
  rcases xp with ⟨⟨y₀, y₁, y₂⟩, ⟨p₁, p₂⟩⟩
  simp only [Function.comp_apply] at hp₁ hp₂ hx₀ ⊢
  subst hp₁ hp₂ hx₀
  rfl

/-- Pointwise coordinator belief factorization $\pi_t(x^0, x^1, x^2) =
\delta_{X^0_t}(x^0) \, \pi^{1,2}_t(x^1, x^2)$ in `infoP1d` on the projected tuple
`(xp.1.1, xp.2.1, xp.2.2)` for any reachable coordinator observation $(c, \gamma_s)$. -/
theorem coordBelief_infoP1d_state_apply (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M.toTeam (infoP1d M) d t ht).support)
    (x₀ : X₀) (x₁ x₂ : X) :
    ((coordBelief M.toTeam (infoP1d M) d t ht c γs).map (fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)))
        (x₀, x₁, x₂) =
      PMF.pure (currentShared c) x₀ * coordJointLocalP1d M d t ht c γs (x₁, x₂) := by
  rw [coordBelief_infoP1d_eq_factoredBeliefP1d M d t ht hsupp, factoredBeliefP1d_map_state_apply]

/-- Pointwise coordinator state-marginal factorization $\pi_t(x^0, x^1, x^2) =
\delta_{X^0_t}(x^0) \, \pi^{1,2}_t(x^1, x^2)$ in `infoP1d` on the system state projection `Prod.fst`
for any reachable coordinator observation $(c, \gamma_s)$. -/
theorem coordBelief_infoP1d_map_fst_apply (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M.toTeam (infoP1d M) d t ht).support)
    (x₀ : X₀) (x₁ x₂ : X) :
    ((coordBelief M.toTeam (infoP1d M) d t ht c γs).map Prod.fst) (x₀, x₁, x₂) =
      PMF.pure (currentShared c) x₀ * coordJointLocalP1d M d t ht c γs (x₁, x₂) := by
  rw [coordBelief_infoP1d_eq_factoredBeliefP1d M d t ht hsupp, factoredBeliefP1d_map_fst_apply]

/-- At initial step $t = 0$, the initial common-information distribution `initCommPMF` of
`M.toTeam` under `infoP1d M` equals `M.initShared`. -/
@[simp, grind =]
lemma initCommPMF_infoP1d (M : AggregateTeam X₀ X U A W₀ W) :
    initCommPMF M.toTeam (infoP1d M) = M.initShared := by
  rw [initCommPMF_def, DecentralizedTeam.initStatePMF_def, AggregateTeam.toTeam_initShared,
    AggregateTeam.toTeam_initLocal]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, infoP1d_initComm]
  conv_rhs => rw [← PMF.bind_pure M.initShared]
  refine congrArg _ (funext fun x₀ ↦ ?_)
  simp only [PMF.bind_const]
  exact M.initLocal.map_const x₀

private lemma prodLocalPMF_apply (μ : PMF X) (x₁ x₂ : X) :
    (μ.bind fun y₁ ↦ μ.map fun y₂ ↦ (y₁, y₂)) (x₁, x₂) = μ x₁ * μ x₂ := by
  simpa using tripleBindMap_apply (PMF.pure () : PMF Unit) (fun _ ↦ μ) (fun _ _ ↦ μ)
    { toFun := fun q ↦ q.2
      invFun := fun p ↦ ((), p)
      left_inv := fun ⟨⟨⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl } () x₁ x₂

/-- At initial step $t = 0$, for any initial shared state
$c_0 \in \mathrm{support}(M.\mathrm{initShared})$, `initCoordBelief` under `infoP1d M` equals
`factoredBeliefP1d c₀` applied to the product initial local distribution
`M.initLocal × M.initLocal`. -/
theorem initCoordBelief_infoP1d_eq_factoredBeliefP1d (M : AggregateTeam X₀ X U A W₀ W)
    {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M.toTeam (infoP1d M) c₀ =
      factoredBeliefP1d c₀ (M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₁, x₂)) := by
  have hc₀_ne : M.initShared c₀ ≠ 0 := (PMF.mem_support_iff _ _).mp hc₀
  have hc₀_top : M.initShared c₀ ≠ ∞ := M.initShared.apply_ne_top c₀
  have hcomm : initCommPMF M.toTeam (infoP1d M) c₀ ≠ 0 := by
    rwa [initCommPMF_infoP1d]
  ext xp
  rw [initCoordBelief_apply_of_ne_zero M.toTeam (infoP1d M) hcomm xp, initCommPMF_infoP1d]
  by_cases hxp : xp.1 = (c₀, xp.2.1, xp.2.2)
  · rcases xp with ⟨⟨y₀, y₁, y₂⟩, ⟨x₁, x₂⟩⟩
    dsimp only at hxp
    simp only [Prod.mk.injEq] at hxp
    rcases hxp with ⟨hy₀, hy₁, hy₂⟩
    subst y₀ y₁ y₂
    rw [factoredBeliefP1d_apply_diag, prodLocalPMF_apply, initBeliefCommPMF_def]
    have hinj : Function.Injective
        (fun x : X₀ × X × X ↦
          ((x, ((infoP1d M).initPriv₁ x, (infoP1d M).initPriv₂ x)), (infoP1d M).initComm x)) :=
      fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).1
    have hval := pmf_map_injective_apply M.toTeam.initStatePMF hinj (c₀, x₁, x₂)
    simp only [infoP1d_initPriv₁, infoP1d_initPriv₂, infoP1d_initComm] at hval ⊢
    rw [hval, DecentralizedTeam.initStatePMF_apply, AggregateTeam.toTeam_initShared,
      AggregateTeam.toTeam_initLocal]
    calc
      (M.initShared c₀ * M.initLocal x₁ * M.initLocal x₂) * (M.initShared c₀)⁻¹
          = (M.initShared c₀ * (M.initShared c₀)⁻¹) * (M.initLocal x₁ * M.initLocal x₂) := by
          ac_rfl
      _ = M.initLocal x₁ * M.initLocal x₂ := by
          rw [ENNReal.mul_inv_cancel hc₀_ne hc₀_top, one_mul]
  · rw [factoredBeliefP1d_apply_of_ne c₀ _ hxp, initBeliefCommPMF_def,
      pmf_map_eq_zero_of_forall_ne, zero_mul]
    rintro ⟨z₀, z₁, z₂⟩ hx
    rcases xp with ⟨⟨y₀, y₁, y₂⟩, ⟨p₁, p₂⟩⟩
    dsimp only at hx hxp
    simp only [infoP1d_initPriv₁, infoP1d_initPriv₂, infoP1d_initComm, Prod.mk.injEq] at hx hxp
    exact hxp ⟨hx.1.1.1.trans hx.2.symm, hx.1.1.2.1.trans hx.1.2.1.symm,
      hx.1.1.2.2.trans hx.1.2.2.symm⟩

/-- At initial step $t = 0$, for any initial shared state
$c_0 \in \mathrm{support}(M.\mathrm{initShared})$, the coordinator's joint local belief
$\Pi^{1,2}_1$ assigns product probability
$M.\mathrm{initLocal}(x_1) \cdot M.\mathrm{initLocal}(x_2)$. -/
theorem coordJointLocalP1d_zero_apply (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) (γs : PrescHistory (fun _ ↦ X) U 0)
    (x₁ x₂ : X) :
    coordJointLocalP1d M d 0 h0 c₀ γs (x₁, x₂) = M.initLocal x₁ * M.initLocal x₂ := by
  rw [coordJointLocalP1d_def, coordBelief_zero,
    initCoordBelief_infoP1d_eq_factoredBeliefP1d M hc₀, factoredBeliefP1d_map_snd,
    prodLocalPMF_apply]

/-- Unnormalized Bayesian numerator of the joint local belief update $\eta_t$ in `infoP1d`,
summing over local state pairs $x \in \mathcal{X}^2$ and control pairs $u \in \mathcal{U}^2$ such
that $a(u) = a$ without any dependence on $X^0_{t+1}$ or on the coordination strategy. -/
noncomputable def etaP1dUnnorm (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) (x' : X × X) : ℝ≥0∞ :=
  ∑' xu : (X × X) × (U × U),
    @ite ℝ≥0∞ (M.agg xu.2 = a) (Classical.propDecidable _)
      (π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2 *
        (M.distLocal.map (M.stepLocal t xu.1.1 x₀ a)) x'.1 *
        (M.distLocal.map (M.stepLocal t xu.1.2 x₀ a)) x'.2) 0

lemma etaP1dUnnorm_def (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) (x' : X × X) :
    etaP1dUnnorm M t x₀ π₁₂ γ a x' =
      ∑' xu : (X × X) × (U × U),
        @ite ℝ≥0∞ (M.agg xu.2 = a) (Classical.propDecidable _)
          (π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2 *
            (M.distLocal.map (M.stepLocal t xu.1.1 x₀ a)) x'.1 *
            (M.distLocal.map (M.stepLocal t xu.1.2 x₀ a)) x'.2) 0 := rfl

/-- Normalizing denominator of $\eta_t$ in `infoP1d`, equal to the probability of generating
aggregate action $A_t = a$ from joint local belief $\pi_{12}$ and prescription $\gamma$. -/
noncomputable def etaP1dDenom (M : AggregateTeam X₀ X U A W₀ W) {t : ℕ}
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) : ℝ≥0∞ :=
  ∑' xu : (X × X) × (U × U),
    @ite ℝ≥0∞ (M.agg xu.2 = a) (Classical.propDecidable _)
      (π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2) 0

lemma etaP1dDenom_def (M : AggregateTeam X₀ X U A W₀ W) {t : ℕ}
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) :
    etaP1dDenom M π₁₂ γ a =
      ∑' xu : (X × X) × (U × U),
        @ite ℝ≥0∞ (M.agg xu.2 = a) (Classical.propDecidable _)
          (π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2) 0 := rfl

private noncomputable def localActionPMF {t : ℕ} (π₁₂ : PMF (X × X))
    (γ : Prescription (fun _ ↦ X) U t) : PMF ((X × X) × (U × U)) :=
  π₁₂.bind fun x ↦ (γ x.1).bind fun u₁ ↦ (γ x.2).map fun u₂ ↦ (x, (u₁, u₂))

private lemma localActionPMF_apply {t : ℕ} (π₁₂ : PMF (X × X))
    (γ : Prescription (fun _ ↦ X) U t) (xu : (X × X) × (U × U)) :
    localActionPMF π₁₂ γ xu = π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2 := by
  rcases xu with ⟨x, u₁, u₂⟩
  exact tripleBindMap_apply π₁₂ (fun p ↦ γ p.1) (fun p _ ↦ γ p.2)
    { toFun := fun ⟨p, v₁, v₂⟩ ↦ (p, (v₁, v₂))
      invFun := fun ⟨p, v₁, v₂⟩ ↦ (p, v₁, v₂)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl } x u₁ u₂

private lemma etaP1dDenom_eq_map_agg (M : AggregateTeam X₀ X U A W₀ W) {t : ℕ}
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) :
    etaP1dDenom M π₁₂ γ a = ((localActionPMF π₁₂ γ).map fun xu ↦ M.agg xu.2) a := by
  classical
  rw [PMF.map_apply, etaP1dDenom_def]
  refine tsum_congr fun xu ↦ ?_
  by_cases ha : M.agg xu.2 = a
  · rw [ite_eq_left (hc := ha), ite_eq_left (hc := ha.symm), localActionPMF_apply]
  · have hna : a ≠ M.agg xu.2 := fun h ↦ ha h.symm
    rw [ite_eq_right (hnc := ha), ite_eq_right (hnc := hna)]

lemma etaP1dDenom_le_one (M : AggregateTeam X₀ X U A W₀ W) {t : ℕ}
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) :
    etaP1dDenom M π₁₂ γ a ≤ 1 := by
  rw [etaP1dDenom_eq_map_agg]
  exact PMF.coe_le_one _ a

lemma etaP1dDenom_ne_top (M : AggregateTeam X₀ X U A W₀ W) {t : ℕ}
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) :
    etaP1dDenom M π₁₂ γ a ≠ ∞ := by
  rw [etaP1dDenom_eq_map_agg]
  exact PMF.apply_ne_top _ a

/-- Summing `etaP1dUnnorm` over all next local state pairs $x' \in \mathcal{X} \times \mathcal{X}$
yields `etaP1dDenom`. -/
lemma tsum_etaP1dUnnorm_eq_etaP1dDenom (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) :
    (∑' x' : X × X, etaP1dUnnorm M t x₀ π₁₂ γ a x') = etaP1dDenom M π₁₂ γ a := by
  classical
  simp_rw [etaP1dUnnorm_def]
  rw [tsum_comm, etaP1dDenom_def]
  refine tsum_congr fun xu ↦ ?_
  by_cases ha : M.agg xu.2 = a
  · simp_rw [ite_eq_left (hc := ha)]
    rw [tsum_prod' (f := fun x' : X × X ↦
      π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2 *
        (M.distLocal.map (M.stepLocal t xu.1.1 x₀ a)) x'.1 *
        (M.distLocal.map (M.stepLocal t xu.1.2 x₀ a)) x'.2)]
    simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · simp_rw [ite_eq_right (hnc := ha)]
    exact tsum_zero

/-- Strategy-independent (and $X^0_{t+1}$-independent) Bayesian update transformation
$\eta_t(x_0, \pi_{12}, \gamma, a)$ for the coordinator's joint local belief $\Pi^{1,2}_t$ in
`infoP1d`, normalized via `PMF.normalize` when `etaP1dDenom M π₁₂ γ a ≠ 0` and falling back to
$\pi_{12}$ otherwise. -/
noncomputable def etaP1d (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) : PMF (X × X) :=
  @dite (PMF (X × X)) (etaP1dDenom M π₁₂ γ a ≠ 0) (Classical.propDecidable _)
    (fun hd ↦ PMF.normalize (etaP1dUnnorm M t x₀ π₁₂ γ a)
      (by rwa [tsum_etaP1dUnnorm_eq_etaP1dDenom])
      (by rw [tsum_etaP1dUnnorm_eq_etaP1dDenom]; exact etaP1dDenom_ne_top M π₁₂ γ a))
    (fun _ ↦ π₁₂)

theorem etaP1d_apply_of_ne_zero (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) {a : A}
    (ha : etaP1dDenom M π₁₂ γ a ≠ 0) (x' : X × X) :
    etaP1d M t x₀ π₁₂ γ a x' =
      etaP1dUnnorm M t x₀ π₁₂ γ a x' * (etaP1dDenom M π₁₂ γ a)⁻¹ :=
  dite_normalize_apply_of_ne_zero _ _ _ _ ha
    (tsum_etaP1dUnnorm_eq_etaP1dDenom M t x₀ π₁₂ γ a) x'

lemma etaP1d_of_eq_zero (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) {a : A}
    (ha : etaP1dDenom M π₁₂ γ a = 0) :
    etaP1d M t x₀ π₁₂ γ a = π₁₂ :=
  dite_normalize_of_eq_zero _ _ _ _ ha

theorem etaP1d_mul_etaP1dDenom (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ) (x₀ : X₀)
    (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (a : A) (x' : X × X) :
    etaP1d M t x₀ π₁₂ γ a x' * etaP1dDenom M π₁₂ γ a = etaP1dUnnorm M t x₀ π₁₂ γ a x' :=
  dite_normalize_mul _ _ _ _ (tsum_etaP1dUnnorm_eq_etaP1dDenom M t x₀ π₁₂ γ a)
    (etaP1dDenom_ne_top M π₁₂ γ a) x'

private lemma stepNextPMF_infoP1d_factoredBeliefP1d_eq_bind (M : AggregateTeam X₀ X U A W₀ W)
    (t : ℕ) (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) :
    stepNextPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ =
      (localActionPMF π₁₂ γ).bind fun xu ↦
        M.toTeam.distPMF.map
          (stepTransitionTuple M.toTeam (infoP1d M) t (x₀, xu.1.1, xu.1.2) xu.1 xu.2) := by
  rw [stepNextPMF_def, factoredBeliefP1d_def, localActionPMF]
  simp [PMF.bind_map, PMF.bind_bind, Function.comp_def]

lemma stepNextPMF_infoP1d_factoredBeliefP1d_apply_diag (M : AggregateTeam X₀ X U A W₀ W)
    (t : ℕ) (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t)
    (x₀' : X₀) (x₁' x₂' : X) (a : A) :
    stepNextPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ
        (((x₀', x₁', x₂'), (x₁', x₂')), (x₀', a)) =
      (M.distShared.map (M.stepShared t x₀ a)) x₀' *
        etaP1dUnnorm M t x₀ π₁₂ γ a (x₁', x₂') := by
  classical
  rw [stepNextPMF_infoP1d_factoredBeliefP1d_eq_bind, PMF.bind_apply, etaP1dUnnorm_def,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun xu ↦ ?_
  rw [localActionPMF_apply]
  by_cases ha : M.agg xu.2 = a
  · rw [ite_eq_left (hc := ha), PMF.map_apply]
    simp only [stepTransitionTuple_def, DecentralizedTeam.nextJointState_def,
      AggregateTeam.toTeam_stepShared, AggregateTeam.toTeam_stepLocal,
      infoP1d_stepPriv₁, infoP1d_stepPriv₂, infoP1d_stepIncr, ha]
    have hdist := distPMF_tsum_ite_prod3 M.toTeam
      (M.stepShared t x₀ a)
      (M.stepLocal t xu.1.1 x₀ a)
      (M.stepLocal t xu.1.2 x₀ a) x₀' x₁' x₂'
      (P := fun w ↦
        (((x₀', x₁', x₂'), (x₁', x₂')), (x₀', a)) =
          (((M.stepShared t x₀ a w.1,
             M.stepLocal t xu.1.1 x₀ a w.2.1,
             M.stepLocal t xu.1.2 x₀ a w.2.2),
            (M.stepLocal t xu.1.1 x₀ a w.2.1,
             M.stepLocal t xu.1.2 x₀ a w.2.2)),
           (M.stepShared t x₀ a w.1, a)))
      (fun w ↦ by
        constructor
        · intro h
          exact ⟨congrArg (·.1.1.1) h, congrArg (·.1.2.1) h, congrArg (·.1.2.2) h⟩
        · rintro ⟨h0, h1, h2⟩
          simp [h0, h1, h2])
    simp only [AggregateTeam.toTeam_distShared, AggregateTeam.toTeam_distLocal] at hdist
    trans (π₁₂ xu.1 * γ xu.1.1 xu.2.1 * γ xu.1.2 xu.2.2) *
        ((M.distShared.map (M.stepShared t x₀ a)) x₀' *
          (M.distLocal.map (M.stepLocal t xu.1.1 x₀ a)) x₁' *
          (M.distLocal.map (M.stepLocal t xu.1.2 x₀ a)) x₂')
    · congr 1
    · ac_rfl
  · rw [ite_eq_right (hnc := ha), mul_zero,
      pmf_map_eq_zero_of_forall_ne M.toTeam.distPMF, mul_zero]
    intro w hw
    simp only [stepTransitionTuple_def, infoP1d_stepIncr, Prod.mk.injEq] at hw
    exact ha hw.2.2.symm

lemma stepNextPMF_infoP1d_factoredBeliefP1d_apply_of_ne (M : AggregateTeam X₀ X U A W₀ W)
    (t : ℕ) (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t)
    {xp' : BeliefState X₀ X (fun _ ↦ X) (t + 1)} (x₀' : X₀) (a : A)
    (hne : xp'.1 ≠ (x₀', xp'.2.1, xp'.2.2)) :
    stepNextPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (xp', (x₀', a)) = 0 := by
  rw [stepNextPMF_infoP1d_factoredBeliefP1d_eq_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun xu ↦ ?_
  rw [pmf_map_eq_zero_of_forall_ne, mul_zero]
  intro w hw
  rcases xp' with ⟨⟨y₀, y₁, y₂⟩, ⟨p₁, p₂⟩⟩
  dsimp only at hw hne
  simp only [ne_eq, stepTransitionTuple_def, DecentralizedTeam.nextJointState_def,
    AggregateTeam.toTeam_stepShared, AggregateTeam.toTeam_stepLocal,
    infoP1d_stepPriv₁, infoP1d_stepPriv₂, infoP1d_stepIncr, Prod.mk.injEq] at hw hne
  exact hne ⟨hw.1.1.1.trans hw.2.1.symm, hw.1.1.2.1.trans hw.1.2.1.symm,
    hw.1.1.2.2.trans hw.1.2.2.symm⟩

/-- Exact factorization of the one-step common-increment distribution `stepIncrPMF` on any factored
belief `factoredBeliefP1d x₀ π₁₂` into the shared-state transition probability and
`etaP1dDenom`. -/
theorem stepIncrPMF_infoP1d_factoredBeliefP1d_apply (M : AggregateTeam X₀ X U A W₀ W)
    (t : ℕ) (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t)
    (x₀' : X₀) (a : A) :
    stepIncrPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (x₀', a) =
      (M.distShared.map (M.stepShared t x₀ a)) x₀' * etaP1dDenom M π₁₂ γ a := by
  classical
  rw [stepIncrPMF_apply]
  let e : (X × X) × (X₀ × X × X) ≃ BeliefState X₀ X (fun _ ↦ X) (t + 1) :=
    { toFun := fun q ↦ (q.2, q.1)
      invFun := fun q ↦ (q.2, q.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.tsum_eq e, tsum_prod']
  have hinner : ∀ x' : X × X,
      (∑' y : X₀ × X × X,
        stepNextPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (e (x', y), (x₀', a))) =
        (M.distShared.map (M.stepShared t x₀ a)) x₀' * etaP1dUnnorm M t x₀ π₁₂ γ a x' := by
    rintro ⟨x₁', x₂'⟩
    rw [tsum_eq_single (x₀', x₁', x₂')]
    · exact stepNextPMF_infoP1d_factoredBeliefP1d_apply_diag M t x₀ π₁₂ γ x₀' x₁' x₂' a
    · intro y hy
      exact stepNextPMF_infoP1d_factoredBeliefP1d_apply_of_ne M t x₀ π₁₂ γ x₀' a hy
  simp_rw [hinner, ENNReal.tsum_mul_left, tsum_etaP1dUnnorm_eq_etaP1dDenom]

/-- Whenever a common-information increment $(x_0', a)$ has positive probability from
`factoredBeliefP1d x₀ π₁₂`, both the shared-state transition factor
$\mathbb{P}(X^0_{t+1} = x_0' \mid X^0_t = x_0, A_t = a)$ and `etaP1dDenom` are nonzero. -/
lemma stepShared_ne_zero_of_mem_support_stepIncrPMF_infoP1d (M : AggregateTeam X₀ X U A W₀ W)
    (t : ℕ) (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t)
    {x₀' : X₀} {a : A}
    (hsupp : (x₀', a) ∈
      (stepIncrPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ).support) :
    (M.distShared.map (M.stepShared t x₀ a)) x₀' ≠ 0 ∧ etaP1dDenom M π₁₂ γ a ≠ 0 := by
  have hne : stepIncrPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (x₀', a) ≠ 0 :=
    (PMF.mem_support_iff _ _).mp hsupp
  rw [stepIncrPMF_infoP1d_factoredBeliefP1d_apply] at hne
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- One-step `beliefUpdate` identity for `infoP1d`: on any reachable common increment $(x_0', a)$
from `factoredBeliefP1d x₀ π₁₂`, the shared-state transition factor cancels between numerator and
denominator and `beliefUpdate` produces `factoredBeliefP1d x₀' (etaP1d M t x₀ π₁₂ γ a)`. -/
theorem beliefUpdate_infoP1d_factoredBeliefP1d (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ)
    (x₀ : X₀) (π₁₂ : PMF (X × X)) (γ : Prescription (fun _ ↦ X) U t) (x₀' : X₀) (a : A)
    (hsupp : (x₀', a) ∈
      (stepIncrPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ).support) :
    beliefUpdate M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (x₀', a) =
      factoredBeliefP1d x₀' (etaP1d M t x₀ π₁₂ γ a) := by
  have hincr_ne : stepIncrPMF M.toTeam (infoP1d M) t (factoredBeliefP1d x₀ π₁₂) γ (x₀', a) ≠ 0 :=
    (PMF.mem_support_iff _ _).mp hsupp
  obtain ⟨hshared_ne, hdenom_ne⟩ :=
    stepShared_ne_zero_of_mem_support_stepIncrPMF_infoP1d M t x₀ π₁₂ γ hsupp
  have hshared_top : (M.distShared.map (M.stepShared t x₀ a)) x₀' ≠ ∞ := PMF.apply_ne_top _ x₀'
  ext xp'
  rw [beliefUpdate_apply_of_ne_zero M.toTeam (infoP1d M) t _ _ hincr_ne xp',
    stepIncrPMF_infoP1d_factoredBeliefP1d_apply]
  by_cases hxp' : xp'.1 = (x₀', xp'.2.1, xp'.2.2)
  · rcases xp' with ⟨⟨y₀, y₁, y₂⟩, ⟨x₁', x₂'⟩⟩
    dsimp only at hxp'
    simp only [Prod.mk.injEq] at hxp'
    rcases hxp' with ⟨hy₀, hy₁, hy₂⟩
    subst y₀ y₁ y₂
    rw [stepNextPMF_infoP1d_factoredBeliefP1d_apply_diag, factoredBeliefP1d_apply_diag,
      etaP1d_apply_of_ne_zero M t x₀ π₁₂ γ hdenom_ne (x₁', x₂'),
      ENNReal.mul_inv (Or.inl hshared_ne) (Or.inr hdenom_ne)]
    calc
      ((M.distShared.map (M.stepShared t x₀ a)) x₀' *
          etaP1dUnnorm M t x₀ π₁₂ γ a (x₁', x₂')) *
          (((M.distShared.map (M.stepShared t x₀ a)) x₀')⁻¹ * (etaP1dDenom M π₁₂ γ a)⁻¹)
          = ((M.distShared.map (M.stepShared t x₀ a)) x₀' *
              ((M.distShared.map (M.stepShared t x₀ a)) x₀')⁻¹) *
            (etaP1dUnnorm M t x₀ π₁₂ γ a (x₁', x₂') * (etaP1dDenom M π₁₂ γ a)⁻¹) := by
          ac_rfl
      _ = etaP1dUnnorm M t x₀ π₁₂ γ a (x₁', x₂') * (etaP1dDenom M π₁₂ γ a)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hshared_ne hshared_top, one_mul]
  · rw [stepNextPMF_infoP1d_factoredBeliefP1d_apply_of_ne M t x₀ π₁₂ γ x₀' a hxp', zero_mul,
      factoredBeliefP1d_apply_of_ne x₀' _ hxp']

/-- Almost-sure evolution of the full coordinator belief `coordBelief` at step $t + 1$ in `infoP1d`
into `factoredBeliefP1d x₀'` and `etaP1d`. -/
theorem coordBelief_infoP1d_succ_eq_factoredBeliefP1d_etaP1d (M : AggregateTeam X₀ X U A W₀ W)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {x₀' : X₀} {a : A}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, (x₀', a)), (γs, γ)) ∈
      (coordObsPMF M.toTeam (infoP1d M) d (t + 1) ht).support) :
    coordBelief M.toTeam (infoP1d M) d (t + 1) ht (c, (x₀', a)) (γs, γ) =
      factoredBeliefP1d x₀'
        (etaP1d M t (currentShared c)
          (coordJointLocalP1d M d t (Nat.le_of_lt ht) c γs) γ a) := by
  obtain ⟨-, hc_supp, hz_supp, hupd⟩ :=
    coordBelief_succ_eq_beliefUpdate M.toTeam (infoP1d M) d ht hsupp
  have hfact := coordBelief_infoP1d_eq_factoredBeliefP1d M d t (Nat.le_of_lt ht) hc_supp
  rw [hfact] at hz_supp
  rw [hupd, hfact, beliefUpdate_infoP1d_factoredBeliefP1d M t _ _ γ x₀' a hz_supp]

/-- Almost-sure coordinator joint local belief evolution $\Pi^{1,2}_{t+1} =
\eta_t(X^0_t, \Pi^{1,2}_t, \Gamma_t, A_t)$ in `infoP1d` under any coordination strategy `d`, where
`etaP1d` depends only on `(currentShared c, Π^{1,2}_t, γ_t, a_t)` and not on `d` or $x_0'$. -/
theorem coordJointLocalP1d_succ_eq_etaP1d (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) (t : ℕ) (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {x₀' : X₀} {a : A}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, (x₀', a)), (γs, γ)) ∈
      (coordObsPMF M.toTeam (infoP1d M) d (t + 1) ht).support) :
    coordJointLocalP1d M d (t + 1) ht (c, (x₀', a)) (γs, γ) =
      etaP1d M t (currentShared c)
        (coordJointLocalP1d M d t (Nat.le_of_lt ht) c γs) γ a := by
  rw [coordJointLocalP1d_def,
    coordBelief_infoP1d_succ_eq_factoredBeliefP1d_etaP1d M d t ht hsupp,
    factoredBeliefP1d_map_snd]

/-- Strategy-independent recursive tracker for the joint local belief $\Pi^{1,2}_t$ in `infoP1d`
driven solely by `M.initLocal` and `etaP1d`. -/
noncomputable def trackedJointLocalP1d (M : AggregateTeam X₀ X U A W₀ W) :
    (t : ℕ) → HistoryPrefix X₀ (fun _ ↦ X₀ × A) t → PrescHistory (fun _ ↦ X) U t → PMF (X × X)
  | 0, _, _ => M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₁, x₂)
  | t + 1, (c, (_, a)), (γs, γ) =>
      etaP1d M t (currentShared c) (trackedJointLocalP1d M t c γs) γ a

@[simp, grind =]
lemma trackedJointLocalP1d_zero (M : AggregateTeam X₀ X U A W₀ W)
    (c₀ : HistoryPrefix X₀ (fun _ ↦ X₀ × A) 0) (γs : PrescHistory (fun _ ↦ X) U 0) :
    trackedJointLocalP1d M 0 c₀ γs =
      M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₁, x₂) := rfl

@[simp, grind =]
lemma trackedJointLocalP1d_succ (M : AggregateTeam X₀ X U A W₀ W) (t : ℕ)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t) (x₀' : X₀) (a : A)
    (γs : PrescHistory (fun _ ↦ X) U t) (γ : Prescription (fun _ ↦ X) U t) :
    trackedJointLocalP1d M (t + 1) (c, (x₀', a)) (γs, γ) =
      etaP1d M t (currentShared c) (trackedJointLocalP1d M t c γs) γ a := rfl

/-- Along every reachable coordinator observation $(c, \gamma_s)$ under any coordination strategy
`d` in `infoP1d`, `coordJointLocalP1d` agrees identically with the strategy-independent recursive
tracker `trackedJointLocalP1d`. -/
theorem coordJointLocalP1d_eq_trackedJointLocalP1d (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × A) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M.toTeam (infoP1d M) d t ht).support) :
    coordJointLocalP1d M d t ht c γs = trackedJointLocalP1d M t c γs := by
  induction t with
  | zero =>
      have hc₀ : c ∈ M.initShared.support := by
        have hobs : coordObsPMF M.toTeam (infoP1d M) d 0 ht (c, γs) ≠ 0 :=
          (PMF.mem_support_iff _ _).mp hsupp
        rw [coordObsPMF_zero_apply, initCommPMF_infoP1d] at hobs
        exact (PMF.mem_support_iff _ _).mpr hobs
      rw [coordJointLocalP1d_def, coordBelief_zero,
        initCoordBelief_infoP1d_eq_factoredBeliefP1d M hc₀, factoredBeliefP1d_map_snd,
        trackedJointLocalP1d_zero]
  | succ s ih =>
      rcases c with ⟨c', x₀', a⟩
      rcases γs with ⟨γs', γ⟩
      obtain ⟨-, hc', -, -⟩ :=
        coordBelief_succ_eq_beliefUpdate M.toTeam (infoP1d M) d ht hsupp
      rw [coordJointLocalP1d_succ_eq_etaP1d M d s ht hsupp, ih (Nat.le_of_lt ht) hc',
        trackedJointLocalP1d_succ]

end CoordinatorBeliefP1d

end Papers.arxiv_2307_07150
