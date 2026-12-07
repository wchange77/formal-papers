module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Lorenz T. Biegler, Ignacio
   E. Grossmann, Carl D. Laird, Mateo Dulce Rubio, "Conformal Mixed-Integer Constraint Learning
   with Feasibility Guarantees", arXiv:2506.03531 (v1), https://arxiv.org/abs/2506.03531.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Statistics.Nonparametric.MondrianConformal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Foundations of Conformal Mixed-Integer Constraint Learning (`arXiv:2506.03531v1`)

Core optimization formulations, ground-truth feasibility, split and Mondrian conformal coverage
guarantees, conditional independence assumption, and ground-truth feasibility guarantees from
Sections 2–3 and Appendix B of Ovalle, Biegler, Grossmann, Laird, and Dulce Rubio
(`arXiv:2506.03531v1`).

## Main declarations (`Papers.arxiv_2506_03531.*`)

- `IsConditionalExpectationMap`, `isConditionalExpectationMap_of_ae_eq`,
  `IsConditionalExpectationMap.ae_eq_condExp`: conditional-expectation characterization of the
  true underlying constraint map `h(x) = E[Y | X = x]` and its `=ᵐ[P]` bridge to
  `MeasureTheory.condExp`.
- `mixedIntDecisionDomain`, `miclFeasibleSet`, `miclDecisionFeasibleSet`, `miclOptValue`,
  `IsMICLOptimal`: the Mixed-Integer Constraint Learning problem `(MICL)` on `X ⊆ R^{m₁} × Z^{m₂}`
  and general decision/outcome spaces.
- `IsGroundTruthFeasible`, `micl_feasible_not_implies_groundTruthFeasible`: ground-truth
  feasibility (`h(x') ∈ Yset`) and separation from model-predicted MICL feasibility.
- `splitQuantile`, `splitQuantileReal`, `splitConformalSet`, `thm_cp_quantile`: split conformal
  prediction set and finite-sample coverage guarantee (Theorem 3.2 of Angelopoulos–Barber–Bates).
- `paperMondrianQuantile`, `paperMondrianSet`, `thm_mondrian`: Mondrian conformal prediction set
  and group-conditional coverage guarantee (Theorem 4.11 of Angelopoulos–Barber–Bates).
- `gtfGroupClassifier`, `gtfMondrianSet`, `lemma_gtf_coverage`: two-group ground-truth
  feasibility Mondrian conformal coverage guarantee.
- `cmiclFeasibleSet`, `cmiclOptValue`, `IsCMICLOptimal`: the Conformal MICL problem `(C-MICL)`.
- `CondIndepFeasAndCoverage`, `CondIndepFeasAndCoverageStrict`, `CondIndepFactorization`:
  conditional independence of C-MICL feasibility and conformal coverage given ground-truth
  feasibility, with strict-to-weak and factorization equivalences.
- `thm_feas_c_micl_outcome`, `thm_feas_c_micl_noiseless`, `thm_feas_c_micl_of_trueMapCoverage`:
  repaired ground-truth feasibility guarantees for `(C-MICL)` under standard Lean axioms.

## Source correspondence

Compiled `.tex` sources (`arXiv:2506.03531v1`):
- `preliminaries.tex:4`: `IsConditionalExpectationMap`.
- `preliminaries.tex:7-18` (`(MICL)`): `mixedIntDecisionDomain`, `miclFeasibleSet`,
  `miclDecisionFeasibleSet`, `miclOptValue`, `IsMICLOptimal`.
- `preliminaries.tex:31-33` (Definition 3.1): `IsGroundTruthFeasible`.
- `preliminaries.tex:57-69` (Theorem 3.1):
  `splitQuantile`, `splitConformalSet`, `thm_cp_quantile`.
- `preliminaries.tex:73-79` (Lemma 3.1): `gtfGroupClassifier`,
  `gtfMondrianSet`, `lemma_gtf_coverage`.
- `methods.tex:13-25` (`(C-MICL)`): `cmiclFeasibleSet`, `cmiclOptValue`,
  `IsCMICLOptimal`.
- `methods.tex:36-38` (Assumption 4.1): `CondIndepFeasAndCoverage`,
  `CondIndepFeasAndCoverageStrict`, `CondIndepFactorization`.
- `methods.tex:49-55` (Theorem 4.1) and `app_proofs.tex:14-67` (Theorem B.1, Appendix B):
  `paperMondrianQuantile`, `paperMondrianSet`, `thm_mondrian`, `thm_feas_c_micl_outcome`,
  `thm_feas_c_micl_noiseless`, `thm_feas_c_micl_of_trueMapCoverage`.

## Formalization notes

In `methods.tex:49-55` (Theorem 4.1) and `app_proofs.tex:60-61`, `preliminaries.tex:4`
defines `h(x) = E[Y | X = x]` while Lemma 3.1 bounds the noisy label `Y_{N+1}` rather
than `h(X_{N+1})`. When `Y ≠ h(X)` (noisy labels), Theorem 4.1 can fail even when all
hypotheses of Lemma 3.1 and Assumption 4.1 hold with positive conditioning events (see
`Witnesses.lean` and `README.md#formalization-notes`). This module formalizes the three sound
repaired versions
(`thm_feas_c_micl_outcome`, `thm_feas_c_micl_noiseless`, and `thm_feas_c_micl_of_trueMapCoverage`).
-/

public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_03531

/-! ### Conditional Expectation Representation of True Constraint Mapping -/

section TrueMapping

/-- Characterization of `h : X → ℝ` as the conditional expectation `h(x) = E[Y | X = x]` under
measure `P`: `XObs` and `h` are measurable, `Y` and `h ∘ XObs` are `P`-integrable, and for every
measurable set `A : Set X`, `∫ ω in XObs ⁻¹' A, h (XObs ω) ∂P = ∫ ω in XObs ⁻¹' A, Y ω ∂P`. -/
@[expose] def IsConditionalExpectationMap {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (XObs : Ω → X) (Y : Ω → ℝ) (h : X → ℝ) : Prop :=
  Measurable XObs ∧ Measurable h ∧ Integrable Y P ∧ Integrable (fun ω ↦ h (XObs ω)) P ∧
    ∀ A : Set X, MeasurableSet A →
      ∫ ω in XObs ⁻¹' A, h (XObs ω) ∂P = ∫ ω in XObs ⁻¹' A, Y ω ∂P

/-- Definitional unfolding of `IsConditionalExpectationMap`. -/
lemma isConditionalExpectationMap_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (XObs : Ω → X) (Y : Ω → ℝ) (h : X → ℝ) :
    IsConditionalExpectationMap P XObs Y h =
      (Measurable XObs ∧ Measurable h ∧ Integrable Y P ∧ Integrable (fun ω ↦ h (XObs ω)) P ∧
        ∀ A : Set X, MeasurableSet A →
          ∫ ω in XObs ⁻¹' A, h (XObs ω) ∂P = ∫ ω in XObs ⁻¹' A, Y ω ∂P) :=
  rfl

/-- Characterization equivalence for `IsConditionalExpectationMap`. -/
@[simp, grind =]
lemma isConditionalExpectationMap_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (XObs : Ω → X) (Y : Ω → ℝ) (h : X → ℝ) :
    IsConditionalExpectationMap P XObs Y h ↔
      Measurable XObs ∧ Measurable h ∧ Integrable Y P ∧ Integrable (fun ω ↦ h (XObs ω)) P ∧
        ∀ A : Set X, MeasurableSet A →
          ∫ ω in XObs ⁻¹' A, h (XObs ω) ∂P = ∫ ω in XObs ⁻¹' A, Y ω ∂P :=
  Iff.rfl

/-- In the noiseless case `Y = h ∘ XObs` almost everywhere, `h` satisfies
`IsConditionalExpectationMap`. -/
theorem isConditionalExpectationMap_of_ae_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) {XObs : Ω → X} {Y : Ω → ℝ} {h : X → ℝ}
    (hX : Measurable XObs) (hh : Measurable h) (hY : Integrable Y P)
    (heq : ∀ᵐ ω ∂P, Y ω = h (XObs ω)) :
    IsConditionalExpectationMap P XObs Y h := by
  refine ⟨hX, hh, hY, hY.congr heq, fun A _ ↦ ?_⟩
  exact MeasureTheory.integral_congr_ae (ae_restrict_of_ae (heq.mono fun ω hω ↦ hω.symm))

/-- Bridge to `MeasureTheory.condExp`: when `IsConditionalExpectationMap P XObs Y h` holds on a
finite measure space, `h ∘ XObs` is a `P`-almost-everywhere version of the conditional expectation
`P[Y | mX.comap XObs]`. -/
theorem IsConditionalExpectationMap.ae_eq_condExp {Ω X : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {XObs : Ω → X} {Y : Ω → ℝ} {h : X → ℝ}
    (hc : IsConditionalExpectationMap P XObs Y h) :
    (fun ω ↦ h (XObs ω)) =ᵐ[P] P[Y | mX.comap XObs] := by
  rcases hc with ⟨hX, hh, hY, hhX, hIntEq⟩
  have hm : mX.comap XObs ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hmeas : Measurable[mX.comap XObs] (fun ω ↦ h (XObs ω)) :=
    hh.comp (comap_measurable XObs)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hY (fun _ _ _ ↦ hhX.integrableOn)
    (fun s hs _ ↦ ?_) hmeas.stronglyMeasurable.aestronglyMeasurable
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨A, hA, rfl⟩
  exact hIntEq A hA

end TrueMapping

/-! ### MICL Formulation and Ground-Truth Feasibility -/

section MICLDefs

/-- Mixed-integer decision space `R^{m₁} × Z^{m₂}` realized via the canonical `mixedIntPoints`
predicate on `Fin m₁ ⊕ Fin m₂`. -/
@[expose] def mixedIntDecisionDomain (m₁ m₂ : ℕ) : Set ((Fin m₁ ⊕ Fin m₂) → ℝ) :=
  mixedIntPoints (Set.range Sum.inr)

/-- Definitional unfolding of `mixedIntDecisionDomain`. -/
lemma mixedIntDecisionDomain_def (m₁ m₂ : ℕ) :
    mixedIntDecisionDomain m₁ m₂ = mixedIntPoints (Set.range Sum.inr) :=
  rfl

/-- Membership characterization for `mixedIntDecisionDomain`. -/
@[simp, grind =]
lemma mem_mixedIntDecisionDomain_iff {m₁ m₂ : ℕ} {v : (Fin m₁ ⊕ Fin m₂) → ℝ} :
    v ∈ mixedIntDecisionDomain m₁ m₂ ↔ ∀ j : Fin m₂, ∃ z : ℤ, (z : ℝ) = v (Sum.inr j) := by
  simp only [mixedIntDecisionDomain_def, mem_mixedIntPoints_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- Feasible set of the Mixed-Integer Constraint Learning problem `(MICL)` over `(x, y, z)`:
`(x, z) ∈ Xset`, `∀ j, g x z j ≤ 0`, `hHat x = y`, and `y ∈ Yset`. -/
@[expose] def miclFeasibleSet {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (hHat : X → Y) : Set (X × Y × Z) :=
  {p | (p.1, p.2.2) ∈ Xset ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧ hHat p.1 = p.2.1 ∧ p.2.1 ∈ Yset}

/-- Definitional unfolding of `miclFeasibleSet`. -/
lemma miclFeasibleSet_def {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (hHat : X → Y) :
    miclFeasibleSet Xset Yset g hHat =
      {p | (p.1, p.2.2) ∈ Xset ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧ hHat p.1 = p.2.1 ∧ p.2.1 ∈ Yset} :=
  rfl

/-- Membership characterization for `miclFeasibleSet`. -/
@[simp, grind =]
lemma mem_miclFeasibleSet_iff {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {g : X → Z → ι → ℝ} {hHat : X → Y} {p : X × Y × Z} :
    p ∈ miclFeasibleSet Xset Yset g hHat ↔
      (p.1, p.2.2) ∈ Xset ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧ hHat p.1 = p.2.1 ∧ p.2.1 ∈ Yset :=
  Iff.rfl

/-- Projection of `miclFeasibleSet` onto the decision variables `(x, z)`. -/
@[expose] def miclDecisionFeasibleSet {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (hHat : X → Y) : Set (X × Z) :=
  {p | p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ hHat p.1 ∈ Yset}

/-- Definitional unfolding of `miclDecisionFeasibleSet`. -/
lemma miclDecisionFeasibleSet_def {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (hHat : X → Y) :
    miclDecisionFeasibleSet Xset Yset g hHat =
      {p | p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ hHat p.1 ∈ Yset} :=
  rfl

/-- Membership characterization for `miclDecisionFeasibleSet`. -/
@[simp, grind =]
lemma mem_miclDecisionFeasibleSet_iff {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {g : X → Z → ι → ℝ} {hHat : X → Y} {p : X × Z} :
    p ∈ miclDecisionFeasibleSet Xset Yset g hHat ↔
      p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ hHat p.1 ∈ Yset :=
  Iff.rfl

/-- Equivalence between `miclDecisionFeasibleSet` and the existence of a witness `y` in
`miclFeasibleSet`. -/
theorem mem_miclDecisionFeasibleSet_iff_exists {X Y Z ι : Type*} {Xset : Set (X × Z)}
    {Yset : Set Y} {g : X → Z → ι → ℝ} {hHat : X → Y} {x : X} {z : Z} :
    (x, z) ∈ miclDecisionFeasibleSet Xset Yset g hHat ↔
      ∃ y : Y, (x, y, z) ∈ miclFeasibleSet Xset Yset g hHat := by
  simp only [mem_miclDecisionFeasibleSet_iff, mem_miclFeasibleSet_iff]
  exact ⟨fun ⟨hx, hg, hy⟩ ↦ ⟨hHat x, hx, hg, rfl, hy⟩,
    fun ⟨_, hx, hg, rfl, hy⟩ ↦ ⟨hx, hg, hy⟩⟩

/-- Extended-real optimal value of minimizing `f(x, z)` over a `(MICL)` feasible set. -/
@[expose] noncomputable def miclOptValue {X Y Z : Type*} (f : X → Z → ℝ)
    (S : Set (X × Y × Z)) : EReal :=
  sInf ((fun p : X × Y × Z ↦ ((f p.1 p.2.2 : ℝ) : EReal)) '' S)

/-- Definitional unfolding of `miclOptValue`. -/
lemma miclOptValue_def {X Y Z : Type*} (f : X → Z → ℝ) (S : Set (X × Y × Z)) :
    miclOptValue f S = sInf ((fun p : X × Y × Z ↦ ((f p.1 p.2.2 : ℝ) : EReal)) '' S) :=
  rfl

/-- Optimality predicate for a solution `p = (x*, y*, z*)` to `(MICL)`. -/
@[expose] def IsMICLOptimal {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (f : X → Z → ℝ) (g : X → Z → ι → ℝ) (hHat : X → Y) (p : X × Y × Z) : Prop :=
  p ∈ miclFeasibleSet Xset Yset g hHat ∧
    ∀ q ∈ miclFeasibleSet Xset Yset g hHat, f p.1 p.2.2 ≤ f q.1 q.2.2

/-- Characterization equivalence for `IsMICLOptimal`. -/
@[simp, grind =]
lemma isMICLOptimal_iff {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {f : X → Z → ℝ} {g : X → Z → ι → ℝ} {hHat : X → Y} {p : X × Y × Z} :
    IsMICLOptimal Xset Yset f g hHat p ↔
      p ∈ miclFeasibleSet Xset Yset g hHat ∧
        ∀ q ∈ miclFeasibleSet Xset Yset g hHat, f p.1 p.2.2 ≤ f q.1 q.2.2 :=
  Iff.rfl

/-- An optimal `(MICL)` solution attains `miclOptValue`. -/
theorem IsMICLOptimal.miclOptValue_eq {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {f : X → Z → ℝ} {g : X → Z → ι → ℝ} {hHat : X → Y} {p : X × Y × Z}
    (hp : IsMICLOptimal Xset Yset f g hHat p) :
    miclOptValue f (miclFeasibleSet Xset Yset g hHat) = ((f p.1 p.2.2 : ℝ) : EReal) := by
  refine le_antisymm (sInf_le ⟨p, hp.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hp.2 q hq)

/-- **Ground-Truth Feasibility**: a decision component `x'` achieves ground-truth feasibility with
respect to true constraint map `h` and target outcome set `Yset` if `h x' ∈ Yset`. -/
@[expose] def IsGroundTruthFeasible {X Y : Type*} (Yset : Set Y) (h : X → Y) (x : X) : Prop :=
  h x ∈ Yset

/-- Definitional unfolding of `IsGroundTruthFeasible`. -/
lemma isGroundTruthFeasible_def {X Y : Type*} (Yset : Set Y) (h : X → Y) (x : X) :
    IsGroundTruthFeasible Yset h x = (h x ∈ Yset) :=
  rfl

/-- Membership characterization for `IsGroundTruthFeasible`. -/
@[simp, grind =]
lemma isGroundTruthFeasible_iff {X Y : Type*} {Yset : Set Y} {h : X → Y} {x : X} :
    IsGroundTruthFeasible Yset h x ↔ h x ∈ Yset :=
  Iff.rfl

/-- A feasible solution to `(MICL)` need not achieve ground-truth feasibility when the learned
predictor `hHat` differs from the true constraint function `h`. -/
theorem micl_feasible_not_implies_groundTruthFeasible :
    ∃ (hHat h : ℝ → ℝ) (p : ℝ × ℝ × ℝ),
      p ∈ miclFeasibleSet Set.univ (Set.Ici (50 : ℝ)) (fun _ _ (_ : Unit) ↦ 0) hHat ∧
      ¬ IsGroundTruthFeasible (Set.Ici (50 : ℝ)) h p.1 := by
  refine ⟨fun _ ↦ 50, fun _ ↦ 49, (0, 50, 0), ?_, ?_⟩
  · simp [mem_miclFeasibleSet_iff]
  · simp [isGroundTruthFeasible_iff]
    norm_num

end MICLDefs

/-! ### Split Conformal and Mondrian Conformal Guarantees -/

section ConformalGuarantees

/-- Extended-real split conformal quantile at miscoverage level `α` over calibration pairs
`(XCalib, YCalib)`. -/
@[expose] noncomputable def splitQuantile {X Y : Type*} {n : ℕ} (score : X → Y → ℝ)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) : EReal :=
  finsetConformalQuantile Finset.univ (fun i ↦ score (XCalib i) (YCalib i)) (1 - α)

/-- Definitional unfolding of `splitQuantile`. -/
lemma splitQuantile_def {X Y : Type*} {n : ℕ} (score : X → Y → ℝ) (XCalib : Fin n → X)
    (YCalib : Fin n → Y) (α : ℝ) :
    splitQuantile score XCalib YCalib α =
      finsetConformalQuantile Finset.univ (fun i ↦ score (XCalib i) (YCalib i)) (1 - α) :=
  rfl

/-- Real-valued projection of `splitQuantile`. -/
@[expose] noncomputable def splitQuantileReal {X Y : Type*} {n : ℕ} (score : X → Y → ℝ)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) : ℝ :=
  (splitQuantile score XCalib YCalib α).toReal

/-- Definitional unfolding of `splitQuantileReal`. -/
lemma splitQuantileReal_def {X Y : Type*} {n : ℕ} (score : X → Y → ℝ) (XCalib : Fin n → X)
    (YCalib : Fin n → Y) (α : ℝ) :
    splitQuantileReal score XCalib YCalib α = (splitQuantile score XCalib YCalib α).toReal :=
  rfl

/-- Exact `(1 - α) * (1 + 1 / N)` empirical quantile threshold characterization for
`splitQuantile` when `0 < n` and `0 ≤ α`. -/
theorem splitQuantile_le_iff_div {X Y : Type*} {n : ℕ} (hn : 0 < n) (score : X → Y → ℝ)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    splitQuantile score XCalib YCalib α ≤ (x : EReal) ↔
      (1 - α) * (1 + 1 / (n : ℝ)) ≤
        ((Finset.univ.filter fun i : Fin n ↦ score (XCalib i) (YCalib i) ≤ x).card : ℝ) /
          (n : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa only [splitQuantile_def, Finset.card_univ, Fintype.card_fin] using
    finsetConformalQuantile_le_iff_div hne (fun i ↦ score (XCalib i) (YCalib i))
      (sub_le_self 1 hα) x

/-- Split conformal prediction set `{y ∈ YDom | score x y ≤ splitQuantile score XCalib YCalib α}`
with ambient label domain `YDom` (taking `YDom = Set.univ` recovers `{y | s(x, y) ≤ q̂}`). -/
@[expose] noncomputable def splitConformalSet {X Y : Type*} {n : ℕ} (YDom : Set Y)
    (score : X → Y → ℝ) (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) : Set Y :=
  conformalPredictionSet YDom score (splitQuantile score XCalib YCalib α) x

/-- Definitional unfolding of `splitConformalSet`. -/
lemma splitConformalSet_def {X Y : Type*} {n : ℕ} (YDom : Set Y) (score : X → Y → ℝ)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) :
    splitConformalSet YDom score XCalib YCalib α x =
      conformalPredictionSet YDom score (splitQuantile score XCalib YCalib α) x :=
  rfl

/-- Membership characterization for `splitConformalSet`. -/
@[simp, grind =]
lemma mem_splitConformalSet_iff {X Y : Type*} {n : ℕ} {YDom : Set Y} {score : X → Y → ℝ}
    {XCalib : Fin n → X} {YCalib : Fin n → Y} {α : ℝ} {x : X} {y : Y} :
    y ∈ splitConformalSet YDom score XCalib YCalib α x ↔
      y ∈ YDom ∧ (score x y : EReal) ≤ splitQuantile score XCalib YCalib α :=
  Iff.rfl

/-- **Split Conformal Prediction Coverage** (Angelopoulos–Barber–Bates Theorem 3.2): if
`(X_0, Y_0), ..., (X_n, Y_n)` are exchangeable and `Y_n ∈ YDom` almost surely, then the split
conformal set at level `α ∈ (0, 1)` satisfies `P(Y_n ∈ C(X_n)) ≥ 1 - α`. -/
theorem thm_cp_quantile {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (YDom : Set Y)
    {score : X → Y → ℝ} (hscore : Measurable (Function.uncurry score))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ YDom) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ splitConformalSet YDom score
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} := by
  simpa only [splitConformalSet_def, splitQuantile_def, finsetConformalQuantile_univ] using
    split_conformal_predictionSet_coverage_ge_of_exchangeable P YDom hscore XObs YObs hXY hexch hα
      hY

/-- Group-specific Mondrian conformal quantile `q̂^y_{1-α}`. -/
@[expose] noncomputable def paperMondrianQuantile {X Y K : Type*} [DecidableEq K] {n : ℕ}
    (score : X → Y → ℝ) (g : X → Y → K) (XCalib : Fin n → X) (YCalib : Fin n → Y)
    (α : ℝ) (x : X) (y : Y) : EReal :=
  mondrianConformalQuantile score g XCalib YCalib x y (1 - α)

/-- Mondrian conformal prediction set `C(X_{N+1}) = {y ∈ YDom | s(X_{N+1}, y) ≤ q̂^y_{1-α}}`. -/
@[expose] def paperMondrianSet {X Y K : Type*} [DecidableEq K] {n : ℕ} (YDom : Set Y)
    (score : X → Y → ℝ) (g : X → Y → K) (XCalib : Fin n → X) (YCalib : Fin n → Y)
    (α : ℝ) (x : X) : Set Y :=
  mondrianConformalSet YDom score g XCalib YCalib α x

/-- Membership characterization for `paperMondrianSet`. -/
@[simp, grind =]
lemma mem_paperMondrianSet_iff {X Y K : Type*} [DecidableEq K] {n : ℕ} {YDom : Set Y}
    {score : X → Y → ℝ} {g : X → Y → K} {XCalib : Fin n → X} {YCalib : Fin n → Y}
    {α : ℝ} {x : X} {y : Y} :
    y ∈ paperMondrianSet YDom score g XCalib YCalib α x ↔
      y ∈ YDom ∧ (score x y : EReal) ≤ paperMondrianQuantile score g XCalib YCalib α x y :=
  Iff.rfl

/-- **Mondrian Conformal Coverage** (Angelopoulos–Barber–Bates Theorem 4.11): conditional on any
group `g(X_n, Y_n) = k` of positive probability, `P(Y_n ∈ C(X_n) | g(X_n, Y_n) = k) ≥ 1 - α`. -/
theorem thm_mondrian {Ω X Y K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace K] [MeasurableSingletonClass K] [DecidableEq K] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (YDom : Set Y) {score : X → Y → ℝ} {g : X → Y → K}
    (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ YDom)
    {k : K} (hk : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤
      (P[|{ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}]).real
        {ω | YObs (Fin.last n) ω ∈ paperMondrianSet YDom score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} :=
  mondrian_conformal_coverage_real_ge P YDom hscore hg XObs YObs hXY hexch hY hk hα

/-- Two-group Mondrian group indicator `g(x, y) = 1(y ∈ Yset)` separating ground-truth feasible
outcomes (`true`) from infeasible outcomes (`false`). -/
@[expose] noncomputable def gtfGroupClassifier {X Y : Type*} (Yset : Set Y) (_ : X) (y : Y) :
    Bool :=
  @decide (y ∈ Yset) (Classical.propDecidable _)

/-- Evaluation lemma for `gtfGroupClassifier` in terms of `Yset`. -/
@[simp, grind =]
lemma gtfGroupClassifier_eq_true_iff {X Y : Type*} {Yset : Set Y} {x : X} {y : Y} :
    gtfGroupClassifier Yset x y = true ↔ y ∈ Yset :=
  @decide_eq_true_iff (y ∈ Yset) (Classical.propDecidable _)

/-- Complementary evaluation lemma for `gtfGroupClassifier`. -/
@[simp, grind =]
lemma gtfGroupClassifier_eq_false_iff {X Y : Type*} {Yset : Set Y} {x : X} {y : Y} :
    gtfGroupClassifier Yset x y = false ↔ y ∉ Yset :=
  @decide_eq_false_iff_not (y ∈ Yset) (Classical.propDecidable _)

/-- Equality of `gtfGroupClassifier` values characterizes sharing membership in `Yset`. -/
@[simp, grind =]
lemma gtfGroupClassifier_eq_iff {X Y : Type*} {Yset : Set Y} {x₁ x₂ : X} {y₁ y₂ : Y} :
    gtfGroupClassifier Yset x₁ y₁ = gtfGroupClassifier Yset x₂ y₂ ↔
      (y₁ ∈ Yset ↔ y₂ ∈ Yset) :=
  @decide_eq_decide (y₁ ∈ Yset) (y₂ ∈ Yset)
    (Classical.propDecidable _) (Classical.propDecidable _)

private lemma measurable_gtfGroupClassifier {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Yset : Set Y} (hYset : MeasurableSet Yset) :
    Measurable (Function.uncurry (gtfGroupClassifier (X := X) Yset)) := by
  intro S _
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have hpre : Function.uncurry (gtfGroupClassifier (X := X) Yset) ⁻¹' S = Set.univ := by
      ext p; by_cases hp : p.2 ∈ Yset
      · simp [Function.uncurry, gtfGroupClassifier_eq_true_iff.mpr hp, ht]
      · simp [Function.uncurry, gtfGroupClassifier_eq_false_iff.mpr hp, hf]
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : Function.uncurry (gtfGroupClassifier (X := X) Yset) ⁻¹' S =
        Prod.snd ⁻¹' Yset := by
      ext p; by_cases hp : p.2 ∈ Yset
      · simp [Function.uncurry, gtfGroupClassifier_eq_true_iff.mpr hp, hp, ht]
      · simp [Function.uncurry, gtfGroupClassifier_eq_false_iff.mpr hp, hp, hf]
    rw [hpre]; exact hYset.preimage measurable_snd
  · have hpre : Function.uncurry (gtfGroupClassifier (X := X) Yset) ⁻¹' S =
        (Prod.snd ⁻¹' Yset)ᶜ := by
      ext p; by_cases hp : p.2 ∈ Yset
      · simp [Function.uncurry, gtfGroupClassifier_eq_true_iff.mpr hp, hp, ht]
      · simp [Function.uncurry, gtfGroupClassifier_eq_false_iff.mpr hp, hp, hf]
    rw [hpre]; exact (hYset.preimage measurable_snd).compl
  · have hpre : Function.uncurry (gtfGroupClassifier (X := X) Yset) ⁻¹' S = ∅ := by
      ext p; by_cases hp : p.2 ∈ Yset
      · simp [Function.uncurry, gtfGroupClassifier_eq_true_iff.mpr hp, ht]
      · simp [Function.uncurry, gtfGroupClassifier_eq_false_iff.mpr hp, hf]
    rw [hpre]; exact MeasurableSet.empty

/-- Two-group Mondrian conformal prediction set stratified by `y ∈ Yset`. -/
@[expose] noncomputable def gtfMondrianSet {X Y : Type*} {n : ℕ} (YDom Yset : Set Y)
    (score : X → Y → ℝ) (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) : Set Y :=
  paperMondrianSet YDom score (gtfGroupClassifier Yset) XCalib YCalib α x

/-- Definitional unfolding of `gtfMondrianSet`. -/
lemma gtfMondrianSet_def {X Y : Type*} {n : ℕ} (YDom Yset : Set Y)
    (score : X → Y → ℝ) (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) :
    gtfMondrianSet YDom Yset score XCalib YCalib α x =
      paperMondrianSet YDom score (gtfGroupClassifier Yset) XCalib YCalib α x :=
  rfl

/-- Membership characterization for `gtfMondrianSet`. -/
@[simp, grind =]
lemma mem_gtfMondrianSet_iff {X Y : Type*} {n : ℕ} {YDom Yset : Set Y}
    {score : X → Y → ℝ} {XCalib : Fin n → X} {YCalib : Fin n → Y} {α : ℝ} {x : X} {y : Y} :
    y ∈ gtfMondrianSet YDom Yset score XCalib YCalib α x ↔
      y ∈ YDom ∧ (score x y : EReal) ≤
        paperMondrianQuantile score (gtfGroupClassifier Yset) XCalib YCalib α x y :=
  Iff.rfl

/-- **Ground-Truth Feasibility Conformal Coverage Guarantee**: using `g(x, y) = 1(y ∈ Yset)`,
Mondrian conformal prediction satisfies conditional coverage `≥ 1 - α` given `Y_{N+1} ∈ Yset`
and given `Y_{N+1} ∉ Yset`, whenever both events have positive probability. -/
theorem lemma_gtf_coverage {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (YDom Yset : Set Y)
    (hYset : MeasurableSet Yset) {score : X → Y → ℝ}
    (hscore : Measurable (Function.uncurry score))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hYDom : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ YDom)
    (hPosIn : P {ω | YObs (Fin.last n) ω ∈ Yset} ≠ 0)
    (hPosOut : P {ω | YObs (Fin.last n) ω ∉ Yset} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤
        (P[|{ω | YObs (Fin.last n) ω ∈ Yset}]).real
          {ω | YObs (Fin.last n) ω ∈ gtfMondrianSet YDom Yset score
            (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} ∧
      1 - α ≤
        (P[|{ω | YObs (Fin.last n) ω ∉ Yset}]).real
          {ω | YObs (Fin.last n) ω ∈ gtfMondrianSet YDom Yset score
            (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α
            (XObs (Fin.last n) ω)} := by
  have hg := measurable_gtfGroupClassifier (X := X) hYset
  have hIn_eq : {ω | gtfGroupClassifier Yset (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = true} =
      {ω | YObs (Fin.last n) ω ∈ Yset} := by
    ext ω; simp
  have hOut_eq : {ω | gtfGroupClassifier Yset (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = false} =
      {ω | YObs (Fin.last n) ω ∉ Yset} := by
    ext ω; simp
  have hkIn :
      P {ω | gtfGroupClassifier Yset (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = true} ≠ 0 := by
    rwa [hIn_eq]
  have hkOut :
      P {ω | gtfGroupClassifier Yset (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = false} ≠
        0 := by
    rwa [hOut_eq]
  have hmIn := thm_mondrian P YDom hscore hg XObs YObs hXY hexch hYDom hkIn hα
  have hmOut := thm_mondrian P YDom hscore hg XObs YObs hXY hexch hYDom hkOut hα
  rw [hIn_eq] at hmIn
  rw [hOut_eq] at hmOut
  simp only [gtfMondrianSet_def]
  exact ⟨hmIn, hmOut⟩

end ConformalGuarantees

/-! ### Conformal MICL, Conditional Independence, and Feasibility Guarantees -/

section CMICL

/-- Feasible region `F_N = {(x, z) ∈ Xset | g(x, z) ≤ 0 ∧ C(x) ⊆ Yset}` of the Conformal
Mixed-Integer Constraint Learning problem `(C-MICL)`. -/
@[expose] def cmiclFeasibleSet {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (C : X → Set Y) : Set (X × Z) :=
  {p | p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ C p.1 ⊆ Yset}

/-- Definitional unfolding of `cmiclFeasibleSet`. -/
lemma cmiclFeasibleSet_def {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (C : X → Set Y) :
    cmiclFeasibleSet Xset Yset g C =
      {p | p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ C p.1 ⊆ Yset} :=
  rfl

/-- Membership characterization for `cmiclFeasibleSet`. -/
@[simp, grind =]
lemma mem_cmiclFeasibleSet_iff {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {g : X → Z → ι → ℝ} {C : X → Set Y} {p : X × Z} :
    p ∈ cmiclFeasibleSet Xset Yset g C ↔
      p ∈ Xset ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ C p.1 ⊆ Yset :=
  Iff.rfl

/-- Extended-real optimal value of `(C-MICL)` over `cmiclFeasibleSet`. -/
@[expose] noncomputable def cmiclOptValue {X Z : Type*} (f : X → Z → ℝ) (S : Set (X × Z)) :
    EReal :=
  sInf ((fun p : X × Z ↦ ((f p.1 p.2 : ℝ) : EReal)) '' S)

/-- Definitional unfolding of `cmiclOptValue`. -/
lemma cmiclOptValue_def {X Z : Type*} (f : X → Z → ℝ) (S : Set (X × Z)) :
    cmiclOptValue f S = sInf ((fun p : X × Z ↦ ((f p.1 p.2 : ℝ) : EReal)) '' S) :=
  rfl

/-- Optimality predicate for `(x*, z*)` in `(C-MICL)`. -/
@[expose] def IsCMICLOptimal {X Y Z ι : Type*} (Xset : Set (X × Z)) (Yset : Set Y)
    (f : X → Z → ℝ) (g : X → Z → ι → ℝ) (C : X → Set Y) (p : X × Z) : Prop :=
  p ∈ cmiclFeasibleSet Xset Yset g C ∧
    ∀ q ∈ cmiclFeasibleSet Xset Yset g C, f p.1 p.2 ≤ f q.1 q.2

/-- Characterization equivalence for `IsCMICLOptimal`. -/
@[simp, grind =]
lemma isCMICLOptimal_iff {X Y Z ι : Type*} {Xset : Set (X × Z)} {Yset : Set Y}
    {f : X → Z → ℝ} {g : X → Z → ι → ℝ} {C : X → Set Y} {p : X × Z} :
    IsCMICLOptimal Xset Yset f g C p ↔
      p ∈ cmiclFeasibleSet Xset Yset g C ∧
        ∀ q ∈ cmiclFeasibleSet Xset Yset g C, f p.1 p.2 ≤ f q.1 q.2 :=
  Iff.rfl

/-- Conditional independence of C-MICL feasibility `F` and conformal coverage `Cov` given
ground-truth feasibility status `B` (guarded against zero-probability conditioning slices). -/
@[expose] def CondIndepFeasAndCoverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F Cov B : Set Ω) : Prop :=
  (P (F ∩ B) ≠ 0 → P[Cov | F ∩ B] = P[Cov | B]) ∧
    (P (F ∩ Bᶜ) ≠ 0 → P[Cov | F ∩ Bᶜ] = P[Cov | Bᶜ])

/-- Characterization equivalence for `CondIndepFeasAndCoverage`. -/
@[simp, grind =]
lemma condIndepFeasAndCoverage_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F Cov B : Set Ω) :
    CondIndepFeasAndCoverage P F Cov B ↔
      (P (F ∩ B) ≠ 0 → P[Cov | F ∩ B] = P[Cov | B]) ∧
        (P (F ∩ Bᶜ) ≠ 0 → P[Cov | F ∩ Bᶜ] = P[Cov | Bᶜ]) :=
  Iff.rfl

/-- Strict equality form of the conditional independence assumption as written in Appendix B.2. -/
@[expose] def CondIndepFeasAndCoverageStrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F Cov B : Set Ω) : Prop :=
  P[Cov | F ∩ B] = P[Cov | B] ∧ P[Cov | F ∩ Bᶜ] = P[Cov | Bᶜ]

/-- Conditional independence factorization `P[F ∩ Cov | B] = P[F | B] * P[Cov | B]` on both
strata `B` and `Bᶜ`. -/
@[expose] def CondIndepFactorization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F Cov B : Set Ω) : Prop :=
  P[F ∩ Cov | B] = P[F | B] * P[Cov | B] ∧ P[F ∩ Cov | Bᶜ] = P[F | Bᶜ] * P[Cov | Bᶜ]

/-- The strict conditional-independence equality implies the zero-guarded form
`CondIndepFeasAndCoverage`. -/
lemma CondIndepFeasAndCoverageStrict.toCondIndepFeasAndCoverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F Cov B : Set Ω} (h : CondIndepFeasAndCoverageStrict P F Cov B) :
    CondIndepFeasAndCoverage P F Cov B :=
  ⟨fun _ ↦ h.1, fun _ ↦ h.2⟩

private lemma cond_eq_cond_iff_factorization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F Cov B : Set Ω} (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hFB : P (F ∩ B) ≠ 0) :
    P[Cov | F ∩ B] = P[Cov | B] ↔ P[F ∩ Cov | B] = P[F | B] * P[Cov | B] := by
  have hB0 : P B ≠ 0 := fun h0 ↦ hFB (measure_mono_null Set.inter_subset_right h0)
  rw [cond_apply (hF.inter hB), cond_apply hB, cond_apply hB, cond_apply hB]
  have hFBC_eq : (F ∩ B) ∩ Cov = B ∩ (F ∩ Cov) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hFB_eq : B ∩ F = F ∩ B := Set.inter_comm B F
  rw [hFBC_eq, hFB_eq]
  constructor
  · intro h
    calc (P B)⁻¹ * P (B ∩ (F ∩ Cov))
        = (P B)⁻¹ * (P (F ∩ B) * ((P (F ∩ B))⁻¹ * P (B ∩ (F ∩ Cov)))) := by
          rw [← mul_assoc (P (F ∩ B)), ENNReal.mul_inv_cancel hFB (measure_ne_top P _), one_mul]
      _ = (P B)⁻¹ * (P (F ∩ B) * ((P B)⁻¹ * P (B ∩ Cov))) := by rw [h]
      _ = ((P B)⁻¹ * P (F ∩ B)) * ((P B)⁻¹ * P (B ∩ Cov)) := by ring
  · intro h
    have hmul : (P B)⁻¹ * (P (F ∩ B) * ((P (F ∩ B))⁻¹ * P (B ∩ (F ∩ Cov)))) =
        (P B)⁻¹ * (P (F ∩ B) * ((P B)⁻¹ * P (B ∩ Cov))) := by
      rw [← mul_assoc (P (F ∩ B)), ENNReal.mul_inv_cancel hFB (measure_ne_top P _), one_mul]
      calc (P B)⁻¹ * P (B ∩ (F ∩ Cov)) = ((P B)⁻¹ * P (F ∩ B)) * ((P B)⁻¹ * P (B ∩ Cov)) := h
        _ = (P B)⁻¹ * (P (F ∩ B) * ((P B)⁻¹ * P (B ∩ Cov))) := by ring
    have hinv_top : (P B)⁻¹ ≠ ⊤ := by simpa [ENNReal.inv_ne_top] using hB0
    have h1 := (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (measure_ne_top P B))
      hinv_top).mp hmul
    exact (ENNReal.mul_right_inj hFB (measure_ne_top P _)).mp h1

/-- When `P (F ∩ B) ≠ 0` and `P (F ∩ Bᶜ) ≠ 0`, `CondIndepFeasAndCoverageStrict` is equivalent to
the conditional independence factorization `CondIndepFactorization`. -/
theorem condIndepStrict_iff_factorization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F Cov B : Set Ω} (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hFB : P (F ∩ B) ≠ 0) (hFBc : P (F ∩ Bᶜ) ≠ 0) :
    CondIndepFeasAndCoverageStrict P F Cov B ↔ CondIndepFactorization P F Cov B :=
  and_congr (cond_eq_cond_iff_factorization P hF hB hFB)
    (cond_eq_cond_iff_factorization P hF hB.compl hFBc)

/-- Core law-of-total-probability step from conditional coverage and `CondIndepFeasAndCoverage`
to conditional coverage given `F`. -/
theorem cond_prob_coverage_of_condIndep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F Cov B : Set Ω} (hF : MeasurableSet F)
    (hB : MeasurableSet B) (hFpos : P F ≠ 0)
    (hCI : CondIndepFeasAndCoverage P F Cov B) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hB_cov : P B ≠ 0 → 1 - α ≤ (P[|B]).real Cov)
    (hBc_cov : P Bᶜ ≠ 0 → 1 - α ≤ (P[|Bᶜ]).real Cov) :
    1 - α ≤ (P[|F]).real Cov := by
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα.2).le
  have hSlice : ∀ S : Set Ω, MeasurableSet S →
      (P (F ∩ S) ≠ 0 → P[Cov | F ∩ S] = P[Cov | S]) →
      (P S ≠ 0 → 1 - α ≤ (P[|S]).real Cov) →
      ENNReal.ofReal (1 - α) * P (F ∩ S) ≤ P (F ∩ S ∩ Cov) := by
    intro S hS hEq hSCov
    by_cases hFS0 : P (F ∩ S) = 0
    · simp [hFS0]
    have hS0 : P S ≠ 0 := fun h0 ↦ hFS0 (measure_mono_null Set.inter_subset_right h0)
    have hQ : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hS0
    have hS_enn : ENNReal.ofReal (1 - α) ≤ P[Cov | S] := by
      have hreal := hSCov hS0
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P[|S]) Cov), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    rw [← hEq hFS0, cond_apply (hF.inter hS)] at hS_enn
    calc ENNReal.ofReal (1 - α) * P (F ∩ S)
        ≤ ((P (F ∩ S))⁻¹ * P ((F ∩ S) ∩ Cov)) * P (F ∩ S) := by gcongr
      _ = P (F ∩ S ∩ Cov) := by
        rw [mul_assoc, mul_comm (P _), ← mul_assoc,
          ENNReal.inv_mul_cancel hFS0 (measure_ne_top P _), one_mul]
  have hIn := hSlice B hB hCI.1 hB_cov
  have hOut := hSlice Bᶜ hB.compl hCI.2 hBc_cov
  have hPF_split : P F = P (F ∩ B) + P (F ∩ Bᶜ) := by
    rw [← Set.sdiff_eq]
    exact (measure_inter_add_sdiff F hB).symm
  have hPFCov_split : P (F ∩ Cov) = P (F ∩ B ∩ Cov) + P (F ∩ Bᶜ ∩ Cov) := by
    have h1 : F ∩ B ∩ Cov = (F ∩ Cov) ∩ B := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    have h2 : F ∩ Bᶜ ∩ Cov = (F ∩ Cov) \ B := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
    rw [h1, h2]
    exact (measure_inter_add_sdiff (F ∩ Cov) hB).symm
  have hEnn : ENNReal.ofReal (1 - α) * P F ≤ P (F ∩ Cov) := by
    rw [hPF_split, mul_add, hPFCov_split]
    exact add_le_add hIn hOut
  have hCond : ENNReal.ofReal (1 - α) ≤ P[Cov | F] := by
    rw [cond_apply hF]
    calc ENNReal.ofReal (1 - α)
        = (P F)⁻¹ * (ENNReal.ofReal (1 - α) * P F) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hFpos (measure_ne_top P F), mul_one]
      _ ≤ (P F)⁻¹ * P (F ∩ Cov) := by gcongr
  have hPF : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFpos
  have hreal := ENNReal.toReal_mono (measure_ne_top (P[|F]) Cov) hCond
  rwa [ENNReal.toReal_ofReal h1α] at hreal

/-- Transfer from conformal coverage `P[hVal ∈ C | F] ≥ 1 - α` on the C-MICL feasible event
`F ⊆ {C ⊆ Yset}` to ground-truth feasibility `P[hVal ∈ Yset | F] ≥ 1 - α`. -/
theorem feasibility_of_coverage_on_cmicl {Ω Y : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Yset : Set Y) (C : Ω → Set Y) (hVal : Ω → Y) {F : Set Ω}
    (hF : MeasurableSet F) (hF_sub : ∀ ω ∈ F, C ω ⊆ Yset) {α : ℝ}
    (hcov : 1 - α ≤ (P[|F]).real {ω | hVal ω ∈ C ω}) :
    1 - α ≤ (P[|F]).real {ω | hVal ω ∈ Yset} := by
  refine hcov.trans ?_
  rw [Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [cond_apply hF, cond_apply hF]
  refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
  rintro ω ⟨hωF, hωC⟩
  exact ⟨hωF, hF_sub ω hωF hωC⟩

/-- **Repaired C-MICL Feasibility Guarantee (Outcome Form)**: directly for the test outcome
`Y_{N+1}` calibrated via `lemma_gtf_coverage`, without requiring `Y_{N+1} = h(X_{N+1})`. -/
theorem thm_feas_c_micl_outcome {Ω X Y Z ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Xset : Set (X × Z)) (YDom Yset : Set Y)
    (hYset : MeasurableSet Yset) (g : X → Z → ι → ℝ) {score : X → Y → ℝ}
    (hscore : Measurable (Function.uncurry score))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (ZObs : Ω → Z)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hYDom : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ YDom)
    (hPosIn : P {ω | YObs (Fin.last n) ω ∈ Yset} ≠ 0)
    (hPosOut : P {ω | YObs (Fin.last n) ω ∉ Yset} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hFMeas : MeasurableSet {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
      cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)})
    (hFPos : P {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
      cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)} ≠ 0)
    (hCI : CondIndepFeasAndCoverage P
      {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
        cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)}
      {ω | YObs (Fin.last n) ω ∈ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}
      {ω | YObs (Fin.last n) ω ∈ Yset}) :
    1 - α ≤
      (P[|{ω | (XObs (Fin.last n) ω, ZObs ω) ∈
        cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)}]).real
        {ω | YObs (Fin.last n) ω ∈ Yset} := by
  have hgtf := lemma_gtf_coverage P YDom Yset hYset hscore XObs YObs hXY hexch hYDom
    hPosIn hPosOut hα
  have hBMeas : MeasurableSet {ω | YObs (Fin.last n) ω ∈ Yset} :=
    hYset.preimage (measurable_snd.comp (hXY (Fin.last n)))
  have hCov := cond_prob_coverage_of_condIndep P hFMeas hBMeas hFPos hCI hα
    (fun _ ↦ hgtf.1) (fun _ ↦ hgtf.2)
  exact feasibility_of_coverage_on_cmicl P Yset
    (fun ω ↦ gtfMondrianSet YDom Yset score (fun i ↦ XObs i.castSucc ω)
      (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω))
    (fun ω ↦ YObs (Fin.last n) ω) hFMeas
    (fun ω hω ↦ (mem_cmiclFeasibleSet_iff.mp hω).2.2) hCov

/-- **Repaired C-MICL Feasibility Guarantee (Noiseless Form)**: when `Y_{N+1} = h(X_{N+1})`
almost surely, `(C-MICL)` feasibility guarantees
`P(h(X_{N+1}) ∈ Yset | (X_{N+1}, Z) ∈ F_N) ≥ 1 - α`. -/
theorem thm_feas_c_micl_noiseless {Ω X Y Z ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Xset : Set (X × Z)) (YDom Yset : Set Y)
    (hYset : MeasurableSet Yset) (g : X → Z → ι → ℝ) {score : X → Y → ℝ}
    (hscore : Measurable (Function.uncurry score))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y) (ZObs : Ω → Z) (h : X → Y)
    (hNoiseless : ∀ᵐ ω ∂P, YObs (Fin.last n) ω = h (XObs (Fin.last n) ω))
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hYDom : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ YDom)
    (hPosIn : P {ω | YObs (Fin.last n) ω ∈ Yset} ≠ 0)
    (hPosOut : P {ω | YObs (Fin.last n) ω ∉ Yset} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hFMeas : MeasurableSet {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
      cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)})
    (hFPos : P {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
      cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)} ≠ 0)
    (hCI : CondIndepFeasAndCoverage P
      {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
        cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)}
      {ω | YObs (Fin.last n) ω ∈ gtfMondrianSet YDom Yset score
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}
      {ω | YObs (Fin.last n) ω ∈ Yset}) :
    1 - α ≤
      (P[|{ω | (XObs (Fin.last n) ω, ZObs ω) ∈
        cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)}]).real
        {ω | h (XObs (Fin.last n) ω) ∈ Yset} := by
  have hOut := thm_feas_c_micl_outcome P Xset YDom Yset hYset g hscore XObs YObs ZObs hXY hexch
    hYDom hPosIn hPosOut hα hFMeas hFPos hCI
  refine hOut.trans_eq ?_
  set F : Set Ω := {ω | (XObs (Fin.last n) ω, ZObs ω) ∈
    cmiclFeasibleSet Xset Yset g (fun x ↦ gtfMondrianSet YDom Yset score
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α x)}
  have hae : F ∩ {ω | YObs (Fin.last n) ω ∈ Yset} =ᵐ[P]
      F ∩ {ω | h (XObs (Fin.last n) ω) ∈ Yset} :=
    hNoiseless.mono fun ω hω ↦ by simp [hω]
  rw [Measure.real_def, Measure.real_def, cond_apply hFMeas, cond_apply hFMeas,
    measure_congr hae]

/-- **Repaired C-MICL Feasibility Guarantee (True-Map Conditional Coverage Form)**: when Mondrian
conformal prediction covers `h(X')` at conditional level `≥ 1 - α` given `h(X') ∈ Yset` and
`h(X') ∉ Yset` (the step asserted in `app_proofs.tex:60-61`), `CondIndepFeasAndCoverage` yields
`P(h(X') ∈ Yset | (X', Z') ∈ F_N) ≥ 1 - α`. -/
theorem thm_feas_c_micl_of_trueMapCoverage {Ω X Y Z ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xset : Set (X × Z)) (Yset : Set Y)
    (g : X → Z → ι → ℝ) (C : Ω → X → Set Y) (X' : Ω → X) (Z' : Ω → Z) (h : X → Y)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hFMeas : MeasurableSet {ω | (X' ω, Z' ω) ∈ cmiclFeasibleSet Xset Yset g (C ω)})
    (hBMeas : MeasurableSet {ω | h (X' ω) ∈ Yset})
    (hFPos : P {ω | (X' ω, Z' ω) ∈ cmiclFeasibleSet Xset Yset g (C ω)} ≠ 0)
    (hCovIn : P {ω | h (X' ω) ∈ Yset} ≠ 0 →
      1 - α ≤ (P[|{ω | h (X' ω) ∈ Yset}]).real {ω | h (X' ω) ∈ C ω (X' ω)})
    (hCovOut : P ({ω | h (X' ω) ∈ Yset}ᶜ) ≠ 0 →
      1 - α ≤ (P[|({ω | h (X' ω) ∈ Yset}ᶜ)]).real {ω | h (X' ω) ∈ C ω (X' ω)})
    (hCI : CondIndepFeasAndCoverage P
      {ω | (X' ω, Z' ω) ∈ cmiclFeasibleSet Xset Yset g (C ω)}
      {ω | h (X' ω) ∈ C ω (X' ω)}
      {ω | h (X' ω) ∈ Yset}) :
    1 - α ≤
      (P[|{ω | (X' ω, Z' ω) ∈ cmiclFeasibleSet Xset Yset g (C ω)}]).real
        {ω | h (X' ω) ∈ Yset} := by
  have hCov := cond_prob_coverage_of_condIndep P hFMeas hBMeas hFPos hCI hα hCovIn hCovOut
  exact feasibility_of_coverage_on_cmicl P Yset (fun ω ↦ C ω (X' ω)) (fun ω ↦ h (X' ω)) hFMeas
    (fun ω hω ↦ (mem_cmiclFeasibleSet_iff.mp hω).2.2) hCov

end CMICL

end Papers.arxiv_2506_03531
