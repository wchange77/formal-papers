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

public import Papers.arxiv_2510_00079.DirectedInformation
public import Papers.arxiv_2510_00079.GreedyApproximation
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Greedy $\gamma$-Covering, Representative Soundness, and Diversity Margins

Formalizes Sections 3.3–3.5 and Appendices A.4–A.5 of Hai Huang, *"Directed Information
$\gamma$-covering: An Information-Theoretic Framework for Context Engineering"*
(`arXiv:2510.00079v1`):

- **Section 3.3 ($\gamma$-covering and Algorithm 1)**: Definition 3.4 (`GammaCovers`),
  Definition 3.5 (`gammaCovSet`), directional asymmetry (`exists_gammaCovers_asymmetric`),
  Algorithm 1 instantiations (`greedyBudgetedGammaCover`, `greedyUnconstrainedGammaCover`),
  Theorem 3.4 (`greedyBudgetedGammaCover_approx_one_sub_exp_inv`,
  `greedyUnconstrainedGammaCover_covers_and_card_le_one_add_log`), and Proposition 3.1
  (`staticTopK_gammaCoverObjective_ge_div_card`, `exists_gammaCovSet_staticTopK_tight_ratio`).
- **Section 3.4 and Appendix A.4 (Theorem 3.5, `thm:soundness`)**: joint chunk random variables
  `chunkSubfamily`, $\gamma$-representative sets `IsGammaRepresentativeSet`, conditional-entropy
  subadditivity `condEntropy_chunkSubfamily_le_sum`, subfamily PMI chain rule
  `taskPMI_chunkSubfamily_le_add_sum_condEntropy`, ideal soundness
  `soundness_gammaRepresentatives_ideal`, high-probability slack soundness under both ideal and
  empirical $\gamma$-coverage (`soundness_gammaRepresentatives_high_prob`,
  `soundness_gammaRepresentatives_uniform_slack`,
  `soundness_empirical_gammaRepresentatives_high_prob`,
  `soundness_empirical_gammaRepresentatives_uniform_slack`), and the XOR synergy counterexample
  `exists_counterexample_condMutualInfo_le_taskPMI` to Appendix A.4's intermediate inequality.
- **Section 3.5 and Appendix A.5 (Proposition 3.2, `prop:diversity`)**: `IsPairwiseGammaUncovered`,
  directed-information margins (`diversity_margin_directedInfo_pair`,
  `diversity_margin_directedInfo_offDiag`), causal conditional-entropy refinements
  (`diversity_margin_condEntropy_add_strictDirectedInfo`,
  `diversity_margin_condEntropy_of_strictDirectedInfo_eq_zero`,
  `diversity_margin_condEntropy_single_token`), and the swapped-bits counterexample
  `exists_counterexample_diversity_condEntropy_swappedBits`
  (see `Papers/arxiv_2510_00079/README.md`, `## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2510_00079.GammaCovers`, `Papers.arxiv_2510_00079.gammaCovSet`,
  `Papers.arxiv_2510_00079.gammaCoverObjective`
- `Papers.arxiv_2510_00079.greedyBudgetedGammaCover`,
  `Papers.arxiv_2510_00079.greedyUnconstrainedGammaCover`,
  `Papers.arxiv_2510_00079.greedyUnconstrainedGammaCover_eq_empty_of_isEmpty`
- `Papers.arxiv_2510_00079.chunkSubfamily`, `Papers.arxiv_2510_00079.IsGammaRepresentativeSet`
- `Papers.arxiv_2510_00079.soundness_gammaRepresentatives_ideal`,
  `Papers.arxiv_2510_00079.soundness_gammaRepresentatives_high_prob`,
  `Papers.arxiv_2510_00079.soundness_empirical_gammaRepresentatives_high_prob`
- `Papers.arxiv_2510_00079.IsPairwiseGammaUncovered`,
  `Papers.arxiv_2510_00079.diversity_margin_directedInfo_pair`,
  `Papers.arxiv_2510_00079.diversity_margin_directedInfo_offDiag`,
  `Papers.arxiv_2510_00079.exists_counterexample_diversity_condEntropy_swappedBits`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

section UniformHelpers

private lemma map_uniformFintype_of_equiv_prod {X α Y : Type*}
    [Fintype X] [Nonempty X] [Fintype α] [Nonempty α] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : X → α) (e : X ≃ α × Y) (hf : ∀ x, f x = (e x).1) :
    (PMF.uniformFintype X).toMeasure.map f = (PMF.uniformFintype α).toMeasure := by
  classical
  let x₀ : X := Classical.arbitrary X
  let _ : Nonempty α := ⟨(e x₀).1⟩
  let _ : Nonempty Y := ⟨(e x₀).2⟩
  let _ : Fintype Y := Fintype.ofFinite Y
  set P := (PMF.uniformFintype X).toMeasure
  have hf_meas : Measurable f := Measurable.of_discrete
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ]; simp⟩
  rw [← (P.map f).toPMF_toMeasure, PMF.toMeasure_inj]
  ext a
  rw [Measure.toPMF_apply, Measure.map_apply hf_meas (measurableSet_singleton a),
    PMF.uniformFintype_apply]
  let F : Finset X := Finset.univ.filter fun x ↦ f x = a
  have hpre : f ⁻¹' ({a} : Set α) = (F : Set X) := by ext x; simp [F]
  have hF_card : F.card = Fintype.card Y := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ (e x.1).2
        invFun := fun y ↦ ⟨e.symm (a, y), by simp [F, hf]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hf] at hx
          ext1; dsimp; rw [← hx, Prod.mk.eta, e.symm_apply_apply]
        right_inv := fun y ↦ by simp }
  have hX_card : Fintype.card X = Fintype.card α * Fintype.card Y := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hY_ne : (Fintype.card Y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY_top : (Fintype.card Y : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hsing : ∀ x ∈ F, P {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := fun x _ ↦ by
    rw [(PMF.uniformFintype X).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply]
  rw [hpre, ← sum_measure_singleton, Finset.sum_congr rfl hsing, Finset.sum_const, hF_card,
    hX_card, nsmul_eq_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Fintype.card α : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hY_ne hY_top,
    one_mul]

private lemma shannonEntropyRVReal_uniform_of_equiv_prod {X α Y : Type*}
    [Fintype X] [Nonempty X] [Fintype α] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : X → α) (e : X ≃ α × Y) (hf : ∀ x, f x = (e x).1) :
    shannonEntropyRVReal f (PMF.uniformFintype X).toMeasure = Real.log (Fintype.card α) := by
  let _ : Nonempty α := ⟨(e (Classical.arbitrary X)).1⟩
  rw [shannonEntropyRVReal_def, map_uniformFintype_of_equiv_prod f e hf,
    shannonEntropyReal_toMeasure]
  exact (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).2 rfl

private lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

end UniformHelpers

/-! ### 1. Section 3.3: $\gamma$-Covering, $\gamma$-Coverage Sets, and Greedy Guarantees -/

section GammaCovering

variable {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
  [Fintype V₁] [Fintype V₂] [MeasurableSpace V₁] [MeasurableSpace V₂]

/-- **Definition 3.4 ($\gamma$-covering edge, `main.tex` L217–221)**:
chunk `C₁` $\gamma$-covers chunk `C₂` under `P` if
$\mathrm{DI}_{1 \to 2} \ge H^\star(C_2) - \gamma$. -/
def GammaCovers {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) (γ : ℝ) : Prop :=
  shannonEntropyRVReal C₂ P - γ ≤ directedInfo C₁ C₂ P

/-- Definitional unfolding of `GammaCovers`. -/
theorem gammaCovers_def {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) (γ : ℝ) :
    GammaCovers C₁ C₂ P γ = (shannonEntropyRVReal C₂ P - γ ≤ directedInfo C₁ C₂ P) := by rfl

/-- Equivalence characterizing `GammaCovers`. -/
@[simp, grind =] theorem gammaCovers_iff {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁))
    (C₂ : Ω → (Fin T₂ → V₂)) (P : Measure Ω) (γ : ℝ) :
    GammaCovers C₁ C₂ P γ ↔ shannonEntropyRVReal C₂ P - γ ≤ directedInfo C₁ C₂ P := by rfl

/-- Monotonicity of `GammaCovers` in the tolerance $\gamma$. -/
theorem GammaCovers.mono {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} {γ₁ γ₂ : ℝ} (h : GammaCovers C₁ C₂ P γ₁) (hγ : γ₁ ≤ γ₂) :
    GammaCovers C₁ C₂ P γ₂ := by
  rw [gammaCovers_iff] at h ⊢; linarith

/-- Residual uncertainty bound (`main.tex` L223): `GammaCovers C₁ C₂ P γ` implies
$H^\star(C_2 \mid C_1) \le \gamma$. -/
theorem condEntropy_le_of_gammaCovers [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂]
    {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) (hcov : GammaCovers C₁ C₂ P γ) :
    condEntropyRVReal C₂ C₁ P ≤ γ := by
  rw [gammaCovers_iff] at hcov
  linarith [condEntropy_le_shannonEntropy_sub_directedInfo h₁ h₂]

/-- Every chunk $\gamma$-covers itself whenever $0 \le \gamma$. -/
theorem gammaCovers_self [MeasurableSingletonClass V₁] {T₁ : ℕ} {C : Ω → (Fin T₁ → V₁)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ) (hC : AEMeasurable C P) :
    GammaCovers C C P γ := by
  rw [gammaCovers_iff, directedInfo_self hC]; linarith

/-- **Section 3.3 Remark (`main.tex` L234–235)**: `earlyBitChunk` $0$-covers `delayedBitChunk`,
whereas `delayedBitChunk` fails to $(\frac{1}{2}\log 2)$-cover `earlyBitChunk`. -/
theorem gammaCovers_earlyBitChunk_delayedBitChunk_asymmetric :
    let P := (PMF.uniformFintype Bool).toMeasure
    GammaCovers earlyBitChunk delayedBitChunk P 0 ∧
      ¬ GammaCovers delayedBitChunk earlyBitChunk P (Real.log 2 / 2) := by
  dsimp only
  rw [gammaCovers_iff, gammaCovers_iff, shannonEntropyRVReal_delayedBitChunk,
    directedInfo_earlyBitChunk_delayedBitChunk, shannonEntropyRVReal_earlyBitChunk,
    directedInfo_delayedBitChunk_earlyBitChunk, sub_zero]
  exact ⟨le_rfl, by linarith [Real.log_pos one_lt_two]⟩

/-- Existential witness for the directional asymmetry of `GammaCovers` (`main.tex` L234–235). -/
theorem exists_gammaCovers_asymmetric :
    ∃ (C₁ C₂ : Bool → (Fin 2 → Bool)),
      let P := (PMF.uniformFintype Bool).toMeasure
      GammaCovers C₁ C₂ P 0 ∧ ¬ GammaCovers C₂ C₁ P (Real.log 2 / 2) :=
  ⟨earlyBitChunk, delayedBitChunk, gammaCovers_earlyBitChunk_delayedBitChunk_asymmetric⟩

end GammaCovering

section GammaCoverageFamily

open PaperLib.InformationTheory

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

variable {ι Ω : Type*} [MeasurableSpace Ω] {T : ι → ℕ} {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]

/-- **Definition 3.5 ($\gamma$-coverage set, `main.tex` L227–232)**:
$\mathrm{Cov}_\gamma(i) = \{j \in \iota \mid \mathrm{DI}_{i \to j} \ge H^\star(C_j) - \gamma\}$. -/
def gammaCovSet [Fintype ι] (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ)
    (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ GammaCovers (C i) (C j) P γ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `gammaCovSet`. -/
theorem gammaCovSet_def [Fintype ι] (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω)
    (γ : ℝ) (i : ι) :
    gammaCovSet C P γ i =
      @Finset.filter ι (fun j ↦ GammaCovers (C i) (C j) P γ) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership in `gammaCovSet C P γ i` holds iff `C i` $\gamma$-covers `C j`. -/
@[simp, grind =] theorem mem_gammaCovSet_iff [Fintype ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (i j : ι) :
    j ∈ gammaCovSet C P γ i ↔ GammaCovers (C i) (C j) P γ := by
  classical simp [gammaCovSet_def]

/-- Self-membership $i \in \mathrm{Cov}_\gamma(i)$ when $0 \le \gamma$. -/
theorem self_mem_gammaCovSet [Fintype ι] [∀ i, MeasurableSingletonClass (V i)]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 ≤ γ) {i : ι} (hCi : AEMeasurable (C i) P) :
    i ∈ gammaCovSet C P γ i :=
  (mem_gammaCovSet_iff C P γ i i).2 (gammaCovers_self hγ hCi)

/-- For $0 \le \gamma$, $\bigcup_{i \in \iota} \mathrm{Cov}_\gamma(i) = \iota$. -/
theorem biUnion_univ_gammaCovSet_eq_univ [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (V i)] {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ)
    (hC : ∀ i, AEMeasurable (C i) P) :
    Finset.univ.biUnion (gammaCovSet C P γ) = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun j ↦
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, self_mem_gammaCovSet hγ (hC j)⟩

/-- The $\gamma$-cover objective $f(S) = \lvert \bigcup_{i \in S} \mathrm{Cov}_\gamma(i) \rvert$
(`main.tex` L254, L258). -/
def gammaCoverObjective [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) : Finset ι → ℝ :=
  cardSetCoverFn (gammaCovSet C P γ)

/-- Definitional formula for `gammaCoverObjective`. -/
theorem gammaCoverObjective_def [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) :
    gammaCoverObjective C P γ = cardSetCoverFn (gammaCovSet C P γ) := by rfl

/-- Pointwise evaluation of `gammaCoverObjective`. -/
theorem gammaCoverObjective_apply [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (S : Finset ι) :
    gammaCoverObjective C P γ S = ((S.biUnion (gammaCovSet C P γ)).card : ℝ) := by
  rw [gammaCoverObjective_def, cardSetCoverFn_def]

/-- `gammaCoverObjective` vanishes on `∅`. -/
@[simp, grind =] theorem gammaCoverObjective_empty [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) :
    gammaCoverObjective C P γ ∅ = 0 := by
  simp [gammaCoverObjective_apply]

/-- `gammaCoverObjective` is a monotone submodular polymatroid function (`main.tex` L254). -/
theorem isPolymatroidFn_gammaCoverObjective [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) :
    IsPolymatroidFn (gammaCoverObjective C P γ) := by
  rw [gammaCoverObjective_def]; exact isPolymatroidFn_cardSetCoverFn (gammaCovSet C P γ)

/-- Budgeted greedy $\gamma$-covering (Algorithm 1, `alg:g-cover`, with budget `k`). -/
def greedyBudgetedGammaCover [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (k : ℕ) : Finset ι :=
  greedyMaxSeq (gammaCoverObjective C P γ) k

/-- Definitional formula for `greedyBudgetedGammaCover`. -/
theorem greedyBudgetedGammaCover_def [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (k : ℕ) :
    greedyBudgetedGammaCover C P γ k = greedyMaxSeq (gammaCoverObjective C P γ) k := by rfl

/-- Unconstrained greedy $\gamma$-covering (Algorithm 1 stopping once all items are covered). -/
def greedyUnconstrainedGammaCover [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) : Finset ι :=
  greedySetCoverStop (gammaCovSet C P γ)

/-- Definitional formula for `greedyUnconstrainedGammaCover`. -/
theorem greedyUnconstrainedGammaCover_def [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) :
    greedyUnconstrainedGammaCover C P γ = greedySetCoverStop (gammaCovSet C P γ) := by rfl

/-- **Theorem 3.4 (`thm:greedy`, budgeted `(1 - 1/e)` guarantee on `gammaCovSet`)**. -/
theorem greedyBudgetedGammaCover_approx_one_sub_exp_inv [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) {SStar : Finset ι} {k : ℕ}
    (hcard : SStar.card ≤ k) :
    (1 - Real.exp (-1)) * gammaCoverObjective C P γ SStar ≤
      gammaCoverObjective C P γ (greedyBudgetedGammaCover C P γ k) := by
  rw [greedyBudgetedGammaCover_def, gammaCoverObjective_def]
  exact cardSetCoverFn_greedyMaxSeq_approx_one_sub_exp_inv (gammaCovSet C P γ) hcard

/-- **Theorem 3.4 (`thm:greedy`, unconstrained `(1 + ln M)` guarantee on `gammaCovSet`)**:
for nonempty `ι` and $0 \le \gamma$, `greedyUnconstrainedGammaCover C P γ` covers `Finset.univ` with
cardinality at most `(1 + ln |ι|) * |SStar|` against every cover `SStar`. -/
theorem greedyUnconstrainedGammaCover_covers_and_card_le_one_add_log [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [∀ i, MeasurableSingletonClass (V i)] {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ)
    (hC : ∀ i, AEMeasurable (C i) P) {SStar : Finset ι}
    (hcov : Finset.univ ⊆ SStar.biUnion (gammaCovSet C P γ)) :
    (greedyUnconstrainedGammaCover C P γ).biUnion (gammaCovSet C P γ) = Finset.univ ∧
      ((greedyUnconstrainedGammaCover C P γ).card : ℝ) ≤
        (1 + Real.log (Fintype.card ι : ℝ)) * (SStar.card : ℝ) := by
  have huniv := biUnion_univ_gammaCovSet_eq_univ hγ hC
  have hne : (Finset.univ.biUnion (gammaCovSet C P γ)).Nonempty :=
    huniv.symm ▸ (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  rw [greedyUnconstrainedGammaCover_def]
  refine ⟨(greedySetCoverStop_covers (gammaCovSet C P γ)).trans huniv, ?_⟩
  have hle := greedySetCoverStop_card_le_one_add_log (gammaCovSet C P γ) hne (huniv.symm ▸ hcov)
  rwa [huniv, Finset.card_univ] at hle

/-- When `ι` is empty, `greedyUnconstrainedGammaCover C P γ` equals `∅`. -/
theorem greedyUnconstrainedGammaCover_eq_empty_of_isEmpty [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) :
    greedyUnconstrainedGammaCover C P γ = ∅ := by
  rw [greedyUnconstrainedGammaCover_def]
  exact greedySetCoverStop_eq_empty_of_biUnion_eq_empty _ (by simp [Finset.univ_eq_empty])

/-- **Proposition 3.1 (`prop:static`, `1/k` lower bound on `gammaCovSet`)**. -/
theorem staticTopK_gammaCoverObjective_ge_div_card [Fintype ι] [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) {k : ℕ} (hk : 0 < k)
    {S SStar : Finset ι} (hS : IsStaticTopK (gammaCovSet C P γ) k S) (hcard : SStar.card ≤ k) :
    (1 / (k : ℝ)) * gammaCoverObjective C P γ SStar ≤ gammaCoverObjective C P γ S := by
  rw [gammaCoverObjective_def]
  exact staticTopK_ge_div_card (gammaCovSet C P γ) hk hS hcard

/-- **Proposition 3.1 (`prop:static`, exact `1/k` tightness on genuine `gammaCovSet`)**:
for every `k ≥ 1`, $k^2$ random-bit chunks on `Ω = Fin k → Bool` realize `IsStaticTopK` with exact
ratio `gammaCoverObjective C P γ S = (1 / k) * gammaCoverObjective C P γ SStar`. -/
theorem exists_gammaCovSet_staticTopK_tight_ratio {k : ℕ} (hk : 1 ≤ k) :
    let P := (PMF.uniformFintype (Fin k → Bool)).toMeasure
    let C : Fin k × Fin k → (Fin k → Bool) → (Fin 1 → Bool) := fun p ω _ ↦ ω p.1
    let γ := Real.log 2 / 2
    ∃ S SStar : Finset (Fin k × Fin k),
      IsStaticTopK (gammaCovSet C P γ) k S ∧ SStar.card = k ∧
        0 < gammaCoverObjective C P γ SStar ∧
        gammaCoverObjective C P γ S = (1 / (k : ℝ)) * gammaCoverObjective C P γ SStar := by
  intro P C γ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_def : γ = Real.log 2 / 2 := rfl
  have hH : ∀ p : Fin k × Fin k, shannonEntropyRVReal (C p) P = Real.log 2 := fun p ↦ by
    let e : (Fin k → Bool) ≃ (Fin 1 → Bool) × ({j : Fin k // j ≠ p.1} → Bool) :=
      { toFun := fun ω ↦ (fun _ ↦ ω p.1, fun j ↦ ω j.1)
        invFun := fun ⟨f, g⟩ j ↦ if h : j = p.1 then f 0 else g ⟨j, h⟩
        left_inv := fun ω ↦ by ext j; by_cases h : j = p.1 <;> simp [h]
        right_inv := fun ⟨f, g⟩ ↦ by
          ext1 <;> [ (ext i; fin_cases i; simp) ; (ext ⟨j, hj⟩; simp [hj]) ] }
    rw [shannonEntropyRVReal_uniform_of_equiv_prod (C p) e (fun _ ↦ rfl),
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
  have hcov_eq : ∀ p : Fin k × Fin k, gammaCovSet C P γ p = {p.1} ×ˢ Finset.univ := fun p ↦ by
    ext q
    rw [mem_gammaCovSet_iff, Finset.mem_product]
    simp only [Finset.mem_singleton, Finset.mem_univ, and_true]
    have hp_meas : AEMeasurable (C p) P := Measurable.of_discrete.aemeasurable
    have hq_meas : AEMeasurable (C q) P := Measurable.of_discrete.aemeasurable
    by_cases hpq : q.1 = p.1
    · have hCeq : C q = C p := by funext ω _; simp [C, hpq]
      simp only [hpq, iff_true, hCeq]; exact gammaCovers_self (by positivity) hp_meas
    · simp only [hpq, iff_false, gammaCovers_iff, hH q, directedInfo_one hp_meas hq_meas]
      let e₂ : (Fin k → Bool) ≃
          ((Fin 1 → Bool) × (Fin 1 → Bool)) × ({j : Fin k // j ≠ p.1 ∧ j ≠ q.1} → Bool) :=
        { toFun := fun ω ↦ ((fun _ ↦ ω p.1, fun _ ↦ ω q.1), fun j ↦ ω j.1)
          invFun := fun ⟨fg, g⟩ j ↦
            if hp1 : j = p.1 then fg.1 0 else if hq1 : j = q.1 then fg.2 0 else g ⟨j, hp1, hq1⟩
          left_inv := fun ω ↦ by
            ext j
            by_cases hp1 : j = p.1
            · subst hp1; simp
            · by_cases hq1 : j = q.1
              · subst hq1; simp [hpq]
              · simp [hp1, hq1]
          right_inv := fun ⟨⟨f₁, f₂⟩, g⟩ ↦ by
            ext1
            · ext1 <;> (ext i; fin_cases i; simp [hpq])
            · ext ⟨j, hj1, hj2⟩; simp [hj1, hj2] }
      have hHjoint : shannonEntropyRVReal (fun ω ↦ (C p ω, C q ω)) P = 2 * Real.log 2 := by
        rw [shannonEntropyRVReal_uniform_of_equiv_prod (fun ω ↦ (C p ω, C q ω)) e₂ (fun _ ↦ rfl)]
        simp [Fintype.card_prod, log_four_eq_two_mul_log_two]
      have hPMI0 : taskPMI (C p) (C q) P = 0 := by
        rw [taskPMI_eq_add_sub_joint hp_meas hq_meas, hH p, hH q, hHjoint]; ring
      rw [hPMI0, hγ_def]; linarith
  let z₀ : Fin k := ⟨0, hk⟩
  let S : Finset (Fin k × Fin k) := {z₀} ×ˢ Finset.univ
  let SStar : Finset (Fin k × Fin k) := Finset.univ.image fun r : Fin k ↦ (r, z₀)
  have hSStar_card : SStar.card = k := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have hS_static : IsStaticTopK (gammaCovSet C P γ) k S := by
    rw [isStaticTopK_iff]
    refine ⟨?_, fun i _ j _ ↦ by simp [hcov_eq]⟩
    simp [S, min_eq_left (Nat.le_mul_of_pos_right k hk)]
  have hS_union : S.biUnion (gammaCovSet C P γ) = {z₀} ×ˢ Finset.univ := by
    ext ⟨r, c⟩
    simp only [S, hcov_eq, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨a, _, ha, hr⟩ ↦ hr.trans ha, fun hr ↦ ⟨z₀, z₀, rfl, hr⟩⟩
  have hSStar_union : SStar.biUnion (gammaCovSet C P γ) = Finset.univ := by
    ext ⟨r, c⟩
    simp only [SStar, hcov_eq, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, and_true, iff_true]
    exact ⟨(r, z₀), ⟨r, rfl⟩, rfl⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨S, SStar, hS_static, hSStar_card, ?_, ?_⟩
  · rw [gammaCoverObjective_apply, hSStar_union, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul]
    exact mul_pos hk_pos hk_pos
  · rw [gammaCoverObjective_apply, gammaCoverObjective_apply, hS_union, hSStar_union]
    simp only [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp

end GammaCoverageFamily

/-! ### 2. Section 3.4 & Appendix A.4: Soundness of $\gamma$-Cover Representatives (Theorem 3.5) -/

section SubfamilyDefs

/-- Joint chunk random variable $(C_i)_{i \in S}$ associated with `S : Finset ι`. -/
def chunkSubfamily {ι Ω : Type*} {T : ι → ℕ} {V : ι → Type*}
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (S : Finset ι) (ω : Ω) (i : S) :
    Fin (T i.1) → V i.1 :=
  C i.1 ω

/-- Definitional unfolding of `chunkSubfamily`. -/
theorem chunkSubfamily_def {ι Ω : Type*} {T : ι → ℕ} {V : ι → Type*}
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (S : Finset ι) :
    chunkSubfamily C S = fun ω (i : S) ↦ C i.1 ω := by rfl

/-- Pointwise coordinate evaluation of `chunkSubfamily`. -/
@[grind =] theorem chunkSubfamily_apply {ι Ω : Type*} {T : ι → ℕ} {V : ι → Type*}
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (S : Finset ι) (ω : Ω) (i : S) :
    chunkSubfamily C S ω i = C i.1 ω := by rfl

private lemma aemeasurable_chunkSubfamily {ι Ω : Type*} [MeasurableSpace Ω]
    {T : ι → ℕ} {V : ι → Type*} [∀ i, MeasurableSpace (V i)]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {S : Finset ι} {P : Measure Ω}
    (hC : ∀ i ∈ S, AEMeasurable (C i) P) :
    AEMeasurable (chunkSubfamily C S) P :=
  AEMeasurable.of_eval fun i ↦ hC i.1 i.2

end SubfamilyDefs

section RepresentativeSoundness

variable {ι Ω α : Type*} [MeasurableSpace Ω] {T : ι → ℕ} {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]

/-- Predicate asserting that `S ⊆ U` $\gamma$-covers every `j ∈ U \ S` (`main.tex` L281). -/
def IsGammaRepresentativeSet [DecidableEq ι] (C : (i : ι) → Ω → (Fin (T i) → V i))
    (P : Measure Ω) (γ : ℝ) (U S : Finset ι) : Prop :=
  S ⊆ U ∧ ∀ j ∈ U \ S, ∃ i ∈ S, GammaCovers (C i) (C j) P γ

/-- Definitional formula for `IsGammaRepresentativeSet`. -/
theorem isGammaRepresentativeSet_def [DecidableEq ι] (C : (i : ι) → Ω → (Fin (T i) → V i))
    (P : Measure Ω) (γ : ℝ) (U S : Finset ι) :
    IsGammaRepresentativeSet C P γ U S =
      (S ⊆ U ∧ ∀ j ∈ U \ S, ∃ i ∈ S, GammaCovers (C i) (C j) P γ) := by rfl

/-- Equivalence characterizing `IsGammaRepresentativeSet`. -/
@[grind =] theorem isGammaRepresentativeSet_iff [DecidableEq ι]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (U S : Finset ι) :
    IsGammaRepresentativeSet C P γ U S ↔
      S ⊆ U ∧ ∀ j ∈ U \ S, ∃ i ∈ S, GammaCovers (C i) (C j) P γ := by rfl

/-- For $0 \le \gamma$, Algorithm 1's unconstrained output `greedyUnconstrainedGammaCover C P γ`
is a $\gamma$-representative set for `Finset.univ`. -/
theorem isGammaRepresentativeSet_greedyUnconstrainedGammaCover [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (V i)] {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ)
    (hC : ∀ i, AEMeasurable (C i) P) :
    IsGammaRepresentativeSet C P γ Finset.univ (greedyUnconstrainedGammaCover C P γ) := by
  refine ⟨Finset.subset_univ _, fun j hj ↦ ?_⟩
  have hcov : j ∈ (greedyUnconstrainedGammaCover C P γ).biUnion (gammaCovSet C P γ) := by
    rw [greedyUnconstrainedGammaCover_def, greedySetCoverStop_covers,
      biUnion_univ_gammaCovSet_eq_univ hγ hC]
    exact (Finset.mem_sdiff.mp hj).1
  rcases Finset.mem_biUnion.mp hcov with ⟨i, hiS, hij⟩
  exact ⟨i, hiS, (mem_gammaCovSet_iff C P γ i j).1 hij⟩

/-- **Subadditivity of conditional entropy across a chunk subfamily**:
$H^\star(C_D \mid W) \le \sum_{j \in D} H^\star(C_j \mid W)$. -/
theorem condEntropy_chunkSubfamily_le_sum [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)]
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {W : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Finset ι}
    (hC : ∀ j ∈ D, AEMeasurable (C j) P) (hW : AEMeasurable W P) :
    condEntropyRVReal (chunkSubfamily C D) W P ≤ ∑ j ∈ D, condEntropyRVReal (C j) W P := by
  induction D using Finset.induction_on with
  | empty =>
    have huniq : Unique ((i : (∅ : Finset ι)) → Fin (T i.1) → V i.1) :=
      { default := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
        uniq := fun _ ↦ by ext i; exact False.elim (Finset.notMem_empty i.1 i.2) }
    rw [Finset.sum_empty,
      show chunkSubfamily C ∅ = fun _ : Ω ↦ (default : (i : (∅ : Finset ι)) → Fin (T i.1) → V i.1)
        by ext ω i; exact False.elim (Finset.notMem_empty i.1 i.2),
      condEntropyRVReal_const_left _ hW]
  | @insert a D' ha ih =>
    have ha_meas : AEMeasurable (C a) P := hC a (Finset.mem_insert_self a D')
    have hD'_meas : ∀ j ∈ D', AEMeasurable (C j) P :=
      fun j hj ↦ hC j (Finset.mem_insert_of_mem hj)
    let eIns : ((i : ↥(insert a D')) → Fin (T i.1) → V i.1) ≃ᵐ
        (Fin (T a) → V a) × ((i : ↥D') → Fin (T i.1) → V i.1) :=
      ⟨{ toFun := fun f ↦
           (f ⟨a, Finset.mem_insert_self a D'⟩, fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
         invFun := fun ⟨fa, fd⟩ ⟨j, hj⟩ ↦
           if h : j = a then h.symm ▸ fa else fd ⟨j, (Finset.mem_insert.mp hj).resolve_left h⟩
         left_inv := fun f ↦ by
           ext ⟨j, hj⟩ t; dsimp; split_ifs with h
           · subst h; rfl
           · rfl
         right_inv := fun ⟨fa, fd⟩ ↦ by
           ext1
           · dsimp; rw [dite_eq_left rfl]
           · funext ⟨j, hj⟩; dsimp; rw [dite_eq_right (fun h ↦ ha (by subst h; exact hj))] },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hce : condEntropyRVReal (chunkSubfamily C (insert a D')) W P =
        condEntropyRVReal (fun ω ↦ (C a ω, chunkSubfamily C D' ω)) W P := by
      change _ = condEntropyRVReal (eIns ∘ chunkSubfamily C (insert a D')) W P
      exact (condEntropyRVReal_comp_equiv_left eIns (aemeasurable_chunkSubfamily hC) hW).symm
    rw [hce, condEntropyRVReal_prod_left ha_meas (aemeasurable_chunkSubfamily hD'_meas) hW,
      Finset.sum_insert ha]
    linarith [ih hD'_meas,
      condEntropyRVReal_prod_right_le ha_meas (aemeasurable_chunkSubfamily hD'_meas) hW]

/-- Conditioning on `chunkSubfamily C S` does not exceed conditioning on any `C i` (`i ∈ S`). -/
theorem condEntropy_le_chunkSubfamily_of_mem [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ι} {i j : ι} (hi : i ∈ S)
    (hS : ∀ k ∈ S, AEMeasurable (C k) P) (hj : AEMeasurable (C j) P) :
    condEntropyRVReal (C j) (chunkSubfamily C S) P ≤ condEntropyRVReal (C j) (C i) P := by
  change _ ≤ condEntropyRVReal (C j)
    ((fun f : (k : S) → Fin (T k.1) → V k.1 ↦ f ⟨i, hi⟩) ∘ chunkSubfamily C S) P
  exact condEntropyRVReal_le_comp_right hj (aemeasurable_chunkSubfamily hS) Measurable.of_discrete

/-- **Subfamily PMI chain-rule upper bound**: for `S ⊆ U`,
$\mathrm{PMI}^\star(q; C_U) \le \mathrm{PMI}^\star(q; C_S) +
  \sum_{j \in U \setminus S} H^\star(C_j \mid C_S)$. -/
theorem taskPMI_chunkSubfamily_le_add_sum_condEntropy [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (V i)] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Ω → α} {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {U S : Finset ι} (hSU : S ⊆ U)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P) :
    taskPMI Q (chunkSubfamily C U) P ≤
      taskPMI Q (chunkSubfamily C S) P +
        ∑ j ∈ U \ S, condEntropyRVReal (C j) (chunkSubfamily C S) P := by
  let _ : Fintype α := Fintype.ofFinite α
  have hS_meas : ∀ i ∈ S, AEMeasurable (C i) P := fun i hi ↦ hC i (hSU hi)
  have hD_meas : ∀ j ∈ U \ S, AEMeasurable (C j) P :=
    fun j hj ↦ hC j (Finset.mem_sdiff.mp hj).1
  let eSplit : ((i : ↥U) → Fin (T i.1) → V i.1) ≃ᵐ
      ((i : ↥S) → Fin (T i.1) → V i.1) × ((j : ↥(U \ S)) → Fin (T j.1) → V j.1) :=
    ⟨{ toFun := fun f ↦
         (fun i ↦ f ⟨i.1, hSU i.2⟩, fun j ↦ f ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
       invFun := fun ⟨fs, fd⟩ i ↦
         if hiS : i.1 ∈ S then fs ⟨i.1, hiS⟩ else fd ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiS⟩⟩
       left_inv := fun f ↦ by ext ⟨i, _⟩; dsimp; split_ifs <;> rfl
       right_inv := fun ⟨fs, fd⟩ ↦ by
         ext1
         · funext ⟨i, hiS⟩; dsimp; rw [dite_eq_left hiS]
         · funext ⟨j, hjD⟩; dsimp; rw [dite_eq_right (Finset.mem_sdiff.mp hjD).2] },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hU_eq : taskPMI Q (chunkSubfamily C U) P =
      taskPMI Q (fun ω ↦ (chunkSubfamily C S ω, chunkSubfamily C (U \ S) ω)) P := by
    rw [taskPMI_eq_sub_condEntropy hQ (aemeasurable_chunkSubfamily hC),
      taskPMI_eq_sub_condEntropy hQ
        ((aemeasurable_chunkSubfamily hS_meas).prodMk (aemeasurable_chunkSubfamily hD_meas))]
    congr 1
    change _ = condEntropyRVReal Q (eSplit ∘ chunkSubfamily C U) P
    exact (condEntropyRVReal_comp_equiv_right eSplit hQ (aemeasurable_chunkSubfamily hC)).symm
  rw [hU_eq, taskPMI_prod_right_eq_add_condMutualInfo hQ
    (aemeasurable_chunkSubfamily hS_meas) (aemeasurable_chunkSubfamily hD_meas)]
  linarith [condMutualInfoRVReal_le_condEntropy_right hQ
      (aemeasurable_chunkSubfamily hS_meas) (aemeasurable_chunkSubfamily hD_meas),
    condEntropy_chunkSubfamily_le_sum hD_meas (aemeasurable_chunkSubfamily hS_meas)]

/-- **Theorem 3.5 (Ideal $\gamma$-representative soundness, `thm:soundness` at zero slack)**:
if `S ⊆ U` is a $\gamma$-representative set of `U`, then
$I^\star(q; C_U) \le I^\star(q; C_S) + \lvert U \setminus S \rvert \gamma$. -/
theorem soundness_gammaRepresentatives_ideal [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (V i)] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Ω → α} {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {U S : Finset ι}
    (hRep : IsGammaRepresentativeSet C P γ U S)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P) :
    taskPMI Q (chunkSubfamily C U) P ≤
      taskPMI Q (chunkSubfamily C S) P + ((U \ S).card : ℝ) * γ := by
  have hS_meas : ∀ i ∈ S, AEMeasurable (C i) P := fun i hi ↦ hC i (hRep.1 hi)
  have hsum : ∑ j ∈ U \ S, condEntropyRVReal (C j) (chunkSubfamily C S) P ≤
      ((U \ S).card : ℝ) * γ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases hRep.2 j hj with ⟨i, hiS, hcov⟩
    exact (condEntropy_le_chunkSubfamily_of_mem hiS hS_meas
      (hC j (Finset.mem_sdiff.mp hj).1)).trans
      (condEntropy_le_of_gammaCovers (hS_meas i hiS) (hC j (Finset.mem_sdiff.mp hj).1) hcov)
  linarith [taskPMI_chunkSubfamily_le_add_sum_condEntropy hRep.1 hQ hC]

/-- Simultaneous estimation-slack event (as in Theorem 3.3) across `j ∈ U \ S` and `rep j ∈ S`. -/
def simultaneousSlackEvent {Ω_est : Type*} [DecidableEq ι] [MeasurableSpace α]
    (Q : Ω → α) (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω)
    (U S : Finset ι) (rep : ι → ι) (pmiHat hHat : ι → Ω_est → ℝ) (wHat : ι → ι → Ω_est → ℝ)
    (δ η : ι → ℝ) (ε : ι → ι → ℝ) : Set Ω_est :=
  {ω' | ∀ j ∈ U \ S,
    |pmiHat (rep j) ω' - taskPMI Q (C (rep j)) P| ≤ δ (rep j) ∧
    |pmiHat j ω' - taskPMI Q (C j) P| ≤ δ j ∧
    |hHat j ω' - shannonEntropyRVReal (C j) P| ≤ η j ∧
    |wHat (rep j) j ω' - directedInfo (C (rep j)) (C j) P| ≤ ε (rep j) j}

/-- Definitional formula for `simultaneousSlackEvent`. -/
theorem simultaneousSlackEvent_def {Ω_est : Type*} [DecidableEq ι] [MeasurableSpace α]
    (Q : Ω → α) (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω)
    (U S : Finset ι) (rep : ι → ι) (pmiHat hHat : ι → Ω_est → ℝ) (wHat : ι → ι → Ω_est → ℝ)
    (δ η : ι → ℝ) (ε : ι → ι → ℝ) :
    simultaneousSlackEvent Q C P U S rep pmiHat hHat wHat δ η ε =
      {ω' | ∀ j ∈ U \ S,
        |pmiHat (rep j) ω' - taskPMI Q (C (rep j)) P| ≤ δ (rep j) ∧
        |pmiHat j ω' - taskPMI Q (C j) P| ≤ δ j ∧
        |hHat j ω' - shannonEntropyRVReal (C j) P| ≤ η j ∧
        |wHat (rep j) j ω' - directedInfo (C (rep j)) (C j) P| ≤ ε (rep j) j} := by rfl

/-- **Theorem 3.5 (`thm:soundness`, literal high-probability bound, `main.tex` L279–284)**:
if `S ⊆ U`, each `j ∈ U \ S` is $\gamma$-covered by `rep j ∈ S`, and the estimation slacks hold
simultaneously with `P_est`-probability $\ge 1 - \alpha$, then with `P_est`-probability
$\ge 1 - \alpha$ both Theorem 3.3's safe-pruning bound and
$I^\star(q; C_U) \le I^\star(q; C_S) + \sum_{j \in U \setminus S}
(\gamma + \delta_{\mathrm{rep}(j)} + \delta_j + \eta_j + \epsilon_{\mathrm{rep}(j), j})$ hold. -/
theorem soundness_gammaRepresentatives_high_prob {Ω_est : Type*} [MeasurableSpace Ω_est]
    [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Ω → α} {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    {γ α_prob : ℝ} {U S : Finset ι} {rep : ι → ι}
    {pmiHat hHat : ι → Ω_est → ℝ} {wHat : ι → ι → Ω_est → ℝ} {δ η : ι → ℝ} {ε : ι → ι → ℝ}
    (hSU : S ⊆ U) (hrep : ∀ j ∈ U \ S, rep j ∈ S ∧ GammaCovers (C (rep j)) (C j) P γ)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P)
    (hProb : 1 - α_prob ≤ P_est.real
      (simultaneousSlackEvent Q C P U S rep pmiHat hHat wHat δ η ε)) :
    1 - α_prob ≤ P_est.real {ω' |
      (∀ j ∈ U \ S, pmiHat j ω' ≤ pmiHat (rep j) ω' + hHat j ω' - wHat (rep j) j ω' +
        (δ (rep j) + δ j + η j + ε (rep j) j)) ∧
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P +
          ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j)} := by
  refine hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ ?_))
  have hRepSet : IsGammaRepresentativeSet C P γ U S :=
    ⟨hSU, fun j hj ↦ ⟨rep j, (hrep j hj).1, (hrep j hj).2⟩⟩
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps⟩
    have hcoupl := taskPMI_le_add_shannonEntropy_sub_directedInfo hQ
      (hC (rep j) (hSU (hrep j hj).1)) (hC j (Finset.mem_sdiff.mp hj).1)
    linarith [(abs_le.mp hd_i).1, (abs_le.mp hd_j).2, (abs_le.mp h_eta).1, (abs_le.mp h_eps).2]
  · have hideal := soundness_gammaRepresentatives_ideal hRepSet hQ hC
    have hsum_ge : ((U \ S).card : ℝ) * γ ≤
        ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps⟩
      linarith [(abs_nonneg _).trans hd_i, (abs_nonneg _).trans hd_j,
        (abs_nonneg _).trans h_eta, (abs_nonneg _).trans h_eps]
    linarith

/-- **Theorem 3.5 (`thm:soundness`, uniform-slack specialization, `main.tex` L285–288)**:
if all estimation slacks on `U \ S` are bounded by `δ_bar`, then with `P_est`-probability
$\ge 1 - \alpha$, $I^\star(q; C_U) \le I^\star(q; C_S) + \lvert U \setminus S \rvert
(\gamma + 3\bar\delta)$. -/
theorem soundness_gammaRepresentatives_uniform_slack {Ω_est : Type*} [MeasurableSpace Ω_est]
    [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Ω → α} {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    {γ α_prob δ_bar : ℝ} {U S : Finset ι} {rep : ι → ι}
    {pmiHat hHat : ι → Ω_est → ℝ} {wHat : ι → ι → Ω_est → ℝ} {δ η : ι → ℝ} {ε : ι → ι → ℝ}
    (hSU : S ⊆ U) (hrep : ∀ j ∈ U \ S, rep j ∈ S ∧ GammaCovers (C (rep j)) (C j) P γ)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P)
    (hBar : ∀ j ∈ U \ S,
      δ (rep j) ≤ δ_bar ∧ δ j ≤ δ_bar ∧ η j ≤ δ_bar ∧ ε (rep j) j ≤ δ_bar)
    (hProb : 1 - α_prob ≤ P_est.real
      (simultaneousSlackEvent Q C P U S rep pmiHat hHat wHat δ η ε)) :
    1 - α_prob ≤ P_est.real {ω' |
      (∀ j ∈ U \ S, pmiHat j ω' ≤ pmiHat (rep j) ω' + hHat j ω' - wHat (rep j) j ω' + 4 * δ_bar) ∧
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P + ((U \ S).card : ℝ) * (γ + 3 * δ_bar)} := by
  refine hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ ?_))
  have hRepSet : IsGammaRepresentativeSet C P γ U S :=
    ⟨hSU, fun j hj ↦ ⟨rep j, (hrep j hj).1, (hrep j hj).2⟩⟩
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps⟩
    rcases hBar j hj with ⟨hb1, hb2, hb3, hb4⟩
    have hcoupl := taskPMI_le_add_shannonEntropy_sub_directedInfo hQ
      (hC (rep j) (hSU (hrep j hj).1)) (hC j (Finset.mem_sdiff.mp hj).1)
    linarith [(abs_le.mp hd_i).1, (abs_le.mp hd_j).2, (abs_le.mp h_eta).1, (abs_le.mp h_eps).2]
  · have hideal := soundness_gammaRepresentatives_ideal hRepSet hQ hC
    by_cases hne : (U \ S).Nonempty
    · rcases hne with ⟨j₀, hj₀⟩
      have hδ_nn : 0 ≤ δ_bar := ((abs_nonneg _).trans (hω' j₀ hj₀).2.1).trans (hBar j₀ hj₀).2.1
      have hcard_nn : 0 ≤ ((U \ S).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero,
        zero_mul, add_zero] at hideal ⊢
      exact hideal

/-- Empirical $\gamma$-cover slack event (Appendix A.4, `main.tex` L613–621): all four estimation
slacks and the empirical test $\hat{w}_{\mathrm{rep}(j) \to j} \ge \hat{H}(C_j) - \gamma$ hold. -/
def empiricalCoverSlackEvent {Ω_est : Type*} [DecidableEq ι] [MeasurableSpace α]
    (Q : Ω → α) (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω)
    (γ : ℝ) (U S : Finset ι) (rep : ι → ι)
    (pmiHat hHat : ι → Ω_est → ℝ) (wHat : ι → ι → Ω_est → ℝ)
    (δ η : ι → ℝ) (ε : ι → ι → ℝ) : Set Ω_est :=
  {ω' | ∀ j ∈ U \ S,
    |pmiHat (rep j) ω' - taskPMI Q (C (rep j)) P| ≤ δ (rep j) ∧
    |pmiHat j ω' - taskPMI Q (C j) P| ≤ δ j ∧
    |hHat j ω' - shannonEntropyRVReal (C j) P| ≤ η j ∧
    |wHat (rep j) j ω' - directedInfo (C (rep j)) (C j) P| ≤ ε (rep j) j ∧
    hHat j ω' - γ ≤ wHat (rep j) j ω'}

/-- Definitional formula for `empiricalCoverSlackEvent`. -/
theorem empiricalCoverSlackEvent_def {Ω_est : Type*} [DecidableEq ι] [MeasurableSpace α]
    (Q : Ω → α) (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω)
    (γ : ℝ) (U S : Finset ι) (rep : ι → ι)
    (pmiHat hHat : ι → Ω_est → ℝ) (wHat : ι → ι → Ω_est → ℝ)
    (δ η : ι → ℝ) (ε : ι → ι → ℝ) :
    empiricalCoverSlackEvent Q C P γ U S rep pmiHat hHat wHat δ η ε =
      {ω' | ∀ j ∈ U \ S,
        |pmiHat (rep j) ω' - taskPMI Q (C (rep j)) P| ≤ δ (rep j) ∧
        |pmiHat j ω' - taskPMI Q (C j) P| ≤ δ j ∧
        |hHat j ω' - shannonEntropyRVReal (C j) P| ≤ η j ∧
        |wHat (rep j) j ω' - directedInfo (C (rep j)) (C j) P| ≤ ε (rep j) j ∧
        hHat j ω' - γ ≤ wHat (rep j) j ω'} := by rfl

/-- **Theorem 3.5 (Empirical $\gamma$-cover high-probability soundness, Appendix A.4 L613–621)**:
under the empirical test $\hat{w}_{\mathrm{rep}(j) \to j} \ge \hat{H}(C_j) - \gamma$, with
`P_est`-probability $\ge 1 - \alpha$ both Appendix A.4 Eq. (1) (`eq:bound`) and the query-PMI
soundness bounds hold simultaneously. -/
theorem soundness_empirical_gammaRepresentatives_high_prob {Ω_est : Type*} [MeasurableSpace Ω_est]
    [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Ω → α} {C : (i : ι) → Ω → (Fin (T i) → V i)}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_est : Measure Ω_est} [IsProbabilityMeasure P_est]
    {γ α_prob : ℝ} {U S : Finset ι} {rep : ι → ι}
    {pmiHat hHat : ι → Ω_est → ℝ} {wHat : ι → ι → Ω_est → ℝ} {δ η : ι → ℝ} {ε : ι → ι → ℝ}
    (hSU : S ⊆ U) (hrep : ∀ j ∈ U \ S, rep j ∈ S)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P)
    (hProb : 1 - α_prob ≤ P_est.real
      (empiricalCoverSlackEvent Q C P γ U S rep pmiHat hHat wHat δ η ε)) :
    1 - α_prob ≤ P_est.real {ω' |
      (∀ j ∈ U \ S, pmiHat j ω' ≤ pmiHat (rep j) ω' + γ +
        (δ (rep j) + δ j + η j + ε (rep j) j)) ∧
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P + ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) ∧
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P +
          ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j)} := by
  refine hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ ?_))
  have hS_meas : ∀ i ∈ S, AEMeasurable (C i) P := fun i hi ↦ hC i (hSU hi)
  have heq1 : ∀ j ∈ U \ S, pmiHat j ω' ≤ pmiHat (rep j) ω' + γ +
      (δ (rep j) + δ j + η j + ε (rep j) j) := fun j hj ↦ by
    rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps, htest⟩
    have hcoupl := taskPMI_le_add_shannonEntropy_sub_directedInfo hQ
      (hC (rep j) (hSU (hrep j hj))) (hC j (Finset.mem_sdiff.mp hj).1)
    linarith [(abs_le.mp hd_i).1, (abs_le.mp hd_j).2, (abs_le.mp h_eta).1, (abs_le.mp h_eps).2]
  have htight : taskPMI Q (chunkSubfamily C U) P ≤
      taskPMI Q (chunkSubfamily C S) P + ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) := by
    have hsum : ∑ j ∈ U \ S, condEntropyRVReal (C j) (chunkSubfamily C S) P ≤
        ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases hω' j hj with ⟨_, _, h_eta, h_eps, htest⟩
      have hiS : rep j ∈ S := hrep j hj
      have hjU : j ∈ U := (Finset.mem_sdiff.mp hj).1
      have hcov : GammaCovers (C (rep j)) (C j) P (γ + η j + ε (rep j) j) := by
        rw [gammaCovers_iff]; linarith [(abs_le.mp h_eta).1, (abs_le.mp h_eps).2]
      exact (condEntropy_le_chunkSubfamily_of_mem hiS hS_meas (hC j hjU)).trans
        (condEntropy_le_of_gammaCovers (hS_meas (rep j) hiS) (hC j hjU) hcov)
    linarith [taskPMI_chunkSubfamily_le_add_sum_condEntropy hSU hQ hC]
  have hle_sum : ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) ≤
      ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j) :=
    Finset.sum_le_sum fun j hj ↦ by
      rcases hω' j hj with ⟨hd_i, hd_j, _, _, _⟩
      linarith [(abs_nonneg _).trans hd_i, (abs_nonneg _).trans hd_j]
  exact ⟨heq1, htight, by linarith⟩

/-- **Uniform-slack corollary for empirical $\gamma$-cover selection**:
under slacks bounded by `δ_bar`, both `2 * δ_bar` and `3 * δ_bar` tolerances hold with probability
$\ge 1 - \alpha$. -/
theorem soundness_empirical_gammaRepresentatives_uniform_slack {Ω_est : Type*}
    [MeasurableSpace Ω_est] [DecidableEq ι] [∀ i, MeasurableSingletonClass (V i)] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Q : Ω → α}
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_est : Measure Ω_est} [IsProbabilityMeasure P_est] {γ α_prob δ_bar : ℝ} {U S : Finset ι}
    {rep : ι → ι} {pmiHat hHat : ι → Ω_est → ℝ} {wHat : ι → ι → Ω_est → ℝ}
    {δ η : ι → ℝ} {ε : ι → ι → ℝ}
    (hSU : S ⊆ U) (hrep : ∀ j ∈ U \ S, rep j ∈ S)
    (hQ : AEMeasurable Q P) (hC : ∀ i ∈ U, AEMeasurable (C i) P)
    (hBar : ∀ j ∈ U \ S,
      δ (rep j) ≤ δ_bar ∧ δ j ≤ δ_bar ∧ η j ≤ δ_bar ∧ ε (rep j) j ≤ δ_bar)
    (hProb : 1 - α_prob ≤ P_est.real
      (empiricalCoverSlackEvent Q C P γ U S rep pmiHat hHat wHat δ η ε)) :
    1 - α_prob ≤ P_est.real (Set.ofPred fun _ : Ω_est ↦
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P + ((U \ S).card : ℝ) * (γ + 2 * δ_bar) ∧
      taskPMI Q (chunkSubfamily C U) P ≤
        taskPMI Q (chunkSubfamily C S) P + ((U \ S).card : ℝ) * (γ + 3 * δ_bar)) := by
  have hInter : 1 - α_prob ≤ P_est.real
      (empiricalCoverSlackEvent Q C P γ U S rep pmiHat hHat wHat δ η ε ∩
        {ω' | (∀ j ∈ U \ S, pmiHat j ω' ≤ pmiHat (rep j) ω' + γ +
            (δ (rep j) + δ j + η j + ε (rep j) j)) ∧
          taskPMI Q (chunkSubfamily C U) P ≤
            taskPMI Q (chunkSubfamily C S) P + ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) ∧
          taskPMI Q (chunkSubfamily C U) P ≤
            taskPMI Q (chunkSubfamily C S) P +
              ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j)}) := by
    exact hProb.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun ω' hω' ↦ by
      have hS_meas : ∀ i ∈ S, AEMeasurable (C i) P := fun i hi ↦ hC i (hSU hi)
      refine ⟨hω', fun j hj ↦ ?_, ?_, ?_⟩
      · rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps, htest⟩
        have hcoupl := taskPMI_le_add_shannonEntropy_sub_directedInfo hQ
          (hC (rep j) (hSU (hrep j hj))) (hC j (Finset.mem_sdiff.mp hj).1)
        linarith [(abs_le.mp hd_i).1, (abs_le.mp hd_j).2, (abs_le.mp h_eta).1, (abs_le.mp h_eps).2]
      · have hsum : ∑ j ∈ U \ S, condEntropyRVReal (C j) (chunkSubfamily C S) P ≤
            ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) := Finset.sum_le_sum fun j hj ↦ by
          rcases hω' j hj with ⟨_, _, h_eta, h_eps, htest⟩
          have hiS : rep j ∈ S := hrep j hj
          have hjU : j ∈ U := (Finset.mem_sdiff.mp hj).1
          exact (condEntropy_le_chunkSubfamily_of_mem hiS hS_meas (hC j hjU)).trans
            (condEntropy_le_of_gammaCovers (hS_meas (rep j) hiS) (hC j hjU)
              ((gammaCovers_iff _ _ _ _).2
                (by linarith [(abs_le.mp h_eta).1, (abs_le.mp h_eps).2])))
        linarith [taskPMI_chunkSubfamily_le_add_sum_condEntropy hSU hQ hC]
      · have hsum : ∑ j ∈ U \ S, condEntropyRVReal (C j) (chunkSubfamily C S) P ≤
            ∑ j ∈ U \ S, (γ + δ (rep j) + δ j + η j + ε (rep j) j) :=
          Finset.sum_le_sum fun j hj ↦ by
            rcases hω' j hj with ⟨hd_i, hd_j, h_eta, h_eps, htest⟩
            have hiS : rep j ∈ S := hrep j hj
            have hjU : j ∈ U := (Finset.mem_sdiff.mp hj).1
            have h1 : 0 ≤ δ (rep j) := (abs_nonneg _).trans hd_i
            have h2 : 0 ≤ δ j := (abs_nonneg _).trans hd_j
            exact (condEntropy_le_chunkSubfamily_of_mem hiS hS_meas (hC j hjU)).trans
              (condEntropy_le_of_gammaCovers (hS_meas (rep j) hiS) (hC j hjU)
                ((gammaCovers_iff _ _ _ _).2
                  (by linarith [(abs_le.mp h_eta).1, (abs_le.mp h_eps).2])))
        linarith [taskPMI_chunkSubfamily_le_add_sum_condEntropy hSU hQ hC]))
  refine hInter.trans (ENNReal.toReal_mono (measure_ne_top P_est _) (measure_mono fun _ hω' ↦ ?_))
  have h2 : ∑ j ∈ U \ S, (γ + η j + ε (rep j) j) ≤ ((U \ S).card : ℝ) * (γ + 2 * δ_bar) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ by linarith [(hBar j hj).2.2.1, (hBar j hj).2.2.2]
  have h3 : ((U \ S).card : ℝ) * (γ + 2 * δ_bar) ≤ ((U \ S).card : ℝ) * (γ + 3 * δ_bar) := by
    by_cases hne : (U \ S).Nonempty
    · rcases hne with ⟨j₀, hj₀⟩
      have hδ_nn : 0 ≤ δ_bar := ((abs_nonneg _).trans (hω'.1 j₀ hj₀).2.1).trans (hBar j₀ hj₀).2.1
      have hcard_nn : 0 ≤ ((U \ S).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  exact ⟨by linarith [hω'.2.2.1], by linarith [hω'.2.2.1]⟩

private lemma xor_synergy_pmi :
    taskPMI (fun ω : Bool × Bool ↦ bne ω.1 ω.2) Prod.snd
      (PMF.uniformFintype (Bool × Bool)).toMeasure = 0 := by
  set P := (PMF.uniformFintype (Bool × Bool)).toMeasure
  let Q : Bool × Bool → Bool := fun ω ↦ bne ω.1 ω.2
  have hQ_meas : AEMeasurable Q P := Measurable.of_discrete.aemeasurable
  have h2_meas : AEMeasurable (Prod.snd : Bool × Bool → Bool) P := measurable_snd.aemeasurable
  have hH2 : shannonEntropyRVReal (Prod.snd : Bool × Bool → Bool) P = Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod Prod.snd (Equiv.prodComm Bool Bool)
      (fun _ ↦ rfl)]
    simp
  let eId : (Bool × Bool) ≃ (Bool × Bool) × Unit :=
    { toFun := fun ω ↦ (ω, ()), invFun := fun p ↦ p.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hHid : shannonEntropyRVReal (id : Bool × Bool → Bool × Bool) P = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod id eId (fun _ ↦ rfl)]
    simp [log_four_eq_two_mul_log_two]
  let eQ2 : (Bool × Bool) ≃ Bool × Bool :=
    { toFun := fun ω ↦ (Q ω, ω.2), invFun := fun q ↦ (bne q.1 q.2, q.2)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl }
  let mQ2 : (Bool × Bool) ≃ᵐ Bool × Bool := ⟨eQ2, Measurable.of_discrete, Measurable.of_discrete⟩
  have hHQ2 : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (Q ω, ω.2)) P = 2 * Real.log 2 := by
    change shannonEntropyRVReal (mQ2 ∘ id) P = 2 * Real.log 2
    rw [shannonEntropyRVReal_comp_equiv mQ2 aemeasurable_id, hHid]
  have hHQ : shannonEntropyRVReal Q P = Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod Q eQ2 (fun _ ↦ rfl)]
    simp
  rw [taskPMI_eq_add_sub_joint hQ_meas h2_meas, hHQ, hH2, hHQ2]; ring

private lemma xor_synergy_cmi :
    condMutualInfoRVReal (fun ω : Bool × Bool ↦ bne ω.1 ω.2) Prod.snd Prod.fst
      (PMF.uniformFintype (Bool × Bool)).toMeasure = Real.log 2 := by
  set P := (PMF.uniformFintype (Bool × Bool)).toMeasure
  let Q : Bool × Bool → Bool := fun ω ↦ bne ω.1 ω.2
  have hQ_meas : AEMeasurable Q P := Measurable.of_discrete.aemeasurable
  have h1_meas : AEMeasurable (Prod.fst : Bool × Bool → Bool) P := measurable_fst.aemeasurable
  have h2_meas : AEMeasurable (Prod.snd : Bool × Bool → Bool) P := measurable_snd.aemeasurable
  have hH1 : shannonEntropyRVReal (Prod.fst : Bool × Bool → Bool) P = Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod Prod.fst (Equiv.refl (Bool × Bool))
      (fun _ ↦ rfl)]
    simp
  let eId : (Bool × Bool) ≃ (Bool × Bool) × Unit :=
    { toFun := fun ω ↦ (ω, ()), invFun := fun p ↦ p.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hHid : shannonEntropyRVReal (id : Bool × Bool → Bool × Bool) P = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod id eId (fun _ ↦ rfl)]
    simp [log_four_eq_two_mul_log_two]
  let eQ1 : (Bool × Bool) ≃ Bool × Bool :=
    { toFun := fun ω ↦ (Q ω, ω.1), invFun := fun q ↦ (q.2, bne q.2 q.1)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl }
  let mQ1 : (Bool × Bool) ≃ᵐ Bool × Bool := ⟨eQ1, Measurable.of_discrete, Measurable.of_discrete⟩
  have hHQ1 : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (Q ω, ω.1)) P = 2 * Real.log 2 := by
    change shannonEntropyRVReal (mQ1 ∘ id) P = 2 * Real.log 2
    rw [shannonEntropyRVReal_comp_equiv mQ1 aemeasurable_id, hHid]
  have hHQ : shannonEntropyRVReal Q P = Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod Q eQ1 (fun _ ↦ rfl)]
    simp
  have hPMI1 : taskPMI Q Prod.fst P = 0 := by
    rw [taskPMI_eq_add_sub_joint hQ_meas h1_meas, hHQ, hH1, hHQ1]; ring
  have hHQid : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (Q ω, id ω)) P = 2 * Real.log 2 := by
    have hce0 : condEntropyRVReal Q (id : Bool × Bool → Bool × Bool) P = 0 :=
      condEntropyRVReal_comp_self (g := fun ω : Bool × Bool ↦ bne ω.1 ω.2)
        Measurable.of_discrete aemeasurable_id
    linarith [shannonEntropyRVReal_prod_eq_right hQ_meas aemeasurable_id, hHid, hce0]
  have hPMI12 : taskPMI Q id P = Real.log 2 := by
    rw [taskPMI_eq_add_sub_joint hQ_meas aemeasurable_id, hHQ, hHid, hHQid]; ring
  have hchain := taskPMI_prod_right_eq_add_condMutualInfo hQ_meas h1_meas h2_meas
  change taskPMI Q id P = taskPMI Q Prod.fst P + condMutualInfoRVReal Q Prod.snd Prod.fst P
    at hchain
  linarith

/-- **Synergy counterexample to Appendix A.4's intermediate step (`main.tex` L621)**:
under uniform `Bool × Bool` with `Q (b₁, b₂) = bne b₁ b₂`, `C₁ = Prod.fst`, and `C₂ = Prod.snd`,
$\mathrm{PMI}^\star(Q; C_2) = 0 < \log 2 = I^\star(Q; C_2 \mid C_1)$. -/
theorem exists_counterexample_condMutualInfo_le_taskPMI :
    let P := (PMF.uniformFintype (Bool × Bool)).toMeasure
    let Q : Bool × Bool → Bool := fun ω ↦ bne ω.1 ω.2
    taskPMI Q Prod.snd P = 0 ∧
      condMutualInfoRVReal Q Prod.snd Prod.fst P = Real.log 2 ∧
      taskPMI Q Prod.snd P < condMutualInfoRVReal Q Prod.snd Prod.fst P := by
  refine ⟨xor_synergy_pmi, xor_synergy_cmi, ?_⟩
  rw [xor_synergy_pmi, xor_synergy_cmi]
  exact Real.log_pos one_lt_two

end RepresentativeSoundness

/-! ### 3. Section 3.5 & Appendix A.5: Diversity Margin Among Representatives (Proposition 3.2) -/

section DiversityMargin

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Predicate asserting that no representative in `S` $\gamma$-covers any distinct element of `S`
(`main.tex` L299). -/
def IsPairwiseGammaUncovered {T : ι → ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ GammaCovers (C i) (C j) P γ

/-- Definitional formula for `IsPairwiseGammaUncovered`. -/
theorem isPairwiseGammaUncovered_def {T : ι → ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (S : Finset ι) :
    IsPairwiseGammaUncovered C P γ S =
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ GammaCovers (C i) (C j) P γ) := by rfl

/-- Equivalence characterizing `IsPairwiseGammaUncovered`. -/
@[grind =] theorem isPairwiseGammaUncovered_iff {T : ι → ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]
    (C : (i : ι) → Ω → (Fin (T i) → V i)) (P : Measure Ω) (γ : ℝ) (S : Finset ι) :
    IsPairwiseGammaUncovered C P γ S ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ GammaCovers (C i) (C j) P γ := by rfl

/-- **Proposition 3.2 (`prop:diversity`, directed-information residual form, `main.tex` L305)**:
for distinct `i, j ∈ S` in a pairwise $\gamma$-uncovered set `S`,
$\min\{H^\star(C_i) - \mathrm{DI}_{j \to i},\; H^\star(C_j) - \mathrm{DI}_{i \to j}\} > \gamma$. -/
theorem diversity_margin_directedInfo_pair {T : ι → ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {P : Measure Ω} {γ : ℝ} {S : Finset ι}
    (hS : IsPairwiseGammaUncovered C P γ S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    γ < min (shannonEntropyRVReal (C i) P - directedInfo (C j) (C i) P)
      (shannonEntropyRVReal (C j) P - directedInfo (C i) (C j) P) := by
  have h1 := mt (gammaCovers_iff (C i) (C j) P γ).2 (hS i hi j hj hij)
  have h2 := mt (gammaCovers_iff (C j) (C i) P γ).2 (hS j hj i hi hij.symm)
  exact lt_min (by linarith) (by linarith)

/-- **Proposition 3.2 (`prop:diversity`, `Finset.inf'` form over `S.offDiag`, `main.tex` L305)**. -/
theorem diversity_margin_directedInfo_offDiag {T : ι → ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)]
    {C : (i : ι) → Ω → (Fin (T i) → V i)} {P : Measure Ω} {γ : ℝ} {S : Finset ι}
    (hS : IsPairwiseGammaUncovered C P γ S) (hne : S.offDiag.Nonempty) :
    γ < S.offDiag.inf' hne fun p ↦
      min (shannonEntropyRVReal (C p.1) P - directedInfo (C p.2) (C p.1) P)
        (shannonEntropyRVReal (C p.2) P - directedInfo (C p.1) (C p.2) P) := by
  refine (Finset.lt_inf'_iff hne).2 fun p hp ↦ ?_
  rcases Finset.mem_offDiag.1 hp with ⟨hi, hj, hij⟩
  exact diversity_margin_directedInfo_pair hS hi hj hij

/-- **Causal conditional-entropy diversity margin** (via `massey_causal_decomposition`):
for equal-length chunks, $H^\star(C_j \mid C_i) + \mathrm{DI}^{\mathrm{strict}}_{j \to i} > \gamma$.
-/
theorem diversity_margin_condEntropy_add_strictDirectedInfo {T : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)]
    {C : (i : ι) → Ω → (Fin T → V i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {S : Finset ι} (hS : IsPairwiseGammaUncovered C P γ S)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hCi : AEMeasurable (C i) P) (hCj : AEMeasurable (C j) P) :
    γ < condEntropyRVReal (C j) (C i) P + strictDirectedInfo (C j) (C i) P := by
  have hnot := mt (gammaCovers_iff (C i) (C j) P γ).2 (hS i hi j hj hij)
  linarith [massey_causal_decomposition hCi hCj, taskPMI_eq_right_sub_condEntropy hCi hCj]

/-- **Conditional-entropy diversity margin under vanishing reverse strictly causal feedback**. -/
theorem diversity_margin_condEntropy_of_strictDirectedInfo_eq_zero {T : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)]
    {C : (i : ι) → Ω → (Fin T → V i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {S : Finset ι} (hS : IsPairwiseGammaUncovered C P γ S)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hCi : AEMeasurable (C i) P) (hCj : AEMeasurable (C j) P)
    (h0ij : strictDirectedInfo (C i) (C j) P = 0)
    (h0ji : strictDirectedInfo (C j) (C i) P = 0) :
    γ < min (condEntropyRVReal (C i) (C j) P) (condEntropyRVReal (C j) (C i) P) := by
  have h1 := diversity_margin_condEntropy_add_strictDirectedInfo hS hj hi hij.symm hCj hCi
  have h2 := diversity_margin_condEntropy_add_strictDirectedInfo hS hi hj hij hCi hCj
  rw [h0ij, add_zero] at h1; rw [h0ji, add_zero] at h2
  exact lt_min h1 h2

/-- **Single-token conditional-entropy diversity margin (`T = 1`)**:
for 1-token chunks, $\min\{H^\star(C_i \mid C_j), H^\star(C_j \mid C_i)\} > \gamma$ holds
unconditionally. -/
theorem diversity_margin_condEntropy_single_token {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)]
    {C : (i : ι) → Ω → (Fin 1 → V i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {S : Finset ι} (hS : IsPairwiseGammaUncovered C P γ S)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hCi : AEMeasurable (C i) P) (hCj : AEMeasurable (C j) P) :
    γ < min (condEntropyRVReal (C i) (C j) P) (condEntropyRVReal (C j) (C i) P) := by
  have hpair := diversity_margin_directedInfo_pair hS hi hj hij
  rw [directedInfo_one hCj hCi, taskPMI_eq_right_sub_condEntropy hCj hCi, sub_sub_cancel,
    directedInfo_one hCi hCj, taskPMI_eq_right_sub_condEntropy hCi hCj, sub_sub_cancel] at hpair
  exact hpair

private lemma directedInfo_swappedPair (σ : Bool × Bool ≃ Bool × Bool) :
    directedInfo (fun ω : Bool × Bool ↦ ![(σ ω).1, (σ ω).2])
      (fun ω : Bool × Bool ↦ ![(σ ω).2, (σ ω).1])
      (PMF.uniformFintype (Bool × Bool)).toMeasure = Real.log 2 := by
  set P := (PMF.uniformFintype (Bool × Bool)).toMeasure
  let A : Bool × Bool → (Fin 2 → Bool) := fun ω ↦ ![(σ ω).1, (σ ω).2]
  let B : Bool × Bool → (Fin 2 → Bool) := fun ω ↦ ![(σ ω).2, (σ ω).1]
  have hA : AEMeasurable A P := Measurable.of_discrete.aemeasurable
  have hB : AEMeasurable B P := Measurable.of_discrete.aemeasurable
  let eA : Bool × Bool ≃ (Fin 2 → Bool) × Unit :=
    { toFun := fun ω ↦ (A ω, ()), invFun := fun ⟨f, _⟩ ↦ σ.symm (f 0, f 1)
      left_inv := fun ω ↦ by simp [A]
      right_inv := fun ⟨f, ⟨⟩⟩ ↦ by ext t; fin_cases t <;> simp [A] }
  have hHA : shannonEntropyRVReal A P = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod A eA fun _ ↦ rfl]
    simp [log_four_eq_two_mul_log_two]
  have hHB : shannonEntropyRVReal B P = 2 * Real.log 2 := by
    let eSwap : (Fin 2 → Bool) ≃ᵐ (Fin 2 → Bool) :=
      ⟨{ toFun := fun f ↦ ![f 1, f 0], invFun := fun f ↦ ![f 1, f 0]
         left_inv := fun f ↦ by ext t; fin_cases t <;> rfl
         right_inv := fun f ↦ by ext t; fin_cases t <;> rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : B = eSwap ∘ A := by funext ω; ext t; fin_cases t <;> rfl
    rw [hcomp, shannonEntropyRVReal_comp_equiv eSwap hA, hHA]
  have hCEBA : condEntropyRVReal B A P = 0 := by
    have hcomp : B = (fun f : Fin 2 → Bool ↦ ![f 1, f 0]) ∘ A := by
      funext ω; ext t; fin_cases t <;> rfl
    rw [hcomp]; exact condEntropyRVReal_comp_self Measurable.of_discrete hA
  have hPMI : taskPMI A B P = 2 * Real.log 2 := by
    rw [taskPMI_eq_right_sub_condEntropy hA hB, hHB, hCEBA, sub_zero]
  have hs0 : condMutualInfoRVReal (tokenStrictlyCausalPrefix B (0 : Fin 2).val) (tokenAt A 0)
      (tokenStrictPrefix A 0) P = 0 := by
    have hpB0 : AEMeasurable (tokenStrictlyCausalPrefix B (0 : Fin 2).val) P :=
      Measurable.of_discrete.aemeasurable
    have htA0 : AEMeasurable (tokenAt A 0) P := Measurable.of_discrete.aemeasurable
    have hsA0 : AEMeasurable (tokenStrictPrefix A 0) P := Measurable.of_discrete.aemeasurable
    rw [condMutualInfoRVReal_eq_cond_sub hpB0 htA0 hsA0]
    have hconst : tokenStrictlyCausalPrefix B (0 : Fin 2).val =
        fun _ : Bool × Bool ↦
          (fun s : {s : Fin 2 // s.val < 0} ↦ False.elim (Nat.not_lt_zero _ s.2)) := by
      ext ω s; exact False.elim (Nat.not_lt_zero _ s.2)
    rw [hconst, condEntropyRVReal_const_left _ hsA0,
      condEntropyRVReal_const_left _ (htA0.prodMk hsA0), sub_self]
  have hs1 : condMutualInfoRVReal (tokenStrictlyCausalPrefix B (1 : Fin 2).val) (tokenAt A 1)
      (tokenStrictPrefix A 1) P = Real.log 2 := by
    have hpB1 : AEMeasurable (tokenStrictlyCausalPrefix B (1 : Fin 2).val) P :=
      Measurable.of_discrete.aemeasurable
    have htA1 : AEMeasurable (tokenAt A 1) P := Measurable.of_discrete.aemeasurable
    have hsA1 : AEMeasurable (tokenStrictPrefix A 1) P := Measurable.of_discrete.aemeasurable
    rw [condMutualInfoRVReal_comm hpB1 htA1 hsA1, condMutualInfoRVReal_eq_cond_sub htA1 hpB1 hsA1]
    have hpi : shannonEntropyRVReal A P =
        condEntropyRVReal (tokenAt A 0) (tokenStrictPrefix A 0) P +
          condEntropyRVReal (tokenAt A 1) (tokenStrictPrefix A 1) P := by
      have h0 : shannonEntropyRVReal (fun ω (t : Fin 2) ↦ A ω t) P =
          ∑ t : Fin 2, condEntropyRVReal (fun ω ↦ A ω t)
            (fun ω (j : Fin t.val) ↦ A ω ⟨j.val, j.isLt.trans t.isLt⟩) P :=
        shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
      rw [Fin.sum_univ_two] at h0
      exact h0
    have hA0 : condEntropyRVReal (tokenAt A 0) (tokenStrictPrefix A 0) P = Real.log 2 := by
      have hconst0 : tokenStrictPrefix A 0 = fun _ : Bool × Bool ↦ (default : Fin 0 → Bool) := by
        ext ω s; exact Fin.elim0 s
      rw [hconst0, condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable,
        shannonEntropyRVReal_uniform_of_equiv_prod (tokenAt A 0) σ (fun _ ↦ rfl)]
      simp
    have hvanish : condEntropyRVReal (tokenAt A 1)
        (fun ω ↦ (tokenStrictlyCausalPrefix B (1 : Fin 2).val ω, tokenStrictPrefix A 1 ω)) P =
        0 := by
      have hdet : tokenAt A 1 =
          (fun p : ({s : Fin 2 // s.val < 1} → Bool) × (Fin 1 → Bool) ↦ p.1 ⟨0, by decide⟩) ∘
            (fun ω ↦ (tokenStrictlyCausalPrefix B (1 : Fin 2).val ω, tokenStrictPrefix A 1 ω)) :=
        rfl
      rw [hdet]; exact condEntropyRVReal_comp_self Measurable.of_discrete (hpB1.prodMk hsA1)
    linarith
  have hsDI : strictDirectedInfo B A P = Real.log 2 := by
    rw [strictDirectedInfo_def, Fin.sum_univ_two, hs0, hs1, zero_add]
  linarith [massey_causal_decomposition hA hB]

/-- **Counterexample to Proposition 3.2's unconditional conditional-entropy display
(`main.tex` L301 & Appendix A.5 L627; see `Papers/arxiv_2510_00079/README.md`,
`## Formalization Notes`)**:
for $C_0(b_0, b_1) = (b_0, b_1)$ and $C_1(b_0, b_1) = (b_1, b_0)$ under uniform `Bool × Bool` with
$\gamma = \frac{1}{2}\log 2 > 0$, Algorithm 1 returns `Finset.univ` (`IsPairwiseGammaUncovered`),
$H(C_j) - \mathrm{DI}_{i \to j} = \log 2 > \gamma$, yet $H(C_0 \mid C_1) = H(C_1 \mid C_0) = 0$. -/
theorem exists_counterexample_diversity_condEntropy_swappedBits :
    let P := (PMF.uniformFintype (Bool × Bool)).toMeasure
    let C : Fin 2 → (Bool × Bool) → (Fin 2 → Bool) :=
      fun i ω ↦ if i = 0 then ![ω.1, ω.2] else ![ω.2, ω.1]
    let γ := Real.log 2 / 2
    0 < γ ∧
      greedyUnconstrainedGammaCover C P γ = Finset.univ ∧
      IsPairwiseGammaUncovered C P γ Finset.univ ∧
      γ < min (shannonEntropyRVReal (C 0) P - directedInfo (C 1) (C 0) P)
        (shannonEntropyRVReal (C 1) P - directedInfo (C 0) (C 1) P) ∧
      condEntropyRVReal (C 0) (C 1) P = 0 ∧
      condEntropyRVReal (C 1) (C 0) P = 0 ∧
      min (condEntropyRVReal (C 0) (C 1) P) (condEntropyRVReal (C 1) (C 0) P) < γ := by
  intro P C γ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_def : γ = Real.log 2 / 2 := rfl
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  have hC_meas : ∀ i : Fin 2, AEMeasurable (C i) P := fun _ ↦ Measurable.of_discrete.aemeasurable
  let e0 : Bool × Bool ≃ (Fin 2 → Bool) × Unit :=
    { toFun := fun ω ↦ (![ω.1, ω.2], ()), invFun := fun ⟨f, _⟩ ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨f, ⟨⟩⟩ ↦ by ext t; fin_cases t <;> rfl }
  let e1 : Bool × Bool ≃ (Fin 2 → Bool) × Unit :=
    { toFun := fun ω ↦ (![ω.2, ω.1], ()), invFun := fun ⟨f, _⟩ ↦ (f 1, f 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨f, ⟨⟩⟩ ↦ by ext t; fin_cases t <;> rfl }
  have hH0 : shannonEntropyRVReal (C 0) P = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod (C 0) e0 fun _ ↦ rfl]
    simp [log_four_eq_two_mul_log_two]
  have hH1 : shannonEntropyRVReal (C 1) P = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_uniform_of_equiv_prod (C 1) e1 fun _ ↦ rfl]
    simp [log_four_eq_two_mul_log_two]
  have hDI01 : directedInfo (C 0) (C 1) P = Real.log 2 :=
    directedInfo_swappedPair (Equiv.refl (Bool × Bool))
  have hDI10 : directedInfo (C 1) (C 0) P = Real.log 2 :=
    directedInfo_swappedPair (Equiv.prodComm Bool Bool)
  have huncov : IsPairwiseGammaUncovered C P γ Finset.univ := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
    · exact False.elim (hij rfl)
    · rw [gammaCovers_iff, hH1, hDI01, hγ_def]; linarith
    · rw [gammaCovers_iff, hH0, hDI10, hγ_def]; linarith
    · exact False.elim (hij rfl)
  have hcov_sing : ∀ i : Fin 2, gammaCovSet C P γ i = {i} := fun i ↦ by
    ext j; rw [mem_gammaCovSet_iff, Finset.mem_singleton]
    by_cases hij : j = i
    · subst hij; simpa using gammaCovers_self hγ_pos.le (hC_meas j)
    · exact ⟨fun h ↦ False.elim (huncov i (Finset.mem_univ i) j (Finset.mem_univ j)
        (Ne.symm hij) h), fun h ↦ False.elim (hij h)⟩
  have hgreedy : greedyUnconstrainedGammaCover C P γ = Finset.univ := by
    have hcov := (greedyUnconstrainedGammaCover_covers_and_card_le_one_add_log hγ_pos.le hC_meas
      (SStar := Finset.univ)
      (by rw [biUnion_univ_gammaCovSet_eq_univ hγ_pos.le hC_meas])).1
    have hself : (greedyUnconstrainedGammaCover C P γ).biUnion (gammaCovSet C P γ) =
        greedyUnconstrainedGammaCover C P γ := by ext j; simp [hcov_sing]
    rwa [hself] at hcov
  have hCE01 : condEntropyRVReal (C 0) (C 1) P = 0 := by
    have hcomp : C 0 = (fun f : Fin 2 → Bool ↦ ![f 1, f 0]) ∘ C 1 := by
      funext ω; ext t; fin_cases t <;> rfl
    rw [hcomp]; exact condEntropyRVReal_comp_self Measurable.of_discrete (hC_meas 1)
  have hCE10 : condEntropyRVReal (C 1) (C 0) P = 0 := by
    have hcomp : C 1 = (fun f : Fin 2 → Bool ↦ ![f 1, f 0]) ∘ C 0 := by
      funext ω; ext t; fin_cases t <;> rfl
    rw [hcomp]; exact condEntropyRVReal_comp_self Measurable.of_discrete (hC_meas 0)
  exact ⟨hγ_pos, hgreedy, huncov,
    diversity_margin_directedInfo_pair huncov (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide),
    hCE01, hCE10, by rw [hCE01, hCE10, min_self]; exact hγ_pos⟩

end DiversityMargin

end Papers.arxiv_2510_00079
