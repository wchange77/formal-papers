module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.AmbiguityAndDecisions
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Necessary Abstention and Change-of-Measure Information Lower Bound

Formalization of Theorem 2 (`\label{thm:abstention}`, Appendix A.4 `\label{app:proof4}`) and the
change-of-measure expected sample complexity lower bound in
Section 6 of Ahadi and Paynabar, *Certifying Distributionally Robust
Decisions from Projection Observations* (`arXiv:2610.34493v1`,
<https://arxiv.org/abs/2610.34493v1>):

1. **Binary relative entropy monotonicity and event contraction**:
   `binaryKL_anti_left_mono_right` and `binaryKL_le_klDiv_of_bounds`.
2. **General necessary abstention under indistinguishable output laws**:
   `theorem_two_necessary_abstention_of_map_eq` and `theorem_two_necessary_abstention_of_eq`.
3. **Adaptive sequential query protocols and Theorem 2**:
   `SequentialProtocol`, `AdaptiveProtocol`, `AdaptiveProtocol.trajMeasure`,
   `SequentialProtocol.trajMeasure_eq_of_queryLaw_eq`, and `theorem_two_necessary_abstention`.
4. **Adaptive transcript KL chain rule and information lower bound**:
   `AdaptiveProtocol.queryCount`, `AdaptiveProtocol.totalSamples`, `klDiv_trajMeasure_eq`,
   `klDiv_trajMeasure_le_mul_sup`, `information_lower_bound`,
   `toReal_information_lower_bound`, and `toReal_information_lower_bound_gaussian`.
5. **Closed-form Gaussian query KL divergence**:
   `klDiv_queryLaw_ne_top`, `toReal_klDiv_queryLaw`, and `klDiv_queryLaw`.

## Main declarations

- `Papers.arxiv_2610_34493.binaryKL_anti_left_mono_right`,
  `Papers.arxiv_2610_34493.binaryKL_le_klDiv_of_bounds`.
- `Papers.arxiv_2610_34493.theorem_two_necessary_abstention_of_map_eq`,
  `Papers.arxiv_2610_34493.theorem_two_necessary_abstention_of_eq`.
- `Papers.arxiv_2610_34493.SequentialProtocol`, `Papers.arxiv_2610_34493.AdaptiveProtocol`,
  `Papers.arxiv_2610_34493.AdaptiveProtocol.trajMeasure`,
  `Papers.arxiv_2610_34493.theorem_two_necessary_abstention`.
- `Papers.arxiv_2610_34493.AdaptiveProtocol.queryCount`,
  `Papers.arxiv_2610_34493.AdaptiveProtocol.totalSamples`,
  `Papers.arxiv_2610_34493.klDiv_trajMeasure_eq`,
  `Papers.arxiv_2610_34493.information_lower_bound`,
  `Papers.arxiv_2610_34493.toReal_information_lower_bound`,
  `Papers.arxiv_2610_34493.toReal_information_lower_bound_gaussian`.
- `Papers.arxiv_2610_34493.klDiv_queryLaw_ne_top`,
  `Papers.arxiv_2610_34493.toReal_klDiv_queryLaw`,
  `Papers.arxiv_2610_34493.klDiv_queryLaw`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 3 (`\label{eq:observation}`, lines 106–116): `SequentialProtocol`, `AdaptiveProtocol`,
  `AdaptiveProtocol.prefixMeasure`, `AdaptiveProtocol.trajMeasure`.
- Section 6 (`\label{thm:abstention}`, lines 386–396) and Appendix A.4 (`\label{app:proof4}`,
  lines 841–852): `theorem_two_necessary_abstention_of_map_eq`,
  `theorem_two_necessary_abstention`.
- Section 6 (`\label{eq:information-lower}`, lines 527–545): `binaryKL_le_klDiv_of_bounds`,
  `klDiv_trajMeasure_eq`, `information_lower_bound`, `toReal_information_lower_bound`,
  `toReal_information_lower_bound_gaussian`, `toReal_klDiv_queryLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Binary Relative Entropy Monotonicity and Event Contraction -/

section BinaryKLMonotonicity

private lemma bernoulliMeasure_bind_kernel_eq {p a b : unitInterval} :
    (bernoulliMeasure true false p).bind
      (fun x : Bool ↦ if x then bernoulliMeasure true false a else bernoulliMeasure true false b) =
      bernoulliMeasure true false
        ⟨(p : ℝ) * a + (1 - (p : ℝ)) * b, by
          constructor
          · exact add_nonneg (mul_nonneg p.2.1 a.2.1)
              (mul_nonneg (sub_nonneg.mpr p.2.2) b.2.1)
          · nlinarith [p.2.1, p.2.2, a.2.2, b.2.2]⟩ := by
  let r : unitInterval :=
    ⟨(p : ℝ) * a + (1 - (p : ℝ)) * b, by
      constructor
      · exact add_nonneg (mul_nonneg p.2.1 a.2.1)
          (mul_nonneg (sub_nonneg.mpr p.2.2) b.2.1)
      · nlinarith [p.2.1, p.2.2, a.2.2, b.2.2]⟩
  let κ : Kernel Bool Bool :=
    { toFun := fun x ↦ if x then bernoulliMeasure true false a else bernoulliMeasure true false b
      measurable' := Measurable.of_discrete }
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ]; split_ifs <;> infer_instance⟩
  have hprobL : IsProbabilityMeasure ((bernoulliMeasure true false p).bind κ) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
  refine Measure.ext_of_singleton fun x ↦ ?_
  have htrue : ((bernoulliMeasure true false p).bind κ) {true} =
      bernoulliMeasure true false r {true} := by
    rw [Measure.bind_apply (measurableSet_singleton true) κ.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    have hκT : κ true {true} = (unitInterval.toNNReal a : ℝ≥0∞) := by
      simp [κ, bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) a
        (measurableSet_singleton true) rfl (by simp)]
    have hκF : κ false {true} = (unitInterval.toNNReal b : ℝ≥0∞) := by
      simp [κ, bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) b
        (measurableSet_singleton true) rfl (by simp)]
    have hpT : bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
      bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p
        (measurableSet_singleton true) rfl (by simp)
    have hpF : bernoulliMeasure true false p {false} =
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
      bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p
        (measurableSet_singleton false) (by simp) rfl
    have hrT : bernoulliMeasure true false r {true} = (unitInterval.toNNReal r : ℝ≥0∞) :=
      bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) r
        (measurableSet_singleton true) rfl (by simp)
    rw [hκT, hκF, hpT, hpF, hrT, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ENNReal.coe_inj]
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, r]
    ring
  cases x
  · change ((bernoulliMeasure true false p).bind κ) {false} =
      bernoulliMeasure true false r {false}
    have hsumL := prob_compl_eq_one_sub (μ := (bernoulliMeasure true false p).bind κ)
      (measurableSet_singleton true)
    have hsumR := prob_compl_eq_one_sub (μ := bernoulliMeasure true false r)
      (measurableSet_singleton true)
    have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [← hcompl, hsumL, hsumR, htrue]
  · exact htrue

/-- Monotonicity of `InformationTheory.binaryKL` toward the diagonal on the upper triangle
`q ≤ q' ≤ p' ≤ p`: shrinking `p` down to `p'` and raising `q` up to `q'` while maintaining
`q' ≤ p'` can only decrease binary relative entropy. -/
theorem binaryKL_anti_left_mono_right {p p' q q' : unitInterval}
    (hq : q ≤ q') (hqp' : q' ≤ p') (hp : p' ≤ p) :
    binaryKL p' q' ≤ binaryKL p q := by
  rcases eq_or_lt_of_le (hq.trans (hqp'.trans hp)) with hpq | hpq
  · have hq'q : q' = q := le_antisymm (hqp'.trans (hp.trans hpq.symm.le)) hq
    have hp'q : p' = q := le_antisymm (hp.trans hpq.symm.le) (hq.trans hqp')
    rw [hq'q, hp'q, binaryKL_self]
    exact zero_le
  · have hden : 0 < (p : ℝ) - (q : ℝ) := sub_pos.mpr hpq
    let b : ℝ := ((p : ℝ) * q' - (q : ℝ) * p') / ((p : ℝ) - q)
    let a : ℝ := b + ((p' : ℝ) - q') / ((p : ℝ) - q)
    have hb0 : 0 ≤ b := by
      refine div_nonneg ?_ hden.le
      nlinarith [q.2.1, p.2.1, (show (q : ℝ) ≤ q' from hq), (show (p' : ℝ) ≤ p from hp)]
    have hba : b ≤ a := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hqp') hden.le)
    have ha1 : a ≤ 1 := by
      rw [← sub_nonneg]
      have h1a : 1 - a =
          ((1 - (p' : ℝ)) * (1 - (q : ℝ)) - (1 - (p : ℝ)) * (1 - (q' : ℝ))) /
            ((p : ℝ) - q) := by
        dsimp [a, b]
        field_simp [hden.ne']
        ring
      rw [h1a]
      refine div_nonneg ?_ hden.le
      nlinarith [p.2.2, q'.2.2, (show (q : ℝ) ≤ q' from hq), (show (p' : ℝ) ≤ p from hp)]
    let au : unitInterval := ⟨a, ⟨hb0.trans hba, ha1⟩⟩
    let bu : unitInterval := ⟨b, ⟨hb0, hba.trans ha1⟩⟩
    let κ : Kernel Bool Bool :=
      { toFun := fun x ↦
          if x then bernoulliMeasure true false au else bernoulliMeasure true false bu
        measurable' := Measurable.of_discrete }
    have hκ : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ]; split_ifs <;> infer_instance⟩
    have hp_eq : (bernoulliMeasure true false p).bind κ = bernoulliMeasure true false p' := by
      change (bernoulliMeasure true false p).bind
          (fun x : Bool ↦
            if x then bernoulliMeasure true false au else bernoulliMeasure true false bu) =
        bernoulliMeasure true false p'
      rw [bernoulliMeasure_bind_kernel_eq]
      congr 1
      ext
      change (p : ℝ) * a + (1 - (p : ℝ)) * b = p'
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    have hq_eq : (bernoulliMeasure true false q).bind κ = bernoulliMeasure true false q' := by
      change (bernoulliMeasure true false q).bind
          (fun x : Bool ↦
            if x then bernoulliMeasure true false au else bernoulliMeasure true false bu) =
        bernoulliMeasure true false q'
      rw [bernoulliMeasure_bind_kernel_eq]
      congr 1
      ext
      change (q : ℝ) * a + (1 - (q : ℝ)) * b = q'
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    rw [binaryKL_def, binaryKL_def, ← hp_eq, ← hq_eq,
      ← Measure.snd_compProd (bernoulliMeasure true false p) κ,
      ← Measure.snd_compProd (bernoulliMeasure true false q) κ]
    refine (klDiv_map_le _ _ measurable_snd).trans ?_
    rw [TauCeti.klDiv_compProd_eq_add_lintegral]
    simp

/-- Event data-processing lower bound: if `P₀` and `P₁` are probability measures and `E` is a
measurable event with `1 - δ ≤ P₀.real E` and `P₁.real E ≤ δ` for `0 ≤ δ ≤ 1 - δ`, then
`binaryKL (1 - δ) δ ≤ klDiv P₀ P₁`. -/
theorem binaryKL_le_klDiv_of_bounds {α : Type*} [MeasurableSpace α]
    (P₀ P₁ : Measure α) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {E : Set α} (hE : MeasurableSet E) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - δ)
    (h₀ : 1 - δ ≤ P₀.real E) (h₁ : P₁.real E ≤ δ) :
    binaryKL ⟨1 - δ, by constructor <;> linarith⟩ ⟨δ, by constructor <;> linarith⟩ ≤
      klDiv P₀ P₁ := by
  refine (binaryKL_anti_left_mono_right ?_ ?_ ?_).trans
    (binaryKL_measureReal_le_klDiv P₀ P₁ hE)
  · exact h₁
  · exact hδ₁
  · exact h₀

end BinaryKLMonotonicity

/-! ### 2. Theorem 2: Necessary Abstention Under Indistinguishable Laws -/

section NecessaryAbstention

/-- **Theorem 2 (general output-law form, Appendix A.4
`\label{app:proof4}`)**: if two models `θ₀, θ₁ ∈ Θ` induce identical output distributions under
`rule` and have disjoint sets of optimal decisions, then any `δ`-correct decision rule must
abstain (`rule ω = none`) with probability at least `1 - 2 * δ` under both `θ₀` and `θ₁`. -/
theorem theorem_two_necessary_abstention_of_map_eq {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hprob₀ : IsProbabilityMeasure (P θ₀)) (hprob₁ : IsProbabilityMeasure (P θ₁))
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω → Option X} (hrule : Measurable[_, ⊤] rule) {δ : ℝ}
    (hmap : @Measure.map Ω (Option X) _ ⊤ rule (P θ₀) =
      @Measure.map Ω (Option X) _ ⊤ rule (P θ₁))
    (hdisj : Disjoint (optimalDecisions c φX θ₀) (optimalDecisions c φX θ₁))
    (hcorr : IsDeltaCorrect P Θ c φX rule δ) :
    1 - 2 * δ ≤ (P θ₀).real {ω | rule ω = none} ∧
      1 - 2 * δ ≤ (P θ₁).real {ω | rule ω = none} := by
  let mOpt : MeasurableSpace (Option X) := ⊤
  have hprob_map₀ : IsProbabilityMeasure ((P θ₀).map rule) :=
    (Measure.isProbabilityMeasure_map_iff hrule.aemeasurable).mpr hprob₀
  let A₀ : Set (Option X) := {o | ∃ x, o = some x ∧ x ∉ optimalDecisions c φX θ₀}
  let A₁ : Set (Option X) := {o | ∃ x, o = some x ∧ x ∉ optimalDecisions c φX θ₁}
  let B : Set (Option X) := {o | o ≠ none}
  have hsub : B ⊆ A₀ ∪ A₁ := by
    rintro (_ | x) hx
    · exact absurd rfl hx
    · by_cases hx₀ : x ∈ optimalDecisions c φX θ₀
      · right
        exact ⟨x, rfl, Set.disjoint_left.mp hdisj hx₀⟩
      · left
        exact ⟨x, rfl, hx₀⟩
  have hA₀_le : ((P θ₀).map rule).real A₀ ≤ δ := by
    simp only [Measure.real, Measure.map_apply hrule trivial]
    exact (isDeltaCorrect_iff P Θ c φX rule δ).mp hcorr θ₀ hθ₀
  have hA₁_le : ((P θ₀).map rule).real A₁ ≤ δ := by
    rw [hmap]
    simp only [Measure.real, Measure.map_apply hrule trivial]
    exact (isDeltaCorrect_iff P Θ c φX rule δ).mp hcorr θ₁ hθ₁
  have hB_le : ((P θ₀).map rule).real B ≤ 2 * δ := by
    calc ((P θ₀).map rule).real B
        ≤ ((P θ₀).map rule).real (A₀ ∪ A₁) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ((P θ₀).map rule).real A₀ + ((P θ₀).map rule).real A₁ :=
          measureReal_union_le A₀ A₁
      _ ≤ δ + δ := add_le_add hA₀_le hA₁_le
      _ = 2 * δ := by ring
  have habst (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
      (hprob : IsProbabilityMeasure (P θ))
      (hmapθ : (P θ).map rule = (P θ₀).map rule) :
      1 - 2 * δ ≤ (P θ).real {ω | rule ω = none} := by
    have hcompl : {ω | rule ω = none} = (rule ⁻¹' B)ᶜ := by
      ext ω
      simp [B]
    have hmeasB : MeasurableSet (rule ⁻¹' B) := hrule trivial
    rw [hcompl, probReal_compl_eq_one_sub hmeasB]
    have hreal : (P θ).real (rule ⁻¹' B) = ((P θ₀).map rule).real B := by
      rw [← hmapθ]
      simp only [Measure.real, Measure.map_apply hrule trivial]
    rw [hreal]
    linarith
  exact ⟨habst θ₀ hprob₀ rfl, habst θ₁ hprob₁ hmap.symm⟩

/-- Corollary of `theorem_two_necessary_abstention_of_map_eq` when `P θ₀ = P θ₁`. -/
theorem theorem_two_necessary_abstention_of_eq {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hprob₀ : IsProbabilityMeasure (P θ₀)) (hprob₁ : IsProbabilityMeasure (P θ₁))
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω → Option X} (hrule : Measurable[_, ⊤] rule) {δ : ℝ}
    (heq : P θ₀ = P θ₁)
    (hdisj : Disjoint (optimalDecisions c φX θ₀) (optimalDecisions c φX θ₁))
    (hcorr : IsDeltaCorrect P Θ c φX rule δ) :
    1 - 2 * δ ≤ (P θ₀).real {ω | rule ω = none} ∧
      1 - 2 * δ ≤ (P θ₁).real {ω | rule ω = none} :=
  theorem_two_necessary_abstention_of_map_eq hθ₀ hθ₁ hprob₀ hprob₁ hrule
    (by rw [heq]) hdisj hcorr

end NecessaryAbstention

/-! ### 3. Sequential Adaptive Protocols and Trajectory Measures -/

section SequentialProtocols

/-- An adaptive sampling protocol of horizon `T` over query space `Q` with private randomness
`Ω_priv`: at each round `t : Fin T`, given `(priv, hist)`, `active t (priv, hist)` indicates
whether a query is issued (as opposed to having already stopped), and `nextQuery t (priv, hist)`
selects the query in `Q`. -/
structure AdaptiveProtocol (Q Ω_priv : Type*) (T : ℕ) where
  /-- Indicator of whether the protocol has not stopped before round `t` (`true` to query). -/
  active : (t : Fin T) → Ω_priv × (Fin t → ℝ) → Bool
  /-- History-dependent query selection rule at round `t`. -/
  nextQuery : (t : Fin T) → Ω_priv × (Fin t → ℝ) → Q

/-- Measurability predicate for an `AdaptiveProtocol` (endowing `Q` with the discrete σ-algebra
`⊤`). -/
def AdaptiveProtocol.IsMeasurable {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) : Prop :=
  (∀ t : Fin T, Measurable (P.active t)) ∧
    (∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t))

theorem AdaptiveProtocol.isMeasurable_def {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) :
    P.IsMeasurable =
      ((∀ t : Fin T, Measurable (P.active t)) ∧
        (∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t))) := by
  rfl

@[simp, grind =]
theorem AdaptiveProtocol.isMeasurable_iff {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) :
    P.IsMeasurable ↔
      ((∀ t : Fin T, Measurable (P.active t)) ∧
        (∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t))) := by
  rfl

/-- An adaptive sequential protocol of horizon `T` whose selected queries lie entirely in a
subset `S ⊆ Q`. -/
structure SequentialProtocol (Q Ω_priv : Type*) (S : Set Q) (T : ℕ) where
  /-- History-dependent query selection rule restricted to `S` at round `t`. -/
  nextQuery : (t : Fin T) → Ω_priv × (Fin t → ℝ) → S

/-- Measurability predicate for a `SequentialProtocol` querying `S`. -/
def SequentialProtocol.IsMeasurable {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T) : Prop :=
  ∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t)

theorem SequentialProtocol.isMeasurable_def {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T) :
    P.IsMeasurable = ∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t) := by
  rfl

@[simp, grind =]
theorem SequentialProtocol.isMeasurable_iff {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T) :
    P.IsMeasurable ↔ ∀ t : Fin T, Measurable[_, ⊤] (P.nextQuery t) := by
  rfl

/-- Embed a `SequentialProtocol` querying `S` as an `AdaptiveProtocol` on `Q` that samples at
every round `t : Fin T`. -/
def SequentialProtocol.toAdaptiveProtocol {Q Ω_priv : Type*} {S : Set Q} {T : ℕ}
    (P : SequentialProtocol Q Ω_priv S T) : AdaptiveProtocol Q Ω_priv T where
  active _ _ := true
  nextQuery t p := (P.nextQuery t p).1

theorem SequentialProtocol.toAdaptiveProtocol_def {Q Ω_priv : Type*} {S : Set Q} {T : ℕ}
    (P : SequentialProtocol Q Ω_priv S T) :
    P.toAdaptiveProtocol =
      { active := fun _ _ ↦ true
        nextQuery := fun t p ↦ (P.nextQuery t p).1 } := by
  rfl

@[simp, grind =]
theorem SequentialProtocol.toAdaptiveProtocol_active {Q Ω_priv : Type*} {S : Set Q} {T : ℕ}
    (P : SequentialProtocol Q Ω_priv S T) (t : Fin T) (p : Ω_priv × (Fin t → ℝ)) :
    P.toAdaptiveProtocol.active t p = true := by
  rfl

@[simp, grind =]
theorem SequentialProtocol.toAdaptiveProtocol_nextQuery {Q Ω_priv : Type*} {S : Set Q} {T : ℕ}
    (P : SequentialProtocol Q Ω_priv S T) (t : Fin T) (p : Ω_priv × (Fin t → ℝ)) :
    P.toAdaptiveProtocol.nextQuery t p = (P.nextQuery t p).1 := by
  rfl

theorem SequentialProtocol.IsMeasurable.toAdaptiveProtocol {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {S : Set Q} {T : ℕ} {P : SequentialProtocol Q Ω_priv S T}
    (hP : P.IsMeasurable) : P.toAdaptiveProtocol.IsMeasurable := by
  refine ⟨fun _ ↦ measurable_const, fun t ↦ ?_⟩
  let mQ : MeasurableSpace Q := ⊤
  let mS : MeasurableSpace S := ⊤
  have hval : Measurable[⊤, ⊤] (Subtype.val : S → Q) := fun _ _ ↦ trivial
  exact hval.comp (hP t)

private def appendStep {Ω_priv : Type*} [MeasurableSpace Ω_priv] (k : ℕ) :
    (Ω_priv × (Fin k → ℝ)) × ℝ ≃ᵐ Ω_priv × (Fin (k + 1) → ℝ) where
  toFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  invFun q := ((q.1, Fin.init q.2), q.2 (Fin.last k))
  left_inv p := by
    rcases p with ⟨⟨priv, hist⟩, y⟩
    simp
  right_inv q := by
    rcases q with ⟨priv, hist⟩
    simp
  measurable_toFun := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact measurable_snd
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  measurable_invFun := by
    refine (measurable_fst.prodMk ?_).prodMk
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    rw [measurable_pi_iff]
    intro j
    exact (measurable_pi_apply j.castSucc).comp measurable_snd

/-- One-step observation Markov kernel at round `t : Fin T` under model `θ = (μ, Σ)`: when
`P.active t p = true`, the response is drawn from `queryLaw φQ θ.1 θ.2 (P.nextQuery t p)`, and
otherwise from `Measure.dirac 0`. -/
def AdaptiveProtocol.stepKernel {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (t : Fin T) : Kernel (Ω_priv × (Fin t → ℝ)) ℝ where
  toFun p :=
    if P.active t p then queryLaw φQ θ.1 θ.2 (P.nextQuery t p) else Measure.dirac 0
  measurable' := by
    let mQ : MeasurableSpace Q := ⊤
    have hact : MeasurableSet {p | P.active t p = true} :=
      hP.1 t (measurableSet_singleton true)
    have hlaw : Measurable[⊤, _] (fun q : Q ↦ queryLaw φQ θ.1 θ.2 q) := fun _ _ ↦ trivial
    exact Measurable.ite hact (hlaw.comp (hP.2 t)) measurable_const

theorem AdaptiveProtocol.stepKernel_apply {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (t : Fin T) (p : Ω_priv × (Fin t → ℝ)) :
    P.stepKernel hP φQ θ t p =
      if P.active t p then queryLaw φQ θ.1 θ.2 (P.nextQuery t p) else Measure.dirac 0 := by
  rfl

lemma AdaptiveProtocol.isMarkovKernel_stepKernel {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (t : Fin T) : IsMarkovKernel (P.stepKernel hP φQ θ t) :=
  ⟨fun p ↦ by
    rw [AdaptiveProtocol.stepKernel_apply]
    split_ifs <;> infer_instance⟩

private lemma isProbabilityMeasure_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    IsProbabilityMeasure (μ ⊗ₘ κ) :=
  ⟨by rw [Measure.compProd_apply MeasurableSet.univ]; simp⟩

/-- Inductive law of `(priv, y_0, ..., y_{k-1})` for `k ≤ T` under an `AdaptiveProtocol`. -/
def AdaptiveProtocol.prefixMeasure {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    (k : ℕ) → k ≤ T → Measure (Ω_priv × (Fin k → ℝ))
  | 0, _ => P_priv.map (fun priv ↦ (priv, Fin.elim0))
  | k + 1, hk =>
      ((P.prefixMeasure hP φQ P_priv θ k (Nat.le_of_succ_le hk)) ⊗ₘ
        P.stepKernel hP φQ θ ⟨k, hk⟩).map (appendStep k)

lemma AdaptiveProtocol.isProbabilityMeasure_prefixMeasure {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T), IsProbabilityMeasure (P.prefixMeasure hP φQ P_priv θ k hk)
  | 0, _ => by
      rw [AdaptiveProtocol.prefixMeasure]
      have hmeas : Measurable fun priv : Ω_priv ↦ (priv, (Fin.elim0 : Fin 0 → ℝ)) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)
      exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr ‹_›
  | k + 1, hk => by
      rw [AdaptiveProtocol.prefixMeasure]
      have : IsProbabilityMeasure
          (P.prefixMeasure hP φQ P_priv θ k (Nat.le_of_succ_le hk)) :=
        AdaptiveProtocol.isProbabilityMeasure_prefixMeasure P hP φQ P_priv θ k
          (Nat.le_of_succ_le hk)
      have : IsMarkovKernel (P.stepKernel hP φQ θ ⟨k, hk⟩) :=
        P.isMarkovKernel_stepKernel hP φQ θ ⟨k, hk⟩
      have : IsProbabilityMeasure
          ((P.prefixMeasure hP φQ P_priv θ k (Nat.le_of_succ_le hk)) ⊗ₘ
            P.stepKernel hP φQ θ ⟨k, hk⟩) :=
        isProbabilityMeasure_compProd _ _
      exact (Measure.isProbabilityMeasure_map_iff (appendStep k).measurable.aemeasurable).mpr ‹_›

/-- Full trajectory measure on `Ω_priv × (Fin T → ℝ)` induced by an `AdaptiveProtocol` under
model `θ = (μ, Σ)`. -/
def AdaptiveProtocol.trajMeasure {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    Measure (Ω_priv × (Fin T → ℝ)) :=
  P.prefixMeasure hP φQ P_priv θ T le_rfl

instance AdaptiveProtocol.instIsProbabilityMeasureTrajMeasure {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsProbabilityMeasure (P.trajMeasure hP φQ P_priv θ) :=
  P.isProbabilityMeasure_prefixMeasure hP φQ P_priv θ T le_rfl

/-- Full trajectory measure on `Ω_priv × (Fin T → ℝ)` induced by a `SequentialProtocol` querying
`S ⊆ Q`. -/
def SequentialProtocol.trajMeasure {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    Measure (Ω_priv × (Fin T → ℝ)) :=
  P.toAdaptiveProtocol.trajMeasure hP.toAdaptiveProtocol φQ P_priv θ

instance SequentialProtocol.instIsProbabilityMeasureTrajMeasure {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T)
    (hP : P.IsMeasurable) (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    [IsProbabilityMeasure P_priv]
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsProbabilityMeasure (P.trajMeasure hP φQ P_priv θ) :=
  P.toAdaptiveProtocol.instIsProbabilityMeasureTrajMeasure hP.toAdaptiveProtocol φQ P_priv θ

private lemma SequentialProtocol.prefixMeasure_eq_of_queryLaw_eq {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T)
    (hP : P.IsMeasurable) (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hlaw : ∀ q ∈ S, queryLaw φQ θ₀.1 θ₀.2 q = queryLaw φQ θ₁.1 θ₁.2 q) :
    ∀ (k : ℕ) (hk : k ≤ T),
      P.toAdaptiveProtocol.prefixMeasure hP.toAdaptiveProtocol φQ P_priv θ₀ k hk =
        P.toAdaptiveProtocol.prefixMeasure hP.toAdaptiveProtocol φQ P_priv θ₁ k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [AdaptiveProtocol.prefixMeasure]
      rw [SequentialProtocol.prefixMeasure_eq_of_queryLaw_eq P hP φQ P_priv hlaw k
        (Nat.le_of_succ_le hk)]
      have hker : P.toAdaptiveProtocol.stepKernel hP.toAdaptiveProtocol φQ θ₀ ⟨k, hk⟩ =
          P.toAdaptiveProtocol.stepKernel hP.toAdaptiveProtocol φQ θ₁ ⟨k, hk⟩ := by
        ext p : 1
        rw [AdaptiveProtocol.stepKernel_apply, AdaptiveProtocol.stepKernel_apply]
        simp only [SequentialProtocol.toAdaptiveProtocol_active, ↓reduceIte,
          SequentialProtocol.toAdaptiveProtocol_nextQuery]
        exact hlaw _ (P.nextQuery ⟨k, hk⟩ p).2
      rw [hker]

/-- If `θ₀` and `θ₁` have identical marginal query observation laws on every `q ∈ S`, then any
adaptive sequential protocol querying only `S` induces the exact same joint distribution over
private randomness and full observation transcripts under `θ₀` and `θ₁`. -/
theorem SequentialProtocol.trajMeasure_eq_of_queryLaw_eq {M : ℕ} {Q Ω_priv : Type*}
    [MeasurableSpace Ω_priv] {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T)
    (hP : P.IsMeasurable) (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hlaw : ∀ q ∈ S, queryLaw φQ θ₀.1 θ₀.2 q = queryLaw φQ θ₁.1 θ₁.2 q) :
    P.trajMeasure hP φQ P_priv θ₀ = P.trajMeasure hP φQ P_priv θ₁ :=
  SequentialProtocol.prefixMeasure_eq_of_queryLaw_eq P hP φQ P_priv hlaw T le_rfl

/-- **Theorem 2 (`\label{thm:abstention}`, Appendix A.4 `\label{app:proof4}`)**: if two models
`θ₀, θ₁ ∈ Θ` have identical query observation laws at every `q ∈ S` and disjoint sets of
optimal decisions, then any `δ`-correct sequential rule querying only `S` must abstain
(`rule ω = none`) with probability at least `1 - 2 * δ` under both `θ₀` and `θ₁`. -/
theorem theorem_two_necessary_abstention {M : ℕ} {Q Ω_priv X : Type*} [MeasurableSpace Ω_priv]
    {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hlaw : ∀ q ∈ S, queryLaw φQ θ₀.1 θ₀.2 q = queryLaw φQ θ₁.1 θ₁.2 q)
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω_priv × (Fin T → ℝ) → Option X}
    (hrule : Measurable[_, ⊤] rule) {δ : ℝ}
    (hdisj : Disjoint (optimalDecisions c φX θ₀) (optimalDecisions c φX θ₁))
    (hcorr : IsDeltaCorrect (P.trajMeasure hP φQ P_priv) Θ c φX rule δ) :
    1 - 2 * δ ≤ (P.trajMeasure hP φQ P_priv θ₀).real {ω | rule ω = none} ∧
      1 - 2 * δ ≤ (P.trajMeasure hP φQ P_priv θ₁).real {ω | rule ω = none} :=
  theorem_two_necessary_abstention_of_eq hθ₀ hθ₁ inferInstance inferInstance hrule
    (P.trajMeasure_eq_of_queryLaw_eq hP φQ P_priv hlaw) hdisj hcorr

/-- Moment-equality variant of `theorem_two_necessary_abstention`: if `θ₀, θ₁ ∈ Θ` have matching
query means and query variances on `S` and disjoint optimal decision sets, any `δ`-correct rule
querying only `S` abstains with probability at least `1 - 2 * δ` under both models. -/
theorem theorem_two_necessary_abstention_of_moment_eq {M : ℕ} {Q Ω_priv X : Type*}
    [MeasurableSpace Ω_priv] {S : Set Q} {T : ℕ} (P : SequentialProtocol Q Ω_priv S T)
    (hP : P.IsMeasurable) (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv)
    [IsProbabilityMeasure P_priv]
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hmom : ∀ q ∈ S,
      queryMean φQ θ₀.1 q = queryMean φQ θ₁.1 q ∧ queryVar φQ θ₀.2 q = queryVar φQ θ₁.2 q)
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω_priv × (Fin T → ℝ) → Option X}
    (hrule : Measurable[_, ⊤] rule) {δ : ℝ}
    (hdisj : Disjoint (optimalDecisions c φX θ₀) (optimalDecisions c φX θ₁))
    (hcorr : IsDeltaCorrect (P.trajMeasure hP φQ P_priv) Θ c φX rule δ) :
    1 - 2 * δ ≤ (P.trajMeasure hP φQ P_priv θ₀).real {ω | rule ω = none} ∧
      1 - 2 * δ ≤ (P.trajMeasure hP φQ P_priv θ₁).real {ω | rule ω = none} := by
  refine theorem_two_necessary_abstention P hP φQ P_priv hθ₀ hθ₁ (fun q hq ↦ ?_) hrule hdisj hcorr
  obtain ⟨hm, hv⟩ := hmom q hq
  rw [queryLaw_def, queryLaw_def, projLaw_def, projLaw_def, ← queryMean_def, ← queryMean_def,
    ← queryVar_def, ← queryVar_def, hm, hv]

end SequentialProtocols

/-! ### 4. KL Chain Rule and Change-of-Measure Information Lower Bound -/

section InformationLowerBound

/-- Restriction of a full trajectory `ω : Ω_priv × (Fin T → ℝ)` to the first `k` observations
`(priv, y_0, ..., y_{k-1})` for `k ≤ T`. -/
def projPrefix {Ω_priv : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (ω : Ω_priv × (Fin T → ℝ)) : Ω_priv × (Fin k → ℝ) :=
  (ω.1, fun i : Fin k ↦ ω.2 (Fin.castLE hk i))

theorem projPrefix_def {Ω_priv : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (ω : Ω_priv × (Fin T → ℝ)) :
    projPrefix k hk ω = (ω.1, fun i : Fin k ↦ ω.2 (Fin.castLE hk i)) := by
  rfl

@[simp, grind =]
theorem projPrefix_apply {Ω_priv : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (ω : Ω_priv × (Fin T → ℝ)) :
    projPrefix k hk ω = (ω.1, fun i : Fin k ↦ ω.2 (Fin.castLE hk i)) := by
  rfl

private lemma measurable_projPrefix {Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (k : ℕ) (hk : k ≤ T) :
    Measurable (projPrefix (Ω_priv := Ω_priv) k hk) := by
  refine measurable_fst.prodMk ?_
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply (Fin.castLE hk i)).comp measurable_snd

/-- Number of active pulls `N_q(ω)` of query `q` along trajectory `ω`. -/
def AdaptiveProtocol.queryCount {Q Ω_priv : Type*} [DecidableEq Q] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (q : Q) (ω : Ω_priv × (Fin T → ℝ)) : ℕ :=
  ∑ t : Fin T,
    if P.active t (projPrefix t.1 t.2.le ω) = true ∧ P.nextQuery t (projPrefix t.1 t.2.le ω) = q
    then 1 else 0

theorem AdaptiveProtocol.queryCount_def {Q Ω_priv : Type*} [DecidableEq Q] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (q : Q) (ω : Ω_priv × (Fin T → ℝ)) :
    P.queryCount q ω =
      ∑ t : Fin T,
        if P.active t (projPrefix t.1 t.2.le ω) = true ∧
          P.nextQuery t (projPrefix t.1 t.2.le ω) = q
        then 1 else 0 := by
  rfl

/-- Total number of active queries `T(ω) = ∑_{q ∈ Q} N_q(ω)` along trajectory `ω`. -/
def AdaptiveProtocol.totalSamples {Q Ω_priv : Type*} {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (ω : Ω_priv × (Fin T → ℝ)) : ℕ :=
  ∑ t : Fin T, if P.active t (projPrefix t.1 t.2.le ω) = true then 1 else 0

theorem AdaptiveProtocol.totalSamples_def {Q Ω_priv : Type*} {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (ω : Ω_priv × (Fin T → ℝ)) :
    P.totalSamples ω =
      ∑ t : Fin T, if P.active t (projPrefix t.1 t.2.le ω) = true then 1 else 0 := by
  rfl

/-- Partition identity `∑_{q ∈ Q} N_q(ω) = T(ω)` across all available queries. -/
theorem AdaptiveProtocol.sum_queryCount_eq_totalSamples {Q Ω_priv : Type*} [Fintype Q]
    [DecidableEq Q] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T)
    (ω : Ω_priv × (Fin T → ℝ)) :
    ∑ q : Q, P.queryCount q ω = P.totalSamples ω := by
  simp only [AdaptiveProtocol.queryCount_def, AdaptiveProtocol.totalSamples_def, projPrefix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hact : P.active t (ω.1, fun i ↦ ω.2 (Fin.castLE t.2.le i)) = true
  · simp [hact]
  · simp [hact]

/-- Every trajectory executes at most `T` active queries. -/
theorem AdaptiveProtocol.totalSamples_le {Q Ω_priv : Type*} {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (ω : Ω_priv × (Fin T → ℝ)) :
    P.totalSamples ω ≤ T := by
  rw [AdaptiveProtocol.totalSamples_def]
  calc ∑ t : Fin T, (if P.active t (projPrefix t.1 t.2.le ω) = true then 1 else 0)
      ≤ ∑ _ : Fin T, 1 := Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp
    _ = T := by simp

/-- Identification of `totalSamples` with an adapted stopping time `τ : Ω_priv × (Fin T → ℝ) → ℕ`
bounded by `T` such that round `t` is active iff `t < τ(ω)`. -/
theorem AdaptiveProtocol.totalSamples_eq_of_stoppingTime {Q Ω_priv : Type*} {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (τ : Ω_priv × (Fin T → ℝ) → ℕ)
    (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_iff : ∀ ω (t : Fin T), t.1 < τ ω ↔ P.active t (projPrefix t.1 t.2.le ω) = true)
    (ω : Ω_priv × (Fin T → ℝ)) :
    P.totalSamples ω = τ ω := by
  rw [AdaptiveProtocol.totalSamples_def]
  have hsum : (∑ t : Fin T, if P.active t (projPrefix t.1 t.2.le ω) = true then 1 else 0) =
      ∑ t : Fin T, if t.1 < τ ω then 1 else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by simp [hτ_iff ω t]
  rw [hsum, Finset.sum_boole (R := ℕ)]
  have hfilter : (Finset.univ.filter fun t : Fin T ↦ t.1 < τ ω) =
      (Finset.range (τ ω)).attachFin fun m hm ↦ (Finset.mem_range.mp hm).trans_le (hτ_le ω) := by
    ext t
    simp
  rw [hfilter, Finset.card_attachFin, Finset.card_range]
  simp

private lemma measurable_queryCount {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] [DecidableEq Q]
    {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable) (q : Q) :
    Measurable (P.queryCount q) := by
  let mQ : MeasurableSpace Q := ⊤
  rw [funext (P.queryCount_def q)]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hact : MeasurableSet {ω | P.active t (projPrefix t.1 t.2.le ω) = true} :=
    ((hP.1 t).comp (measurable_projPrefix t.1 t.2.le)) (measurableSet_singleton true)
  have hq : MeasurableSet {ω | P.nextQuery t (projPrefix t.1 t.2.le ω) = q} :=
    ((hP.2 t).comp (measurable_projPrefix t.1 t.2.le)) (measurableSet_singleton q)
  exact Measurable.ite (hact.inter hq) measurable_const measurable_const

private lemma measurable_totalSamples {Q Ω_priv : Type*} [MeasurableSpace Ω_priv] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable) :
    Measurable P.totalSamples := by
  rw [funext P.totalSamples_def]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hact : MeasurableSet {ω | P.active t (projPrefix t.1 t.2.le ω) = true} :=
    ((hP.1 t).comp (measurable_projPrefix t.1 t.2.le)) (measurableSet_singleton true)
  exact Measurable.ite hact measurable_const measurable_const

private lemma lintegral_finset_sum_measurable {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma map_projPrefix_prefixMeasure {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    ∀ (m k : ℕ) (hkm : k ≤ m) (hmT : m ≤ T),
      (P.prefixMeasure hP φQ P_priv θ m hmT).map (projPrefix k hkm) =
        P.prefixMeasure hP φQ P_priv θ k (hkm.trans hmT)
  | 0, 0, _, _ => by
      have hid : projPrefix (Ω_priv := Ω_priv) 0 le_rfl = id := by
        ext ⟨priv, hist⟩ <;> simp [projPrefix]
      rw [hid, Measure.map_id]
  | m + 1, k, hkm, hmT => by
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · have hid : projPrefix (Ω_priv := Ω_priv) (m + 1) le_rfl = id := by
          ext ⟨priv, hist⟩ <;> simp [projPrefix]
        rw [hid, Measure.map_id]
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        let μm := (P.prefixMeasure hP φQ P_priv θ m (Nat.le_of_succ_le hmT)) ⊗ₘ
          P.stepKernel hP φQ θ ⟨m, hmT⟩
        have hcomp : projPrefix (Ω_priv := Ω_priv) (T := m + 1) k hkm ∘
            appendStep (Ω_priv := Ω_priv) m =
            projPrefix (Ω_priv := Ω_priv) (T := m) k hkm' ∘ Prod.fst := by
          ext ⟨⟨priv, hist⟩, y⟩ i
          · rfl
          · have hcast : Fin.castLE hkm i = (Fin.castLE hkm' i).castSucc := rfl
            change Fin.snoc (α := fun _ ↦ ℝ) hist y (Fin.castLE hkm i) = hist (Fin.castLE hkm' i)
            rw [hcast, Fin.snoc_castSucc]
        have : IsProbabilityMeasure
            (P.prefixMeasure hP φQ P_priv θ m (Nat.le_of_succ_le hmT)) :=
          P.isProbabilityMeasure_prefixMeasure hP φQ P_priv θ m (Nat.le_of_succ_le hmT)
        have : IsMarkovKernel (P.stepKernel hP φQ θ ⟨m, hmT⟩) :=
          P.isMarkovKernel_stepKernel hP φQ θ ⟨m, hmT⟩
        calc (P.prefixMeasure hP φQ P_priv θ (m + 1) hmT).map (projPrefix k hkm)
            = (μm.map (appendStep (Ω_priv := Ω_priv) m)).map
                (projPrefix (Ω_priv := Ω_priv) (T := m + 1) k hkm) := rfl
          _ = μm.map (projPrefix (Ω_priv := Ω_priv) (T := m + 1) k hkm ∘
                appendStep (Ω_priv := Ω_priv) m) :=
              Measure.map_map
                (measurable_projPrefix (Ω_priv := Ω_priv) (T := m + 1) k hkm)
                (appendStep (Ω_priv := Ω_priv) m).measurable
          _ = μm.map (projPrefix (Ω_priv := Ω_priv) (T := m) k hkm' ∘ Prod.fst) := by
              rw [hcomp]
          _ = (μm.map Prod.fst).map (projPrefix (Ω_priv := Ω_priv) (T := m) k hkm') :=
              (Measure.map_map
                (measurable_projPrefix (Ω_priv := Ω_priv) (T := m) k hkm')
                measurable_fst).symm
          _ = P.prefixMeasure hP φQ P_priv θ k (hkm.trans hmT) := by
              have hfst : μm.map Prod.fst =
                  P.prefixMeasure hP φQ P_priv θ m (Nat.le_of_succ_le hmT) :=
                Measure.fst_compProd _ _
              rw [hfst]
              exact map_projPrefix_prefixMeasure P hP φQ P_priv θ m k hkm' (Nat.le_of_succ_le hmT)

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  conv_lhs => rw [← h1, ← h2]
  exact klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma klDiv_prefixMeasure_eq {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    [Fintype Q] [DecidableEq Q] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      klDiv (P.prefixMeasure hP φQ P_priv θstar k hk) (P.prefixMeasure hP φQ P_priv θ' k hk) =
        ∑ q : Q,
          (∫⁻ ω,
            (∑ t : Fin k,
              if P.active ⟨t.1, t.2.trans_le hk⟩ (projPrefix t.1 (t.2.trans_le hk).le ω) = true ∧
                P.nextQuery ⟨t.1, t.2.trans_le hk⟩ (projPrefix t.1 (t.2.trans_le hk).le ω) = q
              then (1 : ℝ≥0∞) else 0)
            ∂P.trajMeasure hP φQ P_priv θstar) *
          klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)
  | 0, _ => by
      simp [AdaptiveProtocol.prefixMeasure]
  | k + 1, hk => by
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      let t : Fin T := ⟨k, hk⟩
      have : IsProbabilityMeasure (P.prefixMeasure hP φQ P_priv θstar k hk') :=
        P.isProbabilityMeasure_prefixMeasure hP φQ P_priv θstar k hk'
      have : IsProbabilityMeasure (P.prefixMeasure hP φQ P_priv θ' k hk') :=
        P.isProbabilityMeasure_prefixMeasure hP φQ P_priv θ' k hk'
      have : IsMarkovKernel (P.stepKernel hP φQ θstar t) :=
        P.isMarkovKernel_stepKernel hP φQ θstar t
      have : IsMarkovKernel (P.stepKernel hP φQ θ' t) :=
        P.isMarkovKernel_stepKernel hP φQ θ' t
      have : IsProbabilityMeasure
          ((P.prefixMeasure hP φQ P_priv θstar k hk') ⊗ₘ P.stepKernel hP φQ θstar t) :=
        isProbabilityMeasure_compProd _ _
      have : IsProbabilityMeasure
          ((P.prefixMeasure hP φQ P_priv θ' k hk') ⊗ₘ P.stepKernel hP φQ θ' t) :=
        isProbabilityMeasure_compProd _ _
      rw [AdaptiveProtocol.prefixMeasure, AdaptiveProtocol.prefixMeasure,
        klDiv_map_measurableEquiv, TauCeti.klDiv_compProd_eq_add_lintegral,
        klDiv_prefixMeasure_eq P hP φQ P_priv θstar θ' k hk']
      have hstep :
          (∫⁻ p, klDiv (P.stepKernel hP φQ θstar t p) (P.stepKernel hP φQ θ' t p)
            ∂P.prefixMeasure hP φQ P_priv θstar k hk') =
            ∑ q : Q,
              (∫⁻ ω,
                (if P.active t (projPrefix t.1 t.2.le ω) = true ∧
                    P.nextQuery t (projPrefix t.1 t.2.le ω) = q
                  then (1 : ℝ≥0∞) else 0)
                ∂P.trajMeasure hP φQ P_priv θstar) *
              klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) := by
        let mQ : MeasurableSpace Q := ⊤
        have hpoint : ∀ p : Ω_priv × (Fin k → ℝ),
            klDiv (P.stepKernel hP φQ θstar t p) (P.stepKernel hP φQ θ' t p) =
              ∑ q : Q,
                (if P.active t p = true ∧ P.nextQuery t p = q then (1 : ℝ≥0∞) else 0) *
                  klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) := by
          intro p
          rw [AdaptiveProtocol.stepKernel_apply, AdaptiveProtocol.stepKernel_apply]
          by_cases hact : P.active t p = true
          · simp [hact]
          · simp [hact]
        simp_rw [hpoint]
        have hmeas_ind : ∀ q : Q,
            Measurable fun p : Ω_priv × (Fin k → ℝ) ↦
              if P.active t p = true ∧ P.nextQuery t p = q then (1 : ℝ≥0∞) else 0 := by
          intro q
          have hs : MeasurableSet {p : Ω_priv × (Fin k → ℝ) |
              P.active t p = true ∧ P.nextQuery t p = q} :=
            (hP.1 t (measurableSet_singleton true)).inter (hP.2 t (measurableSet_singleton q))
          exact Measurable.ite hs measurable_const measurable_const
        rw [lintegral_finset_sum_measurable _ fun q _ ↦ (hmeas_ind q).mul_const _]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [lintegral_mul_const _ (hmeas_ind q)]
        congr 1
        have hmarg : (P.trajMeasure hP φQ P_priv θstar).map (projPrefix k hk') =
            P.prefixMeasure hP φQ P_priv θstar k hk' :=
          map_projPrefix_prefixMeasure P hP φQ P_priv θstar T k hk' le_rfl
        rw [← hmarg, lintegral_map (hmeas_ind q) (measurable_projPrefix k hk')]
      rw [hstep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← add_mul]
      congr 1
      have hmeas_sum :
          Measurable fun ω : Ω_priv × (Fin T → ℝ) ↦
            ∑ s : Fin k,
              if P.active ⟨s.1, s.2.trans_le hk'⟩ (projPrefix s.1 (s.2.trans_le hk').le ω) = true ∧
                P.nextQuery ⟨s.1, s.2.trans_le hk'⟩ (projPrefix s.1 (s.2.trans_le hk').le ω) = q
              then (1 : ℝ≥0∞) else 0 := by
        let mQ : MeasurableSpace Q := ⊤
        refine Finset.measurable_sum _ fun s _ ↦ ?_
        have hs : MeasurableSet {ω |
            P.active ⟨s.1, s.2.trans_le hk'⟩ (projPrefix s.1 (s.2.trans_le hk').le ω) = true ∧
              P.nextQuery ⟨s.1, s.2.trans_le hk'⟩ (projPrefix s.1 (s.2.trans_le hk').le ω) = q} :=
          (((hP.1 _).comp (measurable_projPrefix _ _)) (measurableSet_singleton true)).inter
            (((hP.2 _).comp (measurable_projPrefix _ _)) (measurableSet_singleton q))
        exact Measurable.ite hs measurable_const measurable_const
      have hmeas_last :
          Measurable fun ω : Ω_priv × (Fin T → ℝ) ↦
            if P.active t (projPrefix t.1 t.2.le ω) = true ∧
                P.nextQuery t (projPrefix t.1 t.2.le ω) = q
            then (1 : ℝ≥0∞) else 0 := by
        let mQ : MeasurableSpace Q := ⊤
        have hs : MeasurableSet {ω |
            P.active t (projPrefix t.1 t.2.le ω) = true ∧
              P.nextQuery t (projPrefix t.1 t.2.le ω) = q} :=
          (((hP.1 t).comp (measurable_projPrefix _ _)) (measurableSet_singleton true)).inter
            (((hP.2 t).comp (measurable_projPrefix _ _)) (measurableSet_singleton q))
        exact Measurable.ite hs measurable_const measurable_const
      rw [← lintegral_add_left hmeas_sum]
      refine lintegral_congr fun ω ↦ ?_
      rw [Fin.sum_univ_castSucc]
      rfl

/-- **Adaptive trajectory KL chain-rule identity**: the relative entropy between the full
trajectory laws under `θ★` and `θ'` equals `∑_{q ∈ Q} E_{θ★}[N_q] · KL(P_{θ★, q} ‖ P_{θ', q})`.
-/
theorem klDiv_trajMeasure_eq {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    [Fintype Q] [DecidableEq Q] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    klDiv (P.trajMeasure hP φQ P_priv θstar) (P.trajMeasure hP φQ P_priv θ') =
      ∑ q : Q, (∫⁻ ω, (P.queryCount q ω : ℝ≥0∞) ∂P.trajMeasure hP φQ P_priv θstar) *
        klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) := by
  change klDiv (P.prefixMeasure hP φQ P_priv θstar T le_rfl)
      (P.prefixMeasure hP φQ P_priv θ' T le_rfl) = _
  rw [klDiv_prefixMeasure_eq P hP φQ P_priv θstar θ' T le_rfl]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [AdaptiveProtocol.queryCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

/-- Upper bound `klDiv (P_{θ★}) (P_{θ'}) ≤ E_{θ★}[T] · max_{q ∈ Q} KL(P_{θ★, q} ‖ P_{θ', q})`
in `ℝ≥0∞`. -/
theorem klDiv_trajMeasure_le_mul_sup {M : ℕ} {Q Ω_priv : Type*} [MeasurableSpace Ω_priv]
    [Fintype Q] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    klDiv (P.trajMeasure hP φQ P_priv θstar) (P.trajMeasure hP φQ P_priv θ') ≤
      ENNReal.ofReal (∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar) *
        (Finset.univ.sup fun q : Q ↦
          klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)) := by
  classical
  rw [klDiv_trajMeasure_eq P hP φQ P_priv θstar θ']
  let f : Q → ℝ≥0∞ := fun q ↦
    klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)
  have hsum_le :
      (∑ q : Q, (∫⁻ ω, (P.queryCount q ω : ℝ≥0∞) ∂P.trajMeasure hP φQ P_priv θstar) * f q) ≤
        (∑ q : Q, ∫⁻ ω, (P.queryCount q ω : ℝ≥0∞) ∂P.trajMeasure hP φQ P_priv θstar) *
          Finset.univ.sup f := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup (Finset.mem_univ q))
      (zero_le : (0 : ℝ≥0∞) ≤ _)
  refine hsum_le.trans (le_of_eq ?_)
  congr 1
  have hmeas_q : ∀ q : Q,
      Measurable fun ω : Ω_priv × (Fin T → ℝ) ↦ (P.queryCount q ω : ℝ≥0∞) :=
    fun q ↦ measurable_from_top.comp (measurable_queryCount P hP q)
  rw [← lintegral_finset_sum_measurable _ fun q _ ↦ hmeas_q q]
  have hpoint_sum :
      (fun ω : Ω_priv × (Fin T → ℝ) ↦ ∑ q : Q, (P.queryCount q ω : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal (P.totalSamples ω : ℝ) := by
    ext ω
    rw [← Nat.cast_sum, P.sum_queryCount_eq_totalSamples ω, ENNReal.ofReal_natCast]
  rw [hpoint_sum]
  have hint : Integrable (fun ω : Ω_priv × (Fin T → ℝ) ↦ (P.totalSamples ω : ℝ))
      (P.trajMeasure hP φQ P_priv θstar) := by
    refine Integrable.of_bound
      ((measurable_from_top.comp (measurable_totalSamples P hP)).aestronglyMeasurable) (T : ℝ) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast P.totalSamples_le ω
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)).symm

/-- **Change-of-measure expected sample lower bound (`\label{eq:information-lower}`, `ℝ≥0∞` form)**:
for an alternative model `θ' ∈ Θ` at which `x★` is not optimal, any adaptive rule that selects
`x★` with probability at least `1 - δ` under `θ★` and is `δ`-correct under `θ'` satisfies
`binaryKL (1 - δ) δ ≤ ENNReal.ofReal (E_{θ★}[T]) * max_{q ∈ Q} KL(P_{θ★, q} ‖ P_{θ', q})`. -/
theorem information_lower_bound {M : ℕ} {Q Ω_priv X : Type*} [MeasurableSpace Ω_priv]
    [Fintype Q] {T : ℕ} (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ' : θ' ∈ Θ) {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)} {xstar : X}
    (hxstar : xstar ∉ optimalDecisions c φX θ')
    {rule : Ω_priv × (Fin T → ℝ) → Option X}
    (hrule : Measurable[_, ⊤] rule)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - δ)
    (hprob_star : 1 - δ ≤ (P.trajMeasure hP φQ P_priv θstar).real {ω | rule ω = some xstar})
    (hcorr' : IsDeltaCorrect (P.trajMeasure hP φQ P_priv) Θ c φX rule δ) :
    binaryKL ⟨1 - δ, by constructor <;> linarith⟩ ⟨δ, by constructor <;> linarith⟩ ≤
      ENNReal.ofReal (∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar) *
        (Finset.univ.sup fun q : Q ↦
          klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)) := by
  let mOpt : MeasurableSpace (Option X) := ⊤
  let E : Set (Ω_priv × (Fin T → ℝ)) := {ω | rule ω = some xstar}
  have hE : MeasurableSet E := hrule (measurableSet_singleton (some xstar))
  have hE' : (P.trajMeasure hP φQ P_priv θ').real E ≤ δ := by
    have hsub : E ⊆ {ω | ∃ x, rule ω = some x ∧ x ∉ optimalDecisions c φX θ'} :=
      fun ω hω ↦ ⟨xstar, hω, hxstar⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((isDeltaCorrect_iff (P.trajMeasure hP φQ P_priv) Θ c φX rule δ).mp hcorr' θ' hθ')
  exact (binaryKL_le_klDiv_of_bounds
    (P.trajMeasure hP φQ P_priv θstar) (P.trajMeasure hP φQ P_priv θ')
    hE hδ₀ hδ₁ hprob_star hE').trans
    (klDiv_trajMeasure_le_mul_sup P hP φQ P_priv θstar θ')

/-- **Change-of-measure expected sample lower bound (`\label{eq:information-lower}`, real ratio
form)**: when all per-query KL divergences `KL(P_{θ★, q} ‖ P_{θ', q})` are finite and their
maximum over `q ∈ Q` is positive,
`kl(1 - δ, δ) / max_{q ∈ Q} KL(P_{θ★, q} ‖ P_{θ', q}) ≤ E_{θ★}[T]`. -/
theorem toReal_information_lower_bound {M : ℕ} {Q Ω_priv X : Type*} [MeasurableSpace Ω_priv]
    [Fintype Q] [Nonempty Q] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ' : θ' ∈ Θ) {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)} {xstar : X}
    (hxstar : xstar ∉ optimalDecisions c φX θ')
    {rule : Ω_priv × (Fin T → ℝ) → Option X}
    (hrule : Measurable[_, ⊤] rule)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - δ)
    (hprob_star : 1 - δ ≤ (P.trajMeasure hP φQ P_priv θstar).real {ω | rule ω = some xstar})
    (hcorr' : IsDeltaCorrect (P.trajMeasure hP φQ P_priv) Θ c φX rule δ)
    (hfin : ∀ q : Q, klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) ≠ ∞)
    (hKpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦
      (klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)).toReal) :
    (binaryKL ⟨1 - δ, by constructor <;> linarith⟩ ⟨δ, by constructor <;> linarith⟩).toReal /
      (Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦
        (klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)).toReal) ≤
      ∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar := by
  let f : Q → ℝ≥0∞ := fun q ↦
    klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)
  have hKmax_ne_top : Finset.univ.sup f ≠ ∞ := by
    rw [ne_eq, Finset.sup_eq_top_iff]
    rintro ⟨q, _, hq⟩
    exact hfin q hq
  have hKmax_toReal : (Finset.univ.sup f).toReal = Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦
      (f q).toReal := by
    refine le_antisymm ?_ ?_
    · have hsup_le : Finset.univ.sup f ≤
          ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦ (f q).toReal) := by
        refine Finset.sup_le fun q _ ↦ ?_
        have hfq : f q ≠ ∞ := hfin q
        rw [← ENNReal.ofReal_toReal hfq]
        exact ENNReal.ofReal_le_ofReal
          (Finset.le_sup' (fun q : Q ↦ (f q).toReal) (Finset.mem_univ q))
      have hsup_nonneg :
          0 ≤ Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦ (f q).toReal := by
        obtain ⟨q₀⟩ := ‹Nonempty Q›
        exact le_trans ENNReal.toReal_nonneg
          (Finset.le_sup' (fun q : Q ↦ (f q).toReal) (Finset.mem_univ q₀))
      simpa only [ENNReal.toReal_ofReal hsup_nonneg] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
    · refine Finset.sup'_le _ _ fun q _ ↦ ?_
      exact ENNReal.toReal_mono hKmax_ne_top (Finset.le_sup (Finset.mem_univ q))
  have hbound := information_lower_bound P hP φQ P_priv hθ' hxstar hrule hδ₀ hδ₁ hprob_star hcorr'
  have hrhs_ne_top :
      ENNReal.ofReal (∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar) *
        Finset.univ.sup f ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKmax_ne_top
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hbound
  have hexp_nonneg : 0 ≤ ∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar :=
    integral_nonneg fun ω ↦ Nat.cast_nonneg _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hexp_nonneg, hKmax_toReal] at htoReal
  exact (div_le_iff₀ hKpos).mpr htoReal

end InformationLowerBound

/-! ### 5. Closed-Form Gaussian Query KL Divergence -/

section GaussianQueryKL

/-- Finiteness of `klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)` whenever both
models have strictly positive query variance at `q`. -/
theorem klDiv_queryLaw_ne_top {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : Q)
    (hvstar : 0 < queryVar φQ θstar.2 q) (hv' : 0 < queryVar φQ θ'.2 q) :
    klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) ≠ ∞ := by
  rw [queryLaw_def, queryLaw_def, projLaw_def, projLaw_def, ← queryVar_def, ← queryVar_def]
  exact InformationTheory.klDiv_gaussianReal_ne_top
    (Real.toNNReal_pos.mpr hvstar).ne' (Real.toNNReal_pos.mpr hv').ne'

/-- **Closed-form Gaussian query KL divergence**: when both `θ★` and `θ'` have strictly positive
query variance at `q`,
`KL(P_{θ★, q} ‖ P_{θ', q}) = ½ (log(v'_q / v★_q) + v★_q / v'_q + (m★_q - m'_q)² / v'_q - 1)`. -/
theorem toReal_klDiv_queryLaw {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : Q)
    (hvstar : 0 < queryVar φQ θstar.2 q) (hv' : 0 < queryVar φQ θ'.2 q) :
    (klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)).toReal =
      2⁻¹ * (Real.log (queryVar φQ θ'.2 q / queryVar φQ θstar.2 q) +
        queryVar φQ θstar.2 q / queryVar φQ θ'.2 q +
        (queryMean φQ θstar.1 q - queryMean φQ θ'.1 q) ^ 2 / queryVar φQ θ'.2 q - 1) := by
  rw [queryLaw_def, queryLaw_def, projLaw_def, projLaw_def,
    ← queryMean_def, ← queryMean_def, ← queryVar_def, ← queryVar_def,
    InformationTheory.toReal_klDiv_gaussianReal
      (queryMean φQ θstar.1 q) (queryMean φQ θ'.1 q)
      (Real.toNNReal_pos.mpr hvstar).ne' (Real.toNNReal_pos.mpr hv').ne',
    Real.coe_toNNReal (queryVar φQ θstar.2 q) hvstar.le,
    Real.coe_toNNReal (queryVar φQ θ'.2 q) hv'.le, add_div]
  ring

/-- Extended-nonnegative closed form of `klDiv` between two nondegenerate Gaussian query laws. -/
theorem klDiv_queryLaw {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : Q)
    (hvstar : 0 < queryVar φQ θstar.2 q) (hv' : 0 < queryVar φQ θ'.2 q) :
    klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q) =
      ENNReal.ofReal (2⁻¹ * (Real.log (queryVar φQ θ'.2 q / queryVar φQ θstar.2 q) +
        queryVar φQ θstar.2 q / queryVar φQ θ'.2 q +
        (queryMean φQ θstar.1 q - queryMean φQ θ'.1 q) ^ 2 / queryVar φQ θ'.2 q - 1)) := by
  rw [← toReal_klDiv_queryLaw φQ θstar θ' q hvstar hv',
    ENNReal.ofReal_toReal (klDiv_queryLaw_ne_top φQ θstar θ' q hvstar hv')]

/-- Gaussian specialization of `toReal_information_lower_bound` using `klDiv_queryLaw_ne_top`
under positive query variances `queryVar φQ θstar.2 q > 0` and `queryVar φQ θ'.2 q > 0`. -/
theorem toReal_information_lower_bound_gaussian {M : ℕ} {Q Ω_priv X : Type*}
    [MeasurableSpace Ω_priv] [Fintype Q] [Nonempty Q] {T : ℕ}
    (P : AdaptiveProtocol Q Ω_priv T) (hP : P.IsMeasurable)
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (P_priv : Measure Ω_priv) [IsProbabilityMeasure P_priv]
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar θ' : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ' : θ' ∈ Θ) {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)} {xstar : X}
    (hxstar : xstar ∉ optimalDecisions c φX θ')
    {rule : Ω_priv × (Fin T → ℝ) → Option X}
    (hrule : Measurable[_, ⊤] rule)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - δ)
    (hprob_star : 1 - δ ≤ (P.trajMeasure hP φQ P_priv θstar).real {ω | rule ω = some xstar})
    (hcorr' : IsDeltaCorrect (P.trajMeasure hP φQ P_priv) Θ c φX rule δ)
    (hvstar : ∀ q : Q, 0 < queryVar φQ θstar.2 q) (hv' : ∀ q : Q, 0 < queryVar φQ θ'.2 q)
    (hKpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦
      (klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)).toReal) :
    (binaryKL ⟨1 - δ, by constructor <;> linarith⟩ ⟨δ, by constructor <;> linarith⟩).toReal /
      (Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦
        (klDiv (queryLaw φQ θstar.1 θstar.2 q) (queryLaw φQ θ'.1 θ'.2 q)).toReal) ≤
      ∫ ω, (P.totalSamples ω : ℝ) ∂P.trajMeasure hP φQ P_priv θstar :=
  toReal_information_lower_bound P hP φQ P_priv hθ' hxstar hrule hδ₀ hδ₁ hprob_star hcorr'
    (fun q ↦ klDiv_queryLaw_ne_top φQ θstar θ' q (hvstar q) (hv' q)) hKpos

end GaussianQueryKL

/-! ### 6. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `Fin 2` witness verifying joint consistency of `SequentialProtocol`,
`AdaptiveProtocol`, `IsMeasurable`, `trajMeasure`, `theorem_two_necessary_abstention`,
`sum_queryCount_eq_totalSamples`, `klDiv_trajMeasure_eq`, `toReal_klDiv_queryLaw`, and
`toReal_information_lower_bound_gaussian`. -/
theorem abstentionAndInformation_fin_two_witness :
    let seqP : SequentialProtocol (Fin 3) Bool ({(0 : Fin 3), 2}) 2 :=
      { nextQuery
          | ⟨0, _⟩ => fun p ↦ if p.1 then ⟨0, Or.inl rfl⟩ else ⟨2, Or.inr rfl⟩
          | ⟨1, _⟩ => fun p ↦ if 0 ≤ p.2 0 then ⟨0, Or.inl rfl⟩ else ⟨2, Or.inr rfl⟩ }
    let adpP : AdaptiveProtocol (Fin 3) Bool 2 :=
      { active
          | ⟨0, _⟩ => fun _ ↦ true
          | ⟨1, _⟩ => fun p ↦ if p.1 = true ∧ 0 ≤ p.2 0 then true else false
        nextQuery
          | ⟨0, _⟩ => fun _ ↦ 1
          | ⟨1, _⟩ => fun p ↦ if 0 ≤ p.2 0 then 0 else 2 }
    let φX : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun x ↦
      if x = 0 then EuclideanSpace.single 0 (1 : ℝ)
      else (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)
    let φQ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun q ↦
      if q = 0 then EuclideanSpace.single 0 (1 : ℝ)
      else if q = 1 then EuclideanSpace.single 1 (1 : ℝ)
      else (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let θ₀ : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ := (0, 1)
    let θ₁ : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
      (EuclideanSpace.single 1 (8 : ℝ), 1)
    let Θ : Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) := {θ₀, θ₁}
    let P_priv : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let rule_abs : Bool × (Fin 2 → ℝ) → Option (Fin 2) := fun _ ↦ none
    let rule_inf : Bool × (Fin 2 → ℝ) → Option (Fin 2) := fun ω ↦
      if ω.2 0 ≤ 4 then some 0 else some 1
    seqP.IsMeasurable ∧ adpP.IsMeasurable ∧
      optimalDecisions 1 φX θ₀ = {0} ∧ optimalDecisions 1 φX θ₁ = {1} ∧
      (∀ ω : Bool × (Fin 2 → ℝ), ∑ q : Fin 3, adpP.queryCount q ω = adpP.totalSamples ω) ∧
      (∀ hSeq : seqP.IsMeasurable,
        IsDeltaCorrect (seqP.trajMeasure hSeq φQ P_priv) Θ 1 φX rule_abs (1 / 10) ∧
        1 - 2 * (1 / 10 : ℝ) ≤ (seqP.trajMeasure hSeq φQ P_priv θ₀).real {ω | rule_abs ω = none} ∧
        1 - 2 * (1 / 10 : ℝ) ≤ (seqP.trajMeasure hSeq φQ P_priv θ₁).real {ω | rule_abs ω = none}) ∧
      (klDiv (queryLaw φQ θ₀.1 θ₀.2 1) (queryLaw φQ θ₁.1 θ₁.2 1)).toReal = 32 ∧
      (∀ hAdp : adpP.IsMeasurable,
        IsDeltaCorrect (adpP.trajMeasure hAdp φQ P_priv) Θ 1 φX rule_inf (1 / 4) ∧
        klDiv (adpP.trajMeasure hAdp φQ P_priv θ₀) (adpP.trajMeasure hAdp φQ P_priv θ₁) =
        ∑ q : Fin 3,
          (∫⁻ ω, (adpP.queryCount q ω : ℝ≥0∞) ∂adpP.trajMeasure hAdp φQ P_priv θ₀) *
            klDiv (queryLaw φQ θ₀.1 θ₀.2 q) (queryLaw φQ θ₁.1 θ₁.2 q)) ∧
      (∀ hAdp : adpP.IsMeasurable,
        (binaryKL ⟨1 - (1 / 4 : ℝ), by norm_num⟩ ⟨1 / 4, by norm_num⟩).toReal /
          (Finset.univ.sup' Finset.univ_nonempty fun q : Fin 3 ↦
            (klDiv (queryLaw φQ θ₀.1 θ₀.2 q) (queryLaw φQ θ₁.1 θ₁.2 q)).toReal) ≤
          ∫ ω, (adpP.totalSamples ω : ℝ) ∂adpP.trajMeasure hAdp φQ P_priv θ₀) := by
  intro seqP adpP φX φQ θ₀ θ₁ Θ P_priv rule_abs rule_inf
  have hSeq : seqP.IsMeasurable := by
    intro t
    let mS : MeasurableSpace ({(0 : Fin 3), 2} : Set (Fin 3)) := ⊤
    rcases t with ⟨_ | _ | _, ht⟩
    · exact Measurable.ite (measurable_fst (measurableSet_singleton true))
        measurable_const measurable_const
    · exact Measurable.ite
        (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd))
        measurable_const measurable_const
    · omega
  have hAdp : adpP.IsMeasurable := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases t with ⟨_ | _ | _, ht⟩
      · exact measurable_const
      · exact Measurable.ite ((measurable_fst (measurableSet_singleton true)).inter
          (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)))
          measurable_const measurable_const
      · omega
    · let mQ : MeasurableSpace (Fin 3) := ⊤
      rcases t with ⟨_ | _ | _, ht⟩
      · exact measurable_const
      · exact Measurable.ite
          (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd))
          measurable_const measurable_const
      · omega
  have hpv1 : ∀ w : EuclideanSpace ℝ (Fin 2),
      projVar (1 : Matrix (Fin 2) (Fin 2) ℝ) w = ⟪w, w⟫_ℝ := fun w ↦ by
    rw [projVar_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Fin.sum_univ_two, pow_two]
  have hm0 : ∀ θ ∈ Θ, queryMean φQ θ.1 0 = 0 ∧ queryVar φQ θ.2 0 = 1 := by
    intro θ hθ
    rcases hθ with rfl | rfl <;>
    · simp only [queryMean_apply, queryVar_def, φQ, θ₀, θ₁, hpv1]
      simp [EuclideanSpace.inner_single_left]
  have hm2 : ∀ θ ∈ Θ, queryMean φQ θ.1 2 = 0 ∧ queryVar φQ θ.2 2 = 4 := by
    intro θ hθ
    rcases hθ with rfl | rfl <;>
    · simp only [queryMean_apply, queryVar_def, φQ, θ₀, θ₁, hpv1]
      refine ⟨by simp [inner_smul_left, EuclideanSpace.inner_single_left], ?_⟩
      simp only [Fin.reduceEq, ↓reduceIte, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left]
      norm_num
  have hlaw_S : ∀ q ∈ ({(0 : Fin 3), 2} : Set (Fin 3)),
      queryLaw φQ θ₀.1 θ₀.2 q = queryLaw φQ θ₁.1 θ₁.2 q := by
    intro q hq
    rcases hq with rfl | rfl
    · obtain ⟨h0a, h0b⟩ := hm0 θ₀ (Or.inl rfl)
      obtain ⟨h1a, _⟩ := hm0 θ₁ (Or.inr rfl)
      simp_rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def]
      rw [h0a, h0b, h1a]
    · obtain ⟨h0a, h0b⟩ := hm2 θ₀ (Or.inl rfl)
      obtain ⟨h1a, _⟩ := hm2 θ₁ (Or.inr rfl)
      simp_rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def]
      rw [h0a, h0b, h1a]
  have h5 : projVar (1 : Matrix (Fin 2) (Fin 2) ℝ) (φX 1) = 5 := by
    rw [hpv1]
    simp only [φX, one_ne_zero, ↓reduceIte, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, EuclideanSpace.inner_single_left]
    norm_num
  have hopt₀ : optimalDecisions 1 φX θ₀ = {0} := by
    rw [isUniqueOptimalDecision_iff]
    intro z hz
    fin_cases z
    · exact absurd rfl hz
    · change droRisk 1 θ₀.1 θ₀.2 (φX 0) < droRisk 1 θ₀.1 θ₀.2 (φX 1)
      have hr0 : droRisk 1 θ₀.1 θ₀.2 (φX 0) = 1 := by
        simp [φX, θ₀]
      have hr1 : droRisk 1 θ₀.1 θ₀.2 (φX 1) = Real.sqrt 5 := by
        rw [droRisk_def, show θ₀.2 = 1 from rfl, h5]
        simp [projMean_apply, θ₀]
      rw [hr0, hr1]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hopt₁ : optimalDecisions 1 φX θ₁ = {1} := by
    rw [isUniqueOptimalDecision_iff]
    intro z hz
    fin_cases z
    · change droRisk 1 θ₁.1 θ₁.2 (φX 1) < droRisk 1 θ₁.1 θ₁.2 (φX 0)
      have hr0 : droRisk 1 θ₁.1 θ₁.2 (φX 0) = 1 := by
        simp [φX, θ₁, EuclideanSpace.inner_single_left]
      have hr1 : droRisk 1 θ₁.1 θ₁.2 (φX 1) = -8 + Real.sqrt 5 := by
        rw [droRisk_def, show θ₁.2 = 1 from rfl, h5]
        simp [projMean_apply, φX, θ₁, inner_sub_left, inner_smul_left,
          EuclideanSpace.inner_single_left]
      rw [hr0, hr1]
      have hsqrt5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    · exact absurd rfl hz
  have hdisj : Disjoint (optimalDecisions 1 φX θ₀) (optimalDecisions 1 φX θ₁) := by
    rw [hopt₀, hopt₁]; simp
  have habs := theorem_two_necessary_abstention seqP hSeq φQ P_priv (Or.inl rfl) (Or.inr rfl)
    hlaw_S (measurable_const : Measurable[_, ⊤] rule_abs) hdisj
    (isDeltaCorrect_const_none _ Θ 1 φX (δ := 1 / 10) (by norm_num))
  have hvar1₀ : queryVar φQ θ₀.2 1 = 1 := by simp [φQ, θ₀]
  have hvar1₁ : queryVar φQ θ₁.2 1 = 1 := by simp [φQ, θ₁]
  have hm1₀ : queryMean φQ θ₀.1 1 = 0 := by simp [queryMean_apply, φQ, θ₀]
  have hm1₁ : queryMean φQ θ₁.1 1 = 8 := by
    simp [queryMean_apply, φQ, θ₁, EuclideanSpace.inner_single_left]
  have hkl32 : (klDiv (queryLaw φQ θ₀.1 θ₀.2 1) (queryLaw φQ θ₁.1 θ₁.2 1)).toReal = 32 := by
    rw [toReal_klDiv_queryLaw φQ θ₀ θ₁ 1 (by linarith) (by linarith),
      hvar1₀, hm1₀, hm1₁]
    norm_num
  have hlaw_y0 : ∀ θ, HasLaw (fun ω : Bool × (Fin 2 → ℝ) ↦ ω.2 0)
      (queryLaw φQ θ.1 θ.2 1) (adpP.trajMeasure hAdp φQ P_priv θ) := by
    intro θ
    refine ⟨((measurable_pi_apply 0).comp measurable_snd).aemeasurable, ?_⟩
    let f1 : Bool × (Fin 1 → ℝ) → ℝ := fun q ↦ q.2 0
    have hf1_meas : Measurable f1 := (measurable_pi_apply 0).comp measurable_snd
    have hm1 : (adpP.trajMeasure hAdp φQ P_priv θ).map (projPrefix 1 (by omega)) =
        adpP.prefixMeasure hAdp φQ P_priv θ 1 (by omega) :=
      map_projPrefix_prefixMeasure adpP hAdp φQ P_priv θ 2 1 (by omega) le_rfl
    have hstep0 : adpP.stepKernel hAdp φQ θ ⟨0, by decide⟩ =
        Kernel.const (Bool × (Fin 0 → ℝ)) (queryLaw φQ θ.1 θ.2 1) := by
      ext p s; rw [AdaptiveProtocol.stepKernel_apply]; rfl
    have : IsProbabilityMeasure (adpP.prefixMeasure hAdp φQ P_priv θ 0 (by omega)) :=
      adpP.isProbabilityMeasure_prefixMeasure hAdp φQ P_priv θ 0 (by omega)
    have hcomp2 : f1 ∘ appendStep 0 = Prod.snd := by
      ext ⟨⟨priv, hist⟩, y⟩
      change Fin.snoc (α := fun _ ↦ ℝ) hist y 0 = y
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rw [show (fun ω : Bool × (Fin 2 → ℝ) ↦ ω.2 0) = f1 ∘ projPrefix 1 (by omega) from rfl,
      ← Measure.map_map hf1_meas (measurable_projPrefix 1 (by omega)), hm1,
      AdaptiveProtocol.prefixMeasure, hstep0, Measure.compProd_const,
      Measure.map_map hf1_meas (appendStep 0).measurable, hcomp2]
    exact Measure.snd_prod
  have hsg_id : HasSubgaussianMGF id (1 : ℝ≥0) (gaussianReal 0 1) :=
    { integrable_exp_mul := fun t ↦ by
        simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
      mgf_le := fun t ↦ by simp [mgf_id_gaussianReal] }
  have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 4 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (4 : ℝ) ≤ Real.exp 8 := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := by gcongr
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hp0_tail : (adpP.trajMeasure hAdp φQ P_priv θ₀).real {ω | 4 < ω.2 0} ≤ 1 / 4 := by
    have hlaw₀ := hlaw_y0 θ₀
    rw [show queryLaw φQ θ₀.1 θ₀.2 1 = gaussianReal 0 1 by
      rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def, hm1₀, hvar1₀]; simp] at hlaw₀
    have hsg₀ : HasSubgaussianMGF (fun ω : Bool × (Fin 2 → ℝ) ↦ ω.2 0) (1 : ℝ≥0)
        (adpP.trajMeasure hAdp φQ P_priv θ₀) :=
      (HasSubgaussianMGF.id_map_iff hlaw₀.aemeasurable).mp (hlaw₀.map_eq ▸ hsg_id)
    have hle := (measureReal_mono (s₁ := {ω : Bool × (Fin 2 → ℝ) | 4 < ω.2 0})
      (s₂ := {ω : Bool × (Fin 2 → ℝ) | 4 ≤ ω.2 0}) (fun _ h ↦ show 4 ≤ _ from le_of_lt h)
      (measure_ne_top _ _)).trans (hsg₀.measure_ge_le (by norm_num : (0 : ℝ) ≤ 4))
    refine hle.trans ?_
    convert hexp8 using 2
    norm_num
  have hp1_tail : (adpP.trajMeasure hAdp φQ P_priv θ₁).real {ω | ω.2 0 ≤ 4} ≤ 1 / 4 := by
    have hshift : HasLaw (fun ω : Bool × (Fin 2 → ℝ) ↦ ω.2 0 - 8) (gaussianReal 0 1)
        (adpP.trajMeasure hAdp φQ P_priv θ₁) := by
      have hlaw₁ := hlaw_y0 θ₁
      rw [show queryLaw φQ θ₁.1 θ₁.2 1 = gaussianReal 8 1 by
        rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def, hm1₁, hvar1₁]
        simp] at hlaw₁
      have h1 := (⟨by fun_prop, rfl⟩ : HasLaw (fun x : ℝ ↦ x - 8)
        ((gaussianReal 8 1).map (fun x : ℝ ↦ x - 8)) (gaussianReal 8 1)).comp hlaw₁
      rwa [gaussianReal_map_sub_const, sub_self] at h1
    have hsg₁ : HasSubgaussianMGF (fun ω : Bool × (Fin 2 → ℝ) ↦ ω.2 0 - 8) (1 : ℝ≥0)
        (adpP.trajMeasure hAdp φQ P_priv θ₁) :=
      (HasSubgaussianMGF.id_map_iff hshift.aemeasurable).mp (hshift.map_eq ▸ hsg_id)
    have hle := (measureReal_mono (s₁ := {ω : Bool × (Fin 2 → ℝ) | ω.2 0 ≤ 4})
      (s₂ := {ω : Bool × (Fin 2 → ℝ) | 4 ≤ -(ω.2 0 - 8)}) (fun ω h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢; linarith)
      (measure_ne_top _ _)).trans (hsg₁.neg.measure_ge_le (by norm_num : (0 : ℝ) ≤ 4))
    refine hle.trans ?_
    convert hexp8 using 2
    norm_num
  have hrule_inf : Measurable[_, ⊤] rule_inf :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
      measurable_const measurable_const
  have hprob_star : 1 - (1 / 4 : ℝ) ≤
      (adpP.trajMeasure hAdp φQ P_priv θ₀).real {ω | rule_inf ω = some 0} := by
    have hcompl : {ω : Bool × (Fin 2 → ℝ) | rule_inf ω = some 0}ᶜ = {ω | 4 < ω.2 0} := by
      ext ω; simp [rule_inf, not_le]
    have huniv : (adpP.trajMeasure hAdp φQ P_priv θ₀).real Set.univ ≤
        (adpP.trajMeasure hAdp φQ P_priv θ₀).real {ω | rule_inf ω = some 0} +
        (adpP.trajMeasure hAdp φQ P_priv θ₀).real {ω | rule_inf ω = some 0}ᶜ :=
      (measureReal_mono (fun x _ ↦ em _) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [probReal_univ, hcompl] at huniv
    linarith
  have hcorr_inf : IsDeltaCorrect (adpP.trajMeasure hAdp φQ P_priv) Θ 1 φX rule_inf (1 / 4) := by
    rw [isDeltaCorrect_iff]
    intro θ hθ
    rcases hθ with rfl | rfl
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hp0_tail
      rintro ω ⟨x, hx, hnx⟩
      rw [hopt₀, Set.mem_singleton_iff] at hnx
      dsimp [rule_inf] at hx
      split_ifs at hx with hle
      · exact False.elim (hnx (Option.some.inj hx).symm)
      · exact not_le.mp hle
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hp1_tail
      rintro ω ⟨x, hx, hnx⟩
      rw [hopt₁, Set.mem_singleton_iff] at hnx
      dsimp [rule_inf] at hx
      split_ifs at hx with hle
      · exact hle
      · exact False.elim (hnx (Option.some.inj hx).symm)
  have hinfo := toReal_information_lower_bound_gaussian adpP hAdp φQ P_priv (Or.inr rfl)
    (by rw [hopt₁]; simp) hrule_inf (by norm_num) (by norm_num) hprob_star hcorr_inf
    (fun q ↦ by
      fin_cases q <;> dsimp only [Fin.mk_one, Fin.zero_eta] <;> simp [φQ, θ₀])
    (fun q ↦ by
      fin_cases q <;> dsimp only [Fin.mk_one, Fin.zero_eta] <;> simp [φQ, θ₁])
    (by
      have hsup : (klDiv (queryLaw φQ θ₀.1 θ₀.2 1) (queryLaw φQ θ₁.1 θ₁.2 1)).toReal ≤
          Finset.univ.sup' Finset.univ_nonempty fun q : Fin 3 ↦
            (klDiv (queryLaw φQ θ₀.1 θ₀.2 q) (queryLaw φQ θ₁.1 θ₁.2 q)).toReal :=
        Finset.le_sup' (fun q : Fin 3 ↦
          (klDiv (queryLaw φQ θ₀.1 θ₀.2 q) (queryLaw φQ θ₁.1 θ₁.2 q)).toReal)
          (Finset.mem_univ 1)
      linarith)
  refine ⟨hSeq, hAdp, hopt₀, hopt₁, fun ω ↦ adpP.sum_queryCount_eq_totalSamples ω,
    fun hSeq' ↦ Subsingleton.elim hSeq' hSeq ▸
      ⟨isDeltaCorrect_const_none _ Θ 1 φX (δ := 1 / 10) (by norm_num), habs⟩,
    hkl32,
    fun hAdp' ↦ ⟨Subsingleton.elim hAdp' hAdp ▸ hcorr_inf,
      klDiv_trajMeasure_eq adpP hAdp' φQ P_priv θ₀ θ₁⟩,
    fun hAdp' ↦ Subsingleton.elim hAdp' hAdp ▸ hinfo⟩

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493
