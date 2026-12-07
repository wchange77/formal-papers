module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.CsvrgConvergence
public import Papers.arxiv_2406_04731.FirstOrderRealization

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Headline Continual Finite-Sum Minimization Guarantees and Lower-Bound Corollaries

Unifies the `FirstOrderMethod` realizations (`FirstOrderRealization`) with the multi-stage `CSVRG`
convergence and complexity analysis (`CsvrgConvergence`) and completes the joint product-measure
and general-initialization corollaries of the lower-bound construction (`LowerBound`) from
`arXiv:2406.04731v1`.

## Main declarations

* **Headline `FirstOrderMethod` guarantees for `CSVRG`**:
  `foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs`,
  `foComplexity_csvrgFirstOrderMethod_le`,
  `exists_csvrg_firstOrderMethod`,
  `exists_uniform_csvrg_firstOrderMethod`,
  `exists_csvrg_firstOrderMethod_continual_regime`,
  `exists_csvrg_firstOrderMethod_paper_of_one_le_two_mul`.
* **Lower-bound stage-iterate, joint-probability, and general-initialization corollaries**:
  `iterates_coord_one_eq_zero_of_unqueried`,
  `prob_prod_unqueried_gt_half`,
  `prob_prod_output_coord_one_eq_zero_gt_half`,
  `eventually_exists_hard_instance_of_isLittleO_of_forall_init`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/prelims.tex` (`\label{thm:1}`, lines 23–26) and
  `appendix_updated/ConstantApproxSeq.tex` (`\label{app:const-approx}`, lines 1–18):
  `exists_csvrg_firstOrderMethod`, `exists_uniform_csvrg_firstOrderMethod`,
  `exists_csvrg_firstOrderMethod_continual_regime`.
* `sections_updated/Algorithm.tex` (`\label{l:FOs}`, lines 83–92) and
  `appendix_updated/OmittedProofs.tex` (`\label{app:complex}`, lines 17–21):
  `foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs`,
  `foComplexity_csvrgFirstOrderMethod_le`,
  `exists_csvrg_firstOrderMethod_paper_of_one_le_two_mul`.
* `appendix_updated/lowerBound2.tex` (`\label{thm:lowerbound}`, and unlabelled Corollary at
  lines 231–234):
  `iterates_coord_one_eq_zero_of_unqueried`,
  `prob_prod_unqueried_gt_half`,
  `prob_prod_output_coord_one_eq_zero_gt_half`,
  `eventually_exists_hard_instance_of_isLittleO_of_forall_init`.

## Formalization Notes

None (inherits the repaired step-count schedule `csvrgSteps` documented in `CsvrgConvergence` and
the strict stage-query threshold `< (i - 1) / 2` documented in `LowerBound`).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### Headline `FirstOrderMethod` guarantees for `CSVRG` -/

section CsvrgFirstOrderSynthesis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `1 ≤ n`, the formal `FirstOrderMethod.foComplexity` of `csvrgFirstOrderMethod` coincides
with `csvrgRealizedFOs`. -/
@[simp, grind =]
theorem foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs {n : ℕ} (hn : 1 ≤ n) (D : Set H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) :
    (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).foComplexity =
      csvrgRealizedFOs μ L G ε α T n := by
  rw [foComplexity_csvrgFirstOrderMethod hn, csvrgRealizedFOs_def]

/-- Cumulative first-order oracle bound stated directly on
`(csvrgFirstOrderMethod (n := n) D μ L G ε α (csvrgSteps μ L G ε) x₀).foComplexity` for any
`(μ, L, G)` continual component sequence on a nontrivial domain `D` (`1 ≤ n`, `0 < ε`, `0 < α`). -/
theorem foComplexity_csvrgFirstOrderMethod_le {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hn : 1 ≤ n) (hε : 0 < ε) (hα : 0 < α) (x₀ : H) :
    (csvrgFirstOrderMethod (n := n) D μ L G ε α (csvrgSteps μ L G ε) x₀).foComplexity ≤
      3 * (∑ i ∈ Finset.Icc 1 n, csvrgSteps μ L G ε i) +
        2 * n * Nat.ceil (Real.log (n : ℝ) / α) := by
  have hf₀ := hf ⟨0, by omega⟩
  rw [foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs hn]
  exact csvrgRealizedFOs_le hn hf₀.mu_pos (hf₀.le_smooth_of_nontrivial hD_nt)
    (hf₀.lip_pos_of_nontrivial hD_nt) hε hα

/-- Existential `FirstOrderMethod` formulation of the main `CSVRG` guarantee: for
any `(μ, L, G)` continual component sequence on a compact nontrivial domain `D` (`2 ≤ n`, `0 < ε`,
`x₀ ∈ D`), there exists a valid continual first-order method `A` initialized at `x₀` achieving
expected continual `ε`-optimality under `csvrgMeasure` with explicit non-asymptotic FO complexity
bound. -/
theorem exists_csvrg_firstOrderMethod {n : ℕ} {D : Set H} {μ L G ε : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D) (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    ∃ A : FirstOrderMethod (CsvrgSampleSpace n (csvrgSteps μ L G ε)) H n,
      IsFirstOrderMethodOn D A ∧
        (∀ ω, A.initPoint ω = x₀) ∧
        IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgSteps μ L G ε)) D f ε
          (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
        (A.foComplexity : ℝ) ≤
          94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
              ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
            6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
            2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
            2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
  let A := csvrgFirstOrderMethod (n := n) D μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) x₀
  refine ⟨A,
    isFirstOrderMethodOn_csvrgFirstOrderMethod_of_components hD_comp.isClosed hD_nt hf
      (by omega) hx₀,
    fun ω ↦ csvrgFirstOrderMethod_initPoint D μ L G ε _ _ x₀ ω, ?_⟩
  dsimp only [A]
  simp only [csvrgFirstOrderMethod_output,
    foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs (by omega : 1 ≤ n)]
  exact csvrg_continual_guarantees hD_comp hD_nt hf hn hε hx₀

/-- Instance-oblivious existential `FirstOrderMethod` realization of `CSVRG`: a single continual
first-order method `A` depending only on `(D, μ, L, G, ε, x₀)` (`IsCompact D`, `Convex ℝ D`,
`D.Nontrivial`, `0 < μ ≤ L`, `2 ≤ n`, `0 < ε`, `x₀ ∈ D`) is valid on `D` and simultaneously
achieves expected continual `ε`-optimality and the explicit FO complexity bound across every
`(μ, L, G)` component family `f : Fin n → H → ℝ`. -/
theorem exists_uniform_csvrg_firstOrderMethod {n : ℕ} {D : Set H}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (hD_nt : D.Nontrivial)
    (μ L G : ℝ) (hμ : 0 < μ) (hμL : μ ≤ L) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    ∃ A : FirstOrderMethod (CsvrgSampleSpace n (csvrgSteps μ L G ε)) H n,
      IsFirstOrderMethodOn D A ∧
        (∀ ω, A.initPoint ω = x₀) ∧
        ∀ f : Fin n → H → ℝ,
          (∀ j : Fin n, IsContinualComponent D μ L G (f j)) →
          IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgSteps μ L G ε)) D f ε
              (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
            (A.foComplexity : ℝ) ≤
              94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
                  ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
                6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
                2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
                2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
  let A := csvrgFirstOrderMethod (n := n) D μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) x₀
  refine ⟨A, isFirstOrderMethodOn_csvrgFirstOrderMethod hD_comp.isClosed hD_conv hμ hμL hx₀,
    fun ω ↦ csvrgFirstOrderMethod_initPoint D μ L G ε _ _ x₀ ω, fun f hf ↦ ?_⟩
  dsimp only [A]
  simp only [csvrgFirstOrderMethod_output,
    foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs (by omega : 1 ≤ n)]
  exact csvrg_continual_guarantees hD_comp hD_nt hf hn hε hx₀

/-- Pure two-term continual-regime `FirstOrderMethod` guarantee: when the
constant-overhead and linear-condition terms are dominated by the leading `n * log n / ε ^ (1 / 3)`
term, `csvrgFirstOrderMethod` achieves expected continual `ε`-optimality with
`A.foComplexity ≤ 6480 * (L^(2/3) * G^(2/3) / μ * (n * log n / ε^(1/3)) +
L^2 * G / μ^(5/2) * (log n / √ε))`. -/
theorem exists_csvrg_firstOrderMethod_continual_regime {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D) (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D)
    (hreg₁ : L ^ 2 * G ^ 2 / (μ ^ 3 * ε) ≤
      L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)))
    (hreg₂ : L ^ 2 / μ ^ 2 ≤
      L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * (Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) :
    ∃ A : FirstOrderMethod (CsvrgSampleSpace n (csvrgSteps μ L G ε)) H n,
      IsFirstOrderMethodOn D A ∧
        (∀ ω, A.initPoint ω = x₀) ∧
        IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgSteps μ L G ε)) D f ε
          (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
        (A.foComplexity : ℝ) ≤
          6480 *
            (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
                ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)) +
              L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) := by
  let A := csvrgFirstOrderMethod (n := n) D μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) x₀
  refine ⟨A,
    isFirstOrderMethodOn_csvrgFirstOrderMethod_of_components hD_comp.isClosed hD_nt hf
      (by omega) hx₀,
    fun ω ↦ csvrgFirstOrderMethod_initPoint D μ L G ε _ _ x₀ ω, ?_, ?_⟩
  · dsimp only [A]
    simp only [csvrgFirstOrderMethod_output]
    exact csvrg_isExpectedEpsOptimalContinualSeq hD_comp hf hε hx₀
  · dsimp only [A]
    rw [foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs (by omega : 1 ≤ n)]
    exact csvrg_fo_complexity_continual_regime_le hD_nt hf hn hε hreg₁ hreg₂

/-- `FirstOrderMethod` guarantee under the un-repaired step schedule `csvrgStepsPaper` in the
large-`α` regime `1 ≤ 2 * csvrgAlpha μ L G ε` where no early-stage snapshot lag occurs. -/
theorem exists_csvrg_firstOrderMethod_paper_of_one_le_two_mul {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D) (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) (hα : 1 ≤ 2 * csvrgAlpha μ L G ε) :
    ∃ A : FirstOrderMethod (CsvrgSampleSpace n (csvrgStepsPaper μ L G ε)) H n,
      IsFirstOrderMethodOn D A ∧
        (∀ ω, A.initPoint ω = x₀) ∧
        IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgStepsPaper μ L G ε)) D f ε
          (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
        (A.foComplexity : ℝ) ≤
          94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
              ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
            6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
            2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
            2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
  set α := csvrgAlpha μ L G ε
  let A := csvrgFirstOrderMethod (n := n) D μ L G ε α (csvrgStepsPaper μ L G ε) x₀
  have hf₀ := hf ⟨0, by omega⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hL : 0 ≤ L := hf₀.smooth_nonneg
  have hG : 0 ≤ G := hf₀.lip_nonneg
  have hle_steps : ∀ i, csvrgStepsPaper μ L G ε i ≤ csvrgSteps μ L G ε i := fun i ↦ by
    rw [csvrgStepsPaper_def, csvrgSteps_def]
    refine Nat.ceil_mono ?_
    have hextra : 0 ≤ 576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) := by positivity
    linarith
  have hfo_mono :
      csvrgRealizedFOs μ L G ε α (csvrgStepsPaper μ L G ε) n ≤
        csvrgRealizedFOs μ L G ε α (csvrgSteps μ L G ε) n := by
    rw [csvrgRealizedFOs_def, csvrgRealizedFOs_def]
    exact Nat.add_le_add_left
      (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hle_steps i)) _) _
  refine ⟨A,
    isFirstOrderMethodOn_csvrgFirstOrderMethod_of_components hD_comp.isClosed hD_nt hf
      (by omega) hx₀,
    fun ω ↦ csvrgFirstOrderMethod_initPoint D μ L G ε _ _ x₀ ω, ?_, ?_⟩
  · dsimp only [A]
    simp only [csvrgFirstOrderMethod_output]
    exact csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul hD_comp hf hε hα hx₀
  · dsimp only [A]
    rw [foComplexity_csvrgFirstOrderMethod_eq_csvrgRealizedFOs (by omega : 1 ≤ n)]
    exact (Nat.cast_le.mpr hfo_mono).trans (csvrg_fo_complexity_le hD_nt hf hn hε)

end CsvrgFirstOrderSynthesis

/-! ### Lower-bound stage-iterate, joint-probability, and general-initialization corollaries -/

section LowerBoundSynthesis

/-- Stage-`i` intermediate-iterate coordinate-vanishing corollary (`lowerBound2.tex`, lines
231–234): when component `k` is never queried during stage `i` (`2 ≤ i ≤ n`), every stage-`i`
iterate `A.iterates (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω` (`1 ≤ t ≤ A.numRounds i`) of a
zero-initialized natural method `A` on `unitHypercube 2` has vanishing second coordinate
(`x 1 = 0`). -/
theorem iterates_coord_one_eq_zero_of_unqueried {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hunq : ∀ t ∈ Finset.Icc 1 (A.numRounds i),
      ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω, q.2.1 + 1 ≠ k) :
    ∀ t ∈ Finset.Icc 1 (A.numRounds i),
      A.iterates (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω 1 = 0 := by
  let g := fun ℓ : Fin n ↦ gradient (hardFamily i k ℓ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {v | v 1 = 0}
      add_mem' := fun {a b} ha hb ↦ by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by change c * a 1 = 0; rw [ha, mul_zero] }
  have hgrad_zero : ∀ {ℓ : Fin n} {x : EuclideanSpace ℝ (Fin 2)},
      ℓ.1 + 1 ≠ k → x 1 = 0 → g ℓ x 1 = 0 := by
    intro ℓ x hℓk hx1
    dsimp only [g]
    rw [hardFamily_def, ite_eq_right hℓk]
    split_ifs
    · rw [(gradient_hardShiftQuad_apply x).2, hx1, mul_zero]
    · rw [gradient_hardBaseQuad, PiLp.smul_apply, smul_eq_mul, hx1, mul_zero]
  have hiter : ∀ t, 1 ≤ t → t ≤ A.numRounds i → A.iterates g i t ω ∈ V := by
    intro t ht₁ hti
    induction t using Nat.strong_induction_on with
    | ind t iht =>
      have hpp : A.previousPoints g i (t - 1) ω ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro x hx
        rw [FirstOrderMethod.mem_previousPoints_iff] at hx
        rcases hx with rfl | ⟨m, ⟨hm₁, hmi⟩, τ, ⟨hτ₁, hτm⟩, rfl⟩ | ⟨τ, ⟨hτ₁, _⟩, rfl⟩
        · change A.initPoint ω 1 = 0; rw [hinit]; rfl
        · change A.iterates g m τ ω 1 = 0
          rw [(iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin k hm₁ hmi).2 τ hτ₁ hτm]
          rfl
        · exact iht τ (by omega) hτ₁ (by omega)
      obtain ⟨hq_prev, v, hv_span, hv_eq⟩ := (hA.2 g ω i (by omega) hin).1 t ht₁ hti
      have hsub : ((⋃ q ∈ A.queries g i t ω, {g q.2 q.1}) ∪ A.previousPoints g i (t - 1) ω) ⊆
          (V : Set (EuclideanSpace ℝ (Fin 2))) := by
        rintro x (hxq | hxpp)
        · simp only [mem_iUnion, mem_singleton_iff] at hxq
          obtain ⟨q, hq, rfl⟩ := hxq
          exact hgrad_zero (hunq t (Finset.mem_Icc.mpr ⟨ht₁, hti⟩) q hq) (hpp (hq_prev q hq).2)
        · exact hpp hxpp
      change A.iterates g i t ω 1 = 0
      rw [← hv_eq]
      exact metricProj_unitHypercube_coord_zero (Submodule.span_le.mpr hsub hv_span)
  intro t ht
  exact hiter t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2

private lemma isProbabilityMeasure_uniformOfFinset_Icc {i : ℕ} (hi : 2 ≤ i) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc 1 (i - 1))) := by
  refine ⟨?_⟩
  simp only [Measure.uniformOfFinset_apply, mem_univ, Finset.filter_true]
  have hne : (Finset.Icc 1 (i - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))
    (ENNReal.natCast_ne_top _)

/-- Joint product-measure unqueried-index corollary: for any randomized
zero-initialized natural first-order method `A` over a probability space `(Ω, P)` satisfying
`(A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2` (`2 ≤ i ≤ n`), under the joint product law
`P.prod (Measure.uniformOfFinset (Finset.Icc 1 (i - 1)))` over `(ω, k) : Ω × ℕ`, component `k` is
never queried during stage `i` on `hardFamily i k` with probability strictly exceeding `1 / 2`. -/
theorem prob_prod_unqueried_gt_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) (hinit : ∀ ω, A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hfo : (A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2) :
    1 / 2 < (P.prod (Measure.uniformOfFinset (Finset.Icc 1 (i - 1)))).real
      {p : Ω × ℕ | ∀ t ∈ Finset.Icc 1 (A.numRounds i),
        ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily i p.2 ℓ)) i t p.1, q.2.1 + 1 ≠ p.2} := by
  classical
  let ν : Measure ℕ := Measure.uniformOfFinset (Finset.Icc 1 (i - 1))
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOfFinset_Icc hi
  let S : Set (Ω × ℕ) := {p : Ω × ℕ | ∀ t ∈ Finset.Icc 1 (A.numRounds i),
    ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily i p.2 ℓ)) i t p.1, q.2.1 + 1 ≠ p.2}
  let U : Set (Ω × ℕ) := toMeasurable (P.prod ν) S
  let m : ℕ := (i - 1) / 2 + 1
  have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hm_gt_half : (1 / 2 : ℝ) < (m : ℝ) / ((i : ℝ) - 1) := by
    rw [div_lt_div_iff₀ zero_lt_two (by linarith)]
    have hm_nat : i ≤ 2 * m := by dsimp only [m]; omega
    have hm_cast : (i : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_nat
    linarith
  have hc_pos : 0 < (m : ℝ) / ((i : ℝ) - 1) := lt_trans (by norm_num) hm_gt_half
  have hslice_ge : ∀ ω : Ω, ENNReal.ofReal ((m : ℝ) / ((i : ℝ) - 1)) ≤ ν (Prod.mk ω ⁻¹' U) := by
    intro ω
    have hsub : Prod.mk ω ⁻¹' S ⊆ Prod.mk ω ⁻¹' U :=
      preimage_mono (subset_toMeasurable (P.prod ν) S)
    refine le_trans ?_ (measure_mono hsub)
    let gRef := fun ℓ : Fin n ↦ gradient (hardRefFamily i ℓ)
    obtain ⟨hcard_gt, hcoup⟩ := card_unqueried_gt_half hA (hinit ω) hi hin hfo
    have hcard_m : m ≤ (A.unqueriedStageIndices gRef i ω).card := by
      have h2 : (i : ℝ) - 1 < 2 * ((A.unqueriedStageIndices gRef i ω).card : ℝ) := by linarith
      have hnat : i - 1 < 2 * (A.unqueriedStageIndices gRef i ω).card := by
        have hcast : ((i - 1 : ℕ) : ℝ) < ((2 * (A.unqueriedStageIndices gRef i ω).card : ℕ) : ℝ) :=
          by rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; exact h2
        exact Nat.cast_lt.mp hcast
      dsimp only [m]; omega
    have hcard_filter : m ≤ ((Finset.Icc 1 (i - 1)).filter
        (fun a : ℕ ↦ a ∈ Prod.mk ω ⁻¹' S)).card := by
      refine hcard_m.trans (Finset.card_le_card fun k hk ↦ ?_)
      obtain ⟨hk_Icc, hgRef⟩ := FirstOrderMethod.mem_unqueriedStageIndices_iff.mp hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hk_Icc, fun t ht q hq ↦ hgRef t ht q ((hcoup k hk).1 t ht ▸ hq)⟩
    have hs_card : ((Finset.Icc 1 (i - 1)).card : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.card_Icc, show i - 1 + 1 - 1 = i - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    have hreal_le : (m : ℝ) / ((i : ℝ) - 1) ≤ ν.real (Prod.mk ω ⁻¹' S) := by
      dsimp only [ν]
      rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, hs_card]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_filter) (by linarith)
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top ν _))
  have hprod_ge : ENNReal.ofReal ((m : ℝ) / ((i : ℝ) - 1)) ≤ (P.prod ν) S := by
    calc ENNReal.ofReal ((m : ℝ) / ((i : ℝ) - 1))
        = ∫⁻ _ω : Ω, ENNReal.ofReal ((m : ℝ) / ((i : ℝ) - 1)) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω : Ω, ν (Prod.mk ω ⁻¹' U) ∂P := lintegral_mono hslice_ge
      _ = (P.prod ν) U := (Measure.prod_apply (measurableSet_toMeasurable (P.prod ν) S)).symm
      _ = (P.prod ν) S := measure_toMeasurable S
  have hfin : (P.prod ν) S ≠ ⊤ := measure_ne_top (P.prod ν) S
  have htoReal : (m : ℝ) / ((i : ℝ) - 1) ≤ (P.prod ν).real S := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hc_pos.le]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hprod_ge
  exact hm_gt_half.trans_le htoReal

/-- Joint product-measure vanishing-coordinate probability bound (`\label{eq:prob}`,
`lowerBound2.tex` line 80): under the hypotheses of `prob_prod_unqueried_gt_half`, the stage-`i`
output `A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω` has vanishing second coordinate with
joint probability strictly exceeding `1 / 2`. -/
theorem prob_prod_output_coord_one_eq_zero_gt_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) (hinit : ∀ ω, A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hfo : (A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2) :
    1 / 2 < (P.prod (Measure.uniformOfFinset (Finset.Icc 1 (i - 1)))).real
      {p : Ω × ℕ | A.output (fun ℓ ↦ gradient (hardFamily i p.2 ℓ)) i p.1 1 = 0} := by
  let ν : Measure ℕ := Measure.uniformOfFinset (Finset.Icc 1 (i - 1))
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOfFinset_Icc hi
  refine (prob_prod_unqueried_gt_half P hA hinit hi hin hfo).trans_le ?_
  exact measureReal_mono
    (fun p hp ↦ output_coord_one_eq_zero_of_unqueried hA (hinit p.1) hi hin hp)
    (measure_ne_top (P.prod ν) _)

/-- Initial-point-parameterized asymptotic `=o[Filter.atTop]` lower bound: any family `A n x₀`
of natural continual first-order methods on
`unitHypercube 2` parameterized by feasible initial points `x₀ ∈ unitHypercube 2` whose `x₀ = 0`
specialization performs `o(n^2)` first-order oracle queries eventually incurs expected stage
suboptimality `> 1 / (30 * n^4)` on some `(2, 6, 6 * √2)` hard quadratic sequence from initial
point `x₀ = 0 ∈ unitHypercube 2`. -/
theorem eventually_exists_hard_instance_of_isLittleO_of_forall_init
    {Ω : ℕ → EuclideanSpace ℝ (Fin 2) → Type*} [∀ n x₀, MeasurableSpace (Ω n x₀)]
    (P : ∀ n x₀, Measure (Ω n x₀)) [∀ n x₀, IsProbabilityMeasure (P n x₀)]
    {A : ∀ (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      FirstOrderMethod (Ω n x₀) (EuclideanSpace ℝ (Fin 2)) n}
    (hnat : ∀ n, 2 ≤ n → ∀ x₀ ∈ unitHypercube 2,
      IsNaturalFirstOrderMethod (unitHypercube 2) (A n x₀))
    (hinit : ∀ n, 2 ≤ n → ∀ x₀ ∈ unitHypercube 2, ∀ ω, (A n x₀).initPoint ω = x₀)
    (hfo : (fun n : ℕ ↦ ((A n 0).foComplexity : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    ∀ᶠ n in Filter.atTop, 2 ≤ n ∧
      ∃ x₀ ∈ unitHypercube 2,
        ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ) (i : ℕ),
          2 ≤ i ∧ i ≤ n ∧
            (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) ∧
            1 / (30 * (n : ℝ) ^ 4) <
              (∫ ω, prefixObj f i ((A n x₀).output (fun ℓ ↦ gradient (f ℓ)) i ω) ∂(P n x₀)) -
                prefixObj f i (prefixMinimizer (unitHypercube 2) f i) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitHypercube 2 := zero_mem_unitHypercube 2
  filter_upwards [eventually_exists_hard_instance_of_isLittleO (fun n ↦ P n 0)
    (fun n hn ↦ hnat n hn 0 h0) (fun n hn ↦ hinit n hn 0 h0) hfo] with n ⟨hn2, f, i, hi⟩
  exact ⟨hn2, 0, h0, f, i, hi⟩

end LowerBoundSynthesis

end Papers.arxiv_2406_04731
