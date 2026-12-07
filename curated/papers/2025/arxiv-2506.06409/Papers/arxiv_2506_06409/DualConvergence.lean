module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2506_06409.OptimalTransportDuality
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Coercivity, Population Dual Objective, and Almost-Sure Dual Convergence

This module formalizes the population dual objective, coercivity on the normalized potential
hyperplane, equicoercivity, and Theorem `thm:minimizer_convergence` (`appendix.tex:534-615`) of
Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter, Vithana, and Calmon, *"HeavyWater and
SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token Predictions"*,
`arXiv:2506.06409v1`.

## Main declarations

- `NormPot`, `normalizePot`, `isCompact_normPot_closedBall`: the shift-normalized potential
  hyperplane $\{\alpha \in \mathbb{R}^\iota \mid \alpha_{i_0} = 0\}$ and compactness of its
  norm-bounded sublevel balls.
- `popDualObj`, `integrable_sup'_sub`, `popDualObj_add_const`, `convexOn_popDualObj`,
  `abs_popDualObj_sub_le`, `continuous_popDualObj`: the population dual objective
  $f(\alpha) = \sum_x P_X(x)\alpha_x + \mathbb{E}[\max_x (Z_x - \alpha_x)]$ together with its
  integrability, shift invariance, convexity, uniform $2$-Lipschitzness, and continuity.
- `empiricalDualObj_ge_coercive`, `popDualObj_ge_coercive`, `equicoercive_empiricalDualObj`:
  linear coercivity bounds on `NormPot ι i₀` under strictly positive token probabilities and
  resulting `TauCeti.Equicoercive` compactness of sublevel sets.
- `sampleScore`, `ae_tendsto_empiricalDualObj_and_equicoercive`, `tendsto_primalOTValue_ae`,
  `tendsto_minimizer_of_unique_ae`: Theorem `thm:minimizer_convergence`, proving on a single
  full-measure event simultaneous pointwise convergence, epi-convergence (`TauCeti.TendstoGamma`),
  equicoercivity, optimal value convergence $C_{P,k}^* = C_{D,k}^* \to C_D^*$, and convergence of
  all empirical minimizers to a unique population minimizer.

## Source correspondence

- `appendix.tex` Section B.4 (`sec:appendix_proof_gumbel`, lines 534–615): Theorem
  `thm:minimizer_convergence` and its proof via the Strong Law of Large Numbers, uniform
  Lipschitzness / equi-lower semicontinuity, and fundamental properties of epi-convergence.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open Filter MeasureTheory ProbabilityTheory Topology TauCeti
open scoped BigOperators ENNReal Function NNReal ProbabilityTheory

/-! ### Normalized potential hyperplane -/

section NormPot

/-- The hyperplane of dual potentials normalized to vanish at a fixed reference token `i₀`. -/
abbrev NormPot (ι : Type*) (i₀ : ι) : Type _ :=
  {α : ι → ℝ // α i₀ = 0}

/-- Shift an arbitrary dual potential `α : ι → ℝ` into `NormPot ι i₀` by subtracting `α i₀`. -/
def normalizePot {ι : Type*} (i₀ : ι) (α : ι → ℝ) : NormPot ι i₀ :=
  ⟨fun i ↦ α i - α i₀, sub_self _⟩

lemma normalizePot_val {ι : Type*} (i₀ : ι) (α : ι → ℝ) (i : ι) :
    (normalizePot i₀ α).1 i = α i - α i₀ := rfl

lemma isClosed_normPot {ι : Type*} (i₀ : ι) : IsClosed {α : ι → ℝ | α i₀ = 0} :=
  isClosed_eq (continuous_apply i₀) continuous_const

/-- Norm-bounded subsets of `NormPot ι i₀` are compact when `ι` is finite. -/
theorem isCompact_normPot_closedBall {ι : Type*} [Fintype ι] (i₀ : ι) (R : ℝ) :
    IsCompact {α : NormPot ι i₀ | ‖α.1‖ ≤ R} := by
  have hpre :
      {α : NormPot ι i₀ | ‖α.1‖ ≤ R} =
        Subtype.val ⁻¹' Metric.closedBall (0 : ι → ℝ) R := by
    ext α
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpre]
  exact (isClosed_normPot i₀).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : ι → ℝ) R)

lemma empiricalDualObj_normalizePot {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (p : PMF ι) (f : ι → κ → ℝ) (i₀ : ι) (α : ι → ℝ) :
    empiricalDualObj p f (normalizePot i₀ α).1 = empiricalDualObj p f α := by
  have hfun : (normalizePot i₀ α).1 = fun i ↦ α i + (-α i₀) := by
    funext i
    simp [normalizePot, sub_eq_add_neg]
  rw [hfun, empiricalDualObj_add_const]

lemma range_empiricalDualObj_normPot {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (p : PMF ι) (f : ι → κ → ℝ) (i₀ : ι) :
    Set.range (fun α : NormPot ι i₀ ↦ empiricalDualObj p f α.1) =
      Set.range (empiricalDualObj p f) := by
  ext r
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α.1, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨normalizePot i₀ α, empiricalDualObj_normalizePot p f i₀ α⟩

lemma sInf_empiricalDualObj_normPot {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (p : PMF ι) (f : ι → κ → ℝ) (i₀ : ι) :
    sInf (Set.range fun α : NormPot ι i₀ ↦ empiricalDualObj p f α.1) =
      sInf (Set.range (empiricalDualObj p f)) := by
  rw [range_empiricalDualObj_normPot]

end NormPot

/-! ### Population dual objective and its analytic properties -/

section PopDualObj

variable {ι Ω : Type*}

/-- Continuity of the finite pointwise maximum `v ↦ s.sup' hs (fun i ↦ v i - α i)`. -/
lemma continuous_finset_sup'_sub {s : Finset ι} (hs : s.Nonempty) (α : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ s.sup' hs (fun i ↦ v i - α i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : (fun v : ι → ℝ ↦ ({a} : Finset ι).sup' (Finset.singleton_nonempty a)
        (fun i ↦ v i - α i)) = fun v : ι → ℝ ↦ v a - α a := by
      funext v
      exact Finset.sup'_singleton (f := fun i ↦ v i - α i)
    rw [hfun]
    exact (continuous_apply a).sub continuous_const
  | cons a t hat ht ih =>
    have hfun :
        (fun v : ι → ℝ ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ v i - α i)) =
          fun v : ι → ℝ ↦ (v a - α a) ⊔ t.sup' ht (fun i ↦ v i - α i) := by
      funext v
      exact Finset.sup'_cons ht (fun i ↦ v i - α i)
    rw [hfun]
    exact ((continuous_apply a).sub continuous_const).sup ih

/-- Integrability of a finite pointwise maximum of integrable real-valued functions. -/
lemma integrable_finset_sup' [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ g i ω)) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hfun :
        (fun ω ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ g i ω)) =
          fun ω ↦ g a ω ⊔ t.sup' ht (fun i ↦ g i ω) := by
      funext ω
      exact Finset.sup'_cons ht (fun i ↦ g i ω)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hg i (Finset.mem_cons.mpr (.inr hi)))

variable [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

/-- Population dual objective
$f(\alpha) = \sum_x P_X(x)\alpha_x + \mathbb{E}[\max_x (Z_x - \alpha_x)]$
(`appendix.tex:537, 569`). -/
noncomputable def popDualObj (p : PMF ι) (Z : ι → Ω → ℝ) (P : Measure Ω) (α : ι → ℝ) : ℝ :=
  ∑ x : ι, (p x).toReal * α x +
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P

lemma popDualObj_def (p : PMF ι) (Z : ι → Ω → ℝ) (P : Measure Ω) (α : ι → ℝ) :
    popDualObj p Z P α =
      ∑ x : ι, (p x).toReal * α x +
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P := rfl

/-- Integrability of `ω ↦ max_x (Z x ω - α x)` whenever each coordinate `Z x` is integrable. -/
lemma integrable_sup'_sub {Z : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (α : ι → ℝ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x)) P :=
  integrable_finset_sup' Finset.univ_nonempty fun x _ ↦ (hZ x).sub (integrable_const (α x))

/-- Shift invariance of `popDualObj` on a probability space. -/
theorem popDualObj_add_const (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (α : ι → ℝ) (c : ℝ) :
    popDualObj p Z P (fun x ↦ α x + c) = popDualObj p Z P α := by
  rw [popDualObj_def, popDualObj_def]
  have hlin : ∑ x : ι, (p x).toReal * (α x + c) = (∑ x : ι, (p x).toReal * α x) + c := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hfun :
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - (α x + c))) =
        fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) - c := by
    funext ω
    have hpt : (fun x ↦ Z x ω - (α x + c)) = fun x ↦ (Z x ω - α x) - c := by
      funext x
      ring
    rw [hpt, sup'_sub_const]
  rw [hlin, hfun, integral_sub (integrable_sup'_sub hZ α) (integrable_const c), integral_const,
    probReal_univ, one_smul]
  ring

lemma popDualObj_normalizePot (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (i₀ : ι) (α : ι → ℝ) :
    popDualObj p Z P (normalizePot i₀ α).1 = popDualObj p Z P α := by
  have hfun : (normalizePot i₀ α).1 = fun i ↦ α i + (-α i₀) := by
    funext i
    simp [normalizePot, sub_eq_add_neg]
  rw [hfun, popDualObj_add_const p hZ]

lemma range_popDualObj_normPot (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (i₀ : ι) :
    Set.range (fun α : NormPot ι i₀ ↦ popDualObj p Z P α.1) = Set.range (popDualObj p Z P) := by
  ext r
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α.1, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨normalizePot i₀ α, popDualObj_normalizePot p hZ i₀ α⟩

lemma sInf_popDualObj_normPot (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (i₀ : ι) :
    sInf (Set.range fun α : NormPot ι i₀ ↦ popDualObj p Z P α.1) =
      sInf (Set.range (popDualObj p Z P)) := by
  rw [range_popDualObj_normPot p hZ]

/-- Global convexity of the population dual objective `popDualObj`. -/
theorem convexOn_popDualObj (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) :
    ConvexOn ℝ Set.univ (popDualObj p Z P) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  simp only [popDualObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin :
      ∑ x : ι, (p x).toReal * (a * α x + b * β x) =
        a * (∑ x : ι, (p x).toReal * α x) + b * (∑ x : ι, (p x).toReal * β x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hint_lhs :
      Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ Z x ω - (a * α x + b * β x))) P :=
    integrable_sup'_sub hZ (fun x ↦ a * α x + b * β x)
  have hint_rhs :
      Integrable (fun ω ↦ a * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) +
        b * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x)) P :=
    ((integrable_sup'_sub hZ α).const_mul a).add ((integrable_sup'_sub hZ β).const_mul b)
  have hint_le :
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - (a * α x + b * β x)) ∂P ≤
        a * (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P) +
          b * (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x) ∂P) := by
    calc
      _ ≤ ∫ ω, (a * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) +
            b * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x)) ∂P :=
          integral_mono hint_lhs hint_rhs fun ω ↦
            sup'_sub_convex_ineq Finset.univ_nonempty (fun x ↦ Z x ω) α β ha hb hab
      _ = _ := by
          rw [integral_add ((integrable_sup'_sub hZ α).const_mul a)
            ((integrable_sup'_sub hZ β).const_mul b), integral_const_mul, integral_const_mul]
  linarith

/-- Uniform $2$-Lipschitz bound for `popDualObj` with respect to the $\ell_\infty$ norm. -/
theorem abs_popDualObj_sub_le (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) (α β : ι → ℝ) :
    |popDualObj p Z P α - popDualObj p Z P β| ≤ 2 * ‖α - β‖ := by
  have hcoord : ∀ x : ι, |α x - β x| ≤ ‖α - β‖ := fun x ↦ by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (α - β) x
  have hlin :
      |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)| ≤ ‖α - β‖ := by
    calc
      |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)|
        = |∑ x : ι, (p x).toReal * (α x - β x)| := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x : ι, |(p x).toReal * (α x - β x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : ι, (p x).toReal * ‖α - β‖ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hcoord x) ENNReal.toReal_nonneg
      _ = ‖α - β‖ := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hint_diff :
      |(∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P) -
        (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x) ∂P)| ≤ ‖α - β‖ := by
    rw [← integral_sub (integrable_sup'_sub hZ α) (integrable_sup'_sub hZ β)]
    calc
      |∫ ω, (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) -
          Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x)) ∂P|
        ≤ ∫ ω, |Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) -
            Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, ‖α - β‖ ∂P := by
          refine integral_mono ((integrable_sup'_sub hZ α).sub (integrable_sup'_sub hZ β)).abs
            (integrable_const _) fun ω ↦ abs_sup'_sub_sup'_le Finset.univ_nonempty fun x _ ↦ ?_
          have hdiff : (Z x ω - α x) - (Z x ω - β x) = -(α x - β x) := by ring
          rw [hdiff, abs_neg]
          exact hcoord x
      _ = ‖α - β‖ := by rw [integral_const, probReal_univ, one_smul]
  have hdecomp :
      popDualObj p Z P α - popDualObj p Z P β =
        ((∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)) +
          ((∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P) -
            (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x) ∂P)) := by
    rw [popDualObj_def, popDualObj_def]
    ring
  rw [hdecomp]
  calc
    _ ≤ |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)| +
          |(∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P) -
            (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - β x) ∂P)| :=
        abs_add_le _ _
    _ ≤ ‖α - β‖ + ‖α - β‖ := add_le_add hlin hint_diff
    _ = 2 * ‖α - β‖ := by ring

/-- `popDualObj p Z P` is $2$-Lipschitz on `ι → ℝ`. -/
theorem lipschitzWith_popDualObj (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : ∀ x : ι, Integrable (Z x) P) :
    LipschitzWith 2 (popDualObj p Z P) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α β
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  exact abs_popDualObj_sub_le p hZ α β

/-- Continuity of `popDualObj p Z P`. -/
theorem continuous_popDualObj (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) :
    Continuous (popDualObj p Z P) :=
  (lipschitzWith_popDualObj p hZ).continuous

end PopDualObj

/-! ### Coercivity and equicoercivity on the normalized hyperplane -/

section Coercivity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma norm_le_sup'_sub_inf'_of_eq_zero {i₀ : ι} {α : ι → ℝ} (hα0 : α i₀ = 0) :
    ‖α‖ ≤ Finset.univ.sup' Finset.univ_nonempty α - Finset.univ.inf' Finset.univ_nonempty α := by
  set M := Finset.univ.sup' Finset.univ_nonempty α
  set m := Finset.univ.inf' Finset.univ_nonempty α
  have hM : 0 ≤ M := by
    rw [← hα0]
    exact Finset.le_sup' α (Finset.mem_univ i₀)
  have hm : m ≤ 0 := by
    rw [← hα0]
    exact Finset.inf'_le α (Finset.mem_univ i₀)
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hi_le : α i ≤ M := Finset.le_sup' α (Finset.mem_univ i)
  have hm_le : m ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
  constructor <;> linarith

private lemma sum_mul_ge_inf'_add_mul_norm (p : PMF ι) {pmin : ℝ} (hp0 : 0 ≤ pmin)
    (hpmin : ∀ i : ι, pmin ≤ (p i).toReal) {i₀ : ι} {α : ι → ℝ} (hα0 : α i₀ = 0) :
    Finset.univ.inf' Finset.univ_nonempty α + pmin * ‖α‖ ≤ ∑ i : ι, (p i).toReal * α i := by
  set m := Finset.univ.inf' Finset.univ_nonempty α
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α
  have hsplit : ∑ i : ι, (p i).toReal * α i = m + ∑ i : ι, (p i).toReal * (α i - m) := by
    have h1 : ∑ i : ι, (p i).toReal * (α i - m) = (∑ i : ι, (p i).toReal * α i) - m := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    linarith
  have hsingle :
      (p iMax).toReal * (α iMax - m) ≤ ∑ i : ι, (p i).toReal * (α i - m) := by
    refine Finset.single_le_sum (f := fun i : ι ↦ (p i).toReal * (α i - m)) (fun i _ ↦ ?_)
      (Finset.mem_univ iMax)
    exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (Finset.inf'_le α (Finset.mem_univ i)))
  have hnorm : ‖α‖ ≤ α iMax - m := by
    rw [← hiMax]
    exact norm_le_sup'_sub_inf'_of_eq_zero hα0
  have hterm : pmin * ‖α‖ ≤ (p iMax).toReal * (α iMax - m) := by
    calc
      pmin * ‖α‖ ≤ pmin * (α iMax - m) := mul_le_mul_of_nonneg_left hnorm hp0
      _ ≤ (p iMax).toReal * (α iMax - m) :=
          mul_le_mul_of_nonneg_right (hpmin iMax) (by linarith [norm_nonneg α])
  linarith

/-- Linear coercivity bound for `empiricalDualObj` on the normalized hyperplane `{α | α i₀ = 0}`. -/
theorem empiricalDualObj_ge_coercive {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : PMF ι) (f : ι → κ → ℝ) {pmin : ℝ} (hp0 : 0 ≤ pmin)
    (hpmin : ∀ i : ι, pmin ≤ (p i).toReal) {i₀ : ι} {α : ι → ℝ} (hα0 : α i₀ = 0) :
    (Finset.univ.inf' Finset.univ_nonempty
        fun j : ι ↦ ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f j s) + pmin * ‖α‖ ≤
      empiricalDualObj p f α := by
  obtain ⟨jMin, -, hjMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  have hlin := sum_mul_ge_inf'_add_mul_norm p hp0 hpmin hα0
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsup :
      ((Fintype.card κ : ℝ)⁻¹) * (∑ s : κ, f jMin s) - α jMin ≤
        ((Fintype.card κ : ℝ)⁻¹) *
          ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) := by
    have hpt : ∀ s : κ, f jMin s - α jMin ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) :=
      fun s ↦ Finset.le_sup' (f := fun x ↦ f x s - α x) (Finset.mem_univ jMin)
    calc
      ((Fintype.card κ : ℝ)⁻¹) * (∑ s : κ, f jMin s) - α jMin
        = ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, (f jMin s - α jMin) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_sub, inv_mul_cancel_left₀ hcard]
      _ ≤ ((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hpt s) (by positivity)
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty
          fun j : ι ↦ ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f j s) ≤
        ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f jMin s :=
    Finset.inf'_le (fun j : ι ↦ ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f j s) (Finset.mem_univ jMin)
  rw [empiricalDualObj_def]
  linarith [hjMin]

/-- Linear coercivity bound for `popDualObj` on the normalized hyperplane `{α | α i₀ = 0}`. -/
theorem popDualObj_ge_coercive {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF ι) {Z : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ x : ι, Integrable (Z x) P) {pmin : ℝ} (hp0 : 0 ≤ pmin)
    (hpmin : ∀ i : ι, pmin ≤ (p i).toReal) {i₀ : ι} {α : ι → ℝ} (hα0 : α i₀ = 0) :
    (Finset.univ.inf' Finset.univ_nonempty fun j : ι ↦ ∫ ω, Z j ω ∂P) + pmin * ‖α‖ ≤
      popDualObj p Z P α := by
  obtain ⟨jMin, -, hjMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  have hlin := sum_mul_ge_inf'_add_mul_norm p hp0 hpmin hα0
  have hint :
      (∫ ω, Z jMin ω ∂P) - α jMin ≤
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Z x ω - α x) ∂P := by
    have hsub :
        (∫ ω, Z jMin ω ∂P) - α jMin = ∫ ω, (Z jMin ω - α jMin) ∂P := by
      rw [integral_sub (hZ jMin) (integrable_const (α jMin)), integral_const, probReal_univ,
        one_smul]
    rw [hsub]
    exact integral_mono ((hZ jMin).sub (integrable_const _)) (integrable_sup'_sub hZ α)
      fun ω ↦ Finset.le_sup' (f := fun x ↦ Z x ω - α x) (Finset.mem_univ jMin)
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty fun j : ι ↦ ∫ ω, Z j ω ∂P) ≤
        ∫ ω, Z jMin ω ∂P :=
    Finset.inf'_le (fun j : ι ↦ ∫ ω, Z j ω ∂P) (Finset.mem_univ jMin)
  rw [popDualObj_def]
  linarith [hjMin]

/-- Equicoercivity of empirical dual objectives on `NormPot ι i₀` whenever all coordinates have
strictly positive probability and sample averages are uniformly bounded below. -/
theorem equicoercive_empiricalDualObj {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (p : PMF ι) (f : ∀ k, ι → κ k → ℝ) (i₀ : ι) {pmin M : ℝ} (hpmin_pos : 0 < pmin)
    (hpmin : ∀ i : ι, pmin ≤ (p i).toReal)
    (hM : ∀ k j, M ≤ ((Fintype.card (κ k) : ℝ)⁻¹) * ∑ s : κ k, f k j s) :
    Equicoercive (fun k (α : NormPot ι i₀) ↦ (empiricalDualObj p (f k) α.1 : EReal)) := by
  rw [equicoercive_def]
  intro t
  refine ⟨{α : NormPot ι i₀ | ‖α.1‖ ≤ max 0 ((t - M) / pmin)},
    isCompact_normPot_closedBall i₀ _, fun k α hα ↦ ?_⟩
  have hle : empiricalDualObj p (f k) α.1 ≤ t := EReal.coe_le_coe_iff.mp hα
  have hcoerc := empiricalDualObj_ge_coercive p (f k) hpmin_pos.le hpmin α.2
  have hMinf :
      M ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j : ι ↦ ((Fintype.card (κ k) : ℝ)⁻¹) * ∑ s : κ k, f k j s) := by
    rw [Finset.le_inf'_iff]
    exact fun j _ ↦ hM k j
  have hnorm : ‖α.1‖ ≤ (t - M) / pmin := by
    rw [le_div_iff₀ hpmin_pos]
    linarith
  exact le_max_of_le_right hnorm

end Coercivity

/-! ### Deterministic Γ-convergence consequences for optimal values and minimizers -/

section DeterministicGamma

/-- Conversion between an `EReal`-valued infimum of coerced real values and the coerced real
`sInf`, valid whenever the range is nonempty and bounded below. -/
lemma iInf_coe_eq_coe_sInf {X : Type*} [Nonempty X] {g : X → ℝ} (hbdd : BddBelow (Set.range g)) :
    (⨅ x : X, (g x : EReal)) = ((sInf (Set.range g) : ℝ) : EReal) := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := hbdd
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hlc, hci⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hlt_c : sInf (Set.range g) < c := EReal.coe_lt_coe_iff.mp hlc
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty g) hlt_c
    have hle : (⨅ y : X, (g y : EReal)) ≤ (g x : EReal) := iInf_le (fun y ↦ (g y : EReal)) x
    exact not_lt_of_ge (hle.trans (EReal.coe_le_coe_iff.mpr hx.le)) hci
  · refine le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    exact csInf_le hbdd ⟨x, rfl⟩

/-- Real-valued optimal value convergence from `TauCeti.TendstoGamma` and `TauCeti.Equicoercive`. -/
theorem tendsto_sInf_of_tendstoGamma_equicoercive {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [Nonempty X] {F : ℕ → X → ℝ} {f : X → ℝ}
    (hGamma : TendstoGamma (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal)))
    (hCoerc : Equicoercive (fun k x ↦ (F k x : EReal)))
    (hFBdd : ∀ k, BddBelow (Set.range (F k))) (hfBdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ sInf (Set.range (F k))) atTop (𝓝 (sInf (Set.range f))) := by
  have hEReal := hGamma.tendsto_iInf hCoerc
  have heqF : (fun k ↦ ⨅ x : X, (F k x : EReal)) = fun k ↦ ((sInf (Set.range (F k)) : ℝ) : EReal) :=
    funext fun k ↦ iInf_coe_eq_coe_sInf (hFBdd k)
  rw [heqF, iInf_coe_eq_coe_sInf hfBdd] at hEReal
  exact EReal.tendsto_coe.mp hEReal

private lemma bddAbove_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ∃ t : ℝ, ∀ k : ℕ, a k ≤ t := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha) 1 zero_lt_one
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max (L + 1) ((Finset.range (N + 1)).sup' hne a), fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact le_max_of_le_right (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hdist := hN k (by omega)
    rw [Real.dist_eq] at hdist
    exact le_max_of_le_left (by linarith [(abs_lt.mp hdist).2])

private lemma bddBelow_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ k : ℕ, M ≤ a k := by
  obtain ⟨t, ht⟩ := bddAbove_of_tendsto ha.neg
  exact ⟨-t, fun k ↦ by linarith [ht k]⟩

/-- Minimizer convergence under `TauCeti.TendstoGamma` and `TauCeti.Equicoercive`: if `x*` is the
unique minimizer of `f`, then every sequence of minimizers of `F k` converges to `x*`. -/
theorem tendsto_minimizer_of_tendstoGamma_equicoercive {X : Type*} [MetricSpace X]
    {F : ℕ → X → ℝ} {f : X → ℝ} {xStar : X}
    (hGamma : TendstoGamma (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal)))
    (hCoerc : Equicoercive (fun k x ↦ (F k x : EReal)))
    (hPt : Tendsto (fun k ↦ F k xStar) atTop (𝓝 (f xStar)))
    (hUnique : ∀ x : X, IsMinOn f Set.univ x → x = xStar)
    {u : ℕ → X} (hu : ∀ k : ℕ, IsMinOn (F k) Set.univ (u k)) :
    Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨t, ht⟩ := bddAbove_of_tendsto hPt
  obtain ⟨K, hK, hFK⟩ := (equicoercive_def.mp hCoerc) t
  have huK : ∀ k : ℕ, u k ∈ K := fun k ↦
    hFK k (u k) (EReal.coe_le_coe_iff.mpr ((hu k (Set.mem_univ xStar)).trans (ht k)))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (u k) xStar :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨φ, hφ, hφdist⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨y, -, ψ, hψ, hψy⟩ := hK.tendsto_subseq fun n ↦ huK (φ n)
  have huE : ∀ k : ℕ, IsMinOn (fun x ↦ (F k x : EReal)) Set.univ (u k) := fun k x _ ↦
    EReal.coe_le_coe_iff.mpr (hu k (Set.mem_univ x))
  have hminE : IsMinOn (fun x ↦ (f x : EReal)) Set.univ y :=
    hGamma.isMinOn_of_tendsto huE (hφ.comp hψ).tendsto_atTop hψy
  have hmin : IsMinOn f Set.univ y := fun x _ ↦ EReal.coe_le_coe_iff.mp (hminE (Set.mem_univ x))
  have hy : y = xStar := hUnique y hmin
  rw [hy] at hψy
  have hdist0 : Tendsto (fun n ↦ dist (u (φ (ψ n))) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψy
  obtain ⟨n, hn⟩ := (hdist0.eventually (Iio_mem_nhds hε)).exists
  exact not_le_of_gt hn (hφdist (ψ n))

end DeterministicGamma

/-! ### Theorem `thm:minimizer_convergence`: Almost-sure dual convergence -/

section AlmostSureConvergence

variable {ι Ω : Type*}

/-- Finite score matrix extracted from the first `k + 1` i.i.d. score columns `Z 0, ..., Z k`
(`appendix.tex:546-548`), indexed by `Fin (k + 1)` to avoid zero-sample division. -/
def sampleScore (Z : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) : ι → Fin (k + 1) → ℝ :=
  fun i s ↦ Z s.1 i ω

lemma sampleScore_def (Z : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) :
    sampleScore Z k ω = fun i (s : Fin (k + 1)) ↦ Z s.1 i ω := rfl

lemma tendsto_fin_avg_of_strong_law {X : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n, X s) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), X s.1) atTop (𝓝 L) := by
  have hshift := h.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun k ↦ ?_
  simp only [Function.comp_apply, Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one,
    div_eq_inv_mul]

private lemma ae_tendsto_sample_means [Countable ι] [MeasurableSpace Ω] {Z : ℕ → ι → Ω → ℝ}
    {P : Measure Ω} (hInt : ∀ i : ι, Integrable (Z 0 i) P)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω))
    (hIdent : ∀ s : ℕ, IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P) :
    ∀ᵐ ω ∂P, ∀ j : ι,
      Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), Z s.1 j ω) atTop
        (𝓝 (∫ ω', Z 0 j ω' ∂P)) := by
  rw [ae_all_iff]
  intro j
  have heval_meas : Measurable (fun v : ι → ℝ ↦ v j) := (continuous_apply j).measurable
  have hIndep_j : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω ↦ Z s j ω) := fun s t hst ↦
    (hIndep hst).comp heval_meas heval_meas
  have hIdent_j : ∀ s : ℕ, IdentDistrib (Z s j) (Z 0 j) P P := fun s ↦
    (hIdent s).comp heval_meas
  filter_upwards [ProbabilityTheory.strong_law_ae_real (fun s ↦ Z s j) (hInt j) hIndep_j hIdent_j]
    with ω hω
  exact tendsto_fin_avg_of_strong_law hω

variable [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

private lemma ae_tendsto_empiricalDualObj_fixed (p : PMF ι) {Z : ℕ → ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hInt : ∀ i : ι, Integrable (Z 0 i) P)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω))
    (hIdent : ∀ s : ℕ, IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P)
    (α : ι → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ empiricalDualObj p (sampleScore Z k ω) α) atTop
      (𝓝 (popDualObj p (Z 0) P α)) := by
  let g : (ι → ℝ) → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - α i)
  have hg_meas : Measurable g := (continuous_finset_sup'_sub Finset.univ_nonempty α).measurable
  let Y : ℕ → Ω → ℝ := fun s ω ↦ g (fun i ↦ Z s i ω)
  have hY_int : Integrable (Y 0) P := integrable_sup'_sub hInt α
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun s t hst ↦
    (hIndep hst).comp hg_meas hg_meas
  have hY_ident : ∀ s : ℕ, IdentDistrib (Y s) (Y 0) P P := fun s ↦
    (hIdent s).comp hg_meas
  filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident] with ω hω
  have havg := tendsto_fin_avg_of_strong_law hω
  have hadd := tendsto_const_nhds (x := ∑ x : ι, (p x).toReal * α x) |>.add havg
  refine hadd.congr fun k ↦ ?_
  simp only [empiricalDualObj_def, sampleScore_def, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    Y, g]

/-- Combined almost-sure event for **Theorem `thm:minimizer_convergence`**
(`appendix.tex:534-615`): on a single full-measure event,
1. `empiricalDualObj p (sampleScore Z k ω) α → popDualObj p (Z 0) P α` for every `α : ι → ℝ`,
2. `empiricalDualObj` epi-converges (`TauCeti.TendstoGamma`) to `popDualObj` on `NormPot ι i₀`,
3. `empiricalDualObj` is equicoercive (`TauCeti.Equicoercive`) on `NormPot ι i₀`. -/
theorem ae_tendsto_empiricalDualObj_and_equicoercive (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal)
    (i₀ : ι) {Z : ℕ → ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInt : ∀ i : ι, Integrable (Z 0 i) P)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω))
    (hIdent : ∀ s : ℕ, IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P) :
    ∀ᵐ ω ∂P,
      (∀ α : ι → ℝ, Tendsto (fun k ↦ empiricalDualObj p (sampleScore Z k ω) α) atTop
        (𝓝 (popDualObj p (Z 0) P α))) ∧
      TendstoGamma
        (fun k (α : NormPot ι i₀) ↦ (empiricalDualObj p (sampleScore Z k ω) α.1 : EReal))
        (fun α : NormPot ι i₀ ↦ (popDualObj p (Z 0) P α.1 : EReal)) ∧
      Equicoercive
        (fun k (α : NormPot ι i₀) ↦ (empiricalDualObj p (sampleScore Z k ω) α.1 : EReal)) := by
  have hRat : ∀ᵐ ω ∂P, ∀ q : ι → ℚ,
      Tendsto (fun k ↦ empiricalDualObj p (sampleScore Z k ω) (fun i ↦ (q i : ℝ))) atTop
        (𝓝 (popDualObj p (Z 0) P (fun i ↦ (q i : ℝ)))) :=
    ae_all_iff.mpr fun q ↦
      ae_tendsto_empiricalDualObj_fixed p hInt hIndep hIdent (fun i ↦ (q i : ℝ))
  filter_upwards [hRat, ae_tendsto_sample_means hInt hIndep hIdent] with ω hωRat hωMean
  have hPt : ∀ α : ι → ℝ, Tendsto (fun k ↦ empiricalDualObj p (sampleScore Z k ω) α) atTop
      (𝓝 (popDualObj p (Z 0) P α)) := by
    intro α
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∀ i : ι, ∃ q : ℚ, |(q : ℝ) - α i| < ε / 6 := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show α i - ε / 6 < α i + ε / 6 by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex
    let qR : ι → ℝ := fun i ↦ (q i : ℝ)
    have hnorm : ‖α - qR‖ ≤ ε / 6 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      exact (hq i).le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hωRat q) (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |empiricalDualObj p (sampleScore Z k ω) α -
        empiricalDualObj p (sampleScore Z k ω) qR| ≤ 2 * ‖α - qR‖ :=
      abs_empiricalDualObj_sub_le p (sampleScore Z k ω) α qR
    have h2 : |empiricalDualObj p (sampleScore Z k ω) qR - popDualObj p (Z 0) P qR| < ε / 3 := by
      simpa only [Real.dist_eq] using hN k hk
    have h3 : |popDualObj p (Z 0) P qR - popDualObj p (Z 0) P α| ≤ 2 * ‖α - qR‖ := by
      rw [abs_sub_comm]
      exact abs_popDualObj_sub_le p hInt α qR
    have htri :
        |empiricalDualObj p (sampleScore Z k ω) α - popDualObj p (Z 0) P α| ≤
          |empiricalDualObj p (sampleScore Z k ω) α -
              empiricalDualObj p (sampleScore Z k ω) qR| +
            |empiricalDualObj p (sampleScore Z k ω) qR - popDualObj p (Z 0) P qR| +
            |popDualObj p (Z 0) P qR - popDualObj p (Z 0) P α| := by
      have htri1 := abs_sub_le (empiricalDualObj p (sampleScore Z k ω) α)
        (empiricalDualObj p (sampleScore Z k ω) qR) (popDualObj p (Z 0) P α)
      have htri2 := abs_sub_le (empiricalDualObj p (sampleScore Z k ω) qR)
        (popDualObj p (Z 0) P qR) (popDualObj p (Z 0) P α)
      linarith
    linarith
  have hEqui :
      IsEquiLowerSemicontinuous
        (fun k (α : NormPot ι i₀) ↦ empiricalDualObj p (sampleScore Z k ω) α.1) :=
    isEquiLowerSemicontinuous_comp
      (isEquiLowerSemicontinuous_empiricalDualObj p (fun k ↦ sampleScore Z k ω))
      continuous_subtype_val
  have hGamma :
      TendstoGamma
        (fun k (α : NormPot ι i₀) ↦ (empiricalDualObj p (sampleScore Z k ω) α.1 : EReal))
        (fun α : NormPot ι i₀ ↦ (popDualObj p (Z 0) P α.1 : EReal)) :=
    tendstoGamma_of_tendsto_of_isEquiLowerSemicontinuous hEqui fun α ↦ hPt α.1
  have hCoerc :
      Equicoercive
        (fun k (α : NormPot ι i₀) ↦ (empiricalDualObj p (sampleScore Z k ω) α.1 : EReal)) := by
    let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ (p i).toReal)
    have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hp i
    have hpmin_le : ∀ i : ι, pmin ≤ (p i).toReal := fun i ↦
      Finset.inf'_le (fun j : ι ↦ (p j).toReal) (Finset.mem_univ i)
    have hlow : ∀ j : ι, ∃ Mj : ℝ, ∀ k : ℕ,
        Mj ≤ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), Z s.1 j ω := fun j ↦
      bddBelow_of_tendsto (hωMean j)
    choose Mj hMj using hlow
    let M : ℝ := Finset.univ.inf' Finset.univ_nonempty Mj
    refine equicoercive_empiricalDualObj (M := M) p (fun k ↦ sampleScore Z k ω) i₀
      hpmin_pos hpmin_le fun k j ↦ ?_
    have hM_le : M ≤ Mj j := Finset.inf'_le Mj (Finset.mem_univ j)
    simpa only [sampleScore_def, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      hM_le.trans (hMj j k)
  exact ⟨hPt, hGamma, hCoerc⟩

/-- **Theorem `thm:minimizer_convergence` (value convergence)** (`appendix.tex:534-540`):
almost surely, the finite optimal transport value $C_{P,k}^* = C_{D,k}^*$ converges to the
population dual optimal value $C_D^* = \inf_\alpha f(\alpha)$. -/
theorem tendsto_primalOTValue_ae (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal)
    {Z : ℕ → ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInt : ∀ i : ι, Integrable (Z 0 i) P)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω))
    (hIdent : ∀ s : ℕ, IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ primalOTValue p (sampleScore Z k ω)) atTop
      (𝓝 (sInf (Set.range (popDualObj p (Z 0) P)))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let _ : Nonempty (NormPot ι i₀) := ⟨⟨0, rfl⟩⟩
  let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ (p i).toReal)
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hp i
  have hpmin_le : ∀ i : ι, pmin ≤ (p i).toReal := fun i ↦
    Finset.inf'_le (fun j : ι ↦ (p j).toReal) (Finset.mem_univ i)
  have hfBdd : BddBelow (Set.range fun α : NormPot ι i₀ ↦ popDualObj p (Z 0) P α.1) := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun j : ι ↦ ∫ ω, Z 0 j ω ∂P, ?_⟩
    rintro _ ⟨α, rfl⟩
    have hcoerc := popDualObj_ge_coercive p hInt hpmin_pos.le hpmin_le α.2
    linarith [mul_nonneg hpmin_pos.le (norm_nonneg α.1)]
  filter_upwards [ae_tendsto_empiricalDualObj_and_equicoercive p hp i₀ hInt hIndep hIdent] with
    ω ⟨_, hGamma, hCoerc⟩
  have hFBdd : ∀ k : ℕ, BddBelow (Set.range fun α : NormPot ι i₀ ↦
      empiricalDualObj p (sampleScore Z k ω) α.1) := fun k ↦ by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty
      fun j : ι ↦ ((Fintype.card (Fin (k + 1)) : ℝ)⁻¹) * ∑ s : Fin (k + 1),
        sampleScore Z k ω j s, ?_⟩
    rintro _ ⟨α, rfl⟩
    have hcoerc := empiricalDualObj_ge_coercive p (sampleScore Z k ω) hpmin_pos.le hpmin_le α.2
    linarith [mul_nonneg hpmin_pos.le (norm_nonneg α.1)]
  have hlim := tendsto_sInf_of_tendstoGamma_equicoercive hGamma hCoerc hFBdd hfBdd
  rw [sInf_popDualObj_normPot p hInt i₀] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [sInf_empiricalDualObj_normPot, ← primalOTValue_eq_inf_empiricalDualObj]

/-- **Theorem `thm:minimizer_convergence` (minimizer convergence)** (`appendix.tex:534-615`):
if `αStar : NormPot ι i₀` is the unique minimizer of the population dual objective on
`NormPot ι i₀`, then almost surely every sequence of normalized empirical dual minimizers
converges to `αStar`. -/
theorem tendsto_minimizer_of_unique_ae (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal)
    (i₀ : ι) {Z : ℕ → ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInt : ∀ i : ι, Integrable (Z 0 i) P)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω))
    (hIdent : ∀ s : ℕ, IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P)
    {αStar : NormPot ι i₀}
    (hUnique : ∀ α : NormPot ι i₀,
      IsMinOn (fun β : NormPot ι i₀ ↦ popDualObj p (Z 0) P β.1) Set.univ α → α = αStar) :
    ∀ᵐ ω ∂P, ∀ α_k : ℕ → NormPot ι i₀,
      (∀ k : ℕ, IsMinOn (fun β : NormPot ι i₀ ↦ empiricalDualObj p (sampleScore Z k ω) β.1)
        Set.univ (α_k k)) →
      Tendsto α_k atTop (𝓝 αStar) := by
  filter_upwards [ae_tendsto_empiricalDualObj_and_equicoercive p hp i₀ hInt hIndep hIdent] with
    ω ⟨hPt, hGamma, hCoerc⟩ α_k hα_k
  exact tendsto_minimizer_of_tendstoGamma_equicoercive hGamma hCoerc (hPt αStar.1) hUnique hα_k

end AlmostSureConvergence

end Papers.arxiv_2506_06409
