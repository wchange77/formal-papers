module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Delayed Linear Alignment Comparison Estimates and Scalar Grönwall Steps (`arXiv:2608.27263v1`)

Unified Carathéodory linear delayed alignment framework, window extrema and generalized diameter
invariance estimates, and scalar integrating-factor Grönwall comparison lemmas underlying both the
first-order Hegselmann–Krause consensus analysis and the second-order Cucker–Smale velocity
flocking analysis in Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, *Asymptotic
consensus and flocking under decaying persistent excitation on rooted digraphs*,
`arXiv:2608.27263v1`.

## Main declarations

* **Bounded continuous time delays**:
  `DelayedAlignment.IsBoundedDelayFamily`, `DelayedAlignment.isBoundedDelayFamily_def`,
  `DelayedAlignment.isBoundedDelayFamily_iff`, `DelayedAlignment.IsBoundedDelayFamily.delay_pos`,
  `DelayedAlignment.IsBoundedDelayFamily.delay_nonneg`,
  `DelayedAlignment.IsBoundedDelayFamily.continuousOn`,
  `DelayedAlignment.IsBoundedDelayFamily.mem_Icc`, `DelayedAlignment.IsBoundedDelayFamily.nonneg`,
  `DelayedAlignment.IsBoundedDelayFamily.le_delay`,
  `DelayedAlignment.IsBoundedDelayFamily.sub_ge_neg_delay`,
  `DelayedAlignment.IsBoundedDelayFamily.sub_le_self`.
* **Carathéodory linear delayed alignment solutions and integral characterization**:
  `DelayedAlignment.linearDelayedRHS`, `DelayedAlignment.linearDelayedRHS_def`,
  `DelayedAlignment.linearDelayedRHS_eq_sum_filter`, `DelayedAlignment.inner_linearDelayedRHS`,
  `DelayedAlignment.integrableOn_linearDelayedRHS`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol`,
  `DelayedAlignment.isLinearDelayedAlignmentSol_def`,
  `DelayedAlignment.isLinearDelayedAlignmentSol_iff`,
  `DelayedAlignment.isLinearDelayedAlignmentSol_iff_integral`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol.of_hasDerivAt`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol.acOn_inner`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol.ae_hasDerivAt_inner`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol.ae_hasDerivAt_inner_Icc`.
* **Solution diameters, window extrema, and initial-data bounds**:
  `DelayedAlignment.solDiam`, `DelayedAlignment.ContinuousOn.solDiam`,
  `DelayedAlignment.windowScalarMin`, `DelayedAlignment.windowScalarMax`,
  `DelayedAlignment.windowScalarMin_neg`, `DelayedAlignment.windowScalarMax_neg`,
  `DelayedAlignment.windowGenDiam`,
  `DelayedAlignment.windowScalarMax_sub_windowScalarMin_le_mul_windowGenDiam`,
  `DelayedAlignment.windowScalarMax_sub_windowScalarMin_le_one_sub_mul`,
  `DelayedAlignment.windowGenDiam_le_one_sub_mul`,
  `DelayedAlignment.initNormBound`, `DelayedAlignment.initOscBound`,
  `DelayedAlignment.initDiamBound`.
* **Unified monotonicity and invariance estimates**:
  `DelayedAlignment.inner_le_windowScalarMax_of_ge`,
  `DelayedAlignment.windowScalarMin_le_inner_of_ge`,
  `DelayedAlignment.norm_sub_le_windowGenDiam_of_ge`,
  `DelayedAlignment.windowGenDiam_anti`,
  `DelayedAlignment.solDiam_le_windowGenDiam_of_ge`,
  `DelayedAlignment.norm_le_initNormBound`.
* **Scalar integrating-factor Grönwall step lemmas**:
  `DelayedAlignment.le_sub_exp_mul_sub_of_ae_hasDerivAt_le`,
  `DelayedAlignment.le_sub_exp_mul_of_ae_hasDerivAt_le`,
  `DelayedAlignment.ge_add_exp_mul_sub_of_ae_hasDerivAt_ge`,
  `DelayedAlignment.ge_add_exp_mul_of_ae_hasDerivAt_ge`,
  `DelayedAlignment.le_sub_exp_mul_integral_of_ae_hasDerivAt_le`,
  `DelayedAlignment.ge_add_exp_mul_integral_of_ae_hasDerivAt_ge`.

## Source correspondence

Coverage of Sections 3–3.1 and 4–4.1 of
`GeneralizedPEC_27_August_26.tex`:
* Bounded continuous delays (`\label{taubounded}`, lines 244–247):
  `DelayedAlignment.IsBoundedDelayFamily` and its accessors.
* Linear delayed alignment dynamics unifying `\label{onoff}`–`\label{incond}` (lines 240–253) and
  the velocity subsystem of `\label{csp}`–`\label{incondcs}` (lines 543–556):
  `DelayedAlignment.linearDelayedRHS`, `DelayedAlignment.IsLinearDelayedAlignmentSol`,
  `DelayedAlignment.isLinearDelayedAlignmentSol_iff_integral`,
  `DelayedAlignment.IsLinearDelayedAlignmentSol.of_hasDerivAt`.
* Diameters, directional window extrema, generalized diameters, and initial bounds
  (`\label{diamhk}`, lines 290–328, 357–359, 566–574, 609–629, 657–671, 781):
  `DelayedAlignment.solDiam`, `DelayedAlignment.windowScalarMin`,
  `DelayedAlignment.windowScalarMax`, `DelayedAlignment.windowGenDiam`,
  `DelayedAlignment.initNormBound`, `DelayedAlignment.initOscBound`,
  `DelayedAlignment.initDiamBound`.
* Preliminary directional monotonicity, generalized-diameter decay, and uniform trajectory-norm
  estimates (`\label{L1}`, lines 331–360 and 632–661):
  `DelayedAlignment.inner_le_windowScalarMax_of_ge`,
  `DelayedAlignment.windowScalarMin_le_inner_of_ge`,
  `DelayedAlignment.norm_sub_le_windowGenDiam_of_ge`,
  `DelayedAlignment.windowGenDiam_anti`,
  `DelayedAlignment.solDiam_le_windowGenDiam_of_ge`,
  `DelayedAlignment.norm_le_initNormBound`.
* Scalar Grönwall steps along rooted paths and window contraction (`\label{primopasso}`, lines
  385–518 and 721–770):
  `DelayedAlignment.le_sub_exp_mul_sub_of_ae_hasDerivAt_le`,
  `DelayedAlignment.le_sub_exp_mul_of_ae_hasDerivAt_le`,
  `DelayedAlignment.ge_add_exp_mul_sub_of_ae_hasDerivAt_ge`,
  `DelayedAlignment.ge_add_exp_mul_of_ae_hasDerivAt_ge`,
  `DelayedAlignment.le_sub_exp_mul_integral_of_ae_hasDerivAt_le`,
  `DelayedAlignment.ge_add_exp_mul_integral_of_ae_hasDerivAt_ge`,
  `DelayedAlignment.windowScalarMax_sub_windowScalarMin_le_one_sub_mul`,
  `DelayedAlignment.windowGenDiam_le_one_sub_mul`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_27263

namespace DelayedAlignment

/-! ### Bounded continuous time-delay families -/

section BoundedDelays

/-- A family of pairwise time-delay functions `τ_d : V → V → ℝ → ℝ` is bounded and continuous with
maximal delay `τ` if `0 < τ` and each `τ_d i j` is continuous on `[0, ∞)` and takes values in
`[0, τ]` for all `t ≥ 0`. -/
def IsBoundedDelayFamily {V : Type*} (τ : ℝ) (τ_d : V → V → ℝ → ℝ) : Prop :=
  0 < τ ∧ (∀ i j : V, ContinuousOn (τ_d i j) (Set.Ici 0)) ∧
    ∀ i j : V, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ

lemma isBoundedDelayFamily_def {V : Type*} (τ : ℝ) (τ_d : V → V → ℝ → ℝ) :
    IsBoundedDelayFamily τ τ_d =
      (0 < τ ∧ (∀ i j : V, ContinuousOn (τ_d i j) (Set.Ici 0)) ∧
        ∀ i j : V, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ) := by
  rfl

@[simp, grind =]
theorem isBoundedDelayFamily_iff {V : Type*} (τ : ℝ) (τ_d : V → V → ℝ → ℝ) :
    IsBoundedDelayFamily τ τ_d ↔
      0 < τ ∧ (∀ i j : V, ContinuousOn (τ_d i j) (Set.Ici 0)) ∧
        ∀ i j : V, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ :=
  Iff.rfl

variable {V : Type*} {τ : ℝ} {τ_d : V → V → ℝ → ℝ}

/-- The maximal delay bound `τ` of a bounded delay family is strictly positive. -/
theorem IsBoundedDelayFamily.delay_pos (hτ : IsBoundedDelayFamily τ τ_d) : 0 < τ :=
  hτ.1

/-- The maximal delay bound `τ` of a bounded delay family is nonnegative. -/
theorem IsBoundedDelayFamily.delay_nonneg (hτ : IsBoundedDelayFamily τ τ_d) : 0 ≤ τ :=
  hτ.1.le

/-- Each pairwise delay function `τ_d i j` in a bounded delay family is continuous on `[0, ∞)`. -/
theorem IsBoundedDelayFamily.continuousOn (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) :
    ContinuousOn (τ_d i j) (Set.Ici 0) :=
  hτ.2.1 i j

/-- At every nonnegative time `t`, `τ_d i j t` lies in `[0, τ]`. -/
theorem IsBoundedDelayFamily.mem_Icc (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) {t : ℝ}
    (ht : 0 ≤ t) : τ_d i j t ∈ Set.Icc 0 τ :=
  hτ.2.2 i j t ht

/-- Every delay value `τ_d i j t` for `t ≥ 0` is nonnegative. -/
theorem IsBoundedDelayFamily.nonneg (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ τ_d i j t :=
  (hτ.mem_Icc i j ht).1

/-- Every delay value `τ_d i j t` for `t ≥ 0` is at most `τ`. -/
theorem IsBoundedDelayFamily.le_delay (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) {t : ℝ}
    (ht : 0 ≤ t) : τ_d i j t ≤ τ :=
  (hτ.mem_Icc i j ht).2

/-- For every nonnegative time `t`, the delayed evaluation time `t - τ_d i j t` is at least `-τ`. -/
theorem IsBoundedDelayFamily.sub_ge_neg_delay (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) {t : ℝ}
    (ht : 0 ≤ t) : -τ ≤ t - τ_d i j t := by
  linarith [hτ.le_delay i j ht]

/-- For every nonnegative time `t`, the delayed evaluation time `t - τ_d i j t` is at most `t`. -/
theorem IsBoundedDelayFamily.sub_le_self (hτ : IsBoundedDelayFamily τ τ_d) (i j : V) {t : ℝ}
    (ht : 0 ≤ t) : t - τ_d i j t ≤ t := by
  linarith [hτ.nonneg i j ht]

end BoundedDelays

/-! ### Carathéodory linear delayed alignment solutions -/

section LinearDelayedSol

/-- Right-hand side of a linear delayed alignment system with interaction weights `w`, pairwise
delays `τ_d`, and trajectory family `y`, evaluated at agent `i` and time `t`. -/
noncomputable def linearDelayedRHS {V : Type*} [Fintype V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ_d : V → V → ℝ → ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (i : V) (t : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact ∑ j ∈ Finset.univ.filter (· ≠ i), w i j t • (y j (t - τ_d i j t) - y i t)

lemma linearDelayedRHS_def {V : Type*} [Fintype V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ_d : V → V → ℝ → ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (i : V) (t : ℝ) :
    linearDelayedRHS w τ_d y i t =
      ∑ j ∈ @Finset.filter V (· ≠ i) (Classical.decPred _) Finset.univ,
        w i j t • (y j (t - τ_d i j t) - y i t) := by
  classical
  simp only [linearDelayedRHS]
  congr 1
  ext j
  simp

/-- Explicit filtered-sum representation of `DelayedAlignment.linearDelayedRHS` under a
`DecidableEq` instance on the agent type `V`. -/
theorem linearDelayedRHS_eq_sum_filter {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ_d : V → V → ℝ → ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (i : V) (t : ℝ) :
    linearDelayedRHS w τ_d y i t =
      ∑ j ∈ Finset.univ.filter (· ≠ i), w i j t • (y j (t - τ_d i j t) - y i t) := by
  rw [linearDelayedRHS_def]
  congr 1
  ext j
  simp

/-- Directional inner product of `DelayedAlignment.linearDelayedRHS` with a vector `v`. -/
theorem inner_linearDelayedRHS {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ_d : V → V → ℝ → ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (i : V) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (linearDelayedRHS w τ_d y i t) v =
      ∑ j ∈ Finset.univ.filter (· ≠ i),
        w i j t * (inner ℝ (y j (t - τ_d i j t)) v - inner ℝ (y i t) v) := by
  rw [linearDelayedRHS_eq_sum_filter, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_left]

private lemma integrableOn_smul_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ → ℝ} {g : ℝ → E} {a b : ℝ} (hk : IntegrableOn k (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ k s • g s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_finset_sum_fn {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction with
  | empty => simp [IntegrableOn]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) =
        fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If delays `τ_d i j` are continuous on `[0, ∞)` and valued in `[0, τ]`, trajectories `y j` are
continuous on `[-τ, ∞)`, and weights `w i j` are integrable on `[0, T]`, then
`t ↦ linearDelayedRHS w τ_d y i t` is integrable on `[0, T]`. -/
theorem integrableOn_linearDelayedRHS {V : Type*} [Fintype V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ : 0 ≤ τ) (hτ_cont : ∀ i j, ContinuousOn (τ_d i j) (Set.Ici 0))
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hy_cont : ∀ i, ContinuousOn (y i) (Set.Ici (-τ)))
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (i : V) {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.IntegrableOn (linearDelayedRHS w τ_d y i) (Set.Icc 0 T) := by
  classical
  have hfun : linearDelayedRHS w τ_d y i =
      fun t ↦ ∑ j ∈ Finset.univ.filter (· ≠ i), w i j t • (y j (t - τ_d i j t) - y i t) := by
    funext t
    exact linearDelayedRHS_eq_sum_filter w τ_d y i t
  rw [hfun]
  refine integrableOn_finset_sum_fn _ fun j _ ↦ integrableOn_smul_continuousOn (hw_int i j T hT) ?_
  have hdel_cont : ContinuousOn (fun t ↦ t - τ_d i j t) (Icc 0 T) :=
    continuousOn_id.sub ((hτ_cont i j).mono fun t ht ↦ ht.1)
  have hdel_maps : MapsTo (fun t ↦ t - τ_d i j t) (Icc 0 T) (Ici (-τ)) := fun t ht ↦ by
    simp only [mem_Ici]
    linarith [(hτ_mem i j t ht.1).2, ht.1]
  have hyi_cont : ContinuousOn (y i) (Icc 0 T) :=
    (hy_cont i).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
  exact ((hy_cont j).comp hdel_cont hdel_maps).sub hyi_cont

/-- A trajectory family `y : V → ℝ → EuclideanSpace ℝ (Fin d)` is a Carathéodory solution to the
linear delayed alignment system with weights `w`, maximal delay `τ`, delays `τ_d`, and initial
history `y₀` if each `y i` is continuous on `[-τ, ∞)`, agrees with `y₀ i` on `[-τ, 0]`, is
absolutely continuous on `[0, T]` for every `T ≥ 0`, and satisfies
`HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t` for almost every `t > 0`. -/
def IsLinearDelayedAlignmentSol {V : Type*} [Fintype V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ : ℝ) (τ_d : V → V → ℝ → ℝ)
    (y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ContinuousOn (y i) (Set.Ici (-τ))) ∧
    (∀ i, Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0)) ∧
    (∀ i, ∀ T ≥ 0, AbsolutelyContinuousOnInterval (y i) 0 T) ∧
    ∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t

lemma isLinearDelayedAlignmentSol_def {V : Type*} [Fintype V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ : ℝ) (τ_d : V → V → ℝ → ℝ)
    (y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLinearDelayedAlignmentSol w τ τ_d y₀ y =
      ((∀ i, ContinuousOn (y i) (Set.Ici (-τ))) ∧
        (∀ i, Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ T ≥ 0, AbsolutelyContinuousOnInterval (y i) 0 T) ∧
        ∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
          HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t) := by
  rfl

@[simp, grind =]
theorem isLinearDelayedAlignmentSol_iff {V : Type*} [Fintype V] {d : ℕ}
    (w : V → V → ℝ → ℝ) (τ : ℝ) (τ_d : V → V → ℝ → ℝ)
    (y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLinearDelayedAlignmentSol w τ τ_d y₀ y ↔
      (∀ i, ContinuousOn (y i) (Set.Ici (-τ))) ∧
        (∀ i, Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ T ≥ 0, AbsolutelyContinuousOnInterval (y i) 0 T) ∧
        ∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
          HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t :=
  Iff.rfl

section SolAccessors

variable {V : Type*} [Fintype V] {d : ℕ}
  {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Each trajectory `y i` of a Carathéodory linear delayed alignment solution is continuous on
`[-τ, ∞)`. -/
theorem IsLinearDelayedAlignmentSol.continuousOn
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) :
    ContinuousOn (y i) (Set.Ici (-τ)) :=
  hy.1 i

/-- Each trajectory `y i` agrees with the initial datum `y₀ i` on `[-τ, 0]`. -/
theorem IsLinearDelayedAlignmentSol.eqOn_init
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) :
    Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0) :=
  hy.2.1 i

/-- Each trajectory `y i` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem IsLinearDelayedAlignmentSol.acOn_zero
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (y i) 0 T :=
  hy.2.2.1 i T hT

/-- Each trajectory `y i` is absolutely continuous on `[a, b]` whenever `0 ≤ a ≤ b`. -/
theorem IsLinearDelayedAlignmentSol.acOn_Icc
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (y i) a b :=
  (hy.acOn_zero i (ha.trans hab)).mono
    (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha)

/-- Each trajectory `y i` satisfies `HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t` for almost
every `t > 0`. -/
theorem IsLinearDelayedAlignmentSol.ae_hasDerivAt
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t :=
  hy.2.2.2 i

/-- On every compact interval `[a, b]` with `0 ≤ a`, `y i` has derivative
`linearDelayedRHS w τ_d y i t` at almost every `t ∈ [a, b]`. -/
theorem IsLinearDelayedAlignmentSol.ae_hasDerivAt_Icc
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (hy.ae_hasDerivAt i), hne0] with
    t hd ht0 ht
  exact hd (lt_of_le_of_ne (ha.trans ht.1) ht0.symm)

private lemma acOn_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) :
    (AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t) ↔
    ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, g s := by
  have hg_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have hP_ac : AbsolutelyContinuousOnInterval (fun t ↦ x a + ∫ s in a..t, g s) a b :=
    ((LipschitzWith.const (x a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  constructor
  · rintro ⟨hx_ac, hderiv⟩
    have hh_deriv : ∀ᵐ t, t ∈ uIcc a b →
        HasDerivAt (fun r ↦ x r - (x a + ∫ s in a..r, g s)) 0 t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
        hg_i.ae_hasDerivAt_integral] with t htx htg ht
      exact ((htx (uIcc_of_le hab ▸ ht)).sub
        ((htg ht a left_mem_uIcc).const_add (x a))).congr_deriv (sub_self _)
    obtain ⟨C, hC⟩ := (hx_ac.sub hP_ac).const_of_ae_hasDerivAt_zero hh_deriv
    have hC0 : C = 0 := by
      simpa only [Pi.sub_apply, intervalIntegral.integral_same, add_zero, sub_self] using
        (hC a left_mem_uIcc).symm
    intro t ht; have h := hC t (uIcc_of_le hab ▸ ht); rw [hC0] at h; exact sub_eq_zero.mp h
  · intro heq
    refine ⟨hP_ac.congr fun t ht ↦ (heq t (uIcc_of_le hab ▸ ht)).symm, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hg_i.ae_hasDerivAt_integral, hne_a, hne_b] with t htg hta htb ht
    refine ((htg (uIcc_of_le hab ▸ ht) a left_mem_uIcc).const_add (x a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb)] with u hu
    exact heq u (Ioo_subset_Icc_self hu)

/-- Integral characterization of Carathéodory linear delayed alignment solutions under continuous
bounded delays, continuous trajectories on `[-τ, ∞)`, and locally integrable weights. -/
theorem isLinearDelayedAlignmentSol_iff_integral
    (hτ : 0 ≤ τ) (hτ_cont : ∀ i j, ContinuousOn (τ_d i j) (Set.Ici 0))
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hy_cont : ∀ i, ContinuousOn (y i) (Set.Ici (-τ)))
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T)) :
    IsLinearDelayedAlignmentSol w τ τ_d y₀ y ↔
      (∀ i, Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0)) ∧
        ∀ i, ∀ t ≥ 0, y i t = y i 0 + ∫ s in 0..t, linearDelayedRHS w τ_d y i s := by
  constructor
  · intro hy
    refine ⟨hy.eqOn_init, fun i t ht ↦ ?_⟩
    have hg := integrableOn_linearDelayedRHS hτ hτ_cont hτ_mem hy_cont hw_int i ht
    exact (acOn_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hg).mp
      ⟨hy.acOn_zero i ht, hy.ae_hasDerivAt_Icc i le_rfl⟩ t ⟨ht, le_rfl⟩
  · rintro ⟨hinit, hint⟩
    have h_on_Icc : ∀ i, ∀ T ≥ 0,
        AbsolutelyContinuousOnInterval (y i) 0 T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t := by
      intro i T hT
      have hg := integrableOn_linearDelayedRHS hτ hτ_cont hτ_mem hy_cont hw_int i hT
      exact (acOn_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT hg).mpr
        fun t ht ↦ hint i t ht.1
    refine ⟨hy_cont, hinit, fun i T hT ↦ (h_on_Icc i T hT).1, fun i ↦ ?_⟩
    have hae_nat : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Icc 0 ((n : ℝ) + 1) →
        HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t :=
      ae_all_iff.mpr fun n ↦
        (ae_restrict_iff' measurableSet_Icc).mp (h_on_Icc i ((n : ℝ) + 1) (by positivity)).2
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae_nat] with t ht hpos
    exact ht ⌊t⌋₊ ⟨(mem_Ioi.mp hpos).le, (Nat.lt_floor_add_one t).le⟩

/-- Every classical solution on `(0, ∞)` that is continuous on `[-τ, ∞)` and satisfies the initial
condition on `[-τ, 0]` is a Carathéodory solution in the sense of
`DelayedAlignment.IsLinearDelayedAlignmentSol`. -/
theorem IsLinearDelayedAlignmentSol.of_hasDerivAt
    (hτ : 0 ≤ τ) (hτ_cont : ∀ i j, ContinuousOn (τ_d i j) (Set.Ici 0))
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hy_cont : ∀ i, ContinuousOn (y i) (Set.Ici (-τ)))
    (hy_init : ∀ i, Set.EqOn (y i) (y₀ i) (Set.Icc (-τ) 0))
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hderiv : ∀ i, ∀ t > 0, HasDerivAt (y i) (linearDelayedRHS w τ_d y i t) t) :
    IsLinearDelayedAlignmentSol w τ τ_d y₀ y := by
  refine ⟨hy_cont, hy_init, fun i T hT ↦ ?_, fun i ↦ ?_⟩
  · have hg := integrableOn_linearDelayedRHS hτ hτ_cont hτ_mem hy_cont hw_int i hT
    have hy_uIcc : ContinuousOn (y i) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (hy_cont i).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
    refine hy_uIcc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun t ht ↦ ?_) ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg)
    exact hderiv i t (by simpa only [min_eq_left hT] using ht.1.1)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht ↦ hderiv i t ht

/-- For any vector `v` and `0 ≤ a ≤ b`, the scalar projection `s ↦ inner ℝ (y i s) v` of a
Carathéodory linear delayed alignment solution is absolutely continuous on `[a, b]`. -/
theorem IsLinearDelayedAlignmentSol.acOn_inner
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V)
    (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun s ↦ inner ℝ (y i s) v) a b :=
  ((innerSL ℝ v).lipschitzWith.comp_absolutelyContinuousOnInterval (hy.acOn_Icc i ha hab)).congr
    fun s _ ↦ real_inner_comm (y i s) v

/-- For any vector `v`, the scalar projection `r ↦ inner ℝ (y i r) v` has derivative
`inner ℝ (linearDelayedRHS w τ_d y i s) v` at almost every `s > 0`. -/
theorem IsLinearDelayedAlignmentSol.ae_hasDerivAt_inner
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      HasDerivAt (fun r ↦ inner ℝ (y i r) v) (inner ℝ (linearDelayedRHS w τ_d y i s) v) s := by
  filter_upwards [hy.ae_hasDerivAt i] with s hs
  simpa only [inner_zero_right, zero_add] using hs.inner ℝ (hasDerivAt_const s v)

/-- For any vector `v` and `0 ≤ a`, the scalar projection `r ↦ inner ℝ (y i r) v` has derivative
`inner ℝ (linearDelayedRHS w τ_d y i s) v` at almost every `s ∈ [a, b]`. -/
theorem IsLinearDelayedAlignmentSol.ae_hasDerivAt_inner_Icc
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (i : V)
    (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun r ↦ inner ℝ (y i r) v) (inner ℝ (linearDelayedRHS w τ_d y i s) v) s := by
  filter_upwards [hy.ae_hasDerivAt_Icc i ha] with s hs
  simpa only [inner_zero_right, zero_add] using hs.inner ℝ (hasDerivAt_const s v)

end SolAccessors

end LinearDelayedSol

/-! ### Solution diameters, window extrema, and initial bounds -/

section DiametersAndWindows

private lemma le_sSup_image_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) {x : X} (hx : x ∈ K) :
    f x ≤ sSup (f '' K) :=
  le_csSup (hK.image_of_continuousOn hf).bddAbove (mem_image_of_mem f hx)

private lemma sInf_image_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) {x : X} (hx : x ∈ K) :
    sInf (f '' K) ≤ f x :=
  csInf_le (hK.image_of_continuousOn hf).bddBelow (mem_image_of_mem f hx)

private lemma exists_mem_eq_sSup_image_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ x ∈ K, f x = sSup (f '' K) := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨x, hx, le_antisymm (le_sSup_image_of_isCompact hK hf hx)
    (csSup_le (hne.image f) (forall_mem_image.mpr hmax))⟩

private lemma exists_mem_eq_sInf_image_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ x ∈ K, f x = sInf (f '' K) := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨x, hx, le_antisymm (le_csInf (hne.image f) (forall_mem_image.mpr hmin))
    (sInf_image_le_of_isCompact hK hf hx)⟩

private lemma sSup_image_le_iff_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) {C : ℝ} :
    sSup (f '' K) ≤ C ↔ ∀ x ∈ K, f x ≤ C :=
  ⟨fun h x hx ↦ (le_sSup_image_of_isCompact hK hf hx).trans h, fun h ↦ by
    obtain ⟨x, hx, heq⟩ := exists_mem_eq_sSup_image_of_isCompact hK hne hf
    exact heq ▸ h x hx⟩

private lemma le_sInf_image_iff_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) {C : ℝ} :
    C ≤ sInf (f '' K) ↔ ∀ x ∈ K, C ≤ f x :=
  ⟨fun h x hx ↦ h.trans (sInf_image_le_of_isCompact hK hf hx), fun h ↦ by
    obtain ⟨x, hx, heq⟩ := exists_mem_eq_sInf_image_of_isCompact hK hne hf
    exact heq ▸ h x hx⟩

variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

/-- Instantaneous pairwise Euclidean diameter `max_{i, j ∈ V} ‖y i t - y j t‖` of an agent
configuration family `y` at time `t`. -/
noncomputable def solDiam (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ ‖y p.1 t - y p.2 t‖)

lemma solDiam_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    solDiam y t = Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ ‖y p.1 t - y p.2 t‖) := by
  rfl

/-- Every pairwise distance `‖y i t - y j t‖` is bounded by `DelayedAlignment.solDiam y t`. -/
theorem norm_sub_le_solDiam (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : V) :
    ‖y i t - y j t‖ ≤ solDiam y t :=
  Finset.le_sup' (f := fun p : V × V ↦ ‖y p.1 t - y p.2 t‖) (Finset.mem_univ (i, j))

/-- The instantaneous diameter `DelayedAlignment.solDiam y t` is nonnegative. -/
theorem solDiam_nonneg (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ solDiam y t := by
  obtain ⟨i⟩ := ‹Nonempty V›
  simpa only [sub_self, norm_zero] using norm_sub_le_solDiam y t i i

@[simp, grind =]
theorem solDiam_le_iff {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {t C : ℝ} :
    solDiam y t ≤ C ↔ ∀ i j : V, ‖y i t - y j t‖ ≤ C := by
  rw [solDiam_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- For every time `t`, there exist agents `i, j : V` attaining `DelayedAlignment.solDiam y t`. -/
theorem exists_norm_sub_eq_solDiam (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∃ i j : V, ‖y i t - y j t‖ = solDiam y t := by
  obtain ⟨⟨i, j⟩, -, h⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : V × V ↦ ‖y p.1 t - y p.2 t‖)
  exact ⟨i, j, h.symm⟩

/-- If every agent trajectory `y i` is continuous on a set `s`, then `DelayedAlignment.solDiam y`
is continuous on `s`. -/
theorem ContinuousOn.solDiam {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hy : ∀ i, ContinuousOn (y i) s) :
    ContinuousOn (solDiam y) s :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ ((hy p.1).sub (hy p.2)).norm

/-- Minimum of the directional scalar projection `⟨y i s, v⟩` across all agents `i : V` and times
`s ∈ [a, b]`. -/
noncomputable def windowScalarMin (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : V ↦ sInf ((fun s ↦ inner ℝ (y i s) v) '' Set.Icc a b))

lemma windowScalarMin_def (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMin a b y v =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : V ↦ sInf ((fun s ↦ inner ℝ (y i s) v) '' Set.Icc a b)) := by
  rfl

/-- Maximum of the directional scalar projection `⟨y i s, v⟩` across all agents `i : V` and times
`s ∈ [a, b]`. -/
noncomputable def windowScalarMax (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : V ↦ sSup ((fun s ↦ inner ℝ (y i s) v) '' Set.Icc a b))

lemma windowScalarMax_def (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMax a b y v =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : V ↦ sSup ((fun s ↦ inner ℝ (y i s) v) '' Set.Icc a b)) := by
  rfl

/-- Generalized diameter `max_{i, j ∈ V} max_{r, s ∈ [a, b]} ‖y i r - y j s‖` over a compact time
window `[a, b]`. -/
noncomputable def windowGenDiam (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : V × V ↦
      sSup ((fun q : ℝ × ℝ ↦ ‖y p.1 q.1 - y p.2 q.2‖) '' (Set.Icc a b ×ˢ Set.Icc a b)))

lemma windowGenDiam_def (a b : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    windowGenDiam a b y =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : V × V ↦
          sSup ((fun q : ℝ × ℝ ↦ ‖y p.1 q.1 - y p.2 q.2‖) '' (Set.Icc a b ×ˢ Set.Icc a b))) := by
  rfl

/-- Maximum Euclidean norm `max_{j ∈ V} max_{s ∈ [-τ, 0]} ‖y j s‖` on the initial history interval
`[-τ, 0]`. -/
noncomputable def initNormBound (τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : V ↦ sSup ((fun s ↦ ‖y j s‖) '' Set.Icc (-τ) 0))

lemma initNormBound_def (τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    initNormBound τ y =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : V ↦ sSup ((fun s ↦ ‖y j s‖) '' Set.Icc (-τ) 0)) := by
  rfl

/-- Maximum single-agent oscillation `max_{i ∈ V} max_{r, s ∈ [-τ, 0]} ‖x i r - x i s‖` on the
initial history interval `[-τ, 0]`. -/
noncomputable def initOscBound (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : V ↦ sSup ((fun q : ℝ × ℝ ↦ ‖x i q.1 - x i q.2‖) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)))

lemma initOscBound_def (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    initOscBound τ x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : V ↦
          sSup ((fun q : ℝ × ℝ ↦ ‖x i q.1 - x i q.2‖) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))) := by
  rfl

/-- Supremum `sup_{s ∈ [-τ, 0]} solDiam x s` of the instantaneous diameter over the initial history
interval `[-τ, 0]`. -/
noncomputable def initDiamBound (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (solDiam x '' Set.Icc (-τ) 0)

lemma initDiamBound_def (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    initDiamBound τ x = sSup (solDiam x '' Set.Icc (-τ) 0) := by
  rfl

private lemma continuousOn_inner_const {y : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hy : ContinuousOn y s) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ inner ℝ (y r) v) s :=
  hy.inner continuousOn_const

/-- On `[a, b]`, `DelayedAlignment.windowScalarMin a b y v` bounds every directional projection
`⟨y i s, v⟩` from below when each `y i` is continuous on `[a, b]`. -/
theorem windowScalarMin_le_inner {a b : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i : V) {s : ℝ} (hs : s ∈ Set.Icc a b)
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMin a b y v ≤ inner ℝ (y i s) v :=
  (Finset.inf'_le (f := fun j : V ↦ sInf ((fun r ↦ inner ℝ (y j r) v) '' Icc a b))
    (Finset.mem_univ i)).trans
    (sInf_image_le_of_isCompact isCompact_Icc (continuousOn_inner_const (hy i) v) hs)

/-- On `[a, b]`, `DelayedAlignment.windowScalarMax a b y v` bounds every directional projection
`⟨y i s, v⟩` from above when each `y i` is continuous on `[a, b]`. -/
theorem inner_le_windowScalarMax {a b : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i : V) {s : ℝ} (hs : s ∈ Set.Icc a b)
    (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (y i s) v ≤ windowScalarMax a b y v :=
  (le_sSup_image_of_isCompact isCompact_Icc (continuousOn_inner_const (hy i) v) hs).trans
    (Finset.le_sup' (f := fun j : V ↦ sSup ((fun r ↦ inner ℝ (y j r) v) '' Icc a b))
      (Finset.mem_univ i))

/-- When `a ≤ b` and each `y i` is continuous on `[a, b]`, `DelayedAlignment.windowScalarMin` is
attained at some agent `i : V` and time `s ∈ [a, b]`. -/
theorem exists_inner_eq_windowScalarMin {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ i : V, ∃ s ∈ Set.Icc a b, inner ℝ (y i s) v = windowScalarMin a b y v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : V ↦ sInf ((fun r ↦ inner ℝ (y j r) v) '' Icc a b))
  obtain ⟨s, hs, hval⟩ := exists_mem_eq_sInf_image_of_isCompact isCompact_Icc
    (nonempty_Icc.mpr hab) (continuousOn_inner_const (hy i) v)
  exact ⟨i, s, hs, hval.trans hi.symm⟩

/-- When `a ≤ b` and each `y i` is continuous on `[a, b]`, `DelayedAlignment.windowScalarMax` is
attained at some agent `i : V` and time `s ∈ [a, b]`. -/
theorem exists_inner_eq_windowScalarMax {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ i : V, ∃ s ∈ Set.Icc a b, inner ℝ (y i s) v = windowScalarMax a b y v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : V ↦ sSup ((fun r ↦ inner ℝ (y j r) v) '' Icc a b))
  obtain ⟨s, hs, hval⟩ := exists_mem_eq_sSup_image_of_isCompact isCompact_Icc
    (nonempty_Icc.mpr hab) (continuousOn_inner_const (hy i) v)
  exact ⟨i, s, hs, hval.trans hi.symm⟩

/-- Greatest-lower-bound characterization of `DelayedAlignment.windowScalarMin` on `[a, b]`. -/
theorem le_windowScalarMin_iff {a b C : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    C ≤ windowScalarMin a b y v ↔ ∀ i : V, ∀ s ∈ Set.Icc a b, C ≤ inner ℝ (y i s) v := by
  rw [windowScalarMin_def, Finset.le_inf'_iff]
  refine ⟨fun h i s hs ↦ (le_sInf_image_iff_of_isCompact isCompact_Icc (nonempty_Icc.mpr hab)
      (continuousOn_inner_const (hy i) v)).mp (h i (Finset.mem_univ i)) s hs,
    fun h i _ ↦ (le_sInf_image_iff_of_isCompact isCompact_Icc (nonempty_Icc.mpr hab)
      (continuousOn_inner_const (hy i) v)).mpr (h i)⟩

/-- Least-upper-bound characterization of `DelayedAlignment.windowScalarMax` on `[a, b]`. -/
theorem windowScalarMax_le_iff {a b C : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMax a b y v ≤ C ↔ ∀ i : V, ∀ s ∈ Set.Icc a b, inner ℝ (y i s) v ≤ C := by
  rw [windowScalarMax_def, Finset.sup'_le_iff]
  refine ⟨fun h i s hs ↦ (sSup_image_le_iff_of_isCompact isCompact_Icc (nonempty_Icc.mpr hab)
      (continuousOn_inner_const (hy i) v)).mp (h i (Finset.mem_univ i)) s hs,
    fun h i _ ↦ (sSup_image_le_iff_of_isCompact isCompact_Icc (nonempty_Icc.mpr hab)
      (continuousOn_inner_const (hy i) v)).mpr (h i)⟩

/-- For `a ≤ b` and continuous trajectories on `[a, b]`, `windowScalarMin a b y v` is at most
`windowScalarMax a b y v`. -/
theorem windowScalarMin_le_windowScalarMax {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMin a b y v ≤ windowScalarMax a b y v := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact (windowScalarMin_le_inner hy i (left_mem_Icc.mpr hab) v).trans
    (inner_le_windowScalarMax hy i (left_mem_Icc.mpr hab) v)

/-- The directional oscillation `windowScalarMax a b y v - windowScalarMin a b y v` is nonnegative
when `a ≤ b` and each `y i` is continuous on `[a, b]`. -/
theorem windowScalarMax_sub_windowScalarMin_nonneg {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ windowScalarMax a b y v - windowScalarMin a b y v :=
  sub_nonneg.mpr (windowScalarMin_le_windowScalarMax hab hy v)

/-- Negation duality between `DelayedAlignment.windowScalarMin` at `-v` and
`DelayedAlignment.windowScalarMax` at `v`. -/
theorem windowScalarMin_neg {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMin a b y (-v) = -windowScalarMax a b y v := by
  apply le_antisymm
  · obtain ⟨i, s, hs, hmax⟩ := exists_inner_eq_windowScalarMax hab hy v
    have hle := windowScalarMin_le_inner hy i hs (-v)
    rwa [inner_neg_right, hmax] at hle
  · obtain ⟨i, s, hs, hmin⟩ := exists_inner_eq_windowScalarMin hab hy (-v)
    have hle := inner_le_windowScalarMax hy i hs v
    rw [← hmin, inner_neg_right, neg_le_neg_iff]
    exact hle

/-- Negation duality between `DelayedAlignment.windowScalarMax` at `-v` and
`DelayedAlignment.windowScalarMin` at `v`. -/
theorem windowScalarMax_neg {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMax a b y (-v) = -windowScalarMin a b y v := by
  have h := windowScalarMin_neg hab hy (-v)
  rw [neg_neg] at h
  linarith

private lemma continuousOn_prod_norm_sub {a b : ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ‖f q.1 - g q.2‖) (Icc a b ×ˢ Icc a b) :=
  ((hf.comp continuousOn_fst fun _ hq ↦ (mem_prod.mp hq).1).sub
    (hg.comp continuousOn_snd fun _ hq ↦ (mem_prod.mp hq).2)).norm

/-- On `[a, b]`, every two-time pairwise distance `‖y i r - y j s‖` is bounded by
`DelayedAlignment.windowGenDiam a b y`. -/
theorem norm_sub_le_windowGenDiam {a b : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i j : V)
    {r s : ℝ} (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    ‖y i r - y j s‖ ≤ windowGenDiam a b y :=
  (le_sSup_image_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    (continuousOn_prod_norm_sub (hy i) (hy j)) (mk_mem_prod hr hs)).trans
    (Finset.le_sup' (f := fun p : V × V ↦
      sSup ((fun q : ℝ × ℝ ↦ ‖y p.1 q.1 - y p.2 q.2‖) '' (Icc a b ×ˢ Icc a b)))
      (Finset.mem_univ (i, j)))

/-- When `a ≤ b` and each `y i` is continuous on `[a, b]`, `DelayedAlignment.windowGenDiam a b y`
is attained at some pair of agents `i, j : V` and times `r, s ∈ [a, b]`. -/
theorem exists_norm_sub_eq_windowGenDiam {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i j : V, ∃ r ∈ Set.Icc a b, ∃ s ∈ Set.Icc a b,
      ‖y i r - y j s‖ = windowGenDiam a b y := by
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : V × V ↦ sSup ((fun q : ℝ × ℝ ↦ ‖y p.1 q.1 - y p.2 q.2‖) '' (Icc a b ×ˢ Icc a b)))
  obtain ⟨⟨r, s⟩, hrs, hval⟩ := exists_mem_eq_sSup_image_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) ((nonempty_Icc.mpr hab).prod (nonempty_Icc.mpr hab))
    (continuousOn_prod_norm_sub (hy i) (hy j))
  exact ⟨i, j, r, hrs.1, s, hrs.2, hval.trans hij.symm⟩

/-- Least-upper-bound characterization of `DelayedAlignment.windowGenDiam` on `[a, b]`. -/
theorem windowGenDiam_le_iff {a b C : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    windowGenDiam a b y ≤ C ↔
      ∀ i j : V, ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖y i r - y j s‖ ≤ C := by
  refine ⟨fun h i j r hr s hs ↦ (norm_sub_le_windowGenDiam hy i j hr hs).trans h, fun h ↦ ?_⟩
  obtain ⟨i, j, r, hr, s, hs, heq⟩ := exists_norm_sub_eq_windowGenDiam hab hy
  exact heq ▸ h i j r hr s hs

/-- For `a ≤ b` and continuous trajectories on `[a, b]`, `DelayedAlignment.windowGenDiam a b y` is
nonnegative. -/
theorem windowGenDiam_nonneg {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    0 ≤ windowGenDiam a b y := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have ha := left_mem_Icc.mpr hab
  simpa only [sub_self, norm_zero] using norm_sub_le_windowGenDiam hy i i ha ha

/-- For every `t ∈ [a, b]`, the instantaneous diameter `solDiam y t` is bounded by
`windowGenDiam a b y`. -/
theorem solDiam_le_windowGenDiam {a b : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    solDiam y t ≤ windowGenDiam a b y :=
  solDiam_le_iff.mpr fun i j ↦ norm_sub_le_windowGenDiam hy i j ht ht

/-- By Cauchy–Schwarz, the directional oscillation
`windowScalarMax a b y v - windowScalarMin a b y v` is bounded by `‖v‖ * windowGenDiam a b y`. -/
theorem windowScalarMax_sub_windowScalarMin_le_mul_windowGenDiam {a b : ℝ} (hab : a ≤ b)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b))
    (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMax a b y v - windowScalarMin a b y v ≤ ‖v‖ * windowGenDiam a b y := by
  obtain ⟨i, r, hr, hmax⟩ := exists_inner_eq_windowScalarMax hab hy v
  obtain ⟨j, s, hs, hmin⟩ := exists_inner_eq_windowScalarMin hab hy v
  calc
    windowScalarMax a b y v - windowScalarMin a b y v
      = inner ℝ (y i r - y j s) v := by rw [← hmax, ← hmin, inner_sub_left]
    _ ≤ ‖y i r - y j s‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ windowGenDiam a b y * ‖v‖ :=
      mul_le_mul_of_nonneg_right (norm_sub_le_windowGenDiam hy i j hr hs) (norm_nonneg v)
    _ = ‖v‖ * windowGenDiam a b y := mul_comm _ _

/-- If an anchor vector `u` pulls every agent projection on `[a₁, b₁]` toward `[m₀, M₀]` with
contraction factor `Γ`, then the directional oscillation contracts by `1 - Γ`. -/
theorem windowScalarMax_sub_windowScalarMin_le_one_sub_mul
    {a₀ b₀ a₁ b₁ Γ : ℝ} (hab₁ : a₁ ≤ b₁)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy₁ : ∀ i, ContinuousOn (y i) (Set.Icc a₁ b₁))
    (u v : EuclideanSpace ℝ (Fin d))
    (hlo : ∀ i : V, ∀ t ∈ Set.Icc a₁ b₁,
      windowScalarMin a₀ b₀ y v + Γ * (inner ℝ u v - windowScalarMin a₀ b₀ y v) ≤
        inner ℝ (y i t) v)
    (hhi : ∀ i : V, ∀ t ∈ Set.Icc a₁ b₁,
      inner ℝ (y i t) v ≤
        windowScalarMax a₀ b₀ y v - Γ * (windowScalarMax a₀ b₀ y v - inner ℝ u v)) :
    windowScalarMax a₁ b₁ y v - windowScalarMin a₁ b₁ y v ≤
      (1 - Γ) * (windowScalarMax a₀ b₀ y v - windowScalarMin a₀ b₀ y v) := by
  obtain ⟨i, r, hr, hmax⟩ := exists_inner_eq_windowScalarMax hab₁ hy₁ v
  obtain ⟨j, s, hs, hmin⟩ := exists_inner_eq_windowScalarMin hab₁ hy₁ v
  have h1 := hhi i r hr
  have h2 := hlo j s hs
  linarith

/-- If every directional oscillation from `[a₀, b₀]` to `[a₁, b₁]` contracts by `1 - Γ` with
`Γ ≤ 1`, then the generalized diameter contracts by `1 - Γ`. -/
theorem windowGenDiam_le_one_sub_mul {a₀ b₀ a₁ b₁ Γ : ℝ} (hab₀ : a₀ ≤ b₀) (hab₁ : a₁ ≤ b₁)
    (hΓ : Γ ≤ 1) {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy₀ : ∀ i, ContinuousOn (y i) (Set.Icc a₀ b₀))
    (hy₁ : ∀ i, ContinuousOn (y i) (Set.Icc a₁ b₁))
    (hosc : ∀ v : EuclideanSpace ℝ (Fin d),
      windowScalarMax a₁ b₁ y v - windowScalarMin a₁ b₁ y v ≤
        (1 - Γ) * (windowScalarMax a₀ b₀ y v - windowScalarMin a₀ b₀ y v)) :
    windowGenDiam a₁ b₁ y ≤ (1 - Γ) * windowGenDiam a₀ b₀ y := by
  obtain ⟨i, j, r, hr, s, hs, hD₁⟩ := exists_norm_sub_eq_windowGenDiam hab₁ hy₁
  by_cases hzero : ‖y i r - y j s‖ = 0
  · rw [← hD₁, hzero]
    exact mul_nonneg (sub_nonneg.mpr hΓ) (windowGenDiam_nonneg hab₀ hy₀)
  · set diff := y i r - y j s
    set v : EuclideanSpace ℝ (Fin d) := ‖diff‖⁻¹ • diff
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzero]
    have hinner : ‖diff‖ = inner ℝ (y i r) v - inner ℝ (y j s) v := by
      rw [← inner_sub_left]
      simp only [v, diff, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hzero]
    calc
      windowGenDiam a₁ b₁ y = inner ℝ (y i r) v - inner ℝ (y j s) v := hD₁.symm.trans hinner
      _ ≤ windowScalarMax a₁ b₁ y v - windowScalarMin a₁ b₁ y v :=
        sub_le_sub (inner_le_windowScalarMax hy₁ i hr v) (windowScalarMin_le_inner hy₁ j hs v)
      _ ≤ (1 - Γ) * (windowScalarMax a₀ b₀ y v - windowScalarMin a₀ b₀ y v) := hosc v
      _ ≤ (1 - Γ) * (‖v‖ * windowGenDiam a₀ b₀ y) :=
        mul_le_mul_of_nonneg_left
          (windowScalarMax_sub_windowScalarMin_le_mul_windowGenDiam hab₀ hy₀ v) (sub_nonneg.mpr hΓ)
      _ = (1 - Γ) * windowGenDiam a₀ b₀ y := by rw [hv_norm, one_mul]

/-- Pointwise upper bound `‖y j s‖ ≤ initNormBound τ y` on the initial history interval
`[-τ, 0]`. -/
theorem norm_le_initNormBound_of_mem {τ : ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ j, ContinuousOn (y j) (Set.Icc (-τ) 0)) (j : V) {s : ℝ} (hs : s ∈ Set.Icc (-τ) 0) :
    ‖y j s‖ ≤ initNormBound τ y :=
  (le_sSup_image_of_isCompact isCompact_Icc (hy j).norm hs).trans
    (Finset.le_sup' (f := fun k : V ↦ sSup ((fun r ↦ ‖y k r‖) '' Icc (-τ) 0))
      (Finset.mem_univ j))

/-- Attainment of `DelayedAlignment.initNormBound τ y` on `[-τ, 0]` when `0 ≤ τ`. -/
theorem exists_norm_eq_initNormBound {τ : ℝ} (hτ : 0 ≤ τ)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, ContinuousOn (y j) (Set.Icc (-τ) 0)) :
    ∃ j : V, ∃ s ∈ Set.Icc (-τ) 0, ‖y j s‖ = initNormBound τ y := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : V ↦ sSup ((fun r ↦ ‖y k r‖) '' Icc (-τ) 0))
  obtain ⟨s, hs, hval⟩ := exists_mem_eq_sSup_image_of_isCompact isCompact_Icc
    (nonempty_Icc.mpr (neg_nonpos.mpr hτ)) (hy j).norm
  exact ⟨j, s, hs, hval.trans hj.symm⟩

/-- Least-upper-bound characterization of `DelayedAlignment.initNormBound τ y`. -/
theorem initNormBound_le_iff {τ C : ℝ} (hτ : 0 ≤ τ)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, ContinuousOn (y j) (Set.Icc (-τ) 0)) :
    initNormBound τ y ≤ C ↔ ∀ j : V, ∀ s ∈ Set.Icc (-τ) 0, ‖y j s‖ ≤ C := by
  refine ⟨fun h j s hs ↦ (norm_le_initNormBound_of_mem hy j hs).trans h, fun h ↦ ?_⟩
  obtain ⟨j, s, hs, heq⟩ := exists_norm_eq_initNormBound hτ hy
  exact heq ▸ h j s hs

/-- Nonnegativity of `DelayedAlignment.initNormBound τ y` when `0 ≤ τ`. -/
theorem initNormBound_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, ContinuousOn (y j) (Set.Icc (-τ) 0)) :
    0 ≤ initNormBound τ y := by
  obtain ⟨j⟩ := ‹Nonempty V›
  exact (norm_nonneg (y j 0)).trans
    (norm_le_initNormBound_of_mem hy j (right_mem_Icc.mpr (neg_nonpos.mpr hτ)))

/-- `DelayedAlignment.initNormBound` depends only on the restriction of `y` to `[-τ, 0]`. -/
theorem initNormBound_congr {τ : ℝ} {y₁ y₂ : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (heq : ∀ j, Set.EqOn (y₁ j) (y₂ j) (Set.Icc (-τ) 0)) :
    initNormBound τ y₁ = initNormBound τ y₂ := by
  simp only [initNormBound_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  congr 1
  exact image_congr fun s hs ↦ by rw [heq j hs]

/-- Pointwise upper bound `‖x i r - x i s‖ ≤ initOscBound τ x` for `r, s ∈ [-τ, 0]`. -/
theorem norm_sub_le_initOscBound_of_mem {τ : ℝ} {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) (i : V)
    {r s : ℝ} (hr : r ∈ Set.Icc (-τ) 0) (hs : s ∈ Set.Icc (-τ) 0) :
    ‖x i r - x i s‖ ≤ initOscBound τ x :=
  (le_sSup_image_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    (continuousOn_prod_norm_sub (hx i) (hx i)) (mk_mem_prod hr hs)).trans
    (Finset.le_sup' (f := fun k : V ↦
      sSup ((fun q : ℝ × ℝ ↦ ‖x k q.1 - x k q.2‖) '' (Icc (-τ) 0 ×ˢ Icc (-τ) 0)))
      (Finset.mem_univ i))

/-- Attainment of `DelayedAlignment.initOscBound τ x` on `[-τ, 0]` when `0 ≤ τ`. -/
theorem exists_norm_sub_eq_initOscBound {τ : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    ∃ i : V, ∃ r ∈ Set.Icc (-τ) 0, ∃ s ∈ Set.Icc (-τ) 0,
      ‖x i r - x i s‖ = initOscBound τ x := by
  have hne := nonempty_Icc.mpr (neg_nonpos.mpr hτ)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : V ↦ sSup ((fun q : ℝ × ℝ ↦ ‖x k q.1 - x k q.2‖) '' (Icc (-τ) 0 ×ˢ Icc (-τ) 0)))
  obtain ⟨⟨r, s⟩, hrs, hval⟩ := exists_mem_eq_sSup_image_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) (hne.prod hne) (continuousOn_prod_norm_sub (hx i) (hx i))
  exact ⟨i, r, hrs.1, s, hrs.2, hval.trans hi.symm⟩

/-- Least-upper-bound characterization of `DelayedAlignment.initOscBound τ x`. -/
theorem initOscBound_le_iff {τ C : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    initOscBound τ x ≤ C ↔
      ∀ i : V, ∀ r ∈ Set.Icc (-τ) 0, ∀ s ∈ Set.Icc (-τ) 0, ‖x i r - x i s‖ ≤ C := by
  refine ⟨fun h i r hr s hs ↦ (norm_sub_le_initOscBound_of_mem hx i hr hs).trans h, fun h ↦ ?_⟩
  obtain ⟨i, r, hr, s, hs, heq⟩ := exists_norm_sub_eq_initOscBound hτ hx
  exact heq ▸ h i r hr s hs

/-- Nonnegativity of `DelayedAlignment.initOscBound τ x` when `0 ≤ τ`. -/
theorem initOscBound_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    0 ≤ initOscBound τ x := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have h0 := right_mem_Icc.mpr (neg_nonpos.mpr hτ)
  simpa only [sub_self, norm_zero] using norm_sub_le_initOscBound_of_mem hx i h0 h0

/-- `DelayedAlignment.initOscBound` depends only on the restriction of `x` to `[-τ, 0]`. -/
theorem initOscBound_congr {τ : ℝ} {x₁ x₂ : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (heq : ∀ i, Set.EqOn (x₁ i) (x₂ i) (Set.Icc (-τ) 0)) :
    initOscBound τ x₁ = initOscBound τ x₂ := by
  simp only [initOscBound_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  congr 1
  exact image_congr fun q hq ↦ by rw [heq i hq.1, heq i hq.2]

/-- Pointwise upper bound `solDiam x s ≤ initDiamBound τ x` for `s ∈ [-τ, 0]`. -/
theorem solDiam_le_initDiamBound_of_mem {τ : ℝ} {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) {s : ℝ} (hs : s ∈ Set.Icc (-τ) 0) :
    solDiam x s ≤ initDiamBound τ x :=
  le_sSup_image_of_isCompact isCompact_Icc (ContinuousOn.solDiam hx) hs

/-- Attainment of `DelayedAlignment.initDiamBound τ x` on `[-τ, 0]` when `0 ≤ τ`. -/
theorem exists_solDiam_eq_initDiamBound {τ : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    ∃ s ∈ Set.Icc (-τ) 0, solDiam x s = initDiamBound τ x :=
  exists_mem_eq_sSup_image_of_isCompact isCompact_Icc (nonempty_Icc.mpr (neg_nonpos.mpr hτ))
    (ContinuousOn.solDiam hx)

/-- Least-upper-bound characterization of `DelayedAlignment.initDiamBound τ x`. -/
theorem initDiamBound_le_iff {τ C : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    initDiamBound τ x ≤ C ↔ ∀ s ∈ Set.Icc (-τ) 0, solDiam x s ≤ C :=
  sSup_image_le_iff_of_isCompact isCompact_Icc (nonempty_Icc.mpr (neg_nonpos.mpr hτ))
    (ContinuousOn.solDiam hx)

/-- Nonnegativity of `DelayedAlignment.initDiamBound τ x` when `0 ≤ τ`. -/
theorem initDiamBound_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    0 ≤ initDiamBound τ x :=
  (solDiam_nonneg x 0).trans
    (solDiam_le_initDiamBound_of_mem hx (right_mem_Icc.mpr (neg_nonpos.mpr hτ)))

/-- `DelayedAlignment.initDiamBound` depends only on the restriction of `x` to `[-τ, 0]`. -/
theorem initDiamBound_congr {τ : ℝ} {x₁ x₂ : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (heq : ∀ i, Set.EqOn (x₁ i) (x₂ i) (Set.Icc (-τ) 0)) :
    initDiamBound τ x₁ = initDiamBound τ x₂ := by
  simp only [initDiamBound_def]
  congr 1
  refine image_congr fun s hs ↦ ?_
  simp only [solDiam_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ by rw [heq p.1 hs, heq p.2 hs]

end DiametersAndWindows

/-! ### Unified directional monotonicity, generalized-diameter decay, and norm invariance -/

section MonotonicityAndInvariance

private lemma continuousOn_window_of_sol {V : Type*} [Fintype V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) {t₀ b : ℝ} (ht₀ : 0 ≤ t₀) (i : V) :
    ContinuousOn (y i) (Icc (t₀ - τ) b) :=
  (hy.continuousOn i).mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]

variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
  {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}

/-- **Directional upper-bound invariance for linear delayed alignment solutions.**
If `y` is a Carathéodory solution to a linear delayed alignment system with `0 < τ`, delays in
`[0, τ]`, locally integrable weights, and almost-everywhere nonnegative weights on `(0, ∞)`, then
for every `t₀ ≥ 0`, every `t ≥ t₀ - τ`, every agent `i`, and every direction `v`,
`⟨y i t, v⟩ ≤ windowScalarMax (t₀ - τ) t₀ y v`. -/
theorem inner_le_windowScalarMax_of_ge
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ - τ ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (y i t) v ≤ windowScalarMax (t₀ - τ) t₀ y v := by
  classical
  let t₁ : ℝ := max t₀ t
  have ht₀_sub : t₀ - τ ≤ t₀ := by linarith
  have ht₁_sub : t₀ - τ ≤ t₁ := ht₀_sub.trans (le_max_left t₀ t)
  have hy_c₀ : ∀ k, ContinuousOn (y k) (Icc (t₀ - τ) t₀) :=
    fun k ↦ continuousOn_window_of_sol hy ht₀ k
  have hy_c₁ : ∀ k, ContinuousOn (y k) (Icc (t₀ - τ) t₁) :=
    fun k ↦ continuousOn_window_of_sol hy ht₀ k
  let M : ℝ := windowScalarMax (t₀ - τ) t₀ y v
  let B : ℝ := windowScalarMax (t₀ - τ) t₁ y v - M
  have hit : inner ℝ (y i t) v ≤ M + B := by
    simpa only [B, add_sub_cancel] using inner_le_windowScalarMax hy_c₁ i ⟨ht, le_max_right t₀ t⟩ v
  suffices hB_le : B ≤ 0 by linarith
  by_contra! hB
  obtain ⟨i₀, t_star, ht_star_mem, ht_star_eq⟩ := exists_inner_eq_windowScalarMax ht₁_sub hy_c₁ v
  have ht_star_val : inner ℝ (y i₀ t_star) v = M + B := by
    simpa only [B, add_sub_cancel] using ht_star_eq
  have ht_star_gt : t₀ < t_star := by
    by_contra! hle
    have hleM := inner_le_windowScalarMax hy_c₀ i₀ ⟨ht_star_mem.1, hle⟩ v
    linarith [show inner ℝ (y i₀ t_star) v ≤ M from hleM]
  have ht_star_le : t₀ ≤ t_star := ht_star_gt.le
  have ht_star_nonneg : 0 ≤ t_star := ht₀.trans ht_star_le
  let wSum : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.univ.filter (· ≠ i₀), w i₀ j s
  have hwSum_int : IntervalIntegrable wSum volume t₀ t_star :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_star_le).mpr
      ((integrableOn_finset_sum_fn _ fun j _ ↦ hw_int i₀ j t_star ht_star_nonneg).mono_set
        (Icc_subset_Icc_left ht₀))
  let W : ℝ → ℝ := fun s ↦ ∫ ξ in t₀..s, wSum ξ
  let g : ℝ → ℝ := fun s ↦ inner ℝ (y i₀ s) v - M - B
  let f : ℝ → ℝ := fun s ↦ Real.exp (W s) * g s
  have hW_ac : AbsolutelyContinuousOnInterval W t₀ t_star :=
    hwSum_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hExp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (W s)) t₀ t_star :=
    hW_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hg_ac : AbsolutelyContinuousOnInterval g t₀ t_star :=
    ((hy.acOn_inner i₀ v ht₀ ht_star_le).sub
      (LipschitzWith.const M).lipschitzOnWith.absolutelyContinuousOnInterval).sub
      (LipschitzWith.const B).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf_ac : AbsolutelyContinuousOnInterval f t₀ t_star := hExp_ac.mul hg_ac
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have hw_ae : ∀ᵐ s : ℝ, ∀ j : V, s ∈ Ioi 0 → 0 ≤ w i₀ j s :=
    ae_all_iff.mpr fun j ↦ (ae_restrict_iff' measurableSet_Ioi).mp (hw_nn i₀ j)
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Icc t₀ t_star), deriv f s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hwSum_int.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt_inner_Icc i₀ v ht₀),
      hw_ae, hne0] with s hsW hsy hsw hs0 hs
    have hs_uIcc : s ∈ uIcc t₀ t_star := uIcc_of_le ht_star_le ▸ hs
    have hdW : HasDerivAt (fun r ↦ Real.exp (W r)) (Real.exp (W s) * wSum s) s :=
      (hsW hs_uIcc t₀ left_mem_uIcc).exp
    have hdg : HasDerivAt g (inner ℝ (linearDelayedRHS w τ_d y i₀ s) v) s := by
      simpa only [g, sub_sub] using (hsy hs).sub_const (M + B)
    have hdf : HasDerivAt f
        (Real.exp (W s) * ∑ j ∈ Finset.univ.filter (· ≠ i₀),
          w i₀ j s * (inner ℝ (y j (s - τ_d i₀ j s)) v - M - B)) s := by
      refine (hdW.mul hdg).congr_deriv ?_
      rw [inner_linearDelayedRHS]
      simp only [wSum, g]
      rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdf.deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (Finset.sum_nonpos fun j _ ↦ ?_)
    have hs_pos : s ∈ Ioi (0 : ℝ) := lt_of_le_of_ne (ht₀.trans hs.1) hs0.symm
    have hτ_s := hτ_mem i₀ j s (ht₀.trans hs.1)
    have hdel_mem : s - τ_d i₀ j s ∈ Icc (t₀ - τ) t₁ :=
      ⟨by linarith [hs.1, hτ_s.2], by linarith [hs.2, ht_star_mem.2, hτ_s.1]⟩
    have hdel_le : inner ℝ (y j (s - τ_d i₀ j s)) v - M - B ≤ 0 := by
      have h1 := inner_le_windowScalarMax hy_c₁ j hdel_mem v
      linarith [show windowScalarMax (t₀ - τ) t₁ y v = M + B by simp [B]]
    exact mul_nonpos_of_nonneg_of_nonpos (hsw j hs_pos) hdel_le
  have hint_le : f t_star - f t₀ ≤ 0 := by
    rw [← hf_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := t_star)]
    exact intervalIntegral.integral_mono_ae_restrict ht_star_le hf_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  have hft_star : f t_star = 0 := by simp [f, g, ht_star_val]
  have hft₀ : f t₀ < 0 := by
    have hy_t₀ : inner ℝ (y i₀ t₀) v ≤ M :=
      inner_le_windowScalarMax hy_c₀ i₀ ⟨ht₀_sub, le_rfl⟩ v
    have hW0 : Real.exp (W t₀) = 1 := by simp [W]
    simp only [f, g, hW0, one_mul]
    linarith
  linarith

/-- **Directional lower-bound invariance for linear delayed alignment solutions.**
Under the hypotheses of `DelayedAlignment.inner_le_windowScalarMax_of_ge`, for every `t₀ ≥ 0`,
`t ≥ t₀ - τ`, agent `i`, and direction `v`, `windowScalarMin (t₀ - τ) t₀ y v ≤ ⟨y i t, v⟩`. -/
theorem windowScalarMin_le_inner_of_ge
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ - τ ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    windowScalarMin (t₀ - τ) t₀ y v ≤ inner ℝ (y i t) v := by
  have h := inner_le_windowScalarMax_of_ge hy hτ hτ_mem hw_int hw_nn ht₀ ht i (-v)
  have hy_c₀ : ∀ k, ContinuousOn (y k) (Icc (t₀ - τ) t₀) :=
    fun k ↦ continuousOn_window_of_sol hy ht₀ k
  rw [inner_neg_right, windowScalarMax_neg (by linarith) hy_c₀] at h
  linarith

/-- **Two-time pairwise distance bound by generalized window diameter.**
Under the hypotheses of `DelayedAlignment.inner_le_windowScalarMax_of_ge`, for every `t₀ ≥ 0`,
`s, t ≥ t₀ - τ`, and agents `i, j`, `‖y i s - y j t‖ ≤ windowGenDiam (t₀ - τ) t₀ y`. -/
theorem norm_sub_le_windowGenDiam_of_ge
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t₀ s t : ℝ} (ht₀ : 0 ≤ t₀) (hs : t₀ - τ ≤ s) (ht : t₀ - τ ≤ t) (i j : V) :
    ‖y i s - y j t‖ ≤ windowGenDiam (t₀ - τ) t₀ y := by
  have hab : t₀ - τ ≤ t₀ := by linarith
  have hy_c₀ : ∀ k, ContinuousOn (y k) (Icc (t₀ - τ) t₀) :=
    fun k ↦ continuousOn_window_of_sol hy ht₀ k
  by_cases hzero : ‖y i s - y j t‖ = 0
  · rw [hzero]
    exact windowGenDiam_nonneg hab hy_c₀
  · set diff := y i s - y j t
    set v : EuclideanSpace ℝ (Fin d) := ‖diff‖⁻¹ • diff
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzero]
    have hinner : ‖diff‖ = inner ℝ (y i s) v - inner ℝ (y j t) v := by
      rw [← inner_sub_left]
      simp only [v, diff, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hzero]
    calc
      ‖y i s - y j t‖ = inner ℝ (y i s) v - inner ℝ (y j t) v := hinner
      _ ≤ windowScalarMax (t₀ - τ) t₀ y v - windowScalarMin (t₀ - τ) t₀ y v :=
        sub_le_sub (inner_le_windowScalarMax_of_ge hy hτ hτ_mem hw_int hw_nn ht₀ hs i v)
          (windowScalarMin_le_inner_of_ge hy hτ hτ_mem hw_int hw_nn ht₀ ht j v)
      _ ≤ ‖v‖ * windowGenDiam (t₀ - τ) t₀ y :=
        windowScalarMax_sub_windowScalarMin_le_mul_windowGenDiam hab hy_c₀ v
      _ = windowGenDiam (t₀ - τ) t₀ y := by rw [hv_norm, one_mul]

/-- **Monotonicity of generalized window diameters.**
Under the hypotheses of `DelayedAlignment.inner_le_windowScalarMax_of_ge`, for `0 ≤ t₀ ≤ t₁`,
`windowGenDiam (t₁ - τ) t₁ y ≤ windowGenDiam (t₀ - τ) t₀ y`. -/
theorem windowGenDiam_anti
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    windowGenDiam (t₁ - τ) t₁ y ≤ windowGenDiam (t₀ - τ) t₀ y := by
  have hy_c₁ : ∀ k, ContinuousOn (y k) (Icc (t₁ - τ) t₁) :=
    fun k ↦ continuousOn_window_of_sol hy (ht₀.trans hle) k
  refine (windowGenDiam_le_iff (by linarith) hy_c₁).mpr fun i j r hr s hs ↦ ?_
  exact norm_sub_le_windowGenDiam_of_ge hy hτ hτ_mem hw_int hw_nn ht₀
    (by linarith [hr.1]) (by linarith [hs.1]) i j

/-- **Instantaneous diameter bound by generalized window diameter.**
Under the hypotheses of `DelayedAlignment.inner_le_windowScalarMax_of_ge`, for `0 ≤ t₀` and
`t ≥ t₀ - τ`, `solDiam y t ≤ windowGenDiam (t₀ - τ) t₀ y`. -/
theorem solDiam_le_windowGenDiam_of_ge
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ - τ ≤ t) :
    solDiam y t ≤ windowGenDiam (t₀ - τ) t₀ y :=
  solDiam_le_iff.mpr fun i j ↦
    norm_sub_le_windowGenDiam_of_ge hy hτ hτ_mem hw_int hw_nn ht₀ ht ht i j

/-- **Uniform trajectory norm bound by initial history norm.**
Under the hypotheses of `DelayedAlignment.inner_le_windowScalarMax_of_ge`, for every `t ≥ -τ` and
every agent `i`, `‖y i t‖ ≤ initNormBound τ y`. -/
theorem norm_le_initNormBound
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    {t : ℝ} (ht : -τ ≤ t) (i : V) :
    ‖y i t‖ ≤ initNormBound τ y := by
  have hy_init_c : ∀ k, ContinuousOn (y k) (Icc (-τ) 0) :=
    fun k ↦ (hy.continuousOn k).mono fun s hs ↦ hs.1
  by_cases hzero : ‖y i t‖ = 0
  · rw [hzero]
    exact initNormBound_nonneg hτ.le hy_init_c
  · set v : EuclideanSpace ℝ (Fin d) := ‖y i t‖⁻¹ • y i t
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzero]
    have hinner : ‖y i t‖ = inner ℝ (y i t) v := by
      simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hzero]
    have hmax := inner_le_windowScalarMax_of_ge hy hτ hτ_mem hw_int hw_nn
      (le_rfl : (0 : ℝ) ≤ 0) (by linarith : 0 - τ ≤ t) i v
    rw [zero_sub] at hmax
    refine (hinner.trans_le hmax).trans ((windowScalarMax_le_iff (by linarith) hy_init_c v).mpr ?_)
    intro j s hs
    calc
      inner ℝ (y j s) v ≤ ‖y j s‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖y j s‖ := by rw [hv_norm, mul_one]
      _ ≤ initNormBound τ y := norm_le_initNormBound_of_mem hy_init_c j hs

end MonotonicityAndInvariance

/-! ### Scalar integrating-factor Grönwall step lemmas -/

section ScalarGronwallSteps

private lemma acOn_exp_linear (lam a c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (lam * (s - a))) c d := by
  have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (lam * (s - a))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    (a := c) (b := d)).comp_of_contDiffAt fun _ _ ↦ hcd.contDiffAt

private lemma hasDerivAt_exp_linear_mul_sub {u : ℝ → ℝ} {lam a M s u' : ℝ}
    (hu' : HasDerivAt u u' s) :
    HasDerivAt (fun r ↦ Real.exp (lam * (r - a)) * (u r - M))
      (Real.exp (lam * (s - a)) * (u' - lam * (M - u s))) s := by
  have hlin : HasDerivAt (fun r ↦ lam * (r - a)) lam s :=
    ((hasDerivAt_const s lam).mul ((hasDerivAt_id' s).sub_const a)).congr_deriv (by ring)
  exact (hlin.exp.mul (hu'.sub_const M)).congr_deriv (by ring)

/-- **Pointwise scalar integrating-factor Grönwall upper bound.**
If `u` is absolutely continuous on `[a, b]` and satisfies `u'(s) ≤ K * (M - u(s))` almost
everywhere on `[a, b]`, then `u t ≤ M - exp(-K * (t - a)) * (M - u a)` for all `t ∈ [a, b]`. -/
theorem le_sub_exp_mul_sub_of_ae_hasDerivAt_le {u : ℝ → ℝ} {a b K M : ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ u' ≤ K * (M - u s))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u t ≤ M - Real.exp (-K * (t - a)) * (M - u a) := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (K * (s - a)) * (u s - M)
  have hu_at : AbsolutelyContinuousOnInterval u a t :=
    hu.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    (acOn_exp_linear K a a t).mul
      (hu_at.sub (LipschitzWith.const M).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hst
    obtain ⟨u', hu', hle⟩ := hs ⟨hst.1, hst.2.trans ht.2⟩
    rw [(hasDerivAt_exp_linear_mul_sub hu').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  have hΦa : Φ a = u a - M := by simp [Φ]
  have hmul := mul_le_mul_of_nonneg_left (show Φ t ≤ u a - M by linarith)
    (Real.exp_nonneg (-K * (t - a)))
  have hcancel : Real.exp (-K * (t - a)) * Φ t = u t - M := by
    simp only [Φ, ← mul_assoc, ← Real.exp_add]
    have h0 : -K * (t - a) + K * (t - a) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  linarith

/-- **Uniform-window scalar integrating-factor Grönwall upper bound.**
If `a ≤ b`, `0 ≤ K`, `u a ≤ M`, `u` is absolutely continuous on `[a, b]`, and
`u'(s) ≤ K * (M - u(s))` almost everywhere on `[a, b]`, then
`u t ≤ M - exp(-K * (b - a)) * (M - u a)` for all `t ∈ [a, b]`. -/
theorem le_sub_exp_mul_of_ae_hasDerivAt_le {u : ℝ → ℝ} {a b K M : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hua : u a ≤ M) (hu : AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ u' ≤ K * (M - u s))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u t ≤ M - Real.exp (-K * (b - a)) * (M - u a) := by
  have hpt := le_sub_exp_mul_sub_of_ae_hasDerivAt_le hab hu hderiv ht
  have hexp : Real.exp (-K * (b - a)) ≤ Real.exp (-K * (t - a)) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hprod := mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hua)
  linarith

/-- **Pointwise scalar integrating-factor Grönwall lower bound.**
If `u` is absolutely continuous on `[a, b]` and satisfies `-K * (u(s) - m) ≤ u'(s)` almost
everywhere on `[a, b]`, then `m + exp(-K * (t - a)) * (u a - m) ≤ u t` for all `t ∈ [a, b]`. -/
theorem ge_add_exp_mul_sub_of_ae_hasDerivAt_ge {u : ℝ → ℝ} {a b K m : ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ -K * (u s - m) ≤ u')
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    m + Real.exp (-K * (t - a)) * (u a - m) ≤ u t := by
  have hderiv' : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∃ v', HasDerivAt (-u) v' s ∧ v' ≤ K * (-m - (-u) s) := by
    filter_upwards [hderiv] with s ⟨u', hu', hge⟩
    exact ⟨-u', hu'.neg, by simp only [Pi.neg_apply]; linarith⟩
  have h := le_sub_exp_mul_sub_of_ae_hasDerivAt_le (u := -u) (M := -m) hab hu.neg hderiv' ht
  simp only [Pi.neg_apply] at h
  linarith

/-- **Uniform-window scalar integrating-factor Grönwall lower bound.**
If `a ≤ b`, `0 ≤ K`, `m ≤ u a`, `u` is absolutely continuous on `[a, b]`, and
`-K * (u(s) - m) ≤ u'(s)` almost everywhere on `[a, b]`, then
`m + exp(-K * (b - a)) * (u a - m) ≤ u t` for all `t ∈ [a, b]`. -/
theorem ge_add_exp_mul_of_ae_hasDerivAt_ge {u : ℝ → ℝ} {a b K m : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hua : m ≤ u a) (hu : AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ -K * (u s - m) ≤ u')
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    m + Real.exp (-K * (b - a)) * (u a - m) ≤ u t := by
  have hderiv' : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∃ v', HasDerivAt (-u) v' s ∧ v' ≤ K * (-m - (-u) s) := by
    filter_upwards [hderiv] with s ⟨u', hu', hge⟩
    exact ⟨-u', hu'.neg, by simp only [Pi.neg_apply]; linarith⟩
  have hua' : (-u) a ≤ -m := by simp only [Pi.neg_apply]; linarith
  have h := le_sub_exp_mul_of_ae_hasDerivAt_le (u := -u) (M := -m) hab hK hua' hu.neg hderiv' ht
  simp only [Pi.neg_apply] at h
  linarith

/-- **Forced scalar integrating-factor Grönwall upper bound.**
If `a ≤ b`, `0 ≤ lam ≤ K`, `0 ≤ c`, `u a ≤ M`, `u` is absolutely continuous on `[a, b]`,
`α ∈ L¹([a, b])` is almost everywhere nonnegative, and `u'(s) ≤ lam * (M - u(s)) - c * α(s)`
almost everywhere on `[a, b]`, then `u t ≤ M - c * exp(-K * (b - a)) * ∫ s in a..t, α s` for all
`t ∈ [a, b]`. -/
theorem le_sub_exp_mul_integral_of_ae_hasDerivAt_le {u α : ℝ → ℝ} {a b lam K M c : ℝ}
    (hab : a ≤ b) (hlam0 : 0 ≤ lam) (hlamK : lam ≤ K) (hc : 0 ≤ c) (hua : u a ≤ M)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hα_int : MeasureTheory.IntegrableOn α (Set.Icc a b))
    (hα_nn : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b), 0 ≤ α s)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ u' ≤ lam * (M - u s) - c * α s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u t ≤ M - c * Real.exp (-K * (b - a)) * ∫ s in a..t, α s := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (lam * (s - a)) * (u s - M)
  have hu_at : AbsolutelyContinuousOnInterval u a t :=
    hu.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    (acOn_exp_linear lam a a t).mul
      (hu_at.sub (LipschitzWith.const M).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hα_at : IntegrableOn α (Icc a t) := hα_int.mono_set (Icc_subset_Icc_right ht.2)
  have hα_ii : IntervalIntegrable α volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hα_at
  let ψ : ℝ → ℝ := fun s ↦ -c * Real.exp (lam * (s - a)) * α s
  have hψ_cont : ContinuousOn (fun s ↦ -c * Real.exp (lam * (s - a))) (Icc a t) :=
    continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
  have hψ_ii : IntervalIntegrable ψ volume a t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
    simpa only [ψ, smul_eq_mul, mul_comm] using integrableOn_smul_continuousOn hα_at hψ_cont
  have hd_le : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ ψ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hst
    obtain ⟨u', hu', hle⟩ := hs ⟨hst.1, hst.2.trans ht.2⟩
    rw [(hasDerivAt_exp_linear_mul_sub hu').deriv]
    have h1 : u' - lam * (M - u s) ≤ -c * α s := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (lam * (s - a)))
    simpa only [ψ] using h2.trans_eq (by ring)
  have hint_le : Φ t - Φ a ≤ ∫ s in a..t, ψ s := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      hψ_ii hd_le
  have hΦa_nonpos : Φ a ≤ 0 := by
    simp only [Φ, sub_self, mul_zero, Real.exp_zero, one_mul]
    linarith
  have hΦt_le : Φ t ≤ ∫ s in a..t, ψ s := by linarith
  have hmul := mul_le_mul_of_nonneg_left hΦt_le (Real.exp_nonneg (-lam * (t - a)))
  have hcancel : Real.exp (-lam * (t - a)) * Φ t = u t - M := by
    simp only [Φ, ← mul_assoc, ← Real.exp_add]
    have h0 : -lam * (t - a) + lam * (t - a) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  have hK0 : 0 ≤ K := hlam0.trans hlamK
  have hker_le : ∀ᵐ s ∂volume.restrict (Icc a t),
      Real.exp (-lam * (t - a)) * ψ s ≤ (-c * Real.exp (-K * (b - a))) * α s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hα_nn] with s hsα hst
    have hs_ab : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hexp_eq : Real.exp (-lam * (t - a)) * ψ s = (-c * Real.exp (-lam * (t - s))) * α s := by
      simp only [ψ]
      have h1 : Real.exp (-lam * (t - a)) * Real.exp (lam * (s - a)) =
          Real.exp (-lam * (t - s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-lam * (t - a)) * (-c * Real.exp (lam * (s - a)) * α s)
          = -c * (Real.exp (-lam * (t - a)) * Real.exp (lam * (s - a))) * α s := by ring
        _ = (-c * Real.exp (-lam * (t - s))) * α s := by rw [h1]
    rw [hexp_eq]
    have hexp_cmp : Real.exp (-K * (b - a)) ≤ Real.exp (-lam * (t - s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst.2
      have hts_le : t - s ≤ b - a := by linarith [hst.1, ht.2]
      have h1 : lam * (t - s) ≤ K * (t - s) := mul_le_mul_of_nonneg_right hlamK hts_nn
      have h2 : K * (t - s) ≤ K * (b - a) := mul_le_mul_of_nonneg_left hts_le hK0
      linarith
    have hcα : 0 ≤ c * α s := mul_nonneg hc (hsα hs_ab)
    nlinarith
  have hint2 := intervalIntegral.integral_mono_ae_restrict ht.1
    (hψ_ii.const_mul _) (hα_ii.const_mul _) hker_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint2
  have hfinal := hmul.trans hint2
  linarith

/-- **Forced scalar integrating-factor Grönwall lower bound.**
If `a ≤ b`, `0 ≤ lam ≤ K`, `0 ≤ c`, `m ≤ u a`, `u` is absolutely continuous on `[a, b]`,
`α ∈ L¹([a, b])` is almost everywhere nonnegative, and `-lam * (u(s) - m) + c * α(s) ≤ u'(s)`
almost everywhere on `[a, b]`, then `m + c * exp(-K * (b - a)) * ∫ s in a..t, α s ≤ u t` for all
`t ∈ [a, b]`. -/
theorem ge_add_exp_mul_integral_of_ae_hasDerivAt_ge {u α : ℝ → ℝ} {a b lam K m c : ℝ}
    (hab : a ≤ b) (hlam0 : 0 ≤ lam) (hlamK : lam ≤ K) (hc : 0 ≤ c) (hua : m ≤ u a)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hα_int : MeasureTheory.IntegrableOn α (Set.Icc a b))
    (hα_nn : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b), 0 ≤ α s)
    (hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      ∃ u', HasDerivAt u u' s ∧ -lam * (u s - m) + c * α s ≤ u')
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    m + c * Real.exp (-K * (b - a)) * (∫ s in a..t, α s) ≤ u t := by
  have hderiv' : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∃ v', HasDerivAt (-u) v' s ∧ v' ≤ lam * (-m - (-u) s) - c * α s := by
    filter_upwards [hderiv] with s ⟨u', hu', hge⟩
    exact ⟨-u', hu'.neg, by simp only [Pi.neg_apply]; linarith⟩
  have hua' : (-u) a ≤ -m := by simp only [Pi.neg_apply]; linarith
  have h := le_sub_exp_mul_integral_of_ae_hasDerivAt_le (u := -u) (M := -m)
    hab hlam0 hlamK hc hua' hu.neg hα_int hα_nn hderiv' ht
  simp only [Pi.neg_apply] at h
  linarith

end ScalarGronwallSteps

end DelayedAlignment

end Papers.arxiv_2608_27263
