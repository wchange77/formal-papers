module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MinkowskiEmpiricalRate
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.MMSEProperties
public import Papers.arxiv_2607_29525.PointwiseRecovery
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2607_29525.PriorStability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Conditional Wasserstein Recurrence for PnP-FBS with MMSE Denoisers

This module develops the core conditional Wasserstein-2 recurrence for Section 3.1.2 (and
Section 5.4) of Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. Uniform condition numbers `unifCondNum`, `unifCondNumRE` and the conditional PnP-FBS iterate
   law `pnpLaw`.
2. Uniform conical contraction setups (`unif_singVal_contraction_setup` and
   `unif_rayleigh_contraction_setup`).
3. Core sample-wise `W_2` recurrence (`pnpLaw_wasserstein_bound_core`) with the sharp `q^k` initial
   error factor (Erratum E2).
4. Shared empirical-support, compact-ball, and `L^2`/`Wasserstein` bounds used for continuity,
   integrability, Theorem 3.6, and Proposition 3.9 in `WassersteinContinuity.lean` and
   `WassersteinTheorem.lean`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

noncomputable section

/-! ### 1. Uniform Condition Numbers, Conditional PnP Law, and Helpers -/

section DefsAndHelpers

/-- Uniform conical singular-value condition number `κ̃(M) = λ_max(M) / λ̃_min(M)`. -/
def unifCondNum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  lambdaMax M / unifMinSingVal M S

lemma unifCondNum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    unifCondNum M S = lambdaMax M / unifMinSingVal M S := by
  rfl

/-- Uniform conical Rayleigh condition number `κ̃_RE(M) = λ_max(M) / unifMinRayleigh M S`. -/
def unifCondNumRE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  lambdaMax M / unifMinRayleigh M S

lemma unifCondNumRE_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    unifCondNumRE M S = lambdaMax M / unifMinRayleigh M S := by
  rfl

/-- Conditional law `μ̂_k^N` of the `k`-th PnP-FBS iterate `T_{μ_N, γ}^k(X_0; A X + E)` given
sample `xs : Fin N → ℝ^n`, where `X_0 ~ ν₀`, `X ~ μ`, and `E ~ N(0, Σ_E)` are independent. -/
def pnpLaw {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν₀ μ : Measure (EuclideanSpace ℝ (Fin n)))
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  let D_N := mmseDenoiser P S_tilde
    (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
  (ν₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
    fun q ↦ pnpIterate D_N A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k

lemma pnpLaw_def {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν₀ μ : Measure (EuclideanSpace ℝ (Fin n)))
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpLaw P S_tilde A B S_E γ ν₀ μ xs k =
      let D_N := mmseDenoiser P S_tilde
        (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
      (ν₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
        fun q ↦ pnpIterate D_N A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k := by
  rfl

private abbrev empM {n N : ℕ} [NeZero N] (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma empM_compl_eq_zero {n N : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, xs j ∈ S) : empM xs Sᶜ = 0 := by
  rw [empM, TauCeti.Probability.empiricalMeasureOfFintype_apply hS.compl]
  have hzero : ∀ j : Fin N, Sᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (xs j) = 0 :=
    fun j ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hxs j)) _
  simp [hzero]

lemma supportsInCompact_empM {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) :
    SupportsInCompact X M
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨hXcomp, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  exact (supportsInCompact_iff _ _ _).mpr ⟨hXcomp, hMpos, hXbound,
    empM_compl_eq_zero hXcomp.isClosed.measurableSet fun j ↦ hX.support_subset (hxs j)⟩

lemma supportsInCompact_closedBall_empM {n N : ℕ} [NeZero N]
    {R : ℝ} (hR : 0 < R) {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, ‖xs j‖ ≤ R) :
    SupportsInCompact (Metric.closedBall 0 R) R
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))) :=
  (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
    empM_compl_eq_zero (isCompact_closedBall 0 R).isClosed.measurableSet
      fun j ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hxs j⟩

lemma exists_ball_supportsInCompact_empM {n N : ℕ} [NeZero N]
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∃ R > 0, SupportsInCompact (Metric.closedBall 0 R) R
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))) := by
  set R := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖xs j‖) + 1
  have hR : 0 < R := by
    have j₀ : Fin N := Classical.arbitrary (Fin N)
    linarith [norm_nonneg (xs j₀), Finset.le_sup' (f := fun j ↦ ‖xs j‖) (Finset.mem_univ j₀)]
  exact ⟨R, hR, supportsInCompact_closedBall_empM hR fun j ↦ by
    linarith [Finset.le_sup' (f := fun j ↦ ‖xs j‖) (Finset.mem_univ j)]⟩

lemma supportedInV_empM {n r N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hV : SupportedInV P μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) :
    SupportedInV P
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hsupp : (empM xs).support ⊆ μ.support := fun y hy ↦ by
    by_contra hy_not
    exact (Measure.notMem_support_iff_exists.mpr ⟨(μ.support)ᶜ,
      Measure.isClosed_support.isOpen_compl.mem_nhds hy_not,
      empM_compl_eq_zero Measure.isClosed_support.measurableSet hxs⟩) hy
  exact (supportedInV_iff _ _).mpr (Set.Subset.trans (convexHull_mono hsupp)
    ((supportedInV_iff P μ).mp hV))

lemma support_nontrivial_of_measureMinkowskiDim_pos {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hpos : 0 < MeasureTheory.measureMinkowskiDim μ) : μ.support.Nontrivial := by
  by_contra hnt
  rw [Set.not_nontrivial_iff] at hnt
  have hne : μ.support.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h := Measure.measure_compl_support (μ := μ)
    rw [hempty, Set.compl_empty, measure_univ] at h
    exact one_ne_zero h
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : μ.support ⊆ ({x₀} : Set (EuclideanSpace ℝ (Fin n))) :=
    fun y hy ↦ Set.mem_singleton_iff.mpr (hnt hy hx₀)
  have hcompl : μ ({x₀} : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support
  have hμ_dirac : μ = Measure.dirac x₀ := by
    ext s hs; by_cases hx : x₀ ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
      have hsc : μ sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr hx)) hcompl
      have hsum := measure_add_measure_compl hs (μ := μ)
      rw [hsc, add_zero, measure_univ] at hsum; exact hsum
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl
  rw [hμ_dirac, MeasureTheory.measureMinkowskiDim_dirac] at hpos
  exact lt_irrefl 0 hpos

lemma diam_pos_of_measureMinkowskiDim_pos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (hpos : 0 < MeasureTheory.measureMinkowskiDim μ) : 0 < Metric.diam X := by
  obtain ⟨hXcomp, _, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨a, ha, b, hb, hab⟩ := support_nontrivial_of_measureMinkowskiDim_pos hpos
  exact lt_of_lt_of_le (dist_pos.mpr hab)
    (Metric.dist_le_diam_of_mem hXcomp.isBounded (hX.support_subset ha) (hX.support_subset hb))

lemma lt_of_ofReal_le_lt {a s : ℝ} {d : ℝ≥0∞}
    (hlo : ENNReal.ofReal a ≤ d) (hhi : d < ENNReal.ofReal s) : a < s := by
  have hlt : ENNReal.ofReal a < ENNReal.ofReal s := lt_of_le_of_lt hlo hhi
  have hs_pos : 0 < s := by
    by_contra hs; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hs)] at hlt; exact not_lt_zero hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hlt

lemma ae_forall_mem_support_pi {n N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] :
    ∀ᵐ xs ∂(Measure.pi fun _ : Fin N ↦ μ), ∀ j : Fin N, xs j ∈ μ.support := by
  rw [ae_all_iff]; intro j
  rw [ae_iff, show {xs : Fin N → EuclideanSpace ℝ (Fin n) | ¬ xs j ∈ μ.support} =
      Function.eval j ⁻¹' (μ.support)ᶜ from rfl,
    ← Measure.map_apply (measurable_pi_apply j) Measure.isClosed_support.measurableSet.compl,
    (MeasureTheory.measurePreserving_eval _ j).map_eq]
  exact Measure.measure_compl_support

end DefsAndHelpers

section ExtraHelpers

lemma ae_mem_compact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hX : SupportsInCompact X M μ) :
    ∀ᵐ x ∂μ, x ∈ X :=
  ae_iff.mpr (by simpa [Set.compl_def] using ((supportsInCompact_iff X M μ).mp hX).2.2.2)

private lemma ae_mem_support {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr Measure.measure_compl_support

lemma norm_le_of_mem_convexHull_support {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ μ.support) : ‖x‖ ≤ M := by
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hsub : μ.support ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hXbound z (hX.support_subset hz)
  simpa [Metric.mem_closedBall, dist_zero_right] using
    convexHull_min hsub (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) M) hx

lemma norm_mmseDenoiser_le {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖mmseDenoiser P S_tilde μ z‖ ≤ M := by
  obtain ⟨hXcomp, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hXcomp hμX z
  rw [mmseDenoiser_eq_integral_posteriorMeasure P hS hXcomp hμX z]
  have haeX : ∀ᵐ x ∂(posteriorMeasure P S_tilde μ z), x ∈ X := by
    rw [posteriorMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_iff.mpr (by simpa [Set.compl_def] using hμX))
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (posteriorMeasure P S_tilde μ z) :=
    Integrable.mono' (integrable_const M) continuous_norm.aestronglyMeasurable
      (haeX.mono fun x hx ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXbound x hx)
  calc ‖∫ x, x ∂(posteriorMeasure P S_tilde μ z)‖
      ≤ ∫ x, ‖x‖ ∂(posteriorMeasure P S_tilde μ z) := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, M ∂(posteriorMeasure P S_tilde μ z) :=
        integral_mono_ae hint (integrable_const M) (haeX.mono fun x hx ↦ hXbound x hx)
    _ = M := by simp

private lemma continuous_mmseDenoiser {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    Continuous (mmseDenoiser P S_tilde μ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_mmseDenoiser (P := P) hS hX z).continuousAt

lemma continuous_mmseDenoiser_empM_uncurry {n r N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    Continuous fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde
        (TauCeti.Probability.empiricalMeasureOfFintype q.1 : Measure (EuclideanSpace ℝ (Fin n)))
        q.2 := by
  have hfun : (fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde
        (TauCeti.Probability.empiricalMeasureOfFintype q.1 : Measure (EuclideanSpace ℝ (Fin n)))
        q.2) =
      fun q ↦ (∑ i : Fin N, gaussianKernel P S_tilde (q.2 - q.1 i))⁻¹ •
        ∑ i : Fin N, gaussianKernel P S_tilde (q.2 - q.1 i) • q.1 i := by
    funext q; exact mmseDenoiser_empirical P S_tilde q.1 q.2
  rw [hfun]
  have hk_cont : ∀ i : Fin N,
      Continuous fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        gaussianKernel P S_tilde (q.2 - q.1 i) := fun i ↦
    (continuous_gaussianKernel P S_tilde).comp
      (continuous_snd.sub ((continuous_apply i).comp continuous_fst))
  refine (Continuous.inv₀ (by fun_prop) fun q ↦ ne_of_gt
    (Finset.sum_pos (fun i _ ↦ gaussianKernel_pos P S_tilde _) Finset.univ_nonempty)).smul
    (by fun_prop)

lemma eLpNorm_ennreal_le_const_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {c p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ c) : eLpNorm f p μ ≤ c := by
  by_cases hp0 : p = 0
  · rw [hp0, eLpNorm_exponent_zero hf]; exact zero_le
  · by_cases hpt : p = ⊤
    · rw [hpt, eLpNorm_exponent_top hf]
      exact essSup_le_of_ae_le c (h.mono fun _ hω ↦ by simpa using hω)
    · rw [eLpNorm_eq_eLpNorm' hp0 hpt hf, eLpNorm'_eq_lintegral_eNorm]
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      calc (∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
          ≤ (∫⁻ _ω, c ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
            refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun ω hω ↦ ?_)) (by positivity)
            exact ENNReal.rpow_le_rpow (by simpa using hω) hp_pos.le
        _ = c := by
            rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
              mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

lemma wassersteinEDist_le_two_mul_of_supportsInCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal (2 * M) := by
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hXμ
  refine le_trans (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) p) ?_
  refine eLpNorm_ennreal_le_const_of_ae_le continuous_edist.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hXμ),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_compact hXν)] with z hz1 hz2
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [norm_sub_le z.1 z.2, hXbound z.1 hz1, hXbound z.2 hz2])

lemma wassersteinEDist_ne_top_of_supportsInCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hXμ hXν p)

lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ)) := by
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num), one_div]

lemma eLpNorm_edist_eq_eLpNorm_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (h1 : AEStronglyMeasurable (fun ω ↦ edist (f ω) (g ω)) μ)
    (h2 : AEStronglyMeasurable (fun ω ↦ f ω - g ω) μ) :
    eLpNorm (fun ω ↦ edist (f ω) (g ω)) p μ = eLpNorm (fun ω ↦ f ω - g ω) p μ := by
  rw [eLpNorm_eq_eLpNorm' hp0 hpt h1, eLpNorm_eq_eLpNorm' hp0 hpt h2,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  congr 1; refine lintegral_congr fun ω ↦ ?_; simp [eDist_eq_eNorm_sub]

private lemma support_empirical_subset_support {n N : ℕ} [NeZero N]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ i, xs i ∈ μ.support) : (empM xs).support ⊆ μ.support := fun z hz ↦ by
  by_contra hz'
  exact (Measure.notMem_support_iff_exists.mpr ⟨μ.supportᶜ,
    Measure.isClosed_support.isOpen_compl.mem_nhds hz',
    empM_compl_eq_zero Measure.isClosed_support.measurableSet hxs⟩) hz

private lemma convexTangentCone_smul_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x z : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) (hz : z ∈ convexTangentCone C x) :
    t • z ∈ convexTangentCone C x := by
  rw [convexTangentCone_def] at hz ⊢
  set S : Set (EuclideanSpace ℝ (Fin n)) := {w | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ C, w = s • (y - x)}
  have hmaps : (fun w : EuclideanSpace ℝ (Fin n) ↦ t • w) '' S ⊆ S := by
    rintro _ ⟨w, ⟨s, hs, y, hy, rfl⟩, rfl⟩
    exact ⟨t * s, mul_nonneg ht hs, y, hy, by rw [mul_smul]⟩
  exact closure_mono hmaps
    (image_closure_subset_closure_image (continuous_const_smul t) ⟨z, hz, rfl⟩)

private lemma sub_mem_convexTangentCone {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    y - x ∈ convexTangentCone C x := by
  rw [convexTangentCone_def]
  exact subset_closure ⟨1, zero_le_one, y, hy, (one_smul ℝ (y - x)).symm⟩

private lemma exists_mem_convexTangentCone_sphere {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_nt : S.Nontrivial)
    {x : EuclideanSpace ℝ (Fin n)} :
    (convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := hS_nt
  have hne : ∃ y ∈ S, y ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, hb, hax ▸ hab.symm⟩
    · exact ⟨a, ha, hax⟩
  obtain ⟨y, hy, hyx⟩ := hne
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  refine ⟨‖y - x‖⁻¹ • (y - x),
    convexTangentCone_smul_mem (inv_nonneg.mpr hnorm_pos.le)
      (sub_mem_convexTangentCone (subset_convexHull ℝ S hy)), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']

private lemma pos_dim_of_nontrivial {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S.Nontrivial) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  obtain ⟨a, _, b, _, hab⟩ := hS
  exact hab (Subsingleton.elim a b)

private lemma contraction_factor_lt_one {M lam_min κ : ℝ} (hM : 0 < M) (hlam : 0 < lam_min)
    (hκ : 1 ≤ κ)
    (hcond : M ^ 2 / lam_min ≤ 1 ∨ κ < (1 - lam_min ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    0 ≤ (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2) ∧
      (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := by
  have hLD_pos : 0 < M ^ 2 / lam_min := div_pos (sq_pos_of_pos hM) hlam
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκinv_sq_pos : 0 < κ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hκ_pos)
  refine ⟨mul_nonneg hLD_pos.le (Real.sqrt_nonneg _), ?_⟩
  by_cases hL : M ^ 2 / lam_min ≤ 1
  · have hsqrt_lt : Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
    calc (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2)
        ≤ 1 * Real.sqrt (1 - κ⁻¹ ^ 2) := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)
      _ < 1 := by simpa using hsqrt_lt
  · push Not at hL
    have hκ_lt : κ < (1 - lam_min ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)) :=
      hcond.resolve_left (not_le.mpr hL)
    have hLD_inv_pos : 0 < (M ^ 2 / lam_min)⁻¹ := inv_pos.mpr hLD_pos
    have hratio_eq : lam_min ^ 2 / M ^ 4 = ((M ^ 2 / lam_min)⁻¹) ^ 2 := by
      field_simp [hM.ne', hlam.ne']
    set α : ℝ := 1 - lam_min ^ 2 / M ^ 4
    have hα_pos : 0 < α := by
      have hLD_inv_lt : (M ^ 2 / lam_min)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
      rw [show α = 1 - ((M ^ 2 / lam_min)⁻¹) ^ 2 from by dsimp only [α]; rw [hratio_eq]]
      nlinarith
    rw [Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow] at hκ_lt
    have hκ_sq : κ ^ 2 < α⁻¹ := by
      have h1 : κ ^ 2 < ((Real.sqrt α)⁻¹) ^ 2 :=
        sq_lt_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)]) hκ_lt
      rwa [inv_pow, Real.sq_sqrt hα_pos.le] at h1
    have hα_lt_inv : α < κ⁻¹ ^ 2 := by
      rw [inv_pow, lt_inv_comm₀ hα_pos (sq_pos_of_pos hκ_pos)]; exact hκ_sq
    have hsqrt_lt : Real.sqrt (1 - κ⁻¹ ^ 2) < (M ^ 2 / lam_min)⁻¹ := by
      rw [Real.sqrt_lt' hLD_inv_pos]; linarith
    calc (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2)
        < (M ^ 2 / lam_min) * (M ^ 2 / lam_min)⁻¹ := mul_lt_mul_of_pos_left hsqrt_lt hLD_pos
      _ = 1 := mul_inv_cancel₀ hLD_pos.ne'

private def pnpStepNoise {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  D (z + (w + γ • (B * A).toEuclideanLin (x - z)))

private def pnpIterateNoise {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (x w x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (pnpStepNoise D A B γ x w)^[k] x₀

private lemma pnpIterate_eq_pnpIterateNoise {n m : ℕ}
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) (e : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    pnpIterate D A B γ (A.toEuclideanLin x + e) x₀ k =
      pnpIterateNoise D A B γ x (γ • B.toEuclideanLin e) x₀ k := by
  have hstep : pnpStep D A B γ (A.toEuclideanLin x + e) =
      pnpStepNoise D A B γ x (γ • B.toEuclideanLin e) := by
    funext z
    rw [pnpStep_apply, pnpStepNoise]
    congr 1
    have hsub : A.toEuclideanLin x + e - A.toEuclideanLin z =
        A.toEuclideanLin (x - z) + e := by rw [map_sub]; abel
    rw [hsub, map_add, smul_add, toEuclideanLin_mul_apply]; abel
  rw [pnpIterate_def, pnpIterateNoise, hstep]

private lemma pnpIterateNoise_succ_sub {n m : ℕ}
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (x w x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIterateNoise D A B γ x w x₀ (k + 1) =
      D (x + ((pnpIterateNoise D A B γ x w x₀ k - x) -
        γ • (B * A).toEuclideanLin (pnpIterateNoise D A B γ x w x₀ k - x)) + w) := by
  rw [pnpIterateNoise, Function.iterate_succ_apply', ← pnpIterateNoise, pnpStepNoise]
  congr 1
  have hlin : (B * A).toEuclideanLin (x - pnpIterateNoise D A B γ x w x₀ k) =
      -(B * A).toEuclideanLin (pnpIterateNoise D A B γ x w x₀ k - x) := by
    rw [← map_neg, neg_sub]
  rw [hlin, smul_neg]; abel

end ExtraHelpers

/-! ### 2. Uniform Conical Contraction Setup -/

section UniformContractionSetup

private lemma conicalMinSingVal_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ conicalMinSingVal M K := by
  rw [conicalMinSingVal_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

private lemma conicalMinRayleigh_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (K : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ conicalMinRayleigh M K := by
  rw [conicalMinRayleigh_def]
  exact Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦
    hz ▸ ((Matrix.isPositive_toEuclideanLin_iff (A := M)).mpr hM).re_inner_nonneg_left z

private lemma unifMinSingVal_le_conicalMinSingVal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    unifMinSingVal M S ≤ conicalMinSingVal M (convexTangentCone (convexHull ℝ S) x) := by
  rw [unifMinSingVal_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact conicalMinSingVal_nonneg M _⟩ ⟨x, hx, rfl⟩

private lemma unifMinRayleigh_le_conicalMinRayleigh {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) :
    unifMinRayleigh M S ≤ conicalMinRayleigh M (convexTangentCone (convexHull ℝ S) x) := by
  rw [unifMinRayleigh_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact conicalMinRayleigh_nonneg hM _⟩ ⟨x, hx, rfl⟩

/-- Uniform conical singular-value contraction setup for `γ = (lambdaMax (B * A))⁻¹` and
`ρ = √(1 - unifCondNum (B * A) μ.support ⁻¹ ^ 2)` (Erratum E1 Repair (a)). -/
lemma unif_singVal_contraction_setup {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    (hS_nt : μ.support.Nontrivial) (hpos : 0 < unifMinSingVal (B * A) μ.support)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    let γ := (lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ γ ∧ 0 ≤ ρ ∧
    (∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
    (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hn : 0 < n := pos_dim_of_nontrivial hS_nt
  obtain ⟨x₀, hx₀⟩ := hS_nt.nonempty
  obtain ⟨u₀, hu₀_mem⟩ := exists_mem_convexTangentCone_sphere hS_nt (x := x₀)
  have hcon_le_max :
      conicalMinSingVal (B * A) (convexTangentCone (convexHull ℝ μ.support) x₀) ≤
        lambdaMax (B * A) := by
    have hnorm1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem.2
    have hle := norm_toEuclideanLin_le_lambdaMax_mul_norm hBA hn u₀
    rw [hnorm1, mul_one] at hle
    rw [conicalMinSingVal_def]
    exact le_trans
      (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨u₀, hu₀_mem, rfl⟩) hle
  have hle_max : unifMinSingVal (B * A) μ.support ≤ lambdaMax (B * A) :=
    le_trans (unifMinSingVal_le_conicalMinSingVal (B * A) hx₀) hcon_le_max
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  have hκ1 : 1 ≤ unifCondNum (B * A) μ.support := by
    rw [unifCondNum_def, one_le_div hpos]; exact hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one hMpos (lambdaMin_pos hS hr) hκ1 hcond
  refine ⟨inv_nonneg.mpr hmax.le, Real.sqrt_nonneg _, fun x hx z hz ↦ ?_, hq0, hq1⟩
  have hpos_x : 0 < conicalMinSingVal (B * A) (convexTangentCone (convexHull ℝ μ.support) x) :=
    lt_of_lt_of_le hpos (unifMinSingVal_le_conicalMinSingVal (B * A) hx)
  have hlocal := norm_sub_gamma_mul_le_of_conicalMinSingVal hBA
    (fun _ ht _ hw ↦ convexTangentCone_smul_mem ht.le hw) hpos_x hmax hz
  have hκ_le : conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) ≤
      unifCondNum (B * A) μ.support := by
    rw [conicalCondNum_def, unifCondNum_def]
    exact div_le_div_of_nonneg_left hmax.le hpos (unifMinSingVal_le_conicalMinSingVal (B * A) hx)
  have hinv_le : (unifCondNum (B * A) μ.support)⁻¹ ≤
      (conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x))⁻¹ := by
    refine inv_anti₀ ?_ hκ_le
    rw [conicalCondNum_def]; exact div_pos hmax hpos_x
  have hinv_sq : (unifCondNum (B * A) μ.support)⁻¹ ^ 2 ≤
      (conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x))⁻¹ ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr (lt_of_lt_of_le zero_lt_one hκ1)]) hinv_le
  have hsqrt_le : Real.sqrt
      (1 - (conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x))⁻¹ ^ 2) ≤
      Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact le_trans hlocal (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg z))

/-- Uniform conical Rayleigh-quotient contraction setup for
`γ = (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹` and
`ρ = √(1 - unifCondNumRE (B * A) μ.support ⁻¹ ^ 2)` (Erratum E1 Repair (b)). -/
lemma unif_rayleigh_contraction_setup {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    (hS_nt : μ.support.Nontrivial) (hpos : 0 < unifMinRayleigh (B * A) μ.support)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ γ ∧ 0 ≤ ρ ∧
    (∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
    (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hn : 0 < n := pos_dim_of_nontrivial hS_nt
  obtain ⟨x₀, hx₀⟩ := hS_nt.nonempty
  obtain ⟨u₀, hu₀_mem⟩ := exists_mem_convexTangentCone_sphere hS_nt (x := x₀)
  have hcon_le_max :
      conicalMinRayleigh (B * A) (convexTangentCone (convexHull ℝ μ.support) x₀) ≤
        lambdaMax (B * A) := by
    have hnorm1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem.2
    have hle := inner_le_lambdaMax_mul_norm_sq hBA hn u₀
    rw [hnorm1, one_pow, mul_one] at hle
    have hbdd : BddBelow {⟪(B * A).toEuclideanLin w, w⟫ |
        w ∈ convexTangentCone (convexHull ℝ μ.support) x₀ ∩ Metric.sphere 0 1} := ⟨0, by
      rintro _ ⟨w, _, rfl⟩
      exact ((Matrix.isPositive_toEuclideanLin_iff (A := B * A)).mpr hBA).re_inner_nonneg_left w⟩
    rw [conicalMinRayleigh_def]
    exact le_trans (csInf_le hbdd ⟨u₀, hu₀_mem, rfl⟩) hle
  have hle_max : unifMinRayleigh (B * A) μ.support ≤ lambdaMax (B * A) :=
    le_trans (unifMinRayleigh_le_conicalMinRayleigh hBA hx₀) hcon_le_max
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  have hκ1 : 1 ≤ unifCondNumRE (B * A) μ.support := by
    rw [unifCondNumRE_def, one_le_div hpos]; exact hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one hMpos (lambdaMin_pos hS hr) hκ1 hcond
  set γ : ℝ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hκ1) hmax)
  refine ⟨hγ_pos.le, Real.sqrt_nonneg _, fun x hx z hz ↦ ?_, hq0, hq1⟩
  by_cases hz0 : z = 0
  · simp [hz0]
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  have hu_mem : u ∈ convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1 := by
    refine ⟨convexTangentCone_smul_mem (inv_nonneg.mpr hznorm_pos.le) hz, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hznorm_pos.le), inv_mul_cancel₀ hznorm_pos.ne']
  have hray_le : unifMinRayleigh (B * A) μ.support * ‖z‖ ^ 2 ≤ ⟪(B * A).toEuclideanLin z, z⟫ := by
    have hbdd : BddBelow {⟪(B * A).toEuclideanLin w, w⟫ |
        w ∈ convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1} := ⟨0, by
      rintro _ ⟨w, _, rfl⟩
      exact ((Matrix.isPositive_toEuclideanLin_iff (A := B * A)).mpr hBA).re_inner_nonneg_left w⟩
    have h1 : unifMinRayleigh (B * A) μ.support ≤ ⟪(B * A).toEuclideanLin u, u⟫ := by
      refine le_trans (unifMinRayleigh_le_conicalMinRayleigh hBA hx) ?_
      rw [conicalMinRayleigh_def]; exact csInf_le hbdd ⟨u, hu_mem, rfl⟩
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z‖)
    rwa [show ‖z‖⁻¹ * (‖z‖⁻¹ * ⟪(B * A).toEuclideanLin z, z⟫) * ‖z‖ ^ 2 =
      ⟪(B * A).toEuclideanLin z, z⟫ by field_simp [hznorm_pos.ne']] at h2
  have hsq : ‖z - γ • (B * A).toEuclideanLin z‖ ^ 2 ≤
      (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm ((B * A).toEuclideanLin z) z,
      norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    have hMz_sq : ‖(B * A).toEuclideanLin z‖ ^ 2 ≤ (lambdaMax (B * A) * ‖z‖) ^ 2 :=
      sq_le_sq' (by nlinarith [norm_nonneg z, norm_nonneg ((B * A).toEuclideanLin z)])
        (norm_toEuclideanLin_le_lambdaMax_mul_norm hBA hn z)
    have h1 : ‖z‖ ^ 2 - 2 * (γ * ⟪(B * A).toEuclideanLin z, z⟫) +
        γ ^ 2 * ‖(B * A).toEuclideanLin z‖ ^ 2 ≤
        (1 - 2 * γ * unifMinRayleigh (B * A) μ.support +
          γ ^ 2 * lambdaMax (B * A) ^ 2) * ‖z‖ ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hray_le (by linarith : 0 ≤ 2 * γ)
      have hm2 := mul_le_mul_of_nonneg_left hMz_sq (sq_nonneg γ)
      nlinarith
    have heq : 1 - 2 * γ * unifMinRayleigh (B * A) μ.support + γ ^ 2 * lambdaMax (B * A) ^ 2 =
        1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2 := by
      simp only [γ, unifCondNumRE_def]
      field_simp [hpos.ne', hmax.ne']; ring
    rwa [heq] at h1
  have hfactor_nn : 0 ≤ 1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2 := by
    by_contra hlt; push Not at hlt
    have := mul_neg_of_neg_of_pos hlt (sq_pos_of_pos hznorm_pos)
    linarith [sq_nonneg ‖z - γ • (B * A).toEuclideanLin z‖]
  rw [← Real.sqrt_sq (norm_nonneg (z - γ • (B * A).toEuclideanLin z)),
    ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hfactor_nn]
  exact Real.sqrt_le_sqrt hsq

end UniformContractionSetup

/-! ### 3. Core Conditional Wasserstein Recurrence -/

section WassersteinRecurrence

private lemma measurable_pnpIterateNoise {n m : ℕ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hD : Continuous D)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (k : ℕ) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      pnpIterateNoise D A B γ q.2.1 q.2.2 q.1 k := by
  induction k with
  | zero => simp only [pnpIterateNoise, Function.iterate_zero, id_eq]; exact measurable_fst
  | succ k ih =>
    have hsucc : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ pnpIterateNoise D A B γ q.2.1 q.2.2 q.1 (k + 1)) =
        fun q ↦ D (pnpIterateNoise D A B γ q.2.1 q.2.2 q.1 k + (q.2.2 + γ •
          (B * A).toEuclideanLin (q.2.1 - pnpIterateNoise D A B γ q.2.1 q.2.2 q.1 k))) := by
      funext q; rw [pnpIterateNoise, Function.iterate_succ_apply', ← pnpIterateNoise, pnpStepNoise]
    rw [hsucc]
    refine hD.measurable.comp (ih.add (measurable_snd.snd.add ?_))
    exact ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
      (measurable_snd.fst.sub ih)).const_smul γ

/-- Sample-wise conditional Wasserstein-2 recurrence (`eq:estimate_proof_Wasserstein`, repaired with
sharp `q^k` initial decay): holds for every sample `xs` with `∀ j, xs j ∈ μ.support` and any
initial law `ν₀` supported in `convexHull ℝ μ.support`. -/
theorem pnpLaw_wasserstein_bound_core {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₀]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, xs j ∈ μ.support)
    {γ ρ : ℝ}
    (hcontract : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    ∀ k : ℕ,
      let S_tilde := reducedCov P S_Υ
      let q := (M ^ 2 / lambdaMin S_tilde) * ρ
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤
        q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
          (1 - q ^ k) / (1 - q) *
            ((M ^ 2 / lambdaMin S_tilde) *
              (TauCeti.wassersteinEDist 2
                ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
                (noiseMeasure P S_tilde)).toReal +
              Real.sqrt (Matrix.trace S_tilde) +
              (1 + M ^ 2 / lambdaMin S_tilde) *
                (TauCeti.wassersteinEDist 2 μ
                  (TauCeti.Probability.empiricalMeasureOfFintype xs :
                    Measure (EuclideanSpace ℝ (Fin n)))).toReal) := by
  obtain ⟨hr, hP, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  set S_tilde := reducedCov P S_Υ
  set D_N := mmseDenoiser P S_tilde (empM xs)
  set L_D := M ^ 2 / lambdaMin S_tilde
  set q_fac := L_D * ρ
  have hL_pos : 0 < L_D := div_pos (sq_pos_of_pos hMpos) (lambdaMin_pos hS hr)
  have hL_nn : 0 ≤ L_D := le_of_lt hL_pos
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_right hq0 hL_pos
  have hXN : SupportsInCompact X M (empM xs) := supportsInCompact_empM hX hxs
  have hVN : SupportedInV P (empM xs) := supportedInV_empM hV hxs
  have hsupp_sub : (empM xs).support ⊆ μ.support := support_empirical_subset_support hxs
  have hD_cont : Continuous D_N := continuous_mmseDenoiser P hS hXN
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  set γB_E : Measure (EuclideanSpace ℝ (Fin n)) :=
    (ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin)
  have hγB_meas : Measurable (γ • B.toEuclideanLin) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have : IsProbabilityMeasure γB_E :=
    (Measure.isProbabilityMeasure_map_iff hγB_meas.aemeasurable).mpr inferInstance
  obtain ⟨π_X, hπX, hπX_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) μ (empM xs) ⟨μ.prod (empM xs), TauCeti.isCoupling_prod μ _⟩
  obtain ⟨π_W, hπW, hπW_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) γB_E (noiseMeasure P S_tilde)
    ⟨γB_E.prod (noiseMeasure P S_tilde), TauCeti.isCoupling_prod _ _⟩
  have : IsProbabilityMeasure π_X := hπX.isProbabilityMeasure
  have : IsProbabilityMeasure π_W := hπW.isProbabilityMeasure
  let Ω := EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  set π_tot : Measure Ω := ν₀.prod (π_X.prod π_W)
  let X₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ω.1
  let Xv : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ω.2.1.1
  let XN : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ω.2.1.2
  let W : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ω.2.2.1
  let Υ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ω.2.2.2
  let Xk : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ pnpIterateNoise D_N A B γ (Xv ω) (W ω) (X₀ ω) k
  have hmap_law : ∀ k : ℕ, π_tot.map (fun ω ↦ Xk k ω) =
      pnpLaw P S_tilde A B S_E γ ν₀ μ xs k := fun k ↦ by
    have hleft : π_tot.map (Prod.map id (Prod.map Prod.fst Prod.fst)) = ν₀.prod (μ.prod γB_E) :=
      ((MeasurePreserving.id ν₀).prod
        (hπX.measurePreserving_fst.prod hπW.measurePreserving_fst)).map_eq
    have hright : (ν₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
        (Prod.map id (Prod.map id (γ • B.toEuclideanLin))) = ν₀.prod (μ.prod γB_E) :=
      ((MeasurePreserving.id ν₀).prod
        ((MeasurePreserving.id μ).prod ⟨hγB_meas, rfl⟩)).map_eq
    have hm1 : Measurable fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ pnpIterateNoise D_N A B γ r.2.1 r.2.2 r.1 k :=
      measurable_pnpIterateNoise hD_cont A B γ k
    have hm2 : Measurable (Prod.map (id : EuclideanSpace ℝ (Fin n) → _)
        (Prod.map (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → _)
          (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → _))) :=
      measurable_id.prodMap (measurable_fst.prodMap measurable_fst)
    have hm3 : Measurable (Prod.map (id : EuclideanSpace ℝ (Fin n) → _)
        (Prod.map (id : EuclideanSpace ℝ (Fin n) → _) (γ • B.toEuclideanLin))) :=
      measurable_id.prodMap (measurable_id.prodMap hγB_meas)
    rw [pnpLaw_def]
    have h1 : π_tot.map (fun ω ↦ Xk k ω) =
        (π_tot.map (Prod.map id (Prod.map Prod.fst Prod.fst))).map
          (fun r ↦ pnpIterateNoise D_N A B γ r.2.1 r.2.2 r.1 k) := by
      rw [Measure.map_map hm1 hm2]; rfl
    have h2 : (ν₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
          (fun q ↦ pnpIterate D_N A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k) =
        ((ν₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
          (Prod.map id (Prod.map id (γ • B.toEuclideanLin)))).map
          (fun r ↦ pnpIterateNoise D_N A B γ r.2.1 r.2.2 r.1 k) := by
      rw [Measure.map_map hm1 hm3]
      congr 1; funext q; exact pnpIterate_eq_pnpIterateNoise D_N A B γ q.2.1 q.1 q.2.2 k
    rw [h1, hleft, ← hright, ← h2]
  have hmap_X : π_tot.map Xv = μ :=
    ((hπX.measurePreserving_fst.comp
      (MeasureTheory.measurePreserving_fst (μ := π_X) (ν := π_W))).comp
      (MeasureTheory.measurePreserving_snd (μ := ν₀) (ν := π_X.prod π_W))).map_eq
  have hmap_X0X : π_tot.map (fun ω ↦ (X₀ ω, Xv ω)) = ν₀.prod μ :=
    ((MeasurePreserving.id ν₀).prod
      (hπX.measurePreserving_fst.comp
        (MeasureTheory.measurePreserving_fst (μ := π_X) (ν := π_W)))).map_eq
  have hmap_XNY : π_tot.map (fun ω ↦ (XN ω, Υ ω)) = (empM xs).prod (noiseMeasure P S_tilde) :=
    ((hπX.measurePreserving_snd.prod hπW.measurePreserving_snd).comp
      (MeasureTheory.measurePreserving_snd (μ := ν₀) (ν := π_X.prod π_W))).map_eq
  have hXk_meas : ∀ k, Measurable (Xk k) := fun k ↦
    (measurable_pnpIterateNoise hD_cont A B γ k).comp
      (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hX_meas : Measurable Xv := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hXN_meas : Measurable XN := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hW_meas : Measurable W := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hY_meas : Measurable Υ := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hW_memLp : MemLp W 2 π_tot := by
    have h1 : MemLp (id : EuclideanSpace ℝ (Fin n) → _) 2 γB_E := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hγB_meas.aemeasurable]
      have hG := (IsGaussian.memLp_two_id (μ := ProbabilityTheory.multivariateGaussian 0 S_E))
      have hc : (id ∘ (γ • B.toEuclideanLin) : EuclideanSpace ℝ (Fin m) → _) =
          LinearMap.toContinuousLinearMap (γ • B.toEuclideanLin) := rfl
      rw [hc]
      exact (LinearMap.toContinuousLinearMap (γ • B.toEuclideanLin)).comp_memLp' hG
    have hmp : MeasurePreserving W π_tot γB_E :=
      (hπW.measurePreserving_fst.comp (MeasureTheory.measurePreserving_snd
        (μ := π_X) (ν := π_W))).comp (MeasureTheory.measurePreserving_snd
        (μ := ν₀) (ν := π_X.prod π_W))
    exact h1.comp_measurePreserving hmp
  have hY_memLp : MemLp Υ 2 π_tot := by
    have hP_meas : Measurable P.toEuclideanLin :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    have h1 : MemLp (id : EuclideanSpace ℝ (Fin n) → _) 2 (noiseMeasure P S_tilde) := by
      rw [noiseMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id hP_meas.aemeasurable]
      have hG := (IsGaussian.memLp_two_id (μ := ProbabilityTheory.multivariateGaussian 0 S_tilde))
      exact (LinearMap.toContinuousLinearMap P.toEuclideanLin).comp_memLp' hG
    have hmp : MeasurePreserving Υ π_tot (noiseMeasure P S_tilde) :=
      (hπW.measurePreserving_snd.comp (MeasureTheory.measurePreserving_snd
        (μ := π_X) (ν := π_W))).comp (MeasureTheory.measurePreserving_snd
        (μ := ν₀) (ν := π_X.prod π_W))
    exact h1.comp_measurePreserving hmp
  have hWY_memLp : MemLp (fun ω ↦ W ω - Υ ω) 2 π_tot := hW_memLp.sub hY_memLp
  have hW_dist : eLpNorm (fun ω ↦ W ω - Υ ω) 2 π_tot =
      TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) := by
    have hmp_W : MeasurePreserving (fun ω ↦ (W ω, Υ ω)) π_tot π_W :=
      (MeasureTheory.measurePreserving_snd (μ := π_X) (ν := π_W)).comp
        (MeasureTheory.measurePreserving_snd (μ := ν₀) (ν := π_X.prod π_W))
    have hcomp := eLpNorm_comp_measurePreserving (p := 2)
      (continuous_fst.sub continuous_snd).aestronglyMeasurable hmp_W
    change eLpNorm (fun ω ↦ W ω - Υ ω) 2 π_tot = _ at hcomp
    rw [hcomp, ← hπW_eq]
    exact (eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
      continuous_edist.aestronglyMeasurable
      (continuous_fst.sub continuous_snd).aestronglyMeasurable).symm
  have hae_X0 : ∀ᵐ ω ∂π_tot, X₀ ω ∈ convexHull ℝ μ.support :=
    Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hν₀_supp)
  have hae_X : ∀ᵐ ω ∂π_tot, Xv ω ∈ μ.support :=
    (hπX.measurePreserving_fst.quasiMeasurePreserving.comp
      ((MeasureTheory.measurePreserving_fst (μ := π_X) (ν := π_W)).quasiMeasurePreserving.comp
        Measure.quasiMeasurePreserving_snd)).ae ae_mem_support
  have hae_XN : ∀ᵐ ω ∂π_tot, XN ω ∈ X :=
    (hπX.measurePreserving_snd.quasiMeasurePreserving.comp
      ((MeasureTheory.measurePreserving_fst (μ := π_X) (ν := π_W)).quasiMeasurePreserving.comp
        Measure.quasiMeasurePreserving_snd)).ae (ae_mem_compact hXN)
  have hae_Xk_conv : ∀ k : ℕ, ∀ᵐ ω ∂π_tot, Xk k ω ∈ convexHull ℝ μ.support := fun k ↦
    hae_X0.mono fun ω hω₀ ↦ by
      cases k with
      | zero => simpa [Xk, pnpIterateNoise] using hω₀
      | succ k =>
        dsimp only [Xk]
        rw [pnpIterateNoise_succ_sub]
        exact convexHull_mono hsupp_sub (mmseDenoiser_mem_convexHull_support P hS hXN _)
  have hXkX_memLp : ∀ k : ℕ, MemLp (fun ω ↦ Xk k ω - Xv ω) 2 π_tot := fun k ↦
    (memLp_const (2 * M)).mono' ((hXk_meas k).sub hX_meas).aestronglyMeasurable
      ((hae_Xk_conv k).mp (hae_X.mono fun ω hωX hωk ↦ by
        have h1 := norm_le_of_mem_convexHull_support hX hωk
        have h2 := norm_le_of_mem_convexHull_support hX (subset_convexHull ℝ μ.support hωX)
        linarith [norm_sub_le (Xk k ω) (Xv ω)]))
  have hX0X_memLp : MemLp (fun ω ↦ X₀ ω - Xv ω) 2 π_tot := hXkX_memLp 0
  have hT4_memLp : MemLp (fun ω ↦ XN ω - Xv ω) 2 π_tot :=
    (memLp_const (2 * M)).mono' (hXN_meas.sub hX_meas).aestronglyMeasurable
      (hae_XN.mp (hae_X.mono fun ω hωX hωXN ↦ by
        have h1 := hXbound (XN ω) hωXN
        have h2 := hXbound (Xv ω) (hX.support_subset hωX)
        linarith [norm_sub_le (XN ω) (Xv ω)]))
  have hT4_dist :
      eLpNorm (fun ω ↦ XN ω - Xv ω) 2 π_tot = TauCeti.wassersteinEDist 2 μ (empM xs) := by
    have hmp_X : MeasurePreserving (fun ω ↦ (Xv ω, XN ω)) π_tot π_X :=
      (MeasureTheory.measurePreserving_fst (μ := π_X) (ν := π_W)).comp
        (MeasureTheory.measurePreserving_snd (μ := ν₀) (ν := π_X.prod π_W))
    have hcomp := eLpNorm_comp_measurePreserving (p := 2)
      (continuous_snd.sub continuous_fst).aestronglyMeasurable hmp_X
    change eLpNorm (fun ω ↦ XN ω - Xv ω) 2 π_tot = _ at hcomp
    rw [hcomp, ← hπX_eq, eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
      continuous_edist.aestronglyMeasurable
      (continuous_fst.sub continuous_snd).aestronglyMeasurable]
    exact eLpNorm_congr_norm_ae (continuous_snd.sub continuous_fst).aestronglyMeasurable
      (continuous_fst.sub continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ norm_sub_rev z.2 z.1)
  have hT3_memLp : MemLp (fun ω ↦ D_N (XN ω + Υ ω) - XN ω) 2 π_tot :=
    (memLp_const (2 * M)).mono'
      (((hD_cont.measurable.comp (hXN_meas.add hY_meas)).sub hXN_meas).aestronglyMeasurable)
      (hae_XN.mono fun ω hωXN ↦ by
        linarith [norm_sub_le (D_N (XN ω + Υ ω)) (XN ω),
          norm_mmseDenoiser_le P hS hXN (XN ω + Υ ω), hXbound (XN ω) hωXN])
  have hT3_le : eLpNorm (fun ω ↦ D_N (XN ω + Υ ω) - XN ω) 2 π_tot ≤
      ENNReal.ofReal (Real.sqrt (Matrix.trace S_tilde)) := by
    have h1 : eLpNorm (fun ω ↦ D_N (XN ω + Υ ω) - XN ω) 2 π_tot =
        ENNReal.ofReal (Real.sqrt (∫ ω, ‖D_N (XN ω + Υ ω) - XN ω‖ ^ 2 ∂π_tot)) :=
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hT3_memLp
    have h2 : ∫ ω, ‖D_N (XN ω + Υ ω) - XN ω‖ ^ 2 ∂π_tot = mmseRisk P S_tilde (empM xs) D_N := by
      have hm_meas : Measurable (fun ω ↦ (XN ω, Υ ω)) := hXN_meas.prodMk hY_meas
      have hf_meas : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) ↦ ‖D_N (p.1 + p.2) - p.1‖ ^ 2 :=
        (((hD_cont.comp continuous_add).sub continuous_fst).norm.pow 2).stronglyMeasurable
      rw [mmseRisk_def, ← hmap_XNY, integral_map hm_meas.aemeasurable hf_meas.aestronglyMeasurable]
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (mmseRisk_mmseDenoiser_le_trace hP hS hXN hVN))
  have hT2_le : eLpNorm (fun ω ↦ D_N (Xv ω + Υ ω) - D_N (XN ω + Υ ω)) 2 π_tot ≤
      ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 μ (empM xs) := by
    rw [← hT4_dist, ← Real.eNorm_eq_ofReal hL_nn, ← eLpNorm_const_smul]
    refine eLpNorm_mono ((hD_cont.measurable.comp (hX_meas.add hY_meas)).sub
      (hD_cont.measurable.comp (hXN_meas.add hY_meas))).aestronglyMeasurable fun ω ↦ ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hL_nn]
    have hsub : (Xv ω + Υ ω) - (XN ω + Υ ω) = -(XN ω - Xv ω) := by abel
    have hlip := norm_mmseDenoiser_sub_le hP hS hr hXN (Xv ω + Υ ω) (XN ω + Υ ω)
    rwa [hsub, norm_neg] at hlip
  let a : ℕ → ℝ := fun k ↦ (eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot).toReal
  have hstep : ∀ k : ℕ, a (k + 1) ≤ q_fac * a k +
      (L_D * (TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde)).toReal +
        Real.sqrt (Matrix.trace S_tilde) +
        (1 + L_D) * (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal) := fun k ↦ by
    let T₁ : _ → EuclideanSpace ℝ (Fin n) := fun ω ↦
      D_N (Xv ω + ((Xk k ω - Xv ω) - γ • (B * A).toEuclideanLin (Xk k ω - Xv ω)) + W ω) -
        D_N (Xv ω + Υ ω)
    let T₂ : _ → EuclideanSpace ℝ (Fin n) := fun ω ↦ D_N (Xv ω + Υ ω) - D_N (XN ω + Υ ω)
    let T₃ : _ → EuclideanSpace ℝ (Fin n) := fun ω ↦ D_N (XN ω + Υ ω) - XN ω
    let T₄ : _ → EuclideanSpace ℝ (Fin n) := fun ω ↦ XN ω - Xv ω
    have hsplit : (fun ω ↦ Xk (k + 1) ω - Xv ω) = ((T₁ + T₂) + T₃) + T₄ := by
      funext ω; simp only [Pi.add_apply, T₁, T₂, T₃, T₄, Xk, pnpIterateNoise_succ_sub]; abel
    have hT1_meas : AEStronglyMeasurable T₁ π_tot :=
      ((hD_cont.measurable.comp (((hX_meas.add (((hXk_meas k).sub hX_meas).sub
        (((LinearMap.continuous_of_finiteDimensional _).measurable.comp
          ((hXk_meas k).sub hX_meas)).const_smul γ))).add hW_meas))).sub
        (hD_cont.measurable.comp (hX_meas.add hY_meas))).aestronglyMeasurable
    have htri : eLpNorm (fun ω ↦ Xk (k + 1) ω - Xv ω) 2 π_tot ≤
        eLpNorm T₁ 2 π_tot + eLpNorm T₂ 2 π_tot + eLpNorm T₃ 2 π_tot + eLpNorm T₄ 2 π_tot := by
      rw [hsplit]
      calc eLpNorm (((T₁ + T₂) + T₃) + T₄) 2 π_tot
          ≤ eLpNorm ((T₁ + T₂) + T₃) 2 π_tot + eLpNorm T₄ 2 π_tot :=
            eLpNorm_add_le (by norm_num)
        _ ≤ eLpNorm (T₁ + T₂) 2 π_tot + eLpNorm T₃ 2 π_tot + eLpNorm T₄ 2 π_tot := by
            gcongr; exact eLpNorm_add_le (by norm_num)
        _ ≤ eLpNorm T₁ 2 π_tot + eLpNorm T₂ 2 π_tot + eLpNorm T₃ 2 π_tot + eLpNorm T₄ 2 π_tot := by
            gcongr; exact eLpNorm_add_le (by norm_num)
    have hT1_le : eLpNorm T₁ 2 π_tot ≤
        ENNReal.ofReal q_fac * eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot +
          ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) := by
      let g₁ : _ → ℝ := fun ω ↦ q_fac * ‖Xk k ω - Xv ω‖
      let g₂ : _ → ℝ := fun ω ↦ L_D * ‖W ω - Υ ω‖
      have hg₁_eq : eLpNorm g₁ 2 π_tot =
          ENNReal.ofReal q_fac * eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot := by
        have hg1 : g₁ = q_fac • fun ω ↦ ‖Xk k ω - Xv ω‖ := rfl
        rw [hg1, eLpNorm_const_smul, Real.eNorm_eq_ofReal hq0,
          eLpNorm_norm (fun ω ↦ Xk k ω - Xv ω) ((hXk_meas k).sub hX_meas).aestronglyMeasurable]
      have hg₂_eq : eLpNorm g₂ 2 π_tot =
          ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) := by
        have hg2 : g₂ = L_D • fun ω ↦ ‖W ω - Υ ω‖ := rfl
        rw [hg2, eLpNorm_const_smul, Real.eNorm_eq_ofReal hL_nn,
          eLpNorm_norm (fun ω ↦ W ω - Υ ω) (hW_meas.sub hY_meas).aestronglyMeasurable, hW_dist]
      calc eLpNorm T₁ 2 π_tot
          ≤ eLpNorm (g₁ + g₂) 2 π_tot := by
            refine eLpNorm_mono_ae hT1_meas ?_
            filter_upwards [hae_X, hae_Xk_conv k] with ω hωX hωk
            have hlip := norm_mmseDenoiser_sub_le hP hS hr hXN
              (Xv ω + ((Xk k ω - Xv ω) - γ • (B * A).toEuclideanLin (Xk k ω - Xv ω)) + W ω)
              (Xv ω + Υ ω)
            have harg : (Xv ω + ((Xk k ω - Xv ω) -
                γ • (B * A).toEuclideanLin (Xk k ω - Xv ω)) + W ω) - (Xv ω + Υ ω) =
                ((Xk k ω - Xv ω) - γ • (B * A).toEuclideanLin (Xk k ω - Xv ω)) +
                  (W ω - Υ ω) := by abel
            rw [harg] at hlip
            have hc := hcontract (Xv ω) hωX (Xk k ω - Xv ω) (sub_mem_convexTangentCone hωk)
            have htri_arg : ‖((Xk k ω - Xv ω) - γ • (B * A).toEuclideanLin (Xk k ω - Xv ω)) +
                (W ω - Υ ω)‖ ≤ ρ * ‖Xk k ω - Xv ω‖ + ‖W ω - Υ ω‖ :=
              le_trans (norm_add_le _ _) (add_le_add hc le_rfl)
            have hbound : ‖T₁ ω‖ ≤ q_fac * ‖Xk k ω - Xv ω‖ + L_D * ‖W ω - Υ ω‖ := by
              calc ‖T₁ ω‖
                  ≤ L_D * (ρ * ‖Xk k ω - Xv ω‖ + ‖W ω - Υ ω‖) :=
                    le_trans hlip (mul_le_mul_of_nonneg_left htri_arg hL_nn)
                _ = q_fac * ‖Xk k ω - Xv ω‖ + L_D * ‖W ω - Υ ω‖ := by dsimp [q_fac]; ring
            simpa [Pi.add_apply, g₁, g₂, Real.norm_of_nonneg (add_nonneg
              (mul_nonneg hq0 (norm_nonneg _)) (mul_nonneg hL_nn (norm_nonneg _)))] using hbound
        _ ≤ eLpNorm g₁ 2 π_tot + eLpNorm g₂ 2 π_tot := eLpNorm_add_le (by norm_num)
        _ = ENNReal.ofReal q_fac * eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot +
              ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) := by
            rw [hg₁_eq, hg₂_eq]
    have hne_Xk : eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot ≠ ⊤ := (hXkX_memLp k).eLpNorm_ne_top
    have hne_W : TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) ≠ ⊤ := by
      rw [← hW_dist]; exact hWY_memLp.eLpNorm_ne_top
    have hne_X : TauCeti.wassersteinEDist 2 μ (empM xs) ≠ ⊤ :=
      wassersteinEDist_ne_top_of_supportsInCompact hX hXN 2
    have hle_enn : eLpNorm (fun ω ↦ Xk (k + 1) ω - Xv ω) 2 π_tot ≤
        ENNReal.ofReal q_fac * eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot +
          ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) +
          ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 μ (empM xs) +
          ENNReal.ofReal (Real.sqrt (Matrix.trace S_tilde)) +
          TauCeti.wassersteinEDist 2 μ (empM xs) := by
      calc eLpNorm (fun ω ↦ Xk (k + 1) ω - Xv ω) 2 π_tot
          ≤ eLpNorm T₁ 2 π_tot + eLpNorm T₂ 2 π_tot +
              eLpNorm T₃ 2 π_tot + eLpNorm T₄ 2 π_tot := htri
        _ ≤ _ := by rw [hT4_dist]; gcongr
    have hne_rhs : ENNReal.ofReal q_fac * eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot +
        ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 γB_E (noiseMeasure P S_tilde) +
        ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 μ (empM xs) +
        ENNReal.ofReal (Real.sqrt (Matrix.trace S_tilde)) +
        TauCeti.wassersteinEDist 2 μ (empM xs) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_Xk,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_W⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_X⟩,
        ENNReal.ofReal_ne_top⟩, hne_X⟩
    have hreal := ENNReal.toReal_mono hne_rhs hle_enn
    simp only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal hL_nn, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_Xk,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_W,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_X,
      ENNReal.add_ne_top, ENNReal.ofReal_ne_top, hne_X, ne_eq, not_false_eq_true, and_true] at hreal
    change a (k + 1) ≤ _ at hreal; linarith
  have ha0 : a 0 = Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) := by
    have h1 : eLpNorm (fun ω ↦ Xk 0 ω - Xv ω) 2 π_tot =
        ENNReal.ofReal (Real.sqrt (∫ ω, ‖X₀ ω - Xv ω‖ ^ 2 ∂π_tot)) :=
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hX0X_memLp
    have h2 : ∫ ω, ‖X₀ ω - Xv ω‖ ^ 2 ∂π_tot = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ) := by
      have hm : Measurable (fun ω ↦ (X₀ ω, Xv ω)) := measurable_fst.prodMk hX_meas
      have hf : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖p.1 - p.2‖ ^ 2 := ((continuous_fst.sub continuous_snd).norm.pow 2).stronglyMeasurable
      rw [← hmap_X0X, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    rw [show a 0 = (eLpNorm (fun ω ↦ Xk 0 ω - Xv ω) 2 π_tot).toReal from rfl, h1, h2,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  intro k
  have hcoup : TauCeti.IsCoupling (π_tot.map fun ω ↦ (Xk k ω, Xv ω))
      (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable (hXk_meas k).aemeasurable hX_meas.aemeasurable
      (hmap_law k) hmap_X
  have hW_le_enn : TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ ≤
      eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot := by
    calc TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ
        ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            edist z.1 z.2) 2 (π_tot.map fun ω ↦ (Xk k ω, Xv ω)) :=
          TauCeti.wassersteinEDist_le hcoup 2
      _ = eLpNorm (fun ω ↦ edist (Xk k ω) (Xv ω)) 2 π_tot := by
          rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
            ((hXk_meas k).prodMk hX_meas).aemeasurable]; rfl
      _ = eLpNorm (fun ω ↦ Xk k ω - Xv ω) 2 π_tot :=
          eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
            (continuous_edist.measurable.comp ((hXk_meas k).prodMk hX_meas)).aestronglyMeasurable
            ((hXk_meas k).sub hX_meas).aestronglyMeasurable
  have hW_le : (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤ a k :=
    ENNReal.toReal_mono (hXkX_memLp k).eLpNorm_ne_top hW_le_enn
  exact le_trans hW_le (ha0 ▸ geometric_iter_bound hq0 hq1 hstep k)

end WassersteinRecurrence

end

end Papers.arxiv_2607_29525

end
