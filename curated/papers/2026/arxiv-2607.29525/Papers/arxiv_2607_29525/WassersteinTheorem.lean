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
public import Papers.arxiv_2607_29525.WassersteinRecurrence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2607_29525.WassersteinContinuity
import Papers.arxiv_2607_29525.WassersteinRecovery
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Wasserstein Recovery Theorems for PnP-FBS with Empirical MMSE Denoisers

This module formalizes the main distributional recovery results for Section 3.1.2 and Appendix A
of Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. **Theorem 3.6 (`thm:Wrecovbndpnpfbs`)**: expected `W_2` recovery bounds under
   `4 ≤ d_M(μ) < s`, both for empirical initialization `X_0 ~ μ^N`
   (`thm_Wrecovbndpnpfbs_singVal`, `thm_Wrecovbndpnpfbs_rayleigh`) and for arbitrary initialization
   `ν₀` supported in `conv(supp(μ))` (`thm_Wrecovbndpnpfbs_fixed_init_singVal`,
   `thm_Wrecovbndpnpfbs_fixed_init_rayleigh`), using the sharp initial decay `q^k` (Erratum E2)
   and the repaired uniform conical step sizes (Erratum E1).
2. **Remark 3.7 (`thm_Wrecovbndpnpfbs_matched_cov_singVal`, `_rayleigh`)**: vanishing Bures noise
   discrepancy when `S_Υ = γ^2 B S_E Bᵀ`.
3. **Appendix A (`app:general_uniformization`)**: general-uniformization Theorem 3.6 variants
   (`thm_Wrecovbndpnpfbs_general_singVal`, `thm_Wrecovbndpnpfbs_general_rayleigh`).
4. **Proposition 3.9 (`prop:high_prob_Wasserstein`)**: simultaneous-in-`k` high-probability `W_2`
   recovery bounds (`1 - exp(-2 N^{1 - 4/s})`) under `2 ≤ d_M(μ)` and `2 d_M(μ) < s`
   (`prop_high_prob_Wasserstein_singVal`, `prop_high_prob_Wasserstein_rayleigh`, and fixed-init
   counterparts).
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

noncomputable section

/-! ### Private Helpers -/

section Helpers

private abbrev empM {n N : ℕ} [NeZero N] (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))

private lemma empM_compact_compl_eq_zero {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) : empM xs Xᶜ = 0 :=
  ((supportsInCompact_iff X M (empM xs)).mp (supportsInCompact_empM hX hxs)).2.2.2

private lemma empM_convexHull_compl_eq_zero {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) : empM xs (convexHull ℝ μ.support)ᶜ = 0 := by
  rw [empM, TauCeti.Probability.empiricalMeasureOfFintype_apply
    hX.isCompact_convexHull_support.isClosed.measurableSet.compl]
  have hzero : ∀ j : Fin N,
      (convexHull ℝ μ.support)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (xs j) = 0 :=
    fun j ↦ Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr (subset_convexHull ℝ μ.support (hxs j))) _
  simp [hzero]

private lemma wassersteinEDist_empM_le_edist {n N : ℕ} [NeZero N] (p : ℝ≥0∞)
    (xs ys : Fin N → EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist p (empM xs) (empM ys) ≤ edist xs ys := by
  set uN : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure uN :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hπ : TauCeti.IsCoupling (uN.map fun j ↦ (xs j, ys j)) (empM xs) (empM ys) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable
      (measurable_of_finite xs).aemeasurable (measurable_of_finite ys).aemeasurable
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn xs).symm
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn ys).symm
  calc TauCeti.wassersteinEDist p (empM xs) (empM ys)
      ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          edist z.1 z.2) p (uN.map fun j ↦ (xs j, ys j)) := TauCeti.wassersteinEDist_le hπ p
    _ = eLpNorm (fun j : Fin N ↦ edist (xs j) (ys j)) p uN := by
        rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
          (measurable_of_finite _).aemeasurable]; rfl
    _ ≤ edist xs ys :=
        eLpNorm_ennreal_le_const_of_ae_le (measurable_of_finite _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun j ↦ edist_le_pi_edist xs ys j)

private lemma continuous_wassersteinEDist_empM_ofReal {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) {p : ℝ} (hp : 1 ≤ p) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hne_emp : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs) ≠ ⊤ := fun xs ↦ by
    obtain ⟨R₀, _, hxsB₀⟩ := exists_ball_supportsInCompact_empM xs
    set R := max M R₀; have hR : 0 < R := lt_of_lt_of_le hMpos (le_max_left M R₀)
    exact wassersteinEDist_ne_top_of_supportsInCompact
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans (hXbound x hx) (le_max_left M R₀)) hμX⟩)
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (le_max_right M R₀)))
          ((supportsInCompact_iff _ _ _).mp hxsB₀).2.2.2⟩) (ENNReal.ofReal p)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun xs ys ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : Fin N → EuclideanSpace ℝ (Fin n),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM a)).toReal -
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b)).toReal ≤ dist a b := fun a b ↦ by
    have hab := wassersteinEDist_empM_le_edist (ENNReal.ofReal p) b a
    rw [edist_dist, dist_comm] at hab
    have hle : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM a) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b) + ENNReal.ofReal (dist a b) := by
      calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM a)
          ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b) +
              TauCeti.wassersteinEDist (ENNReal.ofReal p) (empM b) (empM a) :=
            TauCeti.wassersteinEDist_triangle hd hp1 μ (empM b) (empM a)
        _ ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b) + ENNReal.ofReal (dist a b) := by
            gcongr
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hne_emp b, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add (hne_emp b) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg] at hreal; linarith
  exact ⟨hstep xs ys, by rw [dist_comm]; exact hstep ys xs⟩

private lemma integrable_wassersteinEDist_empM_one {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal 1) μ (empM xs)).toReal)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine Integrable.mono' (integrable_const (2 * M))
    (continuous_wassersteinEDist_empM_ofReal hX le_rfl).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hX (supportsInCompact_empM hX hxs)
      (ENNReal.ofReal 1))
  rwa [ENNReal.toReal_ofReal (by linarith)] at hle

private lemma integrable_wassersteinEDist_empM_two_sq {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ^ 2)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hcont : Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ^ 2 := by
    have hc := continuous_wassersteinEDist_empM_ofReal (N := N) hX (by norm_num : (1 : ℝ) ≤ 2)
    simp only [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] at hc
    simp_rw [sq]
    exact hc.mul hc
  refine Integrable.mono' (integrable_const ((2 * M) ^ 2)) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hX (supportsInCompact_empM hX hxs) 2)
  rw [ENNReal.toReal_ofReal (by linarith)] at hle
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2

private lemma exists_empirical_rate_two {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by
  have hs4 : 4 < s := lt_of_ofReal_le_lt hdim_lo hdim_hi
  have hdim_pos : 0 < MeasureTheory.measureMinkowskiDim μ :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hdim_lo
  have hD : 0 < Metric.diam X := diam_pos_of_measureMinkowskiDim_pos hX hdim_pos
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨C, hC_pos, hbound⟩ :=
    MeasureTheory.exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
      (K := X) (D := Metric.diam X) (p := 2) (s := s)
      (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD hμX
      (by norm_num) (by linarith) hdim_hi
  refine ⟨C, hC_pos, fun N _ ↦ ?_⟩
  simpa only [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] using
    hbound N (Nat.pos_of_ne_zero (NeZero.ne N))

private lemma thm_Wrecovbndpnpfbs_empM_rate_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s)
    {γ ρ : ℝ}
    (hcontract : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ),
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k) μ).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)) +
          ((1 - q ^ k) / (1 - q)) *
            ((M ^ 2 / lambdaMin S_tilde) *
              (TauCeti.wassersteinEDist 2
                ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
                (noiseMeasure P S_tilde)).toReal +
              Real.sqrt (Matrix.trace S_tilde) +
              (1 + M ^ 2 / lambdaMin S_tilde) * C * Metric.diam X * (N : ℝ) ^ (-(1 / s))) := by
  obtain ⟨_, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨hr, _, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨C, hC_pos, hrate⟩ := exists_empirical_rate_two hX hdim_lo hdim_hi
  refine ⟨C, hC_pos, fun N _ k ↦ ?_⟩
  set S_tilde := reducedCov P S_Υ
  set q := (M ^ 2 / lambdaMin S_tilde) * ρ
  set L_D := M ^ 2 / lambdaMin S_tilde
  set PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  set b_const : ℝ := L_D *
    (TauCeti.wassersteinEDist 2
      ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
      (noiseMeasure P S_tilde)).toReal +
    Real.sqrt (Matrix.trace S_tilde)
  set f_init : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun xs ↦ Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ))
  set f_emp : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun xs ↦ (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal
  have hc_nn : 0 ≤ (1 - q ^ k) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  have h1L_nn : 0 ≤ 1 + L_D := by
    have := div_pos (sq_pos_of_pos hMpos) (lambdaMin_pos hS hr); linarith
  have hae : ∀ᵐ xs ∂PN,
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k) μ).toReal ≤
        q ^ k * f_init xs +
          ((1 - q ^ k) / (1 - q)) * (b_const + (1 + L_D) * f_emp xs) := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    exact pnpLaw_wasserstein_bound_core hX hNoise hV (empM_convexHull_compl_eq_zero hX hxs)
      hxs hcontract hq0 hq1 k
  have hint_lhs := integrable_wassersteinEDist_pnpLaw_empM (N := N) P hS A B S_E γ hX k
  have hint_init : Integrable (fun xs ↦ q ^ k * f_init xs) PN :=
    (integrable_sqrt_empM_prod (N := N) hX).const_mul _
  have hint_emp_mul : Integrable (fun xs ↦ (1 + L_D) * f_emp xs) PN :=
    (integrable_wassersteinEDist_empM (N := N) hX).const_mul _
  have hint_bemp : Integrable (fun xs ↦ b_const + (1 + L_D) * f_emp xs) PN :=
    (integrable_const b_const).add hint_emp_mul
  have hint_c : Integrable (fun xs ↦ ((1 - q ^ k) / (1 - q)) * (b_const + (1 + L_D) * f_emp xs))
      PN := hint_bemp.const_mul _
  have hint_rhs : Integrable (fun xs ↦ q ^ k * f_init xs +
      ((1 - q ^ k) / (1 - q)) * (b_const + (1 + L_D) * f_emp xs)) PN := hint_init.add hint_c
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  rw [integral_add hint_init hint_c, integral_const_mul, integral_const_mul,
    integral_add (integrable_const b_const) hint_emp_mul,
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  calc ∫ xs, (TauCeti.wassersteinEDist 2
          (pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k) μ).toReal ∂PN
      ≤ q ^ k * ∫ xs, f_init xs ∂PN +
          ((1 - q ^ k) / (1 - q)) * (b_const + (1 + L_D) * ∫ xs, f_emp xs ∂PN) := hmono
    _ ≤ q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)) +
          ((1 - q ^ k) / (1 - q)) *
            (b_const + (1 + L_D) * (C * Metric.diam X * (N : ℝ) ^ (-(1 / s)))) := by
        gcongr
        · exact integral_sqrt_empM_prod_le (N := N) hX
        · exact hrate N
    _ = _ := by dsimp only [b_const, L_D, S_tilde, q]; ring

private lemma thm_Wrecovbndpnpfbs_fixed_rate_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s)
    {γ ρ : ℝ}
    (hcontract : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ),
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
          ((1 - q ^ k) / (1 - q)) *
            ((M ^ 2 / lambdaMin S_tilde) *
              (TauCeti.wassersteinEDist 2
                ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
                (noiseMeasure P S_tilde)).toReal +
              Real.sqrt (Matrix.trace S_tilde) +
              (1 + M ^ 2 / lambdaMin S_tilde) * C * Metric.diam X * (N : ℝ) ^ (-(1 / s))) := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨C, hC_pos, hrate⟩ := exists_empirical_rate_two hX hdim_lo hdim_hi
  refine ⟨C, hC_pos, fun N _ k ↦ ?_⟩
  set S_tilde := reducedCov P S_Υ
  set q := (M ^ 2 / lambdaMin S_tilde) * ρ
  set L_D := M ^ 2 / lambdaMin S_tilde
  set PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  set a₀ : ℝ := q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
    ((1 - q ^ k) / (1 - q)) *
      (L_D * (TauCeti.wassersteinEDist 2
        ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
        (noiseMeasure P S_tilde)).toReal + Real.sqrt (Matrix.trace S_tilde))
  set f_emp : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun xs ↦ (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal
  have hc_nn : 0 ≤ (1 - q ^ k) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  have h1L_nn : 0 ≤ 1 + L_D := by
    have := div_pos (sq_pos_of_pos hMpos) (lambdaMin_pos hS hr); linarith
  have hae : ∀ᵐ xs ∂PN,
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤
        a₀ + ((1 - q ^ k) / (1 - q)) * (1 + L_D) * f_emp xs := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    have hcore := pnpLaw_wasserstein_bound_core (S_E := S_E) hX hNoise hV hν₀_supp hxs hcontract
      hq0 hq1 k
    dsimp only at hcore
    linarith [hcore]
  have hint_lhs := integrable_wassersteinEDist_pnpLaw_fixed (N := N) P hS A B S_E γ hX hν₀_supp k
  have hint_emp := integrable_wassersteinEDist_empM (N := N) hX
  have hint_rhs : Integrable (fun xs ↦ a₀ + ((1 - q ^ k) / (1 - q)) * (1 + L_D) * f_emp xs) PN :=
    (integrable_const a₀).add (hint_emp.const_mul _)
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  rw [integral_add (integrable_const a₀) (hint_emp.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hrate_le := mul_le_mul_of_nonneg_left (hrate N) (mul_nonneg hc_nn h1L_nn)
  linarith

private lemma bures_sqrt_eq {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hNoise : NoiseCovModel P S_Υ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (TauCeti.wassersteinEDist 2
        ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
        (noiseMeasure P (reducedCov P S_Υ))).toReal =
      Real.sqrt
        (γ ^ 2 * Matrix.trace (B * S_E * Bᵀ) + Matrix.trace (reducedCov P S_Υ) -
          2 * γ * Matrix.trace (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) *
            (Pᵀ * B * S_E * Bᵀ * P) * CFC.sqrt (reducedCov P S_Υ)))) :=
  wassersteinEDist_two_gammaB_noise_eq_bures hNoise hB hSE hγ

private lemma sqrt_trace_le_sqrt_lambdaMax_mul_dim {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    (hNoise : NoiseCovModel P S_Υ) :
    Real.sqrt (Matrix.trace (reducedCov P S_Υ)) ≤
      Real.sqrt (lambdaMax (reducedCov P S_Υ) * (r : ℝ)) := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  exact Real.sqrt_le_sqrt (trace_le_lambdaMax_mul_dim hS.posSemidef hr)

private lemma prop_high_prob_empM_rate {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      let PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
      let Good : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
        {xs | (∀ j, xs j ∈ μ.support) ∧
          (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ≤
            C * Metric.diam X * (N : ℝ) ^ (-(1 / s))}
      IsClosed Good ∧ 1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤ PN.real Good := by
  have h4_le : ENNReal.ofReal 4 ≤ (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ := by
    calc ENNReal.ofReal 4 = ENNReal.ofReal 2 * ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal 2 := by simp
      _ ≤ (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ := by gcongr
  have hs4 : 4 < s := lt_of_ofReal_le_lt h4_le hdim_hi
  have hs_pos : 0 < s := by linarith
  have hdim_lt_half : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal (s / 2) := by
    refine lt_of_not_ge fun hge ↦ absurd hdim_hi (not_lt_of_ge ?_)
    calc ENNReal.ofReal s = (2 : ℝ≥0∞) * ENNReal.ofReal (s / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ := by gcongr
  have hdim_pos : 0 < MeasureTheory.measureMinkowskiDim μ :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hdim_lo
  have hD : 0 < Metric.diam X := diam_pos_of_measureMinkowskiDim_pos hX hdim_pos
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨C₁, hC₁_pos, hrate₁⟩ :=
    MeasureTheory.exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
      (K := X) (D := Metric.diam X) (p := 1) (s := s / 2)
      (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD hμX
      le_rfl (by linarith) hdim_lt_half
  refine ⟨Real.sqrt (C₁ + 1), Real.sqrt_pos.mpr (by linarith), fun N _ ↦ ?_⟩
  set D : ℝ := Metric.diam X
  set PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set f₂ : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun xs ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM xs)).toReal ^ 2
  set f₁ : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun xs ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal 1) μ (empM xs)).toReal
  have hf₂_eq : ∀ xs, f₂ xs = (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ^ 2 := fun xs ↦ by
    dsimp only [f₂]; rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
  have hae_rev : ∀ᵐ xs ∂PN, f₂ xs ≤ D * f₁ xs := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    have hrev := wasserstein_reverse_le hXcomp.isBounded hμX
      (empM_compact_compl_eq_zero hX hxs) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hrev 2
    have hlhs : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM xs)).toReal ^ 2 = f₂ xs := rfl
    have hrhs : (D ^ (1 - 1 / 2 : ℝ) * f₁ xs ^ (1 / 2 : ℝ)) ^ 2 = D * f₁ xs := by
      have h1 : (1 - 1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
      have h2 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [mul_pow, ← Real.rpow_natCast (D ^ (1 - 1 / 2 : ℝ)) 2,
        ← Real.rpow_natCast (f₁ xs ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hD.le, ← Real.rpow_mul ENNReal.toReal_nonneg,
        h1, h2, Real.rpow_one, Real.rpow_one]
    rwa [hlhs, hrhs] at hsq
  have hint_f₂ : Integrable f₂ PN := by
    simpa only [f₂, show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] using
      integrable_wassersteinEDist_empM_two_sq (N := N) hX
  have hint_f₁ : Integrable f₁ PN := integrable_wassersteinEDist_empM_one (N := N) hX
  have hE₂ : ∫ xs, f₂ xs ∂PN ≤ C₁ * D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by
    have hm1 := integral_mono_ae hint_f₂ (hint_f₁.const_mul D) hae_rev
    rw [integral_const_mul] at hm1
    have hrate_s := hrate₁ N hN
    have hexp : -(1 / (s / 2)) = -(2 / s) := by ring
    rw [hexp] at hrate_s
    calc ∫ xs, f₂ xs ∂PN
        ≤ D * ∫ xs, f₁ xs ∂PN := hm1
      _ ≤ D * (C₁ * D * (N : ℝ) ^ (-(2 / s))) := mul_le_mul_of_nonneg_left hrate_s hD.le
      _ = C₁ * D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by ring
  set t : ℝ := (N : ℝ) ^ (-(2 / s))
  have ht_nn : 0 ≤ t := Real.rpow_nonneg hN_pos.le _
  have htail := MeasureTheory.measureReal_wassersteinEDist_rpow_sub_integral_ge_le
    (N := N) hN (μ := μ) (K := X) (D := D) (p := 2) (t := t)
    (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD hμX (by norm_num) ht_nn
  have hexp_eq : -2 * (N : ℝ) * t ^ 2 = -2 * (N : ℝ) ^ (1 - 4 / s) := by
    have ht_sq : t ^ 2 = (N : ℝ) ^ (-(4 / s)) := by
      dsimp only [t]
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 / s))) 2, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    rw [ht_sq]
    calc -2 * (N : ℝ) * (N : ℝ) ^ (-(4 / s))
        = -2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4 / s))) := by rw [Real.rpow_one]; ring
      _ = -2 * (N : ℝ) ^ (1 - 4 / s) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  rw [hexp_eq] at htail
  have htail' : (Measure.pi fun _ : Fin N ↦ μ).real
      {x : Fin N → EuclideanSpace ℝ (Fin n) |
        ∫ y, (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM y)).toReal ^ 2 ∂PN +
          D ^ 2 * t ≤
          (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM x)).toReal ^ 2} ≤
      Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) := by
    dsimp only at htail
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using htail
  set Bad : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    {xs | ∫ y, f₂ y ∂PN + D ^ 2 * t ≤ f₂ xs}
  set GoodSupp : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    {xs | ∀ j : Fin N, xs j ∈ μ.support}
  set Good : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    {xs | (∀ j, xs j ∈ μ.support) ∧
      (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ≤
        Real.sqrt (C₁ + 1) * D * (N : ℝ) ^ (-(1 / s))}
  have hf₂_cont : Continuous f₂ := by
    have hc := continuous_wassersteinEDist_empM_ofReal (N := N) hX (by norm_num : (1 : ℝ) ≤ 2)
    dsimp only [f₂]
    simp_rw [sq]
    exact hc.mul hc
  have hf_two_cont : Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal := by
    simpa only [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] using
      continuous_wassersteinEDist_empM_ofReal (N := N) hX (by norm_num : (1 : ℝ) ≤ 2)
  have hGoodSupp_closed : IsClosed GoodSupp := by
    have heq : GoodSupp = ⋂ j : Fin N, Function.eval j ⁻¹' μ.support := by
      ext xs; simp [GoodSupp]
    rw [heq]
    exact isClosed_iInter fun j ↦ Measure.isClosed_support.preimage (continuous_apply j)
  have hGood_closed : IsClosed Good :=
    hGoodSupp_closed.inter (isClosed_le hf_two_cont continuous_const)
  have hsub : Badᶜ ∩ GoodSupp ⊆ Good := by
    rintro xs ⟨hnotBad, hsupp⟩
    refine ⟨hsupp, ?_⟩
    have hlt : f₂ xs < ∫ y, f₂ y ∂PN + D ^ 2 * t := not_le.mp hnotBad
    have hle_sq : (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal ^ 2 ≤
        (C₁ + 1) * D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by
      rw [← hf₂_eq xs]
      calc f₂ xs ≤ ∫ y, f₂ y ∂PN + D ^ 2 * t := hlt.le
        _ ≤ C₁ * D ^ 2 * (N : ℝ) ^ (-(2 / s)) + D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by gcongr
        _ = (C₁ + 1) * D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by ring
    have hexp2 : -(1 / s) * ((2 : ℕ) : ℝ) = -(2 / s) := by push_cast; ring
    have hrhs_sq : (Real.sqrt (C₁ + 1) * D * (N : ℝ) ^ (-(1 / s))) ^ 2 =
        (C₁ + 1) * D ^ 2 * (N : ℝ) ^ (-(2 / s)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
        ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / s))) 2, ← Real.rpow_mul hN_pos.le, hexp2]
    rw [← hrhs_sq] at hle_sq
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq ENNReal.toReal_nonneg,
      Real.sqrt_sq (by positivity)] at hsqrt
  have hNull_compl : PN GoodSuppᶜ = 0 :=
    ae_iff.mp (ae_forall_mem_support_pi (N := N) (μ := μ))
  have hBad_meas : MeasurableSet Bad := (isClosed_le continuous_const hf₂_cont).measurableSet
  have hsub_meas : PN.real (Badᶜ ∩ GoodSupp) = PN.real Badᶜ := by
    have hev : ∀ᵐ xs ∂PN, xs ∈ GoodSupp := ae_iff.mpr hNull_compl
    exact measureReal_congr (hev.mono fun xs hxs ↦ by simp [hxs])
  have hBad_compl_prob : 1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤ PN.real Badᶜ := by
    change PN.real Bad ≤ Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) at htail'
    rw [MeasureTheory.measureReal_compl hBad_meas, probReal_univ]
    linarith [htail']
  refine ⟨hGood_closed, hBad_compl_prob.trans ?_⟩
  rw [← hsub_meas]
  exact measureReal_mono hsub

private lemma bures_emp_mono {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    {γ C s : ℝ} {N : ℕ} {w : ℝ} (hw : w ≤ C * Metric.diam X * (N : ℝ) ^ (-(1 / s))) :
    (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
        Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + (reducedCov P S_Υ).trace -
          2 * γ * (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) * (Pᵀ * B * S_E * Bᵀ * P) *
            CFC.sqrt (reducedCov P S_Υ))).trace) +
        Real.sqrt (reducedCov P S_Υ).trace +
        (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * w ≤
      (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
        Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + (reducedCov P S_Υ).trace -
          2 * γ * (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) * (Pᵀ * B * S_E * Bᵀ * P) *
            CFC.sqrt (reducedCov P S_Υ))).trace) +
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (r : ℝ)) +
        (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X *
          (N : ℝ) ^ (-(1 / s)) := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have htr_le := sqrt_trace_le_sqrt_lambdaMax_mul_dim hNoise
  have hfac_nn : 0 ≤ 1 + M ^ 2 / lambdaMin (reducedCov P S_Υ) := by
    have := div_pos (sq_pos_of_pos hMpos) (lambdaMin_pos hS hr); linarith
  have hmul1 := mul_le_mul_of_nonneg_left hw hfac_nn
  linarith

private lemma prop_high_prob_empM_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s)
    {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hcontract : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            (TauCeti.wassersteinEDist 2
              (pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ)) +
                ((1 - q ^ k) / (1 - q)) * ((M ^ 2 / lambdaMin S_tilde) *
                  Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + S_tilde.trace -
                    2 * γ * (CFC.sqrt (CFC.sqrt S_tilde * (Pᵀ * B * S_E * Bᵀ * P) *
                      CFC.sqrt S_tilde)).trace) +
                  Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
                  (1 + M ^ 2 / lambdaMin S_tilde) * C * Metric.diam X *
                    (N : ℝ) ^ (-(1 / s)))} := by
  obtain ⟨C, hC_pos, hgood⟩ := prop_high_prob_empM_rate hX hdim_lo hdim_hi
  refine ⟨C, hC_pos, fun N _ ↦ ?_⟩
  obtain ⟨_, hprob⟩ := hgood N
  refine hprob.trans (measureReal_mono fun xs ⟨hxs, hemp⟩ k ↦ ?_)
  have hcore := pnpLaw_wasserstein_bound_core (S_E := S_E) hX hNoise hV
    (empM_convexHull_compl_eq_zero hX hxs) hxs hcontract hq0 hq1 k
  dsimp only at hcore
  rw [bures_sqrt_eq hNoise hB hSE hγ] at hcore
  have hc_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k) /
      (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  exact hcore.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (bures_emp_mono hX hNoise hemp) hc_nn))

private lemma prop_high_prob_fixed_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0) {s : ℝ}
    (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s)
    {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hcontract : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            (TauCeti.wassersteinEDist 2
              (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
                ((1 - q ^ k) / (1 - q)) * ((M ^ 2 / lambdaMin S_tilde) *
                  Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + S_tilde.trace -
                    2 * γ * (CFC.sqrt (CFC.sqrt S_tilde * (Pᵀ * B * S_E * Bᵀ * P) *
                      CFC.sqrt S_tilde)).trace) +
                  Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
                  (1 + M ^ 2 / lambdaMin S_tilde) * C * Metric.diam X *
                    (N : ℝ) ^ (-(1 / s)))} := by
  obtain ⟨C, hC_pos, hgood⟩ := prop_high_prob_empM_rate hX hdim_lo hdim_hi
  refine ⟨C, hC_pos, fun N _ ↦ ?_⟩
  obtain ⟨_, hprob⟩ := hgood N
  refine hprob.trans (measureReal_mono fun xs ⟨hxs, hemp⟩ k ↦ ?_)
  have hcore := pnpLaw_wasserstein_bound_core (S_E := S_E) hX hNoise hV hν₀_supp hxs hcontract
    hq0 hq1 k
  dsimp only at hcore
  rw [bures_sqrt_eq hNoise hB hSE hγ] at hcore
  have hc_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k) /
      (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  exact hcore.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (bures_emp_mono hX hNoise hemp) hc_nn))

private lemma bures_floor_bound {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hNoise : NoiseCovModel P S_Υ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M γ C s ρ a₀ lhs : ℝ} {N k : ℕ}
    (hγ : 0 ≤ γ)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1)
    (hrate : lhs ≤ ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k * a₀ +
      ((1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k) /
        (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)) *
        ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
          (TauCeti.wassersteinEDist 2
            ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
            (noiseMeasure P (reducedCov P S_Υ))).toReal +
          Real.sqrt (Matrix.trace (reducedCov P S_Υ)) +
          (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X *
            (N : ℝ) ^ (-(1 / s)))) :
    lhs ≤ ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k * a₀ +
      ((1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k) /
        (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)) *
        ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
          Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + (reducedCov P S_Υ).trace -
            2 * γ * (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) * (Pᵀ * B * S_E * Bᵀ * P) *
              CFC.sqrt (reducedCov P S_Υ))).trace) +
          Real.sqrt (lambdaMax (reducedCov P S_Υ) * (r : ℝ)) +
          (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X *
            (N : ℝ) ^ (-(1 / s))) := by
  rw [bures_sqrt_eq hNoise hB hSE hγ] at hrate
  have htr_le := sqrt_trace_le_sqrt_lambdaMax_mul_dim hNoise
  have hc_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) ^ k) /
      (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  exact hrate.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) htr_le) (le_refl _)) hc_nn))

private lemma singVal_contraction_of_ri {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hdim_lo : ENNReal.ofReal d₀ ≤ MeasureTheory.measureMinkowskiDim μ) :
    let γ := (lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ γ ∧ 0 ≤ ρ ∧
      (∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
        ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
      0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
      (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  have hS_nt : μ.support.Nontrivial := support_nontrivial_of_measureMinkowskiDim_pos
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hd₀) hdim_lo)
  exact unif_singVal_contraction_setup hX hNoise hBA hS_nt
    (lem_uniformization_restricted_injectivity_singVal h_ri hS_nt h_inj) hcond

private lemma rayleigh_contraction_of_ri {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hdim_lo : ENNReal.ofReal d₀ ≤ MeasureTheory.measureMinkowskiDim μ) :
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ γ ∧ 0 ≤ ρ ∧
      (∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
        ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
      0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
      (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  have hS_nt : μ.support.Nontrivial := support_nontrivial_of_measureMinkowskiDim_pos
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hd₀) hdim_lo)
  exact unif_rayleigh_contraction_setup hX hNoise hBA hS_nt
    (lem_uniformization_restricted_injectivity_rayleigh hBA h_ri hS_nt h_inj) hcond

end Helpers

/-! ### Public Statement Abbreviations -/

/-- Bures–Wasserstein noise mismatch `W_2(N(0, γ² B S_E Bᵀ), N(0, reducedCov P S_Υ))`
appearing in Theorem 3.6 and Proposition 3.9. -/
abbrev buresNoiseMismatch {n r m : ℕ}
    (P : Matrix (Fin n) (Fin r) ℝ) (S_Υ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) : ℝ :=
  Real.sqrt (γ ^ 2 * (B * S_E * Bᵀ).trace + (reducedCov P S_Υ).trace -
    2 * γ * (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) * (Pᵀ * B * S_E * Bᵀ * P) *
      CFC.sqrt (reducedCov P S_Υ))).trace)

/-- Combined per-step noise and empirical-quantization floor in Theorem 3.6 and Proposition 3.9:
`(M² / λ_min) * W_2(noise) + √(λ_max * r) + (1 + M² / λ_min) * C * diam(X) * N^{-1/s}`. -/
abbrev w2NoiseAndEmpFloor {n r m : ℕ}
    (P : Matrix (Fin n) (Fin r) ℝ) (S_Υ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (S_E : Matrix (Fin m) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (M γ C s : ℝ) (N : ℕ) : ℝ :=
  (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * buresNoiseMismatch P S_Υ B S_E γ +
    Real.sqrt (lambdaMax (reducedCov P S_Υ) * (r : ℝ)) +
    (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X * (N : ℝ) ^ (-(1 / s))

/-- Expected `W_2` distance between the `k`-th PnP-FBS iterate initialized from empirical samples
`X_0 ~ μ_N` and the target prior `μ`. -/
abbrev expectedEmpPnPW2Error {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
      (TauCeti.wassersteinEDist 2
        (pnpLaw P S_tilde A B S_E γ
          (TauCeti.Probability.empiricalMeasureOfFintype xs :
            Measure (EuclideanSpace ℝ (Fin n)))
          μ xs k) μ).toReal
    ∂(Measure.pi fun _ : Fin N ↦ μ)

/-- Geometric-plus-floor `W_2` recovery bound for empirical initialization `X_0 ~ μ^N`:
`0 ≤ q < 1` and `𝔼[W_2(μ_k, μ)] ≤ q^k √(∫ ‖x - y‖² d(μ × μ)) + ((1 - q^k)/(1 - q)) * floor`. -/
abbrev empPnPW2RecoveryBound {n r m : ℕ}
    (P : Matrix (Fin n) (Fin r) ℝ) (S_Υ : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ q : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (floor : ℝ → ℕ → ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ),
    expectedEmpPnPW2Error (N := N) P (reducedCov P S_Υ) A B S_E γ μ k ≤
      q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)) +
        ((1 - q ^ k) / (1 - q)) * floor C N

/-! ### 1. Theorem 3.6 (`thm:Wrecovbndpnpfbs`) — Expected `W_2` Recovery Guarantees -/

section Theorem3_6

/-- **Theorem 3.6 (singular-value uniformization, empirical init `X_0 ~ μ^N`)**
(`thm:Wrecovbndpnpfbs`, Errata E1 Repair (a) & E2): under standing assumptions (A-2)–(A-5),
uniform restricted injectivity, `4 ≤ d_M(μ) < s`, and step size `γ = λ_max(BA)⁻¹`, the expected
Wasserstein-2 error satisfies the geometric-plus-noise-plus-`N^{-1/s}` recovery bound
with `q ∈ [0, 1)`. -/
theorem thm_Wrecovbndpnpfbs_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ
      (fun C N ↦ w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N) := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    singVal_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

/-- **Theorem 3.6 (Rayleigh uniformization, empirical init `X_0 ~ μ^N`)**
(`thm:Wrecovbndpnpfbs`, Errata E1 Repair (b) & E2): uses step size
`γ = (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹` and the uniform Rayleigh
condition number. -/
theorem thm_Wrecovbndpnpfbs_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ
      (fun C N ↦ w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N) := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

/-- **Theorem 3.6 (singular-value uniformization, fixed initial law `ν₀`)**
for any `ν₀` supported in `conv(supp(μ))`. -/
theorem thm_Wrecovbndpnpfbs_fixed_init_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ),
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
          ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    singVal_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_fixed_rate_core hX hNoise hV hν₀_supp
    hdim_lo hdim_hi hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

/-- **Theorem 3.6 (Rayleigh uniformization, fixed initial law `ν₀`)**
for any `ν₀` supported in `conv(supp(μ))`. -/
theorem thm_Wrecovbndpnpfbs_fixed_init_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ),
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
          ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_fixed_rate_core hX hNoise hV hν₀_supp
    hdim_lo hdim_hi hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

end Theorem3_6

/-! ### 2. Remark 3.7 (Matched Noise Covariance) -/

section Remark3_7

private lemma sqrt_trace_matched_le {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hNoise : NoiseCovModel P S_Υ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) (hmatch : S_Υ = γ ^ 2 • (B * S_E * Bᵀ)) :
    (TauCeti.wassersteinEDist 2
        ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
        (noiseMeasure P (reducedCov P S_Υ))).toReal = 0 ∧
      Real.sqrt (Matrix.trace (reducedCov P S_Υ)) ≤
        γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ *
          Real.sqrt (lambdaMax S_E * (r : ℝ)) := by
  obtain ⟨_, hW0, htr⟩ := bures_noise_zero_of_matched_cov hNoise hB hSE hmatch
  refine ⟨by rw [hW0]; simp, ?_⟩
  have hnorm_nn : 0 ≤ ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ := norm_nonneg _
  have hsq : Real.sqrt (Matrix.trace (reducedCov P S_Υ)) ≤
      Real.sqrt ((γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖) ^ 2 *
        (lambdaMax S_E * (r : ℝ))) := by
    refine Real.sqrt_le_sqrt (htr.trans_eq (by ring))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have htr_le0 : Matrix.trace (reducedCov P S_Υ) ≤ 0 := by
      have hlam0 : lambdaMax S_E = 0 := by
        rw [lambdaMax_def]
        have hempty : {⟪S_E.toEuclideanLin u, u⟫ |
            (u : EuclideanSpace ℝ (Fin 0)) (_ : ‖u‖ = 1)} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro u hu; rw [Subsingleton.elim u 0, norm_zero] at hu; norm_num at hu
        rw [hempty, Real.sSup_empty]
      simpa [hlam0] using htr
    have htr0 : Matrix.trace (reducedCov P S_Υ) = 0 := by
      have hnn := ((noiseCovModel_iff P S_Υ).mp hNoise).2.2.2.2.posSemidef.trace_nonneg
      linarith
    rw [htr0, Real.sqrt_zero]
    positivity
  · have hSE_nn : 0 ≤ lambdaMax S_E * (r : ℝ) :=
      mul_nonneg (le_trans (lambdaMin_nonneg hSE.posSemidef hm)
        (lambdaMin_le_lambdaMax hSE.posSemidef hm)) (Nat.cast_nonneg r)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hγ hnorm_nn)] at hsq
    exact hsq

/-- **Remark 3.7 (matched noise covariance, singular-value uniformization)** (`main.tex:494-497`):
when `S_Υ = γ^2 B S_E Bᵀ`, the Bures–Wasserstein noise mismatch vanishes and the denoising floor
becomes `γ * ‖B‖ * √(λ_max(S_E) * r)`. -/
theorem thm_Wrecovbndpnpfbs_matched_cov_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hmatch : S_Υ = ((lambdaMax (B * A))⁻¹) ^ 2 • (B * S_E * Bᵀ))
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ (fun C N ↦
      γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ *
          Real.sqrt (lambdaMax S_E * (r : ℝ)) +
        (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X * (N : ℝ) ^ (-(1 / s))) := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    singVal_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨hW0, htr⟩ := sqrt_trace_matched_le hNoise hB hSE hγ hmatch
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  refine ⟨hq0, hq1, C, hC, fun N _ k ↦ ?_⟩
  have hrate := hcore N k
  rw [hW0, mul_zero, zero_add] at hrate
  have hc_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)) ^ k) /
      (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
        Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  exact hrate.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (add_le_add htr (le_refl _)) hc_nn))

/-- **Remark 3.7 (matched noise covariance, Rayleigh uniformization)** (`main.tex:494-497`). -/
theorem thm_Wrecovbndpnpfbs_matched_cov_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hmatch : S_Υ = ((unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹) ^ 2 •
      (B * S_E * Bᵀ))
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ (fun C N ↦
      γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ *
          Real.sqrt (lambdaMax S_E * (r : ℝ)) +
        (1 + M ^ 2 / lambdaMin (reducedCov P S_Υ)) * C * Metric.diam X * (N : ℝ) ^ (-(1 / s))) := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨hW0, htr⟩ := sqrt_trace_matched_le hNoise hB hSE hγ hmatch
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  refine ⟨hq0, hq1, C, hC, fun N _ k ↦ ?_⟩
  have hrate := hcore N k
  rw [hW0, mul_zero, zero_add] at hrate
  have hc_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)) ^ k) /
      (1 - (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
        Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_pos.mpr hq1).le
  exact hrate.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (add_le_add htr (le_refl _)) hc_nn))

end Remark3_7

/-! ### 3. Appendix A General-Uniformization Theorem 3.6 Variants -/

section AppendixATheorem

/-- **Theorem 3.6 (Appendix A general uniformization, singular-value version)**: replaces
`assum:restinj_unif` with pointwise restricted injectivity on `supp(μ)` and the core outer limit
inclusion (`app:general_uniformization`). -/
theorem thm_Wrecovbndpnpfbs_general_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_inj : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (h_core : ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, xseq k ∈ μ.support) →
      coreOuterLimit (fun k ↦ convexTangentCone (convexHull ℝ μ.support) (xseq k)) ⊆
        ⋃ x ∈ μ.support, convexTangentCone (convexHull ℝ μ.support) x)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ
      (fun C N ↦ w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N) := by
  have hS_nt : μ.support.Nontrivial := support_nontrivial_of_measureMinkowskiDim_pos
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hdim_lo)
  have hpos := app_general_uniformization_singVal hX.isCompact_support hS_nt h_inj h_core
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    unif_singVal_contraction_setup hX hNoise hBA hS_nt hpos hcond
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

/-- **Theorem 3.6 (Appendix A general uniformization, Rayleigh-quotient version)**. -/
theorem thm_Wrecovbndpnpfbs_general_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_inj : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (h_core : ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, xseq k ∈ μ.support) →
      coreOuterLimit (fun k ↦ convexTangentCone (convexHull ℝ μ.support) (xseq k)) ⊆
        ⋃ x ∈ μ.support, convexTangentCone (convexHull ℝ μ.support) x)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin (reducedCov P S_Υ)) *
      Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    empPnPW2RecoveryBound P S_Υ A B S_E γ q μ
      (fun C N ↦ w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N) := by
  have hS_nt : μ.support.Nontrivial := support_nontrivial_of_measureMinkowskiDim_pos
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hdim_lo)
  have hpos := app_general_uniformization_rayleigh hBA hX.isCompact_support hS_nt h_inj h_core
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    unif_rayleigh_contraction_setup hX hNoise hBA hS_nt hpos hcond
  obtain ⟨C, hC, hcore⟩ := thm_Wrecovbndpnpfbs_empM_rate_core hX hNoise hV hdim_lo hdim_hi
    hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ k ↦ bures_floor_bound hNoise hB hSE hγ hq0 hq1 (hcore N k)⟩

end AppendixATheorem

/-! ### 4. Proposition 3.9 (`prop:high_prob_Wasserstein`) — High-Probability Bounds -/

section Proposition3_9

/-- **Proposition 3.9 (singular-value uniformization, empirical init `X_0 ~ μ^N`)**
(`prop:high_prob_Wasserstein`, Errata E1 Repair (a) & E2): under `2 ≤ d_M(μ)` and `2 d_M(μ) < s`,
the `W_2` recovery bound holds simultaneously for all `k` with probability at least
`1 - exp(-2 N^{1 - 4/s})`. -/
theorem prop_high_prob_Wasserstein_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            let emp := (TauCeti.Probability.empiricalMeasureOfFintype xs :
              Measure (EuclideanSpace ℝ (Fin n)))
            (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ emp μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(emp.prod μ)) +
                ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N} := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    singVal_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := prop_high_prob_empM_core hX hNoise hV hB hSE hdim_lo hdim_hi
    hγ hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ ↦ hcore N⟩

/-- **Proposition 3.9 (Rayleigh uniformization, empirical init `X_0 ~ μ^N`)**
(`prop:high_prob_Wasserstein`, Errata E1 Repair (b) & E2). -/
theorem prop_high_prob_Wasserstein_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            let emp := (TauCeti.Probability.empiricalMeasureOfFintype xs :
              Measure (EuclideanSpace ℝ (Fin n)))
            (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ emp μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(emp.prod μ)) +
                ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N} := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := prop_high_prob_empM_core hX hNoise hV hB hSE hdim_lo hdim_hi
    hγ hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ ↦ hcore N⟩

/-- **Proposition 3.9 (singular-value uniformization, fixed initial law `ν₀`)**
for any `ν₀` supported in `conv(supp(μ))`. -/
theorem prop_high_prob_Wasserstein_fixed_init_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNum (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNum (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
                ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N} := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    singVal_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := prop_high_prob_fixed_core hX hNoise hV hB hSE hν₀_supp hdim_lo hdim_hi
    hγ hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ ↦ hcore N⟩

/-- **Proposition 3.9 (Rayleigh uniformization, fixed initial law `ν₀`)**
for any `ν₀` supported in `conv(supp(μ))`. -/
theorem prop_high_prob_Wasserstein_fixed_init_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S_E : Matrix (Fin m) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    (hV : SupportedInV P μ) (hB : RangeBInV P B) (hSE : S_E.PosDef) (hBA : (B * A).PosSemidef)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0)
    (h_ri : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      unifCondNumRE (B * A) μ.support <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : (2 : ℝ≥0∞) * MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    let S_tilde := reducedCov P S_Υ
    let γ := (unifCondNumRE (B * A) μ.support * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (unifCondNumRE (B * A) μ.support)⁻¹ ^ 2)
    0 ≤ q ∧ q < 1 ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      1 - Real.exp (-2 * (N : ℝ) ^ (1 - 4 / s)) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal ≤
              q ^ k * Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ν₀.prod μ)) +
                ((1 - q ^ k) / (1 - q)) * w2NoiseAndEmpFloor P S_Υ B S_E X M γ C s N} := by
  obtain ⟨hγ, _, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_of_ri hX hNoise hBA h_ri h_inj hcond (by norm_num) hdim_lo
  obtain ⟨C, hC, hcore⟩ := prop_high_prob_fixed_core hX hNoise hV hB hSE hν₀_supp hdim_lo hdim_hi
    hγ hcontract hq0 hq1
  exact ⟨hq0, hq1, C, hC, fun N _ ↦ hcore N⟩

end Proposition3_9

end

end Papers.arxiv_2607_29525

end
