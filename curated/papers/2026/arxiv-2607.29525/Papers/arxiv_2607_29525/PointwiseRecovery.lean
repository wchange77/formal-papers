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

public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.MMSEProperties

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Pointwise Recovery Guarantees for PnP-FBS with the Empirical MMSE Denoiser

This module formalizes Section 3.1 and Section 5.1 of Wolf, Fadili, Guo, and He
(arXiv:2607.29525):

1. **Lemma 3.1 (`lem:fixpnpfbs`)**:
   - `fixedPoints_pnpStep_subset_convexHull` and `fixedPoints_pnpStep_nonempty_and_compact`:
     existence and compactness of the fixed-point set of `T_{μ_X^N, γ}(·; y)` via Brouwer's fixed
     point theorem on `conv(supp(μ))`.
2. **Lemma 5.1 (`lem:bound_MMSE_denoising_error`)**:
   - `exists_eps_mmseDenoiser_empirical_error_le`: empirical MMSE denoising error bound in terms of
     `dist(x, D_N^X)` and an exponentially decaying tail term.
3. **Conical Contraction Lemmas (sharp repairs of lines 1120–1123)** and **Geometric Recurrence**:
   - `conicalMinSingVal_pos_of_restricted_injectivity` and
     `conicalMinRayleigh_pos_of_restricted_injectivity`.
   - `norm_sub_gamma_mul_le_of_conicalMinSingVal` (Repair (a): exact conical singular value with
     `γ = λ_max(B A)⁻¹`).
   - `norm_sub_gamma_mul_le_of_conicalMinRayleigh` (Repair (b): conical Rayleigh quotient with
     `γ = (κ_RE(B A) λ_max(B A))⁻¹`).
   - `geometric_iter_bound`.
4. **Theorem 3.2 Part 1 (`thm:pointwiserecovbndpnpfbs`, `eq:pointwise_recovery_1`, sharp `q^k`)**:
   - `pointwise_recovery_deterministic_singVal` and `pointwise_recovery_deterministic_rayleigh`.
5. **Pisier's Covering Number Lemma, Repaired Lemma 5.3 (`lem:bnddistxD_N`), and Repaired
   Theorem 3.2 Part 2 (`eq:pointwise_recovery_2`)**:
   - `exists_net_card_le_pisier`: volume-packing covering number bound `(1 + 2 M / δ)^r`.
   - `max_dist_empirical_high_prob`: high-probability uniform sample-distance bound under density
     lower bound and local volume regularity (Ahlfors condition).
   - `pointwise_recovery_high_prob_singVal` and `pointwise_recovery_high_prob_rayleigh`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

/-! ### Private Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis _,
    LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma supportsInCompact_empirical {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ i, xs i ∈ X) :
    SupportsInCompact X M
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨hXcomp, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine (supportsInCompact_iff X M _).mpr ⟨hXcomp, hMpos, hXbound, ?_⟩
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hXcomp.isClosed.measurableSet.compl]
  have hsum : (∑ i : Fin N, Xᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) (xs i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (not_not.mpr (hxs i)) _
  rw [hsum, mul_zero]

private lemma support_empirical_subset_support {n N : ℕ} [NeZero N]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ i, xs i ∈ μ.support) :
    (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))).support
      ⊆ μ.support := by
  intro z hz
  by_contra hz'
  have hcompl_zero :
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
        μ.supportᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      Measure.isClosed_support.measurableSet.compl]
    have hsum : (∑ i : Fin N,
        μ.supportᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) (xs i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (not_not.mpr (hxs i)) _
    rw [hsum, mul_zero]
  exact (Measure.notMem_support_iff_exists.mpr
    ⟨μ.supportᶜ, Measure.isClosed_support.isOpen_compl.mem_nhds hz', hcompl_zero⟩) hz

private lemma norm_le_of_mem_convexHull_support {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ μ.support) :
    ‖x‖ ≤ M := by
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hsub : μ.support ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hXbound z (hX.support_subset hz)
  simpa [Metric.mem_closedBall, dist_zero_right] using
    convexHull_min hsub (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) M) hx

private lemma isClosed_convexTangentCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed (convexTangentCone C x) := by
  rw [convexTangentCone_def]; exact isClosed_closure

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

private lemma pos_dim_of_sphere_nonempty {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : (K ∩ Metric.sphere 0 1).Nonempty) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  rcases hne with ⟨z, _, hz⟩
  rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim z 0, norm_zero] at hz
  norm_num at hz

private lemma contraction_factor_lt_one {M lam_min κ : ℝ} (hM : 0 < M) (hlam : 0 < lam_min)
    (hκ : 1 ≤ κ)
    (hcond : M ^ 2 / lam_min ≤ 1 ∨ κ < (1 - lam_min ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    0 ≤ (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2) ∧
      (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := by
  have hLD_pos : 0 < M ^ 2 / lam_min := div_pos (sq_pos_of_pos hM) hlam
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκinv_sq_pos : 0 < κ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hκ_pos)
  refine ⟨mul_nonneg (le_of_lt hLD_pos) (Real.sqrt_nonneg _), ?_⟩
  by_cases hL : M ^ 2 / lam_min ≤ 1
  · have hsqrt_lt : Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
    calc (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2)
        ≤ 1 * Real.sqrt (1 - κ⁻¹ ^ 2) := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)
      _ < 1 := by simpa using hsqrt_lt
  · push Not at hL
    have hκ_lt : κ < (1 - lam_min ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)) :=
      hcond.resolve_left (not_le.mpr hL)
    have hLD_inv_lt : (M ^ 2 / lam_min)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
    have hLD_inv_pos : 0 < (M ^ 2 / lam_min)⁻¹ := inv_pos.mpr hLD_pos
    have hratio_eq : lam_min ^ 2 / M ^ 4 = ((M ^ 2 / lam_min)⁻¹) ^ 2 := by
      field_simp [ne_of_gt hM, ne_of_gt hlam]
    set α : ℝ := 1 - lam_min ^ 2 / M ^ 4
    have hα_eq : α = 1 - ((M ^ 2 / lam_min)⁻¹) ^ 2 := by dsimp only [α]; rw [hratio_eq]
    have hα_pos : 0 < α := by rw [hα_eq]; nlinarith
    rw [Real.rpow_neg (le_of_lt hα_pos), ← Real.sqrt_eq_rpow] at hκ_lt
    have hκ_sq : κ ^ 2 < α⁻¹ := by
      have h1 : κ ^ 2 < ((Real.sqrt α)⁻¹) ^ 2 :=
        sq_lt_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)]) hκ_lt
      rwa [inv_pow, Real.sq_sqrt (le_of_lt hα_pos)] at h1
    have hα_lt_inv : α < κ⁻¹ ^ 2 := by
      rw [inv_pow, lt_inv_comm₀ hα_pos (sq_pos_of_pos hκ_pos)]; exact hκ_sq
    have hsqrt_lt : Real.sqrt (1 - κ⁻¹ ^ 2) < (M ^ 2 / lam_min)⁻¹ := by
      rw [Real.sqrt_lt' hLD_inv_pos]; linarith
    calc (M ^ 2 / lam_min) * Real.sqrt (1 - κ⁻¹ ^ 2)
        < (M ^ 2 / lam_min) * (M ^ 2 / lam_min)⁻¹ := mul_lt_mul_of_pos_left hsqrt_lt hLD_pos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hLD_pos)

private lemma matrix_norm_apply_le {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (e : EuclideanSpace ℝ (Fin m)) :
    ‖B.toEuclideanLin e‖ ≤ ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ :=
  (LinearMap.toContinuousLinearMap B.toEuclideanLin).le_opNorm e

end Helpers

/-! ### 1. Lemma 3.1 (`lem:fixpnpfbs`): Existence and Compactness of Fixed Points -/

section Lemma3_1

/-- Every fixed point of the empirical PnP-FBS operator `T_{μ_N, γ}(·; y)` lies in
`conv(supp(μ))`. -/
theorem fixedPoints_pnpStep_subset_convexHull {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ i, xs i ∈ μ.support)
    (γ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Function.fixedPoints
      (pnpStep
        (mmseDenoiser P (reducedCov P S_Υ)
          (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))))
        A B γ y) ⊆ convexHull ℝ μ.support := by
  obtain ⟨_, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have hXN := supportsInCompact_empirical hX (fun i ↦ hX.support_subset (hxs i))
  have hsupp := support_empirical_subset_support hxs
  intro z hz
  rw [Function.mem_fixedPoints_iff] at hz
  rw [← hz, pnpStep_apply]
  exact convexHull_mono hsupp (mmseDenoiser_mem_convexHull_support P hS hXN _)

/-- Lemma 3.1 (`lem:fixpnpfbs`): the set of fixed points of the empirical PnP-FBS operator
`T_{μ_N, γ}(·; y)` is nonempty and compact. -/
theorem fixedPoints_pnpStep_nonempty_and_compact {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ i, xs i ∈ μ.support)
    (γ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    let T := pnpStep
      (mmseDenoiser P (reducedCov P S_Υ)
        (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n))))
      A B γ y
    (Function.fixedPoints T).Nonempty ∧ IsCompact (Function.fixedPoints T) := by
  obtain ⟨_, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  set μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
  set S_tilde := reducedCov P S_Υ
  set T := pnpStep (mmseDenoiser P S_tilde μ_N) A B γ y
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ μ.support
  have hXN : SupportsInCompact X M μ_N :=
    supportsInCompact_empirical hX (fun i ↦ hX.support_subset (hxs i))
  have hsupp : μ_N.support ⊆ μ.support := support_empirical_subset_support hxs
  have hD_cont : Continuous (mmseDenoiser P S_tilde μ_N) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasFDerivAt_mmseDenoiser (P := P) hS hXN z).continuousAt
  have hT_cont : Continuous T := by
    have hTeq : T = fun z ↦
        mmseDenoiser P S_tilde μ_N (z + γ • B.toEuclideanLin (y - A.toEuclideanLin z)) := by
      funext z; exact pnpStep_apply _ A B γ y z
    rw [hTeq]
    refine hD_cont.comp (continuous_id.add ((continuous_const_smul γ).comp ?_))
    exact (LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_const.sub (LinearMap.continuous_of_finiteDimensional _))
  have hT_mem : ∀ z, T z ∈ K := fun z ↦ by
    rw [show T z = mmseDenoiser P S_tilde μ_N _ from pnpStep_apply _ A B γ y z]
    exact convexHull_mono hsupp (mmseDenoiser_mem_convexHull_support P hS hXN _)
  have hK_comp : IsCompact K := hX.isCompact_convexHull_support
  have hK_ne : K.Nonempty :=
    ⟨xs ⟨0, NeZero.pos N⟩, subset_convexHull ℝ μ.support (hxs ⟨0, NeZero.pos N⟩)⟩
  let f : C(K, K) :=
    ⟨fun z ↦ ⟨T z.1, hT_mem z.1⟩, (hT_cont.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨z0, hz0⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex hK_comp (convex_convexHull ℝ μ.support) hK_ne f
  refine ⟨⟨z0.1, by rw [Function.mem_fixedPoints_iff]; exact congrArg Subtype.val hz0⟩, ?_⟩
  exact hK_comp.of_isClosed_subset (isClosed_eq hT_cont continuous_id)
    (fixedPoints_pnpStep_subset_convexHull hX hNoise hxs γ y)

end Lemma3_1

/-! ### 2. Lemma 5.1 (`lem:bound_MMSE_denoising_error`): Empirical MMSE Denoising Error -/

section Lemma5_1

/-- Lemma 5.1 (`lem:bound_MMSE_denoising_error`):
empirical MMSE denoising error bound for `x ∈ V` with `‖x‖ ≤ M` and sample points
`xs i ∈ V` with `‖xs i‖ ≤ M`. -/
theorem exists_eps_mmseDenoiser_empirical_error_le {n r N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) (hr : 0 < r)
    {M : ℝ} {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs_norm : ∀ i, ‖xs i‖ ≤ M) (hxs_V : ∀ i, xs i ∈ subspaceV P)
    {x : EuclideanSpace ℝ (Fin n)} (hx_norm : ‖x‖ ≤ M) (hx_V : x ∈ subspaceV P) :
    ∃ ε > 0,
      ‖mmseDenoiser P S_tilde
          (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
          x - x‖ ≤
        Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) +
          2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) := by
  classical
  set U := precisionOp P S_tilde
  have hM0 : 0 ≤ M := le_trans (norm_nonneg x) hx_norm
  have hlam_min_pos : 0 < lambdaMin S_tilde := lambdaMin_pos hS hr
  have hlam_max_pos : 0 < lambdaMax S_tilde :=
    lt_of_lt_of_le hlam_min_pos (lambdaMin_le_lambdaMax hS.posSemidef hr)
  let a : Fin N → ℝ := fun i ↦ weightedInner U (x - xs i) (x - xs i)
  set d_star : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  set Ix : Finset (Fin N) := Finset.univ.filter (fun i ↦ a i = d_star)
  have hIx_ne : Ix.Nonempty := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0.symm⟩⟩
  have hIx_card_pos : (0 : ℝ) < Ix.card := Nat.cast_pos.mpr hIx_ne.card_pos
  have ha_ge : ∀ i : Fin N, d_star ≤ a i := fun i ↦ Finset.inf'_le a (Finset.mem_univ i)
  let w : Fin N → ℝ := fun i ↦ Real.exp (-(a i - d_star) / 2)
  have hw_pos : ∀ i : Fin N, 0 < w i := fun i ↦ Real.exp_pos _
  have hw_Ix : ∀ i ∈ Ix, w i = 1 := fun i hi ↦ by simp [w, (Finset.mem_filter.mp hi).2]
  have hker_eq : ∀ i : Fin N,
      gaussianKernel P S_tilde (x - xs i) = Real.exp (-d_star / 2) * w i := fun i ↦ by
    rw [gaussianKernel_apply]
    change Real.exp (-a i / 2) = Real.exp (-d_star / 2) * Real.exp (-(a i - d_star) / 2)
    rw [← Real.exp_add]; congr 1; ring
  have hsum_w_pos : 0 < ∑ i : Fin N, w i :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hsum_w_ge : (Ix.card : ℝ) ≤ ∑ i : Fin N, w i := by
    calc (Ix.card : ℝ) = ∑ i ∈ Ix, w i := by
            rw [Finset.sum_congr rfl hw_Ix, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ, w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ix)
            (fun i _ _ ↦ le_of_lt (hw_pos i))
  have hdiff_eq :
      mmseDenoiser P S_tilde
          (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
          x - x =
        (∑ i : Fin N, w i)⁻¹ • ∑ i : Fin N, w i • (xs i - x) := by
    rw [mmseDenoiser_empirical]
    have hfactor_den : ∑ i : Fin N, gaussianKernel P S_tilde (x - xs i) =
        Real.exp (-d_star / 2) * ∑ i : Fin N, w i := by simp_rw [hker_eq, ← Finset.mul_sum]
    have hfactor_num : ∑ i : Fin N, gaussianKernel P S_tilde (x - xs i) • xs i =
        Real.exp (-d_star / 2) • ∑ i : Fin N, w i • xs i := by
      simp_rw [hker_eq, mul_smul, ← Finset.smul_sum]
    rw [hfactor_den, hfactor_num, smul_smul,
      show (Real.exp (-d_star / 2) * ∑ i : Fin N, w i)⁻¹ * Real.exp (-d_star / 2) =
          (∑ i : Fin N, w i)⁻¹ by field_simp [ne_of_gt (Real.exp_pos _)]]
    have hx_rew : x = (∑ i : Fin N, w i)⁻¹ • ∑ i : Fin N, w i • x := by
      rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hsum_w_pos), one_smul]
    conv_lhs => rw [hx_rew]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (xs i) x).symm
  have hnorm_le_split :
      ‖mmseDenoiser P S_tilde
          (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
          x - x‖ ≤
        (Ix.card : ℝ)⁻¹ * ∑ i ∈ Ix, ‖x - xs i‖ +
          (Ix.card : ℝ)⁻¹ * ∑ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsum_w_pos))]
    have htri : ‖∑ i : Fin N, w i • (xs i - x)‖ ≤ ∑ i : Fin N, w i * ‖x - xs i‖ :=
      le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt (hw_pos i)), norm_sub_rev]))
    have hsplit : ∑ i : Fin N, w i * ‖x - xs i‖ =
        (∑ i ∈ Ix, ‖x - xs i‖) + ∑ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Ix), add_comm]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_Ix i hi, one_mul]
    calc (∑ i : Fin N, w i)⁻¹ * ‖∑ i : Fin N, w i • (xs i - x)‖
        ≤ (∑ i : Fin N, w i)⁻¹ * ∑ i : Fin N, w i * ‖x - xs i‖ :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hsum_w_pos))
      _ ≤ (Ix.card : ℝ)⁻¹ * ∑ i : Fin N, w i * ‖x - xs i‖ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hIx_card_pos hsum_w_ge)
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hw_pos i)) (norm_nonneg _))
      _ = (Ix.card : ℝ)⁻¹ * ∑ i ∈ Ix, ‖x - xs i‖ +
            (Ix.card : ℝ)⁻¹ * ∑ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖ := by
          rw [hsplit, mul_add]
  have hfirst_term : (Ix.card : ℝ)⁻¹ * ∑ i ∈ Ix, ‖x - xs i‖ ≤
      Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) := by
    obtain ⟨iE, _, hiE⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin N ↦ ‖x - xs j‖)
    have hdist_eq : ‖x - xs iE‖ = Metric.infDist x (Set.range xs) := by
      refine le_antisymm ?_ (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨iE, rfl⟩)
      rw [Metric.le_infDist ⟨xs ⟨0, NeZero.pos N⟩, Set.mem_range_self _⟩]
      rintro _ ⟨j, rfl⟩
      rw [dist_eq_norm, ← hiE]
      exact Finset.inf'_le (fun k : Fin N ↦ ‖x - xs k‖) (Finset.mem_univ j)
    have hbound_i : ∀ i ∈ Ix, ‖x - xs i‖ ≤
        Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) := by
      intro i hi
      have hlow := (precisionOp_quadratic_bounds hP hS hr (Submodule.sub_mem _ hx_V (hxs_V i))).1
      have hhigh := (precisionOp_quadratic_bounds hP hS hr (Submodule.sub_mem _ hx_V (hxs_V iE))).2
      have hai_le : ⟪U.toEuclideanLin (x - xs i), x - xs i⟫ ≤
          ⟪U.toEuclideanLin (x - xs iE), x - xs iE⟫ := by
        have h : a i ≤ a iE := by rw [(Finset.mem_filter.mp hi).2]; exact ha_ge iE
        simpa only [a, weightedInner_apply, real_inner_comm] using h
      have hsq_le : ‖x - xs i‖ ^ 2 ≤ (lambdaMax S_tilde / lambdaMin S_tilde) * ‖x - xs iE‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (le_trans hlow (le_trans hai_le hhigh))
          (le_of_lt hlam_max_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam_max_pos), one_mul, ← mul_assoc,
          ← div_eq_mul_inv] at h1
      rw [← hdist_eq, ← Real.sqrt_sq (norm_nonneg (x - xs i)),
        ← Real.sqrt_sq (norm_nonneg (x - xs iE)),
        ← Real.sqrt_mul (div_nonneg (le_of_lt hlam_max_pos) (le_of_lt hlam_min_pos))]
      exact Real.sqrt_le_sqrt hsq_le
    calc (Ix.card : ℝ)⁻¹ * ∑ i ∈ Ix, ‖x - xs i‖
        ≤ (Ix.card : ℝ)⁻¹ * ∑ _i ∈ Ix,
            (Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
              Metric.infDist x (Set.range xs)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound_i)
            (inv_nonneg.mpr (le_of_lt hIx_card_pos))
      _ = Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hIx_card_pos), one_mul]
  by_cases hrem : (Finset.univ \ Ix).Nonempty
  · set δ : ℝ := (Finset.univ \ Ix).inf' hrem (fun i ↦ a i - d_star)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hrem).mpr fun i hi ↦
      sub_pos.mpr (lt_of_le_of_ne (ha_ge i) (fun heq ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩)))
    refine ⟨lambdaMax S_tilde * δ, mul_pos hlam_max_pos hδ_pos, ?_⟩
    rw [show -(lambdaMax S_tilde * δ) / (2 * lambdaMax S_tilde) = -δ / 2 by
      field_simp [ne_of_gt hlam_max_pos]]
    have hterm : ∀ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖ ≤ 2 * M * Real.exp (-δ / 2) := by
      intro i hi
      have hδ_le : δ ≤ a i - d_star := Finset.inf'_le (fun j ↦ a j - d_star) hi
      have hnorm_le : ‖x - xs i‖ ≤ 2 * M := by linarith [norm_sub_le x (xs i), hxs_norm i]
      calc w i * ‖x - xs i‖
          ≤ Real.exp (-δ / 2) * (2 * M) := mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hnorm_le
              (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = 2 * M * Real.exp (-δ / 2) := mul_comm _ _
    have hcard_sdiff : ((Finset.univ \ Ix).card : ℝ) / (Ix.card : ℝ) ≤ (N : ℝ) - 1 := by
      have hcs : (Finset.univ \ Ix).card = N - Ix.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      have hleN : Ix.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ Ix)
      have hge1 : (1 : ℝ) ≤ Ix.card := by exact_mod_cast hIx_ne.card_pos
      rw [hcs, Nat.cast_sub hleN, sub_div, div_self (ne_of_gt hIx_card_pos)]
      linarith [div_le_self (Nat.cast_nonneg N) hge1]
    have hsecond : (Ix.card : ℝ)⁻¹ * ∑ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖ ≤
        2 * M * ((N : ℝ) - 1) * Real.exp (-δ / 2) := by
      calc (Ix.card : ℝ)⁻¹ * ∑ i ∈ Finset.univ \ Ix, w i * ‖x - xs i‖
          ≤ (Ix.card : ℝ)⁻¹ * ∑ _i ∈ Finset.univ \ Ix, (2 * M * Real.exp (-δ / 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
              (inv_nonneg.mpr (le_of_lt hIx_card_pos))
        _ = ((Finset.univ \ Ix).card : ℝ) / (Ix.card : ℝ) * (2 * M * Real.exp (-δ / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((N : ℝ) - 1) * (2 * M * Real.exp (-δ / 2)) :=
            mul_le_mul_of_nonneg_right hcard_sdiff (by positivity)
        _ = 2 * M * ((N : ℝ) - 1) * Real.exp (-δ / 2) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hrem, Finset.sum_empty, mul_zero, add_zero] at hnorm_le_split
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
      linarith
    have htail_nonneg : 0 ≤ 2 * M * ((N : ℝ) - 1) * Real.exp (-1 / (2 * lambdaMax S_tilde)) :=
      mul_nonneg (mul_nonneg (by linarith) hN1) (le_of_lt (Real.exp_pos _))
    linarith

end Lemma5_1

/-! ### 3. Conical Contraction Lemmas (Repairs (a) & (b)) and Geometric Recurrence -/

section ConicalContraction

/-- Restricted injectivity on a closed cone `K` with `K ∩ S^{n-1} ≠ ∅` implies strict positivity
of `conicalMinSingVal M K` (and for PSD `M`, `conicalMinSingVal M K ≤ lambdaMax M` and
`1 ≤ conicalCondNum M K`). -/
theorem conicalMinSingVal_pos_of_restricted_injectivity {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hM : M.PosSemidef) (hK_closed : IsClosed K)
    (hK_ne : (K ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ K, M.toEuclideanLin z = 0 → z = 0) :
    0 < conicalMinSingVal M K ∧ conicalMinSingVal M K ≤ lambdaMax M ∧ 1 ≤ conicalCondNum M K := by
  have hn : 0 < n := pos_dim_of_sphere_nonempty hK_ne
  have hcomp : IsCompact (K ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left hK_closed
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ‖M.toEuclideanLin z‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hK_ne hcont.continuousOn
  have hmin_eq : conicalMinSingVal M K = ‖M.toEuclideanLin z0‖ := by
    rw [conicalMinSingVal_def]
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨z0, hz0_mem, rfl⟩)
      (le_csInf ⟨‖M.toEuclideanLin z0‖, z0, hz0_mem, rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩; exact hz0_min hw
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by
    have hs := hz0_mem.2
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hs
    norm_num at hs
  have hpos : 0 < conicalMinSingVal M K := by
    rw [hmin_eq, norm_pos_iff]; exact fun h0 ↦ hz0_ne (h_inj z0 hz0_mem.1 h0)
  have hle_max : conicalMinSingVal M K ≤ lambdaMax M := by
    rw [hmin_eq]
    have hnorm1 : ‖z0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz0_mem.2
    simpa [hnorm1] using norm_toEuclideanLin_le_lambdaMax_mul_norm hM hn z0
  exact ⟨hpos, hle_max, by rw [conicalCondNum_def, one_le_div hpos]; exact hle_max⟩

/-- Restricted injectivity on a closed cone `K` with `K ∩ S^{n-1} ≠ ∅` for PSD `M` implies strict
positivity of `conicalMinRayleigh M K`, `conicalMinRayleigh M K ≤ lambdaMax M`, and
`1 ≤ conicalCondNumRE M K`. -/
theorem conicalMinRayleigh_pos_of_restricted_injectivity {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hM : M.PosSemidef) (hK_closed : IsClosed K)
    (hK_ne : (K ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ K, M.toEuclideanLin z = 0 → z = 0) :
    0 < conicalMinRayleigh M K ∧ conicalMinRayleigh M K ≤ lambdaMax M ∧
      1 ≤ conicalCondNumRE M K := by
  have hn : 0 < n := pos_dim_of_sphere_nonempty hK_ne
  have hcomp : IsCompact (K ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left hK_closed
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪M.toEuclideanLin z, z⟫ :=
    (LinearMap.continuous_of_finiteDimensional _).inner continuous_id
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hK_ne hcont.continuousOn
  have hbdd : BddBelow {⟪M.toEuclideanLin z, z⟫ | z ∈ K ∩ Metric.sphere 0 1} := ⟨0, by
    rintro _ ⟨w, _, rfl⟩
    exact ((Matrix.isPositive_toEuclideanLin_iff (A := M)).mpr hM).re_inner_nonneg_left w⟩
  have hmin_eq : conicalMinRayleigh M K = ⟪M.toEuclideanLin z0, z0⟫ := by
    rw [conicalMinRayleigh_def]
    refine le_antisymm (csInf_le hbdd ⟨z0, hz0_mem, rfl⟩)
      (le_csInf ⟨⟪M.toEuclideanLin z0, z0⟫, z0, hz0_mem, rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩; exact hz0_min hw
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by
    have hs := hz0_mem.2
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hs
    norm_num at hs
  have hMz0_pos : 0 < ‖M.toEuclideanLin z0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hz0_ne (h_inj z0 hz0_mem.1 h0))
  have hsq_le := norm_toEuclideanLin_sq_le_lambdaMax_mul_inner hM hn z0
  have hpos : 0 < conicalMinRayleigh M K := by
    rw [hmin_eq]
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ ⟪M.toEuclideanLin z0, z0⟫ :=
      ((Matrix.isPositive_toEuclideanLin_iff (A := M)).mpr hM).re_inner_nonneg_left z0
    rw [le_antisymm hle hnn, mul_zero] at hsq_le
    linarith
  have hle_max : conicalMinRayleigh M K ≤ lambdaMax M := by
    rw [hmin_eq]
    have hnorm1 : ‖z0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz0_mem.2
    simpa [hnorm1] using inner_le_lambdaMax_mul_norm_sq hM hn z0
  exact ⟨hpos, hle_max, by rw [conicalCondNumRE_def, one_le_div hpos]; exact hle_max⟩

/-- Conical contraction lemma (Repair (a)):
for PSD `M` with `0 < conicalMinSingVal M K` and `0 < lambdaMax M`, the step size
`γ = (lambdaMax M)⁻¹` contracts every `z ∈ K` by `√(1 - κ(M; K)⁻²)`. -/
theorem norm_sub_gamma_mul_le_of_conicalMinSingVal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hM : M.PosSemidef)
    (hK_cone : ∀ t : ℝ, 0 < t → ∀ z ∈ K, t • z ∈ K)
    (hpos : 0 < conicalMinSingVal M K) (hmax : 0 < lambdaMax M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ K) :
    ‖z - (lambdaMax M)⁻¹ • M.toEuclideanLin z‖ ≤
      Real.sqrt (1 - (conicalCondNum M K)⁻¹ ^ 2) * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hn : 0 < n := by
    by_contra h; have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0; exact hz0 (Subsingleton.elim z 0)
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  have hu_mem : u ∈ K ∩ Metric.sphere 0 1 := by
    refine ⟨hK_cone ‖z‖⁻¹ (inv_pos.mpr hznorm_pos) z hz, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hznorm_pos)),
      inv_mul_cancel₀ (ne_of_gt hznorm_pos)]
  have hsing_le : conicalMinSingVal M K * ‖z‖ ≤ ‖M.toEuclideanLin z‖ := by
    have h1 : conicalMinSingVal M K ≤ ‖M.toEuclideanLin u‖ := by
      rw [conicalMinSingVal_def]
      exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu_mem, rfl⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hznorm_pos))] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hznorm_pos)
    rwa [mul_comm (‖z‖⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hznorm_pos), mul_one] at h2
  set γ : ℝ := (lambdaMax M)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hmax
  have hMz_sq : γ * ‖M.toEuclideanLin z‖ ^ 2 ≤ ⟪M.toEuclideanLin z, z⟫ := by
    have h1 := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_sq_le_lambdaMax_mul_inner hM hn z)
      (le_of_lt hγ_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hmax), one_mul] at h1
  have hsq : ‖z - γ • M.toEuclideanLin z‖ ^ 2 ≤ (1 - (conicalCondNum M K)⁻¹ ^ 2) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (M.toEuclideanLin z) z,
      norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos), mul_pow]
    have hmul : γ ^ 2 * ‖M.toEuclideanLin z‖ ^ 2 ≤ γ * ⟪M.toEuclideanLin z, z⟫ := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hMz_sq (le_of_lt hγ_pos)
    have hsing_sq : (conicalMinSingVal M K * ‖z‖) ^ 2 ≤ ‖M.toEuclideanLin z‖ ^ 2 :=
      sq_le_sq' (by nlinarith [norm_nonneg z, norm_nonneg (M.toEuclideanLin z)]) hsing_le
    have hstep2 := mul_le_mul_of_nonneg_left hsing_sq (sq_nonneg γ)
    have heq : ‖z‖ ^ 2 - γ ^ 2 * (conicalMinSingVal M K * ‖z‖) ^ 2 =
        (1 - (conicalCondNum M K)⁻¹ ^ 2) * ‖z‖ ^ 2 := by
      rw [conicalCondNum_def, inv_div]; simp only [γ]; field_simp [ne_of_gt hmax]
    linarith
  have hfactor_nonneg : 0 ≤ 1 - (conicalCondNum M K)⁻¹ ^ 2 := by
    by_contra hlt; push Not at hlt
    have := mul_neg_of_neg_of_pos hlt (sq_pos_of_pos hznorm_pos)
    linarith [sq_nonneg ‖z - γ • M.toEuclideanLin z‖]
  rw [← Real.sqrt_sq (norm_nonneg (z - γ • M.toEuclideanLin z)),
    ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hfactor_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Conical contraction lemma (Repair (b)):
for PSD `M` with `0 < conicalMinRayleigh M K` and `0 < lambdaMax M`, the step size
`γ = (conicalCondNumRE M K * lambdaMax M)⁻¹` contracts every `z ∈ K` by
`√(1 - κ_RE(M; K)⁻²)`. -/
theorem norm_sub_gamma_mul_le_of_conicalMinRayleigh {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hM : M.PosSemidef)
    (hK_cone : ∀ t : ℝ, 0 < t → ∀ z ∈ K, t • z ∈ K)
    (hpos : 0 < conicalMinRayleigh M K) (hmax : 0 < lambdaMax M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ K) :
    ‖z - (conicalCondNumRE M K * lambdaMax M)⁻¹ • M.toEuclideanLin z‖ ≤
      Real.sqrt (1 - (conicalCondNumRE M K)⁻¹ ^ 2) * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hn : 0 < n := by
    by_contra h; have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0; exact hz0 (Subsingleton.elim z 0)
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  have hu_mem : u ∈ K ∩ Metric.sphere 0 1 := by
    refine ⟨hK_cone ‖z‖⁻¹ (inv_pos.mpr hznorm_pos) z hz, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hznorm_pos)),
      inv_mul_cancel₀ (ne_of_gt hznorm_pos)]
  have hray_le : conicalMinRayleigh M K * ‖z‖ ^ 2 ≤ ⟪M.toEuclideanLin z, z⟫ := by
    have hbdd : BddBelow {⟪M.toEuclideanLin w, w⟫ | w ∈ K ∩ Metric.sphere 0 1} := ⟨0, by
      rintro _ ⟨w, _, rfl⟩
      exact ((Matrix.isPositive_toEuclideanLin_iff (A := M)).mpr hM).re_inner_nonneg_left w⟩
    have h1 : conicalMinRayleigh M K ≤ ⟪M.toEuclideanLin u, u⟫ := by
      rw [conicalMinRayleigh_def]; exact csInf_le hbdd ⟨u, hu_mem, rfl⟩
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z‖)
    rwa [show ‖z‖⁻¹ * (‖z‖⁻¹ * ⟪M.toEuclideanLin z, z⟫) * ‖z‖ ^ 2 =
      ⟪M.toEuclideanLin z, z⟫ by field_simp [ne_of_gt hznorm_pos]] at h2
  set γ : ℝ := (conicalCondNumRE M K * lambdaMax M)⁻¹
  have hκ_pos : 0 < conicalCondNumRE M K := by rw [conicalCondNumRE_def]; exact div_pos hmax hpos
  have hγ_pos : 0 < γ := inv_pos.mpr (mul_pos hκ_pos hmax)
  have hsq : ‖z - γ • M.toEuclideanLin z‖ ^ 2 ≤
      (1 - (conicalCondNumRE M K)⁻¹ ^ 2) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (M.toEuclideanLin z) z,
      norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos), mul_pow]
    have hMz_sq : ‖M.toEuclideanLin z‖ ^ 2 ≤ (lambdaMax M * ‖z‖) ^ 2 :=
      sq_le_sq' (by nlinarith [norm_nonneg z, norm_nonneg (M.toEuclideanLin z)])
        (norm_toEuclideanLin_le_lambdaMax_mul_norm hM hn z)
    have h1 : ‖z‖ ^ 2 - 2 * (γ * ⟪M.toEuclideanLin z, z⟫) + γ ^ 2 * ‖M.toEuclideanLin z‖ ^ 2 ≤
        (1 - 2 * γ * conicalMinRayleigh M K + γ ^ 2 * lambdaMax M ^ 2) * ‖z‖ ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hray_le (by linarith : 0 ≤ 2 * γ)
      have hm2 := mul_le_mul_of_nonneg_left hMz_sq (sq_nonneg γ)
      nlinarith
    have heq : 1 - 2 * γ * conicalMinRayleigh M K + γ ^ 2 * lambdaMax M ^ 2 =
        1 - (conicalCondNumRE M K)⁻¹ ^ 2 := by
      simp only [γ, conicalCondNumRE_def]
      field_simp [ne_of_gt hpos, ne_of_gt hmax]; ring
    rwa [heq] at h1
  have hfactor_nonneg : 0 ≤ 1 - (conicalCondNumRE M K)⁻¹ ^ 2 := by
    by_contra hlt; push Not at hlt
    have := mul_neg_of_neg_of_pos hlt (sq_pos_of_pos hznorm_pos)
    linarith [sq_nonneg ‖z - γ • M.toEuclideanLin z‖]
  rw [← Real.sqrt_sq (norm_nonneg (z - γ • M.toEuclideanLin z)),
    ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hfactor_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Elementary geometric iteration bound:
if `a (k + 1) ≤ q * a k + C` for `0 ≤ q < 1`, then
`a k ≤ q ^ k * a 0 + (1 - q ^ k) / (1 - q) * C`. -/
theorem geometric_iter_bound {a : ℕ → ℝ} {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k, a (k + 1) ≤ q * a k + C) (k : ℕ) :
    a k ≤ q ^ k * a 0 + (1 - q ^ k) / (1 - q) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
    calc a (k + 1)
        ≤ q * a k + C := hstep k
      _ ≤ q * (q ^ k * a 0 + (1 - q ^ k) / (1 - q) * C) + C := by
          linarith [mul_le_mul_of_nonneg_left ih hq0]
      _ = q ^ (k + 1) * a 0 + (1 - q ^ (k + 1)) / (1 - q) * C := by
          rw [pow_succ]; field_simp [h1q]; ring

end ConicalContraction

/-! ### 4. Theorem 3.2 Part 1 (`thm:pointwiserecovbndpnpfbs`, `eq:pointwise_recovery_1`) -/

section Theorem3_2_Part1

private lemma pointwise_recovery_deterministic_core {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ i, xs i ∈ μ.support)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support)
    {e : EuclideanSpace ℝ (Fin m)} {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hcontract : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    let y := A.toEuclideanLin x + e
    ∃ ε > 0, ∀ k : ℕ,
      let C := (M ^ 2 / lambdaMin S_tilde) * γ *
        ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
        2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
        Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs)
      ‖pnpIterate (mmseDenoiser P S_tilde μ_N) A B γ y x₀ k - x‖ ≤
        q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) * C := by
  obtain ⟨hr, hP, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  set S_tilde := reducedCov P S_Υ
  set μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
  set D_N := mmseDenoiser P S_tilde μ_N
  set L_D := M ^ 2 / lambdaMin S_tilde
  set q := L_D * ρ
  set y := A.toEuclideanLin x + e
  have hXN := supportsInCompact_empirical hX (fun i ↦ hX.support_subset (hxs i))
  have hsupp := support_empirical_subset_support hxs
  have hLD_nn : 0 ≤ L_D := div_nonneg (sq_nonneg M) (le_of_lt (lambdaMin_pos hS hr))
  have hmem_iter : ∀ k : ℕ, pnpIterate D_N A B γ y x₀ k ∈ convexHull ℝ μ.support := by
    intro k; cases k with
    | zero => simpa using hx₀
    | succ k =>
      rw [pnpIterate_succ, pnpStep_apply]
      exact convexHull_mono hsupp (mmseDenoiser_mem_convexHull_support P hS hXN _)
  have hstep : ∀ k : ℕ, ‖pnpIterate D_N A B γ y x₀ (k + 1) - x‖ ≤
      q * ‖pnpIterate D_N A B γ y x₀ k - x‖ +
        (L_D * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ + ‖D_N x - x‖) := by
    intro k
    set xk := pnpIterate D_N A B γ y x₀ k
    have harg : xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk) - x =
        ((xk - x) - γ • (B * A).toEuclideanLin (xk - x)) + γ • B.toEuclideanLin e := by
      have h1 : y - A.toEuclideanLin xk = e - A.toEuclideanLin (xk - x) := by
        simp only [y, map_sub]; abel
      rw [h1, map_sub, smul_sub, ← toEuclideanLin_mul_apply]; abel
    have htri : ‖D_N (xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk)) - x‖ ≤
        ‖D_N (xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk)) - D_N x‖ + ‖D_N x - x‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (D_N (xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk)) - D_N x) (D_N x - x)
    have hlip := norm_mmseDenoiser_sub_le hP hS hr hXN
      (xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk)) x
    have hnorm_arg : ‖xk + γ • B.toEuclideanLin (y - A.toEuclideanLin xk) - x‖ ≤
        ρ * ‖xk - x‖ + γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ := by
      rw [harg]
      have hc := hcontract (xk - x) (sub_mem_convexTangentCone (hmem_iter k))
      have hBe : ‖γ • B.toEuclideanLin e‖ ≤
          γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (matrix_norm_apply_le B e) hγ
      exact le_trans (norm_add_le _ _) (add_le_add hc hBe)
    rw [pnpIterate_succ, pnpStep_apply]
    have hmul := mul_le_mul_of_nonneg_left hnorm_arg hLD_nn
    linarith
  have hxs_norm : ∀ i, ‖xs i‖ ≤ M := fun i ↦
    norm_le_of_mem_convexHull_support hX (subset_convexHull ℝ μ.support (hxs i))
  have hxs_V : ∀ i, xs i ∈ subspaceV P := fun i ↦
    ((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support (hxs i))
  obtain ⟨ε, hε_pos, hden_err⟩ := exists_eps_mmseDenoiser_empirical_error_le hP hS hr hxs_norm hxs_V
    (norm_le_of_mem_convexHull_support hX hx) (((supportedInV_iff P μ).mp hV) hx)
  refine ⟨ε, hε_pos, fun k ↦ ?_⟩
  have hgeom := geometric_iter_bound (a := fun k ↦ ‖pnpIterate D_N A B γ y x₀ k - x‖)
    hq0 hq1 hstep k
  rw [pnpIterate_zero] at hgeom
  have hcoef_nn : 0 ≤ (1 - q ^ k) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hmul := mul_le_mul_of_nonneg_left (show
    L_D * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ + ‖D_N x - x‖ ≤
      L_D * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
        2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
        Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) by
    linarith) hcoef_nn
  dsimp only
  linarith

private lemma singVal_contraction_setup {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)}
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    0 ≤ γ ∧
    (∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
    (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨hpos, hle_max, hκ1⟩ := conicalMinSingVal_pos_of_restricted_injectivity hBA
    (isClosed_convexTangentCone _ _) hK_ne h_inj
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one hMpos (lambdaMin_pos hS hr) hκ1 hcond
  exact ⟨inv_nonneg.mpr (le_of_lt hmax),
    fun z hz ↦ norm_sub_gamma_mul_le_of_conicalMinSingVal hBA
      (fun _ ht _ hw ↦ convexTangentCone_smul_mem (le_of_lt ht) hw) hpos hmax hz,
    hq0, hq1⟩

private lemma rayleigh_contraction_setup {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)}
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) :
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    0 ≤ γ ∧
    (∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ ∧
    (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1 := by
  obtain ⟨hr, _, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  obtain ⟨hpos, hle_max, hκ1⟩ := conicalMinRayleigh_pos_of_restricted_injectivity hBA
    (isClosed_convexTangentCone _ _) hK_ne h_inj
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one hMpos (lambdaMin_pos hS hr) hκ1 hcond
  exact ⟨inv_nonneg.mpr (mul_nonneg (le_trans zero_le_one hκ1) (le_of_lt hmax)),
    fun z hz ↦ norm_sub_gamma_mul_le_of_conicalMinRayleigh hBA
      (fun _ ht _ hw ↦ convexTangentCone_smul_mem (le_of_lt ht) hw) hpos hmax hz,
    hq0, hq1⟩

/-- Theorem 3.2 Part 1 (`thm:pointwiserecovbndpnpfbs`, `eq:pointwise_recovery_1`, Repair (a)
with exact conical singular value `conicalCondNum`, step size `γ = (lambdaMax (B * A))⁻¹`,
and sharp `q ^ k` initial-error decay). -/
theorem pointwise_recovery_deterministic_singVal {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ i, xs i ∈ μ.support)
    (e : EuclideanSpace ℝ (Fin m)) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    let μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ ε > 0, ∀ k : ℕ,
      ‖pnpIterate (mmseDenoiser P S_tilde μ_N) A B γ y x₀ k - x‖ ≤
        q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
          ((M ^ 2 / lambdaMin S_tilde) * γ *
              ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
            2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
            Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
              Metric.infDist x (Set.range xs)) := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ :=
    singVal_contraction_setup hX hNoise hBA hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩,
    pointwise_recovery_deterministic_core hX hNoise hV hxs hx hx₀ hγ hcontract hq0 hq1⟩

/-- Theorem 3.2 Part 1 (`thm:pointwiserecovbndpnpfbs`, `eq:pointwise_recovery_1`, Repair (b)
with conical Rayleigh condition number `conicalCondNumRE`, the paper's exact step size
`γ = (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹`, and sharp `q ^ k` decay). -/
theorem pointwise_recovery_deterministic_rayleigh {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ i, xs i ∈ μ.support)
    (e : EuclideanSpace ℝ (Fin m)) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    let μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ ε > 0, ∀ k : ℕ,
      ‖pnpIterate (mmseDenoiser P S_tilde μ_N) A B γ y x₀ k - x‖ ≤
        q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
          ((M ^ 2 / lambdaMin S_tilde) * γ *
              ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
            2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
            Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
              Metric.infDist x (Set.range xs)) := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_setup hX hNoise hBA hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩,
    pointwise_recovery_deterministic_core hX hNoise hV hxs hx hx₀ hγ hcontract hq0 hq1⟩

end Theorem3_2_Part1

/-! ### 5. Pisier's Covering Number Lemma, Repaired Lemma 5.3, and Theorem 3.2 Part 2 -/

section HighProbRecovery

/-- Pisier's covering number lemma (Pisier 1989, Lemma 4.10) via Euclidean volume packing:
every subset `S ⊆ closedBall 0 M` in `ℝ^r` admits a `δ`-net `F ⊆ S` of cardinality at most
`(1 + 2 M / δ) ^ r`. -/
theorem exists_net_card_le_pisier {r : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))} {M δ : ℝ}
    (hS : S ⊆ Metric.closedBall 0 M) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin r)),
      (∀ z ∈ F, z ∈ S) ∧
      S ⊆ ⋃ z ∈ (F : Set (EuclideanSpace ℝ (Fin r))), Metric.closedBall z δ ∧
      (F.card : ℝ) ≤ (1 + 2 * M / δ) ^ r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · by_cases hne : S.Nonempty
    · rcases hne with ⟨z0, hz0⟩
      refine ⟨{z0}, by simp [hz0], fun x _ ↦ ?_, by simp⟩
      simp [Subsingleton.elim x z0, le_of_lt hδ]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, by simp, by simp [hne], by simp⟩
  let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hvol_unit_pos : 0 < (Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) r) (Real.Gamma_pos_of_pos (by positivity))
  have hpack_bound : ∀ F : Finset (EuclideanSpace ℝ (Fin r)),
      (∀ z ∈ F, z ∈ S) →
      (F : Set (EuclideanSpace ℝ (Fin r))).Pairwise (fun x y ↦ δ < dist x y) →
      (F.card : ℝ) ≤ (1 + 2 * M / δ) ^ r := by
    intro F hFS hFpair
    have hdisj : (F : Set (EuclideanSpace ℝ (Fin r))).PairwiseDisjoint
        (fun z ↦ Metric.ball z (δ / 2)) := by
      intro x hx y hy hxy
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro w hwx hwy
      rw [Metric.mem_ball] at hwx hwy
      have htri := dist_triangle x w y
      rw [dist_comm x w] at htri
      linarith [hFpair hx hy hxy]
    have hsub : (⋃ z ∈ (F : Set (EuclideanSpace ℝ (Fin r))), Metric.ball z (δ / 2)) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) (M + δ / 2) := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hw
      rcases hw with ⟨z, hzF, hzw⟩
      rw [Metric.mem_closedBall]
      linarith [dist_triangle w z 0, Metric.mem_ball.mp hzw,
        Metric.mem_closedBall.mp (hS (hFS z hzF))]
    have hvol_le : ∑ z ∈ F, volume (Metric.ball z (δ / 2)) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) (M + δ / 2)) := by
      have hbu := measure_biUnion_finset (μ := volume) (s := F)
        (f := fun z ↦ Metric.ball z (δ / 2)) hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      rw [← hbu]
      exact measure_mono hsub
    simp_rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall,
      Fintype.card_fin] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    set v_r : ℝ := (Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1)
    have hvol_toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (le_of_lt hvol_unit_pos),
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (le_of_lt hvol_unit_pos)] at hvol_toReal
    have hreal : (F.card : ℝ) * (δ / 2) ^ r ≤ (M + δ / 2) ^ r :=
      le_of_mul_le_mul_right hvol_toReal hvol_unit_pos
    have hdiv := div_le_div_of_nonneg_right hreal (pow_nonneg (by linarith : 0 ≤ δ / 2) r)
    rw [mul_div_cancel_right₀ _ (ne_of_gt (pow_pos (by linarith : 0 < δ / 2) r)), ← div_pow] at hdiv
    rwa [show (M + δ / 2) / (δ / 2) = 1 + 2 * M / δ by field_simp [ne_of_gt hδ]; ring] at hdiv
  let B : ℕ := Nat.floor ((1 + 2 * M / δ) ^ r)
  let P : ℕ → Prop := fun k ↦ ∃ F : Finset (EuclideanSpace ℝ (Fin r)),
    (∀ z ∈ F, z ∈ S) ∧
    (F : Set (EuclideanSpace ℝ (Fin r))).Pairwise (fun x y ↦ δ < dist x y) ∧
    F.card = k
  let kMax : ℕ := Nat.findGreatest P B
  rcases Nat.findGreatest_spec (P := P) (Nat.zero_le B) (⟨∅, by simp, by simp, rfl⟩ : P 0) with
    ⟨F, hFS, hFpair, hFcard⟩
  refine ⟨F, hFS, fun x hxS ↦ ?_, hpack_bound F hFS hFpair⟩
  by_contra hnot
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, not_exists, not_and,
    Metric.mem_closedBall, not_le] at hnot
  have hx_not_mem : x ∉ F := fun hxF ↦ by linarith [hnot x hxF, dist_self x]
  let F' : Finset (EuclideanSpace ℝ (Fin r)) := insert x F
  have hF'S : ∀ z ∈ F', z ∈ S := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact hxS
    · exact hFS z hzF
  have hF'pair : (F' : Set (EuclideanSpace ℝ (Fin r))).Pairwise (fun a b ↦ δ < dist a b) := by
    intro a ha b hb hab
    simp only [F', Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haF <;> rcases hb with rfl | hbF
    · exact (hab rfl).elim
    · exact hnot b hbF
    · rw [dist_comm]; exact hnot a haF
    · exact hFpair haF hbF hab
  have hF'card : F'.card = kMax + 1 := by rw [Finset.card_insert_of_notMem hx_not_mem, hFcard]
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_add_one kMax)
    (by rw [← hF'card]; exact Nat.le_floor (hpack_bound F' hF'S hF'pair))
    ⟨F', hF'S, hF'pair, hF'card⟩

/-- Repaired Lemma 5.3 (`lem:bnddistxD_N`, incorporating the local volume regularity / Ahlfors
condition on `S = Pᵀ(supp(μ)) ⊆ ℝ^r`):
there exist constants `K₁, K₂ > 0` independent of `N` and `τ` such that for every `τ > 0` and all
sufficiently large `N`, with `μ^{\otimes N}`-probability at least `1 - K₂ N^{-τ}`, every sample
point lies in `supp(μ)` and `dist(z, D_N^X) ≤ K₁ (1 + τ)^{1/r} (log N / N)^{1/r}` uniformly for
all `z ∈ supp(μ)`. -/
theorem max_dist_empirical_high_prob {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hr : 0 < r)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ A : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet A →
      A ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume A ≤ μ.map Pᵀ.toEuclideanLin A)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support)) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ τ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 - K₂ * (N : ℝ) ^ (-τ) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) |
            (∀ i, xs i ∈ μ.support) ∧
            ∀ z ∈ μ.support, Metric.infDist z (Set.range xs) ≤
              K₁ * (1 + τ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ))} := by
  let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨_, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  set S : Set (EuclideanSpace ℝ (Fin r)) := Pᵀ.toEuclideanLin '' μ.support
  set μ_r : Measure (EuclideanSpace ℝ (Fin r)) := μ.map Pᵀ.toEuclideanLin
  have hPt_cont : Continuous Pᵀ.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hS_comp : IsCompact S := hX.isCompact_support.image hPt_cont
  have hS_sub : S ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hwV : w ∈ subspaceV P := ((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support hw)
    have hproj := (mem_range_toEuclideanLin_iff_proj hP w).mp ((mem_subspaceV_iff P w).mp hwV)
    rw [← norm_toEuclideanLin_of_isOrthonormalCols hP, ← toEuclideanLin_mul_apply, hproj]
    exact hXbound w (hX.support_subset hw)
  set v_r : ℝ := (Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1)
  have hv_r_pos : 0 < v_r :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) r) (Real.Gamma_pos_of_pos (by positivity))
  set α : ℝ := c * c_S * v_r
  have hα_pos : 0 < α := mul_pos (mul_pos hc hcS) hv_r_pos
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set K₁ : ℝ := 2 * α ^ (-(1 / (r : ℝ)))
  set K₂ : ℝ := α * (3 * M) ^ r
  refine ⟨K₁, mul_pos two_pos (Real.rpow_pos_of_pos hα_pos _),
    K₂, mul_pos hα_pos (pow_pos (by linarith) r), fun τ hτ ↦ ?_⟩
  set η : ℝ := min M δ₀
  have hη_pos : 0 < η := lt_min hMpos hδ₀
  set B : ℝ := 2 * (1 + τ) / (α * η ^ r)
  set N₀ : ℕ := max 3 (Nat.ceil (B ^ 2) + 1)
  refine ⟨N₀, lt_of_lt_of_le (by norm_num : 0 < 3) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlog_ge_one : (1 : ℝ) ≤ Real.log N := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog_ge_one
  set t : ℝ := ((1 + τ) / α) * (Real.log N / N)
  have ht_pos : 0 < t := mul_pos (div_pos (by linarith) hα_pos) (div_pos hlog_pos hN_pos)
  set δ : ℝ := t ^ (1 / (r : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ht_pos _
  have hδ_pow : δ ^ r = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos), one_div,
      inv_mul_cancel₀ (ne_of_gt hr_pos), Real.rpow_one]
  have hδ_le_η : δ ≤ η := by
    have hlog_div : Real.log N / N ≤ 2 / Real.sqrt N := by
      have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt N) := by
        rw [Real.log_sqrt (le_of_lt hN_pos)]; ring
      rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (le_of_lt hN_pos)
      nlinarith [Real.sqrt_nonneg N]
    have hB_le_sqrt : B ≤ Real.sqrt N := by
      have hNB : B ^ 2 ≤ N := by
        have h1 : Nat.ceil (B ^ 2) + 1 ≤ N := le_trans (le_max_right _ _) hN
        have h3 : (Nat.ceil (B ^ 2) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_succ _) h1
        linarith [Nat.le_ceil (B ^ 2)]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]; exact Real.sqrt_le_sqrt hNB
    have ht_le : t ≤ η ^ r := calc
      t ≤ ((1 + τ) / α) * (2 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hlog_div (div_nonneg (by linarith) (le_of_lt hα_pos))
      _ ≤ ((1 + τ) / α) * (2 / B) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_two (by positivity) hB_le_sqrt)
            (div_nonneg (by linarith) (le_of_lt hα_pos))
      _ = η ^ r := by
          simp only [B]
          field_simp [ne_of_gt hα_pos, ne_of_gt hη_pos, show 1 + τ ≠ 0 by linarith]
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (by rwa [hδ_pow]) (pow_lt_pow_left₀ hlt (le_of_lt hη_pos) (ne_of_gt hr))
  have hδ_le_M : δ ≤ M := le_trans hδ_le_η (min_le_left M δ₀)
  have hδ_le_δ₀ : δ ≤ δ₀ := le_trans hδ_le_η (min_le_right M δ₀)
  obtain ⟨F, hFS, hFcov, hFcard⟩ := exists_net_card_le_pisier hS_sub (le_of_lt hMpos) hδ_pos
  set μ_pi : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  let E_supp : Set (Fin N → EuclideanSpace ℝ (Fin n)) := Set.univ.pi fun _ : Fin N ↦ μ.support
  let B_pre : EuclideanSpace ℝ (Fin r) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ Pᵀ.toEuclideanLin ⁻¹' Metric.closedBall z δ
  let Hit : EuclideanSpace ℝ (Fin r) → Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ ⋃ i : Fin N, {xs | xs i ∈ B_pre z}
  let G_N : Set (Fin N → EuclideanSpace ℝ (Fin n)) := E_supp ∩ ⋂ z ∈ F, Hit z
  have hB_meas : ∀ z, MeasurableSet (B_pre z) := fun z ↦
    (Metric.isClosed_closedBall.preimage hPt_cont).measurableSet
  have hE_supp_meas : MeasurableSet E_supp :=
    MeasurableSet.univ_pi fun _ ↦ (Measure.isClosed_support (μ := μ)).measurableSet
  have hG_meas : MeasurableSet G_N := hE_supp_meas.inter
    (Finset.measurableSet_biInter F fun z _ ↦
      MeasurableSet.iUnion fun i ↦ (hB_meas z).preimage (measurable_pi_apply i))
  have h2δ_eq : 2 * δ = K₁ * (1 + τ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) := by
    simp only [δ, t, K₁]
    rw [Real.mul_rpow (div_nonneg (by linarith) (le_of_lt hα_pos))
        (div_nonneg (le_of_lt hlog_pos) (le_of_lt hN_pos)),
      Real.div_rpow (by linarith) (le_of_lt hα_pos),
      div_eq_inv_mul, ← Real.rpow_neg (le_of_lt hα_pos)]
    ring
  have hG_sub : G_N ⊆ {xs : Fin N → EuclideanSpace ℝ (Fin n) |
      (∀ i, xs i ∈ μ.support) ∧
      ∀ z ∈ μ.support, Metric.infDist z (Set.range xs) ≤
        K₁ * (1 + τ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ))} := by
    intro xs hxsG
    have hxs_supp : ∀ i, xs i ∈ μ.support := fun i ↦ hxsG.1 i (Set.mem_univ i)
    refine ⟨hxs_supp, fun w hw ↦ ?_⟩
    rw [← h2δ_eq]
    have hcov := hFcov ⟨w, hw, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hcov
    rcases hcov with ⟨z, hzF, hwz⟩
    have hhit := (Set.mem_iInter₂.mp hxsG.2) z hzF
    simp only [Hit, Set.mem_iUnion, Set.mem_ofPred_eq, B_pre, Set.mem_preimage] at hhit
    rcases hhit with ⟨i, hxi⟩
    have hdist_Pt : dist (Pᵀ.toEuclideanLin w) (Pᵀ.toEuclideanLin (xs i)) ≤ 2 * δ := by
      have htri := dist_triangle (Pᵀ.toEuclideanLin w) z (Pᵀ.toEuclideanLin (xs i))
      rw [dist_comm z] at htri
      linarith [Metric.mem_closedBall.mp hwz, Metric.mem_closedBall.mp hxi]
    have hsubV : w - xs i ∈ subspaceV P := Submodule.sub_mem _
      (((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support hw))
      (((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support (hxs_supp i)))
    have hproj := (mem_range_toEuclideanLin_iff_proj hP _).mp ((mem_subspaceV_iff P _).mp hsubV)
    have hdist_eq : dist w (xs i) = dist (Pᵀ.toEuclideanLin w) (Pᵀ.toEuclideanLin (xs i)) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub,
        ← norm_toEuclideanLin_of_isOrthonormalCols hP, ← toEuclideanLin_mul_apply, hproj]
    exact le_trans (Metric.infDist_le_dist_of_mem (Set.mem_range_self i))
      (by rwa [hdist_eq])
  have hE_supp_compl : μ_pi E_suppᶜ = 0 := by
    have hsupp1 : μ μ.support = 1 := by
      have h := measure_compl (Measure.isClosed_support (μ := μ)).measurableSet
        (measure_ne_top μ _)
      rw [Measure.measure_compl_support, measure_univ] at h
      exact le_antisymm prob_le_one (by
        by_contra hlt; push Not at hlt
        have hpos : (0 : ENNReal) < 1 - μ μ.support := tsub_pos_of_lt hlt
        rw [← h] at hpos; exact lt_irrefl 0 hpos)
    have h1 : μ_pi E_supp = 1 := by simp [μ_pi, E_supp, Measure.pi_pi, hsupp1]
    rw [measure_compl hE_supp_meas (measure_ne_top μ_pi _), measure_univ, h1, tsub_self]
  have hmiss_ub : ∀ z ∈ F, μ_pi.real (Hit z)ᶜ ≤ Real.exp (-(N : ℝ) * α * δ ^ r) := by
    intro z hzF
    have hball_lb : ENNReal.ofReal (α * δ ^ r) ≤ μ (B_pre z) := by
      have hinter_meas : MeasurableSet (Metric.closedBall z δ ∩ S) :=
        Metric.isClosed_closedBall.measurableSet.inter hS_comp.isClosed.measurableSet
      have hvol_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) =
          ENNReal.ofReal (δ ^ r * v_r) := by
        rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
          ENNReal.ofReal_mul (pow_nonneg (le_of_lt hδ_pos) r),
          ENNReal.ofReal_pow (le_of_lt hδ_pos)]
      have hreg_z := hreg z (hFS z hzF) δ hδ_pos hδ_le_δ₀
      rw [hvol_eq] at hreg_z
      have h1 : ENNReal.ofReal (α * δ ^ r) ≤
          ENNReal.ofReal c * volume (Metric.closedBall z δ ∩ S) := by
        have hmul : ENNReal.ofReal c * (ENNReal.ofReal c_S * ENNReal.ofReal (δ ^ r * v_r)) ≤
            ENNReal.ofReal c * volume (Metric.closedBall z δ ∩ S) := by gcongr
        rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc),
          ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hc) (le_of_lt hcS))] at hmul
        rwa [show c * c_S * (δ ^ r * v_r) = α * δ ^ r by simp only [α]; ring] at hmul
      have h2 := le_trans (hdens _ hinter_meas Set.inter_subset_right)
        (measure_mono Set.inter_subset_left)
      have h3 : μ_r (Metric.closedBall z δ) = μ (B_pre z) :=
        Measure.map_apply hPt_cont.measurable Metric.isClosed_closedBall.measurableSet
      rw [← h3]; exact le_trans h1 h2
    have hmeas_eq : μ_pi (Hit z)ᶜ = (μ (B_pre z)ᶜ) ^ N := by
      rw [show (Hit z)ᶜ = Set.univ.pi (fun _ : Fin N ↦ (B_pre z)ᶜ) by ext xs; simp [Hit],
        Measure.pi_pi]
      simp
    rw [Measure.real, hmeas_eq, ENNReal.toReal_pow]
    have hcompl_real : (μ (B_pre z)ᶜ).toReal ≤ 1 - α * δ ^ r := by
      rw [measure_compl (hB_meas z) (measure_ne_top μ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      have hlb_real := ENNReal.toReal_mono (measure_ne_top μ _) hball_lb
      rw [ENNReal.toReal_ofReal (by positivity)] at hlb_real
      linarith
    calc ((μ (B_pre z)ᶜ).toReal) ^ N
        ≤ (Real.exp (-(α * δ ^ r))) ^ N :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg
            (le_trans hcompl_real (by linarith [Real.add_one_le_exp (-(α * δ ^ r))])) N
      _ = Real.exp (-(N : ℝ) * α * δ ^ r) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hG_compl_ub : μ_pi.real G_Nᶜ ≤ K₂ * (N : ℝ) ^ (-τ) := by
    have hsub_compl : G_Nᶜ ⊆ E_suppᶜ ∪ ⋃ z ∈ (F : Set (EuclideanSpace ℝ (Fin r))), (Hit z)ᶜ := by
      intro xs hxs
      simp only [G_N, Set.mem_compl_iff, Set.mem_inter_iff, not_and, Set.mem_iInter,
        Classical.not_forall] at hxs
      by_cases h1 : xs ∈ E_supp
      · right; rcases hxs h1 with ⟨z, hzF, hnot⟩; exact Set.mem_biUnion hzF hnot
      · exact Or.inl h1
    have h1 : μ_pi G_Nᶜ ≤ ∑ z ∈ F, μ_pi (Hit z)ᶜ := calc
      μ_pi G_Nᶜ ≤ μ_pi (E_suppᶜ ∪ ⋃ z ∈ (F : Set _), (Hit z)ᶜ) := measure_mono hsub_compl
      _ ≤ μ_pi E_suppᶜ + μ_pi (⋃ z ∈ (F : Set _), (Hit z)ᶜ) := measure_union_le _ _
      _ ≤ ∑ z ∈ F, μ_pi (Hit z)ᶜ := by
          rw [hE_supp_compl, zero_add]; exact measure_biUnion_finset_le F _
    have hreal_sum : μ_pi.real G_Nᶜ ≤ ∑ z ∈ F, μ_pi.real (Hit z)ᶜ := by
      have h := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun z _ ↦ measure_ne_top μ_pi _) h1
      rwa [ENNReal.toReal_sum (fun z _ ↦ measure_ne_top μ_pi _)] at h
    have hsum_le : ∑ z ∈ F, μ_pi.real (Hit z)ᶜ ≤
        (F.card : ℝ) * Real.exp (-(N : ℝ) * α * δ ^ r) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmiss_ub
    have hnet_ub : (1 + 2 * M / δ) ^ r ≤ (3 * M) ^ r / δ ^ r := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ r
      rw [show 1 + 2 * M / δ = (δ + 2 * M) / δ by field_simp [ne_of_gt hδ_pos]]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
    have hexp_eq : Real.exp (-(N : ℝ) * α * δ ^ r) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-τ) := by
      have harg : -(N : ℝ) * α * δ ^ r = -(1 + τ) * Real.log N := by
        rw [hδ_pow]; simp only [t]; field_simp [ne_of_gt hα_pos, ne_of_gt hN_pos]
      rw [harg, mul_comm, ← Real.rpow_def_of_pos hN_pos,
        show -(1 + τ) = (-1 : ℝ) + (-τ) by ring, Real.rpow_add hN_pos, Real.rpow_neg_one]
    calc μ_pi.real G_Nᶜ
        ≤ (F.card : ℝ) * Real.exp (-(N : ℝ) * α * δ ^ r) := le_trans hreal_sum hsum_le
      _ ≤ ((3 * M) ^ r / δ ^ r) * ((N : ℝ)⁻¹ * (N : ℝ) ^ (-τ)) := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_right (le_trans hFcard hnet_ub) (le_of_lt (Real.exp_pos _))
      _ = (α * (3 * M) ^ r / ((1 + τ) * Real.log N)) * (N : ℝ) ^ (-τ) := by
          rw [hδ_pow]; simp only [t]
          field_simp [ne_of_gt hα_pos, ne_of_gt hN_pos, ne_of_gt hlog_pos,
            show 1 + τ ≠ 0 by linarith]
      _ ≤ K₂ * (N : ℝ) ^ (-τ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by nlinarith))
            (le_of_lt (Real.rpow_pos_of_pos hN_pos _))
  have hG_lb : 1 - K₂ * (N : ℝ) ^ (-τ) ≤ μ_pi.real G_N := by
    have hcomp := measureReal_compl (μ := μ_pi) hG_meas
    rw [show μ_pi.real Set.univ = 1 by simp [Measure.real]] at hcomp
    linarith
  exact le_trans hG_lb (measureReal_mono hG_sub (measure_ne_top μ_pi _))

private lemma pointwise_recovery_high_prob_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support) (hx_supp : x ∈ μ.support)
    {e : EuclideanSpace ℝ (Fin m)} {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hcontract : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ)
    (hq1 : (M ^ 2 / lambdaMin (reducedCov P S_Υ)) * ρ < 1)
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support)) :
    let S_tilde := reducedCov P S_Υ
    let q := (M ^ 2 / lambdaMin S_tilde) * ρ
    let y := A.toEuclideanLin x + e
    ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      let E : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
        {xs | ∃ ε > 0, ∀ k : ℕ,
          let μ_N : Measure (EuclideanSpace ℝ (Fin n)) :=
            (TauCeti.Probability.empiricalMeasureOfFintype xs :
              Measure (EuclideanSpace ℝ (Fin n)))
          let C := (M ^ 2 / lambdaMin S_tilde) * γ *
            ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
            2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
            K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
              (Real.log N / N) ^ (1 / (r : ℝ))
          ‖pnpIterate (mmseDenoiser P S_tilde μ_N) A B γ y x₀ k - x‖ ≤
            q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) * C}
      1 - K₂ * (N : ℝ) ^ (-2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real E := by
  obtain ⟨hr, hP, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  set S_tilde := reducedCov P S_Υ
  obtain ⟨K₁, hK₁, K₂, hK₂, hprob⟩ :=
    max_dist_empirical_high_prob hP hr hX hV hc hcS hδ₀ hdens hreg
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hprob 2 two_pos
  refine ⟨K₁, hK₁, K₂, hK₂, N₀, hN₀_pos, fun N _ hN ↦ ?_⟩
  refine le_trans (hN₀ N hN) (measureReal_mono ?_ (measure_ne_top _ _))
  intro xs ⟨hxs_supp, hdist⟩
  obtain ⟨ε, hε_pos, hrec⟩ :=
    pointwise_recovery_deterministic_core hX hNoise hV hxs_supp hx hx₀ hγ hcontract hq0 hq1
  refine ⟨ε, hε_pos, fun k ↦ ?_⟩
  have hdist_x := hdist x hx_supp
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at hdist_x
  have hcoef_nn : 0 ≤ (1 - ((M ^ 2 / lambdaMin S_tilde) * ρ) ^ k) /
      (1 - (M ^ 2 / lambdaMin S_tilde) * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hterm_le : Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
      Metric.infDist x (Set.range xs) ≤
      K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
        (Real.log N / N) ^ (1 / (r : ℝ)) := by
    calc Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs)
        ≤ Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
            (K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hdist_x (Real.sqrt_nonneg _)
      _ = K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
            (Real.log N / N) ^ (1 / (r : ℝ)) := by ring
  have hrec_k := hrec k
  dsimp only at hrec_k ⊢
  have hmul := mul_le_mul_of_nonneg_left
    (show (M ^ 2 / lambdaMin S_tilde) * γ *
        ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
      Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) * Metric.infDist x (Set.range xs) ≤
      (M ^ 2 / lambdaMin S_tilde) * γ *
        ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
      K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
        (Real.log N / N) ^ (1 / (r : ℝ)) by linarith) hcoef_nn
  linarith

/-- Theorem 3.2 Part 2 (`eq:pointwise_recovery_2`, repaired with `q ^ k` and Ahlfors local volume
regularity, Repair (a): exact conical singular value `conicalCondNum` and
`γ = (lambdaMax (B * A))⁻¹`). -/
theorem pointwise_recovery_high_prob_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support) (hx_supp : x ∈ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support))
    (e : EuclideanSpace ℝ (Fin m)) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      1 - K₂ * (N : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) |
            ∃ ε > 0, ∀ k : ℕ,
              ‖pnpIterate (mmseDenoiser P S_tilde
                  (TauCeti.Probability.empiricalMeasureOfFintype xs :
                    Measure (EuclideanSpace ℝ (Fin n))))
                A B γ y x₀ k - x‖ ≤
                q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                  ((M ^ 2 / lambdaMin S_tilde) * γ *
                      ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                    2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
                    K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                      Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
                      (Real.log N / N) ^ (1 / (r : ℝ)))} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ :=
    singVal_contraction_setup hX hNoise hBA hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, pointwise_recovery_high_prob_core hX hNoise hV hx hx₀ hx_supp
    hγ hcontract hq0 hq1 hc hcS hδ₀ hdens hreg⟩

/-- Theorem 3.2 Part 2 (`eq:pointwise_recovery_2`, repaired with `q ^ k` and Ahlfors local volume
regularity, Repair (b): conical Rayleigh condition number `conicalCondNumRE` and the paper's exact
step size `γ = (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹`). -/
theorem pointwise_recovery_high_prob_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ μ.support)
    (hx₀ : x₀ ∈ convexHull ℝ μ.support) (hx_supp : x ∈ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : M ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)))
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support))
    (e : EuclideanSpace ℝ (Fin m)) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      1 - K₂ * (N : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) |
            ∃ ε > 0, ∀ k : ℕ,
              ‖pnpIterate (mmseDenoiser P S_tilde
                  (TauCeti.Probability.empiricalMeasureOfFintype xs :
                    Measure (EuclideanSpace ℝ (Fin n))))
                A B γ y x₀ k - x‖ ≤
                q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                  ((M ^ 2 / lambdaMin S_tilde) * γ *
                      ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                    2 * M * ((N : ℝ) - 1) * Real.exp (-ε / (2 * lambdaMax S_tilde)) +
                    K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                      Real.sqrt (lambdaMax S_tilde / lambdaMin S_tilde) *
                      (Real.log N / N) ^ (1 / (r : ℝ)))} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ :=
    rayleigh_contraction_setup hX hNoise hBA hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, pointwise_recovery_high_prob_core hX hNoise hV hx hx₀ hx_supp
    hγ hcontract hq0 hq1 hc hcS hδ₀ hdens hreg⟩

end HighProbRecovery

end

end Papers.arxiv_2607_29525

end
