module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.SmoothedConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub
public import Papers.arxiv_2312_13257.SmoothedConvergence
public import Papers.arxiv_2312_13257.SmoothedConvergenceSub
public import Papers.arxiv_2312_13257.SmoothedVanishing

import PaperLib.Statistics.HighDimensional.MEstimator.Differentiability
import PaperLib.Statistics.HighDimensional.MEstimator.SmoothedDerivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower Bound on the Jacobian Trace (`lm:lb_trace`)

Proves the asymptotic high-probability lower bound `(tr[V] / n)^2 ≥ B` for the unregularized
residual score Jacobian trace under `AsLoss`:
- `lbTraceConst γ = min ((1 - γ) ^ 2 / 8) (γ * (1 - γ) / 16)` (depends solely on `γ ∈ (0, 1)`).
- `lm_lb_trace_cgmt`: CGMT/vanishing-smoothness version on `(stdGaussianMatrix n (p n)).prod
  (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n)` when `σ n → 0` and
  `n ^ (-1 / 8 : ℝ) ≤ σ n` eventually, handling both `F_tilde = δ₀` and `F_tilde ≠ δ₀`.
- `lm_lb_trace` (`\label{lm:lb_trace}`, `main.tex:1744-1815`): full `AsNoise` version, both
  parameterized by an explicit curvature constant `η` (needed for scale-uniform tracking in
  `AdaptiveTuningBounds.lean`) and as an existential wrapper `lm_lb_trace_exists`.

## Main declarations

- `Papers.arxiv_2312_13257.lbTraceConst`
- `Papers.arxiv_2312_13257.lm_lb_trace_cgmt`
- `Papers.arxiv_2312_13257.lm_lb_trace`
- `Papers.arxiv_2312_13257.lm_lb_trace_exists`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1744–1815.

## Formalization notes

- `main.tex:1748, 1754` writes `η^2` in the curvature condition `ψ^2/‖ψ‖_∞^2 + ψ' ≥ η^2`, whereas
  `AsLoss` (`main.tex:573`) uses `η` (`η_paper^2 = η`). We match `Defs.lean`'s `AsLoss`, so `η^4`
  and `η^2` become `η^2` and `η`.
- `main.tex:1792, 1812` writes `C(γ)` using exact `n - p = n(1 - γ)`; under `p / n → γ < 1` we use
  `(1 + 3γ)/4` eventually to give `C(γ) = min ((1 - γ)^2 / 8) (γ (1 - γ) / 16) > 0`.
- `main.tex:1810` contains the typographical duplication `\eqref{eq:omega} and \eqref{eq:omega}`
  instead of `\eqref{eq:omega} and \eqref{eq:omega_comp}`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

section TraceLowerBound

/-- Universal `γ`-dependent prefactor in the trace lower bound `\label{lm:lb_trace}`
(`main.tex:1754`), chosen small enough to absorb both `(n - p) / n → 1 - γ` and the
`tr[V] - tr[V_μ]` consistency margin. -/
def lbTraceConst (γ : ℝ) : ℝ :=
  min ((1 - γ) ^ 2 / 8) (γ * (1 - γ) / 16)

theorem lbTraceConst_def (γ : ℝ) :
    lbTraceConst γ = min ((1 - γ) ^ 2 / 8) (γ * (1 - γ) / 16) := by
  rfl

/-- Positivity of `lbTraceConst γ` for `γ ∈ (0, 1)`. -/
theorem lbTraceConst_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 < lbTraceConst γ := by
  rw [lbTraceConst_def]
  exact lt_min (by positivity) (mul_pos (mul_pos hγ0 (sub_pos.mpr hγ1)) (by norm_num))

private lemma ae_curvature_residual_of_absContinuous {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hρ : AsLoss ρ) {μ η : ℝ} (hμ : 0 < μ)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {P_ε : Measure (EuclideanSpace ℝ (Fin n))} [SFinite P_ε] (hPac : P_ε ≪ volume) :
    ∀ᵐ q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)
      ∂((TauCeti.Probability.stdGaussianMatrix n p).prod P_ε),
      ∀ i : Fin n,
        η ≤ (deriv ρ (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) ^ 2 /
            (psiSupNorm ρ) ^ 2 +
          deriv (deriv ρ) (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) := by
  let N₀ : Set ℝ := {x : ℝ | ¬ (η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)}
  have hN₀_null : volume N₀ = 0 := ae_iff.mp hcurv
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hN₀_null
  have hcont_h : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ridgeMEstimator ρ μ q.1 q.2) := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z.2 z.1) := by
      open scoped Matrix.Norms.Frobenius in
      exact (locallyLipschitz_ridgeMEstimator hn hμ hρ.convex hρ.differentiable hρ.lipschitzOne
        hρ.abs_deriv_le).continuous
    exact hcont0.comp continuous_swap
  have hmeas_res : ∀ i : Fin n,
      Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) := fun i ↦ by
    have hm1 : Measurable
        (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).measurable
    have hm2 : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) := by
      have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) =
          fun q ↦ ∑ j : Fin p, q.1 i j * (ridgeMEstimator ρ μ q.1 q.2) j := by
        ext q; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hcont_h).measurable
    exact hm1.sub hm2
  rw [ae_all_iff]
  intro i
  let S : Set (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) ∈ N}
  have hS_meas : MeasurableSet S := hN_meas.preimage (hmeas_res i)
  have hS_null : ((TauCeti.Probability.stdGaussianMatrix n p).prod P_ε) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    have hslice : ∀ G : Matrix (Fin n) (Fin p) ℝ, P_ε (Prod.mk G ⁻¹' S) = 0 := fun G ↦ by
      refine hPac ?_
      let proj_i : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦ r i
      have hproj_qmp : QuasiMeasurePreserving proj_i volume volume := by
        have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
          PiLp.volume_preserving_ofLp (Fin n)
        have h2 : QuasiMeasurePreserving (Function.eval i)
            (Measure.pi fun _ : Fin n ↦ volume) volume :=
          MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) i
        rw [← volume_pi] at h2
        exact h2.comp h1.quasiMeasurePreserving
      have hpre_null : volume (proj_i ⁻¹' N) = 0 := hproj_qmp.preimage_null hN_null
      obtain ⟨K, hK⟩ := lipschitzWith_smoothedResidualInv hρ.lipschitzOne hμ.le G
      have himg_null : volume (smoothedResidualInv (deriv ρ) μ G '' (proj_i ⁻¹' N)) = 0 :=
        hK.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl hpre_null
      refine measure_mono_null (fun ε hε ↦ ?_) himg_null
      exact ⟨ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε), hε,
        smoothedResidualInv_residual hn hμ hρ.convex hρ.differentiable G ε⟩
    simp_rw [hslice, lintegral_zero]
  have hae_N : ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n p).prod P_ε), q ∉ S :=
    compl_mem_ae_iff.mpr hS_null
  filter_upwards [hae_N] with q hq
  by_contra hnot
  exact hq (hN_sub hnot)

private lemma ae_trace_smoothedJacobian_lower_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hρ : AsLoss ρ) {μ η : ℝ} (hμ : 0 < μ) (hη0 : 0 < η)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {P_ε : Measure (EuclideanSpace ℝ (Fin n))} [SFinite P_ε] (hPac : P_ε ≪ volume) :
    ∀ᵐ q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)
      ∂((TauCeti.Probability.stdGaussianMatrix n p).prod P_ε),
      η * ((n : ℝ) - (p : ℝ)) - (psiSupNorm ρ) ^ (-2 : ℤ) *
          ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2))‖ ^ 2 ≤
        jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) q.2 := by
  have hac_prod : (P_ε.prod (TauCeti.Probability.stdGaussianMatrix n p)) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact hPac.prod (absContinuous_stdGaussianMatrix n p)
  have h_ae_full : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ
      ∂(P_ε.prod (TauCeti.Probability.stdGaussianMatrix n p)),
      (open scoped Matrix.Norms.Frobenius in
        DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) ×
            Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ z'.2 z'.1) z) ∧
      ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
        (z.1 i - (z.2.toEuclideanLin (ridgeMEstimator ρ μ z.2 z.1)) i) := by
    open scoped Matrix.Norms.Frobenius in
    exact hac_prod.ae_le (ae_differentiableAt_ridgeMEstimator_and_residual hn hμ hρ.convex
      hρ.differentiable hρ.lipschitzOne hρ.abs_deriv_le)
  have h_ae_diff : ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n p).prod P_ε),
      (open scoped Matrix.Norms.Frobenius in
        DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) ×
            Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ z'.2 z'.1) (q.2, q.1)) ∧
      ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) :=
    (Measure.measurePreserving_swap (μ := TauCeti.Probability.stdGaussianMatrix n p)
      (ν := P_ε)).quasiMeasurePreserving.ae h_ae_full
  have h_ae_curv := ae_curvature_residual_of_absContinuous (p := p) hn hρ hμ hcurv hPac
  filter_upwards [h_ae_diff, h_ae_curv] with q ⟨hdiff_z, hdiff_ψ⟩ hq_curv
  have hdiff_eps : DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ q.1 ε') q.2 := by
    open scoped Matrix.Norms.Frobenius in
    have hp : DifferentiableAt ℝ (fun ε' : EuclideanSpace ℝ (Fin n) ↦ (ε', q.1)) q.2 :=
      differentiableAt_id.prodMk (differentiableAt_const q.1)
    exact hdiff_z.comp q.2 hp
  let r := q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)
  let d : Fin n → ℝ := fun i ↦ deriv (deriv ρ) (r i)
  have htr_eq : jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) q.2 =
      (smoothedJacobianMatrix q.1 d ((n : ℝ) * μ)).trace :=
    jacobianTrace_eq_matrix_trace (fderiv_vecMap_ridge_eps hn hμ hρ.convex hρ.differentiable
      hdiff_eps hdiff_ψ)
  have hd0 : ∀ i : Fin n, 0 ≤ d i := fun i ↦ hρ.monotone_deriv.deriv_nonneg
  have hc_pos : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
  have hcurv' : ∀ i : Fin n, (deriv ρ (r i)) ^ 2 / (psiSupNorm ρ) ^ 2 + d i ≥
      (Real.sqrt η) ^ 2 := fun i ↦ by
    rw [Real.sq_sqrt hη0.le]
    exact hq_curv i
  have hge := trace_smoothedJacobianMatrix_ge hd0 hc_pos hρ.psiSupNorm_pos hcurv' q.1
  rw [Real.sq_sqrt hη0.le, ← htr_eq] at hge
  exact hge

private lemma tendsto_measureReal_ge_of_bad_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {B : ℝ} {Bad : ∀ n, Set (Ω n)}
    (hsub : ∀ᶠ n in atTop, ∀ q, q ∉ Bad n → B ≤ X n q)
    (hbad : Tendsto (fun n ↦ (P n).real (Bad n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {q | B ≤ X n q}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hbad)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦
      (measureReal_mono (μ := P n) (Set.subset_univ {q | B ≤ X n q})
        (measure_ne_top (P n) _)).trans_eq probReal_univ)
  filter_upwards [hsub] with n hn
  have hlt_sub : {q | X n q < B} ⊆ Bad n := fun q hq ↦ by
    by_contra hnot
    exact not_le_of_gt hq (hn q hnot)
  have huniv : (Set.univ : Set (Ω n)) ⊆ {q | B ≤ X n q} ∪ {q | X n q < B} := fun q _ ↦ by
    rcases le_or_gt B (X n q) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr hlt
  have h1 : (1 : ℝ) ≤ (P n).real {q | B ≤ X n q} + (P n).real {q | X n q < B} := by
    have h1' := (measureReal_mono (μ := P n) huniv (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _)
    rwa [probReal_univ] at h1'
  have h2 : (P n).real {q | X n q < B} ≤ (P n).real (Bad n) :=
    measureReal_mono hlt_sub (measure_ne_top _ _)
  linarith

private lemma lb_trace_smoothed_of_dirac {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {η : ℝ} (hη0 : 0 < η)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {c : ℝ} (hc0 : 0 < c)
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    (hPac : ∀ᶠ n in atTop, P_ε n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hh_zero : TendstoInProbability
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 0))
    (hstr : IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (p n : ℝ) / (n : ℝ) *
          ‖vecMap (deriv ρ)
            (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2 -
        ((jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2) ^ 2 /
          (n : ℝ)) *
          ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c))) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    Tendsto (fun n ↦ (P n).real {q | 2 * (lbTraceConst γ * η ^ 2) ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2})
      atTop (𝓝 1) := by
  intro μ P trV_μ
  let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))
  let h_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    ridgeMEstimator ρ (μ n) q.1 q.2
  have htr_big : IsBigOP P (fun n q ↦ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2) (fun _ ↦ 1) := by
    refine isBigOP_of_eventually_ae_le (C := 1) (eventually_ge_atTop 1 |>.mono fun n hn ↦
      ae_of_all _ fun q ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos (-c)
    have h1 : |trV_μ n q| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ_pos q.1 q.2
    have hsq : (trV_μ n q) ^ 2 ≤ (n : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [abs_one, mul_one, abs_of_nonneg (by positivity)]
    exact (div_le_one (sq_pos_of_pos hn_pos)).mpr hsq
  have hh_little : IsLittleOP P (fun n q ↦ ‖h_μ n q‖ ^ 2) (fun _ ↦ 1) :=
    (isLittleOP_one_iff_tendstoInProbability P _).mpr hh_zero
  have hprod_little : IsLittleOP P
      (fun n q ↦ ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) (fun _ ↦ 1) := by
    simpa using htr_big.mul_isLittleOP hh_little
  have hstr_div : IsBigOP P (fun n q ↦
      ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) /
        (n : ℝ))
      (fun n ↦ (n : ℝ) ^ (-c)) := by
    rw [isBigOP_def] at hstr ⊢
    intro ε hε
    obtain ⟨M, hM, hev⟩ := hstr ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hcongr : (P n).real {q | M * |(n : ℝ) ^ (-c)| <
        |((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) /
          (n : ℝ)|} =
        (P n).real {q | M * |(n : ℝ) ^ (1 - c)| <
          |(p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
            ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2|} := by
      congr 1; ext q
      simp only [mem_ofPred_eq, abs_div, abs_of_nonneg hn_pos.le,
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      rw [div_eq_mul_inv, ← mul_lt_mul_iff_of_pos_right hn_pos,
        mul_assoc _ (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn_pos.ne', mul_one, mul_assoc]
      have hr : (n : ℝ) ^ (-c) * (n : ℝ) = (n : ℝ) ^ (1 - c) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      rw [hr]
    rw [hcongr]
    exact hn
  have hstr_little : IsLittleOP P (fun n q ↦
      (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
        ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) (fun _ ↦ 1) := by
    have heq : (fun n q ↦ (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
        ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) =
        fun n q ↦ ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
          ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) / (n : ℝ) := by
      funext n q; ring
    rw [heq]
    exact hstr_div.isLittleOP_one_of_tendsto
      ((tendsto_rpow_neg_atTop hc0).comp tendsto_natCast_atTop_atTop)
  have hp_psi_little : IsLittleOP P
      (fun n q ↦ (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ))) (fun _ ↦ 1) := by
    simpa using hstr_little.add hprod_little
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  let δ_psi : ℝ := (psiSupNorm ρ) ^ 2 * η * (1 - γ) / 4
  have hδ_psi : 0 < δ_psi := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    dsimp [δ_psi]; positivity
  let δ : ℝ := (γ / 2) * δ_psi
  have hδ : 0 < δ := mul_pos (half_pos hγ0) hδ_psi
  have hp_lo : ∀ᶠ n : ℕ in atTop, γ / 2 < (p n : ℝ) / (n : ℝ) :=
    hp.eventually (lt_mem_nhds (by linarith))
  have hp_hi : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / (n : ℝ) ≤ (1 + 3 * γ) / 4 :=
    (hp.eventually (gt_mem_nhds (by linarith : γ < (1 + 3 * γ) / 4))).mono fun _ h ↦ h.le
  have hpsi_prob : Tendsto (fun n ↦ (P n).real {q | δ_psi < ‖ψ_μ n q‖ ^ 2 / (n : ℝ)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((isLittleOP_def _ _ _).mp hp_psi_little δ hδ)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hp_lo, eventually_ge_atTop 1] with n hpn hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq, abs_one, mul_one] at hq ⊢
    have hpos_val : 0 < (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) :=
      mul_pos (lt_trans (half_pos hγ0) hpn) (lt_trans hδ_psi hq)
    rw [abs_of_pos hpos_val]
    exact mul_lt_mul' hpn.le hq hδ_psi.le (by linarith)
  let Bad : ∀ n, Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) := fun n ↦
    {q | δ_psi < ‖ψ_μ n q‖ ^ 2 / (n : ℝ)} ∪
    {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) - (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)}
  have hBad_tend : Tendsto (fun n ↦ (P n).real (Bad n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpsi_prob
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hPac] with n hn hPacn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
    have hae := ae_trace_smoothedJacobian_lower_bound (p := p n) hn hρ hμ_pos hη0 hcurv hPacn
    have hnull : (P n) {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) -
        (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)} = 0 := ae_iff.mp hae
    have hreal0 : (P n).real {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) -
        (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)} = 0 := by
      rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact (measureReal_union_le _ _).trans (by rw [hreal0, add_zero])
  refine tendsto_measureReal_ge_of_bad_tendsto_zero (Bad := Bad) ?_ hBad_tend
  filter_upwards [eventually_ge_atTop 1, hp_hi] with n hn hphi q hnot
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ‖ψ_μ n q‖ ^ 2 / (n : ℝ) ≤ δ_psi := by
    by_contra hlt
    exact hnot (Or.inl (not_le.mp hlt))
  have h2 : η * ((n : ℝ) - (p n : ℝ)) - (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q := by
    by_contra hno
    exact hnot (Or.inr hno)
  have hnp : (3 / 4 : ℝ) * (1 - γ) * (n : ℝ) ≤ (n : ℝ) - (p n : ℝ) := by
    have hpn_le : (p n : ℝ) ≤ (1 + 3 * γ) / 4 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hphi
    linarith
  have hpsi_bd : (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤
      (1 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) := by
    have hq_le : ‖ψ_μ n q‖ ^ 2 ≤ (n : ℝ) * δ_psi := by
      simpa [mul_comm] using (div_le_iff₀ hn_pos).mp h1
    have hM2_ne : (psiSupNorm ρ) ^ 2 ≠ 0 := (sq_pos_of_pos hM_pos).ne'
    calc (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2
        ≤ (psiSupNorm ρ) ^ (-2 : ℤ) * ((n : ℝ) * δ_psi) := by gcongr
      _ = (1 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) := by
          rw [zpow_neg, zpow_two]
          dsimp [δ_psi]
          field_simp [hM2_ne]
  have htr_lin : (1 / 2 : ℝ) * η * (1 - γ) * (n : ℝ) ≤ trV_μ n q := by
    have hηnp : (3 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) ≤ η * ((n : ℝ) - (p n : ℝ)) := by
      calc (3 / 4 : ℝ) * η * (1 - γ) * (n : ℝ)
          = η * ((3 / 4 : ℝ) * (1 - γ) * (n : ℝ)) := by ring
        _ ≤ η * ((n : ℝ) - (p n : ℝ)) := mul_le_mul_of_nonneg_left hnp hη0.le
    linarith
  have htr_div : η * (1 - γ) / 2 ≤ trV_μ n q / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hsq : (η * (1 - γ) / 2) ^ 2 ≤ (trV_μ n q / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htr_div 2
  have hconst : 2 * (lbTraceConst γ * η ^ 2) ≤ (η * (1 - γ) / 2) ^ 2 := by
    have hc_le : lbTraceConst γ ≤ (1 - γ) ^ 2 / 8 := by
      rw [lbTraceConst_def]; exact min_le_left _ _
    have h1 : 2 * (lbTraceConst γ * η ^ 2) ≤ 2 * (((1 - γ) ^ 2 / 8) * η ^ 2) := by
      gcongr
    linarith [h1]
  exact hconst.trans (hsq.trans_eq (div_pow _ _ 2))

private lemma lb_trace_smoothed_of_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {η α : ℝ} (hη0 : 0 < η) (hα : 0 < α)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {c : ℝ} (hc0 : 0 < c)
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    (hPac : ∀ᶠ n in atTop, P_ε n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hh_lim : TendstoInProbability
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ α ^ 2))
    (hstr : IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (p n : ℝ) / (n : ℝ) *
          ‖vecMap (deriv ρ)
            (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2 -
        ((jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2) ^ 2 /
          (n : ℝ)) *
          ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c))) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    let B_val := lbTraceConst γ * min (η ^ 2) ((psiSupNorm ρ) ^ 2 * η / α ^ 2)
    Tendsto (fun n ↦ (P n).real {q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2}) atTop (𝓝 1) := by
  intro μ P trV_μ B_val
  let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))
  let h_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    ridgeMEstimator ρ (μ n) q.1 q.2
  have htr_big : IsBigOP P (fun n q ↦ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2) (fun _ ↦ 1) := by
    refine isBigOP_of_eventually_ae_le (C := 1) (eventually_ge_atTop 1 |>.mono fun n hn ↦
      ae_of_all _ fun q ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos (-c)
    have h1 : |trV_μ n q| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ_pos q.1 q.2
    have hsq : (trV_μ n q) ^ 2 ≤ (n : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [abs_one, mul_one, abs_of_nonneg (by positivity)]
    exact (div_le_one (sq_pos_of_pos hn_pos)).mpr hsq
  have hh_diff_little : IsLittleOP P (fun n q ↦ ‖h_μ n q‖ ^ 2 - α ^ 2) (fun _ ↦ 1) := by
    rw [isLittleOP_one_iff_tendstoInProbability, tendstoInProbability_def]
    intro δ hδ
    simpa only [sub_zero] using (tendstoInProbability_def P _ _).mp hh_lim δ hδ
  have htr_h_diff : IsLittleOP P
      (fun n q ↦ ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * (‖h_μ n q‖ ^ 2 - α ^ 2)) (fun _ ↦ 1) := by
    simpa using htr_big.mul_isLittleOP hh_diff_little
  have hstr_div : IsBigOP P (fun n q ↦
      ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) /
        (n : ℝ))
      (fun n ↦ (n : ℝ) ^ (-c)) := by
    rw [isBigOP_def] at hstr ⊢
    intro ε hε
    obtain ⟨M, hM, hev⟩ := hstr ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hcongr : (P n).real {q | M * |(n : ℝ) ^ (-c)| <
        |((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 - ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) /
          (n : ℝ)|} =
        (P n).real {q | M * |(n : ℝ) ^ (1 - c)| <
          |(p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
            ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2|} := by
      congr 1; ext q
      simp only [mem_ofPred_eq, abs_div, abs_of_nonneg hn_pos.le,
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      rw [div_eq_mul_inv, ← mul_lt_mul_iff_of_pos_right hn_pos,
        mul_assoc _ (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn_pos.ne', mul_one, mul_assoc]
      have hr : (n : ℝ) ^ (-c) * (n : ℝ) = (n : ℝ) ^ (1 - c) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      rw [hr]
    rw [hcongr]
    exact hn
  have hstr_little : IsLittleOP P (fun n q ↦
      (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
        ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) (fun _ ↦ 1) := by
    have heq : (fun n q ↦ (p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
        ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) =
        fun n q ↦ ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
          ((trV_μ n q) ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2) / (n : ℝ) := by
      funext n q; ring
    rw [heq]
    exact hstr_div.isLittleOP_one_of_tendsto
      ((tendsto_rpow_neg_atTop hc0).comp tendsto_natCast_atTop_atTop)
  have hψ_bdd : ∀ (n : ℕ) (hn : 0 < n)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)),
      ‖ψ_μ n q‖ ^ 2 / (n : ℝ) ≤ (psiSupNorm ρ) ^ 2 := fun n hn q ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖(ψ_μ n q) i‖ ^ 2 ≤ ∑ _ : Fin n, (psiSupNorm ρ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp [ψ_μ]
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hρ.abs_deriv_le _) 2
    exact hsum.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hp_ψ_diff : IsLittleOP P
      (fun n q ↦ ((p n : ℝ) / (n : ℝ) - γ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ))) (fun _ ↦ 1) := by
    rw [isLittleOP_def]
    intro δ hδ
    have hp_tend : Tendsto (fun n : ℕ ↦ |(p n : ℝ) / (n : ℝ) - γ| * (psiSupNorm ρ) ^ 2)
        atTop (𝓝 0) := by
      simpa using ((hp.sub_const γ).abs).mul_const ((psiSupNorm ρ) ^ 2)
    have hev : ∀ᶠ n : ℕ in atTop,
        (P n).real {q | δ * |(1 : ℝ)| <
          |((p n : ℝ) / (n : ℝ) - γ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ))|} = 0 := by
      filter_upwards [hp_tend.eventually (Iic_mem_nhds hδ), eventually_ge_atTop 1] with n hpn hn1
      have hsub_empty : {q | δ * |(1 : ℝ)| <
          |((p n : ℝ) / (n : ℝ) - γ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ))|} = ∅ := by
        ext q
        have hnn : 0 ≤ ‖ψ_μ n q‖ ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, abs_one, mul_one, not_lt, abs_mul,
          abs_of_nonneg hnn]
        have hle1 : |(p n : ℝ) / (n : ℝ) - γ| * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) ≤
            |(p n : ℝ) / (n : ℝ) - γ| * (psiSupNorm ρ) ^ 2 :=
          mul_le_mul_of_nonneg_left (hψ_bdd n hn1 q) (abs_nonneg _)
        exact hle1.trans hpn
      rw [hsub_empty]
      simp
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hcomb_eq : (fun n q ↦ γ * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
      ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * α ^ 2) =
      fun n q ↦ (((p n : ℝ) / (n : ℝ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
          ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) +
        ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * (‖h_μ n q‖ ^ 2 - α ^ 2)) -
        ((p n : ℝ) / (n : ℝ) - γ) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) := by
    funext n q; ring
  have hcomb : IsLittleOP P (fun n q ↦ γ * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
      ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * α ^ 2) (fun _ ↦ 1) := by
    rw [hcomb_eq]
    exact (hstr_little.add htr_h_diff).sub hp_ψ_diff
  have hcomb_div : IsLittleOP P (fun n q ↦
      (γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) - (trV_μ n q) ^ 2 / (n : ℝ) ^ 2) (fun _ ↦ 1) := by
    have heq : (fun n q ↦ (γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
        (trV_μ n q) ^ 2 / (n : ℝ) ^ 2) =
        fun n q ↦ (α ^ 2)⁻¹ * (γ * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) -
          ((trV_μ n q) ^ 2 / (n : ℝ) ^ 2) * α ^ 2) := by
      funext n q
      have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'
      field_simp [hα2]
    rw [heq]
    have hα2_pos : 0 < (α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hα)
    rw [isLittleOP_def] at hcomb ⊢
    intro δ hδ
    have h1 := hcomb (δ / (α ^ 2)⁻¹) (div_pos hδ hα2_pos)
    refine h1.congr fun n ↦ ?_
    congr 1; ext q
    simp only [mem_ofPred_eq, abs_one, mul_one, abs_mul, abs_of_pos hα2_pos]
    rw [← div_lt_iff₀' hα2_pos]
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  let δ_psi : ℝ := (psiSupNorm ρ) ^ 2 * η * (1 - γ) / 4
  have hδ_psi : 0 < δ_psi := by dsimp [δ_psi]; positivity [sub_pos.mpr hγ1]
  let δ₀ : ℝ := γ * (psiSupNorm ρ) ^ 2 * η * (1 - γ) / (8 * α ^ 2)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity [sub_pos.mpr hγ1]
  have hp_hi : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / (n : ℝ) ≤ (1 + 3 * γ) / 4 :=
    (hp.eventually (gt_mem_nhds (by linarith : γ < (1 + 3 * γ) / 4))).mono fun _ h ↦ h.le
  let Bad : ∀ n, Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) := fun n ↦
    {q | δ₀ < |(γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) - (trV_μ n q) ^ 2 / (n : ℝ) ^ 2|} ∪
    {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) - (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)}
  have hBad_tend : Tendsto (fun n ↦ (P n).real (Bad n)) atTop (𝓝 0) := by
    have hleft : Tendsto (fun n ↦ (P n).real {q | δ₀ <
        |(γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) - (trV_μ n q) ^ 2 / (n : ℝ) ^ 2|})
        atTop (𝓝 0) := by
      simpa using (isLittleOP_def _ _ _).mp hcomb_div δ₀ hδ₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hleft
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hPac] with n hn hPacn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
    have hae := ae_trace_smoothedJacobian_lower_bound (p := p n) hn hρ hμ_pos hη0 hcurv hPacn
    have hnull : (P n) {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) -
        (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)} = 0 := ae_iff.mp hae
    have hreal0 : (P n).real {q | ¬ (η * ((n : ℝ) - (p n : ℝ)) -
        (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q)} = 0 := by
      rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact (measureReal_union_le _ _).trans (by rw [hreal0, add_zero])
  refine tendsto_measureReal_ge_of_bad_tendsto_zero (Bad := Bad) ?_ hBad_tend
  filter_upwards [eventually_ge_atTop 1, hp_hi] with n hn hphi q hnot
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herr : |(γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) - (trV_μ n q) ^ 2 / (n : ℝ) ^ 2| ≤ δ₀ := by
    by_contra hlt
    exact hnot (Or.inl (not_le.mp hlt))
  have hcurv_q : η * ((n : ℝ) - (p n : ℝ)) -
      (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤ trV_μ n q := by
    by_contra hno
    exact hnot (Or.inr hno)
  rcases le_or_gt (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) δ_psi with hψ_le | hψ_gt
  · have hnp : (3 / 4 : ℝ) * (1 - γ) * (n : ℝ) ≤ (n : ℝ) - (p n : ℝ) := by
      have hpn_le : (p n : ℝ) ≤ (1 + 3 * γ) / 4 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hphi
      linarith
    have hpsi_bd : (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2 ≤
        (1 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) := by
      have hq_le : ‖ψ_μ n q‖ ^ 2 ≤ (n : ℝ) * δ_psi := by
        simpa [mul_comm] using (div_le_iff₀ hn_pos).mp hψ_le
      have hM2_ne : (psiSupNorm ρ) ^ 2 ≠ 0 := (sq_pos_of_pos hM_pos).ne'
      calc (psiSupNorm ρ) ^ (-2 : ℤ) * ‖ψ_μ n q‖ ^ 2
          ≤ (psiSupNorm ρ) ^ (-2 : ℤ) * ((n : ℝ) * δ_psi) := by gcongr
        _ = (1 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) := by
            rw [zpow_neg, zpow_two]
            dsimp [δ_psi]
            field_simp [hM2_ne]
    have htr_lin : (1 / 2 : ℝ) * η * (1 - γ) * (n : ℝ) ≤ trV_μ n q := by
      have hηnp : (3 / 4 : ℝ) * η * (1 - γ) * (n : ℝ) ≤ η * ((n : ℝ) - (p n : ℝ)) := by
        calc (3 / 4 : ℝ) * η * (1 - γ) * (n : ℝ)
            = η * ((3 / 4 : ℝ) * (1 - γ) * (n : ℝ)) := by ring
          _ ≤ η * ((n : ℝ) - (p n : ℝ)) := mul_le_mul_of_nonneg_left hnp hη0.le
      linarith
    have htr_div : η * (1 - γ) / 2 ≤ trV_μ n q / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      linarith
    have hsq : (η * (1 - γ) / 2) ^ 2 ≤ (trV_μ n q / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htr_div 2
    have hc_le : lbTraceConst γ ≤ (1 - γ) ^ 2 / 8 := by
      rw [lbTraceConst_def]; exact min_le_left _ _
    have hB_le : B_val ≤ lbTraceConst γ * η ^ 2 := by
      dsimp [B_val]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (lbTraceConst_pos hγ0 hγ1).le
    have hconst : 2 * B_val ≤ (η * (1 - γ) / 2) ^ 2 := by
      have h1 : 2 * (lbTraceConst γ * η ^ 2) ≤ 2 * (((1 - γ) ^ 2 / 8) * η ^ 2) := by gcongr
      linarith [hB_le, h1]
    calc 2 * B_val ≤ (η * (1 - γ) / 2) ^ 2 := hconst
      _ ≤ (trV_μ n q / (n : ℝ)) ^ 2 := hsq
      _ = (trV_μ n q) ^ 2 / (n : ℝ) ^ 2 := div_pow _ _ 2
  · have htr_ge : (γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) - δ₀ ≤
        (trV_μ n q) ^ 2 / (n : ℝ) ^ 2 := by
      linarith [(abs_le.mp herr).2]
    have hmain : (γ / α ^ 2) * δ_psi - δ₀ ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2 := by
      have hle : (γ / α ^ 2) * δ_psi ≤ (γ / α ^ 2) * (‖ψ_μ n q‖ ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hψ_gt.le (by positivity)
      linarith
    have hc_le : lbTraceConst γ ≤ γ * (1 - γ) / 16 := by
      rw [lbTraceConst_def]; exact min_le_right _ _
    have hB_le : B_val ≤ lbTraceConst γ * ((psiSupNorm ρ) ^ 2 * η / α ^ 2) := by
      dsimp [B_val]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (lbTraceConst_pos hγ0 hγ1).le
    have hdiff_eq : (γ / α ^ 2) * δ_psi - δ₀ =
        2 * ((γ * (1 - γ) / 16) * ((psiSupNorm ρ) ^ 2 * η / α ^ 2)) := by
      dsimp [δ_psi, δ₀]
      have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'
      field_simp [hα2]
      ring
    have hconst : 2 * B_val ≤ (γ / α ^ 2) * δ_psi - δ₀ := by
      rw [hdiff_eq]
      have h1 : 2 * (lbTraceConst γ * ((psiSupNorm ρ) ^ 2 * η / α ^ 2)) ≤
          2 * ((γ * (1 - γ) / 16) * ((psiSupNorm ρ) ^ 2 * η / α ^ 2)) := by
        gcongr
      linarith [hB_le, h1]
    exact hconst.trans hmain

private lemma lb_trace_of_smoothed_to_unreg {p : ℕ → ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {c : ℝ}
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    {B_val : ℝ} (hB_pos : 0 < B_val)
    (hlb_μ : let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
      let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
      let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
      Tendsto (fun n ↦ (P n).real {q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2})
        atTop (𝓝 1))
    (hdiff_sq : let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
      let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
      let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
      let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
      IsLittleOP P (fun n q ↦ (trV_0 n q) ^ 2 - (trV_μ n q) ^ 2) (fun n ↦ (n : ℝ) ^ 2)) :
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    Tendsto (fun n ↦ (P n).real {q | B_val ≤ (trV_0 n q) ^ 2 / (n : ℝ) ^ 2}) atTop (𝓝 1) := by
  intro P trV_0
  let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
  let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
  let Bad1 : ∀ n, Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) := fun n ↦
    {q | ¬ (2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2)}
  let Bad2 : ∀ n, Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) := fun n ↦
    {q | B_val * |(n : ℝ) ^ 2| < |(trV_0 n q) ^ 2 - (trV_μ n q) ^ 2|}
  have hBad1_tend : Tendsto (fun n ↦ (P n).real (Bad1 n)) atTop (𝓝 0) := by
    have hcomp : ∀ᶠ n : ℕ in atTop,
        (P n).real (Bad1 n) = 1 - (P n).real {q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2} := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
      have hm : Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
          (trV_μ n q) ^ 2 / (n : ℝ) ^ 2) :=
        ((measurable_ridgeJacobianTrace hρ hμ_pos).pow_const 2).div_const ((n : ℝ) ^ 2)
      have hset : MeasurableSet {q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2} :=
        measurableSet_le measurable_const hm
      have hcompl : Bad1 n = ({q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2})ᶜ := rfl
      rw [hcompl, measureReal_compl hset, probReal_univ]
    have ht0 : Tendsto (fun n ↦ 1 - (P n).real {q | 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2})
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlb_μ
    exact ht0.congr' (hcomp.mono fun _ h ↦ h.symm)
  have hBad2_tend : Tendsto (fun n ↦ (P n).real (Bad2 n)) atTop (𝓝 0) :=
    (isLittleOP_def _ _ _).mp hdiff_sq B_val hB_pos
  have hBad_tend : Tendsto (fun n ↦ (P n).real (Bad1 n ∪ Bad2 n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hBad1_tend.add hBad2_tend) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    exact measureReal_union_le _ _
  refine tendsto_measureReal_ge_of_bad_tendsto_zero (Bad := fun n ↦ Bad1 n ∪ Bad2 n)
    ?_ hBad_tend
  filter_upwards [eventually_ge_atTop 1] with n hn q hnot
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have h1 : 2 * B_val ≤ (trV_μ n q) ^ 2 / (n : ℝ) ^ 2 := by
    by_contra hno
    exact hnot (Or.inl hno)
  have h2 : |(trV_0 n q) ^ 2 - (trV_μ n q) ^ 2| ≤ B_val * (n : ℝ) ^ 2 := by
    by_contra hlt
    have hlt' : B_val * |(n : ℝ) ^ 2| < |(trV_0 n q) ^ 2 - (trV_μ n q) ^ 2| := by
      rw [abs_of_nonneg hn2_pos.le]
      exact not_le.mp hlt
    exact hnot (Or.inr hlt')
  have h3 : (trV_μ n q) ^ 2 / (n : ℝ) ^ 2 - (trV_0 n q) ^ 2 / (n : ℝ) ^ 2 ≤ B_val := by
    have hsub : (trV_μ n q) ^ 2 - (trV_0 n q) ^ 2 ≤ B_val * (n : ℝ) ^ 2 := by
      linarith [(abs_le.mp h2).1]
    have hdiv := div_le_div_of_nonneg_right hsub hn2_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hn2_pos.ne'] at hdiv
    exact hdiv
  linarith

private lemma isLittleOP_sq_sub_rev_rpow_two {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {f g : ∀ n, Ω n → ℝ} {a : ℝ} (ha : a ≤ 2)
    (h : IsLittleOP P (fun n q ↦ (f n q) ^ 2 - (g n q) ^ 2) (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP P (fun n q ↦ (g n q) ^ 2 - (f n q) ^ 2) (fun n ↦ (n : ℝ) ^ 2) := by
  rw [isLittleOP_def] at h ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq] at hq ⊢
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_le : |(n : ℝ) ^ a| ≤ |(n : ℝ) ^ 2| := by
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 ha
  rw [abs_sub_comm] at hq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hδ.le) hq

/-- **Lower bound on the Jacobian trace (CGMT/vanishing-smoothness form)**: for `c = 1 / 4`,
`σ n → 0` with `n ^ (-1 / 8 : ℝ) ≤ σ n` eventually, and `F_smooth = logDensityMeasure φ`,
`(tr[V₀] / n)^2` is bounded away from zero with probability tending to `1`, covering both
`F_tilde = δ₀` and `F_tilde ≠ δ₀`. -/
theorem lm_lb_trace_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {η : ℝ} (hη0 : 0 < η)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hσ_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-1 / 8 : ℝ) ≤ σ n)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n)
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    let B_cgmt := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
      (lbTraceConst γ * η ^ 2)
      (lbTraceConst γ * min (η ^ 2) ((psiSupNorm ρ) ^ 2 * η / (systemAlpha ρ F_tilde γ) ^ 2))
    0 < B_cgmt ∧ Tendsto (fun n ↦ (P n).real {q | B_cgmt ≤ (trV_0 n q) ^ 2 / (n : ℝ) ^ 2})
      atTop (𝓝 1) := by
  intro P trV_0 B_cgmt
  have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hc1_le : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have hc1_lt : (1 / 4 : ℝ) < 1 := by norm_num
  have hσ_ne : ∀ᶠ n : ℕ in atTop, σ n ≠ 0 := by
    filter_upwards [hσ_lb, eventually_ge_atTop 1] with n hn_lb hn1
    have hpos : 0 < (n : ℝ) ^ (-1 / 8 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
    exact (hpos.trans_le hn_lb).ne'
  have hPac : ∀ᶠ n : ℕ in atTop, cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hσ_ne.mono fun n hne ↦ absContinuous_cgmtNoiseMeasure F_tilde (logDensityMeasure φ)
      (logDensityMeasure_absolutelyContinuous φ) hne n
  have hh := lm_h_diff_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ) hc0 hσ hmeas
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt n))
  have hstr := lm_str_smoothed_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ)
    (logDensityMeasure_absolutelyContinuous φ) hc0 hc1_le hσ_ne hσ
  have hσ_lb' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ) / 2) ≤ σ n := by
    convert hσ_lb using 2
    norm_num
  have hvan := lemma_vanishing hγ0 hγ1 hp hρ hφ hB F_tilde hc0 hc1_lt hσ hσ_lb' hmeas hopt
  have hdiff_sq := hvan.2.2
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hc_pos : 0 < lbTraceConst γ := lbTraceConst_pos hγ0 hγ1
  by_cases hF : F_tilde = Measure.dirac 0
  · have hB_eq : B_cgmt = lbTraceConst γ * η ^ 2 := by simp [B_cgmt, hF]
    have hB_pos : 0 < B_cgmt := by rw [hB_eq]; positivity
    have hα0 : (@ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
        0 (systemAlpha ρ F_tilde γ)) ^ 2 = 0 := by
      simp [hF]
    have hhh0 : TendstoInProbability P
        (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-(1 / 4 : ℝ))) q.1 q.2‖ ^ 2)
        (fun _ ↦ 0) := by
      simpa only [hα0] using hh.2.1
    have hlb_μ := lb_trace_smoothed_of_dirac hγ0 hγ1 hp hρ hη0 hcurv hc0 hPac hhh0 hstr
    refine ⟨hB_pos, ?_⟩
    rw [hB_eq]
    exact lb_trace_of_smoothed_to_unreg hρ (by positivity) hlb_μ hdiff_sq
  · have hB_eq : B_cgmt =
        lbTraceConst γ * min (η ^ 2) ((psiSupNorm ρ) ^ 2 * η / (systemAlpha ρ F_tilde γ) ^ 2) := by
      simp [B_cgmt, hF]
    have huniq := existsUnique_systemSol_of_ne_dirac hγ0 hγ1 hρ F_tilde hF
    have hsol := isMEstimatorSystemSol_systemSol huniq.exists
    have hα_pos : 0 < systemAlpha ρ F_tilde γ := (isMEstimatorSystemSol_iff.mp hsol).1
    have hB_pos : 0 < B_cgmt := by
      rw [hB_eq]
      exact mul_pos hc_pos (lt_min (sq_pos_of_pos hη0) (by positivity))
    have hα_eq : (@ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
        0 (systemAlpha ρ F_tilde γ)) ^ 2 = (systemAlpha ρ F_tilde γ) ^ 2 := by
      simp [hF]
    have hhh_lim : TendstoInProbability P
        (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-(1 / 4 : ℝ))) q.1 q.2‖ ^ 2)
        (fun _ ↦ (systemAlpha ρ F_tilde γ) ^ 2) := by
      simpa only [hα_eq] using hh.2.1
    have hlb_μ := lb_trace_smoothed_of_pos hγ0 hγ1 hp hρ hη0 hα_pos hcurv hc0 hPac hhh_lim hstr
    refine ⟨hB_pos, ?_⟩
    rw [hB_eq]
    exact lb_trace_of_smoothed_to_unreg hρ (hB_eq ▸ hB_pos) hlb_μ hdiff_sq

/-- **Lower bound on the Jacobian trace (`\label{lm:lb_trace}`, `main.tex:1744-1815`)** with
explicit curvature constant `η > 0`: under `AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, and
`η ≤ ψ(x)^2 / ‖ψ‖_∞^2 + ψ'(x)` a.e.,
`ℙ((tr[V] / n)^2 ≥ lbTraceConst γ * min (η^2) (‖ψ‖_∞^2 η / α^2)) → 1`. -/
theorem lm_lb_trace
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {η : ℝ} (hη0 : 0 < η)
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    let B_val := lbTraceConst γ * min (η ^ 2)
      ((psiSupNorm ρ) ^ 2 * η / (systemAlpha ρ F_eps γ) ^ 2)
    0 < B_val ∧ Tendsto (fun n ↦ (P n).real {q | B_val ≤ (trV_0 n q) ^ 2 / (n : ℝ) ^ 2})
      atTop (𝓝 1) := by
  intro P trV_0 B_val
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hc1_le : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have hc1_lt : (1 / 4 : ℝ) < 1 := by norm_num
  have hPac : ∀ᶠ n : ℕ in atTop, iidNoiseMeasure F_eps n ≪
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Eventually.of_forall fun n ↦ absContinuous_iidNoiseMeasure hnoise n
  have hh := lm_h_diff hγ0 hγ1 hp hρ hnoise hc0 hmeas
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt n))
  have hstr := lm_str_smoothed hγ0 hγ1 hp hρ hnoise hc0 hc1_le
  have hdiffV := lm_diff_V hγ0 hγ1 hp hρ hnoise hc0 hc1_lt hmeas hopt
  have huniq := rm_system_condition_satisfied hγ0 hγ1 hρ hnoise
  have hsol := isMEstimatorSystemSol_systemSol huniq.exists
  have hα_pos : 0 < systemAlpha ρ F_eps γ := (isMEstimatorSystemSol_iff.mp hsol).1
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hc_pos : 0 < lbTraceConst γ := lbTraceConst_pos hγ0 hγ1
  have hB_pos : 0 < B_val :=
    mul_pos hc_pos (lt_min (sq_pos_of_pos hη0) (by positivity))
  have hlb_μ := lb_trace_smoothed_of_pos hγ0 hγ1 hp hρ hη0 hα_pos hcurv hc0 hPac hh.2.1 hstr
  have hdiff_sq := isLittleOP_sq_sub_rev_rpow_two (by norm_num : 2 - (1 / 4 : ℝ) / 2 ≤ 2) hdiffV.2
  exact ⟨hB_pos, lb_trace_of_smoothed_to_unreg hρ hB_pos hlb_μ hdiff_sq⟩

/-- Existential convenience wrapper for `lm_lb_trace` extracting `η` from
`hρ.curvatureLowerBound`. -/
theorem lm_lb_trace_exists
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    ∃ B_val : ℝ, 0 < B_val ∧
      Tendsto (fun n ↦ (P n).real {q | B_val ≤ (trV_0 n q) ^ 2 / (n : ℝ) ^ 2}) atTop (𝓝 1) := by
  obtain ⟨η, hη0, hcurv⟩ := hρ.curvatureLowerBound
  exact ⟨_, lm_lb_trace hγ0 hγ1 hp hρ hη0 hcurv hnoise hmeas hopt⟩

end TraceLowerBound

end Papers.arxiv_2312_13257

end
