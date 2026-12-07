module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2311_00874.IterateBounds

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Sequences

/-!
# Almost-Sure and In-Expectation Convergence of the Random Incremental Penalty Method

Almost-sure, $L^1(\mathbb{P})$, and expectation convergence and boundedness for
`randIncrementalIter` on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00874.lem_polyak`, `Papers.arxiv_2311_00874.lem_polyak_shifted`:
  Robbins–Siegmund nonnegative almost-supermartingale convergence (Lemma 7) and shifted form.
- `Papers.arxiv_2311_00874.lem_opt_ae`, `Papers.arxiv_2311_00874.lem_opt_l1`: almost-sure
  and repaired $L^1(\mathbb{P})$ / $L^2(\mathbb{P})$ constrained Fejér convergence (Lemma 8).
- `Papers.arxiv_2311_00874.condExp_lem_key`: conditional expectation $\rho$-blended Lyapunov
  inequality.
- `Papers.arxiv_2311_00874.prop_convergence`,
  `Papers.arxiv_2311_00874.boundedIterSubgrad_samplePath`: almost-sure, $L^1(\mathbb{P})$, and
  expectation convergence, sample-path boundedness, and uniform $L^2(\mathbb{P})$ boundedness
  (Proposition 3).
- `Papers.arxiv_2311_00874.lem_opt_disjoint_weights_counterexample`,
  `Papers.arxiv_2311_00874.lem_opt_l1_counterexample`,
  `Papers.arxiv_2311_00874.prop_convergence_uniform_bound_counterexample`: counterexamples to
  unlinked weights, un-repaired $L^1$ convergence, and deterministic uniform iterate boundedness.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`, Section 4.2):
- Lemma 7: `lem_polyak`, `lem_polyak_shifted`.
- Lemma 8: `lem_opt_ae`, `lem_opt_l1`, `lem_opt_disjoint_weights_counterexample`,
  `lem_opt_l1_counterexample`.
- Proposition 3 and uniform subgradient bound: `condExp_lem_key`,
  `prop_convergence`, `boundedIterSubgrad_samplePath`,
  `prop_convergence_uniform_bound_counterexample`.

## Formalization notes

1. In Lemma 8 (lines 869–884), `Z_k` on line 878 is a typo for `Z`; separate divergence
   of `b_k` and `b'_k` without $\sum_k \min(b_k, b'_k) = \infty$ admits oscillation
   (`lem_opt_disjoint_weights_counterexample`); and $L^1$ convergence fails under a.s.-only
   $\sum_k c_k < \infty$ (`lem_opt_l1_counterexample`), repaired under deterministic summable
   `aSeq` and summable $\mathbb{E}[c_k]$, from which `lem_opt_l1` proves both uniform $L^2$
   boundedness and $L^1$ convergence.
2. In Proposition 3 (lines 949–952), under an $L^2(\mathbb{P})$ initial iterate
   $x_1$, a deterministic scalar bound $\|x_k(\omega)\| \le M$ fails already at $k = 1$
   (`prop_convergence_uniform_bound_counterexample`), repaired to a.s. sample-path boundedness and
   uniform $L^2(\mathbb{P})$ boundedness while preserving almost-sure, $L^1$, and expectation
   convergence (`prop_convergence`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-- Nonnegative almost-supermartingale convergence (`lem-polyak`). -/
theorem lem_polyak {Ω : Type*} {mΩ : MeasurableSpace Ω} {v u α β : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] (hv_adp : StronglyAdapted ℱ v)
    (hu_adp : StronglyAdapted ℱ u) (hα_adp : StronglyAdapted ℱ α) (hβ_adp : StronglyAdapted ℱ β)
    (hv_int : ∀ k, Integrable (v k) P) (hv_nn : ∀ k, 0 ≤ᵐ[P] v k) (hu_nn : ∀ k, 0 ≤ᵐ[P] u k)
    (hα_nn : ∀ k, 0 ≤ᵐ[P] α k) (hβ_nn : ∀ k, 0 ≤ᵐ[P] β k)
    (hα_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ α k ω)) (hβ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ β k ω))
    (hstep : ∀ k, P[v (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + α k ω) * v k ω - u k ω + β k ω) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ u k ω)) ∧
      ∀ᵐ ω ∂P, ∃ vLim ≥ 0, Tendsto (fun k ↦ v k ω) atTop (𝓝 vLim) :=
  (isAlmostSupermartingale_iff.mpr ⟨hv_adp, hα_adp, hu_adp, hβ_adp, hv_int, hv_nn, hα_nn, hu_nn,
    hβ_nn, hstep⟩).ae_summable_and_exists_tendsto hα_sum hβ_sum

/-- Shifted-index form of `lem_polyak` starting at an arbitrary time index $k_0 \ge 0$. -/
theorem lem_polyak_shifted {Ω : Type*} {mΩ : MeasurableSpace Ω} {v u α β : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] (k₀ : ℕ)
    (hv_adp : ∀ k, k₀ ≤ k → StronglyMeasurable[ℱ k] (v k))
    (hu_adp : ∀ k, k₀ ≤ k → StronglyMeasurable[ℱ k] (u k))
    (hα_adp : ∀ k, k₀ ≤ k → StronglyMeasurable[ℱ k] (α k))
    (hβ_adp : ∀ k, k₀ ≤ k → StronglyMeasurable[ℱ k] (β k))
    (hv_int : ∀ k, k₀ ≤ k → Integrable (v k) P) (hv_nn : ∀ k, k₀ ≤ k → 0 ≤ᵐ[P] v k)
    (hu_nn : ∀ k, k₀ ≤ k → 0 ≤ᵐ[P] u k) (hα_nn : ∀ k, k₀ ≤ k → 0 ≤ᵐ[P] α k)
    (hβ_nn : ∀ k, k₀ ≤ k → 0 ≤ᵐ[P] β k) (hα_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ α (n + k₀) ω))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β (n + k₀) ω))
    (hstep : ∀ k, k₀ ≤ k → P[v (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + α k ω) * v k ω - u k ω + β k ω) :
    (∀ᵐ ω ∂P, Summable (fun n ↦ u (n + k₀) ω)) ∧
      ∀ᵐ ω ∂P, ∃ vLim ≥ 0, Tendsto (fun k ↦ v k ω) atTop (𝓝 vLim) := by
  let ℱs : Filtration ℕ mΩ := ⟨fun n ↦ ℱ (n + k₀),
    fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij k₀), fun n ↦ ℱ.le (n + k₀)⟩
  have hle := Nat.le_add_left k₀
  have hrs := lem_polyak (ℱ := ℱs) (P := P) (v := fun n ↦ v (n + k₀)) (u := fun n ↦ u (n + k₀))
    (α := fun n ↦ α (n + k₀)) (β := fun n ↦ β (n + k₀)) (fun n ↦ hv_adp _ (hle n))
    (fun n ↦ hu_adp _ (hle n)) (fun n ↦ hα_adp _ (hle n)) (fun n ↦ hβ_adp _ (hle n))
    (fun n ↦ hv_int _ (hle n)) (fun n ↦ hv_nn _ (hle n)) (fun n ↦ hu_nn _ (hle n))
    (fun n ↦ hα_nn _ (hle n)) (fun n ↦ hβ_nn _ (hle n)) hα_sum hβ_sum
    (fun n ↦ by simpa only [Nat.succ_add] using hstep (n + k₀) (hle n))
  exact ⟨hrs.1, hrs.2.mono fun _ ⟨vLim, hv0, ht⟩ ↦
    ⟨vLim, hv0, (tendsto_add_atTop_iff_nat k₀).mp ht⟩⟩

private lemma exists_subseq_tendsto_zero_of_weighted_summable {w e : ℕ → ℝ}
    (hw_nn : ∀ k, 1 ≤ k → 0 ≤ w k) (he_nn : ∀ k, 1 ≤ k → 0 ≤ e k)
    (hw_div : ¬ Summable (fun k ↦ w (k + 1))) (hwe_sum : Summable (fun k ↦ w (k + 1) * e (k + 1))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ ℓ, 1 ≤ ψ ℓ) ∧ Tendsto (fun ℓ ↦ e (ψ ℓ)) atTop (𝓝 0) := by
  have hcl : MapClusterPt 0 atTop (fun k ↦ e (k + 1)) :=
    Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr fun ε hε ↦ by
      rw [frequently_atTop]; intro N; by_contra! hge; refine hw_div ?_
      have hbd := Summable.of_norm_bounded_eventually_nat (f := fun k ↦ ε * w (k + 1)) hwe_sum <| by
        filter_upwards [Ici_mem_atTop N] with k hk; have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
        have hε_le : ε ≤ e (k + 1) := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (he_nn _ hk1)] using hge k hk
        rw [Real.norm_of_nonneg (mul_nonneg hε.le (hw_nn _ hk1)), mul_comm]
        exact mul_le_mul_of_nonneg_left hε_le (hw_nn _ hk1)
      simpa only [inv_mul_cancel_left₀ hε.ne'] using hbd.mul_left ε⁻¹
  obtain ⟨θ, hθ, ht⟩ := Filter.subseq_tendsto_of_neBot (f := 𝓝 0) (mapClusterPt_def.mp hcl).neBot
  exact ⟨fun ℓ ↦ θ ℓ + 1, fun _ _ hab ↦ Nat.add_lt_add_right (hθ hab) 1,
    fun _ ↦ Nat.le_add_left 1 _, ht⟩

private lemma pathwise_tendsto_optimalSet {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cont : Continuous φ) {Z D : Set (EuclideanSpace ℝ (Fin n))} (hZ_cl : IsClosed Z)
    (hZ_cv : Convex ℝ Z) (hD_clos : optimalSet φ Z ⊆ closure D) {z₀ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : z₀ ∈ optimalSet φ Z) {z : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → ℝ}
    (hw_nn : ∀ k, 1 ≤ k → 0 ≤ w k) (hw_div : ¬ Summable (fun k ↦ w (k + 1)))
    (hsum : Summable (fun k ↦ w (k + 1) *
      ((φ (euclideanProj Z (z (k + 1))) - optimalValue φ Z) + Metric.infDist (z (k + 1)) Z)))
    (hconv_z₀ : ∃ r₀ ≥ 0, Tendsto (fun k ↦ ‖z k - z₀‖ ^ 2) atTop (𝓝 r₀))
    (hconv_D : ∀ d ∈ D, ∃ rd ≥ 0, Tendsto (fun k ↦ ‖z k - d‖ ^ 2) atTop (𝓝 rd)) :
    (∃ zStar ∈ optimalSet φ Z, Tendsto z atTop (𝓝 zStar)) ∧ ∃ M₀ > 0, ∀ k, 1 ≤ k → ‖z k‖ ≤ M₀ := by
  have hZ_ne : Z.Nonempty := ⟨z₀, (mem_optimalSet_iff.mp hz₀).1⟩
  have hf_nn : ∀ k, 0 ≤ φ (euclideanProj Z (z k)) - optimalValue φ Z := fun k ↦
    sub_nonneg.mpr (optimalValue_le_of_mem hz₀ (euclideanProj_mem hZ_ne hZ_cl hZ_cv (z k)))
  obtain ⟨ψ, hψ_mono, hψ_ge1, hψ_lim⟩ := exists_subseq_tendsto_zero_of_weighted_summable hw_nn
    (fun k _ ↦ add_nonneg (hf_nn k) Metric.infDist_nonneg) hw_div hsum
  have hψ_f := squeeze_zero (fun ℓ ↦ hf_nn (ψ ℓ))
    (fun _ ↦ le_add_of_nonneg_right Metric.infDist_nonneg) hψ_lim
  have hψ_dist := squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun ℓ ↦ le_add_of_nonneg_left (hf_nn (ψ ℓ))) hψ_lim
  rcases hconv_z₀ with ⟨r₀, _, htend_z₀⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_z₀ 1 zero_lt_one
  let M₀ : ℝ := max (Real.sqrt (r₀ + 1) + ‖z₀‖ + 1) ((∑ j ∈ Finset.Icc 1 K, ‖z j‖) + 1)
  have hbdd : ∀ k, 1 ≤ k → ‖z k‖ ≤ M₀ := fun k hk ↦ by
    by_cases hkK : k ≤ K
    · exact ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j))
        (Finset.mem_Icc.mpr ⟨hk, hkK⟩)).trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_max_right _ _)
    · have hlt : |‖z k - z₀‖ ^ 2 - r₀| < 1 := by
        simpa only [Real.dist_eq] using hK k (Nat.le_of_not_ge hkK)
      have hsq : ‖z k - z₀‖ ^ 2 ≤ r₀ + 1 := by linarith [(abs_lt.mp hlt).2]
      have hnorm : ‖z k - z₀‖ ≤ Real.sqrt (r₀ + 1) := Real.le_sqrt_of_sq_le hsq
      have htri : ‖z k‖ ≤ ‖z k - z₀‖ + ‖z₀‖ := by
        calc ‖z k‖ = ‖(z k - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖z k - z₀‖ + ‖z₀‖ := norm_add_le _ _
      exact ((htri.trans (add_le_add hnorm le_rfl)).trans
        (le_add_of_nonneg_right zero_le_one)).trans (le_max_left _ _)
  obtain ⟨zTilde, _, χ, hχ_mono, hθ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀).tendsto_subseq fun ℓ ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbdd (ψ ℓ) (hψ_ge1 ℓ)
  have hproj_tend := ((continuous_euclideanProj Z).tendsto zTilde).comp hθ_tend
  have hnorm_zero : Tendsto (fun m ↦ ‖z (ψ (χ m)) - euclideanProj Z (z (ψ (χ m)))‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_sub_euclideanProj_eq_infDist hZ_ne hZ_cl hZ_cv] using
      hψ_dist.comp hχ_mono.tendsto_atTop
  have hzTilde_proj : euclideanProj Z zTilde = zTilde := (sub_eq_zero.mp (norm_eq_zero.mp
    (tendsto_nhds_unique (hθ_tend.sub hproj_tend).norm hnorm_zero))).symm
  have hφ_eq : φ zTilde = optimalValue φ Z := by
    have heq := tendsto_nhds_unique (((hφ_cont.tendsto _).comp hproj_tend).sub_const _)
      (hψ_f.comp hχ_mono.tendsto_atTop)
    rw [hzTilde_proj] at heq; exact sub_eq_zero.mp heq
  have hzTilde_opt : zTilde ∈ optimalSet φ Z := mem_optimalSet_iff.mpr
    ⟨hzTilde_proj ▸ euclideanProj_mem hZ_ne hZ_cl hZ_cv zTilde,
      fun y hy ↦ hφ_eq ▸ optimalValue_le_of_mem hz₀ hy⟩
  refine ⟨⟨zTilde, hzTilde_opt, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩,
    M₀, lt_of_lt_of_le (by positivity) (le_max_left _ _), hbdd⟩
  obtain ⟨d, hdD, hd_dist⟩ := Metric.mem_closure_iff.mp (hD_clos hzTilde_opt) (ε / 3) (by linarith)
  rcases hconv_D d hdD with ⟨rd, _, hrd⟩
  have hrd_eq : rd = ‖zTilde - d‖ ^ 2 := tendsto_nhds_unique
    (hrd.comp (hψ_mono.comp hχ_mono).tendsto_atTop) ((hθ_tend.sub_const d).norm.pow 2)
  have hnorm_d : Tendsto (fun k ↦ ‖z k - d‖) atTop (𝓝 ‖zTilde - d‖) := by
    simpa only [Function.comp_def, hrd_eq, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto rd).comp hrd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_d (ε / 3) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_d := hN k hk; rw [Real.dist_eq] at hk_d; rw [dist_eq_norm] at hd_dist
  have htri : dist (z k) zTilde ≤ ‖z k - d‖ + ‖zTilde - d‖ := by
    rw [dist_eq_norm, norm_sub_rev zTilde d]
    calc ‖z k - zTilde‖ = ‖(z k - d) + (d - zTilde)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z k - d‖ + ‖d - zTilde‖ := norm_add_le _ _
  have h1 : ‖z k - d‖ - ‖zTilde - d‖ < ε / 3 := (abs_lt.mp hk_d).2
  linarith

/-- Almost-sure constrained stochastic Fejér convergence and sample-path boundedness (`lem-opt`). -/
theorem lem_opt_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    {Z : Set (EuclideanSpace ℝ (Fin n))} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (hZstar_ne : (optimalSet φ Z).Nonempty) {z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {a c : ℕ → Ω → ℝ} {bSeq b'Seq : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hz_adp : ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (z k)) (hz_L2 : ∀ k, 1 ≤ k → MemLp (z k) 2 P)
    (ha_adp : ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (a k))
    (hc_adp : ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (c k)) (ha_nn : ∀ k, 1 ≤ k → 0 ≤ᵐ[P] a k)
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ᵐ[P] c k) (ha_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ a (k + 1) ω))
    (hc_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ c (k + 1) ω)) (hb_nn : ∀ k, 1 ≤ k → 0 ≤ bSeq k)
    (hb'_nn : ∀ k, 1 ≤ k → 0 ≤ b'Seq k)
    (hbb'_div : ¬ Summable (fun k ↦ min (bSeq (k + 1)) (b'Seq (k + 1))))
    (hdist_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ b'Seq (k + 1) * Metric.infDist (z (k + 1) ω) Z))
    (hstep : ∀ zStar ∈ optimalSet φ Z, ∀ k, 1 ≤ k →
      P[fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + a k ω) * ‖z k ω - zStar‖ ^ 2 -
        bSeq k * (φ (euclideanProj Z (z k ω)) - optimalValue φ Z) + c k ω) :
    ∃ zLim : Ω → EuclideanSpace ℝ (Fin n), AEStronglyMeasurable zLim P ∧
      (∀ᵐ ω ∂P, zLim ω ∈ optimalSet φ Z ∧ Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω))) ∧
      ∀ᵐ ω ∂P, ∃ M₀ > 0, ∀ k, 1 ≤ k → ‖z k ω‖ ≤ M₀ := by
  obtain ⟨z₀, hz₀⟩ := hZstar_ne
  have hZ_ne : Z.Nonempty := ⟨z₀, (mem_optimalSet_iff.mp hz₀).1⟩
  have hf_nn : ∀ y, 0 ≤ φ (euclideanProj Z y) - optimalValue φ Z := fun y ↦
    sub_nonneg.mpr (optimalValue_le_of_mem hz₀ (euclideanProj_mem hZ_ne hZ_closed hZ_conv y))
  obtain ⟨D, hD_count, hD_sub, hD_clos⟩ :=
    TopologicalSpace.exists_countable_dense_subset (optimalSet φ Z)
  have hrs_at : ∀ zStar ∈ optimalSet φ Z, (∀ᵐ ω ∂P, Summable (fun k ↦
      bSeq (k + 1) * (φ (euclideanProj Z (z (k + 1) ω)) - optimalValue φ Z))) ∧
      ∀ᵐ ω ∂P, ∃ r ≥ 0, Tendsto (fun k ↦ ‖z k ω - zStar‖ ^ 2) atTop (𝓝 r) := fun zStar hzStar ↦
    lem_polyak_shifted (ℱ := ℱ) (P := P) 1 (v := fun k ω ↦ ‖z k ω - zStar‖ ^ 2)
      (u := fun k ω ↦ bSeq k * (φ (euclideanProj Z (z k ω)) - optimalValue φ Z)) (α := a) (β := c)
      (fun k hk ↦ (((hz_adp k hk).sub stronglyMeasurable_const).norm).pow 2)
      (fun k hk ↦ (((hφ_cont.comp (continuous_euclideanProj Z)).comp_stronglyMeasurable
        (hz_adp k hk)).sub stronglyMeasurable_const).const_mul (bSeq k)) ha_adp hc_adp
      (fun k hk ↦ ((hz_L2 k hk).sub (memLp_const zStar)).norm.integrable_sq)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _)
      (fun k hk ↦ Eventually.of_forall fun ω ↦ mul_nonneg (hb_nn k hk) (hf_nn (z k ω)))
      ha_nn hc_nn ha_sum hc_sum (hstep zStar hzStar)
  have hall : ∀ᵐ ω ∂P, (∃ zStar ∈ optimalSet φ Z, Tendsto (fun k ↦ z k ω) atTop (𝓝 zStar)) ∧
      ∃ M₀ > 0, ∀ k, 1 ≤ k → ‖z k ω‖ ≤ M₀ := by
    filter_upwards [(hrs_at z₀ hz₀).1, (hrs_at z₀ hz₀).2,
      (ae_ball_iff hD_count).mpr fun d hd ↦ (hrs_at d (hD_sub hd)).2, hdist_sum] with
      ω hsum_f hconv_z₀ hconv_D hsum_d
    refine pathwise_tendsto_optimalSet hφ_cont hZ_closed hZ_conv hD_clos hz₀
      (fun k hk ↦ le_min (hb_nn k hk) (hb'_nn k hk)) hbb'_div ?_ hconv_z₀ hconv_D
    refine Summable.of_norm_bounded_eventually_nat (hsum_f.add hsum_d)
      (Eventually.of_forall fun k ↦ ?_)
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (hb_nn _ hk1) (hb'_nn _ hk1))
      (add_nonneg (hf_nn _) Metric.infDist_nonneg)), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf_nn _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg)
  classical
  let zLim : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    if h : ∃ zStar ∈ optimalSet φ Z, Tendsto (fun k ↦ z k ω) atTop (𝓝 zStar)
    then Classical.choose h else z₀
  have hzLim_ae : ∀ᵐ ω ∂P, zLim ω ∈ optimalSet φ Z ∧ Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω)) :=
    hall.mono fun ω hω ↦ by simpa only [zLim, hω.1, ↓reduceDIte] using Classical.choose_spec hω.1
  exact ⟨zLim, aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hz_L2 (k + 1) (Nat.le_add_left 1 k)).aestronglyMeasurable)
    (hzLim_ae.mono fun _ hω ↦ (tendsto_add_atTop_iff_nat 1).mpr hω.2),
    hzLim_ae, hall.mono fun _ hω ↦ hω.2⟩

private lemma l2_norm_bound_of_condExp_gronwall {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin n)} {aSeq : ℕ → ℝ}
    {u c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz_L2 : ∀ k, 1 ≤ k → MemLp (z k) 2 P) (ha_nn : ∀ k, 1 ≤ k → 0 ≤ aSeq k)
    (ha_sum : Summable (fun k ↦ aSeq (k + 1))) (hu_int : ∀ k, 1 ≤ k → Integrable (u k) P)
    (hu_nn : ∀ k, 1 ≤ k → 0 ≤ᵐ[P] u k) (hc_int : ∀ k, 1 ≤ k → Integrable (c k) P)
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ᵐ[P] c k) (hc_sum : Summable (fun k ↦ ∫ ω, c (k + 1) ω ∂P))
    (hstep : ∀ k, 1 ≤ k → P[fun ω ↦ ‖z (k + 1) ω - z₀‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 + aSeq k) * ‖z k ω - z₀‖ ^ 2 - u k ω + c k ω) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ u (k + 1) ω)) ∧ ∃ C > 0, ∀ k, 1 ≤ k → ∫ ω, ‖z k ω‖ ^ 2 ∂P ≤ C := by
  let E : ℕ → ℝ := fun k ↦ ∫ ω, ‖z k ω - z₀‖ ^ 2 ∂P
  let uSeq : ℕ → ℝ := fun k ↦ ∫ ω, u k ω ∂P; let cSeq : ℕ → ℝ := fun k ↦ ∫ ω, c k ω ∂P
  have hE_nn : ∀ k, 0 ≤ E k := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have huSeq_nn : ∀ k, 1 ≤ k → 0 ≤ uSeq k := fun k hk ↦ integral_nonneg_of_ae (hu_nn k hk)
  have hcSeq_nn : ∀ k, 1 ≤ k → 0 ≤ cSeq k := fun k hk ↦ integral_nonneg_of_ae (hc_nn k hk)
  have hrec : ∀ k, 1 ≤ k → E (k + 1) + uSeq k ≤ (1 + aSeq k) * E k + cSeq k := fun k hk ↦ by
    have hzk : Integrable (fun ω ↦ ‖z k ω - z₀‖ ^ 2) P :=
      ((hz_L2 k hk).sub (memLp_const z₀)).norm.integrable_sq
    have hdiff : Integrable (fun ω ↦ (1 + aSeq k) * ‖z k ω - z₀‖ ^ 2 - u k ω) P :=
      (hzk.const_mul _).sub (hu_int k hk)
    have hle : E (k + 1) ≤ (1 + aSeq k) * E k - uSeq k + cSeq k := by
      calc E (k + 1) = ∫ ω, P[fun ω' ↦ ‖z (k + 1) ω' - z₀‖ ^ 2 | ℱ k] ω ∂P :=
            (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, ((1 + aSeq k) * ‖z k ω - z₀‖ ^ 2 - u k ω + c k ω) ∂P :=
            integral_mono_ae integrable_condExp (hdiff.add (hc_int k hk)) (hstep k hk)
        _ = (1 + aSeq k) * E k - uSeq k + cSeq k := by
            rw [integral_add hdiff (hc_int k hk), integral_sub (hzk.const_mul _) (hu_int k hk),
              integral_const_mul]
    linarith
  let A : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, aSeq (i + 1)
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, cSeq (i + 1)
  have hA_nn : ∀ m, 0 ≤ A m := fun m ↦ Finset.sum_nonneg fun i _ ↦ ha_nn _ (Nat.le_add_left 1 i)
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun i _ ↦ hcSeq_nn _ (Nat.le_add_left 1 i)
  have hind : ∀ m, E (m + 1) ≤ Real.exp (A m) * (E 1 + S m) := fun m ↦ by
    induction m with
    | zero => simp [A, S]
    | succ m ih =>
      have hk1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hA_s : A (m + 1) = A m + aSeq (m + 1) := Finset.sum_range_succ _ m
      have hexp : 1 + aSeq (m + 1) ≤ Real.exp (aSeq (m + 1)) := by
        linarith [Real.add_one_le_exp (aSeq (m + 1))]
      have hrec' : E (m + 2) ≤ (1 + aSeq (m + 1)) * E (m + 1) + cSeq (m + 1) := by
        linarith [hrec (m + 1) hk1, huSeq_nn (m + 1) hk1]
      calc E (m + 2) ≤ Real.exp (aSeq (m + 1)) * (Real.exp (A m) * (E 1 + S m)) + cSeq (m + 1) :=
            hrec'.trans (add_le_add (mul_le_mul hexp ih (hE_nn _) (Real.exp_pos _).le) le_rfl)
        _ ≤ Real.exp (A (m + 1)) * (E 1 + S m) + Real.exp (A (m + 1)) * cSeq (m + 1) := by
            rw [← mul_assoc, ← Real.exp_add, add_comm (aSeq (m + 1)), ← hA_s]
            exact add_le_add le_rfl (le_mul_of_one_le_left (hcSeq_nn _ hk1)
              (Real.one_le_exp (hA_s ▸ add_nonneg (hA_nn m) (ha_nn _ hk1))))
        _ = Real.exp (A (m + 1)) * (E 1 + S (m + 1)) := by
            rw [show S (m + 1) = S m + cSeq (m + 1) from Finset.sum_range_succ _ m]; ring
  let C₀ := Real.exp (∑' i, aSeq (i + 1)) * (E 1 + ∑' i, cSeq (i + 1)) + 1
  have hA_le : ∀ m, A m ≤ ∑' i, aSeq (i + 1) :=
    fun m ↦ ha_sum.sum_le_tsum _ fun i _ ↦ ha_nn _ (Nat.le_add_left 1 i)
  have hS_le : ∀ m, S m ≤ ∑' i, cSeq (i + 1) :=
    fun m ↦ hc_sum.sum_le_tsum _ fun i _ ↦ hcSeq_nn _ (Nat.le_add_left 1 i)
  have hC₀_pos : 0 < C₀ := by
    have := hE_nn 1; have : 0 ≤ ∑' i, cSeq (i + 1) := tsum_nonneg fun _ ↦ hcSeq_nn _ (by omega)
    positivity
  have hEk : ∀ k, 1 ≤ k → E k ≤ C₀ := fun k hk ↦
    ((congr_arg E (Nat.sub_add_cancel hk).symm).trans_le (hind (k - 1))).trans
      ((mul_le_mul (Real.exp_le_exp.mpr (hA_le _)) (add_le_add le_rfl (hS_le _))
          (add_nonneg (hE_nn 1) (hS_nn _)) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right zero_le_one))
  have hutel : ∀ m, (∑ i ∈ Finset.range m, uSeq (i + 1)) + E (m + 1) ≤ E 1 + C₀ * A m + S m := by
    intro m; induction m with
    | zero => simp [A, S]
    | succ m ih =>
      have hk1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      rw [Finset.sum_range_succ, show A (m + 1) = A m + aSeq (m + 1) from Finset.sum_range_succ _ m,
        show S (m + 1) = S m + cSeq (m + 1) from Finset.sum_range_succ _ m]
      linarith [hrec (m + 1) hk1, mul_le_mul_of_nonneg_left (hEk _ hk1) (ha_nn _ hk1)]
  have hu_sum : Summable (fun i ↦ uSeq (i + 1)) := summable_of_sum_range_le
    (c := E 1 + C₀ * (∑' i, aSeq (i + 1)) + ∑' i, cSeq (i + 1))
    (fun i ↦ huSeq_nn _ (Nat.le_add_left 1 i)) fun m ↦ by
      linarith [hutel m, hE_nn (m + 1), mul_le_mul_of_nonneg_left (hA_le m) hC₀_pos.le, hS_le m]
  refine ⟨ae_summable_of_nonneg_of_summable_integral (fun k ↦ hu_int _ (Nat.le_add_left 1 k))
    (fun k ↦ hu_nn _ (Nat.le_add_left 1 k)) hu_sum, 2 * C₀ + 2 * ‖z₀‖ ^ 2, by positivity, ?_⟩
  intro k hk; have hzk_sq : Integrable (fun ω ↦ ‖z k ω - z₀‖ ^ 2) P :=
    ((hz_L2 k hk).sub (memLp_const z₀)).norm.integrable_sq
  have hmono : ∫ ω, ‖z k ω‖ ^ 2 ∂P ≤ ∫ ω, (2 * ‖z k ω - z₀‖ ^ 2 + 2 * ‖z₀‖ ^ 2) ∂P :=
    integral_mono (hz_L2 k hk).norm.integrable_sq ((hzk_sq.const_mul 2).add (integrable_const _))
      fun ω ↦ by
        have htri : ‖z k ω‖ ≤ ‖z k ω - z₀‖ + ‖z₀‖ := by
          simpa only [sub_add_cancel] using norm_add_le (z k ω - z₀) z₀
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖z k ω - z₀‖ - ‖z₀‖)]
  rw [integral_add (hzk_sq.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  linarith [hEk k hk]

private lemma tendsto_l1_and_integral_of_ae_tendsto_of_l2_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {z : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {zLim : Ω → EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hz_L2 : ∀ k, 1 ≤ k → MemLp (z k) 2 P)
    (hzLim_L2 : MemLp zLim 2 P) (hbdd_L2 : ∃ C, ∀ k, 1 ≤ k → ∫ ω, ‖z k ω‖ ^ 2 ∂P ≤ C)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω))) :
    Tendsto (fun k ↦ ∫ ω, ‖z k ω - zLim ω‖ ∂P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, z k ω ∂P) atTop (𝓝 (∫ ω, zLim ω ∂P)) := by
  obtain ⟨C, hC⟩ := hbdd_L2
  have hL2_diff : ∀ m, ∫ ω, ‖z (m + 1) ω - zLim ω‖ ^ 2 ∂P ≤
      2 * max C 0 + 2 * ∫ ω, ‖zLim ω‖ ^ 2 ∂P := fun m ↦ by
    have hz := (hz_L2 (m + 1) (Nat.le_add_left 1 m)).norm.integrable_sq
    have hl := hzLim_L2.norm.integrable_sq
    have hdiff := ((hz_L2 (m + 1) (Nat.le_add_left 1 m)).sub hzLim_L2).norm.integrable_sq
    have hm := integral_mono hdiff ((hz.const_mul 2).add (hl.const_mul 2)) fun ω ↦ by
      have htri : ‖z (m + 1) ω - zLim ω‖ ≤ ‖z (m + 1) ω‖ + ‖zLim ω‖ := norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      change ‖z (m + 1) ω - zLim ω‖ ^ 2 ≤ 2 * ‖z (m + 1) ω‖ ^ 2 + 2 * ‖zLim ω‖ ^ 2
      nlinarith [sq_nonneg (‖z (m + 1) ω‖ - ‖zLim ω‖)]
    change ∫ ω, ‖z (m + 1) ω - zLim ω‖ ^ 2 ∂P ≤
      ∫ ω, (2 * ‖z (m + 1) ω‖ ^ 2 + 2 * ‖zLim ω‖ ^ 2) ∂P at hm
    rw [integral_add (hz.const_mul 2) (hl.const_mul 2), integral_const_mul,
      integral_const_mul] at hm
    linarith [hC (m + 1) (Nat.le_add_left 1 m), le_max_left C 0]
  have hl1 : Tendsto (fun k ↦ ∫ ω, ‖z k ω - zLim ω‖ ∂P) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <| Metric.tendsto_atTop.mpr fun ε hε ↦ by
      let K : ℝ := (4 * max C 0 + 4 * ∫ ω, ‖zLim ω‖ ^ 2 ∂P + 4) / ε
      have hK_pos : 0 < K := by
        have : 0 ≤ ∫ ω, ‖zLim ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        positivity
      have htrunc : Tendsto (fun m ↦ ∫ ω, min ‖z (m + 1) ω - zLim ω‖ K ∂P) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ K)
          (fun m ↦ show AEStronglyMeasurable (fun ω ↦ min ‖z (m + 1) ω - zLim ω‖ K) P from
            (((hz_L2 (m + 1) (Nat.le_add_left 1 m)).sub
              hzLim_L2).aestronglyMeasurable.norm).inf aestronglyMeasurable_const)
          (integrable_const K) (fun m ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (le_min (norm_nonneg _) hK_pos.le)]
            exact min_le_right _ _)
          (hae.mono fun ω hω ↦ by
            have ht := ((((tendsto_add_atTop_iff_nat 1).mpr hω).sub_const (zLim ω)).norm.min
              (tendsto_const_nhds (x := K)))
            simpa only [sub_self, norm_zero, min_eq_left hK_pos.le] using ht)
        simpa only [integral_zero] using hdom
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htrunc (ε / 2) (by linarith)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm_le := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ ↦ le_min (norm_nonneg _) hK_pos.le)] at hm_le
      have hdiff_m := (hz_L2 (m + 1) (Nat.le_add_left 1 m)).sub hzLim_L2
      have hmin_int : Integrable (fun ω ↦ min ‖z (m + 1) ω - zLim ω‖ K) P :=
        (hdiff_m.integrable one_le_two).norm.mono'
          (show AEStronglyMeasurable (fun ω ↦ min ‖z (m + 1) ω - zLim ω‖ K) P from
            (hdiff_m.aestronglyMeasurable.norm).inf aestronglyMeasurable_const)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (le_min (norm_nonneg _) hK_pos.le)]
            exact min_le_left _ _)
      have hsq_int : Integrable (fun ω ↦ ‖z (m + 1) ω - zLim ω‖ ^ 2 / K) P := by
        simpa only [Pi.sub_apply] using (hdiff_m.norm.integrable_sq).div_const K
      have hpt := integral_mono ((hdiff_m.integrable one_le_two).norm)
        (hmin_int.add hsq_int) fun ω ↦ by
          change ‖z (m + 1) ω - zLim ω‖ ≤
            min ‖z (m + 1) ω - zLim ω‖ K + ‖z (m + 1) ω - zLim ω‖ ^ 2 / K
          by_cases h : ‖z (m + 1) ω - zLim ω‖ ≤ K
          · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
          · have hlt : K ≤ ‖z (m + 1) ω - zLim ω‖ := le_of_not_ge h
            have hle : ‖z (m + 1) ω - zLim ω‖ ≤ ‖z (m + 1) ω - zLim ω‖ ^ 2 / K :=
              (le_div_iff₀ hK_pos).mpr
                (by rw [sq]; exact mul_le_mul_of_nonneg_left hlt (norm_nonneg _))
            rw [min_eq_right hlt]; linarith
      change ∫ ω, ‖z (m + 1) ω - zLim ω‖ ∂P ≤
        ∫ ω, (min ‖z (m + 1) ω - zLim ω‖ K + ‖z (m + 1) ω - zLim ω‖ ^ 2 / K) ∂P at hpt
      rw [integral_add hmin_int hsq_int, integral_div] at hpt
      have htail_le : (∫ ω, ‖z (m + 1) ω - zLim ω‖ ^ 2 ∂P) / K < ε / 2 := by
        rw [div_lt_iff₀ hK_pos]
        have hK_mul : ε / 2 * K = 2 * max C 0 + 2 * ∫ ω, ‖zLim ω‖ ^ 2 ∂P + 2 := by
          dsimp [K]; field_simp [hε.ne']; ring
        linarith [hL2_diff m]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      linarith
  refine ⟨hl1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl1 ε hε
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hkN := hN k ((le_max_left N 1).trans hk)
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hkN
  have hnorm_sub : ‖∫ ω, z k ω ∂P - ∫ ω, zLim ω ∂P‖ ≤ ∫ ω, ‖z k ω - zLim ω‖ ∂P := by
    rw [← integral_sub ((hz_L2 k hk1).integrable one_le_two) (hzLim_L2.integrable one_le_two)]
    exact norm_integral_le_integral_norm (fun ω ↦ z k ω - zLim ω)
  exact (dist_eq_norm (∫ ω, z k ω ∂P) (∫ ω, zLim ω ∂P)).symm ▸ hnorm_sub.trans_lt hkN

/-- Repaired $L^1(\mathbb{P})$ and $L^2(\mathbb{P})$ form of `lem-opt` under bounded $Z^*$,
deterministic summable $a_k$, and integrable summable $\mathbb{E}[c_k]$. -/
theorem lem_opt_l1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    {Z : Set (EuclideanSpace ℝ (Fin n))} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (hZstar_ne : (optimalSet φ Z).Nonempty) (hZstar_bdd : Bornology.IsBounded (optimalSet φ Z))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {aSeq : ℕ → ℝ} {c : ℕ → Ω → ℝ} {bSeq b'Seq : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz_adp : ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (z k)) (hz_L2 : ∀ k, 1 ≤ k → MemLp (z k) 2 P)
    (ha_nn : ∀ k, 1 ≤ k → 0 ≤ aSeq k) (ha_sum : Summable (fun k ↦ aSeq (k + 1)))
    (hc_adp : ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (c k))
    (hc_int : ∀ k, 1 ≤ k → Integrable (c k) P) (hc_nn : ∀ k, 1 ≤ k → 0 ≤ᵐ[P] c k)
    (hc_sum : Summable (fun k ↦ ∫ ω, c (k + 1) ω ∂P)) (hb_nn : ∀ k, 1 ≤ k → 0 ≤ bSeq k)
    (hb'_nn : ∀ k, 1 ≤ k → 0 ≤ b'Seq k)
    (hbb'_div : ¬ Summable (fun k ↦ min (bSeq (k + 1)) (b'Seq (k + 1))))
    (hdist_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ b'Seq (k + 1) * Metric.infDist (z (k + 1) ω) Z))
    (hstep : ∀ zStar ∈ optimalSet φ Z, ∀ k, 1 ≤ k →
      P[fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + aSeq k) * ‖z k ω - zStar‖ ^ 2 -
        bSeq k * (φ (euclideanProj Z (z k ω)) - optimalValue φ Z) + c k ω) :
    ∃ zLim : Ω → EuclideanSpace ℝ (Fin n), AEStronglyMeasurable zLim P ∧
      (∀ᵐ ω ∂P, zLim ω ∈ optimalSet φ Z ∧ Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω))) ∧
      (Tendsto (fun k ↦ ∫ ω, ‖z k ω - zLim ω‖ ∂P) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ∫ ω, z k ω ∂P) atTop (𝓝 (∫ ω, zLim ω ∂P))) ∧
      (∀ᵐ ω ∂P, ∃ M₀ > 0, ∀ k, 1 ≤ k → ‖z k ω‖ ≤ M₀) ∧
      ∃ C > 0, ∀ k, 1 ≤ k → ∫ ω, ‖z k ω‖ ^ 2 ∂P ≤ C := by
  have hc_ae_sum := ae_summable_of_nonneg_of_summable_integral
    (fun k ↦ hc_int (k + 1) (Nat.le_add_left 1 k))
    (fun k ↦ hc_nn (k + 1) (Nat.le_add_left 1 k)) hc_sum
  obtain ⟨zLim, hzLim_meas, hzLim_ae, hz_bdd⟩ := lem_opt_ae hφ_cont hZ_closed hZ_conv hZstar_ne
    (a := fun k _ ↦ aSeq k) hz_adp hz_L2 (fun _ _ ↦ stronglyMeasurable_const) hc_adp
    (fun k hk ↦ Eventually.of_forall fun _ ↦ ha_nn k hk) hc_nn
    (Eventually.of_forall fun _ ↦ ha_sum) hc_ae_sum hb_nn hb'_nn hbb'_div hdist_sum hstep
  obtain ⟨z₀, hz₀⟩ := hZstar_ne
  have hZ_ne : Z.Nonempty := ⟨z₀, (mem_optimalSet_iff.mp hz₀).1⟩
  obtain ⟨_, C, hC_pos, hC_bound⟩ := l2_norm_bound_of_condExp_gronwall (z₀ := z₀)
    (u := fun _ _ ↦ 0) hz_L2 ha_nn ha_sum (fun _ _ ↦ integrable_zero _ _ _)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hc_int hc_nn hc_sum
    fun k hk ↦ (hstep z₀ hz₀ k hk).mono fun ω hω ↦ by
      linarith [mul_nonneg (hb_nn k hk) (sub_nonneg.mpr (optimalValue_le_of_mem hz₀
        (euclideanProj_mem hZ_ne hZ_closed hZ_conv (z k ω))))]
  obtain ⟨R, hR⟩ := hZstar_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hzLim_L2 : MemLp zLim 2 P := (memLp_top_of_bound hzLim_meas R (hzLim_ae.mono fun ω hω ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hω.1)).mono_exponent le_top
  exact ⟨zLim, hzLim_meas, hzLim_ae, tendsto_l1_and_integral_of_ae_tendsto_of_l2_bdd hz_L2 hzLim_L2
    ⟨C, hC_bound⟩ (hzLim_ae.mono fun _ hω ↦ hω.2), hz_bdd, C, hC_pos, hC_bound⟩

/-- Deterministic counterexample in $\mathbb{R}^2$ showing that separate divergence of $b_k$ and
$b'_k$ in `lem-opt` without $\sum_{k=1}^\infty \min(b_k, b'_k) = \infty$ fails to give iterate
convergence. -/
theorem lem_opt_disjoint_weights_counterexample :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (Z : Set (EuclideanSpace ℝ (Fin 2)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (P : Measure Unit)
      (z : ℕ → Unit → EuclideanSpace ℝ (Fin 2)) (bSeq b'Seq : ℕ → ℝ),
      IsProbabilityMeasure P ∧ Continuous φ ∧ IsClosed Z ∧ Convex ℝ Z ∧
        (optimalSet φ Z).Nonempty ∧ Bornology.IsBounded (optimalSet φ Z) ∧ StronglyAdapted ℱ z ∧
        (∀ k, 1 ≤ k → MemLp (z k) 2 P) ∧ (∀ k, 0 ≤ bSeq k) ∧ (∀ k, 0 ≤ b'Seq k) ∧
        ¬ Summable (fun k ↦ bSeq (k + 1)) ∧ ¬ Summable (fun k ↦ b'Seq (k + 1)) ∧
        (∀ᵐ ω ∂P, Summable (fun k ↦ b'Seq (k + 1) * Metric.infDist (z (k + 1) ω) Z)) ∧
        (∀ zStar ∈ optimalSet φ Z, ∀ k, 1 ≤ k →
          P[fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ ‖z k ω - zStar‖ ^ 2 -
            bSeq k * (φ (euclideanProj Z (z k ω)) - optimalValue φ Z)) ∧
        ¬ ∃ zLim : Unit → EuclideanSpace ℝ (Fin 2),
          ∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω)) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let z : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ if Even k then e₁ else e₀
  let bSeq : ℕ → ℝ := fun k ↦ if Even k then 1 else 0
  let b'Seq : ℕ → ℝ := fun k ↦ if Even k then 0 else 1
  have hZ_cl : IsClosed Z := isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
  have hZ_cv : Convex ℝ Z := fun x (hx : x 1 = 0) y (hy : y 1 = 0) u v _ _ _ ↦ by
    change (u • x + v • y) 1 = 0; simp [hx, hy]
  have hopt_eq : optimalSet φ Z = {0} := by
    ext x; simp only [mem_optimalSet_iff, Set.mem_singleton_iff, Z, φ, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx1, hmin⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨by simp, fun y _ ↦ by simpa using sq_nonneg (y 0)⟩⟩
    have hx0 : x 0 = 0 := by simpa using hmin 0 (by simp)
    ext i; fin_cases i <;> simp [hx0, hx1]
  have hφ_val : optimalValue φ Z = 0 := by
    rw [optimalValue_eq_of_mem_optimalSet (hopt_eq ▸ Set.mem_singleton _)]; simp [φ]
  have hproj_e₁ : euclideanProj Z e₁ = 0 := by
    let p := euclideanProj Z e₁
    have hpZ : p 1 = 0 := euclideanProj_mem ⟨0, by simp [Z]⟩ hZ_cl hZ_cv e₁
    have hvi := inner_euclideanProj_le_zero ⟨0, by simp [Z]⟩ hZ_cl hZ_cv e₁ (y := 0) (by simp [Z])
    change ⟪e₁ - p, 0 - p⟫_ℝ ≤ 0 at hvi; rw [EuclideanSpace.inner_eq_star_dotProduct] at hvi
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial,
      PiLp.sub_apply, PiLp.zero_apply, Fin.isValue, show e₁ 0 = 0 by simp [e₁], hpZ] at hvi
    have hp0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg (p 0)))
    ext i; fin_cases i <;> [exact hp0; exact hpZ]
  have hnorm_z : ∀ k, ‖z k () - 0‖ ^ 2 = 1 := fun k ↦ by dsimp [z]; split_ifs <;> simp [e₀, e₁]
  refine ⟨φ, Z, ℱ, Measure.dirac (), z, bSeq, b'Seq, inferInstance,
    (PiLp.continuous_apply 2 _ 0).pow 2, hZ_cl, hZ_cv, ⟨0, hopt_eq ▸ Set.mem_singleton 0⟩,
    hopt_eq ▸ Bornology.isBounded_singleton, fun _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ memLp_const _, fun _ ↦ by dsimp [bSeq]; split_ifs <;> norm_num,
    fun _ ↦ by dsimp [b'Seq]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (1 / 2) (by norm_num)
    have h := hN (2 * N + 1) (by omega)
    simp [bSeq, show Even (2 * N + 1 + 1) from ⟨N + 1, by ring⟩] at h; linarith
  · intro hs; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (1 / 2) (by norm_num)
    have h := hN (2 * N) (by omega); simp [b'Seq, show ¬ Even (2 * N + 1) by simp] at h; linarith
  · refine Eventually.of_forall fun _ ↦ summable_zero.congr fun k ↦ ?_
    dsimp [b'Seq, z]; by_cases hev : Even (k + 1)
    · simp [hev]
    · simp [hev, ← norm_sub_euclideanProj_eq_infDist ⟨0, by simp [Z]⟩ hZ_cl hZ_cv e₀,
        euclideanProj_eq_self (show e₀ ∈ Z by simp [Z, e₀])]
  · intro zStar hzStar k _; rcases Set.mem_singleton_iff.mp (hopt_eq ▸ hzStar) with rfl
    rw [show (fun ω : Unit ↦ ‖z (k + 1) ω - 0‖ ^ 2) = fun _ ↦ (1 : ℝ) from
      funext fun ⟨⟩ ↦ hnorm_z (k + 1), condExp_const (ℱ.le k)]
    refine Eventually.of_forall fun ⟨⟩ ↦ ?_
    dsimp only; rw [hnorm_z k, hφ_val, sub_zero]; dsimp [bSeq, z]
    by_cases hev : Even k <;> simp [hev, hproj_e₁, φ]
  · rintro ⟨zLim, hae⟩
    have ht : Tendsto (fun k ↦ z k ()) atTop (𝓝 (zLim ())) :=
      (ae_dirac_iff (a := ()) (p := fun ω ↦ Tendsto (fun k ↦ z k ω) atTop (𝓝 (zLim ω)))
        MeasurableSet.of_discrete).mp hae
    have hev_t : Tendsto (fun _ : ℕ ↦ e₁) atTop (𝓝 (zLim ())) :=
      (ht.comp (tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m)) tendsto_id)).congr
        fun _ ↦ by simp [z]
    have hod_t : Tendsto (fun _ : ℕ ↦ e₀) atTop (𝓝 (zLim ())) :=
      (ht.comp (tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m + 1)) tendsto_id)).congr
        fun m ↦ by simp [z, show ¬ Even (2 * m + 1) by simp]
    simpa [e₀, e₁] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      ((tendsto_nhds_unique tendsto_const_nhds hev_t).trans
        (tendsto_nhds_unique hod_t tendsto_const_nhds))

private noncomputable def geomNatPMF : PMF ℕ :=
  ⟨fun ω ↦ (2⁻¹ : ℝ≥0∞) ^ (ω + 1), CompleteLattice.summable.hasSum_iff.mpr <| by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.sub_eq_of_eq_add (by norm_num)
      (by rw [ENNReal.inv_two_add_inv_two]), ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma geomNatPMF_apply (ω : ℕ) : geomNatPMF ω = (2⁻¹ : ℝ≥0∞) ^ (ω + 1) := by rfl

private lemma geomNatPMF_singleton (ω : ℕ) :
    geomNatPMF.toMeasure {ω} = (2⁻¹ : ℝ≥0∞) ^ (ω + 1) := by
  rw [PMF.toMeasure_apply_singleton geomNatPMF ω (MeasurableSet.singleton ω), geomNatPMF_apply]

private lemma not_ae_le_of_lt_geomNatPMF {f : ℕ → ℝ} {M : ℝ} {ω₀ : ℕ} (hgt : M < f ω₀) :
    ¬ (∀ᵐ ω ∂geomNatPMF.toMeasure, f ω ≤ M) := fun hae ↦
  pow_ne_zero (ω₀ + 1) (ENNReal.inv_ne_zero.mpr (by norm_num)) (geomNatPMF_singleton ω₀ ▸
    measure_mono_null (fun ω hω ↦ by
      change ¬ f ω ≤ M; rw [Set.mem_singleton_iff.mp hω]; exact not_le_of_gt hgt)
      (mem_ae_iff.mp hae))

/-- Counterexample on a discrete geometric probability space showing that a.s. summability of $c_k$
and boundedness of $Z^* = \{0\}$ in `lem-opt` imply neither a deterministic uniform bound $M_0$ nor
$L^1(\mathbb{P})$ / expectation convergence when $\sum_{k=1}^\infty \mathbb{E}[c_k] = \infty$. -/
theorem lem_opt_l1_counterexample :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (Z : Set (EuclideanSpace ℝ (Fin 1)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (P : Measure ℕ)
      (z : ℕ → ℕ → EuclideanSpace ℝ (Fin 1)) (c : ℕ → ℕ → ℝ) (bSeq b'Seq : ℕ → ℝ),
      IsProbabilityMeasure P ∧ Continuous φ ∧ IsClosed Z ∧ Convex ℝ Z ∧
        (optimalSet φ Z).Nonempty ∧ Bornology.IsBounded (optimalSet φ Z) ∧ StronglyAdapted ℱ z ∧
        (∀ k, 1 ≤ k → MemLp (z k) 2 P) ∧ MemLp (z 1) 2 P ∧ StronglyAdapted ℱ c ∧
        (∀ k, 1 ≤ k → 0 ≤ᵐ[P] c k) ∧ (∀ᵐ ω ∂P, Summable (fun k ↦ c (k + 1) ω)) ∧
        (∀ k, 0 ≤ bSeq k) ∧ (∀ k, 0 ≤ b'Seq k) ∧
        ¬ Summable (fun k ↦ min (bSeq (k + 1)) (b'Seq (k + 1))) ∧
        (∀ᵐ ω ∂P, Summable (fun k ↦ b'Seq (k + 1) * Metric.infDist (z (k + 1) ω) Z)) ∧
        (∀ zStar ∈ optimalSet φ Z, ∀ k, 1 ≤ k →
          P[fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ ‖z k ω - zStar‖ ^ 2 -
            bSeq k * (φ (euclideanProj Z (z k ω)) - optimalValue φ Z) + c k ω) ∧
        (∀ ω, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
        (¬ ∃ M₀ : ℝ, ∀ k, 1 ≤ k → ∀ᵐ ω ∂P, ‖z k ω‖ ≤ M₀) ∧
        ¬ Tendsto (fun k ↦ ∫ ω, ‖z k ω - 0‖ ∂P) atTop (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ ∫ ω, z k ω ∂P) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖
  let P : Measure ℕ := geomNatPMF.toMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let z : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ if k = ω + 2 then ((2 : ℝ) ^ k) • e₀ else 0
  let c : ℕ → ℕ → ℝ := fun k ω ↦ ‖z (k + 1) ω‖ ^ 2
  have hopt_eq : optimalSet φ {0} = {0} := by ext x; simp [optimalSet_def, φ]
  have hφ_val : optimalValue φ {0} = 0 := by
    rw [optimalValue_eq_of_mem_optimalSet (by rw [hopt_eq]; exact Set.mem_singleton 0)]; simp [φ]
  have hz_norm : ∀ k ω, ‖z k ω‖ = if k = ω + 2 then (2 : ℝ) ^ k else 0 := fun k ω ↦ by
    dsimp [z]; split_ifs <;> simp [e₀, norm_smul]
  have hz_L2 : ∀ k, MemLp (z k) 2 P := fun k ↦
    (memLp_top_of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ((2 : ℝ) ^ k)
      (Eventually.of_forall fun ω ↦ by
        rw [hz_norm]; split_ifs <;> [exact le_rfl; positivity])).mono_exponent le_top
  have hint_z : ∀ m, ∫ ω, z (m + 2) ω ∂P = (2 : ℝ) • e₀ := fun m ↦ by
    rw [PMF.integral_eq_tsum geomNatPMF (z (m + 2)) ((hz_L2 (m + 2)).integrable one_le_two),
      tsum_eq_single m (fun ω hω ↦ by simp [z, hω.symm])]
    simp only [geomNatPMF_apply, z, ↓reduceIte, smul_smul]; congr 1
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      show m + 2 = (m + 1) + 1 by omega, pow_succ (2 : ℝ) (m + 1), ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero (m + 1) (by norm_num)), one_mul]
  refine ⟨φ, {0}, ℱ, P, z, c, (fun _ ↦ 1), (fun _ ↦ 1), inferInstance, continuous_norm,
    isClosed_singleton, convex_singleton 0, ⟨0, by rw [hopt_eq]; exact Set.mem_singleton 0⟩,
    by rw [hopt_eq]; exact Bornology.isBounded_singleton, fun _ ↦ StronglyMeasurable.of_discrete,
    fun k _ ↦ hz_L2 k, hz_L2 1, fun _ ↦ StronglyMeasurable.of_discrete,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _, ?_,
    fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun ω ↦ summable_of_ne_finset_zero (s := {ω}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; dsimp [c]; simp [hz_norm]; omega
  · intro hs; norm_num at hs
    exact absurd (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds) zero_ne_one
  · exact Eventually.of_forall fun ω ↦ summable_of_ne_finset_zero (s := {ω + 1}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; dsimp [z]; simp; omega
  · intro zStar hzStar k _; rw [hopt_eq] at hzStar; rcases Set.mem_singleton_iff.mp hzStar with rfl
    have hc_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖z (k + 1) ω - 0‖ ^ 2) :=
      StronglyMeasurable.of_discrete
    rw [condExp_of_stronglyMeasurable (ℱ.le k) hc_meas
      (((hz_L2 (k + 1)).sub (memLp_const 0)).norm.integrable_sq)]
    refine Eventually.of_forall fun ω ↦ ?_
    have hp0 := Set.mem_singleton_iff.mp
      (euclideanProj_mem ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0) (z k ω))
    dsimp only; rw [hp0, hφ_val]; simp only [φ, norm_zero, sub_zero, mul_zero, c]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := ω + 3) fun k hk ↦ by
      simp [z, show k ≠ ω + 2 by omega]
  · rintro ⟨M₀, hM₀⟩; let ω₀ : ℕ := Nat.floor (max M₀ 0) + 1
    refine not_ae_le_of_lt_geomNatPMF (ω₀ := ω₀) ?_ (hM₀ (ω₀ + 2) (by omega))
    exact (show ‖z (ω₀ + 2) ω₀‖ = (2 : ℝ) ^ (ω₀ + 2) by simp [hz_norm]).symm ▸
      ((le_max_left M₀ 0).trans_lt (Nat.lt_floor_add_one _)).trans
        (by exact_mod_cast (Nat.lt_add_of_pos_right two_pos).trans Nat.lt_two_pow_self)
  · intro ht; have hle := ge_of_tendsto ((tendsto_add_atTop_iff_nat 2).mpr ht)
      (Eventually.of_forall fun m ↦ by
        have hge := norm_integral_le_integral_norm (μ := P) (z (m + 2))
        rw [hint_z m, norm_smul, Real.norm_of_nonneg (by norm_num)] at hge; simpa [e₀] using hge)
    linarith
  · intro ht; have heq := tendsto_nhds_unique tendsto_const_nhds
      ((funext hint_z) ▸ (tendsto_add_atTop_iff_nat 2).mpr ht)
    simpa [e₀] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq

/-- Conditional expectation Lyapunov inequality (`eq-keys`) from `lem_key` and Hoffman's bound. -/
theorem condExp_lem_key {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexBoundedSublevels f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g)
    (hg_sub : ∀ z, g z ∈ subdiff f z) {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k)
    (hδ : ∀ k, 1 ≤ k → 0 < δ k) (hs : ∀ k, 1 ≤ k → 0 < s k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ} {B : ℝ}
    (hB_opt : ∀ z ∈ optimalSet f (feasibleSet a b), ‖z‖ ≤ B)
    (hB_sub : ∀ z ∈ optimalSet f (feasibleSet a b), ∀ gz ∈ subdiff f z, ‖gz‖ ≤ B)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ optimalSet f (feasibleSet a b)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    let β := Optimization.hoffmanConst a
    P[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 + 4 * (s k) ^ 2 * M₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
        2 * s k * ((1 - ρ) * B + ρ * (M₁ * B + M₂)) * Metric.infDist (x k ω) X +
        2 * s k * ρ * (optimalValue f X - f (euclideanProj X (x k ω))) +
        2 * s k * ρ * M₁ * ‖x k ω - xStar‖ * Metric.infDist (x k ω) X +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X +
        4 * (s k) ^ 2 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2 + (γ k) ^ 2) := by
  intro x X β; rcases convexBoundedSublevels_iff.mp hf with ⟨hconv, _⟩
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, _, hlin⟩
  have hxStar_feas : xStar ∈ X := (mem_optimalSet_iff.mp hxStar).1
  have hne : X.Nonempty := ⟨xStar, hxStar_feas⟩
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  have hL2 : ∀ j, MemLp (x j) 2 P := memLp_two_randIncrementalIter_of_linearGrowth hg_meas hg_sub
    hgrowth (fun j hj ↦ (hγ j hj).le) (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2
  have hxk_sub_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 P := (hL2 k).sub (memLp_const xStar)
  have hxk_int : Integrable (x k) P := (hL2 k).integrable one_le_two
  have hxk_sub_int : Integrable (fun ω ↦ ‖x k ω - xStar‖) P :=
    (hxk_sub_L2.integrable one_le_two).norm
  have hxk_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P := hxk_sub_L2.norm.integrable_sq
  let detPart : Ω → ℝ := fun ω ↦
    (1 + 4 * (s k) ^ 2 * M₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
      2 * s k * ((1 - ρ) * B + ρ * (M₁ * B + M₂)) * Metric.infDist (x k ω) X +
      2 * s k * ρ * (optimalValue f X - f (euclideanProj X (x k ω))) +
      2 * s k * ρ * M₁ * ‖x k ω - xStar‖ * Metric.infDist (x k ω) X +
      (s k * γ k * δ k) / (2 * minConstraintNorm a) +
      4 * (s k) ^ 2 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2 + (γ k) ^ 2)
  let rawDist : Ω → ℝ := fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))
  let randDist : Ω → ℝ := (2 * s k * γ k) • rawDist
  have hxk_sub_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖x k ω - xStar‖) :=
    ((hadp k).sub stronglyMeasurable_const).norm
  have hdist_X_meas : StronglyMeasurable[ℱ k] (fun ω ↦ Metric.infDist (x k ω) X) :=
    (Metric.continuous_infDist_pt X).comp_stronglyMeasurable (hadp k)
  have hfproj_meas : StronglyMeasurable[ℱ k]
      (fun ω ↦ optimalValue f X - f (euclideanProj X (x k ω))) :=
    stronglyMeasurable_const.sub (((continuous_of_convexOn_univ hconv).comp
      (continuous_euclideanProj X)).comp_stronglyMeasurable (hadp k))
  have hdet_meas : StronglyMeasurable[ℱ k] detPart :=
    (((((hxk_sub_meas.pow 2).const_mul _).add (hdist_X_meas.const_mul _)).add
      (hfproj_meas.const_mul _)).add ((hxk_sub_meas.const_mul _).mul hdist_X_meas)).add
      stronglyMeasurable_const |>.add stronglyMeasurable_const
  have hdist_le : ∀ ω, Metric.infDist (x k ω) X ≤ ‖x k ω - xStar‖ := fun ω ↦ by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxStar_feas
  have hdist_X_int : Integrable (fun ω ↦ Metric.infDist (x k ω) X) P :=
    hxk_sub_int.mono' ((hdist_X_meas.mono (ℱ.le k)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg Metric.infDist_nonneg).trans_le
        (hdist_le ω))
  have hcross_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ * Metric.infDist (x k ω) X) P :=
    hxk_sq_int.mono' (((hxk_sub_meas.mul hdist_X_meas).mono (ℱ.le k)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) Metric.infDist_nonneg), sq]
        exact mul_le_mul_of_nonneg_left (hdist_le ω) (norm_nonneg _))
  have hfproj_int : Integrable (fun ω ↦ optimalValue f X - f (euclideanProj X (x k ω))) P := by
    refine ((hxk_sq_int.const_mul M₁).add (hxk_sub_int.const_mul (M₁ * ‖xStar‖ + M₂))).mono'
      ((hfproj_meas.mono (ℱ.le k)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    let px := euclideanProj X (x k ω)
    have hge0 : 0 ≤ f px - optimalValue f X := sub_nonneg.mpr (optimalValue_le_of_mem hxStar
      (euclideanProj_mem hne (isClosed_feasibleSet a b) (convex_feasibleSet a b) (x k ω)))
    have hsub := mem_subdiff_iff.mp (hg_sub px) xStar
    rw [show ⟪g px, xStar - px⟫_ℝ = -⟪g px, px - xStar⟫_ℝ by rw [← inner_neg_right, neg_sub],
      ← optimalValue_eq_of_mem_optimalSet hxStar] at hsub
    have hnonexp : ‖px - xStar‖ ≤ ‖x k ω - xStar‖ := by
      simpa only [euclideanProj_eq_self hxStar_feas] using
        norm_euclideanProj_sub_le X (x k ω) xStar
    have hgnorm : ‖g px‖ ≤ M₁ * ‖x k ω - xStar‖ + (M₁ * ‖xStar‖ + M₂) := by
      have h2 : ‖px‖ ≤ ‖px - xStar‖ + ‖xStar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (px - xStar) xStar
      linarith [hlin px (g px) (hg_sub px),
        mul_le_mul_of_nonneg_left (h2.trans (add_le_add hnonexp le_rfl)) hM₁.le]
    have hmul := mul_le_mul hgnorm hnonexp (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hge0]
    exact (by nlinarith [real_inner_le_norm (g px) (px - xStar)] :
      f px - optimalValue f X ≤ M₁ * ‖x k ω - xStar‖ ^ 2 + (M₁ * ‖xStar‖ + M₂) * ‖x k ω - xStar‖)
  have hdet_int : Integrable detPart P := by
    have h4 : Integrable (fun ω ↦
        2 * s k * ρ * M₁ * ‖x k ω - xStar‖ * Metric.infDist (x k ω) X) P :=
      (hcross_int.const_mul (2 * s k * ρ * M₁)).congr
        (Eventually.of_forall fun ω ↦ (mul_assoc _ _ _).symm)
    exact ((((hxk_sq_int.const_mul (1 + 4 * (s k) ^ 2 * M₁ ^ 2)).add
      (hdist_X_int.const_mul (2 * s k * ((1 - ρ) * B + ρ * (M₁ * B + M₂))))).add
      (hfproj_int.const_mul (2 * s k * ρ))).add h4).add (integrable_const _) |>.add
      (integrable_const _)
  have hrand_int : Integrable randDist P := by
    have hidx_mΩ := ((isUniformConstraintSampling_iff.mp hsamp).2.1 k hk).mono (ℱ.le (k + 1)) le_rfl
    have hsum_meas : AEStronglyMeasurable rawDist P := by
      rw [show rawDist = ∑ i : Fin m, (idx k ⁻¹' {i}).indicator
          (fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b i)) from funext fun ω ↦ by
        simp only [rawDist, Finset.sum_apply]; rw [Finset.sum_eq_single (idx k ω)]
        · simp [Set.indicator_of_mem]
        · intro i _ hi; exact Set.indicator_of_notMem (by simpa using hi.symm) _
        · exact fun h ↦ absurd (Finset.mem_univ _) h]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ (((Metric.continuous_infDist_pt
        (constraintSet a b i)).comp_stronglyMeasurable ((hadp k).mono (ℱ.le k))).indicator
        (hidx_mΩ (measurableSet_singleton i))).aestronglyMeasurable
    refine (hxk_sub_int.mono' hsum_meas (Eventually.of_forall fun ω ↦ ?_)).smul (2 * s k * γ k)
    have hxi : xStar ∈ constraintSet a b (idx k ω) :=
      Set.mem_iInter.mp (feasibleSet_def a b ▸ hxStar_feas) (idx k ω)
    exact (Real.norm_of_nonneg Metric.infDist_nonneg).trans_le
      (by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxi)
  have hpt : (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) ≤ᵐ[P] detPart - randDist :=
    Eventually.of_forall fun ω ↦ by
      have hstep := lem_key hf hgrowth hg_sub hγ hδ hs ha hB_opt hB_sub
        (x₁ ω) (fun j ↦ idx j ω) hxStar hρ hk
      dsimp only [detPart, randDist, rawDist, x, X] at hstep ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, randIncrementalIter_apply]; linarith
  have hβ_bound : ∀ z, Metric.infDist z X ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i) := fun z ↦ by
    rw [show X = Optimization.halfspaceInter a b from feasibleSet_eq_halfspaceInter a b]
    simpa only [constraintSet_eq_halfspace] using
      Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum a
        (feasibleSet_eq_halfspaceInter a b ▸ hne) z
  have hlhs_int : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) P :=
    ((hL2 (k + 1)).sub (memLp_const xStar)).norm.integrable_sq
  filter_upwards [condExp_mono (m := ℱ k) hlhs_int (hdet_int.sub hrand_int) hpt,
    condExp_sub hdet_int hrand_int (ℱ k), condExp_smul (2 * s k * γ k) rawDist (ℱ k),
    condExp_infDist_constraintSet_ge_hoffman hg_meas γ δ s ha b (Optimization.hoffmanConst_pos a)
      hβ_bound hsamp hk hxk_int] with ω h1 h2 h3 h4
  rw [h2, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) hdet_meas hdet_int, h3,
    Pi.smul_apply, smul_eq_mul] at h1
  have hsk_pos := hs k hk; have hγk_pos := hγ k hk
  have hmul : (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X ≤
      2 * s k * γ k * P[rawDist | ℱ k] ω := by
    have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * s k * γ k)
    exact (by ring : (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X =
      2 * s k * γ k * (Metric.infDist (x k ω) X / ((m : ℝ) * β))).trans_le h4'
  have hle := h1.trans (sub_le_sub_left hmul (detPart ω))
  exact hle.trans_eq (by dsimp only [detPart]; ring)

/-- Almost-sure convergence, $L^1(\mathbb{P})$ and expectation convergence, sample-path
boundedness, and uniform $L^2(\mathbb{P})$ boundedness of `randIncrementalIter`
(`prop-convergence`). -/
theorem prop_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexBoundedSublevels f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂) {γ δ s : ℕ → ℝ}
    (hsched : PenaltyStepSchedule γ δ s) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ x, g x ∈ subdiff f x)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) {ℱ : Filtration ℕ mΩ}
    {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    ∃ xLim : Ω → EuclideanSpace ℝ (Fin n), AEStronglyMeasurable xLim P ∧
      (∀ᵐ ω ∂P, xLim ω ∈ optimalSet f X ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) ∧
      (Tendsto (fun k ↦ ∫ ω, ‖x k ω - xLim ω‖ ∂P) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ∫ ω, x k ω ∂P) atTop (𝓝 (∫ ω, xLim ω ∂P))) ∧
      (∀ᵐ ω ∂P, ∃ M > 0, ∀ k, 1 ≤ k → ‖x k ω‖ ≤ M) ∧
      ∃ C > 0, ∀ k, 1 ≤ k → ∫ ω, ‖x k ω‖ ^ 2 ∂P ≤ C := by
  intro x X
  have hs_sq_sum : Summable (fun k ↦ (s (k + 1)) ^ 2) := hsched.summable_sq_step
  rcases penaltyStepSchedule_iff.mp hsched with ⟨hγ, hδ, hs, hγ_top, hs_div, hsum_sγδ, hsum_sγ_sq⟩
  rcases convexBoundedSublevels_iff.mp hf with ⟨hconv, _⟩
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, _⟩
  obtain ⟨⟨x₀, hx₀⟩, B, hB_pos, hB_opt, hB_sub⟩ := exists_optimalSet_subgrad_bound hf hgrowth hne
  have hx₀_feas : x₀ ∈ X := (mem_optimalSet_iff.mp hx₀).1
  let β := Optimization.hoffmanConst a
  have hmβ_pos : 0 < (m : ℝ) * β :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Optimization.hoffmanConst_pos a)
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  have hL2 : ∀ j, MemLp (x j) 2 P := memLp_two_randIncrementalIter_of_linearGrowth hg_meas hg_sub
    hgrowth (fun j hj ↦ (hγ j hj).le) (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2
  have hα_min_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  let noiseDet : ℕ → ℝ := fun k ↦ (s k * γ k * δ k) / (2 * minConstraintNorm a) +
    4 * (s k) ^ 2 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2 + (γ k) ^ 2)
  have hnoise_nn : ∀ k, 1 ≤ k → 0 ≤ noiseDet k := fun k hk ↦ by
    dsimp [noiseDet]; have := hγ k hk; have := hδ k hk; have := hs k hk; positivity
  have hnoise_sum : Summable (fun k ↦ noiseDet (k + 1)) :=
    ((hsum_sγδ.div_const (2 * minConstraintNorm a)).add
      ((hs_sq_sum.mul_left (4 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2))).add
        (hsum_sγ_sq.mul_left 4))).congr fun k ↦ by dsimp [noiseDet]; ring
  obtain ⟨K₁, hK₁⟩ :=
    eventually_atTop.mp (hγ_top.eventually (Ici_mem_atTop (2 * B * ((m : ℝ) * β))))
  let k₁ : ℕ := max K₁ 1
  have hγ_k₁ : ∀ k, k₁ ≤ k → B ≤ γ k / ((m : ℝ) * β) - B := fun k hk ↦ by
    rw [le_sub_iff_add_le, le_div_iff₀ hmβ_pos]
    linarith [Set.mem_Ici.mp (hK₁ k ((le_max_left K₁ 1).trans hk))]
  have hdist_meas : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ Metric.infDist (x k ω) X) := fun k ↦
    (Metric.continuous_infDist_pt X).comp_stronglyMeasurable (hadp k)
  let aGron : ℕ → ℝ := fun k ↦ 4 * (s k) ^ 2 * M₁ ^ 2 + if k < k₁ then s k * B else 0
  let cGron : ℕ → ℝ := fun k ↦ noiseDet k + if k < k₁ then s k * B else 0
  let uGron : ℕ → Ω → ℝ := fun k ω ↦ if k < k₁ then 0 else 2 * s k * B * Metric.infDist (x k ω) X
  have hfin_sum : Summable (fun k ↦ if k + 1 < k₁ then s (k + 1) * B else 0) :=
    summable_of_ne_finset_zero (s := Finset.range k₁) fun k hk ↦ by
      simp [show ¬ (k + 1 < k₁) by simp at hk; omega]
  have huGron_int : ∀ k, 1 ≤ k → Integrable (uGron k) P := fun k _ ↦ by
    dsimp [uGron]; split_ifs
    · exact integrable_zero _ _ _
    · have hxk_sub : Integrable (fun ω ↦ ‖x k ω - x₀‖) P :=
        (((hL2 k).sub (memLp_const x₀)).integrable one_le_two).norm
      refine (hxk_sub.mono' ((hdist_meas k).mono (ℱ.le k)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg Metric.infDist_nonneg).trans_le
          (by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀_feas))).const_mul _
  obtain ⟨hu_ae, C, hC_pos, hC_bound⟩ := l2_norm_bound_of_condExp_gronwall (z := x) (z₀ := x₀)
    (aSeq := aGron) (u := uGron) (c := fun k _ ↦ cGron k) (fun k _ ↦ hL2 k)
    (fun k hk ↦ by dsimp [aGron]; split_ifs <;> [have := hs k hk; skip] <;> positivity)
    (((hs_sq_sum.mul_left (4 * M₁ ^ 2)).congr fun _ ↦ by ring).add hfin_sum) huGron_int
    (fun k hk ↦ Eventually.of_forall fun ω ↦ by
      dsimp [uGron]; split_ifs; · exact le_rfl
      · have := hs k hk; have := Metric.infDist_nonneg (x := x k ω) (s := X); positivity)
    (fun _ _ ↦ integrable_const _)
    (fun k hk ↦ Eventually.of_forall fun _ ↦ by
      dsimp [cGron]; have := hnoise_nn k hk; split_ifs <;> [have := hs k hk; skip] <;> positivity)
    (by simpa only [integral_const, probReal_univ, one_smul] using hnoise_sum.add hfin_sum)
    (fun k hk ↦ (condExp_lem_key hf hgrowth hg_meas hg_sub hγ hδ hs ha hB_opt hB_sub hsamp hx₁_L2
      hx₀ ⟨le_rfl, zero_le_one⟩ hk).mono fun ω hω ↦ by
        have hsk_pos := hs k hk; have hγk_pos := hγ k hk
        have hd_nn : 0 ≤ Metric.infDist (x k ω) X := Metric.infDist_nonneg
        dsimp [aGron, cGron, uGron, noiseDet]
        by_cases hlt : k < k₁
        · have hd : Metric.infDist (x k ω) X ≤ ‖x k ω - x₀‖ := by
            simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀_feas
          have hsq : 2 * ‖x k ω - x₀‖ ≤ 1 + ‖x k ω - x₀‖ ^ 2 := by
            nlinarith [sq_nonneg (‖x k ω - x₀‖ - 1)]
          simp only [hlt, ↓reduceIte]
          linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * s k * B),
            mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ s k * B),
            (by positivity : 0 ≤ (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X)]
        · simp only [hlt, ↓reduceIte, add_zero]
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hγ_k₁ k (Nat.le_of_not_lt hlt)) (by positivity : 0 ≤ 2 * s k)) hd_nn,
            show (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X =
              2 * s k * (γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X by ring])
  have hs_dist_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ s (k + 1) * Metric.infDist (x (k + 1) ω) X) :=
    hu_ae.mono fun ω hω ↦ ((hω.mul_left (2 * B)⁻¹).add (summable_of_ne_finset_zero
      (s := Finset.range k₁) (f := fun k ↦ if k + 1 < k₁ then
        s (k + 1) * Metric.infDist (x (k + 1) ω) X else 0) fun k hk ↦ by
          simp [show ¬ (k + 1 < k₁) by simp at hk; omega])).congr fun k ↦ by
            dsimp [uGron]; split_ifs
            · simp
            · have := hB_pos.ne'; field_simp; ring
  let aStep2 : ℕ → Ω → ℝ := fun k ω ↦ 4 * (s k) ^ 2 * M₁ ^ 2 + s k * M₁ * Metric.infDist (x k ω) X
  let cStep2 : ℕ → Ω → ℝ := fun k ω ↦
    (2 * (M₁ * B + M₂) + M₁) * (s k * Metric.infDist (x k ω) X) + noiseDet k
  obtain ⟨xLim, hxLim_meas, hxLim_ae, hx_bdd⟩ := lem_opt_ae
    (continuous_of_convexOn_univ hconv) (isClosed_feasibleSet a b) (convex_feasibleSet a b)
    ⟨x₀, hx₀⟩ (z := x) (a := aStep2) (c := cStep2) (bSeq := fun k ↦ 2 * s k) (b'Seq := s)
    (fun k _ ↦ hadp k) (fun k _ ↦ hL2 k)
    (fun k _ ↦ stronglyMeasurable_const.add ((hdist_meas k).const_mul _))
    (fun k _ ↦ (((hdist_meas k).const_mul _).const_mul _).add stronglyMeasurable_const)
    (fun k hk ↦ Eventually.of_forall fun ω ↦ by
      dsimp [aStep2]; have := hs k hk
      have := Metric.infDist_nonneg (x := x k ω) (s := X); positivity)
    (fun k hk ↦ Eventually.of_forall fun ω ↦ by
      dsimp [cStep2]; have := hs k hk; have := hnoise_nn k hk
      have := Metric.infDist_nonneg (x := x k ω) (s := X); positivity)
    (hs_dist_sum.mono fun _ hω ↦ ((hs_sq_sum.mul_left (4 * M₁ ^ 2)).add
      (hω.mul_left M₁)).congr fun _ ↦ by dsimp [aStep2]; ring)
    (hs_dist_sum.mono fun _ hω ↦ (hω.mul_left _).add hnoise_sum)
    (fun k hk ↦ by linarith [hs k hk]) (fun k hk ↦ (hs k hk).le)
    (fun hm ↦ hs_div (hm.congr fun k ↦
      min_eq_right (by linarith [hs (k + 1) (Nat.le_add_left 1 k)])))
    hs_dist_sum fun xStar hxStar k hk ↦
      (condExp_lem_key hf hgrowth hg_meas hg_sub hγ hδ hs ha hB_opt hB_sub hsamp hx₁_L2 hxStar
        ⟨zero_le_one, le_rfl⟩ hk).mono fun ω hω ↦ by
        have hsk_pos := hs k hk; have hγk_pos := hγ k hk
        have hdist_nn : 0 ≤ Metric.infDist (x k ω) X := Metric.infDist_nonneg
        have hsq : 2 * ‖x k ω - xStar‖ ≤ 1 + ‖x k ω - xStar‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x k ω - xStar‖ - 1)]
        dsimp [aStep2, cStep2, noiseDet]
        linarith [mul_le_mul_of_nonneg_right hsq
          (by positivity : 0 ≤ s k * M₁ * Metric.infDist (x k ω) X),
          (by positivity : 0 ≤ (2 * s k * γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X)]
  have hxLim_L2 : MemLp xLim 2 P := (memLp_top_of_bound hxLim_meas B
    (hxLim_ae.mono fun ω hω ↦ hB_opt (xLim ω) hω.1)).mono_exponent le_top
  exact ⟨xLim, hxLim_meas, hxLim_ae, tendsto_l1_and_integral_of_ae_tendsto_of_l2_bdd
    (fun k _ ↦ hL2 k) hxLim_L2 ⟨C, hC_bound⟩ (hxLim_ae.mono fun _ hω ↦ hω.2),
    hx_bdd, C, hC_pos, hC_bound⟩

/-- Almost-sure sample-path subgradient norm boundedness (`eq:gradBound` sample-path form). -/
theorem boundedIterSubgrad_samplePath {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexBoundedSublevels f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂) {γ δ s : ℕ → ℝ}
    (hsched : PenaltyStepSchedule γ δ s) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ x, g x ∈ subdiff f x)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) {ℱ : Filtration ℕ mΩ}
    {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    ∀ᵐ ω ∂P, ∃ M > 0, ∀ k, 1 ≤ k → ‖g (x k ω)‖ ≤ M ∧ ‖g (euclideanProj X (x k ω))‖ ≤ M := by
  intro x X; rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, hlin⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨_, _, _, _, hx_bdd, _⟩ :=
    prop_convergence hf hgrowth hsched hg_meas hg_sub ha ⟨x₀, hx₀⟩ hsamp hx₁_L2
  filter_upwards [hx_bdd] with ω ⟨R, hR_pos, hR⟩
  refine ⟨M₁ * (R + 2 * ‖x₀‖) + M₂, by positivity, fun k hk ↦ ⟨?_, ?_⟩⟩
  · exact (hlin _ _ (hg_sub _)).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (hR k hk) hM₁.le) M₂).trans (by nlinarith [norm_nonneg x₀]))
  · have h1 := norm_euclideanProj_sub_le X (x k ω) x₀; rw [euclideanProj_eq_self hx₀] at h1
    have h2 : ‖euclideanProj X (x k ω)‖ ≤ ‖euclideanProj X (x k ω) - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (euclideanProj X (x k ω) - x₀) x₀
    exact (hlin _ _ (hg_sub _)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by linarith [norm_sub_le (x k ω) x₀, hR k hk]) hM₁.le) M₂)

/-- Counterexample showing that under all standing hypotheses of `prop_convergence` with
$x_1 \in L^2(\mathbb{P})$, no deterministic scalar bounds $\|x_k(\omega)\|$ a.s. for $k \ge 1$. -/
theorem prop_convergence_uniform_bound_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (γ δ s : ℕ → ℝ) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) (b : Fin 1 → ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (P : Measure ℕ)
      (x₁ : ℕ → EuclideanSpace ℝ (Fin 1)) (idx : ℕ → ℕ → Fin 1),
      IsProbabilityMeasure P ∧ ConvexBoundedSublevels f ∧ LinearSubgradGrowth f 1 1 ∧
        PenaltyStepSchedule γ δ s ∧ Measurable g ∧ (∀ x, g x ∈ subdiff f x) ∧ (∀ i, a i ≠ 0) ∧
        (feasibleSet a b).Nonempty ∧ IsUniformConstraintSampling ℱ x₁ idx P ∧ MemLp x₁ 2 P ∧
        ¬ ∃ M : ℝ, ∀ k, 1 ≤ k → ∀ᵐ ω ∂P,
          ‖randIncrementalIter g γ δ s a b x₁ idx k ω‖ ≤ M := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ if 0 ≤ x 0 then e₀ else -e₀
  let γ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (1 / 8 : ℝ)
  let δ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))
  let P : Measure ℕ := geomNatPMF.toMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let x₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (ω : ℝ) • e₀
  let idx : ℕ → ℕ → Fin 1 := fun _ _ ↦ 0
  have hg_sub : ∀ x, g x ∈ subdiff f x := fun x ↦ mem_subdiff_iff.mpr fun y ↦ by
    have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
      rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      exact (Real.sqrt_sq_eq_abs ‖z 0‖).trans (by simp)
    have hin : ⟪e₀, y - x⟫_ℝ = y 0 - x 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e₀]
    dsimp [f, g]; rw [hnorm1 x, hnorm1 y]; split_ifs with hx
    · rw [hin, abs_of_nonneg hx]; linarith [le_abs_self (y 0)]
    · rw [inner_neg_left, hin, abs_of_neg (not_le.mp hx)]; linarith [neg_le_abs (y 0)]
  have hgrowth : LinearSubgradGrowth f 1 1 := linearSubgradGrowth_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun x gx hgx ↦ by
      have h := mem_subdiff_iff.mp hgx (x + gx)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      have hsq : ‖gx‖ ^ 2 ≤ ‖gx‖ := by
        have hadd := norm_add_le x gx
        linarith [h]
      have hle1 : ‖gx‖ ≤ 1 := by by_contra! hgt; nlinarith
      nlinarith [norm_nonneg x]⟩
  have hrpow (p : ℝ) (hp : p < -1) : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p) :=
    (_root_.summable_nat_add_iff 1 (f := fun k : ℕ ↦ (k : ℝ) ^ p)).mpr
      (Real.summable_nat_rpow.mpr hp)
  have hsched : PenaltyStepSchedule γ δ s := penaltyStepSchedule_iff.mpr
    ⟨fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _,
      fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _,
      fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop,
      fun hs ↦ (Real.summable_nat_rpow.mp
        ((_root_.summable_nat_add_iff 1).mp hs)).not_ge (by norm_num),
      (hrpow (-(9 / 8)) (by norm_num)).congr fun k ↦ by
        have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        dsimp [s, γ, δ]; rw [← Real.rpow_add hk, ← Real.rpow_add hk]; norm_num,
      (hrpow (-(5 / 4)) (by norm_num)).congr fun k ↦ by
        have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        dsimp [s, γ]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk.le,
          ← Real.rpow_mul hk.le, ← Real.rpow_add hk]; norm_num⟩
  have hsamp : IsUniformConstraintSampling ℱ x₁ idx P := isUniformConstraintSampling_iff.mpr
    ⟨StronglyMeasurable.of_discrete, fun _ _ ↦ measurable_const, fun k _ ↦ by
      rw [show MeasurableSpace.comap (idx k) inferInstance = ⊥ from eq_bot_iff.mpr
        fun S ⟨T, _, hT⟩ ↦ MeasurableSpace.measurableSet_bot_iff.mpr (by
          by_cases h0 : (0 : Fin 1) ∈ T <;> [right; left] <;> ext ω <;> simp [← hT, idx, h0])]
      exact ProbabilityTheory.indep_bot_right (ℱ k),
      fun _ _ i ↦ by rw [Subsingleton.elim i 0]; simp [idx]⟩
  have hx₁_L2 : MemLp x₁ 2 P :=
    (memLp_two_iff_integrable_sq_norm StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr
      ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, by
        change (∫⁻ ω, ‖‖x₁ ω‖ ^ 2‖ₑ ∂P) < ⊤; rw [lintegral_countable']
        have hg_sum : Summable (fun ω : ℕ ↦ (ω : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ (ω + 1)) :=
          ((summable_pow_mul_geometric_of_norm_lt_one 2
            (by norm_num : ‖(2⁻¹ : ℝ)‖ < 1)).mul_right (2⁻¹ : ℝ)).congr fun _ ↦ by ring
        have hterm : ∀ ω, ‖‖x₁ ω‖ ^ 2‖ₑ * P {ω} =
            ENNReal.ofReal ((ω : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ (ω + 1)) := fun ω ↦ by
          rw [geomNatPMF_singleton, Real.eNorm_eq_ofReal (sq_nonneg _),
            show ‖x₁ ω‖ = (ω : ℝ) by simp [x₁, e₀, norm_smul],
            show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
              rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
        simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg_sum]
        exact ENNReal.ofReal_lt_top⟩
  refine ⟨f, g, γ, δ, s, (fun _ ↦ e₀), (fun _ ↦ 0), ℱ, P, x₁, idx, inferInstance,
    convexBoundedSublevels_iff.mpr ⟨convexOn_univ_norm, boundedSublevels_iff.mpr fun t ↦
      (Metric.isBounded_closedBall :
        Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) t)).subset
        fun _ hx ↦ by simpa [f, dist_zero_right] using hx⟩,
    hgrowth, hsched, Measurable.ite (measurableSet_le measurable_const
      (PiLp.continuous_apply 2 _ 0).measurable) measurable_const measurable_const,
    hg_sub, fun _ ↦ by simp [e₀], ⟨0, by simp [feasibleSet_def, constraintSet_def]⟩,
    hsamp, hx₁_L2, ?_⟩
  rintro ⟨M, hM⟩; have hae1 := hM 1 le_rfl; rw [randIncrementalIter_one] at hae1
  let ω₀ : ℕ := Nat.floor (max M 0) + 1
  exact not_ae_le_of_lt_geomNatPMF (ω₀ := ω₀) ((show ‖x₁ ω₀‖ = (ω₀ : ℝ) by
    simp [x₁, e₀, norm_smul]).symm ▸ (by dsimp [ω₀]; push_cast
                                         exact (le_max_left M 0).trans_lt (Nat.lt_floor_add_one _)))
    hae1

end Papers.arxiv_2311_00874
