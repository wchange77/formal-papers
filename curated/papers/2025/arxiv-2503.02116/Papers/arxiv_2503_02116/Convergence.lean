module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Soheil Mohajer, Behrouz
   Touri, "Multi-Agent Fact Checking", arXiv:2503.02116 (v1), https://arxiv.org/abs/2503.02116.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02116.Lyapunov
public import Papers.arxiv_2503_02116.MartingaleTruncation
public import PaperLib.Statistics.Clustering.BinaryMixtureEM

import PaperLib.Probability.StochasticApproximation.LyapunovShadowing
import PaperLib.Probability.StochasticApproximation.ExpandingTruncation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Expanding-Truncation Recurrence, Shadowing Stability, and Almost-Sure Convergence

Formalization in Lean 4 under standard Lean axioms of the perturbed Lyapunov descent and sublevel
invariance theorems, finite resetting recurrence on expanding truncation covers, asymptotic
shadowing and interval step-descent localization, deterministic trajectory convergence on
`convergenceEvent`, almost-sure convergence of the online fact-checking estimator to the interior
and singly-extreme equilibrium set, equivalence and conditional specialization under the interior
equilibrium conjecture, and a three-agent joint non-vacuity witness from Verma, Mohajer, and Touri,
"Multi-Agent Fact Checking" (`arXiv:2503.02116v1`).

## Main declarations

`lyapunovKL_step_descent_on_compact`, `lyapunovKL_step_descent_of_lt_sInf`,
`lyapunovKL_sublevel_step_invariance`, `exists_boundary_perturbation_notMem_extendedCube`,
`sublevel_invariance_meanField`, `exists_truncation_index_of_mem_convergenceEvent`,
`finite_nonzero_resettingCorrection_of_mem_convergenceEvent`,
`ae_finite_nonzero_resettingCorrection`, `shadowing_descent_resettingEstimator`,
`clusterPt_mem_finiteIcc_of_step_descent`, `not_unshifted_shadowing_rhs_outside_nbhd`,
`exists_clusterPt_outside_Icc_when_eps_eq_zero`,
`tendsto_infDist_equilibriumSet_of_mem_convergenceEvent`,
`limsup_infDist_equilibriumSet_eq_zero_of_mem_convergenceEvent`,
`ae_tendsto_infDist_equilibriumSet`, `ae_tendsto_infDist_equilibriumSet_explicitTruncationSet`,
`not_ae_tendsto_infDist_puncturedTruncationSet`, `outputProb_eq_binaryMixtureProb`,
`meanField_apply_eq_binaryMixtureEMDrift`,
`binaryMixtureEMEquilibriumConjecture_iff_interiorEquilibriumSet`,
`ae_tendsto_infDist_threePoint_union_boundary_of_conjecture`,
`joint_convergence_witness_three_agents`.

## Source correspondence

* Section 4, Theorem 2 and Conjecture 3: `ae_tendsto_infDist_equilibriumSet`,
  `ae_tendsto_infDist_equilibriumSet_explicitTruncationSet`,
  `binaryMixtureEMEquilibriumConjecture_iff_interiorEquilibriumSet`,
  `ae_tendsto_infDist_threePoint_union_boundary_of_conjecture`.
* Section 5.4 & Appendix E, Theorem 6 and Lemma 7: `sublevel_invariance_meanField`,
  `exists_truncation_index_of_mem_convergenceEvent`,
  `finite_nonzero_resettingCorrection_of_mem_convergenceEvent`,
  `ae_finite_nonzero_resettingCorrection`.
* Section 5.4 & Appendix F, Lemma 8, Lemma 9, Lemma 10, and Theorem 5:
  `lyapunovKL_step_descent_on_compact`, `lyapunovKL_step_descent_of_lt_sInf`,
  `lyapunovKL_sublevel_step_invariance`, `shadowing_descent_resettingEstimator`,
  `clusterPt_mem_finiteIcc_of_step_descent`,
  `tendsto_infDist_equilibriumSet_of_mem_convergenceEvent`,
  `limsup_infDist_equilibriumSet_eq_zero_of_mem_convergenceEvent`.

See `Papers/arxiv_2503_02116/README.md` (`## Formalization Notes`) for notes on statement
adjustments and counterexamples.
-/

public section

open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02116

/-! ### Perturbed Lyapunov Step Descent and Sublevel Invariance -/

section PerturbedDescent

variable {n : ℕ}

private lemma fderiv_lyapunovKL_smoothMeanField_eq_inner (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    fderiv ℝ (lyapunovKL π) x (smoothMeanField π x) =
      inner ℝ (gradient (lyapunovKL π) x) (meanField π x) := by
  rw [← meanField_eq_smooth π hx, inner_gradient_left]

/-- Uniform perturbed Lyapunov step descent on any compact subset `K ⊆ extendedCube n` where
`δ < |⟨∇V(θ), f(θ)⟩|`: for small step size `ρ ∈ [0, lam]` and perturbation `‖ζ‖ ≤ β`, the step
`θ + ρ • meanField π θ + ρ • ζ` remains in `smoothDomain n` and decreases `lyapunovKL π` by at
least `ρ * δ`. -/
theorem lyapunovKL_step_descent_on_compact (π : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ extendedCube n)
    {δ : ℝ} (hstrict : ∀ θ ∈ K, δ < |inner ℝ (gradient (lyapunovKL π) θ) (meanField π θ)|) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ β : ℝ, 0 < β ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) lam, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖ζ‖ ≤ β →
        ∀ θ ∈ K, θ + ρ • meanField π θ + ρ • ζ ∈ smoothDomain n ∧
          lyapunovKL π (θ + ρ • meanField π θ + ρ • ζ) ≤ lyapunovKL π θ - ρ * δ := by
  obtain ⟨lam, hlam, β, hβ, hdesc⟩ := ProbabilityTheory.closedSet_descent_of_contDiffOn_open
    (isOpen_smoothDomain n) (contDiffOn_smoothMeanField π).continuousOn
    ((contDiffOn_lyapunovKL π).of_le le_top) hK
    (hK_sub.trans (extendedCube_subset_smoothDomain n)) (δ := δ) fun θ hθ ↦ by
      rw [fderiv_lyapunovKL_smoothMeanField_eq_inner π (hK_sub hθ)]
      have hle := inner_gradient_lyapunovKL_meanField_le_zero π (hK_sub hθ)
      have habs := hstrict θ hθ
      rw [abs_of_nonpos hle] at habs; linarith
  refine ⟨lam, hlam, β, hβ, fun ρ hρ ζ hζ θ hθ ↦ ?_⟩
  have h := hdesc ρ hρ ζ hζ θ hθ
  rwa [← meanField_eq_smooth π (hK_sub hθ), smul_add, ← add_assoc] at h

/-- Infimum-form corollary of `lyapunovKL_step_descent_on_compact` on a compact subset
`K ⊆ extendedCube n` when `0 < δ < sInf ((fun θ ↦ |⟨∇V(θ), f(θ)⟩|) '' K)`. -/
theorem lyapunovKL_step_descent_of_lt_sInf (π : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ extendedCube n)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < sInf ((fun θ ↦ |inner ℝ (gradient (lyapunovKL π) θ) (meanField π θ)|) '' K)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ β : ℝ, 0 < β ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) lam, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖ζ‖ ≤ β →
        ∀ θ ∈ K, θ + ρ • meanField π θ + ρ • ζ ∈ smoothDomain n ∧
          lyapunovKL π (θ + ρ • meanField π θ + ρ • ζ) ≤ lyapunovKL π θ - ρ * δ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp only [Set.image_empty, Real.sInf_empty] at hδ_lt; linarith
  · exact lyapunovKL_step_descent_on_compact π hK hK_sub fun θ hθ ↦
      hδ_lt.trans_le (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨θ, hθ, rfl⟩)

/-- Perturbed one-step sublevel stability above `equilibriumSet π`: for `π ∈ openCube n` and
`M₀ < M` with `equilibriumSet π ⊆ {x ∈ extendedCube n | lyapunovKL π x < M₀}`, there exist
`lam > 0` and `β > 0` such that for all `ρ ∈ [0, lam]`, `‖ζ‖ ≤ β`, and `θ ∈ sublevelSet π M`, the
perturbed step `y = θ + ρ • meanField π θ + ρ • ζ` lies in `smoothDomain n` with
`lyapunovKL π y ≤ M` (and hence lies in `sublevelSet π M` whenever `y ∈ extendedCube n`). -/
theorem lyapunovKL_sublevel_step_invariance {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {M₀ M : ℝ} (hM : M₀ < M)
    (heq_bdd : equilibriumSet π ⊆ {x ∈ extendedCube n | lyapunovKL π x < M₀}) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ β : ℝ, 0 < β ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) lam, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖ζ‖ ≤ β →
        ∀ θ ∈ sublevelSet π M,
          (θ + ρ • meanField π θ + ρ • ζ ∈ smoothDomain n ∧
            lyapunovKL π (θ + ρ • meanField π θ + ρ • ζ) ≤ M) ∧
          (θ + ρ • meanField π θ + ρ • ζ ∈ extendedCube n →
            θ + ρ • meanField π θ + ρ • ζ ∈ sublevelSet π M) := by
  let M' : ℝ := (M₀ + M) / 2
  have hM₀_lt : M₀ < M' := by dsimp [M']; linarith
  have hM'_lt : M' < M := by dsimp [M']; linarith
  have hW'_comp : IsCompact (sublevelSet π M') := isCompact_sublevelSet hπ M'
  have hW'_sm : sublevelSet π M' ⊆ smoothDomain n := fun _ hx ↦
    extendedCube_subset_smoothDomain n (mem_sublevelSet_iff.1 hx).1
  obtain ⟨r₁, hr₁, hsub_open⟩ := hW'_comp.exists_cthickening_subset_open
    (isOpen_smoothDomain n) hW'_sm
  obtain ⟨r₂, hr₂, hcomp_thick⟩ := hW'_comp.exists_isCompact_cthickening
  let r : ℝ := min r₁ r₂
  let W_thick : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening r (sublevelSet π M')
  have hW_thick_comp : IsCompact W_thick := hcomp_thick.of_isClosed_subset
    Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right _ _) _)
  have hW_thick_sm : W_thick ⊆ smoothDomain n :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hsub_open
  obtain ⟨s, hs_pos, hs_unif⟩ := Metric.uniformContinuousOn_iff.1
    (hW_thick_comp.uniformContinuousOn_of_continuous
      ((contDiffOn_lyapunovKL π).continuousOn.mono hW_thick_sm)) (M - M') (sub_pos.2 hM'_lt)
  let lam₀ : ℝ := min r (s / 2) / ((n : ℝ) + 2)
  have hlam₀_pos : 0 < lam₀ := by
    have : 0 < r := lt_min hr₁ hr₂
    positivity
  let K_col : Set (EuclideanSpace ℝ (Fin n)) := sublevelSet π M ∩ {x | M' ≤ lyapunovKL π x}
  have hK_col_comp : IsCompact K_col := by
    refine (isCompact_sublevelSet hπ M).of_isClosed_subset ?_ Set.inter_subset_left
    have hW_sm : sublevelSet π M ⊆ smoothDomain n := fun _ hx ↦
      extendedCube_subset_smoothDomain n (mem_sublevelSet_iff.1 hx).1
    exact ((contDiffOn_lyapunovKL π).continuousOn.mono hW_sm).preimage_isClosed_of_isClosed
      (isCompact_sublevelSet hπ M).isClosed (isClosed_Ici (a := M'))
  have hK_col_step : ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ ρ ∈ Set.Icc (0 : ℝ) lam₁,
      ∀ ζ : EuclideanSpace ℝ (Fin n), ‖ζ‖ ≤ β₁ → ∀ θ ∈ K_col,
        θ + ρ • meanField π θ + ρ • ζ ∈ smoothDomain n ∧
          lyapunovKL π (θ + ρ • meanField π θ + ρ • ζ) ≤ lyapunovKL π θ := by
    rcases K_col.eq_empty_or_nonempty with hcol_emp | hcol_ne
    · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ θ hθ ↦ by rw [hcol_emp] at hθ; exact False.elim hθ⟩
    · have hcont_ip : ContinuousOn
          (fun θ ↦ |inner ℝ (gradient (lyapunovKL π) θ) (meanField π θ)|) K_col := by
        have hsm_sub : K_col ⊆ smoothDomain n := fun _ hx ↦
          extendedCube_subset_smoothDomain n (mem_sublevelSet_iff.1 hx.1).1
        have h1 : ContinuousOn (fun θ ↦ fderiv ℝ (lyapunovKL π) θ (smoothMeanField π θ))
            (smoothDomain n) :=
          (((contDiffOn_lyapunovKL π).of_le le_top).continuousOn_fderiv_of_isOpen
            (isOpen_smoothDomain n) le_rfl).clm_apply (contDiffOn_smoothMeanField π).continuousOn
        exact (h1.abs.mono hsm_sub).congr fun θ hθ ↦ congrArg abs
          (fderiv_lyapunovKL_smoothMeanField_eq_inner π (mem_sublevelSet_iff.1 hθ.1).1).symm
      obtain ⟨θ_min, hθ_min, hmin⟩ := hK_col_comp.exists_isMinOn hcol_ne hcont_ip
      have hpos_min : 0 < |inner ℝ (gradient (lyapunovKL π) θ_min) (meanField π θ_min)| := by
        have hθ_ext : θ_min ∈ extendedCube n := (mem_sublevelSet_iff.1 hθ_min.1).1
        have hnot_eq : θ_min ∉ equilibriumSet π := fun heq ↦
          not_lt.2 hθ_min.2 ((heq_bdd heq).2.trans hM₀_lt)
        have hlt := fderiv_lyapunovKL_smoothMeanField_lt_zero π ⟨hθ_ext, hnot_eq⟩
        rw [fderiv_lyapunovKL_smoothMeanField_eq_inner π hθ_ext] at hlt
        exact abs_pos.2 hlt.ne
      let δ : ℝ := |inner ℝ (gradient (lyapunovKL π) θ_min) (meanField π θ_min)| / 2
      obtain ⟨lam₁, hlam₁, β₁, hβ₁, hdesc⟩ := lyapunovKL_step_descent_on_compact π hK_col_comp
        (fun _ hx ↦ (mem_sublevelSet_iff.1 hx.1).1) (δ := δ) fun θ hθ ↦
          (half_lt_self hpos_min).trans_le (hmin hθ)
      exact ⟨lam₁, hlam₁, β₁, hβ₁, fun ρ hρ ζ hζ θ hθ ↦
        ⟨(hdesc ρ hρ ζ hζ θ hθ).1,
          (hdesc ρ hρ ζ hζ θ hθ).2.trans (sub_le_self _ (mul_nonneg hρ.1 (half_pos hpos_min).le))⟩⟩
  obtain ⟨lam₁, hlam₁_pos, β₁, hβ₁_pos, hcol⟩ := hK_col_step
  refine ⟨min lam₀ lam₁, lt_min hlam₀_pos hlam₁_pos, min 1 β₁, lt_min one_pos hβ₁_pos,
    fun ρ hρ ζ hζ θ hθ ↦ ?_⟩
  suffices hmain : θ + ρ • meanField π θ + ρ • ζ ∈ smoothDomain n ∧
      lyapunovKL π (θ + ρ • meanField π θ + ρ • ζ) ≤ M from
    ⟨hmain, fun hy_ext ↦ mem_sublevelSet_iff.2 ⟨hy_ext, hmain.2⟩⟩
  by_cases hlow : lyapunovKL π θ ≤ M'
  · have hθ_W' : θ ∈ sublevelSet π M' := mem_sublevelSet_iff.2 ⟨(mem_sublevelSet_iff.1 hθ).1, hlow⟩
    have hnorm_f : ‖meanField π θ‖ ≤ n := by
      have hsq : ‖meanField π θ‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ i : Fin n, ‖meanField π θ i‖ ^ 2
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              exact (sq_le_one_iff_abs_le_one _).2 (abs_meanField_le_one
                (openCube_subset_closedCube n hπ) (mem_sublevelSet_iff.1 hθ).1 i)
          _ = n := by simp
          _ ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · norm_num
            · have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
              nlinarith
      nlinarith [norm_nonneg (meanField π θ), Nat.cast_nonneg (α := ℝ) n]
    set y := θ + ρ • meanField π θ + ρ • ζ
    have hdist : dist y θ ≤ min r (s / 2) := by
      rw [show y = θ + ρ • (meanField π θ + ζ) by dsimp [y]; rw [smul_add, add_assoc],
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.1]
      have hsum_le : ‖meanField π θ + ζ‖ ≤ (n : ℝ) + 1 :=
        (norm_add_le _ _).trans (add_le_add hnorm_f (hζ.trans (min_le_left _ _)))
      have hρ_le : ρ ≤ lam₀ := hρ.2.trans (min_le_left _ _)
      calc ρ * ‖meanField π θ + ζ‖ ≤ lam₀ * ((n : ℝ) + 2) :=
            mul_le_mul hρ_le (hsum_le.trans (by linarith)) (norm_nonneg _) hlam₀_pos.le
        _ = min r (s / 2) := div_mul_cancel₀ _ (by positivity)
    have hy_thick : y ∈ W_thick := Metric.mem_cthickening_iff.2
      ((Metric.infEDist_le_edist_of_mem hθ_W').trans
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist.trans (min_le_left _ _))))
    refine ⟨hW_thick_sm hy_thick, ?_⟩
    have hosc := hs_unif y hy_thick θ (Metric.self_subset_cthickening _ hθ_W')
      ((hdist.trans (min_le_right _ _)).trans_lt (half_lt_self hs_pos))
    rw [Real.dist_eq] at hosc; linarith [(abs_lt.1 hosc).2]
  · push Not at hlow
    have hc := hcol ρ ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩ ζ (hζ.trans (min_le_right _ _))
      θ ⟨hθ, hlow.le⟩
    exact ⟨hc.1, hc.2.trans (mem_sublevelSet_iff.1 hθ).2⟩

/-- Boundary-exit counterexample on `sublevelSet`: for `π = (1 / 4, 1 / 4) ∈ openCube 2` and
`θ = (0, 1 / 2) ∈ boundarySetAt 2 0`, for any `M ≥ lyapunovKL π θ` and any positive thresholds
`lam > 0` and `β > 0`, choosing `ρ = lam` and `ζ = (-β / 2, 0)` yields `‖ζ‖ ≤ β` and
`θ ∈ sublevelSet π M`, yet `θ + ρ • meanField π θ + ρ • ζ ∉ extendedCube 2`. -/
theorem exists_boundary_perturbation_notMem_extendedCube :
    let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    π ∈ openCube 2 ∧ θ ∈ boundarySetAt 2 0 ∧
      ∀ {M : ℝ}, lyapunovKL π θ ≤ M → ∀ {lam β : ℝ}, 0 < lam → 0 < β →
        ∃ ρ ∈ Set.Icc 0 lam, ∃ ζ : EuclideanSpace ℝ (Fin 2), ‖ζ‖ ≤ β ∧
          θ ∈ sublevelSet π M ∧ θ + ρ • meanField π θ + ρ • ζ ∉ extendedCube 2 := by
  intro π θ
  have hπ : π ∈ openCube 2 := mem_openCube_iff.2 fun i ↦ by fin_cases i <;> simp [π] <;> norm_num
  have hθ : θ ∈ boundarySetAt 2 0 := mem_boundarySetAt_iff.2 ⟨Or.inl rfl, fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | (simp [θ]; norm_num)⟩
  refine ⟨hπ, hθ, fun {M} hM {lam β} hlam hβ ↦ ?_⟩
  let ζ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-β / 2, 0]
  have hζ_norm : ‖ζ‖ ≤ β := by
    have hsq : ‖ζ‖ ^ 2 = (β / 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, ζ]
      change (-β / 2) ^ 2 + (0 : ℝ) ^ 2 = (β / 2) ^ 2; ring
    nlinarith [norm_nonneg ζ]
  refine ⟨lam, ⟨hlam.le, le_rfl⟩, ζ, hζ_norm, mem_sublevelSet_iff.2
    ⟨boundarySet_subset_extendedCube 2 (boundarySetAt_subset_boundarySet 2 0 hθ), hM⟩,
    fun hmem ↦ ?_⟩
  have h0_nonneg : 0 ≤ (θ + lam • meanField π θ + lam • ζ) 0 :=
    (mem_closedCube_iff.1 (extendedCube_subset_closedCube 2 hmem) 0).1
  have hf0 : meanField π θ 0 = 0 := meanField_apply_eq_zero_of_mem_boundarySetAt π hθ
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hf0, mul_zero, add_zero] at h0_nonneg
  change 0 ≤ 0 + lam * (-β / 2) at h0_nonneg
  nlinarith

end PerturbedDescent

/-! ### Sublevel Trajectory Invariance and Expanding-Truncation Recurrence -/

section RecurrenceAndShadowing

variable {n : ℕ}

/-- Trajectory sublevel invariance for noisy Euler recursions of `meanField π` on `extendedCube n`:
for `π ∈ openCube n` and `M₀ < M` with `equilibriumSet π ⊆ {x ∈ extendedCube n | V(x) < M₀}`,
there exist `δ₀ > 0` and `lam₀ > 0` such that any trajectory in `extendedCube n` starting in
`sublevelSet π M₀` with step sizes in `[0, lam₀]` and partial noise sums bounded by `δ₀` remains
in `sublevelSet π M` at every step `k ≤ t`. -/
theorem sublevel_invariance_meanField {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {M₀ M : ℝ} (hM : M₀ < M)
    (heq_bdd : equilibriumSet π ⊆ {x ∈ extendedCube n | lyapunovKL π x < M₀}) :
    ∃ δ₀ > 0, ∃ lam₀ > 0,
      ∀ (θ : ℕ → EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n))
        (t : ℕ),
        1 ≤ t → (∀ k ≤ t, θ k ∈ extendedCube n) → θ 0 ∈ sublevelSet π M₀ →
        (∀ k < t, θ (k + 1) = θ k + η k • (meanField π (θ k) + ξ k)) →
        (∀ k < t, 0 ≤ η k ∧ η k ≤ lam₀) →
        (∀ k ≤ t, ‖∑ l ∈ Finset.range k, η l • ξ l‖ ≤ δ₀) →
        ∀ k ≤ t, θ k ∈ sublevelSet π M := by
  obtain ⟨δ₀, hδ₀, lam₀, hlam₀, hinv⟩ := ProbabilityTheory.sublevel_invariance_of_contDiffOn_open
    (isOpen_smoothDomain n) (extendedCube_subset_smoothDomain n)
    (contDiffOn_smoothMeanField π).continuousOn ((contDiffOn_lyapunovKL π).of_le le_top) hM
    (fun M' ↦ by rw [← sublevelSet_def]; exact isCompact_sublevelSet hπ M')
    (fun x hxX hxV ↦ fderiv_lyapunovKL_smoothMeanField_lt_zero π
      ⟨hxX, fun hxE ↦ not_lt_of_ge hxV.le (heq_bdd hxE).2⟩)
  refine ⟨δ₀, hδ₀, lam₀, hlam₀, fun θ η ξ t ht hθX hθ0 hrec hη hS k hk ↦
    mem_sublevelSet_iff.2 ⟨hθX k hk, hinv θ η ξ t ht hθX (mem_sublevelSet_iff.1 hθ0).2
      (fun j hj ↦ by rw [← meanField_eq_smooth π (hθX j hj.le)]; exact hrec j hj) hη hS k hk⟩⟩

private lemma expandingTruncation_core_of_mem_convergenceEvent {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) {R : ℕ → Ω → Verdict n} {ω : Ω}
    (hω : ω ∈ convergenceEvent π K P_reset P_init η R) :
    ∃ q_star : ℕ,
      (∀ t : ℕ, resettingCounter K P_reset P_init η R t ω ≤ q_star) ∧
      equilibriumSet π ⊆ K q_star ∧
      Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
        (equilibriumSet π)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
        (equilibriumSet π ∩ K q_star)) atTop (𝓝 0) := by
  obtain ⟨hK_weak, hK_exh⟩ := isExpandingTruncationCover_iff.1 hK
  obtain ⟨_, hK_comp, hK_mono⟩ := isWeakTruncationCover_iff.1 hK_weak
  obtain ⟨hη_pos, _, hη_not_sum, _⟩ := isStepSizeSeq_iff.1 hη
  have hK_sub : ∀ q, K q ⊆ extendedCube n := hK_weak.subset_extendedCube
  obtain ⟨L, hL⟩ := mem_convergenceEvent_iff.1 hω
  let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω
  have hiter_eq : ∀ t : ℕ,
      ProbabilityTheory.expandingTruncationIter K P_reset (smoothMeanField π) η ξ P_init t =
        resettingEstimator K P_reset P_init η R t ω := fun t ↦
    (resettingEstimator_eq_expandingTruncationIter π hK_sub hK_mono hinit hreset η R t ω).symm
  have hidx_eq : ∀ t : ℕ,
      ProbabilityTheory.expandingTruncationIndex K P_reset (smoothMeanField π) η ξ P_init t =
        resettingCounter K P_reset P_init η R t ω := fun t ↦
    (resettingCounter_eq_expandingTruncationIndex π hK_sub hK_mono hinit hreset η R t ω).symm
  obtain ⟨T_mem, hT_mem⟩ :=
    (hη.tendsto_zero.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  obtain ⟨M₀, _, hM₀⟩ := exists_lyapunov_upper_bound_on_equilibriumSet hπ
  obtain ⟨q_star, hq_le, hΛ_sub, htend_Λ, htend_inter⟩ :=
    ProbabilityTheory.expandingTruncation_finite_resets_and_tendsto_infDist
      (isOpen_smoothDomain n) (extendedCube_subset_smoothDomain n)
      (contDiffOn_smoothMeanField π).continuousOn ((contDiffOn_lyapunovKL π).of_le le_top)
      (fun M' ↦ by rw [← sublevelSet_def]; exact isCompact_sublevelSet hπ M')
      (fun x hx ↦ fderiv_lyapunovKL_smoothMeanField_lt_zero π hx)
      hK_comp hK_sub (fun q ↦ hK_mono (Nat.le_succ q))
      (fun W hW_sub hW_comp ↦ hK_exh W hW_comp hW_sub)
      (isClosed_equilibriumSet hπ) (equilibriumSet_subset_extendedCube π)
      ⟨M₀, fun x hx ↦ (hM₀ hx).2⟩ (interior_image_equilibriumSet_eq_empty hπ)
      hreset hη_pos hη.tendsto_zero hη_not_sum hL.cauchySeq
      ⟨T_mem, fun t ht ↦ by
        rw [hiter_eq t]
        have hx_ext := resettingEstimator_mem_extendedCube hK_sub hK_mono hinit hreset η R t ω
        rw [← meanField_eq_smooth π hx_ext, show meanField π
            (resettingEstimator K P_reset P_init η R t ω) + ξ t =
            stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) by
          dsimp [ξ]; rw [resettingMartingaleDiff_def]; abel]
        exact add_smul_stochasticUpdateField_mem_extendedCube hx_ext (hη_pos t).le (hT_mem t ht)⟩
  refine ⟨q_star, fun t ↦ (hidx_eq t) ▸ hq_le t, hΛ_sub,
    htend_Λ.congr (fun t ↦ congrArg (Metric.infDist · _) (hiter_eq t)),
    htend_inter.congr (fun t ↦ congrArg (Metric.infDist · _) (hiter_eq t))⟩

/-- On every sample path `ω ∈ convergenceEvent`, there exists a truncation index `q` such that all
iterates `resettingEstimator ... t ω` lie in `K q`, the reset counter never exceeds `q`, and
`equilibriumSet π ⊆ K q`. -/
theorem exists_truncation_index_of_mem_convergenceEvent {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) {R : ℕ → Ω → Verdict n} {ω : Ω}
    (hω : ω ∈ convergenceEvent π K P_reset P_init η R) :
    ∃ q : ℕ, (∀ t : ℕ, resettingEstimator K P_reset P_init η R t ω ∈ K q) ∧
      (∀ t : ℕ, resettingCounter K P_reset P_init η R t ω ≤ q) ∧ equilibriumSet π ⊆ K q := by
  obtain ⟨q, hq_le, hΛ_sub, _, _⟩ :=
    expandingTruncation_core_of_mem_convergenceEvent hπ hK hinit hreset hη hω
  have hmono := (isWeakTruncationCover_iff.1 (isExpandingTruncationCover_iff.1 hK).1).2.2
  exact ⟨q, fun t ↦ hmono (hq_le t) (resettingEstimator_mem_active hmono hinit hreset η R t ω),
    hq_le, hΛ_sub⟩

/-- Along every sample path `ω ∈ convergenceEvent`, the resetting correction `resettingCorrection`
is nonzero at most finitely many times. -/
theorem finite_nonzero_resettingCorrection_of_mem_convergenceEvent {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) {R : ℕ → Ω → Verdict n} {ω : Ω}
    (hω : ω ∈ convergenceEvent π K P_reset P_init η R) :
    {t : ℕ | resettingCorrection K P_reset P_init η R t ω ≠ 0}.Finite := by
  obtain ⟨q, _, hq_le, _⟩ :=
    exists_truncation_index_of_mem_convergenceEvent hπ hK hinit hreset hη hω
  obtain ⟨hK_weak, _⟩ := isExpandingTruncationCover_iff.1 hK
  obtain ⟨_, _, hK_mono⟩ := isWeakTruncationCover_iff.1 hK_weak
  obtain ⟨hη_pos, _, _, _⟩ := isStepSizeSeq_iff.1 hη
  have hK_sub := hK_weak.subset_extendedCube
  let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω
  have hidx_eq : ∀ t : ℕ,
      ProbabilityTheory.expandingTruncationIndex K P_reset (smoothMeanField π) η ξ P_init t =
        resettingCounter K P_reset P_init η R t ω := fun t ↦
    (resettingCounter_eq_expandingTruncationIndex π hK_sub hK_mono hinit hreset η R t ω).symm
  obtain ⟨T_q, _, _, _, htail⟩ :=
    ProbabilityTheory.expandingTruncation_eventually_const_of_bddAbove K P_reset (smoothMeanField π)
      η ξ P_init (fun _ ↦ hK_mono (Nat.zero_le _) hreset) (B := q)
      (fun t ↦ (hidx_eq t).trans_le (hq_le t))
  refine (Set.finite_lt_nat T_q).subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq] at ht ⊢
  by_contra hnot
  have hge : T_q ≤ t := not_lt.1 hnot
  have h0 :=
    (resettingCorrection_eq_zero_iff (P_init := P_init) hK_mono hreset (hη_pos t).ne' R ω).2
  have hc1 := (htail t hge).1
  have hc2 := (htail (t + 1) (Nat.le_succ_of_le hge)).1
  rw [hidx_eq] at hc1 hc2
  exact ht (h0 (hc2.trans hc1.symm))

/-- With probability one under any `IsBSCFactCheckingProcess`, `resettingCorrection` is nonzero only
finitely often. -/
theorem ae_finite_nonzero_resettingCorrection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool}
    {R : ℕ → Ω → Verdict n} (h : IsBSCFactCheckingProcess μ π S R)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) :
    ∀ᵐ ω ∂μ, {t : ℕ | resettingCorrection K P_reset P_init η R t ω ≠ 0}.Finite :=
  (ae_mem_convergenceEvent h (isExpandingTruncationCover_iff.1 hK).1 hinit hreset
    (isStepSizeSeq_iff.1 hη).2.2.2).mono fun _ hω ↦
      finite_nonzero_resettingCorrection_of_mem_convergenceEvent h.param_mem_openCube hK hinit
        hreset hη hω

/-- Asymptotic shadowing descent for `resettingEstimator` on `convergenceEvent`: given a truncation
index `q` bounding `resettingCounter ... ω` and a subset `N_nbhd` whose interior keeps
`⟨∇V(θ), f(θ)⟩ < 0` on `K q \ interior N_nbhd`, there exist `δ > 0`, `ε > 0`, `lam > 0` such that
for any `δ' ∈ (0, δ]`, `lam' ∈ (0, lam]`, and `η_tol > 0`, a shadowing sequence `P_hat` tracks
`resettingEstimator` within `δ'` (and `lyapunovKL π` within `η_tol`) after some `T` and satisfies
the one-step descent inequality outside `N_nbhd`. -/
theorem shadowing_descent_resettingEstimator {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} {K : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsWeakTruncationCover K) {P_reset P_init : EuclideanSpace ℝ (Fin n)}
    (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0) {η : ℕ → ℝ} (hη : IsStepSizeSeq η)
    {R : ℕ → Ω → Verdict n} {ω : Ω} (hω : ω ∈ convergenceEvent π K P_reset P_init η R)
    {q : ℕ} (hq : ∀ t : ℕ, resettingCounter K P_reset P_init η R t ω ≤ q)
    {N_nbhd : Set (EuclideanSpace ℝ (Fin n))}
    (hN_neg : ∀ θ ∈ K q \ interior N_nbhd,
      inner ℝ (gradient (lyapunovKL π) θ) (meanField π θ) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ δ' ∈ Set.Ioc 0 δ, ∀ lam' ∈ Set.Ioc 0 lam, ∀ η_tol > 0,
        ∃ T : ℕ, ∃ P_hat : ℕ → EuclideanSpace ℝ (Fin n),
          (∀ j ≥ T, ‖resettingEstimator K P_reset P_init η R j ω - P_hat j‖ ≤ δ') ∧
          (∀ j ≥ T, η (j - 1) ≤ lam') ∧
          (∀ j ≥ T, |lyapunovKL π (resettingEstimator K P_reset P_init η R j ω) -
            lyapunovKL π (P_hat j)| ≤ η_tol) ∧
          (∀ j ≥ T + 1, lyapunovKL π (P_hat j) ≤ lyapunovKL π (P_hat (j - 1)) - η (j - 1) * ε +
            (η_tol + η (j - 1) * ε) * Set.indicator N_nbhd (fun _ ↦ (1 : ℝ)) (P_hat (j - 1))) := by
  obtain ⟨_, hK_comp, hK_mono⟩ := isWeakTruncationCover_iff.1 hK
  obtain ⟨hη_pos, _, _, _⟩ := isStepSizeSeq_iff.1 hη
  have hK_sub := hK.subset_extendedCube
  obtain ⟨L, hL⟩ := mem_convergenceEvent_iff.1 hω
  let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω
  have hiter_eq : ∀ t : ℕ,
      ProbabilityTheory.expandingTruncationIter K P_reset (smoothMeanField π) η ξ P_init t =
        resettingEstimator K P_reset P_init η R t ω := fun t ↦
    (resettingEstimator_eq_expandingTruncationIter π hK_sub hK_mono hinit hreset η R t ω).symm
  have hidx_eq : ∀ t : ℕ,
      ProbabilityTheory.expandingTruncationIndex K P_reset (smoothMeanField π) η ξ P_init t =
        resettingCounter K P_reset P_init η R t ω := fun t ↦
    (resettingCounter_eq_expandingTruncationIndex π hK_sub hK_mono hinit hreset η R t ω).symm
  obtain ⟨T_q, _, q_max, _, htail⟩ :=
    ProbabilityTheory.expandingTruncation_eventually_const_of_bddAbove K P_reset (smoothMeanField π)
      η ξ P_init (fun _ ↦ hK_mono (Nat.zero_le _) hreset) (B := q)
      (fun t ↦ (hidx_eq t).trans_le (hq t))
  have hqm_le_q : q_max ≤ q := by
    have h1 := (htail T_q le_rfl).1; rw [hidx_eq] at h1; exact h1 ▸ hq T_q
  obtain ⟨P_hat, δ, hδ, ε, hε, lam, hlam, hshadow⟩ :=
    ProbabilityTheory.shadowing_descent_of_contDiffOn_open
      (isOpen_smoothDomain n) (extendedCube_subset_smoothDomain n)
      (contDiffOn_smoothMeanField π).continuousOn ((contDiffOn_lyapunovKL π).of_le le_top)
      (hK_comp q) (hK_sub q) isOpen_interior
      (fun θ hθ ↦ by
        rw [fderiv_lyapunovKL_smoothMeanField_eq_inner π (hK_sub q hθ.1)]
        exact hN_neg θ hθ)
      (x := fun k ↦ resettingEstimator K P_reset P_init η R k ω) (a := η) (ξ := ξ) (T_q := T_q)
      (fun k hk ↦ by
        obtain ⟨_, hmem_qm, hstep⟩ := htail k hk
        rw [hiter_eq k, hiter_eq (k + 1)] at hstep
        rw [hiter_eq k] at hmem_qm
        exact ⟨hK_mono hqm_le_q hmem_qm, hstep⟩)
      (fun k ↦ (hη_pos k).le) hη.tendsto_zero hL.cauchySeq
  refine ⟨δ, hδ, ε, hε, lam, hlam, fun δ' hδ' lam' hlam' η_tol hη_tol ↦ ?_⟩
  obtain ⟨T, _, hd1, hd2, hd3, hd4⟩ := hshadow δ' hδ' lam' hlam' η_tol hη_tol
  refine ⟨T, P_hat, hd1, hd2, hd3, fun j hj ↦ (hd4 j hj).trans ?_⟩
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (add_nonneg hη_tol.le (mul_nonneg (hη_pos (j - 1)).le hε.le))) _
  classical
  by_cases hm : P_hat (j - 1) ∈ interior N_nbhd
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (interior_subset hm)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_apply]; split_ifs <;> norm_num

/-- Finite-interval step-descent localization for bounded real sequences driven by a step-size
schedule `IsStepSizeSeq η` and a positive descent rate `0 < ε`. -/
theorem clusterPt_mem_finiteIcc_of_step_descent {η : ℕ → ℝ} (hη : IsStepSizeSeq η)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) (a b : Fin m → ℝ) {u : ℕ → ℝ}
    (hu_below : BddBelow (Set.range u))
    (hstep : ∀ η_tol > 0, ∃ J : ℕ, ∀ j ≥ J, u (j + 1) ≤ u j - η j * ε +
      (η_tol + η j * ε) * Set.indicator (⋃ i : Fin m, Set.Icc (a i) (b i)) (fun _ ↦ (1 : ℝ)) (u j))
    {x : ℝ} (hx : MapClusterPt x atTop u) : x ∈ ⋃ i : Fin m, Set.Icc (a i) (b i) := by
  obtain ⟨hη_pos, _, hη_not_sum, _⟩ := isStepSizeSeq_iff.1 hη
  exact ProbabilityTheory.tendsto_closed_of_step_descent_near_closed
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc) hu_below (fun j ↦ (hη_pos j).le) hη_not_sum
    hε hstep hx

/-- Counterexample to the unshifted right-hand side `V(P̂_pr(j))` in the shadowing step inequality:
whenever `P_hat (j - 1) ∉ N_nbhd`, `0 < η (j - 1)`, and `0 < ε`, the unshifted inequality
`V(P_hat j) ≤ V(P_hat j) - η(j - 1) * ε + (η_tol + η(j - 1) * ε) * 1_{N_nbhd}(P_hat (j - 1))`
is impossible. -/
theorem not_unshifted_shadowing_rhs_outside_nbhd {π : EuclideanSpace ℝ (Fin n)}
    {N_nbhd : Set (EuclideanSpace ℝ (Fin n))} {P_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {η : ℕ → ℝ} {ε η_tol : ℝ} {j : ℕ} (hnotMem : P_hat (j - 1) ∉ N_nbhd)
    (hη_pos : 0 < η (j - 1)) (hε_pos : 0 < ε) :
    ¬ (lyapunovKL π (P_hat j) ≤ lyapunovKL π (P_hat j) - η (j - 1) * ε +
      (η_tol + η (j - 1) * ε) * Set.indicator N_nbhd (fun _ ↦ (1 : ℝ)) (P_hat (j - 1))) := by
  rw [Set.indicator_of_notMem hnotMem, mul_zero, add_zero]
  intro hle; linarith [mul_pos hη_pos hε_pos]

/-- Counterexample to step-descent localization when `0 < ε` is omitted (`ε = 0`): for harmonic
step sizes `η t = 1 / (t + 1)` (`IsStepSizeSeq`), `A = [0, 1]`, and the bounded constant sequence
`u j = 2`, the step inequality holds with `ε = 0` for all `j`, yet `2` is a cluster point of `u`
outside `[0, 1]`. -/
theorem exists_clusterPt_outside_Icc_when_eps_eq_zero :
    let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let u : ℕ → ℝ := fun _ ↦ 2
    IsStepSizeSeq η ∧ BddBelow (Set.range u) ∧ BddAbove (Set.range u) ∧
      (∀ η_tol > 0, ∃ J : ℕ, ∀ j ≥ J, u (j + 1) ≤ u j - η j * 0 +
        (η_tol + η j * 0) * Set.indicator (⋃ i : Fin 1, Set.Icc (a i) (b i))
          (fun _ ↦ (1 : ℝ)) (u j)) ∧
      MapClusterPt 2 atTop u ∧ (2 : ℝ) ∉ ⋃ i : Fin 1, Set.Icc (a i) (b i) := by
  intro η a b u
  refine ⟨isStepSizeSeq_one_div_succ, ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun η_tol _ ↦ ⟨0, fun j _ ↦ ?_⟩,
    tendsto_const_nhds.mapClusterPt, ?_⟩
  · have hnot : u j ∉ ⋃ i : Fin 1, Set.Icc (a i) (b i) := by simp [u, a, b]
    rw [Set.indicator_of_notMem hnot]; simp [u]
  · simp [a, b]

end RecurrenceAndShadowing

/-! ### Deterministic Stability and Almost-Sure Convergence of the Online Estimator -/

section MainConvergence

variable {n : ℕ}

/-- Deterministic trajectory convergence on `convergenceEvent`: for `π ∈ openCube n`, any
expanding truncation cover `K` with `P_init, P_reset ∈ K 0`, any `IsStepSizeSeq η`, and every
sample path `ω ∈ convergenceEvent`, `Metric.infDist (resettingEstimator ... t ω) (equilibriumSet π)`
converges to `0` as `t → ∞`. -/
theorem tendsto_infDist_equilibriumSet_of_mem_convergenceEvent {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) {R : ℕ → Ω → Verdict n} {ω : Ω}
    (hω : ω ∈ convergenceEvent π K P_reset P_init η R) :
    Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
      (equilibriumSet π)) atTop (𝓝 0) :=
  (expandingTruncation_core_of_mem_convergenceEvent hπ hK hinit hreset hη hω).choose_spec.2.2.1

/-- `limsup`-form of deterministic trajectory convergence on `convergenceEvent` showing
`Filter.limsup (fun t ↦ Metric.infDist (resettingEstimator ... t ω) (equilibriumSet π)) atTop`
equals `0`. -/
theorem limsup_infDist_equilibriumSet_eq_zero_of_mem_convergenceEvent {Ω : Type*}
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) {R : ℕ → Ω → Verdict n} {ω : Ω}
    (hω : ω ∈ convergenceEvent π K P_reset P_init η R) :
    Filter.limsup (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
      (equilibriumSet π)) atTop = 0 :=
  (tendsto_infDist_equilibriumSet_of_mem_convergenceEvent hπ hK hinit hreset hη hω).limsup_eq

/-- Almost-sure convergence of the online fact-checking estimator with resettings: for any
`IsBSCFactCheckingProcess μ π S R`, any expanding truncation cover `K` of `extendedCube n` with
`P_init, P_reset ∈ K 0`, and any step-size sequence `IsStepSizeSeq η`, with probability one
`Metric.infDist (resettingEstimator K P_reset P_init η R t ω) (equilibriumSet π) → 0` as `t → ∞`. -/
theorem ae_tendsto_infDist_equilibriumSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool}
    {R : ℕ → Ω → Verdict n} (h : IsBSCFactCheckingProcess μ π S R)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
      (equilibriumSet π)) atTop (𝓝 0) :=
  (ae_mem_convergenceEvent h (isExpandingTruncationCover_iff.1 hK).1 hinit hreset
    (isStepSizeSeq_iff.1 hη).2.2.2).mono fun _ hω ↦
      tendsto_infDist_equilibriumSet_of_mem_convergenceEvent h.param_mem_openCube hK hinit hreset
        hη hω

/-- Almost-sure convergence of the online fact-checking estimator on the paper's explicit
coordinate-band truncation family `explicitTruncationSet r` (`[NeZero n]`, `StrictMono r`,
`r t → 1 / 2`). -/
theorem ae_tendsto_infDist_equilibriumSet_explicitTruncationSet [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool} {R : ℕ → Ω → Verdict n}
    (h : IsBSCFactCheckingProcess μ π S R) {r : ℕ → ℝ} (hmono : StrictMono r)
    (htend : Tendsto r atTop (𝓝 (1 / 2))) {P_reset P_init : EuclideanSpace ℝ (Fin n)}
    (hinit : P_init ∈ explicitTruncationSet r 0) (hreset : P_reset ∈ explicitTruncationSet r 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist
      (resettingEstimator (explicitTruncationSet r) P_reset P_init η R t ω) (equilibriumSet π))
      atTop (𝓝 0) :=
  ae_tendsto_infDist_equilibriumSet h
    (isExpandingTruncationCover_explicitTruncationSet hmono htend) hinit hreset hη

/-- Without compact exhaustion (`puncturedTruncationSet` satisfies `IsWeakTruncationCover` but not
`IsExpandingTruncationCover`), the distance from `resettingEstimator` to
`equilibriumSet puncturedTrueParam` equals a strictly positive constant for all `t` and all `ω`, so
almost-sure convergence to `equilibriumSet puncturedTrueParam` fails under `canonicalBSCMeasure`. -/
theorem not_ae_tendsto_infDist_puncturedTruncationSet :
    let μ := canonicalBSCMeasure 3 puncturedTrueParam
    let R : ℕ → (ℕ → Bool × Verdict 3) → Verdict 3 := fun t ω ↦ (ω t).2
    0 < Metric.infDist puncturedAnchor (equilibriumSet puncturedTrueParam) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist
        (resettingEstimator puncturedTruncationSet puncturedAnchor puncturedAnchor
          puncturedStepSize R t ω) (equilibriumSet puncturedTrueParam)) atTop (𝓝 0)) := by
  intro μ R
  obtain ⟨hπ, hnot_mem⟩ := puncturedTrueParam_mem_openCube_and_anchor_notMem_equilibriumSet
  have hne : (equilibriumSet puncturedTrueParam).Nonempty :=
    ⟨puncturedTrueParam, mem_equilibriumSet_iff.2 (Or.inl (self_mem_interiorEquilibriumSet hπ))⟩
  have hpos : 0 < Metric.infDist puncturedAnchor (equilibriumSet puncturedTrueParam) :=
    ((isClosed_equilibriumSet hπ).notMem_iff_infDist_pos hne).1 hnot_mem
  refine ⟨hpos, fun hae ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hae.exists
  let d := Metric.infDist puncturedAnchor (equilibriumSet puncturedTrueParam)
  have hconst : Tendsto (fun _ : ℕ ↦ d) atTop (𝓝 0) :=
    hω.congr fun t ↦ by rw [resettingEstimator_puncturedTruncationSet_eq]
  exact hpos.ne (tendsto_nhds_unique hconst (tendsto_const_nhds (x := d)))

end MainConvergence

/-! ### Population EM Equivalence, Interior Equilibrium Conjecture, and Three-Agent Witness -/

section ConjectureAndWitness

/-- Agreement between `outputProb x r` and `Statistics.binaryMixtureProb (fun i ↦ x i) r`. -/
theorem outputProb_eq_binaryMixtureProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Verdict n) :
    outputProb x r = Statistics.binaryMixtureProb (fun i ↦ x i) r := by
  rw [outputProb_def, Statistics.binaryMixtureProb_def, posBranchProb_def, negBranchProb_def,
    Statistics.binaryMixturePosProb_def, Statistics.binaryMixtureNegProb_def]

/-- On `openCube n`, `meanField π x` agrees coordinatewise with the symmetric two-component
Bernoulli product mixture population EM drift `Statistics.binaryMixtureEMDrift`. -/
theorem meanField_apply_eq_binaryMixtureEMDrift {n : ℕ} (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) (i : Fin n) :
    meanField π x i = Statistics.binaryMixtureEMDrift (fun j ↦ π j) (fun j ↦ x j) i := by
  have hx_Ioo : ∀ j : Fin n, 0 < x j ∧ x j < 1 := mem_openCube_iff.1 hx
  rw [Statistics.binaryMixtureEMDrift_apply,
    Statistics.binaryMixtureEM_eq_sum_likelihoodFactor (fun j ↦ π j) hx_Ioo i, meanField_apply]
  have hsum_eq : (∑ r : Verdict n, outputProb π r * stochasticUpdateField r x i) =
      (∑ r : Verdict n, outputProb π r *
        ((1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2)) - x i := by
    simp_rw [stochasticUpdateField_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_outputProb_eq_one π, one_mul]
  rw [hsum_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [outputProb_eq_binaryMixtureProb π r,
    likelihoodRatioFactor_eq_div_of_mem_extendedCube (openCube_subset_extendedCube n hx),
    outputProb_eq_binaryMixtureProb x r, posBranchProb_def, negBranchProb_def,
    Statistics.binaryMixturePosProb_def, Statistics.binaryMixtureNegProb_def]
  cases r i <;> simp

/-- Exact equivalence between `Statistics.BinaryMixtureEMEquilibriumConjecture` and the interior
equilibrium set characterization `interiorEquilibriumSet π = {π, 1 - π, (1 / 2) • 1}` for `n ≥ 3`
and `π_i ∈ (0, 1) \ {1 / 2}`. -/
theorem binaryMixtureEMEquilibriumConjecture_iff_interiorEquilibriumSet :
    Statistics.BinaryMixtureEMEquilibriumConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃π : EuclideanSpace ℝ (Fin n)⦄, π ∈ openCube n →
        (∀ i : Fin n, π i ≠ 1 / 2) →
        interiorEquilibriumSet π =
          {π, WithLp.toLp 2 (fun i ↦ 1 - π i), WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))} := by
  rw [Statistics.binaryMixtureEMEquilibriumConjecture_iff]
  constructor
  · intro hConj n hn π hπ hπ_half
    ext x; simp only [mem_interiorEquilibriumSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hf0⟩
      have hfix : Statistics.binaryMixtureEM (fun i ↦ π i) (fun i ↦ x i) = fun i ↦ x i := by
        rw [← Statistics.binaryMixtureEMDrift_eq_zero_iff]
        ext i; rw [Pi.zero_apply, ← meanField_apply_eq_binaryMixtureEMDrift π hx i, hf0,
          PiLp.zero_apply]
      rcases hConj hn (fun i ↦ ⟨(mem_openCube_iff.1 hπ i).1, (mem_openCube_iff.1 hπ i).2,
          hπ_half i⟩) (mem_openCube_iff.1 hx) hfix with h1 | h2 | h3
      · left; ext i; exact congr_fun h1 i
      · right; left; ext i; exact congr_fun h2 i
      · right; right; ext i; exact congr_fun h3 i
    · rintro (rfl | rfl | rfl)
      · exact mem_interiorEquilibriumSet_iff.1 (self_mem_interiorEquilibriumSet hπ)
      · exact mem_interiorEquilibriumSet_iff.1 (one_sub_mem_interiorEquilibriumSet hπ)
      · exact mem_interiorEquilibriumSet_iff.1 (const_half_mem_interiorEquilibriumSet π)
  · intro hInt n hn π x hπ hx hfix
    let πE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 π
    let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hπE : πE ∈ openCube n := mem_openCube_iff.2 fun i ↦ ⟨(hπ i).1, (hπ i).2.1⟩
    have hxE : xE ∈ openCube n := mem_openCube_iff.2 hx
    have hf0 : meanField πE xE = 0 := by
      ext i; rw [PiLp.zero_apply, meanField_apply_eq_binaryMixtureEMDrift πE hxE i]
      have hd0 : Statistics.binaryMixtureEMDrift π x = 0 :=
        (Statistics.binaryMixtureEMDrift_eq_zero_iff π x).2 hfix
      exact congr_fun hd0 i
    have hmem : xE ∈ interiorEquilibriumSet πE := mem_interiorEquilibriumSet_iff.2 ⟨hxE, hf0⟩
    rw [hInt hn hπE (fun i ↦ (hπ i).2.2)] at hmem
    rcases hmem with h1 | h2 | h3
    · left; ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h1
    · right; left; ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h2
    · right; right; ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h3

/-- Conditional almost-sure convergence corollary assuming
`Statistics.BinaryMixtureEMEquilibriumConjecture`: for `n ≥ 3` and `π_i ∈ (0, 1) \ {1 / 2}`, the
online resetting estimator converges almost surely to the explicit `(2n + 3)`-point union
`{π, 1 - π, (1 / 2) • 1} ∪ boundaryEquilibriumSet π`. -/
theorem ae_tendsto_infDist_threePoint_union_boundary_of_conjecture
    (hConj : Statistics.BinaryMixtureEMEquilibriumConjecture) {n : ℕ} (hn : 3 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool} {R : ℕ → Ω → Verdict n}
    (h : IsBSCFactCheckingProcess μ π S R) (hπ_half : ∀ i : Fin n, π i ≠ 1 / 2)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hK : IsExpandingTruncationCover K)
    {P_reset P_init : EuclideanSpace ℝ (Fin n)} (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη : IsStepSizeSeq η) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P_reset P_init η R t ω)
      ({π, WithLp.toLp 2 (fun i ↦ 1 - π i), WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))} ∪
        boundaryEquilibriumSet π)) atTop (𝓝 0) := by
  have heq : equilibriumSet π =
      {π, WithLp.toLp 2 (fun i ↦ 1 - π i), WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))} ∪
        boundaryEquilibriumSet π := by
    rw [equilibriumSet_def,
      binaryMixtureEMEquilibriumConjecture_iff_interiorEquilibriumSet.1 hConj hn
        h.param_mem_openCube hπ_half]
  simpa only [← heq] using ae_tendsto_infDist_equilibriumSet h hK hinit hreset hη

/-- Joint non-vacuity witness on `n = 3` agents with distinct crossover probabilities
`π = (1 / 5, 1 / 4, 1 / 3) ∈ openCube 3`, canonical product law `canonicalBSCMeasure 3 π`,
explicit coordinate-band truncation cover `explicitTruncationSet (fun q ↦ 1 / 2 - 1 / (q + 3))`,
midpoint anchor `P₀ = (1 / 2, 1 / 2, 1 / 2)`, and harmonic step sizes `η_t = 1 / (t + 1)`: all
hypotheses of the BSC process, identifiability lemma, expanding truncation cover, finite resetting
recurrence, and almost-sure equilibrium convergence hold simultaneously. -/
theorem joint_convergence_witness_three_agents :
    let π : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 5, 1 / 4, 1 / 3]
    let μ := canonicalBSCMeasure 3 π
    let S : ℕ → (ℕ → Bool × Verdict 3) → Bool := fun t ω ↦ (ω t).1
    let R : ℕ → (ℕ → Bool × Verdict 3) → Verdict 3 := fun t ω ↦ (ω t).2
    let rSeq : ℕ → ℝ := fun q ↦ 1 / 2 - 1 / ((q : ℝ) + 3)
    let K := explicitTruncationSet (n := 3) rSeq
    let P₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
    let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    π ∈ openCube 3 ∧ (∀ i : Fin 3, π i ≠ 1 / 2) ∧
      IsBSCFactCheckingProcess μ π S R ∧
      indistinguishableSet π = {π, WithLp.toLp 2 fun i ↦ 1 - π i} ∧
      IsExpandingTruncationCover K ∧ P₀ ∈ K 0 ∧ IsStepSizeSeq η ∧
      (∀ᵐ ω ∂μ, {t : ℕ | resettingCorrection K P₀ P₀ η R t ω ≠ 0}.Finite) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist (resettingEstimator K P₀ P₀ η R t ω)
        (equilibriumSet π)) atTop (𝓝 0)) := by
  intro π μ S R rSeq K P₀ η
  have hπ : π ∈ openCube 3 := mem_openCube_iff.2 fun i ↦ by fin_cases i <;> simp [π] <;> norm_num
  have hπ_half : ∀ i : Fin 3, π i ≠ 1 / 2 := fun i ↦ by fin_cases i <;> simp [π]
  have hproc : IsBSCFactCheckingProcess μ π S R := isBSCFactCheckingProcess_canonicalBSCMeasure hπ
  have hmono : StrictMono rSeq := fun a b hab ↦ by
    dsimp only [rSeq]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (a : ℝ) + 3)
      (by exact_mod_cast Nat.add_lt_add_right hab 3 : (a : ℝ) + 3 < (b : ℝ) + 3)]
  have htend : Tendsto rSeq atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 3)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun q ↦
        congrArg ((1 : ℝ) / ·) (by dsimp; push_cast; ring)
    simpa only [rSeq, sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
  have hK : IsExpandingTruncationCover K :=
    isExpandingTruncationCover_explicitTruncationSet hmono htend
  have hP₀ : P₀ ∈ K 0 := mem_explicitTruncationSet_iff.2 ⟨0, mem_closedCube_iff.2 fun i ↦ by
      fin_cases i <;> simp [P₀] <;> norm_num,
    fun j _ ↦ by fin_cases j <;> simp [P₀, rSeq] <;> norm_num⟩
  exact ⟨hπ, hπ_half, hproc, indistinguishableSet_eq_pair le_rfl hπ hπ_half, hK, hP₀,
    isStepSizeSeq_one_div_succ,
    ae_finite_nonzero_resettingCorrection hproc hK hP₀ hP₀ isStepSizeSeq_one_div_succ,
    ae_tendsto_infDist_equilibriumSet hproc hK hP₀ hP₀ isStepSizeSeq_one_div_succ⟩

end ConjectureAndWitness

end Papers.arxiv_2503_02116
