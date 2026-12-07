module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_06265.DynamicProgramming

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance

/-!
# Linear-Gaussian Equivalence for Intermittent Filtering (`arXiv:2204.06265`)

This module formalizes the linear-Gaussian equivalence property from Section 2.2 of Aspeel,
Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`) under standard Lean axioms. For linear
state-space dynamics with Gaussian initial state and noise, the intermittent MMSE filter estimate
is affine-linear in the causal observations and the conditional error variance is a.e. constant,
so the stochastic program, online policy, and offline optimal values coincide identically.

## Main declarations

- `sp_online_offline_eq_of_const_filterErrorVar`: a.e.-constant `filterErrorVar` implies
  $V_0 = F_0 = J_0$.
- `causalObsSigma_euclideanSpace`, `gaussian_condExp_affine_and_errorVar_const`,
  `gaussian_condExp_sq_norm_sub_ae_const`, `gaussian_filterEstimate_affine`,
  `gaussian_filterErrorVar_ae_const`: Gaussian affine-linear MMSE filter and constant MSE.
- `linearStateSpaceEvolution`, `linearStateCLM`, `linearMeasCLM`, `linearTargetCLM`,
  `linearGaussian_filterEstimate_affine`, `linearGaussian_filterErrorVar_ae_const`,
  `linearGaussian_sp_online_offline_eq`, `linearGaussian_filterErrorVar_ae_const_of_iIndepFun`,
  `linearGaussian_sp_online_offline_eq_of_iIndepFun`: linear-Gaussian state-space equivalence.
- `scalarGaussianMeasure`, `scalarLinearEvolution`, `scalarGaussian_variance_init_eq_one`,
  `scalarGaussian_sp_online_offline_eq`: non-degenerate 1D linear-Gaussian witness.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.2
  (, , lines 324–328):
  `sp_online_offline_eq_of_const_filterErrorVar`, `gaussian_condExp_affine_and_errorVar_const`,
  `linearStateSpaceEvolution`, `linearGaussian_filterEstimate_affine`,
  `linearGaussian_filterErrorVar_ae_const`, `linearGaussian_sp_online_offline_eq`,
  `linearGaussian_sp_online_offline_eq_of_iIndepFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Measurement-independent conditional error variance implies program equality -/

section ConstErrorVar

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma ae_eq_const_sum_filterErrorVar {μ : Measure Ω} {y : ℕ → Ω → Y} (z : ℕ → Ω → Z)
    {T : ℕ} {I : Finset ℕ} {ts : List ℕ} (hI : ∀ t ∈ I, t ≤ T) (hts : ∀ s ∈ ts, s ≤ T)
    (hconst : ∀ t ≤ T, ∀ r : List ℕ, (∀ s ∈ r, s ≤ T) →
      ∃ c : ℝ, filterErrorVar μ y z t r =ᵐ[μ] fun _ ↦ c) :
    ∃ u : ℝ, (fun ω ↦ ∑ t ∈ I, filterErrorVar μ y z t ts ω) =ᵐ[μ] fun _ ↦ u := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp [EventuallyEq]⟩
  | insert t₀ s ht₀ ih =>
    obtain ⟨c₀, hc₀⟩ := hconst t₀ (hI t₀ (Finset.mem_insert_self t₀ s)) ts hts
    obtain ⟨u, hu⟩ := ih fun t ht ↦ hI t (Finset.mem_insert_of_mem ht)
    refine ⟨c₀ + u, ?_⟩
    filter_upwards [hc₀, hu] with ω hω₀ hωu; simp only [Finset.sum_insert ht₀, hω₀, hωu]

private lemma spCostToGo_ae_eq_const_aux {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} (hy : ∀ t ≤ T, Measurable (y t))
    (hconst : ∀ t ≤ T, ∀ r : List ℕ, (∀ s ∈ r, s ≤ T) →
      ∃ c : ℝ, filterErrorVar μ y z t r =ᵐ[μ] fun _ ↦ c) :
    ∀ k : ℕ, ∀ ts : List ℕ, N - ts.length = k → IsExtendablePrefix T N ts →
      ∃ ext ∈ continuationsList T N ts, ∃ v : ℝ,
        spCostToGo μ y z T N ts =ᵐ[μ] (fun _ ↦ v) ∧ (fun _ : Ω ↦ v) =ᵐ[μ]
          fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t (ts ++ ext) ω
  | 0, ts, hk, hts => by
    have hle : N ≤ ts.length := Nat.le_of_sub_eq_zero hk
    obtain ⟨v, hv⟩ := ae_eq_const_sum_filterErrorVar (μ := μ) z
      (I := Finset.Icc (prevTime ts) T) (fun _ ht ↦ (Finset.mem_Icc.mp ht).2)
      hts.isAdmissiblePrefix.2.2 hconst
    refine ⟨[], by rw [continuationsList_of_le hle]; simp, v,
      hv.mono fun ω hω ↦ by rw [spCostToGo_of_le μ y z hle ω]; exact hω, by simpa using hv.symm⟩
  | k + 1, ts, hk, hts => by
    classical
    have hlt : ts.length < N := by omega
    have hne : nextCandidates T N ts ≠ [] := nextCandidates_ne_nil hts hlt
    have hm_ts : obsSigma y ts ≤ ‹MeasurableSpace Ω› :=
      obsSigma_le fun r hr ↦ hy r (hts.isAdmissiblePrefix.2.2 r hr)
    have hcand : ∀ s ∈ nextCandidates T N ts,
        ∃ ext' ∈ continuationsList T N (ts ++ [s]), ∃ b : ℝ,
          spBranchCost μ y z T N ts s =ᵐ[μ] (fun _ ↦ b) ∧ (fun _ : Ω ↦ b) =ᵐ[μ]
            fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T,
              filterErrorVar μ y z t (ts ++ (s :: ext')) ω := fun s hs ↦ by
      have hts' := isExtendablePrefix_append_of_mem hts hs
      have hs_le_T : s ≤ T := by have hc := (mem_nextCandidates_iff T N ts s).mp hs; omega
      obtain ⟨ext', hext', v, hv_sp, hv_sum⟩ := spCostToGo_ae_eq_const_aux (μ := μ) z hy hconst
        k (ts ++ [s]) (by simp only [List.length_append, List.length_singleton]; omega) hts'
      obtain ⟨u, hu⟩ := ae_eq_const_sum_filterErrorVar (μ := μ) z
        (I := Finset.Ico (prevTime ts) s) (ts := ts)
        (fun _ ht ↦ (Finset.mem_Ico.mp ht).2.le.trans hs_le_T) hts.isAdmissiblePrefix.2.2 hconst
      have hce : μ[spCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] =ᵐ[μ] fun _ ↦ v :=
        (condExp_congr_ae hv_sp).trans (Eventually.of_forall (congrFun (condExp_const hm_ts v)))
      have hpw_tail : (s :: ext').Pairwise (· < ·) := (List.pairwise_append.mp
        ((mem_continuationsList_iff hts'.isAdmissiblePrefix ext').mp hext' |>.2.1 |>
          fun h ↦ by simpa [List.append_assoc] using h)).2.1
      have hcaus : ∀ ω, (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) =
          ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t (ts ++ (s :: ext')) ω :=
        fun ω ↦ Finset.sum_congr rfl fun t ht ↦ congrArg (· ω)
          (filterErrorVar_append_of_gt μ y z (ts₁ := ts) fun r hr ↦
            (List.mem_cons.mp hr).elim (· ▸ (Finset.mem_Ico.mp ht).2) fun hr' ↦
              (Finset.mem_Ico.mp ht).2.trans ((List.pairwise_cons.mp hpw_tail).1 r hr')).symm
      refine ⟨ext', hext', u + v, ?_, ?_⟩
      · filter_upwards [hu, hce] with ω hωu hωv; rw [spBranchCost_def, hωu, hωv]
      · filter_upwards [hu.symm, hv_sum] with ω hωu hωv
        simp only [prevTime_append_singleton, List.append_assoc, List.singleton_append] at hωv
        rw [hωu, hcaus ω, hωv, ← Finset.Ico_succ_right_eq_Icc s T,
          ← Finset.Ico_succ_right_eq_Icc (prevTime ts) T]
        exact Finset.sum_Ico_consecutive _
          (prevTime_le_of_nextTimeMin_le ((mem_nextCandidates_iff T N ts s).mp hs).2.1)
          (Nat.le_succ_of_le hs_le_T)
    let bVal : ℕ → ℝ := fun s ↦
      if hs : s ∈ nextCandidates T N ts then (hcand s hs).choose_spec.2.choose else 0
    have hbVal : ∀ s (hs : s ∈ nextCandidates T N ts),
        bVal s = (hcand s hs).choose_spec.2.choose := fun s hs ↦ by dsimp [bVal]; split_ifs; rfl
    let sStar : ℕ := listArgmin (nextCandidates T N ts) hne bVal
    have hsStar : sStar ∈ nextCandidates T N ts := listArgmin_mem hne bVal
    let extStar : List ℕ := (hcand sStar hsStar).choose
    have hmem_cont : sStar :: extStar ∈ continuationsList T N ts :=
      (continuationsList_of_lt hlt).symm ▸ List.mem_flatMap.mpr
        ⟨sStar, hsStar, List.mem_map.mpr ⟨extStar, (hcand sStar hsStar).choose_spec.1, rfl⟩⟩
    have hae_all : ∀ᵐ ω ∂μ, ∀ s ∈ (nextCandidates T N ts).toFinset,
        spBranchCost μ y z T N ts s ω = bVal s := by
      refine (ae_ball_iff (nextCandidates T N ts).toFinset.countable_toSet).mpr fun s hs ↦ ?_
      have hs' : s ∈ nextCandidates T N ts := List.mem_toFinset.mp hs
      filter_upwards [(hcand s hs').choose_spec.2.choose_spec.1] with ω hω; rw [hbVal s hs', hω]
    refine ⟨sStar :: extStar, hmem_cont, bVal sStar, ?_,
      hbVal sStar hsStar ▸ (hcand sStar hsStar).choose_spec.2.choose_spec.2⟩
    filter_upwards [hae_all] with ω hω
    rw [spCostToGo_of_lt μ y z hlt hne ω,
      listArgmin_congr hne fun s' hs' ↦ hω s' (List.mem_toFinset.mpr hs'),
      hω sStar (List.mem_toFinset.mpr hsStar)]

/-- When `filterErrorVar` is $\mu$-a.e. constant for every $t \le T$ and every schedule prefix in
$\{0, \dots, T\}$, the stochastic program, online, and offline values coincide everywhere. -/
theorem sp_online_offline_eq_of_const_filterErrorVar (μ : Measure Ω) [IsProbabilityMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} (hy : ∀ t ≤ T, Measurable (y t))
    (hNT : N ≤ T + 1) (hconst : ∀ t ≤ T, ∀ ts : List ℕ, (∀ s ∈ ts, s ≤ T) →
      ∃ c : ℝ, filterErrorVar μ y z t ts =ᵐ[μ] fun _ ↦ c) :
    (∀ ω : Ω, spCostToGo μ y z T N [] ω = onlinePolicyCostToGo μ y z T N [] ω ∧
      onlinePolicyCostToGo μ y z T N [] ω = offlineOptimalValue μ y z T N) ∧
      ∀ ω : Ω, offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N) =
        spCostToGo μ y z T N [] ω := by
  have hts : IsExtendablePrefix T N [] := isExtendablePrefix_nil hNT
  obtain ⟨ext, hext, v, hv_sp, hv_sum⟩ :=
    spCostToGo_ae_eq_const_aux (μ := μ) z hy hconst N [] (by simp) hts
  have hv_int_sp : ∫ ω, spCostToGo μ y z T N [] ω ∂μ = v := by
    rw [integral_congr_ae hv_sp, integral_const]; simp
  have hv_off : v = offlineScheduleCost μ y z T ext := by
    rw [← (by simp : (∫ _ : Ω, v ∂μ) = v), offlineScheduleCost_def]
    simpa using integral_congr_ae hv_sum
  have hoff_le : ∀ ω : Ω, offlineOptimalValue μ y z T N ≤ spCostToGo μ y z T N [] ω := fun ω ↦ by
    rw [spCostToGo_nil_eq_integral μ y z T N ω, hv_int_sp, hv_off]
    exact offlineOptimalValue_le μ y z ((mem_continuationsList_nil_iff T N ext).mp hext)
  have hval : offlineOptimalValue μ y z T N =
      offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N) := by
    rw [offlineOptimalValue_def, ite_eq_right (continuationsList_ne_nil hts)]
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := sp_le_online_le_offline μ z hy hNT ω
    exact ⟨le_antisymm h1 (h2.trans (hoff_le ω)), le_antisymm h2 ((hoff_le ω).trans h1)⟩
  · have ⟨h1, h2⟩ := sp_le_online_le_offline μ z hy hNT ω; have h3 := hoff_le ω; linarith

end ConstErrorVar

/-! ### Jointly Gaussian affine-linear MMSE filter and constant error variance -/

@[instance_reducible]
private def scalarObsSigma {Ω κ : Type*} (Y : κ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ j : κ, MeasurableSpace.comap (Y j) inferInstance

private lemma comap_euclideanSpace {Ω : Type*} {m : ℕ} (g : Ω → EuclideanSpace ℝ (Fin m)) :
    MeasurableSpace.comap g inferInstance =
      ⨆ i : Fin m, MeasurableSpace.comap (fun ω ↦ g ω i) inferInstance := by
  change MeasurableSpace.comap g (MeasurableSpace.comap WithLp.ofLp inferInstance) = _
  rw [MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_process_pi fun i ω ↦ (g ω).ofLp i

/-- For $\mathbb{R}^m$-valued observations, `causalObsSigma y ts t` coincides with the supremum
of coordinate pullbacks over $(s, i) \in \{s \in ts : s \le t\} \times \mathrm{Fin}\, m$. -/
theorem causalObsSigma_euclideanSpace {Ω : Type*} {m : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (ts : List ℕ) (t : ℕ) :
    causalObsSigma y ts t = ⨆ j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m,
      MeasurableSpace.comap (fun ω ↦ y j.1.1 ω j.2) inferInstance := by
  rw [causalObsSigma_def]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun j ↦ ?_)
  · rw [comap_euclideanSpace]
    exact iSup_le fun i ↦ le_iSup (fun j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m ↦
      MeasurableSpace.comap (fun ω ↦ y j.1.1 ω j.2) inferInstance) (⟨s, hs⟩, i)
  · refine le_trans ?_
      (le_iSup₂ (f := fun s _ ↦ MeasurableSpace.comap (fun ω ↦ y s ω) inferInstance) j.1.1 j.1.2)
    rw [comap_euclideanSpace]
    exact le_iSup (fun i : Fin m ↦ MeasurableSpace.comap (fun ω ↦ y j.1.1 ω i) inferInstance) j.2

private lemma toLp_sum_smul {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]
    {g : κ → Ω → ℝ} (hg : ∀ j, MemLp (g j) 2 μ) (c : κ → ℝ) :
    (memLp_finsetSum Finset.univ fun j _ ↦ (hg j).const_mul (c j)).toLp
        (fun ω ↦ ∑ j : κ, c j * g j ω) = ∑ j : κ, c j • (hg j).toLp (g j) := by
  classical
  suffices ∀ s : Finset κ, (memLp_finsetSum s fun j _ ↦ (hg j).const_mul (c j)).toLp
      (fun ω ↦ ∑ j ∈ s, c j * g j ω) = ∑ j ∈ s, c j • (hg j).toLp (g j) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.toLp_zero _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← ih, ← MemLp.toLp_const_smul (c j) (hg j), ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert hj])

private lemma exists_uncorrelated_gaussian_residual {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} [Fintype κ] {Z : Ω → EuclideanSpace ℝ (Fin p)} {Y : κ → Ω → ℝ}
    (hZY : HasGaussianLaw (fun ω ↦ (Z ω, fun j ↦ Y j ω)) μ) :
    ∃ c : Fin p → κ → ℝ,
      ∀ (i : Fin p) (j : κ), cov[fun ω ↦ Z ω i - ∑ k : κ, c i k * Y k ω, Y j; μ] = 0 := by
  have hprob : IsProbabilityMeasure μ := hZY.isProbabilityMeasure
  have hZ_lp : ∀ i : Fin p, MemLp (fun ω ↦ Z ω i) 2 μ := fun i ↦
    (hZY.fst.map_fun (PiLp.proj (p := 2) (β := fun _ : Fin p ↦ ℝ) i)).memLp_two
  have hY_lp : ∀ j : κ, MemLp (Y j) 2 μ := fun j ↦ (hZY.snd.eval j).memLp_two
  let Y₀ : κ → Ω → ℝ := fun j ω ↦ Y j ω - ∫ ω', Y j ω' ∂μ
  have hY₀_lp : ∀ j : κ, MemLp (Y₀ j) 2 μ := fun j ↦ (hY_lp j).sub (memLp_const _)
  let v : κ → Lp ℝ 2 μ := fun j ↦ (hY₀_lp j).toLp (Y₀ j)
  let K : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range v)
  have hK_fd : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let Z₀ : Fin p → Ω → ℝ := fun i ω ↦ Z ω i - ∫ ω', Z ω' i ∂μ
  have hZ₀_lp : ∀ i : Fin p, MemLp (Z₀ i) 2 μ := fun i ↦ (hZ_lp i).sub (memLp_const _)
  have hex : ∀ i : Fin p, ∃ ci : κ → ℝ,
      ∑ k : κ, ci k • v k = K.starProjection ((hZ₀_lp i).toLp (Z₀ i)) := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (Submodule.starProjection_apply_mem K ((hZ₀_lp i).toLp (Z₀ i)))
  refine ⟨fun i ↦ (hex i).choose, fun i j ↦ ?_⟩
  let ci : κ → ℝ := (hex i).choose
  have horth : ⟪(hZ₀_lp i).toLp (Z₀ i) - ∑ k : κ, ci k • v k, v j⟫ = 0 := by
    rw [(hex i).choose_spec]
    exact Submodule.starProjection_inner_eq_zero _ (v j) (Submodule.subset_span ⟨j, rfl⟩)
  let U : Ω → ℝ := fun ω ↦ Z ω i - ∑ k : κ, ci k * Y k ω
  let U₀ : Ω → ℝ := fun ω ↦ Z₀ i ω - ∑ k : κ, ci k * Y₀ k ω
  have hU₀_lp : MemLp U₀ 2 μ :=
    (hZ₀_lp i).sub (memLp_finsetSum Finset.univ fun k _ ↦ (hY₀_lp k).const_mul (ci k))
  have htoLp_eq : hU₀_lp.toLp U₀ = (hZ₀_lp i).toLp (Z₀ i) - ∑ k : κ, ci k • v k := by
    rw [← toLp_sum_smul hY₀_lp ci, ← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  have hU_int : ∫ ω', U ω' ∂μ = (∫ ω', Z ω' i ∂μ) - ∑ k : κ, ci k * ∫ ω', Y k ω' ∂μ := by
    have hY_int : ∀ k, Integrable (fun ω' ↦ ci k * Y k ω') μ := fun k ↦
      ((hY_lp k).integrable one_le_two).const_mul (ci k)
    rw [show U = fun ω' ↦ Z ω' i - ∑ k : κ, ci k * Y k ω' from rfl,
      integral_sub ((hZ_lp i).integrable one_le_two)
        (integrable_finsetSum Finset.univ fun k _ ↦ hY_int k),
      integral_finsetSum Finset.univ fun k _ ↦ hY_int k]
    simp_rw [integral_const_mul]
  have hU_cent : ∀ ω, U ω - ∫ ω', U ω' ∂μ = U₀ ω := fun ω ↦ by
    rw [hU_int]; simp only [U, U₀, Z₀, Y₀, mul_sub, Finset.sum_sub_distrib]; ring
  rw [← htoLp_eq, L2.inner_def] at horth
  have hae_inner : (fun ω ↦ ⟪(hU₀_lp.toLp U₀) ω, (v j) ω⟫) =ᵐ[μ]
      fun ω ↦ (U ω - ∫ ω', U ω' ∂μ) * (Y j ω - ∫ ω', Y j ω' ∂μ) := by
    filter_upwards [hU₀_lp.coeFn_toLp, (hY₀_lp j).coeFn_toLp] with ω hω1 hω2
    rw [hω1, hω2, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      ← hU_cent ω]
    dsimp only [Y₀]; ring
  rw [covariance]; exact (integral_congr_ae hae_inner).symm.trans horth

/-- Jointly Gaussian MMSE filtering theorem: if $(Z, Y)$ is jointly Gaussian on $\Omega$ with
measurable $Z : \Omega \to \mathbb{R}^p$ and finite real observation family $Y : \kappa \to
\Omega \to \mathbb{R}$, then $\mathbb{E}[Z \mid \sigma(Y)]$ is $\mu$-a.e. affine-linear in $Y$
and the conditional mean square error is $\mu$-a.e. constant. -/
theorem gaussian_condExp_affine_and_errorVar_const {Ω κ : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} [Fintype κ] {Z : Ω → EuclideanSpace ℝ (Fin p)} {Y : κ → Ω → ℝ}
    (hZ : Measurable Z) (hY : ∀ j, Measurable (Y j))
    (hZY : HasGaussianLaw (fun ω ↦ (Z ω, fun j ↦ Y j ω)) μ) :
    let m : MeasurableSpace Ω := ⨆ j : κ, MeasurableSpace.comap (Y j) inferInstance
    (∃ (c : Fin p → κ → ℝ) (b : Fin p → ℝ),
      (∀ i j, cov[fun ω ↦ Z ω i - ∑ k : κ, c i k * Y k ω, Y j; μ] = 0) ∧
      μ[Z | m] =ᵐ[μ] fun ω ↦ toLp 2 (fun i ↦ b i + ∑ j : κ, c i j * Y j ω)) ∧
      μ[fun ω ↦ ‖Z ω - μ[Z | m] ω‖ ^ 2 | m] =ᵐ[μ] fun _ ↦ ∫ ω, ‖Z ω - μ[Z | m] ω‖ ^ 2 ∂μ := by
  change (∃ (c : Fin p → κ → ℝ) (b : Fin p → ℝ),
    (∀ i j, cov[fun ω ↦ Z ω i - ∑ k : κ, c i k * Y k ω, Y j; μ] = 0) ∧
    μ[Z | scalarObsSigma Y] =ᵐ[μ] fun ω ↦ toLp 2 (fun i ↦ b i + ∑ j : κ, c i j * Y j ω)) ∧
    μ[fun ω ↦ ‖Z ω - μ[Z | scalarObsSigma Y] ω‖ ^ 2 | scalarObsSigma Y] =ᵐ[μ]
      fun _ ↦ ∫ ω, ‖Z ω - μ[Z | scalarObsSigma Y] ω‖ ^ 2 ∂μ
  have hprob : IsProbabilityMeasure μ := hZY.isProbabilityMeasure
  have hm : scalarObsSigma Y ≤ mΩ := iSup_le fun j ↦ (hY j).comap_le
  have htrim : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  obtain ⟨c, hcov⟩ := exists_uncorrelated_gaussian_residual hZY
  let U : Fin p → Ω → ℝ := fun i ω ↦ Z ω i - ∑ k : κ, c i k * Y k ω
  let L_U : (EuclideanSpace ℝ (Fin p) × (κ → ℝ)) →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin p ↦
      (PiLp.proj (p := 2) (β := fun _ : Fin p ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _) -
      ∑ k : κ, c i k • (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)
  have hUY_gauss : HasGaussianLaw (fun ω ↦ (fun i ↦ U i ω, fun j ↦ Y j ω)) μ := by
    convert hZY.map_fun (L_U.prod (ContinuousLinearMap.snd ℝ _ _)) using 1
    ext ω i <;> simp [L_U, U]
  have hindep : Indep (MeasurableSpace.comap (fun ω i ↦ U i ω) inferInstance)
      (scalarObsSigma Y) μ := by
    dsimp [scalarObsSigma]; rw [← MeasurableSpace.comap_process_pi]
    exact (IndepFun_iff_Indep _ _ μ).mp (hUY_gauss.indepFun_of_covariance_eval hcov)
  have hmU : MeasurableSpace.comap (fun ω i ↦ U i ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
      hZ)).sub (Finset.measurable_sum Finset.univ fun k _ ↦ (hY k).const_mul (c i k))).comap_le
  let Uvec : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ toLp 2 (fun i ↦ U i ω)
  let LS : (κ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin p ↦ ∑ k : κ, c i k • ContinuousLinearMap.proj k)
  let Svec : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ toLp 2 (fun i ↦ ∑ k : κ, c i k * Y k ω)
  have hSvec_eq : Svec = fun ω ↦ LS (fun k ↦ Y k ω) := by ext ω i; simp [Svec, LS]
  have hZ_decomp : Z = Uvec + Svec := by ext ω i; simp [Uvec, Svec, U]
  have hUvec_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ U i ω) inferInstance] Uvec :=
    ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (comap_measurable _)).stronglyMeasurable
  have hSvec_sm : StronglyMeasurable[scalarObsSigma Y] Svec := by
    rw [hSvec_eq]
    refine (LS.continuous.measurable.comp ((@measurable_pi_iff Ω κ (fun _ ↦ ℝ)
      (scalarObsSigma Y) _ _).mpr fun k ↦ Measurable.mono (comap_measurable (Y k))
        (le_iSup (fun j : κ ↦ MeasurableSpace.comap (Y j) inferInstance) k) le_rfl)
      ).stronglyMeasurable
  have hSvec_int : Integrable Svec μ := hSvec_eq ▸ (hZY.snd.map_fun LS).integrable
  have hUvec_int : Integrable Uvec μ :=
    (by ext ω i; simp [hZ_decomp] : Uvec = Z - Svec) ▸ hZY.fst.integrable.sub hSvec_int
  have hce_Z : μ[Z | scalarObsSigma Y] =ᵐ[μ] fun ω ↦ (∫ ω', Uvec ω' ∂μ) + Svec ω := by
    rw [hZ_decomp]
    filter_upwards [condExp_add hUvec_int hSvec_int (scalarObsSigma Y),
      condExp_indep_eq hmU hm hUvec_sm hindep] with ω hadd hUω
    rw [hadd, Pi.add_apply, hUω, condExp_of_stronglyMeasurable hm hSvec_sm hSvec_int]
  have hUvec_coord : ∀ i : Fin p, (∫ ω', Uvec ω' ∂μ) i = ∫ ω', U i ω' ∂μ := fun i ↦ by
    simpa [Uvec] using
      ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin p ↦ ℝ) i).integral_comp_comm hUvec_int).symm
  refine ⟨⟨c, fun i ↦ ∫ ω', U i ω' ∂μ, hcov, ?_⟩, ?_⟩
  · filter_upwards [hce_Z] with ω hω; rw [hω]; ext i; simp [Svec, hUvec_coord i]
  · let R : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ Uvec ω - ∫ ω', Uvec ω' ∂μ
    have hnorm_ae : (fun ω ↦ ‖Z ω - μ[Z | scalarObsSigma Y] ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖R ω‖ ^ 2 := by
      filter_upwards [hce_Z] with ω hω
      exact congrArg (‖·‖ ^ 2) (by rw [hω, hZ_decomp, Pi.add_apply]; ext i; simp [R])
    exact (condExp_congr_ae hnorm_ae).trans ((condExp_indep_eq hmU hm
      ((continuous_norm.pow 2).comp_stronglyMeasurable (hUvec_sm.sub stronglyMeasurable_const))
      hindep).trans (Eventually.of_forall fun _ ↦ integral_congr_ae hnorm_ae.symm))

/-- Conditional error variance constancy for jointly Gaussian target $Z$ and finite scalar
observation family $Y$. -/
theorem gaussian_condExp_sq_norm_sub_ae_const {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} [Finite κ] {Z : Ω → EuclideanSpace ℝ (Fin p)} {Y : κ → Ω → ℝ}
    (hZ : Measurable Z) (hY : ∀ j, Measurable (Y j))
    (hZY : HasGaussianLaw (fun ω ↦ (Z ω, fun j ↦ Y j ω)) μ) :
    let m : MeasurableSpace Ω := ⨆ j : κ, MeasurableSpace.comap (Y j) inferInstance
    μ[fun ω ↦ ‖Z ω - μ[Z | m] ω‖ ^ 2 | m] =ᵐ[μ] fun _ ↦ ∫ ω, ‖Z ω - μ[Z | m] ω‖ ^ 2 ∂μ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  exact (gaussian_condExp_affine_and_errorVar_const hZ hY hZY).2

private lemma measurable_causalCoord {Ω : Type*} [MeasurableSpace Ω] {m t : ℕ} {ts : List ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s))
    (j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m) : Measurable fun ω ↦ y j.1.1 ω j.2 :=
  have hmem := Finset.mem_filter.mp j.1.2
  (measurable_pi_apply j.2).comp
    ((WithLp.measurable_ofLp 2 _).comp (hy j.1.1 (List.mem_toFinset.mp hmem.1) hmem.2))

/-- Affine-linear form of `filterEstimate` when the target $z(t)$ and the causal observation
coordinates $\{y(s)_i : s \in ts,\, s \le t\}$ are jointly Gaussian. -/
theorem gaussian_filterEstimate_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {t : ℕ} {ts : List ℕ} (hz : Measurable (z t)) (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s))
    (hgauss : HasGaussianLaw (fun ω ↦
      (z t ω, fun j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m ↦ y j.1.1 ω j.2)) μ) :
    ∃ (c : Fin p → ↥(ts.toFinset.filter (· ≤ t)) × Fin m → ℝ) (b : Fin p → ℝ),
      filterEstimate μ y z t ts =ᵐ[μ] fun ω ↦ toLp 2 (fun i ↦ b i +
        ∑ j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m, c i j * y j.1.1 ω j.2) := by
  obtain ⟨⟨c, b, _, hce⟩, _⟩ :=
    gaussian_condExp_affine_and_errorVar_const hz (measurable_causalCoord hy) hgauss
  exact ⟨c, b, by rw [filterEstimate_def, causalObsSigma_euclideanSpace]; exact hce⟩

/-- Almost-everywhere constancy of `filterErrorVar` when the target $z(t)$ and the causal
observation coordinates $\{y(s)_i : s \in ts,\, s \le t\}$ are jointly Gaussian. -/
theorem gaussian_filterErrorVar_ae_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {t : ℕ} {ts : List ℕ} (hz : Measurable (z t)) (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s))
    (hgauss : HasGaussianLaw (fun ω ↦
      (z t ω, fun j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m ↦ y j.1.1 ω j.2)) μ) :
    filterErrorVar μ y z t ts =ᵐ[μ]
      fun _ ↦ ∫ ω, ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2 ∂μ := by
  rw [filterErrorVar_def, filterEstimate_def, causalObsSigma_euclideanSpace]
  exact gaussian_condExp_sq_norm_sub_ae_const hz (measurable_causalCoord hy) hgauss

/-! ### Linear-Gaussian state-space dynamics and equivalence theorem -/

/-- Finite index type enumerating $x_0$, $(w_k)_{k < T}$, and $(v_k)_{k \le T}$ over $T$. -/
abbrev LinearShockIdx (T : ℕ) : Type := Unit ⊕ Fin T ⊕ Fin (T + 1)

/-- Euclidean dimension of each component indexed by `LinearShockIdx T`. -/
def linearShockDim (n dw dv T : ℕ) : LinearShockIdx T → ℕ
  | .inl () => n | .inr (.inl _) => dw | .inr (.inr _) => dv

/-- Indexed family combining $x_0$, $(w_k)_{k < T}$, and $(v_k)_{k \le T}$ for `iIndepFun`. -/
def linearShockFamily {Ω : Type*} {n dw dv : ℕ} (T : ℕ) (x0 : Ω → EuclideanSpace ℝ (Fin n))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)) :
    ∀ i : LinearShockIdx T, Ω → EuclideanSpace ℝ (Fin (linearShockDim n dw dv T i))
  | .inl () => x0 | .inr (.inl k) => w k | .inr (.inr k) => v k

/-- Evaluation of `linearShockFamily` on `Sum.inl ()` returns `x0`. -/
@[simp, grind =] lemma linearShockFamily_inl {Ω : Type*} {n dw dv : ℕ} (T : ℕ)
    (x0 : Ω → EuclideanSpace ℝ (Fin n)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw))
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)) : linearShockFamily T x0 w v (Sum.inl ()) = x0 := rfl

/-- Evaluation of `linearShockFamily` on `Sum.inr (Sum.inl k)` returns `w k`. -/
@[simp, grind =] lemma linearShockFamily_inr_inl {Ω : Type*} {n dw dv : ℕ} (T : ℕ)
    (x0 : Ω → EuclideanSpace ℝ (Fin n)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw))
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)) (k : Fin T) :
    linearShockFamily T x0 w v (Sum.inr (Sum.inl k)) = w k := rfl

/-- Evaluation of `linearShockFamily` on `Sum.inr (Sum.inr k)` returns `v k`. -/
@[simp, grind =] lemma linearShockFamily_inr_inr {Ω : Type*} {n dw dv : ℕ} (T : ℕ)
    (x0 : Ω → EuclideanSpace ℝ (Fin n)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw))
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)) (k : Fin (T + 1)) :
    linearShockFamily T x0 w v (Sum.inr (Sum.inr k)) = v k := rfl

/-- Mutually independent Gaussian $x_0$, $(w_k)_{k < T}$, and $(v_k)_{k \le T}$ form a jointly
Gaussian horizon shock tuple. -/
theorem hasGaussianLaw_shockTuple_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n dw dv T : ℕ} {x0 : Ω → EuclideanSpace ℝ (Fin n)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)} {v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)}
    (hx0_g : HasGaussianLaw x0 μ) (hw_g : ∀ k < T, HasGaussianLaw (w k) μ)
    (hv_g : ∀ k ≤ T, HasGaussianLaw (v k) μ)
    (hindep : iIndepFun (linearShockFamily T x0 w v) μ) :
    HasGaussianLaw (fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω)) μ := by
  have hpi : HasGaussianLaw (fun ω i ↦ linearShockFamily T x0 w v i ω) μ :=
    hindep.hasGaussianLaw fun i ↦ match i with
      | .inl () => hx0_g | .inr (.inl k) => hw_g k k.isLt
      | .inr (.inr k) => hv_g k (Nat.le_of_lt_succ k.isLt)
  exact hpi.map_fun ((ContinuousLinearMap.proj (R := ℝ) (Sum.inl () : LinearShockIdx T)).prod
    ((ContinuousLinearMap.pi fun k : Fin T ↦
        ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inl k) : LinearShockIdx T)).prod
      (ContinuousLinearMap.pi fun k : Fin (T + 1) ↦
        ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr k) : LinearShockIdx T))))

section Trajectories

variable {Ω : Type*} {n dw dv m p : ℕ}
  (A : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (B : ℕ → EuclideanSpace ℝ (Fin dw) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (C : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (D : ℕ → EuclideanSpace ℝ (Fin dv) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))

/-- Discrete-time linear state-space model on Euclidean spaces:
$x(t+1) = A_t x(t) + B_t w(t)$, $y(t) = C_t x(t) + D_t v(t)$, and $z(t) = H_t x(t)$. -/
def linearStateSpaceEvolution :
    StateSpaceEvolution (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin dw))
      (EuclideanSpace ℝ (Fin dv)) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin p)) where
  transition t x wt := A t x + B t wt
  observation t x vt := C t x + D t vt
  targetMap t x := H t x

/-- Definitional unfolding of `linearStateSpaceEvolution`. -/
lemma linearStateSpaceEvolution_def : linearStateSpaceEvolution A B C D H =
    ⟨fun t x wt ↦ A t x + B t wt, fun t x vt ↦ C t x + D t vt, fun t x ↦ H t x⟩ := rfl

/-- Linear transition step of `linearStateSpaceEvolution`. -/
@[simp, grind =] lemma linearStateSpaceEvolution_transition (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (wt : EuclideanSpace ℝ (Fin dw)) :
    (linearStateSpaceEvolution A B C D H).transition t x wt = A t x + B t wt := rfl

/-- Linear observation map of `linearStateSpaceEvolution`. -/
@[simp, grind =] lemma linearStateSpaceEvolution_observation (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (vt : EuclideanSpace ℝ (Fin dv)) :
    (linearStateSpaceEvolution A B C D H).observation t x vt = C t x + D t vt := rfl

/-- Linear target map of `linearStateSpaceEvolution`. -/
@[simp, grind =] lemma linearStateSpaceEvolution_targetMap (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (linearStateSpaceEvolution A B C D H).targetMap t x = H t x := rfl

/-- Continuous linear map expressing $x(t)$ ($t \le T$) on the finite horizon shock tuple. -/
noncomputable def linearStateCLM (dv T : ℕ) : ∀ t : ℕ, t ≤ T →
    (EuclideanSpace ℝ (Fin n) × (Fin T → EuclideanSpace ℝ (Fin dw)) ×
      (Fin (T + 1) → EuclideanSpace ℝ (Fin dv))) →L[ℝ] EuclideanSpace ℝ (Fin n)
  | 0, _ => ContinuousLinearMap.fst ℝ _ _
  | t + 1, ht => (A t).comp (linearStateCLM dv T t (Nat.le_of_succ_le ht)) +
      (B t).comp ((ContinuousLinearMap.proj (⟨t, ht⟩ : Fin T)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Continuous linear map expressing $y(t)$ ($t \le T$) on the finite horizon shock tuple. -/
noncomputable def linearMeasCLM (T t : ℕ) (ht : t ≤ T) :
    (EuclideanSpace ℝ (Fin n) × (Fin T → EuclideanSpace ℝ (Fin dw)) ×
      (Fin (T + 1) → EuclideanSpace ℝ (Fin dv))) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (C t).comp (linearStateCLM A B dv T t ht) +
    (D t).comp ((ContinuousLinearMap.proj (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (T + 1))).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Continuous linear map expressing $z(t)$ ($t \le T$) on the finite horizon shock tuple. -/
noncomputable def linearTargetCLM (dv T t : ℕ) (ht : t ≤ T) :
    (EuclideanSpace ℝ (Fin n) × (Fin T → EuclideanSpace ℝ (Fin dw)) ×
      (Fin (T + 1) → EuclideanSpace ℝ (Fin dv))) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (H t).comp (linearStateCLM A B dv T t ht)

/-- Pointwise identity between `linearStateCLM` on the shock tuple and `stateSeq`. -/
theorem linearStateCLM_apply (x0 : Ω → EuclideanSpace ℝ (Fin n))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv))
    {T t : ℕ} (ht : t ≤ T) (ω : Ω) :
    linearStateCLM A B dv T t ht (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω) =
      stateSeq (linearStateSpaceEvolution A B C D H) x0 w t ω := by
  induction t with | zero => rfl | succ t ih => simp [linearStateCLM, ih (Nat.le_of_succ_le ht)]

/-- Pointwise identity between `linearMeasCLM` on the shock tuple and `measSeq`. -/
theorem linearMeasCLM_apply (x0 : Ω → EuclideanSpace ℝ (Fin n))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv))
    {T t : ℕ} (ht : t ≤ T) (ω : Ω) :
    linearMeasCLM A B C D T t ht (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω) =
      measSeq (linearStateSpaceEvolution A B C D H) x0 w v t ω := by
  simp [linearMeasCLM, linearStateCLM_apply A B C D H x0 w v ht ω]

/-- Pointwise identity between `linearTargetCLM` on the shock tuple and `targetSeq`. -/
theorem linearTargetCLM_apply (x0 : Ω → EuclideanSpace ℝ (Fin n))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin dv))
    {T t : ℕ} (ht : t ≤ T) (ω : Ω) :
    linearTargetCLM A B H dv T t ht (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω) =
      targetSeq (linearStateSpaceEvolution A B C D H) x0 w t ω := by
  simp [linearTargetCLM, linearStateCLM_apply A B C D H x0 w v ht ω]

variable [MeasurableSpace Ω] {x0 : Ω → EuclideanSpace ℝ (Fin n)}
  {w : ℕ → Ω → EuclideanSpace ℝ (Fin dw)} {v : ℕ → Ω → EuclideanSpace ℝ (Fin dv)}

private lemma measurable_shockTuple {T : ℕ} (hx0 : Measurable x0)
    (hw : ∀ k < T, Measurable (w k)) (hv : ∀ k ≤ T, Measurable (v k)) :
    Measurable fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω) :=
  hx0.prodMk ((Measurable.of_eval fun k : Fin T ↦ hw k k.isLt).prodMk
    (Measurable.of_eval fun k : Fin (T + 1) ↦ hv k (Nat.le_of_lt_succ k.isLt)))

private lemma measurable_linearMeasSeq_of_le {T : ℕ} (hx0 : Measurable x0)
    (hw : ∀ k < T, Measurable (w k)) (hv : ∀ k ≤ T, Measurable (v k)) {s : ℕ} (hs : s ≤ T) :
    Measurable (measSeq (linearStateSpaceEvolution A B C D H) x0 w v s) :=
  (funext fun ω ↦ (linearMeasCLM_apply A B C D H x0 w v hs ω).symm) ▸
    (linearMeasCLM A B C D T s hs).continuous.measurable.comp (measurable_shockTuple hx0 hw hv)

private lemma measurable_linearTargetSeq_of_le {T : ℕ} (hx0 : Measurable x0)
    (hw : ∀ k < T, Measurable (w k)) (hv : ∀ k ≤ T, Measurable (v k)) {t : ℕ} (ht : t ≤ T) :
    Measurable (targetSeq (linearStateSpaceEvolution A B C D H) x0 w t) :=
  (funext fun ω ↦ (linearTargetCLM_apply A B C D H x0 w v ht ω).symm) ▸
    (linearTargetCLM A B H dv T t ht).continuous.measurable.comp (measurable_shockTuple hx0 hw hv)

private lemma hasGaussianLaw_linearTarget_and_meas {μ : Measure Ω} {T t : ℕ} (ht : t ≤ T)
    (ts : List ℕ) (hgauss : HasGaussianLaw
      (fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω)) μ) :
    HasGaussianLaw (fun ω ↦
      (targetSeq (linearStateSpaceEvolution A B C D H) x0 w t ω,
        fun j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m ↦
          measSeq (linearStateSpaceEvolution A B C D H) x0 w v j.1.1 ω j.2)) μ := by
  let L_obs := ContinuousLinearMap.pi fun j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m ↦
    (PiLp.proj (p := 2) (β := fun _ : Fin m ↦ ℝ) j.2).comp
      (linearMeasCLM A B C D T j.1.1 ((Finset.mem_filter.mp j.1.2).2.trans ht))
  convert hgauss.map_fun ((linearTargetCLM A B H dv T t ht).prod L_obs) using 1; ext ω i
  · exact (congrArg (· i) (linearTargetCLM_apply A B C D H x0 w v ht ω)).symm
  · simp [L_obs, linearMeasCLM_apply A B C D H x0 w v ((Finset.mem_filter.mp i.1.2).2.trans ht) ω]

/-- In a linear-Gaussian state-space model, the intermittent filter estimate at any time $t \le T$
is $\mu$-a.e. affine-linear in the causal measurements $\{y(s) : s \in ts,\, s \le t\}$. -/
theorem linearGaussian_filterEstimate_affine {μ : Measure Ω} {T t : ℕ} (ht : t ≤ T) (ts : List ℕ)
    (hx0 : Measurable x0) (hw : ∀ k < T, Measurable (w k)) (hv : ∀ k ≤ T, Measurable (v k))
    (hgauss : HasGaussianLaw
      (fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω)) μ) :
    ∃ (c : Fin p → ↥(ts.toFinset.filter (· ≤ t)) × Fin m → ℝ) (b : Fin p → ℝ),
      filterEstimate μ (measSeq (linearStateSpaceEvolution A B C D H) x0 w v)
        (targetSeq (linearStateSpaceEvolution A B C D H) x0 w) t ts =ᵐ[μ]
        fun ω ↦ toLp 2 (fun i ↦ b i + ∑ j : ↥(ts.toFinset.filter (· ≤ t)) × Fin m,
          c i j * measSeq (linearStateSpaceEvolution A B C D H) x0 w v j.1.1 ω j.2) :=
  gaussian_filterEstimate_affine (measurable_linearTargetSeq_of_le A B C D H hx0 hw hv ht)
    (fun _ _ hst ↦ measurable_linearMeasSeq_of_le A B C D H hx0 hw hv (hst.trans ht))
    (hasGaussianLaw_linearTarget_and_meas A B C D H ht ts hgauss)

/-- In a linear-Gaussian state-space model, the conditional filtering error variance
`filterErrorVar` at any time $t \le T$ and for any schedule `ts` is $\mu$-a.e. constant. -/
theorem linearGaussian_filterErrorVar_ae_const {μ : Measure Ω} {T t : ℕ} (ht : t ≤ T)
    (ts : List ℕ) (hx0 : Measurable x0) (hw : ∀ k < T, Measurable (w k))
    (hv : ∀ k ≤ T, Measurable (v k)) (hgauss : HasGaussianLaw
      (fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω)) μ) :
    let evo := linearStateSpaceEvolution A B C D H
    filterErrorVar μ (measSeq evo x0 w v) (targetSeq evo x0 w) t ts =ᵐ[μ] fun _ ↦
      ∫ ω, ‖targetSeq evo x0 w t ω -
        filterEstimate μ (measSeq evo x0 w v) (targetSeq evo x0 w) t ts ω‖ ^ 2 ∂μ :=
  gaussian_filterErrorVar_ae_const (measurable_linearTargetSeq_of_le A B C D H hx0 hw hv ht)
    (fun _ _ hst ↦ measurable_linearMeasSeq_of_le A B C D H hx0 hw hv (hst.trans ht))
    (hasGaussianLaw_linearTarget_and_meas A B C D H ht ts hgauss)

/-- Linear-Gaussian intermittent filtering equivalence: when
$(x_0, (w_k)_{k < T}, (v_k)_{k \le T})$ is jointly Gaussian and $N \le T + 1$, the stochastic
program cost-to-go $V_0$, the online policy cost-to-go $F_0$, and the offline optimal value $J_0$
coincide identically on $\Omega$. -/
theorem linearGaussian_sp_online_offline_eq (μ : Measure Ω) {T N : ℕ} (hx0 : Measurable x0)
    (hw : ∀ k < T, Measurable (w k)) (hv : ∀ k ≤ T, Measurable (v k))
    (hgauss : HasGaussianLaw
      (fun ω ↦ (x0 ω, fun k : Fin T ↦ w k ω, fun k : Fin (T + 1) ↦ v k ω)) μ) (hNT : N ≤ T + 1) :
    let evo := linearStateSpaceEvolution A B C D H
    let y := measSeq evo x0 w v
    let z := targetSeq evo x0 w
    (∀ ω : Ω, spCostToGo μ y z T N [] ω = onlinePolicyCostToGo μ y z T N [] ω ∧
      onlinePolicyCostToGo μ y z T N [] ω = offlineOptimalValue μ y z T N) ∧
      ∀ ω : Ω, offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N) =
        spCostToGo μ y z T N [] ω := by
  have hprob : IsProbabilityMeasure μ := hgauss.isProbabilityMeasure
  exact sp_online_offline_eq_of_const_filterErrorVar μ
    (targetSeq (linearStateSpaceEvolution A B C D H) x0 w)
    (fun t ht ↦ measurable_linearMeasSeq_of_le A B C D H hx0 hw hv ht) hNT
    fun t ht ts _ ↦ ⟨_, linearGaussian_filterErrorVar_ae_const A B C D H ht ts hx0 hw hv hgauss⟩

/-- Almost-everywhere constancy of `filterErrorVar` when $x_0$, $w_k$, and $v_k$ have individual
Gaussian laws and are mutually independent. -/
theorem linearGaussian_filterErrorVar_ae_const_of_iIndepFun {μ : Measure Ω} {T t : ℕ} (ht : t ≤ T)
    (ts : List ℕ) (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx0_g : HasGaussianLaw x0 μ) (hw_g : ∀ k, HasGaussianLaw (w k) μ)
    (hv_g : ∀ k, HasGaussianLaw (v k) μ) (hindep : iIndepFun (linearShockFamily T x0 w v) μ) :
    let evo := linearStateSpaceEvolution A B C D H
    filterErrorVar μ (measSeq evo x0 w v) (targetSeq evo x0 w) t ts =ᵐ[μ] fun _ ↦
      ∫ ω, ‖targetSeq evo x0 w t ω -
        filterEstimate μ (measSeq evo x0 w v) (targetSeq evo x0 w) t ts ω‖ ^ 2 ∂μ :=
  linearGaussian_filterErrorVar_ae_const A B C D H ht ts hx0 (fun k _ ↦ hw k) (fun k _ ↦ hv k)
    (hasGaussianLaw_shockTuple_of_iIndepFun hx0_g (fun k _ ↦ hw_g k) (fun k _ ↦ hv_g k) hindep)

/-- Linear-Gaussian equivalence of the stochastic program, online filter, and offline filter
values from individual Gaussian marginals and mutual independence (`iIndepFun`). -/
theorem linearGaussian_sp_online_offline_eq_of_iIndepFun (μ : Measure Ω) {T N : ℕ}
    (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx0_g : HasGaussianLaw x0 μ) (hw_g : ∀ k, HasGaussianLaw (w k) μ)
    (hv_g : ∀ k, HasGaussianLaw (v k) μ) (hindep : iIndepFun (linearShockFamily T x0 w v) μ)
    (hNT : N ≤ T + 1) :
    let evo := linearStateSpaceEvolution A B C D H
    let y := measSeq evo x0 w v
    let z := targetSeq evo x0 w
    (∀ ω : Ω, spCostToGo μ y z T N [] ω = onlinePolicyCostToGo μ y z T N [] ω ∧
      onlinePolicyCostToGo μ y z T N [] ω = offlineOptimalValue μ y z T N) ∧
      ∀ ω : Ω, offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N) =
        spCostToGo μ y z T N [] ω :=
  linearGaussian_sp_online_offline_eq A B C D H μ hx0 (fun k _ ↦ hw k) (fun k _ ↦ hv k)
    (hasGaussianLaw_shockTuple_of_iIndepFun hx0_g (fun k _ ↦ hw_g k) (fun k _ ↦ hv_g k) hindep)
    hNT

end Trajectories

/-! ### Non-degenerate 1D linear-Gaussian witness -/

/-- Product measure of standard normal laws $\mathcal{N}(0, 1)$ over `LinearShockIdx 1`. -/
noncomputable def scalarGaussianMeasure : Measure (LinearShockIdx 1 → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Non-degenerate 1D linear state-space evolution $x(t+1) = x(t) + w(t)$, $y(t) = x(t) + v(t)$,
$z(t) = x(t)$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarLinearEvolution :
    StateSpaceEvolution (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  linearStateSpaceEvolution (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _)
    (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _)

/-- Standard normal initial state $x_0 \sim \mathcal{N}(0, 1)$ in $\mathbb{R}^1$. -/
def scalarInit (ω : LinearShockIdx 1 → ℝ) : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ ω (.inl ())

/-- Standard normal process noise sequence in $\mathbb{R}^1$. -/
def scalarProcNoise (k : ℕ) (ω : LinearShockIdx 1 → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  toLp 2 fun _ ↦ ω (.inr (.inl ⟨k % 1, Nat.mod_lt k Nat.one_pos⟩))

/-- Standard normal measurement noise sequence in $\mathbb{R}^1$. -/
def scalarMeasNoise (k : ℕ) (ω : LinearShockIdx 1 → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  toLp 2 fun _ ↦ ω (.inr (.inr ⟨k % 2, Nat.mod_lt k Nat.two_pos⟩))

private noncomputable def realToEucl1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private lemma hasGaussianLaw_coord_eucl1 (i : LinearShockIdx 1) :
    HasGaussianLaw (fun ω : LinearShockIdx 1 → ℝ ↦ toLp 2 fun _ : Fin 1 ↦ ω i)
      scalarGaussianMeasure :=
  (measurePreserving_eval (fun _ : LinearShockIdx 1 ↦ gaussianReal 0 1)
    i).hasLaw.hasGaussianLaw.map_fun realToEucl1

/-- Non-degeneracy of the 1D linear-Gaussian witness: $\mathrm{Var}(x_0) = 1$. -/
theorem scalarGaussian_variance_init_eq_one :
    Var[fun ω ↦ scalarInit ω 0; scalarGaussianMeasure] = 1 := by
  have hmp : MeasurePreserving (fun ω ↦ ω (.inl ())) scalarGaussianMeasure (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : LinearShockIdx 1 ↦ gaussianReal 0 1) (.inl ())
  change Var[fun ω : LinearShockIdx 1 → ℝ ↦ ω (.inl ()); scalarGaussianMeasure] = 1
  rw [hmp.hasLaw.variance_eq, variance_id_gaussianReal]; norm_num

/-- Concrete non-degenerate instantiation of `linearGaussian_sp_online_offline_eq_of_iIndepFun` on
the standard normal product space at horizon $T = 1$ and measurement budget $N = 1$. -/
theorem scalarGaussian_sp_online_offline_eq :
    let y := measSeq scalarLinearEvolution scalarInit scalarProcNoise scalarMeasNoise
    let z := targetSeq scalarLinearEvolution scalarInit scalarProcNoise
    (∀ ω : LinearShockIdx 1 → ℝ,
      spCostToGo scalarGaussianMeasure y z 1 1 [] ω =
        onlinePolicyCostToGo scalarGaussianMeasure y z 1 1 [] ω ∧
      onlinePolicyCostToGo scalarGaussianMeasure y z 1 1 [] ω =
        offlineOptimalValue scalarGaussianMeasure y z 1 1) ∧
      ∀ ω : LinearShockIdx 1 → ℝ,
        offlineScheduleCost scalarGaussianMeasure y z 1
          (offlineOptimalSchedule scalarGaussianMeasure y z 1 1) =
          spCostToGo scalarGaussianMeasure y z 1 1 [] ω := by
  have hcoord_meas : ∀ i : LinearShockIdx 1, Measurable fun ω : LinearShockIdx 1 → ℝ ↦
      (toLp 2 fun _ : Fin 1 ↦ ω i : EuclideanSpace ℝ (Fin 1)) := fun i ↦
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply i)
  have hindep : iIndepFun (linearShockFamily 1 scalarInit scalarProcNoise scalarMeasNoise)
      scalarGaussianMeasure := by
    let f : ∀ i : LinearShockIdx 1, (LinearShockIdx 1 → ℝ) →
        EuclideanSpace ℝ (Fin (linearShockDim 1 1 1 1 i)) := fun i ω ↦ toLp 2 fun _ ↦ ω i
    have hpi : iIndepFun f scalarGaussianMeasure := iIndepFun_pi (X := fun i (r : ℝ) ↦
      (toLp 2 fun _ : Fin (linearShockDim 1 1 1 1 i) ↦ r)) fun i ↦
        ((WithLp.measurable_toLp 2 (Fin (linearShockDim 1 1 1 1 i) → ℝ)).comp
          (Measurable.of_eval fun _ ↦ measurable_id)).aemeasurable
    refine (iIndepFun_congr fun i ↦ Eventually.of_forall fun ω ↦ ?_).mp hpi
    rcases i with ⟨⟩ | (⟨k, hk⟩ | ⟨k, hk⟩)
    · rfl
    · dsimp [f, linearShockDim, scalarProcNoise]; simp [Nat.mod_eq_of_lt hk]
    · dsimp [f, linearShockDim, scalarMeasNoise]; simp [Nat.mod_eq_of_lt hk]
  exact linearGaussian_sp_online_offline_eq_of_iIndepFun (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _)
    (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _) (fun _ ↦ .id ℝ _) scalarGaussianMeasure
    (hcoord_meas _) (fun _ ↦ hcoord_meas _) (fun _ ↦ hcoord_meas _)
    (hasGaussianLaw_coord_eucl1 _) (fun _ ↦ hasGaussianLaw_coord_eucl1 _)
    (fun _ ↦ hasGaussianLaw_coord_eucl1 _) hindep (by decide)

end Papers.arxiv_2204_06265
