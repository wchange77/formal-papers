module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.EmpiricalCoercivity
public import Papers.arxiv_2409_11053.NoiseConc

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Functional Adaptive Huber Linear Regression: Empirical Process Symmetrization & Markov Bound

Formalizes the spectral split helpers (`flr_half_lt_effectiveDimension_of_lt_opNorm`,
`flr_case_lam_ge_opNorm`, `flr_coercivity_small_cfcSqrt`), the doubly-truncated test class
`flrEmpProcTest` over the $(\Gamma + \lambda I)^{1/2}$-ball, countable dense approximation, and
the Step 2 Rademacher symmetrization + contraction expectation and Markov bounds
(`manuscript.tex:255-302`).

## Main declarations

* `Papers.arxiv_2409_11053.flr_half_lt_effectiveDimension_of_lt_opNorm`,
  `Papers.arxiv_2409_11053.one_le_assumpA_const_of_opNorm_pos`,
  `Papers.arxiv_2409_11053.flr_case_lam_ge_opNorm`,
  `Papers.arxiv_2409_11053.flr_coercivity_small_cfcSqrt`.
* `Papers.arxiv_2409_11053.flrEmpProcTest`,
  `Papers.arxiv_2409_11053.flrEmpProcTest_def`,
  `Papers.arxiv_2409_11053.flrEmpProcTest_nonneg`,
  `Papers.arxiv_2409_11053.flrEmpProcTest_le_bound`,
  `Papers.arxiv_2409_11053.flrEmpProcTest_eq_comp_trunc`,
  `Papers.arxiv_2409_11053.measurable_flrEmpProcTest`.
* `Papers.arxiv_2409_11053.exists_countable_dense_cfcSqrt_ball`,
  `Papers.arxiv_2409_11053.abs_empiricalExpectation_flrEmpProcTest_sub_le`.
* `Papers.arxiv_2409_11053.flr_step2_emp_proc_expect`,
  `Papers.arxiv_2409_11053.flr_step2_emp_proc_markov`.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 255–291 (Step 2 truncation, symmetrization, and contraction expectation bound).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Spectral threshold, norm-split, and small-prediction coercivity helpers -/

section SpectralSplit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Whenever `0 ≤ Γ` is trace-class and `0 < lam < ‖Γ‖`, the top eigenvalue exceeds `lam`,
yielding `1 / 2 < Γ.effectiveDimension lam`. -/
theorem flr_half_lt_effectiveDimension_of_lt_opNorm [SecondCountableTopology H] {Γ : H →L[ℝ] H}
    (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < ‖Γ‖) :
    (1 / 2 : ℝ) < Γ.effectiveDimension lam := by
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  have hsym : (Γ : H →ₗ[ℝ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hΓ).isSelfAdjoint
  have hex : ∃ j₀ : ι, lam < s j₀ := by
    by_contra hno
    push Not at hno
    have h_op : ‖Γ‖ ≤ lam := by
      refine ContinuousLinearMap.opNorm_le_bound _ hlam.le fun x ↦ ?_
      have hsq_x : ∑' j : ι, ⟪x, e j⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
        have hsum_in := e.tsum_inner_mul_inner x x
        rw [real_inner_self_eq_norm_sq] at hsum_in
        refine (tsum_congr fun j ↦ ?_).trans hsum_in
        rw [real_inner_comm (e j) x, sq]
      have h_mem : Summable (fun j : ι ↦ ⟪x, e j⟫_ℝ ^ 2) :=
        (e.summable_inner_mul_inner x x).congr fun j ↦ by
          rw [real_inner_comm (e j) x, ← sq]
      have hterm (j : ι) : ⟪Γ x, e j⟫_ℝ ^ 2 ≤ lam ^ 2 * ⟪x, e j⟫_ℝ ^ 2 := by
        have hinner : ⟪Γ x, e j⟫_ℝ = s j * ⟪x, e j⟫_ℝ := by
          rw [← ContinuousLinearMap.coe_coe, hsym x (e j), ContinuousLinearMap.coe_coe,
            heig j, real_inner_smul_right]
        rw [hinner, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hs_nn j) (hno j) 2) (sq_nonneg _)
      have hsq_g : ‖Γ x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2 := by
        have hparseval : ‖Γ x‖ ^ 2 = ∑' j : ι, ⟪Γ x, e j⟫_ℝ ^ 2 := by
          have hsum_g := e.tsum_inner_mul_inner (Γ x) (Γ x)
          rw [real_inner_self_eq_norm_sq] at hsum_g
          exact hsum_g.symm.trans (tsum_congr fun j ↦ by rw [real_inner_comm (e j), ← sq])
        have hsum_g : Summable (fun j : ι ↦ ⟪Γ x, e j⟫_ℝ ^ 2) :=
          (e.summable_inner_mul_inner (Γ x) (Γ x)).congr fun j ↦ by
            rw [real_inner_comm (e j), ← sq]
        rw [hparseval]
        calc ∑' j : ι, ⟪Γ x, e j⟫_ℝ ^ 2
            ≤ ∑' j : ι, lam ^ 2 * ⟪x, e j⟫_ℝ ^ 2 :=
              hsum_g.tsum_le_tsum hterm (h_mem.mul_left _)
          _ = lam ^ 2 * ∑' j : ι, ⟪x, e j⟫_ℝ ^ 2 := tsum_mul_left
          _ = (lam * ‖x‖) ^ 2 := by rw [hsq_x, mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam.le (norm_nonneg _))).mp hsq_g
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hsum_div : Summable (fun j : ι ↦ s j / (s j + lam)) :=
    Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hs_nn j) (by linarith [hs_nn j]))
      (fun j ↦ div_le_div_of_nonneg_left (hs_nn j) hlam (by linarith [hs_nn j]))
      (hs_sum.div_const lam)
  rw [ContinuousLinearMap.effectiveDimension_eq_tsum hΓ hΓ_tc hlam e s heig]
  have hlt_j0 : (1 / 2 : ℝ) < s j₀ / (s j₀ + lam) := by
    rw [div_lt_div_iff₀ zero_lt_two (by linarith [hs_nn j₀])]
    linarith
  exact hlt_j0.trans_le
    (hsum_div.le_tsum j₀ fun j _ ↦ div_nonneg (hs_nn j) (by linarith [hs_nn j]))

/-- Under Assumption (A), if `0 < ‖Γ‖` then there is `u` with positive prediction variance,
forcing `1 ≤ C_A`. -/
theorem one_le_assumpA_const_of_opNorm_pos {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    (hnorm : 0 < ‖centeredCovarianceOperator (P.map X₀)‖) :
    1 ≤ C_A := by
  let Γ := centeredCovarianceOperator (P.map X₀)
  have hΓ : 0 ≤ Γ := centeredCovarianceOperator_nonneg P X₀
  have hex : ∃ u : H, CFC.sqrt Γ u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsq0 : CFC.sqrt Γ = 0 := ContinuousLinearMap.ext hall
    have hΓ0 : Γ = 0 := by
      rw [← ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hΓ, hsq0, ContinuousLinearMap.zero_comp]
    simp [Γ, hΓ0] at hnorm
  obtain ⟨u, hu⟩ := hex
  have hpos : 0 < ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P := by
    rw [integral_inner_sq_eq_norm_sq_cfcSqrt hA.memLp_two hA.2.2.1 u]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact one_le_assumpA_const_of_inner_sq_pos hA hpos

/-- Deterministic norm bound for the large-regularization regime `‖Γ‖ ≤ lam`:
`‖(Γ + lam • 1)^{1/2} u‖ ^ 2 ≤ 2 * lam * ‖u‖ ^ 2`. -/
theorem flr_case_lam_ge_opNorm {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hle : ‖Γ‖ ≤ lam) (u : H) :
    ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ^ 2 ≤ 2 * lam * ‖u‖ ^ 2 := by
  rw [ContinuousLinearMap.norm_sq_cfcSqrt_add_smul_one hΓ hlam u]
  have h1 : ‖CFC.sqrt Γ u‖ ^ 2 ≤ ‖Γ‖ * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hΓ]
    calc ⟪Γ u, u⟫_ℝ ≤ ‖Γ u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖Γ‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (Γ.le_opNorm u) (norm_nonneg u)
      _ = ‖Γ‖ * ‖u‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖u‖]

/-- Whenever `‖(Γ + lam • 1)^{1/2} u‖ = R` and `‖Γ^{1/2} u‖ < R / √2`, the penalty term alone
satisfies `R ^ 2 / 2 < lam * ‖u‖ ^ 2`. -/
theorem flr_coercivity_small_cfcSqrt {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {lam R : ℝ}
    (hlam : 0 ≤ lam) {u : H}
    (heq : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ = R)
    (hlt : ‖CFC.sqrt Γ u‖ < R / Real.sqrt 2) :
    R ^ 2 / 2 < lam * ‖u‖ ^ 2 := by
  have h1 : ‖CFC.sqrt Γ u‖ ^ 2 < (R / Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
  have h2 := ContinuousLinearMap.norm_sq_cfcSqrt_add_smul_one hΓ hlam u
  rw [heq] at h2
  linarith

end SpectralSplit

/-! ### 2. Truncated empirical-process test class and countable dense approximation -/

section TestClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Doubly-truncated test function `(x, e) ↦ 1_{|e| ≤ γ/2} * flrSymmTrunc γ M ⟪x, u⟫_ℝ`
parametrized by `u : H`. -/
@[expose] noncomputable def flrEmpProcTest (γ M : ℝ) (u : H) (p : H × ℝ) : ℝ :=
  (if |p.2| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪p.1, u⟫_ℝ

/-- Definitional formula for `flrEmpProcTest`. -/
theorem flrEmpProcTest_def (γ M : ℝ) (u : H) (p : H × ℝ) :
    flrEmpProcTest γ M u p =
      (if |p.2| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪p.1, u⟫_ℝ := rfl

/-- Nonnegativity of `flrEmpProcTest` for `γ ≥ 0` and `M ≥ 0`. -/
theorem flrEmpProcTest_nonneg {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (u : H) (p : H × ℝ) :
    0 ≤ flrEmpProcTest γ M u p := by
  rw [flrEmpProcTest_def]
  exact mul_nonneg (by split_ifs <;> norm_num) (flrSymmTrunc_nonneg hγ hM _)

/-- Uniform envelope bound `flrEmpProcTest γ M u p ≤ min (γ / 2) M * M`. -/
theorem flrEmpProcTest_le_bound {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (u : H) (p : H × ℝ) :
    flrEmpProcTest γ M u p ≤ min (γ / 2) M * M := by
  rw [flrEmpProcTest_def]
  have h1 : (if |p.2| ≤ γ / 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  exact (mul_le_of_le_one_left (flrSymmTrunc_nonneg hγ hM _) h1).trans
    (flrSymmTrunc_le_bound hγ hM _)

/-- Contraction representation: zeroing out `p.1` outside `|p.2| ≤ γ / 2` absorbs the
indicator inside `flrSymmTrunc γ M` since `flrSymmTrunc γ M 0 = 0`. -/
theorem flrEmpProcTest_eq_comp_trunc {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (u : H) (p : H × ℝ) :
    flrEmpProcTest γ M u p =
      flrSymmTrunc γ M ⟪if |p.2| ≤ γ / 2 then p.1 else 0, u⟫_ℝ := by
  rw [flrEmpProcTest_def]
  by_cases h : |p.2| ≤ γ / 2
  · simp [h]
  · simp [h, flrSymmTrunc_zero hγ hM]

/-- Measurability of `flrEmpProcTest γ M u` in `(p.1, p.2) : H × ℝ`. -/
theorem measurable_flrEmpProcTest [MeasurableSpace H] [BorelSpace H] {γ M : ℝ}
    (hγ : 0 ≤ γ) (hM : 0 ≤ M) (u : H) : Measurable (flrEmpProcTest γ M u) :=
  (Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    measurable_const measurable_const).mul
    ((continuous_flrSymmTrunc hγ hM).measurable.comp
      ((continuous_id.inner continuous_const).measurable.comp measurable_fst))

section DenseApprox

variable [CompleteSpace H] [SecondCountableTopology H]

/-- Countable nonempty dense subset `D ⊆ {u | ‖CFC.sqrt (Γ + lam • 1) u‖ ≤ R}` containing `0`. -/
theorem exists_countable_dense_cfcSqrt_ball (Γ : H →L[ℝ] H) (lam R : ℝ) (hR : 0 ≤ R) :
    ∃ D : Set H,
      D.Countable ∧ D.Nonempty ∧
        D ⊆ {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R} ∧
        {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R} ⊆ closure D := by
  let B : Set H := {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R}
  obtain ⟨U, hUc, hUd⟩ := TopologicalSpace.exists_countable_dense B
  refine ⟨insert (0 : H) (Subtype.val '' U), (hUc.image Subtype.val).insert 0,
    ⟨0, Set.mem_insert _ _⟩, ?_, ?_⟩
  · rintro u (rfl | ⟨v, _, rfl⟩)
    · simpa [B] using hR
    · exact v.2
  · intro u hu
    have hmem : (⟨u, hu⟩ : B) ∈ closure U := by
      rw [hUd.closure_eq]; exact Set.mem_univ _
    exact closure_mono (Set.subset_insert _ _)
      ((image_closure_subset_closure_image continuous_subtype_val) ⟨⟨u, hu⟩, hmem, rfl⟩)

omit [SecondCountableTopology H] in
/-- On any countable dense subset `D` of the `(Γ + lam • 1)^{1/2}`-ball `B_R`, every point
`u ∈ B_R` has centered empirical deviation bounded by the `empiricalSupDiscrepancy` on `D`. -/
theorem abs_empiricalExpectation_flrEmpProcTest_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace H] [BorelSpace H] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} (hX₀ : AEMeasurable X₀ P₀) (hε₀ : AEMeasurable ε₀ P₀)
    {Γ : H →L[ℝ] H} {lam γ M R : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    {D : Set H}
    (hDense : {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R} ⊆ closure D)
    {n : ℕ} (sample : Fin n → H × ℝ) {u : H}
    (hu : u ∈ {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R}) :
    let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
    let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ M) '' D
    |empiricalExpectation sample (flrEmpProcTest γ M u) -
        ∫ ω₀, flrEmpProcTest γ M u (X₀ ω₀, ε₀ ω₀) ∂P₀| ≤
      empiricalSupDiscrepancy μ₀ ℱ sample := by
  intro μ₀ ℱ
  let env : ℝ := min (γ / 2) M * M
  have henv : 0 ≤ env := mul_nonneg (le_min (by linarith) hM) hM
  have hf_meas : ∀ v : H, Measurable (flrEmpProcTest γ M v) :=
    fun v ↦ measurable_flrEmpProcTest hγ hM v
  have hf_eq (v : H) : ∫ ω₀, flrEmpProcTest γ M v (X₀ ω₀, ε₀ ω₀) ∂P₀ =
      ∫ p, flrEmpProcTest γ M v p ∂μ₀ :=
    (integral_map (hX₀.prodMk hε₀) (hf_meas v).aestronglyMeasurable).symm
  let Φ (v : H) : ℝ := |empiricalExpectation sample (flrEmpProcTest γ M v) -
    ∫ p, flrEmpProcTest γ M v p ∂μ₀|
  have hΦ_cont : Continuous Φ := by
    refine continuous_abs.comp (Continuous.sub ?_ ?_)
    · have hsum_cont : Continuous (fun v : H ↦
          ∑ i : Fin n, flrEmpProcTest γ M v (sample i)) := by
        have h_term (i : Fin n) : Continuous (fun v : H ↦ flrEmpProcTest γ M v (sample i)) :=
          continuous_const.mul ((continuous_flrSymmTrunc hγ hM).comp
            (continuous_const.inner continuous_id))
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (h_term a).add ih
      rw [show (fun v : H ↦ empiricalExpectation sample (flrEmpProcTest γ M v)) =
          fun v ↦ ((Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, flrEmpProcTest γ M v (sample i)) from rfl]
      exact continuous_const.mul hsum_cont
    · have hμ₀_fin : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map P₀ _
      refine continuous_of_dominated (fun v ↦ (hf_meas v).aestronglyMeasurable)
        (fun v ↦ ae_of_all μ₀ fun p ↦ ?_) (integrable_const env) (ae_of_all μ₀ fun p ↦ ?_)
      · rw [Real.norm_of_nonneg (flrEmpProcTest_nonneg hγ hM v p)]
        exact flrEmpProcTest_le_bound hγ hM v p
      · exact continuous_const.mul ((continuous_flrSymmTrunc hγ hM).comp
          (continuous_const.inner continuous_id))
  have hbdd : BddAbove ((fun f ↦ |empiricalExpectation sample f - ∫ p, f p ∂μ₀|) '' ℱ) := by
    refine ⟨2 * env, ?_⟩
    rintro _ ⟨_, ⟨d, _, rfl⟩, rfl⟩
    refine (abs_sub _ _).trans ?_
    have h1 : |empiricalExpectation sample (flrEmpProcTest γ M d)| ≤ env := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [henv]
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        rw [abs_of_nonneg (by
          rw [empiricalExpectation_def]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun i _ ↦ flrEmpProcTest_nonneg hγ hM d (sample i)))]
        exact (empiricalExpectation_mono fun i ↦
          flrEmpProcTest_le_bound hγ hM d (sample i)).trans_eq
          (empiricalExpectation_const sample env)
    have h2 : |∫ p, flrEmpProcTest γ M d p ∂μ₀| ≤ env := by
      rw [← hf_eq d, abs_of_nonneg (integral_nonneg fun ω₀ ↦ flrEmpProcTest_nonneg hγ hM d _)]
      exact (integral_mono
        ((hf_meas d).comp_aemeasurable (hX₀.prodMk hε₀) |>.aestronglyMeasurable |> fun hm ↦
          (integrable_const env).mono' hm (ae_of_all P₀ fun ω₀ ↦ by
            dsimp only [Function.comp_apply]
            rw [Real.norm_of_nonneg (flrEmpProcTest_nonneg hγ hM d _)]
            exact flrEmpProcTest_le_bound hγ hM d _))
        (integrable_const env) fun ω₀ ↦ flrEmpProcTest_le_bound hγ hM d _).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith
  have hsub : D ⊆ Φ ⁻¹' Set.Iic (empiricalSupDiscrepancy μ₀ ℱ sample) := fun d hd ↦
    abs_sub_le_empiricalSupDiscrepancy hbdd (Set.mem_image_of_mem _ hd)
  have hclosed : IsClosed (Φ ⁻¹' Set.Iic (empiricalSupDiscrepancy μ₀ ℱ sample)) :=
    isClosed_Iic.preimage hΦ_cont
  rw [hf_eq u]
  exact (hclosed.closure_subset_iff.mpr hsub) (hDense hu)

end DenseApprox

end TestClass

/-! ### 3. Symmetrization, Rademacher contraction, and Markov concentration -/

section ConcentrationStep2

variable {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma expect_sq_le_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i : ι, f i) ^ 2 ≤ 𝔼 i : ι, f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
  nlinarith

private lemma expect_rademacher_mul_eq_zero_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) = 0 := by
  let e : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    { toFun := fun σ ↦ Function.update σ i (-σ i)
      invFun := fun σ ↦ Function.update σ i (-σ i)
      left_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
  have hneg : (𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) =
      -𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ) := by
    rw [← Finset.expect_neg_distrib]
    refine Fintype.expect_equiv e _ _ fun σ ↦ ?_
    simp [e, hij.symm]
  linarith

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma expect_rademacher_norm_sum_sq {n : ℕ} (v : Fin n → H) :
    𝔼 σ : Fin n → ℤˣ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • v i‖ ^ 2 =
      ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hpt (σ : Fin n → ℤˣ) :
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • v i‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) * ⟪v i, v j⟫_ℝ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hpt, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.expect_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hσ1 (σ : Fin n → ℤˣ) : ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    simp [hσ1]
  · intro j _ hji
    rw [expect_rademacher_mul_eq_zero_of_ne hji.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [BorelSpace H] in
private lemma measurable_empiricalSupDiscrepancy_eval {n : ℕ} {P₀ : Measure (H × ℝ)}
    {ℱ : Set (H × ℝ → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i)) :
    Measurable (fun ω ↦ empiricalSupDiscrepancy P₀ ℱ (fun i ↦ (X i ω, ε i ω))) :=
  (measurable_empiricalSupDiscrepancy P₀ hcount hm).comp
    (measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hε i))

/-- **Step 2 Rademacher symmetrization + contraction expectation bound**:
for a countable dense subset `D ⊆ B_R`,
`E[empiricalSupDiscrepancy μ₀ ((flrEmpProcTest γ M) '' D) (X, ε)] ≤
  32 * C_A ^ 2 * min R γ * R * √(Γ.effectiveDimension lam / n)`. -/
theorem flr_step2_emp_proc_expect {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P' : Measure Ω} [IsProbabilityMeasure P'] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ lam γ R : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hCA : 1 ≤ C_A) (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ) (hR : 0 < R)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P')
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    {D : Set H} (hDc : D.Countable) (hDne : D.Nonempty)
    (hDsub : D ⊆ {u : H | ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀) +
      lam • (1 : H →L[ℝ] H)) u‖ ≤ R}) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
    let M : ℝ := 4 * C_A ^ 2 * R
    let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ M) '' D
    Integrable (fun ω ↦ empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))) P' ∧
      ∫ ω, empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ∂P' ≤
        32 * C_A ^ 2 * min R γ * R * Real.sqrt (Γ.effectiveDimension lam / n) := by
  intro Γ μ₀ M ℱ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM : 0 < M := by dsimp [M]; positivity
  have henv_nn : 0 ≤ min (γ / 2) M * M := mul_nonneg (le_min (by linarith) hM.le) hM.le
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    have h0 : P'.map (fun ω ↦ (X ⟨0, hn⟩ ω, ε ⟨0, hn⟩ ω)) = μ₀ := hmap ⟨0, hn⟩
    exact ⟨by rw [← h0, Measure.map_apply ((hX ⟨0, hn⟩).prodMk (hε ⟨0, hn⟩)) .univ]; simp⟩
  let Z : Ω → Fin n → H × ℝ := fun ω i ↦ (X i ω, ε i ω)
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hε i)
  let πμ₀ : Measure (Fin n → H × ℝ) := Measure.pi (fun _ : Fin n ↦ μ₀)
  have hmap_pi : P'.map Z = πμ₀ := by
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ ((hX i).prodMk (hε i)).aemeasurable)).mp hindep
    exact hpi.trans (congrArg Measure.pi (funext hmap))
  have hℱ_c : ℱ.Countable := hDc.image _
  have hℱ_m : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨d, _, rfl⟩; exact measurable_flrEmpProcTest hγ.le hM.le d
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ p : H × ℝ, |f p| ≤ min (γ / 2) M * M := by
    rintro _ ⟨d, _, rfl⟩ p
    rw [abs_of_nonneg (flrEmpProcTest_nonneg hγ.le hM.le d p)]
    exact flrEmpProcTest_le_bound hγ.le hM.le d p
  have hdisc_int_pi :=
    integrable_empiricalSupDiscrepancy_of_bdd (κ := Fin n) μ₀ hℱ_c hℱ_m henv_nn hℱ_bdd
  have hdisc_int :
      Integrable (fun ω ↦ empiricalSupDiscrepancy μ₀ ℱ (Z ω)) P' :=
    (integrable_map_measure
      (measurable_empiricalSupDiscrepancy μ₀ hℱ_c hℱ_m).aestronglyMeasurable
      hZ_meas.aemeasurable).mp (hmap_pi.symm ▸ hdisc_int_pi)
  have hint_eq : ∫ ω, empiricalSupDiscrepancy μ₀ ℱ (Z ω) ∂P' =
      ∫ x : Fin n → H × ℝ, empiricalSupDiscrepancy μ₀ ℱ x ∂πμ₀ := by
    rw [← hmap_pi]
    exact (integral_map hZ_meas.aemeasurable
      (measurable_empiricalSupDiscrepancy μ₀ hℱ_c hℱ_m).aestronglyMeasurable).symm
  have hsymm := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) μ₀
    hℱ_c hℱ_m henv_nn hℱ_bdd
  let S := Γ + lam • (1 : H →L[ℝ] H)
  let T := ContinuousLinearMap.invSqrt S
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hSsp : IsStrictlyPositive S := ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hΓ_nn).isSelfAdjoint.add
      (by rw [IsSelfAdjoint, star_smul, star_trivial, star_one]))
    hlam (by simpa only [zero_add] using add_le_add hΓ_nn (le_rfl : lam • (1 : H →L[ℝ] H) ≤ _))
  have hTsa : T.adjoint = T := ContinuousLinearMap.adjoint_invSqrt S
  have hcomp_id : T ∘L CFC.sqrt S = 1 := ContinuousLinearMap.invSqrt_comp_cfcSqrt hSsp
  have hinner_T (z u : H) : ⟪z, u⟫_ℝ = ⟪T z, CFC.sqrt S u⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right T z (CFC.sqrt S u), hTsa]
    have heq : T (CFC.sqrt S u) = u := by
      change (T ∘L CFC.sqrt S) u = u; rw [hcomp_id, one_apply_eq_self]
    rw [heq]
  have hrad_pt (x : Fin n → H × ℝ) :
      absEmpiricalRademacherComplexity ℱ x ≤
        4 * min (γ / 2) M * (R / n) * Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) := by
    let x_trunc : Fin n → H := fun i ↦ if |(x i).2| ≤ γ / 2 then (x i).1 else 0
    let 𝒢 : Set (H → ℝ) := (fun d : H ↦ fun z : H ↦ ⟪z, d⟫_ℝ) '' D
    have himg : (fun f i ↦ f (x i)) '' ℱ =
        (fun g i ↦ flrSymmTrunc γ M (g (x_trunc i))) '' 𝒢 := by
      ext v; constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨_, ⟨d, hd, rfl⟩, funext fun i ↦ (flrEmpProcTest_eq_comp_trunc hγ.le hM.le d _).symm⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨_, ⟨d, hd, rfl⟩, funext fun i ↦ flrEmpProcTest_eq_comp_trunc hγ.le hM.le d _⟩
    have himg2 : (fun g i ↦ flrSymmTrunc γ M (g (x_trunc i))) '' 𝒢 =
        (fun f i ↦ f (x_trunc i)) '' ((fun g z ↦ flrSymmTrunc γ M (g z)) '' 𝒢) := by
      ext v; simp [Set.mem_image]
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, himg, himg2,
      ← absEmpiricalRademacherComplexity_eq_absRademacherComplexity
        ((fun g z ↦ flrSymmTrunc γ M (g z)) '' 𝒢) x_trunc]
    have h𝒢_bdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : Fin n, |g (x_trunc i)| ≤ C := by
      let C := (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖T (x_trunc i)‖) * R
      refine ⟨C, ?_⟩
      rintro _ ⟨d, hd, rfl⟩ i
      dsimp only
      rw [hinner_T]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (Finset.le_sup' (fun j : Fin n ↦ ‖T (x_trunc j)‖) (Finset.mem_univ i))
        (hDsub hd) (norm_nonneg _)
        ((norm_nonneg (T (x_trunc i))).trans
          (Finset.le_sup' (fun j : Fin n ↦ ‖T (x_trunc j)‖) (Finset.mem_univ i)))
    have hcontr := absEmpiricalRademacherComplexity_comp_lipschitz_le h𝒢_bdd
      (mul_nonneg zero_le_two (le_min (by linarith) hM.le)) (flrSymmTrunc γ M)
      (abs_flrSymmTrunc_sub_le hγ.le hM.le) (flrSymmTrunc_zero hγ.le hM.le)
    have h𝒢_le : absEmpiricalRademacherComplexity 𝒢 x_trunc ≤
        (R / n) * Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) := by
      let _ := Classical.decEq (Fin n)
      rw [absEmpiricalRademacherComplexity_def]
      obtain ⟨d₀, hd₀⟩ := hDne
      have hsup_le (σ : Fin n → ℤˣ) :
          sSup ((fun g : H → ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((σ i : ℤ) : ℝ) * g (x_trunc i)|) '' 𝒢) ≤
          R * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i)‖ := by
        refine csSup_le ⟨_, ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        dsimp only
        have hip : (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((σ i : ℤ) : ℝ) * ⟪x_trunc i, d⟫_ℝ =
            ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i), CFC.sqrt S d⟫_ℝ := by
          rw [Fintype.card_fin, inner_smul_left, RCLike.conj_to_real, sum_inner]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real, hinner_T]
        rw [hip]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hDsub hd)
          (norm_nonneg _) |>.trans_eq (mul_comm _ _))
      have hexp1 : 𝔼 σ : Fin n → ℤˣ, sSup ((fun g : H → ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((σ i : ℤ) : ℝ) * g (x_trunc i)|) '' 𝒢) ≤
          R * 𝔼 σ : Fin n → ℤˣ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i)‖ := by
        rw [Finset.mul_expect]
        exact Finset.expect_le_expect fun σ _ ↦ hsup_le σ
      have hexp2 : 𝔼 σ : Fin n → ℤˣ,
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i)‖ ≤
          (n : ℝ)⁻¹ * Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) := by
        have hsq := expect_sq_le_of_nonneg (fun σ : Fin n → ℤˣ ↦
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i)‖)
        have hrad_sq :
            (𝔼 σ : Fin n → ℤˣ,
              ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((σ i : ℤ) : ℝ) • T (x_trunc i)‖ ^ 2) =
                ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ‖T (x_trunc i)‖ ^ 2 := by
          convert expect_rademacher_norm_sum_sq (fun i ↦ T (x_trunc i))
        rw [hrad_sq] at hsq
        have hsum_le : ∑ i : Fin n, ‖T (x_trunc i)‖ ^ 2 ≤ ∑ i : Fin n, ‖T (x i).1‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            dsimp only [x_trunc]
            split_ifs
            · exact le_rfl
            · rw [map_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        have hsq' := hsq.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
        have hrt := Real.le_sqrt_of_sq_le hsq'
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg _))] at hrt
      exact hexp1.trans ((mul_le_mul_of_nonneg_left hexp2 hR.le).trans_eq (by ring))
    exact hcontr.trans ((mul_le_mul_of_nonneg_left h𝒢_le
      (by positivity : 0 ≤ 2 * (2 * min (γ / 2) M))).trans_eq (by ring))
  have hXi_law : μ₀.map Prod.fst = P₀.map X₀ := by
    dsimp only [μ₀]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.2.1.aemeasurable.prodMk
        ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.2.2.1.aestronglyMeasurable.aemeasurable)]
    rfl
  have hT_int_pi (i : Fin n) : Integrable (fun x : Fin n → H × ℝ ↦ ‖T (x i).1‖ ^ 2) πμ₀ := by
    have hpow : Measurable (fun x : H ↦ ‖T x‖ ^ 2) := (T.continuous.norm.pow 2).measurable
    have hpow_p : Measurable (fun p : H × ℝ ↦ ‖T p.1‖ ^ 2) := hpow.comp measurable_fst
    have hTi_law : P₀.map (fun ω₀ ↦ ‖T (X₀ ω₀)‖ ^ 2) =
        πμ₀.map (fun x : Fin n → H × ℝ ↦ ‖T (x i).1‖ ^ 2) := by
      have hm1 := (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
      have h1 : μ₀.map (fun p : H × ℝ ↦ ‖T p.1‖ ^ 2) =
          P₀.map (fun ω₀ ↦ ‖T (X₀ ω₀)‖ ^ 2) := by
        rw [show (fun ω₀ ↦ ‖T (X₀ ω₀)‖ ^ 2) = (fun x : H ↦ ‖T x‖ ^ 2) ∘ X₀ from rfl,
          ← AEMeasurable.map_map_of_aemeasurable hpow.aemeasurable
            hA.2.1.aestronglyMeasurable.aemeasurable, ← hXi_law,
          AEMeasurable.map_map_of_aemeasurable hpow.aemeasurable measurable_fst.aemeasurable]; rfl
      rw [← h1, ← hm1, AEMeasurable.map_map_of_aemeasurable hpow_p.aemeasurable
        (measurable_pi_apply i : Measurable (fun x : Fin n → H × ℝ ↦ x i)).aemeasurable]; rfl
    have hcont : Continuous (fun x : H ↦ ‖T x‖ ^ 2) := T.continuous.norm.pow 2
    have h_meas_eval : AEStronglyMeasurable (fun x : Fin n → H × ℝ ↦ ‖T (x i).1‖ ^ 2) πμ₀ :=
      ((hcont.comp continuous_fst).comp (continuous_apply i)).aestronglyMeasurable
    have hint₀ : Integrable (fun ω₀ ↦ ‖T (X₀ ω₀)‖ ^ 2) P₀ := by
      have hX2_sq : Integrable (fun ω₀ ↦ ‖X₀ ω₀‖ ^ 2) P₀ :=
        (hA.memLp_two.integrable_norm_pow (by norm_num)).congr (ae_of_all P₀ fun _ ↦ by simp)
      exact (hX2_sq.const_mul (‖T‖ ^ 2)).mono'
        (hcont.comp_aestronglyMeasurable hA.memLp_two.aestronglyMeasurable)
        (ae_of_all P₀ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
    have hid1 : Integrable (id : ℝ → ℝ) (P₀.map (fun ω₀ ↦ ‖T (X₀ ω₀)‖ ^ 2)) :=
      (integrable_map_measure aestronglyMeasurable_id
        (hcont.comp_aestronglyMeasurable hA.memLp_two.aestronglyMeasurable).aemeasurable).mpr hint₀
    have hid2 : Integrable (id : ℝ → ℝ) (πμ₀.map (fun x : Fin n → H × ℝ ↦ ‖T (x i).1‖ ^ 2)) :=
      hTi_law ▸ hid1
    exact (integrable_map_measure aestronglyMeasurable_id h_meas_eval.aemeasurable).mp hid2
  have hT_int_val (i : Fin n) :
      ∫ x : Fin n → H × ℝ, ‖T (x i).1‖ ^ 2 ∂πμ₀ = Γ.effectiveDimension lam := by
    have hm1 := (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
    have hpow : Measurable (fun x : H ↦ ‖T x‖ ^ 2) := (T.continuous.norm.pow 2).measurable
    have h_meas_p : Measurable (fun p : H × ℝ ↦ ‖T p.1‖ ^ 2) := hpow.comp measurable_fst
    have hm_eval : Measurable (fun x : Fin n → H × ℝ ↦ x i) := measurable_pi_apply i
    calc ∫ x : Fin n → H × ℝ, ‖T (x i).1‖ ^ 2 ∂πμ₀
        = ∫ p : H × ℝ, ‖T p.1‖ ^ 2 ∂(πμ₀.map (fun x : Fin n → H × ℝ ↦ x i)) :=
          (integral_map hm_eval.aemeasurable h_meas_p.aestronglyMeasurable).symm
      _ = ∫ p : H × ℝ, ‖T p.1‖ ^ 2 ∂μ₀ := by
          rw [show (fun x : Fin n → H × ℝ ↦ x i) = Function.eval i from rfl, hm1]
      _ = ∫ z : H, ‖T z‖ ^ 2 ∂(μ₀.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hpow.aestronglyMeasurable).symm
      _ = ∫ ω₀ : Ω₀, ‖T (X₀ ω₀)‖ ^ 2 ∂P₀ := by
          rw [hXi_law]
          exact integral_map hA.2.1.aestronglyMeasurable.aemeasurable hpow.aestronglyMeasurable
      _ = Γ.effectiveDimension lam :=
          integral_norm_sq_invSqrt_eq_effectiveDimension hA hlam
  have hsum_int : Integrable (fun x : Fin n → H × ℝ ↦ ∑ i : Fin n, ‖T (x i).1‖ ^ 2) πμ₀ := by
    suffices h : ∀ s : Finset (Fin n),
        Integrable (fun x : Fin n → H × ℝ ↦ ∑ i ∈ s, ‖T (x i).1‖ ^ 2) πμ₀ from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hT_int_pi a).add ih
  have hsqrt_mem : MemLp (fun x : Fin n → H × ℝ ↦
      Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2)) 2 πμ₀ := by
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
    · exact ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((T.continuous.norm.pow 2).measurable.comp measurable_fst).comp
          (measurable_pi_apply i)).sqrt).aestronglyMeasurable
    · exact hsum_int.congr (ae_of_all πμ₀ fun x ↦ by
        simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  have hsqrt_le : ∫ x : Fin n → H × ℝ, Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) ∂πμ₀ ≤
      Real.sqrt (n * Γ.effectiveDimension lam) := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Fin n → H × ℝ ↦ (1 : ℝ)) 2 πμ₀))
      (by simpa using hsqrt_mem)
    simp only [Real.norm_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul] at hcs
    have h_l1 : (∫ _ : Fin n → H × ℝ, (1 : ℝ) ^ (2 : ℝ) ∂πμ₀) ^ (1 / (2 : ℝ)) = 1 := by
      simp [probReal_univ]
    have h_l2 : (∫ x : Fin n → H × ℝ,
          Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) ^ (2 : ℝ) ∂πμ₀) ^ (1 / (2 : ℝ)) =
        Real.sqrt (n * Γ.effectiveDimension lam) := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      calc ∫ x : Fin n → H × ℝ, Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) ^ (2 : ℝ) ∂πμ₀
          = ∫ x : Fin n → H × ℝ, ∑ i : Fin n, ‖T (x i).1‖ ^ 2 ∂πμ₀ :=
            integral_congr_ae (ae_of_all πμ₀ fun x ↦ by
              dsimp only
              rw [Real.rpow_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
        _ = ∑ i : Fin n, ∫ x : Fin n → H × ℝ, ‖T (x i).1‖ ^ 2 ∂πμ₀ := by
            have hs_int : ∀ s : Finset (Fin n),
                Integrable (fun x : Fin n → H × ℝ ↦ ∑ i ∈ s, ‖T (x i).1‖ ^ 2) πμ₀ := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert b t hb iht =>
                simp only [Finset.sum_insert hb]
                exact (hT_int_pi b).add iht
            have hsum_eq : ∀ s : Finset (Fin n),
                (∫ x : Fin n → H × ℝ, ∑ i ∈ s, ‖T (x i).1‖ ^ 2 ∂πμ₀) =
                  ∑ i ∈ s, ∫ x : Fin n → H × ℝ, ‖T (x i).1‖ ^ 2 ∂πμ₀ := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                simp only [Finset.sum_insert ha]
                rw [integral_add (hT_int_pi a) (hs_int s), ih]
            exact hsum_eq Finset.univ
        _ = n * Γ.effectiveDimension lam := by
            simp only [hT_int_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    rw [h_l1, h_l2, one_mul] at hcs
    exact hcs
  have hpop_int : Integrable (absEmpiricalRademacherComplexity ℱ) πμ₀ :=
    integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ₀ hℱ_c hℱ_m henv_nn hℱ_bdd
  have hpop_le : absPopulationRademacherComplexity (Fin n) μ₀ ℱ ≤
      4 * min (γ / 2) M * (R / n) * Real.sqrt (n * Γ.effectiveDimension lam) := by
    rw [absPopulationRademacherComplexity_def]
    calc ∫ x : Fin n → H × ℝ, absEmpiricalRademacherComplexity ℱ x ∂πμ₀
        ≤ ∫ x : Fin n → H × ℝ,
            4 * min (γ / 2) M * (R / n) * Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) ∂πμ₀ :=
          integral_mono hpop_int ((hsqrt_mem.integrable one_le_two).const_mul _) hrad_pt
      _ = 4 * min (γ / 2) M * (R / n) *
            ∫ x : Fin n → H × ℝ, Real.sqrt (∑ i : Fin n, ‖T (x i).1‖ ^ 2) ∂πμ₀ :=
          integral_const_mul _ _
      _ ≤ 4 * min (γ / 2) M * (R / n) * Real.sqrt (n * Γ.effectiveDimension lam) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hmin_le : min (γ / 2) M ≤ 4 * C_A ^ 2 * min R γ := by
    rcases le_total R γ with hRγ | hγR
    · rw [min_eq_left hRγ]; exact min_le_right _ _
    · rw [min_eq_right hγR]
      refine (min_le_left _ _).trans ?_
      have h1 : (1 / 2 : ℝ) ≤ 4 * C_A ^ 2 := by nlinarith
      nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_div : (R / n) * Real.sqrt (n * Γ.effectiveDimension lam) =
      R * Real.sqrt (Γ.effectiveDimension lam / n) := by
    rw [div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hn_pos.ne']
  refine ⟨hdisc_int, ?_⟩
  calc ∫ ω, empiricalSupDiscrepancy μ₀ ℱ (Z ω) ∂P'
      ≤ 2 * absPopulationRademacherComplexity (Fin n) μ₀ ℱ := by rw [hint_eq]; exact hsymm
    _ ≤ 2 * (4 * min (γ / 2) M * (R / n) * Real.sqrt (n * Γ.effectiveDimension lam)) :=
        mul_le_mul_of_nonneg_left hpop_le zero_le_two
    _ = 8 * min (γ / 2) M * (R * Real.sqrt (Γ.effectiveDimension lam / n)) := by
        rw [mul_assoc _ (R / n), hsqrt_div]; ring
    _ ≤ 8 * (4 * C_A ^ 2 * min R γ) * (R * Real.sqrt (Γ.effectiveDimension lam / n)) := by
        gcongr
    _ = 32 * C_A ^ 2 * min R γ * R * Real.sqrt (Γ.effectiveDimension lam / n) := by ring

/-- **Step 2 Markov bound for the convergence-in-probability regime**:
when `lam < ‖Γ‖` and `Γ.effectiveDimension lam / (n * lam)` is small relative to `δ_ep ^ 2`,
the uniform truncated empirical process deviation over `B_R` stays at most
`(1 / 2) * ((27 / 4096) / C_A ^ 6) * min R γ * R` with probability at least `1 - δ_ep`. -/
theorem flr_step2_emp_proc_markov {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P' : Measure Ω} [IsProbabilityMeasure P'] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ lam γ R δ_ep : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hn : 0 < n) (hlam : 0 < lam)
    (hlt : lam < ‖centeredCovarianceOperator (P₀.map X₀)‖)
    (hγ : 0 < γ) (hR : 0 < R) (hδ_ep : 0 < δ_ep)
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) ≤
      (((27 / 4096 : ℝ) / C_A ^ 6) * δ_ep / (64 * C_A ^ 2)) ^ 2 /
        ‖centeredCovarianceOperator (P₀.map X₀)‖) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∀ {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ},
      (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
      iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P' →
      (∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
      ∀ {D : Set H}, D.Countable → D.Nonempty →
        D ⊆ {u : H | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ ≤ R} →
        let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
        let M : ℝ := 4 * C_A ^ 2 * R
        let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ M) '' D
        1 - δ_ep ≤ P'.real {ω | empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ≤
          (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R} := by
  intro Γ X ε hX hε hindep hmap D hDc hDne hDsub μ₀ M ℱ
  have hCA1 : 1 ≤ C_A := one_le_assumpA_const_of_opNorm_pos hA (hlam.trans hlt)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨hZ_int, hZ_exp⟩ :=
    flr_step2_emp_proc_expect hA hD hCA1 hn hlam hγ hR hX hε hindep hmap hDc hDne hDsub
  let t : ℝ := (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R
  have ht_pos : 0 < t := by
    have hmin : 0 < min R γ := lt_min hR hγ
    dsimp only [t]; positivity
  have hG_pos : 0 < ‖Γ‖ := hlam.trans hlt
  have hN_div : Γ.effectiveDimension lam / n ≤
      ‖Γ‖ * (Γ.effectiveDimension lam / (n * lam)) := by
    rw [show Γ.effectiveDimension lam / (n : ℝ) =
      lam * (Γ.effectiveDimension lam / ((n : ℝ) * lam)) by field_simp [hlam.ne']]
    exact mul_le_mul_of_nonneg_right hlt.le
      (div_nonneg (Γ.effectiveDimension_nonneg lam) (by positivity))
  have hsqrt_bd : Real.sqrt (Γ.effectiveDimension lam / n) ≤
      ((27 / 4096 : ℝ) / C_A ^ 6) * δ_ep / (64 * C_A ^ 2) := by
    refine (Real.sqrt_le_sqrt hN_div).trans ?_
    have hmul : ‖Γ‖ * (Γ.effectiveDimension lam / (n * lam)) ≤
        (((27 / 4096 : ℝ) / C_A ^ 6) * δ_ep / (64 * C_A ^ 2)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left heps hG_pos.le
      rwa [mul_div_cancel₀ _ hG_pos.ne'] at h1
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  have hexp_le : ∫ ω, empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ∂P' ≤
      δ_ep * t := by
    refine hZ_exp.trans ?_
    calc 32 * C_A ^ 2 * min R γ * R * Real.sqrt (Γ.effectiveDimension lam / n)
        ≤ 32 * C_A ^ 2 * min R γ * R *
            (((27 / 4096 : ℝ) / C_A ^ 6) * δ_ep / (64 * C_A ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)
      _ = δ_ep * t := by dsimp only [t]; field_simp [hA.1.ne']; ring
  let Z : Ω → ℝ := fun ω ↦ empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))
  have hZ_meas : Measurable Z := measurable_empiricalSupDiscrepancy_eval (hDc.image _)
    (fun _ ⟨_, _, h⟩ ↦ h ▸ measurable_flrEmpProcTest hγ.le hM.le _) hX hε
  have hmark : t * P'.real {ω | t < Z ω} ≤ ∫ ω, Z ω ∂P' := by
    have hle := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P' fun ω ↦ empiricalSupDiscrepancy_nonneg μ₀ ℱ _) hZ_int t
    have h_sub : {ω | t < Z ω} ⊆ {ω | t ≤ Z ω} := fun _ (hω : t < Z _) ↦ le_of_lt hω
    refine (mul_le_mul_of_nonneg_left (measureReal_mono h_sub (measure_ne_top P' _))
      ht_pos.le).trans ?_
    simpa only [measureReal_def] using hle
  have htail : P'.real {ω | t < Z ω} ≤ δ_ep :=
    (le_div_iff₀' ht_pos).mpr (hmark.trans hexp_le) |>.trans
      ((div_le_iff₀ ht_pos).mpr (by rw [mul_comm]))
  have hc := measureReal_compl₀ (hZ_meas.aemeasurable.nullMeasurable measurableSet_Iic :
    NullMeasurableSet {ω | Z ω ≤ t} P')
  change P'.real ({ω | Z ω ≤ t})ᶜ = P'.real Set.univ - P'.real {ω | Z ω ≤ t} at hc
  rw [show ({ω | Z ω ≤ t})ᶜ = {ω | t < Z ω} by ext; simp [not_le], probReal_univ] at hc
  linarith

end ConcentrationStep2

end Papers.arxiv_2409_11053
