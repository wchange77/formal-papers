module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
public import Papers.arxiv_2603_09076.GramianIdentifiability
public import Papers.arxiv_2603_09076.LeftInvertibility
public import Papers.arxiv_2603_09076.ObservabilityMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.TietzeExtension
import Papers.arxiv_2603_09076.PDESolvability
import Papers.arxiv_2603_09076.VariationalImmersion

/-!
# C¹-H Counterexample to Variational Immersion Claims

Constructs an explicit 1D counterexample (`n = 1`, `p = 1`, `k = 1`, `t_c = 1`, `tStar = 1`) with
trivial dynamics `f = 0`, output `h = id`, bounded open domain `𝒳 = ball 0 2`, and a jointly `C¹`
auxiliary output `H : E₁ → ℝ → E₁` satisfying `IsDiffeoOutput H` (`cond:1`) for which the
literal `ContDiff ℝ 1 H` versions of `prop3_peboTransform_injectiveImmersion_local` (Appendix A)
and `prop4_step1_variational_immersion` (Section 4.3, Step 1) fail on a positive-Lebesgue-measure
box `K_box ⊂ openLeftHalfPlane 2`.

The construction realizes a continuous Peano surjection `γ : ℝ → K_box` via the Cantor set
homeomorphism and Tietze extension, and solves a 4×4 Neumann-series moment problem so that the
spatial derivative `∂H/∂y (γ(x₀), s)` annihilates `s ↦ exp (-λ_m s)` on `[0, 1]` whenever
`γ(x₀) = λ`, causing `(∂φ/∂x)(x, 1)` to vanish identically for every `λ ∈ K_box`.

## Main declarations

- `c1_diffeo_immersion_counterexample_witness`: bundled witness inhabiting all standing hypotheses
  with `ContDiff ℝ 1 H`, `IsDiffeoOutput H`, and failure of immersion throughout `K_box`.
- `prop3_peboTransform_injectiveImmersion_local_C1_counterexample`: refutation of the literal
  `ContDiff ℝ 1 H` local-flow form of `prop3_peboTransform_injectiveImmersion_local`.
- `prop4_step1_variational_immersion_C1_counterexample`: refutation of the literal `ContDiff ℝ 1 H`
  local-flow form of `prop4_step1_variational_immersion`.
- `prop3_peboTransform_injectiveImmersion_local_complete_C1_counterexample`: refutation of the
  `IsCompleteFlow` form of `prop3_peboTransform_injectiveImmersion_local` with `ContDiff ℝ 1 H`.
- `prop4_step1_variational_immersion_complete_C1_counterexample`: refutation of the
  `IsCompleteFlow` form of `prop4_step1_variational_immersion` with `ContDiff ℝ 1 H`.

## Source correspondence

Addresses the `C¹` vs. `C²` regularity requirement on `H` in Condition 1 (`cond:1`), Appendix A
(`main.tex:1897–1944`), and Proposition 4 Step 1 (`main.tex:1194–1215`) of `arXiv:2603.09076` (v2).

## Formalization notes

This establishes that the `ContDiff ℝ 2 H` upgrade used in `GlobalIdentifiability.lean` and
`LocalIdentifiability.lean` is necessary rather than an artifact of the proof.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

section AmbientSetup

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev V4 := Fin 4 → ℝ

private def ceF : E1 → ℝ → E1 := fun _ _ ↦ 0

private def ceHOut : E1 → E1 := id

private def ceX : E1 → ℝ → ℝ → E1 := fun x _ _ ↦ x

private noncomputable def ceChi : Set E1 := Metric.ball (0 : E1) 2

private lemma ceF_contDiff (k : ℕ) : ContDiff ℝ (k + 1) (fun q : E1 × ℝ ↦ ceF q.1 q.2) :=
  contDiff_const

private lemma ceHOut_contDiff (k : ℕ) : ContDiff ℝ (k + 1) ceHOut :=
  contDiff_id

private lemma ceX_isCompleteFlow : IsCompleteFlow ceF ceX := by
  rw [isCompleteFlow_iff]
  exact ⟨fun _ _ ↦ rfl, fun x _ _ ↦ hasDerivAt_const _ x⟩

private lemma ceX_isForwardBoundedIn : IsForwardBoundedIn ceX ceChi 0 := by
  rw [isForwardBoundedIn_iff]
  refine ⟨(Bornology.isBounded_singleton (x := (0 : E1))).subset ?_,
    fun _ _ ↦ Metric.mem_ball_self (by norm_num)⟩
  rintro _ ⟨_, _, rfl⟩
  rfl

private lemma ce_isBackwardDistinguishable : IsBackwardDistinguishable ceHOut ceX ceChi 1 := by
  rw [isBackwardDistinguishable_iff]
  intro t ht xₐ _ x_b _ heq
  have h1 := heq t ⟨by linarith, le_rfl⟩
  simpa [outputEvolution_apply, ceHOut, ceX] using h1

private lemma ce_isInfinitesimallyDistinguishable :
    IsInfinitesimallyDistinguishable ceHOut ceX ceChi 1 := by
  rw [isInfinitesimallyDistinguishable_iff_eq_zero]
  intro t ht x _ δx h0
  have h1 := h0 t ⟨by linarith, le_rfl⟩
  have hfd1 : fderiv ℝ ceHOut (ceX x t t) = ContinuousLinearMap.id ℝ E1 := fderiv_id
  have hfd2 : fderiv ℝ (fun y ↦ ceX y t t) x = ContinuousLinearMap.id ℝ E1 := fderiv_id
  simpa [ceHOut, ceX, hfd1, hfd2] using h1

private lemma ce_observabilityMap_immersion (k : ℕ) :
    IsCompactInjectiveImmersion (closure ceChi) (fun y ↦ observabilityMap ceF ceHOut k y 1) := by
  rw [isCompactInjectiveImmersion_iff]
  refine ⟨fun x _ y _ hxy ↦ ?_, fun x _ ↦ ?_⟩
  · have h0 := congrFun hxy 0
    simpa [observabilityMap_apply, iterDiffOp_zero, ceHOut] using h0
  · let proj0 : (Fin (k + 1) → E1) →L[ℝ] E1 := ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 1))
    have hcd : ContDiff ℝ 1 (fun y ↦ observabilityMap ceF ceHOut k y 1) :=
      (observabilityMap_contDiff (k := k) (ceF_contDiff k) (ceHOut_contDiff k)).comp
        (contDiff_id.prodMk contDiff_const)
    have hcomp := proj0.hasFDerivAt.comp x (hcd.differentiable one_ne_zero x).hasFDerivAt
    have hfun : proj0 ∘ (fun y ↦ observabilityMap ceF ceHOut k y 1) = id :=
      funext fun y ↦ by simp [proj0, observabilityMap_apply, iterDiffOp_zero, ceHOut]
    rw [hfun] at hcomp
    have hinv := hcomp.unique (hasFDerivAt_id x)
    intro u v huv
    have hu := congrArg (fun L : E1 →L[ℝ] E1 ↦ L u) hinv
    have hv := congrArg (fun L : E1 →L[ℝ] E1 ↦ L v) hinv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, ← hv, huv]

end AmbientSetup

section EigenvalueBox

private noncomputable def lamRef (m : Fin 2) : ℂ :=
  match m with
  | 0 => 20 * Real.pi * Complex.I
  | 1 => 40 * Real.pi * Complex.I

private noncomputable def lam0 (m : Fin 2) : ℂ :=
  match m with
  | 0 => -(1 / 100 : ℝ) + (20 * Real.pi) * Complex.I
  | 1 => -(1 / 100 : ℝ) + (40 * Real.pi) * Complex.I

private noncomputable def K_box : Set (Fin 2 → ℂ) :=
  {lam | |(lam 0).re - (-(1 / 100 : ℝ))| ≤ 1 / 200 ∧
         |(lam 0).im - 20 * Real.pi| ≤ 1 / 200 ∧
         |(lam 1).re - (-(1 / 100 : ℝ))| ≤ 1 / 200 ∧
         |(lam 1).im - 40 * Real.pi| ≤ 1 / 200}

private lemma K_box_subset_openLeftHalfPlane : K_box ⊆ openLeftHalfPlane 2 := by
  intro lam hlam
  rw [mem_openLeftHalfPlane_iff]
  intro j
  fin_cases j
  · change (lam 0).re < 0
    have h := (abs_le.1 hlam.1).2; linarith
  · change (lam 1).re < 0
    have h := (abs_le.1 hlam.2.2.1).2; linarith

private lemma K_box_volume_pos : 0 < volume K_box := by
  let K_open : Set (Fin 2 → ℂ) :=
    {lam | |(lam 0).re - (-(1 / 100 : ℝ))| < 1 / 200 ∧
           |(lam 0).im - 20 * Real.pi| < 1 / 200 ∧
           |(lam 1).re - (-(1 / 100 : ℝ))| < 1 / 200 ∧
           |(lam 1).im - 40 * Real.pi| < 1 / 200}
  have hopen : IsOpen K_open := by
    have hre : ∀ m : Fin 2, Continuous (fun lam : Fin 2 → ℂ ↦ (lam m).re) := fun m ↦
      Complex.continuous_re.comp (continuous_apply m)
    have him : ∀ m : Fin 2, Continuous (fun lam : Fin 2 → ℂ ↦ (lam m).im) := fun m ↦
      Complex.continuous_im.comp (continuous_apply m)
    exact (isOpen_Iio.preimage (continuous_abs.comp ((hre 0).sub continuous_const))).inter
      ((isOpen_Iio.preimage (continuous_abs.comp ((him 0).sub continuous_const))).inter
      ((isOpen_Iio.preimage (continuous_abs.comp ((hre 1).sub continuous_const))).inter
      (isOpen_Iio.preimage (continuous_abs.comp ((him 1).sub continuous_const)))))
  have hne : K_open.Nonempty := ⟨lam0, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lam0]⟩
  have hsub : K_open ⊆ K_box := fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)

private lemma norm_lam_sub_lamRef_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) (m : Fin 2) :
    ‖lam m - lamRef m‖ ≤ 1 / 50 := by
  have hre : |(lam m - lamRef m).re| ≤ 3 / 200 := by
    fin_cases m
    · have h := abs_le.1 hlam.1
      have href : (lamRef 0).re = 0 := by simp [lamRef]
      change |(lam 0).re - (lamRef 0).re| ≤ 3 / 200
      rw [href, sub_zero, abs_le]
      constructor <;> linarith
    · have h := abs_le.1 hlam.2.2.1
      have href : (lamRef 1).re = 0 := by simp [lamRef]
      change |(lam 1).re - (lamRef 1).re| ≤ 3 / 200
      rw [href, sub_zero, abs_le]
      constructor <;> linarith
  have him : |(lam m - lamRef m).im| ≤ 1 / 200 := by
    fin_cases m
    · simpa [lamRef] using hlam.2.1
    · simpa [lamRef] using hlam.2.2.2
  have hsq : ‖lam m - lamRef m‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (lam m - lamRef m).re ^ 2 ≤ (3 / 200 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (lam m - lamRef m).im ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith
  nlinarith [norm_nonneg (lam m - lamRef m)]

private lemma norm_exp_sub_lamRef_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) (m : Fin 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Complex.exp (-lam m * (s : ℂ)) - Complex.exp (-lamRef m * (s : ℂ))‖ ≤ 1 / 25 := by
  have hfac : Complex.exp (-lam m * (s : ℂ)) - Complex.exp (-lamRef m * (s : ℂ)) =
      Complex.exp (-lamRef m * (s : ℂ)) *
        (Complex.exp (-(lam m - lamRef m) * (s : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    ring_nf
  have href_norm : ‖Complex.exp (-lamRef m * (s : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-lamRef m * (s : ℂ)).re = 0 := by
      fin_cases m <;> simp [lamRef]
    rw [hre, Real.exp_zero]
  have harg_le : ‖-(lam m - lamRef m) * (s : ℂ)‖ ≤ 1 / 50 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc ‖lam m - lamRef m‖ * s ≤ ‖lam m - lamRef m‖ * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
      _ = ‖lam m - lamRef m‖ := mul_one _
      _ ≤ 1 / 50 := norm_lam_sub_lamRef_le hlam m
  have hexp_le := Complex.norm_exp_sub_one_le (le_trans harg_le (by norm_num))
  rw [hfac, norm_mul, href_norm, one_mul]
  linarith

end EigenvalueBox

section PeanoCurve

private noncomputable def binTerm (b : ℕ → Bool) (n : ℕ) : ℝ :=
  (if b n then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (n + 1)

private noncomputable def binMap (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, binTerm b n

private lemma half_pow_succ_eq (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) = (1 : ℝ) / 2 / 2 ^ n := by
  rw [one_div, div_eq_mul_inv, pow_succ', inv_pow]

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  (hasSum_geometric_two' (1 : ℝ)).summable.congr fun n ↦ (half_pow_succ_eq n).symm

private lemma tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 : ℝ) / 2 / 2 ^ n from
    funext half_pow_succ_eq]
  exact (hasSum_geometric_two' (1 : ℝ)).tsum_eq

private lemma binTerm_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ binTerm b n := by
  dsimp [binTerm]
  split_ifs <;> positivity

private lemma binTerm_le (b : ℕ → Bool) (n : ℕ) : binTerm b n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  dsimp [binTerm]
  split_ifs <;> simp

private lemma summable_binTerm (b : ℕ → Bool) : Summable (binTerm b) :=
  Summable.of_nonneg_of_le (binTerm_nonneg b) (binTerm_le b) summable_half_pow_succ

private lemma binMap_mem_Icc (b : ℕ → Bool) : binMap b ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (binTerm_nonneg b), ?_⟩
  calc binMap b ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
        (summable_binTerm b).tsum_le_tsum (binTerm_le b) summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

private lemma continuous_binMap : Continuous binMap := by
  refine continuous_tsum (u := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) ?_ summable_half_pow_succ ?_
  · intro n
    have hb : Continuous (fun b : ℕ → Bool ↦ if b n then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun c : Bool ↦ if c then (1 : ℝ) else 0)).comp
        (continuous_apply n)
    exact hb.mul continuous_const
  · intro n b
    rw [Real.norm_eq_abs, abs_of_nonneg (binTerm_nonneg b n)]
    exact binTerm_le b n

private noncomputable def greedyStep (r : ℝ) : Bool × ℝ :=
  if 1 / 2 ≤ r then (true, 2 * r - 1) else (false, 2 * r)

private noncomputable def greedyRem (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => (greedyStep (greedyRem y n)).2

private noncomputable def greedySeq (y : ℝ) (n : ℕ) : Bool :=
  (greedyStep (greedyRem y n)).1

private lemma greedyRem_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    greedyRem y n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    dsimp [greedyRem, greedyStep]
    split_ifs with h <;> constructor <;> linarith [ih.1, ih.2]

private lemma greedyRem_decomp (y : ℝ) (N : ℕ) :
    y = (∑ n ∈ Finset.range N, binTerm (greedySeq y) n) +
      greedyRem y N * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp [greedyRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : greedyRem y N * (1 / 2 : ℝ) ^ N =
        binTerm (greedySeq y) N + greedyRem y (N + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
      by_cases h : 1 / 2 ≤ greedyRem y N
      · have hs : greedySeq y N = true := by simp only [greedySeq, greedyStep, h, ↓reduceIte]
        have hr : greedyRem y (N + 1) = 2 * greedyRem y N - 1 := by
          simp only [greedyRem, greedyStep, h, ↓reduceIte]
        simp only [binTerm, hs, hr, ↓reduceIte, one_mul, pow_succ']; ring
      · have hs : greedySeq y N = false := by simp only [greedySeq, greedyStep, h, ↓reduceIte]
        have hr : greedyRem y (N + 1) = 2 * greedyRem y N := by
          simp only [greedyRem, greedyStep, h, ↓reduceIte]
        simp only [binTerm, hs, hr, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, pow_succ']
        ring
    linarith [ih, hstep]

private lemma binMap_surjective_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ b : ℕ → Bool, binMap b = y := by
  refine ⟨greedySeq y, ?_⟩
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, binTerm (greedySeq y) n)
      atTop (𝓝 (binMap (greedySeq y))) :=
    (summable_binTerm (greedySeq y)).hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ ↦ y - greedyRem y N * (1 / 2 : ℝ) ^ N) atTop (𝓝 y) := by
    have hpow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hrem : Tendsto (fun N : ℕ ↦ greedyRem y N * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N ↦ mul_nonneg (greedyRem_mem_Icc hy N).1 (by positivity))
        (fun N ↦ ?_) hpow
      calc greedyRem y N * (1 / 2 : ℝ) ^ N ≤ 1 * (1 / 2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (greedyRem_mem_Icc hy N).2 (by positivity)
        _ = (1 / 2 : ℝ) ^ N := one_mul _
    simpa using tendsto_const_nhds.sub hrem
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, binTerm (greedySeq y) n) =
      fun N : ℕ ↦ y - greedyRem y N * (1 / 2 : ℝ) ^ N := by
    ext N
    linarith [greedyRem_decomp y N]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

private noncomputable def cantorProdEquiv : cantorSet ≃ₜ (ℕ → ℕ → Bool) :=
  cantorSetHomeomorphNatToBool.trans cantorSpaceHomeomorphNatToCantorSpace

private noncomputable def cantorToBoxCoords (x : cantorSet) (r : Fin 4) : ℝ :=
  binMap (cantorProdEquiv x r.1)

private lemma continuous_cantorToBoxCoords (r : Fin 4) :
    Continuous (fun x : cantorSet ↦ cantorToBoxCoords x r) :=
  continuous_binMap.comp ((continuous_apply r.1).comp cantorProdEquiv.continuous)

private lemma cantorToBoxCoords_mem_Icc (x : cantorSet) (r : Fin 4) :
    cantorToBoxCoords x r ∈ Icc (0 : ℝ) 1 :=
  binMap_mem_Icc _

private lemma cantorToBoxCoords_surjective {u : Fin 4 → ℝ} (hu : ∀ r : Fin 4, u r ∈ Icc (0 : ℝ) 1) :
    ∃ x : cantorSet, ∀ r : Fin 4, cantorToBoxCoords x r = u r := by
  choose s hs using fun r : Fin 4 ↦ binMap_surjective_Icc (hu r)
  let S : ℕ → ℕ → Bool := fun k ↦ if hk : k < 4 then s ⟨k, hk⟩ else fun _ ↦ false
  refine ⟨cantorProdEquiv.symm S, fun r ↦ ?_⟩
  have hr : cantorProdEquiv (cantorProdEquiv.symm S) r.1 = s r := by
    rw [cantorProdEquiv.apply_symm_apply]
    simp [S, r.2]
  dsimp [cantorToBoxCoords]
  rw [hr, hs r]

private noncomputable def coordCenter (r : Fin 4) : ℝ :=
  match r with
  | 0 => -(1 / 100 : ℝ)
  | 1 => 20 * Real.pi
  | 2 => -(1 / 100 : ℝ)
  | 3 => 40 * Real.pi

private noncomputable def coordLow (r : Fin 4) : ℝ := coordCenter r - 1 / 200

private noncomputable def coordHigh (r : Fin 4) : ℝ := coordCenter r + 1 / 200

private lemma coordLow_le_coordHigh (r : Fin 4) : coordLow r ≤ coordHigh r := by
  dsimp [coordLow, coordHigh]
  linarith

private lemma exists_peano_coord (r : Fin 4) :
    ∃ g : C(ℝ, ℝ), (∀ u : ℝ, g u ∈ Icc (coordLow r) (coordHigh r)) ∧
      ∀ x : cantorSet, g x.1 = coordLow r + (1 / 100 : ℝ) * cantorToBoxCoords x r := by
  let f : C(cantorSet, ℝ) :=
    ⟨fun x ↦ coordLow r + (1 / 100 : ℝ) * cantorToBoxCoords x r,
      continuous_const.add (continuous_const.mul (continuous_cantorToBoxCoords r))⟩
  have hf_mem : ∀ x : cantorSet, f x ∈ Icc (coordLow r) (coordHigh r) := fun x ↦ by
    have hx := cantorToBoxCoords_mem_Icc x r
    change coordLow r + (1 / 100 : ℝ) * cantorToBoxCoords x r ∈ Icc (coordLow r) (coordHigh r)
    dsimp only [coordLow, coordHigh]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨g, hg_mem, hg_res⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed f hf_mem
    (Set.nonempty_Icc.2 (coordLow_le_coordHigh r)) isClosed_cantorSet
  refine ⟨g, hg_mem, fun x ↦ ?_⟩
  have h1 := congrFun (congrArg DFunLike.coe hg_res) x
  simpa [f] using h1

private noncomputable def peanoCoord (r : Fin 4) : C(ℝ, ℝ) :=
  (exists_peano_coord r).choose

private lemma peanoCoord_mem_Icc (r : Fin 4) (u : ℝ) :
    peanoCoord r u ∈ Icc (coordLow r) (coordHigh r) :=
  (exists_peano_coord r).choose_spec.1 u

private lemma peanoCoord_eq_on_cantor (r : Fin 4) (x : cantorSet) :
    peanoCoord r x.1 = coordLow r + (1 / 100 : ℝ) * cantorToBoxCoords x r :=
  (exists_peano_coord r).choose_spec.2 x

private noncomputable def gammaPeano (u : ℝ) (m : Fin 2) : ℂ :=
  match m with
  | 0 => ⟨peanoCoord 0 u, peanoCoord 1 u⟩
  | 1 => ⟨peanoCoord 2 u, peanoCoord 3 u⟩

private lemma continuous_gammaPeano : Continuous gammaPeano := by
  refine continuous_pi fun m ↦ ?_
  fin_cases m
  · exact (Complex.continuous_ofReal.comp (peanoCoord 0).continuous).add
      ((Complex.continuous_ofReal.comp (peanoCoord 1).continuous).mul
        (continuous_const (y := Complex.I)))
      |>.congr fun u ↦ by apply Complex.ext <;> simp [gammaPeano]
  · exact (Complex.continuous_ofReal.comp (peanoCoord 2).continuous).add
      ((Complex.continuous_ofReal.comp (peanoCoord 3).continuous).mul
        (continuous_const (y := Complex.I)))
      |>.congr fun u ↦ by apply Complex.ext <;> simp [gammaPeano]

private lemma gammaPeano_mem_K_box (u : ℝ) : gammaPeano u ∈ K_box := by
  have h0 := peanoCoord_mem_Icc 0 u
  have h1 := peanoCoord_mem_Icc 1 u
  have h2 := peanoCoord_mem_Icc 2 u
  have h3 := peanoCoord_mem_Icc 3 u
  simp only [coordLow, coordHigh, coordCenter, mem_Icc] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |(gammaPeano u 0).re - (-(1 / 100 : ℝ))| ≤ 1 / 200
    simp only [gammaPeano]; rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  · change |(gammaPeano u 0).im - 20 * Real.pi| ≤ 1 / 200
    simp only [gammaPeano]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · change |(gammaPeano u 1).re - (-(1 / 100 : ℝ))| ≤ 1 / 200
    simp only [gammaPeano]; rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  · change |(gammaPeano u 1).im - 40 * Real.pi| ≤ 1 / 200
    simp only [gammaPeano]; rw [abs_le]; constructor <;> linarith [h3.1, h3.2]

private lemma K_box_subset_gammaPeano_image : K_box ⊆ gammaPeano '' Icc (0 : ℝ) 1 := by
  intro lam hlam
  let coords : Fin 4 → ℝ := fun r ↦
    match r with
    | 0 => (lam 0).re
    | 1 => (lam 0).im
    | 2 => (lam 1).re
    | 3 => (lam 1).im
  let u : Fin 4 → ℝ := fun r ↦ 100 * (coords r - coordLow r)
  have hu : ∀ r : Fin 4, u r ∈ Icc (0 : ℝ) 1 := fun r ↦ by
    fin_cases r
    · have h := abs_le.1 hlam.1
      dsimp [u, coords, coordLow, coordCenter]; constructor <;> linarith
    · have h := abs_le.1 hlam.2.1
      dsimp [u, coords, coordLow, coordCenter]; constructor <;> linarith
    · have h := abs_le.1 hlam.2.2.1
      dsimp [u, coords, coordLow, coordCenter]; constructor <;> linarith
    · have h := abs_le.1 hlam.2.2.2
      dsimp [u, coords, coordLow, coordCenter]; constructor <;> linarith
  obtain ⟨x, hx⟩ := cantorToBoxCoords_surjective hu
  refine ⟨x.1, cantorSet_subset_unitInterval x.2, ?_⟩
  ext m
  fin_cases m
  · apply Complex.ext
    · simp [gammaPeano, peanoCoord_eq_on_cantor 0 x, hx 0, u, coords]
    · simp [gammaPeano, peanoCoord_eq_on_cantor 1 x, hx 1, u, coords]
  · apply Complex.ext
    · simp [gammaPeano, peanoCoord_eq_on_cantor 2 x, hx 2, u, coords]
    · simp [gammaPeano, peanoCoord_eq_on_cantor 3 x, hx 3, u, coords]

end PeanoCurve

section NeumannWeights

private noncomputable def phiMode (j : Fin 4) (s : ℝ) : ℝ :=
  match j with
  | 0 => 2 * Real.cos (20 * Real.pi * s)
  | 1 => -2 * Real.sin (20 * Real.pi * s)
  | 2 => 2 * Real.cos (40 * Real.pi * s)
  | 3 => -2 * Real.sin (40 * Real.pi * s)

private lemma phiMode_contDiff (j : Fin 4) : ContDiff ℝ 1 (phiMode j) := by
  fin_cases j
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma abs_phiMode_le (j : Fin 4) (s : ℝ) : |phiMode j s| ≤ 2 := by
  fin_cases j <;> simp only [phiMode, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  · exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  · exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  · exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)

private noncomputable def rVec (lam : Fin 2 → ℂ) (i : Fin 4) (s : ℝ) : ℝ :=
  match i with
  | 0 => (Complex.exp (-lam 0 * (s : ℂ))).re
  | 1 => (Complex.exp (-lam 0 * (s : ℂ))).im
  | 2 => (Complex.exp (-lam 1 * (s : ℂ))).re
  | 3 => (Complex.exp (-lam 1 * (s : ℂ))).im

private lemma continuous_rVec (i : Fin 4) :
    Continuous (fun q : (Fin 2 → ℂ) × ℝ ↦ rVec q.1 i q.2) := by
  fin_cases i
  · exact Complex.continuous_re.comp (Complex.continuous_exp.comp
      (((continuous_apply 0).comp continuous_fst).neg.mul
        (Complex.continuous_ofReal.comp continuous_snd)))
  · exact Complex.continuous_im.comp (Complex.continuous_exp.comp
      (((continuous_apply 0).comp continuous_fst).neg.mul
        (Complex.continuous_ofReal.comp continuous_snd)))
  · exact Complex.continuous_re.comp (Complex.continuous_exp.comp
      (((continuous_apply 1).comp continuous_fst).neg.mul
        (Complex.continuous_ofReal.comp continuous_snd)))
  · exact Complex.continuous_im.comp (Complex.continuous_exp.comp
      (((continuous_apply 1).comp continuous_fst).neg.mul
        (Complex.continuous_ofReal.comp continuous_snd)))

private lemma rVec_lamRef (i : Fin 4) (s : ℝ) : rVec lamRef i s = phiMode i s / 2 := by
  have h0 : Complex.exp (-lamRef 0 * (s : ℂ)) =
      ((Real.cos (20 * Real.pi * s) : ℝ) : ℂ) -
        ((Real.sin (20 * Real.pi * s) : ℝ) : ℂ) * Complex.I := by
    have heq : -lamRef 0 * (s : ℂ) = (-(20 * Real.pi * s) : ℝ) * Complex.I := by
      simp [lamRef]; ring
    rw [heq, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have h1 : Complex.exp (-lamRef 1 * (s : ℂ)) =
      ((Real.cos (40 * Real.pi * s) : ℝ) : ℂ) -
        ((Real.sin (40 * Real.pi * s) : ℝ) : ℂ) * Complex.I := by
    have heq : -lamRef 1 * (s : ℂ) = (-(40 * Real.pi * s) : ℝ) * Complex.I := by
      simp [lamRef]; ring
    rw [heq, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  fin_cases i <;> dsimp [rVec, phiMode]
  · rw [h0]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [h0]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [h1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [h1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private lemma abs_rVec_sub_lamRef_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) (i : Fin 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |rVec lam i s - rVec lamRef i s| ≤ 1 / 25 := by
  fin_cases i <;> dsimp [rVec]
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_exp_sub_lamRef_le hlam 0 hs)
  · rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (norm_exp_sub_lamRef_le hlam 0 hs)
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_exp_sub_lamRef_le hlam 1 hs)
  · rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (norm_exp_sub_lamRef_le hlam 1 hs)

private lemma integral_cos_two_mul_nat_pi (k : ℕ) (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * s) = 0 := by
  have hc : (2 * (k : ℝ) * Real.pi) ≠ 0 := by positivity
  have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := Real.cos) (2 * (k : ℝ) * Real.pi)
  simp only [mul_zero, mul_one] at hm
  rw [integral_cos, Real.sin_zero, sub_zero] at hm
  have hsin : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  rw [hsin] at hm
  exact (mul_eq_zero.1 hm).resolve_left hc

private lemma integral_sin_two_mul_nat_pi (k : ℕ) :
    ∫ s in (0 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * s) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : (2 * (k : ℝ) * Real.pi) ≠ 0 := by positivity
    have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := Real.sin) (2 * (k : ℝ) * Real.pi)
    simp only [mul_zero, mul_one] at hm
    rw [integral_sin, Real.cos_zero] at hm
    have hcos : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi, pow_mul]
      norm_num
    rw [hcos, sub_self] at hm
    exact (mul_eq_zero.1 hm).resolve_left hc

private lemma integral_cos_two_mul_int_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * s) = 0 := by
  rcases Int.natAbs_eq k with hpos | hneg
  · have hk0 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hk
    have h := integral_cos_two_mul_nat_pi k.natAbs hk0
    rwa [← Int.cast_natCast, ← hpos] at h
  · have hk_cast : (k : ℝ) = -(k.natAbs : ℝ) := by
      conv_lhs => rw [hneg]
      simp
    have heq : (fun s : ℝ ↦ Real.cos (2 * (k : ℝ) * Real.pi * s)) =
        fun s ↦ Real.cos (2 * (k.natAbs : ℝ) * Real.pi * s) := by
      ext s
      rw [hk_cast,
        show 2 * -(k.natAbs : ℝ) * Real.pi * s = -(2 * (k.natAbs : ℝ) * Real.pi * s) by ring,
        Real.cos_neg]
    rw [heq]
    exact integral_cos_two_mul_nat_pi k.natAbs (Int.natAbs_ne_zero.2 hk)

private lemma integral_sin_two_mul_int_pi (k : ℤ) :
    ∫ s in (0 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * s) = 0 := by
  rcases Int.natAbs_eq k with hpos | hneg
  · have h := integral_sin_two_mul_nat_pi k.natAbs
    rwa [← Int.cast_natCast, ← hpos] at h
  · have hk_cast : (k : ℝ) = -(k.natAbs : ℝ) := by
      conv_lhs => rw [hneg]
      simp
    have heq : (fun s : ℝ ↦ Real.sin (2 * (k : ℝ) * Real.pi * s)) =
        fun s ↦ -(Real.sin (2 * (k.natAbs : ℝ) * Real.pi * s)) := by
      ext s
      rw [hk_cast,
        show 2 * -(k.natAbs : ℝ) * Real.pi * s = -(2 * (k.natAbs : ℝ) * Real.pi * s) by ring,
        Real.sin_neg]
    rw [heq, intervalIntegral.integral_neg, integral_sin_two_mul_nat_pi k.natAbs, neg_zero]

private lemma integral_cos_mul_cos_two_mul_pi (a b : ℕ) (_ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ s in (0 : ℝ)..1,
        Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.cos (2 * (b : ℝ) * Real.pi * s) =
      if a = b then 1 / 2 else 0 := by
  have heq : (fun s : ℝ ↦
      Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.cos (2 * (b : ℝ) * Real.pi * s)) =
      fun s ↦ (Real.cos (2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s) +
        Real.cos (2 * ((a + b : ℕ) : ℝ) * Real.pi * s)) / 2 := by
    ext s
    have h := Real.two_mul_cos_mul_cos (2 * (a : ℝ) * Real.pi * s) (2 * (b : ℝ) * Real.pi * s)
    rw [show 2 * (a : ℝ) * Real.pi * s - 2 * (b : ℝ) * Real.pi * s =
        2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s by push_cast; ring,
      show 2 * (a : ℝ) * Real.pi * s + 2 * (b : ℝ) * Real.pi * s =
        2 * ((a + b : ℕ) : ℝ) * Real.pi * s by push_cast; ring] at h
    linarith
  have hi1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos (2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos (2 * ((a + b : ℕ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    integral_cos_two_mul_nat_pi (a + b) (by omega), add_zero]
  by_cases hab : a = b
  · subst hab; simp [sub_self]
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
    rw [integral_cos_two_mul_int_pi ((a : ℤ) - (b : ℤ)) hne]
    simp [hab]

private lemma integral_sin_mul_sin_two_mul_pi (a b : ℕ) (_ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ s in (0 : ℝ)..1,
        Real.sin (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (b : ℝ) * Real.pi * s) =
      if a = b then 1 / 2 else 0 := by
  have heq : (fun s : ℝ ↦
      Real.sin (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (b : ℝ) * Real.pi * s)) =
      fun s ↦ (Real.cos (2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s) -
        Real.cos (2 * ((a + b : ℕ) : ℝ) * Real.pi * s)) / 2 := by
    ext s
    have h := Real.two_mul_sin_mul_sin (2 * (a : ℝ) * Real.pi * s) (2 * (b : ℝ) * Real.pi * s)
    rw [show 2 * (a : ℝ) * Real.pi * s - 2 * (b : ℝ) * Real.pi * s =
        2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s by push_cast; ring,
      show 2 * (a : ℝ) * Real.pi * s + 2 * (b : ℝ) * Real.pi * s =
        2 * ((a + b : ℕ) : ℝ) * Real.pi * s by push_cast; ring] at h
    linarith
  have hi1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos (2 * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos (2 * ((a + b : ℕ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_two_mul_nat_pi (a + b) (by omega), sub_zero]
  by_cases hab : a = b
  · subst hab; simp [sub_self]
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
    rw [integral_cos_two_mul_int_pi ((a : ℤ) - (b : ℤ)) hne]
    simp [hab]

private lemma integral_cos_mul_sin_two_mul_pi (a b : ℕ) :
    ∫ s in (0 : ℝ)..1,
      Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (b : ℝ) * Real.pi * s) = 0 := by
  have heq : (fun s : ℝ ↦
      Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (b : ℝ) * Real.pi * s)) =
      fun s ↦ (Real.sin (2 * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.pi * s) +
        Real.sin (2 * (((b : ℤ) + (a : ℤ) : ℤ) : ℝ) * Real.pi * s)) / 2 := by
    ext s
    have h := Real.two_mul_sin_mul_cos (2 * (b : ℝ) * Real.pi * s) (2 * (a : ℝ) * Real.pi * s)
    rw [show 2 * (b : ℝ) * Real.pi * s - 2 * (a : ℝ) * Real.pi * s =
        2 * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.pi * s by push_cast; ring,
      show 2 * (b : ℝ) * Real.pi * s + 2 * (a : ℝ) * Real.pi * s =
        2 * (((b : ℤ) + (a : ℤ) : ℤ) : ℝ) * Real.pi * s by push_cast; ring] at h
    linarith
  have hi1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.sin (2 * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.sin (2 * (((b : ℤ) + (a : ℤ) : ℤ) : ℝ) * Real.pi * s)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    integral_sin_two_mul_int_pi ((b : ℤ) - (a : ℤ)),
    integral_sin_two_mul_int_pi ((b : ℤ) + (a : ℤ))]
  simp

private lemma twenty_pi_eq (s : ℝ) : 2 * ((10 : ℕ) : ℝ) * Real.pi * s = 20 * Real.pi * s := by
  push_cast; ring

private lemma forty_pi_eq (s : ℝ) : 2 * ((20 : ℕ) : ℝ) * Real.pi * s = 40 * Real.pi * s := by
  push_cast; ring

private noncomputable def bVec (lam : Fin 2 → ℂ) : V4 :=
  fun i ↦ ∫ s in (0 : ℝ)..1, rVec lam i s

private lemma continuous_bVec : Continuous bVec :=
  continuous_pi fun i ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_rVec i) 0 1

private lemma bVec_lamRef : bVec lamRef = 0 := by
  ext i
  simp only [bVec, rVec_lamRef, Pi.zero_apply]
  fin_cases i
  · change ∫ s in (0 : ℝ)..1, phiMode 0 s / 2 = 0
    rw [show (fun s : ℝ ↦ phiMode 0 s / 2) = fun s ↦ Real.cos (2 * (10 : ℕ) * Real.pi * s) from
      funext fun s ↦ by simp only [phiMode]; rw [twenty_pi_eq]; ring]
    exact integral_cos_two_mul_nat_pi 10 (by norm_num)
  · change ∫ s in (0 : ℝ)..1, phiMode 1 s / 2 = 0
    rw [show (fun s : ℝ ↦ phiMode 1 s / 2) =
        fun s ↦ -(Real.sin (2 * (10 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by simp only [phiMode]; rw [twenty_pi_eq]; ring,
      intervalIntegral.integral_neg, integral_sin_two_mul_nat_pi 10, neg_zero]
  · change ∫ s in (0 : ℝ)..1, phiMode 2 s / 2 = 0
    rw [show (fun s : ℝ ↦ phiMode 2 s / 2) = fun s ↦ Real.cos (2 * (20 : ℕ) * Real.pi * s) from
      funext fun s ↦ by simp only [phiMode]; rw [forty_pi_eq]; ring]
    exact integral_cos_two_mul_nat_pi 20 (by norm_num)
  · change ∫ s in (0 : ℝ)..1, phiMode 3 s / 2 = 0
    rw [show (fun s : ℝ ↦ phiMode 3 s / 2) =
        fun s ↦ -(Real.sin (2 * (20 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by simp only [phiMode]; rw [forty_pi_eq]; ring,
      intervalIntegral.integral_neg, integral_sin_two_mul_nat_pi 20, neg_zero]

private noncomputable def mMat (lam : Fin 2 → ℂ) (i j : Fin 4) : ℝ :=
  ∫ s in (0 : ℝ)..1, rVec lam i s * phiMode j s

private lemma continuous_mMat (i j : Fin 4) : Continuous (fun lam ↦ mMat lam i j) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (continuous_rVec i).mul ((phiMode_contDiff j).continuous.comp continuous_snd)

private lemma mMat_lamRef_cos_row {a : ℕ} (ha : a ≠ 0) (j : Fin 4) :
    ∫ s in (0 : ℝ)..1, Real.cos (2 * (a : ℝ) * Real.pi * s) * phiMode j s =
      match j with
      | 0 => if a = 10 then 1 else 0
      | 1 => 0
      | 2 => if a = 20 then 1 else 0
      | 3 => 0 := by
  fin_cases j <;> simp only [phiMode]
  · rw [show (fun s : ℝ ↦ Real.cos (2 * (a : ℝ) * Real.pi * s) *
        (2 * Real.cos (20 * Real.pi * s))) = fun s ↦
        2 * (Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.cos (2 * (10 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [twenty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_mul_pi a 10 ha (by norm_num)]
    split_ifs <;> norm_num
  · rw [show (fun s : ℝ ↦ Real.cos (2 * (a : ℝ) * Real.pi * s) *
        (-2 * Real.sin (20 * Real.pi * s))) = fun s ↦
        -2 * (Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (10 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [twenty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_two_mul_pi a 10, mul_zero]
  · rw [show (fun s : ℝ ↦ Real.cos (2 * (a : ℝ) * Real.pi * s) *
        (2 * Real.cos (40 * Real.pi * s))) = fun s ↦
        2 * (Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.cos (2 * (20 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [forty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_mul_pi a 20 ha (by norm_num)]
    split_ifs <;> norm_num
  · rw [show (fun s : ℝ ↦ Real.cos (2 * (a : ℝ) * Real.pi * s) *
        (-2 * Real.sin (40 * Real.pi * s))) = fun s ↦
        -2 * (Real.cos (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (20 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [forty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_two_mul_pi a 20, mul_zero]

private lemma mMat_lamRef_sin_row {a : ℕ} (ha : a ≠ 0) (j : Fin 4) :
    ∫ s in (0 : ℝ)..1, (-Real.sin (2 * (a : ℝ) * Real.pi * s)) * phiMode j s =
      match j with
      | 0 => 0
      | 1 => if a = 10 then 1 else 0
      | 2 => 0
      | 3 => if a = 20 then 1 else 0 := by
  fin_cases j <;> simp only [phiMode]
  · rw [show (fun s : ℝ ↦ -Real.sin (2 * (a : ℝ) * Real.pi * s) *
        (2 * Real.cos (20 * Real.pi * s))) = fun s ↦
        -2 * (Real.cos (2 * (10 : ℕ) * Real.pi * s) * Real.sin (2 * (a : ℝ) * Real.pi * s)) from
      funext fun s ↦ by rw [twenty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_two_mul_pi 10 a, mul_zero]
  · rw [show (fun s : ℝ ↦ -Real.sin (2 * (a : ℝ) * Real.pi * s) *
        (-2 * Real.sin (20 * Real.pi * s))) = fun s ↦
        2 * (Real.sin (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (10 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [twenty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_sin_mul_sin_two_mul_pi a 10 ha (by norm_num)]
    split_ifs <;> norm_num
  · rw [show (fun s : ℝ ↦ -Real.sin (2 * (a : ℝ) * Real.pi * s) *
        (2 * Real.cos (40 * Real.pi * s))) = fun s ↦
        -2 * (Real.cos (2 * (20 : ℕ) * Real.pi * s) * Real.sin (2 * (a : ℝ) * Real.pi * s)) from
      funext fun s ↦ by rw [forty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_two_mul_pi 20 a, mul_zero]
  · rw [show (fun s : ℝ ↦ -Real.sin (2 * (a : ℝ) * Real.pi * s) *
        (-2 * Real.sin (40 * Real.pi * s))) = fun s ↦
        2 * (Real.sin (2 * (a : ℝ) * Real.pi * s) * Real.sin (2 * (20 : ℕ) * Real.pi * s)) from
      funext fun s ↦ by rw [forty_pi_eq]; ring, intervalIntegral.integral_const_mul,
      integral_sin_mul_sin_two_mul_pi a 20 ha (by norm_num)]
    split_ifs <;> norm_num

private lemma mMat_lamRef (i j : Fin 4) : mMat lamRef i j = if i = j then 1 else 0 := by
  fin_cases i
  · change ∫ s in (0 : ℝ)..1, rVec lamRef 0 s * phiMode j s = if (0 : Fin 4) = j then 1 else 0
    have h := mMat_lamRef_cos_row (a := 10) (by norm_num) j
    rw [show (fun s : ℝ ↦ rVec lamRef 0 s * phiMode j s) =
        fun s ↦ Real.cos (2 * (10 : ℕ) * Real.pi * s) * phiMode j s from
      funext fun s ↦ by rw [rVec_lamRef]; simp only [phiMode]; rw [twenty_pi_eq]; ring, h]
    fin_cases j <;> simp
  · change ∫ s in (0 : ℝ)..1, rVec lamRef 1 s * phiMode j s = if (1 : Fin 4) = j then 1 else 0
    have h := mMat_lamRef_sin_row (a := 10) (by norm_num) j
    rw [show (fun s : ℝ ↦ rVec lamRef 1 s * phiMode j s) =
        fun s ↦ (-Real.sin (2 * (10 : ℕ) * Real.pi * s)) * phiMode j s from
      funext fun s ↦ by rw [rVec_lamRef]; simp only [phiMode]; rw [twenty_pi_eq]; ring, h]
    fin_cases j <;> simp
  · change ∫ s in (0 : ℝ)..1, rVec lamRef 2 s * phiMode j s = if (2 : Fin 4) = j then 1 else 0
    have h := mMat_lamRef_cos_row (a := 20) (by norm_num) j
    rw [show (fun s : ℝ ↦ rVec lamRef 2 s * phiMode j s) =
        fun s ↦ Real.cos (2 * (20 : ℕ) * Real.pi * s) * phiMode j s from
      funext fun s ↦ by rw [rVec_lamRef]; simp only [phiMode]; rw [forty_pi_eq]; ring, h]
    fin_cases j <;> simp
  · change ∫ s in (0 : ℝ)..1, rVec lamRef 3 s * phiMode j s = if (3 : Fin 4) = j then 1 else 0
    have h := mMat_lamRef_sin_row (a := 20) (by norm_num) j
    rw [show (fun s : ℝ ↦ rVec lamRef 3 s * phiMode j s) =
        fun s ↦ (-Real.sin (2 * (20 : ℕ) * Real.pi * s)) * phiMode j s from
      funext fun s ↦ by rw [rVec_lamRef]; simp only [phiMode]; rw [forty_pi_eq]; ring, h]
    fin_cases j <;> simp

private lemma norm_bVec_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) : ‖bVec lam‖ ≤ 1 / 25 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
  have hb0 : bVec lamRef i = 0 := by rw [bVec_lamRef]; rfl
  have hdiff : bVec lam i = ∫ s in (0 : ℝ)..1, (rVec lam i s - rVec lamRef i s) := by
    have hsub : bVec lam i - bVec lamRef i =
        ∫ s in (0 : ℝ)..1, (rVec lam i s - rVec lamRef i s) := by
      rw [bVec, bVec, ← intervalIntegral.integral_sub]
      · exact ((continuous_rVec i).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · exact ((continuous_rVec i).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [← hsub, hb0, sub_zero]
  rw [Real.norm_eq_abs, hdiff]
  calc |∫ s in (0 : ℝ)..1, (rVec lam i s - rVec lamRef i s)|
      ≤ ∫ s in (0 : ℝ)..1, |rVec lam i s - rVec lamRef i s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 / 25 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
        · exact (((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).sub
            ((continuous_rVec i).comp
              (continuous_const.prodMk continuous_id))).abs.intervalIntegrable 0 1
        · intro s hs; exact abs_rVec_sub_lamRef_le hlam i hs
    _ = 1 / 25 := by simp

private lemma abs_mMat_sub_delta_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) (i j : Fin 4) :
    |(if i = j then (1 : ℝ) else 0) - mMat lam i j| ≤ 2 / 25 := by
  rw [← mMat_lamRef i j]
  have hint1 : IntervalIntegrable (fun s ↦ rVec lamRef i s * phiMode j s) volume 0 1 :=
    (((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).mul
      (phiMode_contDiff j).continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s ↦ rVec lam i s * phiMode j s) volume 0 1 :=
    (((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).mul
      (phiMode_contDiff j).continuous).intervalIntegrable 0 1
  have hsub : mMat lamRef i j - mMat lam i j =
      ∫ s in (0 : ℝ)..1, (rVec lamRef i s - rVec lam i s) * phiMode j s := by
    rw [mMat, mMat, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsub]
  calc |∫ s in (0 : ℝ)..1, (rVec lamRef i s - rVec lam i s) * phiMode j s|
      ≤ ∫ s in (0 : ℝ)..1, |(rVec lamRef i s - rVec lam i s) * phiMode j s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (2 / 25 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
        · exact ((((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).sub
            ((continuous_rVec i).comp (continuous_const.prodMk continuous_id))).mul
            (phiMode_contDiff j).continuous).abs.intervalIntegrable 0 1
        · intro s hs
          rw [abs_mul, abs_sub_comm]
          calc |rVec lam i s - rVec lamRef i s| * |phiMode j s|
              ≤ (1 / 25 : ℝ) * 2 :=
                mul_le_mul (abs_rVec_sub_lamRef_le hlam i hs) (abs_phiMode_le j s)
                  (abs_nonneg _) (by norm_num)
            _ = 2 / 25 := by norm_num
    _ = 2 / 25 := by simp

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def rankOneCLM (i j : Fin 4) : V4 →L[ℝ] V4 :=
  ContinuousLinearMap.mk
    { toFun := fun v k ↦ if k = i then v j else 0
      map_add' := fun u v ↦ by ext k; dsimp; split_ifs <;> simp
      map_smul' := fun r v ↦ by ext k; dsimp; split_ifs <;> simp }
    (continuous_pi fun k ↦ by
      dsimp
      split_ifs
      · exact continuous_apply j
      · exact continuous_const)

private lemma rankOneCLM_apply (i j : Fin 4) (v : V4) (k : Fin 4) :
    rankOneCLM i j v k = if k = i then v j else 0 := rfl

private noncomputable def mOp (lam : Fin 2 → ℂ) : V4 →L[ℝ] V4 :=
  ∑ i : Fin 4, ∑ j : Fin 4, mMat lam i j • rankOneCLM i j

private lemma mOp_apply (lam : Fin 2 → ℂ) (v : V4) (i : Fin 4) :
    mOp lam v i = ∑ j : Fin 4, mMat lam i j * v j := by
  simp [mOp, rankOneCLM_apply]

private lemma continuous_mOp : Continuous mOp := by
  refine continuous_finset_sum' _ fun i _ ↦ continuous_finset_sum' _ fun j _ ↦ ?_
  exact (continuous_mMat i j).smul continuous_const

private lemma norm_one_sub_mOp_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) :
    ‖(1 : V4 →L[ℝ] V4) - mOp lam‖ ≤ 8 / 25 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg v))).2 fun i ↦ ?_
  have hsub : ((1 : V4 →L[ℝ] V4) - mOp lam) v i =
      ∑ j : Fin 4, ((if i = j then (1 : ℝ) else 0) - mMat lam i j) * v j := by
    simp [mOp_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [Real.norm_eq_abs, hsub]
  calc |∑ j : Fin 4, ((if i = j then (1 : ℝ) else 0) - mMat lam i j) * v j|
      ≤ ∑ j : Fin 4, |((if i = j then (1 : ℝ) else 0) - mMat lam i j) * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, (2 / 25 : ℝ) * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (abs_mMat_sub_delta_le hlam i j)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _) (by norm_num)
    _ = 8 / 25 * ‖v‖ := by simp; ring

private lemma isUnit_mOp {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) : IsUnit (mOp lam) := by
  rw [show mOp lam = 1 - (1 - mOp lam) from (sub_sub_cancel 1 _).symm]
  exact isUnit_one_sub_of_norm_lt_one
    (lt_of_le_of_lt (norm_one_sub_mOp_le hlam) (by norm_num))

private lemma norm_inverse_mOp_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) :
    ‖Ring.inverse (mOp lam)‖ ≤ 25 / 17 := by
  let E := (1 : V4 →L[ℝ] V4) - mOp lam
  have hE : ‖E‖ < 1 := lt_of_le_of_lt (norm_one_sub_mOp_le hlam) (by norm_num)
  rw [show mOp lam = 1 - E from (sub_sub_cancel 1 _).symm, ← geom_series_eq_inverse E hE]
  have hbound := tsum_geometric_le_of_norm_lt_one E hE
  have h1 : ‖(1 : V4 →L[ℝ] V4)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : (1 - ‖E‖)⁻¹ ≤ 25 / 17 := by
    have hE_le : ‖E‖ ≤ 8 / 25 := norm_one_sub_mOp_le hlam
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  linarith

private noncomputable def cVec (lam : Fin 2 → ℂ) : V4 :=
  -(Ring.inverse (mOp lam) (bVec lam))

private lemma continuousOn_cVec : ContinuousOn cVec K_box := by
  intro lam hlam
  have hinv_cont : ContinuousAt Ring.inverse (mOp lam) :=
    NormedRing.inverse_continuousAt (isUnit_mOp hlam).unit
  have h1 : ContinuousAt (fun z : Fin 2 → ℂ ↦ Ring.inverse (mOp z)) lam :=
    hinv_cont.comp continuous_mOp.continuousAt
  exact (h1.clm_apply continuous_bVec.continuousAt).neg.continuousWithinAt

private lemma norm_cVec_le {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) : ‖cVec lam‖ ≤ 1 / 17 := by
  dsimp [cVec]
  rw [norm_neg]
  calc ‖Ring.inverse (mOp lam) (bVec lam)‖
      ≤ ‖Ring.inverse (mOp lam)‖ * ‖bVec lam‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (25 / 17 : ℝ) * (1 / 25) :=
        mul_le_mul (norm_inverse_mOp_le hlam) (norm_bVec_le hlam) (norm_nonneg _) (by norm_num)
    _ = 1 / 17 := by norm_num

private noncomputable def weightFn (lam : Fin 2 → ℂ) (s : ℝ) : ℝ :=
  1 + ∑ j : Fin 4, cVec lam j * phiMode j s

private lemma weightFn_ge_half {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box) (s : ℝ) :
    1 / 2 ≤ weightFn lam s := by
  have hsum : |∑ j : Fin 4, cVec lam j * phiMode j s| ≤ 8 / 17 := by
    calc |∑ j : Fin 4, cVec lam j * phiMode j s|
        ≤ ∑ j : Fin 4, |cVec lam j * phiMode j s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 4, (1 / 17 : ℝ) * 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul
            (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (cVec lam) j)
              (norm_cVec_le hlam))
            (abs_phiMode_le j s) (abs_nonneg _) (by norm_num)
      _ = 8 / 17 := by simp; norm_num
  have hlo := (abs_le.1 hsum).1
  dsimp [weightFn]
  linarith

private lemma integral_rVec_mul_weightFn_eq_zero {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box)
    (i : Fin 4) :
    ∫ s in (0 : ℝ)..1, rVec lam i s * weightFn lam s = 0 := by
  have h1 : IntervalIntegrable (fun s ↦ rVec lam i s) volume 0 1 :=
    ((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have h2 : ∀ j : Fin 4, IntervalIntegrable (fun s ↦ cVec lam j * (rVec lam i s * phiMode j s))
      volume 0 1 := fun j ↦
    (continuous_const.mul (((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).mul
      (phiMode_contDiff j).continuous)).intervalIntegrable 0 1
  have hsum_int : IntervalIntegrable
      (fun s ↦ ∑ j : Fin 4, cVec lam j * (rVec lam i s * phiMode j s)) volume 0 1 :=
    (continuous_finset_sum' _ fun j _ ↦ continuous_const.mul
      (((continuous_rVec i).comp (continuous_const.prodMk continuous_id)).mul
        (phiMode_contDiff j).continuous)).intervalIntegrable 0 1
  have hexpand : (fun s : ℝ ↦ rVec lam i s * weightFn lam s) =
      fun s ↦ rVec lam i s + ∑ j : Fin 4, cVec lam j * (rVec lam i s * phiMode j s) := by
    ext s
    simp only [weightFn, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, intervalIntegral.integral_add h1 hsum_int,
    intervalIntegral.integral_finsetSum (fun j _ ↦ h2 j)]
  have hsum_eq : ∑ j : Fin 4, ∫ s in (0 : ℝ)..1, cVec lam j * (rVec lam i s * phiMode j s) =
      mOp lam (cVec lam) i := by
    rw [mOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm, mMat]
  rw [show ∫ s in (0 : ℝ)..1, rVec lam i s = bVec lam i from rfl, hsum_eq]
  have hcancel : mOp lam (cVec lam) = -bVec lam := by
    dsimp [cVec]
    rw [map_neg]
    congr 1
    obtain ⟨u, hu⟩ := isUnit_mOp hlam
    rw [← hu]
    rw [Ring.inverse_unit, ← mul_apply_eq_comp, Units.mul_inv]
    rfl
  rw [hcancel, Pi.neg_apply, add_neg_cancel]

private lemma integral_exp_mul_weightFn_eq_zero {lam : Fin 2 → ℂ} (hlam : lam ∈ K_box)
    (m : Fin 2) :
    ∫ s in (0 : ℝ)..1, Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ) = 0 := by
  have hw_cont : Continuous (weightFn lam) :=
    continuous_const.add (continuous_finset_sum' _ fun j _ ↦
      continuous_const.mul (phiMode_contDiff j).continuous)
  have hint : IntervalIntegrable (fun s : ℝ ↦
      Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ)) volume 0 1 :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hw_cont)).intervalIntegrable 0 1
  apply Complex.ext
  · change Complex.reCLM (∫ s in (0 : ℝ)..1,
        Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ)) = 0
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
    have hre : (fun s : ℝ ↦
        Complex.reCLM (Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ))) =
        fun s ↦ rVec lam (if m = 0 then 0 else 2) s * weightFn lam s := by
      ext s; fin_cases m <;> simp [rVec]
    rw [hre]; exact integral_rVec_mul_weightFn_eq_zero hlam _
  · change Complex.imCLM (∫ s in (0 : ℝ)..1,
        Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ)) = 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm hint]
    have him : (fun s : ℝ ↦
        Complex.imCLM (Complex.exp (-lam m * (s : ℂ)) * (weightFn lam s : ℂ))) =
        fun s ↦ rVec lam (if m = 0 then 1 else 3) s * weightFn lam s := by
      ext s; fin_cases m <;> simp [rVec]
    rw [him]; exact integral_rVec_mul_weightFn_eq_zero hlam _

end NeumannWeights

section OutputMapConstruction

private lemma continuous_cVec_gamma (j : Fin 4) :
    Continuous (fun u : ℝ ↦ cVec (gammaPeano u) j) :=
  (continuous_apply j).comp
    (continuousOn_cVec.comp_continuous continuous_gammaPeano gammaPeano_mem_K_box)

private noncomputable def ceCoeffInt (j : Fin 4) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, cVec (gammaPeano u) j

private lemma hasDerivAt_ceCoeffInt (j : Fin 4) (r : ℝ) :
    HasDerivAt (ceCoeffInt j) (cVec (gammaPeano r) j) r :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_cVec_gamma j).intervalIntegrable 0 r)
    ((continuous_cVec_gamma j).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_cVec_gamma j).continuousAt

private lemma contDiff_ceCoeffInt (j : Fin 4) : ContDiff ℝ 1 (ceCoeffInt j) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_ceCoeffInt j r).differentiableAt, ?_⟩
  rw [show deriv (ceCoeffInt j) = fun r ↦ cVec (gammaPeano r) j from
    funext fun r ↦ (hasDerivAt_ceCoeffInt j r).deriv]
  exact continuous_cVec_gamma j

private noncomputable def ceH0 (r s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, weightFn (gammaPeano u) s

private lemma ceH0_eq_sum (r s : ℝ) :
    ceH0 r s = r + ∑ j : Fin 4, ceCoeffInt j r * phiMode j s := by
  have hint : ∀ j : Fin 4,
      IntervalIntegrable (fun u ↦ cVec (gammaPeano u) j * phiMode j s) volume 0 r := fun j ↦
    ((continuous_cVec_gamma j).mul continuous_const).intervalIntegrable 0 r
  have hsum_int : IntervalIntegrable
      (fun u ↦ ∑ j : Fin 4, cVec (gammaPeano u) j * phiMode j s) volume 0 r :=
    (continuous_finset_sum' _ fun j _ ↦
      (continuous_cVec_gamma j).mul continuous_const).intervalIntegrable 0 r
  rw [ceH0]
  simp_rw [weightFn]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int,
    intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact intervalIntegral.integral_mul_const (phiMode j s) (fun u ↦ cVec (gammaPeano u) j)

private lemma ceH0_contDiff : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ceH0 p.1 p.2) := by
  have hEq : (fun p : ℝ × ℝ ↦ ceH0 p.1 p.2) =
      fun p ↦ p.1 + ∑ j : Fin 4, ceCoeffInt j p.1 * phiMode j p.2 :=
    funext fun p ↦ ceH0_eq_sum p.1 p.2
  rw [hEq]
  exact contDiff_fst.add (ContDiff.sum fun j _ ↦
    ((contDiff_ceCoeffInt j).comp contDiff_fst).mul ((phiMode_contDiff j).comp contDiff_snd))

private lemma hasDerivAt_ceH0 (r s : ℝ) :
    HasDerivAt (fun u ↦ ceH0 u s) (weightFn (gammaPeano r) s) r := by
  have hEq : (fun u ↦ ceH0 u s) = fun u ↦ u + ∑ j : Fin 4, ceCoeffInt j u * phiMode j s :=
    funext fun u ↦ ceH0_eq_sum u s
  rw [hEq]
  have hsum : HasDerivAt (fun u ↦ ∑ j : Fin 4, ceCoeffInt j u * phiMode j s)
      (∑ j : Fin 4, cVec (gammaPeano r) j * phiMode j s) r :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_ceCoeffInt j r).mul_const (phiMode j s)
  have hadd : HasDerivAt (fun u : ℝ ↦ u + ∑ j : Fin 4, ceCoeffInt j u * phiMode j s)
      (1 + ∑ j : Fin 4, cVec (gammaPeano r) j * phiMode j s) r := by
    refine ((hasDerivAt_id r).add hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, id_eq]
  simpa [weightFn] using hadd

private noncomputable def ceH (y : E1) (s : ℝ) : E1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ ceH0 (y 0) s)

private lemma ceH_contDiff : ContDiff ℝ 1 (fun q : E1 × ℝ ↦ ceH q.1 q.2) := by
  have h0 : ContDiff ℝ 1 (fun x : E1 ↦ x 0) := contDiff_piLp_apply 2
  have hpair : ContDiff ℝ 1 (fun q : E1 × ℝ ↦ (q.1 0, q.2)) :=
    (h0.comp contDiff_fst).prodMk contDiff_snd
  have hcomp : ContDiff ℝ 1 (fun q : E1 × ℝ ↦ ceH0 (q.1 0) q.2) := by
    simpa only [Function.comp_def] using ceH0_contDiff.comp hpair
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  have hce : (fun q : E1 × ℝ ↦ (ceH q.1 q.2) i) = fun q : E1 × ℝ ↦ ceH0 (q.1 0) q.2 :=
    funext fun _ ↦ rfl
  rw [hce]
  exact hcomp

private lemma ceH_fderiv (y : E1) (s : ℝ) :
    fderiv ℝ (fun u ↦ ceH u s) y =
      weightFn (gammaPeano (y 0)) s • ContinuousLinearMap.id ℝ E1 := by
  let p0 : E1 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let e : (Fin 1 → ℝ) →L[ℝ] E1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  let L0 : E1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (weightFn (gammaPeano (y 0)) s)).comp p0
  have hp0y : p0 y = y 0 := rfl
  have h0 : HasDerivAt (fun u ↦ ceH0 u s) (weightFn (gammaPeano (y 0)) s) (p0 y) := by
    rw [hp0y]; exact hasDerivAt_ceH0 (y 0) s
  have hderiv : HasFDerivAt (fun u : E1 ↦ ceH0 (p0 u) s) L0 y :=
    h0.hasFDerivAt.comp y p0.hasFDerivAt
  have hpi : HasFDerivAt (fun u : E1 ↦ fun _ : Fin 1 ↦ ceH0 (p0 u) s)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L0) y :=
    hasFDerivAt_pi.2 fun _ ↦ hderiv
  have hfd : HasFDerivAt (fun u ↦ ceH u s)
      (e.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L0)) y :=
    e.hasFDerivAt.comp y hpi
  rw [hfd.fderiv]
  ext v i
  fin_cases i
  simp [e, L0, p0, smul_eq_mul]; ring

private lemma ceH0_strictMono (s : ℝ) : StrictMono (fun r ↦ ceH0 r s) := by
  refine strictMono_of_deriv_pos fun r ↦ ?_
  rw [(hasDerivAt_ceH0 r s).deriv]
  linarith [weightFn_ge_half (gammaPeano_mem_K_box r) s]

private lemma ceH0_coercive_pos (s : ℝ) {r : ℝ} (hr : 0 < r) : (1 / 2 : ℝ) * r ≤ ceH0 r s := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ceH0 u s)
    (fun u ↦ weightFn (gammaPeano u) s) hr
    (fun x _ ↦ (hasDerivAt_ceH0 x s).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_ceH0 x s)
  have h0 : ceH0 0 s = 0 := by simp [ceH0]
  rw [h0, sub_zero, sub_zero, eq_div_iff hr.ne'] at hc
  nlinarith [weightFn_ge_half (gammaPeano_mem_K_box c) s]

private lemma ceH0_coercive_neg (s : ℝ) {r : ℝ} (hr : r < 0) : ceH0 r s ≤ (1 / 2 : ℝ) * r := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ceH0 u s)
    (fun u ↦ weightFn (gammaPeano u) s) hr
    (fun x _ ↦ (hasDerivAt_ceH0 x s).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_ceH0 x s)
  have h0 : ceH0 0 s = 0 := by simp [ceH0]
  rw [h0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.2 hr.ne)] at hc
  nlinarith [weightFn_ge_half (gammaPeano_mem_K_box c) s]

private lemma ceH0_bijective (s : ℝ) : Function.Bijective (fun r ↦ ceH0 r s) := by
  refine ⟨(ceH0_strictMono s).injective, fun z ↦ ?_⟩
  set R : ℝ := 2 * |z| + 1
  have hR_pos : 0 < R := by positivity
  have hlo : ceH0 (-R) s ≤ z := by
    have hc := ceH0_coercive_neg s (neg_lt_zero.2 hR_pos)
    linarith [neg_abs_le z]
  have hhi : z ≤ ceH0 R s := by
    have hc := ceH0_coercive_pos s hR_pos
    linarith [le_abs_self z]
  have hcont : ContinuousOn (fun r ↦ ceH0 r s) (Icc (-R) R) :=
    fun r _ ↦ (hasDerivAt_ceH0 r s).continuousAt.continuousWithinAt
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩
  exact ⟨r, hr⟩

private lemma ceH_isDiffeoOutput : IsDiffeoOutput ceH := by
  rw [isDiffeoOutput_iff]
  intro s _
  refine ⟨⟨fun y₁ y₂ hxy ↦ ?_, fun z ↦ ?_⟩, fun y ↦ ?_⟩
  · have h0 := congrArg (fun v : E1 ↦ v 0) hxy
    simp only [ceH, WithLp.ofLp_toLp] at h0
    have hy0 := (ceH0_bijective s).1 h0
    ext i; fin_cases i; exact hy0
  · obtain ⟨r, hr⟩ := (ceH0_bijective s).2 (z 0)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ r), ?_⟩
    ext i; fin_cases i; simp [ceH, hr]
  · rw [ceH_fderiv y s]
    set a : ℝ := weightFn (gammaPeano (y 0)) s
    have ha : a ≠ 0 := by linarith [weightFn_ge_half (gammaPeano_mem_K_box (y 0)) s]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℝ E1) ?_ ?_
    · ext v i; simp [ha]
    · ext v i; simp [ha]

private lemma ce_realPebo_not_immersion_on_K_box :
    ∀ lam ∈ K_box, ∃ x ∈ ceChi,
      ¬ Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam ceHOut ceH ceX y 1) x) := by
  intro lam hlam
  obtain ⟨x₀, hx₀, hγ⟩ := K_box_subset_gammaPeano_image hlam
  let x : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ x₀)
  have hx_mem : x ∈ ceChi := by
    rw [ceChi, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖x‖ = |x₀| := by
      have hsq : ‖x‖ ^ 2 = |x₀| ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [x]
      nlinarith [norm_nonneg x, abs_nonneg x₀]
    rw [hnorm, abs_of_nonneg hx₀.1]
    linarith [hx₀.2]
  refine ⟨x, hx_mem, ?_⟩
  rw [fderiv_realPeboTransform_injective_iff (ceF_contDiff 0) (ceHOut_contDiff 0) ceH_contDiff
    isOpen_univ isOpen_univ convex_univ (mem_univ 0)
    (ceX_isCompleteFlow.isFlowOn Set.univ Set.univ) lam (mem_univ x) (mem_univ 1)]
  let δx : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  have hδx_ne : δx ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : E1 ↦ v 0) h0
    simp [δx] at this
  intro hinj
  apply hδx_ne
  apply hinj
  rw [map_zero]
  ext idx
  rw [fderiv_complexPeboTransform_apply (ceF_contDiff 0) (ceHOut_contDiff 0) ceH_contDiff
    isOpen_univ isOpen_univ convex_univ (mem_univ 0)
    (ceX_isCompleteFlow.isFlowOn Set.univ Set.univ) lam (mem_univ x) δx (mem_univ 1) idx,
    PiLp.zero_apply]
  have hint_eq : (fun s : ℝ ↦ Complex.exp (-(lam idx.2) * (s : ℂ)) *
      (fderiv ℝ (fun y ↦ altOutputEvolution ceHOut ceH ceX y 1 s) x δx idx.1 : ℂ)) =
      fun s : ℝ ↦ Complex.exp (-lam idx.2 * (s : ℂ)) * (weightFn lam s : ℂ) := by
    ext s
    rw [fderiv_altOutputEvolution_apply (ceF_contDiff 0) (ceHOut_contDiff 0) ceH_contDiff
      isOpen_univ isOpen_univ convex_univ
      (ceX_isCompleteFlow.isFlowOn Set.univ Set.univ) (mem_univ x) δx (mem_univ 1) (mem_univ s)]
    have hX_id : fderiv ℝ (fun y ↦ ceX y 1 s) x = ContinuousLinearMap.id ℝ E1 := fderiv_id
    have hh_id : fderiv ℝ ceHOut (ceX x 1 s) = ContinuousLinearMap.id ℝ E1 := fderiv_id
    have hsub : (ceHOut (ceX x 1 s)) = x := rfl
    rw [hX_id, hh_id, hsub, ceH_fderiv x s]
    have hx0' : x 0 = x₀ := rfl
    simp only [ContinuousLinearMap.id_apply, smul_apply, PiLp.smul_apply,
      smul_eq_mul, hx0', hγ, δx, mul_one]
  rw [hint_eq]
  exact integral_exp_mul_weightFn_eq_zero hlam idx.2

end OutputMapConstruction

section PublicCounterexamples

private lemma exists_mem_diff_of_null {K E₀ : Set (Fin 2 → ℂ)}
    (hK : 0 < volume K) (hE : volume E₀ = 0) : ∃ lam ∈ K, lam ∉ E₀ :=
  not_subset.1 fun hsub ↦ ne_of_gt hK (le_antisymm ((measure_mono hsub).trans hE.le) bot_le)

/-- Concrete 1D witness satisfying `IsOpen 𝒳`, `Bornology.IsBounded 𝒳`, `ContDiff ℝ 2 f`,
`ContDiff ℝ 2 h`, `ContDiff ℝ 1 H`, `IsCompleteFlow f X`, `IsForwardBoundedIn X 𝒳 0`,
`IsBackwardDistinguishable h X 𝒳 1`, `IsInfinitesimallyDistinguishable h X 𝒳 1`,
`IsDiffeoOutput H`, and `IsCompactInjectiveImmersion (closure 𝒳) (observabilityMap f h 1 · 1)`,
while failing to make `realPeboTransform lam h H X (·, 1)` an immersion on `𝒳` for every `lam` in
the positive-measure box `K_box ⊂ openLeftHalfPlane 2`. -/
theorem c1_diffeo_immersion_counterexample_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (H : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (X : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (K : Set (Fin 2 → ℂ)),
      IsOpen 𝒳 ∧ Bornology.IsBounded 𝒳 ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ 𝒳 ∧
      ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f q.1 q.2) ∧
      ContDiff ℝ 2 h ∧ ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ H q.1 q.2) ∧
      IsCompleteFlow f X ∧ IsForwardBoundedIn X 𝒳 0 ∧
      IsBackwardDistinguishable h X 𝒳 1 ∧ IsInfinitesimallyDistinguishable h X 𝒳 1 ∧
      IsDiffeoOutput H ∧ K ⊆ openLeftHalfPlane 2 ∧ 0 < volume K ∧
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h 1 y 1) ∧
      ∀ lam ∈ K, ∃ x ∈ 𝒳,
        ¬ Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y 1) x) :=
  ⟨ceF, ceHOut, ceH, ceX, ceChi, K_box,
    Metric.isOpen_ball, Metric.isBounded_ball, Metric.mem_ball_self (by norm_num),
    ceF_contDiff 1, ceHOut_contDiff 1, ceH_contDiff, ceX_isCompleteFlow,
    ceX_isForwardBoundedIn, ce_isBackwardDistinguishable, ce_isInfinitesimallyDistinguishable,
    ceH_isDiffeoOutput, K_box_subset_openLeftHalfPlane, K_box_volume_pos,
    ce_observabilityMap_immersion 1, ce_realPebo_not_immersion_on_K_box⟩

/-- Refutation of the literal `ContDiff ℝ 1 H` local-flow version of
`prop3_peboTransform_injectiveImmersion_local` (Appendix A `[BERAND, Thm. 3]` step):
joint `C¹` regularity of `H` together with `IsDiffeoOutput H` (`cond:1`) does not imply generic
variational immersion of `realPeboTransform` on a positive-measure subset of `ℂ_{<0}^{n+1}`. -/
theorem prop3_peboTransform_injectiveImmersion_local_C1_counterexample :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {n p k : ℕ}, Module.finrank ℝ E ≤ n → 1 ≤ k →
        {f : E → ℝ → E} → {h : E → EuclideanSpace ℝ (Fin p)} →
        {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)} →
        {X : E → ℝ → ℝ → E} → {𝒳 U : Set E} → {J_loc : Set ℝ} → {t_c : ℝ} →
        0 < t_c → IsOpen 𝒳 → Bornology.IsBounded 𝒳 → IsOpen U → closure 𝒳 ⊆ U →
        IsOpen J_loc → Convex ℝ J_loc → Set.Icc (0 : ℝ) t_c ⊆ J_loc →
        ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2) → ContDiff ℝ (k + 1) h →
        ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) →
        IsFlowOn f X U J_loc → IsDiffeoOutput H →
        IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c) →
        ∃ δ > (0 : ℝ), ∃ ℰ₀ : Set (Fin (n + 1) → ℂ), volume ℰ₀ = 0 ∧
          ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀, ∀ τ ∈ Icc t_c (t_c + δ),
            IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ)) := by
  intro hall
  obtain ⟨f, h, H, X, 𝒳, K, h𝒳_open, h𝒳_bdd, _, hf, hh, hH, hX, _, _, _, hH_diffeo,
    hK_sub, hK_pos, hO_imm, hfail⟩ := c1_diffeo_immersion_counterexample_witness
  obtain ⟨δ, _, ℰ₀, hℰ₀, himm⟩ := hall (n := 1) (p := 1) (k := 1)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1) le_rfl
    (f := f) (h := h) (H := H) (X := X) (𝒳 := 𝒳) (U := Set.univ) (J_loc := Set.univ) (t_c := 1)
    zero_lt_one h𝒳_open h𝒳_bdd isOpen_univ (subset_univ _) isOpen_univ convex_univ
    (subset_univ _) hf hh hH (hX.isFlowOn Set.univ Set.univ) hH_diffeo hO_imm
  obtain ⟨lam, hlamK, hlam_not⟩ := exists_mem_diff_of_null hK_pos hℰ₀
  obtain ⟨x, hx, hnot_inj⟩ := hfail lam hlamK
  exact hnot_inj ((isCompactInjectiveImmersion_iff.1
    (himm lam ⟨hK_sub hlamK, hlam_not⟩ 1 ⟨le_rfl, by linarith⟩)).2 x (subset_closure hx))

/-- Refutation of the literal `ContDiff ℝ 1 H` local-flow version of
`prop4_step1_variational_immersion` (Section 4.3, Step 1): joint `C¹` regularity of `H` together
with `IsDiffeoOutput H` (`cond:1`) and `IsInfinitesimallyDistinguishable` (`assm:4`) does not
guarantee generic variational immersion of `realPeboTransform` on `𝒳`. -/
theorem prop4_step1_variational_immersion_C1_counterexample :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {n p : ℕ}, Module.finrank ℝ E ≤ n →
        {f : E → ℝ → E} → {h : E → EuclideanSpace ℝ (Fin p)} →
        {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)} →
        {X : E → ℝ → ℝ → E} → {𝒳 : Set E} → {J : Set ℝ} → {tStar : ℝ} →
        0 < tStar → IsOpen 𝒳 → IsOpen J → Convex ℝ J → Set.Ici (0 : ℝ) ⊆ J →
        ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2) → ContDiff ℝ 2 h →
        ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) →
        IsFlowOn f X 𝒳 J → IsDiffeoOutput H → IsInfinitesimallyDistinguishable h X 𝒳 tStar →
        ∃ ℰ_v : Set (Fin (n + 1) → ℂ), volume ℰ_v = 0 ∧
          ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v, ∀ t ≥ tStar, ∀ x ∈ 𝒳,
            Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x)) := by
  intro hall
  obtain ⟨f, h, H, X, 𝒳, K, h𝒳_open, _, _, hf, hh, hH, hX, _, _, hid, hH_diffeo,
    hK_sub, hK_pos, _, hfail⟩ := c1_diffeo_immersion_counterexample_witness
  obtain ⟨ℰ_v, hℰ_v, himm⟩ := hall (n := 1) (p := 1)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1)
    (f := f) (h := h) (H := H) (X := X) (𝒳 := 𝒳) (J := Set.univ) (tStar := 1)
    zero_lt_one h𝒳_open isOpen_univ convex_univ (subset_univ _) hf hh hH
    (hX.isFlowOn 𝒳 Set.univ) hH_diffeo hid
  obtain ⟨lam, hlamK, hlam_not⟩ := exists_mem_diff_of_null hK_pos hℰ_v
  obtain ⟨x, hx, hnot_inj⟩ := hfail lam hlamK
  exact hnot_inj (himm lam ⟨hK_sub hlamK, hlam_not⟩ 1 le_rfl x hx)

/-- Refutation of the `IsCompleteFlow` form of `prop3_peboTransform_injectiveImmersion_local`
when `ContDiff ℝ 2 H` is relaxed to `ContDiff ℝ 1 H`. -/
theorem prop3_peboTransform_injectiveImmersion_local_complete_C1_counterexample :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {n p k : ℕ}, Module.finrank ℝ E ≤ n → 1 ≤ k →
        {f : E → ℝ → E} → {h : E → EuclideanSpace ℝ (Fin p)} →
        {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)} →
        {X : E → ℝ → ℝ → E} → {𝒳 : Set E} → {t_c : ℝ} →
        0 < t_c → ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2) → ContDiff ℝ (k + 1) h →
        ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) →
        IsCompleteFlow f X → Bornology.IsBounded 𝒳 → IsDiffeoOutput H →
        IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c) →
        ∃ δ > (0 : ℝ), ∃ ℰ₀ : Set (Fin (n + 1) → ℂ), volume ℰ₀ = 0 ∧
          ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀, ∀ τ ∈ Icc t_c (t_c + δ),
            IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ)) := by
  intro hall
  obtain ⟨f, h, H, X, 𝒳, K, _, h𝒳_bdd, _, hf, hh, hH, hX, _, _, _, hH_diffeo,
    hK_sub, hK_pos, hO_imm, hfail⟩ := c1_diffeo_immersion_counterexample_witness
  obtain ⟨δ, _, ℰ₀, hℰ₀, himm⟩ := hall (n := 1) (p := 1) (k := 1)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1) le_rfl
    (f := f) (h := h) (H := H) (X := X) (𝒳 := 𝒳) (t_c := 1)
    zero_lt_one hf hh hH hX h𝒳_bdd hH_diffeo hO_imm
  obtain ⟨lam, hlamK, hlam_not⟩ := exists_mem_diff_of_null hK_pos hℰ₀
  obtain ⟨x, hx, hnot_inj⟩ := hfail lam hlamK
  exact hnot_inj ((isCompactInjectiveImmersion_iff.1
    (himm lam ⟨hK_sub hlamK, hlam_not⟩ 1 ⟨le_rfl, by linarith⟩)).2 x (subset_closure hx))

/-- Refutation of the `IsCompleteFlow` form of `prop4_step1_variational_immersion` when
`ContDiff ℝ 2 H` is relaxed to `ContDiff ℝ 1 H`. -/
theorem prop4_step1_variational_immersion_complete_C1_counterexample :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {n p : ℕ}, Module.finrank ℝ E ≤ n →
        {f : E → ℝ → E} → {h : E → EuclideanSpace ℝ (Fin p)} →
        {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)} →
        {X : E → ℝ → ℝ → E} → {𝒳 : Set E} → {tStar : ℝ} →
        0 < tStar → ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2) → ContDiff ℝ 2 h →
        ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) →
        IsCompleteFlow f X → IsDiffeoOutput H → IsInfinitesimallyDistinguishable h X 𝒳 tStar →
        ∃ ℰ_v : Set (Fin (n + 1) → ℂ), volume ℰ_v = 0 ∧
          ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v, ∀ t ≥ tStar, ∀ x ∈ 𝒳,
            Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x)) := by
  intro hall
  obtain ⟨f, h, H, X, 𝒳, K, _, _, _, hf, hh, hH, hX, _, _, hid, hH_diffeo,
    hK_sub, hK_pos, _, hfail⟩ := c1_diffeo_immersion_counterexample_witness
  obtain ⟨ℰ_v, hℰ_v, himm⟩ := hall (n := 1) (p := 1)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1)
    (f := f) (h := h) (H := H) (X := X) (𝒳 := 𝒳) (tStar := 1)
    zero_lt_one hf hh hH hX hH_diffeo hid
  obtain ⟨lam, hlamK, hlam_not⟩ := exists_mem_diff_of_null hK_pos hℰ_v
  obtain ⟨x, hx, hnot_inj⟩ := hfail lam hlamK
  exact hnot_inj (himm lam ⟨hK_sub hlamK, hlam_not⟩ 1 le_rfl x hx)

end PublicCounterexamples

end Papers.arxiv_2603_09076

end
