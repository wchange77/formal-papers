module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_17578.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Basic, Integral, and Deterministic Reduction Lemmas

Formalizes trajectory independence (`lemma:independent_trajectory`), the exponential integral
identity (`lemma:basic-integral`), second-moment and single-trajectory lower-tail bounds
(`lemma:Ez2<Ez2` and the repaired `lemma:single-trajectory`), the quadratic memory-count bound
(`lemma:quad<quad`), the truncation radius optimization bound (`lemma:opt_r`), and deterministic
optimality reductions for weighted replay (`eq:check_point`), continual knowledge distillation
(`eq:obj-distill1`, `eq:obj-distill2`, `eq:reg-recurrence`, `eq:reg-recurrence2`), and
data-dependent task weights (`eq:general-cl-dependent-weight`). All proofs use standard Lean axioms.

## Source correspondence

Formalizes Section B.1 and deterministic reduction steps in Sections B–C of
`CL_AISTATS_2026.tex` (arXiv:2604.17578v1).

## Formalization notes

In `lemma:single-trajectory`, the exponent `(C - 1) / (2 C² max_i E[z_i²]/E[z_i]²)` omits the
square on `(C - 1)` when `1 < C < 2`. `measureReal_sum_le_of_nonneg` proves the sharp repaired
exponent `-(C - 1)² / (...)` for `1 < C`, and `measureReal_sum_le_of_nonneg_of_two_le` recovers
the printed exponent when `2 ≤ C`. In `eq:obj-distill2`, replacing `fParam (θHat t)` with `fStar`
when `MtTerm 2 ... < 0` ensures nonnegativity when bounding `3^(T-2-t)` by `4^...`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_17578

/-! ## 1. Independent Autoregressive Trajectories (`lemma:independent_trajectory`) -/

section IndependentTrajectories

/-- Trajectories generated deterministically by measurable maps `g` from mutually independent
initial states `x₁` are mutually independent. -/
lemma iIndepFun_trajMap_of_indep {Ω : Type*} [MeasurableSpace Ω] {d_x T m : ℕ} {μ : Measure Ω}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hg : ∀ t, Measurable (g t)) (hx₁ : iIndepFun x₁ μ) :
    iIndepFun (fun i ω (t : Fin T) ↦ trajMap g t (x₁ i ω)) μ :=
  hx₁.comp (fun _ z t ↦ trajMap g t z) (fun _ ↦ Measurable.of_eval fun t ↦ measurable_trajMap hg t)

/-- Under `IsDataModel`, the `m` trajectories `(t ↦ trajMap g t (x₁ i ω))` are mutually
independent (`lemma:independent_trajectory`). -/
lemma iIndepFun_trajMap {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) :
    iIndepFun (fun i ω (t : Fin T) ↦ trajMap g t (x₁ i ω)) μ :=
  iIndepFun_trajMap_of_indep hdm.g_meas hdm.x₁_indep

end IndependentTrajectories

/-! ## 2. Exponential Integral Identity (`lemma:basic-integral`) -/

section BasicIntegral

/-- Derivative identity `d/dx (((c * x - 1) / c ^ 2) * exp (c * x)) = x * exp (c * x)` for
`c ≠ 0` (`lemma:basic-integral`). -/
lemma hasDerivAt_exp_mul_sub {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    HasDerivAt (fun x ↦ ((c * x - 1) / c ^ 2) * Real.exp (c * x)) (τ * Real.exp (c * τ)) τ := by
  have h1 : HasDerivAt (fun x ↦ (c * x - 1) / c ^ 2) (c / c ^ 2) τ :=
    (by simpa using ((hasDerivAt_id τ).const_mul c).sub_const 1 :
      HasDerivAt (fun x ↦ c * x - 1) c τ).div_const (c ^ 2)
  have h2 : HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * τ) * c) τ :=
    (by simpa using (hasDerivAt_id τ).const_mul c : HasDerivAt (fun x ↦ c * x) c τ).exp
  refine (h1.mul h2).congr_deriv ?_; field_simp; ring

private lemma tendsto_exp_mul_sub_atTop {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun x ↦ ((c * x - 1) / c ^ 2) * Real.exp (c * x)) Filter.atTop (nhds 0) := by
  have hcpos : 0 < -c := neg_pos.mpr hc
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.tendsto_id.const_mul_atTop hcpos)
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (Filter.tendsto_id.const_mul_atTop hcpos)
  have hcomb := (h1.const_mul (-1 / c ^ 2)).sub (h0.const_mul (1 / c ^ 2))
  simp only [mul_zero, sub_zero] at hcomb
  refine hcomb.congr fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; simp only [pow_one, pow_zero, one_mul, neg_mul, neg_neg]
  have hcne : c ≠ 0 := hc.ne; field_simp

/-- Integrability of `τ ↦ τ * Real.exp (c * τ)` on `(0, ∞)` when `c < 0`. -/
lemma integrableOn_mul_exp_Ioi {c : ℝ} (hc : c < 0) :
    IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (c * τ)) (Set.Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_exp_mul_sub hc.ne x)
    (fun _ hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) (tendsto_exp_mul_sub_atTop hc)

/-- Improper integral `∫_{0}^{∞} τ * exp (c * τ) dτ = 1 / c ^ 2` for `c < 0`
(`lemma:basic-integral`). -/
lemma integral_mul_exp_Ioi {c : ℝ} (hc : c < 0) :
    ∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (c * τ) = 1 / c ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_exp_mul_sub hc.ne x)
    (integrableOn_mul_exp_Ioi hc) (tendsto_exp_mul_sub_atTop hc)]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]; ring

end BasicIntegral

/-! ## 3. Second-Moment and Single-Trajectory Bounds (`lemma:Ez2<Ez2`, `lemma:single-trajectory`) -/

section SingleTrajectory

/-- Second-moment inequality for sums of nonnegative random variables (`lemma:Ez2<Ez2`). -/
lemma integral_sum_sq_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} (hk : 0 < k) (z : Fin k → Ω → ℝ) (hz_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ z i ω)
    (hz_int : ∀ i, Integrable (z i) μ) (hz_sq_int : ∀ i, Integrable (fun ω ↦ z i ω ^ 2) μ)
    (hz_mean : ∀ i, ∫ ω, z i ω ∂μ ≠ 0) :
    ∫ ω, (∑ i : Fin k, z i ω) ^ 2 ∂μ ≤ (∑ i : Fin k, ∫ ω, z i ω ∂μ) ^ 2 *
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2) := by
  let R : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2)
  have hmem : ∀ i, MemLp (z i) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq (hz_int i).aestronglyMeasurable).mpr (hz_sq_int i)
  have hmul : ∀ i j, Integrable (fun ω ↦ z i ω * z j ω) μ :=
    fun i j ↦ (hmem i).integrable_mul (hmem j)
  have hR : 0 ≤ R := le_trans (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (Finset.le_sup' (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hpos : ∀ i, 0 < ∫ ω, z i ω ∂μ := fun i ↦
    lt_of_le_of_ne (integral_nonneg_of_ae (hz_nonneg i)) (Ne.symm (hz_mean i))
  have hroot : ∀ i, Real.sqrt (∫ ω, z i ω ^ 2 ∂μ) ≤ (∫ ω, z i ω ∂μ) * Real.sqrt R := fun i ↦ by
    have hdiv : (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2 ≤ R :=
      Finset.le_sup' (fun j ↦ (∫ ω, z j ω ^ 2 ∂μ) / (∫ ω, z j ω ∂μ) ^ 2) (Finset.mem_univ i)
    have hmul_le : ∫ ω, z i ω ^ 2 ∂μ ≤ (∫ ω, z i ω ∂μ) ^ 2 * R := by
      rw [mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos (hpos i))).mp hdiv
    exact (Real.sqrt_le_sqrt hmul_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hpos i).le])
  have hpair : ∀ i j, ∫ ω, z i ω * z j ω ∂μ ≤ (∫ ω, z i ω ∂μ) * (∫ ω, z j ω ∂μ) * R :=
    fun i j ↦ by
      have hcs : ∫ ω, z i ω * z j ω ∂μ ≤
          Real.sqrt (∫ ω, z i ω ^ 2 ∂μ) * Real.sqrt (∫ ω, z j ω ^ 2 ∂μ) := by
        rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le
          (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hmem i) (hmem j))
      exact hcs.trans ((mul_le_mul (hroot i) (hroot j) (Real.sqrt_nonneg _)
        (mul_nonneg (hpos i).le (Real.sqrt_nonneg _))).trans_eq
        (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hR]))
  have hlhs : ∫ ω, (∑ i : Fin k, z i ω) ^ 2 ∂μ =
      ∑ i : Fin k, ∑ j : Fin k, ∫ ω, z i ω * z j ω ∂μ := by
    rw [show (fun ω ↦ (∑ i : Fin k, z i ω) ^ 2) =
        fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, z i ω * z j ω by ext ω; rw [sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hmul i j
  calc ∫ ω, (∑ i : Fin k, z i ω) ^ 2 ∂μ = ∑ i, ∑ j, ∫ ω, z i ω * z j ω ∂μ := hlhs
    _ ≤ ∑ i, ∑ j, (∫ ω, z i ω ∂μ) * (∫ ω, z j ω ∂μ) * R :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    _ = (∑ i, ∫ ω, z i ω ∂μ) ^ 2 * R := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Elementary exponential upper bound `exp (-a) ≤ 1 - a + a ^ 2 / 2` for `0 ≤ a`. -/
lemma exp_neg_le_one_sub_add_half_sq {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2) (-1 + x) x :=
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    simpa [sub_neg_eq_add] using h1.fun_sub ((hasDerivAt_neg x).exp)
  have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ (hderiv x).hasDerivWithinAt)
    (fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]) (Set.mem_Ici.mpr le_rfl) ha ha
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0; dsimp only [φ] at h0; linarith

private lemma integrable_exp_neg_mul_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (z : Fin k → Ω → ℝ)
    (hz_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ z i ω) (hz_int : ∀ i, Integrable (z i) μ) :
    Integrable (fun ω ↦ Real.exp (-C * α * ∑ i : Fin k, z i ω)) μ := by
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin k, z i ω) μ :=
    integrable_finsetSum _ fun i _ ↦ hz_int i
  refine Integrable.mono' (integrable_const (1 : ℝ)) (Real.continuous_exp.comp_aestronglyMeasurable
    (hsum_int.aestronglyMeasurable.const_mul (-C * α))) ?_
  filter_upwards [ae_all_iff.mpr hz_nonneg] with ω hω
  have hsn : 0 ≤ ∑ i : Fin k, z i ω := Finset.sum_nonneg fun i _ ↦ hω i
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith [mul_nonneg (mul_nonneg hC hα) hsn]

/-- Moment generating function bound for `-C * α * ∑ i, z i` (`lemma:single-trajectory`). -/
lemma integral_exp_neg_mul_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {α C : ℝ} (hα : 0 ≤ α) (hC : 1 < C)
    (z : Fin k → Ω → ℝ) (hz_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ z i ω) (hz_int : ∀ i, Integrable (z i) μ)
    (hz_sq_int : ∀ i, Integrable (fun ω ↦ z i ω ^ 2) μ) (hz_mean : ∀ i, ∫ ω, z i ω ∂μ ≠ 0) :
    ∫ ω, Real.exp (-C * α * ∑ i : Fin k, z i ω) ∂μ ≤
      Real.exp (-C * α * (∑ i : Fin k, ∫ ω, z i ω ∂μ) +
        (C ^ 2 * α ^ 2 / 2) * (∑ i : Fin k, ∫ ω, z i ω ∂μ) ^ 2 *
          Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2)) := by
  have hmem : ∀ i, MemLp (z i) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq (hz_int i).aestronglyMeasurable).mpr (hz_sq_int i)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin k, z i ω) μ :=
    integrable_finsetSum _ fun i _ ↦ hz_int i
  have hsq_int : Integrable (fun ω ↦ (∑ i : Fin k, z i ω) ^ 2) μ := by
    rw [show (fun ω ↦ (∑ i : Fin k, z i ω) ^ 2) =
        fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, z i ω * z j ω by ext ω; rw [sq, Finset.sum_mul_sum]]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hmem i).integrable_mul (hmem j)
  have hCpos : 0 ≤ C := by linarith
  have hlin : Integrable (fun ω ↦ 1 - C * α * ∑ i : Fin k, z i ω) μ :=
    (integrable_const (1 : ℝ)).sub (hsum_int.const_mul (C * α))
  have hrhs : Integrable (fun ω ↦ (1 - C * α * ∑ i : Fin k, z i ω) +
      (C ^ 2 * α ^ 2 / 2) * (∑ i : Fin k, z i ω) ^ 2) μ :=
    hlin.add (hsq_int.const_mul (C ^ 2 * α ^ 2 / 2))
  have hpt : ∀ᵐ ω ∂μ, Real.exp (-C * α * ∑ i : Fin k, z i ω) ≤
      (1 - C * α * ∑ i : Fin k, z i ω) + (C ^ 2 * α ^ 2 / 2) * (∑ i : Fin k, z i ω) ^ 2 := by
    filter_upwards [ae_all_iff.mpr hz_nonneg] with ω hω
    have hsn : 0 ≤ ∑ i : Fin k, z i ω := Finset.sum_nonneg fun i _ ↦ hω i
    have hle := exp_neg_le_one_sub_add_half_sq (mul_nonneg (mul_nonneg hCpos hα) hsn)
    rw [show -(C * α * ∑ i : Fin k, z i ω) = -C * α * ∑ i : Fin k, z i ω by ring,
      show (C * α * ∑ i : Fin k, z i ω) ^ 2 / 2 =
        (C ^ 2 * α ^ 2 / 2) * (∑ i : Fin k, z i ω) ^ 2 by ring] at hle
    exact hle
  have hint_le : ∫ ω, Real.exp (-C * α * ∑ i : Fin k, z i ω) ∂μ ≤
      1 - C * α * (∑ i : Fin k, ∫ ω, z i ω ∂μ) +
        (C ^ 2 * α ^ 2 / 2) * ∫ ω, (∑ i : Fin k, z i ω) ^ 2 ∂μ := by
    refine (integral_mono_ae (integrable_exp_neg_mul_sum hα hCpos z hz_nonneg hz_int)
      hrhs hpt).trans_eq ?_
    rw [integral_add hlin (hsq_int.const_mul _), integral_sub (integrable_const 1)
      (hsum_int.const_mul _), integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hz_int i]
  have hmul := mul_le_mul_of_nonneg_left
    (integral_sum_sq_le_of_nonneg hk z hz_nonneg hz_int hz_sq_int hz_mean)
    (by positivity : 0 ≤ C ^ 2 * α ^ 2 / 2)
  have hadd := Real.add_one_le_exp (-C * α * (∑ i : Fin k, ∫ ω, z i ω ∂μ) +
    (C ^ 2 * α ^ 2 / 2) * (∑ i : Fin k, ∫ ω, z i ω ∂μ) ^ 2 *
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2))
  linarith

/-- Repaired single-trajectory lower-tail bound (`lemma:single-trajectory`) for all `1 < C`,
with sharp exponent `-(C - 1) ^ 2 / (2 * C ^ 2 * R)`. -/
lemma measureReal_sum_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 1 < C) (z : Fin k → Ω → ℝ)
    (hz_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ z i ω) (hz_int : ∀ i, Integrable (z i) μ)
    (hz_sq_int : ∀ i, Integrable (fun ω ↦ z i ω ^ 2) μ) (hz_mean : ∀ i, ∫ ω, z i ω ∂μ ≠ 0) :
    μ.real {ω | C * ∑ i : Fin k, z i ω ≤ ∑ i : Fin k, ∫ ω', z i ω' ∂μ} ≤
      Real.exp (-(C - 1) ^ 2 / (2 * C ^ 2 *
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2))) := by
  let S : ℝ := ∑ i : Fin k, ∫ ω', z i ω' ∂μ
  let R : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2)
  have hmean : ∀ i, 0 < ∫ ω, z i ω ∂μ := fun i ↦
    lt_of_le_of_ne (integral_nonneg_of_ae (hz_nonneg i)) (Ne.symm (hz_mean i))
  have hS : 0 < S := lt_of_lt_of_le (hmean ⟨0, hk⟩)
    (Finset.single_le_sum (fun i _ ↦ (hmean i).le) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hRge1 : 1 ≤ R := by
    let i₀ : Fin k := ⟨0, hk⟩
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq (hz_int i₀).aestronglyMeasurable).mpr (hz_sq_int i₀))
      (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    exact ((one_le_div (sq_pos_of_pos (hmean i₀))).mpr hcs).trans
      (Finset.le_sup' (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2) (Finset.mem_univ i₀))
  have hR : 0 < R := lt_of_lt_of_le one_pos hRge1
  let α : ℝ := (C - 1) / (C ^ 2 * S * R)
  have hα : 0 < α := div_pos (sub_pos.mpr hC) (by positivity)
  have hsub : {ω | C * ∑ i : Fin k, z i ω ≤ S} ⊆
      {ω | Real.exp (-α * S) ≤ Real.exp (-C * α * ∑ i : Fin k, z i ω)} := fun ω hω ↦ by
    change C * ∑ i : Fin k, z i ω ≤ S at hω
    change Real.exp (-α * S) ≤ Real.exp (-C * α * ∑ i : Fin k, z i ω)
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left hω hα.le]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul_sum hα.le (by linarith : 0 ≤ C) z hz_nonneg hz_int)
    (Real.exp (-α * S))
  have hmgf := integral_exp_neg_mul_sum_le hk hα.le hC z hz_nonneg hz_int hz_sq_int hz_mean
  calc μ.real {ω | C * ∑ i : Fin k, z i ω ≤ S}
      ≤ μ.real {ω | Real.exp (-α * S) ≤ Real.exp (-C * α * ∑ i : Fin k, z i ω)} :=
        measureReal_mono hsub
    _ = Real.exp (α * S) * (Real.exp (-α * S) *
          μ.real {ω | Real.exp (-α * S) ≤ Real.exp (-C * α * ∑ i : Fin k, z i ω)}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (α * S) * ∫ ω, Real.exp (-C * α * ∑ i : Fin k, z i ω) ∂μ :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ ≤ Real.exp (α * S) * Real.exp (-C * α * S + (C ^ 2 * α ^ 2 / 2) * S ^ 2 * R) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(C - 1) ^ 2 / (2 * C ^ 2 * R)) := by
        rw [← Real.exp_add]; congr 1; dsimp [α]
        have hCne : C ≠ 0 := by linarith
        have hSne : S ≠ 0 := hS.ne'; have hRne : R ≠ 0 := hR.ne'; field_simp; ring

/-- When `2 ≤ C`, `(C - 1) ^ 2 ≥ C - 1`, recovering the printed exponent of
`lemma:single-trajectory`. -/
lemma measureReal_sum_le_of_nonneg_of_two_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 2 ≤ C) (z : Fin k → Ω → ℝ)
    (hz_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ z i ω) (hz_int : ∀ i, Integrable (z i) μ)
    (hz_sq_int : ∀ i, Integrable (fun ω ↦ z i ω ^ 2) μ) (hz_mean : ∀ i, ∫ ω, z i ω ∂μ ≠ 0) :
    μ.real {ω | C * ∑ i : Fin k, z i ω ≤ ∑ i : Fin k, ∫ ω', z i ω' ∂μ} ≤
      Real.exp (-(C - 1) / (2 * C ^ 2 *
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2))) := by
  refine (measureReal_sum_le_of_nonneg hk (by linarith : 1 < C) z
    hz_nonneg hz_int hz_sq_int hz_mean).trans ?_
  rw [Real.exp_le_exp]
  have hR : 0 ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2) :=
    le_trans (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (Finset.le_sup' (fun i ↦ (∫ ω, z i ω ^ 2 ∂μ) / (∫ ω, z i ω ∂μ) ^ 2)
        (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hcm1 : 1 ≤ C - 1 := by linarith
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end SingleTrajectory

/-! ## 4. Quadratic Sum Inequality (`lemma:quad<quad`) -/

section QuadSum

/-- Quadratic double-sum bound over arbitrary subsets `S i ⊆ Fin T` (`lemma:quad<quad`). -/
lemma sum_sq_div_card_le {T m : ℕ} (S : Fin m → Finset (Fin T))
    {a : Fin T → ℝ} (ha : ∀ t, 0 ≤ a t) {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hn : ∀ t, 0 < a t → nMinPos ≤ (Finset.univ.filter fun i ↦ t ∈ S i).card) :
    ∑ i : Fin m, (∑ t ∈ S i, a t / ((Finset.univ.filter fun j ↦ t ∈ S j).card : ℝ)) ^ 2 ≤
      (1 / (nMinPos : ℝ)) * (∑ t : Fin T, a t) ^ 2 := by
  let n : Fin T → ℕ := fun t ↦ (Finset.univ.filter fun j ↦ t ∈ S j).card
  let c : Fin T → Fin T → ℕ := fun t₁ t₂ ↦ (Finset.univ.filter fun i ↦ t₁ ∈ S i ∧ t₂ ∈ S i).card
  have hcard : ∀ t₁ t₂, c t₁ t₂ ≤ n t₁ := fun t₁ t₂ ↦ Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  have hstep : ∀ i : Fin m, (∑ t ∈ S i, a t / (n t : ℝ)) ^ 2 = ∑ t₁ : Fin T, ∑ t₂ : Fin T,
      if t₁ ∈ S i ∧ t₂ ∈ S i then (a t₁ / (n t₁ : ℝ)) * (a t₂ / (n t₂ : ℝ)) else 0 := fun i ↦ by
    rw [sq, Finset.sum_mul_sum, ← Finset.univ_inter (S i), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    by_cases ht₁ : t₁ ∈ S i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h, ← Finset.univ_inter (S i),
        ← Finset.sum_ite_mem]
      exact Finset.sum_congr rfl fun t₂ _ ↦ by simp [ht₁]
    · simp [ht₁]
  have hLHS : ∑ i : Fin m, (∑ t ∈ S i, a t / (n t : ℝ)) ^ 2 = ∑ t₁ : Fin T, ∑ t₂ : Fin T,
      ((a t₁ / (n t₁ : ℝ)) * (a t₂ / (n t₂ : ℝ))) * (c t₁ t₂ : ℝ) := by
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hterm : ∀ t₁ t₂ : Fin T, ((a t₁ / (n t₁ : ℝ)) * (a t₂ / (n t₂ : ℝ))) * (c t₁ t₂ : ℝ) ≤
      (1 / (nMinPos : ℝ)) * (a t₁ * a t₂) := fun t₁ t₂ ↦ by
    by_cases ha1 : a t₁ = 0; · simp [ha1]
    by_cases ha2 : a t₂ = 0; · simp [ha2]
    have hn1 := hn t₁ (lt_of_le_of_ne (ha t₁) (Ne.symm ha1))
    have hn2 := hn t₂ (lt_of_le_of_ne (ha t₂) (Ne.symm ha2))
    have hn1p : (0 : ℝ) < (n t₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hnMin hn1)
    have hn2p : (0 : ℝ) < (n t₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hnMin hn2)
    calc ((a t₁ / (n t₁ : ℝ)) * (a t₂ / (n t₂ : ℝ))) * (c t₁ t₂ : ℝ)
        = (a t₁ * a t₂ / (n t₂ : ℝ)) * ((c t₁ t₂ : ℝ) / (n t₁ : ℝ)) := by field_simp
      _ ≤ (a t₁ * a t₂ / (n t₂ : ℝ)) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hn1p).mpr (Nat.cast_le.mpr (hcard t₁ t₂)))
          (div_nonneg (mul_nonneg (ha t₁) (ha t₂)) hn2p.le)
      _ ≤ (1 / (nMinPos : ℝ)) * (a t₁ * a t₂) := by
          rw [mul_one, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (mul_nonneg (ha t₁) (ha t₂)) (Nat.cast_pos.mpr hnMin)
            (Nat.cast_le.mpr hn2)
  rw [hLHS]
  calc ∑ t₁, ∑ t₂, ((a t₁ / (n t₁ : ℝ)) * (a t₂ / (n t₂ : ℝ))) * (c t₁ t₂ : ℝ)
      ≤ ∑ t₁, ∑ t₂, (1 / (nMinPos : ℝ)) * (a t₁ * a t₂) :=
        Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦ hterm t₁ t₂
    _ = (1 / (nMinPos : ℝ)) * (∑ t, a t) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Specialization of `sum_sq_div_card_le` to memory columns `colSet M i` and sample counts
`taskSampleCount M t` (`lemma:quad<quad`). -/
lemma sum_colSet_sq_div_taskSampleCount_le {T m : ℕ} (M : Finset (Fin T × Fin m))
    {a : Fin T → ℝ} (ha : ∀ t, 0 ≤ a t) {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hn : ∀ t, 0 < a t → nMinPos ≤ taskSampleCount M t) :
    ∑ i : Fin m, (∑ t ∈ colSet M i, a t / (taskSampleCount M t : ℝ)) ^ 2 ≤
      (1 / (nMinPos : ℝ)) * (∑ t : Fin T, a t) ^ 2 := by
  have hcnt : ∀ t : Fin T,
      taskSampleCount M t = (Finset.univ.filter fun i ↦ t ∈ colSet M i).card := fun t ↦ by
    have hrow : rowSet M t = Finset.univ.filter fun i : Fin m ↦ t ∈ colSet M i := by ext i; simp
    rw [taskSampleCount_def, hrow]
  simp_rw [hcnt]
  exact sum_sq_div_card_le (colSet M) ha hnMin fun t ht ↦ by rw [← hcnt t]; exact hn t ht

end QuadSum

/-! ## 5. Radius Optimization Bound (`lemma:opt_r`) -/

section OptRadius

/-- Upper bound for the optimal truncation radius choice `r₀` (`lemma:opt_r`). -/
lemma opt_r_bound {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ζ : ℝ) :
    let r₀ := max ζ 0 + Real.sqrt (max (Real.log (β * γ ^ (α / 2)) / γ) 0)
    r₀ ^ α + β * Real.exp (-γ * (r₀ - ζ) ^ 2) ≤ 1 / γ ^ (α / 2) + r₀ ^ α ∧
      min (0 ^ α + β * Real.exp (-γ * (0 - ζ) ^ 2))
          (r₀ ^ α + β * Real.exp (-γ * (r₀ - ζ) ^ 2)) ≤
        min (β + max (ζ ^ α) 0) (1 / γ ^ (α / 2) + r₀ ^ α) := by
  intro r₀; have hgp : 0 < γ ^ (α / 2) := Real.rpow_pos_of_pos hγ (α / 2)
  have hsub_ge : Real.sqrt (max (Real.log (β * γ ^ (α / 2)) / γ) 0) ≤ r₀ - ζ := by
    have hmz : 0 ≤ max ζ 0 - ζ := sub_nonneg.mpr (le_max_left _ _); dsimp [r₀]; linarith
  have hsq_ge : Real.log (β * γ ^ (α / 2)) / γ ≤ (r₀ - ζ) ^ 2 :=
    (le_max_left _ _).trans ((Real.sq_sqrt (le_max_right _ _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub_ge 2))
  have hexp_le : β * Real.exp (-γ * (r₀ - ζ) ^ 2) ≤ 1 / γ ^ (α / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsq_ge hγ.le; rw [mul_div_cancel₀ _ hγ.ne'] at h1
    calc β * Real.exp (-γ * (r₀ - ζ) ^ 2)
        ≤ β * Real.exp (-Real.log (β * γ ^ (α / 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hβ.le
      _ = 1 / γ ^ (α / 2) := by
          rw [Real.exp_neg, Real.exp_log (mul_pos hβ hgp)]; field_simp [hβ.ne', hgp.ne']
  have h1 : r₀ ^ α + β * Real.exp (-γ * (r₀ - ζ) ^ 2) ≤ 1 / γ ^ (α / 2) + r₀ ^ α := by linarith
  refine ⟨h1, min_le_min ?_ h1⟩
  have h0_exp : Real.exp (-γ * (0 - ζ) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (0 - ζ)]
  calc 0 ^ α + β * Real.exp (-γ * (0 - ζ) ^ 2)
      = β * Real.exp (-γ * (0 - ζ) ^ 2) := by rw [Real.zero_rpow hα.ne', zero_add]
    _ ≤ β * 1 := mul_le_mul_of_nonneg_left h0_exp hβ.le
    _ ≤ β + max (ζ ^ α) 0 := by rw [mul_one]; exact le_add_of_nonneg_right (le_max_right _ _)

end OptRadius

/-! ## 6. Deterministic Replay, Distillation, and Dependent-Weights Reductions -/

section DeterministicReductions

private lemma pred_sub_noise_sq {Ω : Type*} {d_x d_y T m : ℕ}
    (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y)) {t : Fin T} {i : Fin m} {ω : Ω}
    (hy : y t i = fStar (x t i) + v t i ω) (hx : x t i = trajMap g t (x₁ i ω)) :
    ‖f (x t i) - y t i‖ ^ 2 - ‖fStar (x t i) - y t i‖ ^ 2 =
      ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2 -
        2 * inner ℝ (v t i ω) (directDiff f fStar g t (x₁ i ω)) := by
  rw [hy, hx, directDiff_eq,
    show f (trajMap g t (x₁ i ω)) - (fStar (trajMap g t (x₁ i ω)) + v t i ω) =
      (f (trajMap g t (x₁ i ω)) - fStar (trajMap g t (x₁ i ω))) - v t i ω by abel,
    show fStar (trajMap g t (x₁ i ω)) - (fStar (trajMap g t (x₁ i ω)) + v t i ω) =
      -v t i ω by abel, norm_sub_sq_real, norm_neg, real_inner_comm]; ring

private lemma QTerm_eq_sub {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T m : ℕ}
    (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (C : ℝ) (ω : Ω) :
    QTerm M w g fStar f x₁₀ x₁ μ C ω = (1 / (T : ℝ)) * ∑ q ∈ M,
        (w q.1 / (taskSampleCount M q.1 : ℝ)) *
          (∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
      C * ((1 / (T : ℝ)) * ∑ q ∈ M,
        (w q.1 / (taskSampleCount M q.1 : ℝ)) * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
  rw [QTerm_def, mul_comm C _, mul_assoc, ← mul_sub]; congr 1
  rw [show ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
      ((∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
        C * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) =
      ∑ q ∈ M, ((w q.1 / (taskSampleCount M q.1 : ℝ)) *
        (∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
        (w q.1 / (taskSampleCount M q.1 : ℝ)) * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2 * C) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma sum_mem_div_count_mul {T m : ℕ} (M : Finset (Fin T × Fin m)) (c E : Fin T → ℝ) :
    ∑ q ∈ M, (c q.1 / (taskSampleCount M q.1 : ℝ)) * E q.1 =
      ∑ t : Fin T, (if 0 < taskSampleCount M t then c t * E t else 0) := by
  rw [sum_mem_eq_sum_rowSet (M := M) (φ := fun t _ ↦ (c t / (taskSampleCount M t : ℝ)) * E t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
  split_ifs with hnt
  · rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnt.ne')]
  · rw [Nat.eq_zero_of_not_pos hnt, Nat.cast_zero, zero_mul]

/-- Pointwise empirical reduction for global minimizers of `weightedReplayObj`
(`eq:check_point`). -/
lemma replay_pointwise_bound {Ω : Type*} {d_x d_y T m p : ℕ}
    (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) (lam : ℝ) (reg : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    {θHat θStar : EuclideanSpace ℝ (Fin p)} {ω : Ω}
    (hmin : IsGlobalMinimizer (weightedReplayObj M w lam reg fParam x y) Θ θHat)
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ q ∈ M, y q.1 q.2 = fStar (x q.1 q.2) + v q.1 q.2 ω)
    (hx : ∀ q ∈ M, x q.1 q.2 = trajMap g q.1 (x₁ q.2 ω)) :
    (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
      ‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 ≤
        MTerm M w g fStar (fParam θHat) x₁ v ω + 2 * lam * (reg θStar - reg θHat) := by
  have hopt := ((isGlobalMinimizer_def _ _ _).mp hmin).2 θStar hstar
  rw [weightedReplayObj_def, weightedReplayObj_def] at hopt
  have hcongr : ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
      (‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
        2 * inner ℝ (v q.1 q.2 ω) (directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω))) =
      ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) * ‖fParam θHat (x q.1 q.2) - y q.1 q.2‖ ^ 2 -
      ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖fParam θStar (x q.1 q.2) - y q.1 q.2‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← mul_sub, hfStar, pred_sub_noise_sq (fParam θHat) fStar g x₁ x v y (hy q hq) (hx q hq)]
  have h2 := mul_le_mul_of_nonneg_left
    (show (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        (‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
          2 * inner ℝ (v q.1 q.2 ω) (directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω))) ≤
        lam * (reg θStar - reg θHat) by rw [hcongr, mul_sub]; linarith)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [MTerm_def]
  have heq : 2 * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
      (‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
        2 * inner ℝ (v q.1 q.2 ω) (directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)))) =
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        (4 * inner ℝ (v q.1 q.2 ω) (directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)) -
          ‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
    exact congrArg ((1 / (T : ℝ)) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  linarith

/-- Population-to-empirical recovery reduction (`eq:check_point`). -/
lemma replay_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T m p : ℕ}
    (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) (lam : ℝ) (reg : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    {θHat θStar : EuclideanSpace ℝ (Fin p)} {C : ℝ} {ω : Ω}
    (hmin : IsGlobalMinimizer (weightedReplayObj M w lam reg fParam x y) Θ θHat)
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ q ∈ M, y q.1 q.2 = fStar (x q.1 q.2) + v q.1 q.2 ω)
    (hx : ∀ q ∈ M, x q.1 q.2 = trajMap g q.1 (x₁ q.2 ω))
    (hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t) (hC : 1 < C) :
    weightedRecoveryError w g fStar (fParam θHat) x₁₀ μ ≤
      QTerm M w g fStar (fParam θHat) x₁₀ x₁ μ C ω +
        C * MTerm M w g fStar (fParam θHat) x₁ v ω + 2 * C * lam * (reg θStar - reg θHat) := by
  have hCpt := mul_le_mul_of_nonneg_left
    (replay_pointwise_bound M w lam reg Θ fParam fStar g x₁ x v y hmin hstar hfStar hy hx)
    (by linarith : 0 ≤ C)
  have hQ := QTerm_eq_sub M w g fStar (fParam θHat) x₁₀ x₁ μ C ω
  have hpop : weightedRecoveryError w g fStar (fParam θHat) x₁₀ μ ≤
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        (∫ ω', ‖directDiff (fParam θHat) fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) := by
    rw [weightedRecoveryError_def, sum_mem_div_count_mul (M := M) (c := w)
      (E := fun t ↦ ∫ ω', ‖directDiff (fParam θHat) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
    split_ifs with hnt
    · exact le_rfl
    · have hwle : w t ≤ 0 := by by_contra hlt; exact hnt (hw_cnt t (lt_of_not_ge hlt))
      exact mul_nonpos_of_nonpos_of_nonneg hwle (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Elementary Hilbert-space norm inequality `‖a + b‖² - ‖b‖² ≥ (1 - 1 / s) ‖a‖² - s ‖b‖²`
for `0 < s`. -/
lemma norm_add_sq_sub_sq_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (a b : E) :
    (1 - 1 / s) * ‖a‖ ^ 2 - s * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 - ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖a + s • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le, mul_pow] at hsq
  have hdiv0 : 0 ≤ (‖a‖ ^ 2 + 2 * (s * inner ℝ a b) + s ^ 2 * ‖b‖ ^ 2) / s := div_nonneg hsq hs.le
  rw [norm_add_sq_real]
  have heq : (‖a‖ ^ 2 + 2 * (s * inner ℝ a b) + s ^ 2 * ‖b‖ ^ 2) / s =
      ‖a‖ ^ 2 + 2 * inner ℝ a b + ‖b‖ ^ 2 - ‖b‖ ^ 2 - ((1 - 1 / s) * ‖a‖ ^ 2 - s * ‖b‖ ^ 2) := by
    field_simp [hs.ne']; ring
  linarith

/-- At task index `0`, `distillPrevObj` does not depend on `prevHat`. -/
lemma distillPrevObj_zero_eq {d_x d_y T m p : ℕ} (hT : 0 < T)
    (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y)) (prev₁ prev₂ θ : EuclideanSpace ℝ (Fin p)) :
    distillPrevObj M β fParam x y prev₁ ⟨0, hT⟩ θ =
      distillPrevObj M β fParam x y prev₂ ⟨0, hT⟩ θ := by simp [distillPrevObj_def]

private lemma prefixSum_succ {T N : ℕ} (hN : N < T) (φ : Fin T → ℝ) :
    (∑ t : Fin T, if t.1 < N + 1 then φ t else 0) =
      φ ⟨N, hN⟩ + ∑ t : Fin T, if t.1 < N then φ t else 0 := by
  let k : Fin T := ⟨N, hN⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr (by intro h; exact absurd (Nat.lt_succ_self N) h)]
  congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ite_eq_right_iff.mpr (by intro h; exact absurd h (lt_irrefl N)), zero_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hne : t.1 ≠ N := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
  by_cases htN : t.1 < N
  · simp [Nat.lt_succ_of_lt htN, htN]
  · have hnot : ¬ t.1 < N + 1 := by omega
    simp [hnot, htN]

private lemma prefixSum_pow_succ {T N : ℕ} (hN : N < T) (r : ℝ) (φ : Fin T → ℝ) :
    (∑ t : Fin T, if t.1 < N + 1 then r ^ (N - t.1) * φ t else 0) =
      φ ⟨N, hN⟩ + r * ∑ t : Fin T, if t.1 < N then r ^ (N - 1 - t.1) * φ t else 0 := by
  rw [prefixSum_succ hN]; simp only [tsub_self, pow_zero, one_mul]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rw [show N - t.1 = (N - 1 - t.1) + 1 by omega, pow_succ']; ring
  · rw [mul_zero]

private lemma prefixSum_last {T : ℕ} (hT : 0 < T) (φ : Fin T → ℝ) :
    (∑ t : Fin T, if t.1 < T - 1 + 1 then φ t else 0) = ∑ t : Fin T, φ t :=
  Finset.sum_congr rfl fun t _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (by have := t.2; omega)

private lemma two_mul_beta_data_diff {Ω : Type*} {d_x d_y T m : ℕ} (βk : ℝ)
    (fHat fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y)) (ω : Ω) (k : Fin T)
    (hy : ∀ i, y k i = fStar (x k i) + v k i ω) (hx : ∀ i, x k i = trajMap g k (x₁ i ω)) :
    2 * (βk * (∑ i : Fin m, ‖fHat (x k i) - y k i‖ ^ 2 -
        ∑ i : Fin m, ‖fStar (x k i) - y k i‖ ^ 2)) =
      βk * ∑ i : Fin m, ‖directDiff fHat fStar g k (x₁ i ω)‖ ^ 2 -
        βk * MtTerm 2 g fStar fHat x₁ v k ω := by
  have hdata : ∑ i : Fin m, ‖fHat (x k i) - y k i‖ ^ 2 - ∑ i : Fin m, ‖fStar (x k i) - y k i‖ ^ 2 =
      ∑ i : Fin m, (‖directDiff fHat fStar g k (x₁ i ω)‖ ^ 2 -
        2 * inner ℝ (v k i ω) (directDiff fHat fStar g k (x₁ i ω))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ pred_sub_noise_sq fHat fStar g x₁ x v y (hy i) (hx i)
  rw [hdata, MtTerm_def, ← mul_assoc, Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma distill_step_core {Ω : Type*} {d_x d_y T m : ℕ}
    (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ) (hβ : ∀ t, 0 ≤ β t)
    (fHat fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fRef : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y)) (ω : Ω)
    (hy : ∀ t i, y t i = fStar (x t i) + v t i ω) (hx : ∀ t i, x t i = trajMap g t (x₁ i ω))
    (k : Fin T)
    (hopt : β k * ∑ i : Fin m, ‖fHat (x k i) - y k i‖ ^ 2 + ∑ t : Fin T, (if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖fHat (x t i) - fRef t (x t i)‖ ^ 2 else 0) ≤
      β k * ∑ i : Fin m, ‖fStar (x k i) - y k i‖ ^ 2 + ∑ t : Fin T, (if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖fStar (x t i) - fRef t (x t i)‖ ^ 2 else 0)) :
    ∑ i ∈ rowSet M k, β k * ‖directDiff fHat fStar g k (x₁ i ω)‖ ^ 2 + ∑ t : Fin T,
      (if t.1 < k.1 then ∑ i ∈ rowSet M t, β t * ‖directDiff fHat fStar g t (x₁ i ω)‖ ^ 2 else 0) ≤
      β k * MtTerm 2 g fStar fHat x₁ v k ω + 4 * ∑ t : Fin T, (if t.1 < k.1 then
        ∑ i ∈ rowSet M t, β t * ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ ^ 2 else 0) := by
  have hpt : ∀ t i, β t * ‖fStar (x t i) - fRef t (x t i)‖ ^ 2 -
      β t * ‖fHat (x t i) - fRef t (x t i)‖ ^ 2 ≤
      2 * (β t * ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ ^ 2) -
        (1 / 2 : ℝ) * (β t * ‖directDiff fHat fStar g t (x₁ i ω)‖ ^ 2) := fun t i ↦ by
    have hnorm := norm_add_sq_sub_sq_ge (by norm_num : (0 : ℝ) < 2)
      (directDiff fHat fStar g t (x₁ i ω)) (fStar (x t i) - fRef t (x t i))
    have ha1 : directDiff fHat fStar g t (x₁ i ω) + (fStar (x t i) - fRef t (x t i)) =
        fHat (x t i) - fRef t (x t i) := by rw [hx t i, directDiff_eq]; abel
    have ha2 : ‖fStar (x t i) - fRef t (x t i)‖ = ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ := by
      rw [hx t i, directDiff_eq, ← norm_neg (fRef t _ - fStar _)]; simp [neg_sub]
    rw [ha1, ha2] at hnorm
    have hle : ‖fStar (x t i) - fRef t (x t i)‖ ^ 2 - ‖fHat (x t i) - fRef t (x t i)‖ ^ 2 ≤
        2 * ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖directDiff fHat fStar g t (x₁ i ω)‖ ^ 2 := by rw [ha2]; linarith
    calc β t * ‖fStar (x t i) - fRef t (x t i)‖ ^ 2 - β t * ‖fHat (x t i) - fRef t (x t i)‖ ^ 2
        = β t * (‖fStar (x t i) - fRef t (x t i)‖ ^ 2 -
            ‖fHat (x t i) - fRef t (x t i)‖ ^ 2) := by ring
      _ ≤ β t * (2 * ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖directDiff fHat fStar g t (x₁ i ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (hβ t)
      _ = _ := by ring
  have hreg : ∑ t : Fin T, (if t.1 < k.1 then
        ∑ i ∈ rowSet M t, β t * ‖fStar (x t i) - fRef t (x t i)‖ ^ 2 else 0) -
      ∑ t : Fin T, (if t.1 < k.1 then
        ∑ i ∈ rowSet M t, β t * ‖fHat (x t i) - fRef t (x t i)‖ ^ 2 else 0) ≤
      2 * (∑ t : Fin T, if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖directDiff (fRef t) fStar g t (x₁ i ω)‖ ^ 2 else 0) -
        (1 / 2 : ℝ) * (∑ t : Fin T, if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖directDiff fHat fStar g t (x₁ i ω)‖ ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hpt t i
    · simp
  have h2 := mul_le_mul_of_nonneg_left
    ((show β k * (∑ i : Fin m, ‖fHat (x k i) - y k i‖ ^ 2 -
        ∑ i : Fin m, ‖fStar (x k i) - y k i‖ ^ 2) ≤ _ by linarith).trans hreg)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [two_mul_beta_data_diff (β k) fHat fStar g x₁ x v y ω k (hy k) (hx k)] at h2
  have hrow : ∑ i ∈ rowSet M k, β k * ‖directDiff fHat fStar g k (x₁ i ω)‖ ^ 2 ≤
      β k * ∑ i : Fin m, ‖directDiff fHat fStar g k (x₁ i ω)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (hβ k) (sq_nonneg _)
  linarith

/-- Deterministic recurrence reduction for knowledge distillation matching the previous predictor
`f_{\hat{θ}_{k-1}}` (`eq:obj-distill1` and `eq:reg-recurrence`). -/
lemma distillPrev_empirical_bound {Ω : Type*} {d_x d_y T m p : ℕ} (hT : 0 < T)
    (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ) (hβ : ∀ t, 0 ≤ β t)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (θHat : Fin T → EuclideanSpace ℝ (Fin p)) (θStar : EuclideanSpace ℝ (Fin p)) (ω : Ω)
    (hmin : ∀ k : Fin T, IsGlobalMinimizer
      (distillPrevObj M β fParam x y
        (θHat ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) k) Θ (θHat k))
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ t i, y t i = fStar (x t i) + v t i ω)
    (hx : ∀ t i, x t i = trajMap g t (x₁ i ω)) :
    ∑ t : Fin T, ∑ i ∈ rowSet M t,
      β t * ‖directDiff (fParam (θHat ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
        fStar g t (x₁ i ω)‖ ^ 2 ≤
      ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t *
        MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω := by
  let S : Fin T → ℝ := fun k ↦ ∑ t : Fin T, if t.1 < k.1 + 1 then
    ∑ i ∈ rowSet M t, β t * ‖directDiff (fParam (θHat k)) fStar g t (x₁ i ω)‖ ^ 2 else 0
  let R : Fin T → ℝ := fun k ↦ ∑ t : Fin T, if t.1 < k.1 + 1 then
    (4 : ℝ) ^ (k.1 - t.1) * (β t * MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω) else 0
  have hind : ∀ n (hn : n < T), S ⟨n, hn⟩ ≤ R ⟨n, hn⟩ := by
    intro n; induction n with
    | zero =>
      intro hn
      have hopt := ((isGlobalMinimizer_def _ _ _).mp (hmin ⟨0, hn⟩)).2 θStar hstar
      rw [distillPrevObj_def, distillPrevObj_def, hfStar] at hopt
      have hc := distill_step_core M β hβ (fParam (θHat ⟨0, hn⟩)) fStar
        (fun _ ↦ fParam (θHat ⟨0, hn⟩)) g x₁ x v y ω hy hx ⟨0, hn⟩ hopt
      have hS0 : S ⟨0, hn⟩ = ∑ i ∈ rowSet M ⟨0, hn⟩, β ⟨0, hn⟩ *
          ‖directDiff (fParam (θHat ⟨0, hn⟩)) fStar g ⟨0, hn⟩ (x₁ i ω)‖ ^ 2 := by
        dsimp [S]; rw [prefixSum_succ hn]; simp
      have hR0 : R ⟨0, hn⟩ =
          β ⟨0, hn⟩ * MtTerm 2 g fStar (fParam (θHat ⟨0, hn⟩)) x₁ v ⟨0, hn⟩ ω := by
        dsimp [R]; rw [prefixSum_succ hn]; simp
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero, mul_zero] at hc
      linarith
    | succ n ih =>
      intro hn; have hn' : n < T := Nat.lt_of_succ_lt hn
      have hopt := ((isGlobalMinimizer_def _ _ _).mp (hmin ⟨n + 1, hn⟩)).2 θStar hstar
      rw [distillPrevObj_def, distillPrevObj_def, hfStar] at hopt
      dsimp only [Nat.add_one_sub_one] at hopt
      have hc := distill_step_core M β hβ (fParam (θHat ⟨n + 1, hn⟩)) fStar
        (fun _ ↦ fParam (θHat ⟨n, hn'⟩)) g x₁ x v y ω hy hx ⟨n + 1, hn⟩ hopt
      have hS1 : S ⟨n + 1, hn⟩ = ∑ i ∈ rowSet M ⟨n + 1, hn⟩, β ⟨n + 1, hn⟩ *
            ‖directDiff (fParam (θHat ⟨n + 1, hn⟩)) fStar g ⟨n + 1, hn⟩ (x₁ i ω)‖ ^ 2 +
          ∑ t : Fin T, (if t.1 < n + 1 then ∑ i ∈ rowSet M t,
            β t * ‖directDiff (fParam (θHat ⟨n + 1, hn⟩)) fStar g t (x₁ i ω)‖ ^ 2 else 0) :=
        prefixSum_succ hn _
      have hR1 : R ⟨n + 1, hn⟩ = β ⟨n + 1, hn⟩ *
          MtTerm 2 g fStar (fParam (θHat ⟨n + 1, hn⟩)) x₁ v ⟨n + 1, hn⟩ ω + 4 * R ⟨n, hn'⟩ := by
        dsimp [R]; exact prefixSum_pow_succ hn 4 _
      have ih' := ih hn'; change _ ≤ _ at ih'; rw [hS1, hR1]; exact hc.trans (by linarith)
  have hlast := hind (T - 1) (Nat.sub_lt hT Nat.one_pos)
  change (∑ t : Fin T, if t.1 < T - 1 + 1 then _ else 0) ≤
      ∑ t : Fin T, if t.1 < T - 1 + 1 then _ else 0 at hlast
  rw [prefixSum_last hT, prefixSum_last hT] at hlast
  exact hlast.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Linear recurrence unrolling: if `a k ≤ c k + 2 * ∑_{t < k} a t`, then
`∑_{t < N} a t ≤ ∑_{t < N} 3^(N - 1 - t) * c t` for all `N ≤ T`. -/
lemma sum_le_pow_three_of_le_add_two_mul_sum {T : ℕ} (a c : Fin T → ℝ)
    (hrec : ∀ k : Fin T, a k ≤ c k + 2 * ∑ t : Fin T, if t.1 < k.1 then a t else 0)
    (N : ℕ) (hN : N ≤ T) :
    (∑ t : Fin T, if t.1 < N then a t else 0) ≤
      ∑ t : Fin T, if t.1 < N then (3 : ℝ) ^ (N - 1 - t.1) * c t else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (Nat.le_of_lt hN); have hstep := hrec ⟨N, hN⟩
    rw [prefixSum_succ hN]; simp only [Nat.add_one_sub_one]; rw [prefixSum_pow_succ hN 3 c]
    linarith

/-- Per-task recurrence inequality `a k ≤ c k + 2 * ∑_{t < k} a t` for global minimizers of
`distillTaskObj` (`eq:obj-distill2`). -/
lemma distillTask_step_le {Ω : Type*} {d_x d_y T m p : ℕ}
    (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ) (hβ : ∀ t, 0 ≤ β t)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (θHat : Fin T → EuclideanSpace ℝ (Fin p)) (θStar : EuclideanSpace ℝ (Fin p)) (ω : Ω)
    (hmin : ∀ k : Fin T, IsGlobalMinimizer (distillTaskObj M β fParam x y θHat k) Θ (θHat k))
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ t i, y t i = fStar (x t i) + v t i ω)
    (hx : ∀ t i, x t i = trajMap g t (x₁ i ω)) (k : Fin T) :
    ∑ i ∈ rowSet M k, β k * ‖directDiff (fParam (θHat k)) fStar g k (x₁ i ω)‖ ^ 2 ≤
      β k * MtTerm 2 g fStar (fParam (θHat k)) x₁ v k ω +
        2 * ∑ t : Fin T, if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖directDiff (fParam (θHat t)) fStar g t (x₁ i ω)‖ ^ 2
        else 0 := by
  have hopt := ((isGlobalMinimizer_def _ _ _).mp (hmin k)).2 θStar hstar
  rw [distillTaskObj_def, distillTaskObj_def] at hopt
  have hreg_nonneg : 0 ≤ ∑ t : Fin T, if t.1 < k.1 then
      ∑ i ∈ rowSet M t, β t * ‖fParam (θHat k) (x t i) - fParam (θHat t) (x t i)‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun t _ ↦ by
      split_ifs; exacts [Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hβ t) (sq_nonneg _), le_rfl]
  have hreg_star : (∑ t : Fin T, if t.1 < k.1 then
      ∑ i ∈ rowSet M t, β t * ‖fParam θStar (x t i) - fParam (θHat t) (x t i)‖ ^ 2 else 0) =
      ∑ t : Fin T, if t.1 < k.1 then
        ∑ i ∈ rowSet M t, β t * ‖directDiff (fParam (θHat t)) fStar g t (x₁ i ω)‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      split_ifs
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hfStar, hx t i, directDiff_eq, ← norm_neg (fParam (θHat t) _ - fStar _)]; simp [neg_sub]
      · rfl
  have h2 := mul_le_mul_of_nonneg_left
    (show β k * (∑ i : Fin m, ‖fParam (θHat k) (x k i) - y k i‖ ^ 2 -
        ∑ i : Fin m, ‖fParam θStar (x k i) - y k i‖ ^ 2) ≤
      ∑ t : Fin T, if t.1 < k.1 then
        ∑ i ∈ rowSet M t, β t * ‖directDiff (fParam (θHat t)) fStar g t (x₁ i ω)‖ ^ 2 else 0 by
      rw [← hreg_star]; linarith)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hsub := two_mul_beta_data_diff (β k) (fParam (θHat k)) fStar g x₁ x v y ω k (hy k) (hx k)
  rw [hfStar] at h2; rw [hsub] at h2
  have hrow : ∑ i ∈ rowSet M k, β k * ‖directDiff (fParam (θHat k)) fStar g k (x₁ i ω)‖ ^ 2 ≤
      β k * ∑ i : Fin m, ‖directDiff (fParam (θHat k)) fStar g k (x₁ i ω)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (hβ k) (sq_nonneg _)
  linarith

/-- Deterministic recurrence reduction for task-wise knowledge distillation matching `f_{\hat{θ}_t}`
(`eq:obj-distill2` and `eq:reg-recurrence2`), replacing `fParam (θHat t)` by `fStar` whenever
`MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω < 0`. -/
lemma distillTask_empirical_bound {Ω : Type*} {d_x d_y T m p : ℕ} (hT : 0 < T)
    (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ) (hβ : ∀ t, 0 ≤ β t)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (θHat : Fin T → EuclideanSpace ℝ (Fin p)) (θStar : EuclideanSpace ℝ (Fin p)) (ω : Ω)
    (hmin : ∀ k : Fin T, IsGlobalMinimizer (distillTaskObj M β fParam x y θHat k) Θ (θHat k))
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ t i, y t i = fStar (x t i) + v t i ω)
    (hx : ∀ t i, x t i = trajMap g t (x₁ i ω)) :
    ∑ t : Fin T, ∑ i ∈ rowSet M t,
      β t * ‖directDiff (fParam (θHat ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
        fStar g t (x₁ i ω)‖ ^ 2 ≤
      ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t *
        MtTerm 2 g fStar (if 0 ≤ MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω then
          fParam (θHat t) else fStar) x₁ v t ω := by
  have hT1 : T - 1 < T := Nat.sub_lt hT Nat.one_pos; let kLast : Fin T := ⟨T - 1, hT1⟩
  let a : Fin T → ℝ := fun t ↦
    ∑ i ∈ rowSet M t, β t * ‖directDiff (fParam (θHat t)) fStar g t (x₁ i ω)‖ ^ 2
  let c : Fin T → ℝ := fun t ↦ β t * MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω
  let f' : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y) := fun t ↦
    if 0 ≤ MtTerm 2 g fStar (fParam (θHat t)) x₁ v t ω then fParam (θHat t) else fStar
  let c' : Fin T → ℝ := fun t ↦ β t * MtTerm 2 g fStar (f' t) x₁ v t ω
  have hunroll := sum_le_pow_three_of_le_add_two_mul_sum a c
    (distillTask_step_le M β hβ Θ fParam fStar g x₁ x v y θHat θStar ω hmin hstar hfStar hy hx)
    (T - 1) (Nat.sub_le T 1)
  have hopt := ((isGlobalMinimizer_def _ _ _).mp (hmin kLast)).2 θStar hstar
  rw [distillTaskObj_def, distillTaskObj_def, hfStar] at hopt
  have hcore := distill_step_core M β hβ (fParam (θHat kLast)) fStar
    (fun t ↦ fParam (θHat t)) g x₁ x v y ω hy hx kLast hopt
  have hsplit_lhs : ∑ t : Fin T, ∑ i ∈ rowSet M t,
        β t * ‖directDiff (fParam (θHat kLast)) fStar g t (x₁ i ω)‖ ^ 2 =
      ∑ i ∈ rowSet M kLast,
        β kLast * ‖directDiff (fParam (θHat kLast)) fStar g kLast (x₁ i ω)‖ ^ 2 +
      ∑ t : Fin T, if t.1 < kLast.1 then ∑ i ∈ rowSet M t,
        β t * ‖directDiff (fParam (θHat kLast)) fStar g t (x₁ i ω)‖ ^ 2 else 0 := by
    rw [← prefixSum_last hT, prefixSum_succ hT1]
  have hc_le : ∀ t, c t ≤ c' t := fun t ↦ by
    dsimp [c, c', f']; split_ifs with ht
    · exact le_rfl
    · rw [MtTerm_self, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hβ t) (le_of_not_ge ht)
  have hc'_nonneg : ∀ t, 0 ≤ c' t := fun t ↦ by
    dsimp [c', f']; split_ifs with ht; exacts [mul_nonneg (hβ t) ht, by rw [MtTerm_self, mul_zero]]
  have hsplit_rhs : ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t * MtTerm 2 g fStar (f' t) x₁ v t ω =
      c' kLast + ∑ t : Fin T, if t.1 < T - 1 then (4 : ℝ) ^ (T - 1 - t.1) * c' t else 0 := by
    rw [show (∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t * MtTerm 2 g fStar (f' t) x₁ v t ω) =
        ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * c' t from
        Finset.sum_congr rfl fun _ _ ↦ by dsimp [c']; ring,
      ← prefixSum_last hT, prefixSum_succ hT1]
    simp only [tsub_self, pow_zero, one_mul]; rfl
  have hbound_mid : ∑ t : Fin T, ∑ i ∈ rowSet M t,
        β t * ‖directDiff (fParam (θHat kLast)) fStar g t (x₁ i ω)‖ ^ 2 ≤
      c kLast + 4 * ∑ t : Fin T, if t.1 < T - 1 then (3 : ℝ) ^ (T - 1 - 1 - t.1) * c t else 0 := by
    have hunroll' := mul_le_mul_of_nonneg_left hunroll (by norm_num : (0 : ℝ) ≤ 4)
    change ∑ t, (if t.1 < kLast.1 then a t else 0) ≤ _ at hunroll; linarith
  have hbound_pow : c kLast +
        4 * ∑ t : Fin T, (if t.1 < T - 1 then (3 : ℝ) ^ (T - 1 - 1 - t.1) * c t else 0) ≤
      c' kLast + ∑ t : Fin T, if t.1 < T - 1 then (4 : ℝ) ^ (T - 1 - t.1) * c' t else 0 := by
    refine add_le_add (hc_le kLast) ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with ht
    · have hpow : (3 : ℝ) ^ (T - 1 - 1 - t.1) ≤ (4 : ℝ) ^ (T - 1 - 1 - t.1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc 4 * ((3 : ℝ) ^ (T - 1 - 1 - t.1) * c t)
          ≤ 4 * ((3 : ℝ) ^ (T - 1 - 1 - t.1) * c' t) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hc_le t) (by positivity)) (by norm_num)
        _ ≤ 4 * ((4 : ℝ) ^ (T - 1 - 1 - t.1) * c' t) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (hc'_nonneg t)) (by norm_num)
        _ = (4 : ℝ) ^ (T - 1 - t.1) * c' t := by
            rw [show T - 1 - t.1 = (T - 1 - 1 - t.1) + 1 by omega, pow_succ']; ring
    · norm_num
  exact hbound_mid.trans (hbound_pow.trans hsplit_rhs.symm.le)

/-- Deterministic empirical bound for data-dependent weights `wTilde ≥ 1`
(`eq:general-cl-dependent-weight`). -/
lemma dependentWeights_empirical_bound {Ω : Type*} {d_x d_y T m p : ℕ}
    (M : Finset (Fin T × Fin m)) (wTilde : Fin T → ℝ) (hw : ∀ t, 1 ≤ wTilde t)
    (reg : EuclideanSpace ℝ (Fin p) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    {θHat θStar : EuclideanSpace ℝ (Fin p)} {ω : Ω}
    (hmin : IsGlobalMinimizer (weightedReplayObj M wTilde 0 reg fParam x y) Θ θHat)
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ q ∈ M, y q.1 q.2 = fStar (x q.1 q.2) + v q.1 q.2 ω)
    (hx : ∀ q ∈ M, x q.1 q.2 = trajMap g q.1 (x₁ q.2 ω)) :
    (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
      ‖directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 ≤
        2 * MTerm M (fun _ ↦ 1) g fStar (fParam θHat) x₁ v ω +
          (16 / (T : ℝ)) * ∑ q ∈ M, ((wTilde q.1 - 1) ^ 2 / (taskSampleCount M q.1 : ℝ)) *
            ‖v q.1 q.2 ω‖ ^ 2 := by
  let G : Fin T × Fin m → EuclideanSpace ℝ (Fin d_y) :=
    fun q ↦ directDiff (fParam θHat) fStar g q.1 (x₁ q.2 ω)
  let V : Fin T × Fin m → EuclideanSpace ℝ (Fin d_y) := fun q ↦ v q.1 q.2 ω
  have hpt0 :=
    replay_pointwise_bound M wTilde 0 reg Θ fParam fStar g x₁ x v y hmin hstar hfStar hy hx
  rw [MTerm_def, mul_zero, zero_mul, add_zero] at hpt0
  have hsplit : (1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
        (4 * inner ℝ (V q) (G q) - ‖G q‖ ^ 2) =
      2 * ((1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
        (2 * inner ℝ (V q) (G q))) -
      (1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2 := by
    rw [mul_left_comm, ← mul_sub]; congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbase : (1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2 ≤
      (1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
        (2 * inner ℝ (V q) (G q)) := by change _ ≤ _ at hpt0; rw [hsplit] at hpt0; linarith
  have h4 := mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 4)
  have hpt : ∀ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * (4 * ‖G q‖ ^ 2) ≤
      4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) := fun q _ ↦ by
    have hm : 1 * ((1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) ≤
        wTilde q.1 * ((1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hw q.1) (by positivity)
    calc (1 / (taskSampleCount M q.1 : ℝ)) * (4 * ‖G q‖ ^ 2)
        = 4 * (1 * ((1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2)) := by ring
      _ ≤ 4 * (wTilde q.1 * ((1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) := by ring
  have hyoung : ∀ q ∈ M, 4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
        (2 * inner ℝ (V q) (G q))) ≤ (1 / (taskSampleCount M q.1 : ℝ)) *
        (8 * inner ℝ (V q) (G q) + ‖G q‖ ^ 2 + 16 * (wTilde q.1 - 1) ^ 2 * ‖V q‖ ^ 2) :=
    fun q _ ↦ by
      have hsq : 0 ≤ ‖G q - (4 * (wTilde q.1 - 1)) • V q‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm] at hsq
      have h1 : 8 * wTilde q.1 * inner ℝ (V q) (G q) ≤
          8 * inner ℝ (V q) (G q) + ‖G q‖ ^ 2 + 16 * (wTilde q.1 - 1) ^ 2 * ‖V q‖ ^ 2 := by linarith
      calc 4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * (2 * inner ℝ (V q) (G q)))
          = (1 / (taskSampleCount M q.1 : ℝ)) * (8 * wTilde q.1 * inner ℝ (V q) (G q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hT_nonneg : 0 ≤ (1 / (T : ℝ)) := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hL : (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * (4 * ‖G q‖ ^ 2) ≤
      4 * ((1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) := by
    calc (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * (4 * ‖G q‖ ^ 2)
        ≤ (1 / (T : ℝ)) * ∑ q ∈ M, 4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hT_nonneg
      _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
  have hR : 4 * ((1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
        (2 * inner ℝ (V q) (G q))) ≤ (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
        (8 * inner ℝ (V q) (G q) + ‖G q‖ ^ 2 + 16 * (wTilde q.1 - 1) ^ 2 * ‖V q‖ ^ 2) := by
    calc 4 * ((1 / (T : ℝ)) * ∑ q ∈ M, (wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
          (2 * inner ℝ (V q) (G q)))
        = (1 / (T : ℝ)) * ∑ q ∈ M, 4 * ((wTilde q.1 / (taskSampleCount M q.1 : ℝ)) *
            (2 * inner ℝ (V q) (G q))) := by rw [mul_left_comm, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hyoung) hT_nonneg
  have hsum_comb := hL.trans (h4.trans hR)
  have hM_eq : 2 * MTerm M (fun _ ↦ 1) g fStar (fParam θHat) x₁ v ω +
        (16 / (T : ℝ)) * ∑ q ∈ M, ((wTilde q.1 - 1) ^ 2 / (taskSampleCount M q.1 : ℝ)) * ‖V q‖ ^ 2 -
      (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * ‖G q‖ ^ 2 =
      (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
        (8 * inner ℝ (V q) (G q) + ‖G q‖ ^ 2 + 16 * (wTilde q.1 - 1) ^ 2 * ‖V q‖ ^ 2) -
      (1 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * (4 * ‖G q‖ ^ 2) := by
    simp only [MTerm_def, mul_left_comm (2 : ℝ) (1 / (T : ℝ)), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Population-to-empirical recovery reduction for data-dependent weights
`1 ≤ wTilde t ≤ 1 + Δ` (`eq:general-cl-dependent-weight`). -/
lemma dependentWeights_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T m p : ℕ}
    (M : Finset (Fin T × Fin m)) (wTilde : Fin T → ℝ) {Δ : ℝ}
    (hw : ∀ t, 1 ≤ wTilde t ∧ wTilde t ≤ 1 + Δ) (reg : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    {θHat θStar : EuclideanSpace ℝ (Fin p)} {C : ℝ} {ω : Ω}
    (hmin : IsGlobalMinimizer (weightedReplayObj M wTilde 0 reg fParam x y) Θ θHat)
    (hstar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    (hy : ∀ q ∈ M, y q.1 q.2 = fStar (x q.1 q.2) + v q.1 q.2 ω)
    (hx : ∀ q ∈ M, x q.1 q.2 = trajMap g q.1 (x₁ q.2 ω))
    (hn : ∀ t, 0 < taskSampleCount M t) (hC : 1 < C) :
    weightedRecoveryError (fun _ ↦ 1) g fStar (fParam θHat) x₁₀ μ ≤
      QTerm M (fun _ ↦ 1) g fStar (fParam θHat) x₁₀ x₁ μ C ω +
        2 * C * MTerm M (fun _ ↦ 1) g fStar (fParam θHat) x₁ v ω +
        (16 * C * Δ ^ 2 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
          ‖v q.1 q.2 ω‖ ^ 2 := by
  have hCemp := mul_le_mul_of_nonneg_left
    (dependentWeights_empirical_bound M wTilde (fun t ↦ (hw t).1) reg Θ fParam fStar g
      x₁ x v y hmin hstar hfStar hy hx)
    (by linarith : 0 ≤ C)
  have hQ := QTerm_eq_sub M (fun _ ↦ 1) g fStar (fParam θHat) x₁₀ x₁ μ C ω
  have hpop : weightedRecoveryError (fun _ ↦ 1) g fStar (fParam θHat) x₁₀ μ =
      (1 / (T : ℝ)) * ∑ q ∈ M, ((1 : ℝ) / (taskSampleCount M q.1 : ℝ)) *
        (∫ ω', ‖directDiff (fParam θHat) fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) := by
    rw [weightedRecoveryError_def, sum_mem_div_count_mul (M := M) (c := fun _ ↦ 1)
      (E := fun t ↦ ∫ ω', ‖directDiff (fParam θHat) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by simp [hn t]
  have hsum_v : C * ((16 / (T : ℝ)) * ∑ q ∈ M,
        ((wTilde q.1 - 1) ^ 2 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2) ≤
      (16 * C * Δ ^ 2 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
        ‖v q.1 q.2 ω‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hsq : (wTilde q.1 - 1) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀
      (sub_nonneg.mpr (hw q.1).1) (sub_le_iff_le_add'.mpr (hw q.1).2) 2
    calc C * (16 / (T : ℝ) * (((wTilde q.1 - 1) ^ 2 / (taskSampleCount M q.1 : ℝ)) *
          ‖v q.1 q.2 ω‖ ^ 2))
        = (wTilde q.1 - 1) ^ 2 * (16 * C / (T : ℝ) *
            ((1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2)) := by ring
      _ ≤ Δ ^ 2 * (16 * C / (T : ℝ) *
            ((1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  linarith

end DeterministicReductions

end Papers.arxiv_2604_17578
