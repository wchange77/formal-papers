module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, Benjamin Unger,
   "Certified machine learning: A posteriori error estimation for physics-informed neural
   networks", arXiv:2203.17055 (v1), https://arxiv.org/abs/2203.17055, DOI:
   https://doi.org/10.1109/IJCNN55064.2022.9892569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17055.Defs
public import Papers.arxiv_2203_17055.APosterioriError
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadrature Bounds, Smooth Residuals, and PINN Loss Functionals

Formalization of Sections III–V of Hillebrecht & Unger (`arXiv:2203.17055v1`), covering:

1. **Composite trapezoidal rule error bound** (`lemma::trpz_rule`): exact identification of
   `trapezoidalErrorApprox` with `Real.exp (L * t) * trapezoidal_integral`, the quadrature error
   estimate `errorIntegral_le_trapezoidalErrorApprox_add`, and Lemma 3.5 (`lemma_trpz_rule`).
2. **Smooth residual envelope** (`eq::delta_construction`): pointwise upper bounds, strict
   inequality for $\mu \neq 0$, $C^3$ regularity on $\mathbb{T}$ for Hilbert-space residuals, and
   non-negativity of the empirical collocation residual
   $\overline{\|\mathcal{R}_{\hat{\varphi}}\|}$.
3. **PINN loss functionals** (`eq::Ldata`, `eq::Lphys`): non-negativity of data, physics, and
   total losses, specialization to $\eta \equiv 1$, and exact characterization of zero total loss.
4. **A priori error indicators and subinterval selection** (`eq::contr_E_I`, `eq::N_SI`): exact
   integral evaluation for $E_{\mathrm{ML}}^{\mathrm{exp}}$, the subinterval count guarantee
   $N_{\mathrm{SI}}$, and the $E_{\mathrm{init}} + E_{\mathrm{PI}}$ decomposition.

## Main declarations

- `Papers.arxiv_2203_17055.trapezoidalErrorApprox_eq_trapezoidal_integral`
- `Papers.arxiv_2203_17055.errorIntegral_le_trapezoidalErrorApprox_add`
- `Papers.arxiv_2203_17055.lemma_trpz_rule`
- `Papers.arxiv_2203_17055.norm_le_smoothResidualBound`
- `Papers.arxiv_2203_17055.norm_lt_smoothResidualBound`
- `Papers.arxiv_2203_17055.contDiffOn_smoothResidualBound`
- `Papers.arxiv_2203_17055.pinnDataLoss_nonneg`
- `Papers.arxiv_2203_17055.pinnPhysicsLoss_nonneg`
- `Papers.arxiv_2203_17055.pinnTotalLoss_nonneg`
- `Papers.arxiv_2203_17055.pinnPhysicsLoss_one_eq`
- `Papers.arxiv_2203_17055.pinnTotalLoss_eq_zero_iff`
- `Papers.arxiv_2203_17055.expectedMLError_eq_bound`
- `Papers.arxiv_2203_17055.trapezoidalIntegrationError_le_of_requiredSubintervals`
- `Papers.arxiv_2203_17055.norm_predictionError_le_init_add_pi`
-/

public section

namespace Papers.arxiv_2203_17055

open Set Finset MeasureTheory intervalIntegral

/-! ### Composite trapezoidal rule error bound (Lemma 3.5) -/

/-- The composite trapezoidal rule approximation $\hat{I}_n(t, \delta)$ equals
$\mathrm{e}^{Lt}$ times Mathlib's `trapezoidal_integral` of $s \mapsto \mathrm{e}^{-Ls}\delta(s)$
on $[0, t]$ with $n$ subintervals. -/
theorem trapezoidalErrorApprox_eq_trapezoidal_integral (L : ℝ) (δ : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (t : ℝ) :
    trapezoidalErrorApprox L δ n t =
      Real.exp (L * t) * trapezoidal_integral (fun s => Real.exp (-L * s) * δ s) n 0 t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht_eq : (0 : ℝ) + (n : ℝ) * (t / (n : ℝ)) = t := by field
  have hsum :
      trapezoidal_integral (fun s => Real.exp (-L * s) * δ s) n 0 t =
        ∑ i ∈ range n,
          trapezoidal_integral (fun s => Real.exp (-L * s) * δ s) 1
            (0 + (i : ℝ) * (t / (n : ℝ))) (0 + ((i : ℝ) + 1) * (t / (n : ℝ))) := by
    conv_lhs => rw [← ht_eq]
    exact (sum_trapezoidal_integral_adjacent_intervals hn).symm
  rw [trapezoidalErrorApprox_def, hsum, mul_comm (t / (2 * (n : ℝ))) (Real.exp (L * t)), mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trapezoidal_integral_one]
  have hdiff :
      ((0 + ((i : ℝ) + 1) * (t / (n : ℝ))) - (0 + (i : ℝ) * (t / (n : ℝ)))) / 2 =
        t / (2 * (n : ℝ)) := by
    field
  rw [hdiff, add_comm (Real.exp _ * δ _)]
  congr 1
  have harg1 :
      (0 : ℝ) + ((i : ℝ) + 1) * (t / (n : ℝ)) = ((i + 1 : ℕ) : ℝ) / (n : ℝ) * t := by
    push_cast
    ring
  have harg0 : (0 : ℝ) + (i : ℝ) * (t / (n : ℝ)) = (i : ℝ) / (n : ℝ) * t := by ring
  rw [harg1, harg0]
  ring_nf

/-- Rescaling identity $I(t, \delta) = \mathrm{e}^{Lt} \int_0^t \mathrm{e}^{-Ls} \delta(s)\,ds$. -/
private lemma errorIntegral_eq_exp_mul_integral (L : ℝ) (δ : ℝ → ℝ) (t : ℝ) :
    errorIntegral L δ t =
      Real.exp (L * t) * ∫ s in (0 : ℝ)..t, Real.exp (-L * s) * δ s := by
  rw [errorIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hexp : Real.exp (L * (t - s)) = Real.exp (L * t) * Real.exp (-L * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_assoc]

/-- Two-fold `iteratedDerivWithin` agrees on an open-interior closed subinterval `[0, t] ⊆ T`
whenever `g` is $C^2$ on `T` and `0 < t`. -/
private lemma iteratedDerivWithin_two_eq_of_Icc {g : ℝ → ℝ} {tf : WithTop ℝ} {t x : ℝ}
    (ht : t ∈ timeInterval tf) (ht_pos : 0 < t)
    (hg : ContDiffOn ℝ 2 g (timeInterval tf)) (hx : x ∈ Icc (0 : ℝ) t) :
    iteratedDerivWithin 2 g (Icc (0 : ℝ) t) x = iteratedDerivWithin 2 g (timeInterval tf) x := by
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) t) := uniqueDiffOn_Icc ht_pos
  have hudT : UniqueDiffOn ℝ (timeInterval tf) := by
    cases tf with
    | top =>
      rw [timeInterval_top]
      exact uniqueDiffOn_Ici 0
    | coe T =>
      rw [timeInterval_coe]
      exact uniqueDiffOn_Ico 0 T
  have hdf : DifferentiableOn ℝ g (timeInterval tf) := hg.differentiableOn two_ne_zero
  have hddf : DifferentiableOn ℝ (derivWithin g (timeInterval tf)) (timeInterval tf) := by
    rw [← iteratedDerivWithin_one]
    exact hg.differentiableOn_iteratedDerivWithin (by norm_cast) hudT
  have h1 :
      EqOn (derivWithin g (Icc (0 : ℝ) t)) (derivWithin g (timeInterval tf)) (Icc (0 : ℝ) t) :=
    fun y hy => derivWithin_subset hsub (hud y hy) (hdf y (hsub hy))
  simp only [iteratedDerivWithin_succ', iteratedDerivWithin_zero]
  rw [derivWithin_congr h1 (h1 hx)]
  exact derivWithin_subset hsub (hud x hx) (hddf x (hsub hx))

/-- Quadrature error bound for the composite trapezoidal approximation $\hat{I}_n(t, \delta)$
of $I(t, \delta)$ on $[0, t] \subseteq \mathbb{T}$ when $\delta \in C^3(\mathbb{T}, \mathbb{R})$
and $\|\frac{\mathrm{d}^2}{\mathrm{d}s^2}(\mathrm{e}^{-Ls}\delta(s))\| \le K$ on $\mathbb{T}$. -/
theorem errorIntegral_le_trapezoidalErrorApprox_add {L K t : ℝ} {δ : ℝ → ℝ} {n : ℕ}
    {tf : WithTop ℝ} (ht : t ∈ timeInterval tf) (hn : 0 < n)
    (hδ : ContDiffOn ℝ 3 δ (timeInterval tf))
    (hK : ∀ s ∈ timeInterval tf,
      ‖iteratedDerivWithin 2 (fun u => Real.exp (-L * u) * δ u) (timeInterval tf) s‖ ≤ K) :
    errorIntegral L δ t ≤
      trapezoidalErrorApprox L δ n t + trapezoidalIntegrationError L K n t := by
  have ht0 : 0 ≤ t := (mem_timeInterval_iff.mp ht).1
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  let g : ℝ → ℝ := fun s => Real.exp (-L * s) * δ s
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  have hg_c2_T : ContDiffOn ℝ 2 g (timeInterval tf) := by
    have hexp : ContDiff ℝ 2 (fun s : ℝ => Real.exp (-L * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact hexp.contDiffOn.mul (hδ.of_le (by norm_num))
  have hK0 : 0 ≤ K :=
    (norm_nonneg _).trans (hK 0 (hsub ⟨le_rfl, ht0⟩))
  have hg_pp : ∀ x, |iteratedDerivWithin 2 g (uIcc (0 : ℝ) t) x| ≤ K := by
    rw [uIcc_of_le ht0]
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) t
    · rw [iteratedDerivWithin_two_eq_of_Icc ht ht_pos hg_c2_T hx, ← Real.norm_eq_abs]
      exact hK x (hsub hx)
    · rw [iteratedDerivWithin_succ,
        derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]), abs_zero]
      exact hK0
  have htrap := trapezoidal_error_le_of_c2 (f := g) (a := 0) (b := t) (ζ := K)
    (uIcc_of_le ht0 ▸ hg_c2_T.mono hsub) hg_pp hn
  rw [abs_of_nonneg (sub_nonneg.mpr ht0), sub_zero] at htrap
  have hdiff :
      errorIntegral L δ t - trapezoidalErrorApprox L δ n t =
        Real.exp (L * t) * (-trapezoidal_error g n 0 t) := by
    rw [errorIntegral_eq_exp_mul_integral, trapezoidalErrorApprox_eq_trapezoidal_integral L δ hn t,
      trapezoidal_error]
    ring
  have hbound :
      errorIntegral L δ t - trapezoidalErrorApprox L δ n t ≤
        trapezoidalIntegrationError L K n t := by
    rw [hdiff, trapezoidalIntegrationError_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      -trapezoidal_error g n 0 t ≤ |trapezoidal_error g n 0 t| := neg_le_abs _
      _ ≤ t ^ 3 * K / (12 * (n : ℝ) ^ 2) := htrap
      _ = K * t ^ 3 / (12 * (n : ℝ) ^ 2) := by ring
  linarith

/-- **Lemma 3.5** (`lemma::trpz_rule`): Assume $f$ satisfies the Lipschitz condition with constant
$L > 0$, $x$ solves the IVP on $\mathbb{T}$, $\hat{x}$ is $C^1$ on $\mathbb{T}$,
$\delta \in C^3(\mathbb{T}, \mathbb{R})$ upper-bounds $\|\mathcal{R}_{\hat{\varphi}}(s)\|$ on
$\mathbb{T}$, and $\|\frac{\mathrm{d}^2}{\mathrm{d}s^2}(\mathrm{e}^{-Ls}\delta(s))\| \le K$ on
$\mathbb{T}$. Then for every $t \in \mathbb{T}$ and $n \ge 1$,
$$\|\hat{x}(t) - x(t)\| \le \mathrm{e}^{Lt}\|x_0 - \hat{x}(0)\| + \hat{I}_n(t, \delta) +
E_{\mathrm{Int}}.$$ -/
theorem lemma_trpz_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L K t : ℝ} {f : ℝ → E → E} {x₀ : E} {x xhat : ℝ → E} {δ : ℝ → ℝ}
    {n : ℕ} {tf : WithTop ℝ}
    (hf : IsLipschitzRHS tf f L) (hx : IsODESolution tf f x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ : ContDiffOn ℝ 3 δ (timeInterval tf))
    (hδ_bound : ∀ s ∈ timeInterval tf, ‖odeResidual f xhat s‖ ≤ δ s)
    (hK : ∀ s ∈ timeInterval tf,
      ‖iteratedDerivWithin 2 (fun u => Real.exp (-L * u) * δ u) (timeInterval tf) s‖ ≤ K)
    (ht : t ∈ timeInterval tf) (hn : 0 < n) :
    ‖xhat t - x t‖ ≤
      Real.exp (L * t) * ‖x₀ - xhat 0‖ +
        trapezoidalErrorApprox L δ n t + trapezoidalIntegrationError L K n t := by
  have h_err := thm_core_result hf hx hxhat hδ.continuousOn hδ_bound t ht
  have hint := errorIntegral_le_trapezoidalErrorApprox_add ht hn hδ hK
  rw [norm_sub_rev]
  rw [predictionError_apply] at h_err
  linarith

/-! ### Smooth residual upper bound (`eq::delta_construction`) -/

/-- The smooth envelope $\delta(t) = \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$ is non-negative. -/
theorem smoothResidualBound_nonneg {E : Type*} [Norm E] (R : ℝ → E) (μ t : ℝ) :
    0 ≤ smoothResidualBound R μ t := by
  rw [smoothResidualBound_def]
  exact Real.sqrt_nonneg _

/-- For $\mu = 0$, the smooth residual envelope coincides with $\|\mathcal{R}(t)\|$. -/
@[simp]
theorem smoothResidualBound_zero {E : Type*} [SeminormedAddCommGroup E] (R : ℝ → E) (t : ℝ) :
    smoothResidualBound R 0 t = ‖R t‖ := by
  rw [smoothResidualBound_def]
  simp [Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise upper bound $\|\mathcal{R}(t)\| \le \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$. -/
theorem norm_le_smoothResidualBound {E : Type*} [SeminormedAddCommGroup E] (R : ℝ → E) (μ t : ℝ) :
    ‖R t‖ ≤ smoothResidualBound R μ t := by
  rw [smoothResidualBound_def]
  calc
    ‖R t‖ = Real.sqrt (‖R t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (R t))).symm
    _ ≤ Real.sqrt (‖R t‖ ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])

/-- Strict pointwise upper bound $\|\mathcal{R}(t)\| < \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$
whenever $\mu \neq 0$. -/
theorem norm_lt_smoothResidualBound {E : Type*} [SeminormedAddCommGroup E] (R : ℝ → E) {μ : ℝ}
    (hμ : μ ≠ 0) (t : ℝ) :
    ‖R t‖ < smoothResidualBound R μ t := by
  rw [smoothResidualBound_def]
  calc
    ‖R t‖ = Real.sqrt (‖R t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (R t))).symm
    _ < Real.sqrt (‖R t‖ ^ 2 + μ ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hμ])

/-- If $\mathcal{R} : \mathbb{R} \to \mathbb{R}^n$ is $C^3$ on $\mathbb{T}$ and $\mu \neq 0$,
then $\delta(t) = \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$ is $C^3$ on $\mathbb{T}$. -/
theorem contDiffOn_smoothResidualBound {n : ℕ} {tf : WithTop ℝ}
    {R : ℝ → EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hμ : μ ≠ 0)
    (hR : ContDiffOn ℝ 3 R (timeInterval tf)) :
    ContDiffOn ℝ 3 (smoothResidualBound R μ) (timeInterval tf) := by
  have hsq_eq :
      (fun t => ‖R t‖ ^ 2 + μ ^ 2) = fun t => inner ℝ (R t) (R t) + μ ^ 2 := by
    ext t
    rw [real_inner_self_eq_norm_sq]
  have hinner : ContDiffOn ℝ 3 (fun t => ‖R t‖ ^ 2 + μ ^ 2) (timeInterval tf) := by
    rw [hsq_eq]
    exact (hR.inner ℝ hR).add contDiffOn_const
  have hne : ∀ t ∈ timeInterval tf, ‖R t‖ ^ 2 + μ ^ 2 ≠ 0 := fun t _ =>
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hμ))
  have h_eq : smoothResidualBound R μ = fun t => Real.sqrt (‖R t‖ ^ 2 + μ ^ 2) := by
    ext t
    exact smoothResidualBound_def R μ t
  rw [h_eq]
  exact hinner.sqrt hne

/-- The empirical average residual $\overline{\|\mathcal{R}_{\hat{\varphi}}\|}$ over
collocation points is non-negative. -/
theorem meanCollocationResidual_nonneg {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (R : ℝ → E) (Y : Finset ι) (tOf : ι → ℝ) :
    0 ≤ meanCollocationResidual R Y tOf := by
  rw [meanCollocationResidual_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-! ### PINN training loss functionals (`eq::Ldata`, `eq::Lphys`) -/

/-- The supervised data loss $\mathcal{L}_{\mathrm{data}}(\omega)$ is non-negative. -/
theorem pinnDataLoss_nonneg {E : Type*} [NormedAddCommGroup E] {W ι : Type*}
    (phiHat : ℝ → E → W → E) (Z : Finset ι) (tOf : ι → ℝ)
    (x0Of xOf : ι → E) (ω : W) :
    0 ≤ pinnDataLoss phiHat Z tOf x0Of xOf ω := by
  rw [pinnDataLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The weighted physics-informed collocation loss $\mathcal{L}_{\mathrm{phys}}(\omega)$ is
non-negative whenever the temporal weights $\eta(y.t)$ are non-negative on $Y_{\mathrm{coll}}$. -/
theorem pinnPhysicsLoss_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W ι : Type*} (f : ℝ → E → E) (phiHat : ℝ → E → W → E)
    (η : ℝ → ℝ) (Y : Finset ι) (tOf : ι → ℝ) (x0Of : ι → E) (ω : W)
    (hη : ∀ y ∈ Y, 0 ≤ η (tOf y)) :
    0 ≤ pinnPhysicsLoss f phiHat η Y tOf x0Of ω := by
  rw [pinnPhysicsLoss_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y hy => ?_)
  exact mul_nonneg (hη y hy) (sq_nonneg _)

/-- The total PINN training loss $\mathcal{L}(\omega)$ is non-negative when all weights and
component losses are non-negative. -/
theorem pinnTotalLoss_nonneg {γData γPhys lData lPhys : ℝ}
    (hγData : 0 ≤ γData) (hγPhys : 0 ≤ γPhys) (hlData : 0 ≤ lData) (hlPhys : 0 ≤ lPhys) :
    0 ≤ pinnTotalLoss γData γPhys lData lPhys := by
  rw [pinnTotalLoss_def]
  exact add_nonneg (mul_nonneg hγData hlData) (mul_nonneg hγPhys hlPhys)

/-- Setting $\eta \equiv 1$ recovers the classical unweighted physics-informed collocation loss. -/
theorem pinnPhysicsLoss_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W ι : Type*} (f : ℝ → E → E) (phiHat : ℝ → E → W → E)
    (Y : Finset ι) (tOf : ι → ℝ) (x0Of : ι → E) (ω : W) :
    pinnPhysicsLoss f phiHat (fun _ => 1) Y tOf x0Of ω =
      (1 / (Y.card : ℝ)) *
        ∑ y ∈ Y, ‖odeResidual f (fun t => phiHat t (x0Of y) ω) (tOf y)‖ ^ 2 := by
  simp [pinnPhysicsLoss_def]

/-- For non-empty training and collocation sets with strictly positive weights, the total PINN
loss vanishes if and only if the candidate matches every training datum and has zero ODE residual
at every collocation point. -/
theorem pinnTotalLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W ι₁ ι₂ : Type*} (f : ℝ → E → E) (phiHat : ℝ → E → W → E)
    (η : ℝ → ℝ) (Z : Finset ι₁) (tOfZ : ι₁ → ℝ) (x0OfZ xOfZ : ι₁ → E)
    (Y : Finset ι₂) (tOfY : ι₂ → ℝ) (x0OfY : ι₂ → E) (ω : W)
    {γData γPhys : ℝ} (hZ : Z.Nonempty) (hY : Y.Nonempty)
    (hγData : 0 < γData) (hγPhys : 0 < γPhys) (hη : ∀ y ∈ Y, 0 < η (tOfY y)) :
    pinnTotalLoss γData γPhys
        (pinnDataLoss phiHat Z tOfZ x0OfZ xOfZ ω)
        (pinnPhysicsLoss f phiHat η Y tOfY x0OfY ω) = 0 ↔
      (∀ z ∈ Z, phiHat (tOfZ z) (x0OfZ z) ω = xOfZ z) ∧
      (∀ y ∈ Y, odeResidual f (fun t => phiHat t (x0OfY y) ω) (tOfY y) = 0) := by
  have hdata_nn := pinnDataLoss_nonneg phiHat Z tOfZ x0OfZ xOfZ ω
  have hphys_nn := pinnPhysicsLoss_nonneg f phiHat η Y tOfY x0OfY ω fun y hy => (hη y hy).le
  have hZ_pos : (0 : ℝ) < 1 / (Z.card : ℝ) := by
    have : 0 < Z.card := hZ.card_pos
    positivity
  have hY_pos : (0 : ℝ) < 1 / (Y.card : ℝ) := by
    have : 0 < Y.card := hY.card_pos
    positivity
  constructor
  · intro hzero
    rw [pinnTotalLoss_def,
      add_eq_zero_iff_of_nonneg (mul_nonneg hγData.le hdata_nn) (mul_nonneg hγPhys.le hphys_nn)]
      at hzero
    have hdata0 : pinnDataLoss phiHat Z tOfZ x0OfZ xOfZ ω = 0 :=
      (mul_eq_zero.mp hzero.1).resolve_left hγData.ne'
    have hphys0 : pinnPhysicsLoss f phiHat η Y tOfY x0OfY ω = 0 :=
      (mul_eq_zero.mp hzero.2).resolve_left hγPhys.ne'
    rw [pinnDataLoss_def, mul_eq_zero] at hdata0
    have hsumZ : ∑ z ∈ Z, ‖phiHat (tOfZ z) (x0OfZ z) ω - xOfZ z‖ ^ 2 = 0 :=
      hdata0.resolve_left hZ_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hsumZ
    rw [pinnPhysicsLoss_def, mul_eq_zero] at hphys0
    have hsumY :
        ∑ y ∈ Y, η (tOfY y) * ‖odeResidual f (fun t => phiHat t (x0OfY y) ω) (tOfY y)‖ ^ 2 = 0 :=
      hphys0.resolve_left hY_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (hη y hy).le (sq_nonneg _)] at hsumY
    refine ⟨fun z hz => ?_, fun y hy => ?_⟩
    · have hterm := hsumZ z hz
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hterm
      exact hterm
    · have hterm := mul_eq_zero.mp (hsumY y hy)
      have hsq := hterm.resolve_left (hη y hy).ne'
      rw [sq_eq_zero_iff, norm_eq_zero] at hsq
      exact hsq
  · rintro ⟨hdata, hphys⟩
    rw [pinnTotalLoss_def, pinnDataLoss_def, pinnPhysicsLoss_def]
    have hsumZ : ∑ z ∈ Z, ‖phiHat (tOfZ z) (x0OfZ z) ω - xOfZ z‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun z hz => by simp [hdata z hz]
    have hsumY :
        ∑ y ∈ Y, η (tOfY y) * ‖odeResidual f (fun t => phiHat t (x0OfY y) ω) (tOfY y)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        rw [hphys y hy]
        simp
    rw [hsumZ, hsumY]
    ring

/-! ### A priori expected error, subinterval count $N_{\mathrm{SI}}$, and error split -/

/-- Exact closed-form evaluation of the a priori error bound with constant residual envelope
$\delta(s) \equiv \overline{\|\mathcal{R}_{\hat{\varphi}}\|}$ for $L > 0$. -/
theorem expectedMLError_eq_bound {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    (x₀ xhat₀ : E) (meanRes t : ℝ) :
    expectedMLError L x₀ xhat₀ meanRes t =
      Real.exp (L * t) * ‖x₀ - xhat₀‖ + errorIntegral L (fun _ => meanRes) t := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hderiv :
      ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u => -(Real.exp (L * (t - u)) / L) * meanRes)
          (Real.exp (L * (t - s)) * meanRes) s := by
    intro s _
    have hinner : HasDerivAt (fun u => L * (t - u)) (-L) s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul L
    have hexp : HasDerivAt (fun u => Real.exp (L * (t - u)))
        (Real.exp (L * (t - s)) * (-L)) s :=
      HasDerivAt.exp hinner
    have hquot : HasDerivAt (fun u => -(Real.exp (L * (t - u)) / L))
        (Real.exp (L * (t - s))) s := by
      convert (hexp.div_const L).neg using 1
      field
    exact hquot.mul_const meanRes
  have hint :
      errorIntegral L (fun _ => meanRes) t = (Real.exp (L * t) - 1) * (meanRes / L) := by
    rw [errorIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field
  rw [expectedMLError_def, hint]

/-- Choosing at least $N_{\mathrm{SI}}$ subintervals guarantees the relative quadrature error
bound $E_{\mathrm{Int}} \le \varepsilon E_{\mathrm{ML}}^{\mathrm{exp}}$ (`eq::contr_E_I`,
`eq::N_SI`). -/
theorem trapezoidalIntegrationError_le_of_requiredSubintervals {L K expErr ε t : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hexp : 0 < expErr) (hε : 0 < ε) (hn : 0 < n)
    (hN : requiredSubintervals L K expErr ε t ≤ (n : ℤ)) :
    trapezoidalIntegrationError L K n t ≤ ε * expErr := by
  rw [requiredSubintervals_def, Int.ceil_le] at hN
  set A : ℝ := Real.exp (L * t) * K * t ^ 3 / (12 * expErr * ε)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : A ≤ (n : ℝ) ^ 2 := by
    calc
      A = (Real.sqrt A) ^ 2 := (Real.sq_sqrt hA_nonneg).symm
      _ ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg A]) hN
  have hdenom1 : 0 < 12 * expErr * ε := by positivity
  have hmul : Real.exp (L * t) * K * t ^ 3 ≤ (n : ℝ) ^ 2 * (12 * expErr * ε) :=
    (div_le_iff₀ hdenom1).mp hsq
  have hdenom2 : 0 < 12 * (n : ℝ) ^ 2 := by positivity
  rw [trapezoidalIntegrationError_def]
  have hdiv :
      Real.exp (L * t) * K * t ^ 3 / (12 * (n : ℝ) ^ 2) ≤ ε * expErr := by
    rw [div_le_iff₀ hdenom2]
    linarith [show (n : ℝ) ^ 2 * (12 * expErr * ε) = (ε * expErr) * (12 * (n : ℝ) ^ 2) by ring]
  linarith [show Real.exp (L * t) * (K * t ^ 3 / (12 * (n : ℝ) ^ 2)) =
    Real.exp (L * t) * K * t ^ 3 / (12 * (n : ℝ) ^ 2) by ring]

/-- Decomposition of the a posteriori prediction error bound into initial-condition contribution
$E_{\mathrm{init}}(t)$ and physics-informed ODE residual contribution $E_{\mathrm{PI}}(t)$
(Section V, `HilU22.tex:417`). -/
theorem norm_predictionError_le_init_add_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {L t : ℝ} {x₀ : E} {x xhat : ℝ → E} {δ : ℝ → ℝ}
    (hf : IsLipschitzRHS tf f L) (hx : IsODESolution tf f x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ_bound : ∀ s ∈ timeInterval tf, ‖odeResidual f xhat s‖ ≤ δ s)
    (ht : t ∈ timeInterval tf) :
    ‖x t - xhat t‖ ≤
      initialErrorContribution L x₀ (xhat 0) t + physicsErrorContribution L δ t := by
  have h_err := thm_core_result hf hx hxhat hδ_cont hδ_bound t ht
  rw [initialErrorContribution_def, physicsErrorContribution_def, norm_sub_rev (xhat 0) x₀]
  simpa [predictionError_apply] using h_err

end Papers.arxiv_2203_17055
