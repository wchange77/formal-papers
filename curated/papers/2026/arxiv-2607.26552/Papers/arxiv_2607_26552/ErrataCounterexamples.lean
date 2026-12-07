module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Counterexamples for Un-Normed Condition (II) of Theorem 3.1

Counterexamples documenting why Condition (II) of Theorem 3.1 in Shoji Toyota and Yuto Miyatake,
*Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering*
(`arXiv:2607.26552v1`), requires the norm bound used in Appendix C.

In the printed statement of Theorem 3.1, Condition (II) writes the un-normed inequality
$L(t_{i,j}) \le C_L h^{a+1}$, whereas the proof in Appendix C relies on the norm bound
$\|L(t_{i,j})\| \le C_L h^{a+1}$. Without the norm, the conclusion
$\mu_{t_i} = \mathcal{O}_p(h^{\min(a,b)})$ as $h \to 0$ fails even when every standing assumption
of the paper holds:

1. **One-dimensional counterexample (`d_X = 1`, carrier `ℝ`)**: for the continuous ODE vector field
   `odeField1D _ = 0` with exact flow `exactFlow1D _ x = x`, solver `solver1D _ x = x + 1`,
   observation interval `Δt = 1`, step sizes `stepSize k = 1 / k` (`k ≥ 1`), deterministic
   identity transition `transition1D m ω = 1` on `probMeasure = Measure.dirac ()`, initial mean
   `initPrior1D ω = 0`, and `C_M = C_L = C_μ = 1`, `a = b = 1`, Conditions (I), literal un-normed
   (II), (III), and (IV) all hold, yet `priorMean1D k k ω = -k`, so the rescaled magnitude at
   `t₁ = 1` is `k²`, refuting uniform tightness.
2. **Two-dimensional counterexample (`d_X = 2`, carrier `EuclideanSpace ℝ (Fin 2)`)**: for
   `odeField2D _ = 0`, exact flow `exactFlow2D _ x = x`, solver
   `solver2D _ x = x + EuclideanSpace.single 0 1`, and identity linear transition `transition2D`,
   the local error `localErrorSeq2D k m = -EuclideanSpace.single 0 1` satisfies the componentwise
   inequality `∀ c, localErrorSeq2D k m c ≤ C_L * stepSize k ^ (a + 1)`, while
   `‖priorMean2D k k ω‖ = k`, again refuting uniform tightness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- Shared step-size and probability-space primitives: `stepSize`, `probMeasure`,
  `stepSize_pos`, `stepSize_le_one`, `mul_stepSize_eq_one`, `tendsto_stepSize_atTop`.
- One-dimensional counterexample: `odeField1D`, `exactFlow1D`, `solver1D`, `numState1D`,
  `localError1D`, `localErrorSeq1D`, `transition1D`, `initPrior1D`, `priorMean1D`,
  `continuous_odeField1D`, `exactFlow1D_zero`, `exactFlow1D_add`, `exactFlow1D_hasDerivAt`,
  `conditionI_1D`, `conditionII_unnormed_1D`, `conditionIII_1D`, `conditionIV_1D`,
  `priorMean1D_eq`, `abs_rescaled_priorMean1D_at_obs`,
  `exists_step_prob_rescaled_priorMean1D_eq_one`, `not_tendsto_sup_prob_rescaled_priorMean1D`,
  `not_tendsto_sup_prob_rescaled_priorMean1D_of_pos`, `not_conditionII_normed_1D`,
  `exists_counterexample_1D_unnormed_conditionII`.
- Two-dimensional counterexample: `odeField2D`, `exactFlow2D`, `solver2D`, `numState2D`,
  `localError2D`, `localErrorSeq2D`, `transition2D`, `initPrior2D`, `priorMean2D`,
  `continuous_odeField2D`, `exactFlow2D_zero`, `exactFlow2D_add`, `exactFlow2D_hasDerivAt`,
  `conditionI_2D`, `conditionII_unnormed_2D`, `conditionIII_2D`, `conditionIV_2D`,
  `priorMean2D_eq`, `norm_priorMean2D_at_obs`, `norm_rescaled_priorMean2D_at_obs`,
  `exists_step_prob_rescaled_priorMean2D_eq_one`, `not_tendsto_sup_prob_rescaled_priorMean2D`,
  `not_tendsto_sup_prob_rescaled_priorMean2D_of_pos`, `not_conditionII_normed_2D`,
  `exists_counterexample_2D_unnormed_conditionII`.

## Source correspondence

- Section 1 (Eq. (1)), Section 3 (Eq. (15), Theorem 3.1), and Appendix C (uniform tightness
  formulation of $\mathcal{O}_p$ and normed Condition (II)).
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

section SharedSetup

/-- Step size `h_k = k⁻¹` subdividing the unit observation interval `[0, 1]` into `k` substeps. -/
noncomputable def stepSize (k : ℕ) : ℝ := (k : ℝ)⁻¹

/-- Definitional unfolding of `stepSize`. -/
lemma stepSize_def : stepSize = fun k : ℕ ↦ (k : ℝ)⁻¹ := rfl

/-- Evaluation formula for `stepSize`. -/
@[simp, grind =]
lemma stepSize_apply (k : ℕ) : stepSize k = (k : ℝ)⁻¹ := rfl

/-- For every positive substep count `k ≥ 1`, the step size `stepSize k` is strictly positive. -/
theorem stepSize_pos {k : ℕ} (hk : 1 ≤ k) : 0 < stepSize k := by
  rw [stepSize_apply]
  positivity

/-- For every `k ≥ 1`, the step size `stepSize k` satisfies `stepSize k ≤ 1`. -/
theorem stepSize_le_one {k : ℕ} (hk : 1 ≤ k) : stepSize k ≤ 1 := by
  rw [stepSize_apply]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  exact inv_le_one_of_one_le₀ hk1

/-- For every `k ≥ 1`, `k` steps of size `stepSize k` span the unit observation interval `1`. -/
theorem mul_stepSize_eq_one {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) * stepSize k = 1 := by
  rw [stepSize_apply]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ hk0

/-- The step sizes `stepSize k` converge to `0` as `k → ∞`. -/
theorem tendsto_stepSize_atTop : Tendsto stepSize atTop (𝓝 0) := by
  rw [stepSize_def]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Deterministic probability measure `Measure.dirac ()` on `Unit` hosting deterministic priors. -/
noncomputable def probMeasure : Measure Unit := Measure.dirac ()

/-- Definitional unfolding of `probMeasure`. -/
lemma probMeasure_def : probMeasure = Measure.dirac () := rfl

/-- Evaluation of `probMeasure` on any subset `s : Set Unit`. -/
@[simp, grind =]
lemma probMeasure_apply (s : Set Unit) : probMeasure s = Measure.dirac () s := rfl

/-- `probMeasure` is a probability measure on `Unit`. -/
instance instIsProbabilityMeasureProbMeasure : IsProbabilityMeasure probMeasure := by
  rw [probMeasure_def]
  infer_instance

private lemma dirac_unit_real_univ : probMeasure.real Set.univ = 1 := by
  rw [probMeasure_def]
  exact Measure.dirac_real_apply_of_mem (Set.mem_univ ())

private lemma exists_nat_pos_sq_ge (ε : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ ε ≤ (k : ℝ) ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ε
  let k : ℕ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hk₀k : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right 1 k₀)
  have hk_ge_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  exact ⟨k, hk1, by linarith⟩

private lemma exists_nat_pos_mul_inv_pow_lt_one {C : ℝ} (hC : 0 < C) (a : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ C * ((k : ℝ)⁻¹) ^ (a + 1) < 1 := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt C
  let k : ℕ := max 2 k₀
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (le_max_left 2 k₀)
  have hk_gt : C < (k : ℝ) := lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right 2 k₀))
  have hk_ge_two : (2 : ℝ) ≤ k := by exact_mod_cast le_max_left 2 k₀
  have hpow : (k : ℝ) ≤ (k : ℝ) ^ (a + 1) := by
    have hk_one : (1 : ℝ) ≤ k := by linarith
    calc
      (k : ℝ) = (k : ℝ) ^ 1 := (pow_one (k : ℝ)).symm
      _ ≤ (k : ℝ) ^ (a + 1) := pow_le_pow_right₀ hk_one (Nat.le_add_left 1 a)
  have hinv : ((k : ℝ)⁻¹) ^ (a + 1) < C⁻¹ := by
    rw [inv_pow]
    exact inv_strictAnti₀ (by positivity) (lt_of_lt_of_le hk_gt hpow)
  refine ⟨k, hk1, ?_⟩
  calc
    C * ((k : ℝ)⁻¹) ^ (a + 1) < C * C⁻¹ := mul_lt_mul_of_pos_left hinv hC
    _ = 1 := mul_inv_cancel₀ hC.ne'

private lemma not_tendsto_iSup_eq_one_of_witness (f : ℝ → ℕ → ℝ)
    (hf_bdd : ∀ ε k, f ε k ≤ 1)
    (hf_wit : ∀ ε : ℝ, ∃ k : ℕ, 1 ≤ k ∧ f ε k = 1) :
    ¬ Tendsto (fun ε : ℝ ↦ ⨆ (k : ℕ) (_ : 1 ≤ k), f ε k) atTop (𝓝 0) := by
  have hsup : ∀ ε : ℝ, (⨆ (k : ℕ) (_ : 1 ≤ k), f ε k) = 1 := by
    intro ε
    obtain ⟨k₀, hk₀, hfk₀⟩ := hf_wit ε
    have hge : ∀ k : ℕ, (⨆ (_ : 1 ≤ k), f ε k) ≤ 1 := by
      intro k
      by_cases hk : 1 ≤ k
      · rw [ciSup_pos (f := fun _ : 1 ≤ k ↦ f ε k) hk]
        exact hf_bdd ε k
      · simp [hk]
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⨆ (_ : 1 ≤ k), f ε k) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact hge k⟩
    refine le_antisymm (ciSup_le hge) ?_
    calc
      (1 : ℝ) = f ε k₀ := hfk₀.symm
      _ = ⨆ (_ : 1 ≤ k₀), f ε k₀ := (ciSup_pos (f := fun _ : 1 ≤ k₀ ↦ f ε k₀) hk₀).symm
      _ ≤ ⨆ (k : ℕ) (_ : 1 ≤ k), f ε k := le_ciSup hbdd k₀
  simp_rw [hsup]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h)

end SharedSetup

section Counterexample1D

/-- Continuous zero vector field on `ℝ` (`d_X = 1`). -/
def odeField1D : ℝ → ℝ := fun _ ↦ 0

/-- Definitional unfolding of `odeField1D`. -/
lemma odeField1D_def : odeField1D = fun _ : ℝ ↦ (0 : ℝ) := rfl

/-- Evaluation formula for `odeField1D`. -/
@[simp, grind =]
lemma odeField1D_apply (x : ℝ) : odeField1D x = 0 := rfl

/-- The vector field `odeField1D` is continuous on `ℝ`. -/
theorem continuous_odeField1D : Continuous odeField1D := by
  rw [odeField1D_def]
  exact continuous_const

/-- Exact time-`h` flow of `dx/dt = odeField1D (x(t))` on `ℝ`. -/
def exactFlow1D : ℝ → ℝ → ℝ := fun _ x ↦ x

/-- Definitional unfolding of `exactFlow1D`. -/
lemma exactFlow1D_def : exactFlow1D = fun (_ : ℝ) (x : ℝ) ↦ x := rfl

/-- Evaluation formula for `exactFlow1D`. -/
@[simp, grind =]
lemma exactFlow1D_apply (h x : ℝ) : exactFlow1D h x = x := rfl

/-- The exact 1D flow fixes every point at time `0`. -/
theorem exactFlow1D_zero (x : ℝ) : exactFlow1D 0 x = x := rfl

/-- The exact 1D flow satisfies the flow group law `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem exactFlow1D_add (s t x : ℝ) :
    exactFlow1D (s + t) x = exactFlow1D s (exactFlow1D t x) := rfl

/-- For every initial point `x₀`, `s ↦ exactFlow1D s x₀` solves `dx/dt = odeField1D (x(t))`. -/
theorem exactFlow1D_hasDerivAt (x₀ t : ℝ) :
    HasDerivAt (fun s ↦ exactFlow1D s x₀) (odeField1D (exactFlow1D t x₀)) t := by
  simpa using hasDerivAt_const t x₀

/-- Constant-bias numerical one-step solver `ψ_h(x) = x + 1` on `ℝ`. -/
def solver1D : ℝ → ℝ → ℝ := fun _ x ↦ x + 1

/-- Definitional unfolding of `solver1D`. -/
lemma solver1D_def : solver1D = fun (_ : ℝ) (x : ℝ) ↦ x + 1 := rfl

/-- Evaluation formula for `solver1D`. -/
@[simp, grind =]
lemma solver1D_apply (h x : ℝ) : solver1D h x = x + 1 := rfl

/-- Numerical iterates `x_{0,m}` starting at `x_{0,0} = 0` under `solver1D`. -/
def numState1D (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => solver1D h (numState1D h m)

/-- Definitional unfolding of `numState1D`. -/
lemma numState1D_def (h : ℝ) (m : ℕ) :
    numState1D h m = match m with
      | 0 => 0
      | r + 1 => solver1D h (numState1D h r) := by
  cases m <;> rfl

/-- Value of `numState1D` at step `0`. -/
@[simp, grind =]
lemma numState1D_zero (h : ℝ) : numState1D h 0 = 0 := rfl

/-- Recurrence relation for `numState1D`. -/
@[simp, grind =]
lemma numState1D_succ (h : ℝ) (m : ℕ) :
    numState1D h (m + 1) = solver1D h (numState1D h m) := rfl

/-- Single-step local truncation error `L_h(x) = φ_h(x) - ψ_h(x)` in `ℝ`. -/
def localError1D (h x : ℝ) : ℝ := exactFlow1D h x - solver1D h x

/-- Definitional unfolding of `localError1D`. -/
lemma localError1D_def :
    localError1D = fun h x : ℝ ↦ exactFlow1D h x - solver1D h x := rfl

/-- Evaluation formula for `localError1D`. -/
@[simp, grind =]
lemma localError1D_apply (h x : ℝ) : localError1D h x = -1 := by
  simp only [localError1D_def, exactFlow1D_apply, solver1D_apply]
  ring

/-- Local error sequence `L(t_{0,m})` at substep `m` with step size `stepSize k`. -/
noncomputable def localErrorSeq1D (k m : ℕ) : ℝ :=
  localError1D (stepSize k) (numState1D (stepSize k) m)

/-- Definitional unfolding of `localErrorSeq1D`. -/
lemma localErrorSeq1D_def :
    localErrorSeq1D = fun k m : ℕ ↦ localError1D (stepSize k) (numState1D (stepSize k) m) := rfl

/-- Evaluation formula for `localErrorSeq1D`. -/
@[simp, grind =]
lemma localErrorSeq1D_apply (k m : ℕ) : localErrorSeq1D k m = -1 := by
  simp only [localErrorSeq1D_def, localError1D_apply]

/-- Deterministic identity transition multiplier `M_{0,m} = 1` on `ℝ`. -/
def transition1D (_ : ℕ) (_ : Unit) : ℝ := 1

/-- Definitional unfolding of `transition1D`. -/
lemma transition1D_def : transition1D = fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ) := rfl

/-- Evaluation formula for `transition1D`. -/
@[simp, grind =]
lemma transition1D_apply (m : ℕ) (ω : Unit) : transition1D m ω = 1 := rfl

/-- Deterministic zero initial prior `μ_{t_0} = 0` on `ℝ`. -/
def initPrior1D (_ : Unit) : ℝ := 0

/-- Definitional unfolding of `initPrior1D`. -/
lemma initPrior1D_def : initPrior1D = fun _ : Unit ↦ (0 : ℝ) := rfl

/-- Evaluation formula for `initPrior1D`. -/
@[simp, grind =]
lemma initPrior1D_apply (ω : Unit) : initPrior1D ω = 0 := rfl

/-- Markov prior evolution `μ_{0,m+1} = M_{0,m} * μ_{0,m} + L(t_{0,m})` on `ℝ`. -/
noncomputable def priorMean1D (k : ℕ) : ℕ → Unit → ℝ
  | 0 => initPrior1D
  | m + 1 => fun ω ↦ transition1D m ω * priorMean1D k m ω + localErrorSeq1D k m

/-- Definitional unfolding of `priorMean1D`. -/
lemma priorMean1D_def (k m : ℕ) :
    priorMean1D k m = match m with
      | 0 => initPrior1D
      | r + 1 => fun ω ↦ transition1D r ω * priorMean1D k r ω + localErrorSeq1D k r := by
  cases m <;> rfl

/-- Initial value of `priorMean1D`. -/
@[simp, grind =]
lemma priorMean1D_zero (k : ℕ) (ω : Unit) : priorMean1D k 0 ω = 0 := rfl

/-- Step recurrence for `priorMean1D`. -/
@[simp, grind =]
lemma priorMean1D_succ (k m : ℕ) (ω : Unit) :
    priorMean1D k (m + 1) ω = transition1D m ω * priorMean1D k m ω + localErrorSeq1D k m := rfl

/-- Condition (I) holds in 1D with `C_M = 1`: `𝔼[‖I - M‖] = 0 ≤ 1 * stepSize k`. -/
theorem conditionI_1D {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∫ ω, ‖(1 : ℝ) - transition1D m ω‖ ∂probMeasure ≤ 1 * stepSize k := by
  have hzero : (∫ ω, ‖(1 : ℝ) - transition1D m ω‖ ∂probMeasure) = 0 := by simp
  rw [hzero]
  exact mul_nonneg zero_le_one (stepSize_pos hk).le

/-- Literal un-normed Condition (II) holds in 1D with `C_L = 1`, `a = 1`. -/
theorem conditionII_unnormed_1D {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    localErrorSeq1D k m ≤ 1 * stepSize k ^ (1 + 1) := by
  rw [localErrorSeq1D_apply]
  have hnonneg : 0 ≤ 1 * stepSize k ^ (1 + 1) :=
    mul_nonneg zero_le_one (pow_nonneg (stepSize_pos hk).le _)
  linarith

/-- Condition (III) holds in 1D with `C_μ = 1`, `b = 1`: `𝔼[‖μ₀‖] = 0 ≤ 1 * stepSize k ^ 1`. -/
theorem conditionIII_1D {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖initPrior1D ω‖ ∂probMeasure ≤ 1 * stepSize k ^ 1 := by
  have hzero : (∫ ω, ‖initPrior1D ω‖ ∂probMeasure) = 0 := by simp
  rw [hzero]
  exact mul_nonneg zero_le_one (pow_nonneg (stepSize_pos hk).le _)

/-- Condition (IV) holds in 1D: `transition1D m` and `priorMean1D k m` are independent. -/
theorem conditionIV_1D (k m : ℕ) :
    IndepFun (transition1D m) (priorMean1D k m) probMeasure := by
  rw [transition1D_def]
  exact indepFun_const_left (1 : ℝ) (priorMean1D k m)

/-- Closed form of the 1D Markov prior at substep `m`: `priorMean1D k m ω = -(m : ℝ)`. -/
theorem priorMean1D_eq (k m : ℕ) (ω : Unit) : priorMean1D k m ω = -(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [priorMean1D_succ, transition1D_apply, ih, localErrorSeq1D_apply]
    push_cast
    ring

/-- For every `k : ℕ`, the `h^min(1,1)`-rescaled magnitude at `m = k` equals `k ^ 2`. -/
theorem abs_rescaled_priorMean1D_at_obs (k : ℕ) (ω : Unit) :
    |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k k ω| = (k : ℝ) ^ 2 := by
  rw [priorMean1D_eq, min_self, pow_one, stepSize_apply, inv_inv]
  rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
  ring

/-- For every threshold `ε : ℝ`, some `k ≥ 1` gives unit tail probability `1` at `t₁ = 1`. -/
theorem exists_step_prob_rescaled_priorMean1D_eq_one (ε : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      probMeasure.real {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k k ω|} = 1 := by
  obtain ⟨k, hk1, hkε⟩ := exists_nat_pos_sq_ge ε
  refine ⟨k, hk1, ?_⟩
  have huniv : {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k k ω|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [abs_rescaled_priorMean1D_at_obs]
    exact hkε
  rw [huniv, dirac_unit_real_univ]

/-- The 1D prior fails uniform tightness at `t₁ = 1`, refuting `O_p(h^min(a,b))`. -/
theorem not_tendsto_sup_prob_rescaled_priorMean1D :
    ¬ Tendsto
      (fun ε : ℝ ↦
        ⨆ (k : ℕ) (_ : 1 ≤ k),
          probMeasure.real {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k k ω|})
      atTop (𝓝 0) :=
  not_tendsto_iSup_eq_one_of_witness
    (fun ε k ↦ probMeasure.real {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k k ω|})
    (fun _ _ ↦ measureReal_le_one)
    exists_step_prob_rescaled_priorMean1D_eq_one

/-- For every observation index `i ≥ 1` (`t_i = i`, substep `i * k`), the 1D prior fails uniform
tightness, refuting `O_p(h^min(a,b))`. -/
theorem not_tendsto_sup_prob_rescaled_priorMean1D_of_pos {i : ℕ} (hi : 1 ≤ i) :
    ¬ Tendsto
      (fun ε : ℝ ↦
        ⨆ (k : ℕ) (_ : 1 ≤ k),
          probMeasure.real {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k (i * k) ω|})
      atTop (𝓝 0) := by
  refine not_tendsto_iSup_eq_one_of_witness
    (fun ε k ↦ probMeasure.real {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k (i * k) ω|})
    (fun _ _ ↦ measureReal_le_one) ?_
  intro ε
  obtain ⟨k, hk1, hkε⟩ := exists_nat_pos_sq_ge ε
  refine ⟨k, hk1, ?_⟩
  have huniv : {ω | ε ≤ |(stepSize k ^ min 1 1)⁻¹ * priorMean1D k (i * k) ω|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [priorMean1D_eq, min_self, pow_one, stepSize_apply, inv_inv, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg (i * k)), Nat.cast_mul]
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
    have hmul : (k : ℝ) ^ 2 ≤ (i : ℝ) * (k : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg (k : ℝ)) hi1
    nlinarith
  rw [huniv, dirac_unit_real_univ]

/-- The 1D counterexample violates the normed Condition (II) `‖L‖ ≤ C_L * h^(a+1)`. -/
theorem not_conditionII_normed_1D {C_L : ℝ} (hCL : 0 < C_L) (a : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ¬ ‖localErrorSeq1D k 0‖ ≤ C_L * stepSize k ^ (a + 1) := by
  obtain ⟨k, hk1, hmul⟩ := exists_nat_pos_mul_inv_pow_lt_one hCL a
  refine ⟨k, hk1, ?_⟩
  rw [localErrorSeq1D_apply, Real.norm_eq_abs, abs_neg, abs_one, stepSize_apply]
  linarith

/-- Combined 1D witness satisfying all standing assumptions and un-normed (II) while refuting
uniform tightness of `h^(-min a b) * μ_{t₁}`. -/
theorem exists_counterexample_1D_unnormed_conditionII :
    ∃ (C_M C_L C_μ : ℝ) (a b : ℕ),
      0 < C_M ∧ 0 < C_L ∧ 0 < C_μ ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Continuous odeField1D ∧
      (∀ x₀ t : ℝ, HasDerivAt (fun s ↦ exactFlow1D s x₀) (odeField1D (exactFlow1D t x₀)) t) ∧
      (∀ k : ℕ, 1 ≤ k → 0 < stepSize k ∧ stepSize k ≤ 1 ∧ (k : ℝ) * stepSize k = 1) ∧
      Tendsto stepSize atTop (𝓝 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
        ∫ ω, ‖(1 : ℝ) - transition1D m ω‖ ∂probMeasure ≤ C_M * stepSize k) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, localErrorSeq1D k m ≤ C_L * stepSize k ^ (a + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∫ ω, ‖initPrior1D ω‖ ∂probMeasure ≤ C_μ * stepSize k ^ b) ∧
      (∀ k m : ℕ, IndepFun (transition1D m) (priorMean1D k m) probMeasure) ∧
      ¬ Tendsto
        (fun ε : ℝ ↦
          ⨆ (k : ℕ) (_ : 1 ≤ k),
            probMeasure.real {ω | ε ≤ |(stepSize k ^ min a b)⁻¹ * priorMean1D k k ω|})
        atTop (𝓝 0) :=
  ⟨1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, le_rfl,
    continuous_odeField1D, exactFlow1D_hasDerivAt,
    fun _ hk ↦ ⟨stepSize_pos hk, stepSize_le_one hk, mul_stepSize_eq_one hk⟩,
    tendsto_stepSize_atTop, fun _ hk m ↦ conditionI_1D hk m,
    fun _ hk m ↦ conditionII_unnormed_1D hk m, fun _ hk ↦ conditionIII_1D hk,
    conditionIV_1D, not_tendsto_sup_prob_rescaled_priorMean1D⟩

end Counterexample1D

section Counterexample2D

/-- Continuous zero vector field on `EuclideanSpace ℝ (Fin 2)` (`d_X = 2`). -/
def odeField2D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

/-- Definitional unfolding of `odeField2D`. -/
lemma odeField2D_def :
    odeField2D = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Evaluation formula for `odeField2D`. -/
@[simp, grind =]
lemma odeField2D_apply (x : EuclideanSpace ℝ (Fin 2)) : odeField2D x = 0 := rfl

/-- The vector field `odeField2D` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_odeField2D : Continuous odeField2D := by
  rw [odeField2D_def]
  exact continuous_const

/-- Exact time-`h` flow of `dx/dt = odeField2D (x(t))` on `EuclideanSpace ℝ (Fin 2)`. -/
def exactFlow2D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x

/-- Definitional unfolding of `exactFlow2D`. -/
lemma exactFlow2D_def :
    exactFlow2D = fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x := rfl

/-- Evaluation formula for `exactFlow2D`. -/
@[simp, grind =]
lemma exactFlow2D_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : exactFlow2D h x = x := rfl

/-- The exact 2D flow fixes every point at time `0`. -/
theorem exactFlow2D_zero (x : EuclideanSpace ℝ (Fin 2)) : exactFlow2D 0 x = x := rfl

/-- The exact 2D flow satisfies the flow group law `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem exactFlow2D_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exactFlow2D (s + t) x = exactFlow2D s (exactFlow2D t x) := rfl

/-- For every `x₀ : EuclideanSpace ℝ (Fin 2)`, `s ↦ exactFlow2D s x₀` solves the 2D ODE. -/
theorem exactFlow2D_hasDerivAt (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ exactFlow2D s x₀) (odeField2D (exactFlow2D t x₀)) t := by
  simpa using hasDerivAt_const t x₀

/-- Constant-bias numerical solver `ψ_h(x) = x + e₀` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def solver2D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x ↦ x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `solver2D`. -/
lemma solver2D_def :
    solver2D = fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Evaluation formula for `solver2D`. -/
@[simp, grind =]
lemma solver2D_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solver2D h x = x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Numerical iterates `x_{0,m}` starting at `0` under `solver2D`. -/
noncomputable def numState2D (h : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | m + 1 => solver2D h (numState2D h m)

/-- Definitional unfolding of `numState2D`. -/
lemma numState2D_def (h : ℝ) (m : ℕ) :
    numState2D h m = match m with
      | 0 => 0
      | r + 1 => solver2D h (numState2D h r) := by
  cases m <;> rfl

/-- Value of `numState2D` at step `0`. -/
@[simp, grind =]
lemma numState2D_zero (h : ℝ) : numState2D h 0 = 0 := rfl

/-- Recurrence relation for `numState2D`. -/
@[simp, grind =]
lemma numState2D_succ (h : ℝ) (m : ℕ) :
    numState2D h (m + 1) = solver2D h (numState2D h m) := rfl

/-- Single-step local truncation error `L_h(x) = φ_h(x) - ψ_h(x)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def localError2D (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  exactFlow2D h x - solver2D h x

/-- Definitional unfolding of `localError2D`. -/
lemma localError2D_def :
    localError2D = fun (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      exactFlow2D h x - solver2D h x := rfl

/-- Evaluation formula for `localError2D`. -/
@[simp, grind =]
lemma localError2D_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localError2D h x = -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp only [localError2D_def, exactFlow2D_apply, solver2D_apply]
  abel

/-- Local error sequence `L(t_{0,m})` in `EuclideanSpace ℝ (Fin 2)` with step size `stepSize k`. -/
noncomputable def localErrorSeq2D (k m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  localError2D (stepSize k) (numState2D (stepSize k) m)

/-- Definitional unfolding of `localErrorSeq2D`. -/
lemma localErrorSeq2D_def :
    localErrorSeq2D = fun k m : ℕ ↦ localError2D (stepSize k) (numState2D (stepSize k) m) := rfl

/-- Evaluation formula for `localErrorSeq2D`. -/
@[simp, grind =]
lemma localErrorSeq2D_apply (k m : ℕ) :
    localErrorSeq2D k m = -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp only [localErrorSeq2D_def, localError2D_apply]

/-- Deterministic identity transition operator `M_{0,m} = I` on `EuclideanSpace ℝ (Fin 2)`. -/
def transition2D (_ : ℕ) (_ : Unit) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `transition2D`. -/
lemma transition2D_def :
    transition2D = fun (_ : ℕ) (_ : Unit) ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := rfl

/-- Evaluation formula for `transition2D`. -/
@[simp, grind =]
lemma transition2D_apply (m : ℕ) (ω : Unit) :
    transition2D m ω = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := rfl

/-- Deterministic zero initial prior `μ_{t_0} = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def initPrior2D (_ : Unit) : EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `initPrior2D`. -/
lemma initPrior2D_def :
    initPrior2D = fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Evaluation formula for `initPrior2D`. -/
@[simp, grind =]
lemma initPrior2D_apply (ω : Unit) : initPrior2D ω = 0 := rfl

/-- Markov prior evolution `μ_{0,m+1} = M_{0,m} μ_{0,m} + L(t_{0,m})` in 2D. -/
noncomputable def priorMean2D (k : ℕ) : ℕ → Unit → EuclideanSpace ℝ (Fin 2)
  | 0 => initPrior2D
  | m + 1 => fun ω ↦ transition2D m ω (priorMean2D k m ω) + localErrorSeq2D k m

/-- Definitional unfolding of `priorMean2D`. -/
lemma priorMean2D_def (k m : ℕ) :
    priorMean2D k m = match m with
      | 0 => initPrior2D
      | r + 1 => fun ω ↦ transition2D r ω (priorMean2D k r ω) + localErrorSeq2D k r := by
  cases m <;> rfl

/-- Initial value of `priorMean2D`. -/
@[simp, grind =]
lemma priorMean2D_zero (k : ℕ) (ω : Unit) : priorMean2D k 0 ω = 0 := rfl

/-- Step recurrence for `priorMean2D`. -/
@[simp, grind =]
lemma priorMean2D_succ (k m : ℕ) (ω : Unit) :
    priorMean2D k (m + 1) ω = transition2D m ω (priorMean2D k m ω) + localErrorSeq2D k m := rfl

/-- Condition (I) holds in 2D with `C_M = 1`: `𝔼[‖I - M‖_op] = 0 ≤ 1 * stepSize k`. -/
theorem conditionI_2D {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∫ ω, ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - transition2D m ω‖
      ∂probMeasure ≤ 1 * stepSize k := by
  have hzero :
      (∫ ω, ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - transition2D m ω‖
        ∂probMeasure) = 0 := by simp
  rw [hzero]
  exact mul_nonneg zero_le_one (stepSize_pos hk).le

/-- Componentwise un-normed Condition (II) holds in 2D with `C_L = 1`, `a = 1`. -/
theorem conditionII_unnormed_2D {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∀ c : Fin 2, localErrorSeq2D k m c ≤ 1 * stepSize k ^ (1 + 1) := by
  intro c
  rw [localErrorSeq2D_apply]
  have hnonpos : (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) c ≤ 0 := by
    simp only [PiLp.neg_apply, EuclideanSpace.single, PiLp.single_apply]
    fin_cases c <;> norm_num
  have hnonneg : 0 ≤ 1 * stepSize k ^ (1 + 1) :=
    mul_nonneg zero_le_one (pow_nonneg (stepSize_pos hk).le _)
  exact hnonpos.trans hnonneg

/-- Condition (III) holds in 2D with `C_μ = 1`, `b = 1`: `𝔼[‖μ₀‖] = 0 ≤ 1 * stepSize k ^ 1`. -/
theorem conditionIII_2D {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖initPrior2D ω‖ ∂probMeasure ≤ 1 * stepSize k ^ 1 := by
  have hzero : (∫ ω, ‖initPrior2D ω‖ ∂probMeasure) = 0 := by simp
  rw [hzero]
  exact mul_nonneg zero_le_one (pow_nonneg (stepSize_pos hk).le _)

/-- Condition (IV) holds in 2D: `transition2D m` and `priorMean2D k m` are independent. -/
theorem conditionIV_2D (k m : ℕ) :
    IndepFun (transition2D m) (priorMean2D k m) probMeasure := by
  rw [transition2D_def]
  exact indepFun_const_left (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (priorMean2D k m)

/-- Closed form of the 2D Markov prior at substep `m`. -/
theorem priorMean2D_eq (k m : ℕ) (ω : Unit) :
    priorMean2D k m ω = -((m : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [priorMean2D_succ, transition2D_apply, ContinuousLinearMap.id_apply, ih,
      localErrorSeq2D_apply]
    push_cast
    rw [add_smul, one_smul, neg_add]

/-- For every `k : ℕ`, `‖priorMean2D k k ω‖ = k`. -/
theorem norm_priorMean2D_at_obs (k : ℕ) (ω : Unit) : ‖priorMean2D k k ω‖ = (k : ℝ) := by
  rw [priorMean2D_eq, norm_neg, norm_smul, Real.norm_natCast]
  have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  rw [he, mul_one]

/-- For every `k : ℕ`, the `h^min(1,1)`-rescaled norm at `m = k` equals `k ^ 2`. -/
theorem norm_rescaled_priorMean2D_at_obs (k : ℕ) (ω : Unit) :
    ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k k ω‖ = (k : ℝ) ^ 2 := by
  rw [norm_smul, norm_priorMean2D_at_obs, min_self, pow_one, stepSize_apply, inv_inv,
    Real.norm_natCast]
  ring

/-- For every threshold `ε : ℝ`, some `k ≥ 1` gives unit tail probability `1` in 2D at `t₁ = 1`. -/
theorem exists_step_prob_rescaled_priorMean2D_eq_one (ε : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k k ω‖} = 1 := by
  obtain ⟨k, hk1, hkε⟩ := exists_nat_pos_sq_ge ε
  refine ⟨k, hk1, ?_⟩
  have huniv : {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k k ω‖} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [norm_rescaled_priorMean2D_at_obs]
    exact hkε
  rw [huniv, dirac_unit_real_univ]

/-- The 2D prior fails uniform tightness at `t₁ = 1`, refuting `O_p(h^min(a,b))`. -/
theorem not_tendsto_sup_prob_rescaled_priorMean2D :
    ¬ Tendsto
      (fun ε : ℝ ↦
        ⨆ (k : ℕ) (_ : 1 ≤ k),
          probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k k ω‖})
      atTop (𝓝 0) :=
  not_tendsto_iSup_eq_one_of_witness
    (fun ε k ↦ probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k k ω‖})
    (fun _ _ ↦ measureReal_le_one)
    exists_step_prob_rescaled_priorMean2D_eq_one

/-- For every observation index `i ≥ 1` (`t_i = i`, substep `i * k`), the 2D prior fails uniform
tightness, refuting `O_p(h^min(a,b))`. -/
theorem not_tendsto_sup_prob_rescaled_priorMean2D_of_pos {i : ℕ} (hi : 1 ≤ i) :
    ¬ Tendsto
      (fun ε : ℝ ↦
        ⨆ (k : ℕ) (_ : 1 ≤ k),
          probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k (i * k) ω‖})
      atTop (𝓝 0) := by
  refine not_tendsto_iSup_eq_one_of_witness
    (fun ε k ↦ probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k (i * k) ω‖})
    (fun _ _ ↦ measureReal_le_one) ?_
  intro ε
  obtain ⟨k, hk1, hkε⟩ := exists_nat_pos_sq_ge ε
  refine ⟨k, hk1, ?_⟩
  have huniv : {ω | ε ≤ ‖(stepSize k ^ min 1 1)⁻¹ • priorMean2D k (i * k) ω‖} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [norm_smul, priorMean2D_eq, norm_neg, norm_smul, Real.norm_natCast, min_self, pow_one,
      stepSize_apply, inv_inv, Real.norm_natCast, Nat.cast_mul]
    have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single]
    rw [he, mul_one]
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
    have hmul : (k : ℝ) ^ 2 ≤ (i : ℝ) * (k : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg (k : ℝ)) hi1
    nlinarith
  rw [huniv, dirac_unit_real_univ]

/-- The 2D counterexample violates the normed Condition (II) `‖L‖ ≤ C_L * h^(a+1)`. -/
theorem not_conditionII_normed_2D {C_L : ℝ} (hCL : 0 < C_L) (a : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ¬ ‖localErrorSeq2D k 0‖ ≤ C_L * stepSize k ^ (a + 1) := by
  obtain ⟨k, hk1, hmul⟩ := exists_nat_pos_mul_inv_pow_lt_one hCL a
  refine ⟨k, hk1, ?_⟩
  rw [localErrorSeq2D_apply, norm_neg]
  have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  rw [he, stepSize_apply]
  linarith

/-- Combined 2D witness satisfying all standing assumptions and componentwise un-normed (II)
while refuting uniform tightness of `h^(-min a b) • μ_{t₁}`. -/
theorem exists_counterexample_2D_unnormed_conditionII :
    ∃ (C_M C_L C_μ : ℝ) (a b : ℕ),
      0 < C_M ∧ 0 < C_L ∧ 0 < C_μ ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Continuous odeField2D ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        HasDerivAt (fun s ↦ exactFlow2D s x₀) (odeField2D (exactFlow2D t x₀)) t) ∧
      (∀ k : ℕ, 1 ≤ k → 0 < stepSize k ∧ stepSize k ≤ 1 ∧ (k : ℝ) * stepSize k = 1) ∧
      Tendsto stepSize atTop (𝓝 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
        ∫ ω, ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - transition2D m ω‖
          ∂probMeasure ≤ C_M * stepSize k) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ c : Fin 2,
        localErrorSeq2D k m c ≤ C_L * stepSize k ^ (a + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∫ ω, ‖initPrior2D ω‖ ∂probMeasure ≤ C_μ * stepSize k ^ b) ∧
      (∀ k m : ℕ, IndepFun (transition2D m) (priorMean2D k m) probMeasure) ∧
      ¬ Tendsto
        (fun ε : ℝ ↦
          ⨆ (k : ℕ) (_ : 1 ≤ k),
            probMeasure.real {ω | ε ≤ ‖(stepSize k ^ min a b)⁻¹ • priorMean2D k k ω‖})
        atTop (𝓝 0) :=
  ⟨1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, le_rfl,
    continuous_odeField2D, exactFlow2D_hasDerivAt,
    fun _ hk ↦ ⟨stepSize_pos hk, stepSize_le_one hk, mul_stepSize_eq_one hk⟩,
    tendsto_stepSize_atTop, fun _ hk m ↦ conditionI_2D hk m,
    fun _ hk m ↦ conditionII_unnormed_2D hk m, fun _ hk ↦ conditionIII_2D hk,
    conditionIV_2D, not_tendsto_sup_prob_rescaled_priorMean2D⟩

end Counterexample2D

end Papers.arxiv_2607_26552
