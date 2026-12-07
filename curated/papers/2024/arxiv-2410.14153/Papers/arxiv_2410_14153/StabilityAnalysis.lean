module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14153.Defs
public import Papers.arxiv_2410_14153.ControlLoopDistributions
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stochastic Stability Analysis for Wireless Human-Machine Collaboration

Cycle-cost trajectory bounds, machine-loop expectation factorization, Theorem 1 stochastic stability
criteria, special cases (error-free and human-only), and machine-only Proposition 1.

## Main declarations

* `lyapunovTrajectoryEnvelope`, `lyapunov_trajectory_le_envelope`, `integrable_lyapunov_cost`:
  pointwise Lyapunov trajectory envelope bound and step-wise integrability.
* `integral_lyapunovCaseGain_bool`, `integral_lyapunov_envelope_le`: single-step and product
  factorization of the machine control-loop expectation.
* `cycleGainProduct`, `cycleSumFactor`, `cycleGainProduct_eq_prod_range`,
  `sum_range_le_sum_cycleSumFactor`: cycle-based decomposition of the cumulative cost sum.
* `whmc_stochastic_stability`, `whmc_stochastic_stability_of_paper_condition`,
  `whmc_stochastic_stability_of_closedLoopIntervalProb`: Theorem 1 stability criteria.
* `closedLoopIntervalProb_errorFree_of_injective`, `tsum_pow_mul_closedLoopIntervalProb_errorFree`,
  `error_free_stochastic_stability`: error-free channel specialization.
* `human_only_stochastic_stability`, `human_only_stochastic_stability_of_one_le`: human-only
  control specialization.
* `machine_only_criterion_iff`, `machine_only_stochastic_stability`: Proposition 1 machine-only
  stochastic stability criterion.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section III-B.1: Theorem 1
  (`\label{threm:stability}`, lines 427--434), error-free specialization
  (`\label{eq:Error-Free}`, lines 486--490), human-only specialization
  (`\label{SpecialCaseHumanOnly}`, lines 492--496), Proposition 1
  (`\label{prop:MachineStability}`, lines 500--507), Appendix A, and
  Appendix C.

## Formalization Notes

* Under non-i.i.d. Markovian human control lags, Theorem 1 and Appendix A implicitly invoke
  inter-cycle independence (`erratum_threm1_markov_unbounded`); `whmc_stochastic_stability` makes
  `iIndepFun L P` explicit.
* When `Ω < 1`, the cycle factor exponent is `L - 1` rather than `L`
  (`erratum_threm1_lt_one_exponent_shift`); `whmc_stochastic_stability` uses `L - 1` while
  `whmc_stochastic_stability_of_paper_condition` proves the literal `Ω ^ L` form under `1 ≤ Ω`.
* See `README.md#formalization-notes` for detailed notes and counterexample references.
-/

public section
namespace Papers.arxiv_2410_14153
open MeasureTheory ProbabilityTheory

/-! ### 1. Pointwise Lyapunov Trajectory Envelope and Integrability -/

section TrajectoryEnvelope

/-- Cumulative one-step Lyapunov gain envelope along `h` (human) and `m` (machine). -/
def lyapunovTrajectoryEnvelope (αHM αM αH α : ℝ) (h m : ℕ → Bool) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.range t, lyapunovCaseGain αHM αM αH α (loopStatusCase (h s) (m s))
lemma lyapunovTrajectoryEnvelope_def (αHM αM αH α : ℝ) (h m : ℕ → Bool) (t : ℕ) :
    lyapunovTrajectoryEnvelope αHM αM αH α h m t =
      ∏ s ∈ Finset.range t, lyapunovCaseGain αHM αM αH α (loopStatusCase (h s) (m s)) := by rfl
@[simp, grind =] lemma lyapunovTrajectoryEnvelope_zero (αHM αM αH α : ℝ) (h m : ℕ → Bool) :
    lyapunovTrajectoryEnvelope αHM αM αH α h m 0 = 1 := by simp [lyapunovTrajectoryEnvelope]
@[simp, grind =] lemma lyapunovTrajectoryEnvelope_succ (αHM αM αH α : ℝ) (h m : ℕ → Bool)
    (t : ℕ) : lyapunovTrajectoryEnvelope αHM αM αH α h m (t + 1) =
      lyapunovTrajectoryEnvelope αHM αM αH α h m t *
        lyapunovCaseGain αHM αM αH α (loopStatusCase (h t) (m t)) := by
  simp [lyapunovTrajectoryEnvelope, Finset.prod_range_succ]

private lemma lyapunovCaseGain_nonneg {αHM αM αH α : ℝ} (hHM : 0 ≤ αHM) (hM : 0 ≤ αM)
    (hH : 0 ≤ αH) (hα : 0 ≤ α) (c : ControlLoopCase) :
    0 ≤ lyapunovCaseGain αHM αM αH α c := by cases c <;> simp [hHM, hM, hH, hα]
private lemma lyapunovCaseGain_le_max (αHM αM αH α : ℝ) (c : ControlLoopCase) :
    lyapunovCaseGain αHM αM αH α c ≤ max αHM (max αM (max αH α)) := by cases c <;> simp

/-- Nonnegativity of `lyapunovTrajectoryEnvelope` when all four case gains are nonnegative. -/
theorem lyapunovTrajectoryEnvelope_nonneg {αHM αM αH α : ℝ} (hHM : 0 ≤ αHM) (hM : 0 ≤ αM)
    (hH : 0 ≤ αH) (hα : 0 ≤ α) (h m : ℕ → Bool) (t : ℕ) :
    0 ≤ lyapunovTrajectoryEnvelope αHM αM αH α h m t :=
  Finset.prod_nonneg fun _ _ ↦ lyapunovCaseGain_nonneg hHM hM hH hα _

/-- Uniform geometric upper bound on `lyapunovTrajectoryEnvelope`. -/
theorem lyapunovTrajectoryEnvelope_le_pow {αHM αM αH α : ℝ} (hHM : 0 ≤ αHM) (hM : 0 ≤ αM)
    (hH : 0 ≤ αH) (hα : 0 ≤ α) (h m : ℕ → Bool) (t : ℕ) :
    lyapunovTrajectoryEnvelope αHM αM αH α h m t ≤ (max αHM (max αM (max αH α))) ^ t :=
  lyapunovTrajectoryEnvelope_def αHM αM αH α h m t ▸ (Finset.prod_le_prod₀
    (fun _ _ ↦ lyapunovCaseGain_nonneg hHM hM hH hα _)
    fun _ _ ↦ lyapunovCaseGain_le_max αHM αM αH α _).trans_eq (by simp)

variable {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp} {ls : ℕ}
  {V : EuclideanSpace ℝ (Fin ls) → ℝ} {x : ℕ → Ωp → EuclideanSpace ℝ (Fin ls)}
  {humanClosed machineClosed : ℕ → Ωp → Bool} {αHM αM αH α : ℝ}

/-- Pointwise trajectory envelope bound under `IsLyapunovGainBound`. -/
theorem lyapunov_trajectory_le_envelope
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α) (t : ℕ) (ω : Ωp) :
    V (x t ω) ≤ V (x 0 ω) * lyapunovTrajectoryEnvelope αHM αM αH α
      (fun s ↦ humanClosed s ω) (fun s ↦ machineClosed s ω) t := by
  induction t with | zero => simp | succ t ih =>
    exact (hB.step_le t ω).trans ((mul_le_mul_of_nonneg_left ih (lyapunovCaseGain_nonneg
      hB.αHM_nonneg hB.αM_nonneg hB.αH_nonneg hB.α_pos.le _)).trans_eq
      (by rw [lyapunovTrajectoryEnvelope_succ]; ring))

/-- Under `IsLyapunovGainBound`, `ω ↦ V (x t ω)` is integrable at every time step `t`. -/
theorem integrable_lyapunov_cost
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α) (t : ℕ) :
    Integrable (fun ω ↦ V (x t ω)) P :=
  (hB.integrable_init.const_mul ((max αHM (max αM (max αH α))) ^ t)).mono'
    (hB.measurable_cost t).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hB.lyapunovLike.nonneg _)]
      exact (lyapunov_trajectory_le_envelope hB t ω).trans ((mul_le_mul_of_nonneg_left
        (lyapunovTrajectoryEnvelope_le_pow hB.αHM_nonneg hB.αM_nonneg hB.αH_nonneg
          hB.α_pos.le _ _ t) (hB.lyapunovLike.nonneg _)).trans_eq (mul_comm _ _)))

end TrajectoryEnvelope

/-! ### 2. Expectation Factorization of Machine Control Loops -/

section MachineExpectation

/-- Single-step expectation over the machine loop indicator `machineClosed`. -/
theorem integral_lyapunovCaseGain_bool {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    [IsProbabilityMeasure P] {machineClosed : Ωp → Bool} (hm_meas : AEMeasurable machineClosed P)
    {αHM αM αH α pBarM : ℝ} (hm_law : P.real {ω | machineClosed ω = false} = pBarM) (b : Bool) :
    ∫ ω, lyapunovCaseGain αHM αM αH α (loopStatusCase b (machineClosed ω)) ∂P =
      if b then humanStepFactor αHM αH pBarM else machineStepFactor αM α pBarM := by
  let f m := lyapunovCaseGain αHM αM αH α (loopStatusCase b m)
  rw [show (∫ ω, f (machineClosed ω) ∂P) = ∫ m, f m ∂(P.map machineClosed) from
      (integral_map hm_meas Measurable.of_discrete.aestronglyMeasurable).symm,
    integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.map_apply_of_aemeasurable hm_meas (measurableSet_singleton true),
    Measure.real, Measure.map_apply_of_aemeasurable hm_meas (measurableSet_singleton false),
    show machineClosed ⁻¹' {true} = (machineClosed ⁻¹' {false})ᶜ by
      ext ω; cases machineClosed ω <;> simp, ← Measure.real, ← Measure.real,
    probReal_compl_eq_one_sub₀ (hm_meas.nullMeasurable (measurableSet_singleton false)),
    show P.real (machineClosed ⁻¹' {false}) = pBarM from hm_law]
  cases b <;> simp [f, humanStepFactor_def, machineStepFactor_def] <;> ring
private lemma iIndepFun_finset_prod {ι Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    [IsProbabilityMeasure P] {X : ι → Ωp → ℝ} (hX : iIndepFun X P)
    (hint : ∀ i, Integrable (X i) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P ∧
      ∫ ω, ∏ i ∈ s, X i ω ∂P = ∏ i ∈ s, ∫ ω, X i ω ∂P := by classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons i s hi ih =>
    have hind : IndepFun (X i) (fun ω ↦ ∏ j ∈ s, X j ω) P :=
      (funext fun ω ↦ Finset.prod_apply ω s X) ▸
        (hX.indepFun_finsetProd_of_notMem₀ (fun j ↦ (hint j).aemeasurable) hi).symm
    simp only [Finset.prod_cons hi]
    exact ⟨hind.integrable_mul (hint i) ih.1, (hind.integral_fun_mul_eq_mul_integral
      (hint i).aestronglyMeasurable ih.1.aestronglyMeasurable).trans (by rw [ih.2])⟩

/-- Machine-loop expectation bound factoring `∫ V(x t)` over `machineClosed` indicators. -/
theorem integral_lyapunov_envelope_le {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    [IsProbabilityMeasure P] {ls : ℕ} {V : EuclideanSpace ℝ (Fin ls) → ℝ}
    {x : ℕ → Ωp → EuclideanSpace ℝ (Fin ls)} {humanClosed machineClosed : ℕ → Ωp → Bool}
    {αHM αM αH α pBarM : ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hh_meas : ∀ s, AEMeasurable (humanClosed s) P)
    (hm_meas : ∀ s, AEMeasurable (machineClosed s) P) (hm_indep : iIndepFun machineClosed P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = pBarM)
    (hHm_indep : IndepFun (fun ω s ↦ humanClosed s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ humanClosed s ω, fun s ↦ machineClosed s ω)) P) (t : ℕ) :
    ∫ ω, V (x t ω) ∂P ≤ (∫ ω, V (x 0 ω) ∂P) * ∫ ω, ∏ s ∈ Finset.range t,
      (if humanClosed s ω then humanStepFactor αHM αH pBarM
        else machineStepFactor αM α pBarM) ∂P := by
  let g b m := lyapunovCaseGain αHM αM αH α (loopStatusCase b m)
  let env ω := lyapunovTrajectoryEnvelope αHM αM αH α
    (fun s ↦ humanClosed s ω) (fun s ↦ machineClosed s ω) t
  have hpair_meas : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
      lyapunovTrajectoryEnvelope αHM αM αH α p.1 p.2 t) := by
    simp_rw [lyapunovTrajectoryEnvelope_def]
    exact Finset.measurable_fun_prod _ fun s _ ↦ (Measurable.of_discrete (f := fun q : Bool × Bool
      ↦ g q.1 q.2)).comp (Measurable.prodMk ((measurable_pi_apply s).comp measurable_fst)
        ((measurable_pi_apply s).comp measurable_snd))
  have henv_meas : AEMeasurable env P := hpair_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hh_meas).prodMk (aemeasurable_pi_iff.mpr hm_meas))
  have hV_env : Integrable (fun ω ↦ V (x 0 ω) * env ω) P := by
    simpa only [mul_comm] using hB.integrable_init.bdd_mul henv_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (lyapunovTrajectoryEnvelope_nonneg hB.αHM_nonneg hB.αM_nonneg
          hB.αH_nonneg hB.α_pos.le _ _ t)]
        exact lyapunovTrajectoryEnvelope_le_pow hB.αHM_nonneg hB.αM_nonneg hB.αH_nonneg
          hB.α_pos.le _ _ t)
  have hle_prod : ∫ ω, V (x t ω) ∂P ≤ (∫ ω, V (x 0 ω) ∂P) * ∫ ω, env ω ∂P :=
    (integral_mono (integrable_lyapunov_cost hB t) hV_env
      (lyapunov_trajectory_le_envelope hB t)).trans_eq <|
      (hV_indep.comp measurable_id hpair_meas).integral_fun_mul_eq_mul_integral
        hB.integrable_init.aestronglyMeasurable henv_meas.aestronglyMeasurable
  let Λ := humanStepFactor αHM αH pBarM; let Ω := machineStepFactor αM α pBarM
  let H : Ωp → Fin t → Bool := fun ω s ↦ humanClosed s ω
  let ind (c h : Fin t → Bool) : ℝ := if h = c then 1 else 0
  let prodG (c m : Fin t → Bool) := ∏ s : Fin t, g (c s) (m s)
  have hind_ae c : AEStronglyMeasurable (fun ω ↦ ind c (H ω)) P :=
    ((Measurable.of_discrete (f := ind c)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun s ↦ hh_meas s)).aestronglyMeasurable
  have hind_bd c ω : ‖ind c (H ω)‖ ≤ (1 : ℝ) := by dsimp [ind]; split_ifs <;> norm_num
  have hprodG (c : Fin t → Bool) : Integrable (fun ω ↦ prodG c fun s ↦ machineClosed s ω) P ∧
      ∫ ω, prodG c (fun s ↦ machineClosed s ω) ∂P = ∏ s : Fin t, (if c s then Λ else Ω) :=
    have hfp := iIndepFun_finset_prod ((hm_indep.precomp Fin.val_injective).comp
      (fun s m ↦ g (c s) m) fun _ ↦ Measurable.of_discrete) (fun s : Fin t ↦
      Integrable.of_bound ((Measurable.of_discrete (f := g (c s))).comp_aemeasurable
        (hm_meas s)).aestronglyMeasurable (max αHM (max αM (max αH α))) (.of_forall fun ω ↦ by
          dsimp only [Function.comp_def, g]; rw [Real.norm_of_nonneg (lyapunovCaseGain_nonneg
            hB.αHM_nonneg hB.αM_nonneg hB.αH_nonneg hB.α_pos.le _)]
          exact lyapunovCaseGain_le_max αHM αM αH α _)) Finset.univ
    ⟨hfp.1, hfp.2.trans (Finset.prod_congr rfl fun s _ ↦
      integral_lyapunovCaseGain_bool (hm_meas s) (hm_law s) (c s))⟩
  have hres : Measurable (fun (f : ℕ → Bool) (s : Fin t) ↦ f s) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s : ℕ)
  have hsum_ind (F : (Fin t → Bool) → ℝ) ω : (∑ c, ind c (H ω) * F c) = F (H ω) := by
    simp [ind, ite_mul]
  refine hle_prod.trans_eq (congrArg ((∫ ω, V (x 0 ω) ∂P) * ·) ?_)
  rw [show (∫ ω, env ω ∂P) = ∫ ω, ∑ c : Fin t → Bool,
        ind c (H ω) * prodG c (fun s ↦ machineClosed s ω) ∂P from
      integral_congr_ae (.of_forall fun ω ↦ ((Fin.prod_univ_eq_prod_range
        (fun s : ℕ ↦ g (humanClosed s ω) (machineClosed s ω)) t).symm.trans
        (hsum_ind (fun c ↦ prodG c fun s ↦ machineClosed s ω) ω).symm)),
    integral_finsetSum Finset.univ fun c _ ↦
      (hprodG c).1.bdd_mul (hind_ae c) (.of_forall (hind_bd c)),
    Finset.sum_congr rfl fun c _ ↦ by
      have hc := ((hHm_indep.comp hres hres).comp (Measurable.of_discrete (f := ind c))
        (Measurable.of_discrete (f := prodG c))).integral_fun_mul_eq_mul_integral (hind_ae c)
        (hprodG c).1.aestronglyMeasurable
      dsimp only [Function.comp_def] at hc; rw [hc, (hprodG c).2, ← integral_mul_const],
    ← integral_finsetSum Finset.univ fun c _ ↦
      (Integrable.of_bound (hind_ae c) 1 (.of_forall (hind_bd c))).mul_const _]
  exact integral_congr_ae (.of_forall fun ω ↦ (hsum_ind _ ω).trans
    (Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ if humanClosed s ω then Λ else Ω) t))

end MachineExpectation

/-! ### 3. Cycle Decomposition and Theorem 1 -/

section CycleStability

/-- Product of cycle Lyapunov factors `∏_{j=0}^{n-1} Λ * Ω ^ (L j - 1)` up to cycle `n`. -/
def cycleGainProduct (Λ Ω : ℝ) (L : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (Λ * Ω ^ (L j - 1))
lemma cycleGainProduct_def (Λ Ω : ℝ) (L : ℕ → ℕ) (n : ℕ) :
    cycleGainProduct Λ Ω L n = ∏ j ∈ Finset.range n, (Λ * Ω ^ (L j - 1)) := by rfl
@[simp, grind =] lemma cycleGainProduct_zero (Λ Ω : ℝ) (L : ℕ → ℕ) :
    cycleGainProduct Λ Ω L 0 = 1 := by simp [cycleGainProduct]
@[simp, grind =] lemma cycleGainProduct_succ (Λ Ω : ℝ) (L : ℕ → ℕ) (n : ℕ) :
    cycleGainProduct Λ Ω L (n + 1) = cycleGainProduct Λ Ω L n * (Λ * Ω ^ (L n - 1)) := by
  simp [cycleGainProduct, Finset.prod_range_succ]
/-- Nonnegativity of `cycleGainProduct Λ Ω L n` when `0 ≤ Λ` and `0 ≤ Ω`. -/
lemma cycleGainProduct_nonneg {Λ Ω : ℝ} (hΛ : 0 ≤ Λ) (hΩ : 0 ≤ Ω) (L : ℕ → ℕ) (n : ℕ) :
    0 ≤ cycleGainProduct Λ Ω L n := Finset.prod_nonneg fun _ _ ↦ mul_nonneg hΛ (pow_nonneg hΩ _)

/-- Intra-cycle cumulative factor `1 + Λ * ∑_{r=0}^{l-2} Ω^r` over one cycle of length `l`. -/
def cycleSumFactor (Λ Ω : ℝ) (l : ℕ) : ℝ := 1 + Λ * ∑ r ∈ Finset.range (l - 1), Ω ^ r
lemma cycleSumFactor_def (Λ Ω : ℝ) (l : ℕ) :
    cycleSumFactor Λ Ω l = 1 + Λ * ∑ r ∈ Finset.range (l - 1), Ω ^ r := by rfl
@[simp, grind =]
lemma cycleSumFactor_zero (Λ Ω : ℝ) : cycleSumFactor Λ Ω 0 = 1 := by simp [cycleSumFactor]
@[simp, grind =]
lemma cycleSumFactor_one (Λ Ω : ℝ) : cycleSumFactor Λ Ω 1 = 1 := by simp [cycleSumFactor]
/-- Nonnegativity of `cycleSumFactor Λ Ω l` when `0 ≤ Λ` and `0 ≤ Ω`. -/
lemma cycleSumFactor_nonneg {Λ Ω : ℝ} (hΛ : 0 ≤ Λ) (hΩ : 0 ≤ Ω) (l : ℕ) :
    0 ≤ cycleSumFactor Λ Ω l :=
  add_nonneg zero_le_one (mul_nonneg hΛ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hΩ _))
private lemma cycle_k_eq_sum (k L : ℕ → ℕ) (hk0 : k 0 = 0)
    (hk_succ : ∀ n, k (n + 1) = k n + L n) (n : ℕ) : k n = ∑ j ∈ Finset.range n, L j := by
  induction n with | zero => simp [hk0] | succ n ih => rw [hk_succ n, Finset.sum_range_succ, ih]
private lemma cycle_k_ge_id (k L : ℕ → ℕ) (hk_succ : ∀ n, k (n + 1) = k n + L n)
    (hL_pos : ∀ n, 1 ≤ L n) (n : ℕ) : n ≤ k n := by
  induction n with | zero => simp | succ n _ => have := hL_pos n; rw [hk_succ n]; omega
private lemma prod_open_between_cycles {Λ Ω : ℝ} {h : ℕ → Bool} {k L : ℕ → ℕ}
    (hk_succ : ∀ n, k (n + 1) = k n + L n) (hL_pos : ∀ n, 1 ≤ L n)
    (hh : ∀ t, h t = true ↔ ∃ n, t = k n) {m r : ℕ} (hr : r ≤ L m - 1) :
    (∏ i ∈ Finset.range r, if h (k m + (1 + i)) then Λ else Ω) = Ω ^ r := by
  have hs : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ by
    have := hL_pos j; rw [hk_succ j]; omega
  refine (Finset.prod_congr rfl (g := fun _ ↦ Ω) fun i hi ↦ ?_).trans (by simp)
  have hf : h (k m + (1 + i)) = false := Bool.eq_false_iff.mpr fun ht ↦ by
    have := Finset.mem_range.mp hi; rcases (hh _).mp ht with ⟨j, hj⟩
    rcases le_or_gt j m with hle | hgt <;>
      [have := hs.monotone hle; (have := hs.monotone hgt; rw [hk_succ m] at this)] <;> omega
  simp [hf]

/-- Exact product of expected one-step factors up to cycle boundary `k n`. -/
theorem cycleGainProduct_eq_prod_range (Λ Ω : ℝ) {h : ℕ → Bool} {k L : ℕ → ℕ}
    (hk0 : k 0 = 0) (hk_succ : ∀ n, k (n + 1) = k n + L n) (hL_pos : ∀ n, 1 ≤ L n)
    (hh : ∀ t, h t = true ↔ ∃ n, t = k n) (n : ℕ) :
    (∏ s ∈ Finset.range (k n), if h s then Λ else Ω) = cycleGainProduct Λ Ω L n := by
  induction n with | zero => simp [hk0] | succ n ih =>
    rw [cycleGainProduct_succ, ← ih, hk_succ n, Finset.prod_range_add]
    nth_rw 1 [show L n = 1 + (L n - 1) from (Nat.add_sub_of_le (hL_pos n)).symm]
    rw [Finset.prod_range_add, Finset.prod_range_one]
    simp only [add_zero, (hh (k n)).mpr ⟨n, rfl⟩, ↓reduceIte,
      prod_open_between_cycles hk_succ hL_pos hh le_rfl]

/-- Pointwise cycle-decomposition partial-sum bound up to horizon `T`. -/
theorem sum_range_le_sum_cycleSumFactor {Ωp : Type*} {humanClosed : ℕ → Ωp → Bool}
    {k L : ℕ → Ωp → ℕ} {Λ Ω : ℝ} (hΛ : 0 ≤ Λ) (hΩ : 0 ≤ Ω)
    (hk0 : ∀ ω, k 0 ω = 0) (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω)
    (hL_pos : ∀ n ω, 1 ≤ L n ω) (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (T : ℕ) (ω : Ωp) :
    ∑ t ∈ Finset.range T, (∏ s ∈ Finset.range t, if humanClosed s ω then Λ else Ω) ≤
      ∑ n ∈ Finset.range T,
        cycleGainProduct Λ Ω (fun j ↦ L j ω) n * cycleSumFactor Λ Ω (L n ω) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (cycle_k_ge_id
    (fun n ↦ k n ω) (fun n ↦ L n ω) (fun n ↦ hk_succ n ω) (fun n ↦ hL_pos n ω) T))
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> assumption).trans_eq ?_
  induction T with | zero => simp [hk0 ω] | succ m ih =>
    rw [hk_succ m ω, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
    have hk_prod := cycleGainProduct_eq_prod_range Λ Ω (hk0 ω) (fun j ↦ hk_succ j ω)
      (fun j ↦ hL_pos j ω) (hhuman ω) m
    have hr_eq r (hr : r ∈ Finset.range (L m ω - 1)) :
        (∏ s ∈ Finset.range (k m ω + (1 + r)), if humanClosed s ω then Λ else Ω) =
          cycleGainProduct Λ Ω (fun j ↦ L j ω) m * (Λ * Ω ^ r) := by
      rw [Finset.prod_range_add, hk_prod, Finset.prod_range_add, Finset.prod_range_one]
      simp only [add_zero, (hhuman ω (k m ω)).mpr ⟨m, rfl⟩, ↓reduceIte, prod_open_between_cycles
        (fun j ↦ hk_succ j ω) (fun j ↦ hL_pos j ω) (hhuman ω) (Finset.mem_range.mp hr).le]
    nth_rw 1 [show L m ω = 1 + (L m ω - 1) from (Nat.add_sub_of_le (hL_pos m ω)).symm]
    rw [Finset.sum_range_add, Finset.sum_range_one, add_zero, hk_prod, Finset.sum_congr rfl hr_eq,
      cycleSumFactor_def, mul_add, mul_one, Finset.mul_sum, ← Finset.mul_sum]

private noncomputable def humanClosedFromL (Lseq : ℕ → ℕ) (t : ℕ) : Bool := by
  classical exact decide (∃ n ∈ Finset.range (t + 1), t = ∑ j ∈ Finset.range n, Lseq j)
private lemma measurable_humanClosedFromL : Measurable humanClosedFromL := by classical
  refine Measurable.of_eval fun t ↦ measurable_to_bool ?_
  rw [show (fun Lseq : ℕ → ℕ ↦ humanClosedFromL Lseq t) ⁻¹' {true} = ⋃ n ∈ Finset.range (t + 1),
      (fun Lseq : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, Lseq j) ⁻¹' {t} by
    ext Lseq; simp [humanClosedFromL, eq_comm]]
  exact Finset.measurableSet_biUnion _ fun n _ ↦
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) (measurableSet_singleton t)
private lemma humanClosed_eq_humanClosedFromL {Ωp : Type*} {humanClosed : ℕ → Ωp → Bool}
    {k L : ℕ → Ωp → ℕ} (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω) (ω : Ωp) (t : ℕ) :
    humanClosed t ω = humanClosedFromL (fun s ↦ L s ω) t := by classical
  rw [Bool.eq_iff_iff, hhuman ω t]; simp only [humanClosedFromL, decide_eq_true_eq]
  have hsum j := cycle_k_eq_sum (fun i ↦ k i ω) (fun i ↦ L i ω) (hk0 ω) (fun i ↦ hk_succ i ω) j
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ Finset.mem_range.mpr (Nat.lt_succ_of_le (cycle_k_ge_id
    (fun j ↦ k j ω) (fun j ↦ L j ω) (fun j ↦ hk_succ j ω) (fun j ↦ hL_pos j ω) n)),
    hn.trans (hsum n)⟩, fun ⟨n, _, ht⟩ ↦ ⟨n, ht.trans (hsum n).symm⟩⟩
private lemma integral_comp_nat_of_law {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    [IsProbabilityMeasure P] {Y : Ωp → ℕ} (hY : AEMeasurable Y P) {z : ℕ → ℝ}
    (hY_law : ∀ l, P.real {ω | Y ω = l} = z l) {φ : ℕ → ℝ} (hφ_nn : ∀ l, 0 ≤ φ l)
    (hφ_sum : Summable (fun l : ℕ ↦ φ l * z l)) :
    Integrable (fun ω ↦ φ (Y ω)) P ∧ ∫ ω, φ (Y ω) ∂P = ∑' l : ℕ, φ l * z l := by
  have hmap l : (P.map Y).real {l} = z l := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton l)]
    exact hY_law l
  have hint : Integrable φ (P.map Y) := Measure.sum_smul_dirac (P.map Y) ▸
    integrable_sum_dirac (fun l ↦ measure_ne_top _ {l}) (hφ_sum.congr fun l ↦ by
      rw [show (P.map Y {l}).toReal = z l from hmap l, Real.norm_of_nonneg (hφ_nn l), mul_comm])
  refine ⟨(integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY).mp hint, ?_⟩
  rw [← integral_map hY Measurable.of_discrete.aestronglyMeasurable, integral_countable hint]
  exact tsum_congr fun l ↦ by rw [smul_eq_mul, hmap l, mul_comm]
private lemma summable_cycleSumFactor_mul {z : ℕ → ℝ} {Λ Ω : ℝ} (hΛ : 0 ≤ Λ) (hΩ : 0 ≤ Ω)
    (hz_nn : ∀ l, 0 ≤ z l) (hz_sum : HasSum z 1)
    (hz_exp : Summable (fun l : ℕ ↦ Ω ^ (l - 1) * z l))
    (hz_mean : Ω = 1 → Summable (fun l : ℕ ↦ (l : ℝ) * z l)) :
    Summable (fun l : ℕ ↦ cycleSumFactor Λ Ω l * z l) := by
  have hnn l : 0 ≤ cycleSumFactor Λ Ω l * z l :=
    mul_nonneg (cycleSumFactor_nonneg hΛ hΩ l) (hz_nn l)
  rcases lt_trichotomy Ω 1 with hΩ_lt | rfl | hΩ_gt
  · refine Summable.of_nonneg_of_le hnn (fun l ↦ mul_le_mul_of_nonneg_right ?_ (hz_nn l))
      (hz_sum.summable.mul_left (1 + Λ * (1 - Ω)⁻¹))
    rw [cycleSumFactor_def]; gcongr
    exact ((summable_geometric_of_lt_one hΩ hΩ_lt).sum_le_tsum _
      fun _ _ ↦ pow_nonneg hΩ _).trans_eq (hasSum_geometric_of_lt_one hΩ hΩ_lt).tsum_eq
  · refine Summable.of_nonneg_of_le hnn (fun l ↦ ?_)
      (hz_sum.summable.add ((hz_mean rfl).mul_left Λ))
    have hle : cycleSumFactor Λ 1 l ≤ 1 + Λ * l := by
      simp only [cycleSumFactor_def, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]; gcongr; exact Nat.cast_le.mpr (Nat.sub_le l 1)
    exact (mul_le_mul_of_nonneg_right hle (hz_nn l)).trans_eq (by ring)
  · refine Summable.of_nonneg_of_le hnn (fun l ↦ ?_)
      (hz_sum.summable.add (hz_exp.mul_left (Λ / (Ω - 1))))
    have hgeom : ∑ r ∈ Finset.range (l - 1), Ω ^ r ≤ Ω ^ (l - 1) / (Ω - 1) := by
      rw [le_div_iff₀ (sub_pos.mpr hΩ_gt), geom_sum_mul Ω (l - 1)]; linarith
    have hle : cycleSumFactor Λ Ω l ≤ 1 + Λ * (Ω ^ (l - 1) / (Ω - 1)) := by
      rw [cycleSumFactor_def]; gcongr
    exact (mul_le_mul_of_nonneg_right hle (hz_nn l)).trans_eq (by ring)
private lemma integral_cycleGainProduct_mul_cycleSumFactor {Ωp : Type*} [MeasurableSpace Ωp]
    {P : Measure Ωp} [IsProbabilityMeasure P] {L : ℕ → Ωp → ℕ} {z : ℕ → ℝ} {Λ Ω : ℝ}
    (hΛ : 0 ≤ Λ) (hΩ : 0 ≤ Ω) (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} = z l)
    (hstep_sum : Summable (fun l : ℕ ↦ (Λ * Ω ^ (l - 1)) * z l))
    (hcsf_sum : Summable (fun l : ℕ ↦ cycleSumFactor Λ Ω l * z l)) (n : ℕ) :
    Integrable (fun ω ↦ cycleGainProduct Λ Ω (fun j ↦ L j ω) n * cycleSumFactor Λ Ω (L n ω)) P ∧
      ∫ ω, cycleGainProduct Λ Ω (fun j ↦ L j ω) n * cycleSumFactor Λ Ω (L n ω) ∂P =
        (Λ * ∑' l : ℕ, Ω ^ (l - 1) * z l) ^ n * (∑' l : ℕ, cycleSumFactor Λ Ω l * z l) := by
  let W j ω := if j = n then cycleSumFactor Λ Ω (L j ω) else Λ * Ω ^ (L j ω - 1)
  have hW_ind : iIndepFun W P := hL_indep.comp (fun j l ↦
    if j = n then cycleSumFactor Λ Ω l else Λ * Ω ^ (l - 1)) fun _ ↦ Measurable.of_discrete
  have hW_law j : Integrable (W j) P ∧ ∫ ω, W j ω ∂P = if j = n then
      ∑' l : ℕ, cycleSumFactor Λ Ω l * z l else Λ * ∑' l : ℕ, Ω ^ (l - 1) * z l := by
    by_cases hj : j = n
    · subst hj; simpa [W] using integral_comp_nat_of_law (hL_meas j) (hL_law j)
        (cycleSumFactor_nonneg hΛ hΩ) hcsf_sum
    · simpa [W, hj, mul_assoc, tsum_mul_left] using integral_comp_nat_of_law (hL_meas j)
        (hL_law j) (fun l ↦ mul_nonneg hΛ (pow_nonneg hΩ _)) hstep_sum
  have hprod := iIndepFun_finset_prod hW_ind (fun j ↦ (hW_law j).1) (Finset.range n)
  have hind_last : IndepFun (fun ω ↦ ∏ j ∈ Finset.range n, W j ω) (W n) P :=
    (funext fun ω ↦ Finset.prod_apply ω (Finset.range n) W) ▸
      hW_ind.indepFun_finsetProd_of_notMem₀ (fun j ↦ (hW_law j).1.aemeasurable)
        Finset.notMem_range_self
  rw [show (fun ω ↦ cycleGainProduct Λ Ω (fun j ↦ L j ω) n * cycleSumFactor Λ Ω (L n ω)) =
      fun ω ↦ (∏ j ∈ Finset.range n, W j ω) * W n ω by
    ext ω; simp only [cycleGainProduct_def, W, ↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]]
  refine ⟨hind_last.integrable_mul hprod.1 (hW_law n).1, ?_⟩
  rw [hind_last.integral_fun_mul_eq_mul_integral hprod.1.aestronglyMeasurable
      (hW_law n).1.aestronglyMeasurable, hprod.2,
    Finset.prod_congr rfl (g := fun _ ↦ Λ * ∑' l : ℕ, Ω ^ (l - 1) * z l) fun j hj ↦ by
      simp [(hW_law j).2, (Finset.mem_range.mp hj).ne],
    Finset.prod_const, Finset.card_range]; simp [(hW_law n).2]
private lemma humanStepFactor_nonneg {αHM αH p : ℝ} (hHM : 0 ≤ αHM) (hH : 0 ≤ αH)
    (hp : p ∈ Set.Icc 0 1) : 0 ≤ humanStepFactor αHM αH p := humanStepFactor_def αHM αH p ▸
  add_nonneg (mul_nonneg hHM (sub_nonneg.mpr hp.2)) (mul_nonneg hH hp.1)
private lemma machineStepFactor_nonneg {αM α p : ℝ} (hM : 0 ≤ αM) (hα : 0 ≤ α)
    (hp : p ∈ Set.Icc 0 1) : 0 ≤ machineStepFactor αM α p := machineStepFactor_def αM α p ▸
  add_nonneg (mul_nonneg hM (sub_nonneg.mpr hp.2)) (mul_nonneg hα hp.1)

variable {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp} [IsProbabilityMeasure P]
  {ls : ℕ} {V : EuclideanSpace ℝ (Fin ls) → ℝ} {x : ℕ → Ωp → EuclideanSpace ℝ (Fin ls)}
  {humanClosed machineClosed : ℕ → Ωp → Bool} {k L : ℕ → Ωp → ℕ} {αHM αM αH α : ℝ}

/-- Theorem 1 (`\label{threm:stability}`, eq. 21): `Λ * ∑' l, Ω ^ (l - 1) * z l < 1` suffices. -/
theorem whmc_stochastic_stability {pBarM : ℝ} {z : ℕ → ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hpM : pBarM ∈ Set.Icc 0 1) (hm_indep : iIndepFun machineClosed P)
    (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = pBarM) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} = z l) (hz_sum : HasSum z 1)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P)
    (hz_exp : Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ (l - 1) * z l))
    (hz_mean : machineStepFactor αM α pBarM = 1 → Summable (fun l : ℕ ↦ (l : ℝ) * z l))
    (hstab : humanStepFactor αHM αH pBarM *
      (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ (l - 1) * z l) < 1) :
    IsStochasticallyStable P V x := by
  rw [isStochasticallyStable_iff]; refine ⟨hB.lyapunovLike, integrable_lyapunov_cost hB, ?_⟩
  let Λ := humanStepFactor αHM αH pBarM; let Ω := machineStepFactor αM α pBarM
  have hΛ := humanStepFactor_nonneg hB.αHM_nonneg hB.αH_nonneg hpM
  have hΩ := machineStepFactor_nonneg hB.αM_nonneg hB.α_pos.le hpM
  have hz_nn l : 0 ≤ z l := by rw [← hL_law 0 l]; exact measureReal_nonneg
  have hh_eq : (fun ω s ↦ humanClosed s ω) = fun ω ↦ humanClosedFromL (fun s ↦ L s ω) :=
    funext fun ω ↦ funext fun s ↦ humanClosed_eq_humanClosedFromL hk0 hk_succ hL_pos hhuman ω s
  have hh_meas s : AEMeasurable (humanClosed s) P :=
    (show humanClosed s = fun ω ↦ humanClosedFromL (fun j ↦ L j ω) s from
      funext fun ω ↦ congrFun (congrFun hh_eq ω) s) ▸ ((measurable_pi_apply s).comp
      measurable_humanClosedFromL).comp_aemeasurable (aemeasurable_pi_iff.mpr hL_meas)
  have hHm_indep : IndepFun (fun ω s ↦ humanClosed s ω) (fun ω s ↦ machineClosed s ω) P :=
    hh_eq ▸ hLm_indep.comp measurable_humanClosedFromL measurable_id
  have hV_Hm_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ humanClosed s ω, fun s ↦ machineClosed s ω)) P :=
    (show (fun ω ↦ (fun s ↦ humanClosed s ω, fun s ↦ machineClosed s ω)) = Prod.map
        humanClosedFromL id ∘ fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω) from
      funext fun ω ↦ Prod.ext (congrFun hh_eq ω) rfl) ▸
      hV_indep.comp measurable_id (measurable_humanClosedFromL.prodMap measurable_id)
  let r := Λ * ∑' l : ℕ, Ω ^ (l - 1) * z l; let C := ∑' l : ℕ, cycleSumFactor Λ Ω l * z l
  have hr_nn : 0 ≤ r := mul_nonneg hΛ (tsum_nonneg fun l ↦ mul_nonneg (pow_nonneg hΩ _) (hz_nn l))
  have hC_nn : 0 ≤ C := tsum_nonneg fun l ↦ mul_nonneg (cycleSumFactor_nonneg hΛ hΩ l) (hz_nn l)
  refine summable_of_sum_range_le (c := (∫ ω, V (x 0 ω) ∂P) * (C * (1 - r)⁻¹))
    (fun t ↦ integral_nonneg fun ω ↦ hB.lyapunovLike.nonneg _) fun T ↦ ?_
  have henv_int t : Integrable (fun ω ↦ ∏ s ∈ Finset.range t,
      (if humanClosed s ω then Λ else Ω)) P := Integrable.of_bound
    (Finset.aemeasurable_fun_prod _ fun s _ ↦ (Measurable.of_discrete (f := fun b : Bool ↦
      if b then Λ else Ω)).comp_aemeasurable (hh_meas s)).aestronglyMeasurable ((max Λ Ω) ^ t)
    (.of_forall fun ω ↦ by
      rw [norm_prod]; exact (Finset.prod_le_prod₀ (g := fun _ ↦ max Λ Ω) (fun _ _ ↦ norm_nonneg _)
        fun s _ ↦ by split_ifs <;> [exact (Real.norm_of_nonneg hΛ).trans_le (le_max_left _ _);
          exact (Real.norm_of_nonneg hΩ).trans_le (le_max_right _ _)]).trans_eq (by simp))
  have hcycle := integral_cycleGainProduct_mul_cycleSumFactor hΛ hΩ hL_indep hL_meas hL_law
    (by simpa [mul_assoc] using hz_exp.mul_left Λ)
    (summable_cycleSumFactor_mul hΛ hΩ hz_nn hz_sum hz_exp hz_mean)
  refine (Finset.sum_le_sum fun t _ ↦ integral_lyapunov_envelope_le hB hh_meas hm_meas
    hm_indep hm_law hHm_indep hV_Hm_indep t).trans ?_
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_
    (integral_nonneg fun ω ↦ hB.lyapunovLike.nonneg _)
  rw [← integral_finsetSum (Finset.range T) fun t _ ↦ henv_int t]
  refine (integral_mono (integrable_finsetSum _ fun t _ ↦ henv_int t)
    (integrable_finsetSum _ fun n _ ↦ (hcycle n).1)
    (sum_range_le_sum_cycleSumFactor hΛ hΩ hk0 hk_succ hL_pos hhuman T)).trans ?_
  rw [integral_finsetSum (Finset.range T) fun n _ ↦ (hcycle n).1,
    Finset.sum_congr rfl (g := fun n ↦ r ^ n * C) fun n _ ↦ (hcycle n).2, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (((summable_geometric_of_lt_one hr_nn hstab).sum_le_tsum _
    fun n _ ↦ pow_nonneg hr_nn n).trans_eq (hasSum_geometric_of_lt_one hr_nn hstab).tsum_eq)
    hC_nn).trans_eq (mul_comm _ C)

/-- Under `1 ≤ Ω`, paper's literal condition `(∑' l, Ω ^ l * z l) * Λ < 1` implies stability. -/
theorem whmc_stochastic_stability_of_paper_condition {pBarM : ℝ} {z : ℕ → ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hpM : pBarM ∈ Set.Icc 0 1) (hm_indep : iIndepFun machineClosed P)
    (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = pBarM) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} = z l) (hz_sum : HasSum z 1)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P)
    (hΩ_ge : 1 ≤ machineStepFactor αM α pBarM)
    (hz_exp : Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ l * z l))
    (hz_mean : machineStepFactor αM α pBarM = 1 → Summable (fun l : ℕ ↦ (l : ℝ) * z l))
    (hstab_paper : (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ l * z l) *
      humanStepFactor αHM αH pBarM < 1) : IsStochasticallyStable P V x := by
  have hz_nn l : 0 ≤ z l := by rw [← hL_law 0 l]; exact measureReal_nonneg
  have hle l : (machineStepFactor αM α pBarM) ^ (l - 1) * z l ≤
      (machineStepFactor αM α pBarM) ^ l * z l :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΩ_ge (Nat.sub_le l 1)) (hz_nn l)
  have hz_exp' := Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hΩ_ge) _) (hz_nn l)) hle hz_exp
  exact whmc_stochastic_stability hB hpM hm_indep hm_meas hm_law hk0 hk_succ hL_pos hhuman
    hL_indep hL_meas hL_law hz_sum hLm_indep hV_indep hz_exp' hz_mean <|
    (mul_le_mul_of_nonneg_left (hz_exp'.tsum_le_tsum hle hz_exp) (humanStepFactor_nonneg
      hB.αHM_nonneg hB.αH_nonneg hpM)).trans_lt (by simpa [mul_comm] using hstab_paper)

/-- Instantiation of Theorem 1 with `closedLoopIntervalProb` (`ControlLoopDistributions`). -/
theorem whmc_stochastic_stability_of_closedLoopIntervalProb {S : Type*} [Fintype S]
    {pBarM pBarH : ℝ} {N : ℕ} {Θ : ℕ → ℝ} {M : Matrix S S ℝ} {v : S → ℝ} {lag : S → ℕ}
    (hN : 1 ≤ N) (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (hM : IsStochasticMatrix M) (hv : IsProbDist v)
    (hlag : ∀ s, 1 ≤ lag s) (hpH0 : 0 ≤ pBarH) (hpH1 : pBarH < 1)
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hpM : pBarM ∈ Set.Icc 0 1) (hm_indep : iIndepFun machineClosed P)
    (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = pBarM) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} =
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P)
    (hz_exp : Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ (l - 1) *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l))
    (hstab : humanStepFactor αHM αH pBarM * (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ (l - 1) *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l) < 1) :
    IsStochasticallyStable P V x :=
  have hw_nn := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  whmc_stochastic_stability hB hpM hm_indep hm_meas hm_law hk0 hk_succ hL_pos hhuman hL_indep
    hL_meas hL_law (hasSum_closedLoopIntervalProb_eq_one
      (fun _ hm ↦ shDelayConv_zero_of_lt (shDelayProb_zero N Θ) hm)
      (fun _ hm ↦ lagSumProb_zero_of_lt M v hlag hm) (fun m _ ↦ shDelayConv_nonneg hw_nn m)
      (fun m _ ↦ lagSumProb_nonneg hM.1 hv.nonneg lag m) (fun _ hm ↦ hasSum_shDelayConv_eq_one hm
        (shDelayProb_zero N Θ) hw_nn (hasSum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti))
      (fun m _ ↦ sum_lagSumProb_eq_one hM hv lag m) hpH0 hpH1) hLm_indep hV_indep hz_exp
    (fun _ ↦ summable_nat_mul_closedLoopIntervalProb hN hΘN0 hΘN1 hΘ1 hanti hM hv hlag hpH0 hpH1)
    hstab

end CycleStability

/-! ### 4. Special Cases and Proposition 1 -/

section SpecialCases

private lemma shDelayConv_errorFree_one {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ1 : Θ 1 = 0)
    (hΘN : Θ N = 0) (hanti : AntitoneOn Θ (Set.Icc 1 N)) :
    shDelayConv (shDelayProb N Θ) 1 = Pi.single 1 1 := by
  have herr := shDelayProb_errorFree hN hΘ1 hΘN hanti
  ext k; rw [shDelayConv_one_apply]; by_cases hk : k = 1 <;> simp [hk, herr.1, herr.2]

/-- Under error-free channels and injective `lag`, value at `lag s + 2` equals `v s`. -/
theorem closedLoopIntervalProb_errorFree_of_injective {S : Type*} [Fintype S]
    {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ1 : Θ 1 = 0) (hΘN : Θ N = 0)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) {M : Matrix S S ℝ} {v : S → ℝ} {lag : S → ℕ}
    (hlag : ∀ s, 1 ≤ lag s) (hlag_inj : Function.Injective lag) (s : S) :
    closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) 0 (lag s + 2) =
      v s := by
  rw [closedLoopIntervalProb_errorFree (shDelayConv_errorFree_one hN hΘ1 hΘN hanti) (hlag s),
    lagSumProb_one, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)
      fun s' _ hs' ↦ by simp [hlag_inj.ne hs']]; simp

/-- Evaluation of `∑' l, αM ^ (l - 1) * z l` under error-free channels, explaining `lag s + 1`. -/
theorem tsum_pow_mul_closedLoopIntervalProb_errorFree {S : Type*} [Fintype S]
    {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ1 : Θ 1 = 0) (hΘN : Θ N = 0)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (M : Matrix S S ℝ) (v : S → ℝ) {lag : S → ℕ}
    (hlag : ∀ s, 1 ≤ lag s) (αM : ℝ) :
    Summable (fun l : ℕ ↦ αM ^ (l - 1) *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) 0 l) ∧
      ∑' l : ℕ, αM ^ (l - 1) *
        closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) 0 l =
          ∑ s : S, αM ^ (lag s + 1) * v s := by
  let z := closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) 0
  have hfun : (fun l : ℕ ↦ αM ^ (l - 1) * z l) =
      fun l ↦ ∑ s : S, if l = lag s + 2 then αM ^ (lag s + 1) * v s else 0 := by
    ext l; dsimp only [z]; by_cases hl : l < 3
    · rw [closedLoopIntervalProb_zero_of_lt_three (fun _ hm ↦ lagSumProb_zero_of_lt M v hlag hm)
        0 hl, mul_zero]; symm
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun _ ↦ by have := hlag s; omega
    · nth_rw 2 [show l = (l - 2) + 2 by omega]
      rw [closedLoopIntervalProb_errorFree (shDelayConv_errorFree_one hN hΘ1 hΘN hanti)
        (by omega), lagSumProb_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        by_cases h2 : l = lag s + 2 <;> [(subst h2; simp); simp [show lag s ≠ l - 2 by omega, h2]]
  have htot := hasSum_sum fun s (_ : s ∈ (Finset.univ : Finset S)) ↦
    hasSum_ite_eq (lag s + 2) (αM ^ (lag s + 1) * v s)
  rw [hfun]; exact ⟨htot.summable, htot.tsum_eq⟩

/-- Evaluation and equivalence of the machine-only stability criterion (eq. 26). -/
theorem machine_only_criterion_iff {αM α pBarM : ℝ} (hα : 0 < α) (hp0 : 0 ≤ pBarM)
    (hαp : α * pBarM < 1) :
    (αM / α) * (∑' l : ℕ, α ^ l * openHumanCountProb pBarM l) =
      αM * (1 - pBarM) / (1 - α * pBarM) ∧
    ((αM / α) * (∑' l : ℕ, α ^ l * openHumanCountProb pBarM l) < 1 ↔
      machineStepFactor αM α pBarM < 1) := by
  have hsum : HasSum (fun l : ℕ ↦ α ^ l * openHumanCountProb pBarM l)
      (α * (1 - pBarM) / (1 - α * pBarM)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.range_one, Finset.sum_singleton, pow_zero,
      openHumanCountProb_zero, mul_zero, sub_zero]
    exact ((hasSum_geometric_of_lt_one (mul_nonneg hα.le hp0) hαp).mul_left
      (α * (1 - pBarM))).congr_fun fun n ↦ by
        rw [openHumanCountProb_succ, pow_succ', mul_pow]; ring
  have heq : (αM / α) * (∑' l : ℕ, α ^ l * openHumanCountProb pBarM l) =
      αM * (1 - pBarM) / (1 - α * pBarM) := by rw [hsum.tsum_eq]; field_simp [hα.ne']
  rw [heq, div_lt_one (sub_pos.mpr hαp), machineStepFactor_def]
  exact ⟨rfl, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

variable {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp} [IsProbabilityMeasure P]
  {ls : ℕ} {V : EuclideanSpace ℝ (Fin ls) → ℝ} {x : ℕ → Ωp → EuclideanSpace ℝ (Fin ls)}
  {humanClosed machineClosed : ℕ → Ωp → Bool} {k L : ℕ → Ωp → ℕ} {αHM αM αH α : ℝ}

/-- Special case 1 (`\label{eq:Error-Free}`, eq. 24): under error-free channels (`pBarM = 0`,
`pBarH = 0`, `Θ 1 = Θ N = 0`), `αHM * ∑ s, αM ^ (lag s + 1) * v s < 1` implies stability. -/
theorem error_free_stochastic_stability {S : Type*} [Fintype S] {N : ℕ} {Θ : ℕ → ℝ}
    {M : Matrix S S ℝ} {v : S → ℝ} {lag : S → ℕ} (hN : 1 ≤ N) (hΘ1 : Θ 1 = 0) (hΘN : Θ N = 0)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (hM : IsStochasticMatrix M) (hv : IsProbDist v)
    (hlag : ∀ s, 1 ≤ lag s) (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hm_indep : iIndepFun machineClosed P) (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = 0) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} =
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) 0 l)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P)
    (hstab : αHM * (∑ s : S, αM ^ (lag s + 1) * v s) < 1) : IsStochasticallyStable P V x := by
  obtain ⟨hz_exp, htsum⟩ :=
    tsum_pow_mul_closedLoopIntervalProb_errorFree hN hΘ1 hΘN hanti M v hlag αM
  exact whmc_stochastic_stability_of_closedLoopIntervalProb hN hΘN.ge (by rw [hΘN]; norm_num)
    (by rw [hΘ1]; norm_num) hanti hM hv hlag le_rfl zero_lt_one hB ⟨le_rfl, zero_le_one⟩
    hm_indep hm_meas hm_law hk0 hk_succ hL_pos hhuman hL_indep hL_meas hL_law hLm_indep
    hV_indep (by simpa [machineStepFactor_zero] using hz_exp)
    (by simpa [humanStepFactor_zero, machineStepFactor_zero, htsum] using hstab)

/-- Special case 2 (eq. 25, `pBarM = 1`): `αH * ∑' l, α ^ (l - 1) * z l < 1` gives stability. -/
theorem human_only_stochastic_stability {z : ℕ → ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hm_indep : iIndepFun machineClosed P) (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = 1) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} = z l) (hz_sum : HasSum z 1)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P)
    (hz_exp : Summable (fun l : ℕ ↦ α ^ (l - 1) * z l))
    (hz_mean : α = 1 → Summable (fun l : ℕ ↦ (l : ℝ) * z l))
    (hstab : αH * (∑' l : ℕ, α ^ (l - 1) * z l) < 1) : IsStochasticallyStable P V x :=
  whmc_stochastic_stability hB ⟨zero_le_one, le_rfl⟩ hm_indep hm_meas hm_law hk0 hk_succ
    hL_pos hhuman hL_indep hL_meas hL_law hz_sum hLm_indep hV_indep
    (by simpa [machineStepFactor_one] using hz_exp)
    (by simpa [machineStepFactor_one] using hz_mean)
    (by simpa [humanStepFactor_one, machineStepFactor_one] using hstab)

/-- Paper's literal human-only condition (`\label{SpecialCaseHumanOnly}`, eq. 25) when `1 ≤ α`. -/
theorem human_only_stochastic_stability_of_one_le {z : ℕ → ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hm_indep : iIndepFun machineClosed P) (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = 1) (hk0 : ∀ ω, k 0 ω = 0)
    (hk_succ : ∀ n ω, k (n + 1) ω = k n ω + L n ω) (hL_pos : ∀ n ω, 1 ≤ L n ω)
    (hhuman : ∀ ω t, humanClosed t ω = true ↔ ∃ n, t = k n ω)
    (hL_indep : iIndepFun L P) (hL_meas : ∀ n, AEMeasurable (L n) P)
    (hL_law : ∀ n l, P.real {ω | L n ω = l} = z l) (hz_sum : HasSum z 1)
    (hLm_indep : IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ machineClosed s ω) P)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω))
      (fun ω ↦ (fun s ↦ L s ω, fun s ↦ machineClosed s ω)) P) (hα_ge : 1 ≤ α)
    (hz_exp : Summable (fun l : ℕ ↦ α ^ l * z l))
    (hz_mean : α = 1 → Summable (fun l : ℕ ↦ (l : ℝ) * z l))
    (hstab : αH * (∑' l : ℕ, α ^ l * z l) < 1) : IsStochasticallyStable P V x :=
  whmc_stochastic_stability_of_paper_condition hB ⟨zero_le_one, le_rfl⟩ hm_indep hm_meas hm_law
    hk0 hk_succ hL_pos hhuman hL_indep hL_meas hL_law hz_sum hLm_indep hV_indep
    (by simpa [machineStepFactor_one] using hα_ge) (by simpa [machineStepFactor_one] using hz_exp)
    (by simpa [machineStepFactor_one] using hz_mean)
    (by simpa [humanStepFactor_one, machineStepFactor_one, mul_comm] using hstab)

/-- Proposition 1 (`\label{prop:MachineStability}`, eq. 26): with open human loop (`pBarM < 1`,
`α * pBarM < 1`), `(αM / α) * ∑' l, α ^ l * openHumanCountProb pBarM l < 1` implies stability. -/
theorem machine_only_stochastic_stability {pBarM : ℝ}
    (hB : IsLyapunovGainBound P V x humanClosed machineClosed αHM αM αH α)
    (hh_open : ∀ t ω, humanClosed t ω = false) (hp0 : 0 ≤ pBarM) (hp1 : pBarM < 1)
    (hαp : α * pBarM < 1) (hm_indep : iIndepFun machineClosed P)
    (hm_meas : ∀ s, AEMeasurable (machineClosed s) P)
    (hm_law : ∀ s, P.real {ω | machineClosed s ω = false} = pBarM)
    (hV_indep : IndepFun (fun ω ↦ V (x 0 ω)) (fun ω s ↦ machineClosed s ω) P)
    (hstab : (αM / α) * (∑' l : ℕ, α ^ l * openHumanCountProb pBarM l) < 1) :
    IsStochasticallyStable P V x := by
  rw [isStochasticallyStable_iff]
  have hh_eq : (fun ω s ↦ humanClosed s ω) = fun _ _ ↦ false := by ext ω s; exact hh_open s ω
  have hbound t : ∫ ω, V (x t ω) ∂P ≤ (∫ ω, V (x 0 ω) ∂P) * (machineStepFactor αM α pBarM) ^ t :=
    (integral_lyapunov_envelope_le hB (fun s ↦ (funext (hh_open s)) ▸ aemeasurable_const)
      hm_meas hm_indep hm_law (hh_eq ▸ indepFun_const_left _ _)
      ((show (fun ω ↦ (fun s ↦ humanClosed s ω, fun s ↦ machineClosed s ω)) =
          (fun m ↦ (fun _ ↦ false, m)) ∘ fun ω s ↦ machineClosed s ω from
        funext fun ω ↦ Prod.ext (congrFun hh_eq ω) rfl) ▸
        hV_indep.comp measurable_id (measurable_const.prodMk measurable_id)) t).trans_eq
      (by simp [hh_open])
  exact ⟨hB.lyapunovLike, integrable_lyapunov_cost hB, Summable.of_nonneg_of_le
    (fun t ↦ integral_nonneg fun ω ↦ hB.lyapunovLike.nonneg _) hbound
    ((summable_geometric_of_lt_one (machineStepFactor_nonneg hB.αM_nonneg hB.α_pos.le
      ⟨hp0, hp1.le⟩) ((machine_only_criterion_iff hB.α_pos hp0 hαp).2.mp hstab)).mul_left _)⟩

end SpecialCases

end Papers.arxiv_2410_14153
