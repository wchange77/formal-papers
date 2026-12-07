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

public import PaperLib.InformationTheory.ChannelCapacity.FiniteBlocklength.Dispersion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wireless Human-Machine Collaboration System Definitions

Core system dynamics, finite-blocklength wireless control-loop error probabilities, HARQ block
error rates, Lyapunov-like cost functions, collaborative control performance functionals, and
stochastic stability definitions for Wireless Human-Machine Collaboration (WHMC) systems.

## Main declarations

* `Papers.arxiv_2410_14153.plantTrajectory`: discrete-time nonlinear plant trajectory
  $\mathbf{x}(t + 1) = f(\mathbf{x}(t), \mathbf{u}_H(t), \mathbf{u}_M(t), \mathbf{w}(t))$.
* `Papers.arxiv_2410_14153.machineControlInput`: packet-gated machine control input
  $\mathbf{u}_M(t)$.
* `Papers.arxiv_2410_14153.humanLoopDuration`, `Papers.arxiv_2410_14153.humanControlInput`:
  human control loop total delay $\tau_{SHA}(t')$ and delayed human control input
  $\mathbf{u}_H(t)$.
* `Papers.arxiv_2410_14153.shannonCapacityBits`,
  `Papers.arxiv_2410_14153.channelDispersionBits`,
  `Papers.arxiv_2410_14153.fblBlockErrorRate`: finite-blocklength normal-approximation packet
  decoding error probability $\varepsilon(\gamma)$ and its connection to
  `InformationTheory.fblDecodingError`.
* `Papers.arxiv_2410_14153.tiHarqErrorProb`, `Papers.arxiv_2410_14153.ccHarqErrorProb`,
  `Papers.arxiv_2410_14153.irHarqErrorProb`: Type-I, Chase-Combining, and Incremental-Redundancy
  HARQ decoding error probabilities after $r$ transmission attempts.
* `Papers.arxiv_2410_14153.openMachineProb`,
  `Papers.arxiv_2410_14153.expectedOpenMachineProb`,
  `Papers.arxiv_2410_14153.openHumanProb`,
  `Papers.arxiv_2410_14153.expectedOpenHumanProb`: instantaneous and expected open-loop
  probabilities of the machine and human wireless control loops.
* `Papers.arxiv_2410_14153.IsLyapunovLike`: radially unbounded positive-definite cost functions
  $V : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,l_s) \to \mathbb{R}$.
* `Papers.arxiv_2410_14153.IsStochasticallyStable`: infinite-horizon expected cumulative cost
  summability $\sum_{t=0}^{\infty} \mathbb{E}[V(\mathbf{x}(t))] < \infty$.
* `Papers.arxiv_2410_14153.ControlLoopCase`, `Papers.arxiv_2410_14153.loopStatusCase`,
  `Papers.arxiv_2410_14153.lyapunovCaseGain`, `Papers.arxiv_2410_14153.IsLyapunovGainBound`:
  the four open/closed loop regimes and one-step Lyapunov gain bounds.
* `Papers.arxiv_2410_14153.machineStepFactor`, `Papers.arxiv_2410_14153.humanStepFactor`:
  expected one-step Lyapunov factors $\Omega = \alpha_M(1 - \bar{p}_M) + \alpha\bar{p}_M$ and
  $\Lambda = \alpha_{HM}(1 - \bar{p}_M) + \alpha_H\bar{p}_M$.
* `Papers.arxiv_2410_14153.controlPerformanceCost`: quadratic state-penalty cost
  $J(\mathbf{x}) = \mathbf{x}^\top \mathbf{P} \mathbf{x}$.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section II:
  plant dynamics `\label{NLTI}`, machine control `\label{eq:MachineControl}`, human control
  `\label{eq:HumanControl}`, and loop duration `\label{eq:DuraH}`.
* Section III-A: finite-blocklength error rate `\label{BLER:NoHARQ}`,
  open-loop probabilities `\label{Pr_OpenMachineLoop}`--`\label{ExPr_OpenHumanLoop}`, and HARQ
  error probabilities `\label{EqBLERinSHchannel}`.
* Section III-B: Definition 1 and Assumption 1.
* Section IV-B: Definition 2 (Collaborative Control Performance).

## Formalization Notes

* In `\label{Pr_OpenMachineLoop}` (lines 260--263 of `Human_Machine_Collaboration.tex`), the first
  equality writes $p_M(t) = \mathbb{P}[\zeta_{SC}(t) = \zeta_{CA}(t) = 1]$ (the closed-loop
  probability) before immediately evaluating it on the next line as the open-loop probability
  $1 - (1 - \varepsilon(\gamma_{SC}(t)))(1 - \varepsilon(\gamma_{CA}(t)))$, which is used
  throughout `\label{ExPr_OpenMachineLoop}` and Section III-B. `openMachineProb` formalizes the
  open-loop probability $1 - (1 - \varepsilon_{SC})(1 - \varepsilon_{CA})$.
-/

public section

namespace Papers.arxiv_2410_14153

open MeasureTheory ProbabilityTheory Filter Topology BigOperators PaperLib

/-! ### Section II: Nonlinear Discrete-Time Plant and Dual Wireless Control Loops -/

section SystemDynamics

variable {X UH UM W : Type*}

/-- Discrete-time nonlinear time-invariant plant state trajectory generated from initial state
`x₀` by iterating $\mathbf{x}(t + 1) = f(\mathbf{x}(t), \mathbf{u}_H(t), \mathbf{u}_M(t),
\mathbf{w}(t))$. -/
def plantTrajectory (f : X → UH → UM → W → X) (x₀ : X)
    (uH : ℕ → UH) (uM : ℕ → UM) (w : ℕ → W) : ℕ → X
  | 0 => x₀
  | t + 1 => f (plantTrajectory f x₀ uH uM w t) (uH t) (uM t) (w t)

lemma plantTrajectory_def (f : X → UH → UM → W → X) (x₀ : X)
    (uH : ℕ → UH) (uM : ℕ → UM) (w : ℕ → W) :
    plantTrajectory f x₀ uH uM w =
      Nat.rec x₀ (fun t xt ↦ f xt (uH t) (uM t) (w t)) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp [plantTrajectory, ih]

@[simp, grind =]
lemma plantTrajectory_zero (f : X → UH → UM → W → X) (x₀ : X)
    (uH : ℕ → UH) (uM : ℕ → UM) (w : ℕ → W) :
    plantTrajectory f x₀ uH uM w 0 = x₀ := by
  rfl

@[simp, grind =]
lemma plantTrajectory_succ (f : X → UH → UM → W → X) (x₀ : X)
    (uH : ℕ → UH) (uM : ℕ → UM) (w : ℕ → W) (t : ℕ) :
    plantTrajectory f x₀ uH uM w (t + 1) =
      f (plantTrajectory f x₀ uH uM w t) (uH t) (uM t) (w t) := by
  rfl

/-- Packet-gated machine control input $\mathbf{u}_M(t)$: applies policy `fM (x t)` when both
sensor-controller (`ζSC t`) and controller-actuator (`ζCA t`) transmissions succeed, and outputs
`0` otherwise. -/
def machineControlInput [Zero UM] (fM : X → UM) (x : ℕ → X)
    (ζSC ζCA : ℕ → Bool) (t : ℕ) : UM :=
  if ζCA t && ζSC t then fM (x t) else 0

lemma machineControlInput_def [Zero UM] (fM : X → UM) (x : ℕ → X)
    (ζSC ζCA : ℕ → Bool) (t : ℕ) :
    machineControlInput fM x ζSC ζCA t = if ζCA t && ζSC t then fM (x t) else 0 := by
  rfl

@[simp, grind =]
lemma machineControlInput_of_closed [Zero UM] (fM : X → UM) (x : ℕ → X)
    {ζSC ζCA : ℕ → Bool} {t : ℕ} (hSC : ζSC t = true) (hCA : ζCA t = true) :
    machineControlInput fM x ζSC ζCA t = fM (x t) := by
  simp [machineControlInput, hSC, hCA]

@[simp, grind =]
lemma machineControlInput_of_sc_fail [Zero UM] (fM : X → UM) (x : ℕ → X)
    {ζSC ζCA : ℕ → Bool} {t : ℕ} (hSC : ζSC t = false) :
    machineControlInput fM x ζSC ζCA t = 0 := by
  simp [machineControlInput, hSC]

@[simp, grind =]
lemma machineControlInput_of_ca_fail [Zero UM] (fM : X → UM) (x : ℕ → X)
    {ζSC ζCA : ℕ → Bool} {t : ℕ} (hCA : ζCA t = false) :
    machineControlInput fM x ζSC ζCA t = 0 := by
  simp [machineControlInput, hCA]

/-- Duration $\tau_{SHA}(t') = \tau_{SH}(t') + \tau_H(t') + \tau_{HA}$ of the $t'$-th human
control loop, summing the sensor-human transmission delay, human decision lag, and human-actuator
downlink delay $\tau_{HA} = 1$. -/
def humanLoopDuration (τSH τH : ℕ → ℕ) (τHA : ℕ := 1) (t' : ℕ) : ℕ :=
  τSH t' + τH t' + τHA

lemma humanLoopDuration_def (τSH τH : ℕ → ℕ) (τHA : ℕ) (t' : ℕ) :
    humanLoopDuration τSH τH τHA t' = τSH t' + τH t' + τHA := by
  rfl

@[simp, grind =]
lemma humanLoopDuration_apply (τSH τH : ℕ → ℕ) (τHA t' : ℕ) :
    humanLoopDuration τSH τH τHA t' = τSH t' + τH t' + τHA := by
  rfl

/-- Delayed packet-gated human control input $\mathbf{u}_H(t)$: when time `t` coincides with a
human-loop boundary `κ t'` with successful HA downlink `ζHA t' = true` and `τSHA t' ≤ t`, applies
`fH (x (t - τSHA t'))`; outputs `0` otherwise. -/
noncomputable def humanControlInput [Zero UH] (fH : X → UH) (x : ℕ → X)
    (κ τSHA : ℕ → ℕ) (ζHA : ℕ → Bool) (t : ℕ) : UH := by
  classical
  exact if h : ∃ t', κ t' = t ∧ ζHA t' = true ∧ τSHA t' ≤ t then
    fH (x (t - τSHA (Classical.choose h)))
  else 0

/-- When `κ` is injective and loop `t'` closes at time `t` with causal delay `τSHA t' ≤ t`,
`humanControlInput` reduces to `fH (x (t - τSHA t'))`. -/
lemma humanControlInput_of_unique_closed [Zero UH] (fH : X → UH) (x : ℕ → X)
    {κ τSHA : ℕ → ℕ} {ζHA : ℕ → Bool} {t t' : ℕ}
    (hκ_inj : Function.Injective κ) (hκ : κ t' = t)
    (hHA : ζHA t' = true) (hτ : τSHA t' ≤ t) :
    humanControlInput fH x κ τSHA ζHA t = fH (x (t - τSHA t')) := by
  classical
  have hex : ∃ s, κ s = t ∧ ζHA s = true ∧ τSHA s ≤ t := ⟨t', hκ, hHA, hτ⟩
  simp only [humanControlInput, hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = t' :=
    hκ_inj ((Classical.choose_spec hex).1.trans hκ.symm)
  rw [hchoose]

/-- When no closed human loop satisfies `κ t' = t` and `τSHA t' ≤ t`, `humanControlInput`
returns `0`. -/
lemma humanControlInput_of_not_closed [Zero UH] (fH : X → UH) (x : ℕ → X)
    {κ τSHA : ℕ → ℕ} {ζHA : ℕ → Bool} {t : ℕ}
    (h : ∀ t', κ t' = t → ζHA t' = true → ¬ τSHA t' ≤ t) :
    humanControlInput fH x κ τSHA ζHA t = 0 := by
  classical
  have hne : ¬ ∃ t', κ t' = t ∧ ζHA t' = true ∧ τSHA t' ≤ t := by
    rintro ⟨t', h1, h2, h3⟩
    exact h t' h1 h2 h3
  simp [humanControlInput, hne]

end SystemDynamics

/-! ### Section III-A: Finite-Blocklength Decoding Error, HARQ, and Open-Loop Probabilities -/

section WirelessChannels

/-- Shannon capacity $\mathcal{C}(\gamma) = \log_2(1 + \gamma)$ in bits per channel use at
signal-to-noise ratio $\gamma$. -/
noncomputable def shannonCapacityBits (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

lemma shannonCapacityBits_def (γ : ℝ) :
    shannonCapacityBits γ = Real.logb 2 (1 + γ) := by
  rfl

@[simp, grind =]
lemma shannonCapacityBits_zero : shannonCapacityBits 0 = 0 := by
  simp [shannonCapacityBits]

/-- Channel dispersion $\mathcal{V}(\gamma) = (1 - (1 + \gamma)^{-2})(\log_2 e)^2$ in squared bits
per channel use, expressed via `InformationTheory.channelDispersion`. -/
noncomputable def channelDispersionBits (γ : ℝ) : ℝ :=
  InformationTheory.channelDispersion γ * (Real.logb 2 (Real.exp 1)) ^ 2

lemma channelDispersionBits_def (γ : ℝ) :
    channelDispersionBits γ =
      InformationTheory.channelDispersion γ * (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rfl

@[simp, grind =]
lemma channelDispersionBits_zero : channelDispersionBits 0 = 0 := by
  rw [channelDispersionBits_def, InformationTheory.channelDispersion_zero, zero_mul]

/-- Normal-approximation packet decoding error probability
$\varepsilon(\gamma) = \mathcal{Q}\bigl((\mathcal{C}(\gamma) - b / l_p) /
\sqrt{\mathcal{V}(\gamma) / l_p}\bigr)$ for packet length `lp` (symbols), payload `b` (bits), and
received SNR `γ`. -/
noncomputable def fblBlockErrorRate (lp b γ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ
    ((shannonCapacityBits γ - b / lp) / Real.sqrt (channelDispersionBits γ / lp))

lemma fblBlockErrorRate_def (lp b γ : ℝ) :
    fblBlockErrorRate lp b γ =
      ProbabilityTheory.gaussianQ
        ((shannonCapacityBits γ - b / lp) / Real.sqrt (channelDispersionBits γ / lp)) := by
  rfl

/-- `fblBlockErrorRate` always lies strictly in $(0, 1)$. -/
theorem fblBlockErrorRate_mem_Ioo (lp b γ : ℝ) :
    fblBlockErrorRate lp b γ ∈ Set.Ioo 0 1 :=
  ⟨ProbabilityTheory.gaussianQ_pos _, ProbabilityTheory.gaussianQ_lt_one _⟩

/-- Equivalence between `fblBlockErrorRate` in base-2 capacity/dispersion conventions and
`InformationTheory.fblDecodingError` on a single channel (`Fin 1`) for $l_p > 0$, $\gamma > 0$. -/
theorem fblBlockErrorRate_eq_fblDecodingError {lp b γ : ℝ} (hlp : 0 < lp) (hγ : 0 < γ) :
    fblBlockErrorRate lp b γ =
      InformationTheory.fblDecodingError lp (fun _ : Fin 1 ↦ γ) (b / lp) := by
  rw [fblBlockErrorRate_def, InformationTheory.fblDecodingError_def,
    InformationTheory.fblNormalArg_eq_logb (b / lp) hlp (fun _ ↦ hγ)]
  congr 1
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hlogbe : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hV_nonneg : 0 ≤ InformationTheory.channelDispersion γ :=
    InformationTheory.channelDispersion_nonneg hγ.le
  have hsqrt_V :
      Real.sqrt (channelDispersionBits γ / lp) =
        Real.sqrt (InformationTheory.channelDispersion γ) /
          (Real.log 2 * Real.sqrt lp) := by
    rw [channelDispersionBits_def, hlogbe,
      show InformationTheory.channelDispersion γ * ((Real.log 2)⁻¹) ^ 2 / lp =
        InformationTheory.channelDispersion γ / ((Real.log 2 * Real.sqrt lp) ^ 2) by
        rw [mul_pow, Real.sq_sqrt hlp.le]
        field_simp [hlog2_ne, hlp.ne'],
      Real.sqrt_div hV_nonneg,
      Real.sqrt_sq (mul_pos hlog2_pos (Real.sqrt_pos.mpr hlp)).le]
  have hsqrt_div :
      Real.sqrt (InformationTheory.channelDispersion γ / lp) =
        Real.sqrt (InformationTheory.channelDispersion γ) / Real.sqrt lp :=
    Real.sqrt_div hV_nonneg lp
  rw [shannonCapacityBits_def, hsqrt_V, hsqrt_div]
  have hV_pos : 0 < Real.sqrt (InformationTheory.channelDispersion γ) :=
    Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos hγ)
  have hlp_sqrt_ne : Real.sqrt lp ≠ 0 := (Real.sqrt_pos.mpr hlp).ne'
  field_simp [hlog2_ne, hV_pos.ne', hlp_sqrt_ne]

/-- Type-I HARQ (TI-HARQ) decoding error probability across `r` independent packet transmissions
with experienced SNRs `γ : Fin r → ℝ`. -/
noncomputable def tiHarqErrorProb (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r, fblBlockErrorRate lp b (γ i)

lemma tiHarqErrorProb_def (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    tiHarqErrorProb lp b γ = ∏ i : Fin r, fblBlockErrorRate lp b (γ i) := by
  rfl

/-- Chase-Combining HARQ (CC-HARQ) decoding error probability with accumulated SNR
$\sum_{i=0}^{r-1} \gamma_i$. -/
noncomputable def ccHarqErrorProb (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) : ℝ :=
  fblBlockErrorRate lp b (∑ i : Fin r, γ i)

lemma ccHarqErrorProb_def (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    ccHarqErrorProb lp b γ = fblBlockErrorRate lp b (∑ i : Fin r, γ i) := by
  rfl

/-- Incremental-Redundancy HARQ (IR-HARQ) decoding error probability across `r` transmissions with
accumulated mutual information and dispersion. -/
noncomputable def irHarqErrorProb (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ
    ((∑ i : Fin r, shannonCapacityBits (γ i) - b / lp) /
      Real.sqrt ((∑ i : Fin r, channelDispersionBits (γ i)) / lp))

lemma irHarqErrorProb_def (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    irHarqErrorProb lp b γ =
      ProbabilityTheory.gaussianQ
        ((∑ i : Fin r, shannonCapacityBits (γ i) - b / lp) /
          Real.sqrt ((∑ i : Fin r, channelDispersionBits (γ i)) / lp)) := by
  rfl

/-- For a single transmission (`r = 1`), TI-HARQ, CC-HARQ, and IR-HARQ coincide with the single-shot
block error rate `fblBlockErrorRate`. -/
theorem harqErrorProb_one_eq (lp b : ℝ) (γ : Fin 1 → ℝ) :
    tiHarqErrorProb lp b γ = fblBlockErrorRate lp b (γ 0) ∧
      ccHarqErrorProb lp b γ = fblBlockErrorRate lp b (γ 0) ∧
      irHarqErrorProb lp b γ = fblBlockErrorRate lp b (γ 0) := by
  simp [tiHarqErrorProb_def, ccHarqErrorProb_def, irHarqErrorProb_def, fblBlockErrorRate_def]

/-- Probability $p_M = 1 - (1 - \varepsilon_{SC})(1 - \varepsilon_{CA})$ that the machine control
loop is open at a given time step when SC and CA packet error rates are `εSC` and `εCA`. -/
def openMachineProb (εSC εCA : ℝ) : ℝ :=
  1 - (1 - εSC) * (1 - εCA)

lemma openMachineProb_def (εSC εCA : ℝ) :
    openMachineProb εSC εCA = 1 - (1 - εSC) * (1 - εCA) := by
  rfl

@[simp, grind =]
lemma openMachineProb_zero_zero : openMachineProb 0 0 = 0 := by
  norm_num [openMachineProb]

/-- If both link error probabilities lie in $[0, 1]$, then `openMachineProb` lies in $[0, 1]$. -/
lemma openMachineProb_mem_Icc {εSC εCA : ℝ}
    (hSC : εSC ∈ Set.Icc 0 1) (hCA : εCA ∈ Set.Icc 0 1) :
    openMachineProb εSC εCA ∈ Set.Icc 0 1 := by
  rcases hSC with ⟨hSC0, hSC1⟩
  rcases hCA with ⟨hCA0, hCA1⟩
  constructor
  · have hprod : (1 - εSC) * (1 - εCA) ≤ 1 * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    rw [openMachineProb_def]
    linarith
  · have hprod : 0 ≤ (1 - εSC) * (1 - εCA) :=
      mul_nonneg (by linarith) (by linarith)
    rw [openMachineProb_def]
    linarith

/-- Expected probability $\bar{p}_M = 1 - (1 - \mathbb{E}[\varepsilon(\gamma_{SC})])
(1 - \mathbb{E}[\varepsilon(\gamma_{CA})])$ of an open machine control loop over fading channels
`μSC` and `μCA`. -/
noncomputable def expectedOpenMachineProb (lp b : ℝ) (μSC μCA : Measure ℝ) : ℝ :=
  openMachineProb
    (∫ γ, fblBlockErrorRate lp b γ ∂μSC)
    (∫ γ, fblBlockErrorRate lp b γ ∂μCA)

lemma expectedOpenMachineProb_def (lp b : ℝ) (μSC μCA : Measure ℝ) :
    expectedOpenMachineProb lp b μSC μCA =
      openMachineProb
        (∫ γ, fblBlockErrorRate lp b γ ∂μSC)
        (∫ γ, fblBlockErrorRate lp b γ ∂μCA) := by
  rfl

/-- For independent SC and CA SNR laws (`μSC.prod μCA`), the expectation of the instantaneous
open-loop probability `openMachineProb` equals `expectedOpenMachineProb`. -/
theorem integral_openMachineProb_eq_expectedOpenMachineProb
    (lp b : ℝ) (μSC μCA : Measure ℝ)
    [IsProbabilityMeasure μSC] [IsProbabilityMeasure μCA]
    (hIntSC : Integrable (fblBlockErrorRate lp b) μSC)
    (hIntCA : Integrable (fblBlockErrorRate lp b) μCA) :
    (∫ p : ℝ × ℝ, openMachineProb (fblBlockErrorRate lp b p.1)
      (fblBlockErrorRate lp b p.2) ∂(μSC.prod μCA)) =
      expectedOpenMachineProb lp b μSC μCA := by
  have h1 : Integrable (fun γ ↦ 1 - fblBlockErrorRate lp b γ) μSC :=
    (integrable_const (1 : ℝ)).sub hIntSC
  have h2 : Integrable (fun γ ↦ 1 - fblBlockErrorRate lp b γ) μCA :=
    (integrable_const (1 : ℝ)).sub hIntCA
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (1 - fblBlockErrorRate lp b p.1) * (1 - fblBlockErrorRate lp b p.2)) (μSC.prod μCA) :=
    h1.mul_prod h2
  have hsub : (fun p : ℝ × ℝ ↦
      openMachineProb (fblBlockErrorRate lp b p.1) (fblBlockErrorRate lp b p.2)) =
      fun p : ℝ × ℝ ↦ (1 : ℝ) -
        (1 - fblBlockErrorRate lp b p.1) * (1 - fblBlockErrorRate lp b p.2) := by
    ext p
    rfl
  rw [hsub, integral_sub (integrable_const (1 : ℝ)) hprod, integral_const,
    probReal_univ, one_smul,
    MeasureTheory.integral_prod_mul (μ := μSC) (ν := μCA)
      (fun γ ↦ 1 - fblBlockErrorRate lp b γ) (fun γ ↦ 1 - fblBlockErrorRate lp b γ),
    integral_sub (integrable_const (1 : ℝ)) hIntSC,
    integral_sub (integrable_const (1 : ℝ)) hIntCA,
    integral_const, integral_const, probReal_univ, probReal_univ, one_smul,
    expectedOpenMachineProb_def, openMachineProb_def]

/-- Open human control loop probability $p_H(t') = \varepsilon(\gamma_{HA})$ on the HA downlink. -/
noncomputable def openHumanProb (lp b γHA : ℝ) : ℝ :=
  fblBlockErrorRate lp b γHA

lemma openHumanProb_def (lp b γHA : ℝ) :
    openHumanProb lp b γHA = fblBlockErrorRate lp b γHA := by
  rfl

/-- Expected open human control loop probability
$\bar{p}_H = \mathbb{E}[\varepsilon(\gamma_{HA})]$ with respect to HA SNR law `μHA`. -/
noncomputable def expectedOpenHumanProb (lp b : ℝ) (μHA : Measure ℝ) : ℝ :=
  ∫ γ, openHumanProb lp b γ ∂μHA

lemma expectedOpenHumanProb_def (lp b : ℝ) (μHA : Measure ℝ) :
    expectedOpenHumanProb lp b μHA = ∫ γ, openHumanProb lp b γ ∂μHA := by
  rfl

end WirelessChannels

/-! ### Section III-B & Section IV-B: Lyapunov-Like Gains, Stochastic Stability, and Cost -/

section StabilityAndPerformance

/-- A scalar function $V : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,l_s) \to \mathbb{R}$
is Lyapunov-like if $V(0) = 0$, $V(x) > 0$ for all $x \neq 0$, and $V(x) \to \infty$ as
$\|x\| \to \infty$ (formalized via `Bornology.cobounded`, which equals `comap norm atTop`). -/
structure IsLyapunovLike {ls : ℕ} (V : EuclideanSpace ℝ (Fin ls) → ℝ) : Prop where
  /-- Zero cost at the equilibrium origin. -/
  map_zero : V 0 = 0
  /-- Strict positivity away from the origin. -/
  pos_of_ne_zero : ∀ x, x ≠ 0 → 0 < V x
  /-- Radial unboundedness as $\|x\| \to \infty$. -/
  radially_unbounded : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin ls))) atTop

/-- Every `IsLyapunovLike` function is everywhere nonnegative. -/
lemma IsLyapunovLike.nonneg {ls : ℕ} {V : EuclideanSpace ℝ (Fin ls) → ℝ}
    (hV : IsLyapunovLike V) (x : EuclideanSpace ℝ (Fin ls)) : 0 ≤ V x := by
  by_cases hx : x = 0
  · rw [hx, hV.map_zero]
  · exact (hV.pos_of_ne_zero x hx).le

/-- The Euclidean norm $x \mapsto \|x\|$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,l_s)$ is a Lyapunov-like function. -/
theorem isLyapunovLike_norm (ls : ℕ) :
    IsLyapunovLike (fun x : EuclideanSpace ℝ (Fin ls) ↦ ‖x‖) where
  map_zero := norm_zero
  pos_of_ne_zero := fun _ hx ↦ norm_pos_iff.mpr hx
  radially_unbounded := tendsto_norm_cobounded_atTop

/-- Definition 1: a random state trajectory `x : ℕ → Ω → E` on a
probability space `(Ω, μ)` is stochastically stable with respect to a Lyapunov-like function `V`
if `V (x t ω)` is integrable at every step and the expected cumulative cost
$\sum_{t=0}^{\infty} \mathbb{E}[V(\mathbf{x}(t))] < \infty$ is summable. -/
def IsStochasticallyStable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ls : ℕ} (V : EuclideanSpace ℝ (Fin ls) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin ls)) : Prop :=
  IsLyapunovLike V ∧
    (∀ t, Integrable (fun ω ↦ V (x t ω)) μ) ∧
    Summable (fun t : ℕ ↦ ∫ ω, V (x t ω) ∂μ)

lemma isStochasticallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ls : ℕ} {V : EuclideanSpace ℝ (Fin ls) → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin ls)} :
    IsStochasticallyStable μ V x ↔
      IsLyapunovLike V ∧
        (∀ t, Integrable (fun ω ↦ V (x t ω)) μ) ∧
        Summable (fun t : ℕ ↦ ∫ ω, V (x t ω) ∂μ) := by
  rfl

/-- The four control-loop status cases in Section III-B:
* `bothClosed` (Case 1): both machine and human control loops are closed;
* `machineOnlyClosed` (Case 2): only the machine control loop is closed;
* `humanOnlyClosed` (Case 3): only the human control loop is closed;
* `bothOpen` (Case 4): both machine and human control loops are open. -/
inductive ControlLoopCase : Type
  | bothClosed
  | machineOnlyClosed
  | humanOnlyClosed
  | bothOpen
  deriving DecidableEq, Repr

/-- Maps the pair of boolean closed-loop indicators `(humanClosed, machineClosed)` to its
corresponding `ControlLoopCase`. -/
def loopStatusCase (humanClosed machineClosed : Bool) : ControlLoopCase :=
  match humanClosed, machineClosed with
  | true, true => .bothClosed
  | false, true => .machineOnlyClosed
  | true, false => .humanOnlyClosed
  | false, false => .bothOpen

@[simp, grind =]
lemma loopStatusCase_true_true : loopStatusCase true true = .bothClosed := by rfl

@[simp, grind =]
lemma loopStatusCase_false_true : loopStatusCase false true = .machineOnlyClosed := by rfl

@[simp, grind =]
lemma loopStatusCase_true_false : loopStatusCase true false = .humanOnlyClosed := by rfl

@[simp, grind =]
lemma loopStatusCase_false_false : loopStatusCase false false = .bothOpen := by rfl

/-- Selects the one-step Lyapunov gain factor ($\alpha_{HM}$, $\alpha_M$, $\alpha_H$, or $\alpha$)
associated with a `ControlLoopCase`. -/
def lyapunovCaseGain (αHM αM αH α : ℝ) : ControlLoopCase → ℝ
  | .bothClosed => αHM
  | .machineOnlyClosed => αM
  | .humanOnlyClosed => αH
  | .bothOpen => α

@[simp, grind =]
lemma lyapunovCaseGain_bothClosed (αHM αM αH α : ℝ) :
    lyapunovCaseGain αHM αM αH α .bothClosed = αHM := by rfl

@[simp, grind =]
lemma lyapunovCaseGain_machineOnlyClosed (αHM αM αH α : ℝ) :
    lyapunovCaseGain αHM αM αH α .machineOnlyClosed = αM := by rfl

@[simp, grind =]
lemma lyapunovCaseGain_humanOnlyClosed (αHM αM αH α : ℝ) :
    lyapunovCaseGain αHM αM αH α .humanOnlyClosed = αH := by rfl

@[simp, grind =]
lemma lyapunovCaseGain_bothOpen (αHM αM αH α : ℝ) :
    lyapunovCaseGain αHM αM αH α .bothOpen = α := by rfl

/-- Assumption 1: Lyapunov-like gain bounds across the four
control-loop cases, with $\alpha_{HM}, \alpha_M, \alpha_H \ge 0$, $\alpha > 0$, integrable initial
cost $\mathbb{E}[V(\mathbf{x}(0))] < \infty$, and pointwise one-step contraction/growth bound
$V(\mathbf{x}(t + 1)) \le g(\text{case}(t)) \, V(\mathbf{x}(t))$. -/
structure IsLyapunovGainBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ls : ℕ} (V : EuclideanSpace ℝ (Fin ls) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin ls))
    (humanClosed machineClosed : ℕ → Ω → Bool)
    (αHM αM αH α : ℝ) : Prop where
  /-- `V` is a Lyapunov-like function. -/
  lyapunovLike : IsLyapunovLike V
  /-- Nonnegativity of Case-1 gain $\alpha_{HM}$. -/
  αHM_nonneg : 0 ≤ αHM
  /-- Nonnegativity of Case-2 gain $\alpha_M$. -/
  αM_nonneg : 0 ≤ αM
  /-- Nonnegativity of Case-3 gain $\alpha_H$. -/
  αH_nonneg : 0 ≤ αH
  /-- Strict positivity of Case-4 open-loop gain $\alpha$. -/
  α_pos : 0 < α
  /-- Integrability (finite expectation) of the initial Lyapunov cost $V(\mathbf{x}(0))$. -/
  integrable_init : Integrable (fun ω ↦ V (x 0 ω)) μ
  /-- Measurability of the Lyapunov trajectory at every time step. -/
  measurable_cost : ∀ t, AEMeasurable (fun ω ↦ V (x t ω)) μ
  /-- Pointwise one-step Lyapunov gain inequality across the four control-loop cases. -/
  step_le : ∀ t ω, V (x (t + 1) ω) ≤
    lyapunovCaseGain αHM αM αH α (loopStatusCase (humanClosed t ω) (machineClosed t ω)) *
      V (x t ω)

/-- Expected one-step Lyapunov factor $\Omega = \alpha_M(1 - \bar{p}_M) + \alpha \bar{p}_M$ during
open-human-loop steps (Cases 2 and 4). -/
def machineStepFactor (αM α pBarM : ℝ) : ℝ :=
  αM * (1 - pBarM) + α * pBarM

lemma machineStepFactor_def (αM α pBarM : ℝ) :
    machineStepFactor αM α pBarM = αM * (1 - pBarM) + α * pBarM := by
  rfl

@[simp, grind =]
lemma machineStepFactor_zero (αM α : ℝ) : machineStepFactor αM α 0 = αM := by
  simp [machineStepFactor]

@[simp, grind =]
lemma machineStepFactor_one (αM α : ℝ) : machineStepFactor αM α 1 = α := by
  simp [machineStepFactor]

/-- Expected one-step Lyapunov factor $\Lambda = \alpha_{HM}(1 - \bar{p}_M) + \alpha_H \bar{p}_M$
at closed-human-loop steps (Cases 1 and 3). -/
def humanStepFactor (αHM αH pBarM : ℝ) : ℝ :=
  αHM * (1 - pBarM) + αH * pBarM

lemma humanStepFactor_def (αHM αH pBarM : ℝ) :
    humanStepFactor αHM αH pBarM = αHM * (1 - pBarM) + αH * pBarM := by
  rfl

@[simp, grind =]
lemma humanStepFactor_zero (αHM αH : ℝ) : humanStepFactor αHM αH 0 = αHM := by
  simp [humanStepFactor]

@[simp, grind =]
lemma humanStepFactor_one (αHM αH : ℝ) : humanStepFactor αHM αH 1 = αH := by
  simp [humanStepFactor]

/-- Definition 2 (Collaborative Control Performance): quadratic state-penalty cost
$J(\mathbf{x}) = \mathbf{x}^\top \mathbf{P} \mathbf{x}$ for a matrix
$\mathbf{P} \in \mathbb{R}^{l_s \times l_s}$. -/
def controlPerformanceCost {ls : ℕ} (P : Matrix (Fin ls) (Fin ls) ℝ)
    (x : EuclideanSpace ℝ (Fin ls)) : ℝ :=
  dotProduct x.ofLp (P.mulVec x.ofLp)

lemma controlPerformanceCost_def {ls : ℕ} (P : Matrix (Fin ls) (Fin ls) ℝ)
    (x : EuclideanSpace ℝ (Fin ls)) :
    controlPerformanceCost P x = dotProduct x.ofLp (P.mulVec x.ofLp) := by
  rfl

@[simp, grind =]
lemma controlPerformanceCost_zero {ls : ℕ} (P : Matrix (Fin ls) (Fin ls) ℝ) :
    controlPerformanceCost P 0 = 0 := by
  simp [controlPerformanceCost]

/-- For a diagonal weight matrix `Matrix.diagonal d`, the collaborative control performance cost
evaluates to $\sum_i d_i x_i^2$. -/
theorem controlPerformanceCost_diagonal {ls : ℕ} (d : Fin ls → ℝ)
    (x : EuclideanSpace ℝ (Fin ls)) :
    controlPerformanceCost (Matrix.diagonal d) x = ∑ i : Fin ls, d i * (x i) ^ 2 := by
  simp only [controlPerformanceCost_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x i * (d i * x i) = d i * x i ^ 2
  ring

/-- If `P = Matrix.diagonal d` has nonnegative diagonal entries,
`controlPerformanceCost P x ≥ 0`. -/
theorem controlPerformanceCost_diagonal_nonneg {ls : ℕ} {d : Fin ls → ℝ}
    (hd : ∀ i, 0 ≤ d i) (x : EuclideanSpace ℝ (Fin ls)) :
    0 ≤ controlPerformanceCost (Matrix.diagonal d) x := by
  rw [controlPerformanceCost_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

/-- If `P = Matrix.diagonal d` has strictly positive diagonal entries, `controlPerformanceCost P`
is a Lyapunov-like function on `EuclideanSpace ℝ (Fin ls)`. -/
theorem isLyapunovLike_controlPerformanceCost_diagonal {ls : ℕ} {d : Fin ls → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsLyapunovLike (controlPerformanceCost (Matrix.diagonal d)) where
  map_zero := controlPerformanceCost_zero _
  pos_of_ne_zero := by
    intro x hx
    rw [controlPerformanceCost_diagonal]
    have hex : ∃ i : Fin ls, x i ≠ 0 := by
      by_contra hAll
      push Not at hAll
      apply hx
      ext i
      exact hAll i
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩
  radially_unbounded := by
    rw [Filter.tendsto_atTop]
    intro B
    by_cases hls : ls = 0
    · subst hls
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, norm_zero] at hx
      linarith
    · have hne : Nonempty (Fin ls) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hls)
      obtain ⟨imin, _, himin⟩ :=
        Finset.exists_min_image Finset.univ d ⟨Classical.arbitrary _, Finset.mem_univ _⟩
      have hdmin : 0 < d imin := hd imin
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop
        (Real.sqrt (max B 0 / d imin))] with x hnorm_ge
      rw [controlPerformanceCost_diagonal]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin ls, (x i) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      have hle : d imin * ‖x‖ ^ 2 ≤ ∑ i : Fin ls, d i * (x i) ^ 2 := by
        rw [hnorm_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (himin i (Finset.mem_univ i)) (sq_nonneg _)
      have hsqrt_nonneg : 0 ≤ Real.sqrt (max B 0 / d imin) := Real.sqrt_nonneg _
      have hsq_ge : max B 0 / d imin ≤ ‖x‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ hsqrt_nonneg hnorm_ge 2
        rwa [Real.sq_sqrt (div_nonneg (le_max_right B 0) hdmin.le)] at h1
      have hB : max B 0 ≤ ‖x‖ ^ 2 * d imin := (div_le_iff₀ hdmin).mp hsq_ge
      linarith [le_max_left B 0]

end StabilityAndPerformance

end Papers.arxiv_2410_14153
