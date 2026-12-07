module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2601_00823.RoutingModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Beta.StochasticOrder

/-!
# Token-Level Compute Scaling, Discretization, and Skill Search

Formalization of Section 4 (`realization.tex` §4.1–4.4) and Appendix B (`appendix.tex` §B) of
Austin R. Ellis-Mohr, Max Hartman, and Lav R. Varshney, *Energy-Aware Routing to Large Reasoning
Models* (`arXiv:2601.00823v2`), connected directly to the discrete-time routing model
(`RoutingModel`).

- **§4.1 (`realization.tex` 4–26)**: `HardwareSpec`, `TransformerSpec`, `energyLinearCoeff`,
  `energyQuadCoeff`, `latencyLinearCoeff`, `latencyQuadCoeff`, `tokenEnergyRate`,
  `tokenLatencyRate`, `continuousEnergy`, `continuousLatency`, `sum_tokenEnergyRate_eq`,
  `sum_tokenLatencyRate_eq`, `strictMonoOn_continuousEnergy`, `strictMonoOn_continuousLatency`,
  `inverseTokenBudget`, `continuousLatency_inverseTokenBudget`,
  `inverseTokenBudget_continuousLatency`.
- **§4.2–4.4 (28–71)**: `discreteSlots`, `discretizedEnergyRate`, `discretizedEnergyRate_nonneg`,
  `sum_discretizedEnergyRate_eq`, `continuousEnergy_le_sum_discretizedEnergyRate`,
  `sum_discretizedEnergyRate_eq_of_exact`, `sum_discretizedEnergyRate_lt`, `ChinchillaSpec`,
  `chinchillaLoss`, `chinchillaLoss_frontier_eq`, `chinchillaLoss_frontier_isMinOn`,
  `strictAntiOn_chinchillaLoss`, `SkillSearchSpec`, `skillSuccessProb`, `cotReliability`,
  `regularizedIncompleteBeta_mono_right`, `strictMonoOn_regularizedIncompleteBeta_right`,
  `tendsto_regularizedIncompleteBeta_nhdsWithin_zero_right`,
  `tendsto_regularizedIncompleteBeta_atTop_right`, `cotReliability_mono_tokens`,
  `strictMonoOn_cotReliability_tokens`, `cotReliability_mono_capability`,
  `tendsto_cotReliability_atTop`, `exists_minTokenBudget_eq`, `existsUnique_minTokenBudget_eq`,
  `cotReliability_ge_iff_of_eq`, `discretizedSkillReliability`,
  `minServiceTime_discretizedSkillReliability`, `modelMinEnergy_discretizedSkillReliability`,
  `larger_model_higher_capability_and_higher_rate`, `predictionErrorDrift`,
  `predictionErrorDrift_zero`, `predictionErrorDrift_neg_of_pos`, `predictionErrorDrift_anti`.
- **§B (`appendix.tex` 302–312)**: `aiFactoryHardware`, `aiFactorySmallModel`,
  `aiFactoryLargeModel`, `aiFactoryChinchilla`, `aiFactorySkillSearch`,
  `exists_aiFactory_scaling_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00823

open Filter MeasureTheory Set Topology

section TokenCosts

/-- Hardware accelerator parameters governing per-token memory and compute costs. -/
@[ext]
structure HardwareSpec where
  /-- Energy cost per parameter memory access ($E_{\mathrm{mem}}$). -/ energyMem : ℝ
  /-- Energy cost per floating-point operation ($E_{\mathrm{comp}}$). -/ energyComp : ℝ
  /-- Memory bandwidth in parameters per second ($\mathrm{BW}$). -/ bandwidth : ℝ
  /-- Compute throughput in FLOPs per second ($\mathrm{TP}$). -/ throughput : ℝ
  /-- Positivity of per-parameter memory access energy. -/ energyMem_pos : 0 < energyMem
  /-- Positivity of per-FLOP compute energy. -/ energyComp_pos : 0 < energyComp
  /-- Positivity of memory bandwidth. -/ bandwidth_pos : 0 < bandwidth
  /-- Positivity of compute throughput. -/ throughput_pos : 0 < throughput

/-- Architectural parameters of an autoregressive transformer model. -/
@[ext]
structure TransformerSpec where
  /-- Total parameter count ($N_i$). -/ paramCount : ℝ
  /-- Number of transformer layers ($n_{\mathrm{layers},i}$). -/ numLayers : ℝ
  /-- Attention hidden dimension ($d_{\mathrm{attn},i}$). -/ attnDim : ℝ
  /-- Positivity of parameter count. -/ paramCount_pos : 0 < paramCount
  /-- Positivity of transformer layer count. -/ numLayers_pos : 0 < numLayers
  /-- Positivity of attention hidden dimension. -/ attnDim_pos : 0 < attnDim

/-- Linear per-token energy coefficient $\alpha_i = (E_{\mathrm{mem}} + 2E_{\mathrm{comp}}) N_i$. -/
def energyLinearCoeff (hw : HardwareSpec) (m : TransformerSpec) : ℝ :=
  (hw.energyMem + 2 * hw.energyComp) * m.paramCount

/-- Quadratic attention energy coefficient
$\beta_i = E_{\mathrm{comp}} n_{\mathrm{layers},i} d_{\mathrm{attn},i}$. -/
def energyQuadCoeff (hw : HardwareSpec) (m : TransformerSpec) : ℝ :=
  hw.energyComp * m.numLayers * m.attnDim

/-- Linear per-token latency coefficient $a_i = N_i / \mathrm{BW} + 2 N_i / \mathrm{TP}$. -/
noncomputable def latencyLinearCoeff (hw : HardwareSpec) (m : TransformerSpec) : ℝ :=
  m.paramCount / hw.bandwidth + 2 * m.paramCount / hw.throughput

/-- Quadratic attention latency coefficient
$b_i = n_{\mathrm{layers},i} d_{\mathrm{attn},i} / \mathrm{TP}$. -/
noncomputable def latencyQuadCoeff (hw : HardwareSpec) (m : TransformerSpec) : ℝ :=
  m.numLayers * m.attnDim / hw.throughput

/-- Positivity of `energyLinearCoeff`. -/
theorem energyLinearCoeff_pos (hw : HardwareSpec) (m : TransformerSpec) :
    0 < energyLinearCoeff hw m :=
  mul_pos (add_pos hw.energyMem_pos (mul_pos two_pos hw.energyComp_pos)) m.paramCount_pos

/-- Positivity of `energyQuadCoeff`. -/
theorem energyQuadCoeff_pos (hw : HardwareSpec) (m : TransformerSpec) :
    0 < energyQuadCoeff hw m :=
  mul_pos (mul_pos hw.energyComp_pos m.numLayers_pos) m.attnDim_pos

/-- Positivity of `latencyLinearCoeff`. -/
theorem latencyLinearCoeff_pos (hw : HardwareSpec) (m : TransformerSpec) :
    0 < latencyLinearCoeff hw m :=
  add_pos (div_pos m.paramCount_pos hw.bandwidth_pos)
    (div_pos (mul_pos two_pos m.paramCount_pos) hw.throughput_pos)

/-- Positivity of `latencyQuadCoeff`. -/
theorem latencyQuadCoeff_pos (hw : HardwareSpec) (m : TransformerSpec) :
    0 < latencyQuadCoeff hw m :=
  div_pos (mul_pos m.numLayers_pos m.attnDim_pos) hw.throughput_pos

/-- Per-token energy rate $\mathfrak{e}_{i,L} = \alpha_i + 2\beta_i L$ at context length $L$. -/
def tokenEnergyRate (hw : HardwareSpec) (m : TransformerSpec) (L : ℝ) : ℝ :=
  energyLinearCoeff hw m + 2 * energyQuadCoeff hw m * L

/-- Per-token latency $\xi_{i,L} = a_i + 2 b_i L$ at context length $L$. -/
noncomputable def tokenLatencyRate (hw : HardwareSpec) (m : TransformerSpec) (L : ℝ) : ℝ :=
  latencyLinearCoeff hw m + 2 * latencyQuadCoeff hw m * L

/-- Continuous quadratic energy proxy
$\mathfrak{E}_i(\Omega) = \alpha_i \Omega + \beta_i \Omega^2$. -/
def continuousEnergy (hw : HardwareSpec) (m : TransformerSpec) (Ω : ℝ) : ℝ :=
  energyLinearCoeff hw m * Ω + energyQuadCoeff hw m * Ω ^ 2

/-- Continuous quadratic completion-time proxy
$\mathfrak{T}_i(\Omega) = a_i \Omega + b_i \Omega^2$. -/
noncomputable def continuousLatency (hw : HardwareSpec) (m : TransformerSpec) (Ω : ℝ) : ℝ :=
  latencyLinearCoeff hw m * Ω + latencyQuadCoeff hw m * Ω ^ 2

@[simp]
theorem continuousEnergy_zero (hw : HardwareSpec) (m : TransformerSpec) :
    continuousEnergy hw m 0 = 0 := by simp [continuousEnergy]

@[simp]
theorem continuousLatency_zero (hw : HardwareSpec) (m : TransformerSpec) :
    continuousLatency hw m 0 = 0 := by simp [continuousLatency]

private lemma sum_range_affine (c₁ c₂ : ℝ) (Ω : ℕ) :
    ∑ v ∈ Finset.range Ω, (c₁ + 2 * c₂ * (v : ℝ)) = c₁ * Ω + c₂ * Ω * (Ω - 1) := by
  induction Ω with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp only [Nat.cast_add, Nat.cast_one]; ring

/-- Exact sum of per-token energies over $\Omega \in \mathbb{N}$ generated tokens. -/
theorem sum_tokenEnergyRate_eq (hw : HardwareSpec) (m : TransformerSpec) (Ω : ℕ) :
    ∑ v ∈ Finset.range Ω, tokenEnergyRate hw m v =
      energyLinearCoeff hw m * Ω + energyQuadCoeff hw m * Ω * (Ω - 1) :=
  sum_range_affine _ _ Ω

/-- Exact sum of per-token latencies over $\Omega \in \mathbb{N}$ generated tokens. -/
theorem sum_tokenLatencyRate_eq (hw : HardwareSpec) (m : TransformerSpec) (Ω : ℕ) :
    ∑ v ∈ Finset.range Ω, tokenLatencyRate hw m v =
      latencyLinearCoeff hw m * Ω + latencyQuadCoeff hw m * Ω * (Ω - 1) :=
  sum_range_affine _ _ Ω

private lemma strictMonoOn_quad {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    StrictMonoOn (fun x ↦ c₁ * x + c₂ * x ^ 2) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy hc₁)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 2) hc₂.le)

/-- The continuous energy proxy is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_continuousEnergy (hw : HardwareSpec) (m : TransformerSpec) :
    StrictMonoOn (continuousEnergy hw m) (Set.Ici 0) :=
  strictMonoOn_quad (energyLinearCoeff_pos hw m) (energyQuadCoeff_pos hw m)

/-- The continuous latency proxy is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_continuousLatency (hw : HardwareSpec) (m : TransformerSpec) :
    StrictMonoOn (continuousLatency hw m) (Set.Ici 0) :=
  strictMonoOn_quad (latencyLinearCoeff_pos hw m) (latencyQuadCoeff_pos hw m)

/-- Closed-form inverse $\Omega_i(\mathfrak{u}) = \mathfrak{T}_i^{-1}(\mathfrak{u})$ of the
continuous latency proxy on $[0, \infty)$. -/
noncomputable def inverseTokenBudget (hw : HardwareSpec) (m : TransformerSpec) (u : ℝ) : ℝ :=
  (-latencyLinearCoeff hw m +
    Real.sqrt (latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * u)) /
    (2 * latencyQuadCoeff hw m)

@[simp]
theorem inverseTokenBudget_zero (hw : HardwareSpec) (m : TransformerSpec) :
    inverseTokenBudget hw m 0 = 0 := by
  simp [inverseTokenBudget, Real.sqrt_sq (latencyLinearCoeff_pos hw m).le]

/-- On $[0, \infty)$, `inverseTokenBudget` is nonnegative. -/
theorem inverseTokenBudget_nonneg (hw : HardwareSpec) (m : TransformerSpec)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ inverseTokenBudget hw m u := by
  have ha := latencyLinearCoeff_pos hw m; have hb := latencyQuadCoeff_pos hw m
  have hsq := (Real.sqrt_sq ha.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith :
    latencyLinearCoeff hw m ^ 2 ≤ latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * u))
  exact div_nonneg (by linarith) (by positivity)

/-- `inverseTokenBudget` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_inverseTokenBudget (hw : HardwareSpec) (m : TransformerSpec) :
    StrictMonoOn (inverseTokenBudget hw m) (Set.Ici 0) := by
  intro u (hu : 0 ≤ u) v _ huv; have hb := latencyQuadCoeff_pos hw m
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) (by nlinarith :
    latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * u <
      latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * v)
  simp only [inverseTokenBudget]; gcongr

/-- `inverseTokenBudget` is a right inverse of `continuousLatency` on $[0, \infty)$. -/
theorem continuousLatency_inverseTokenBudget (hw : HardwareSpec) (m : TransformerSpec)
    {u : ℝ} (hu : 0 ≤ u) :
    continuousLatency hw m (inverseTokenBudget hw m u) = u := by
  have hb := latencyQuadCoeff_pos hw m
  have hs2 := Real.sq_sqrt (by positivity :
    0 ≤ latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * u)
  simp only [continuousLatency, inverseTokenBudget]; field_simp [hb.ne']; linear_combination hs2

/-- `inverseTokenBudget` is a left inverse of `continuousLatency` on $[0, \infty)$. -/
theorem inverseTokenBudget_continuousLatency (hw : HardwareSpec) (m : TransformerSpec)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    inverseTokenBudget hw m (continuousLatency hw m Ω) = Ω := by
  have ha := latencyLinearCoeff_pos hw m; have hb := latencyQuadCoeff_pos hw m
  have hid : latencyLinearCoeff hw m ^ 2 + 4 * latencyQuadCoeff hw m * continuousLatency hw m Ω =
      (latencyLinearCoeff hw m + 2 * latencyQuadCoeff hw m * Ω) ^ 2 := by
    simp only [continuousLatency]; ring
  simp only [inverseTokenBudget, hid, Real.sqrt_sq (by positivity :
    0 ≤ latencyLinearCoeff hw m + 2 * latencyQuadCoeff hw m * Ω)]; field_simp [hb.ne']; ring

end TokenCosts

section Discretization

/-- Number of discrete time slots $\tau_i^*(X) = \lceil \mathfrak{T}_i(\Omega_i^*) / \Delta \rceil$
required for continuous token budget $\Omega^*$ at time-slot resolution $\Delta$. -/
noncomputable def discreteSlots (hw : HardwareSpec) (m : TransformerSpec) (Δ ΩStar : ℝ) : ℕ :=
  Nat.ceil (continuousLatency hw m ΩStar / Δ)

/-- Discrete per-slot energy $e_i(X, u) = \mathfrak{E}_i(\Omega_i(u\Delta)) -
\mathfrak{E}_i(\Omega_i((u - 1)\Delta))$ during slot $u \ge 1$. -/
noncomputable def discretizedEnergyRate (hw : HardwareSpec) (m : TransformerSpec)
    (Δ : ℝ) (u : ℕ) : ℝ :=
  continuousEnergy hw m (inverseTokenBudget hw m ((u : ℝ) * Δ)) -
    continuousEnergy hw m (inverseTokenBudget hw m (((u - 1 : ℕ) : ℝ) * Δ))

/-- Each discrete slot energy increment $e_i(X, u)$ is nonnegative for $u \ge 1$ and
$\Delta > 0$. -/
theorem discretizedEnergyRate_nonneg (hw : HardwareSpec) (m : TransformerSpec)
    {Δ : ℝ} (hΔ : 0 < Δ) {u : ℕ} (hu : 1 ≤ u) : 0 ≤ discretizedEnergyRate hw m Δ u := by
  have h1 : 0 ≤ ((u - 1 : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have h2 : ((u - 1 : ℕ) : ℝ) * Δ ≤ (u : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (by rw [Nat.cast_sub hu, Nat.cast_one]; linarith) hΔ.le
  simpa [discretizedEnergyRate] using sub_nonneg.mpr
    ((strictMonoOn_continuousEnergy hw m).monotoneOn
      (inverseTokenBudget_nonneg hw m h1) (inverseTokenBudget_nonneg hw m (h1.trans h2))
      ((strictMonoOn_inverseTokenBudget hw m).monotoneOn h1 (h1.trans h2) h2))

private lemma continuousLatency_nonneg (hw : HardwareSpec) (m : TransformerSpec)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) : 0 ≤ continuousLatency hw m Ω :=
  add_nonneg (mul_nonneg (latencyLinearCoeff_pos hw m).le hΩ)
    (mul_nonneg (latencyQuadCoeff_pos hw m).le (sq_nonneg Ω))

/-- Total discretized slot energy equals continuous energy at the ceiled slot-end time. -/
theorem sum_discretizedEnergyRate_eq (hw : HardwareSpec) (m : TransformerSpec) (Δ ΩStar : ℝ) :
    ∑ u ∈ Finset.Icc 1 (discreteSlots hw m Δ ΩStar), discretizedEnergyRate hw m Δ u =
      continuousEnergy hw m
        (inverseTokenBudget hw m ((discreteSlots hw m Δ ΩStar : ℝ) * Δ)) := by
  induction discreteSlots hw m Δ ΩStar with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
      Finset.sum_insert (by simp), ih, discretizedEnergyRate, Nat.add_sub_cancel]; ring

/-- Lower discretization bound: discretized total energy is at least
$\mathfrak{E}_i(\Omega_i^*)$. -/
theorem continuousEnergy_le_sum_discretizedEnergyRate (hw : HardwareSpec) (m : TransformerSpec)
    {Δ ΩStar : ℝ} (hΔ : 0 < Δ) (hΩ : 0 ≤ ΩStar) :
    continuousEnergy hw m ΩStar ≤
      ∑ u ∈ Finset.Icc 1 (discreteSlots hw m Δ ΩStar), discretizedEnergyRate hw m Δ u := by
  rw [sum_discretizedEnergyRate_eq]
  have hT_nn := continuousLatency_nonneg hw m hΩ
  have hT_le : continuousLatency hw m ΩStar ≤ (discreteSlots hw m Δ ΩStar : ℝ) * Δ :=
    (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
  exact (strictMonoOn_continuousEnergy hw m).monotoneOn hΩ
    (inverseTokenBudget_nonneg hw m (hT_nn.trans hT_le))
    ((inverseTokenBudget_continuousLatency hw m hΩ).symm.trans_le
      ((strictMonoOn_inverseTokenBudget hw m).monotoneOn hT_nn (hT_nn.trans hT_le) hT_le))

/-- Exactness when continuous completion time aligns with an integer number of slots. -/
theorem sum_discretizedEnergyRate_eq_of_exact (hw : HardwareSpec) (m : TransformerSpec)
    {Δ ΩStar : ℝ} (hΩ : 0 ≤ ΩStar)
    (hExact : continuousLatency hw m ΩStar = (discreteSlots hw m Δ ΩStar : ℝ) * Δ) :
    ∑ u ∈ Finset.Icc 1 (discreteSlots hw m Δ ΩStar), discretizedEnergyRate hw m Δ u =
      continuousEnergy hw m ΩStar := by
  rw [sum_discretizedEnergyRate_eq, ← hExact, inverseTokenBudget_continuousLatency hw m hΩ]

/-- Upper discretization bound: ceiling to discrete slots adds less than one slot $\Delta$. -/
theorem sum_discretizedEnergyRate_lt (hw : HardwareSpec) (m : TransformerSpec)
    {Δ ΩStar : ℝ} (hΔ : 0 < Δ) (hΩ : 0 ≤ ΩStar) :
    ∑ u ∈ Finset.Icc 1 (discreteSlots hw m Δ ΩStar), discretizedEnergyRate hw m Δ u <
      continuousEnergy hw m (inverseTokenBudget hw m (continuousLatency hw m ΩStar + Δ)) := by
  rw [sum_discretizedEnergyRate_eq]
  have hT_nn := continuousLatency_nonneg hw m hΩ
  have hslot_nn : 0 ≤ (discreteSlots hw m Δ ΩStar : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hT_lt : (discreteSlots hw m Δ ΩStar : ℝ) * Δ < continuousLatency hw m ΩStar + Δ := by
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hT_nn hΔ.le)) hΔ
    rwa [add_mul, div_mul_cancel₀ _ hΔ.ne', one_mul] at hmul
  exact strictMonoOn_continuousEnergy hw m (inverseTokenBudget_nonneg hw m hslot_nn)
    (inverseTokenBudget_nonneg hw m (hslot_nn.trans hT_lt.le))
    (strictMonoOn_inverseTokenBudget hw m hslot_nn (hslot_nn.trans hT_lt.le) hT_lt)

end Discretization

section ScalingAndSkillSearch

/-- Chinchilla training-compute-optimal pretraining loss parameterization
$\mathcal{L}_i(N_i) = \mathcal{L}_{\mathrm{irr}} + \Gamma N_i^{-\gamma}$. -/
@[ext]
structure ChinchillaSpec where
  /-- Irreducible asymptotic cross-entropy loss ($\mathcal{L}_{\mathrm{irr}}$). -/ irrLoss : ℝ
  /-- Model-family scaling prefactor ($\Gamma$). -/ scaleCoeff : ℝ
  /-- Power-law scaling exponent ($\gamma$). -/ scaleExp : ℝ
  /-- Positivity of scaling prefactor. -/ scaleCoeff_pos : 0 < scaleCoeff
  /-- Positivity of scaling exponent. -/ scaleExp_pos : 0 < scaleExp

/-- Pretraining loss $\mathcal{L}_i(N) = \mathcal{L}_{\mathrm{irr}} + \Gamma N^{-\gamma}$. -/
noncomputable def chinchillaLoss (c : ChinchillaSpec) (N : ℝ) : ℝ :=
  c.irrLoss + c.scaleCoeff * N ^ (-c.scaleExp)

private lemma chinchilla_frontier_D_rpow {A B α β N : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hN : 0 < N) :
    ((β * B / (α * A)) ^ (1 / β) * N ^ (α / β)) ^ (-β) =
      (α * A / (β * B)) * N ^ (-α) := by
  have hfac_pos : 0 < β * B / (α * A) := div_pos (mul_pos hβ hB) (mul_pos hα hA)
  rw [Real.mul_rpow (Real.rpow_nonneg hfac_pos.le _) (Real.rpow_nonneg hN.le _),
    ← Real.rpow_mul hfac_pos.le, ← Real.rpow_mul hN.le,
    show (1 / β) * (-β) = (-1 : ℝ) by field_simp [hβ.ne'],
    show (α / β) * (-β) = -α by field_simp [hβ.ne'], Real.rpow_neg_one, inv_div]

/-- Reduction of $E + A N^{-\alpha} + B D^{-\beta}$ along the compute-optimal frontier
$D = (\frac{\beta B}{\alpha A})^{1/\beta} N^{\alpha/\beta}$ to `chinchillaLoss`. -/
theorem chinchillaLoss_frontier_eq {E A B α β N : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hN : 0 < N) :
    E + A * N ^ (-α) + B * ((β * B / (α * A)) ^ (1 / β) * N ^ (α / β)) ^ (-β) =
      chinchillaLoss ⟨E, A * (1 + α / β), α, mul_pos hA (by positivity), hα⟩ N := by
  simp only [chinchillaLoss]; rw [chinchilla_frontier_D_rpow hA hB hα hβ hN]
  field_simp [hβ.ne', hB.ne']; ring

/-- Variational optimality of the Hoffmann–Chinchilla compute-optimal frontier: among all
$(N', D') \in \mathbb{R}_+^2$ with iso-compute budget $N' D' = N D^*$, pretraining loss
$E + A (N')^{-\alpha} + B (D')^{-\beta}$ is minimized at $(N, D^*)$. -/
theorem chinchillaLoss_frontier_isMinOn {E A B α β N N' D' : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hN : 0 < N)
    (hN' : 0 < N') (hD' : 0 < D')
    (hbudget : N' * D' = N * ((β * B / (α * A)) ^ (1 / β) * N ^ (α / β))) :
    chinchillaLoss ⟨E, A * (1 + α / β), α, mul_pos hA (by positivity), hα⟩ N ≤
      E + A * N' ^ (-α) + B * D' ^ (-β) := by
  let DStar : ℝ := (β * B / (α * A)) ^ (1 / β) * N ^ (α / β)
  let w₁ : ℝ := β / (α + β); let w₂ : ℝ := α / (α + β)
  let p₁ : ℝ := ((α + β) / β) * A * N' ^ (-α); let p₂ : ℝ := ((α + β) / α) * B * D' ^ (-β)
  let p₀ : ℝ := ((α + β) / β) * A * N ^ (-α)
  have hsum : 0 < α + β := add_pos hα hβ
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hsum.ne']; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := w₁) (w₂ := w₂) (p₁ := p₁) (p₂ := p₂)
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have harith : w₁ * p₁ + w₂ * p₂ = A * N' ^ (-α) + B * D' ^ (-β) := by
    dsimp [w₁, w₂, p₁, p₂]; field_simp [hα.ne', hβ.ne', hsum.ne']
  have hDStar : DStar ^ (-β) = (α * A / (β * B)) * N ^ (-α) :=
    chinchilla_frontier_D_rpow hA hB hα hβ hN
  have hpow : (N' ^ (-α)) ^ w₁ * (D' ^ (-β)) ^ w₂ = (N ^ (-α)) ^ w₁ * (DStar ^ (-β)) ^ w₂ := by
    have h1 : ∀ x : ℝ, 0 < x → (x ^ (-α)) ^ w₁ = x ^ (-α * β / (α + β)) := fun x hx ↦ by
      rw [← Real.rpow_mul hx.le]; congr 1; dsimp [w₁]; ring
    have h2 : ∀ x : ℝ, 0 < x → (x ^ (-β)) ^ w₂ = x ^ (-α * β / (α + β)) := fun x hx ↦ by
      rw [← Real.rpow_mul hx.le]; congr 1; dsimp [w₂]; ring
    have hDpos : 0 < DStar := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
    rw [h1 N' hN', h2 D' hD', h1 N hN, h2 DStar hDpos,
      ← Real.mul_rpow hN'.le hD'.le, ← Real.mul_rpow hN.le hDpos.le, hbudget]
  have hgeom : p₁ ^ w₁ * p₂ ^ w₂ = p₀ := by
    dsimp [p₁, p₂]
    rw [Real.mul_rpow (x := (α + β) / β * A) (by positivity) (Real.rpow_nonneg hN'.le _),
      Real.mul_rpow (x := (α + β) / α * B) (by positivity) (Real.rpow_nonneg hD'.le _),
      mul_mul_mul_comm, hpow, ← mul_mul_mul_comm,
      ← Real.mul_rpow (x := (α + β) / β * A) (by positivity) (Real.rpow_nonneg hN.le _),
      ← Real.mul_rpow (x := (α + β) / α * B) (by positivity) (by positivity), hDStar,
      show ((α + β) / α * B) * ((α * A / (β * B)) * N ^ (-α)) = p₀ by
        dsimp [p₀]; field_simp [hα.ne', hβ.ne', hB.ne'],
      ← Real.rpow_add (by positivity), hw, Real.rpow_one]
  have hp₀ : p₀ = A * N ^ (-α) + B * DStar ^ (-β) := by
    rw [hDStar]; dsimp [p₀]; field_simp [hα.ne', hβ.ne', hB.ne']; ring
  rw [← chinchillaLoss_frontier_eq hA hB hα hβ hN]; linarith

/-- Chinchilla pretraining loss is strictly decreasing in parameter count $N > 0$. -/
theorem strictAntiOn_chinchillaLoss (c : ChinchillaSpec) :
    StrictAntiOn (chinchillaLoss c) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have := Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr c.scaleExp_pos)
  have := c.scaleCoeff_pos; simp only [chinchillaLoss]; nlinarith

/-- Parameters of the Directed Stochastic Skill Search inference scaling model. -/
@[ext]
structure SkillSearchSpec where
  /-- Number of tokens consumed per skill attempt ($\omega$). -/ tokensPerSkill : ℝ
  /-- Sigmoid steepness parameter linking loss margin to skill capability ($\mathfrak{b}$). -/
  steepness : ℝ
  /-- Positivity of tokens per skill attempt. -/ tokensPerSkill_pos : 0 < tokensPerSkill
  /-- Positivity of sigmoid steepness. -/ steepness_pos : 0 < steepness

/-- Single-skill reasoning success probability
$\mathfrak{p}_i(l) = \mathrm{Sigmoid}(\mathfrak{b}(l - \mathcal{L}_i(N)))$. -/
noncomputable def skillSuccessProb (c : ChinchillaSpec) (s : SkillSearchSpec) (N l : ℝ) : ℝ :=
  Real.sigmoid (s.steepness * (l - chinchillaLoss c N))

/-- Every single-skill success probability lies strictly inside $(0, 1)$. -/
theorem skillSuccessProb_mem_Ioo (c : ChinchillaSpec) (s : SkillSearchSpec) (N l : ℝ) :
    skillSuccessProb c s N l ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- For a fixed model, skill success probability increases strictly with task parameter $l$. -/
theorem strictMono_skillSuccessProb_difficulty (c : ChinchillaSpec) (s : SkillSearchSpec)
    (N : ℝ) : StrictMono (fun l ↦ skillSuccessProb c s N l) :=
  fun _ _ hl ↦ Real.sigmoid_strictMono
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hl _) s.steepness_pos)

/-- For a fixed task parameter $l$, skill success probability increases strictly with $N > 0$. -/
theorem strictMonoOn_skillSuccessProb_size (c : ChinchillaSpec) (s : SkillSearchSpec)
    (l : ℝ) : StrictMonoOn (fun N ↦ skillSuccessProb c s N l) (Set.Ioi 0) :=
  fun _ hN₁ _ hN₂ hN ↦ Real.sigmoid_strictMono
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (strictAntiOn_chinchillaLoss c hN₁ hN₂ hN) l)
      s.steepness_pos)

/-- Chain-of-thought reliability $\psi_i(X, \Omega) = I_p(m, \Omega/\omega - m + 1)$ under
Directed Stochastic Skill Search for $m$ sequential skills and $\omega$ tokens per attempt. -/
noncomputable def cotReliability (m : ℕ) (ω p Ω : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (m : ℝ) (Ω / ω - (m : ℝ) + 1) p

/-- For $a > 0$, $I_x(a, b)$ is monotone nondecreasing in its second shape parameter $b > 0$. -/
theorem regularizedIncompleteBeta_mono_right {a b₁ b₂ x : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    TauCeti.regularizedIncompleteBeta a b₁ x ≤ TauCeti.regularizedIncompleteBeta a b₂ x := by
  rw [← TauCeti.Probability.cdf_betaMeasure_eq ha hb₁,
    ← TauCeti.Probability.cdf_betaMeasure_eq ha (hb₁.trans_le hb)]
  exact TauCeti.Probability.cdf_betaMeasure_le_of_le_right ha hb₁ hb x

private lemma intervalIntegral_pos_of_pos_on_Ioo {g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hint : IntervalIntegrable g volume u v) (hpos : ∀ t ∈ Set.Ioo u v, 0 < g t) :
    0 < ∫ t in u..v, g t := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.uIoc u v)] g := by
    rw [Set.uIoc_of_le huv.le]
    change ∀ᵐ t ∂volume.restrict (Set.Ioc u v), 0 ≤ g t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with t htv ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hpos t ⟨ht.1, hlt⟩).le
    · exact absurd rfl htv
  have hsub : Set.Ioo u v ⊆ Function.support g ∩ Set.Ioc u v := fun t ht ↦
    ⟨Function.mem_support.mpr (hpos t ht).ne', Set.Ioo_subset_Ioc_self ht⟩
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae hint).2 ⟨huv, ?_⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo, sub_pos.mpr huv]) (measure_mono hsub)

/-- For $a > 0$ and $0 < x < 1$, $I_x(a, b)$ is strictly increasing in its second shape parameter
$b > 0$. -/
theorem strictMonoOn_regularizedIncompleteBeta_right {a x : ℝ}
    (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    StrictMonoOn (fun b : ℝ ↦ TauCeti.regularizedIncompleteBeta a b x) (Set.Ioi 0) := by
  intro b₁ (hb₁ : 0 < b₁) b₂ (hb₂ : 0 < b₂) hb
  let f : ℝ → ℝ → ℝ := fun b t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)
  have hintL : ∀ b > 0, IntervalIntegrable (f b) volume 0 x := fun b hb0 ↦
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb0 ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1.le⟩
  have hintR : ∀ b > 0, IntervalIntegrable (f b) volume x 1 := fun b hb0 ↦
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb0 ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩
  have hfpos : ∀ b t, 0 < t → t < 1 → 0 < f b t := fun b t ht0 ht1 ↦
    mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)
  have hrel : ∀ t, 0 < t → t < 1 → f b₂ t = (1 - t) ^ (b₂ - b₁) * f b₁ t := fun t _ ht1 ↦ by
    dsimp [f]
    rw [show b₂ - 1 = (b₁ - 1) + (b₂ - b₁) by ring, Real.rpow_add (sub_pos.mpr ht1)]; ring
  let c : ℝ := (1 - x) ^ (b₂ - b₁)
  have hc : 0 < c := Real.rpow_pos_of_pos (sub_pos.mpr hx1) _
  let L₁ := ∫ t in (0 : ℝ)..x, f b₁ t; let R₁ := ∫ t in x..1, f b₁ t
  let L₂ := ∫ t in (0 : ℝ)..x, f b₂ t; let R₂ := ∫ t in x..1, f b₂ t
  have hL₁ : 0 < L₁ := intervalIntegral_pos_of_pos_on_Ioo hx0 (hintL b₁ hb₁)
    fun t ht ↦ hfpos b₁ t ht.1 (ht.2.trans hx1)
  have hR₁ : 0 < R₁ := intervalIntegral_pos_of_pos_on_Ioo hx1 (hintR b₁ hb₁)
    fun t ht ↦ hfpos b₁ t (hx0.trans ht.1) ht.2
  have hL₂ : 0 < L₂ := intervalIntegral_pos_of_pos_on_Ioo hx0 (hintL b₂ hb₂)
    fun t ht ↦ hfpos b₂ t ht.1 (ht.2.trans hx1)
  have hR₂ : 0 < R₂ := intervalIntegral_pos_of_pos_on_Ioo hx1 (hintR b₂ hb₂)
    fun t ht ↦ hfpos b₂ t (hx0.trans ht.1) ht.2
  have hcL : c * L₁ < L₂ := by
    have hpos := intervalIntegral_pos_of_pos_on_Ioo hx0
      ((hintL b₂ hb₂).sub ((hintL b₁ hb₁).const_mul c)) fun t ht ↦ by
        rw [hrel t ht.1 (ht.2.trans hx1), ← sub_mul]
        exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow (sub_nonneg.mpr hx1.le)
          (sub_lt_sub_left ht.2 1) (sub_pos.mpr hb))) (hfpos b₁ t ht.1 (ht.2.trans hx1))
    rw [intervalIntegral.integral_sub (hintL b₂ hb₂) ((hintL b₁ hb₁).const_mul c),
      intervalIntegral.integral_const_mul] at hpos; linarith
  have hcR : R₂ < c * R₁ := by
    have hpos := intervalIntegral_pos_of_pos_on_Ioo hx1
      (((hintR b₁ hb₁).const_mul c).sub (hintR b₂ hb₂)) fun t ht ↦ by
        rw [hrel t (hx0.trans ht.1) ht.2, ← sub_mul]
        exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow (sub_nonneg.mpr ht.2.le)
          (sub_lt_sub_left ht.1 1) (sub_pos.mpr hb))) (hfpos b₁ t (hx0.trans ht.1) ht.2)
    rw [intervalIntegral.integral_sub ((hintR b₁ hb₁).const_mul c) (hintR b₂ hb₂),
      intervalIntegral.integral_const_mul] at hpos; linarith
  have hbeta₁ : ProbabilityTheory.beta a b₁ = L₁ + R₁ := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₁,
      ← intervalIntegral.integral_add_adjacent_intervals (hintL b₁ hb₁) (hintR b₁ hb₁)]
  have hbeta₂ : ProbabilityTheory.beta a b₂ = L₂ + R₂ := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₂,
      ← intervalIntegral.integral_add_adjacent_intervals (hintL b₂ hb₂) (hintR b₂ hb₂)]
  dsimp only
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb₁ ⟨hx0.le, hx1.le⟩,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb₂ ⟨hx0.le, hx1.le⟩,
    hbeta₁, hbeta₂, div_lt_div_iff₀ (add_pos hL₁ hR₁) (add_pos hL₂ hR₂)]
  have hcross : c * (L₁ * R₂) < c * (L₂ * R₁) := by
    nlinarith [mul_pos (sub_pos.mpr hcL) hR₂, mul_pos hL₂ (sub_pos.mpr hcR)]
  linarith [lt_of_mul_lt_mul_left hcross hc.le]

private lemma continuousOn_regularizedIncompleteBeta_right {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ContinuousOn (fun b : ℝ ↦ TauCeti.regularizedIncompleteBeta a b x) (Set.Ioi 0) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact (continuousOn_const (c := 0)).congr fun b _ ↦
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b hx0
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (continuousOn_const (c := 1)).congr fun b (hb : 0 < b) ↦
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hx1
  have hint : ContinuousOn
      (fun b : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioi 0) := by
    intro b₀ _
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun t ↦ (1 - x)⁻¹ * t ^ (a - 1))
      (Eventually.of_forall fun _ ↦
        (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      ?_ ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul _)
      (Eventually.of_forall fun t ht ↦ ?_)
    · filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
      filter_upwards with t ht
      rw [Set.uIoc_of_le hx0.le] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hx1]
      have hpow : (1 - t) ^ (b - 1) ≤ (1 - x)⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_ge h1t (by linarith [ht.1])
          (by linarith : (-1 : ℝ) ≤ b - 1)).trans
          (by rw [Real.rpow_neg_one]; exact inv_anti₀ (sub_pos.mpr hx1) (by linarith [ht.2]))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _)),
        mul_comm ((1 - x)⁻¹)]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.1.le _)
    · rw [Set.uIoc_of_le hx0.le] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hx1]
      fun_prop (disch := exact h1t.ne')
  have hbeta : ContinuousOn (fun b : ℝ ↦ 1 / ProbabilityTheory.beta a b) (Set.Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ProbabilityTheory.continuous_one_div_beta.comp
      ((continuous_const (y := (⟨a, ha⟩ : Set.Ioi (0 : ℝ)))).prodMk continuous_id)
  exact (hint.mul hbeta).congr fun b (hb : 0 < b) ↦ by
    dsimp; rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx0.le, hx1.le⟩,
      div_eq_mul_one_div]

/-- As the second shape parameter $b \to 0^+$, $I_x(a, b) \to 0$ for $a > 0$ and
$0 \le x < 1$. -/
theorem tendsto_regularizedIncompleteBeta_nhdsWithin_zero_right {a x : ℝ}
    (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun b : ℝ ↦ TauCeti.regularizedIncompleteBeta a b x) (𝓝[>] 0) (𝓝 0) := by
  rcases hx0.eq_or_lt with rfl | hx0
  · exact tendsto_const_nhds.congr fun b ↦
      (TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl).symm
  let Inum : ℝ := ∫ t in (0 : ℝ)..x, t ^ (a - 1)
  let c : ℝ := min (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1))
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  let C : ℝ := (1 - x)⁻¹ * Inum / c
  have hbound : ∀ᶠ b : ℝ in 𝓝[>] 0,
      TauCeti.regularizedIncompleteBeta a b x ≤ C * (b * (1 / 2 : ℝ) ^ (-b)) := by
    filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
    have hnum : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤ (1 - x)⁻¹ * Inum := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx0.le
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
          ⟨hx0.le, hx1.le⟩)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul _)
        fun t ht ↦ ?_
      have h1t : 0 < 1 - t := by linarith [ht.2, hx1]
      have hpow : (1 - t) ^ (b - 1) ≤ (1 - x)⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_ge h1t (by linarith [ht.1])
          (by linarith : (-1 : ℝ) ≤ b - 1)).trans
          (by rw [Real.rpow_neg_one]; exact inv_anti₀ (sub_pos.mpr hx1) (by linarith [ht.2]))
      rw [mul_comm ((1 - x)⁻¹)]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.1 _)
    have hden : c * ((1 / 2 : ℝ) ^ b / b) ≤ ProbabilityTheory.beta a b := by
      have hint0h : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
          volume 0 (1 / 2) :=
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
          ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      have hinth1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
          volume (1 / 2) 1 :=
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
          ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
      have hsplit : ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤
          ProbabilityTheory.beta a b := by
        have h0h_nn :
            0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (a - 1) * (1 - t) ^ (b - 1) :=
          intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
        rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
          ← intervalIntegral.integral_add_adjacent_intervals hint0h hinth1]
        linarith
      have hint_sub : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (b - 1)) volume (1 / 2) 1 := by
        have h := ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < b - 1) (a := (0 : ℝ)) (b := 1 / 2)).comp_sub_left 1).symm
        rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
      have hval_sub : ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ (b - 1) = (1 / 2 : ℝ) ^ b / b := by
        rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (b - 1)) 1,
          show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < b - 1)), sub_add_cancel,
          Real.zero_rpow hb.ne', sub_zero]
      have hmono : c * ((1 / 2 : ℝ) ^ b / b) ≤
          ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
        rw [← hval_sub, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num) (hint_sub.const_mul c) hinth1
          fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.2]) _)
        rcases le_or_gt 0 (a - 1) with ha1 | ha1
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1 ha1)
        · exact (min_le_left _ _).trans (by
            simpa using Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 ha1.le)
      exact hmono.trans hsplit
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx0.le, hx1.le⟩]
    have hden_pos : 0 < c * ((1 / 2 : ℝ) ^ b / b) :=
      mul_pos hc_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hb)
    have hnum_nn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) :=
      intervalIntegral.integral_nonneg hx0.le fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2, hx1]) _)
    refine (div_le_div₀ (hnum_nn.trans hnum) hnum hden_pos hden).trans_eq ?_
    dsimp [C]; rw [Real.rpow_neg (by norm_num)]; field_simp [hc_pos.ne', hb.ne']
  have hlim : Tendsto (fun b : ℝ ↦ C * (b * (1 / 2 : ℝ) ^ (-b))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ ↦ b) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 :
        Tendsto (fun b : ℝ ↦ (1 / 2 : ℝ) ^ (-b)) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (-0 : ℝ))) := by
      have hcont : Continuous (fun b : ℝ ↦ (1 / 2 : ℝ) ^ (-b)) :=
        (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := C)).mul (h1.mul h2)
  exact squeeze_zero'
    (Eventually.of_forall fun b ↦ TauCeti.regularizedIncompleteBeta_nonneg a b x) hbound hlim

/-- As the second shape parameter $b \to \infty$, $I_x(a, b) \to 1$ for $a > 0$ and
$0 < x \le 1$. -/
theorem tendsto_regularizedIncompleteBeta_atTop_right {a x : ℝ}
    (ha : 0 < a) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun b ↦ TauCeti.regularizedIncompleteBeta a b x) atTop (𝓝 1) := by
  rcases hx1.eq_or_lt with rfl | hx1
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      exact (TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl).symm)
  let y : ℝ := 1 - x; let z : ℝ := (y + 1) / 2; let w : ℝ := (z + 1) / 2
  have hy0 : 0 < y := sub_pos.mpr hx1; have hy1 : y < 1 := sub_lt_self 1 hx0
  obtain ⟨hyz, hzw, hw1⟩ : y < z ∧ z < w ∧ w < 1 := by
    dsimp [z, w]; exact ⟨by linarith, by linarith, by linarith⟩
  have hz0 : 0 < z := hy0.trans hyz; have hz1 : z < 1 := hzw.trans hw1
  let M : ℝ := max (1 : ℝ) ((1 - y) ^ (a - 1))
  let m : ℝ := min ((1 - w) ^ (a - 1)) ((1 - z) ^ (a - 1))
  have hm0 : 0 < m :=
    lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  let C : ℝ := y * M / ((w - z) * m)
  have hbound : ∀ᶠ b in atTop,
      TauCeti.regularizedIncompleteBeta b a y ≤ C * (y / z) ^ (b - 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1; have hb_sub : 0 ≤ b - 1 := sub_nonneg.mpr hb1
    have hnum : ∫ t in (0 : ℝ)..y, t ^ (b - 1) * (1 - t) ^ (a - 1) ≤ y * M * y ^ (b - 1) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
        intervalIntegral.integral_mono_on hy0.le
          (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb ha ⟨le_rfl, zero_le_one⟩
            ⟨hy0.le, hy1.le⟩) (intervalIntegrable_const (c := y ^ (b - 1) * M)) fun t ht ↦
          mul_le_mul (Real.rpow_le_rpow ht.1 ht.2 hb_sub)
            (by rcases le_or_gt 0 (a - 1) with ha1 | ha1
                · exact (Real.rpow_le_one (by linarith [ht.2, hy1]) (by linarith [ht.1]) ha1).trans
                    (le_max_left _ _)
                · exact (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2, hy1]) (by linarith [ht.2])
                    ha1.le).trans (le_max_right _ _))
            (Real.rpow_nonneg (by linarith [ht.2, hy1]) _) (Real.rpow_nonneg hy0.le _)
    have hden : (w - z) * m * z ^ (b - 1) ≤ ProbabilityTheory.beta b a := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow hb ha,
        intervalIntegral.integral_of_le zero_le_one]
      have hzw_lb : (w - z) * m * z ^ (b - 1) ≤
          ∫ t in Set.Ioc z w, t ^ (b - 1) * (1 - t) ^ (a - 1) := by
        rw [← intervalIntegral.integral_of_le hzw.le]
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, mul_comm,
          mul_left_comm] using
          intervalIntegral.integral_mono_on hzw.le (intervalIntegrable_const (c := z ^ (b - 1) * m))
            (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb ha ⟨hz0.le, hz1.le⟩
              ⟨(hz0.trans hzw).le, hw1.le⟩) fun t ht ↦
            mul_le_mul (Real.rpow_le_rpow hz0.le ht.1 hb_sub)
              (by rcases le_or_gt 0 (a - 1) with ha1 | ha1
                  · exact (min_le_left _ _).trans
                      (Real.rpow_le_rpow (by linarith [hw1]) (by linarith [ht.2]) ha1)
                  · exact (min_le_right _ _).trans
                      (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2, hw1]) (by linarith [ht.1])
                        ha1.le))
              hm0.le (Real.rpow_nonneg (hz0.le.trans ht.1) _)
      exact hzw_lb.trans (setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb ha ⟨le_rfl, zero_le_one⟩
            ⟨zero_le_one, le_rfl⟩))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _))
        (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioc hz0.le hw1.le ht))
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hb ha ⟨hy0.le, hy1.le⟩]
    exact (div_le_div₀ (by positivity) hnum
      (mul_pos (mul_pos (sub_pos.mpr hzw) hm0) (Real.rpow_pos_of_pos hz0 _)) hden).trans_eq
      (by rw [Real.div_rpow hy0.le hz0.le]; dsimp [C]; ring)
  have hbase := tendsto_rpow_atTop_of_base_lt_one (y / z) (by linarith [div_pos hy0 hz0])
    ((div_lt_one hz0).mpr hyz)
  have htail := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [sub_eq_add_neg, mul_zero] using
      (hbase.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul C)
    (Eventually.of_forall fun b ↦ TauCeti.regularizedIncompleteBeta_nonneg b a y) hbound
  exact (by simpa using tendsto_const_nhds.sub htail :
    Tendsto (fun b ↦ 1 - TauCeti.regularizedIncompleteBeta b a y) atTop (𝓝 1)).congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        exact (TauCeti.regularizedIncompleteBeta_symm ha hb x).symm)

/-- Chain-of-thought reliability $\psi_i(X, \Omega)$ is monotone in $\Omega$ on
$((m - 1)\omega, \infty)$. -/
theorem cotReliability_mono_tokens (m : ℕ) {ω p Ω₁ Ω₂ : ℝ}
    (hω : 0 < ω) (hΩ₁ : ((m : ℝ) - 1) * ω < Ω₁) (hΩ : Ω₁ ≤ Ω₂) :
    cotReliability m ω p Ω₁ ≤ cotReliability m ω p Ω₂ := by
  have hb₁ : 0 < Ω₁ / ω - (m : ℝ) + 1 := by linarith [(lt_div_iff₀ hω).mpr hΩ₁]
  have hb : Ω₁ / ω - (m : ℝ) + 1 ≤ Ω₂ / ω - (m : ℝ) + 1 := by gcongr
  rcases m with _ | m
  · simp only [cotReliability, Nat.cast_zero, sub_zero] at hb₁ hb ⊢
    by_cases hp : 0 ≤ p
    · rw [TauCeti.regularizedIncompleteBeta_zero_left hb₁ hp,
        TauCeti.regularizedIncompleteBeta_zero_left (hb₁.trans_le hb) hp]
    · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ (lt_of_not_ge hp),
        TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ (lt_of_not_ge hp)]
  · exact regularizedIncompleteBeta_mono_right (Nat.cast_pos.mpr (Nat.succ_pos m)) hb₁ hb

/-- Chain-of-thought reliability $\psi_i(X, \Omega)$ is strictly increasing in $\Omega$ on
$((m - 1)\omega, \infty)$ for $m \ge 1$, $\omega > 0$, and $0 < p < 1$. -/
theorem strictMonoOn_cotReliability_tokens {m : ℕ} (hm : 1 ≤ m) {ω p : ℝ}
    (hω : 0 < ω) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (cotReliability m ω p) (Set.Ioi (((m : ℝ) - 1) * ω)) := by
  intro Ω₁ hΩ₁ Ω₂ _ hΩ
  have hb₁ : 0 < Ω₁ / ω - (m : ℝ) + 1 := by linarith [(lt_div_iff₀ hω).mpr hΩ₁]
  have hb : Ω₁ / ω - (m : ℝ) + 1 < Ω₂ / ω - (m : ℝ) + 1 := by
    linarith [div_lt_div_of_pos_right hΩ hω]
  exact strictMonoOn_regularizedIncompleteBeta_right (Nat.cast_pos.mpr hm) hp0 hp1
    hb₁ (hb₁.trans hb) hb

/-- Chain-of-thought reliability is monotone nondecreasing in single-skill capability $p$. -/
theorem cotReliability_mono_capability (m : ℕ) (ω Ω : ℝ) :
    Monotone (fun p ↦ cotReliability m ω p Ω) :=
  fun _ _ hp ↦ TauCeti.regularizedIncompleteBeta_monotone _ _ hp

/-- As $\Omega \to \infty$, chain-of-thought reliability tends to $1$ for $m \ge 1$,
$\omega > 0$, and $0 < p \le 1$. -/
theorem tendsto_cotReliability_atTop {m : ℕ} (hm : 1 ≤ m) {ω p : ℝ}
    (hω : 0 < ω) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun Ω ↦ cotReliability m ω p Ω) atTop (𝓝 1) :=
  (tendsto_regularizedIncompleteBeta_atTop_right (Nat.cast_pos.mpr hm) hp0 hp1).comp (by
    simpa [sub_eq_add_neg, add_assoc] using
      tendsto_atTop_add_const_right atTop (-(m : ℝ) + 1) (tendsto_id.atTop_div_const hω))

/-- Existence of continuous minimum budget $\Omega_i^*(X) \ge m\omega$ solving
$\psi_i(X, \Omega_i^*) = 1 - \varepsilon$. -/
theorem exists_minTokenBudget_eq {m : ℕ} (hm : 1 ≤ m) {ω p ε : ℝ}
    (hω : 0 < ω) (hp0 : 0 < p) (hp1 : p < 1)
    (hε_low : p ^ m ≤ 1 - ε) (hε_high : 1 - ε < 1) :
    ∃ ΩStar ≥ (m : ℝ) * ω, cotReliability m ω p ΩStar = 1 - ε := by
  have ha : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_base : cotReliability m ω p ((m : ℝ) * ω) = p ^ m := by
    simp only [cotReliability, mul_div_cancel_right₀ _ hω.ne', sub_self, zero_add]
    rw [TauCeti.regularizedIncompleteBeta_one_right ha hp0.le hp1.le, Real.rpow_natCast]
  obtain ⟨M, hM⟩ := ((tendsto_cotReliability_atTop hm hω hp0 hp1.le).eventually
    (eventually_gt_nhds hε_high)).exists_forall_of_atTop
  let Ωhi : ℝ := max ((m : ℝ) * ω) M
  have hcont : ContinuousOn (cotReliability m ω p) (Set.Icc ((m : ℝ) * ω) Ωhi) :=
    (continuousOn_regularizedIncompleteBeta_right ha p).comp (by fun_prop) fun Ω hΩ ↦ by
      have : (m : ℝ) ≤ Ω / ω := (le_div_iff₀ hω).mpr hΩ.1; change 0 < Ω / ω - (m : ℝ) + 1; linarith
  rcases intermediate_value_Icc (le_max_left _ _) hcont
    ⟨h_base ▸ hε_low, (hM Ωhi (le_max_right _ _)).le⟩ with ⟨ΩStar, hΩ_mem, hΩ_eq⟩
  exact ⟨ΩStar, hΩ_mem.1, hΩ_eq⟩

/-- Existence and uniqueness of the continuous minimum token budget $\Omega_i^*(X) > (m - 1)\omega$
solving $\psi_i(X, \Omega_i^*) = 1 - \varepsilon$ for $0 < \varepsilon < 1$. -/
theorem existsUnique_minTokenBudget_eq {m : ℕ} (hm : 1 ≤ m) {ω p ε : ℝ}
    (hω : 0 < ω) (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! ΩStar, ((m : ℝ) - 1) * ω < ΩStar ∧ cotReliability m ω p ΩStar = 1 - ε := by
  have ha : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨b, hb0, hb_lt⟩ := (eventually_mem_nhdsWithin.and
    ((tendsto_regularizedIncompleteBeta_nhdsWithin_zero_right ha hp0.le hp1).eventually
      (eventually_lt_nhds (sub_pos.mpr hε1)))).exists
  obtain ⟨M, hM⟩ := ((tendsto_cotReliability_atTop hm hω hp0 hp1.le).eventually
    (eventually_gt_nhds (sub_lt_self 1 hε0))).exists_forall_of_atTop
  let Ωlo : ℝ := ((m : ℝ) - 1 + b) * ω
  let Ωhi : ℝ := max Ωlo M
  have hΩlo_gt : ((m : ℝ) - 1) * ω < Ωlo := by
    dsimp [Ωlo]; nlinarith [mul_pos hb0 hω]
  have hΩlo_eq : cotReliability m ω p Ωlo = TauCeti.regularizedIncompleteBeta (m : ℝ) b p := by
    simp only [cotReliability, Ωlo]
    rw [show ((m : ℝ) - 1 + b) * ω / ω - (m : ℝ) + 1 = b by field_simp [hω.ne']; ring]
  have hcont : ContinuousOn (cotReliability m ω p) (Set.Icc Ωlo Ωhi) :=
    (continuousOn_regularizedIncompleteBeta_right ha p).comp (by fun_prop) fun Ω hΩ ↦ by
      have hgt : ((m : ℝ) - 1) * ω < Ω := hΩlo_gt.trans_le hΩ.1
      change 0 < Ω / ω - (m : ℝ) + 1
      linarith [(lt_div_iff₀ hω).mpr hgt]
  rcases intermediate_value_Icc (le_max_left Ωlo M) hcont
    ⟨hΩlo_eq ▸ hb_lt.le, (hM Ωhi (le_max_right Ωlo M)).le⟩ with ⟨ΩStar, hΩ_mem, hΩ_eq⟩
  have hΩ_gt : ((m : ℝ) - 1) * ω < ΩStar := hΩlo_gt.trans_le hΩ_mem.1
  exact ⟨ΩStar, ⟨hΩ_gt, hΩ_eq⟩, fun Ω' ⟨hΩ'_gt, hΩ'_eq⟩ ↦
    (strictMonoOn_cotReliability_tokens hm hω hp0 hp1).injOn
      hΩ'_gt hΩ_gt (hΩ'_eq.trans hΩ_eq.symm)⟩

private lemma cotReliability_gt_and_pos_of_eq {m : ℕ} (hm : 1 ≤ m) {ω p ε ΩStar : ℝ}
    (hω : 0 < ω) (hε : ε < 1) (hΩStar_eq : cotReliability m ω p ΩStar = 1 - ε) :
    ((m : ℝ) - 1) * ω < ΩStar ∧ 0 < ΩStar := by
  have hgt : ((m : ℝ) - 1) * ω < ΩStar := by
    by_contra! hle
    have hb_nonpos : ΩStar / ω - (m : ℝ) + 1 ≤ 0 := by linarith [(div_le_iff₀ hω).mpr hle]
    have hzero : cotReliability m ω p ΩStar = 0 :=
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right hb_nonpos (m : ℝ) p
    linarith
  exact ⟨hgt, lt_of_le_of_lt
    (mul_nonneg (by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]) hω.le) hgt⟩

/-- Equivalence between meeting the tolerance threshold $1 - \varepsilon \le \psi_i(X, \Omega)$
and satisfying $\Omega_i^*(X) \le \Omega$ for $\Omega \ge 0$ when $\varepsilon < 1$. -/
theorem cotReliability_ge_iff_of_eq {m : ℕ} (hm : 1 ≤ m) {ω p ε ΩStar : ℝ}
    (hω : 0 < ω) (hp0 : 0 < p) (hp1 : p < 1) (hε : ε < 1)
    (hΩStar_eq : cotReliability m ω p ΩStar = 1 - ε) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    1 - ε ≤ cotReliability m ω p Ω ↔ ΩStar ≤ Ω := by
  obtain ⟨hΩStar_gt, hΩStar_pos⟩ := cotReliability_gt_and_pos_of_eq hm hω hε hΩStar_eq
  have hpos_tol : 0 < 1 - ε := sub_pos.mpr hε
  rcases hΩ.eq_or_lt with rfl | _
  · simp only [cotReliability, zero_div, zero_sub]
    rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right
      (by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]) (m : ℝ) p]
    exact ⟨fun h ↦ absurd h (not_le_of_gt hpos_tol), fun h ↦ absurd h (not_le_of_gt hΩStar_pos)⟩
  rcases lt_or_ge (((m : ℝ) - 1) * ω) Ω with hΩ_gt | hΩ_le
  · rw [← hΩStar_eq]
    exact (strictMonoOn_cotReliability_tokens hm hω hp0 hp1).le_iff_le hΩStar_gt hΩ_gt
  · have hb_nonpos : Ω / ω - (m : ℝ) + 1 ≤ 0 := by linarith [(div_le_iff₀ hω).mpr hΩ_le]
    rw [show cotReliability m ω p Ω = 0 from
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right hb_nonpos (m : ℝ) p]
    exact ⟨fun h ↦ absurd h (not_le_of_gt hpos_tol),
      fun h ↦ absurd h (not_le_of_gt (hΩ_le.trans_lt hΩStar_gt))⟩

/-- Discrete-slot chain-of-thought reliability
$\psi_i(\theta; \tau) = I_{\mathfrak{p}_i(l)}(m, \Omega_i(\tau\Delta)/\omega - m + 1)$
evaluated at continuous token budget $\Omega_i(\tau\Delta) = \mathfrak{T}_i^{-1}(\tau\Delta)$. -/
noncomputable def discretizedSkillReliability (hw : HardwareSpec) (spec : TransformerSpec)
    (c : ChinchillaSpec) (s : SkillSearchSpec) (Δ ω : ℝ) (θ : ℝ × ℕ) (τ : ℕ) : ℝ :=
  cotReliability θ.2 ω (skillSuccessProb c s spec.paramCount θ.1)
    (inverseTokenBudget hw spec ((τ : ℝ) * Δ))

/-- Exact identification of the discrete routing service time $\tau_i^*(x)$ with
$\lceil \mathfrak{T}_i(\Omega_i^*) / \Delta \rceil$ under discretized skill-search
reliability for $\varepsilon(x) < 1$. -/
theorem minServiceTime_discretizedSkillReliability
    (hw : HardwareSpec) (spec : TransformerSpec) (c : ChinchillaSpec) (s : SkillSearchSpec)
    {Δ ω : ℝ} (hΔ : 0 < Δ) (hω : 0 < ω)
    {x : Task (ℝ × ℕ)} {l : ℝ} {m : ℕ} (hdesc : x.descriptor = (l, m)) (hm : 1 ≤ m)
    {ΩStar : ℝ} (hε : x.tolerance < 1)
    (hΩStar_eq :
      cotReliability m ω (skillSuccessProb c s spec.paramCount l) ΩStar = 1 - x.tolerance) :
    minServiceTime (fun m ↦ discretizedSkillReliability hw m c s Δ ω) spec x =
      (discreteSlots hw spec Δ ΩStar : WithTop ℕ) := by
  have hp := skillSuccessProb_mem_Ioo c s spec.paramCount l
  have hΩStar_pos : 0 < ΩStar := (cotReliability_gt_and_pos_of_eq hm hω hε hΩStar_eq).2
  have hmeets : ∀ τ : ℕ,
      MeetsTolerance (fun m ↦ discretizedSkillReliability hw m c s Δ ω) spec x τ ↔
        discreteSlots hw spec Δ ΩStar ≤ τ := by
    intro τ
    have hτΔ : 0 ≤ (τ : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg τ) hΔ.le
    have hinv_nn := inverseTokenBudget_nonneg hw spec hτΔ
    rw [meetsTolerance_def]; dsimp [discretizedSkillReliability]
    rw [hdesc, cotReliability_ge_iff_of_eq hm hω hp.1 hp.2 hε hΩStar_eq hinv_nn]
    have hlat_iff : ΩStar ≤ inverseTokenBudget hw spec ((τ : ℝ) * Δ) ↔
        continuousLatency hw spec ΩStar ≤ (τ : ℝ) * Δ :=
      ⟨fun hle ↦ (continuousLatency_inverseTokenBudget hw spec hτΔ) ▸
          (strictMonoOn_continuousLatency hw spec).monotoneOn hΩStar_pos.le hinv_nn hle,
        fun hle ↦ (inverseTokenBudget_continuousLatency hw spec hΩStar_pos.le) ▸
          (strictMonoOn_inverseTokenBudget hw spec).monotoneOn
            (continuousLatency_nonneg hw spec hΩStar_pos.le) hτΔ hle⟩
    rw [hlat_iff, ← div_le_iff₀ hΔ, ← Nat.ceil_le]; rfl
  exact (minServiceTime_eq_coe_iff _ _ _ _).2
    ⟨(hmeets _).2 le_rfl, fun τ' hτ' hmt ↦ absurd ((hmeets τ').1 hmt) (not_le_of_gt hτ')⟩

/-- Exact identification of the discrete model minimum energy $E_i^*(x)$ with the sum of
discretized slot energy rates over $u = 1, \dots, \tau_i^*(x)$ for $\varepsilon(x) < 1$. -/
theorem modelMinEnergy_discretizedSkillReliability
    (hw : HardwareSpec) (spec : TransformerSpec) (c : ChinchillaSpec) (s : SkillSearchSpec)
    {Δ ω : ℝ} (hΔ : 0 < Δ) (hω : 0 < ω)
    {x : Task (ℝ × ℕ)} {l : ℝ} {m : ℕ} (hdesc : x.descriptor = (l, m)) (hm : 1 ≤ m)
    {ΩStar : ℝ} (hε : x.tolerance < 1)
    (hΩStar_eq :
      cotReliability m ω (skillSuccessProb c s spec.paramCount l) ΩStar = 1 - x.tolerance) :
    modelMinEnergy (fun m _ ↦ discretizedEnergyRate hw m Δ)
        (fun m ↦ discretizedSkillReliability hw m c s Δ ω) spec x =
      ∑ u ∈ Finset.Icc 1 (discreteSlots hw spec Δ ΩStar), discretizedEnergyRate hw spec Δ u := by
  rw [modelMinEnergy_of_minServiceTime_eq_coe _ _ _ _
    (minServiceTime_discretizedSkillReliability hw spec c s hΔ hω hdesc hm hε hΩStar_eq)]
  rfl

/-- Scaling tradeoff for equal-depth/width transformers: larger parameter count gives strictly
higher skill capability and linear energy/latency rates, with equal quadratic coefficients. -/
theorem larger_model_higher_capability_and_higher_rate
    (hw : HardwareSpec) (c : ChinchillaSpec) (s : SkillSearchSpec)
    (m₁ m₂ : TransformerSpec) (l : ℝ)
    (hN : m₁.paramCount < m₂.paramCount)
    (hLayers : m₁.numLayers = m₂.numLayers) (hAttn : m₁.attnDim = m₂.attnDim) :
    skillSuccessProb c s m₁.paramCount l < skillSuccessProb c s m₂.paramCount l ∧
      energyLinearCoeff hw m₁ < energyLinearCoeff hw m₂ ∧
      latencyLinearCoeff hw m₁ < latencyLinearCoeff hw m₂ ∧
      energyQuadCoeff hw m₁ = energyQuadCoeff hw m₂ ∧
      latencyQuadCoeff hw m₁ = latencyQuadCoeff hw m₂ :=
  ⟨strictMonoOn_skillSuccessProb_size c s l m₁.paramCount_pos m₂.paramCount_pos hN,
    mul_lt_mul_of_pos_left hN (by linarith [hw.energyMem_pos, hw.energyComp_pos]),
    add_lt_add (div_lt_div_of_pos_right hN hw.bandwidth_pos)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hN two_pos) hw.throughput_pos),
    by simp [energyQuadCoeff, hLayers, hAttn], by simp [latencyQuadCoeff, hLayers, hAttn]⟩

/-- Shifted battery drift
$\mu(\mathcal{E}) = \overline{R} - \overline{K}(\overline{E}_{\mathrm{LB}} +
\mathcal{E}\,\mathbb{E}[\Delta E_{\mathrm{mis}}])$ under prediction error $\mathcal{E}$. -/
def predictionErrorDrift (Rbar Kbar meanELB meanExcessIfMisrouted predErr : ℝ) : ℝ :=
  Rbar - Kbar * (meanELB + predErr * meanExcessIfMisrouted)

/-- At $\mathcal{E} = 0$, drift equals $\overline{R} - \overline{K}\,\overline{E}_{\mathrm{LB}}$. -/
@[simp]
theorem predictionErrorDrift_zero (Rbar Kbar meanELB meanExcessIfMisrouted : ℝ) :
    predictionErrorDrift Rbar Kbar meanELB meanExcessIfMisrouted 0 = Rbar - Kbar * meanELB := by
  simp [predictionErrorDrift]

/-- At criticality $\overline{R} = \overline{K}\,\overline{E}_{\mathrm{LB}}$, positive
$\mathcal{E}, \overline{K}, \mathbb{E}[\Delta E_{\mathrm{mis}}]$ give $\mu(\mathcal{E}) < 0$. -/
theorem predictionErrorDrift_neg_of_pos {Rbar Kbar meanELB meanExcessIfMisrouted predErr : ℝ}
    (hcrit : Rbar = Kbar * meanELB) (hK : 0 < Kbar) (hex : 0 < meanExcessIfMisrouted)
    (herr : 0 < predErr) :
    predictionErrorDrift Rbar Kbar meanELB meanExcessIfMisrouted predErr < 0 := by
  simp only [predictionErrorDrift, hcrit]; nlinarith [mul_pos herr hex]

/-- Shifted battery drift is antitone in $\mathcal{E}$ for $\overline{K},
\mathbb{E}[\Delta E_{\mathrm{mis}}] \ge 0$. -/
theorem predictionErrorDrift_anti {Rbar Kbar meanELB meanExcessIfMisrouted : ℝ}
    (hK : 0 ≤ Kbar) (hex : 0 ≤ meanExcessIfMisrouted) :
    Antitone (predictionErrorDrift Rbar Kbar meanELB meanExcessIfMisrouted) := by
  intro e₁ e₂ he; simp only [predictionErrorDrift]
  nlinarith [mul_nonneg hK (mul_nonneg (sub_nonneg.mpr he) hex)]

end ScalingAndSkillSearch

section AppendixBWitness

/-- Appendix B hardware ($E_{\mathrm{mem}} = 10^{-11}$, $E_{\mathrm{comp}} = 10^{-12}$,
$\mathrm{BW} = 5 \times 10^{12}$, $\mathrm{TP} = 2 \times 10^{13}$). -/
def aiFactoryHardware : HardwareSpec :=
  ⟨1e-11, 1e-12, 5e12, 2e13, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Appendix B small reasoning model ($N_1 = 10^9$, $n_{\mathrm{layers}} = 48$,
$d_{\mathrm{attn}} = 2048$). -/
def aiFactorySmallModel : TransformerSpec :=
  ⟨1e9, 48, 2048, by norm_num, by norm_num, by norm_num⟩

/-- Appendix B large reasoning model ($N_2 = 10^{10}$, $n_{\mathrm{layers}} = 48$,
$d_{\mathrm{attn}} = 2048$). -/
def aiFactoryLargeModel : TransformerSpec :=
  ⟨1e10, 48, 2048, by norm_num, by norm_num, by norm_num⟩

/-- Appendix B Hoffmann–Chinchilla scaling ($E = 1.69$, $A = 406.4$, $B = 410.7$, $\alpha = 0.34$,
$\beta = 0.28$). -/
noncomputable def aiFactoryChinchilla : ChinchillaSpec :=
  ⟨1.69, 406.4 * (1 + 0.34 / 0.28), 0.34, by norm_num, by norm_num⟩

/-- Appendix B Directed Stochastic Skill Search parameters ($\omega = 20$, $\mathfrak{b} = 5$). -/
def aiFactorySkillSearch : SkillSearchSpec := ⟨20, 5, by norm_num, by norm_num⟩

private lemma discEnergy_lt_of_le_latency {hw : HardwareSpec} {m₁ m₂ : TransformerSpec}
    {Ω₁ ΩHi Ω₂ : ℝ} (hΩHi : 0 ≤ ΩHi) (hΩ₂ : 0 ≤ Ω₂)
    (hlat : (discreteSlots hw m₁ 1 Ω₁ : ℝ) ≤ continuousLatency hw m₁ ΩHi)
    (he : continuousEnergy hw m₁ ΩHi < continuousEnergy hw m₂ Ω₂) :
    (∑ u ∈ Finset.Icc 1 (discreteSlots hw m₁ 1 Ω₁), discretizedEnergyRate hw m₁ 1 u) <
      ∑ u ∈ Finset.Icc 1 (discreteSlots hw m₂ 1 Ω₂), discretizedEnergyRate hw m₂ 1 u := by
  rw [sum_discretizedEnergyRate_eq, mul_one]
  have hnn : 0 ≤ (discreteSlots hw m₁ 1 Ω₁ : ℝ) := Nat.cast_nonneg _
  exact (((strictMonoOn_continuousEnergy hw m₁).monotoneOn (inverseTokenBudget_nonneg hw m₁ hnn)
    hΩHi (((strictMonoOn_inverseTokenBudget hw m₁).monotoneOn hnn (hnn.trans hlat) hlat).trans
      (inverseTokenBudget_continuousLatency hw m₁ hΩHi).le)).trans_lt he).trans_le
    (continuousEnergy_le_sum_discretizedEnergyRate hw m₂ zero_lt_one hΩ₂)

/-- Concrete Appendix B witness: verifies Chinchilla frontier reduction, 2-LRM capability-cost
tradeoff, all three Appendix B energy–latency regimes (large dominance at $(1.7,50)$, small
dominance at $(1.9,50)$, and intermediate tradeoff at $(35000,5000)$) in continuous and
discretized energy, and minimum token budgets solving $\psi_i(X, \Omega^*) = 1 - \varepsilon$. -/
theorem exists_aiFactory_scaling_witness :
    (∀ N > (0 : ℝ),
      let D : ℝ := ((0.28 : ℝ) * 410.7 / ((0.34 : ℝ) * 406.4)) ^ ((1 : ℝ) / 0.28) *
        N ^ ((0.34 : ℝ) / 0.28)
      (1.69 : ℝ) + 406.4 * N ^ (-0.34 : ℝ) + 410.7 * D ^ (-0.28 : ℝ) =
        chinchillaLoss aiFactoryChinchilla N) ∧
    (∀ l : ℝ,
      skillSuccessProb aiFactoryChinchilla aiFactorySkillSearch aiFactorySmallModel.paramCount l <
        skillSuccessProb aiFactoryChinchilla aiFactorySkillSearch
          aiFactoryLargeModel.paramCount l) ∧
    energyLinearCoeff aiFactoryHardware aiFactorySmallModel <
      energyLinearCoeff aiFactoryHardware aiFactoryLargeModel ∧
    latencyLinearCoeff aiFactoryHardware aiFactorySmallModel <
      latencyLinearCoeff aiFactoryHardware aiFactoryLargeModel ∧
    discreteSlots aiFactoryHardware aiFactorySmallModel 1 57855 = 34 ∧
    discreteSlots aiFactoryHardware aiFactoryLargeModel 1 7841 = 24 ∧
    discreteSlots aiFactoryHardware aiFactorySmallModel 1 21967 = 9 ∧
    discreteSlots aiFactoryHardware aiFactoryLargeModel 1 3561 = 11 ∧
    continuousEnergy aiFactoryHardware aiFactorySmallModel 57855 ∈ Set.Ioo 1023.2 1023.4 ∧
    continuousEnergy aiFactoryHardware aiFactoryLargeModel 7841 ∈ Set.Ioo 946.9 947.0 ∧
    discreteSlots aiFactoryHardware aiFactoryLargeModel 1 7841 <
      discreteSlots aiFactoryHardware aiFactorySmallModel 1 57855 ∧
    continuousEnergy aiFactoryHardware aiFactoryLargeModel 7841 <
      continuousEnergy aiFactoryHardware aiFactorySmallModel 57855 ∧
    (∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactoryLargeModel 1 7841),
        discretizedEnergyRate aiFactoryHardware aiFactoryLargeModel 1 u) <
      ∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactorySmallModel 1 57855),
        discretizedEnergyRate aiFactoryHardware aiFactorySmallModel 1 u ∧
    continuousEnergy aiFactoryHardware aiFactorySmallModel 21967 ∈ Set.Ioo 311.0 311.1 ∧
    continuousEnergy aiFactoryHardware aiFactoryLargeModel 3561 ∈ Set.Ioo 428.5 428.6 ∧
    discreteSlots aiFactoryHardware aiFactorySmallModel 1 21967 <
      discreteSlots aiFactoryHardware aiFactoryLargeModel 1 3561 ∧
    continuousEnergy aiFactoryHardware aiFactorySmallModel 21967 <
      continuousEnergy aiFactoryHardware aiFactoryLargeModel 3561 ∧
    (∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactorySmallModel 1 21967),
        discretizedEnergyRate aiFactoryHardware aiFactorySmallModel 1 u) <
      ∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactoryLargeModel 1 3561),
        discretizedEnergyRate aiFactoryHardware aiFactoryLargeModel 1 u ∧
    discreteSlots aiFactoryHardware aiFactorySmallModel 1 35000 = 17 ∧
    discreteSlots aiFactoryHardware aiFactoryLargeModel 1 5000 = 16 ∧
    discreteSlots aiFactoryHardware aiFactoryLargeModel 1 5000 <
      discreteSlots aiFactoryHardware aiFactorySmallModel 1 35000 ∧
    continuousEnergy aiFactoryHardware aiFactorySmallModel 35000 <
      continuousEnergy aiFactoryHardware aiFactoryLargeModel 5000 ∧
    (∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactorySmallModel 1 35000),
        discretizedEnergyRate aiFactoryHardware aiFactorySmallModel 1 u) <
      ∑ u ∈ Finset.Icc 1 (discreteSlots aiFactoryHardware aiFactoryLargeModel 1 5000),
        discretizedEnergyRate aiFactoryHardware aiFactoryLargeModel 1 u ∧
    (∀ l ≤ 1.9,
      (∃ Ω₁ ≥ (50 : ℝ) * 20, cotReliability 50 20
        (skillSuccessProb aiFactoryChinchilla aiFactorySkillSearch
          aiFactorySmallModel.paramCount l) Ω₁ = 1 - 0.1) ∧
      (∃ Ω₂ ≥ (50 : ℝ) * 20, cotReliability 50 20
        (skillSuccessProb aiFactoryChinchilla aiFactorySkillSearch
          aiFactoryLargeModel.paramCount l) Ω₂ = 1 - 0.1)) := by
  set hw := aiFactoryHardware; set m₁ := aiFactorySmallModel; set m₂ := aiFactoryLargeModel
  have htrade := fun l ↦ larger_model_higher_capability_and_higher_rate
    hw aiFactoryChinchilla aiFactorySkillSearch m₁ m₂ l
    (by norm_num [m₁, m₂, aiFactorySmallModel, aiFactoryLargeModel]) rfl rfl
  have hslots : discreteSlots hw m₁ 1 57855 = 34 ∧ discreteSlots hw m₂ 1 7841 = 24 ∧
      discreteSlots hw m₁ 1 21967 = 9 ∧ discreteSlots hw m₂ 1 3561 = 11 ∧
      discreteSlots hw m₁ 1 35000 = 17 ∧ discreteSlots hw m₂ 1 5000 = 16 := by
    simp only [discreteSlots, continuousLatency, latencyLinearCoeff, latencyQuadCoeff,
      hw, m₁, m₂, aiFactoryHardware, aiFactorySmallModel, aiFactoryLargeModel, div_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (Nat.ceil_eq_iff (by norm_num)).2 (by norm_num)
  obtain ⟨he₁, he₂, he₃, he₄, he₅, hl₁, he₁', hl₂, he₂', hl₃, he₃'⟩ :
      continuousEnergy hw m₁ 57855 ∈ Set.Ioo 1023.2 1023.4 ∧
      continuousEnergy hw m₂ 7841 ∈ Set.Ioo 946.9 947.0 ∧
      continuousEnergy hw m₁ 21967 ∈ Set.Ioo 311.0 311.1 ∧
      continuousEnergy hw m₂ 3561 ∈ Set.Ioo 428.5 428.6 ∧
      continuousEnergy hw m₁ 35000 < continuousEnergy hw m₂ 5000 ∧
      (24 : ℝ) ≤ continuousLatency hw m₂ 7900 ∧
      continuousEnergy hw m₂ 7900 < continuousEnergy hw m₁ 57855 ∧
      (9 : ℝ) ≤ continuousLatency hw m₁ 22100 ∧
      continuousEnergy hw m₁ 22100 < continuousEnergy hw m₂ 3561 ∧
      (17 : ℝ) ≤ continuousLatency hw m₁ 35800 ∧
      continuousEnergy hw m₁ 35800 < continuousEnergy hw m₂ 5000 := by
    simp only [Set.mem_Ioo, continuousLatency, latencyLinearCoeff, latencyQuadCoeff,
      continuousEnergy, energyLinearCoeff, energyQuadCoeff,
      hw, m₁, m₂, aiFactoryHardware, aiFactorySmallModel, aiFactoryLargeModel]; norm_num
  have hpow10 : (1 / 4000 : ℝ) < (1e10 : ℝ) ^ (-0.34 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    refine one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      (lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨fun N hN ↦ ?_, fun l ↦ (htrade l).1, (htrade 0).2.1, (htrade 0).2.2.1,
      hslots.1, hslots.2.1, hslots.2.2.1, hslots.2.2.2.1,
      he₁, he₂, by omega, by linarith [he₁.1, he₂.2],
      discEnergy_lt_of_le_latency (by norm_num) (by norm_num)
        (by simpa [hslots.2.1] using hl₁) he₁',
      he₃, he₄, by omega, by linarith [he₃.2, he₄.1],
      discEnergy_lt_of_le_latency (by norm_num) (by norm_num)
        (by simpa [hslots.2.2.1] using hl₂) he₂',
      hslots.2.2.2.2.1, hslots.2.2.2.2.2, by omega, he₅,
      discEnergy_lt_of_le_latency (by norm_num) (by norm_num)
        (by simpa [hslots.2.2.2.2.1] using hl₃) he₃', ?_⟩
  · simpa [aiFactoryChinchilla] using chinchillaLoss_frontier_eq (E := 1.69) (A := 406.4)
      (B := 410.7) (α := 0.34) (β := 0.28) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hN
  intro l hl
  have hL2 : (1.9 : ℝ) < chinchillaLoss aiFactoryChinchilla m₂.paramCount := by
    simp only [chinchillaLoss, aiFactoryChinchilla, m₂, aiFactoryLargeModel]; nlinarith [hpow10]
  have hp2 :
      skillSuccessProb aiFactoryChinchilla aiFactorySkillSearch m₂.paramCount l < 1 / 2 := by
    rw [skillSuccessProb, one_div, ← Real.sigmoid_zero]
    exact Real.sigmoid_strictMono (mul_neg_of_pos_of_neg aiFactorySkillSearch.steepness_pos
      (sub_neg.mpr (hl.trans_lt hL2)))
  have h1 := skillSuccessProb_mem_Ioo aiFactoryChinchilla aiFactorySkillSearch m₁.paramCount l
  have h2 := skillSuccessProb_mem_Ioo aiFactoryChinchilla aiFactorySkillSearch m₂.paramCount l
  exact ⟨exists_minTokenBudget_eq (by norm_num) aiFactorySkillSearch.tokensPerSkill_pos
      h1.1 h1.2 ((pow_le_pow_left₀ h1.1.le ((htrade l).1.trans hp2).le 50).trans (by norm_num))
      (by norm_num),
    exists_minTokenBudget_eq (by norm_num) aiFactorySkillSearch.tokensPerSkill_pos
      h2.1 h2.2 ((pow_le_pow_left₀ h2.1.le hp2.le 50).trans (by norm_num)) (by norm_num)⟩

end AppendixBWitness

end Papers.arxiv_2601_00823
