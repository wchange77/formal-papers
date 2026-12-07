module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Statistics.Conformal.Split
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions for Gated Multi-Fidelity Physics-Informed Networks

Core mathematical definitions and `@[simp]` / definitional APIs for the gated multi-fidelity
surrogate architecture (Section 5, Eqs. (5)–(6)), fixed-design RKHS kernel ridge
regression risk (Theorem 4.1), sample-complexity savings (Corollary 4.2),
validation model selection (Proposition 4.3), and function-level split-conformal prediction
(Theorem 5.1) from `arXiv:2602.01176`.

Shared canonical objects are imported directly from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`) for the logistic gate,
- `RKHS`, `RKHS.krrObjective`, `RKHS.krrEstimator`
  (`PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`) for RKHS kernel ridge regression,
- `ProbabilityTheory.IsExchangeable`, `ProbabilityTheory.conformalQuantile`
  (`PaperLib.Statistics.Conformal.Split`) and `TauCeti.orderStatistic`
  (`TauCeti.Data.Fin.Tuple.OrderStatistic`) for split-conformal calibration.

## Source correspondence

Source: `main.tex` (`arXiv:2602.01176`).
- Section 3: domain, parameter space, HF/LF fields, and discrepancy
  $\delta = u_{\mathrm{HF}} - u_{\mathrm{LF}}$.
- Section 4, Theorem 4.1: `rkhsGramMatrix`, `rkhsScaledKernel`, `effectiveDim`,
  `fixedDesignRisk` (built on `RKHS.krrEstimator`).
- Corollary 4.2: `savingsPrefactor`, `sampleBound`, `optimalLambda`, `complexityRatio`.
- Proposition 4.3: `empiricalRisk`, `selectionSlack`.
- Section 5, Eqs. (5)–(6): `gamfField`, `gamfModel`, `gamfLoss`.
- Section 5.1, Theorem 5.1: `fieldScore`, `conformalBand` (paired with
  `ProbabilityTheory.conformalQuantile` and `ProbabilityTheory.IsExchangeable`).
-/

public section

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real Filter

open scoped ENNReal Topology

/-! ### 1. Gated Multi-Fidelity Surrogate Architecture and Loss -/

section Architecture

/-- Gated multi-fidelity surrogate prediction
$u(z) = a(z)\,\rho(z)\,\hat u_{\mathrm{LF}}(z) + \delta(h(z))$ at input $z \in \mathcal{Z}$. -/
def gamfField {Z HFeat : Type*} (a rho uLF : Z → ℝ) (h : Z → HFeat)
    (delta : HFeat → ℝ) (z : Z) : ℝ :=
  a z * rho z * uLF z + delta (h z)

/-- Definitional expansion of `gamfField`. -/
theorem gamfField_def {Z HFeat : Type*} (a rho uLF : Z → ℝ) (h : Z → HFeat)
    (delta : HFeat → ℝ) (z : Z) :
    gamfField a rho uLF h delta z = a z * rho z * uLF z + delta (h z) := by
  rfl

/-- Parameterized GaMF-PINN surrogate (Eq. (5)):
$u_\theta(z) = \mathrm{sigmoid}(g_\theta(h))\,(1 + r_\theta(h))\,\hat u_{\mathrm{LF}}(z) +
\delta_\theta(h)$ with concatenated feature vector $h = (\phi(z), \hat u_{\mathrm{LF}}(z))$. -/
noncomputable def gamfModel {Z Φ : Type*} (phi : Z → Φ) (uLF : Z → ℝ)
    (g r delta : Φ × ℝ → ℝ) (z : Z) : ℝ :=
  gamfField (fun w ↦ Real.sigmoid (g (phi w, uLF w)))
    (fun w ↦ 1 + r (phi w, uLF w)) uLF (fun w ↦ (phi w, uLF w)) delta z

/-- Definitional expansion of `gamfModel`. -/
theorem gamfModel_def {Z Φ : Type*} (phi : Z → Φ) (uLF : Z → ℝ)
    (g r delta : Φ × ℝ → ℝ) (z : Z) :
    gamfModel phi uLF g r delta z =
      Real.sigmoid (g (phi z, uLF z)) * (1 + r (phi z, uLF z)) * uLF z +
        delta (phi z, uLF z) := by
  rfl

/-- The GaMF-PINN logistic gate $a_\theta(z) = \mathrm{sigmoid}(g_\theta(h))$ takes values
strictly in $(0, 1)$. -/
theorem gamfModel_gate_mem_Ioo {Z Φ : Type*} (phi : Z → Φ) (uLF : Z → ℝ)
    (g : Φ × ℝ → ℝ) (z : Z) :
    Real.sigmoid (g (phi z, uLF z)) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- When the gate vanishes ($a \equiv 0$), `gamfField` reduces to the HF-only corrector
$\delta(h(z))$. -/
@[simp]
theorem gamfField_zero_gate {Z HFeat : Type*} (rho uLF : Z → ℝ) (h : Z → HFeat)
    (delta : HFeat → ℝ) (z : Z) :
    gamfField (fun _ ↦ 0) rho uLF h delta z = delta (h z) := by
  simp [gamfField_def]

/-- When $a \equiv 1$ and $\rho \equiv 1$, `gamfField` reduces to the additive discrepancy model
$\hat u_{\mathrm{LF}}(z) + \delta(h(z))$. -/
@[simp]
theorem gamfField_unit_gate_scale {Z HFeat : Type*} (uLF : Z → ℝ) (h : Z → HFeat)
    (delta : HFeat → ℝ) (z : Z) :
    gamfField (fun _ ↦ 1) (fun _ ↦ 1) uLF h delta z = uLF z + delta (h z) := by
  simp [gamfField_def]

/-- When $a(z)\rho(z) = c$ is constant, `gamfField` reduces to the linear-plus-nonlinear model
$c\,\hat u_{\mathrm{LF}}(z) + \delta(h(z))$. -/
theorem gamfField_const_product {Z HFeat : Type*} (c : ℝ) (a rho uLF : Z → ℝ)
    (h : Z → HFeat) (delta : HFeat → ℝ) (hprod : ∀ z, a z * rho z = c) (z : Z) :
    gamfField a rho uLF h delta z = c * uLF z + delta (h z) := by
  simp [gamfField_def, hprod z]

/-- When the scale-perturbation network vanishes ($r_\theta \equiv 0$), the local rescaling
equals $\rho_\theta \equiv 1$. -/
theorem gamfModel_zero_scale {Z Φ : Type*} (phi : Z → Φ) (uLF : Z → ℝ)
    (g delta : Φ × ℝ → ℝ) (z : Z) :
    gamfModel phi uLF g (fun _ ↦ 0) delta z =
      Real.sigmoid (g (phi z, uLF z)) * uLF z + delta (phi z, uLF z) := by
  simp [gamfModel_def]

/-- As the gate logit $t \to -\infty$, the logistic gate $a = \mathrm{sigmoid}(t) \to 0$ and the
gated field converges to the HF-only PINN prediction $\delta(h(z))$. -/
theorem gamfField_tendsto_hfOnly {Z HFeat : Type*} (rho uLF : Z → ℝ) (h : Z → HFeat)
    (delta : HFeat → ℝ) (z : Z) :
    Tendsto (fun t : ℝ ↦ gamfField (fun _ ↦ Real.sigmoid t) rho uLF h delta z)
      atBot (𝓝 (delta (h z))) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.sigmoid t * rho z * uLF z + delta (h z))
      atBot (𝓝 (0 * rho z * uLF z + delta (h z))) :=
    ((Real.tendsto_sigmoid_atBot.mul_const (rho z)).mul_const (uLF z)).add_const (delta (h z))
  simpa [gamfField_def] using h1

/-- Multi-fidelity PINN training loss (Eq. (6)):
$\mathcal{L}(\theta) = w_d \frac{1}{|D|}\sum_{j \in D} (u_\theta(z_j) - u_j)^2 +
w_r \mathbb{E}_{z^r}\|\mathcal{N}_\mu[u_\theta](z^r)\|^2 +
w_b \mathbb{E}_{z^b}\|\mathcal{B}_\mu[u_\theta](z^b)\|^2$. -/
noncomputable def gamfLoss {Z E_r E_b : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E_r] [NormedAddCommGroup E_b]
    {m : ℕ} (w_d w_r w_b : ℝ) (z_data : Fin m → Z) (u_data : Fin m → ℝ)
    (μ_r μ_b : Measure Z) (u : Z → ℝ)
    (resOp : (Z → ℝ) → Z → E_r) (bdyOp : (Z → ℝ) → Z → E_b) : ℝ :=
  w_d * ((1 / (m : ℝ)) * ∑ j : Fin m, (u (z_data j) - u_data j) ^ 2) +
    w_r * (∫ z, ‖resOp u z‖ ^ 2 ∂μ_r) +
    w_b * (∫ z, ‖bdyOp u z‖ ^ 2 ∂μ_b)

/-- Definitional expansion of `gamfLoss`. -/
theorem gamfLoss_def {Z E_r E_b : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E_r] [NormedAddCommGroup E_b]
    {m : ℕ} (w_d w_r w_b : ℝ) (z_data : Fin m → Z) (u_data : Fin m → ℝ)
    (μ_r μ_b : Measure Z) (u : Z → ℝ)
    (resOp : (Z → ℝ) → Z → E_r) (bdyOp : (Z → ℝ) → Z → E_b) :
    gamfLoss w_d w_r w_b z_data u_data μ_r μ_b u resOp bdyOp =
      w_d * ((1 / (m : ℝ)) * ∑ j : Fin m, (u (z_data j) - u_data j) ^ 2) +
        w_r * (∫ z, ‖resOp u z‖ ^ 2 ∂μ_r) +
        w_b * (∫ z, ‖bdyOp u z‖ ^ 2 ∂μ_b) := by
  rfl

/-- Nonnegativity of `gamfLoss` when the loss weights `w_d`, `w_r`, `w_b` are nonnegative. -/
theorem gamfLoss_nonneg {Z E_r E_b : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E_r] [NormedAddCommGroup E_b]
    {m : ℕ} {w_d w_r w_b : ℝ} (hwd : 0 ≤ w_d) (hwr : 0 ≤ w_r) (hwb : 0 ≤ w_b)
    (z_data : Fin m → Z) (u_data : Fin m → ℝ)
    (μ_r μ_b : Measure Z) (u : Z → ℝ)
    (resOp : (Z → ℝ) → Z → E_r) (bdyOp : (Z → ℝ) → Z → E_b) :
    0 ≤ gamfLoss w_d w_r w_b z_data u_data μ_r μ_b u resOp bdyOp := by
  rw [gamfLoss_def]
  have h1 : 0 ≤ (1 / (m : ℝ)) * ∑ j : Fin m, (u (z_data j) - u_data j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∫ z, ‖resOp u z‖ ^ 2 ∂μ_r := integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ z, ‖bdyOp u z‖ ^ 2 ∂μ_b := integral_nonneg fun _ ↦ sq_nonneg _
  positivity

end Architecture

/-! ### 2. Fixed-Design RKHS Kernel Ridge Regression -/

section KernelRidge

variable {Z : Type*}

/-- Kernel Gram matrix $G \in \mathbb{R}^{N \times N}$ with entries
$G_{ij} = \langle k(\cdot, z_i), k(\cdot, z_j) \rangle_{\mathcal{H}}$. -/
noncomputable def rkhsGramMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (RKHS.kerFun H (z i) 1) (RKHS.kerFun H (z j) 1)

/-- Entrywise evaluation of `rkhsGramMatrix`. -/
@[simp]
theorem rkhsGramMatrix_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) (i j : Fin N) :
    rkhsGramMatrix H z i j = inner ℝ (RKHS.kerFun H (z i) 1) (RKHS.kerFun H (z j) 1) := by
  rfl

/-- Normalized kernel matrix $K = \frac{1}{N} G \in \mathbb{R}^{N \times N}$ with entries
$K_{ij} = k(z_i, z_j) / N$. -/
noncomputable def rkhsScaledKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • rkhsGramMatrix H z

/-- Definitional expansion of `rkhsScaledKernel`. -/
theorem rkhsScaledKernel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) :
    rkhsScaledKernel H z = (N : ℝ)⁻¹ • rkhsGramMatrix H z := by
  rfl

/-- Entrywise evaluation of `rkhsScaledKernel`. -/
@[simp]
theorem rkhsScaledKernel_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) (i j : Fin N) :
    rkhsScaledKernel H z i j = (N : ℝ)⁻¹ * rkhsGramMatrix H z i j := by
  rfl

/-- Variance effective dimension $\mathrm{df}(\lambda) = \mathrm{tr}(K^2 (K + \lambda I)^{-2})$
from Section 4 of `arXiv:2602.01176`. -/
noncomputable def effectiveDim {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : ℝ :=
  Matrix.trace (K ^ 2 * ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) ^ 2)

/-- Definitional expansion of `effectiveDim`. -/
theorem effectiveDim_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    effectiveDim K lam =
      Matrix.trace (K ^ 2 * ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) ^ 2) := by
  rfl

/-- Fixed-design expected squared prediction risk
$R_N(f, \lambda) = \mathbb{E}\left[\frac{1}{N}\sum_{i=1}^N (\hat f_\lambda(z_i) - f(z_i))^2\right]$
for observations $y_i(\omega) = f(z_i) + \varepsilon_i(\omega)$, using the canonical RKHS kernel
ridge regression estimator `RKHS.krrEstimator`. -/
noncomputable def fixedDesignRisk (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (f : H) {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
    (RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j ω) hlam (z i) - f (z i)) ^ 2 ∂P

/-- Definitional expansion of `fixedDesignRisk`. -/
theorem fixedDesignRisk_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (f : H) {lam : ℝ} (hlam : 0 < lam) :
    fixedDesignRisk H P z eps f hlam =
      ∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
        (RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j ω) hlam (z i) - f (z i)) ^ 2 ∂P := by
  rfl

end KernelRidge

/-! ### 3. Sample Complexity Constant & Savings Ratio -/

section SampleComplexity

/-- Sample-complexity prefactor
$C_\gamma = C (1 + \gamma)^{1 + \gamma} \gamma^{-\gamma} 4^{-\gamma}$. -/
noncomputable def savingsPrefactor (C gamma : ℝ) : ℝ :=
  C * (1 + gamma) ^ (1 + gamma) * gamma ^ (-gamma) * (4 : ℝ) ^ (-gamma)

/-- Definitional expansion of `savingsPrefactor`. -/
theorem savingsPrefactor_def (C gamma : ℝ) :
    savingsPrefactor C gamma =
      C * (1 + gamma) ^ (1 + gamma) * gamma ^ (-gamma) * (4 : ℝ) ^ (-gamma) := by
  rfl

/-- Sample-complexity bound
$N(\varepsilon; f) = C_\gamma \sigma^2 \|f\|_{\mathcal{H}}^{2\gamma} \varepsilon^{-(1+\gamma)}$. -/
noncomputable def sampleBound {H : Type*} [NormedAddCommGroup H]
    (C sigma gamma eps : ℝ) (f : H) : ℝ :=
  savingsPrefactor C gamma * sigma ^ 2 * ‖f‖ ^ (2 * gamma) * eps ^ (-(1 + gamma))

/-- Definitional expansion of `sampleBound`. -/
theorem sampleBound_def {H : Type*} [NormedAddCommGroup H]
    (C sigma gamma eps : ℝ) (f : H) :
    sampleBound C sigma gamma eps f =
      savingsPrefactor C gamma * sigma ^ 2 * ‖f‖ ^ (2 * gamma) * eps ^ (-(1 + gamma)) := by
  rfl

/-- Optimal regularization parameter $\lambda^\star = (\gamma b / A)^{1 / (1 + \gamma)}$
minimizing $\lambda \mapsto A \lambda + b \lambda^{-\gamma}$. -/
noncomputable def optimalLambda (A b gamma : ℝ) : ℝ :=
  (gamma * b / A) ^ ((1 + gamma)⁻¹)

/-- Definitional expansion of `optimalLambda`. -/
theorem optimalLambda_def (A b gamma : ℝ) :
    optimalLambda A b gamma = (gamma * b / A) ^ ((1 + gamma)⁻¹) := by
  rfl

/-- Relative RKHS complexity ratio
$\kappa = \|u_{\mathrm{HF}} - u_{\mathrm{LF}}\|_{\mathcal{H}} /
\|u_{\mathrm{HF}}\|_{\mathcal{H}}$. -/
noncomputable def complexityRatio {H : Type*} [NormedAddCommGroup H] (uHF uLF : H) : ℝ :=
  ‖uHF - uLF‖ / ‖uHF‖

/-- Definitional expansion of `complexityRatio`. -/
theorem complexityRatio_def {H : Type*} [NormedAddCommGroup H] (uHF uLF : H) :
    complexityRatio uHF uLF = ‖uHF - uLF‖ / ‖uHF‖ := by
  rfl

end SampleComplexity

/-! ### 4. Validation Selection -/

section Selection

/-- Empirical validation loss $\hat R_j = \frac{1}{n_v}\sum_{i=1}^{n_v} L_{j,i}$
on $n_v$ validation points. -/
noncomputable def empiricalRisk {n_v : ℕ} (loss : Fin n_v → ℝ) : ℝ :=
  (1 / (n_v : ℝ)) * ∑ i : Fin n_v, loss i

/-- Definitional expansion of `empiricalRisk`. -/
theorem empiricalRisk_def {n_v : ℕ} (loss : Fin n_v → ℝ) :
    empiricalRisk loss = (1 / (n_v : ℝ)) * ∑ i : Fin n_v, loss i := by
  rfl

/-- Hoeffding union-bound selection slack $B \sqrt{2 \log(2J / \eta) / n_v}$. -/
noncomputable def selectionSlack (J : ℕ) (B eta : ℝ) (n_v : ℕ) : ℝ :=
  B * Real.sqrt (2 * Real.log (2 * (J : ℝ) / eta) / (n_v : ℝ))

/-- Definitional expansion of `selectionSlack`. -/
theorem selectionSlack_def (J : ℕ) (B eta : ℝ) (n_v : ℕ) :
    selectionSlack J B eta n_v =
      B * Real.sqrt (2 * Real.log (2 * (J : ℝ) / eta) / (n_v : ℝ)) := by
  rfl

end Selection

/-! ### 5. Function-Level Split-Conformal Calibration -/

section Conformal

/-- Function-level supremum normalized nonconformity score over a nonempty evaluation grid
$\mathcal{G}$ (Eq. (7)):
$S(\mu) = \max_{x \in \mathcal{G}}
\frac{|u_{\mathrm{HF}}(x; \mu) - m(x, \mu)|}{s(x, \mu) + s_0}$. -/
noncomputable def fieldScore {X M : Type*} (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (mu : M) : ℝ :=
  G.sup' hG fun x ↦ |uHF x mu - m x mu| / (s x mu + s0)

/-- Definitional expansion of `fieldScore`. -/
theorem fieldScore_def {X M : Type*} (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (mu : M) :
    fieldScore G hG uHF m s s0 mu = G.sup' hG fun x ↦ |uHF x mu - m x mu| / (s x mu + s0) := by
  rfl

/-- Pointwise split-conformal prediction band
$C(x; \mu) = [m(x, \mu) - \hat q (s(x, \mu) + s_0),\, m(x, \mu) + \hat q (s(x, \mu) + s_0)]$,
taking `EReal` quantile $\hat q$ (paired with `ProbabilityTheory.conformalQuantile`):
`Set.univ` when $\hat q = \top$ and `∅` when $\hat q = \bot$. -/
def conformalBand {X M : Type*} (m s : X → M → ℝ) (s0 : ℝ)
    (q : EReal) (x : X) (mu : M) : Set ℝ :=
  match q with
  | ⊥ => ∅
  | ⊤ => Set.univ
  | (r : ℝ) => Set.Icc (m x mu - r * (s x mu + s0)) (m x mu + r * (s x mu + s0))

/-- Evaluation of `conformalBand` at a finite quantile `r : ℝ`. -/
@[simp]
theorem conformalBand_coe {X M : Type*} (m s : X → M → ℝ) (s0 r : ℝ) (x : X) (mu : M) :
    conformalBand m s s0 (r : EReal) x mu =
      Set.Icc (m x mu - r * (s x mu + s0)) (m x mu + r * (s x mu + s0)) := by
  rfl

/-- Evaluation of `conformalBand` at `⊤` (`+∞`). -/
@[simp]
theorem conformalBand_top {X M : Type*} (m s : X → M → ℝ) (s0 : ℝ) (x : X) (mu : M) :
    conformalBand m s s0 ⊤ x mu = Set.univ := by
  rfl

/-- Evaluation of `conformalBand` at `⊥` (`-∞`). -/
@[simp]
theorem conformalBand_bot {X M : Type*} (m s : X → M → ℝ) (s0 : ℝ) (x : X) (mu : M) :
    conformalBand m s s0 ⊥ x mu = ∅ := by
  rfl

end Conformal

end Papers.arxiv_2602_01176
