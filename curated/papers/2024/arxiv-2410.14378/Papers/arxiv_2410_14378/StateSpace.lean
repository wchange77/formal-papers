module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.LLMS
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Sensor Tessarine State-Space Model with Multiple Packet Dropouts

This module formalizes the Section 3 multi-sensor tessarine state-space system with correlated
noises and random multiple packet dropouts (`template.tex:386-576` of `arXiv:2410.14378v1`),
including:

- `Papers.«arxiv-2410.14378».TessarinePacketDropoutModel`: the multi-sensor state-space model
  structure carrying transition matrices `F_1, …, F_4`, initial state `x(0)`, correlated white
  noises `u(t)` and `v^{(r)}(t)`, and mutually independent Bernoulli multiplicative packet-dropout
  variables `γ_{j,ν}^{(r)}(t) ~ Ber(p_{j,ν}^{(r)}(t))`.
- `Papers.«arxiv-2410.14378».barPhi`: the `4n × 4n` augmented state-transition matrix `Φ̄(t)` and
  the stacked widely linear (WL) equations `\eqref{system3a}`–`\eqref{system3c}` and reduced
  equations `\eqref{y_k}`.
- `Papers.«arxiv-2410.14378».indepFun_gammaAt_past_and_signals`: mutual independence of the
  current-time Bernoulli dropout vector `γ(t)` from all signal/noise variables and past dropouts
  `{γ(s) | s < t}`.
- Remark 3 (`remark00`): exact second-order moments of `γ^r(t)` and `1 - γ^r(t)`.
- Expected dropout matrices `Π̄^{γ}(t)`, `Π̄_k^{γ}(t)`, `Π_1(t)`, and repaired `Π_2(t)`
  (`\eqref{Pi_k}`, `\eqref{Pi_2a,b}`) and Remark 5 (`remark1`) reduced-dimension blocks.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Standing zero-mean assumption (`template.tex:281`) and Section 3 model (`template.tex:386-422`):
  `TessarinePacketDropoutModel`, `state`, `meas`, `availObs`.
- Remark 3 (`remark00`, `template.tex:427-455`): `realCorr_vecGammaReal`,
  `realCorr_vecOneSubGammaReal`, `realCorr_vecGammaReal_oneSub`.
- Stacked WL equations `\eqref{system3a}`–`\eqref{system3c}` (`template.tex:464-484`): `barPhi`,
  `augVec_state_succ`, `vecZ_eq`, `vecY_one`, `vecY_succ_succ`.
- Reduced equations `\eqref{y_k}` and `\eqref{Pi_k}`–`\eqref{Pi_2a,b}` (`template.tex:527-566`):
  `obsK`, `obsK_one`, `obsK_succ_succ`, `matBarPiK`, `matPiK1`, `matPiK2`, `matBarPiK_one_eq`,
  `matBarPiK_two_eq`.
- Remark 5 (`remark1`, `template.tex:568-576`): `stateK`, `noiseUK`, `noiseVK`, `matPhiK`, `matQK`,
  `matRK`, `matSK`, `stateK_succ_of_blockDiag`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker unitInterval

namespace Papers.arxiv_2410_14378

section MeasurabilityHelpers

private lemma finite_tessarine_ss : Module.Finite ℝ Tessarine :=
  Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)

private lemma continuous_tessarinePart (μ : Fin 4) : Continuous (tessarinePart μ) := by
  have : Module.Finite ℝ Tessarine := finite_tessarine_ss
  exact LinearMap.continuous_of_finiteDimensional (tessarinePart μ)

/-- `tessarinePart μ` is measurable for every `μ : Fin 4`. -/
lemma measurable_tessarinePart (μ : Fin 4) : Measurable (tessarinePart μ) :=
  (continuous_tessarinePart μ).measurable

/-- `realVec` is measurable as a map `(ι → 𝕋) → (Fin 4 × ι → ℝ)`. -/
lemma measurable_realVec (ι : Type*) : Measurable (realVec (ι := ι)) := by
  refine Measurable.of_eval fun ⟨μ, i⟩ ↦ ?_
  exact (measurable_tessarinePart μ).comp (measurable_pi_apply i)

/-- `augVec` is measurable as a map `(ι → 𝕋) → (Fin 4 × ι → 𝕋)`. -/
lemma measurable_augVec (ι : Type*) : Measurable (augVec (ι := ι)) := by
  refine Measurable.of_eval fun ⟨a, i⟩ ↦ ?_
  exact (continuous_conjAt a).measurable.comp (measurable_pi_apply i)

private lemma continuous_mkTessarine :
    Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ mkTessarine q.1.1 q.1.2 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.1.1 • (1 : Tessarine)) :=
    (continuous_fst.comp continuous_fst).smul continuous_const
  have h2 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.1.2 • eta) :=
    (continuous_snd.comp continuous_fst).smul continuous_const
  have h3 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.2.1 • etaPrime) :=
    (continuous_fst.comp continuous_snd).smul continuous_const
  have h4 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ q.2.2 • etaDoublePrime) :=
    (continuous_snd.comp continuous_snd).smul continuous_const
  have h : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      ((q.1.1 • (1 : Tessarine) + q.1.2 • eta) + q.2.1 • etaPrime) + q.2.2 • etaDoublePrime) :=
    ((h1.add h2).add h3).add h4
  simpa only [mkTessarine_def] using h

private lemma measurable_mkTessarine :
    Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ mkTessarine q.1.1 q.1.2 q.2.1 q.2.2) :=
  continuous_mkTessarine.measurable

private lemma measurable_mkTessarine_apply {α : Type*} [MeasurableSpace α]
    {f0 f1 f2 f3 : α → ℝ} (h0 : Measurable f0) (h1 : Measurable f1)
    (h2 : Measurable f2) (h3 : Measurable f3) :
    Measurable (fun a ↦ mkTessarine (f0 a) (f1 a) (f2 a) (f3 a)) := by
  change Measurable ((fun q : ((ℝ × ℝ) × (ℝ × ℝ)) ↦ mkTessarine q.1.1 q.1.2 q.2.1 q.2.2) ∘
    fun a ↦ ((f0 a, f1 a), (f2 a, f3 a)))
  exact measurable_mkTessarine.comp ((h0.prodMk h1).prodMk (h2.prodMk h3))

private lemma measurable_add_tessarine {α : Type*} [MeasurableSpace α] {f g : α → Tessarine}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a + g a) := by
  have heq : (fun a ↦ f a + g a) = fun a ↦
      mkTessarine (tessarinePart 0 (f a) + tessarinePart 0 (g a))
        (tessarinePart 1 (f a) + tessarinePart 1 (g a))
        (tessarinePart 2 (f a) + tessarinePart 2 (g a))
        (tessarinePart 3 (f a) + tessarinePart 3 (g a)) := by
    funext a
    conv_lhs => rw [← mkTessarine_parts (f a + g a)]
    simp [tessarinePart_zero, tessarinePart_one, tessarinePart_two, tessarinePart_three]
  rw [heq]
  have hp : ∀ μ : Fin 4, Measurable (fun a ↦ tessarinePart μ (f a) + tessarinePart μ (g a)) :=
    fun μ ↦ ((measurable_tessarinePart μ).comp hf).add ((measurable_tessarinePart μ).comp hg)
  exact measurable_mkTessarine_apply (hp 0) (hp 1) (hp 2) (hp 3)

private lemma measurable_const_sub_tessarine {α : Type*} [MeasurableSpace α] (c : Tessarine)
    {f : α → Tessarine} (hf : Measurable f) : Measurable (fun a ↦ c - f a) := by
  have heq : (fun a ↦ c - f a) = fun a ↦
      mkTessarine (tessarinePart 0 c - tessarinePart 0 (f a))
        (tessarinePart 1 c - tessarinePart 1 (f a))
        (tessarinePart 2 c - tessarinePart 2 (f a))
        (tessarinePart 3 c - tessarinePart 3 (f a)) := by
    funext a
    conv_lhs => rw [← mkTessarine_parts (c - f a)]
    simp [tessarinePart_zero, tessarinePart_one, tessarinePart_two, tessarinePart_three]
  rw [heq]
  have hp : ∀ μ : Fin 4, Measurable (fun a ↦ tessarinePart μ c - tessarinePart μ (f a)) :=
    fun μ ↦ measurable_const.sub ((measurable_tessarinePart μ).comp hf)
  exact measurable_mkTessarine_apply (hp 0) (hp 1) (hp 2) (hp 3)

/-- `starProd` is jointly measurable in both arguments. -/
lemma measurable_starProd (ι : Type*) :
    Measurable (fun p : (ι → Tessarine) × (ι → Tessarine) ↦ starProd p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hpart : ∀ μ : Fin 4,
      Measurable (fun p : (ι → Tessarine) × (ι → Tessarine) ↦
        tessarinePart μ (p.1 i) * tessarinePart μ (p.2 i)) := fun μ ↦
    ((measurable_tessarinePart μ).comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_tessarinePart μ).comp ((measurable_pi_apply i).comp measurable_snd))
  have hcomb : (fun p : (ι → Tessarine) × (ι → Tessarine) ↦ starProd p.1 p.2 i) =
      fun p ↦ mkTessarine
        (tessarinePart 0 (p.1 i) * tessarinePart 0 (p.2 i))
        (tessarinePart 1 (p.1 i) * tessarinePart 1 (p.2 i))
        (tessarinePart 2 (p.1 i) * tessarinePart 2 (p.2 i))
        (tessarinePart 3 (p.1 i) * tessarinePart 3 (p.2 i)) := by
    funext p
    simp only [starProd_apply, starProdScalar_def, tessarinePart_zero, tessarinePart_one,
      tessarinePart_two, tessarinePart_three]
  rw [hcomb]
  exact measurable_mkTessarine_apply (hpart 0) (hpart 1) (hpart 2) (hpart 3)

private lemma measurable_starProd_apply {α ι : Type*} [MeasurableSpace α]
    {f g : α → ι → Tessarine} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ starProd (f a) (g a)) := by
  change Measurable ((fun p : (ι → Tessarine) × (ι → Tessarine) ↦ starProd p.1 p.2) ∘
    fun a ↦ (f a, g a))
  exact (measurable_starProd ι).comp (hf.prodMk hg)

/-- Pointwise sum of measurable `(ι → 𝕋)`-valued maps is measurable. -/
lemma measurable_add_vec {α ι : Type*} [MeasurableSpace α] {f g : α → ι → Tessarine}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a + g a) :=
  Measurable.of_eval fun i ↦
    measurable_add_tessarine ((measurable_pi_apply i).comp hf) ((measurable_pi_apply i).comp hg)

/-- Constant minus a measurable `(ι → 𝕋)`-valued map is measurable. -/
lemma measurable_const_sub_vec {α ι : Type*} [MeasurableSpace α] (c : ι → Tessarine)
    {f : α → ι → Tessarine} (hf : Measurable f) : Measurable (fun a ↦ c - f a) :=
  Measurable.of_eval fun i ↦
    measurable_const_sub_tessarine (c i) ((measurable_pi_apply i).comp hf)

/-- If `A` and `B` are independent and `(A, B)` is independent of `C`, then `A` is independent
of `(B, C)`. -/
theorem indepFun_prod_right_of_indepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : A ⟂ᵢ[P] B) (hABC : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    A ⟂ᵢ[P] (fun ω ↦ (B ω, C ω)) := by
  have hBC : B ⟂ᵢ[P] C := hABC.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable]
  have h1 : P.map (fun ω ↦ ((A ω, B ω), C ω)) = ((P.map A).prod (P.map B)).prod (P.map C) := by
    rw [hABC.map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable,
      hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable]
  have h2 := congrArg (Measure.map MeasurableEquiv.prodAssoc) h1
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hA.prodMk hB).prodMk hC)] at h2
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (P.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 ‹_›
  rw [Measure.prodAssoc_prod] at h2
  rw [← hBC.map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable] at h2
  exact h2

end MeasurabilityHelpers

section ModelDefinition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multi-sensor tessarine state-space model with correlated white noises and multiple packet
dropouts:
- `R` indexes the `R` sensors (`1, …, R`);
- `ι` indexes the `n` tessarine state components (`1, …, n`). -/
structure TessarinePacketDropoutModel (P : Measure Ω) [IsProbabilityMeasure P]
    (R ι : Type*) [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] where
  /-- Deterministic tessarine transition matrices `F_1(t), F_2(t), F_3(t), F_4(t)`. -/
  F : ℕ → Fin 4 → Matrix ι ι Tessarine
  /-- Initial tessarine state `x(0)`. -/
  x0 : Ω → ι → Tessarine
  /-- State additive tessarine white noise `u(t)` (`t ≥ 0`). -/
  u : ℕ → Ω → ι → Tessarine
  /-- Sensor additive tessarine white noises `v^{(r)}(t)`. -/
  v : R → ℕ → Ω → ι → Tessarine
  /-- Bernoulli multiplicative dropout noise `γ^{(r)}(t)` at sensor `r` and time `t`. -/
  gamma : R → ℕ → Ω → ι → Tessarine
  /-- Known Bernoulli success probabilities `p_{j,ν}^{(r)}(t) ∈ [0, 1]`. -/
  prob : R → ℕ → Fin 4 → ι → I
  /-- Measurability of `x(0)`. -/
  x0_meas : Measurable x0
  /-- Measurability of `u(t)`. -/
  u_meas : ∀ t, Measurable (u t)
  /-- Measurability of `v^{(r)}(t)`. -/
  v_meas : ∀ r t, Measurable (v r t)
  /-- Measurability of `γ^{(r)}(t)`. -/
  gamma_meas : ∀ r t, Measurable (gamma r t)
  /-- Square-integrability of `x(0)`. -/
  x0_L2 : IsL2 P x0
  /-- Square-integrability of `u(t)`. -/
  u_L2 : ∀ t, IsL2 P (u t)
  /-- Square-integrability of `v^{(r)}(t)`. -/
  v_L2 : ∀ r t, IsL2 P (v r t)
  /-- Standing zero-mean assumption on `x(0)`. -/
  x0_mean : expVec P x0 = 0
  /-- Standing zero-mean assumption on `u(t)`. -/
  u_mean : ∀ t, expVec P (u t) = 0
  /-- Standing zero-mean assumption on `v^{(r)}(t)`. -/
  v_mean : ∀ r t, expVec P (v r t) = 0
  /-- White-noise uncorrelatedness of `u(t)` and `u(s)` for `t ≠ s`. -/
  u_white : ∀ t s, t ≠ s →
    pseudoCorr P (fun ω ↦ augVec (u t ω)) (fun ω ↦ augVec (u s ω)) = 0
  /-- White-noise and cross-sensor uncorrelatedness of `v^{(r₁)}(t)` and `v^{(r₂)}(s)`. -/
  v_white : ∀ r₁ r₂ t s, (r₁ ≠ r₂ ∨ t ≠ s) →
    pseudoCorr P (fun ω ↦ augVec (v r₁ t ω)) (fun ω ↦ augVec (v r₂ s ω)) = 0
  /-- Temporal uncorrelatedness of `u(t)` and `v^{(r)}(s)` for `t ≠ s`. -/
  uv_white : ∀ r t s, t ≠ s →
    pseudoCorr P (fun ω ↦ augVec (u t ω)) (fun ω ↦ augVec (v r s ω)) = 0
  /-- Initial state `x(0)` is uncorrelated with `u(t)` for all `t ≥ 0`. -/
  x0_orth_u : ∀ t, pseudoCorr P (fun ω ↦ augVec (x0 ω)) (fun ω ↦ augVec (u t ω)) = 0
  /-- Initial state `x(0)` is uncorrelated with `v^{(r)}(t)` for all `r, t`. -/
  x0_orth_v : ∀ r t, pseudoCorr P (fun ω ↦ augVec (x0 ω)) (fun ω ↦ augVec (v r t ω)) = 0
  /-- Componentwise Bernoulli law `γ_{j,ν}^{(r)}(t) ~ Ber(1, 0, p_{j,ν}^{(r)}(t))`. -/
  gamma_law : ∀ r t μ j,
    HasLaw (fun ω ↦ realVec (gamma r t ω) (μ, j))
      (bernoulliMeasure (1 : ℝ) 0 (prob r t μ j)) P
  /-- Mutual independence of all Bernoulli components `γ_{j,ν}^{(r)}(t)` across `(r, t, ν, j)`. -/
  gamma_iIndep :
    iIndepFun (fun (idx : R × ℕ × Fin 4 × ι) ω ↦
      realVec (gamma idx.1 idx.2.1 ω) (idx.2.2.1, idx.2.2.2)) P
  /-- Mutual independence of the Bernoulli process `γ` from the signal and noise `(x0, u, v)`. -/
  gamma_indep_signals :
    IndepFun
      (fun ω (idx : R × ℕ × Fin 4 × ι) ↦
        realVec (gamma idx.1 idx.2.1 ω) (idx.2.2.1, idx.2.2.2))
      (fun ω ↦ (x0 ω, fun t ↦ u t ω, fun r t ↦ v r t ω)) P

/-- The `4n × 4n` augmented state-transition matrix `Φ̄(t)`. -/
noncomputable def barPhi {ι : Type*} (F : Fin 4 → Matrix ι ι Tessarine) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  Matrix.of fun p q ↦ conjAt p.1 (F (kleinMul p.1 q.1) p.2 q.2)

/-- Entrywise formula for `barPhi`. -/
@[simp]
lemma barPhi_apply {ι : Type*} (F : Fin 4 → Matrix ι ι Tessarine) (a b : Fin 4) (i j : ι) :
    barPhi F (a, i) (b, j) = conjAt a (F (kleinMul a b) i j) := rfl

/-- `kleinMul` is left-involutive: `kleinMul a (kleinMul a b) = b`. -/
@[simp]
lemma kleinMul_left_involutive (a b : Fin 4) : kleinMul a (kleinMul a b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Action of `barPhi F` on `augVec x`:
`augVec (∑ c, F c *ᵥ conjAt c (x)) = barPhi F *ᵥ augVec x`. -/
theorem augVec_sum_mulVec_conjAt {ι : Type*} [Fintype ι]
    (F : Fin 4 → Matrix ι ι Tessarine) (x : ι → Tessarine) :
    augVec (fun i ↦ ∑ c : Fin 4, (F c *ᵥ fun j ↦ conjAt c (x j)) i) =
      barPhi F *ᵥ augVec x := by
  funext ⟨a, i⟩
  simp only [augVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, barPhi_apply,
    map_sum, map_mul, conjAt_comp]
  rw [← Equiv.sum_comp (Equiv.ofBijective (kleinMul a)
    ⟨fun b₁ b₂ h ↦ by simpa using congrArg (kleinMul a) h,
     fun b ↦ ⟨kleinMul a b, kleinMul_left_involutive a b⟩⟩)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change ∑ l : ι, conjAt a (F (kleinMul a b) i l) *
      conjAt (kleinMul a (kleinMul a b)) (x l) =
    ∑ l : ι, conjAt a (F (kleinMul a b) i l) * conjAt b (x l)
  rw [kleinMul_left_involutive]

end ModelDefinition

namespace TessarinePacketDropoutModel

section DerivedProcesses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- State process `x(t)` defined recursively by `x(0) = x0` and
`x(t + 1) = F_1(t) x(t) + F_2(t) x*(t) + F_3(t) x^η(t) + F_4(t) x^{η''}(t) + u(t)`. -/
noncomputable def state (M : TessarinePacketDropoutModel P R ι) : ℕ → Ω → ι → Tessarine
  | 0 => M.x0
  | t + 1 => fun ω i ↦
      (∑ c : Fin 4, (M.F t c *ᵥ fun j ↦ conjAt c (M.state t ω j)) i) + M.u t ω i

/-- Sensor measurement process `z^{(r)}(t) = x(t) + v^{(r)}(t)`. -/
noncomputable def meas (M : TessarinePacketDropoutModel P R ι) (r : R) (t : ℕ) :
    Ω → ι → Tessarine :=
  fun ω ↦ M.state t ω + M.v r t ω

/-- Available observation with multiple packet dropouts: `y^{(r)}(1) = z^{(r)}(1)` and
`y^{(r)}(t) = γ^{(r)}(t) ⋆ z^{(r)}(t) + (1_n - γ^{(r)}(t)) ⋆ y^{(r)}(t - 1)` for `t ≥ 2`. -/
noncomputable def availObs (M : TessarinePacketDropoutModel P R ι) (r : R) :
    ℕ → Ω → ι → Tessarine
  | 0 => M.meas r 0
  | 1 => M.meas r 1
  | t + 2 => fun ω ↦
      starProd (M.gamma r (t + 2) ω) (M.meas r (t + 2) ω) +
      starProd (starOne ι - M.gamma r (t + 2) ω) (M.availObs r (t + 1) ω)

/-- Stacked augmented measurement vector `z⃗(t) = [z̄^{(1)T}(t), …, z̄^{(R)T}(t)]ᵀ`. -/
noncomputable def vecZ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → R × Fin 4 × ι → Tessarine :=
  fun ω p ↦ augVec (M.meas p.1 t ω) p.2

/-- Stacked augmented sensor noise vector `v⃗(t) = [v̄^{(1)T}(t), …, v̄^{(R)T}(t)]ᵀ`. -/
noncomputable def vecV (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → R × Fin 4 × ι → Tessarine :=
  fun ω p ↦ augVec (M.v p.1 t ω) p.2

/-- Stacked augmented available observation vector `y⃗(t) = [ȳ^{(1)T}(t), …, ȳ^{(R)T}(t)]ᵀ`. -/
noncomputable def vecY (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → R × Fin 4 × ι → Tessarine :=
  fun ω p ↦ augVec (M.availObs p.1 t ω) p.2

/-- Stacked real Bernoulli packet-reception vector `γ⃗^r(t)`. -/
noncomputable def vecGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → R × Fin 4 × ι → ℝ :=
  fun ω p ↦ realVec (M.gamma p.1 t ω) p.2

/-- Stacked complement real Bernoulli vector `1_{4nR} - γ⃗^r(t)`. -/
noncomputable def vecOneSubGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → R × Fin 4 × ι → ℝ :=
  fun ω p ↦ 1 - M.vecGammaReal t ω p

/-- Stacked random dropout operator `D̄^{γ⃗}(t) = Υ diag(γ⃗^r(t)) Υᴴ`. -/
noncomputable def matDVecGamma (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (ω : Ω) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilon R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) *
    (matUpsilon R ι)ᴴ

/-- Stacked complement dropout operator `D̄^{(1-γ⃗)}(t) = Υ diag(1 - γ⃗^r(t)) Υᴴ`. -/
noncomputable def matDVecOneSubGamma (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (ω : Ω) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilon R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecOneSubGammaReal t ω p)) *
    (matUpsilon R ι)ᴴ

/-- Reduced dropout operator `D̄_k^{γ⃗}(t) = Υ_k diag(γ⃗^r(t)) Υᴴ`. -/
noncomputable def matDVecGammaK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilonK k hk R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) *
    (matUpsilon R ι)ᴴ

/-- Reduced complement dropout operator `D̄_k^{(1-γ⃗)}(t) = Υ_k diag(1 - γ⃗^r(t)) Υᴴ`. -/
noncomputable def matDVecOneSubGammaK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilonK k hk R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecOneSubGammaReal t ω p)) *
    (matUpsilon R ι)ᴴ

/-- Reduced-dimension stacked observation vector `y_k(t) = Δ_k y⃗(t)`. -/
noncomputable def obsK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Ω → R × Fin k × ι → Tessarine :=
  fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecY t ω

/-- Widely linear state equation: `x̄(t + 1) = Φ̄(t) x̄(t) + ū(t)`. -/
theorem augVec_state_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (ω : Ω) :
    augVec (M.state (t + 1) ω) =
      barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) := by
  have h1 : M.state (t + 1) ω =
      (fun i ↦ ∑ c : Fin 4, (M.F t c *ᵥ fun j ↦ conjAt c (M.state t ω j)) i) + M.u t ω := rfl
  rw [h1]
  have hadd : ∀ (a b : ι → Tessarine), augVec (a + b) = augVec a + augVec b := fun a b ↦ by
    funext ⟨c, i⟩; simp [augVec_apply, map_add]
  rw [hadd, augVec_sum_mulVec_conjAt]

/-- Widely linear stacked measurement equation: `z⃗(t) = 𝒞 x̄(t) + v⃗(t)`. -/
theorem vecZ_eq (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (ω : Ω) :
    M.vecZ t ω = matC R ι *ᵥ augVec (M.state t ω) + M.vecV t ω := by
  funext ⟨r, a, i⟩
  simp only [vecZ, vecV, meas, augVec_apply, Pi.add_apply, map_add, Matrix.mulVec, dotProduct,
    matC_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro b _ hba
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Initial stacked available observation: `y⃗(1) = z⃗(1)`. -/
theorem vecY_one (M : TessarinePacketDropoutModel P R ι) (ω : Ω) :
    M.vecY 1 ω = M.vecZ 1 ω := rfl

private lemma matUpsilon_diagonal_mulVec (g : R × Fin 4 × ι → ℝ)
    (X : R × Fin 4 × ι → Tessarine) (r : R) (p : Fin 4 × ι) :
    ((matUpsilon R ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (g q)) *
        (matUpsilon R ι)ᴴ) *ᵥ X) (r, p) =
      ((matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (g (r, q))) * (matT ι)ᴴ) *ᵥ
        (fun q ↦ X (r, q))) p := by
  have h1 : ∀ (q₁ q₂ : R × Fin 4 × ι),
      (matUpsilon R ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (g q)) *
        (matUpsilon R ι)ᴴ) q₁ q₂ =
      if q₁.1 = q₂.1 then
        (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (g (q₁.1, q))) *
          (matT ι)ᴴ) q₁.2 q₂.2
      else 0 := fun ⟨r₁, a₁, i₁⟩ ⟨r₂, a₂, i₂⟩ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r₁]
    · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilon_apply,
        ↓reduceIte, one_mul]
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceIte, one_mul]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      · simp only [hr, Ne.symm hr, ↓reduceIte, zero_mul, star_zero, mul_zero,
          Finset.sum_const_zero]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [Matrix.mul_diagonal, matUpsilon_apply, Ne.symm hr']
    · intro hr; exact False.elim (hr (Finset.mem_univ r₁))
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, h1]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Widely linear stacked available observation equation:
`y⃗(t + 2) = D̄^{γ⃗}(t + 2) z⃗(t + 2) + D̄^{(1 - γ⃗)}(t + 2) y⃗(t + 1)`. -/
theorem vecY_succ_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (ω : Ω) :
    M.vecY (t + 2) ω =
      M.matDVecGamma (t + 2) ω *ᵥ M.vecZ (t + 2) ω +
      M.matDVecOneSubGamma (t + 2) ω *ᵥ M.vecY (t + 1) ω := by
  funext ⟨r, a, i⟩
  simp only [Pi.add_apply, matDVecGamma, matDVecOneSubGamma, matUpsilon_diagonal_mulVec]
  have h1gam : ∀ q : Fin 4 × ι, M.vecOneSubGammaReal (t + 2) ω (r, q) =
      realVec (starOne ι - M.gamma r (t + 2) ω) q := fun q ↦ by
    rw [realVec_starOne_sub]; rfl
  simp_rw [h1gam]
  change augVec (starProd (M.gamma r (t + 2) ω) (M.meas r (t + 2) ω) +
      starProd (starOne ι - M.gamma r (t + 2) ω) (M.availObs r (t + 1) ω)) (a, i) =
    (matD (M.gamma r (t + 2) ω) *ᵥ augVec (M.meas r (t + 2) ω)) (a, i) +
    (matD (starOne ι - M.gamma r (t + 2) ω) *ᵥ augVec (M.availObs r (t + 1) ω)) (a, i)
  have hadd : ∀ (x y : ι → Tessarine), augVec (x + y) (a, i) = augVec x (a, i) + augVec y (a, i) :=
    fun x y ↦ by simp [augVec_apply, map_add]
  rw [hadd, augVec_starProd, augVec_starProd]

/-- Reduced initial observation: `y_k(1) = Δ_k z⃗(1)`. -/
theorem obsK_one (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (ω : Ω) :
    M.obsK k hk 1 ω = matDeltaK k hk R ι *ᵥ M.vecZ 1 ω := rfl

/-- Reduced stacked available observation equation:
`y_k(t + 2) = D̄_k^{γ⃗}(t + 2) z⃗(t + 2) + D̄_k^{(1 - γ⃗)}(t + 2) y⃗(t + 1)`. -/
theorem obsK_succ_succ (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    M.obsK k hk (t + 2) ω =
      M.matDVecGammaK k hk (t + 2) ω *ᵥ M.vecZ (t + 2) ω +
      M.matDVecOneSubGammaK k hk (t + 2) ω *ᵥ M.vecY (t + 1) ω := by
  simp only [obsK, vecY_succ_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec, matDVecGammaK,
    matDVecOneSubGammaK, matDVecGamma, matDVecOneSubGamma,
    matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.mul_assoc]

end DerivedProcesses

section BernoulliAndRegularity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Almost surely every real Bernoulli dropout component lies in `{0, 1}`. -/
theorem gammaReal_ae_mem_zero_one (M : TessarinePacketDropoutModel P R ι)
    (r : R) (t : ℕ) (μ : Fin 4) (j : ι) :
    ∀ᵐ ω ∂P, realVec (M.gamma r t ω) (μ, j) = 0 ∨ realVec (M.gamma r t ω) (μ, j) = 1 := by
  have hlaw := M.gamma_law r t μ j
  have hs : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hcompl : P ((fun ω ↦ realVec (M.gamma r t ω) (μ, j)) ⁻¹' ({(0 : ℝ), 1} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hs.compl, hlaw.map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (M.prob r t μ j) hs.compl
      (by simp) (by simp)
  rw [ae_iff]
  convert hcompl using 2
  ext ω
  simp [not_or]

/-- Almost sure bound `|γ_{j,ν}^{(r)}(t)| ≤ 1`. -/
theorem gammaReal_ae_abs_le_one (M : TessarinePacketDropoutModel P R ι)
    (r : R) (t : ℕ) (μ : Fin 4) (j : ι) :
    ∀ᵐ ω ∂P, |realVec (M.gamma r t ω) (μ, j)| ≤ 1 := by
  filter_upwards [M.gammaReal_ae_mem_zero_one r t μ j] with ω hω
  rcases hω with h | h <;> simp [h]

/-- Almost sure bound `|1 - γ_{j,ν}^{(r)}(t)| ≤ 1`. -/
theorem one_sub_gammaReal_ae_abs_le_one (M : TessarinePacketDropoutModel P R ι)
    (r : R) (t : ℕ) (μ : Fin 4) (j : ι) :
    ∀ᵐ ω ∂P, |1 - realVec (M.gamma r t ω) (μ, j)| ≤ 1 := by
  filter_upwards [M.gammaReal_ae_mem_zero_one r t μ j] with ω hω
  rcases hω with h | h <;> simp [h]

/-- Almost sure bound `|γ_{j,ν}^{(r)}(t) - p_{j,ν}^{(r)}(t)| ≤ 1`. -/
theorem gammaReal_sub_prob_ae_abs_le_one (M : TessarinePacketDropoutModel P R ι)
    (r : R) (t : ℕ) (μ : Fin 4) (j : ι) :
    ∀ᵐ ω ∂P, |realVec (M.gamma r t ω) (μ, j) - (M.prob r t μ j : ℝ)| ≤ 1 := by
  have hp0 : (0 : ℝ) ≤ (M.prob r t μ j : ℝ) := (M.prob r t μ j).2.1
  have hp1 : (M.prob r t μ j : ℝ) ≤ 1 := (M.prob r t μ j).2.2
  filter_upwards [M.gammaReal_ae_mem_zero_one r t μ j] with ω hω
  rcases hω with h0 | h1
  · rw [h0, zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1
  · rw [h1, abs_of_nonneg (sub_nonneg.2 hp1)]; linarith

/-- Measurability of `vecGammaReal M t · p`. -/
lemma measurable_vecGammaReal_apply (M : TessarinePacketDropoutModel P R ι)
    (t : ℕ) (p : R × Fin 4 × ι) : Measurable (fun ω ↦ M.vecGammaReal t ω p) :=
  (measurable_pi_apply p.2).comp ((measurable_realVec ι).comp (M.gamma_meas p.1 t))

/-- Measurability of `state M t`. -/
theorem state_meas (M : TessarinePacketDropoutModel P R ι) :
    ∀ t, Measurable (M.state t)
  | 0 => M.x0_meas
  | t + 1 => by
    have ih := M.state_meas t
    refine Measurable.of_eval fun i ↦
      Measurable.add ?_ ((measurable_pi_apply i).comp (M.u_meas t))
    refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact measurable_const.mul
      ((continuous_conjAt c).measurable.comp ((measurable_pi_apply j).comp ih))

/-- Measurability of `meas M r t`. -/
theorem meas_meas (M : TessarinePacketDropoutModel P R ι) (r : R) (t : ℕ) :
    Measurable (M.meas r t) :=
  measurable_add_vec (M.state_meas t) (M.v_meas r t)

/-- Measurability of `availObs M r t`. -/
theorem availObs_meas (M : TessarinePacketDropoutModel P R ι) (r : R) :
    ∀ t, Measurable (M.availObs r t)
  | 0 => M.meas_meas r 0
  | 1 => M.meas_meas r 1
  | t + 2 =>
    measurable_add_vec
      (measurable_starProd_apply (M.gamma_meas r (t + 2)) (M.meas_meas r (t + 2)))
      (measurable_starProd_apply
        (measurable_const_sub_vec (starOne ι) (M.gamma_meas r (t + 2)))
        (M.availObs_meas r (t + 1)))

/-- Square-integrability `IsL2` of `state M t`. -/
theorem state_L2 (M : TessarinePacketDropoutModel P R ι) :
    ∀ t, IsL2 P (M.state t)
  | 0 => M.x0_L2
  | t + 1 => by
    have ih := M.state_L2 t
    have hsum : IsL2 P (fun ω i ↦
        ∑ c : Fin 4, (M.F t c *ᵥ fun j ↦ conjAt c (M.state t ω j)) i) := by
      have hterm : ∀ c : Fin 4, IsL2 P (fun ω ↦ M.F t c *ᵥ fun j ↦ conjAt c (M.state t ω j)) :=
        fun c ↦ (ih.conjAt c).mulVec (M.F t c)
      intro i
      have hfin : ∀ s : Finset (Fin 4),
          MemLp (fun ω ↦ ∑ c ∈ s, (M.F t c *ᵥ fun j ↦ conjAt c (M.state t ω j)) i) 2 P := by
        intro s
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero'
        | @insert c s hcs ihs =>
          simp_rw [Finset.sum_insert hcs]
          exact (hterm c i).add ihs
      exact hfin Finset.univ
    exact hsum.add (M.u_L2 t)

/-- Square-integrability `IsL2` of `meas M r t`. -/
theorem meas_L2 (M : TessarinePacketDropoutModel P R ι) (r : R) (t : ℕ) :
    IsL2 P (M.meas r t) :=
  (M.state_L2 t).add (M.v_L2 r t)

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
private lemma isL2_starProd_of_ae_bdd {g X : Ω → ι → Tessarine}
    (hg_meas : Measurable g) (hg_bdd : ∀ μ i, ∀ᵐ ω ∂P, |realVec (g ω) (μ, i)| ≤ 1)
    (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ starProd (g ω) (X ω)) := by
  have hreal : ∀ μ i, MemLp (fun ω ↦ realVec (starProd (g ω) (X ω)) (μ, i)) 2 P := by
    intro μ i
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ realVec (g ω) (μ, i) * realVec (X ω) (μ, i)) P :=
      (((measurable_pi_apply (μ, i)).comp
        ((measurable_realVec ι).comp hg_meas)).aestronglyMeasurable).mul
        (hX.realVec (μ, i)).aestronglyMeasurable
    have hmem : MemLp (fun ω ↦ realVec (g ω) (μ, i) * realVec (X ω) (μ, i)) 2 P := by
      refine (hX.realVec (μ, i)).norm.mono' hmeas ?_
      filter_upwards [hg_bdd μ i] with ω hω
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hω
    have heq : (fun ω ↦ realVec (starProd (g ω) (X ω)) (μ, i)) =
        fun ω ↦ realVec (g ω) (μ, i) * realVec (X ω) (μ, i) := funext fun ω ↦ by
      rw [realVec_starProd]
    rw [heq]
    exact hmem
  intro i
  have hsum : (fun ω ↦ starProd (g ω) (X ω) i) =
      fun ω ↦ ∑ μ : Fin 4, realVec (starProd (g ω) (X ω)) (μ, i) • tessarineUnit μ := by
    funext ω; rw [← sum_tessarinePart_smul_unit (starProd (g ω) (X ω) i)]; rfl
  rw [hsum]
  have hterm : ∀ μ : Fin 4,
      MemLp (fun ω ↦ realVec (starProd (g ω) (X ω)) (μ, i) • tessarineUnit μ) 2 P := by
    intro μ
    have hcont : Continuous (fun r : ℝ ↦ r • tessarineUnit μ) := by fun_prop
    refine ((hreal μ i).norm.const_mul ‖tessarineUnit μ‖).mono'
      (hcont.comp_aestronglyMeasurable (hreal μ i).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_smul, mul_comm]
  have hfin : ∀ s : Finset (Fin 4),
      MemLp (fun ω ↦ ∑ μ ∈ s, realVec (starProd (g ω) (X ω)) (μ, i) • tessarineUnit μ) 2 P := by
    intro s
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero'
    | @insert μ s hμs ihs =>
      simp_rw [Finset.sum_insert hμs]
      exact (hterm μ).add ihs
  exact hfin Finset.univ

/-- Square-integrability `IsL2` of `availObs M r t`. -/
theorem availObs_L2 (M : TessarinePacketDropoutModel P R ι) (r : R) :
    ∀ t, IsL2 P (M.availObs r t)
  | 0 => M.meas_L2 r 0
  | 1 => M.meas_L2 r 1
  | t + 2 => by
    have h1 := isL2_starProd_of_ae_bdd (M.gamma_meas r (t + 2))
      (fun μ i ↦ M.gammaReal_ae_abs_le_one r (t + 2) μ i) (M.meas_L2 r (t + 2))
    have h2 := isL2_starProd_of_ae_bdd
      (measurable_const_sub_vec (starOne ι) (M.gamma_meas r (t + 2)))
      (fun μ i ↦ by
        filter_upwards [M.one_sub_gammaReal_ae_abs_le_one r (t + 2) μ i] with ω hω
        rw [realVec_starOne_sub]
        exact hω)
      (M.availObs_L2 r (t + 1))
    exact h1.add h2

/-- Square-integrability `IsL2` of `vecZ M t`, `vecV M t`, `vecY M t`, and `obsK M k hk t`. -/
theorem vecZ_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) : IsL2 P (M.vecZ t) :=
  fun ⟨r, a, i⟩ ↦ (M.meas_L2 r t).augVec (a, i)

/-- Square-integrability `IsL2` of `vecV M t`. -/
theorem vecV_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) : IsL2 P (M.vecV t) :=
  fun ⟨r, a, i⟩ ↦ (M.v_L2 r t).augVec (a, i)

/-- Square-integrability `IsL2` of `vecY M t`. -/
theorem vecY_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) : IsL2 P (M.vecY t) :=
  fun ⟨r, a, i⟩ ↦ (M.availObs_L2 r t).augVec (a, i)

/-- Square-integrability `IsL2` of `obsK M k hk t`. -/
theorem obsK_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    IsL2 P (M.obsK k hk t) :=
  (M.vecY_L2 t).mulVec (matDeltaK k hk R ι)

end BernoulliAndRegularity

section Remark3AndIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Expectation of a single Bernoulli dropout variable: `E[γ_{j,ν}^{(r)}(t)] = p_{j,ν}^{(r)}(t)`. -/
theorem exp_gammaReal (M : TessarinePacketDropoutModel P R ι)
    (r : R) (t : ℕ) (μ : Fin 4) (j : ι) :
    ∫ ω, realVec (M.gamma r t ω) (μ, j) ∂P = (M.prob r t μ j : ℝ) := by
  rw [(M.gamma_law r t μ j).integral_eq, integral_bernoulliMeasure]
  simp

/-- Second-order correlation of the Bernoulli packet-reception vector:
`E[γ_{j₁,ν₁}^{(i₁)}(t) γ_{j₂,ν₂}^{(i₂)}(t)] = p` on the diagonal and `p₁ p₂` off-diagonal. -/
theorem realCorr_vecGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p₁ p₂ : R × Fin 4 × ι) :
    realCorr P (M.vecGammaReal t) (M.vecGammaReal t) p₁ p₂ =
      if p₁ = p₂ then (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ)
      else (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ) * (M.prob p₂.1 t p₂.2.1 p₂.2.2 : ℝ) := by
  rw [realCorr_apply]
  by_cases h : p₁ = p₂
  · subst h
    simp only [↓reduceIte, vecGammaReal]
    have hlaw := M.gamma_law p₁.1 t p₁.2.1 p₁.2.2
    have hsq : ∫ ω, realVec (M.gamma p₁.1 t ω) p₁.2 * realVec (M.gamma p₁.1 t ω) p₁.2 ∂P =
        ∫ x : ℝ, x * x ∂(bernoulliMeasure (1 : ℝ) 0 (M.prob p₁.1 t p₁.2.1 p₁.2.2)) :=
      hlaw.integral_comp (f := fun x : ℝ ↦ x * x) (by fun_prop)
    rw [hsq, integral_bernoulliMeasure]
    simp
  · simp only [h, ↓reduceIte, vecGammaReal]
    have hne : (p₁.1, t, p₁.2.1, p₁.2.2) ≠ (p₂.1, t, p₂.2.1, p₂.2.2) := by
      intro heq
      apply h
      rcases p₁ with ⟨r₁, μ₁, j₁⟩; rcases p₂ with ⟨r₂, μ₂, j₂⟩
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.2.1 heq.2.2.2)
    have hind : (fun ω ↦ realVec (M.gamma p₁.1 t ω) p₁.2) ⟂ᵢ[P]
        (fun ω ↦ realVec (M.gamma p₂.1 t ω) p₂.2) :=
      M.gamma_iIndep.indepFun hne
    rw [hind.integral_fun_mul_eq_mul_integral
      (M.measurable_vecGammaReal_apply t p₁).aestronglyMeasurable
      (M.measurable_vecGammaReal_apply t p₂).aestronglyMeasurable,
      M.exp_gammaReal p₁.1 t p₁.2.1 p₁.2.2, M.exp_gammaReal p₂.1 t p₂.2.1 p₂.2.2]

private lemma integrable_vecGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p : R × Fin 4 × ι) : Integrable (fun ω ↦ M.vecGammaReal t ω p) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable ?_
  filter_upwards [M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2] with ω h
  rw [Real.norm_eq_abs]
  exact h

private lemma integrable_vecGammaReal_mul (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p₁ p₂ : R × Fin 4 × ι) :
    Integrable (fun ω ↦ M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((M.measurable_vecGammaReal_apply t p₁).mul
      (M.measurable_vecGammaReal_apply t p₂)).aestronglyMeasurable ?_
  filter_upwards [M.gammaReal_ae_abs_le_one p₁.1 t p₁.2.1 p₁.2.2,
    M.gammaReal_ae_abs_le_one p₂.1 t p₂.2.1 p₂.2.2] with ω h1 h2
  rw [Real.norm_eq_abs, abs_mul]
  change |M.vecGammaReal t ω p₁| ≤ 1 at h1
  change |M.vecGammaReal t ω p₂| ≤ 1 at h2
  nlinarith [abs_nonneg (M.vecGammaReal t ω p₁), abs_nonneg (M.vecGammaReal t ω p₂)]

/-- Second-order correlation of the complementary Bernoulli dropout vector:
`E[(1 - γ₁)(1 - γ₂)] = 1 - p` on the diagonal and `(1 - p₁)(1 - p₂)` off-diagonal. -/
theorem realCorr_vecOneSubGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p₁ p₂ : R × Fin 4 × ι) :
    realCorr P (M.vecOneSubGammaReal t) (M.vecOneSubGammaReal t) p₁ p₂ =
      if p₁ = p₂ then 1 - (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ)
      else (1 - (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ)) *
        (1 - (M.prob p₂.1 t p₂.2.1 p₂.2.2 : ℝ)) := by
  rw [realCorr_apply]
  have hint1 := M.integrable_vecGammaReal t p₁
  have hint2 := M.integrable_vecGammaReal t p₂
  have hint12 := M.integrable_vecGammaReal_mul t p₁ p₂
  have hexp : ∀ ω, M.vecOneSubGammaReal t ω p₁ * M.vecOneSubGammaReal t ω p₂ =
      (1 - M.vecGammaReal t ω p₁ - M.vecGammaReal t ω p₂) +
        M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂ := fun ω ↦ by
    simp only [vecOneSubGammaReal]; ring
  simp_rw [hexp]
  have hint1' : Integrable (fun ω ↦ 1 - M.vecGammaReal t ω p₁) P :=
    (integrable_const (1 : ℝ)).sub hint1
  have hintA : Integrable (fun ω ↦ 1 - M.vecGammaReal t ω p₁ - M.vecGammaReal t ω p₂) P :=
    hint1'.sub hint2
  rw [integral_add hintA hint12, integral_sub hint1' hint2,
    integral_sub (integrable_const (1 : ℝ)) hint1, integral_const, probReal_univ, one_smul]
  have h12 := M.realCorr_vecGammaReal t p₁ p₂
  rw [realCorr_apply] at h12
  rw [h12, show ∫ ω, M.vecGammaReal t ω p₁ ∂P = (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ) from
      M.exp_gammaReal p₁.1 t p₁.2.1 p₁.2.2,
    show ∫ ω, M.vecGammaReal t ω p₂ ∂P = (M.prob p₂.1 t p₂.2.1 p₂.2.2 : ℝ) from
      M.exp_gammaReal p₂.1 t p₂.2.1 p₂.2.2]
  split_ifs with h
  · subst h; ring
  · ring

/-- Cross-correlation between the Bernoulli reception and complementary dropout vectors:
`E[γ₁ (1 - γ₂)] = 0` on the diagonal and `p₁ (1 - p₂)` off-diagonal. -/
theorem realCorr_vecGammaReal_oneSub (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p₁ p₂ : R × Fin 4 × ι) :
    realCorr P (M.vecGammaReal t) (M.vecOneSubGammaReal t) p₁ p₂ =
      if p₁ = p₂ then 0
      else (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ) *
        (1 - (M.prob p₂.1 t p₂.2.1 p₂.2.2 : ℝ)) := by
  rw [realCorr_apply]
  have hint1 := M.integrable_vecGammaReal t p₁
  have hint12 := M.integrable_vecGammaReal_mul t p₁ p₂
  have hexp : ∀ ω, M.vecGammaReal t ω p₁ * M.vecOneSubGammaReal t ω p₂ =
      M.vecGammaReal t ω p₁ - M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂ := fun ω ↦ by
    simp only [vecOneSubGammaReal]; ring
  simp_rw [hexp]
  rw [integral_sub hint1 hint12]
  have h12 := M.realCorr_vecGammaReal t p₁ p₂
  rw [realCorr_apply] at h12
  rw [h12, show ∫ ω, M.vecGammaReal t ω p₁ ∂P = (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ) from
      M.exp_gammaReal p₁.1 t p₁.2.1 p₁.2.2]
  split_ifs with h
  · subst h; ring
  · ring

/-- Covariance matrix `Cov(γ⃗^r(t))` is diagonal with entries `p (1 - p)`. -/
theorem realCov_vecGammaReal (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (p₁ p₂ : R × Fin 4 × ι) :
    realCov P (M.vecGammaReal t) p₁ p₂ =
      if p₁ = p₂ then
        (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ) * (1 - (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ))
      else 0 := by
  rw [realCov_apply]
  have h1 := M.integrable_vecGammaReal t p₁
  have h2 := M.integrable_vecGammaReal t p₂
  have h12 := M.integrable_vecGammaReal_mul t p₁ p₂
  set m₁ := (M.prob p₁.1 t p₁.2.1 p₁.2.2 : ℝ)
  set m₂ := (M.prob p₂.1 t p₂.2.1 p₂.2.2 : ℝ)
  have hm1 : ∫ ω, M.vecGammaReal t ω p₁ ∂P = m₁ := M.exp_gammaReal p₁.1 t p₁.2.1 p₁.2.2
  have hm2 : ∫ ω, M.vecGammaReal t ω p₂ ∂P = m₂ := M.exp_gammaReal p₂.1 t p₂.2.1 p₂.2.2
  rw [hm1, hm2]
  have hexp : ∀ ω, (M.vecGammaReal t ω p₁ - m₁) * (M.vecGammaReal t ω p₂ - m₂) =
      (M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂ -
        m₂ * M.vecGammaReal t ω p₁ - m₁ * M.vecGammaReal t ω p₂) + m₁ * m₂ := fun ω ↦ by ring
  simp_rw [hexp]
  have hsub1 : Integrable (fun ω ↦ M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂ -
      m₂ * M.vecGammaReal t ω p₁) P := h12.sub (h1.const_mul m₂)
  have hsub2 : Integrable (fun ω ↦ M.vecGammaReal t ω p₁ * M.vecGammaReal t ω p₂ -
      m₂ * M.vecGammaReal t ω p₁ - m₁ * M.vecGammaReal t ω p₂) P :=
    hsub1.sub (h2.const_mul m₁)
  rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 (h2.const_mul m₁),
    integral_sub h12 (h1.const_mul m₂), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hm1, hm2]
  have hc := M.realCorr_vecGammaReal t p₁ p₂
  rw [realCorr_apply] at hc
  rw [hc]
  split_ifs with h
  · subst h; ring
  · ring

/-- **Core Temporal Independence Lemma**: at any time `t`, the Bernoulli vector `γ⃗^r(t)` is
independent of the combined tuple `(γ_before t, (x(0), u, v))` of all past Bernoulli variables
(at times `s < t`) and all signal/noise processes. -/
theorem indepFun_gammaAt_past_and_signals (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    IndepFun
      (M.vecGammaReal t)
      (fun ω ↦
        (fun (idx : {s : ℕ // s < t} × R × Fin 4 × ι) ↦
          M.vecGammaReal idx.1.val ω idx.2,
         (M.x0 ω, fun s ↦ M.u s ω, fun r s ↦ M.v r s ω))) P := by
  let S : Set (R × ℕ × Fin 4 × ι) := {idx | idx.2.1 = t}
  let T : Set (R × ℕ × Fin 4 × ι) := {idx | idx.2.1 < t}
  have hST : Disjoint S T := Set.disjoint_left.2 fun idx hS hT ↦
    ne_of_lt hT hS
  have hmeas_all : ∀ idx : R × ℕ × Fin 4 × ι,
      Measurable (fun ω ↦ realVec (M.gamma idx.1 idx.2.1 ω) (idx.2.2.1, idx.2.2.2)) :=
    fun idx ↦ M.measurable_vecGammaReal_apply idx.2.1 (idx.1, idx.2.2.1, idx.2.2.2)
  have hAB_raw := M.gamma_iIndep.indepFun_set S T hST hmeas_all
  -- Reindex S → R × Fin 4 × ι and T → {s // s < t} × R × Fin 4 × ι
  let phiS : (S → ℝ) → (R × Fin 4 × ι → ℝ) :=
    fun f p ↦ f ⟨(p.1, t, p.2.1, p.2.2), rfl⟩
  let phiT : (T → ℝ) → ({s : ℕ // s < t} × R × Fin 4 × ι → ℝ) :=
    fun f q ↦ f ⟨(q.2.1, q.1.val, q.2.2.1, q.2.2.2), q.1.property⟩
  have hphiS : Measurable phiS := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hphiT : Measurable phiT := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hAB : M.vecGammaReal t ⟂ᵢ[P]
      (fun ω (q : {s : ℕ // s < t} × R × Fin 4 × ι) ↦ M.vecGammaReal q.1.val ω q.2) :=
    hAB_raw.comp hphiS hphiT
  -- Extract (A, B) from the full gamma process to inherit independence from signals C
  let projAB : ((R × ℕ × Fin 4 × ι) → ℝ) →
      (R × Fin 4 × ι → ℝ) × ({s : ℕ // s < t} × R × Fin 4 × ι → ℝ) :=
    fun g ↦ (fun p ↦ g (p.1, t, p.2.1, p.2.2),
             fun q ↦ g (q.2.1, q.1.val, q.2.2.1, q.2.2.2))
  have hprojAB : Measurable projAB :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hABC : (fun ω ↦ (M.vecGammaReal t ω,
        fun (q : {s : ℕ // s < t} × R × Fin 4 × ι) ↦ M.vecGammaReal q.1.val ω q.2)) ⟂ᵢ[P]
      (fun ω ↦ (M.x0 ω, fun s ↦ M.u s ω, fun r s ↦ M.v r s ω)) :=
    M.gamma_indep_signals.comp hprojAB measurable_id
  have hA_meas : Measurable (M.vecGammaReal t) :=
    Measurable.of_eval fun p ↦ M.measurable_vecGammaReal_apply t p
  have hB_meas : Measurable
      (fun ω (q : {s : ℕ // s < t} × R × Fin 4 × ι) ↦ M.vecGammaReal q.1.val ω q.2) :=
    Measurable.of_eval fun q ↦ M.measurable_vecGammaReal_apply q.1.val q.2
  have hC_meas : Measurable (fun ω ↦ (M.x0 ω, fun s ↦ M.u s ω, fun r s ↦ M.v r s ω)) :=
    M.x0_meas.prodMk ((Measurable.of_eval fun s ↦ M.u_meas s).prodMk
      (Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ M.v_meas r s))
  exact indepFun_prod_right_of_indepFun hA_meas hB_meas hC_meas hAB hABC

omit [Fintype R] [DecidableEq R] [DecidableEq ι] in
/-- Deterministic measurable reconstruction of `state M s` from the signal/noise tuple
`(x0, u, v)`. -/
noncomputable def stateFromSignals (F : ℕ → Fin 4 → Matrix ι ι Tessarine) :
    ℕ → ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine)) → ι → Tessarine
  | 0, sig => sig.1
  | s + 1, sig => fun i ↦
      (∑ c : Fin 4, (F s c *ᵥ fun j ↦ conjAt c (stateFromSignals F s sig j)) i) + sig.2.1 s i

/-- `stateFromSignals` reproduces `M.state s`. -/
lemma stateFromSignals_eq (M : TessarinePacketDropoutModel P R ι) (s : ℕ) (ω : Ω) :
    stateFromSignals M.F s (M.x0 ω, fun n ↦ M.u n ω, fun r n ↦ M.v r n ω) = M.state s ω := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext i
    simp only [stateFromSignals, state, ih]

omit [Fintype R] [DecidableEq R] [DecidableEq ι] in
/-- `stateFromSignals` is measurable. -/
lemma measurable_stateFromSignals (F : ℕ → Fin 4 → Matrix ι ι Tessarine) :
    ∀ s, Measurable (stateFromSignals (R := R) F s)
  | 0 => measurable_fst
  | s + 1 => by
    have ih := measurable_stateFromSignals F s
    refine Measurable.of_eval fun i ↦ Measurable.add ?_
      ((measurable_pi_apply i).comp
        ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
    refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact measurable_const.mul
      ((continuous_conjAt c).measurable.comp ((measurable_pi_apply j).comp ih))

omit [Fintype R] [DecidableEq R] [DecidableEq ι] in
/-- Deterministic measurable reconstruction of `availObs M r s` (for `s < t`) from
`(gammaBefore t, (x0, u, v))`. -/
noncomputable def availObsFromPast (F : ℕ → Fin 4 → Matrix ι ι Tessarine) (t : ℕ) (r : R) :
    ∀ s, s < t →
      (({k : ℕ // k < t} × R × Fin 4 × ι → ℝ) ×
        ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine))) →
      ι → Tessarine
  | 0, _, p => stateFromSignals F 0 p.2 + p.2.2.2 r 0
  | 1, _, p => stateFromSignals F 1 p.2 + p.2.2.2 r 1
  | s + 2, hs, p =>
      let gam : ι → Tessarine := fun j ↦
        mkTessarine (p.1 (⟨s + 2, hs⟩, r, 0, j)) (p.1 (⟨s + 2, hs⟩, r, 1, j))
          (p.1 (⟨s + 2, hs⟩, r, 2, j)) (p.1 (⟨s + 2, hs⟩, r, 3, j))
      starProd gam (stateFromSignals F (s + 2) p.2 + p.2.2.2 r (s + 2)) +
        starProd (starOne ι - gam) (availObsFromPast F t r (s + 1) (Nat.lt_of_succ_lt hs) p)

/-- `availObsFromPast` reproduces `M.availObs r s` for every `s < t`. -/
lemma availObsFromPast_eq (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (r : R) :
    ∀ (s : ℕ) (hs : s < t) (ω : Ω),
      availObsFromPast M.F t r s hs
        (fun idx ↦ M.vecGammaReal idx.1.val ω idx.2,
          (M.x0 ω, fun n ↦ M.u n ω, fun r' n ↦ M.v r' n ω)) =
        M.availObs r s ω
  | 0, _, ω => by
    change stateFromSignals M.F 0 (M.x0 ω, fun n ↦ M.u n ω, fun r' n ↦ M.v r' n ω) + M.v r 0 ω =
      M.state 0 ω + M.v r 0 ω
    rw [stateFromSignals_eq]
  | 1, _, ω => by
    change stateFromSignals M.F 1 (M.x0 ω, fun n ↦ M.u n ω, fun r' n ↦ M.v r' n ω) + M.v r 1 ω =
      M.state 1 ω + M.v r 1 ω
    rw [stateFromSignals_eq]
  | s + 2, hs, ω => by
    have ih := M.availObsFromPast_eq t r (s + 1) (Nat.lt_of_succ_lt hs) ω
    have hgam : (fun j ↦ mkTessarine (M.vecGammaReal (s + 2) ω (r, 0, j))
        (M.vecGammaReal (s + 2) ω (r, 1, j)) (M.vecGammaReal (s + 2) ω (r, 2, j))
        (M.vecGammaReal (s + 2) ω (r, 3, j))) = M.gamma r (s + 2) ω := by
      funext j
      exact mkTessarine_parts (M.gamma r (s + 2) ω j)
    unfold availObsFromPast availObs meas
    dsimp only
    rw [hgam, stateFromSignals_eq, ih]

omit [Fintype R] [DecidableEq R] [DecidableEq ι] in
/-- `availObsFromPast` is measurable for every `s < t`. -/
lemma measurable_availObsFromPast (F : ℕ → Fin 4 → Matrix ι ι Tessarine) (t : ℕ) (r : R) :
    ∀ (s : ℕ) (hs : s < t), Measurable (availObsFromPast F t r s hs)
  | 0, _ =>
    measurable_add_vec
      ((measurable_stateFromSignals F 0).comp measurable_snd)
      ((measurable_pi_apply 0).comp
        ((measurable_pi_apply r).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  | 1, _ =>
    measurable_add_vec
      ((measurable_stateFromSignals F 1).comp measurable_snd)
      ((measurable_pi_apply 1).comp
        ((measurable_pi_apply r).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  | s + 2, hs => by
    have hgam : Measurable (fun p :
        (({k : ℕ // k < t} × R × Fin 4 × ι → ℝ) ×
          ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine))) ↦
        fun j : ι ↦ mkTessarine (p.1 (⟨s + 2, hs⟩, r, 0, j)) (p.1 (⟨s + 2, hs⟩, r, 1, j))
          (p.1 (⟨s + 2, hs⟩, r, 2, j)) (p.1 (⟨s + 2, hs⟩, r, 3, j))) := by
      refine Measurable.of_eval fun j ↦ measurable_mkTessarine_apply
        ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_fst)
    have hmeas_z : Measurable (fun p :
        (({k : ℕ // k < t} × R × Fin 4 × ι → ℝ) ×
          ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine))) ↦
        stateFromSignals F (s + 2) p.2 + p.2.2.2 r (s + 2)) :=
      measurable_add_vec
        ((measurable_stateFromSignals F (s + 2)).comp measurable_snd)
        ((measurable_pi_apply (s + 2)).comp
          ((measurable_pi_apply r).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have ih := measurable_availObsFromPast F t r (s + 1) (Nat.lt_of_succ_lt hs)
    exact measurable_add_vec
      (measurable_starProd_apply hgam hmeas_z)
      (measurable_starProd_apply (measurable_const_sub_vec (starOne ι) hgam) ih)

end Remark3AndIndependence

section ExpectedDropoutAndReducedMatrices

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Full expected dropout matrix `Π̄^{γ⃗}(t) = E[D̄^{γ⃗}(t)] = Υ diag(p(t)) Υᴴ`. -/
noncomputable def matBarPiFull (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilon R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ)) *
    (matUpsilon R ι)ᴴ

/-- Complement full expected dropout matrix `Π̄^{(1-γ⃗)}(t) = I - Π̄^{γ⃗}(t)`. -/
noncomputable def matBarPiOneSubFull (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilon R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ))) *
    (matUpsilon R ι)ᴴ

/-- `Π̄^{(1-γ⃗)}(t) = I - Π̄^{γ⃗}(t)`. -/
theorem matBarPiOneSubFull_eq_one_sub (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    M.matBarPiOneSubFull t = 1 - M.matBarPiFull t := by
  have hdiag :
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ))) =
      1 - Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ)) := by
    refine Matrix.ext fun p q ↦ ?_
    by_cases h : p = q
    · subst h; simp [map_sub, mkTessarine_def]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
  rw [matBarPiOneSubFull, matBarPiFull, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    matUpsilon_mul_conjTranspose]

/-- `Π̄^{γ⃗}(t)` is Hermitian. -/
theorem matBarPiFull_isHermitian (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    (M.matBarPiFull t).IsHermitian := by
  rw [Matrix.IsHermitian, matBarPiFull, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  refine Matrix.ext fun p q ↦ ?_
  by_cases h : p = q
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

/-- `Π̄^{(1-γ⃗)}(t)` is Hermitian. -/
theorem matBarPiOneSubFull_isHermitian (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    (M.matBarPiOneSubFull t).IsHermitian := by
  rw [matBarPiOneSubFull_eq_one_sub, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, M.matBarPiFull_isHermitian t]

/-- Reduced expected dropout matrix `Π̄_k^{γ⃗}(t) = Υ_k diag(p(t)) Υᴴ = Δ_k Π̄^{γ⃗}(t)`. -/
noncomputable def matBarPiK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilonK k hk R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ)) *
    (matUpsilon R ι)ᴴ

/-- `Π̄_k^{γ⃗}(t) = Δ_k * Π̄^{γ⃗}(t)`. -/
theorem matBarPiK_eq_matDeltaK_mul (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    M.matBarPiK k hk t = matDeltaK k hk R ι * M.matBarPiFull t := by
  rw [matBarPiK, matBarPiFull, matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Stacked `𝕋_1` expected dropout matrix `Π_1(t) = diag(Π_1^{(1)}(t), …, Π_1^{(R)}(t))`. -/
noncomputable def matPiK1 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 1 × ι) (R × Fin 1 × ι) Tessarine :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then matPi1 (fun j ↦ (M.prob p.1 t 0 j : ℝ)) p.2 q.2 else 0

/-- Stacked `𝕋_2` expected dropout matrix `Π_2(t) = diag(Π_2^{(1)}(t), …, Π_2^{(R)}(t))`
with `Π_a = diag(p_r + p_η)` and `Π_b = diag(p_r - p_η)`. -/
noncomputable def matPiK2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 2 × ι) (R × Fin 2 × ι) Tessarine :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      matPi2 (fun j ↦ (M.prob p.1 t 0 j : ℝ)) (fun j ↦ (M.prob p.1 t 1 j : ℝ)) p.2 q.2
    else 0

/-- `matPiK1` is Hermitian. -/
theorem matPiK1_isHermitian (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    (M.matPiK1 t).IsHermitian := by
  refine Matrix.ext fun ⟨r₁, a₁, i₁⟩ ⟨r₂, a₂, i₂⟩ ↦ ?_
  simp only [Matrix.conjTranspose_apply, matPiK1, Matrix.of_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte]
    have h := congrArg (fun A ↦ A (a₁, i₁) (a₂, i₂))
      (matPi1_isHermitian (fun j ↦ (M.prob r₁ t 0 j : ℝ)))
    simpa [Matrix.conjTranspose_apply] using h
  · simp [hr, Ne.symm hr]

/-- `matPiK2` is Hermitian. -/
theorem matPiK2_isHermitian (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    (M.matPiK2 t).IsHermitian := by
  refine Matrix.ext fun ⟨r₁, a₁, i₁⟩ ⟨r₂, a₂, i₂⟩ ↦ ?_
  simp only [Matrix.conjTranspose_apply, matPiK2, Matrix.of_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte]
    have h := congrArg (fun A ↦ A (a₁, i₁) (a₂, i₂))
      (matPi2_isHermitian (fun j ↦ (M.prob r₁ t 0 j : ℝ)) (fun j ↦ (M.prob r₁ t 1 j : ℝ)))
    simpa [Matrix.conjTranspose_apply] using h
  · simp [hr, Ne.symm hr]

/-- Under the `𝕋_1` Bernoulli probability equality `p_{j,ν}^{(r)}(t) = p_{j,r}^{(r)}(t)`,
`Π̄_1^{γ⃗}(t) = Π_1(t) * Δ_1`. -/
theorem matBarPiK_one_eq (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (hp : ∀ r μ j, M.prob r t μ j = M.prob r t 0 j) :
    M.matBarPiK 1 (by decide) t = M.matPiK1 t * matDeltaK 1 (by decide) R ι := by
  refine Matrix.ext fun ⟨r₁, a₁, i₁⟩ ⟨r₂, b₂, j₂⟩ ↦ ?_
  rw [matBarPiK, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
  · by_cases hr : r₁ = r₂
    · subst hr
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilonK_apply,
        matUpsilon_apply, matDeltaK_apply, ↓reduceIte, one_mul, matPiK1, Matrix.of_apply]
      have hsub := congrArg (fun A ↦ A (a₁, i₁) (b₂, j₂))
        (matTk_one_diagonal_matT_conjTranspose_eq
          (fun q : Fin 4 × ι ↦ (M.prob r₁ t q.1 q.2 : ℝ))
          (fun μ j ↦ congrArg Subtype.val (hp r₁ μ j)))
      rw [Matrix.mul_apply, Matrix.mul_apply] at hsub
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hsub
      exact hsub
    · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilonK_apply,
        matUpsilon_apply, matDeltaK_apply, hr, Ne.symm hr, ↓reduceIte, zero_mul, star_zero,
        mul_zero, Finset.sum_const_zero]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [matPiK1, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r₁))
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.mul_diagonal, matUpsilonK_apply, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r₁))

/-- Under the `𝕋_2` Bernoulli probability pairing `p_{j,η'}^{(r)}(t) = p_{j,r}^{(r)}(t)`
and `p_{j,η''}^{(r)}(t) = p_{j,η}^{(r)}(t)`, `Π̄_2^{γ⃗}(t) = Π_2(t) * Δ_2`. -/
theorem matBarPiK_two_eq (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    (hp02 : ∀ r j, M.prob r t 2 j = M.prob r t 0 j)
    (hp13 : ∀ r j, M.prob r t 3 j = M.prob r t 1 j) :
    M.matBarPiK 2 (by decide) t = M.matPiK2 t * matDeltaK 2 (by decide) R ι := by
  refine Matrix.ext fun ⟨r₁, a₁, i₁⟩ ⟨r₂, b₂, j₂⟩ ↦ ?_
  rw [matBarPiK, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
  · by_cases hr : r₁ = r₂
    · subst hr
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilonK_apply,
        matUpsilon_apply, matDeltaK_apply, ↓reduceIte, one_mul, matPiK2, Matrix.of_apply]
      have hsub := congrArg (fun A ↦ A (a₁, i₁) (b₂, j₂))
        (matTk_two_diagonal_matT_conjTranspose_eq
          (fun q : Fin 4 × ι ↦ (M.prob r₁ t q.1 q.2 : ℝ))
          (fun j ↦ congrArg Subtype.val (hp02 r₁ j))
          (fun j ↦ congrArg Subtype.val (hp13 r₁ j)))
      rw [Matrix.mul_apply, Matrix.mul_apply] at hsub
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hsub
      exact hsub
    · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilonK_apply,
        matUpsilon_apply, matDeltaK_apply, hr, Ne.symm hr, ↓reduceIte, zero_mul, star_zero,
        mul_zero, Finset.sum_const_zero]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [matPiK2, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r₁))
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.mul_diagonal, matUpsilonK_apply, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r₁))

/-- Reduced-dimension state vector `x_k(t) = [I_{kn}, 0] x̄(t)`. -/
noncomputable def stateK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Ω → Fin k × ι → Tessarine :=
  fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state t ω)

/-- Reduced-dimension state noise `u_k(t) = [I_{kn}, 0] ū(t)`. -/
noncomputable def noiseUK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Ω → Fin k × ι → Tessarine :=
  fun ω ↦ projBlock k hk ι *ᵥ augVec (M.u t ω)

/-- Reduced-dimension stacked sensor noise `v_k(t) = Δ_k v⃗(t)`. -/
noncomputable def noiseVK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Ω → R × Fin k × ι → Tessarine :=
  fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV t ω

/-- Reduced-dimension transition matrix `Φ_k(t) = [I_{kn}, 0] Φ̄(t) [I_{kn}, 0]ᵀ`. -/
noncomputable def matPhiK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  projBlock k hk ι * barPhi (M.F t) * (projBlock k hk ι)ᵀ

/-- Entrywise formula for `matPhiK`. -/
@[simp]
lemma matPhiK_apply (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (a b : Fin k) (i j : ι) :
    M.matPhiK k hk t (a, i) (b, j) =
      barPhi (M.F t) (Fin.castLE hk a, i) (Fin.castLE hk b, j) := by
  rw [matPhiK, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.castLE hk b)]
  · rw [Finset.sum_eq_single j]
    · simp only [Matrix.transpose_apply, projBlock_apply, and_self, ↓reduceIte, mul_one,
        Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (Fin.castLE hk a)]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro c _ hca
        refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [Ne.symm hca]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · intro l _ hlj; simp [Matrix.transpose_apply, projBlock_apply, Ne.symm hlj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro c _ hc
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Matrix.transpose_apply, projBlock_apply, Ne.symm hc]
  · intro hb; exact False.elim (hb (Finset.mem_univ _))

/-- Reduced-dimension state noise covariance `Q_k(t) = Γ_{u_k}(t, t)`. -/
noncomputable def matQK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  pseudoCorr P (M.noiseUK k hk t) (M.noiseUK k hk t)

/-- Reduced-dimension stacked measurement noise covariance `R_k(t) = Γ_{v_k}(t, t)`. -/
noncomputable def matRK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine :=
  pseudoCorr P (M.noiseVK k hk t) (M.noiseVK k hk t)

/-- Reduced-dimension cross-noise covariance `S_k(t) = Γ_{u_k v_k}(t, t)`. -/
noncomputable def matSK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  pseudoCorr P (M.noiseUK k hk t) (M.noiseVK k hk t)

/-- Reduced-dimension state recursion under `𝕋_k`-block-diagonal `Φ̄(t)`:
`x_k(t + 1) = Φ_k(t) x_k(t) + u_k(t)`. -/
theorem stateK_succ_of_blockDiag (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ)
    (hPhi : ∀ (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      barPhi (M.F t) (Fin.castLE hk a, i) (b, j) = 0) (ω : Ω) :
    M.stateK k hk (t + 1) ω = M.matPhiK k hk t *ᵥ M.stateK k hk t ω + M.noiseUK k hk t ω := by
  have hmul : projBlock k hk ι * barPhi (M.F t) =
      M.matPhiK k hk t * projBlock k hk ι := by
    refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
    have hL : (projBlock k hk ι * barPhi (M.F t)) (a, i) (b, j) =
        barPhi (M.F t) (Fin.castLE hk a, i) (b, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.castLE hk a)]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro c _ hca
        refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [Ne.symm hca]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    have hR : (M.matPhiK k hk t * projBlock k hk ι) (a, i) (b, j) =
        if h : b.val < k then
          barPhi (M.F t) (Fin.castLE hk a, i) (Fin.castLE hk ⟨b.val, h⟩, j)
        else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hb : b.val < k
      · simp only [hb, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨b.val, hb⟩ : Fin k)]
        · rw [Finset.sum_eq_single j]
          · simp only [matPhiK_apply, projBlock_apply, Fin.castLE_mk, Fin.eta, and_self,
              ↓reduceIte, mul_one]
          · intro l _ hlj; simp [projBlock_apply, hlj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro c _ hc
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : Fin.castLE hk c ≠ b := by
            intro h; apply hc; exact Fin.ext (by simpa using congrArg Fin.val h)
          simp [projBlock_apply, hne]
        · intro hc; exact False.elim (hc (Finset.mem_univ _))
      · simp only [hb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : Fin.castLE hk c ≠ b := fun h ↦ hb (h ▸ c.isLt)
        simp [projBlock_apply, hne]
    rw [hL, hR]
    by_cases hb : b.val < k
    · simp [hb]
    · simp [hb, hPhi a b i j (Nat.le_of_not_lt hb)]
  simp only [stateK, noiseUK, augVec_state_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmul]

end ExpectedDropoutAndReducedMatrices

end TessarinePacketDropoutModel

end Papers.arxiv_2410_14378
