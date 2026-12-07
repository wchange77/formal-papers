module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.NearOptimality
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witness for Near-Optimality

This module constructs an explicit continuous-feature binary-label model with conditional violation
probability $\mathbb{P}(Y = \mathrm{true} \mid X = x) = \mathrm{proj}_{[0, 1]}(x)$ and proves
that all hypotheses of `Papers.«arxiv-2605.06479».near_optimality_exactSafe` (`thm:near-opt`)
and `Papers.«arxiv-2605.06479».near_optimality_exactSafe_short_explicit` (`thm:near-opt-short`)
hold jointly on this genuine domain object.

## Axiom disclosure

- `Papers.«arxiv-2605.06479».bernoulliProjKernel` and its measurability/Markov-kernel lemmas
  depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Papers.«arxiv-2605.06479».nonvacuity_nearOptimality` inherits Massart's (1990) tight
  Birnbaum–Tingey pillar `ProbabilityTheory.massart_birnbaumTingeyExact_le_exp` from
  `near_optimality_exactSafe` and `near_optimality_exactSafe_short_explicit` (in addition to
  standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2605.06479».bernoulliProjKernel`: Markov kernel $x \mapsto
  \mathrm{Bernoulli}(\mathrm{proj}_{[0, 1]}(x))$ on $\mathrm{Bool}$.
- `Papers.«arxiv-2605.06479».nonvacuity_nearOptimality`: joint instantiation of
  `near_optimality_exactSafe` and `near_optimality_exactSafe_short_explicit` with exact oracle
  risk curve $R^*(\tau) = \tau^2 / 2$ on $[0, 1]$, interior crossing $\tau^* = 1/2$, margin
  constant $C_R = 3/8$, Lipschitz constant $L_J = 1$, and exact score error
  $\varepsilon_\Delta = 0$.
-/

public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

section KernelConstruction

private theorem measurable_projIccUnit :
    Measurable (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) := by
  have heq : (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) =
      fun x : ℝ ↦ max 0 (min 1 x) :=
    funext fun x ↦ Set.coe_projIcc 0 1 zero_le_one x
  rw [heq]
  exact measurable_const.max (measurable_const.min measurable_id)

/-- Markov kernel mapping $x \in \mathbb{R}$ to $\mathrm{Bernoulli}(\mathrm{proj}_{[0,1]}(x))$
on `Bool`. -/
@[expose] def bernoulliProjKernel : Kernel ℝ Bool where
  toFun x :=
    (ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) • Measure.dirac true +
      (ENNReal.ofReal (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hfun : (fun x : ℝ ↦
        ((ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) • Measure.dirac true +
          (ENNReal.ofReal (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))) •
            Measure.dirac false) s) =
        fun x : ℝ ↦ ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) *
            Measure.dirac true s +
          ENNReal.ofReal (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) *
            Measure.dirac false s := by
      ext x
      simp [smul_eq_mul]
    rw [hfun]
    have hm1 : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) :=
      ENNReal.measurable_ofReal.comp measurable_projIccUnit
    have hm2 : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_projIccUnit)
    exact (hm1.mul measurable_const).add (hm2.mul measurable_const)

theorem bernoulliProjKernel_apply (x : ℝ) :
    bernoulliProjKernel x =
      (ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) • Measure.dirac true +
        (ENNReal.ofReal (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))) • Measure.dirac false :=
  rfl

instance instIsMarkovKernelBernoulliProjKernel : IsMarkovKernel bernoulliProjKernel where
  isProbabilityMeasure x := ⟨by
    rw [bernoulliProjKernel_apply, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    have hmem := (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
    have h0 : 0 ≤ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := hmem.1
    have h1 : 0 ≤ 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := sub_nonneg.mpr hmem.2
    rw [← ENNReal.ofReal_add h0 h1, add_sub_cancel, ENNReal.ofReal_one]⟩

@[simp]
theorem bernoulliProjKernel_real_singleton_true (x : ℝ) :
    (bernoulliProjKernel x).real {true} = (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
  rw [Measure.real_def, bernoulliProjKernel_apply, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply' true (measurableSet_singleton true),
    Measure.dirac_apply' false (measurableSet_singleton true)]
  simp only [Set.indicator, Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
    Pi.one_apply, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one x).2.1

end KernelConstruction

section Witness

/-- Concrete intended-domain non-vacuity witness jointly satisfying all hypotheses of
`near_optimality_exactSafe` (`thm:near-opt`) and `near_optimality_exactSafe_short_explicit`
(`thm:near-opt-short`): $X \sim \mathrm{Unif}(0, 1)$, conditional label $Y \mid X = x \sim
\mathrm{Bernoulli}(\mathrm{proj}_{[0, 1]}(x))$, always-fallback baseline $\pi_0 \equiv 0$,
exact-safe fallback $\pi_{\mathrm{safe}} \equiv 1$, loss $\ell(a, y) = \mathbf{1}\{a = 0 \wedge
y = \mathrm{true}\}$, exact oracle risk curve $R^*(\tau) = \tau^2 / 2$ on $[0, 1]$, interior
crossing $\tau^* = 1/2$ at $\varepsilon = 1/8$, optimal value $J^* = 1/2$, margin constant
$C_R = 3/8$, Lipschitz constant $L_J = 1$, and zero score error $\varepsilon_\Delta = 0$. -/
theorem nonvacuity_nearOptimality :
    let μ₀ : Measure (ℝ × Bool) :=
      (TauCeti.Probability.uniformMeasure 0 1) ⊗ₘ bernoulliProjKernel
    let P : Measure (ℕ → ℝ × Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
    let X : ℕ → (ℕ → ℝ × Bool) → ℝ := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → ℝ × Bool) → Bool := fun i ω ↦ (ω i).2
    let π₀ : ℝ → Fin 2 := fun _ ↦ 0
    let πSafe : ℝ → Fin 2 := fun _ ↦ 1
    let ΔHat : ℝ → ℝ := fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    let ℓ : Fin 2 → Bool → ℝ := fun a y ↦ if a = 0 ∧ y = true then 1 else 0
    let c : ℝ := 1
    let ε : ℝ := 1 / 8
    let τStar : ℝ := 1 / 2
    let C_R : ℝ := 3 / 8
    let ρ : ℝ := 1 / 4
    let L_J : ℝ := 1
    let Δ := oracleScore P (X 0) (Y 0) ℓ c π₀
    let epsDelta := thresholdApproxError P (X 0) ΔHat Δ
    let JStar := populationOptimalValue P (X 0) (Y 0) ℓ c ε π₀
    let pHat : (n : ℕ) → (ℕ → ℝ × Bool) → ℝ := fun n ω ↦
      empBaseRate π₀ ℓ c (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
    let τHat : (n : ℕ) → (ℕ → ℝ × Bool) → ExtThreshold := fun n ω ↦
      selectThreshold π₀ πSafe ΔHat ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε
    IsProbabilityMeasure P ∧
      IsExactSafe πSafe ℓ c ∧
      (Δ =ᵐ[P.map (X 0)] ΔHat) ∧
      epsDelta = 0 ∧
      oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τStar = ε ∧
      JStar = 1 / 2 ∧
      (∀ {n : ℕ}, 0 < n → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        1 - δ ≤ P.real {ω | nearOptNuN n C_R (pHat n ω) δ epsDelta ≤ ρ →
          posPart (JStar -
            agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat n ω))) ≤
            nearOptEtaN n L_J C_R (pHat n ω) δ epsDelta ∧
          posPart (JStar -
            agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat n ω))) ≤
            constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
              constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta}) ∧
      (∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in Filter.atTop,
        1 - δ ≤ P.real {ω | posPart (JStar -
          agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat n ω))) ≤
            constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
              constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta}) := by
  intro μ₀ P X Y π₀ πSafe ΔHat ℓ c ε τStar C_R ρ L_J Δ epsDelta JStar pHat τHat
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hπ₀ : Measurable π₀ := measurable_const
  have hπSafe : Measurable πSafe := measurable_const
  have hΔHat : Measurable ΔHat := measurable_projIccUnit
  have hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
  have hℓ : ∀ a : Fin 2, Measurable (ℓ a) := fun _ ↦ Measurable.of_discrete
  have hsafe : IsExactSafe πSafe ℓ c := by
    intro x y
    simp [πSafe, ℓ, c]
  have hprob_P : IsProbabilityMeasure P := ⟨by
    have hmap : P.map (fun ω : ℕ → ℝ × Bool ↦ ω 0) = μ₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0
    rw [← Set.preimage_univ (f := fun ω : ℕ → ℝ × Bool ↦ ω 0),
      ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, hmap, measure_univ]⟩
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)
  have hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)) :=
    fun i ↦ by
      have heq : ∀ j, (fun ω : ℕ → ℝ × Bool ↦ (X j ω, Y j ω)) = fun ω ↦ ω j := fun _ ↦ rfl
      rw [heq i, heq 0, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) i,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0]
  have hmap_XY : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = μ₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0
  have hmap_X0 : P.map (X 0) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show X 0 = Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω)) from rfl,
      ← Measure.map_map measurable_fst ((hX 0).prodMk (hY 0)), hmap_XY]
    exact Measure.fst_compProd (TauCeti.Probability.uniformMeasure 0 1) bernoulliProjKernel
  have hcompProd : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = P.map (X 0) ⊗ₘ bernoulliProjKernel := by
    rw [hmap_XY, hmap_X0]
  have hcond : condDistrib (Y 0) (X 0) P =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      bernoulliProjKernel := by
    have h := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (hX 0) (hY 0) hcompProd
    rwa [hmap_X0] at h
  have hΔ_eq : Δ =ᵐ[P.map (X 0)] ΔHat := by
    rw [hmap_X0]
    filter_upwards [hcond] with x hx
    dsimp only [Δ]
    rw [oracleScore_eq_baselineRisk_of_isExactSafe P (X 0) (Y 0) ℓ c π₀ πSafe hsafe x,
      baselineRisk_def, condViolationRisk_def, hx]
    have hset : {y : Bool | c ≤ ℓ (π₀ x) y} = {true} := by
      ext y
      cases y <;> simp [c, ℓ, π₀]
    rw [hset, bernoulliProjKernel_real_singleton_true]
  have hΔ_meas : Measurable Δ := measurable_oracleScore P (X 0) (Y 0) ℓ hℓ c π₀ hπ₀
  have hae_unif : ΔHat =ᵐ[TauCeti.Probability.uniformMeasure 0 1] id := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    dsimp only [ΔHat, id_eq]
    rw [Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1.le]
  have hae_Δ_id : Δ =ᵐ[TauCeti.Probability.uniformMeasure 0 1] id := by
    have h1 := hΔ_eq
    rw [hmap_X0] at h1
    exact h1.trans hae_unif
  have hmap_Δ : P.map (fun ω ↦ Δ (X 0 ω)) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show (fun ω ↦ Δ (X 0 ω)) = Δ ∘ X 0 from rfl, ← Measure.map_map hΔ_meas (hX 0),
      hmap_X0, Measure.map_congr hae_Δ_id, Measure.map_id]
  have hepsDelta : epsDelta = 0 := by
    have hae_omega : ∀ᵐ ω ∂P, Δ (X 0 ω) = ΔHat (X 0 ω) :=
      ae_of_ae_map (hX 0).aemeasurable hΔ_eq
    have hae_zero : ∀ᵐ ω ∂P, |ΔHat (X 0 ω) - Δ (X 0 ω)| ≤ (0 : ℝ) := by
      filter_upwards [hae_omega] with ω hω
      rw [hω, sub_self, abs_zero]
    have hdens : P.map (fun ω ↦ Δ (X 0 ω)) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by
      rw [hmap_Δ]
      intro s
      rw [TauCeti.Probability.uniformMeasure_apply, smul_apply, smul_eq_mul, ENNReal.coe_one,
        one_mul, show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, inv_one, one_mul]
      exact measure_mono Set.inter_subset_left
    have hle := thresholdApproxError_le_of_bddDensity P (X 0) ΔHat Δ
      (hΔ_meas.comp (hX 0)).aemeasurable le_rfl hae_zero hdens
    rw [NNReal.coe_one, mul_zero] at hle
    exact le_antisymm hle (thresholdApproxError_nonneg P (X 0) ΔHat Δ)
  have horacle_curve_eq : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
      oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ = τ ^ 2 / 2 := by
    intro τ hτ
    rw [oracleRiskCurve_eq_setIntegral_oracleScore P (hX 0) (hY 0) ℓ hℓ c hπ₀ πSafe hsafe τ,
      hmap_X0]
    have hset_ae : ({x | Δ x < τ} : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        Set.Iio τ := by
      filter_upwards [hae_Δ_id] with x hx
      simp [hx]
    rw [setIntegral_congr_set hset_ae]
    have hfun_eq : (∫ x in Set.Iio τ, Δ x ∂(TauCeti.Probability.uniformMeasure 0 1)) =
        ∫ x in Set.Iio τ, x ∂(TauCeti.Probability.uniformMeasure 0 1) :=
      setIntegral_congr_ae measurableSet_Iio (hae_Δ_id.mono fun x hx _ ↦ hx)
    rw [hfun_eq, TauCeti.Probability.uniformMeasure_eq_smul,
      show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio τ ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo 0 τ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨hx1, h0, _⟩ ↦ ⟨h0, hx1⟩, fun ⟨h0, hx1⟩ ↦ ⟨hx1, h0, hx1.le.trans hτ.2⟩⟩
    rw [hinter, setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      ← intervalIntegral.integral_of_le hτ.1, integral_id]
    ring
  have hreal_Iio : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
      P.real {ω | Δ (X 0 ω) < τ} = τ := by
    intro τ hτ
    have hpre : {ω | Δ (X 0 ω) < τ} = (fun ω ↦ Δ (X 0 ω)) ⁻¹' Set.Iio τ := rfl
    have hΔX : Measurable (fun ω ↦ Δ (X 0 ω)) := hΔ_meas.comp (hX 0)
    rw [hpre, Measure.real_def, ← Measure.map_apply hΔX measurableSet_Iio,
      hmap_Δ, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hτ.2, sub_zero, sub_zero,
      div_one, ENNReal.toReal_ofReal hτ.1]
  have hτStar : τStar ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [τStar]
    constructor <;> norm_num
  have hcross : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τStar = ε := by
    rw [horacle_curve_eq ⟨hτStar.1.le, hτStar.2.le⟩]
    norm_num [τStar, ε]
  have hCR : 0 < C_R := by norm_num [C_R]
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ1 : ρ < min τStar (1 - τStar) := by norm_num [ρ, τStar]
  have hmargin : ∀ τ, |τ - τStar| ≤ ρ →
      C_R * |τ - τStar| ≤
        |oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ -
          oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τStar| := by
    intro τ hτ
    rw [abs_sub_le_iff] at hτ
    dsimp only [τStar, ρ] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [horacle_curve_eq hτ_mem, hcross]
    have hfact : τ ^ 2 / 2 - ε = ((τ + τStar) / 2) * (τ - τStar) := by
      dsimp only [τStar, ε]
      ring
    have hsum_pos : 0 ≤ (τ + τStar) / 2 := by
      dsimp only [τStar]
      linarith [hτ.1]
    have hsum_ge : C_R ≤ (τ + τStar) / 2 := by
      dsimp only [τStar, C_R]
      linarith [hτ.1]
    rw [hfact, abs_mul, abs_of_nonneg hsum_pos]
    exact mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
  have hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | Δ (X 0 ω) < τ} - P.real {ω | Δ (X 0 ω) < τStar}| ≤ L_J * |τ - τStar| := by
    intro τ hτ
    rw [abs_sub_le_iff] at hτ
    dsimp only [τStar, ρ] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hreal_Iio hτ_mem, hreal_Iio ⟨hτStar.1.le, hτStar.2.le⟩]
    dsimp only [L_J]
    linarith
  have hJStar : JStar = 1 / 2 := by
    rw [show JStar = P.real {ω | Δ (X 0 ω) < τStar} from
        populationOptimalValue_eq_of_exactSafe_crossing P (hX 0) (hY 0) ℓ hℓ c ε hπ₀ hπSafe hsafe
          hτStar hcross,
      hreal_Iio ⟨hτStar.1.le, hτStar.2.le⟩]
  refine ⟨hprob_P, hsafe, hΔ_eq, hepsDelta, hcross, hJStar, ?_, ?_⟩
  · intro n hn δ hδ0 hδ1
    exact (near_optimality_exactSafe P hn X hX Y hY hindep hident π₀ πSafe hπ₀ hπSafe
      ΔHat hΔHat hΔHat01 ℓ hℓ c ε hsafe hδ0 hδ1 hτStar hcross hCR hρ0 hρ1 hmargin hLip).2
  · intro δ hδ0 hδ1
    exact near_optimality_exactSafe_short_explicit P X hX Y hY hindep hident π₀ πSafe hπ₀ hπSafe
      ΔHat hΔHat hΔHat01 ℓ hℓ c ε hsafe hτStar hcross hCR hρ0 hρ1 hmargin hLip
      (by rw [show thresholdApproxError P (X 0) ΔHat Δ = epsDelta from rfl, hepsDelta]; positivity)
      hδ0 hδ1

end Witness

end

end Papers.arxiv_2605_06479
