module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13613.FieldAction
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Dual $L^{1/(1-\nu)}$ Integrability, Cauchy/Student-$t$ Tails, and Gaussian Droplet Witness

Formalization of Sections 2 and 3 (dual Banach-space coordinates $L^{1/\nu}$ and
$L^{1/(1-\nu)}$, finite-dimensional $\nu = 0$ / linear-expectation Cauchy and Student-$t$
heavy-tail failure, order-$\delta = 1/2$ Hilbert $L^2$ Hellinger reduction, and the concrete
1D Gaussian pre-prior bounded probability droplet witness) from Carlos C. Rodriguez, *Robust
Sequential Tracking via Bounded Information Geometry and Non-Parametric Field Actions*
(`arXiv:2603.13613v1`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13613

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Dual $L^{1/(1-\nu)}$ Banach-Space Coordinates and Deformed Error Bounds -/

section DualBanach

/-- For $\nu \in (0, 1)$, the exponents $1 / \nu$ and $1 / (1 - \nu)$ are Hölder conjugates. -/
theorem holderConjugate_inv_nu {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Real.HolderConjugate (1 / ν) (1 / (1 - ν)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨one_lt_one_div hν.1 hν.2, ?_⟩
  simp only [one_div, inv_inv]
  ring

/-- Any nonnegative $P_0$-integrable function $\pi$ on a finite measure space has
$(1 - \nu)$-power coordinate $\pi^{1 - \nu} \in L^{1/(1-\nu)}(P_0)$ and is $P_0$-integrable. -/
theorem memLp_rpow_one_sub_of_integrable {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsFiniteMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {π : F → ℝ} (hπ : ∀ f, 0 ≤ π f) (hπ_int : Integrable π P₀) :
    MemLp (fun f ↦ π f ^ (1 - ν)) (ENNReal.ofReal (1 / (1 - ν))) P₀ ∧
      Integrable (fun f ↦ π f ^ (1 - ν)) P₀ := by
  have h1ν : 0 < 1 - ν := sub_pos.2 hν.2
  have h1ν_mem : (1 - ν) ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1ν, sub_lt_self 1 hν.1⟩
  set q : ℝ := 1 / (1 - ν)
  have hq_pos : 0 < q := one_div_pos.2 h1ν
  have hpow_meas : AEStronglyMeasurable (fun f ↦ π f ^ (1 - ν)) P₀ :=
    (hπ_int.aemeasurable.pow_const (1 - ν)).aestronglyMeasurable
  have hlint_eq : (∫⁻ f, ‖π f ^ (1 - ν)‖ₑ ^ q ∂P₀) = ∫⁻ f, ‖π f‖ₑ ∂P₀ := by
    refine lintegral_congr_ae (ae_of_all P₀ fun f ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hπ f) (1 - ν)),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hπ f),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hπ f) (1 - ν)) hq_pos.le,
      ← Real.rpow_mul (hπ f), show (1 - ν) * q = (1 : ℝ) by dsimp [q]; field_simp [h1ν.ne'],
      Real.rpow_one]
  have hmemLp : MemLp (fun f ↦ π f ^ (1 - ν)) (ENNReal.ofReal q) P₀ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top hpow_meas, ENNReal.toReal_ofReal hq_pos.le, hlint_eq]
    exact hπ_int.hasFiniteIntegral
  have hpow_int : Integrable (fun f ↦ π f ^ (1 - ν)) P₀ := by
    refine ((hπ_int.const_mul (1 - ν)).add (integrable_const ν)).mono' hpow_meas ?_
    filter_upwards with f
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hπ f) _)]
    have hy := rpow_mul_rpow_le_linear_comb h1ν_mem (hπ f) zero_le_one
    simpa only [Real.one_rpow, mul_one, sub_sub_cancel] using hy
  exact ⟨hmemLp, hpow_int⟩

/-- For $\nu \in (0, 1)$, $\alpha \ge 0$, $Z > 0$, and measurable nonnegative $I_\delta$, the
bounded probability droplet lies in $L^{1/\nu}(P_0)$ on any finite measure space $P_0$. -/
theorem memLp_inv_nu_droplet {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsFiniteMeasure P₀] {ν α Z : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hZ : 0 < Z) {Iδ : F → ℝ} (hIδ_nn : ∀ f, 0 ≤ Iδ f)
    (hIδ_meas : Measurable Iδ) :
    MemLp (dropletDensity ν α Z Iδ) (ENNReal.ofReal (1 / ν)) P₀ := by
  have hfn : dropletDensity ν α Z Iδ = fun f ↦ Z⁻¹ * (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν) :=
    funext (dropletDensity_def ν α Z Iδ)
  have hmeas : AEStronglyMeasurable (dropletDensity ν α Z Iδ) P₀ := by
    rw [hfn]; exact Measurable.aestronglyMeasurable (by fun_prop)
  refine MemLp.of_bound hmeas Z⁻¹ (ae_of_all P₀ fun f ↦ ?_)
  rw [Real.norm_of_nonneg (dropletDensity_nonneg ν α hZ.le Iδ f), dropletDensity_def]
  have hle1 : max 0 (1 - ν * α * Iδ f) ≤ 1 :=
    max_le zero_le_one (by have := mul_nonneg (mul_nonneg hν.1.le hα) (hIδ_nn f); linarith)
  exact mul_le_of_le_one_right (inv_nonneg.2 hZ.le)
    (Real.rpow_le_one (le_max_left _ _) hle1 (one_div_nonneg.2 hν.1.le))

private lemma dropletDensity_rpow_one_sub_mul_sep {F : Type*} {ν α Z : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hZ : 0 ≤ Z) (Iδ : F → ℝ) (f : F) :
    dropletDensity ν α Z Iδ f ^ (1 - ν) * Iδ f =
      (ν * α)⁻¹ * dropletDensity ν α Z Iδ f ^ (1 - ν) -
        (Z ^ ν / (ν * α)) * dropletDensity ν α Z Iδ f := by
  have hν₀ : 0 < ν := hν.1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν.2
  have hna : 0 < ν * α := mul_pos hν₀ hα
  rcases eq_or_lt_of_le hZ with rfl | hZ_pos
  · simp [dropletDensity_def, Real.zero_rpow h1ν.ne']
  · rcases le_or_gt (1 - ν * α * Iδ f) 0 with hd | hd
    · have hp0 : dropletDensity ν α Z Iδ f = 0 := by
        rw [dropletDensity_def, max_eq_left hd, Real.zero_rpow (one_div_ne_zero hν₀.ne'), mul_zero]
      simp [hp0, Real.zero_rpow h1ν.ne']
    · set u : ℝ := 1 - ν * α * Iδ f
      have hu_pos : 0 < u := hd
      have hp_eq : dropletDensity ν α Z Iδ f = Z⁻¹ * u ^ (1 / ν) := by
        rw [dropletDensity_def, max_eq_right hu_pos.le]
      have hp_pow_u : dropletDensity ν α Z Iδ f ^ (1 - ν) * u =
          Z ^ ν * dropletDensity ν α Z Iδ f := by
        rw [hp_eq, Real.mul_rpow (inv_nonneg.2 hZ_pos.le) (Real.rpow_nonneg hu_pos.le _),
          ← Real.rpow_mul hu_pos.le, Real.inv_rpow hZ_pos.le, ← Real.rpow_neg hZ_pos.le]
        calc
          Z ^ (-(1 - ν)) * u ^ ((1 / ν) * (1 - ν)) * u
            = Z ^ (-(1 - ν)) * (u ^ ((1 / ν) * (1 - ν)) * u ^ (1 : ℝ)) := by
                nth_rw 2 [← Real.rpow_one u]; ring
          _ = Z ^ (-(1 - ν)) * u ^ ((1 / ν) * (1 - ν) + 1) := by rw [← Real.rpow_add hu_pos]
          _ = (Z ^ ν * Z⁻¹) * u ^ (1 / ν) := by
                rw [show (1 / ν) * (1 - ν) + 1 = 1 / ν by field_simp [hν₀.ne']; ring,
                  show -(1 - ν) = ν + (-1 : ℝ) by ring, Real.rpow_add hZ_pos, Real.rpow_neg_one]
          _ = Z ^ ν * (Z⁻¹ * u ^ (1 / ν)) := by ring
      have hsep : Iδ f = (1 - u) / (ν * α) := by dsimp [u]; field_simp [hna.ne']; ring
      rw [hsep]
      calc
        dropletDensity ν α Z Iδ f ^ (1 - ν) * ((1 - u) / (ν * α))
          = (ν * α)⁻¹ * (dropletDensity ν α Z Iδ f ^ (1 - ν) -
              dropletDensity ν α Z Iδ f ^ (1 - ν) * u) := by field_simp [hna.ne']
        _ = (ν * α)⁻¹ * (dropletDensity ν α Z Iδ f ^ (1 - ν) -
              Z ^ ν * dropletDensity ν α Z Iδ f) := by rw [hp_pow_u]
        _ = (ν * α)⁻¹ * dropletDensity ν α Z Iδ f ^ (1 - ν) -
              (Z ^ ν / (ν * α)) * dropletDensity ν α Z Iδ f := by field_simp [hna.ne']

/-- Dual $L^{1/(1-\nu)}(P_0)$ integrability of $(\pi^*)^{1-\nu}$, $P_0$-integrability of the
deformed product $(\pi^*)^{1-\nu} I_\delta$, and the deformed error expectation upper bound
$\int (\pi^*)^{1-\nu} I_\delta \, dP_0 \le (\nu \alpha)^{-1} \int (\pi^*)^{1-\nu} \, dP_0$. -/
theorem memLp_rpow_one_sub_droplet {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsFiniteMeasure P₀] {ν α Z : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hZ : 0 < Z) {Iδ : F → ℝ}
    (hπ_int : Integrable (dropletDensity ν α Z Iδ) P₀) :
    MemLp (fun f ↦ dropletDensity ν α Z Iδ f ^ (1 - ν)) (ENNReal.ofReal (1 / (1 - ν))) P₀ ∧
      Integrable (fun f ↦ dropletDensity ν α Z Iδ f ^ (1 - ν) * Iδ f) P₀ ∧
      ∫ f, dropletDensity ν α Z Iδ f ^ (1 - ν) * Iδ f ∂P₀ ≤
        (ν * α)⁻¹ * ∫ f, dropletDensity ν α Z Iδ f ^ (1 - ν) ∂P₀ := by
  set π_star : F → ℝ := dropletDensity ν α Z Iδ
  have hπ_nn : ∀ f, 0 ≤ π_star f := dropletDensity_nonneg ν α hZ.le Iδ
  obtain ⟨hmemLp, hpow_int⟩ := memLp_rpow_one_sub_of_integrable hν hπ_nn hπ_int
  have hrew : (fun f ↦ π_star f ^ (1 - ν) * Iδ f) =
      fun f ↦ (ν * α)⁻¹ * π_star f ^ (1 - ν) - (Z ^ ν / (ν * α)) * π_star f := by
    ext f; exact dropletDensity_rpow_one_sub_mul_sep hν hα hZ.le Iδ f
  have hprod_int : Integrable (fun f ↦ π_star f ^ (1 - ν) * Iδ f) P₀ := by
    rw [hrew]; exact (hpow_int.const_mul (ν * α)⁻¹).sub (hπ_int.const_mul (Z ^ ν / (ν * α)))
  have hle : ∫ f, π_star f ^ (1 - ν) * Iδ f ∂P₀ ≤
      (ν * α)⁻¹ * ∫ f, π_star f ^ (1 - ν) ∂P₀ := by
    rw [hrew, integral_sub (hpow_int.const_mul (ν * α)⁻¹) (hπ_int.const_mul (Z ^ ν / (ν * α))),
      integral_const_mul, integral_const_mul]
    have hnonneg : 0 ≤ (Z ^ ν / (ν * α)) * ∫ f, π_star f ∂P₀ :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hZ.le _) (mul_pos hν.1 hα).le)
        (integral_nonneg hπ_nn)
    linarith
  exact ⟨hmemLp, hprod_int, hle⟩

end DualBanach

/-! ### Cauchy / Student-$t$ Heavy-Tail Failure and Linear-Expectation Lagrangian -/

section CauchyAndLinearExp

/-- The standard 1D Cauchy density coincides pointwise with the Student-$t$ density with one
degree of freedom. -/
theorem cauchyPDFReal_zero_one_eq_studentTPDFReal_one (x : ℝ) :
    ProbabilityTheory.cauchyPDFReal 0 1 x = TauCeti.Probability.studentTPDFReal 1 x :=
  (TauCeti.Probability.studentTPDFReal_one x).symm

/-- The standard 1D Cauchy measure coincides with the Student-$t$ measure with one degree of
freedom. -/
theorem cauchyMeasure_zero_one_eq_studentTMeasure_one :
    ProbabilityTheory.cauchyMeasure 0 1 = TauCeti.Probability.studentTMeasure 1 :=
  TauCeti.Probability.studentTMeasure_one.symm

/-- Divergence of the second moment for any nondegenerate 1D Cauchy density with respect to
Lebesgue measure on $\mathbb{R}$. -/
theorem not_integrable_sq_mul_cauchyPDFReal (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.cauchyPDFReal x₀ γ x) volume := by
  intro hint
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  set a : ℝ := max 1 (|x₀| + γ)
  set c : ℝ := Real.pi⁻¹ * γ / 5
  have hc_pos : 0 < c := by positivity
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioi a) volume := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 1 < x := (le_max_left 1 (|x₀| + (γ : ℝ))).trans_lt hx
    have hxa : |x₀| + (γ : ℝ) < x := (le_max_right 1 (|x₀| + (γ : ℝ))).trans_lt hx
    have hx_pos : 0 < x := zero_lt_one.trans h1x
    have hsub_abs : |x - x₀| ≤ 2 * x := by
      have htri := abs_sub x x₀
      rw [abs_of_pos hx_pos] at htri; linarith
    have hsub_sq : (x - x₀) ^ 2 ≤ 4 * x ^ 2 := by
      rw [← sq_abs (x - x₀)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2).trans_eq (by ring)
    have hγ_sq : (γ : ℝ) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ hγ_pos.le (by linarith [abs_nonneg x₀]) 2
    have hdenom_pos : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
    have hdenom_le : (x - x₀) ^ 2 + (γ : ℝ) ^ 2 ≤ 5 * x ^ 2 := by linarith
    rw [Real.norm_of_nonneg hc_pos.le, ProbabilityTheory.cauchyPDFReal_def]
    calc
      c = x ^ 2 * (Real.pi⁻¹ * γ * (5 * x ^ 2)⁻¹) := by dsimp [c]; field_simp [hx_pos.ne']
      _ ≤ x ^ 2 * (Real.pi⁻¹ * γ * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)⁻¹) := by gcongr
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hlt
  · exact hc_pos.ne' (eNorm_eq_zero.1 h0)
  · simp [Real.volume_Ioi] at hlt

/-- Divergence of the second moment for the Student-$t$ density with one degree of freedom. -/
theorem not_integrable_sq_mul_studentTPDFReal_one :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2 * TauCeti.Probability.studentTPDFReal 1 x) volume := by
  simpa only [← cauchyPDFReal_zero_one_eq_studentTPDFReal_one] using
    not_integrable_sq_mul_cauchyPDFReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)

/-- Divergence of the second moment under any nondegenerate 1D Cauchy probability measure. -/
theorem not_integrable_sq_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.cauchyMeasure x₀ γ) := by
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero x₀ hγ,
    integrable_withDensity_iff (ProbabilityTheory.measurable_cauchyPDF x₀ γ)
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  intro hint
  apply not_integrable_sq_mul_cauchyPDFReal x₀ hγ
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.cauchyPDF_def, ENNReal.toReal_ofReal
    (ProbabilityTheory.cauchyPDF_pos x₀ hγ x).le, mul_comm]

/-- First variation of the linear-expectation deformed entropy Lagrangian at $p > 0$. -/
theorem hasDerivAt_linearExpLagrangian (ν α lam d : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ (x ^ (1 - ν) - x) / ν - α * x * d - lam * x)
      (((1 - ν) / ν) * p ^ (-ν) - 1 / ν - α * d - lam) p := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - ν)) ((1 - ν) * p ^ (-ν)) p := by
    have h := Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := 1 - ν)
    rwa [show (1 - ν) - 1 = -ν by ring] at h
  have hid := hasDerivAt_id p
  have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ (1 - ν) - x) / ν) (((1 - ν) * p ^ (-ν) - 1) / ν) p :=
    (hpow.sub hid).div_const ν
  have h2 : HasDerivAt (fun x : ℝ ↦ α * x * d) (α * 1 * d) p := (hid.const_mul α).mul_const d
  have h3 : HasDerivAt (fun x : ℝ ↦ lam * x) (lam * 1) p := hid.const_mul lam
  convert (h1.sub h2).sub h3 using 1; ring

/-- Strict positivity everywhere on $d \ge 0$ of the linear-expectation stationary density,
demonstrating the absence of finite support truncation. -/
theorem linearExpLagrangian_pos {ν α lam d : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hd : 0 ≤ d) (hlam : 0 < 1 + ν * lam) :
    0 < ((1 - ν) / (1 + ν * lam + ν * α * d)) ^ (1 / ν) := by
  have hden : 0 < 1 + ν * lam + ν * α * d := by
    have hna : 0 ≤ ν * α * d := mul_nonneg (mul_nonneg hν.1.le hα) hd
    linarith
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.2 hν.2) hden) _

/-- Exact algebraic inversion of the linear-expectation Euler–Lagrange equation for $p > 0$,
yielding the heavy-tailed Lorentzian / power-law profile without compact support truncation. -/
theorem linearExpLagrangian_eq_zero_iff {ν α lam d p : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hd : 0 ≤ d) (hp : 0 < p) (hlam : 0 < 1 + ν * lam) :
    ((1 - ν) / ν) * p ^ (-ν) - 1 / ν - α * d - lam = 0 ↔
      p = ((1 - ν) / (1 + ν * lam + ν * α * d)) ^ (1 / ν) := by
  have hν₀ : 0 < ν := hν.1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν.2
  have hden : 0 < 1 + ν * lam + ν * α * d := by
    have hna : 0 ≤ ν * α * d := mul_nonneg (mul_nonneg hν₀.le hα) hd
    linarith
  set rhs : ℝ := ((1 - ν) / (1 + ν * lam + ν * α * d)) ^ (1 / ν)
  have hrhs_pos : 0 < rhs := linearExpLagrangian_pos hν hα hd hlam
  have hrhs_pow : rhs ^ (-ν) = (1 + ν * lam + ν * α * d) / (1 - ν) := by
    dsimp [rhs]
    rw [← Real.rpow_mul (div_pos h1ν hden).le,
      show (1 / ν) * (-ν) = (-1 : ℝ) by field_simp [hν₀.ne'],
      Real.rpow_neg_one, inv_div]
  have hrew : ((1 - ν) / ν) * p ^ (-ν) - 1 / ν - α * d - lam =
      ((1 - ν) * (p ^ (-ν) - rhs ^ (-ν))) / ν := by
    rw [hrhs_pow]; field_simp [hν₀.ne', h1ν.ne']; ring
  rw [hrew, div_eq_zero_iff, or_iff_left hν₀.ne', mul_eq_zero, or_iff_right h1ν.ne', sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hpow := congrArg (fun x : ℝ ↦ x ^ (-1 / ν)) h
  rwa [← Real.rpow_mul hp.le, ← Real.rpow_mul hrhs_pos.le,
    show (-ν) * (-1 / ν) = (1 : ℝ) by field_simp [hν₀.ne'], Real.rpow_one, Real.rpow_one] at hpow

end CauchyAndLinearExp

/-! ### Order-$\delta = 1/2$ Hilbert $L^2$ Hellinger Reduction -/

section HilbertHalfReduction

/-- Hilbert $L^2$ reduction at $\delta = 1/2$: for $\mu$-a.e. nonnegative functions
$f, f_0 : \Omega \to \mathbb{R}$, the order-$1/2$ density separation equals twice the squared
$L^2(\mu)$ Hellinger distance $2 \int (\sqrt{f} - \sqrt{f_0})^2 \, d\mu$. -/
theorem deltaDivDensity_half_eq_hellingerL2 {Ω : Type*} [MeasurableSpace Ω]
    {f f₀ : Ω → ℝ} {μ : Measure Ω} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f₀ x) :
    deltaDivDensity (1 / 2) f f₀ μ =
      2 * ∫ x, (Real.sqrt (f x) - Real.sqrt (f₀ x)) ^ 2 ∂μ := by
  rw [deltaDivDensity_def]
  have hcoef : ((1 / 2 : ℝ) * (1 - 1 / 2))⁻¹ = 4 := by norm_num
  rw [hcoef, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf, hf₀] with x hx hx₀
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq1 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx
  have hsq2 : Real.sqrt (f₀ x) ^ 2 = f₀ x := Real.sq_sqrt hx₀
  nlinarith

/-- Measure-level Hilbert $L^2$ Hellinger reduction at $\delta = 1/2$: for probability measures
$P, Q$, $D^{(1/2)}(P \Vert Q) = 2 H^2(P, Q)$. -/
theorem deltaDiv_half_eq_two_mul_hellingerSq_eq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv (1 / 2) P Q = 2 * InformationTheory.hellingerSq P Q :=
  PaperLib.InformationTheory.deltaDiv_half_eq_two_mul_hellingerSq P Q

/-- Dominating-measure $L^2(\mu)$ Hellinger square-root integral representation of
$D^{(1/2)}(P \Vert Q)$ for probability measures $P, Q \ll \mu$. -/
theorem deltaDiv_half_eq_two_mul_integral_sqrt_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P Q μ : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    deltaDiv (1 / 2) P Q =
      2 * ∫ x, (Real.sqrt ((P.rnDeriv μ x).toReal) -
        Real.sqrt ((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ := by
  rw [deltaDiv_half_eq_two_mul_hellingerSq_eq,
    InformationTheory.hellingerSq_eq_integral_of_ac hP hQ]

/-- Total-variation upper bound at $\delta = 1/2$:
$D^{(1/2)}(P \Vert Q) \le 2 d_{\mathrm{TV}}(P, Q)$ for probability measures $P, Q$. -/
theorem deltaDiv_half_le_two_mul_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv (1 / 2) P Q ≤ 2 * tvDist P Q := by
  rw [deltaDiv_half_eq_two_mul_hellingerSq_eq]
  exact mul_le_mul_of_nonneg_left (InformationTheory.hellingerSq_le_tvDist P Q) (by norm_num)

/-- Relative-entropy lower bound at $\delta = 1/2$:
$\mathrm{ENNReal.ofReal}(D^{(1/2)}(P \Vert Q) / 2) \le D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem ofReal_half_mul_deltaDiv_half_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (deltaDiv (1 / 2) P Q / 2) ≤ klDiv P Q := by
  rw [deltaDiv_half_eq_two_mul_hellingerSq_eq,
    show 2 * InformationTheory.hellingerSq P Q / 2 = InformationTheory.hellingerSq P Q by ring]
  exact InformationTheory.ofReal_hellingerSq_le_klDiv (μ := P) (ν := Q)

end HilbertHalfReduction

/-! ### Concrete 1D Gaussian Pre-Prior Droplet Witness -/

section GaussianWitness

/-- Closed-form order-$1/2$ Amari information separation between unit-variance 1D Gaussians
$\mathcal{N}(f, 1)$ and $\mathcal{N}(0, 1)$ with respect to Lebesgue measure:
$D^{(1/2)}(\mathcal{N}(f, 1) \Vert \mathcal{N}(0, 1)) = 4 (1 - \exp(-f^2 / 8))$. -/
theorem deltaDivDensity_gaussianPDFReal_half (f : ℝ) :
    deltaDivDensity (1 / 2) (gaussianPDFReal f 1) (gaussianPDFReal 0 1) volume =
      4 * (1 - Real.exp (-f ^ 2 / 8)) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [deltaDivDensity_eq_one_sub_integral_div h12 (ae_of_all _ (gaussianPDFReal_nonneg f 1))
    (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) (integrable_gaussianPDFReal f 1)
    (integrable_gaussianPDFReal 0 1) (integral_gaussianPDFReal_eq_one f h1ne)
    (integral_gaussianPDFReal_eq_one 0 h1ne)]
  have hinter : (fun x : ℝ ↦ gaussianPDFReal f 1 x ^ (1 / 2 : ℝ) *
      gaussianPDFReal 0 1 x ^ (1 - (1 / 2 : ℝ))) =
      fun x : ℝ ↦ Real.exp (-f ^ 2 / 8) * gaussianPDFReal (f / 2) 1 x := by
    ext x
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (gaussianPDFReal_nonneg f 1 x)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_inv : Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← sq, Real.sqrt_sq (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hexp_eq : Real.exp (-(x - f) ^ 2 / 2) * Real.exp (-x ^ 2 / 2) =
        Real.exp (-f ^ 2 / 4) * Real.exp (-(x - f / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - f) ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-(x - f) ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) by ring,
      Real.sqrt_mul (mul_self_nonneg _), hsqrt_inv, hexp_eq,
      Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half,
      show (-f ^ 2 / 4) / 2 = -f ^ 2 / 8 by ring,
      show -(x - f / 2) ^ 2 / 2 = (-(x - f / 2) ^ 2) / 2 by ring]
    ring
  rw [hinter, integral_const_mul, integral_gaussianPDFReal_eq_one (f / 2) h1ne, mul_one]
  ring

/-- Measure-level order-$1/2$ Amari information separation between unit-variance 1D Gaussian
probability measures $\mathcal{N}(f, 1)$ and $\mathcal{N}(0, 1)$. -/
theorem deltaDiv_gaussianReal_half (f : ℝ) :
    deltaDiv (1 / 2) (gaussianReal f 1) (gaussianReal 0 1) =
      4 * (1 - Real.exp (-f ^ 2 / 8)) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [deltaDiv_eq_deltaDivDensity h12 (gaussianReal_absolutelyContinuous f h1ne)
    (gaussianReal_absolutelyContinuous 0 h1ne)]
  have hcongr : deltaDivDensity (1 / 2)
      (fun x ↦ ((gaussianReal f 1).rnDeriv volume x).toReal)
      (fun x ↦ ((gaussianReal 0 1).rnDeriv volume x).toReal) volume =
      deltaDivDensity (1 / 2) (gaussianPDFReal f 1) (gaussianPDFReal 0 1) volume := by
    rw [deltaDivDensity_def, deltaDivDensity_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_gaussianReal f 1, rnDeriv_gaussianReal 0 1] with x hxf hx0
    rw [hxf, hx0, toReal_gaussianPDF, toReal_gaussianPDF]
  rw [hcongr, deltaDivDensity_gaussianPDFReal_half]

/-- Concrete 1D Gaussian pre-prior bounded droplet witness: on $\mathcal{F} = \mathbb{R}$ with
standard Gaussian pre-prior $P_0 = \mathcal{N}(0, 1)$, separation
$I_\delta(f) = 4 (1 - \exp(-f^2 / 8))$, $\nu = 1/2$, and $\alpha = 1$, there exist normalizing
constants $Z \in (0, 1]$ and $\lambda > -1/\nu$ satisfying
$Z = ((1 + \nu \lambda) / (1 - \nu))^{1/\nu}$ such that the bounded droplet
$\pi = \mathrm{dropletDensity}\,(1/2)\,1\,Z\,I_\delta$ is a normalized $P_0$-density with active
support $\{f \mid |f| < \sqrt{8 \log 2}\}$, strictly positive interior $P_0$-mass and density at
$f = 0$, exact zero density at $f = 3$, and global variational maximality over $P_0$. -/
theorem exists_gaussian_droplet_witness :
    let P₀ : Measure ℝ := gaussianReal 0 1
    let Iδ : ℝ → ℝ := fun f ↦ 4 * (1 - Real.exp (-f ^ 2 / 8))
    ∃ Z lam : ℝ, 0 < Z ∧ Z ≤ 1 ∧ -1 / (1 / 2 : ℝ) < lam ∧
      Z = ((1 + (1 / 2 : ℝ) * lam) / (1 - (1 / 2 : ℝ))) ^ (1 / (1 / 2 : ℝ)) ∧
      (∀ f, 0 ≤ dropletDensity (1 / 2) 1 Z Iδ f) ∧
      ∫ f, dropletDensity (1 / 2) 1 Z Iδ f ∂P₀ = 1 ∧
      {f : ℝ | 0 < dropletDensity (1 / 2) 1 Z Iδ f} =
        {f : ℝ | |f| < Real.sqrt (8 * Real.log 2)} ∧
      0 < P₀ {f : ℝ | |f| < Real.sqrt (8 * Real.log 2)} ∧
      0 < dropletDensity (1 / 2) 1 Z Iδ 0 ∧
      dropletDensity (1 / 2) 1 Z Iδ 3 = 0 ∧
      ∀ π : ℝ → ℝ, (∀ f, 0 ≤ π f) →
        Integrable
          (fun f ↦ (π f ^ (1 - (1 / 2 : ℝ)) - π f) / (1 / 2 : ℝ) -
            1 * π f ^ (1 - (1 / 2 : ℝ)) * Iδ f - lam * π f) P₀ →
        fieldAction (1 / 2) 1 lam Iδ π P₀ ≤
          fieldAction (1 / 2) 1 lam Iδ (dropletDensity (1 / 2) 1 Z Iδ) P₀ := by
  dsimp only
  set P₀ : Measure ℝ := gaussianReal 0 1
  set Iδ : ℝ → ℝ := fun f ↦ 4 * (1 - Real.exp (-f ^ 2 / 8))
  have hν : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hIδ_meas : Measurable Iδ := by dsimp [Iδ]; fun_prop
  have hIδ_nn : ∀ f, 0 ≤ Iδ f := fun f ↦ by
    dsimp [Iδ]
    have hexp : Real.exp (-f ^ 2 / 8) ≤ 1 := Real.exp_le_one_iff.2 (by
      rw [neg_div, neg_nonpos]; exact div_nonneg (sq_nonneg f) (by norm_num))
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsupp_iff : ∀ f : ℝ, Iδ f < 1 / ((1 / 2 : ℝ) * 1) ↔
      |f| < Real.sqrt (8 * Real.log 2) := fun f ↦ by
    have hlt1 : Iδ f < 1 / ((1 / 2 : ℝ) * 1) ↔ 1 / 2 < Real.exp (-f ^ 2 / 8) := by
      dsimp [Iδ]; constructor <;> intro h <;> linarith
    have hlt2 : (1 / 2 : ℝ) < Real.exp (-f ^ 2 / 8) ↔ f ^ 2 < 8 * Real.log 2 := by
      rw [← Real.log_lt_iff_lt_exp (by norm_num), one_div, Real.log_inv]
      constructor <;> intro h <;> linarith
    have hlt3 : f ^ 2 < 8 * Real.log 2 ↔ |f| < Real.sqrt (8 * Real.log 2) := by
      rw [← sq_abs f]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← Real.sqrt_sq (abs_nonneg f)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h
      · have hsq := pow_lt_pow_left₀ h (abs_nonneg f) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
    exact hlt1.trans (hlt2.trans hlt3)
  set S : Set ℝ := {f : ℝ | |f| < Real.sqrt (8 * Real.log 2)}
  have hS_eq : {f : ℝ | Iδ f < 1 / ((1 / 2 : ℝ) * 1)} = S := Set.ext hsupp_iff
  have hS_open : IsOpen S := isOpen_lt continuous_abs continuous_const
  have h0_mem : (0 : ℝ) ∈ S := by simp [S, hlog2_pos]
  have hS_pos : 0 < P₀ S := by
    rw [gaussianReal_apply 0 one_ne_zero S, lintegral_pos_iff_support (measurable_gaussianPDF 0 1),
      Measure.restrict_apply' hS_open.measurableSet, support_gaussianPDF one_ne_zero,
        Set.univ_inter]
    exact hS_open.measure_pos volume ⟨0, h0_mem⟩
  obtain ⟨lam, Z, hlam, hZ_pos, hZ_le, hZ_eq, hint_one, hopt⟩ :=
    exists_lagrange_normalized_droplet hν hα hIδ_meas hIδ_nn (hS_eq ▸ hS_pos)
  refine ⟨Z, lam, hZ_pos, hZ_le, hlam, hZ_eq,
    dropletDensity_nonneg (1 / 2) 1 hZ_pos.le Iδ, hint_one, ?_, hS_pos, ?_, ?_, hopt⟩
  · ext f
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · change 0 < dropletDensity (1 / 2) 1 Z Iδ f at hf
      by_contra hnot
      have hge : 1 / ((1 / 2 : ℝ) * 1) ≤ Iδ f := le_of_not_gt ((hsupp_iff f).not.2 hnot)
      rw [dropletDensity_eq_zero_of_le hν.1 hα Z Iδ hge] at hf
      exact lt_irrefl 0 hf
    · exact dropletDensity_pos_of_lt hν.1 hα hZ_pos Iδ ((hsupp_iff f).2 hf)
  · exact dropletDensity_pos_of_lt hν.1 hα hZ_pos Iδ ((hsupp_iff 0).2 h0_mem)
  · have h3 : 1 / ((1 / 2 : ℝ) * 1) ≤ Iδ 3 := by
      have hexp98 : (2 : ℝ) < Real.exp (9 / 8) := by
        have hlt := Real.add_one_lt_exp (by norm_num : (9 / 8 : ℝ) ≠ 0); linarith
      have hinv : Real.exp (-(3 : ℝ) ^ 2 / 8) < 1 / 2 := by
        rw [show -(3 : ℝ) ^ 2 / 8 = -(9 / 8 : ℝ) by norm_num, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) hexp98
      dsimp [Iδ]; linarith
    exact dropletDensity_eq_zero_of_le hν.1 hα Z Iδ h3

end GaussianWitness

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

section JointWitnesses

/-- Non-degenerate joint-hypothesis witness for `deltaDivDensity_dropletDensity_le` on `Fin 2`
with uniform probability measure $P_0 = \frac{1}{2} \mathrm{count}$, $\nu = 1/2$, $\alpha = 1$,
separation $I_\delta = ![0, 1]$, and competitor $\pi = ![2, 0] \neq_{\text{a.e.}} \pi^*$. -/
theorem exists_deltaDivDensity_dropletDensity_witness :
    let P₀ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    let α : ℝ := 1
    let Iδ : Fin 2 → ℝ := ![0, 1]
    let π : Fin 2 → ℝ := ![2, 0]
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ 0 < α ∧
      (∀ f, 0 ≤ dropletDensity (1 / 2) 1 Z Iδ f) ∧
      ∫ f, dropletDensity (1 / 2) 1 Z Iδ f ∂P₀ = 1 ∧
      (∀ f, 0 ≤ π f) ∧
      ∫ f, π f ∂P₀ = 1 ∧
      ¬ (π =ᵐ[P₀] dropletDensity (1 / 2) 1 Z Iδ) ∧
      deltaDivDensity (1 - 1 / 2) (dropletDensity (1 / 2) 1 Z Iδ) (fun _ ↦ 1) P₀ ≤
        deltaDivDensity (1 - 1 / 2) π (fun _ ↦ 1) P₀ := by
  dsimp only
  set P₀ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  set Iδ : Fin 2 → ℝ := ![0, 1]
  set π : Fin 2 → ℝ := ![2, 0]
  have hP₀_univ : P₀ Set.univ = 1 := by
    rw [smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  have hν : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hIδ_meas : Measurable Iδ := Measurable.of_discrete
  have hIδ_nn : ∀ f, 0 ≤ Iδ f := fun f ↦ by fin_cases f <;> norm_num [Iδ]
  have hP₀_singleton : ∀ f : Fin 2, P₀ {f} = 1 / 2 := fun f ↦ by
    rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  have hpos : 0 < P₀ {f | Iδ f < 1 / ((1 / 2 : ℝ) * 1)} := by
    have h0_mem : (0 : Fin 2) ∈ {f | Iδ f < 1 / ((1 / 2 : ℝ) * 1)} := by simp [Iδ]
    have h0_pos : 0 < P₀ {(0 : Fin 2)} := by rw [hP₀_singleton]; norm_num
    exact h0_pos.trans_le (measure_mono (Set.singleton_subset_iff.2 h0_mem))
  obtain ⟨lam, Z, hlam, hZ_pos, hZ_le, hZ_eq, hstar_one, _⟩ :=
    exists_lagrange_normalized_droplet hν hα hIδ_meas hIδ_nn hpos
  have hπ_nn : ∀ f, 0 ≤ π f := fun f ↦ by fin_cases f <;> norm_num [π]
  have hπ_int : Integrable π P₀ := Integrable.of_finite
  have hπ_one : ∫ f, π f ∂P₀ = 1 := by
    rw [integral_fintype hπ_int, Fin.sum_univ_two]
    simp only [Measure.real, hP₀_singleton, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, π, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hIδ_int : Integrable (fun f ↦ π f ^ (1 - (1 / 2 : ℝ)) * Iδ f) P₀ :=
    Integrable.of_finite
  have hπ_Iδ_zero : ∫ f, π f ^ (1 - (1 / 2 : ℝ)) * Iδ f ∂P₀ = 0 := by
    have hzero : (fun f ↦ π f ^ (1 - (1 / 2 : ℝ)) * Iδ f) = fun _ ↦ 0 := by
      ext f
      fin_cases f
      · simp [π, Iδ]
      · simp only [Fin.mk_one, Fin.isValue, π, Matrix.cons_val_one, Matrix.cons_val_fin_one, Iδ]
        rw [Real.zero_rpow (by norm_num), zero_mul]
    rw [hzero, integral_zero]
  have hexp_le : ∫ f, π f ^ (1 - (1 / 2 : ℝ)) * Iδ f ∂P₀ ≤
      ∫ f, dropletDensity (1 / 2) 1 Z Iδ f ^ (1 - (1 / 2 : ℝ)) * Iδ f ∂P₀ := by
    rw [hπ_Iδ_zero]
    exact integral_nonneg fun f ↦
      mul_nonneg (Real.rpow_nonneg (dropletDensity_nonneg _ _ hZ_pos.le _ f) _) (hIδ_nn f)
  have hnot_ae : ¬ (π =ᵐ[P₀] dropletDensity (1 / 2) 1 Z Iδ) := by
    intro hae
    have h1_lt : Iδ 1 < 1 / ((1 / 2 : ℝ) * 1) := by simp [Iδ]
    have h1_pos : 0 < dropletDensity (1 / 2) 1 Z Iδ 1 :=
      dropletDensity_pos_of_lt hν.1 hα hZ_pos Iδ h1_lt
    have h1_ne : π 1 ≠ dropletDensity (1 / 2) 1 Z Iδ 1 := by
      simp only [π, Fin.isValue, Matrix.cons_val_one]; exact h1_pos.ne
    have hnull : P₀ {f | π f ≠ dropletDensity (1 / 2) 1 Z Iδ f} = 0 := ae_iff.1 hae
    have h1_le : P₀ {(1 : Fin 2)} ≤ P₀ {f | π f ≠ dropletDensity (1 / 2) 1 Z Iδ f} :=
      measure_mono (Set.singleton_subset_iff.2 h1_ne)
    rw [hP₀_singleton, hnull] at h1_le
    norm_num at h1_le
  have hdiv_le := (deltaDivDensity_dropletDensity_le hν hα.le hlam hIδ_nn hIδ_meas
    (hZ_eq ▸ hstar_one) hπ_nn hπ_one hIδ_int (hZ_eq ▸ hexp_le)).1
  rw [← hZ_eq] at hdiv_le
  exact ⟨Z, hZ_pos, hZ_le, hα, dropletDensity_nonneg _ _ hZ_pos.le Iδ,
    hstar_one, hπ_nn, hπ_one, hnot_ae, hdiv_le⟩

/-- Non-degenerate joint-hypothesis witness for
`not_exists_locallyFinite_addLeftInvariant_measure_of_infiniteDimensional` on the
infinite-dimensional real sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with
counting measure. -/
theorem exists_infiniteDimensional_addLeftInvariant_top_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (μ : Measure E),
      ¬ FiniteDimensional ℝ E ∧
      μ.IsAddLeftInvariant ∧
      0 < μ (Metric.ball (0 : E) (1 / 4)) ∧
      μ (Metric.ball (0 : E) 2) = ⊤ := by
  let E : Type := lp (fun _ : ℕ ↦ ℝ) 2
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hinf : ¬ FiniteDimensional ℝ E := by
    intro hfin
    set n : ℕ := Module.finrank ℝ E
    let v : Fin (n + 1) → E := fun k ↦ lp.single 2 k.1 (1 : ℝ)
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have h0 : (∑ i : Fin (n + 1), g i • v i) k.1 = (0 : E) k.1 :=
        congrArg (fun x : E ↦ x k.1) hg
      have hsum : (∑ i : Fin (n + 1), g i • v i) k.1 =
          ∑ i : Fin (n + 1), g i * (v i) k.1 := by
        induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, lp.coeFn_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
      rw [hsum] at h0
      have hsingle : ∀ i : Fin (n + 1), (v i) k.1 = if i = k then (1 : ℝ) else 0 := fun i ↦ by
        simp only [v, lp.single_apply]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Fin.val_injective.ne hik]
      simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    have hcard := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hcard
    omega
  let μ : Measure E := Measure.count
  have hinv : μ.IsAddLeftInvariant :=
    Measure.IsAddLeftInvariant.mk fun g ↦ Measure.ext fun s hs ↦ by
      have hmeas_add : Measurable (fun x : E ↦ g + x) :=
        (continuous_const.add continuous_id).measurable
      rw [Measure.map_apply hmeas_add hs, Measure.count_apply (hmeas_add hs),
        Measure.count_apply hs]
      congr 1
      rw [← (add_right_injective g).encard_image]
      exact congrArg Set.encard ((Equiv.addLeft g).image_preimage s)
  have hpos : 0 < μ (Metric.ball (0 : E) (1 / 4)) := by
    have h0_mem : (0 : E) ∈ Metric.ball (0 : E) (1 / 4) := Metric.mem_ball_self (by norm_num)
    have h0_one : μ {(0 : E)} = 1 := by
      rw [Measure.count_apply isClosed_singleton.measurableSet, Set.encard_singleton]
      norm_num
    have hle : (1 : ℝ≥0∞) ≤ μ (Metric.ball (0 : E) (1 / 4)) := by
      rw [← h0_one]
      exact measure_mono (Set.singleton_subset_iff.2 h0_mem)
    exact zero_lt_one.trans_le hle
  have htop : μ (Metric.ball (0 : E) 2) = ⊤ :=
    not_exists_locallyFinite_addLeftInvariant_measure_of_infiniteDimensional hinf μ hpos
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, μ, hinf, hinv, hpos, htop⟩

end JointWitnesses

end Papers.arxiv_2603_13613
