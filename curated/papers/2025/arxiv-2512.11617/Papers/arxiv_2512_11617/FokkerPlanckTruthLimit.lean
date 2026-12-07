module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Papers.arxiv_2512_11617.BoltzmannMoments
public import Papers.arxiv_2512_11617.FokkerPlanckRemainder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Fokker–Planck Operators and Truth-Teller Collision Limit

Formalizes the weak Fokker–Planck truth-teller and Dirac liar collision operators
(`fokkerPlanckTruthWeak`, `fokkerPlanckLiarWeakDirac`, `eq:interactint`, `eq:interactint2`,
`main.tex:734–779`), their integral equivalences, the finite-`ε` decomposition
`boltzmannTruthCollision_eq_fokkerPlanckWeak_add`, and the `ε → 0⁺` weak convergence theorem
`boltzmannTruthCollision_tendsto_fokkerPlanckWeak` of Glendinning, Gomes, and Wolfram
(`arXiv:2512.11617v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open Filter MeasureTheory Topology

private def taylorRem2 (φ φ' φ'' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φ y - φ x - (y - x) * φ' x - (1 / 2) * (y - x) ^ 2 * φ'' x

/-! ### 4. Weak Fokker–Planck Limit (`eq:interactint`, `eq:interactint2`, `main.tex:720–789`) -/

/-- Weak Fokker–Planck truth-teller collision operator (`eq:interactint`, `main.tex:734, 779`). -/
def fokkerPlanckTruthWeak (cT ζ : ℝ) (P D φ' φ'' fT : ℝ → ℝ) : ℝ :=
  (1 / cT) * (∫ x in opinionInterval,
      (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x) +
    (ζ / (2 * cT)) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x

lemma fokkerPlanckTruthWeak_def (cT ζ : ℝ) (P D φ' φ'' fT : ℝ → ℝ) :
    fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT =
      (1 / cT) * (∫ x in opinionInterval,
          (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x) +
        (ζ / (2 * cT)) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x := rfl

/-- Weak Fokker–Planck liar collision operator for the exact Dirac liar density
`f_L(x) = ρ δ(x - x_d)` (`eq:interactint2`, `main.tex:738, 779`). -/
def fokkerPlanckLiarWeakDirac (cL ρ κ ζ xd : ℝ) (P D φ' φ'' fT : ℝ → ℝ) : ℝ :=
  (ρ / cL) * (∫ x in opinionInterval, P x * (1 + P x / κ) * (xd - x) * φ' x * fT x) +
    (ρ * ζ / (2 * cL)) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x

lemma fokkerPlanckLiarWeakDirac_def (cL ρ κ ζ xd : ℝ) (P D φ' φ'' fT : ℝ → ℝ) :
    fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT =
      (ρ / cL) * (∫ x in opinionInterval, P x * (1 + P x / κ) * (xd - x) * φ' x * fT x) +
        (ρ * ζ / (2 * cL)) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x := rfl

private lemma exists_bound_on_opinionInterval {g : ℝ → ℝ} (hg : ContinuousOn g opinionInterval) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ opinionInterval, |g x| ≤ C := by
  rw [opinionInterval_def] at hg
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private lemma measurable_comp_projInterval {g : ℝ → ℝ} (hg : ContinuousOn g opinionInterval) :
    Measurable (fun x ↦ g (projInterval x)) :=
  (hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    projInterval_mem).measurable

private lemma integrableOn_mul_of_bound {h fT : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict opinionInterval))
    {C : ℝ} (hh_bound : ∀ x ∈ opinionInterval, |h x| ≤ C)
    (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ h x * fT x) opinionInterval volume := by
  refine (hfT_int.norm.const_mul C).mono' (hh_meas.mul hfT_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hh_bound x hx) (abs_nonneg _)

private lemma integrableOn_mul_fT_of_bound {h hp fT : ℝ → ℝ}
    (hp_meas : Measurable hp) (hae : ∀ x ∈ opinionInterval, hp x = h x)
    {C : ℝ} (hbound : ∀ x ∈ opinionInterval, |h x| ≤ C)
    (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ h x * fT x) opinionInterval volume := by
  have hae' : hp =ᵐ[volume.restrict opinionInterval] h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hae x hx
  exact integrableOn_mul_of_bound (hp_meas.aestronglyMeasurable.congr hae') hbound hfT_int

private lemma integrable_rpow_implies_integrable_one_and_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hθ_ae : AEStronglyMeasurable θ μ)
    (hθ_mom : Integrable (fun ω ↦ |θ ω| ^ (2 + δ)) μ) :
    Integrable θ μ ∧ Integrable (fun ω ↦ θ ω ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ 1 + |θ ω| ^ (2 + δ)) μ := (integrable_const 1).add hθ_mom
  refine ⟨hdom.mono' hθ_ae (Eventually.of_forall fun ω ↦ ?_),
    hdom.mono' (hθ_ae.pow 2) (Eventually.of_forall fun ω ↦ ?_)⟩
  · rw [Real.norm_eq_abs]
    rcases le_total |θ ω| 1 with h | h
    · linarith [Real.rpow_nonneg (abs_nonneg (θ ω)) (2 + δ)]
    · have hpow : |θ ω| ^ (1 : ℝ) ≤ |θ ω| ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_one] at hpow; linarith
  · rw [Real.norm_eq_abs, abs_pow]
    rcases le_total |θ ω| 1 with h | h
    · have hsq : |θ ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (θ ω)]
      linarith [Real.rpow_nonneg (abs_nonneg (θ ω)) (2 + δ)]
    · have hpow : |θ ω| ^ (2 : ℝ) ≤ |θ ω| ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_two] at hpow; linarith

private lemma integrable_x_mul_fT {fT : ℝ → ℝ} (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ x * fT x) opinionInterval volume :=
  integrableOn_mul_of_bound (C := 1) measurable_id.aestronglyMeasurable
    (fun z hz ↦ by rw [mem_opinionInterval] at hz; rw [abs_le]; constructor <;> linarith)
    hfT_int

private lemma integrable_x2_mul_fT {fT : ℝ → ℝ} (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume :=
  integrableOn_mul_of_bound (C := 1) (measurable_id.pow_const 2).aestronglyMeasurable
    (fun z hz ↦ by
      rw [mem_opinionInterval] at hz; rw [abs_of_nonneg (sq_nonneg z)]; nlinarith [hz.1, hz.2])
    hfT_int

/-- Equivalence between `fokkerPlanckTruthWeak` and the combined double integral of
`main.tex:734, 779` under unit truth-teller mass `∫_{[-1, 1]} f_T = 1`. -/
theorem fokkerPlanckTruthWeak_eq_double_integral
    {cT ζ : ℝ} {P D φ' φ'' fT : ℝ → ℝ}
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ'_cont : ContinuousOn φ' opinionInterval)
    (hφ''_cont : ContinuousOn φ'' opinionInterval)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x = 1) :
    fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT =
      (1 / cT) * ∫ x in opinionInterval, ∫ x' in opinionInterval,
        (P x * (x' - x) * φ' x + (ζ / 2) * D x ^ 2 * φ'' x) * fT x * fT x' := by
  obtain ⟨Mφ', _, hMφ'⟩ := exists_bound_on_opinionInterval hφ'_cont
  obtain ⟨Mφ'', _, hMφ''⟩ := exists_bound_on_opinionInterval hφ''_cont
  have hxfT := integrable_x_mul_fT hfT_int
  set m₁ := ∫ x' in opinionInterval, x' * fT x'
  have h1_int : IntegrableOn (fun x ↦
      (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x) opinionInterval volume := by
    have heq : ∀ x : ℝ, (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x =
        (P x * φ' x * m₁ - x * P x * φ' x) * fT x := by
      intro x
      have hsub : (∫ x' in opinionInterval, P x * (x' - x) * fT x') =
          P x * m₁ - (P x * x) * 1 := by
        have hpt : (fun x' ↦ P x * (x' - x) * fT x') =
            fun x' ↦ P x * (x' * fT x') - (P x * x) * fT x' := by ext x'; ring
        rw [hpt, integral_sub (hxfT.const_mul _) (hfT_int.const_mul _),
          integral_const_mul, integral_const_mul, hfT_mass]
      rw [hsub]; ring
    simp_rw [heq]
    refine integrableOn_mul_fT_of_bound
      (hp := fun x ↦ P x * φ' (projInterval x) * m₁ - x * P x * φ' (projInterval x))
      (((hP_meas.mul (measurable_comp_projInterval hφ'_cont)).mul_const m₁).sub
        ((measurable_id.mul hP_meas).mul (measurable_comp_projInterval hφ'_cont)))
      (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := Mφ' * |m₁| + Mφ') (fun x hx ↦ ?_)
      hfT_int
    have hPx : |P x| ≤ 1 := by rw [abs_of_nonneg (hP x hx).1]; exact (hP x hx).2
    have hx1 : |x| ≤ 1 := by rw [mem_opinionInterval] at hx; rw [abs_le]; constructor <;> linarith
    calc |P x * φ' x * m₁ - x * P x * φ' x|
        ≤ |P x * φ' x * m₁| + |x * P x * φ' x| := abs_sub _ _
      _ = |P x| * |φ' x| * |m₁| + |x| * |P x| * |φ' x| := by simp only [abs_mul]
      _ ≤ 1 * Mφ' * |m₁| + 1 * 1 * Mφ' := by
          have h1 := mul_le_mul (mul_le_mul hPx (hMφ' x hx) (abs_nonneg _) (by positivity))
            (le_refl |m₁|) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (mul_le_mul hx1 hPx (abs_nonneg _) (by positivity))
            (hMφ' x hx) (abs_nonneg _) (by positivity)
          linarith
      _ = Mφ' * |m₁| + Mφ' := by ring
  have h2_int : IntegrableOn (fun x ↦ ((ζ / 2) * D x ^ 2 * φ'' x) * fT x)
      opinionInterval volume := by
    refine integrableOn_mul_fT_of_bound
      (hp := fun x ↦ (ζ / 2) * D x ^ 2 * φ'' (projInterval x))
      (((hD_meas.pow_const 2).const_mul (ζ / 2)).mul (measurable_comp_projInterval hφ''_cont))
      (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := |ζ / 2| * Mφ'') (fun x hx ↦ ?_) hfT_int
    have hDx : D x ^ 2 ≤ 1 := by have h0 := (hD x hx).1; have h1 := (hD x hx).2; nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (D x))]
    calc |ζ / 2| * D x ^ 2 * |φ'' x| ≤ |ζ / 2| * 1 * Mφ'' := by gcongr; exact hMφ'' x hx
      _ = |ζ / 2| * Mφ'' := by ring
  have hinner : ∀ x : ℝ, (∫ x' in opinionInterval,
      (P x * (x' - x) * φ' x + (ζ / 2) * D x ^ 2 * φ'' x) * fT x * fT x') =
      (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x +
        ((ζ / 2) * D x ^ 2 * φ'' x) * fT x := by
    intro x
    have hpt : (fun x' ↦ (P x * (x' - x) * φ' x + (ζ / 2) * D x ^ 2 * φ'' x) * fT x * fT x') =
        fun x' ↦ (P x * (x' - x) * fT x') * (φ' x * fT x) +
          ((ζ / 2) * D x ^ 2 * φ'' x * fT x) * fT x' := by ext x'; ring
    have ha : IntegrableOn (fun x' ↦ (P x * (x' - x) * fT x') * (φ' x * fT x))
        opinionInterval volume := by
      have hpt' : (fun x' ↦ (P x * (x' - x) * fT x') * (φ' x * fT x)) =
          fun x' ↦ (P x * (φ' x * fT x)) * (x' * fT x') - (P x * x * (φ' x * fT x)) * fT x' := by
        ext x'; ring
      rw [hpt']; exact (hxfT.const_mul _).sub (hfT_int.const_mul _)
    rw [hpt, integral_add ha (hfT_int.const_mul _), integral_mul_const, integral_const_mul,
      hfT_mass, mul_one]; ring
  rw [fokkerPlanckTruthWeak_def]; simp_rw [hinner]; rw [integral_add h1_int h2_int]
  have h2_eq : (∫ x in opinionInterval, ((ζ / 2) * D x ^ 2 * φ'' x) * fT x) =
      (ζ / 2) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x := by
    rw [← integral_const_mul]; congr 1 with x; ring
  rw [h2_eq]; ring

/-- Equivalence between `fokkerPlanckLiarWeakDirac` and the combined integral of
`main.tex:738, 779`. -/
theorem fokkerPlanckLiarWeakDirac_eq_integral
    {cL ρ κ ζ xd : ℝ} {P D φ' φ'' fT : ℝ → ℝ}
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ'_cont : ContinuousOn φ' opinionInterval)
    (hφ''_cont : ContinuousOn φ'' opinionInterval)
    (hfT_int : IntegrableOn fT opinionInterval volume) :
    fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT =
      (ρ / cL) * ∫ x in opinionInterval,
        (P x * (1 + P x / κ) * (xd - x) * φ' x + (ζ / 2) * D x ^ 2 * φ'' x) * fT x := by
  obtain ⟨Mφ', _, hMφ'⟩ := exists_bound_on_opinionInterval hφ'_cont
  obtain ⟨Mφ'', _, hMφ''⟩ := exists_bound_on_opinionInterval hφ''_cont
  have h1_int : IntegrableOn (fun x ↦ P x * (1 + P x / κ) * (xd - x) * φ' x * fT x)
      opinionInterval volume := by
    have hpt : (fun x ↦ P x * (1 + P x / κ) * (xd - x) * φ' x * fT x) =
        fun x ↦ (P x * (1 + P x / κ) * (xd - x) * φ' x) * fT x := by ext x; ring
    rw [hpt]
    refine integrableOn_mul_fT_of_bound
      (hp := fun x ↦ P x * (1 + P x / κ) * (xd - x) * φ' (projInterval x))
      (((hP_meas.mul (measurable_const.add (hP_meas.div_const κ))).mul
        (measurable_const.sub measurable_id)).mul (measurable_comp_projInterval hφ'_cont))
      (fun x hx ↦ by simp [projInterval_of_mem hx])
      (C := (1 + 1 / |κ|) * (|xd| + 1) * Mφ') (fun x hx ↦ ?_) hfT_int
    have hPx : |P x| ≤ 1 := by rw [abs_of_nonneg (hP x hx).1]; exact (hP x hx).2
    have h1P : |1 + P x / κ| ≤ 1 + 1 / |κ| := by
      calc |1 + P x / κ| ≤ |1| + |P x / κ| := abs_add_le _ _
        _ = 1 + |P x| / |κ| := by rw [abs_one, abs_div]
        _ ≤ 1 + 1 / |κ| := by gcongr
    have hxdx : |xd - x| ≤ |xd| + 1 := by
      rw [mem_opinionInterval] at hx
      calc |xd - x| ≤ |xd| + |x| := abs_sub _ _
        _ ≤ |xd| + 1 := by gcongr; rw [abs_le]; constructor <;> linarith
    have h1 := mul_le_mul hPx h1P (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hxdx (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 (hMφ' x hx) (abs_nonneg _) (by positivity)
    simpa only [abs_mul, one_mul] using h3
  have h2_int : IntegrableOn (fun x ↦ (ζ / 2) * D x ^ 2 * φ'' x * fT x)
      opinionInterval volume := by
    have hpt : (fun x ↦ (ζ / 2) * D x ^ 2 * φ'' x * fT x) =
        fun x ↦ ((ζ / 2) * D x ^ 2 * φ'' x) * fT x := by ext x; ring
    rw [hpt]
    refine integrableOn_mul_fT_of_bound
      (hp := fun x ↦ (ζ / 2) * D x ^ 2 * φ'' (projInterval x))
      (((hD_meas.pow_const 2).const_mul (ζ / 2)).mul (measurable_comp_projInterval hφ''_cont))
      (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := |ζ / 2| * Mφ'') (fun x hx ↦ ?_) hfT_int
    have hDx : D x ^ 2 ≤ 1 := by have h0 := (hD x hx).1; have h1 := (hD x hx).2; nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (D x))]
    calc |ζ / 2| * D x ^ 2 * |φ'' x| ≤ |ζ / 2| * 1 * Mφ'' := by gcongr; exact hMφ'' x hx
      _ = |ζ / 2| * Mφ'' := by ring
  have hpt : (fun x ↦ (P x * (1 + P x / κ) * (xd - x) * φ' x + (ζ / 2) * D x ^ 2 * φ'' x) * fT x) =
      fun x ↦ P x * (1 + P x / κ) * (xd - x) * φ' x * fT x +
        (ζ / 2) * D x ^ 2 * φ'' x * fT x := by ext x; ring
  rw [fokkerPlanckLiarWeakDirac_def, hpt, integral_add h1_int h2_int]
  have h2_eq : (∫ x in opinionInterval, (ζ / 2) * D x ^ 2 * φ'' x * fT x) =
      (ζ / 2) * ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x := by
    rw [← integral_const_mul]; congr 1 with x; ring
  rw [h2_eq]; ring

/-- Exact finite-`ε` decomposition of `boltzmannTruthCollision` into the weak Fokker–Planck
truth-teller operator, an `O(ε)` drift-squared term, and `boltzmannRemainderTruth`
(`eq:interactint`, `main.tex:722, 734`). -/
theorem boltzmannTruthCollision_eq_fokkerPlanckWeak_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ} {cT ζ ε : ℝ}
    (hε : 0 < ε) (hcT : cT ≠ 0)
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ_cont : ContinuousOn φ opinionInterval)
    (hφ'_cont : ContinuousOn φ' opinionInterval)
    (hφ''_cont : ContinuousOn φ'' opinionInterval)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x = 1)
    (hsuppT : ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hΘ_int : Integrable (Θ ε) μ) (hΘ_mean : ∫ ω, Θ ε ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ε ω ^ 2) μ)
    (hΘ_var : ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ) :
    boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (cT * ε)) ε =
      fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT +
        (ε / (2 * cT)) * (∫ x in opinionInterval,
          (∫ x' in opinionInterval, (P x * (x' - x)) ^ 2 * fT x') * φ'' x * fT x) +
        boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have : IsFiniteMeasure νI :=
    ⟨by rw [Measure.restrict_apply_univ, opinionInterval_def,
      Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_on_opinionInterval hφ_cont
  obtain ⟨Mφ', _, hMφ'⟩ := exists_bound_on_opinionInterval hφ'_cont
  obtain ⟨Mφ'', _, hMφ''⟩ := exists_bound_on_opinionInterval hφ''_cont
  have hfT_ν : Integrable fT νI := hfT_int
  have hxfT : Integrable (fun x' ↦ x' * fT x') νI := integrable_x_mul_fT hfT_int
  have hx2fT : Integrable (fun x' ↦ x' ^ 2 * fT x') νI := integrable_x2_mul_fT hfT_int
  let A₁ : ℝ := ∫ x in opinionInterval,
    (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x
  let B₁ : ℝ := ∫ x in opinionInterval, D x * φ' x * fT x
  let A₂ : ℝ := ∫ x in opinionInterval,
    (∫ x' in opinionInterval, (P x * (x' - x)) ^ 2 * fT x') * φ'' x * fT x
  let B₂ : ℝ := ∫ x in opinionInterval,
    (∫ x' in opinionInterval, P x * (x' - x) * fT x') * D x * φ'' x * fT x
  let C₂ : ℝ := ∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x
  let F_diff : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x) * fT x * fT x'
  let F_poly : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    (truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x +
      (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) * fT x * fT x'
  let F_rem : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    taylorRem2 φ φ' φ'' x (binaryTruthUpdate P D ε x x' (Θ ε ω)) * fT x * fT x'
  have hF_split : ∀ ω x x', F_diff ω x x' = F_poly ω x x' + F_rem ω x x' := by
    intro ω x x'; dsimp only [F_diff, F_poly, F_rem, taylorRem2]
    rw [binaryTruthUpdate_sub_self]; ring
  have hpoly_eval : ∀ ω : Ω,
      (∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI) =
        ε * A₁ + Θ ε ω * B₁ + ((1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂ +
          (1 / 2) * Θ ε ω ^ 2 * C₂) := by
    intro ω
    have hpt : ∀ x x', F_poly ω x x' =
        (ε * (P x * (x' - x) * fT x') * (φ' x * fT x) +
          Θ ε ω * ((D x * φ' x * fT x) * fT x')) +
        ((1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x) +
          ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x)) +
          (1 / 2) * Θ ε ω ^ 2 * ((D x ^ 2 * φ'' x * fT x) * fT x')) := by
      intro x x'; dsimp only [F_poly]; rw [truthQuasiIncrement_def]; ring
    have hP_sub : ∀ x, Integrable (fun x' ↦ P x * (x' - x) * fT x') νI := fun x ↦ by
      have : (fun x' ↦ P x * (x' - x) * fT x') =
          fun x' ↦ P x * (x' * fT x') - (P x * x) * fT x' := by ext x'; ring
      rw [this]; exact (hxfT.const_mul _).sub (hfT_ν.const_mul _)
    have hP2_sub : ∀ x, Integrable (fun x' ↦ (P x * (x' - x)) ^ 2 * fT x') νI := fun x ↦ by
      have : (fun x' ↦ (P x * (x' - x)) ^ 2 * fT x') =
          fun x' ↦ P x ^ 2 * (x' ^ 2 * fT x') - (2 * P x ^ 2 * x) * (x' * fT x') +
            (P x ^ 2 * x ^ 2) * fT x' := by ext x'; ring
      rw [this]; exact ((hx2fT.const_mul _).sub (hxfT.const_mul _)).add (hfT_ν.const_mul _)
    have hinner_x : ∀ x, (∫ x', F_poly ω x x' ∂νI) =
        ε * ((∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x) +
          Θ ε ω * (D x * φ' x * fT x) +
        ((1 / 2) * ε ^ 2 * ((∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) +
          ε * Θ ε ω * ((∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x) +
          (1 / 2) * Θ ε ω ^ 2 * (D x ^ 2 * φ'' x * fT x)) := by
      intro x; simp_rw [hpt]
      have t1 : Integrable (fun x' ↦ ε * (P x * (x' - x) * fT x') * (φ' x * fT x)) νI := by
        simpa only [mul_assoc] using ((hP_sub x).mul_const (φ' x * fT x)).const_mul ε
      have t2 : Integrable (fun x' ↦ Θ ε ω * ((D x * φ' x * fT x) * fT x')) νI :=
        (hfT_ν.const_mul _).const_mul _
      have t3 : Integrable
          (fun x' ↦ (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x)) νI := by
        simpa only [mul_assoc] using
          (((hP2_sub x).mul_const (φ'' x * fT x)).const_mul (ε ^ 2)).const_mul (1 / 2)
      have t4 : Integrable
          (fun x' ↦ ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x))) νI := by
        simpa only [mul_assoc] using
          (((hP_sub x).mul_const (D x * φ'' x * fT x)).const_mul (Θ ε ω)).const_mul ε
      have t5 : Integrable (fun x' ↦ (1 / 2) * Θ ε ω ^ 2 * ((D x ^ 2 * φ'' x * fT x) * fT x')) νI :=
        (hfT_ν.const_mul _).const_mul _
      rw [integral_add (f := fun x' ↦ ε * (P x * (x' - x) * fT x') * (φ' x * fT x) +
            Θ ε ω * ((D x * φ' x * fT x) * fT x'))
          (g := fun x' ↦ (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x) +
            ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x)) +
            (1 / 2) * Θ ε ω ^ 2 * ((D x ^ 2 * φ'' x * fT x) * fT x'))
          (t1.add t2) ((t3.add t4).add t5),
        integral_add (f := fun x' ↦ ε * (P x * (x' - x) * fT x') * (φ' x * fT x))
          (g := fun x' ↦ Θ ε ω * ((D x * φ' x * fT x) * fT x')) t1 t2,
        integral_add (f :=
          fun x' ↦ (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x) +
            ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x)))
          (g := fun x' ↦ (1 / 2) * Θ ε ω ^ 2 * ((D x ^ 2 * φ'' x * fT x) * fT x'))
          (t3.add t4) t5,
        integral_add (f :=
          fun x' ↦ (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x))
          (g := fun x' ↦ ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x))) t3 t4]
      have i1 : (∫ x', ε * (P x * (x' - x) * fT x') * (φ' x * fT x) ∂νI) =
          ε * ((∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x) := by
        rw [show (fun x' ↦ ε * (P x * (x' - x) * fT x') * (φ' x * fT x)) =
            fun x' ↦ (ε * φ' x * fT x) * (P x * (x' - x) * fT x') by ext x'; ring,
          integral_const_mul]; ring
      have i2 : (∫ x', Θ ε ω * ((D x * φ' x * fT x) * fT x') ∂νI) =
          Θ ε ω * (D x * φ' x * fT x) := by
        rw [integral_const_mul, integral_const_mul, hfT_mass, mul_one]
      have i3 : (∫ x', (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x) ∂νI) =
          (1 / 2) * ε ^ 2 * ((∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) := by
        rw [show (fun x' ↦ (1 / 2) * ε ^ 2 * ((P x * (x' - x)) ^ 2 * fT x') * (φ'' x * fT x)) =
            fun x' ↦ ((1 / 2) * ε ^ 2 * φ'' x * fT x) * ((P x * (x' - x)) ^ 2 * fT x') by
            ext x'; ring, integral_const_mul]; ring
      have i4 : (∫ x', ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x)) ∂νI) =
          ε * Θ ε ω * ((∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x) := by
        rw [show (fun x' ↦ ε * Θ ε ω * ((P x * (x' - x) * fT x') * (D x * φ'' x * fT x))) =
            fun x' ↦ (ε * Θ ε ω * D x * φ'' x * fT x) * (P x * (x' - x) * fT x') by ext x'; ring,
          integral_const_mul]; ring
      have i5 : (∫ x', (1 / 2) * Θ ε ω ^ 2 * ((D x ^ 2 * φ'' x * fT x) * fT x') ∂νI) =
          (1 / 2) * Θ ε ω ^ 2 * (D x ^ 2 * φ'' x * fT x) := by
        rw [integral_const_mul, integral_const_mul, hfT_mass, mul_one]
      rw [i1, i2, i3, i4, i5]
    simp_rw [hinner_x]
    set m₁ := ∫ x' in opinionInterval, x' * fT x'
    set m₂ := ∫ x' in opinionInterval, x' ^ 2 * fT x'
    have hP_eval : ∀ x, (∫ x', P x * (x' - x) * fT x' ∂νI) = P x * m₁ - P x * x := fun x ↦ by
      have : (fun x' ↦ P x * (x' - x) * fT x') =
          fun x' ↦ P x * (x' * fT x') - (P x * x) * fT x' := by ext x'; ring
      rw [this, integral_sub (hxfT.const_mul _) (hfT_ν.const_mul _),
        integral_const_mul, integral_const_mul, hfT_mass]; ring
    have hP2_eval : ∀ x, (∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) =
        P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁ + x ^ 2 * P x ^ 2 := fun x ↦ by
      have : (fun x' ↦ (P x * (x' - x)) ^ 2 * fT x') =
          fun x' ↦ P x ^ 2 * (x' ^ 2 * fT x') - (2 * P x ^ 2 * x) * (x' * fT x') +
            (P x ^ 2 * x ^ 2) * fT x' := by ext x'; ring
      rw [this, integral_add
          (f := fun x' ↦ P x ^ 2 * (x' ^ 2 * fT x') - (2 * P x ^ 2 * x) * (x' * fT x'))
          (g := fun x' ↦ (P x ^ 2 * x ^ 2) * fT x')
          ((hx2fT.const_mul _).sub (hxfT.const_mul _)) (hfT_ν.const_mul _),
        integral_sub (hx2fT.const_mul _) (hxfT.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hfT_mass]; ring
    have hA1_int : Integrable (fun x ↦ (∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x) νI := by
      have heq : (fun x ↦ (∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x) =
          fun x ↦ ((P x * m₁ - P x * x) * φ' x) * fT x := by ext x; rw [hP_eval]
      rw [heq]
      refine integrableOn_mul_fT_of_bound
        (hp := fun x ↦ (P x * m₁ - P x * x) * φ' (projInterval x))
        (((hP_meas.mul_const m₁).sub (hP_meas.mul measurable_id)).mul
          (measurable_comp_projInterval hφ'_cont))
        (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := (|m₁| + 1) * Mφ') (fun x hx ↦ ?_)
        hfT_int
      have hPx : |P x| ≤ 1 := by rw [abs_of_nonneg (hP x hx).1]; exact (hP x hx).2
      have hx1 : |x| ≤ 1 := by rw [mem_opinionInterval] at hx; rw [abs_le]; constructor <;> linarith
      have hm_le : |P x * m₁ - P x * x| ≤ |m₁| + 1 := by
        calc |P x * m₁ - P x * x| ≤ |P x * m₁| + |P x * x| := abs_sub _ _
          _ = |P x| * |m₁| + |P x| * |x| := by simp only [abs_mul]
          _ ≤ 1 * |m₁| + 1 * 1 := by gcongr
          _ = |m₁| + 1 := by ring
      rw [abs_mul]; exact mul_le_mul hm_le (hMφ' x hx) (abs_nonneg _) (by positivity)
    have hB1_int : Integrable (fun x ↦ D x * φ' x * fT x) νI := by
      rw [show (fun x ↦ D x * φ' x * fT x) = fun x ↦ (D x * φ' x) * fT x by ext x; ring]
      refine integrableOn_mul_fT_of_bound
        (hp := fun x ↦ D x * φ' (projInterval x))
        (hD_meas.mul (measurable_comp_projInterval hφ'_cont))
        (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := Mφ') (fun x hx ↦ ?_) hfT_int
      have hDx : |D x| ≤ 1 := by rw [abs_of_nonneg (hD x hx).1]; exact (hD x hx).2
      rw [abs_mul]; simpa only [one_mul] using mul_le_mul hDx (hMφ' x hx) (abs_nonneg _) zero_le_one
    have hA2_int : Integrable (fun x ↦ (∫ x', (P x * (x' -
      x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) νI := by
      have heq : (fun x ↦ (∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) =
          fun x ↦ ((P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁ + x ^ 2 * P x ^ 2) * φ'' x) * fT x := by
        ext x; rw [hP2_eval]
      rw [heq]
      refine integrableOn_mul_fT_of_bound
        (hp := fun x ↦ (P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁ + x ^ 2 * P x ^ 2) *
          φ'' (projInterval x))
        (((((hP_meas.pow_const 2).mul_const m₂).sub
          (((measurable_id.const_mul 2).mul (hP_meas.pow_const 2)).mul_const m₁)).add
          ((measurable_id.pow_const 2).mul (hP_meas.pow_const 2))).mul
          (measurable_comp_projInterval hφ''_cont))
        (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := (|m₂| + 2 * |m₁| + 1) * Mφ'')
        (fun x hx ↦ ?_) hfT_int
      have hPx2 : P x ^ 2 ≤ 1 := by have h0 := (hP x hx).1; have h1 := (hP x hx).2; nlinarith
      have hx1 : |x| ≤ 1 := by rw [mem_opinionInterval] at hx; rw [abs_le]; constructor <;> linarith
      have hx2 : x ^ 2 ≤ 1 := by rw [mem_opinionInterval] at hx; nlinarith [hx.1, hx.2]
      have hp_le : |P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁ + x ^ 2 * P x ^ 2| ≤
        |m₂| + 2 * |m₁| + 1 := by
        have htri1 := abs_add_le (P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁) (x ^ 2 * P x ^ 2)
        have htri2 := abs_sub (P x ^ 2 * m₂) (2 * x * P x ^ 2 * m₁)
        calc |P x ^ 2 * m₂ - 2 * x * P x ^ 2 * m₁ + x ^ 2 * P x ^ 2|
            ≤ |P x ^ 2 * m₂| + |2 * x * P x ^ 2 * m₁| + |x ^ 2 * P x ^ 2| := by linarith
          _ = P x ^ 2 * |m₂| + 2 * |x| * P x ^ 2 * |m₁| + x ^ 2 * P x ^ 2 := by
              simp only [abs_mul, abs_of_nonneg (sq_nonneg (P x)),
                abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 1 * |m₂| + 2 * 1 * 1 * |m₁| + 1 * 1 := by gcongr
          _ = |m₂| + 2 * |m₁| + 1 := by ring
      rw [abs_mul]; exact mul_le_mul hp_le (hMφ'' x hx) (abs_nonneg _) (by positivity)
    have hB2_int : Integrable
        (fun x ↦ (∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x) νI := by
      have heq : (fun x ↦ (∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x) =
          fun x ↦ ((P x * m₁ - P x * x) * D x * φ'' x) * fT x := by
        ext x; rw [hP_eval]
      rw [heq]
      refine integrableOn_mul_fT_of_bound
        (hp := fun x ↦ (P x * m₁ - P x * x) * D x * φ'' (projInterval x))
        ((((hP_meas.mul_const m₁).sub (hP_meas.mul measurable_id)).mul hD_meas).mul
          (measurable_comp_projInterval hφ''_cont))
        (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := (|m₁| + 1) * Mφ'') (fun x hx ↦ ?_)
        hfT_int
      have hPx : |P x| ≤ 1 := by rw [abs_of_nonneg (hP x hx).1]; exact (hP x hx).2
      have hDx : |D x| ≤ 1 := by rw [abs_of_nonneg (hD x hx).1]; exact (hD x hx).2
      have hx1 : |x| ≤ 1 := by rw [mem_opinionInterval] at hx; rw [abs_le]; constructor <;> linarith
      have hm_le : |P x * m₁ - P x * x| ≤ |m₁| + 1 := by
        calc |P x * m₁ - P x * x| ≤ |P x| * |m₁| + |P x| * |x| := by
              simpa only [abs_mul] using abs_sub (P x * m₁) (P x * x)
          _ ≤ 1 * |m₁| + 1 * 1 := by gcongr
          _ = |m₁| + 1 := by ring
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hDx |>.trans hm_le)
        (hMφ'' x hx) (abs_nonneg _) (by positivity)
    have hC2_int : Integrable (fun x ↦ D x ^ 2 * φ'' x * fT x) νI := by
      rw [show (fun x ↦ D x ^ 2 * φ'' x * fT x) = fun x ↦ (D x ^ 2 * φ'' x) * fT x by ext x; ring]
      refine integrableOn_mul_fT_of_bound
        (hp := fun x ↦ D x ^ 2 * φ'' (projInterval x))
        ((hD_meas.pow_const 2).mul (measurable_comp_projInterval hφ''_cont))
        (fun x hx ↦ by simp [projInterval_of_mem hx]) (C := Mφ'') (fun x hx ↦ ?_) hfT_int
      have hDx2 : D x ^ 2 ≤ 1 := by have h0 := (hD x hx).1; have h1 := (hD x hx).2; nlinarith
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      simpa only [one_mul] using mul_le_mul hDx2 (hMφ'' x hx) (abs_nonneg _) zero_le_one
    rw [integral_add
        (f := fun x ↦ ε * ((∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x) +
          Θ ε ω * (D x * φ' x * fT x))
        (g := fun x ↦ (1 / 2) * ε ^ 2 * ((∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) +
          ε * Θ ε ω * ((∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x) +
          (1 / 2) * Θ ε ω ^ 2 * (D x ^ 2 * φ'' x * fT x))
        ((hA1_int.const_mul _).add (hB1_int.const_mul _))
        (((hA2_int.const_mul _).add (hB2_int.const_mul _)).add (hC2_int.const_mul _)),
      integral_add (f := fun x ↦ ε * ((∫ x', P x * (x' - x) * fT x' ∂νI) * φ' x * fT x))
        (g := fun x ↦ Θ ε ω * (D x * φ' x * fT x))
        (hA1_int.const_mul _) (hB1_int.const_mul _),
      integral_add
        (f := fun x ↦ (1 / 2) * ε ^ 2 * ((∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x) +
          ε * Θ ε ω * ((∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x))
        (g := fun x ↦ (1 / 2) * Θ ε ω ^ 2 * (D x ^ 2 * φ'' x * fT x))
        ((hA2_int.const_mul _).add (hB2_int.const_mul _)) (hC2_int.const_mul _),
      integral_add
        (f := fun x ↦ (1 / 2) * ε ^ 2 * ((∫ x', (P x * (x' - x)) ^ 2 * fT x' ∂νI) * φ'' x * fT x))
        (g := fun x ↦ ε * Θ ε ω * ((∫ x', P x * (x' - x) * fT x' ∂νI) * D x * φ'' x * fT x))
        (hA2_int.const_mul _) (hB2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  -- Prove slicewise `Integrable` and outer `Integrable` for `F_diff` and `F_poly`
  have hdiff_slice_ω : ∀ ω : Ω, Integrable (fun p : ℝ × ℝ ↦ F_diff ω p.1 p.2) (νI.prod νI) := by
    intro ω
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.1 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.2 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    let φp : ℝ → ℝ := fun z ↦ φ (projInterval z)
    have hφp_meas : Measurable φp := measurable_comp_projInterval hφ_cont
    have hx : AEMeasurable (fun p : ℝ × ℝ ↦ p.1) (νI.prod νI) := measurable_fst.aemeasurable
    have hx' : AEMeasurable (fun p : ℝ × ℝ ↦ p.2) (νI.prod νI) := measurable_snd.aemeasurable
    have hupd : AEMeasurable (fun p : ℝ × ℝ ↦ binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω))
        (νI.prod νI) := by
      simp only [binaryTruthUpdate_def]
      exact (hx.add (((hP_meas.comp_aemeasurable hx).const_mul ε).mul (hx'.sub hx))).add
        ((hD_meas.comp_aemeasurable hx).const_mul (Θ ε ω))
    have hφ_ae : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1) (νI.prod νI) := by
      have hae : (fun p : ℝ × ℝ ↦
            φp (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φp p.1) =ᶠ[ae (νI.prod νI)]
          (fun p : ℝ × ℝ ↦ φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1) := by
        filter_upwards [hmem1, hmem2] with p hp1 hp2
        dsimp only [φp]; rw [projInterval_of_mem (hsuppT ω p.1 hp1 p.2 hp2),
          projInterval_of_mem hp1]
      exact (((hφp_meas.comp_aemeasurable hupd).aestronglyMeasurable).sub
        ((hφp_meas.comp measurable_fst).aestronglyMeasurable)).congr hae
    have hbd : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI),
        ‖φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1‖ ≤ 2 * Mφ := by
      filter_upwards [hmem1, hmem2] with p hp1 hp2
      rw [Real.norm_eq_abs]
      calc |φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1|
          ≤ |φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω))| + |φ p.1| := abs_sub _ _
        _ ≤ Mφ + Mφ := add_le_add (hMφ _ (hsuppT ω p.1 hp1 p.2 hp2)) (hMφ _ hp1)
        _ = 2 * Mφ := by ring
    simpa only [F_diff, mul_assoc] using (hfT_ν.mul_prod hfT_ν).bdd_mul hφ_ae hbd
  have hpoly_slice_ω : ∀ ω : Ω, Integrable (fun p : ℝ × ℝ ↦ F_poly ω p.1 p.2) (νI.prod νI) := by
    intro ω
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.1 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.2 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    let φ'p : ℝ → ℝ := fun z ↦ φ' (projInterval z)
    let φ''p : ℝ → ℝ := fun z ↦ φ'' (projInterval z)
    have hφ'p_meas : Measurable φ'p := measurable_comp_projInterval hφ'_cont
    have hφ''p_meas : Measurable φ''p := measurable_comp_projInterval hφ''_cont
    have hx : AEMeasurable (fun p : ℝ × ℝ ↦ p.1) (νI.prod νI) := measurable_fst.aemeasurable
    have hx' : AEMeasurable (fun p : ℝ × ℝ ↦ p.2) (νI.prod νI) := measurable_snd.aemeasurable
    have hinc : AEMeasurable (fun p : ℝ × ℝ ↦ truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω))
        (νI.prod νI) := by
      simp only [truthQuasiIncrement_def]
      exact (((hP_meas.comp_aemeasurable hx).const_mul ε).mul (hx'.sub hx)).add
        ((hD_meas.comp_aemeasurable hx).const_mul (Θ ε ω))
    have hpoly_ae : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) * φ' p.1 +
          (1 / 2) * truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) ^ 2 * φ'' p.1) (νI.prod νI) := by
      have hae : (fun p : ℝ × ℝ ↦ truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) * φ'p p.1 +
            (1 / 2) * truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) ^ 2 * φ''p p.1) =ᶠ[
            ae (νI.prod νI)]
          (fun p : ℝ × ℝ ↦ truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) * φ' p.1 +
            (1 / 2) * truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) ^ 2 * φ'' p.1) := by
        filter_upwards [hmem1] with p hp1; dsimp only [φ'p, φ''p]; rw [projInterval_of_mem hp1]
      exact (((hinc.mul (hφ'p_meas.comp measurable_fst).aemeasurable).add
        (((hinc.pow_const 2).const_mul (1 / 2)).mul
          (hφ''p_meas.comp measurable_fst).aemeasurable)).aestronglyMeasurable).congr hae
    have hbd : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI),
        ‖truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) * φ' p.1 +
          (1 / 2) * truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) ^ 2 * φ'' p.1‖ ≤
        (2 * ε + |Θ ε ω|) * Mφ' + (1 / 2) * (2 * ε + |Θ ε ω|) ^ 2 * Mφ'' := by
      filter_upwards [hmem1, hmem2] with p hp1 hp2
      have hinc_le : |truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω)| ≤ 2 * ε + |Θ ε ω| := by
        rw [truthQuasiIncrement_def]
        have hp1' := hp1; have hp2' := hp2
        rw [mem_opinionInterval] at hp1' hp2'
        have hdiff : |p.2 - p.1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        have hP1 : |P p.1| ≤ 1 := by rw [abs_of_nonneg (hP p.1 hp1).1]; exact (hP p.1 hp1).2
        have hD1 : |D p.1| ≤ 1 := by rw [abs_of_nonneg (hD p.1 hp1).1]; exact (hD p.1 hp1).2
        calc |ε * P p.1 * (p.2 - p.1) + Θ ε ω * D p.1|
            ≤ |ε * P p.1 * (p.2 - p.1)| + |Θ ε ω * D p.1| := abs_add_le _ _
          _ = |ε| * |P p.1| * |p.2 - p.1| + |Θ ε ω| * |D p.1| := by simp only [abs_mul]
          _ ≤ ε * 1 * 2 + |Θ ε ω| * 1 := by
              rw [abs_of_nonneg hε.le]; gcongr
          _ = 2 * ε + |Θ ε ω| := by ring
      rw [Real.norm_eq_abs]
      have htri := abs_add_le (truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) * φ' p.1)
        ((1 / 2) * truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω) ^ 2 * φ'' p.1)
      have h1 := mul_le_mul hinc_le (hMφ' _ hp1) (abs_nonneg _) (by positivity)
      have hsq : |truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω)| ^ 2 ≤ (2 * ε + |Θ ε ω|) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (truthQuasiIncrement P D ε p.1 p.2 (Θ ε ω)),
          hε]) hinc_le
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (hMφ'' _ hp1) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      linarith
    simpa only [F_poly, mul_assoc] using (hfT_ν.mul_prod hfT_ν).bdd_mul hpoly_ae hbd
  -- Hence for each ω, `∫ x, ∫ x', F_diff = ∫ x, ∫ x', F_poly + ∫ x, ∫ x', F_rem`
  have hω_split : ∀ ω : Ω,
      (∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI) =
        (∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI) + (∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI) := by
    intro ω
    have hrem_slice : Integrable (fun p : ℝ × ℝ ↦ F_rem ω p.1 p.2) (νI.prod νI) :=
      ((hdiff_slice_ω ω).sub (hpoly_slice_ω ω)).congr
        (Eventually.of_forall fun p ↦ by simp only [Pi.sub_apply]; linarith [hF_split ω p.1 p.2])
    rw [← integral_prod _ (hdiff_slice_ω ω), ← integral_prod _ (hpoly_slice_ω ω),
      ← integral_prod _ hrem_slice,
      ← integral_add (f := fun p : ℝ × ℝ ↦ F_poly ω p.1 p.2)
        (g := fun p : ℝ × ℝ ↦ F_rem ω p.1 p.2) (hpoly_slice_ω ω) hrem_slice]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ hF_split ω p.1 p.2)
  -- Show `ω ↦ ∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI` is `Integrable` on `μ`
  have hdiff_outer_int : Integrable (fun ω ↦ ∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI) μ := by
    have hmem_x : ∀ᵐ p : (Ω × ℝ) × ℝ ∂((μ.prod νI).prod νI), p.1.2 ∈ opinionInterval :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae
        (ae_restrict_mem measurableSet_Icc)
    have hmem_x' : ∀ᵐ p : (Ω × ℝ) × ℝ ∂((μ.prod νI).prod νI), p.2 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    let φp : ℝ → ℝ := fun z ↦ φ (projInterval z)
    have hφp_meas : Measurable φp := measurable_comp_projInterval hφ_cont
    have hΘ_p : AEMeasurable (fun p : (Ω × ℝ) × ℝ ↦ Θ ε p.1.1) ((μ.prod νI).prod νI) :=
      hΘ_int.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
    have hxp : AEMeasurable (fun p : (Ω × ℝ) × ℝ ↦ p.1.2) ((μ.prod νI).prod νI) :=
      (measurable_snd.comp measurable_fst).aemeasurable
    have hx'p : AEMeasurable (fun p : (Ω × ℝ) × ℝ ↦ p.2) ((μ.prod νI).prod νI) :=
      measurable_snd.aemeasurable
    have hupd_p : AEMeasurable
        (fun p : (Ω × ℝ) × ℝ ↦ binaryTruthUpdate P D ε p.1.2 p.2 (Θ ε p.1.1))
        ((μ.prod νI).prod νI) := by
      simp only [binaryTruthUpdate_def]
      exact (hxp.add (((hP_meas.comp_aemeasurable hxp).const_mul ε).mul (hx'p.sub hxp))).add
        (hΘ_p.mul (hD_meas.comp_aemeasurable hxp))
    have hae_Fdiff : (fun p : (Ω × ℝ) × ℝ ↦
          (φp (binaryTruthUpdate P D ε p.1.2 p.2 (Θ ε p.1.1)) - φp p.1.2) * fT p.1.2 * fT p.2) =ᶠ[
          ae ((μ.prod νI).prod νI)]
        (fun p : (Ω × ℝ) × ℝ ↦ F_diff p.1.1 p.1.2 p.2) := by
      filter_upwards [hmem_x, hmem_x'] with p hpx hpx'
      dsimp only [φp, F_diff]
      rw [projInterval_of_mem (hsuppT p.1.1 p.1.2 hpx p.2 hpx'), projInterval_of_mem hpx]
    have hF_diff_ae : AEStronglyMeasurable
        (fun p : (Ω × ℝ) × ℝ ↦ F_diff p.1.1 p.1.2 p.2) ((μ.prod νI).prod νI) :=
      ((((hφp_meas.comp_aemeasurable hupd_p).aestronglyMeasurable.sub
        (hφp_meas.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable).mul
        hfT_ν.aestronglyMeasurable.comp_snd.comp_fst).mul
        hfT_ν.aestronglyMeasurable.comp_snd).congr hae_Fdiff
    have hF_diff_prod_ae : AEStronglyMeasurable
        (fun p : (Ω × ℝ) × ℝ ↦ F_diff p.1.1 p.1.2 p.2) ((μ.prod νI).prod νI) := hF_diff_ae
    have hinner1_ae : AEStronglyMeasurable
        (fun q : Ω × ℝ ↦ ∫ x', F_diff q.1 q.2 x' ∂νI) (μ.prod νI) :=
      hF_diff_prod_ae.integral_prod_right'
    have houter_ae : AEStronglyMeasurable
        (fun ω ↦ ∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI) μ :=
      hinner1_ae.integral_prod_right'
    have hf_abs_int : Integrable (fun x ↦ |fT x|) νI := hfT_ν.norm
    set Mf : ℝ := ∫ x in opinionInterval, |fT x|
    have hbound_ω : ∀ ω : Ω, ‖∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI‖ ≤ (2 * Mφ) * Mf ^ 2 := by
      intro ω
      rw [Real.norm_eq_abs, ← integral_prod _ (hdiff_slice_ω ω)]
      refine (norm_integral_le_integral_norm (fun p : ℝ × ℝ ↦ F_diff ω p.1 p.2)).trans ?_
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 * Mφ) * |fT p.1 * fT p.2|) (νI.prod νI) :=
        ((hf_abs_int.mul_prod hf_abs_int).congr
          (Eventually.of_forall fun p ↦ by dsimp only; rw [abs_mul])).const_mul (2 * Mφ)
      have hpt : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI),
          ‖F_diff ω p.1 p.2‖ ≤ (2 * Mφ) * |fT p.1 * fT p.2| := by
        have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.1 ∈ opinionInterval :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
        have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(νI.prod νI), p.2 ∈ opinionInterval :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
        filter_upwards [hmem1, hmem2] with p hp1 hp2
        rw [Real.norm_eq_abs]; dsimp only [F_diff]
        rw [show (φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1) * fT p.1 * fT p.2 =
            (φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1) * (fT p.1 * fT p.2) by ring,
          abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω)) - φ p.1|
            ≤ |φ (binaryTruthUpdate P D ε p.1 p.2 (Θ ε ω))| + |φ p.1| := abs_sub _ _
          _ ≤ Mφ + Mφ := add_le_add (hMφ _ (hsuppT ω p.1 hp1 p.2 hp2)) (hMφ _ hp1)
          _ = 2 * Mφ := by ring
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
        hpt).trans_eq ?_
      rw [integral_const_mul, integral_prod _
        ((hf_abs_int.mul_prod hf_abs_int).congr
          (Eventually.of_forall fun p ↦ by dsimp only; rw [abs_mul]))]
      have heq_mul : (∫ x, ∫ x', |fT x * fT x'| ∂νI ∂νI) = Mf ^ 2 := by
        simp_rw [abs_mul, integral_const_mul, integral_mul_const]
        change Mf * Mf = Mf ^ 2; ring
      rw [heq_mul]
    exact Integrable.of_bound houter_ae ((2 * Mφ) * Mf ^ 2) (Eventually.of_forall hbound_ω)
  -- `ω ↦ ∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI` is `Integrable` on `μ`
  have hpoly_outer_int : Integrable (fun ω ↦ ∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI) μ := by
    simp_rw [hpoly_eval]
    have h1 := integrable_const (μ := μ) (ε * A₁)
    have h2 : Integrable (fun ω ↦ Θ ε ω * B₁) μ := hΘ_int.mul_const B₁
    have h3 := integrable_const (μ := μ) ((1 / 2) * ε ^ 2 * A₂)
    have h4 : Integrable (fun ω ↦ ε * Θ ε ω * B₂) μ := by
      simpa only [mul_assoc] using (hΘ_int.mul_const B₂).const_mul ε
    have h5 : Integrable (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) μ := by
      simpa only [mul_assoc] using (hΘ_sq_int.mul_const C₂).const_mul (1 / 2)
    exact (h1.add h2).add ((h3.add h4).add h5)
  -- Hence `ω ↦ ∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI` is `Integrable` on `μ` and we can integrate
  -- `hω_split`
  have hrem_outer_int : Integrable (fun ω ↦ ∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI) μ :=
    (hdiff_outer_int.sub hpoly_outer_int).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; linarith [hω_split ω])
  have hint_diff_eq : (∫ ω, ∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI ∂μ) =
      (∫ ω, ∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI ∂μ) +
        (∫ ω, ∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI ∂μ) := by
    rw [← integral_add
      (f := fun ω ↦ ∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI)
      (g := fun ω ↦ ∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI) hpoly_outer_int hrem_outer_int]
    exact integral_congr_ae (Eventually.of_forall hω_split)
  have hint_poly_eq : (∫ ω, ∫ x, ∫ x', F_poly ω x x' ∂νI ∂νI ∂μ) =
      ε * A₁ + (1 / 2) * ε ^ 2 * A₂ + (1 / 2) * (ε * ζ) * C₂ := by
    simp_rw [hpoly_eval]
    have h1 := integrable_const (μ := μ) (ε * A₁)
    have h2 : Integrable (fun ω ↦ Θ ε ω * B₁) μ := hΘ_int.mul_const B₁
    have h3 := integrable_const (μ := μ) ((1 / 2) * ε ^ 2 * A₂)
    have h4 : Integrable (fun ω ↦ ε * Θ ε ω * B₂) μ := by
      simpa only [mul_assoc] using (hΘ_int.mul_const B₂).const_mul ε
    have h5 : Integrable (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) μ := by
      simpa only [mul_assoc] using (hΘ_sq_int.mul_const C₂).const_mul (1 / 2)
    rw [integral_add
        (f := fun ω ↦ ε * A₁ + Θ ε ω * B₁)
        (g := fun ω ↦ (1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂ + (1 / 2) * Θ ε ω ^ 2 * C₂)
        (h1.add h2) ((h3.add h4).add h5),
      integral_add (f := fun _ ↦ ε * A₁) (g := fun ω ↦ Θ ε ω * B₁) h1 h2,
      integral_add (f := fun ω ↦ (1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂)
        (g := fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) (h3.add h4) h5,
      integral_add (f := fun _ ↦ (1 / 2) * ε ^ 2 * A₂) (g := fun ω ↦ ε * Θ ε ω * B₂) h3 h4,
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul,
      integral_mul_const, hΘ_mean, zero_mul, add_zero,
      show (fun ω ↦ ε * Θ ε ω * B₂) = fun ω ↦ ε * (Θ ε ω * B₂) by ext ω; ring,
      integral_const_mul, integral_mul_const, hΘ_mean, zero_mul, mul_zero, add_zero,
      show (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) = fun ω ↦ (1 / 2) * (Θ ε ω ^ 2 * C₂) by
        ext ω; ring,
      integral_const_mul, integral_mul_const, hΘ_var]
    ring
  rw [boltzmannTruthCollision_def]
  change (1 / (cT * ε)) * (∫ ω, ∫ x, ∫ x', F_diff ω x x' ∂νI ∂νI ∂μ) = _
  rw [hint_diff_eq, hint_poly_eq, fokkerPlanckTruthWeak_def, boltzmannRemainderTruth_def]
  have hrem_eq : (∫ ω, ∫ x, ∫ x', F_rem ω x x' ∂νI ∂νI ∂μ) =
      ∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
        (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x -
          truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x -
          (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) * fT x * fT x'
        ∂volume ∂volume ∂μ := by
    congr 1 with ω; congr 1 with x; congr 1 with x'
    dsimp only [F_rem, taylorRem2]; rw [binaryTruthUpdate_sub_self]
  rw [hrem_eq]
  have hε0 : ε ≠ 0 := hε.ne'
  change (1 / (cT * ε)) * (ε * A₁ + (1 / 2) * ε ^ 2 * A₂ + (1 / 2) * (ε * ζ) * C₂ +
      ∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
        (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x -
          truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x -
          (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) * fT x * fT x'
        ∂volume ∂volume ∂μ) =
    (1 / cT) * A₁ + (ζ / (2 * cT)) * C₂ + (ε / (2 * cT)) * A₂ +
      (1 / (cT * ε)) * ∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
        (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x -
          truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x -
          (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) * fT x * fT x'
        ∂volume ∂volume ∂μ
  field_simp [hcT, hε0]; ring

/-- Weak convergence (`ε → 0⁺`) of the rescaled truth-teller Boltzmann collision operator to the
weak Fokker–Planck operator `fokkerPlanckTruthWeak` (`eq:interactint`, `main.tex:734, 779`). -/
theorem boltzmannTruthCollision_tendsto_fokkerPlanckWeak
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {cT ζ C_noise : ℝ}
    (hδ0 : 0 < δ) (hcT : 0 < cT) (hζ : 0 < ζ)
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x = 1)
    (hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hΘ_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (Θ ε) μ)
    (hΘ_mean : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ∂μ = 0)
    (hΘ_var : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    Tendsto (fun ε : ℝ ↦ boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (cT * ε)) ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT)) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0
  have hφ_cont : ContinuousOn φ opinionInterval := HasDerivAt.continuousOn hφ
  have hφ'_cont : ContinuousOn φ' opinionInterval := HasDerivAt.continuousOn hφ'
  have hφ''_cont : ContinuousOn φ'' opinionInterval := hHolder.continuousOn hδ0
  obtain ⟨_, _, hR1_lim⟩ := prop_R2tozero_truth μ hδ0 hcT hζ hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppT hmom_int hmom
  let C_corr : ℝ := (1 / (2 * cT)) * ∫ x in opinionInterval,
    (∫ x' in opinionInterval, (P x * (x' - x)) ^ 2 * fT x') * φ'' x * fT x
  have hcongr : (fun ε : ℝ ↦ boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (cT * ε)) ε) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT + ε * C_corr +
        boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    obtain ⟨h1, h2⟩ :=
      integrable_rpow_implies_integrable_one_and_sq hδR (hΘ_ae ε hε) (hmom_int ε hε)
    rw [boltzmannTruthCollision_eq_fokkerPlanckWeak_add μ hε.1 hcT.ne' hP_meas hD_meas hP hD
      hφ_cont hφ'_cont hφ''_cont hfT_int hfT_mass (hsuppT ε hε) h1 (hΘ_mean ε hε) h2
      (hΘ_var ε hε)]
    dsimp only [C_corr]; ring
  refine Tendsto.congr' hcongr.symm ?_
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousWithinAt
  simpa only [zero_mul, add_zero] using
    ((tendsto_const_nhds.add (hid.mul_const C_corr)).add hR1_lim)

end Papers.arxiv_2512_11617
