module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2510_11082.DiscreteMechanics

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Integrals and Fractional Derivatives (Section 3.1)

Formalization of Section 3.1 ("Fractional Integrals and Fractional Derivatives") of Belgacem,
Ober-Blöbaum, and Jiménez (`arXiv:2510.11082v1`), proved under standard Lean axioms:
1. Left and right Riemann–Liouville fractional integrals (`α ≥ 0`), left/right semigroup laws
   (`\label{Aditive}`), and fractional integral integration by parts (`\label{IntegrationByParts}`).
2. Left and right Riemann–Liouville fractional derivatives, integer-order specialization, Caputo
   equivalence under vanishing boundary values (`\label{caputo}`), linearity, and continuity.
3. Fractional derivative composition (`\label{Aditive2}`, eq. `(22b)`) for `0 < α < 1` and
   `C^2([0, T])` curves, endpoint-separated `L^1` integrability of
   `⟪D^α_- x, D^α_+ y⟫_ℝ`, and fractional derivative integration by parts
   (`\label{IntegrationByParts2}`, eq. `(22a)`) for `C^1` variations vanishing at `0` and `T`.

## Main declarations

* Fractional integrals (Section 3.1):
  `Papers.«arxiv-2510.11082».leftFracIntegral`,
  `Papers.«arxiv-2510.11082».rightFracIntegral`,
  `Papers.«arxiv-2510.11082».leftFracIntegral_comp`,
  `Papers.«arxiv-2510.11082».rightFracIntegral_comp`,
  `Papers.«arxiv-2510.11082».integral_inner_leftFracIntegral_eq`.
* Fractional derivatives, composition, and IBP (Section 3.1):
  `Papers.«arxiv-2510.11082».leftFracDeriv`,
  `Papers.«arxiv-2510.11082».rightFracDeriv`,
  `Papers.«arxiv-2510.11082».leftFracDeriv_nat`,
  `Papers.«arxiv-2510.11082».rightFracDeriv_nat`,
  `Papers.«arxiv-2510.11082».leftFracDeriv_eq_caputo_of_vanish`,
  `Papers.«arxiv-2510.11082».leftFracDeriv_one_add_smul`,
  `Papers.«arxiv-2510.11082».rightFracDeriv_one_add_smul`,
  `Papers.«arxiv-2510.11082».continuousOn_leftFracDeriv_one_Ioo`,
  `Papers.«arxiv-2510.11082».continuousOn_rightFracDeriv_one_Ioo`,
  `Papers.«arxiv-2510.11082».continuousOn_leftFracDeriv_one_Ico_of_vanish`,
  `Papers.«arxiv-2510.11082».continuousOn_leftFracDeriv_one_Icc_of_vanish`,
  `Papers.«arxiv-2510.11082».leftFracDeriv_comp_leftFracDeriv_eq`,
  `Papers.«arxiv-2510.11082».rightFracDeriv_comp_rightFracDeriv_eq`,
  `Papers.«arxiv-2510.11082».intervalIntegrable_inner_leftFracDeriv_rightFracDeriv`,
  `Papers.«arxiv-2510.11082».integral_inner_leftFracDeriv_eq_rightFracDeriv`,
  `Papers.«arxiv-2510.11082».integral_inner_rightFracDeriv_eq_leftFracDeriv`.

## Source correspondence

Read against `main_RKCQ.tex` (`arXiv:2510.11082v1`), Section 3.1
(`\label{RLInt}`, `\label{FracIntProperties}`, `\label{RLDer}`, `\label{FracDerProperties}`,
`\label{caputo}`, lines 267–318):

* `\label{RLInt}` (eqs. `(18a)`–`(18b)`): `leftFracIntegral`, `rightFracIntegral`.
* `\label{FracIntProperties}` (eqs. `(19a)`–`(19b)`): `integral_inner_leftFracIntegral_eq`,
  `leftFracIntegral_comp`, `rightFracIntegral_comp`.
* `\label{RLDer}` (eqs. `(20a)`–`(20b)`): `leftFracDeriv`, `rightFracDeriv`,
  `leftFracDeriv_nat`, `rightFracDeriv_nat`.
* `\label{FracDerProperties}` (eqs. `(22a)`–`(22b)`):
  `integral_inner_leftFracDeriv_eq_rightFracDeriv`,
  `integral_inner_rightFracDeriv_eq_leftFracDeriv`,
  `leftFracDeriv_comp_leftFracDeriv_eq`, `rightFracDeriv_comp_rightFracDeriv_eq`.
* `\label{caputo}` (eq. `(23)`): `leftFracDeriv_eq_caputo_of_vanish`.
-/

public section

namespace Papers.arxiv_2510_11082

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

/-! ### 1. Left and Right Riemann–Liouville Fractional Integrals (Section 3.1) -/

section FractionalIntegrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left Riemann–Liouville fractional integral `J^α_- f(t)` on `[0, T]` with `J^0_- f = f`. -/
noncomputable def leftFracIntegral (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = 0 then f t else riemannLiouvilleIntegral α 0 f t

/-- Unfolding lemma for `leftFracIntegral`. -/
theorem leftFracIntegral_def (α : ℝ) (f : ℝ → E) (t : ℝ) :
    leftFracIntegral α f t = if α = 0 then f t else riemannLiouvilleIntegral α 0 f t := by
  rw [leftFracIntegral]

@[simp, grind =] theorem leftFracIntegral_zero_order (f : ℝ → E) (t : ℝ) :
    leftFracIntegral 0 f t = f t := by simp [leftFracIntegral_def]

@[simp, grind =] theorem leftFracIntegral_of_ne_zero {α : ℝ} (hα : α ≠ 0) (f : ℝ → E) (t : ℝ) :
    leftFracIntegral α f t = riemannLiouvilleIntegral α 0 f t := by simp [leftFracIntegral_def, hα]

/-- Right Riemann–Liouville fractional integral `J^α_+ f(t)` on `[0, T]` with `J^0_+ f = f`. -/
noncomputable def rightFracIntegral (α T : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = 0 then f t else riemannLiouvilleIntegralRight α T f t

/-- Unfolding lemma for `rightFracIntegral`. -/
theorem rightFracIntegral_def (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightFracIntegral α T f t =
      if α = 0 then f t else riemannLiouvilleIntegralRight α T f t := by
  rw [rightFracIntegral]

@[simp, grind =] theorem rightFracIntegral_zero_order (T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightFracIntegral 0 T f t = f t := by simp [rightFracIntegral_def]

@[simp, grind =] theorem rightFracIntegral_of_ne_zero {α : ℝ} (hα : α ≠ 0) (T : ℝ) (f : ℝ → E)
    (t : ℝ) : rightFracIntegral α T f t = riemannLiouvilleIntegralRight α T f t := by
  simp [rightFracIntegral_def, hα]

variable [CompleteSpace E]

/-- Left-sided semigroup property `J^α_- (J^β_- f) t = J^{α + β}_- f t` for `α, β > 0`. -/
theorem leftFracIntegral_comp {α β T t : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    leftFracIntegral α (leftFracIntegral β f) t = leftFracIntegral (α + β) f t := by
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  rw [leftFracIntegral_of_ne_zero hα.ne', leftFracIntegral_of_ne_zero hαβ]
  have hcongr : EqOn (leftFracIntegral β f) (riemannLiouvilleIntegral β 0 f) (Ioo 0 t) :=
    fun s _ ↦ leftFracIntegral_of_ne_zero hβ.ne' f s
  rw [riemannLiouvilleIntegral_congr hcongr]
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hf ht

/-- Right-sided semigroup property `J^α_+ (J^β_+ f) t = J^{α + β}_+ f t` for `α, β > 0`. -/
theorem rightFracIntegral_comp {α β T t : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    rightFracIntegral α T (rightFracIntegral β T f) t = rightFracIntegral (α + β) T f t := by
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  rw [rightFracIntegral_of_ne_zero hα.ne', rightFracIntegral_of_ne_zero hαβ]
  have hcongr : EqOn (rightFracIntegral β T f) (riemannLiouvilleIntegralRight β T f) (Ioo t T) :=
    fun s _ ↦ rightFracIntegral_of_ne_zero hβ.ne' T f s
  rw [riemannLiouvilleIntegralRight_congr hcongr,
    riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 T _ t, zero_add]
  have hcongr2 : EqOn (fun s ↦ riemannLiouvilleIntegralRight β T f (T - s))
      (riemannLiouvilleIntegral β 0 (fun u ↦ f (T - u))) (Ioo 0 (T - t)) := fun s _ ↦ by
    dsimp only
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub β 0 T f (T - s), zero_add, sub_sub_cancel]
  rw [riemannLiouvilleIntegral_congr hcongr2, riemannLiouvilleIntegralRight_eq_left_comp_sub _ 0 T,
    zero_add]
  have hf_rev : ContinuousOn (fun u ↦ f (T - u)) (Icc 0 T) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hf_rev
    ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩

end FractionalIntegrals

section FractionalIntegralIBP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrableOn_sub_rpow_Ioo {p T : ℝ} (hT : 0 < T) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ (T - t) ^ p) (Ioo 0 T) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  simpa using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hp).comp_sub_left T).symm

/-- Unified Fubini fractional integration by parts for `f` continuous on `(0, T)` with an
endpoint-integrable bound `‖f t‖ ≤ C * (T - t)^(-β)` (`β < 1`) and `g` continuous on `[0, T]`. -/
private lemma integral_inner_rlIntegral_eq_right_of_rpow_bound [CompleteSpace E]
    {α β T C : ℝ} {f g : ℝ → E} (hα : 0 < α) (hβ : β < 1) (hT : 0 < T) (hC : 0 ≤ C)
    (hf_cont : ContinuousOn f (Ioo 0 T)) (hf_bound : ∀ t ∈ Ioo 0 T, ‖f t‖ ≤ C * (T - t) ^ (-β))
    (hg : ContinuousOn g (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ⟪f t, riemannLiouvilleIntegral α 0 g t⟫_ℝ) =
      ∫ τ in (0 : ℝ)..T, ⟪riemannLiouvilleIntegralRight α T f τ, g τ⟫_ℝ := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hΓα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hΓ1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ)
  have hΓsum : 0 < Real.Gamma (α + (1 - β)) := Real.Gamma_pos_of_pos (by linarith)
  set M : ℝ := C * max Mg 0 / Real.Gamma α
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC (le_max_right _ _)) hΓα.le
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hdomSet : MeasurableSet ((Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter hset
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * ⟪f p.1, g p.2⟫_ℝ else 0
  have hbeta_int : ∀ τ ∈ Ioo 0 T,
      (∫ t in Ioo τ T, (t - τ) ^ (α - 1) * (T - t) ^ (-β)) =
        Real.Gamma α * Real.Gamma (1 - β) / Real.Gamma (α + (1 - β)) * (T - τ) ^ (α - β) := by
    intro τ hτ
    have hsc := riemannLiouvilleIntegral_sub_rpow (a := τ) (x := T) (sub_pos.mpr hβ)
      (by linarith : -1 < α - 1) hτ.2
    rw [riemannLiouvilleIntegral_def] at hsc
    have hcongr : EqOn (fun t ↦ (t - τ) ^ (α - 1) * (T - t) ^ (-β))
        (fun t ↦ Real.Gamma (1 - β) *
          (((T - t) ^ (1 - β - 1) / Real.Gamma (1 - β)) • (t - τ) ^ (α - 1))) (Ioo τ T) :=
      fun t _ ↦ by
        simp only [smul_eq_mul, show (1 : ℝ) - β - 1 = -β by ring]
        field_simp [hΓ1β.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hsc,
      show α - 1 + 1 = α by ring, show 1 - β + (α - 1) + 1 = α + (1 - β) by ring,
      show 1 - β + (α - 1) = α - β by ring]
    ring
  have hslice_int : ∀ τ ∈ Ioo 0 T,
      IntegrableOn (fun t : ℝ ↦ (t - τ) ^ (α - 1) * (T - t) ^ (-β)) (Ioo τ T) := fun τ hτ ↦ by
    have hsc := riemannLiouvilleIntegrable_sub_rpow (sub_pos.mpr hβ) (by linarith : -1 < α - 1) τ T
    rw [riemannLiouvilleIntegrable_iff] at hsc
    exact IntegrableOn.congr_fun (hsc.const_mul (Real.Gamma (1 - β))) (fun t _ ↦ by
      simp only [smul_eq_mul, show (1 : ℝ) - β - 1 = -β by ring]; field_simp [hΓ1β.ne'])
      measurableSet_Ioo
  have hint_F : IntegrableOn F (Ioo 0 T ×ˢ Ioo 0 T) := by
    have hmeasF : AEStronglyMeasurable F (volume.restrict (Ioo 0 T ×ˢ Ioo 0 T)) := by
      have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * ⟪f p.1, g p.2⟫_ℝ)
          ((Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) := by
        refine (((continuous_fst.sub continuous_snd).continuousOn.rpow_const
          fun (p : ℝ × ℝ) (hp : p ∈ (Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) ↦
            Or.inl (sub_ne_zero.mpr hp.2.ne')).div_const _).mul ?_
        exact (hf_cont.comp continuous_fst.continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ (Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) ↦
              hp.1.1).inner (𝕜 := ℝ)
          (hg.comp continuous_snd.continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ (Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) ↦
              Ioo_subset_Icc_self hp.1.2)
      have hind : F = {p : ℝ × ℝ | p.2 < p.1}.indicator
          (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * ⟪f p.1, g p.2⟫_ℝ) := rfl
      rw [hind, aestronglyMeasurable_indicator_iff hset, Measure.restrict_restrict hset, inter_comm]
      exact hcont.aestronglyMeasurable hdomSet
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦
        if p.2 < p.1 then M * ((p.1 - p.2) ^ (α - 1) * (T - p.1) ^ (-β)) else 0)
        (Ioo 0 T ×ˢ Ioo 0 T) := by
      rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
      refine (integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
      · rw [Measure.prod_restrict]
        have hcont2 : ContinuousOn
            (fun p : ℝ × ℝ ↦ M * ((p.1 - p.2) ^ (α - 1) * (T - p.1) ^ (-β)))
            ((Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) :=
          continuousOn_const.mul
            (((continuous_fst.sub continuous_snd).continuousOn.rpow_const
                fun (p : ℝ × ℝ) (hp : p ∈ (Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) ↦
                  Or.inl (sub_ne_zero.mpr hp.2.ne')).mul
              ((continuous_const.sub continuous_fst).continuousOn.rpow_const
                fun (p : ℝ × ℝ) (hp : p ∈ (Ioo 0 T ×ˢ Ioo 0 T) ∩ {p : ℝ × ℝ | p.2 < p.1}) ↦
                  Or.inl (sub_ne_zero.mpr hp.1.1.2.ne')))
        have hind2 : (fun p : ℝ × ℝ ↦
            if p.2 < p.1 then M * ((p.1 - p.2) ^ (α - 1) * (T - p.1) ^ (-β)) else 0) =
            {p : ℝ × ℝ | p.2 < p.1}.indicator
              (fun p : ℝ × ℝ ↦ M * ((p.1 - p.2) ^ (α - 1) * (T - p.1) ^ (-β))) := rfl
        rw [hind2, aestronglyMeasurable_indicator_iff hset, Measure.restrict_restrict hset,
          inter_comm]
        exact hcont2.aestronglyMeasurable (μ := volume.prod volume) hdomSet
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        refine IntegrableOn.congr_fun
          ((IntegrableOn.integrable_indicator ((hslice_int τ hτ).const_mul M)
            measurableSet_Ioo).integrableOn)
          (fun t ht ↦ ?_) measurableSet_Ioo
        by_cases hτt : τ < t <;> simp [Set.indicator, ht.2, hτt]
      · have hval : ∀ τ ∈ Ioo 0 T,
            (∫ t in Ioo 0 T, ‖if τ < t then M * ((t - τ) ^ (α - 1) * (T - t) ^ (-β)) else 0‖) =
              (M * (Real.Gamma α * Real.Gamma (1 - β) / Real.Gamma (α + (1 - β)))) *
                (T - τ) ^ (α - β) := fun τ hτ ↦ by
          have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
          have hcongr : EqOn
              (fun t ↦ ‖if τ < t then M * ((t - τ) ^ (α - 1) * (T - t) ^ (-β)) else 0‖)
              ((Ioo τ T).indicator (fun t ↦ M * ((t - τ) ^ (α - 1) * (T - t) ^ (-β))))
              (Ioo 0 T) := fun t ht ↦ by
            by_cases hτt : τ < t
            · simp only [Set.indicator, mem_Ioo, hτt, ht.2, and_self, ↓reduceIte,
                Real.norm_of_nonneg (mul_nonneg hM (mul_nonneg
                  (Real.rpow_nonneg (sub_nonneg.mpr hτt.le) _)
                  (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)))]
            · simp [Set.indicator, hτt]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
            setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
            integral_const_mul, hbeta_int τ hτ, mul_assoc]
        exact IntegrableOn.congr_fun
          ((integrableOn_sub_rpow_Ioo hT (by linarith : (-1 : ℝ) < α - β)).const_mul _)
          (fun τ hτ ↦ (hval τ hτ).symm) measurableSet_Ioo
    refine hdom.mono' hmeasF ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    dsimp only [F]
    by_cases hlt : p.2 < p.1
    · simp only [hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _), abs_of_pos hΓα]
      have h1 : ‖f p.1‖ ≤ C * (T - p.1) ^ (-β) := hf_bound p.1 hp.1
      have h2 : ‖g p.2‖ ≤ max Mg 0 := (hMg p.2 (Ioo_subset_Icc_self hp.2)).trans (le_max_left _ _)
      have h3 : |⟪f p.1, g p.2⟫_ℝ| ≤ C * (T - p.1) ^ (-β) * max Mg 0 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _)))
      calc (p.1 - p.2) ^ (α - 1) / Real.Gamma α * |⟪f p.1, g p.2⟫_ℝ|
          ≤ (p.1 - p.2) ^ (α - 1) / Real.Gamma α * (C * (T - p.1) ^ (-β) * max Mg 0) :=
            mul_le_mul_of_nonneg_left h3
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _) hΓα.le)
        _ = M * ((p.1 - p.2) ^ (α - 1) * (T - p.1) ^ (-β)) := by dsimp only [M]; ring
    · simp [hlt]
  have hL : (∫ t in (0 : ℝ)..T, ⟪f t, riemannLiouvilleIntegral α 0 g t⟫_ℝ) =
      ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, F (t, τ) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [riemannLiouvilleIntegral_def]
    have hg_int : IntegrableOn (fun τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • g τ) (Ioo 0 t) :=
      (hg.mono (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable hα
    change (innerSL ℝ (f t)) (∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) • g τ) = _
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (f t)) hg_int]
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hcongr : EqOn (fun τ ↦ (innerSL ℝ (f t)) (((t - τ) ^ (α - 1) / Real.Gamma α) • g τ))
        ((Ioo 0 t).indicator (fun τ ↦ F (t, τ))) (Ioo 0 t) := fun τ hτ ↦ by
      simp [Set.indicator, F, hτ.1, hτ.2, innerSL_apply_apply]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_self]
    symm
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    by_cases hτt : τ < t <;> simp [Set.indicator, F, hτ.1, hτt]
  have hR : (∫ τ in (0 : ℝ)..T, ⟪riemannLiouvilleIntegralRight α T f τ, g τ⟫_ℝ) =
      ∫ τ in Ioo 0 T, ∫ t in Ioo 0 T, F (t, τ) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [riemannLiouvilleIntegralRight_def]
    have hf_int : IntegrableOn (fun t ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • f t) (Ioo τ T) := by
      have haesm : AEStronglyMeasurable
          (fun t ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • f t) (volume.restrict (Ioo τ T)) := by
        refine (ContinuousOn.div_const (ContinuousOn.rpow_const
          (continuous_id.sub continuous_const).continuousOn
          fun (t : ℝ) (ht : t ∈ Ioo τ T) ↦ Or.inl (sub_ne_zero.mpr ht.1.ne'))
          _).aestronglyMeasurable measurableSet_Ioo |>.smul
          ((hf_cont.mono (Ioo_subset_Ioo_left hτ.1.le)).aestronglyMeasurable measurableSet_Ioo)
      refine ((hslice_int τ hτ).const_mul (C / Real.Gamma α)).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _), abs_of_pos hΓα]
      calc (t - τ) ^ (α - 1) / Real.Gamma α * ‖f t‖
          ≤ (t - τ) ^ (α - 1) / Real.Gamma α * (C * (T - t) ^ (-β)) :=
            mul_le_mul_of_nonneg_left (hf_bound t ⟨hτ.1.trans ht.1, ht.2⟩)
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _) hΓα.le)
        _ = C / Real.Gamma α * ((t - τ) ^ (α - 1) * (T - t) ^ (-β)) := by ring
    have hadj : ⟪∫ t in Ioo τ T, ((t - τ) ^ (α - 1) / Real.Gamma α) • f t, g τ⟫_ℝ =
        (innerSL ℝ (g τ)) (∫ t in Ioo τ T, ((t - τ) ^ (α - 1) / Real.Gamma α) • f t) := by
      rw [innerSL_apply_apply, real_inner_comm]
    rw [hadj, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (g τ)) hf_int]
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    have hcongr : EqOn (fun t ↦ (innerSL ℝ (g τ)) (((t - τ) ^ (α - 1) / Real.Gamma α) • f t))
        ((Ioo τ T).indicator (fun t ↦ F (t, τ))) (Ioo τ T) := fun t ht ↦ by
      simp [Set.indicator, F, ht.1, ht.2, innerSL_apply_apply, real_inner_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_self]
    symm
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    by_cases hτt : τ < t <;> simp [Set.indicator, F, ht.2, hτt]
  rw [hL, hR]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_F
  exact MeasureTheory.integral_integral_swap hint_F

/-- Fractional integration by parts on `[0, T]` (`\label{IntegrationByParts}`):
`∫ t in 0..T, ⟪f t, J^α_- g t⟫_ℝ = ∫ t in 0..T, ⟪J^α_+ f t, g t⟫_ℝ` for `0 < α`, `0 ≤ T`,
and continuous `f, g : ℝ → E` on `[0, T]`. -/
theorem integral_inner_leftFracIntegral_eq [CompleteSpace E] {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {f g : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ⟪f t, leftFracIntegral α g t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪rightFracIntegral α T f t, g t⟫_ℝ := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmain := integral_inner_rlIntegral_eq_right_of_rpow_bound hα (β := 0) zero_lt_one hTpos
    (le_max_right Mf 0) (hf.mono Ioo_subset_Icc_self) (fun t ht ↦ by
      simpa using (hMf t (Ioo_subset_Icc_self ht)).trans (le_max_left Mf 0)) hg
  have hL : (∫ t in (0 : ℝ)..T, ⟪f t, leftFracIntegral α g t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪f t, riemannLiouvilleIntegral α 0 g t⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [leftFracIntegral_of_ne_zero hα.ne']
  have hR : (∫ t in (0 : ℝ)..T, ⟪rightFracIntegral α T f t, g t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegralRight α T f t, g t⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [rightFracIntegral_of_ne_zero hα.ne']
  rw [hL, hR, hmain]

end FractionalIntegralIBP

/-! ### 2. Left and Right Riemann–Liouville Fractional Derivatives (Section 3.1) -/

section FractionalDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left Riemann–Liouville fractional derivative `D^α_- f(t)` of order `α` with ceiling `n`
(`n - 1 ≤ α < n`) on `[0, T]`. -/
noncomputable def leftFracDeriv (n : ℕ) (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleDerivOrder n α 0 f t

/-- Unfolding lemma for `leftFracDeriv`. -/
theorem leftFracDeriv_def (n : ℕ) (α : ℝ) (f : ℝ → E) (t : ℝ) :
    leftFracDeriv n α f t = riemannLiouvilleDerivOrder n α 0 f t := by rw [leftFracDeriv]

/-- Right Riemann–Liouville fractional derivative `D^α_+ f(t)` of order `α` with ceiling `n`
(`n - 1 ≤ α < n`) on `[0, T]`. -/
noncomputable def rightFracDeriv (n : ℕ) (α T : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleDerivRightOrder n α T f t

/-- Unfolding lemma for `rightFracDeriv`. -/
theorem rightFracDeriv_def (n : ℕ) (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightFracDeriv n α T f t = riemannLiouvilleDerivRightOrder n α T f t := by
  rw [rightFracDeriv]

variable [CompleteSpace E]

/-- For integer order `α = n` (`n : ℕ`), `D^n_- f(t) = f^{(n)}(t)` on `(0, T)` with the unique
Definition 3.2 ceiling `m = n + 1` (`m - 1 ≤ n < m`). -/
theorem leftFracDeriv_nat {n : ℕ} {T t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    leftFracDeriv (n + 1) n f t = iteratedDeriv n f t := by
  rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_def,
    show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = ((1 : ℕ) : ℝ) by push_cast; ring,
    iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
    ← iteratedDeriv_eq_iterate]
  have hev : iteratedDeriv 1 (riemannLiouvilleIntegral ((1 : ℕ) : ℝ) 0 f) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact iteratedDeriv_riemannLiouvilleIntegral_nat le_rfl hf hs
  rw [hev.iteratedDeriv_eq n]

/-- For integer order `α = n` (`n : ℕ`), `D^n_+ f(t) = (-1)^n f^{(n)}(t)` on `(0, T)` with the
unique Definition 3.2 ceiling `m = n + 1` (`m - 1 ≤ n < m`). -/
theorem rightFracDeriv_nat {n : ℕ} {T t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    rightFracDeriv (n + 1) n T f t = (-1 : ℝ) ^ n • iteratedDeriv n f t := by
  rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub (n + 1) n 0 T,
    zero_add]
  have hf_rev : ContinuousOn (fun s ↦ f (T - s)) (Icc 0 T) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  have ht_rev : T - t ∈ Ioo 0 T := ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩
  have hleft := leftFracDeriv_nat (n := n) hf_rev ht_rev
  rw [leftFracDeriv_def] at hleft
  rw [hleft, iteratedDeriv_comp_const_sub]; simp

/-- Relation between left Riemann–Liouville and Caputo fractional derivatives (`\label{caputo}`):
when `f^{(k)}(0) = 0` for all `k < n`, `D^α_- f(t) = {}^C D^α_- f(t)` on `(0, T)`. -/
theorem leftFracDeriv_eq_caputo_of_vanish {n : ℕ} (hn : 1 ≤ n) {α T t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ht : t ∈ Ioo 0 T)
    {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc 0 T))
    (hzero : ∀ k < n, iteratedDerivWithin k f (Icc 0 T) 0 = 0) :
    leftFracDeriv n α f t = caputoDerivOrder n α 0 f t :=
  riemannLiouvilleDerivOrder_eq_caputoDerivOrder_within_of_eq_zero hn hα_lo hα_hi ht hf hzero

end FractionalDerivatives

/-! ### 3. Regularity, Composition (`\label{Aditive2}`), and IBP (`\label{IntegrationByParts2}`) -/

section FractionalDerivRegularityAndComposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_Icc_rev {m : WithTop ℕ∞} {T : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ m f (Icc 0 T)) :
    ContDiffOn ℝ m (fun s ↦ f (T - s)) (Icc 0 T) :=
  hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ hs ↦
    ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩

variable [CompleteSpace E]

private lemma riemannLiouvilleIntegral_one_derivWithin {T y : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hy : y ∈ Icc 0 T) :
    riemannLiouvilleIntegral 1 0 (derivWithin f (Icc 0 T)) y = f y - f 0 := by
  rw [riemannLiouvilleIntegral_one]
  have hcongr : ∫ s in Ioo 0 y, derivWithin f (Icc 0 T) s = ∫ s in Ioo 0 y, deriv f s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hy.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc_right hy.2)) hy.1

private lemma norm_le_mul_sub_of_vanish_right {T M : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hfT : f T = 0)
    (hM : ∀ s ∈ Icc 0 T, ‖derivWithin f (Icc 0 T) s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ max M 0 * (T - t) := by
  have hftc : f T - f t = ∫ s in t..T, derivWithin f (Icc 0 T) s := by
    have hcongr : (∫ s in t..T, derivWithin f (Icc 0 T) s) = ∫ s in t..T, deriv f s := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)
    rw [hcongr]
    exact (intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf.mono (Icc_subset_Icc_left ht.1)) ht.2).symm
  rw [hfT, zero_sub] at hftc
  calc ‖f t‖ = ‖-f t‖ := (norm_neg _).symm
    _ = ‖∫ s in t..T, derivWithin f (Icc 0 T) s‖ := by rw [hftc]
    _ ≤ max M 0 * |T - t| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs
          exact (hM s ⟨ht.1.trans hs.1.le, hs.2⟩).trans (le_max_left M 0)
    _ = max M 0 * (T - t) := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- Explicit decomposition of `leftFracDeriv 1 α f` on `(0, T)` for `C^1([0, T])` curves. -/
theorem leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add {α T t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (ht : t ∈ Ioo 0 T) (hf : ContDiffOn ℝ 1 f (Icc 0 T)) :
    leftFracDeriv 1 α f t =
      riemannLiouvilleIntegral (1 - α) 0 (derivWithin f (Icc 0 T)) t +
        (t ^ (-α) / Real.Gamma (1 - α)) • f 0 := by
  rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_one,
    riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hf ht, sub_zero, caputoDeriv_def]
  congr 1
  exact riemannLiouvilleIntegral_congr fun s hs ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans ht.2))).symm

/-- Affine linearity of `leftFracDeriv 1 α` on `(0, T)` for `C^1([0, T])` curves. -/
theorem leftFracDeriv_one_add_smul {α T t : ℝ} {x δx : ℝ → E}
    (hα1 : α < 1) (ht : t ∈ Ioo 0 T)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hδ : ContDiffOn ℝ 1 δx (Icc 0 T)) (ε : ℝ) :
    leftFracDeriv 1 α (fun s ↦ x s + ε • δx s) t =
      leftFracDeriv 1 α x t + ε • leftFracDeriv 1 α δx t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hu := uniqueDiffOn_Icc hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsum : ContDiffOn ℝ 1 (fun s ↦ x s + ε • δx s) (Icc 0 T) := hx.add (hδ.const_smul ε)
  rw [leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hsum,
    leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hx,
    leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hδ]
  have hcongr : EqOn (derivWithin (fun s ↦ x s + ε • δx s) (Icc 0 T))
      (derivWithin x (Icc 0 T) + ε • derivWithin δx (Icc 0 T)) (Ioo 0 t) := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, (hs.2.trans ht.2).le⟩
    have hdx := (hx.differentiableOn one_ne_zero s hs_mem).hasDerivWithinAt
    have hdδ := ((hδ.differentiableOn one_ne_zero s hs_mem).hasDerivWithinAt).const_smul ε
    exact (hdx.add hdδ).derivWithin (hu s hs_mem)
  have hx_int : RiemannLiouvilleIntegrable (1 - α) 0 (derivWithin x (Icc 0 T)) t :=
    ((hx.continuousOn_derivWithin hu le_rfl).mono
      (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable h1α
  have hδ_int : RiemannLiouvilleIntegrable (1 - α) 0 (derivWithin δx (Icc 0 T)) t :=
    ((hδ.continuousOn_derivWithin hu le_rfl).mono
      (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable h1α
  rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_add hx_int (hδ_int.smul ε),
    riemannLiouvilleIntegral_const_smul, smul_add, smul_add, smul_comm]
  abel

/-- Affine linearity of `rightFracDeriv 1 α T` on `(0, T)` for `C^1([0, T])` curves. -/
theorem rightFracDeriv_one_add_smul {α T t : ℝ} {y δy : ℝ → E}
    (hα1 : α < 1) (ht : t ∈ Ioo 0 T)
    (hy : ContDiffOn ℝ 1 y (Icc 0 T)) (hδ : ContDiffOn ℝ 1 δy (Icc 0 T)) (ε : ℝ) :
    rightFracDeriv 1 α T (fun s ↦ y s + ε • δy s) t =
      rightFracDeriv 1 α T y t + ε • rightFracDeriv 1 α T δy t := by
  simp only [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T,
    zero_add, ← leftFracDeriv_def]
  exact leftFracDeriv_one_add_smul hα1 ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩
    (contDiffOn_Icc_rev hy) (contDiffOn_Icc_rev hδ) ε

/-- Continuity of `leftFracDeriv 1 α f` on `(0, T)` for `C^1([0, T])` curves. -/
theorem continuousOn_leftFracDeriv_one_Ioo {α T : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 T)) :
    ContinuousOn (leftFracDeriv 1 α f) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact continuousOn_empty _
  have hcont : ContinuousOn (fun t ↦
      riemannLiouvilleIntegral (1 - α) 0 (derivWithin f (Icc 0 T)) t +
        (t ^ (-α) / Real.Gamma (1 - α)) • f 0) (Ioo 0 T) :=
    ((continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hT.le
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)).mono
      Ioo_subset_Icc_self).add
      (((continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦
        Or.inl ht.1.ne').div_const _).smul continuousOn_const)
  exact hcont.congr fun t ht ↦
    leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hf

/-- Continuity of `rightFracDeriv 1 α T f` on `(0, T)` for `C^1([0, T])` curves. -/
theorem continuousOn_rightFracDeriv_one_Ioo {α T : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 T)) :
    ContinuousOn (rightFracDeriv 1 α T f) (Ioo 0 T) := by
  have heq : rightFracDeriv 1 α T f =
      fun t ↦ leftFracDeriv 1 α (fun s ↦ f (T - s)) (T - t) := funext fun t ↦ by
    rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T, zero_add,
      leftFracDeriv_def]
  rw [heq]
  exact (continuousOn_leftFracDeriv_one_Ioo hα1 (contDiffOn_Icc_rev hf)).comp
    (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩

/-- If `f ∈ C^1([0, T])` and `f 0 = 0`, then `D^α_- f(0) = 0` for `α < 1`. -/
theorem leftFracDeriv_one_zero_of_vanish {α T : ℝ} {f : ℝ → E}
    (hT : 0 < T) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf0 : f 0 = 0) :
    leftFracDeriv 1 α f 0 = 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΓ : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg_cont : ContinuousOn (derivWithin f (Icc 0 T)) (Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set C : ℝ := max M 0 / Real.Gamma (1 - α + 1)
  have hC : 0 ≤ C := div_nonneg (le_max_right M 0) hΓ.le
  have hbound_f : ∀ u ∈ Icc 0 T, ‖f u‖ ≤ max M 0 * u := fun u hu ↦ by
    have hftc := riemannLiouvilleIntegral_one_derivWithin hf hu
    rw [hf0, sub_zero, riemannLiouvilleIntegral_one] at hftc
    rw [← hftc]
    calc ‖∫ s in Ioo 0 u, derivWithin f (Icc 0 T) s‖
        ≤ ∫ s in Ioo 0 u, ‖derivWithin f (Icc 0 T) s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo 0 u, max M 0 := setIntegral_mono_on
          ((hg_cont.mono (Icc_subset_Icc_right hu.2)).norm.intervalIntegrable_of_Icc
            hu.1 |>.1.mono_set Ioo_subset_Ioc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo fun s hs ↦
            (hM s ⟨hs.1.le, hs.2.le.trans hu.2⟩).trans (le_max_left M 0)
      _ = max M 0 * u := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hu.1, sub_zero, mul_comm]
  have hd : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 f) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : riemannLiouvilleIntegral (1 - α) 0 f 0 = 0 := riemannLiouvilleIntegral_same _ _ _
    have ht_dom : Tendsto (fun s : ℝ ↦ C * |s| ^ (1 - α)) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun s : ℝ ↦ C * |s| ^ (1 - α)) (𝓝 (0 : ℝ)) (𝓝 (C * |0| ^ (1 - α))) :=
        (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr h1α.le)).tendsto 0
      simpa [abs_zero, Real.zero_rpow h1α.ne'] using ht0.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_dom)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with s hs_ne hsT
    rw [slope_def_module, h0, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · rw [riemannLiouvilleIntegral_of_le hs_neg.le, norm_zero, mul_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg s) _)
    · have hrl := norm_riemannLiouvilleIntegral_le (a := 0) (x := s) (f := f)
        (M := max M 0 * s) h1α hs_pos.le fun u hu ↦
          (hbound_f u ⟨hu.1.le, (hu.2.trans hsT).le⟩).trans
            (mul_le_mul_of_nonneg_left hu.2.le (le_max_right M 0))
      rw [sub_zero] at hrl
      calc |s|⁻¹ * ‖riemannLiouvilleIntegral (1 - α) 0 f s‖
          ≤ s⁻¹ * (max M 0 * s * s ^ (1 - α) / Real.Gamma (1 - α + 1)) := by
            rw [abs_of_pos hs_pos]
            exact mul_le_mul_of_nonneg_left hrl (inv_nonneg.mpr hs_pos.le)
        _ = C * |s| ^ (1 - α) := by
            rw [abs_of_pos hs_pos]; dsimp only [C]; field_simp [hs_pos.ne']
  rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_one, riemannLiouvilleDeriv_def, hd.deriv]

/-- Continuity of `leftFracDeriv 1 α f` on `[0, T)` when `f ∈ C^1([0, T])` and `f 0 = 0`. -/
theorem continuousOn_leftFracDeriv_one_Ico_of_vanish {α T : ℝ} {f : ℝ → E}
    (hT : 0 < T) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf0 : f 0 = 0) :
    ContinuousOn (leftFracDeriv 1 α f) (Ico 0 T) := by
  have hcont : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 (derivWithin f (Icc 0 T)))
      (Ico 0 T) :=
    (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hT.le
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)).mono Ico_subset_Icc_self
  refine hcont.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [leftFracDeriv_one_zero_of_vanish hT hα1 hf hf0, riemannLiouvilleIntegral_same]
  · rw [leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ⟨ht_pos, ht.2⟩ hf,
      hf0, smul_zero, add_zero]

/-- Continuity of `leftFracDeriv 1 α f` on `[0, T]` when `f ∈ C^1(ℝ)` and `f 0 = 0`. -/
theorem continuousOn_leftFracDeriv_one_Icc_of_vanish {α T : ℝ} {f : ℝ → E}
    (hT : 0 ≤ T) (hα1 : α < 1) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) :
    ContinuousOn (leftFracDeriv 1 α f) (Icc 0 T) :=
  (continuousOn_leftFracDeriv_one_Ico_of_vanish (T := T + 1) (by linarith) hα1
    hf.contDiffOn hf0).mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩

omit [CompleteSpace E] in
private lemma riemannLiouvilleIntegrable_rpow_smul {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (v : E) (y : ℝ) :
    RiemannLiouvilleIntegrable α 0 (fun t : ℝ ↦ t ^ β • v) y := by
  rw [riemannLiouvilleIntegrable_iff]
  have hsc := riemannLiouvilleIntegrable_sub_rpow hα hβ 0 y
  rw [riemannLiouvilleIntegrable_iff] at hsc
  exact IntegrableOn.congr_fun (hsc.smul_const v) (fun t _ ↦ by simp [smul_smul]) measurableSet_Ioo

private lemma riemannLiouvilleIntegral_rpow_smul {α β y : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (hy : 0 < y) (v : E) :
    riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ t ^ β • v) y =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * y ^ (α + β)) • v := by
  rw [riemannLiouvilleIntegral_def]
  have hcongr : EqOn (fun t : ℝ ↦ ((y - t) ^ (α - 1) / Real.Gamma α) • (t ^ β • v))
      (fun t : ℝ ↦ (((y - t) ^ (α - 1) / Real.Gamma α) * t ^ β) • v) (Ioo 0 y) :=
    fun t _ ↦ by dsimp only; rw [smul_smul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_smul_const]
  have hsc := riemannLiouvilleIntegral_sub_rpow (a := 0) hα hβ hy
  simp only [sub_zero, riemannLiouvilleIntegral_def, smul_eq_mul] at hsc
  rw [hsc]

private lemma c2_taylor_Icc {T s : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    f s = f 0 + s • derivWithin f (Icc 0 T) 0 +
      riemannLiouvilleIntegral 2 0 (derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T)) s := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with hT0 | hT
  · have hs0 : s = 0 := le_antisymm (hs.2.trans hT0.symm.le) hs.1
    subst hs0; simp [riemannLiouvilleIntegral_same]
  have hu := uniqueDiffOn_Icc hT
  set g₁ : ℝ → E := derivWithin f (Icc 0 T)
  set g₂ : ℝ → E := derivWithin g₁ (Icc 0 T)
  have hf1 : ContDiffOn ℝ 1 f (Icc 0 T) := hf.of_le one_le_two
  have hg₁ : ContDiffOn ℝ 1 g₁ (Icc 0 T) := hf.derivWithin hu (by norm_num)
  have hg₂ : ContinuousOn g₂ (Icc 0 T) := hg₁.continuousOn_derivWithin hu le_rfl
  have h1 := riemannLiouvilleIntegral_one_derivWithin hf1 hs
  have hg₁_eq : EqOn g₁ ((fun _ ↦ g₁ 0) + riemannLiouvilleIntegral 1 0 g₂) (Ioo 0 s) :=
    fun u hu_mem ↦ by
      have h2 := riemannLiouvilleIntegral_one_derivWithin hg₁ ⟨hu_mem.1.le, hu_mem.2.le.trans hs.2⟩
      dsimp only [Pi.add_apply]; rw [h2]; abel
  have hint1 : RiemannLiouvilleIntegrable 1 0 (fun _ : ℝ ↦ g₁ 0) s :=
    continuousOn_const.riemannLiouvilleIntegrable one_pos
  have hint2 : RiemannLiouvilleIntegrable 1 0 (riemannLiouvilleIntegral 1 0 g₂) s :=
    ((continuousOn_riemannLiouvilleIntegral one_pos hT.le hg₂).mono
      (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable one_pos
  rw [riemannLiouvilleIntegral_congr hg₁_eq, riemannLiouvilleIntegral_add hint1 hint2,
    riemannLiouvilleIntegral_const one_pos hs.1 (g₁ 0),
    riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_pos hg₂ hs] at h1
  norm_num at h1
  rw [← sub_add_cancel (f s) (f 0), ← h1]
  abel

private lemma leftFracDeriv_one_eq_c2_decomp {α T t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (ht : t ∈ Ioo 0 T) (hf : ContDiffOn ℝ 2 f (Icc 0 T)) :
    leftFracDeriv 1 α f t =
      (t ^ (-α) / Real.Gamma (1 - α)) • f 0 +
      (t ^ (1 - α) / Real.Gamma (2 - α)) • derivWithin f (Icc 0 T) 0 +
      riemannLiouvilleIntegral (2 - α) 0
        (derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T)) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hu := uniqueDiffOn_Icc hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set g₁ : ℝ → E := derivWithin f (Icc 0 T)
  set g₂ : ℝ → E := derivWithin g₁ (Icc 0 T)
  have hg₁ : ContDiffOn ℝ 1 g₁ (Icc 0 T) := hf.derivWithin hu (by norm_num)
  have hg₂ : ContinuousOn g₂ (Icc 0 T) := hg₁.continuousOn_derivWithin hu le_rfl
  rw [leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht (hf.of_le one_le_two)]
  have hg₁_eq : EqOn g₁ ((fun _ ↦ g₁ 0) + riemannLiouvilleIntegral 1 0 g₂) (Ioo 0 t) :=
    fun u hu_mem ↦ by
      have h2 := riemannLiouvilleIntegral_one_derivWithin hg₁
        ⟨hu_mem.1.le, (hu_mem.2.trans ht.2).le⟩
      dsimp only [Pi.add_apply]; rw [h2]; abel
  have hint1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ g₁ 0) t :=
    continuousOn_const.riemannLiouvilleIntegrable h1α
  have hint2 : RiemannLiouvilleIntegrable (1 - α) 0 (riemannLiouvilleIntegral 1 0 g₂) t :=
    ((continuousOn_riemannLiouvilleIntegral one_pos hT.le hg₂).mono
      (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable h1α
  rw [riemannLiouvilleIntegral_congr hg₁_eq, riemannLiouvilleIntegral_add hint1 hint2,
    riemannLiouvilleIntegral_const h1α ht.1.le (g₁ 0),
    riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α one_pos hg₂ (Ioo_subset_Icc_self ht),
    sub_zero, show 1 - α + 1 = 2 - α by ring]
  abel

private lemma leftFracDeriv_two_mul_eq_c2_decomp {n2 : ℕ} {α T t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hn2_pos : 1 ≤ n2) (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (ht : t ∈ Ioo 0 T) (hf : ContDiffOn ℝ 2 f (Icc 0 T)) :
    leftFracDeriv n2 (2 * α) f t =
      ((1 - 2 * α) * t ^ (-2 * α) / Real.Gamma (2 - 2 * α)) • f 0 +
      (t ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • derivWithin f (Icc 0 T) 0 +
      riemannLiouvilleIntegral (2 - 2 * α) 0
        (derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T)) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hu := uniqueDiffOn_Icc hT
  have hβ : 0 < (n2 : ℝ) - 2 * α := sub_pos.mpr hn2_hi
  have h2α : 0 < 2 - 2 * α := by linarith
  have hn2_real : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast hn2_pos
  have hn2_cases : n2 = 1 ∨ n2 = 2 := by
    have hlt3 : n2 < 3 := by exact_mod_cast (by linarith : (n2 : ℝ) < 3)
    omega
  set g₁ : ℝ → E := derivWithin f (Icc 0 T)
  set g₂ : ℝ → E := derivWithin g₁ (Icc 0 T)
  have hg₂ : ContinuousOn g₂ (Icc 0 T) :=
    (hf.derivWithin hu (by norm_num)).continuousOn_derivWithin hu le_rfl
  set h_rem : ℝ → E := riemannLiouvilleIntegral (2 - 2 * α) 0 g₂
  have hh_rem : ContinuousOn h_rem (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral h2α hT.le hg₂
  have hΓ2_val : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hev : riemannLiouvilleIntegral ((n2 : ℝ) - 2 * α) 0 f =ᶠ[𝓝 t] fun y ↦
      ((y ^ ((n2 : ℝ) - 2 * α) / Real.Gamma ((n2 : ℝ) - 2 * α + 1)) • f 0 +
        (y ^ ((n2 : ℝ) - 2 * α + 1) / Real.Gamma ((n2 : ℝ) - 2 * α + 2)) • g₁ 0) +
      riemannLiouvilleIntegral (n2 : ℝ) 0 h_rem y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hsplit : EqOn f
        (((fun _ : ℝ ↦ f 0) + fun u : ℝ ↦ u ^ (1 : ℝ) • g₁ 0) +
          riemannLiouvilleIntegral 2 0 g₂) (Ioo 0 y) := fun u hu_mem ↦ by
      have h := c2_taylor_Icc hf ⟨hu_mem.1.le, (hu_mem.2.trans hy.2).le⟩
      simpa [Real.rpow_one] using h
    have hi0 : RiemannLiouvilleIntegrable ((n2 : ℝ) - 2 * α) 0 (fun _ : ℝ ↦ f 0) y :=
      continuousOn_const.riemannLiouvilleIntegrable hβ
    have hi1 : RiemannLiouvilleIntegrable ((n2 : ℝ) - 2 * α) 0
        (fun u : ℝ ↦ u ^ (1 : ℝ) • g₁ 0) y :=
      riemannLiouvilleIntegrable_rpow_smul hβ (by norm_num) (g₁ 0) y
    have hi2 : RiemannLiouvilleIntegrable ((n2 : ℝ) - 2 * α) 0
        (riemannLiouvilleIntegral 2 0 g₂) y :=
      ((continuousOn_riemannLiouvilleIntegral two_pos hT.le hg₂).mono
        (Icc_subset_Icc_right hy.2.le)).riemannLiouvilleIntegrable hβ
    have hrem_eq : riemannLiouvilleIntegral ((n2 : ℝ) - 2 * α + 2) 0 g₂ y =
        riemannLiouvilleIntegral (n2 : ℝ) 0 h_rem y := by
      rw [show (n2 : ℝ) - 2 * α + 2 = (n2 : ℝ) + (2 - 2 * α) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hn2_real h2α hg₂
          (Ioo_subset_Icc_self hy)]
    rw [riemannLiouvilleIntegral_congr hsplit, riemannLiouvilleIntegral_add (hi0.add hi1) hi2,
      riemannLiouvilleIntegral_add hi0 hi1, riemannLiouvilleIntegral_const hβ hy.1.le (f 0),
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hβ two_pos hg₂ (Ioo_subset_Icc_self hy),
      hrem_eq, riemannLiouvilleIntegral_rpow_smul hβ (by norm_num) hy.1 (g₁ 0),
      sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, hΓ2_val, one_div,
      show (n2 : ℝ) - 2 * α + 1 + 1 = (n2 : ℝ) - 2 * α + 2 by ring, inv_mul_eq_div]
  have hsc0 : ContDiffAt ℝ n2
      (fun y : ℝ ↦ y ^ ((n2 : ℝ) - 2 * α) / Real.Gamma ((n2 : ℝ) - 2 * α + 1)) t :=
    ((contDiffAt_sub_rpow (n := n2) (a := 0) (γ := (n2 : ℝ) - 2 * α) ht.1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)).div_const _
  have hsc1 : ContDiffAt ℝ n2
      (fun y : ℝ ↦ y ^ ((n2 : ℝ) - 2 * α + 1) / Real.Gamma ((n2 : ℝ) - 2 * α + 2)) t :=
    ((contDiffAt_sub_rpow (n := n2) (a := 0) (γ := (n2 : ℝ) - 2 * α + 1) ht.1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)).div_const _
  have hcd0 : ContDiffAt ℝ n2
      (fun y : ℝ ↦ (y ^ ((n2 : ℝ) - 2 * α) / Real.Gamma ((n2 : ℝ) - 2 * α + 1)) • f 0) t :=
    hsc0.smul contDiffAt_const
  have hcd1 : ContDiffAt ℝ n2
      (fun y : ℝ ↦ (y ^ ((n2 : ℝ) - 2 * α + 1) / Real.Gamma ((n2 : ℝ) - 2 * α + 2)) • g₁ 0) t :=
    hsc1.smul contDiffAt_const
  have hcd2 : ContDiffAt ℝ n2 (riemannLiouvilleIntegral (n2 : ℝ) 0 h_rem) t :=
    (contDiffOn_riemannLiouvilleIntegral_nat hn2_pos hh_rem).contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_def, hev.iteratedDeriv_eq n2,
    iteratedDeriv_fun_add (hcd0.add hcd1) hcd2, iteratedDeriv_fun_add hcd0 hcd1,
    iteratedDeriv_riemannLiouvilleIntegral_nat hn2_pos hh_rem ht,
    iteratedDeriv_smul_const hsc0, iteratedDeriv_div_const,
    iteratedDeriv_smul_const hsc1, iteratedDeriv_div_const]
  have hpow0 := iteratedDeriv_sub_rpow n2 (a := 0) ((n2 : ℝ) - 2 * α) ht.1
  have hpow1 := iteratedDeriv_sub_rpow n2 (a := 0) ((n2 : ℝ) - 2 * α + 1) ht.1
  simp only [sub_zero] at hpow0 hpow1
  rw [hpow0, hpow1]
  have hΓ2 : Real.Gamma (2 - 2 * α) ≠ 0 := (Real.Gamma_pos_of_pos h2α).ne'
  rcases hn2_cases with rfl | rfl
  · simp only [Nat.cast_one, Finset.prod_range_one, Nat.cast_zero, sub_zero]
    have hΓ3 : Real.Gamma (1 - 2 * α + 2) = (2 - 2 * α) * Real.Gamma (2 - 2 * α) := by
      rw [show (1 : ℝ) - 2 * α + 2 = (2 - 2 * α) + 1 by ring, Real.Gamma_add_one h2α.ne']
    rw [show (1 : ℝ) - 2 * α - 1 = -2 * α by ring,
      show (1 : ℝ) - 2 * α + 1 - 1 = 1 - 2 * α by ring,
      show (1 : ℝ) - 2 * α + 1 = 2 - 2 * α by ring, hΓ3]
    congr 1; congr 1; congr 1; field_simp [h2α.ne', hΓ2]
  · simp only [Nat.cast_ofNat, Finset.prod_range_succ, Nat.cast_zero, Nat.cast_one, sub_zero]
    have h32 : (3 : ℝ) - 2 * α ≠ 0 := by linarith
    have hΓ3 : Real.Gamma (2 - 2 * α + 1) = (2 - 2 * α) * Real.Gamma (2 - 2 * α) :=
      Real.Gamma_add_one h2α.ne'
    have hΓ4 : Real.Gamma (2 - 2 * α + 2) =
        (3 - 2 * α) * ((2 - 2 * α) * Real.Gamma (2 - 2 * α)) := by
      rw [show (2 : ℝ) - 2 * α + 2 = (2 - 2 * α + 1) + 1 by ring,
        Real.Gamma_add_one (by linarith : (2 : ℝ) - 2 * α + 1 ≠ 0), hΓ3]
      ring
    rw [show (2 : ℝ) - 2 * α - 2 = -2 * α by ring,
      show (2 : ℝ) - 2 * α + 1 - 2 = 1 - 2 * α by ring, hΓ3, hΓ4]
    congr 1; congr 1
    · congr 1; field_simp [h2α.ne', hΓ2]; ring
    · congr 1; field_simp [h32, h2α.ne', hΓ2]; ring

/-- **Fractional derivative composition law (left-sided, `\label{Aditive2}`, eq. `(22b)`):**
for `0 < α < 1`, `n2 - 1 ≤ 2 * α < n2`, `t ∈ (0, T)`, and `f ∈ C^2([0, T])`,
`D^α_- (D^α_- f)(t) = D^{2α}_- f(t)`. -/
theorem leftFracDeriv_comp_leftFracDeriv_eq {n2 : ℕ} {α T t : ℝ} {f : ℝ → E}
    (_hα0 : 0 < α) (hα1 : α < 1) (hn2_pos : 1 ≤ n2)
    (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (ht : t ∈ Ioo 0 T) (hf : ContDiffOn ℝ 2 f (Icc 0 T)) :
    leftFracDeriv 1 α (leftFracDeriv 1 α f) t = leftFracDeriv n2 (2 * α) f t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hu := uniqueDiffOn_Icc hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - 2 * α := by linarith
  have hΓ1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  have hΓ2α : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ22 : Real.Gamma (2 - 2 * α) ≠ 0 := (Real.Gamma_pos_of_pos h2α).ne'
  set g₁ : ℝ → E := derivWithin f (Icc 0 T)
  set g₂ : ℝ → E := derivWithin g₁ (Icc 0 T)
  have hg₂ : ContinuousOn g₂ (Icc 0 T) :=
    (hf.derivWithin hu (by norm_num)).continuousOn_derivWithin hu le_rfl
  set h_rem : ℝ → E := riemannLiouvilleIntegral (2 - 2 * α) 0 g₂
  have hh_rem : ContinuousOn h_rem (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral h2α hT.le hg₂
  have hev : riemannLiouvilleIntegral (1 - α) 0 (leftFracDeriv 1 α f) =ᶠ[𝓝 t] fun y ↦
      ((y ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • f 0 +
        (y ^ (2 - 2 * α) / Real.Gamma (3 - 2 * α)) • g₁ 0) +
      riemannLiouvilleIntegral 1 0 h_rem y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hsplit : EqOn (leftFracDeriv 1 α f)
        (((fun s : ℝ ↦ s ^ (-α) • ((Real.Gamma (1 - α))⁻¹ • f 0)) +
          fun s : ℝ ↦ s ^ (1 - α) • ((Real.Gamma (2 - α))⁻¹ • g₁ 0)) +
          riemannLiouvilleIntegral (2 - α) 0 g₂) (Ioo 0 y) := fun s hs ↦ by
      rw [leftFracDeriv_one_eq_c2_decomp hα1 ⟨hs.1, hs.2.trans hy.2⟩ hf]
      simp only [Pi.add_apply, smul_smul, div_eq_mul_inv, g₁, g₂]
    have hi0 : RiemannLiouvilleIntegrable (1 - α) 0
        (fun s : ℝ ↦ s ^ (-α) • ((Real.Gamma (1 - α))⁻¹ • f 0)) y :=
      riemannLiouvilleIntegrable_rpow_smul h1α (by linarith) _ y
    have hi1 : RiemannLiouvilleIntegrable (1 - α) 0
        (fun s : ℝ ↦ s ^ (1 - α) • ((Real.Gamma (2 - α))⁻¹ • g₁ 0)) y :=
      riemannLiouvilleIntegrable_rpow_smul h1α (by linarith) _ y
    have hi2 : RiemannLiouvilleIntegrable (1 - α) 0
        (riemannLiouvilleIntegral (2 - α) 0 g₂) y :=
      ((continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hg₂).mono
        (Icc_subset_Icc_right hy.2.le)).riemannLiouvilleIntegrable h1α
    rw [riemannLiouvilleIntegral_congr hsplit, riemannLiouvilleIntegral_add (hi0.add hi1) hi2,
      riemannLiouvilleIntegral_add hi0 hi1,
      riemannLiouvilleIntegral_rpow_smul h1α (by linarith) hy.1,
      riemannLiouvilleIntegral_rpow_smul h1α (by linarith) hy.1,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α (by linarith) hg₂
        (Ioo_subset_Icc_self hy),
      show (1 - α) + (2 - α) = 1 + (2 - 2 * α) by ring,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos h2α hg₂
        (Ioo_subset_Icc_self hy),
      smul_smul, smul_smul]
    congr 1; congr 1
    · congr 1
      rw [show -α + 1 = 1 - α by ring, show 1 - α + -α + 1 = 2 - 2 * α by ring,
        show 1 - α + -α = 1 - 2 * α by ring]
      field_simp [hΓ1α, hΓ22]
    · congr 1
      rw [show 1 - α + 1 = 2 - α by ring, show 1 - α + (1 - α) + 1 = 3 - 2 * α by ring,
        show 1 - α + (1 - α) = 2 - 2 * α by ring]
      field_simp [hΓ2α, (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 3 - 2 * α)).ne']
  have hd0 : HasDerivAt (fun y : ℝ ↦ (y ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • f 0)
      (((1 - 2 * α) * t ^ (-2 * α) / Real.Gamma (2 - 2 * α)) • f 0) t := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (1 - 2 * α)) ((1 - 2 * α) * t ^ (-2 * α)) t := by
      refine ((hasDerivAt_id' t).rpow_const (p := 1 - 2 * α) (Or.inl ht.1.ne')).congr_deriv ?_
      rw [show (1 : ℝ) - 2 * α - 1 = -2 * α by ring]; ring
    exact (hp.div_const _).smul_const (f 0)
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y ^ (2 - 2 * α) / Real.Gamma (3 - 2 * α)) • g₁ 0)
      ((t ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • g₁ 0) t := by
    have hΓ3 : Real.Gamma (3 - 2 * α) = (2 - 2 * α) * Real.Gamma (2 - 2 * α) := by
      rw [show (3 : ℝ) - 2 * α = (2 - 2 * α) + 1 by ring, Real.Gamma_add_one h2α.ne']
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (2 - 2 * α) / Real.Gamma (3 - 2 * α))
        (t ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) t := by
      refine (((hasDerivAt_id' t).rpow_const (p := 2 - 2 * α)
        (Or.inl ht.1.ne')).div_const _).congr_deriv ?_
      rw [show (2 : ℝ) - 2 * α - 1 = 1 - 2 * α by ring, hΓ3]
      field_simp [h2α.ne', hΓ22]
    exact hp.smul_const (g₁ 0)
  have hd2 : HasDerivAt (riemannLiouvilleIntegral 1 0 h_rem) (h_rem t) t := by
    have hcd := (contDiffOn_riemannLiouvilleIntegral_nat (n := 1) le_rfl hh_rem).differentiableOn
      one_ne_zero t ht |>.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    rw [Nat.cast_one] at hcd
    have hder := iteratedDeriv_riemannLiouvilleIntegral_nat (n := 1) le_rfl hh_rem ht
    rw [iteratedDeriv_one, Nat.cast_one] at hder
    exact hder ▸ hcd.hasDerivAt
  rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_one, riemannLiouvilleDeriv_def,
    (((hd0.add hd1).add hd2).congr_of_eventuallyEq hev).deriv,
    leftFracDeriv_two_mul_eq_c2_decomp hα1 hn2_pos hn2_lo hn2_hi ht hf]

/-- **Fractional derivative composition law (right-sided, `\label{Aditive2}`, eq. `(22b)`):**
for `0 < α < 1`, `n2 - 1 ≤ 2 * α < n2`, `t ∈ (0, T)`, and `f ∈ C^2([0, T])`,
`D^α_+ (D^α_+ f)(t) = D^{2α}_+ f(t)`. -/
theorem rightFracDeriv_comp_rightFracDeriv_eq {n2 : ℕ} {α T t : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hn2_pos : 1 ≤ n2)
    (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (ht : t ∈ Ioo 0 T) (hf : ContDiffOn ℝ 2 f (Icc 0 T)) :
    rightFracDeriv 1 α T (rightFracDeriv 1 α T f) t = rightFracDeriv n2 (2 * α) T f t := by
  have hrev_eq : (fun s ↦ rightFracDeriv 1 α T f (T - s)) =
      leftFracDeriv 1 α (fun u ↦ f (T - u)) := funext fun s ↦ by
    rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T, zero_add,
      sub_sub_cancel, leftFracDeriv_def]
  rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T, zero_add,
    hrev_eq, rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub n2 (2 * α) 0 T,
    zero_add, ← leftFracDeriv_def, ← leftFracDeriv_def]
  exact leftFracDeriv_comp_leftFracDeriv_eq hα0 hα1 hn2_pos hn2_lo hn2_hi
    ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩ (contDiffOn_Icc_rev hf)

end FractionalDerivRegularityAndComposition

section FractionalDerivIBP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Endpoint-separated `L^1` integrability of `⟪D^α_- x, D^α_+ y⟫_ℝ` on `[0, T]` for `0 < α < 1`
and `C^1([0, T])` curves `x, y`. -/
theorem intervalIntegrable_inner_leftFracDeriv_rightFracDeriv
    {α T : ℝ} {x y : ℝ → E} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) :
    IntervalIntegrable
      (fun t ↦ ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hu := uniqueDiffOn_Icc hT
  have hcont_lx := continuousOn_riemannLiouvilleIntegral h1α hT.le
    (hx.continuousOn_derivWithin hu le_rfl)
  have hcont_ry := continuousOn_riemannLiouvilleIntegral h1α hT.le
    ((contDiffOn_Icc_rev hy).continuousOn_derivWithin hu le_rfl)
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_lx
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ry
  set Cx : ℝ := max Mx 0 * T ^ α + ‖x 0‖ / Real.Gamma (1 - α)
  set Cy : ℝ := max My 0 * T ^ α + ‖y T‖ / Real.Gamma (1 - α)
  have hCx : 0 ≤ Cx := add_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hT.le _))
    (div_nonneg (norm_nonneg _) hΓ.le)
  have hdom_base := riemannLiouvilleIntegrable_sub_rpow h1α (by linarith : (-1 : ℝ) < -α) 0 T
  rw [riemannLiouvilleIntegrable_iff] at hdom_base
  have hdom : IntegrableOn (fun t : ℝ ↦ (Cx * Cy) * ((T - t) ^ (-α) * t ^ (-α))) (Ioo 0 T) :=
    IntegrableOn.congr_fun ((hdom_base.const_mul (Real.Gamma (1 - α))).const_mul (Cx * Cy))
      (fun t _ ↦ by
        simp only [sub_zero, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]
        field_simp [hΓ.ne']) measurableSet_Ioo
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
    ((continuousOn_leftFracDeriv_one_Ioo hα1 hx).inner (𝕜 := ℝ)
      (continuousOn_rightFracDeriv_one_Ioo hα1 hy)).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htx : 0 < t := ht.1; have hTt : 0 < T - t := sub_pos.mpr ht.2
  have h1_le_t : (1 : ℝ) ≤ T ^ α * t ^ (-α) := by
    rw [Real.rpow_neg htx.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos htx α)]
    exact Real.rpow_le_rpow htx.le ht.2.le hα0.le
  have h1_le_Tt : (1 : ℝ) ≤ T ^ α * (T - t) ^ (-α) := by
    rw [Real.rpow_neg hTt.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hTt α)]
    exact Real.rpow_le_rpow hTt.le (by linarith) hα0.le
  have hnx : ‖leftFracDeriv 1 α x t‖ ≤ Cx * t ^ (-α) := by
    rw [leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hx]
    calc ‖riemannLiouvilleIntegral (1 - α) 0 (derivWithin x (Icc 0 T)) t +
            (t ^ (-α) / Real.Gamma (1 - α)) • x 0‖
        ≤ ‖riemannLiouvilleIntegral (1 - α) 0 (derivWithin x (Icc 0 T)) t‖ +
            ‖(t ^ (-α) / Real.Gamma (1 - α)) • x 0‖ := norm_add_le _ _
      _ ≤ max Mx 0 * 1 + (t ^ (-α) / Real.Gamma (1 - α)) * ‖x 0‖ := by
          gcongr
          · simpa using (hMx t (Ioo_subset_Icc_self ht)).trans (le_max_left Mx 0)
          · rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (Real.rpow_nonneg htx.le _) hΓ.le)]
      _ ≤ max Mx 0 * (T ^ α * t ^ (-α)) + (t ^ (-α) / Real.Gamma (1 - α)) * ‖x 0‖ := by
          gcongr
      _ = Cx * t ^ (-α) := by dsimp only [Cx]; ring
  have hny : ‖rightFracDeriv 1 α T y t‖ ≤ Cy * (T - t) ^ (-α) := by
    rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T, zero_add,
      ← leftFracDeriv_def, leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1
        ⟨hTt, sub_lt_self T htx⟩ (contDiffOn_Icc_rev hy), sub_zero]
    calc ‖riemannLiouvilleIntegral (1 - α) 0 (derivWithin (fun s ↦ y (T - s)) (Icc 0 T)) (T - t) +
            ((T - t) ^ (-α) / Real.Gamma (1 - α)) • y T‖
        ≤ ‖riemannLiouvilleIntegral (1 - α) 0 (derivWithin (fun s ↦ y (T - s)) (Icc 0 T)) (T - t)‖ +
            ‖((T - t) ^ (-α) / Real.Gamma (1 - α)) • y T‖ := norm_add_le _ _
      _ ≤ max My 0 * 1 + ((T - t) ^ (-α) / Real.Gamma (1 - α)) * ‖y T‖ := by
          gcongr
          · simpa using (hMy (T - t) ⟨hTt.le, by linarith⟩).trans (le_max_left My 0)
          · rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (Real.rpow_nonneg hTt.le _) hΓ.le)]
      _ ≤ max My 0 * (T ^ α * (T - t) ^ (-α)) + ((T - t) ^ (-α) / Real.Gamma (1 - α)) * ‖y T‖ := by
          gcongr
      _ = Cy * (T - t) ^ (-α) := by dsimp only [Cy]; ring
  calc ‖⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ‖
      ≤ ‖leftFracDeriv 1 α x t‖ * ‖rightFracDeriv 1 α T y t‖ := norm_inner_le_norm _ _
    _ ≤ (Cx * t ^ (-α)) * (Cy * (T - t) ^ (-α)) :=
        mul_le_mul hnx hny (norm_nonneg _) (mul_nonneg hCx (Real.rpow_nonneg htx.le _))
    _ = Cx * Cy * ((T - t) ^ (-α) * t ^ (-α)) := by ring

omit [CompleteSpace E] in
private lemma intervalIntegrable_inner_cont_sub_rpow {p T : ℝ} {u : ℝ → E}
    (hT : 0 < T) (hp : -1 < p) (hu : ContinuousOn u (Icc 0 T)) (c : E) :
    IntervalIntegrable (fun t ↦ ⟪u t, (T - t) ^ p • c⟫_ℝ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪u t, (T - t) ^ p • c⟫_ℝ)
      (volume.restrict (Ioo 0 T)) :=
    ((hu.mono Ioo_subset_Icc_self).inner (𝕜 := ℝ)
      (((continuousOn_const.sub continuousOn_id).rpow_const fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦
        Or.inl (sub_ne_zero.mpr ht.2.ne')).smul continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioo
  refine ((integrableOn_sub_rpow_Ioo hT hp).const_mul (max M 0 * ‖c‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  calc ‖⟪u t, (T - t) ^ p • c⟫_ℝ‖
      ≤ ‖u t‖ * ‖(T - t) ^ p • c‖ := norm_inner_le_norm _ _
    _ ≤ max M 0 * ((T - t) ^ p * ‖c‖) := by
        gcongr
        · exact (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)
        · rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)]
    _ = max M 0 * ‖c‖ * (T - t) ^ p := by ring

private lemma intervalIntegrable_inner_vanish_sub_rpow {p T : ℝ} {δx : ℝ → E}
    (hT : 0 < T) (hp : -1 < p) (hδ : ContDiffOn ℝ 1 δx (Icc 0 T)) (hδT : δx T = 0) (c : E) :
    IntervalIntegrable (fun t ↦ ⟪δx t, (p * (T - t) ^ (p - 1)) • c⟫_ℝ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hδ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪δx t, (p * (T - t) ^ (p - 1)) • c⟫_ℝ)
      (volume.restrict (Ioo 0 T)) :=
    ((hδ.continuousOn.mono Ioo_subset_Icc_self).inner (𝕜 := ℝ)
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦ Or.inl (sub_ne_zero.mpr ht.2.ne'))).smul
        continuousOn_const)).aestronglyMeasurable measurableSet_Ioo
  refine ((integrableOn_sub_rpow_Ioo hT hp).const_mul (max M 0 * |p| * ‖c‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  calc ‖⟪δx t, (p * (T - t) ^ (p - 1)) • c⟫_ℝ‖
      ≤ ‖δx t‖ * ‖(p * (T - t) ^ (p - 1)) • c‖ := norm_inner_le_norm _ _
    _ ≤ (max M 0 * (T - t)) * (|p| * (T - t) ^ (p - 1) * ‖c‖) := by
        gcongr
        · exact norm_le_mul_sub_of_vanish_right hδ hδT hM (Ioo_subset_Icc_self ht)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hTt.le _)]
    _ = max M 0 * |p| * ‖c‖ * ((T - t) ^ (1 : ℝ) * (T - t) ^ (p - 1)) := by
        rw [Real.rpow_one]; ring
    _ = max M 0 * |p| * ‖c‖ * (T - t) ^ p := by rw [← Real.rpow_add hTt, add_sub_cancel]

private lemma integral_inner_derivWithin_sub_rpow_eq {p T : ℝ} {δx : ℝ → E}
    (hT : 0 < T) (hp : -1 < p) (hδ : ContDiffOn ℝ 1 δx (Icc 0 T))
    (hδ0 : δx 0 = 0) (hδT : δx T = 0) (c : E) :
    (∫ t in (0 : ℝ)..T, ⟪derivWithin δx (Icc 0 T) t, (T - t) ^ p • c⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪δx t, (p * (T - t) ^ (p - 1)) • c⟫_ℝ := by
  have hg_cont : ContinuousOn (derivWithin δx (Icc 0 T)) (Icc 0 T) :=
    hδ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hint1 := intervalIntegrable_inner_cont_sub_rpow hT hp hg_cont c
  have hint2 := intervalIntegrable_inner_vanish_sub_rpow hT hp hδ hδT c
  let Φ : ℝ → ℝ := fun t ↦ if t < T then ⟪δx t, (T - t) ^ p • c⟫_ℝ else 0
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
    intro t ht
    by_cases htT : t = T
    · rw [htT, ContinuousWithinAt, show Φ T = 0 from (by simp [Φ])]
      have hp1 : 0 < p + 1 := by linarith
      have ht_dom : Tendsto (fun s : ℝ ↦ max M 0 * ‖c‖ * (T - s) ^ (p + 1))
          (𝓝[Icc 0 T] T) (𝓝 0) := by
        have ht0 : Tendsto (fun s : ℝ ↦ max M 0 * ‖c‖ * (T - s) ^ (p + 1)) (𝓝 T)
            (𝓝 (max M 0 * ‖c‖ * (T - T) ^ (p + 1))) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
            fun _ ↦ Or.inr hp1.le)).tendsto T
        simpa [sub_self, Real.zero_rpow hp1.ne'] using ht0.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_dom)
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hsT : s < T
      · simp only [Φ, hsT, ↓reduceIte]
        have hTs : 0 < T - s := sub_pos.mpr hsT
        calc ‖⟪δx s, (T - s) ^ p • c⟫_ℝ‖
            ≤ ‖δx s‖ * ‖(T - s) ^ p • c‖ := norm_inner_le_norm _ _
          _ ≤ (max M 0 * (T - s)) * ((T - s) ^ p * ‖c‖) := by
              gcongr
              · exact norm_le_mul_sub_of_vanish_right hδ hδT hM hs
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hTs.le _)]
          _ = max M 0 * ‖c‖ * ((T - s) ^ p * (T - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = max M 0 * ‖c‖ * (T - s) ^ (p + 1) := by rw [← Real.rpow_add hTs]
      · simp only [Φ, hsT, ↓reduceIte, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right M 0) (norm_nonneg c))
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    · have ht_lt : t < T := lt_of_le_of_ne ht.2 htT
      have hbase : ContinuousWithinAt (fun s ↦ ⟪δx s, (T - s) ^ p • c⟫_ℝ) (Icc 0 T) t :=
        (hδ.continuousOn t ht).inner (𝕜 := ℝ)
          ((((continuous_const.sub continuous_id).continuousWithinAt).rpow_const
            (Or.inl (sub_pos.mpr ht_lt).ne')).smul continuousWithinAt_const)
      refine hbase.congr_of_eventuallyEq ?_ (by simp [Φ, ht_lt])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt)] with s hs
      simp [Φ, mem_Iio.mp hs]
  have hΦ_hd : ∀ t ∈ Ioo 0 T, HasDerivAt Φ
      (⟪derivWithin δx (Icc 0 T) t, (T - t) ^ p • c⟫_ℝ -
        ⟪δx t, (p * (T - t) ^ (p - 1)) • c⟫_ℝ) t := fun t ht ↦ by
    have hd1 : HasDerivAt δx (derivWithin δx (Icc 0 T) t) t :=
      ((hδ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (T - s) ^ p • c)
        ((-(p * (T - t) ^ (p - 1))) • c) t := by
      have hp' : HasDerivAt (fun s : ℝ ↦ (T - s) ^ p) (-(p * (T - t) ^ (p - 1))) t := by
        refine (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).rpow_const
          (p := p) (Or.inl (sub_pos.mpr ht.2).ne')).congr_deriv ?_
        dsimp only [Pi.sub_apply]; ring
      exact hp'.smul_const c
    have hprod := (hd1.inner ℝ hd2).congr_deriv (by
      rw [neg_smul, inner_neg_right, add_comm, sub_eq_add_neg])
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    simp [Φ, mem_Iio.mp hs]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hΦ_cont hΦ_hd
    (hint1.sub hint2)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hT, hδ0]
  have hΦT : Φ T = 0 := by simp [Φ]
  rw [hΦ0, hΦT, sub_self, intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

/-- **Fractional derivative integration by parts (left-to-right, `\label{IntegrationByParts2}`,
eq. `(22a)`):** for `0 < α < 1`, `n2 - 1 ≤ 2 * α < n2`, `0 < T`, `δx ∈ C^1([0, T])` with
`δx 0 = δx T = 0`, and `y ∈ C^2([0, T])`,
`∫ t in 0..T, ⟪D^α_- δx t, D^α_+ y t⟫_ℝ = ∫ t in 0..T, ⟪δx t, D^{2α}_+ y t⟫_ℝ`. -/
theorem integral_inner_leftFracDeriv_eq_rightFracDeriv
    {n2 : ℕ} {α T : ℝ} {δx y : ℝ → E}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hn2_pos : 1 ≤ n2) (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (hδ : ContDiffOn ℝ 1 δx (Icc 0 T)) (hδ0 : δx 0 = 0) (hδT : δx T = 0)
    (hy : ContDiffOn ℝ 2 y (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪δx t, rightFracDeriv n2 (2 * α) T y t⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - 2 * α := by linarith
  have hΓ1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hΓ2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ22 : 0 < Real.Gamma (2 - 2 * α) := Real.Gamma_pos_of_pos h2α
  have hΓ32 : Real.Gamma (3 - 2 * α) = (2 - 2 * α) * Real.Gamma (2 - 2 * α) := by
    rw [show (3 : ℝ) - 2 * α = (2 - 2 * α) + 1 by ring, Real.Gamma_add_one h2α.ne']
  set gδ : ℝ → E := derivWithin δx (Icc 0 T)
  have hgδ : ContinuousOn gδ (Icc 0 T) := hδ.continuousOn_derivWithin hu le_rfl
  have hIgδ : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 gδ) (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral h1α hT.le hgδ
  set yrev : ℝ → E := fun s ↦ y (T - s)
  have hyrev : ContDiffOn ℝ 2 yrev (Icc 0 T) := contDiffOn_Icc_rev hy
  set c0 : E := yrev 0
  set c1 : E := derivWithin yrev (Icc 0 T) 0
  set h2 : ℝ → E := derivWithin (derivWithin yrev (Icc 0 T)) (Icc 0 T)
  have hh2 : ContinuousOn h2 (Icc 0 T) :=
    (hyrev.derivWithin hu (by norm_num)).continuousOn_derivWithin hu le_rfl
  set r1 : ℝ → E := fun t ↦ riemannLiouvilleIntegral (2 - α) 0 h2 (T - t)
  set r2 : ℝ → E := fun t ↦ riemannLiouvilleIntegral (2 - 2 * α) 0 h2 (T - t)
  have hr1_cont : ContinuousOn r1 (Icc 0 T) :=
    (continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hh2).comp
      (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hr2_cont : ContinuousOn r2 (Icc 0 T) :=
    (continuousOn_riemannLiouvilleIntegral h2α hT.le hh2).comp
      (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  -- Term 1: singular c0 contribution
  have hterm1 : (∫ t in (0 : ℝ)..T,
        ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
          ((T - t) ^ (-α) / Real.Gamma (1 - α)) • c0⟫_ℝ) =
      ∫ t in (0 : ℝ)..T,
        ⟪δx t, ((1 - 2 * α) * (T - t) ^ (-2 * α) / Real.Gamma (2 - 2 * α)) • c0⟫_ℝ := by
    let f0 : ℝ → E := fun t ↦ ((T - t) ^ (-α) / Real.Gamma (1 - α)) • c0
    have hf0_cont : ContinuousOn f0 (Ioo 0 T) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦
        Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _).smul continuousOn_const
    have hf0_bound : ∀ t ∈ Ioo 0 T, ‖f0 t‖ ≤ (‖c0‖ / Real.Gamma (1 - α)) * (T - t) ^ (-α) :=
      fun t ht ↦ by
        dsimp only [f0]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hΓ1α.le)]
        ring_nf; exact le_rfl
    have hswap := integral_inner_rlIntegral_eq_right_of_rpow_bound h1α hα1 hT
      (div_nonneg (norm_nonneg c0) hΓ1α.le) hf0_cont hf0_bound hgδ
    have hL : (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, f0 t⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪f0 t, riemannLiouvilleIntegral (1 - α) 0 gδ t⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _
    have hrf0 : EqOn (riemannLiouvilleIntegralRight (1 - α) T f0)
        (fun τ ↦ (T - τ) ^ (1 - 2 * α) • ((Real.Gamma (2 - 2 * α))⁻¹ • c0)) (Ioo 0 T) := by
      intro τ hτ
      rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T, zero_add]
      have hfun : (fun s : ℝ ↦ f0 (T - s)) =
          fun s : ℝ ↦ s ^ (-α) • ((Real.Gamma (1 - α))⁻¹ • c0) := funext fun s ↦ by
        simp only [f0, sub_sub_cancel, smul_smul, div_eq_mul_inv]
      dsimp only
      rw [hfun, riemannLiouvilleIntegral_rpow_smul h1α (by linarith) (sub_pos.mpr hτ.2), smul_smul,
        smul_smul, show -α + 1 = 1 - α by ring, show 1 - α + -α + 1 = 2 - 2 * α by ring,
        show 1 - α + -α = 1 - 2 * α by ring]
      congr 1; field_simp [hΓ1α.ne', hΓ22.ne']
    rw [show (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
          ((T - t) ^ (-α) / Real.Gamma (1 - α)) • c0⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, f0 t⟫_ℝ from rfl,
      hL, hswap, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hrf0 hτ, real_inner_comm],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      integral_inner_derivWithin_sub_rpow_eq hT (by linarith : (-1 : ℝ) < 1 - 2 * α)
        hδ hδ0 hδT ((Real.Gamma (2 - 2 * α))⁻¹ • c0)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_smul, show (1 : ℝ) - 2 * α - 1 = -2 * α by ring, div_eq_mul_inv]
  -- Term 2: continuous c1 contribution
  have hterm2 : (∫ t in (0 : ℝ)..T,
        ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
          ((T - t) ^ (1 - α) / Real.Gamma (2 - α)) • c1⟫_ℝ) =
      ∫ t in (0 : ℝ)..T,
        ⟪δx t, ((T - t) ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • c1⟫_ℝ := by
    let f1 : ℝ → E := fun t ↦ ((T - t) ^ (1 - α) / Real.Gamma (2 - α)) • c1
    have hf1_cont : ContinuousOn f1 (Icc 0 T) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
        Or.inr h1α.le).div_const _).smul continuousOn_const
    have hswap := integral_inner_leftFracIntegral_eq h1α hT.le hf1_cont hgδ
    have hL : (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, f1 t⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪f1 t, leftFracIntegral (1 - α) gδ t⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        rw [leftFracIntegral_of_ne_zero h1α.ne', real_inner_comm]
    have hrf1 : EqOn (rightFracIntegral (1 - α) T f1)
        (fun τ ↦ (T - τ) ^ (2 - 2 * α) • ((Real.Gamma (3 - 2 * α))⁻¹ • c1)) (Ioo 0 T) := by
      intro τ hτ
      rw [rightFracIntegral_of_ne_zero h1α.ne',
        riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T, zero_add]
      have hfun : (fun s : ℝ ↦ f1 (T - s)) =
          fun s : ℝ ↦ s ^ (1 - α) • ((Real.Gamma (2 - α))⁻¹ • c1) := funext fun s ↦ by
        simp only [f1, sub_sub_cancel, smul_smul, div_eq_mul_inv]
      dsimp only
      rw [hfun, riemannLiouvilleIntegral_rpow_smul h1α (by linarith) (sub_pos.mpr hτ.2), smul_smul,
        smul_smul, show (1 : ℝ) - α + 1 = 2 - α by ring,
        show (1 : ℝ) - α + (1 - α) + 1 = 3 - 2 * α by ring,
        show (1 : ℝ) - α + (1 - α) = 2 - 2 * α by ring]
      have hΓ3_ne : Real.Gamma (3 - 2 * α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      congr 1; field_simp [hΓ2α.ne', hΓ3_ne]
    rw [show (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
          ((T - t) ^ (1 - α) / Real.Gamma (2 - α)) • c1⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, f1 t⟫_ℝ from rfl,
      hL, hswap, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hrf1 hτ, real_inner_comm],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      integral_inner_derivWithin_sub_rpow_eq hT (by linarith : (-1 : ℝ) < 2 - 2 * α)
        hδ hδ0 hδT ((Real.Gamma (3 - 2 * α))⁻¹ • c1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_smul, show (2 : ℝ) - 2 * α - 1 = 1 - 2 * α by ring, hΓ32]
    congr 2; field_simp [h2α.ne', hΓ22.ne']
  -- Term 3: smooth remainder h2 contribution
  have hterm3 : (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, r1 t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪δx t, r2 t⟫_ℝ := by
    have hswap := integral_inner_leftFracIntegral_eq h1α hT.le hr1_cont hgδ
    have hL : (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, r1 t⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪r1 t, leftFracIntegral (1 - α) gδ t⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        rw [leftFracIntegral_of_ne_zero h1α.ne', real_inner_comm]
    let R : ℝ → E := fun t ↦ riemannLiouvilleIntegral 1 0
      (riemannLiouvilleIntegral (2 - 2 * α) 0 h2) (T - t)
    have hR_eq : EqOn (rightFracIntegral (1 - α) T r1) R (Icc 0 T) := fun t ht ↦ by
      rw [rightFracIntegral_of_ne_zero h1α.ne',
        riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T, zero_add]
      have hfun : (fun s ↦ r1 (T - s)) = riemannLiouvilleIntegral (2 - α) 0 h2 :=
        funext fun s ↦ by dsimp only [r1]; rw [sub_sub_cancel]
      rw [hfun, riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α (by linarith) hh2
          ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩,
        show (1 - α) + (2 - α) = 1 + (2 - 2 * α) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos h2α hh2
          ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩]
    have hR_cont : ContinuousOn R (Icc 0 T) :=
      (continuousOn_riemannLiouvilleIntegral one_pos hT.le
        (continuousOn_riemannLiouvilleIntegral h2α hT.le hh2)).comp
        (continuous_const.sub continuous_id).continuousOn fun t ht ↦
          ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    have hR_hd : ∀ t ∈ Ioo 0 T, HasDerivAt R (-r2 t) t := fun t ht ↦ by
      have hcd := (contDiffOn_riemannLiouvilleIntegral_nat (n := 1) le_rfl
        (continuousOn_riemannLiouvilleIntegral h2α hT.le hh2)).differentiableOn one_ne_zero (T - t)
        ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩ |>.differentiableAt
        (Ioo_mem_nhds (sub_pos.mpr ht.2) (sub_lt_self T ht.1))
      rw [Nat.cast_one] at hcd
      have hder := iteratedDeriv_riemannLiouvilleIntegral_nat (n := 1) le_rfl
        (continuousOn_riemannLiouvilleIntegral h2α hT.le hh2) ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩
      rw [iteratedDeriv_one, Nat.cast_one] at hder
      have hcomp := (hder ▸ hcd.hasDerivAt).scomp t
        ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
      simpa only [Function.comp_def, zero_sub, neg_one_smul] using hcomp
    have hint_a : IntervalIntegrable (fun t ↦ ⟪-r2 t, δx t⟫_ℝ) volume 0 T :=
      (hr2_cont.neg.inner (𝕜 := ℝ) hδ.continuousOn).intervalIntegrable_of_Icc hT.le
    have hint_b : IntervalIntegrable (fun t ↦ ⟪R t, gδ t⟫_ℝ) volume 0 T :=
      (hR_cont.inner (𝕜 := ℝ) hgδ).intervalIntegrable_of_Icc hT.le
    have hftc : (∫ t in (0 : ℝ)..T, (⟪-r2 t, δx t⟫_ℝ + ⟪R t, gδ t⟫_ℝ)) =
        ⟪R T, δx T⟫_ℝ - ⟪R 0, δx 0⟫_ℝ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
        (hR_cont.inner (𝕜 := ℝ) hδ.continuousOn) (fun t ht ↦ ?_) (hint_a.add hint_b)
      have hdδ : HasDerivAt δx (gδ t) t :=
        ((hδ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
      simpa only [add_comm] using (hR_hd t ht).inner ℝ hdδ
    rw [hδ0, hδT, inner_zero_right, inner_zero_right, sub_self,
      intervalIntegral.integral_add hint_a hint_b] at hftc
    have hneg : (∫ t in (0 : ℝ)..T, ⟪-r2 t, δx t⟫_ℝ) = -(∫ t in (0 : ℝ)..T, ⟪δx t, r2 t⟫_ℝ) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_neg_left, real_inner_comm]
    have hcongrR : (∫ t in (0 : ℝ)..T, ⟪rightFracIntegral (1 - α) T r1 t, gδ t⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪R t, gδ t⟫_ℝ :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; rw [hR_eq ht]
    rw [hL, hswap, hcongrR]
    linarith
  -- Combine all three terms on `Ioo 0 T`
  have hiL1 : IntervalIntegrable (fun t ↦
      ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
        ((T - t) ^ (-α) / Real.Gamma (1 - α)) • c0⟫_ℝ) volume 0 T := by
    have h := intervalIntegrable_inner_cont_sub_rpow hT (by linarith : (-1 : ℝ) < -α) hIgδ
      ((Real.Gamma (1 - α))⁻¹ • c0)
    exact h.congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [smul_smul, div_eq_mul_inv])
  have hiL2 : IntervalIntegrable (fun t ↦
      ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
        ((T - t) ^ (1 - α) / Real.Gamma (2 - α)) • c1⟫_ℝ) volume 0 T :=
    (hIgδ.inner (𝕜 := ℝ) ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr h1α.le).div_const _).smul continuousOn_const)).intervalIntegrable_of_Icc hT.le
  have hiL3 : IntervalIntegrable (fun t ↦
      ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, r1 t⟫_ℝ) volume 0 T :=
    (hIgδ.inner (𝕜 := ℝ) hr1_cont).intervalIntegrable_of_Icc hT.le
  have hiR1 : IntervalIntegrable (fun t ↦
      ⟪δx t, ((1 - 2 * α) * (T - t) ^ (-2 * α) / Real.Gamma (2 - 2 * α)) • c0⟫_ℝ) volume 0 T := by
    have h := intervalIntegrable_inner_vanish_sub_rpow hT (by linarith : (-1 : ℝ) < 1 - 2 * α)
      hδ hδT ((Real.Gamma (2 - 2 * α))⁻¹ • c0)
    exact h.congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [smul_smul, show (1 : ℝ) - 2 * α - 1 = -2 * α by ring, div_eq_mul_inv])
  have hiR2 : IntervalIntegrable (fun t ↦
      ⟪δx t, ((T - t) ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • c1⟫_ℝ) volume 0 T := by
    have h := intervalIntegrable_inner_cont_sub_rpow hT (by linarith : (-1 : ℝ) < 1 - 2 * α)
      hδ.continuousOn ((Real.Gamma (2 - 2 * α))⁻¹ • c1)
    exact h.congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [smul_smul, div_eq_mul_inv])
  have hiR3 : IntervalIntegrable (fun t ↦ ⟪δx t, r2 t⟫_ℝ) volume 0 T :=
    (hδ.continuousOn.inner (𝕜 := ℝ) hr2_cont).intervalIntegrable_of_Icc hT.le
  have hL_split : (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
        ((T - t) ^ (-α) / Real.Gamma (1 - α)) • c0⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t,
        ((T - t) ^ (1 - α) / Real.Gamma (2 - α)) • c1⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪riemannLiouvilleIntegral (1 - α) 0 gδ t, r1 t⟫_ℝ) := by
    rw [← intervalIntegral.integral_add hiL1 hiL2,
      ← intervalIntegral.integral_add (hiL1.add hiL2) hiL3,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [leftFracDeriv_one_eq_riemannLiouvilleIntegral_derivWithin_add hα1 ht hδ, hδ0, smul_zero,
      add_zero, rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T,
      zero_add, ← leftFracDeriv_def,
      leftFracDeriv_one_eq_c2_decomp hα1 ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩ hyrev,
      inner_add_right, inner_add_right]
  have hR_split : (∫ t in (0 : ℝ)..T, ⟪δx t, rightFracDeriv n2 (2 * α) T y t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T,
        ⟪δx t, ((1 - 2 * α) * (T - t) ^ (-2 * α) / Real.Gamma (2 - 2 * α)) • c0⟫_ℝ) +
      (∫ t in (0 : ℝ)..T,
        ⟪δx t, ((T - t) ^ (1 - 2 * α) / Real.Gamma (2 - 2 * α)) • c1⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪δx t, r2 t⟫_ℝ) := by
    rw [← intervalIntegral.integral_add hiR1 hiR2,
      ← intervalIntegral.integral_add (hiR1.add hiR2) hiR3,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub n2 (2 * α) 0 T,
      zero_add, ← leftFracDeriv_def,
      leftFracDeriv_two_mul_eq_c2_decomp hα1 hn2_pos hn2_lo hn2_hi
        ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩ hyrev,
      inner_add_right, inner_add_right]
  rw [hL_split, hR_split, hterm1, hterm2, hterm3]

/-- **Fractional derivative integration by parts (right-to-left, `\label{IntegrationByParts2}`,
eq. `(22a)`):** for `0 < α < 1`, `n2 - 1 ≤ 2 * α < n2`, `0 < T`, `x ∈ C^2([0, T])`, and
`δx ∈ C^1([0, T])` with `δx 0 = δx T = 0`,
`∫ t in 0..T, ⟪D^α_- x t, D^α_+ δx t⟫_ℝ = ∫ t in 0..T, ⟪D^{2α}_- x t, δx t⟫_ℝ`. -/
theorem integral_inner_rightFracDeriv_eq_leftFracDeriv
    {n2 : ℕ} {α T : ℝ} {x δx : ℝ → E}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hn2_pos : 1 ≤ n2) (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (hx : ContDiffOn ℝ 2 x (Icc 0 T))
    (hδ : ContDiffOn ℝ 1 δx (Icc 0 T)) (hδ0 : δx 0 = 0) (hδT : δx T = 0) :
    (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δx t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv n2 (2 * α) x t, δx t⟫_ℝ := by
  let xrev : ℝ → E := fun s ↦ x (T - s)
  let δrev : ℝ → E := fun s ↦ δx (T - s)
  have hmain := integral_inner_leftFracDeriv_eq_rightFracDeriv hT hα0 hα1 hn2_pos hn2_lo hn2_hi
    (contDiffOn_Icc_rev hδ) (by simp [hδT]) (by simp [hδ0]) (contDiffOn_Icc_rev hx)
  have hL : (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δx t⟫_ℝ) =
      ∫ s in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δrev s, rightFracDeriv 1 α T xrev s⟫_ℝ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δx t⟫_ℝ) T (a := 0) (b := T)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [real_inner_comm]
    congr 1
    · rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T,
        zero_add, sub_sub_cancel, leftFracDeriv_def]
    · rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 T,
        zero_add, leftFracDeriv_def]
      simp [xrev]
  have hR : (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv n2 (2 * α) x t, δx t⟫_ℝ) =
      ∫ s in (0 : ℝ)..T, ⟪δrev s, rightFracDeriv n2 (2 * α) T xrev s⟫_ℝ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ ⟪leftFracDeriv n2 (2 * α) x t, δx t⟫_ℝ) T (a := 0) (b := T)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [real_inner_comm]
    congr 1
    rw [rightFracDeriv_def, riemannLiouvilleDerivRightOrder_eq_left_comp_sub n2 (2 * α) 0 T,
      zero_add, leftFracDeriv_def]
    simp [xrev]
  rw [hL, hR, hmain]

end FractionalDerivIBP

end Papers.arxiv_2510_11082
