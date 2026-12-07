module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21975.NsgdmTracking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# LoRA-NSGDM `O(ε⁻⁸)` Stochastic Oracle Complexity Theorem

Formalization of Theorem 4.5 (`thm:stochastic`, `\eqref{eq:stochastic-complexity}`) from
Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank
Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `nsgdmConst`: explicit horizon constant `C_mom` (clamped at `1`) from Appendix D
  (`\eqref{eq:appendix-explicit-stochastic}`).
* `nsgdmComplexity`: iteration and stochastic-oracle budget `T = ⌈C_mom^8 ε⁻⁸⌉`.
* `nsgdm_convergence`: Theorem 4.5 (`thm:stochastic`, `\eqref{eq:stochastic-complexity}`)
  establishing `𝔼_{I, ξ}[‖∇ J(V_I)‖_F] ≤ ε` when `I` is drawn uniformly from `{0, …, T - 1}`
  independently of the i.i.d. oracle samples.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:stochastic}` and Appendix `\label{app:stochastic}`, Theorem
  `\label{thm:stochastic}` and Equation `\eqref{eq:appendix-explicit-stochastic}`:
  `nsgdmConst`, `nsgdmComplexity`, `nsgdm_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-- Entrywise product `MeasurableSpace` structure on real matrices. -/
local instance instMeasurableSpaceMatrixConv {p q : Type*} :
    MeasurableSpace (Matrix p q ℝ) :=
  (inferInstance : MeasurableSpace (p → q → ℝ))

local instance instSecondCountableTopologyMatrixConv {p q : Type*} [Finite p] [Finite q] :
    SecondCountableTopology (Matrix p q ℝ) :=
  (inferInstance : SecondCountableTopology (p → q → ℝ))

local instance instBorelSpaceMatrixConv {p q : Type*} [Finite p] [Finite q] :
    BorelSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : BorelSpace (p → q → ℝ))

local instance instPseudoMetrizableSpaceMatrixConv {p q : Type*} [Finite p] [Finite q] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

local instance instOpensMeasurableSpaceMatrixFrobConv {p q : Type*} [Fintype p] [Fintype q] :
    @OpensMeasurableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instMeasurableSpaceMatrixConv where
  borel_le := instBorelSpaceMatrixConv.measurable_eq.ge

local instance instPseudoMetrizableSpaceMatrixFrobConv {p q : Type*} [Fintype p] [Fintype q] :
    @TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

/-! ### Theorem 4.5: Complexity Constants and `O(ε⁻⁸)` Convergence Guarantee -/

@[expose] section ComplexityDefs

/-- Explicit complexity constant `C_mom` (clamped at `1`) from Appendix D
(`\eqref{eq:appendix-explicit-stochastic}`). -/
def nsgdmConst (ρ Δ normV₀ normGradF0 σ : ℝ) : ℝ :=
  let Rbar := normV₀ + 1
  let Lbar := normGradF0 + 3 * ρ * Rbar ^ 2 / 2
  let Ginit := normV₀ * (normGradF0 + ρ / 2 * normV₀ ^ 2)
  max 1 (Δ + 2 * Ginit + 2 * σ * Rbar + 5 / 2 * Lbar)

/-- Iteration and stochastic-oracle budget `T = ⌈C_mom^8 ε⁻⁸⌉` for Algorithm 2
(`thm:stochastic`). -/
def nsgdmComplexity (ρ Δ normV₀ normGradF0 σ ε : ℝ) : ℕ :=
  Nat.ceil (nsgdmConst ρ Δ normV₀ normGradF0 σ ^ 8 * ε⁻¹ ^ 8)

end ComplexityDefs

section Convergence

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma rpow_neg_div_eight_le_neg_one_eighth {T : ℕ} (hT : 1 ≤ T) {a : ℝ}
    (ha : a ≤ -(1 / 8 : ℝ)) :
    (T : ℝ) ^ a ≤ (T : ℝ) ^ (-(1 / 8 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hT) ha

private lemma nsgdm_integrable_grad_and_error [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀]
    {ρ σ : ℝ} (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntSq : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT_ge_one : 1 ≤ T) :
    (∀ t ≤ T,
      Integrable (fun ω ↦ ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖)
        (iidProductMeasure μ₀)) ∧
    (∀ t < T,
      Integrable (fun ω ↦
        ‖nsgdmMomentum gradStoch V₀ T ω t -
          loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀)) := by
  set α := nsgdmAlpha T
  set RT := nsgdmRadius ‖V₀‖ T
  set LT := nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T
  have hα0 : 0 < α := nsgdmAlpha_pos hT_ge_one
  have hRT0 : 0 ≤ RT := nsgdmRadius_nonneg (norm_nonneg V₀) hT_ge_one
  have hcont_grad : Continuous (loraGrad (r := r) gradF) := continuous_loraGrad hf
  let G0 : Matrix (m ⊕ n) r ℝ := loraGrad (r := r) gradF 0
  have hG_bound : ∀ t ≤ T, ∀ ω,
      ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ≤ LT * RT + ‖G0‖ := by
    intro t ht ω
    have hVt := nsgdm_norm_iterate_le gradStoch V₀ hT_ge_one ω ht
    have h0 : ‖(0 : Matrix (m ⊕ n) r ℝ)‖ ≤ RT := by simpa using hRT0
    have hlip := nsgdm_local_smoothness hf V₀ T h0 hVt
    simp only [sub_zero] at hlip
    have hL0 : 0 ≤ LT :=
      nsgdmLocalLip_nonneg hf.nonneg (norm_nonneg _) (norm_nonneg _) hT_ge_one
    have hlip' : ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t) - G0‖ ≤ LT * RT :=
      hlip.trans (mul_le_mul_of_nonneg_left hVt hL0)
    have htri := norm_add_le (loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t) - G0) G0
    rw [sub_add_cancel] at htri; linarith
  have hG_int : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖)
        (iidProductMeasure μ₀) := by
    intro t ht
    have hm : AEStronglyMeasurable
        (fun ω ↦ ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) :=
      (hcont_grad.measurable.comp
        (measurable_nsgdmIterate hMeas V₀ T t)).norm.aestronglyMeasurable
    refine (integrable_const (LT * RT + ‖G0‖)).mono' hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG_bound t ht ω
  refine ⟨hG_int, ?_⟩
  intro t ht
  have hm : AEStronglyMeasurable
      (fun ω ↦ ‖nsgdmMomentum gradStoch V₀ T ω t -
        loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) :=
    ((measurable_nsgdmMomentum hMeas V₀ T t).sub
      (hcont_grad.measurable.comp
        (measurable_nsgdmIterate hMeas V₀ T t))).norm.aestronglyMeasurable
  have hdom : ∀ ω,
      ‖nsgdmMomentum gradStoch V₀ T ω t -
        loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ≤
      ‖nsgdmMomentum gradStoch V₀ T ω t‖ + (LT * RT + ‖G0‖) := fun ω ↦ by
    have htri1 := norm_sub_le (nsgdmMomentum gradStoch V₀ T ω t)
      (loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t))
    have hgb := hG_bound t (Nat.le_of_lt ht) ω; linarith
  have hM_int : ∀ s < T,
      Integrable (fun ω ↦ ‖nsgdmMomentum gradStoch V₀ T ω s‖) (iidProductMeasure μ₀) := by
    intro s hs
    induction s with
    | zero =>
      have hM0 : ∀ ω, nsgdmMomentum gradStoch V₀ T ω 0 =
          α • factorStochGrad gradStoch V₀ (ω 0) := fun ω ↦
        nsgdmMomentum_zero gradStoch V₀ T ω
      have hstep := (integral_factorStochGrad_eq μ₀ V₀
        (hInt (loraProduct V₀)) (hUnb (loraProduct V₀))).1
      have hstep_iid : Integrable (fun ω ↦ ‖factorStochGrad gradStoch V₀ (ω 0)‖)
          (iidProductMeasure μ₀) := by
        simpa using integrable_step_iidProduct μ₀ 0
          (Φ := fun _ ξ ↦ ‖factorStochGrad gradStoch V₀ ξ‖)
          (measurePreserving_snd.integrable_comp_of_integrable hstep.norm)
      exact (hstep_iid.const_mul α).congr (ae_of_all _ fun ω ↦ by
        simp [hM0, norm_smul, Real.norm_of_nonneg hα0.le])
    | succ s ih =>
      have hMs : ∀ ω,
          ‖nsgdmMomentum gradStoch V₀ T ω (s + 1)‖ ≤
            (1 - α) * ‖nsgdmMomentum gradStoch V₀ T ω s‖ +
              α * ‖factorStochGrad gradStoch
                (nsgdmIterate gradStoch V₀ T ω (s + 1)) (ω (s + 1))‖ := fun ω ↦ by
        rw [nsgdmMomentum_def, nsgdmState_snd_succ]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_sub_nsgdmAlpha_nonneg hT_ge_one),
          Real.norm_of_nonneg hα0.le]
      have hfsg_m : AEStronglyMeasurable (fun ω ↦
          ‖factorStochGrad gradStoch
            (nsgdmIterate gradStoch V₀ T ω (s + 1)) (ω (s + 1))‖) (iidProductMeasure μ₀) := by
        have heq : (fun ω ↦ ‖factorStochGrad gradStoch
            (nsgdmIterate gradStoch V₀ T ω (s + 1)) (ω (s + 1))‖) =
            fun ω ↦ ‖Function.uncurry (factorStochGrad gradStoch)
              ((nsgdmStatePrefix gradStoch V₀ T (s + 1)
                (pastSamples (s + 1) ω)).1, ω (s + 1))‖ := by
          ext ω; rw [nsgdmIterate_def, nsgdmState_eq_prefix]; rfl
        rw [heq]
        exact ((measurable_uncurry_factorStochGrad (r := r) hMeas).comp
          ((measurable_fst.comp ((measurable_nsgdmStatePrefix hMeas V₀ T (s + 1)).comp
            (measurable_pastSamples (s + 1)))).prodMk
            (measurable_pi_apply (s + 1)))).norm.aestronglyMeasurable
      have hfsg_int : Integrable (fun ω ↦
          ‖factorStochGrad gradStoch
            (nsgdmIterate gradStoch V₀ T ω (s + 1)) (ω (s + 1))‖) (iidProductMeasure μ₀) := by
        have hprod_int : Integrable (fun q : (Fin (s + 1) → Ξ) × Ξ ↦
            ‖factorStochGrad gradStoch
              (nsgdmStatePrefix gradStoch V₀ T (s + 1) q.1).1 q.2‖)
            ((Measure.pi fun _ : Fin (s + 1) ↦ μ₀).prod μ₀) := by
          have hp_meas : Measurable (fun q : (Fin (s + 1) → Ξ) × Ξ ↦
              (nsgdmStatePrefix gradStoch V₀ T (s + 1) q.1).1) :=
            measurable_fst.comp
              ((measurable_nsgdmStatePrefix hMeas V₀ T (s + 1)).comp measurable_fst)
          have hg_meas : Measurable (Function.uncurry (fun p (ξ : Ξ) ↦
              ‖factorStochGrad gradStoch
                (nsgdmStatePrefix gradStoch V₀ T (s + 1) p).1 ξ‖)) :=
            ((measurable_uncurry_factorStochGrad (r := r) hMeas).comp
              (hp_meas.prodMk measurable_snd)).norm
          refine integrable_prod_of_bound_integral_nonneg (B := (LT * RT + ‖G0‖) + σ * RT) hg_meas
            (fun _ _ ↦ norm_nonneg _)
            (fun p ↦ (integral_factorStochGrad_eq μ₀ _ (hInt _) (hUnb _)).1.norm) (fun p ↦ ?_)
          let Vp := (nsgdmStatePrefix gradStoch V₀ T (s + 1) p).1
          have h1 := integral_factorStochGrad_eq μ₀ Vp
            (hInt (loraProduct Vp)) (hUnb (loraProduct Vp))
          have h2 := nsgdm_oracle_control μ₀ hInt hUnb hIntSq hVar V₀ hT_ge_one hs p
          have hsq_i := (integral_norm_factorStochGrad_sub_sq_le μ₀ Vp
            (hInt (loraProduct Vp)) (hIntSq (loraProduct Vp)) (hVar (loraProduct Vp))).1
          have hVp : ‖Vp‖ ≤ RT := nsgdm_norm_prefix_le gradStoch V₀ hT_ge_one (Nat.le_of_lt hs) p
          have h0 : ‖(0 : Matrix (m ⊕ n) r ℝ)‖ ≤ RT := by simpa using hRT0
          have hlip := nsgdm_local_smoothness hf V₀ T h0 hVp
          simp only [sub_zero] at hlip
          have htriG : ‖loraGrad gradF Vp‖ ≤ LT * RT + ‖G0‖ := by
            have htri := norm_add_le (loraGrad gradF Vp - G0) G0
            rw [sub_add_cancel] at htri
            change ‖loraGrad gradF Vp - G0‖ ≤ LT * ‖Vp‖ at hlip
            have hL0 : 0 ≤ LT :=
              nsgdmLocalLip_nonneg hf.nonneg (norm_nonneg _) (norm_nonneg _) hT_ge_one
            nlinarith
          have hdiff_int :
              Integrable (fun ξ ↦ ‖factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp‖) μ₀ :=
            (h1.1.sub (integrable_const (loraGrad gradF Vp))).norm
          have hcs1 : ∫ ξ, ‖factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp‖ ∂μ₀ ≤ σ * RT := by
            let D : Ξ → ℝ := fun ξ ↦ ‖factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp‖
            have hnonneg : 0 ≤ ∫ ξ, (D ξ ^ 2 - 2 * (σ * RT) * D ξ + (σ * RT) ^ 2) ∂μ₀ :=
              integral_nonneg fun ξ ↦ by
                dsimp only [Pi.zero_apply]
                have := sq_nonneg (D ξ - σ * RT)
                linarith
            have hlin : ∫ ξ, (D ξ ^ 2 - 2 * (σ * RT) * D ξ + (σ * RT) ^ 2) ∂μ₀ =
                (∫ ξ, D ξ ^ 2 ∂μ₀) - 2 * (σ * RT) * (∫ ξ, D ξ ∂μ₀) + (σ * RT) ^ 2 := by
              rw [integral_add (f := fun ξ ↦ D ξ ^ 2 - 2 * (σ * RT) * D ξ)
                  (g := fun _ ↦ (σ * RT) ^ 2)
                  (hsq_i.sub (hdiff_int.const_mul (2 * (σ * RT))))
                  (integrable_const ((σ * RT) ^ 2)),
                integral_sub (f := fun ξ ↦ D ξ ^ 2) (g := fun ξ ↦ 2 * (σ * RT) * D ξ)
                  hsq_i (hdiff_int.const_mul (2 * (σ * RT))),
                integral_const_mul, integral_const, probReal_univ, one_smul]
            have hvar_bd : ∫ ξ, D ξ ^ 2 ∂μ₀ ≤ (σ * RT) ^ 2 := by
              have hvar' := h2.2; change ∫ ξ, D ξ ^ 2 ∂μ₀ ≤ σ ^ 2 * RT ^ 2 at hvar'; nlinarith
            by_cases hσR : σ * RT = 0
            · have h0' : ∫ ξ, D ξ ^ 2 ∂μ₀ = 0 :=
                le_antisymm (by simpa [hσR] using hvar_bd) (integral_nonneg fun _ ↦ sq_nonneg _)
              have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_i).1 h0'
              have hae0' : D =ᵐ[μ₀] fun _ ↦ 0 := by
                filter_upwards [hae0] with ξ hξ; exact sq_eq_zero_iff.1 hξ
              change ∫ ξ, D ξ ∂μ₀ ≤ σ * RT
              rw [integral_congr_ae hae0', integral_zero, hσR]
            · have hpos' : 0 < σ * RT := lt_of_le_of_ne (mul_nonneg hσ hRT0) (Ne.symm hσR)
              change ∫ ξ, D ξ ∂μ₀ ≤ σ * RT; nlinarith
          have htri_int :
              ∫ ξ, ‖factorStochGrad gradStoch Vp ξ‖ ∂μ₀ ≤
                ∫ ξ, (‖factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp‖ +
                  ‖loraGrad gradF Vp‖) ∂μ₀ :=
            integral_mono (h1.1.norm) (hdiff_int.add (integrable_const ‖loraGrad gradF Vp‖))
              fun ξ ↦ by
                have h := norm_add_le
                  (factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp) (loraGrad gradF Vp)
                rwa [sub_add_cancel] at h
          rw [integral_add hdiff_int (integrable_const ‖loraGrad gradF Vp‖),
            integral_const, probReal_univ, one_smul] at htri_int
          linarith
        have hstep := integrable_step_iidProduct μ₀ (s + 1)
          (Φ := fun p ξ ↦ ‖factorStochGrad gradStoch
            (nsgdmStatePrefix gradStoch V₀ T (s + 1) p).1 ξ‖) hprod_int
        exact hstep.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [nsgdmIterate_def, nsgdmState_eq_prefix])
      refine (((ih (Nat.lt_of_succ_lt hs)).const_mul (1 - α)).add
        (hfsg_int.const_mul α)).mono'
        ((measurable_nsgdmMomentum hMeas V₀ T (s + 1)).norm.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]; exact hMs ω
  refine ((hM_int t ht).add (integrable_const (LT * RT + ‖G0‖))).mono' hm
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]; exact hdom ω

private lemma nsgdm_complexity_rpow_bound {ρ Δ normV₀ normGradF0 σ ε : ℝ}
    (hρ : 0 ≤ ρ) (hV₀ : 0 ≤ normV₀) (hG0 : 0 ≤ normGradF0) (hσ : 0 ≤ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let T := nsgdmComplexity ρ Δ normV₀ normGradF0 σ ε
    1 ≤ T ∧
      Δ / (nsgdmGamma T * T) +
        2 * (normV₀ * (normGradF0 + ρ / 2 * normV₀ ^ 2)) / (nsgdmAlpha T * T) +
        2 * nsgdmLocalLip ρ normGradF0 normV₀ T * nsgdmGamma T / nsgdmAlpha T +
        2 * σ * nsgdmRadius normV₀ T * Real.sqrt (nsgdmAlpha T) +
        nsgdmLocalLip ρ normGradF0 normV₀ T * nsgdmGamma T / 2 ≤ ε := by
  intro T
  let C := nsgdmConst ρ Δ normV₀ normGradF0 σ
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hε_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
  have hC_eps : 1 ≤ C ^ 8 * ε⁻¹ ^ 8 := by
    have h1 : 1 ≤ C ^ 8 := one_le_pow₀ hC1; have h2 : 1 ≤ ε⁻¹ ^ 8 := one_le_pow₀ hε_inv; nlinarith
  have hT_ge_one : 1 ≤ T := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have : C ^ 8 * ε⁻¹ ^ 8 ≤ 0 := Nat.ceil_eq_zero.1 h0; linarith
  refine ⟨hT_ge_one, ?_⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT_ge_one)
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT_ge_one
  let α := nsgdmAlpha T; let γ := nsgdmGamma T
  let RT := nsgdmRadius normV₀ T; let LT := nsgdmLocalLip ρ normGradF0 normV₀ T
  let Rbar := normV₀ + 1; let Lbar := normGradF0 + 3 * ρ * Rbar ^ 2 / 2
  let Ginit := normV₀ * (normGradF0 + ρ / 2 * normV₀ ^ 2)
  have hRT0 : 0 ≤ RT := nsgdmRadius_nonneg hV₀ hT_ge_one
  have hγT : γ * T = (T : ℝ) ^ (1 / 8 : ℝ) := by
    dsimp only [γ]; rw [nsgdmGamma_def, ← Real.rpow_add_one hTpos.ne']; norm_num
  have hαT : α * T = (T : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [α]; rw [nsgdmAlpha_def, ← Real.rpow_add_one hTpos.ne']; norm_num
  have hγα : γ / α = (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
    dsimp only [γ, α]; rw [nsgdmGamma_def, nsgdmAlpha_def, ← Real.rpow_sub hTpos]; norm_num
  have hsqrtα : Real.sqrt α = (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [α]; rw [nsgdmAlpha_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num
  have hRT_le : RT ≤ Rbar * (T : ℝ) ^ (1 / 8 : ℝ) := by
    have hV0T : normV₀ ≤ normV₀ * (T : ℝ) ^ (1 / 8 : ℝ) :=
      le_mul_of_one_le_right hV₀ (Real.one_le_rpow hT1 (by norm_num))
    dsimp only [RT, Rbar]; rw [nsgdmRadius_def, mul_comm (T : ℝ) (nsgdmGamma T), hγT]; linarith
  have hLT_le : LT ≤ Lbar * (T : ℝ) ^ (1 / 4 : ℝ) := by
    have hRTsq : RT ^ 2 ≤ Rbar ^ 2 * (T : ℝ) ^ (1 / 4 : ℝ) := by
      calc RT ^ 2 ≤ (Rbar * (T : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
        _ = Rbar ^ 2 * ((T : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = Rbar ^ 2 * (T : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hTpos.le]; norm_num
    have hG0T : normGradF0 ≤ normGradF0 * (T : ℝ) ^ (1 / 4 : ℝ) :=
      le_mul_of_one_le_right hG0 (Real.one_le_rpow hT1 (by norm_num))
    dsimp only [LT, Lbar]; rw [nsgdmLocalLip_def]; nlinarith
  have hterm1 : Δ / (γ * T) = Δ * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [hγT, div_eq_mul_inv, ← Real.rpow_neg hTpos.le]
  have hterm2 : 2 * Ginit / (α * T) ≤ 2 * Ginit * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [hαT, div_eq_mul_inv, ← Real.rpow_neg hTpos.le]
    have := rpow_neg_div_eight_le_neg_one_eighth hT_ge_one (a := -(1 / 2 : ℝ)) (by norm_num); gcongr
  have hterm3 : 2 * LT * γ / α ≤ 2 * Lbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have heq : 2 * (Lbar * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-(3 / 8 : ℝ)) =
        2 * Lbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [mul_assoc, mul_assoc Lbar, ← Real.rpow_add hTpos]; norm_num; ring
    have hle : 2 * LT * γ / α ≤ 2 * (Lbar * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [show 2 * LT * γ / α = 2 * LT * (γ / α) by ring, hγα]; gcongr
    exact hle.trans_eq heq
  have hterm4 : 2 * σ * RT * Real.sqrt α ≤ 2 * σ * Rbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have heq : 2 * σ * (Rbar * (T : ℝ) ^ (1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
        2 * σ * Rbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [mul_assoc (2 * σ), mul_assoc Rbar, ← Real.rpow_add hTpos]; norm_num; ring
    have hle : 2 * σ * RT * Real.sqrt α ≤
        2 * σ * (Rbar * (T : ℝ) ^ (1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [hsqrtα]; gcongr
    exact hle.trans_eq heq
  have hterm5 : LT * γ / 2 ≤ 1 / 2 * Lbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : (Lbar * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-(7 / 8 : ℝ)) / 2 =
        1 / 2 * Lbar * (T : ℝ) ^ (-(5 / 8 : ℝ)) := by
      rw [mul_assoc Lbar, ← Real.rpow_add hTpos]; norm_num; ring
    have h2 := rpow_neg_div_eight_le_neg_one_eighth hT_ge_one (a := -(5 / 8 : ℝ)) (by norm_num)
    have hle1 : LT * γ / 2 ≤ (Lbar * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-(7 / 8 : ℝ)) / 2 := by
      dsimp only [γ]; rw [nsgdmGamma_def]; gcongr
    have hle2 : 1 / 2 * Lbar * (T : ℝ) ^ (-(5 / 8 : ℝ)) ≤
        1 / 2 * Lbar * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by gcongr
    exact (hle1.trans_eq h1).trans hle2
  have hC_ge : Δ + 2 * Ginit + 2 * σ * Rbar + 5 / 2 * Lbar ≤ C := le_max_right 1 _
  have hC_rpow : C * (T : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ε := by
    have hbase : (C * ε⁻¹) ^ 8 ≤ (T : ℝ) := by
      calc (C * ε⁻¹) ^ 8 = C ^ 8 * ε⁻¹ ^ 8 := by ring
        _ ≤ (T : ℝ) := Nat.le_ceil _
    have hpow18 : C * ε⁻¹ ≤ (T : ℝ) ^ (1 / 8 : ℝ) := by
      calc C * ε⁻¹ = ((C * ε⁻¹) ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast (C * ε⁻¹) 8, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (T : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    rw [Real.rpow_neg hTpos.le]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow18) (by positivity)).trans_eq
      (by field_simp [(zero_lt_one.trans_le hC1).ne', hε0.ne'])
  have hpow_nn : 0 ≤ (T : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hTpos.le _
  have hcomb : Δ / (γ * T) + 2 * Ginit / (α * T) + 2 * LT * γ / α + 2 * σ * RT * Real.sqrt α +
      LT * γ / 2 ≤ (Δ + 2 * Ginit + 2 * σ * Rbar + 5 / 2 * Lbar) * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
    nlinarith [hterm1, hterm2, hterm3, hterm4, hterm5]
  exact hcomb.trans ((mul_le_mul_of_nonneg_right hC_ge hpow_nn).trans hC_rpow)

/-- Theorem 4.5 (`thm:stochastic`, `\eqref{eq:stochastic-complexity}`): for any `ε ∈ (0, 1]`,
running Algorithm 2 (`alg:lora-nsgdm`) with horizon
`T = nsgdmComplexity ρ (loraObj f V₀ - f_star) ‖V₀‖ ‖gradF 0‖ σ ε` satisfies `1 ≤ T` and
`𝔼_{I, ξ}[‖∇ J(V_I)‖_F] ≤ ε` when `I` is drawn uniformly from `{0, …, T - 1}` independently of
the i.i.d. oracle samples. -/
theorem nsgdm_convergence [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ρ f_star σ ε : ℝ} (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (hlb : ∀ W, f_star ≤ f W)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntSq : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let T := nsgdmComplexity ρ (loraObj f V₀ - f_star) ‖V₀‖ ‖gradF 0‖ σ ε
    1 ≤ T ∧
      ∀ [NeZero T],
        ∫ p, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T p.2 p.1)‖
          ∂uniformIterateMeasure μ₀ T ≤ ε := by
  intro T
  let Δ := loraObj f V₀ - f_star
  obtain ⟨hT_ge_one, hscalar⟩ := nsgdm_complexity_rpow_bound hf.nonneg (norm_nonneg V₀)
    (norm_nonneg (gradF 0)) hσ hε0 hε1
  refine ⟨hT_ge_one, ?_⟩
  intro _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT_ge_one)
  let α := nsgdmAlpha T; let γ := nsgdmGamma T
  let RT := nsgdmRadius ‖V₀‖ T; let LT := nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T
  have hα0 : 0 < α := nsgdmAlpha_pos hT_ge_one; have hγ0 : 0 < γ := nsgdmGamma_pos hT_ge_one
  obtain ⟨hG_int, hE_int⟩ := nsgdm_integrable_grad_and_error μ₀ hσ hf hMeas hInt hUnb hIntSq hVar
    V₀ hT_ge_one
  have htele_sum :
      γ * ∑ t ∈ range T,
          ∫ ω, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ ≤
        Δ +
          2 * γ * ∑ t ∈ range T,
            ∫ ω,
              ‖nsgdmMomentum gradStoch V₀ T ω t -
                loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ +
          (T : ℝ) * (LT * γ ^ 2 / 2) := by
    have hpt_bd : ∀ ω,
        γ * ∑ t ∈ range T, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ≤
          Δ +
            2 * γ * ∑ t ∈ range T,
              ‖nsgdmMomentum gradStoch V₀ T ω t -
                loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ +
            (T : ℝ) * (LT * γ ^ 2 / 2) := by
      intro ω
      have hsum_desc := sum_le_sum fun t ht ↦
        nsgdm_descent hf gradStoch V₀ hT_ge_one ω (mem_range.1 ht)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum] at hsum_desc
      have htel :
          ∑ t ∈ range T,
              (loraObj f (nsgdmIterate gradStoch V₀ T ω (t + 1)) -
                loraObj f (nsgdmIterate gradStoch V₀ T ω t)) =
            loraObj f (nsgdmIterate gradStoch V₀ T ω T) - loraObj f V₀ := by
        simpa [nsgdmIterate_zero] using
          sum_range_sub (fun t ↦ loraObj f (nsgdmIterate gradStoch V₀ T ω t)) T
      rw [sum_sub_distrib] at htel
      have hlow : f_star ≤ loraObj f (nsgdmIterate gradStoch V₀ T ω T) := hlb (loraProduct _)
      dsimp only [Δ]; linarith
    have hG_sum_int := integrable_finsetSum (range T) fun t ht ↦
      hG_int t (Nat.le_of_lt (mem_range.1 ht))
    have hE_sum_int := integrable_finsetSum (range T) fun t ht ↦ hE_int t (mem_range.1 ht)
    have hint_mono := integral_mono (hG_sum_int.const_mul γ)
      (((integrable_const Δ).add (hE_sum_int.const_mul (2 * γ))).add
        (integrable_const ((T : ℝ) * (LT * γ ^ 2 / 2)))) hpt_bd
    simp only [Pi.add_apply] at hint_mono
    rw [integral_const_mul,
      integral_finsetSum (range T) fun t ht ↦ hG_int t (Nat.le_of_lt (mem_range.1 ht)),
      integral_add (f := fun ω ↦ Δ + 2 * γ * ∑ t ∈ range T,
          ‖nsgdmMomentum gradStoch V₀ T ω t -
            loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖)
        (g := fun _ ↦ (T : ℝ) * (LT * γ ^ 2 / 2))
        ((integrable_const Δ).add (hE_sum_int.const_mul (2 * γ)))
        (integrable_const ((T : ℝ) * (LT * γ ^ 2 / 2))),
      integral_add (f := fun _ ↦ Δ) (g := fun ω ↦ 2 * γ * ∑ t ∈ range T,
          ‖nsgdmMomentum gradStoch V₀ T ω t -
            loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖)
        (integrable_const Δ) (hE_sum_int.const_mul (2 * γ)),
      integral_const_mul,
      integral_finsetSum (range T) fun t ht ↦ hE_int t (mem_range.1 ht),
      integral_const, integral_const] at hint_mono
    simp only [probReal_univ, one_smul] at hint_mono; exact hint_mono
  have htrack := nsgdm_tracking μ₀ hσ hf hMeas hInt hUnb hIntSq hVar V₀ hT_ge_one
  have hG0_le : ‖loraGrad gradF V₀‖ ≤ ‖V₀‖ * (‖gradF 0‖ + ρ / 2 * ‖V₀‖ ^ 2) := by
    have h2 : ‖gradF (loraProduct V₀)‖ ≤ ‖gradF 0‖ + ‖gradF (loraProduct V₀) - gradF 0‖ := by
      simpa using norm_add_le (gradF 0) (gradF (loraProduct V₀) - gradF 0)
    have h3 : ‖gradF (loraProduct V₀) - gradF 0‖ ≤ ρ * ‖loraProduct V₀‖ := by
      simpa using hf.lipschitz (loraProduct V₀) 0
    have h4 := norm_loraProduct_le_half_norm_sq V₀
    have h5 : ‖gradF (loraProduct V₀)‖ ≤ ‖gradF 0‖ + ρ / 2 * ‖V₀‖ ^ 2 := by
      have := hf.nonneg; nlinarith
    exact (norm_loraGrad_le_norm_gradF_mul_norm gradF V₀).trans
      ((mul_le_mul_of_nonneg_right h5 (norm_nonneg V₀)).trans_eq (mul_comm _ _))
  have hmain_bound :
      (1 / (T : ℝ)) *
          ∑ t ∈ range T,
            ∫ ω, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ ≤
        Δ / (γ * T) + 2 * (‖V₀‖ * (‖gradF 0‖ + ρ / 2 * ‖V₀‖ ^ 2)) / (α * T) +
          2 * LT * γ / α + 2 * σ * RT * Real.sqrt α + LT * γ / 2 := by
    set SG := ∑ t ∈ range T,
      ∫ ω, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀
    set SE := ∑ t ∈ range T,
      ∫ ω, ‖nsgdmMomentum gradStoch V₀ T ω t -
        loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀
    have h1 : (1 / (T : ℝ)) * SG = (γ * T)⁻¹ * (γ * SG) := by field_simp [hTpos.ne', hγ0.ne']
    have h2 := mul_le_mul_of_nonneg_left htele_sum (by positivity : 0 ≤ (γ * T)⁻¹)
    have h3 : (γ * T)⁻¹ * (Δ + 2 * γ * SE + (T : ℝ) * (LT * γ ^ 2 / 2)) =
        Δ / (γ * T) + 2 * ((1 / (T : ℝ)) * SE) + LT * γ / 2 := by field_simp [hTpos.ne', hγ0.ne']
    have h2track := mul_le_mul_of_nonneg_left htrack (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc] at h2track
    have hdiv : 2 * ‖loraGrad gradF V₀‖ / (α * T) ≤
        2 * (‖V₀‖ * (‖gradF 0‖ + ρ / 2 * ‖V₀‖ ^ 2)) / (α * T) := by gcongr
    linarith
  rw [integral_uniformIterateMeasure μ₀ T (fun i ↦ hG_int i.1 (Nat.le_of_lt i.2)),
    Fin.sum_univ_eq_sum_range
      (fun t ↦ ∫ ω, ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀) T]
  exact hmain_bound.trans hscalar

end Convergence

end Papers.arxiv_2607_21975

end
