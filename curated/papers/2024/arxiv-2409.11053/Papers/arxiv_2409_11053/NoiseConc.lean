module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.Assumptions
public import PaperLib.Probability.Concentration.YurinskyBernstein

import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Moments.SubGaussianMoments
import TauCeti.Probability.Moments.SampleMean

/-!
# Functional Adaptive Huber Linear Regression: Huber Moment and Noise Concentration Bounds

Formalizes the centered Huber score residual $\eta_i$, conditional moment bounds, law-invariance
transfers for Assumptions (A), (D), and (E), MSE bound,
$\delta$-free Yurinsky concentration bound, and exponential tail inequality for
`arXiv:2409.11053` (`manuscript.tex`, lines 490–568).

## Main declarations

* `flrNoiseResidual`, `flrNoiseEpsM`, `flrNoiseExpConst` (with `_def`, `_nonneg`, `_pos`).
* `lem_moment_bias`, `lem_moment_bias_saturated`, `lem_moment_sq_of_le_one`, `lem_moment_sq`.
* `isFLRAssumpA_of_map_eq`, `isFLRAssumpD_of_map_eq`, `isFLRAssumpE_of_map_eq`.
* `integral_norm_sq_invSqrt_eq_effectiveDimension`, `lem_ep_mse_of_map_eq`, `lem_ep_mse`.
* `hasYurinskyMoments_invSqrt_smul_flrNoiseResidual`, `lem_ep_yurinsky`.
* `lem_ep_exp`, `lem_ep_exp_exists`.

## Source correspondence & errata

`manuscript.tex`:  /
(lines 490–501) and  (lines 542–568). Lemma `lem:moment` omits $\kappa \le 1$
in $E[(H_\gamma'(\epsilon_i))^2 \mid X_i] \le 2 v_\kappa \gamma^{1 - \kappa}$;
`lem_moment_sq_of_le_one` handles $\kappa \le 1$ and the remaining bounds use
`flrCheckKappa` and `flrMomentBound` (`Errata.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace Nat NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Centered Huber noise residual and threshold definitions -/

section Definitions

/-- Centered Huber score residual $\eta := H_\gamma'(\epsilon) - \mathbb{E}[H_\gamma'(\epsilon)
\mid X]$. -/
noncomputable def flrNoiseResidual {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (γ : ℝ) (X : Ω → H) (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  huberDeriv γ (ε ω) -
    P[fun ω' ↦ huberDeriv γ (ε ω') | MeasurableSpace.comap X inferInstance] ω

/-- Definitional formula for `flrNoiseResidual`. -/
theorem flrNoiseResidual_def {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (γ : ℝ) (X : Ω → H) (ε : Ω → ℝ) (ω : Ω) :
    flrNoiseResidual P γ X ε ω = huberDeriv γ (ε ω) -
      P[fun ω' ↦ huberDeriv γ (ε ω') | MeasurableSpace.comap X inferInstance] ω := rfl

section EpsM
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Concentration threshold $M(\delta) := \gamma^2 (\mathcal{N}(\lambda) + \log(n / \delta))$
from . -/
noncomputable def flrNoiseEpsM (Γ : H →L[ℝ] H) (n : ℕ) (lam γ δ : ℝ) : ℝ :=
  γ ^ 2 * (Γ.effectiveDimension lam + Real.log (n / δ))

/-- Definitional formula for `flrNoiseEpsM`. -/
theorem flrNoiseEpsM_def (Γ : H →L[ℝ] H) (n : ℕ) (lam γ δ : ℝ) :
    flrNoiseEpsM Γ n lam γ δ = γ ^ 2 * (Γ.effectiveDimension lam + Real.log (n / δ)) := rfl

/-- Nonnegativity of `flrNoiseEpsM` for `1 ≤ n` and `0 < δ ≤ 1`. -/
theorem flrNoiseEpsM_nonneg (Γ : H →L[ℝ] H) {n : ℕ} (hn : 0 < n) (lam γ : ℝ) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : 0 ≤ flrNoiseEpsM Γ n lam γ δ :=
  mul_nonneg (sq_nonneg γ) (add_nonneg (Γ.effectiveDimension_nonneg lam)
    (Real.log_nonneg ((one_le_div hδ₀).mpr (hδ₁.trans (by exact_mod_cast hn)))))

end EpsM

/-- Explicit exponential-tail constant $C(K) = 24 \sqrt{K + 1}$ in . -/
noncomputable def flrNoiseExpConst (K : ℝ≥0) : ℝ := 24 * Real.sqrt ((K : ℝ) + 1)

/-- Definitional formula for `flrNoiseExpConst`. -/
theorem flrNoiseExpConst_def (K : ℝ≥0) :
    flrNoiseExpConst K = 24 * Real.sqrt ((K : ℝ) + 1) := rfl

/-- Strict positivity of `flrNoiseExpConst`. -/
theorem flrNoiseExpConst_pos (K : ℝ≥0) : 0 < flrNoiseExpConst K := by
  rw [flrNoiseExpConst_def]; positivity

end Definitions

/-! ### 2. Conditional Huber moment bounds (`lem:moment`) -/

section LemMoment

variable {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  {P : Measure Ω} {X : Ω → H} {ε : Ω → ℝ} {κ v_κ γ : ℝ}

/-- **First-moment Huber truncation bias bound (, line 544)**:
$|\mathbb{E}[H_\gamma'(\epsilon) \mid X]| \le v_\kappa \gamma^{-\kappa}$ a.e. -/
theorem lem_moment_bias (hD : IsFLRAssumpD P X ε κ v_κ) (hγ : 0 < γ) :
    |P[fun ω ↦ huberDeriv γ (ε ω) | MeasurableSpace.comap X inferInstance]| ≤ᵐ[P]
      fun _ ↦ v_κ * γ ^ (-κ) := by
  rcases (isFLRAssumpD_def P X ε κ v_κ).mp hD with ⟨hκ, _, _, hintε, hint_rpow, hce0, hce_rpow⟩
  exact abs_condExp_huberDeriv_ae_le hγ hκ.le hintε hint_rpow hce0 hce_rpow

/-- Saturated version of `lem_moment_bias` using `flrCheckKappa` and `flrMomentBound`. -/
theorem lem_moment_bias_saturated [IsFiniteMeasure P]
    (hD : IsFLRAssumpD P X ε κ v_κ) (hγ : 0 < γ) :
    |P[fun ω ↦ huberDeriv γ (ε ω) | MeasurableSpace.comap X inferInstance]| ≤ᵐ[P]
      fun _ ↦ flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) :=
  lem_moment_bias hD.saturate hγ

/-- **Second-moment Huber score bound (, line 545)** for $\kappa \le 1$:
$\mathbb{E}[H_\gamma'(\epsilon)^2 \mid X] \le 2 v_\kappa \gamma^{1 - \kappa}$ a.e. -/
theorem lem_moment_sq_of_le_one (hD : IsFLRAssumpD P X ε κ v_κ) (hκ₁ : κ ≤ 1) (hγ : 0 < γ) :
    P[fun ω ↦ huberDeriv γ (ε ω) ^ 2 | MeasurableSpace.comap X inferInstance] ≤ᵐ[P]
      fun _ ↦ 2 * v_κ * γ ^ (1 - κ) := by
  rcases (isFLRAssumpD_def P X ε κ v_κ).mp hD with ⟨hκ, _, _, hintε, hint_rpow, _, hce_rpow⟩
  exact condExp_huberDeriv_sq_ae_le hγ hκ.le hκ₁ hintε.aestronglyMeasurable hint_rpow hce_rpow

/-- **Repaired second-moment Huber score bound** for all $\kappa > 0$. -/
theorem lem_moment_sq [IsFiniteMeasure P] (hD : IsFLRAssumpD P X ε κ v_κ) (hγ : 0 < γ) :
    P[fun ω ↦ huberDeriv γ (ε ω) ^ 2 | MeasurableSpace.comap X inferInstance] ≤ᵐ[P]
      fun _ ↦ 2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) :=
  lem_moment_sq_of_le_one hD.saturate (flrCheckKappa_le_one κ) hγ

end LemMoment

/-! ### 3. Law-invariance transfers for Assumptions (A), (D), and (E) -/

section LawInvariance

private lemma isProbabilityMeasure_of_map_eq {Ω₀ Ω α : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace α] {P₀ : Measure Ω₀} {P' : Measure Ω}
    [IsProbabilityMeasure P'] {f₀ : Ω₀ → α} {f' : Ω → α} (hf₀ : AEMeasurable f₀ P₀)
    (hf' : AEMeasurable f' P') (hmap : P'.map f' = P₀.map f₀) : IsProbabilityMeasure P₀ := ⟨by
  rw [← preimage_univ (f := f₀), ← Measure.map_apply_of_aemeasurable hf₀ .univ, ← hmap,
    Measure.map_apply_of_aemeasurable hf' .univ, preimage_univ]; exact measure_univ⟩

private lemma sample_law_of_assumpD {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω₀} {P' : Measure Ω} [IsProbabilityMeasure P']
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {κ v_κ : ℝ} {n : ℕ} (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hn : 0 < n) {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i))
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    IsProbabilityMeasure P ∧ ∀ i, P'.map (X i) = P.map X₀ := by
  rcases (isFLRAssumpD_def P X₀ ε₀ κ v_κ).mp hD with ⟨_, _, hX₀, hint₀, _⟩
  have hf₀ := hX₀.aemeasurable.prodMk hint₀.aestronglyMeasurable.aemeasurable
  refine ⟨isProbabilityMeasure_of_map_eq hf₀
      ((hX ⟨0, hn⟩).aemeasurable.prodMk (hε ⟨0, hn⟩).aemeasurable) (hmap ⟨0, hn⟩), fun i ↦ ?_⟩
  rw [show P'.map (X i) = (P'.map (fun ω ↦ (X i ω, ε i ω))).map Prod.fst from
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hX i).aemeasurable.prodMk (hε i).aemeasurable)).symm,
    hmap i, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hf₀]; rfl

/-- Law invariance for Assumption (A): if `P'.map X' = P.map X₀`, then `IsFLRAssumpA` transfers
from `(P, X₀)` to `(P', X')`. -/
theorem isFLRAssumpA_of_map_eq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω₀} {P' : Measure Ω}
    {X₀ : Ω₀ → H} {X' : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    (hX' : AEMeasurable X' P') (hmap : P'.map X' = P.map X₀) : IsFLRAssumpA P' X' C_A := by
  rcases (isFLRAssumpA_def P X₀ C_A).mp hA with ⟨hCA, hX₀4, hmean₀, hker₀, hhyp₀⟩
  have hX₀ : AEMeasurable X₀ P := hX₀4.aestronglyMeasurable.aemeasurable
  have hmean' : ∫ ω, X' ω ∂P' = 0 := by
    have hL : ∫ ω, X' ω ∂P' = ∫ x, x ∂(P'.map X') :=
      (integral_map hX' aestronglyMeasurable_id).symm
    have hR : ∫ ω, X₀ ω ∂P = ∫ x, x ∂(P.map X₀) :=
      (integral_map hX₀ aestronglyMeasurable_id).symm
    rw [hL, hmap, ← hR]
    exact hmean₀
  refine (isFLRAssumpA_def P' X' C_A).mpr ⟨hCA, (memLp_map_measure_iff aestronglyMeasurable_id
      hX').mp (hmap.symm ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX₀).mpr hX₀4),
    hmean', hmap.symm ▸ hker₀, fun f ↦ ?_⟩
  have hc (k : ℕ) : Continuous (fun x : H ↦ ⟪x, f⟫_ℝ ^ k) :=
    (continuous_id.inner continuous_const).pow k
  rw [← integral_map hX' (hc 4).aestronglyMeasurable,
    ← integral_map hX' (hc 2).aestronglyMeasurable, hmap,
    integral_map hX₀ (hc 4).aestronglyMeasurable,
    integral_map hX₀ (hc 2).aestronglyMeasurable]
  exact hhyp₀ f

/-- Law invariance for Assumption (D): if `P'.map (X', ε') = P.map (X₀, ε₀)`, then `IsFLRAssumpD`
transfers from `(P, X₀, ε₀)` to `(P', X', ε')`. -/
theorem isFLRAssumpD_of_map_eq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω₀} [IsFiniteMeasure P] {P' : Measure Ω}
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {X' : Ω → H} {ε' : Ω → ℝ} {κ v_κ : ℝ}
    (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ) (hX' : Measurable X') (hε' : AEMeasurable ε' P')
    (hmap : P'.map (fun ω ↦ (X' ω, ε' ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    IsFLRAssumpD P' X' ε' κ v_κ := by
  rcases (isFLRAssumpD_def P X₀ ε₀ κ v_κ).mp hD with
    ⟨hκ, hv, hX₀, hint₀, hint_rpow₀, hce0₀, hce_rpow₀⟩
  let f₀ : Ω₀ → H × ℝ := fun ω ↦ (X₀ ω, ε₀ ω)
  let f' : Ω → H × ℝ := fun ω ↦ (X' ω, ε' ω)
  have hf₀ : AEMeasurable f₀ P := hX₀.aemeasurable.prodMk hint₀.aestronglyMeasurable.aemeasurable
  have hf' : AEMeasurable f' P' := hX'.aemeasurable.prodMk hε'
  have hP'fin : IsFiniteMeasure P' := ⟨by
    rw [← preimage_univ (f := f'), ← Measure.map_apply_of_aemeasurable hf' .univ, hmap,
      Measure.map_apply_of_aemeasurable hf₀ .univ, preimage_univ]; exact measure_lt_top P _⟩
  have hint' : Integrable ε' P' := (integrable_map_measure measurable_snd.aestronglyMeasurable
    hf').mp (hmap.symm ▸ (integrable_map_measure measurable_snd.aestronglyMeasurable hf₀).mpr hint₀)
  have h_rm : Measurable (fun p : H × ℝ ↦ |p.2| ^ (1 + κ)) :=
    (continuous_abs.measurable.comp measurable_snd).pow_const (1 + κ)
  have hint_rpow' : Integrable (fun ω ↦ |ε' ω| ^ (1 + κ)) P' :=
    (integrable_map_measure h_rm.aestronglyMeasurable hf').mp
      (hmap.symm ▸ (integrable_map_measure h_rm.aestronglyMeasurable hf₀).mpr hint_rpow₀)
  have hpre' (B : Set H) : f' ⁻¹' (B ×ˢ (Set.univ : Set ℝ)) = X' ⁻¹' B := by ext; simp [f']
  have hpre₀ (B : Set H) : f₀ ⁻¹' (B ×ˢ (Set.univ : Set ℝ)) = X₀ ⁻¹' B := by ext; simp [f₀]
  have hset_eq {ψ : H × ℝ → ℝ} (hψ : AEStronglyMeasurable ψ (P.map f₀)) {B : Set H}
      (hB : MeasurableSet B) : ∫ ω in X' ⁻¹' B, ψ (f' ω) ∂P' = ∫ ω in X₀ ⁻¹' B, ψ (f₀ ω) ∂P := by
    rw [← hpre' B, ← setIntegral_map (hB.prod .univ) (hmap.symm ▸ hψ) hf', hmap,
      setIntegral_map (hB.prod .univ) hψ hf₀, hpre₀ B]
  have hce0' : P'[ε' | MeasurableSpace.comap X' inferInstance] =ᵐ[P'] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX'.comap_le hint'
      (fun _ _ _ ↦ integrableOn_zero) (fun _ hs _ ↦ ?_) aestronglyMeasurable_zero).symm
    rcases hs with ⟨B, hB, rfl⟩
    rw [show (∫ _ in X' ⁻¹' B, (0 : ℝ) ∂P') = 0 by simp,
      hset_eq measurable_snd.aestronglyMeasurable hB,
      ← setIntegral_condExp hX₀.comap_le hint₀ ⟨B, hB, rfl⟩]
    exact ((setIntegral_congr_ae (hX₀.comap_le _ ⟨B, hB, rfl⟩)
      (hce0₀.mono fun _ hω _ ↦ hω)).trans (by simp)).symm
  have hce_rpow' :
      P'[fun ω ↦ |ε' ω| ^ (1 + κ) | MeasurableSpace.comap X' inferInstance] ≤ᵐ[P']
        fun _ ↦ v_κ := by
    by_contra hnot
    let g' : Ω → ℝ := fun ω ↦ |ε' ω| ^ (1 + κ)
    let A : Set Ω := {ω | v_κ < P'[g' | MeasurableSpace.comap X' inferInstance] ω}
    rcases (measurableSet_Ioi.preimage (stronglyMeasurable_condExp (μ := P') (f := g')
      (m := MeasurableSpace.comap X' inferInstance)).measurable :
      MeasurableSet[MeasurableSpace.comap X' inferInstance] A) with ⟨B, hB, hBA⟩
    have hBA' : X' ⁻¹' B = A := hBA
    have h1 := setIntegral_gt_gt hv.le (integrable_condExp (μ := P') (f := g')).integrableOn
      fun h0 ↦ hnot (ae_iff.mpr (by simpa [A, not_le] using h0))
    have h2 : ∫ ω in A, P'[g' | MeasurableSpace.comap X' inferInstance] ω ∂P' ≤
        P.real (X₀ ⁻¹' B) * v_κ := by
      rw [← hBA', setIntegral_condExp hX'.comap_le hint_rpow' ⟨B, hB, rfl⟩,
        hset_eq h_rm.aestronglyMeasurable hB, ← setIntegral_condExp hX₀.comap_le hint_rpow₀
          ⟨B, hB, rfl⟩]
      exact (setIntegral_mono_ae integrable_condExp.integrableOn integrableOn_const
        hce_rpow₀).trans_eq (by rw [setIntegral_const, smul_eq_mul])
    have h3 : P.real (X₀ ⁻¹' B) = P'.real A := by
      simp only [measureReal_def]; congr 1
      rw [← hBA', ← hpre' B, ← Measure.map_apply_of_aemeasurable hf' (hB.prod .univ), hmap,
        Measure.map_apply_of_aemeasurable hf₀ (hB.prod .univ), hpre₀ B]
    rw [h3] at h2; change P'.real A * v_κ < _ at h1; linarith
  exact (isFLRAssumpD_def P' X' ε' κ v_κ).mpr ⟨hκ, hv, hX', hint', hint_rpow', hce0', hce_rpow'⟩

/-- Law invariance for Assumption (E): if `P'.map X' = P.map X₀`, then `IsFLRAssumpE` transfers
from `(P, X₀)` to `(P', X')`. -/
theorem isFLRAssumpE_of_map_eq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω₀} {P' : Measure Ω}
    {X₀ : Ω₀ → H} {X' : Ω → H} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hE : IsFLRAssumpE P X₀ e s K) (hX' : AEMeasurable X' P')
    (hmap : P'.map X' = P.map X₀) : IsFLRAssumpE P' X' e s K := by
  rcases (isFLRAssumpE_def P X₀ e s K).mp hE with ⟨hK, hs, hsum, heig, hind, hsg⟩
  have hm_j (j : ℕ) : Measurable (fun x : H ↦ ⟪x, e j⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hcoord (j : ℕ) : AEMeasurable (fun ω ↦ ⟪X₀ ω, e j⟫_ℝ) P := by
    rw [show (fun ω ↦ ⟪X₀ ω, e j⟫_ℝ) = fun ω ↦ √(s j) * (⟪X₀ ω, e j⟫_ℝ / √(s j)) from
      funext fun ω ↦ by field_simp [(Real.sqrt_pos.mpr (hs j)).ne']]
    exact (hsg j).aemeasurable.const_mul _
  have hX₀ : AEMeasurable X₀ P := aemeasurable_of_tendsto_metrizable_ae'
    (fun N ↦ Finset.aemeasurable_fun_sum (Finset.range N) fun j _ ↦
      (measurable_id.smul_const (e j)).comp_aemeasurable (hcoord j))
    (ae_of_all P fun ω ↦ (e.hasSum_repr (X₀ ω)).tendsto_sum_nat.congr fun N ↦
      Finset.sum_congr rfl fun j _ ↦ by simp [e.repr_apply_apply, real_inner_comm])
  have hPprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hP'prob : IsProbabilityMeasure P' := isProbabilityMeasure_of_map_eq hX' hX₀ hmap.symm
  have hind' : iIndepFun (fun j ω ↦ ⟪X' ω, e j⟫_ℝ) P' := by
    rw [iIndepFun_iff_finset]; intro S
    have hcoord' (j : S) : AEMeasurable (fun ω ↦ ⟪X' ω, e j.1⟫_ℝ) P' :=
      (hm_j j.1).comp_aemeasurable hX'
    have hcoord₀ (j : S) : AEMeasurable (fun ω ↦ ⟪X₀ ω, e j.1⟫_ℝ) P :=
      (hm_j j.1).comp_aemeasurable hX₀
    change iIndepFun (fun (j : S) ω ↦ ⟪X' ω, e j.1⟫_ℝ) P'
    rw [iIndepFun_iff_map_fun_eq_pi_map hcoord']
    let proj : H → S → ℝ := fun x j ↦ ⟪x, e j.1⟫_ℝ
    have hproj : Measurable proj := Measurable.of_eval fun j ↦ hm_j j.1
    rw [show P'.map (fun ω (j : S) ↦ ⟪X' ω, e j.1⟫_ℝ) = (P'.map X').map proj from
        (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hX').symm, hmap,
      AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hX₀,
      show (proj ∘ X₀) = fun ω (j : S) ↦ ⟪X₀ ω, e j.1⟫_ℝ from rfl,
      (hind.restrict S).map_fun_eq_pi_map hcoord₀]
    congr 1; funext j
    rw [show (fun ω ↦ ⟪X₀ ω, e j.1⟫_ℝ) = (fun x ↦ ⟪x, e j.1⟫_ℝ) ∘ X₀ from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (hm_j j.1).aemeasurable hX₀, ← hmap,
      AEMeasurable.map_map_of_aemeasurable (hm_j j.1).aemeasurable hX']; rfl
  refine (isFLRAssumpE_def P' X' e s K).mpr ⟨hK, hs, hsum, fun j ↦ hmap.symm ▸ heig j, hind',
    fun j ↦ ?_⟩
  let ψ : H → ℝ := fun x ↦ ⟪x, e j⟫_ℝ / Real.sqrt (s j)
  have hψ : Measurable ψ := (hm_j j).div_const _
  change HasSubgaussianMGF (ψ ∘ X') K P'
  rw [← HasSubgaussianMGF.id_map_iff (hψ.comp_aemeasurable hX'),
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hX', hmap,
    AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hX₀]
  exact (HasSubgaussianMGF.id_map_iff (hψ.comp_aemeasurable hX₀)).mpr (hsg j)

end LawInvariance

/-! ### 4. Spectral effective-dimension identity and empirical noise MSE (`lem:ep`) -/

section MseBound

private lemma summable_div_add_of_nonneg {ι : Type*} {s : ι → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hsum : Summable s) {lam : ℝ} (hlam : 0 < lam) : Summable (fun k : ι ↦ s k / (s k + lam)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hs k) (by linarith [hs k]))
    (fun k ↦ div_le_div_of_nonneg_left (hs k) hlam (by linarith [hs k])) (hsum.div_const lam)

private lemma summable_inner_sq_div_add {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) {s : ι → ℝ} (hs : ∀ k, 0 ≤ s k)
    {lam : ℝ} (hlam : 0 < lam) (x : H) : Summable (fun k : ι ↦ ⟪x, e k⟫_ℝ ^ 2 / (s k + lam)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (by linarith [hs k]))
    (fun k ↦ div_le_div_of_nonneg_left (sq_nonneg _) hlam (by linarith [hs k]))
    (((e.summable_inner_mul_inner x x).congr fun k ↦ by
      rw [real_inner_comm (e k) x, ← sq]).div_const lam)

private lemma integrable_norm_sq_invSqrt {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {C_A : ℝ} (Γ : H →L[ℝ] H)
    (lam : ℝ) (hA : IsFLRAssumpA P X C_A) : Integrable (fun ω ↦
      ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X ω)‖ ^ 2) P := by
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  have hX2 := hA.memLp_two
  have hX2_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (hX2.integrable_norm_pow (by norm_num)).congr (ae_of_all P fun _ ↦ by simp)
  refine (hX2_sq.const_mul (‖T‖ ^ 2)).mono'
    ((T.continuous.norm.pow 2).comp_aestronglyMeasurable hX2.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (X ω)) 2)

/-- Spectral `L²` identity for the whitened predictor:
$\mathbb{E}[\|(\Gamma + \lambda I)^{-1/2} X\|^2] = \mathcal{N}(\lambda)$. -/
theorem integral_norm_sq_invSqrt_eq_effectiveDimension {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsFiniteMeasure P]
    {X₀ : Ω → H} {C_A lam : ℝ} (hA : IsFLRAssumpA P X₀ C_A) (hlam : 0 < lam) :
    ∫ ω, ‖ContinuousLinearMap.invSqrt
        (centeredCovarianceOperator (P.map X₀) + lam • (1 : H →L[ℝ] H)) (X₀ ω)‖ ^ 2 ∂P =
      (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam := by
  let Γ := centeredCovarianceOperator (P.map X₀)
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  have hΓ_nn := centeredCovarianceOperator_nonneg P X₀
  have hΓ_tc := hA.traceClass_cov; have hX2 := hA.memLp_two
  have hmean : ∫ ω, X₀ ω ∂P = 0 := ((isFLRAssumpA_def P X₀ C_A).mp hA).2.2.1
  obtain ⟨ι, e, s, _, hs0, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ_nn hΓ_tc
  have h_pt (ω : Ω) : ENNReal.ofReal (‖T (X₀ ω)‖ ^ 2) =
      ∑' k : ι, ENNReal.ofReal (⟪X₀ ω, e k⟫_ℝ ^ 2 / (s k + lam)) := by
    rw [ContinuousLinearMap.norm_sq_invSqrt_eq_tsum hΓ_nn hlam e s heig (X₀ ω)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (sq_nonneg _) (by linarith [hs0 k]))
      (summable_inner_sq_div_add e hs0 hlam (X₀ ω))
  have h_term (k : ι) : ∫⁻ ω, ENNReal.ofReal (⟪X₀ ω, e k⟫_ℝ ^ 2 / (s k + lam)) ∂P =
      ENNReal.ofReal (s k / (s k + lam)) := by
    have hk_int : Integrable (fun ω ↦ ⟪X₀ ω, e k⟫_ℝ ^ 2 / (s k + lam)) P :=
      (((hX2.inner_const (𝕜 := ℝ) (e k)).integrable_norm_pow (by norm_num)).congr
        (ae_of_all P fun _ ↦ by simp)).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int
        (ae_of_all P fun _ ↦ div_nonneg (sq_nonneg _) (by linarith [hs0 k])),
      integral_div, show (fun ω ↦ ⟪X₀ ω, e k⟫_ℝ ^ 2) = fun ω ↦ ⟪X₀ ω, e k⟫_ℝ * ⟪X₀ ω, e k⟫_ℝ
        from funext fun _ ↦ sq _, ← inner_centeredCovarianceOperator_map_eq_integral hX2 hmean,
      heig k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow,
      mul_one]
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (Γ.effectiveDimension_nonneg lam)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_invSqrt Γ lam hA)
    (ae_of_all P fun _ ↦ sq_nonneg _)]
  simp_rw [T] at h_pt; simp_rw [h_pt]
  have hm_k (k : ι) : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (⟪X₀ ω, e k⟫_ℝ ^ 2 / (s k + lam))) P := by
    have hc : Continuous (fun x : H ↦ ⟪x, e k⟫_ℝ ^ 2 / (s k + lam)) :=
      ((continuous_id.inner continuous_const).pow 2).div_const (s k + lam)
    exact (hc.comp_aestronglyMeasurable hX2.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hm_k]
  simp_rw [h_term, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ div_nonneg (hs0 k) (by linarith [hs0 k])) (summable_div_add_of_nonneg hs0 hs_sum hlam)]
  dsimp only [Γ]; rw [ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn hΓ_tc hlam e s heig]

section ResidualHelpers

private lemma abs_flrNoiseResidual_ae_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {X : Ω → H} {ε : Ω → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ ω ∂P, |flrNoiseResidual P γ X ε ω| ≤ 2 * γ := by
  have h1 : ∀ᵐ ω ∂P, |huberDeriv γ (ε ω)| ≤ γ := ae_of_all P fun ω ↦ abs_huberDeriv_le hγ (ε ω)
  filter_upwards [h1,
    ae_bdd_abs_condExp_of_ae_bdd_abs (m := MeasurableSpace.comap X inferInstance) h1] with ω _ _
  rw [flrNoiseResidual_def]; linarith [abs_sub (huberDeriv γ (ε ω))
    (P[fun ω' ↦ huberDeriv γ (ε ω') | MeasurableSpace.comap X inferInstance] ω)]

private lemma measurable_comap_flrNoiseResidual {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] (P : Measure Ω) (γ : ℝ) (X : Ω → H) (ε : Ω → ℝ) :
    Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, ε ω)) inferInstance]
      (flrNoiseResidual P γ X ε) := by
  have hP : Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, ε ω)) inferInstance]
      (fun ω ↦ (X ω, ε ω)) := comap_measurable _
  exact ((lipschitzWith_huberDeriv γ).continuous.measurable.comp (measurable_snd.comp hP)).sub
    (stronglyMeasurable_condExp.measurable.mono (measurable_fst.comp hP).comap_le le_rfl)

private lemma aesm_flrNoiseResidual {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {γ : ℝ} {X : Ω → H} {ε : Ω → ℝ} (hX : Measurable X) (hε : Measurable ε) :
    AEStronglyMeasurable (flrNoiseResidual P γ X ε) P :=
  ((measurable_comap_flrNoiseResidual P γ X ε).mono (hX.prodMk hε).comap_le
    le_rfl).aestronglyMeasurable

private lemma condExp_flrNoiseResidual_ae_eq_zero {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (hX : Measurable X) (hε : AEStronglyMeasurable ε P) :
    P[flrNoiseResidual P γ X ε | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
  let ψ : Ω → ℝ := fun ω ↦ huberDeriv γ (ε ω)
  have hψ_int : Integrable ψ P := (integrable_const γ).mono'
    ((lipschitzWith_huberDeriv γ).continuous.comp_aestronglyMeasurable hε)
    (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_huberDeriv_le hγ (ε ω))
  have hcond := condExp_of_stronglyMeasurable hX.comap_le (stronglyMeasurable_condExp
    (m := MeasurableSpace.comap X inferInstance) (μ := P) (f := ψ)) integrable_condExp
  rw [show flrNoiseResidual P γ X ε = ψ - P[ψ | MeasurableSpace.comap X inferInstance] from
    funext fun _ ↦ flrNoiseResidual_def ..]
  filter_upwards [condExp_sub hψ_int integrable_condExp
    (MeasurableSpace.comap X inferInstance)] with ω hω
  simp only [Pi.zero_apply] at *; rw [hω, Pi.sub_apply, hcond, sub_self]

private lemma condExp_flrNoiseResidual_sq_ae_le {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ}
    {κ v_κ γ : ℝ} (hD : IsFLRAssumpD P X ε κ v_κ) (hγ : 0 < γ) :
    P[fun ω ↦ flrNoiseResidual P γ X ε ω ^ 2 | MeasurableSpace.comap X inferInstance] ≤ᵐ[P]
      fun _ ↦ 2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) := by
  rcases (isFLRAssumpD_def P X ε κ v_κ).mp hD with ⟨_, _, hX, hintε, _, _, _⟩
  let ψ : Ω → ℝ := fun ω ↦ huberDeriv γ (ε ω)
  let g : Ω → ℝ := P[ψ | MeasurableSpace.comap X inferInstance]
  have hψ_lp : MemLp ψ 2 P := MemLp.of_bound
    ((lipschitzWith_huberDeriv γ).continuous.comp_aestronglyMeasurable hintε.aestronglyMeasurable)
    γ (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_huberDeriv_le hγ.le (ε ω))
  have hg_lp : MemLp g 2 P := MemLp.of_bound
    (stronglyMeasurable_condExp.mono hX.comap_le).aestronglyMeasurable γ
    ((ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all P fun ω ↦ abs_huberDeriv_le hγ.le (ε ω))).mono
      fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hce_cross : P[(fun ω ↦ 2 * g ω) * ψ | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ 2 * g ω ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp.const_mul 2 :
        StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ 2 * g ω))
      ((hg_lp.const_mul 2).integrable_mul hψ_lp) (hψ_lp.integrable one_le_two)] with ω hω
    rw [hω, Pi.mul_apply]; change 2 * g ω * g ω = 2 * g ω ^ 2; ring
  have hce_g2 :
      P[fun x ↦ g x ^ 2 | MeasurableSpace.comap X inferInstance] = fun x ↦ g x ^ 2 :=
    condExp_of_stronglyMeasurable hX.comap_le (stronglyMeasurable_condExp.pow 2)
      hg_lp.integrable_sq
  rw [show (fun ω ↦ flrNoiseResidual P γ X ε ω ^ 2) =
      ((fun ω ↦ ψ ω ^ 2) - (fun ω ↦ 2 * g ω) * ψ) + fun ω ↦ g ω ^ 2 from by
    ext ω; rw [flrNoiseResidual_def]; dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring]
  filter_upwards [condExp_add (hψ_lp.integrable_sq.sub ((hg_lp.const_mul 2).integrable_mul hψ_lp))
    hg_lp.integrable_sq (MeasurableSpace.comap X inferInstance), condExp_sub hψ_lp.integrable_sq
    ((hg_lp.const_mul 2).integrable_mul hψ_lp) (MeasurableSpace.comap X inferInstance),
    hce_cross, lem_moment_sq hD hγ] with ω haddω hsubω hcrω hmω
  rw [haddω, Pi.add_apply, hsubω, Pi.sub_apply, hcrω, hce_g2]
  dsimp only at *; linarith [sq_nonneg (g ω)]

private lemma integral_mul_flrNoiseResidual_sq_le {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ}
    {κ v_κ γ : ℝ} (hD : IsFLRAssumpD P X ε κ v_κ) (hγ : 0 < γ) (hε : Measurable ε)
    {Φ : Ω → ℝ} (hΦ_nn : ∀ ω, 0 ≤ Φ ω)
    (hΦ_mX : StronglyMeasurable[MeasurableSpace.comap X inferInstance] Φ)
    (hΦ_int : Integrable Φ P) :
    Integrable (fun ω ↦ Φ ω * flrNoiseResidual P γ X ε ω ^ 2) P ∧
      ∫ ω, Φ ω * flrNoiseResidual P γ X ε ω ^ 2 ∂P ≤
        2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * ∫ ω, Φ ω ∂P := by
  have hX : Measurable X := ((isFLRAssumpD_def P X ε κ v_κ).mp hD).2.2.1
  have hη_bdd := abs_flrNoiseResidual_ae_le (P := P) (X := X) (ε := ε) hγ.le
  have hη2_int : Integrable (fun ω ↦ flrNoiseResidual P γ X ε ω ^ 2) P :=
    (MemLp.of_bound (aesm_flrNoiseResidual hX hε) (2 * γ)
      (hη_bdd.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)).integrable_sq
  have hΦη2_int : Integrable (fun ω ↦ Φ ω * flrNoiseResidual P γ X ε ω ^ 2) P :=
    (hΦ_int.const_mul ((2 * γ) ^ 2)).mono'
      (hΦ_int.aestronglyMeasurable.mul hη2_int.aestronglyMeasurable)
      (hη_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hΦ_nn ω) (sq_nonneg _)), mul_comm, ← sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hω 2) (hΦ_nn ω))
  refine ⟨hΦη2_int, ?_⟩
  let C : ℝ := 2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ)
  rw [← integral_condExp hX.comap_le, show C * ∫ ω, Φ ω ∂P = ∫ ω, Φ ω * C ∂P by
    rw [integral_mul_const, mul_comm]]
  refine integral_mono_ae integrable_condExp (hΦ_int.mul_const C) ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hΦ_mX hΦη2_int hη2_int,
    condExp_flrNoiseResidual_sq_ae_le hD hγ] with ω hpω hcω
  rw [show P[fun ω' ↦ Φ ω' * flrNoiseResidual P γ X ε ω' ^ 2 |
      MeasurableSpace.comap X inferInstance] ω = Φ ω * P[fun ω' ↦ flrNoiseResidual P γ X ε ω' ^ 2
      | MeasurableSpace.comap X inferInstance] ω from hpω]
  exact mul_le_mul_of_nonneg_left hcω (hΦ_nn ω)

private lemma memLp_invSqrt_smul_flrNoiseResidual {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ}
    {C_A γ : ℝ} (Γ : H →L[ℝ] H) (lam : ℝ) (hA : IsFLRAssumpA P X C_A) (hγ : 0 ≤ γ)
    (hX : Measurable X) (hε : Measurable ε) : MemLp (fun ω ↦ flrNoiseResidual P γ X ε ω •
      ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X ω)) 2 P := by
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  have hX2 := hA.memLp_two
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ flrNoiseResidual P γ X ε ω • T (X ω)) P :=
    (aesm_flrNoiseResidual hX hε).smul
      (T.continuous.comp_aestronglyMeasurable hX2.aestronglyMeasurable)
  have hX2_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (hX2.integrable_norm_pow (by norm_num)).congr (ae_of_all P fun _ ↦ by simp)
  refine (memLp_two_iff_integrable_sq_norm hZ_meas).mpr <|
    (hX2_sq.const_mul ((2 * γ * ‖T‖) ^ 2)).mono' (hZ_meas.norm.pow 2) ?_
  filter_upwards [abs_flrNoiseResidual_ae_le (P := P) (X := X) (ε := ε) hγ] with ω hηω
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, mul_pow _ ‖T‖,
    mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hηω 2)
    ((pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (X ω)) 2).trans_eq (mul_pow ‖T‖ _ 2))
    (sq_nonneg _) (by positivity)

private lemma iIndepFun_invSqrt_smul_flrNoiseResidual {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ} (T : H →L[ℝ] H) (γ : ℝ)
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P) :
    iIndepFun (fun i ω ↦ flrNoiseResidual P γ (X i) (ε i) ω • T (X i ω)) P :=
  iIndep_of_iIndep_of_le hindep fun i ↦ Measurable.comap_le
    ((measurable_comap_flrNoiseResidual P γ (X i) (ε i)).smul
      (T.continuous.measurable.comp (measurable_fst.comp (comap_measurable _))))

section HilbertRes

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [SecondCountableTopology H] in
private lemma integral_invSqrt_smul_flrNoiseResidual_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} {ε : Ω → ℝ} {C_A γ : ℝ} (Γ : H →L[ℝ] H) (lam : ℝ)
    (hA : IsFLRAssumpA P X C_A) (hγ : 0 ≤ γ) (hX : Measurable X) (hε : Measurable ε) :
    ∫ ω, flrNoiseResidual P γ X ε ω •
      ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X ω) ∂P = 0 := by
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let Z : Ω → H := fun ω ↦ flrNoiseResidual P γ X ε ω • T (X ω)
  have hZ_int := (memLp_invSqrt_smul_flrNoiseResidual Γ lam hA hγ hX hε).integrable one_le_two
  have hη_int : Integrable (flrNoiseResidual P γ X ε) P := (integrable_const (2 * γ)).mono'
    (aesm_flrNoiseResidual hX hε) ((abs_flrNoiseResidual_ae_le (P := P) (X := X) (ε := ε)
      hγ).mono fun _ hω ↦ by simpa using hω)
  have h_inner_zero (u : H) : ⟪u, ∫ ω, Z ω ∂P⟫_ℝ = 0 := by
    rw [← show ∫ ω, ⟪u, Z ω⟫_ℝ ∂P = ⟪u, ∫ ω, Z ω ∂P⟫_ℝ from (innerSL ℝ u).integral_comp_comm hZ_int]
    let g : Ω → ℝ := fun ω ↦ ⟪u, T (X ω)⟫_ℝ
    have hg_mX : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
      (continuous_const.inner T.continuous).measurable.stronglyMeasurable.comp_measurable
        (comap_measurable X)
    have h_eq : (fun ω ↦ ⟪u, Z ω⟫_ℝ) = g * flrNoiseResidual P γ X ε := by
      ext ω; simp [Z, g, real_inner_smul_right, mul_comm]
    rw [h_eq, ← integral_condExp hX.comap_le]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_mX
      (h_eq ▸ (innerSL ℝ u).integrable_comp hZ_int) hη_int,
      condExp_flrNoiseResidual_ae_eq_zero (P := P) hγ hX hε.aestronglyMeasurable] with ω hω hz
    rw [hω, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [← real_inner_self_eq_norm_sq]; exact h_inner_zero _))

private lemma integral_norm_sq_invSqrt_smul_flrNoiseResidual_le {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ} {C_A κ v_κ lam γ : ℝ}
    (hA : IsFLRAssumpA P X C_A) (hD : IsFLRAssumpD P X ε κ v_κ)
    (hlam : 0 < lam) (hγ : 0 < γ) (hε : Measurable ε) :
    let Γ := centeredCovarianceOperator (P.map X)
    ∫ ω, ‖flrNoiseResidual P γ X ε ω •
        ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X ω)‖ ^ 2 ∂P ≤
      2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam := by
  intro Γ
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  rw [show (fun ω ↦ ‖flrNoiseResidual P γ X ε ω • T (X ω)‖ ^ 2) =
      fun ω ↦ ‖T (X ω)‖ ^ 2 * flrNoiseResidual P γ X ε ω ^ 2 by
    ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  exact ((integral_mul_flrNoiseResidual_sq_le hD hγ hε (fun _ ↦ sq_nonneg _)
    ((T.continuous.norm.pow 2).measurable.stronglyMeasurable.comp_measurable (comap_measurable X))
    (integrable_norm_sq_invSqrt Γ lam hA)).2).trans_eq
    (by rw [integral_norm_sq_invSqrt_eq_effectiveDimension hA hlam])

end HilbertRes

end ResidualHelpers

private lemma lem_ep_mse_aux {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω₀} {P' : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A κ v_κ lam γ : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P')
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    let T := ContinuousLinearMap.invSqrt
      (centeredCovarianceOperator (P.map X₀) + lam • (1 : H →L[ℝ] H))
    let S : Ω → H := fun ω ↦ T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω •
      X i ω)
    AEStronglyMeasurable S P' ∧ Integrable (fun ω ↦ ‖S ω‖ ^ 2) P' ∧
      ∫ ω, ‖S ω‖ ^ 2 ∂P' ≤ 2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
        (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam / n := by
  intro T S
  have hP'prob : IsProbabilityMeasure P' := hindep.isProbabilityMeasure
  obtain ⟨_, hmapX⟩ := sample_law_of_assumpD hD hn hX hε hmap
  let Γ := centeredCovarianceOperator (P.map X₀)
  let Z : Fin n → Ω → H := fun i ω ↦ flrNoiseResidual P' γ (X i) (ε i) ω • T (X i ω)
  have hAi (i : Fin n) := isFLRAssumpA_of_map_eq hA (hX i).aemeasurable (hmapX i)
  have hDi (i : Fin n) := isFLRAssumpD_of_map_eq hD (hX i) (hε i).aemeasurable (hmap i)
  have hZ_mem (i : Fin n) : MemLp (Z i) 2 P' :=
    memLp_invSqrt_smul_flrNoiseResidual Γ lam (hAi i) hγ.le (hX i) (hε i)
  have hsum_mem (u : Finset (Fin n)) : MemLp (fun ω ↦ ∑ i ∈ u, Z i ω) 2 P' := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      have h' : MemLp (fun ω ↦ Z a ω + ∑ i ∈ u, Z i ω) 2 P' := (hZ_mem a).add ih
      simpa only [Finset.sum_insert ha] using h'
  have heq_S : S = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω := by
    ext ω; simp [S, Z, map_smul, map_sum]
  have hS_lp : MemLp S 2 P' := heq_S ▸ (hsum_mem Finset.univ).const_smul (n : ℝ)⁻¹
  have h_sum_sq := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (μ := P') (X := Z)
    (s := Finset.univ) (fun i _ ↦ hZ_mem i)
    (fun i _ ↦ integral_invSqrt_smul_flrNoiseResidual_eq_zero Γ lam (hAi i) hγ.le (hX i) (hε i))
    (fun i _ j _ hij ↦ (iIndepFun_invSqrt_smul_flrNoiseResidual T γ hindep).indepFun hij)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hS_lp.aestronglyMeasurable,
    (hS_lp.integrable_norm_pow (by norm_num)).congr (ae_of_all P' fun _ ↦ by simp), ?_⟩
  rw [show (fun ω ↦ ‖S ω‖ ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, Z i ω‖ ^ 2 from
    funext fun ω ↦ by rw [heq_S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      mul_pow], integral_const_mul, h_sum_sq]
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ω, ‖Z i ω‖ ^ 2 ∂P'
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n,
          (2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam) := by
        gcongr with i
        have hΓi : centeredCovarianceOperator (P'.map (X i)) = Γ := by simp only [Γ, hmapX i]
        simpa only [hΓi] using
          integral_norm_sq_invSqrt_smul_flrNoiseResidual_le (hAi i) (hDi i) hlam hγ (hε i)
    _ = 2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- Two-space empirical noise mean-square error bound. -/
theorem lem_ep_mse_of_map_eq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω₀} {P' : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A κ v_κ lam γ : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P')
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    ∫ ω, ‖ContinuousLinearMap.invSqrt
        (centeredCovarianceOperator (P.map X₀) + lam • (1 : H →L[ℝ] H))
        ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω)‖ ^ 2 ∂P' ≤
      2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
        (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam / n :=
  (lem_ep_mse_aux hA hD hn hlam hγ hX hε hindep hmap).2.2

/-- **Mean-square error bound for whitened adaptive Huber noise (, line 493)**:
$\mathbb{E}\|(\Gamma + \lambda I)^{-1/2} n^{-1} \sum_i X_i \eta_i\|^2
\le 2 v_{\check{\kappa}} \gamma^{1 - \check{\kappa}} \mathcal{N}(\lambda) / n$. -/
theorem lem_ep_mse {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {P : Measure Ω} {X₀ : Ω → H} {ε₀ : Ω → ℝ} {C_A κ v_κ lam γ : ℝ} {n : ℕ}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P)
    (hmap : ∀ i, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    ∫ ω, ‖ContinuousLinearMap.invSqrt
        (centeredCovarianceOperator (P.map X₀) + lam • (1 : H →L[ℝ] H))
        ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖ ^ 2 ∂P ≤
      2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
        (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam / n :=
  lem_ep_mse_of_map_eq hA hD hn hlam hγ hX hε hindep hmap

end MseBound

/-! ### 5. Sharper $\delta$-free Yurinsky concentration bound -/

section YurinskyBound

private lemma two_mul_factorial_le_factorial_two_mul :
    ∀ m : ℕ, 1 ≤ m → 2 * m ! ≤ (2 * m)!
  | 0, hm => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := two_mul_factorial_le_factorial_two_mul (m + 1) (by omega)
    rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega,
      Nat.factorial_succ (2 * (m + 1) + 1), Nat.factorial_succ (2 * (m + 1)),
      Nat.factorial_succ (m + 1)]
    have hmul : m + 2 ≤ (2 * (m + 1) + 2) * (2 * (m + 1) + 1) := by nlinarith
    calc 2 * ((m + 2) * (m + 1)!) = (m + 2) * (2 * (m + 1)!) := by ring
      _ ≤ (2 * (m + 1) + 2) * (2 * (m + 1) + 1) * (2 * (m + 1))! := Nat.mul_le_mul hmul ih
      _ = (2 * (m + 1) + 2) * ((2 * (m + 1) + 1) * (2 * (m + 1))!) := by ring

private lemma two_mul_factorial_succ_le_factorial_two_mul_add_one :
    ∀ m : ℕ, 1 ≤ m → 2 * (m + 1)! ≤ (2 * m + 1)!
  | 0, hm => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := two_mul_factorial_succ_le_factorial_two_mul_add_one (m + 1) (by omega)
    rw [show 2 * (m + 2) + 1 = (2 * (m + 1) + 2) + 1 by omega,
      Nat.factorial_succ (2 * (m + 1) + 2), Nat.factorial_succ (2 * (m + 1) + 1),
      Nat.factorial_succ (m + 2)]
    have hmul : m + 3 ≤ (2 * (m + 1) + 3) * (2 * (m + 1) + 2) := by nlinarith
    calc 2 * ((m + 3) * (m + 2)!) = (m + 3) * (2 * (m + 2)!) := by ring
      _ ≤ (2 * (m + 1) + 3) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1)! := Nat.mul_le_mul hmul ih
      _ = (2 * (m + 1) + 3) * ((2 * (m + 1) + 2) * (2 * (m + 1) + 1)!) := by ring

section YurinskyHilbert

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma effectiveDimension_pos_of_assumpE {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} {C_A lam : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X C_A) (hE : IsFLRAssumpE P X e s K) (hlam : 0 < lam) :
    0 < (centeredCovarianceOperator (P.map X)).effectiveDimension lam := by
  rcases (isFLRAssumpE_def P X e s K).mp hE with ⟨_, hs, hsum, heig, _, _⟩
  rw [ContinuousLinearMap.effectiveDimension_eq_tsum (centeredCovarianceOperator_nonneg P X)
    hA.traceClass_cov hlam e s heig]
  exact (div_pos (hs 0) (by linarith [hs 0])).trans_le
    ((summable_div_add_of_nonneg (fun j ↦ (hs j).le) hsum hlam).le_tsum 0
      fun j _ ↦ div_nonneg (hs j).le (by linarith [hs j]))

private lemma integral_norm_sq_invSqrt_pow_le {P : Measure Ω}
    {X : Ω → H} {C_A lam : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X C_A) (hE : IsFLRAssumpE P X e s K) (hlam : 0 < lam)
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun ω ↦ (‖ContinuousLinearMap.invSqrt
      (centeredCovarianceOperator (P.map X) + lam • (1 : H →L[ℝ] H)) (X ω)‖ ^ 2) ^ m) P ∧
      ∫ ω, (‖ContinuousLinearMap.invSqrt
          (centeredCovarianceOperator (P.map X) + lam • (1 : H →L[ℝ] H)) (X ω)‖ ^ 2) ^ m ∂P ≤
        2 * (m.factorial : ℝ) *
          (2 * (K : ℝ) * (centeredCovarianceOperator (P.map X)).effectiveDimension lam) ^ m := by
  rcases (isFLRAssumpE_def P X e s K).mp hE with ⟨_, hs, hsum, heig, hind, hsg⟩
  have hPprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Γ := centeredCovarianceOperator (P.map X); let N := Γ.effectiveDimension lam
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let W : Ω → ℝ := fun ω ↦ ‖T (X ω)‖ ^ 2
  have hN := effectiveDimension_pos_of_assumpE hA hE hlam
  have hΓ_nn := centeredCovarianceOperator_nonneg P X
  let a : ℕ → ℝ := fun k ↦ (s k / (s k + lam)) / N
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X ω, e k⟫_ℝ / Real.sqrt (s k)
  have ha_pos (k : ℕ) : 0 < a k := div_pos (div_pos (hs k) (by linarith [hs k])) hN
  have hsum_a : Summable a :=
    (summable_div_add_of_nonneg (fun k ↦ (hs k).le) hsum hlam).div_const N
  have htsum_a : ∑' k : ℕ, a k = 1 := by
    dsimp only [a]; rw [tsum_div_const, ← ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn
      hA.traceClass_cov hlam e s heig, div_self hN.ne']
  have hW_sum (ω : Ω) :
      Summable (fun k : ℕ ↦ a k * Y k ω ^ 2) ∧ W ω / N = ∑' k : ℕ, a k * Y k ω ^ 2 := by
    have hterm (k : ℕ) : a k * Y k ω ^ 2 = (⟪X ω, e k⟫_ℝ ^ 2 / (s k + lam)) / N := by
      dsimp only [a, Y]; rw [div_pow, Real.sq_sqrt (hs k).le]; field_simp [(hs k).ne']
    refine ⟨((summable_inner_sq_div_add e (fun k ↦ (hs k).le) hlam (X ω)).div_const N).congr
      fun k ↦ (hterm k).symm, ?_⟩
    simp_rw [hterm, tsum_div_const]
    exact congrArg (· / N) (ContinuousLinearMap.norm_sq_invSqrt_eq_tsum hΓ_nn hlam e s heig (X ω))
  have h_pt (ω : Ω) :
      ENNReal.ofReal ((W ω / N) ^ m) ≤ ∑' k : ℕ, ENNReal.ofReal (a k * Y k ω ^ (2 * m)) := by
    refine le_of_tendsto (((ENNReal.continuous_ofReal.comp (continuous_pow m)).tendsto _).comp
      ((hW_sum ω).2 ▸ (hW_sum ω).1.hasSum.tendsto_sum_nat))
      (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    set S : ℝ := ∑ k ∈ Finset.range M, a k
    have hS_pos : 0 < S := (ha_pos 0).trans_le (Finset.single_le_sum
      (fun k _ ↦ (ha_pos k).le) (Finset.mem_range.mpr hM))
    have hS_le : S ≤ 1 := htsum_a ▸ hsum_a.sum_le_tsum (Finset.range M) fun k _ ↦ (ha_pos k).le
    have hjens := (convexOn_pow m : ConvexOn ℝ (Ici (0 : ℝ)) (· ^ m)).map_sum_le
      (t := Finset.range M) (w := fun k ↦ a k / S) (p := fun k ↦ Y k ω ^ 2)
      (fun k _ ↦ div_nonneg (ha_pos k).le hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne']) (fun k _ ↦ sq_nonneg (Y k ω))
    have h_pow : (∑ k ∈ Finset.range M, a k * Y k ω ^ 2) ^ m ≤
        ∑ k ∈ Finset.range M, a k * Y k ω ^ (2 * m) := by
      have hfac_eq : ∑ k ∈ Finset.range M, a k * Y k ω ^ 2 =
          S * ∑ k ∈ Finset.range M, (a k / S) • Y k ω ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
      rw [hfac_eq, mul_pow]
      refine (mul_le_mul_of_nonneg_left hjens (pow_nonneg hS_pos.le m)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hSm : S ^ m * (a k / S) ≤ a k := by
        rw [← Nat.sub_add_cancel hm, pow_succ, mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
        exact mul_le_of_le_one_left (ha_pos k).le (pow_le_one₀ hS_pos.le hS_le)
      rw [smul_eq_mul, ← mul_assoc, ← pow_mul]
      exact mul_le_mul_of_nonneg_right hSm ((even_two_mul m).pow_nonneg (Y k ω))
    exact (ENNReal.ofReal_le_ofReal h_pow).trans <| (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (ha_pos k).le ((even_two_mul m).pow_nonneg _)).trans_le (sum_le_tsum _)
  have hY_int (k : ℕ) : Integrable (fun ω ↦ Y k ω ^ (2 * m)) P :=
    ((by simpa using (hsg k).memLp (2 * m) : MemLp (Y k) (2 * m : ℕ) P).integrable_norm_pow
      (by omega)).congr (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs, (even_two_mul m).pow_abs])
  let C : ℝ := 2 * (2 * (K : ℝ)) ^ m * (m.factorial : ℝ)
  have h_lint_le : ∫⁻ ω, ENNReal.ofReal ((W ω / N) ^ m) ∂P ≤ ENNReal.ofReal C := calc
    ∫⁻ ω, ENNReal.ofReal ((W ω / N) ^ m) ∂P
        ≤ ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (a k * Y k ω ^ (2 * m)) ∂P := lintegral_mono h_pt
    _ = ∑' k : ℕ, ENNReal.ofReal (a k * ∫ ω, Y k ω ^ (2 * m) ∂P) := by
        rw [lintegral_tsum fun k ↦
          ((hY_int k).const_mul (a k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
        exact tsum_congr fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hY_int k).const_mul (a k))
              (ae_of_all P fun _ ↦ mul_nonneg (ha_pos k).le ((even_two_mul m).pow_nonneg _)),
            integral_const_mul]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k * C) := tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ((hsg k).integral_pow_two_mul_le hm) (ha_pos k).le)
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (ha_pos k).le (by dsimp only [C]; positivity))
          (hsum_a.mul_right C), tsum_mul_right, htsum_a, one_mul]
  have hWN_meas : AEStronglyMeasurable (fun ω ↦ (W ω / N) ^ m) P :=
    (((T.continuous.norm.pow 2).div_const N).pow m).comp_aestronglyMeasurable
      hA.memLp_two.aestronglyMeasurable
  have hWN_int : Integrable (fun ω ↦ (W ω / N) ^ m) P :=
    ⟨hWN_meas, (hasFiniteIntegral_iff_ofReal
      (ae_of_all P fun _ ↦ pow_nonneg (div_nonneg (sq_nonneg _) hN.le) m)).mpr
      (h_lint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hWN_le : ∫ ω, (W ω / N) ^ m ∂P ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all P fun _ ↦ pow_nonneg (div_nonneg (sq_nonneg _) hN.le) m) hWN_meas]
    exact ENNReal.toReal_le_of_le_ofReal (by dsimp only [C]; positivity) h_lint_le
  have hW_eq : (fun ω ↦ W ω ^ m) = fun ω ↦ N ^ m * (W ω / N) ^ m := by
    ext ω; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hN.ne')]
  change Integrable (fun ω ↦ W ω ^ m) P ∧
    ∫ ω, W ω ^ m ∂P ≤ 2 * (m.factorial : ℝ) * (2 * (K : ℝ) * N) ^ m
  rw [hW_eq, integral_const_mul]; refine ⟨hWN_int.const_mul _, ?_⟩
  exact (mul_le_mul_of_nonneg_left hWN_le (by positivity)).trans_eq
    (by dsimp only [C]; rw [mul_pow]; ring)

private lemma integral_sqrt_invSqrt_pow_le {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} {C_A lam : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X C_A) (hE : IsFLRAssumpE P X e s K) (hlam : 0 < lam)
    {p : ℕ} (hp : 3 ≤ p) :
    let N := (centeredCovarianceOperator (P.map X)).effectiveDimension lam
    let W : Ω → ℝ := fun ω ↦ ‖ContinuousLinearMap.invSqrt
      (centeredCovarianceOperator (P.map X) + lam • (1 : H →L[ℝ] H)) (X ω)‖ ^ 2
    Integrable (fun ω ↦ Real.sqrt (W ω) ^ p) P ∧
      ∫ ω, Real.sqrt (W ω) ^ p ∂P ≤
        (p.factorial : ℝ) * (2 * (K : ℝ) * N) * Real.sqrt (2 * (K : ℝ) * N) ^ (p - 2) := by
  intro N W
  have hN_nn := (centeredCovarianceOperator (P.map X)).effectiveDimension_nonneg lam
  have h_mem (k : ℕ) (hk : 1 ≤ k) : MemLp (fun ω ↦ Real.sqrt (W ω) ^ k) 2 P ∧
      ∫ ω, (Real.sqrt (W ω) ^ k) ^ 2 ∂P ≤ 2 * (k.factorial : ℝ) * (2 * (K : ℝ) * N) ^ k := by
    obtain ⟨hk_int, hk_le⟩ := integral_norm_sq_invSqrt_pow_le hA hE hlam hk
    have hsq (ω : Ω) : (Real.sqrt (W ω) ^ k) ^ 2 = W ω ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (sq_nonneg _)]
    have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (W ω) ^ k) P :=
      (((ContinuousLinearMap.invSqrt (centeredCovarianceOperator (P.map X) +
        lam • (1 : H →L[ℝ] H))).continuous.norm.pow 2).sqrt.pow k).comp_aestronglyMeasurable
        hA.memLp_two.aestronglyMeasurable
    refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr (hk_int.congr (ae_of_all P fun ω ↦ ?_)),
      by simpa only [hsq] using hk_le⟩
    dsimp only
    rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) k)]
    exact (hsq ω).symm
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · obtain ⟨hm_int, hm_le⟩ := integral_norm_sq_invSqrt_pow_le hA hE hlam (by omega : 1 ≤ m)
    have heq : (fun ω ↦ Real.sqrt (W ω) ^ (2 * m)) = fun ω ↦ W ω ^ m := by
      ext ω; rw [pow_mul, Real.sq_sqrt (sq_nonneg _)]
    have hfac : (2 * (m.factorial : ℝ)) ≤ ((2 * m).factorial : ℝ) := by
      exact_mod_cast two_mul_factorial_le_factorial_two_mul m (by omega)
    have hpow : (2 * (K : ℝ) * N) ^ m =
        (2 * (K : ℝ) * N) * Real.sqrt (2 * (K : ℝ) * N) ^ (2 * m - 2) := by
      rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul, Real.sq_sqrt (by positivity),
        ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    refine ⟨heq ▸ hm_int, (heq ▸ hm_le).trans ?_⟩
    rw [hpow, mul_assoc ((2 * m).factorial : ℝ)]; gcongr
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨hf2, hWm_le⟩ := h_mem m hm1
    obtain ⟨hg2, hWm1_le⟩ := h_mem (m + 1) (hm1.trans (Nat.le_succ m))
    have h_prod (ω : Ω) :
        Real.sqrt (W ω) ^ (2 * m + 1) = Real.sqrt (W ω) ^ m * Real.sqrt (W ω) ^ (m + 1) := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hf2) (by simpa using hg2)
    have hL : ∫ ω, ‖Real.sqrt (W ω) ^ m‖ * ‖Real.sqrt (W ω) ^ (m + 1)‖ ∂P =
        ∫ ω, Real.sqrt (W ω) ^ (2 * m + 1) ∂P := integral_congr_ae (ae_of_all P fun ω ↦ by
      simp only [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), h_prod ω])
    have hRn (k : ℕ) : (∫ ω, ‖Real.sqrt (W ω) ^ k‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ ω, (Real.sqrt (W ω) ^ k) ^ 2 ∂P) := by
      rw [← Real.sqrt_eq_rpow]; congr 1; exact integral_congr_ae (ae_of_all P fun ω ↦ by
        simp only [Real.rpow_two, Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)])
    rw [hL, hRn m, hRn (m + 1)] at hcs
    have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hfac2 : (2 * ((m + 1).factorial : ℝ)) ≤ ((2 * m + 1).factorial : ℝ) := by
      exact_mod_cast two_mul_factorial_succ_le_factorial_two_mul_add_one m hm1
    have hpow : (2 * (K : ℝ) * N) ^ m * Real.sqrt (2 * (K : ℝ) * N) =
        (2 * (K : ℝ) * N) * Real.sqrt (2 * (K : ℝ) * N) ^ (2 * m + 1 - 2) := by
      rw [show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul,
        Real.sq_sqrt (by positivity), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
    refine ⟨(funext h_prod) ▸ hf2.integrable_mul hg2, ?_⟩
    calc ∫ ω, Real.sqrt (W ω) ^ (2 * m + 1) ∂P
        ≤ Real.sqrt ((∫ ω, (Real.sqrt (W ω) ^ m) ^ 2 ∂P) *
            (∫ ω, (Real.sqrt (W ω) ^ (m + 1)) ^ 2 ∂P)) := by
          rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _]; exact hcs
      _ ≤ Real.sqrt ((2 * ((m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) ^ m) ^ 2 *
            (2 * (K : ℝ) * N)) := Real.sqrt_le_sqrt <|
          (mul_le_mul hWm_le hWm1_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans
            ((by gcongr : (2 * (m.factorial : ℝ) * (2 * (K : ℝ) * N) ^ m) *
              (2 * ((m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) ^ (m + 1)) ≤
              (2 * ((m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) ^ m) *
              (2 * ((m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) ^ (m + 1))).trans_eq
              (by rw [pow_succ]; ring))
      _ = 2 * ((m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) ^ m * Real.sqrt (2 * (K : ℝ) * N) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ ((2 * m + 1).factorial : ℝ) * (2 * (K : ℝ) * N) *
            Real.sqrt (2 * (K : ℝ) * N) ^ (2 * m + 1 - 2) := by
          rw [mul_assoc (2 * ((m + 1).factorial : ℝ) : ℝ), hpow,
            mul_assoc ((2 * m + 1).factorial : ℝ)]; gcongr

/-- **Yurinsky factorial moment condition** for the whitened Huber score residual vector
`flrNoiseResidual P γ X ε ω • invSqrt (Γ + lam • 1) (X ω)`. -/
theorem hasYurinskyMoments_invSqrt_smul_flrNoiseResidual {P : Measure Ω}
    {X : Ω → H} {ε : Ω → ℝ} {C_A κ v_κ lam γ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ}
    {K : ℝ≥0} (hA : IsFLRAssumpA P X C_A) (hD : IsFLRAssumpD P X ε κ v_κ)
    (hE : IsFLRAssumpE P X e s K) (hlam : 0 < lam) (hγ : 0 < γ) (hε : Measurable ε) :
    let Γ := centeredCovarianceOperator (P.map X)
    let σ_B := Real.sqrt (8 * ((K : ℝ) + 1) * flrMomentBound κ v_κ *
      γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam)
    let L_B := 4 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)
    HasYurinskyMoments
      (fun ω ↦ flrNoiseResidual P γ X ε ω •
        ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X ω)) P σ_B L_B := by
  intro Γ σ_B L_B
  have hPprob : IsProbabilityMeasure P :=
    ((isFLRAssumpE_def P X e s K).mp hE).2.2.2.2.1.isProbabilityMeasure
  have hKpos : (0 : ℝ) < (K : ℝ) := mod_cast ((isFLRAssumpE_def P X e s K).mp hE).1
  have hNpos := effectiveDimension_pos_of_assumpE hA hE hlam
  have hvpos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P X ε κ v_κ).mp hD).2.1
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let W : Ω → ℝ := fun ω ↦ ‖T (X ω)‖ ^ 2
  let Z : Ω → H := fun ω ↦ flrNoiseResidual P γ X ε ω • T (X ω)
  have hX : Measurable X := ((isFLRAssumpD_def P X ε κ v_κ).mp hD).2.2.1
  have hZ_meas : AEStronglyMeasurable Z P :=
    (aesm_flrNoiseResidual hX hε).smul
      (T.continuous.comp_aestronglyMeasurable hA.memLp_two.aestronglyMeasurable)
  rw [hasYurinskyMoments_iff]
  refine ⟨Real.sqrt_nonneg _, by dsimp only [L_B]; positivity, fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp3
  · refine ⟨(memLp_two_iff_integrable_sq_norm hZ_meas).mp
        (memLp_invSqrt_smul_flrNoiseResidual Γ lam hA hγ.le hX hε),
      (integral_norm_sq_invSqrt_smul_flrNoiseResidual_le hA hD hlam hγ hε).trans ?_⟩
    simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul, Real.sq_sqrt (by positivity)]
    nlinarith [show (2 : ℝ) ≤ 8 * ((K : ℝ) + 1) by linarith, show (0 : ℝ) ≤
      flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam by positivity]
  · obtain ⟨hWp_int, hWp_le⟩ := integral_sqrt_invSqrt_pow_le hA hE hlam hp3
    have hη_bdd := abs_flrNoiseResidual_ae_le (P := P) (X := X) (ε := ε) hγ.le
    have hZ_norm (ω : Ω) : ‖Z ω‖ = |flrNoiseResidual P γ X ε ω| * Real.sqrt (W ω) := by
      dsimp only [Z, W]; rw [norm_smul, Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg _)]
    have hZp_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P := by
      refine (hWp_int.const_mul ((2 * γ) ^ p)).mono' (hZ_meas.norm.pow p) ?_
      filter_upwards [hη_bdd] with ω hηω
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p), hZ_norm ω, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hηω p)
        (pow_nonneg (Real.sqrt_nonneg _) p)
    obtain ⟨hWpη2_int, hWpη2_le⟩ := integral_mul_flrNoiseResidual_sq_le hD hγ hε
      (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) p)
      (((T.continuous.norm.pow 2).sqrt.pow p).measurable.stronglyMeasurable.comp_measurable
        (comap_measurable X)) hWp_int
    have h_ae : ∀ᵐ ω ∂P, ‖Z ω‖ ^ p ≤
        (2 * γ) ^ (p - 2) * (Real.sqrt (W ω) ^ p * flrNoiseResidual P γ X ε ω ^ 2) := by
      filter_upwards [hη_bdd] with ω hω
      rw [hZ_norm ω, mul_pow, show |flrNoiseResidual P γ X ε ω| ^ p * Real.sqrt (W ω) ^ p =
          |flrNoiseResidual P γ X ε ω| ^ (p - 2) *
            (Real.sqrt (W ω) ^ p * flrNoiseResidual P γ X ε ω ^ 2) from by
        rw [← sq_abs (flrNoiseResidual P γ X ε ω)]
        calc _ = (|flrNoiseResidual P γ X ε ω| ^ (p - 2) * |flrNoiseResidual P γ X ε ω| ^ 2) *
              Real.sqrt (W ω) ^ p := by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ p)]
          _ = _ := by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hω (p - 2))
        (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) p) (sq_nonneg _))
    have hσ_sq : σ_B ^ 2 = 8 * ((K : ℝ) + 1) * flrMomentBound κ v_κ *
        γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam := Real.sq_sqrt (by positivity)
    have hL_ge : (2 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)) ^ (p - 2) ≤
        L_B ^ (p - 2) := pow_le_pow_left₀ (by positivity) (by
      dsimp only [L_B]; nlinarith [Real.sqrt_nonneg (2 * (K : ℝ) * Γ.effectiveDimension lam)]) _
    have hK1 : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
    refine ⟨hZp_int, ?_⟩
    calc ∫ ω, ‖Z ω‖ ^ p ∂P
        ≤ (2 * γ) ^ (p - 2) * ∫ ω, Real.sqrt (W ω) ^ p * flrNoiseResidual P γ X ε ω ^ 2 ∂P :=
          (integral_mono_ae hZp_int (hWpη2_int.const_mul ((2 * γ) ^ (p - 2))) h_ae).trans_eq
            (integral_const_mul _ _)
      _ ≤ (2 * γ) ^ (p - 2) * (2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
            ∫ ω, Real.sqrt (W ω) ^ p ∂P) := mul_le_mul_of_nonneg_left hWpη2_le (by positivity)
      _ ≤ (2 * γ) ^ (p - 2) * (2 * flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
            ((p.factorial : ℝ) * (2 * (K : ℝ) * Γ.effectiveDimension lam) *
              Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam) ^ (p - 2))) := by gcongr
      _ = (2 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)) ^ (p - 2) *
            (4 * (p.factorial : ℝ) * (K : ℝ) * (flrMomentBound κ v_κ *
              γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam)) := by rw [mul_pow]; ring
      _ ≤ L_B ^ (p - 2) * (4 * (p.factorial : ℝ) * ((K : ℝ) + 1) * (flrMomentBound κ v_κ *
            γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam)) := by gcongr
      _ = ((p.factorial : ℝ) / 2) * σ_B ^ 2 * L_B ^ (p - 2) := by rw [hσ_sq]; ring

end YurinskyHilbert

/-- **Sharper $\delta$-free Yurinsky concentration bound** without truncation:
under Assumptions (A), (D), and (E), for all `0 < δ < 1`,
`1 - δ ≤ P'.real {ω | ‖(Γ + λ I)⁻¹/² (n⁻¹ ∑ i, η_i X_i)‖ < 2 L_B / n * log (2 / δ) +
√(2 σ_B ^ 2 / n * log (2 / δ))}`. -/
theorem lem_ep_yurinsky {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω₀} {P' : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ lam γ δ : ℝ} {n : ℕ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hE : IsFLRAssumpE P X₀ e s K)
    (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P')
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    let σ_B := Real.sqrt (8 * ((K : ℝ) + 1) * flrMomentBound κ v_κ *
      γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam)
    let L_B := 4 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)
    1 - δ ≤ P'.real {ω | ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
        ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω)‖ <
      2 * L_B / n * Real.log (2 / δ) + Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ))} := by
  intro Γ σ_B L_B
  have hP'prob : IsProbabilityMeasure P' := hindep.isProbabilityMeasure
  obtain ⟨_, hmapX⟩ := sample_law_of_assumpD hD hn hX hε hmap
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let Z : Fin n → Ω → H := fun i ω ↦ flrNoiseResidual P' γ (X i) (ε i) ω • T (X i ω)
  have hAi (i : Fin n) := isFLRAssumpA_of_map_eq hA (hX i).aemeasurable (hmapX i)
  have hDi (i : Fin n) := isFLRAssumpD_of_map_eq hD (hX i) (hε i).aemeasurable (hmap i)
  have hEi (i : Fin n) := isFLRAssumpE_of_map_eq hE (hX i).aemeasurable (hmapX i)
  have hZ_mom (i : Fin n) : HasYurinskyMoments (Z i) P' σ_B L_B := by
    have hΓi : centeredCovarianceOperator (P'.map (X i)) = Γ := by simp only [Γ, hmapX i]
    simpa only [Z, T, σ_B, L_B, hΓi] using
      hasYurinskyMoments_invSqrt_smul_flrNoiseResidual (hAi i) (hDi i) (hEi i) hlam hγ (hε i)
  have hyur := (iIndepFun_invSqrt_smul_flrNoiseResidual T γ
    hindep).one_sub_le_measureReal_norm_average_lt_quantile_yurinsky hn
    (fun i ↦ (memLp_invSqrt_smul_flrNoiseResidual Γ lam (hAi i) hγ.le (hX i) (hε i)).integrable
      one_le_two)
    (fun i ↦ integral_invSqrt_smul_flrNoiseResidual_eq_zero Γ lam (hAi i) hγ.le (hX i) (hε i))
    hZ_mom hδ₀ hδ₁.le
  have h_eq_sum (ω : Ω) :
      T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω := by
    simp [Z, map_smul, map_sum]
  have h_thresh : (2 * L_B * Real.log (2 / δ) +
      Real.sqrt (2 * (∑ _i : Fin n, σ_B ^ 2) * Real.log (2 / δ))) / (n : ℝ) =
      2 * L_B / n * Real.log (2 / δ) + Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    have h_sqrt : Real.sqrt (2 * (∑ _i : Fin n, σ_B ^ 2) * Real.log (2 / δ)) / (n : ℝ) =
        Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_eq_iff hn_pos.ne']
      conv_rhs => rhs; rw [← Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hn_pos.ne']
    rw [add_div, h_sqrt]; congr 1; ring
  simpa only [T, Z, σ_B, L_B, h_eq_sum, h_thresh] using hyur

end YurinskyBound

/-! ### 6. Exponential tail bound (`lem:ep`, `eqn:ep22`) -/

section ExpTail

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  exact (Real.lt_log_iff_exp_lt two_pos).mpr <| by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]

/-- **Exponential tail bound for whitened Huber noise**:
with explicit constant `flrNoiseExpConst K`, for every `0 < δ < 1`,
`1 - δ ≤ P'.real {ω | ‖(Γ + λ I)⁻¹/² (n⁻¹ ∑ i, η_i X_i)‖ ≤ flrNoiseExpConst K * ...}`. -/
theorem lem_ep_exp {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω₀} {P' : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ lam γ δ : ℝ} {n : ℕ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hE : IsFLRAssumpE P X₀ e s K)
    (hn : 0 < n) (hlam : 0 < lam) (hγ : 0 < γ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P')
    (hmap : ∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    1 - δ ≤ P'.real {ω | ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
        ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω)‖ ≤
      flrNoiseExpConst K * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n +
        Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
        flrNoiseExpConst K * Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          Γ.effectiveDimension lam * δ / n)} := by
  intro Γ
  have hP'prob : IsProbabilityMeasure P' := hindep.isProbabilityMeasure
  obtain ⟨_, _⟩ := sample_law_of_assumpD hD hn hX hε hmap
  let N := Γ.effectiveDimension lam
  let V := flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * N
  let C := flrNoiseExpConst K
  let rhs : ℝ :=
    C * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n + Real.sqrt (V / n)) * Real.log (n / δ) +
      C * Real.sqrt (V * δ / n)
  have hN := effectiveDimension_pos_of_assumpE hA hE hlam
  have hV : 0 < V := mul_pos (mul_pos (flrMomentBound_pos (κ := κ)
    ((isFLRAssumpD_def P X₀ ε₀ κ v_κ).mp hD).2.1) (Real.rpow_pos_of_pos hγ _)) hN
  have hC := flrNoiseExpConst_pos K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ₀).mpr (hδ₁.le.trans (by exact_mod_cast hn)))
  rcases lt_or_ge δ (1 / 2) with hδ_half | hδ_half
  · have hyur := lem_ep_yurinsky hA hD hE hn hlam hγ hδ₀ hδ₁ hX hε hindep hmap
    let σ_B := Real.sqrt (8 * ((K : ℝ) + 1) * V)
    let L_B := 4 * γ * Real.sqrt (2 * (K : ℝ) * N)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2_lt : (2 : ℝ) < n / δ := by rw [lt_div_iff₀ hδ₀]; nlinarith
    have h_ratio : 2 / δ < (n / δ) ^ 2 := by
      calc 2 / δ ≤ 2 * (n / δ) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith [hn1]) hδ₀.le
        _ < (n / δ) ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right h2_lt (by positivity)
    have h_log_le : Real.log (2 / δ) ≤ 2 * Real.log (n / δ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (div_pos two_pos hδ₀)
        h_ratio.le
    have hhalf_log : (1 : ℝ) / 2 < Real.log (n / δ) :=
      half_lt_log_two.trans (Real.log_lt_log two_pos h2_lt)
    have h_sqrt_log : Real.sqrt (Real.log (2 / δ)) ≤ 2 * Real.log (n / δ) :=
      (Real.sqrt_le_sqrt h_log_le).trans
        ((Real.sqrt_le_sqrt (by nlinarith [hhalf_log])).trans_eq (Real.sqrt_sq (by positivity)))
    have h_const1 : 16 * Real.sqrt (2 * (K : ℝ)) ≤ C := (sq_le_sq₀ (by positivity) hC.le).mp <| by
      rw [flrNoiseExpConst_def, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; nlinarith [show (0 : ℝ) ≤ (K : ℝ) from K.2]
    have h_const2 : 8 * Real.sqrt ((K : ℝ) + 1) ≤ C := by
      dsimp only [C]; rw [flrNoiseExpConst_def]; nlinarith [Real.sqrt_nonneg ((K : ℝ) + 1)]
    have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    have h_sqrt_M : γ * Real.sqrt N ≤ Real.sqrt (flrNoiseEpsM Γ n lam γ δ) := by
      conv_lhs => rw [← Real.sqrt_sq hγ.le, ← Real.sqrt_mul (sq_nonneg γ)]
      dsimp only [N]; rw [flrNoiseEpsM_def]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlog_nn)
        (sq_nonneg γ))
    have h_term1 : 2 * L_B / n * Real.log (2 / δ) ≤
        C * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n) * Real.log (n / δ) := calc
      2 * L_B / n * Real.log (2 / δ)
          = 8 * Real.sqrt (2 * (K : ℝ)) * (γ * Real.sqrt N / n) * Real.log (2 / δ) := by
            dsimp only [L_B]; rw [Real.sqrt_mul (by positivity)]; ring
        _ ≤ 8 * Real.sqrt (2 * (K : ℝ)) * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n) *
              (2 * Real.log (n / δ)) := by gcongr
        _ ≤ C * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n) * Real.log (n / δ) := by
            nlinarith [mul_nonneg
              (div_nonneg (Real.sqrt_nonneg (flrNoiseEpsM Γ n lam γ δ)) hn_pos.le) hlog_nn]
    have h_term2 : Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ)) ≤
        C * Real.sqrt (V / n) * Real.log (n / δ) := calc
      Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ))
          = Real.sqrt ((4 * Real.sqrt ((K : ℝ) + 1)) ^ 2 * (V / n) * Real.log (2 / δ)) := by
            congr 1; rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ = 4 * Real.sqrt ((K : ℝ) + 1) * Real.sqrt (V / n) * Real.sqrt (Real.log (2 / δ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity)]
        _ ≤ 4 * Real.sqrt ((K : ℝ) + 1) * Real.sqrt (V / n) * (2 * Real.log (n / δ)) := by gcongr
        _ ≤ C * Real.sqrt (V / n) * Real.log (n / δ) := by
            nlinarith [mul_nonneg (Real.sqrt_nonneg (V / n)) hlog_nn]
    have h_q_le :
        2 * (4 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)) / n * Real.log (2 / δ) +
          Real.sqrt (2 * Real.sqrt (8 * ((K : ℝ) + 1) * flrMomentBound κ v_κ *
              γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam) ^ 2 / n *
            Real.log (2 / δ)) ≤ rhs := by
      have h_rem : 0 ≤ C * Real.sqrt (V * δ / n) := by positivity
      simpa only [σ_B, L_B, V, N, mul_assoc] using
        (by dsimp only [rhs]; linarith [h_term1, h_term2] :
          2 * L_B / n * Real.log (2 / δ) + Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / δ)) ≤ rhs)
    exact hyur.trans (measureReal_mono fun ω (hω : _ < _) ↦ (le_of_lt hω).trans h_q_le)
  · obtain ⟨hS_meas, hS2_int, hmse⟩ := lem_ep_mse_aux hA hD hn hlam hγ hX hε hindep hmap
    let S : Ω → H := fun ω ↦ ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
      ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω)
    let t : ℝ := C * Real.sqrt (V * δ / n)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_le_rhs : t ≤ rhs := by
      have h_nonneg : 0 ≤ C * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n + Real.sqrt (V / n)) *
          Real.log (n / δ) := by positivity
      dsimp only [t, rhs]; linarith
    have h_le : t ^ 2 * P'.real {ω | t < ‖S ω‖} ≤ 2 * V / n := by
      have h_markov : t ^ 2 * P'.real {ω | t ^ 2 ≤ ‖S ω‖ ^ 2} ≤ ∫ ω, ‖S ω‖ ^ 2 ∂P' := by
        simpa only [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
          (ae_of_all P' fun ω ↦ sq_nonneg (‖S ω‖)) hS2_int (t ^ 2)
      have h_sub : {ω | t < ‖S ω‖} ⊆ {ω | t ^ 2 ≤ ‖S ω‖ ^ 2} :=
        fun ω hω ↦ pow_le_pow_left₀ ht_pos.le (le_of_lt hω) 2
      refine (mul_le_mul_of_nonneg_left (measureReal_mono h_sub (measure_ne_top P' _))
        (sq_nonneg t)).trans (h_markov.trans ?_)
      simpa only [V, N, mul_assoc] using hmse
    have ht2_eq : t ^ 2 = 576 * ((K : ℝ) + 1) * (V * δ / n) := by
      dsimp only [t, C]; rw [flrNoiseExpConst_def, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have h_num : (2 * V / n) / t ^ 2 ≤ 1 / 2 := by
      rw [ht2_eq, show (2 * V / n) / (576 * ((K : ℝ) + 1) * (V * δ / n)) =
          2 / (576 * ((K : ℝ) + 1) * δ) by field_simp [hV.ne', hn_pos.ne', hδ₀.ne'],
        div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [show (1 : ℝ) ≤ (K : ℝ) + 1 by linarith [show (0 : ℝ) ≤ (K : ℝ) from K.2]]
    have h_tail_t : P'.real {ω | t < ‖S ω‖} ≤ δ :=
      ((le_div_iff₀' (sq_pos_of_pos ht_pos)).mpr h_le).trans (h_num.trans hδ_half)
    have hc := measureReal_compl₀ (hS_meas.norm.aemeasurable.nullMeasurable measurableSet_Iic :
      NullMeasurableSet {ω | ‖S ω‖ ≤ t} P')
    change P'.real ({ω | ‖S ω‖ ≤ t})ᶜ = P'.real Set.univ - P'.real {ω | ‖S ω‖ ≤ t} at hc
    rw [show ({ω | ‖S ω‖ ≤ t})ᶜ = {ω | t < ‖S ω‖} by ext; simp [not_le], probReal_univ] at hc
    exact (by linarith : 1 - δ ≤ P'.real {ω | ‖S ω‖ ≤ t}).trans
      (measureReal_mono fun _ hω ↦ le_trans hω ht_le_rhs)

/-- Existential-constant form of `lem_ep_exp`. -/
theorem lem_ep_exp_exists {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω₀} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A κ v_κ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hE : IsFLRAssumpE P X₀ e s K) :
    ∃ C > 0, ∀ {P' : Measure Ω} {n : ℕ} {lam γ δ : ℝ},
      0 < n → 0 < lam → 0 < γ → 0 < δ → δ < 1 →
      ∀ {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ},
        (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
        iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P' →
        (∀ i, P'.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X₀ ω, ε₀ ω))) →
        let Γ := centeredCovarianceOperator (P.map X₀)
        1 - δ ≤ P'.real {ω | ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
            ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P' γ (X i) (ε i) ω • X i ω)‖ ≤
          C * (Real.sqrt (flrNoiseEpsM Γ n lam γ δ) / n +
            Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
              Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
            C * Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
              Γ.effectiveDimension lam * δ / n)} :=
  ⟨flrNoiseExpConst K, flrNoiseExpConst_pos K,
    fun {_ _ _ _ _} hn hlam hγ hδ₀ hδ₁ {_ _} hX hε hindep hmap ↦
      lem_ep_exp hA hD hE hn hlam hγ hδ₀ hδ₁ hX hε hindep hmap⟩

end ExpTail

end Papers.arxiv_2409_11053
