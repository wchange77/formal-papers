module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.AdaptiveTuningBoundsSub
public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.OutOfSampleConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Scale-Lipschitz Residual and Trace Bounds (`lm:psi_lambda_lip`, `lm:tr_lambda_lip`)

Proves the high-probability `1/2`-Hölder bounds in the scale parameter `λ > 0` for the residual
score vector `ψ_λ` and Jacobian trace `tr[V_λ]`:
1. `lm_psi_lambda_lip_whitened` and `lm_psi_lambda_lip` (`\label{lm:psi_lambda_lip}`,
   `main.tex:1983-2028`): uniform-in-`λ, λ'` constant `C > 0` such that
   `‖ψ_λ - ψ_{λ'}‖ ≤ √n C |λ - λ'|^(1/2) (1 + λ^(1/2) + λ'^(1/2))` and
   `|‖ψ_λ‖² - ‖ψ_{λ'}‖²| ≤ n C |λ - λ'|^(1/2) (1 + λ^(3/2) + λ'^(3/2))` with probability `→ 1`.
2. `lm_tr_lambda_lip_whitened` and `lm_tr_lambda_lip` (`\label{lm:tr_lambda_lip}`,
   `main.tex:2030-2049`): uniform-in-`λ, λ'` constant `C > 0` such that
   `|tr[V_λ]² - tr[V_{λ'}]²| / n² ≤ C |λ - λ'|^(1/2) (1 + λ^(1/2) + λ'^(1/2))` with probability
   `→ 1`.

## Main declarations

- `Papers.arxiv_2312_13257.lm_psi_lambda_lip_whitened`
- `Papers.arxiv_2312_13257.lm_psi_lambda_lip`
- `Papers.arxiv_2312_13257.lm_tr_lambda_lip_whitened`
- `Papers.arxiv_2312_13257.lm_tr_lambda_lip`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1983–2049.

## Formalization notes

- Per `main.tex:514-515, 994`, whitening requires `(Sigma n).PosDef` (see `ErrataWitness.lean` and
  `README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Scale-Derivative, Measurability, and Norm-Tail Helpers -/

section LipHelpers

private lemma deriv_scaledLoss_of_pos {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deriv (ProbabilityTheory.scaledLoss ρ lam) x = lam * deriv ρ (x / lam) := by
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hLip : LipschitzWith ⟨psiSupNorm ρ, hM_pos.le⟩ ρ :=
    lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun y ↦ hρ.abs_deriv_le y
  obtain ⟨_, _, _, _, _, hscale⟩ :=
    scaledLoss_regularity_and_coercivity hM_pos hρ.convex hρ.differentiable hρ.strictMinZero hLip
  obtain ⟨_, _, hderiv_l, _, _, _⟩ := hscale hlam
  exact hderiv_l x

private lemma norm_vecMap_resid_le {n : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (r : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap (deriv ρ) r‖ ≤ Real.sqrt (n : ℝ) * psiSupNorm ρ := by
  have hM_nn : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : ∑ i : Fin n, ‖(vecMap (deriv ρ) r) i‖ ^ 2 ≤ ∑ _ : Fin n, psiSupNorm ρ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [vecMap_apply, Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [hρ.abs_deriv_le (r i), abs_nonneg (deriv ρ (r i))])
      (hρ.abs_deriv_le (r i))
  exact hsum.trans_eq (by simp)

private lemma measurable_vecMap_resid {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {Gfn : Ω → Matrix (Fin n) (Fin p) ℝ} (hG : Measurable Gfn)
    {efn : Ω → EuclideanSpace ℝ (Fin n)} (he : Measurable efn)
    {hfn : Ω → EuclideanSpace ℝ (Fin p)} (hh : Measurable hfn) :
    Measurable (fun q ↦ vecMap (deriv ρ) (efn q - (Gfn q).toEuclideanLin (hfn q))) := by
  have hm_lin : Measurable (fun q ↦ (Gfn q).toEuclideanLin (hfn q)) := by
    have heq : (fun q ↦ (Gfn q).toEuclideanLin (hfn q)) =
        fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p, Gfn q i j * (hfn q) j) := by
      ext q i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hG).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hh))
  exact (lipschitzWith_vecMap hρ.lipschitzOne).continuous.measurable.comp (he.sub hm_lin)

private lemma tendsto_norm_sq_le_alpha_sq_add_one
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lam : ℝ} (hlam : 0 < lam)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat n q)) :
    let P_w := fun n ↦
      (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)
    Tendsto (fun n : ℕ ↦ (P_w n).real
      {q | ‖hHat n q‖ ^ 2 ≤ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 + 1})
      atTop (𝓝 1) := by
  intro P_w
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  let α := systemAlpha (scaledLoss ρ lam) F_eps γ
  have hofs := (th_ofs_limits hγ0 hγ1 hp (fun _ ↦ Matrix.PosDef.one) (fun _ ↦ 0)
    (hρ.scaledLoss hlam) hnoise hmeas (fun n X y ↦ hopt n (X, y))).2.1
  have hP_eq : ∀ n : ℕ,
      linearModelDataLaw (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) F_eps n = P_w n := fun n ↦ by
    dsimp only [P_w]
    rw [linearModelDataLaw_def, TauCeti.Probability.stdGaussianMatrix_def]
  have hR_eq : ∀ n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)),
      outOfSampleRisk (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) 0
          (hHat n (q.1, linearModelY q.1 0 q.2)) =
        ‖hHat n q‖ ^ 2 := fun n q ↦ by
    have hy : linearModelY q.1 (0 : EuclideanSpace ℝ (Fin (p n))) q.2 = q.2 := by
      rw [linearModelY_def, map_zero, zero_add]
    rw [outOfSampleRisk_one_zero, hy]
  have hprob := (tendstoInProbability_def _ _ _).mp hofs 1 one_pos
  have hlt0 : Tendsto (fun n : ℕ ↦ (P_w n).real {q | α ^ 2 + 1 < ‖hHat n q‖ ^ 2}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprob
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    rw [← hP_eq n]
    refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq, hR_eq] at hq ⊢
    exact lt_abs.mpr (Or.inl (by linarith))
  have hcompl : ∀ n : ℕ,
      (P_w n).real {q | ‖hHat n q‖ ^ 2 ≤ α ^ 2 + 1} =
        1 - (P_w n).real {q | α ^ 2 + 1 < ‖hHat n q‖ ^ 2} := fun n ↦ by
    have hm : MeasurableSet
        {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
          ‖hHat n q‖ ^ 2 ≤ α ^ 2 + 1} :=
      measurableSet_le ((hmeas n).norm.pow_const 2) measurable_const
    have heq : {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        α ^ 2 + 1 < ‖hHat n q‖ ^ 2} =
        ({q | ‖hHat n q‖ ^ 2 ≤ α ^ 2 + 1})ᶜ := by
      ext q; simp
    rw [heq, measureReal_compl hm, probReal_univ]; ring
  change Tendsto (fun n : ℕ ↦ (P_w n).real {q | ‖hHat n q‖ ^ 2 ≤ α ^ 2 + 1}) atTop (𝓝 1)
  simp_rw [hcompl]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt0

private lemma one_add_sum_le_one_add_sum_sqrt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 + x + y ≤ (1 + Real.sqrt x + Real.sqrt y) ^ 2 := by
  have hexp : (1 + Real.sqrt x + Real.sqrt y) ^ 2 =
      1 + (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 +
        2 * Real.sqrt x + 2 * Real.sqrt y + 2 * Real.sqrt x * Real.sqrt y := by ring
  rw [hexp, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private lemma one_add_sum_mul_sq_sum_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u + v) * (u ^ 2 + v ^ 2) ≤ 3 * (1 + u ^ 3 + v ^ 3) := by
  have hu2 : u ^ 2 ≤ 1 + u ^ 3 := by
    rcases le_total u 1 with h1 | h1
    · nlinarith
    · nlinarith
  have hv2 : v ^ 2 ≤ 1 + v ^ 3 := by
    rcases le_total v 1 with h1 | h1
    · nlinarith
    · nlinarith
  have hcross : u * v ^ 2 + u ^ 2 * v ≤ u ^ 3 + v ^ 3 := by
    have hid : u ^ 3 + v ^ 3 - (u * v ^ 2 + u ^ 2 * v) = (u - v) ^ 2 * (u + v) := by ring
    have hnn : 0 ≤ (u - v) ^ 2 * (u + v) := mul_nonneg (sq_nonneg _) (add_nonneg hu hv)
    linarith
  nlinarith

private lemma sqrt_mul_sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; norm_num

end LipHelpers

/-! ### 2. Scale-Lipschitz Bound for Residual Score (`lm:psi_lambda_lip`) -/

section PsiLambdaLip

/-- Whitened version of `lm_psi_lambda_lip` (`\label{lm:psi_lambda_lip}`, `main.tex:1983-2028`):
on `(stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)`, both the `L²` norm difference
`‖ψ_λ - ψ_{λ'}‖` and squared-norm difference `|‖ψ_λ‖² - ‖ψ_{λ'}‖²|` satisfy the stated
`1/2`-Hölder bounds with a uniform constant `C > 0` independent of `λ, λ' > 0`. -/
theorem lm_psi_lambda_lip_whitened
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {hHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (hHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat lam n q)) :
    let P_w := fun n ↦
      (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)
    let ψ_w := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv (scaledLoss ρ lam)) (q.2 - q.1.toEuclideanLin (hHat lam n q))
    ∃ C > (0 : ℝ), ∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ →
      Tendsto (fun n : ℕ ↦ (P_w n).real
        {q | ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
          Real.sqrt (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (P_w n).real
        {q | |‖ψ_w lam₁ n q‖ ^ 2 - ‖ψ_w lam₂ n q‖ ^ 2| ≤
          (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))}) atTop (𝓝 1) := by
  intro P_w ψ_w
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨C_tun, hCtun0, hCtun⟩ := asTuning_iff.mp htun
  obtain ⟨C_α, hCα0, hCα⟩ := scaledLoss_alpha_sq_le hγ0 hγ1 hρ hnoise
  let K_sq : ℝ := 12 * C_tun * Real.sqrt (C_α + 1) + 2 * C_tun ^ 2
  have hK_nn : 0 ≤ K_sq := by positivity
  let C₁ : ℝ := Real.sqrt K_sq + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let C₂ : ℝ := 3 * C₁ * psiSupNorm ρ
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hC₂_pos : 0 < C₂ := mul_pos (mul_pos (by norm_num) hC₁_pos) hM_pos
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {lam₁ lam₂} hlam₁ hlam₂ ↦ ?_⟩
  let α₁ := systemAlpha (scaledLoss ρ lam₁) F_eps γ
  let α₂ := systemAlpha (scaledLoss ρ lam₂) F_eps γ
  have hα₁_sq : α₁ ^ 2 ≤ C_α * (lam₁ ^ 2 + 1) := (hCα hlam₁).2
  have hα₂_sq : α₂ ^ 2 ≤ C_α * (lam₂ ^ 2 + 1) := (hCα hlam₂).2
  have hE_G_tend : Tendsto (fun n : ℕ ↦ (P_w n).real
      {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖q.1.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)}) atTop (𝓝 1) := by
    refine (opNorm_stdGaussianMatrix_tail hγ1 hp).congr fun n ↦ ?_
    let S : Set (Matrix (Fin n) (Fin (p n)) ℝ) :=
      {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)}
    have hS : MeasurableSet S :=
      measurableSet_le (measurable_toEuclideanCLM_opNorm n (p n)) measurable_const
    have hmp : MeasurePreserving
        (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1)
        (P_w n) (TauCeti.Probability.stdGaussianMatrix n (p n)) := measurePreserving_fst
    have hpre : Prod.fst ⁻¹' S =
        {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
          ‖q.1.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)} := rfl
    rw [Measure.real, Measure.real, ← hpre, hmp.measure_preimage hS.nullMeasurableSet]
  have hE₁_tend := tendsto_norm_sq_le_alpha_sq_add_one hγ0 hγ1 hp hρ hnoise hlam₁
    (hmeas hlam₁) (hopt hlam₁)
  have hE₂_tend := tendsto_norm_sq_le_alpha_sq_add_one hγ0 hγ1 hp hρ hnoise hlam₂
    (hmeas hlam₂) (hopt hlam₂)
  have hmG : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖q.1.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)} := fun n ↦
    measurableSet_le
      ((measurable_toEuclideanCLM_opNorm n (p n)).comp measurable_fst) measurable_const
  have hm1 : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖hHat lam₁ n q‖ ^ 2 ≤ α₁ ^ 2 + 1} := fun n ↦
    measurableSet_le ((hmeas hlam₁ n).norm.pow_const 2) measurable_const
  have hm2 : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖hHat lam₂ n q‖ ^ 2 ≤ α₂ ^ 2 + 1} := fun n ↦
    measurableSet_le ((hmeas hlam₂ n).norm.pow_const 2) measurable_const
  have hE_all := tendsto_measureReal_inter_one (fun n ↦ (hmG n).inter (hm1 n)) hm2
    (tendsto_measureReal_inter_one hmG hm1 hE_G_tend hE₁_tend) hE₂_tend
  have hpoint : ∀ n ≥ 1, ∀ q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n),
      ‖q.1.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ) →
      ‖hHat lam₁ n q‖ ^ 2 ≤ α₁ ^ 2 + 1 →
      ‖hHat lam₂ n q‖ ^ 2 ≤ α₂ ^ 2 + 1 →
      ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
        Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := fun n hn q hGq hq₁ hq₂ ↦ by
    let r₁ := q.2 - q.1.toEuclideanLin (hHat lam₁ n q)
    let r₂ := q.2 - q.1.toEuclideanLin (hHat lam₂ n q)
    let ψ_12 := vecMap (deriv (scaledLoss ρ lam₁)) r₂
    have hρ₁ : AsLoss (scaledLoss ρ lam₁) := hρ.scaledLoss hlam₁
    have hρ₂ : AsLoss (scaledLoss ρ lam₂) := hρ.scaledLoss hlam₂
    have htun_vec : ∀ v : EuclideanSpace ℝ (Fin n),
        ‖vecMap (deriv (scaledLoss ρ lam₁)) v - vecMap (deriv (scaledLoss ρ lam₂)) v‖ ≤
          Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂| := fun v ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hsum : ∑ i : Fin n,
          ‖(vecMap (deriv (scaledLoss ρ lam₁)) v - vecMap (deriv (scaledLoss ρ lam₂)) v) i‖ ^ 2 ≤
          ∑ _ : Fin n, (C_tun * |lam₁ - lam₂|) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change |deriv (scaledLoss ρ lam₁) (v i) - deriv (scaledLoss ρ lam₂) (v i)| ^ 2 ≤ _
        rw [deriv_scaledLoss_of_pos hρ hlam₁, deriv_scaledLoss_of_pos hρ hlam₂]
        exact sq_le_sq' (by linarith [abs_nonneg (lam₁ * deriv ρ (v i / lam₁) -
            lam₂ * deriv ρ (v i / lam₂)), hCtun lam₁ lam₂ hlam₁ hlam₂ (v i)])
          (hCtun lam₁ lam₂ hlam₁ hlam₂ (v i))
      exact hsum.trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring)
    have h_diff_r2 : ‖ψ_12 - ψ_w lam₂ n q‖ ≤ Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂| :=
      htun_vec r₂
    have h_kkt₁ : q.1ᵀ.toEuclideanLin (ψ_w lam₁ n q) = 0 :=
      kkt_mEstimatorObj hn hρ₁.differentiable (hopt hlam₁ n q)
    have h_kkt₂ : q.1ᵀ.toEuclideanLin (ψ_w lam₂ n q) = 0 :=
      kkt_mEstimatorObj hn hρ₂.differentiable (hopt hlam₂ n q)
    have h_ortho : ∀ v : EuclideanSpace ℝ (Fin n),
        q.1ᵀ.toEuclideanLin v = 0 →
        ∀ h : EuclideanSpace ℝ (Fin (p n)), ⟪v, q.1.toEuclideanLin h⟫_ℝ = 0 := fun v hv h ↦ by
      have hT : q.1ᵀ = q.1ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← hT, hv, inner_zero_left]
    have h_r_sub : r₁ - r₂ = q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q) := by
      dsimp [r₁, r₂]; rw [map_sub]; abel
    have h_mono := norm_vecMap_sub_sq_le_inner_one hρ₁.monotone_deriv hρ₁.lipschitzOne r₁ r₂
    have h_inner_eq : ⟪ψ_w lam₁ n q - ψ_12, r₁ - r₂⟫_ℝ =
        ⟪ψ_w lam₂ n q - ψ_12, q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)⟫_ℝ := by
      rw [h_r_sub]
      have h1 : ⟪ψ_w lam₁ n q, q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)⟫_ℝ = 0 :=
        h_ortho _ h_kkt₁ _
      have h2 : ⟪ψ_w lam₂ n q, q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)⟫_ℝ = 0 :=
        h_ortho _ h_kkt₂ _
      simp only [inner_sub_left] at h1 h2 ⊢
      linarith
    have h_lin_norm : ‖q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)‖ ≤
        3 * Real.sqrt (n : ℝ) * (‖hHat lam₁ n q‖ + ‖hHat lam₂ n q‖) := by
      calc ‖q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)‖
          = ‖q.1.toEuclideanLin.toContinuousLinearMap (hHat lam₂ n q - hHat lam₁ n q)‖ := rfl
        _ ≤ ‖q.1.toEuclideanLin.toContinuousLinearMap‖ * ‖hHat lam₂ n q - hHat lam₁ n q‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (3 * Real.sqrt (n : ℝ)) * (‖hHat lam₂ n q‖ + ‖hHat lam₁ n q‖) :=
            mul_le_mul hGq (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = 3 * Real.sqrt (n : ℝ) * (‖hHat lam₁ n q‖ + ‖hHat lam₂ n q‖) := by ring
    have h_h₁_bd : ‖hHat lam₁ n q‖ ≤ Real.sqrt (C_α + 1) * (lam₁ + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : C_α * (lam₁ ^ 2 + 1) + 1 ≤ (C_α + 1) * (lam₁ + 1) ^ 2 := by nlinarith
      linarith
    have h_h₂_bd : ‖hHat lam₂ n q‖ ≤ Real.sqrt (C_α + 1) * (lam₂ + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : C_α * (lam₂ ^ 2 + 1) + 1 ≤ (C_α + 1) * (lam₂ + 1) ^ 2 := by nlinarith
      linarith
    have h_hsum_bd : ‖hHat lam₁ n q‖ + ‖hHat lam₂ n q‖ ≤
        2 * Real.sqrt (C_α + 1) * (1 + lam₁ + lam₂) := by
      have hnonneg : 0 ≤ Real.sqrt (C_α + 1) * (lam₁ + lam₂) := by positivity
      linarith
    have h_psi_12_sq : ‖ψ_w lam₁ n q - ψ_12‖ ^ 2 ≤
        6 * C_tun * Real.sqrt (C_α + 1) * (n : ℝ) * |lam₁ - lam₂| * (1 + lam₁ + lam₂) := by
      have h_cs : ⟪ψ_w lam₂ n q - ψ_12, q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)⟫_ℝ ≤
          ‖ψ_w lam₂ n q - ψ_12‖ * ‖q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h_norm_rev : ‖ψ_w lam₂ n q - ψ_12‖ ≤ Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂| := by
        rw [norm_sub_rev]
        exact h_diff_r2
      calc ‖ψ_w lam₁ n q - ψ_12‖ ^ 2
          ≤ ‖ψ_w lam₂ n q - ψ_12‖ * ‖q.1.toEuclideanLin (hHat lam₂ n q - hHat lam₁ n q)‖ :=
            h_mono.trans (h_inner_eq ▸ h_cs)
        _ ≤ (Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂|) *
              (3 * Real.sqrt (n : ℝ) * (2 * Real.sqrt (C_α + 1) * (1 + lam₁ + lam₂))) :=
            mul_le_mul h_norm_rev
              (h_lin_norm.trans (mul_le_mul_of_nonneg_left h_hsum_bd (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 6 * C_tun * Real.sqrt (C_α + 1) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
              |lam₁ - lam₂| * (1 + lam₁ + lam₂) := by ring
        _ = 6 * C_tun * Real.sqrt (C_α + 1) * (n : ℝ) * |lam₁ - lam₂| * (1 + lam₁ + lam₂) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have h_abs_lam : |lam₁ - lam₂| ≤ 1 + lam₁ + lam₂ :=
      (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    have h_tot_sq : ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ^ 2 ≤
        K_sq * (n : ℝ) * |lam₁ - lam₂| * (1 + lam₁ + lam₂) := by
      have htri : ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ^ 2 ≤
          2 * ‖ψ_w lam₁ n q - ψ_12‖ ^ 2 + 2 * ‖ψ_12 - ψ_w lam₂ n q‖ ^ 2 := by
        have h1 : ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
            ‖ψ_w lam₁ n q - ψ_12‖ + ‖ψ_12 - ψ_w lam₂ n q‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2 : ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ^ 2 ≤
            (‖ψ_w lam₁ n q - ψ_12‖ + ‖ψ_12 - ψ_w lam₂ n q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖ψ_w lam₁ n q - ψ_12‖ - ‖ψ_12 - ψ_w lam₂ n q‖)]
      have h_sq2 : ‖ψ_12 - ψ_w lam₂ n q‖ ^ 2 ≤
          (n : ℝ) * C_tun ^ 2 * (|lam₁ - lam₂| * (1 + lam₁ + lam₂)) := by
        have h1 : ‖ψ_12 - ψ_w lam₂ n q‖ ^ 2 ≤
            (Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h_diff_r2 2
        have h2 : (Real.sqrt (n : ℝ) * C_tun * |lam₁ - lam₂|) ^ 2 =
            (n : ℝ) * C_tun ^ 2 * (|lam₁ - lam₂| * |lam₁ - lam₂|) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        have h3 : (n : ℝ) * C_tun ^ 2 * (|lam₁ - lam₂| * |lam₁ - lam₂|) ≤
            (n : ℝ) * C_tun ^ 2 * (|lam₁ - lam₂| * (1 + lam₁ + lam₂)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_abs_lam (abs_nonneg _)) (by positivity)
        exact h1.trans (h2.trans_le h3)
      dsimp [K_sq]
      linarith
    have h_sum_sq := one_add_sum_le_one_add_sum_sqrt_sq hlam₁.le hlam₂.le
    refine le_of_sq_le_sq ?_ (by positivity)
    have h_rhs_sq : (Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))) ^ 2 =
        C₁ ^ 2 * (n : ℝ) * |lam₁ - lam₂| * (1 + Real.sqrt lam₁ + Real.sqrt lam₂) ^ 2 := by
      simp only [← Real.sqrt_eq_rpow]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [h_rhs_sq]
    have hK_le : K_sq ≤ C₁ ^ 2 := by
      have h1 : K_sq = (Real.sqrt K_sq) ^ 2 := (Real.sq_sqrt hK_nn).symm
      rw [h1]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [C₁]; linarith) 2
    calc ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ^ 2
        ≤ K_sq * (n : ℝ) * |lam₁ - lam₂| * (1 + lam₁ + lam₂) := h_tot_sq
      _ ≤ C₁ ^ 2 * (n : ℝ) * |lam₁ - lam₂| * (1 + Real.sqrt lam₁ + Real.sqrt lam₂) ^ 2 := by
          gcongr
  have hT₁ : Tendsto (fun n : ℕ ↦ (P_w n).real
      {q | ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
        Real.sqrt (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_all tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono (fun q ⟨⟨hGq, hq₁⟩, hq₂⟩ ↦ ?_) (measure_ne_top _ _)
    have hbd := hpoint n hn q hGq hq₁ hq₂
    refine hbd.trans ?_
    gcongr
    exact le_max_left _ _
  have hT₂ : Tendsto (fun n : ℕ ↦ (P_w n).real
      {q | |‖ψ_w lam₁ n q‖ ^ 2 - ‖ψ_w lam₂ n q‖ ^ 2| ≤
        (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_all tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono (fun q ⟨⟨hGq, hq₁⟩, hq₂⟩ ↦ ?_) (measure_ne_top _ _)
    have hbd := hpoint n hn q hGq hq₁ hq₂
    have h_abs_sub : |‖ψ_w lam₁ n q‖ - ‖ψ_w lam₂ n q‖| ≤ ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ :=
      abs_norm_sub_norm_le _ _
    have h_n1 : ‖ψ_w lam₁ n q‖ ≤ Real.sqrt (n : ℝ) * (lam₁ * psiSupNorm ρ) := by
      simpa only [psiSupNorm_scaledLoss hρ.bddDeriv hlam₁] using
        norm_vecMap_resid_le (hρ.scaledLoss hlam₁) (q.2 - q.1.toEuclideanLin (hHat lam₁ n q))
    have h_n2 : ‖ψ_w lam₂ n q‖ ≤ Real.sqrt (n : ℝ) * (lam₂ * psiSupNorm ρ) := by
      simpa only [psiSupNorm_scaledLoss hρ.bddDeriv hlam₂] using
        norm_vecMap_resid_le (hρ.scaledLoss hlam₂) (q.2 - q.1.toEuclideanLin (hHat lam₂ n q))
    have h_sum_n : ‖ψ_w lam₁ n q‖ + ‖ψ_w lam₂ n q‖ ≤
        Real.sqrt (n : ℝ) * psiSupNorm ρ * (lam₁ + lam₂) := by
      linarith
    have h_id_sq : |‖ψ_w lam₁ n q‖ ^ 2 - ‖ψ_w lam₂ n q‖ ^ 2| =
        |‖ψ_w lam₁ n q‖ - ‖ψ_w lam₂ n q‖| * (‖ψ_w lam₁ n q‖ + ‖ψ_w lam₂ n q‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
    have h_poly : (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) * (lam₁ + lam₂) ≤
        3 * (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ)) := by
      have h1 := one_add_sum_mul_sq_sum_le (Real.sqrt_nonneg lam₁) (Real.sqrt_nonneg lam₂)
      rw [Real.sq_sqrt hlam₁.le, Real.sq_sqrt hlam₂.le,
        sqrt_mul_sqrt_pow_three hlam₁.le, sqrt_mul_sqrt_pow_three hlam₂.le,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h1
      exact h1
    calc |‖ψ_w lam₁ n q‖ ^ 2 - ‖ψ_w lam₂ n q‖ ^ 2|
        = |‖ψ_w lam₁ n q‖ - ‖ψ_w lam₂ n q‖| * (‖ψ_w lam₁ n q‖ + ‖ψ_w lam₂ n q‖) := h_id_sq
      _ ≤ (Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
              (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))) *
            (Real.sqrt (n : ℝ) * psiSupNorm ρ * (lam₁ + lam₂)) :=
          mul_le_mul (h_abs_sub.trans hbd) h_sum_n
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (C₁ * psiSupNorm ρ) *
            |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            ((1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) * (lam₁ + lam₂)) := by ring
      _ ≤ (n : ℝ) * (C₁ * psiSupNorm ρ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (3 * (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_left h_poly (by positivity)
      _ = (n : ℝ) * C₂ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ)) := by dsimp [C₂]; ring
      _ ≤ (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ)) := by
          gcongr
          exact le_max_right _ _
  exact ⟨hT₁, hT₂⟩

/-- **Scale-Lipschitz residual score bound (`\label{lm:psi_lambda_lip}`, `main.tex:1983-2028`)**:
under `AsLoss ρ`, `AsTuning ρ`, `AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and
`p n / n → γ ∈ (0, 1)`, there exists a constant `C > 0` independent of `λ, λ' > 0` such that
`ℙ(‖ψ_λ - ψ_{λ'}‖ ≤ √n C |λ - λ'|^(1/2) (1 + λ^(1/2) + λ'^(1/2))) → 1` and
`ℙ(|‖ψ_λ‖² - ‖ψ_{λ'}‖²| ≤ n C |λ - λ'|^(1/2) (1 + λ^(3/2) + λ'^(3/2))) → 1`. -/
theorem lm_psi_lambda_lip
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let ψ := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      mEstimatorResidScore (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
    ∃ C > (0 : ℝ), ∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ →
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | ‖ψ lam₁ n q - ψ lam₂ n q‖ ≤
          Real.sqrt (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | |‖ψ lam₁ n q‖ ^ 2 - ‖ψ lam₂ n q‖ ^ 2| ≤
          (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))}) atTop (𝓝 1) := by
  intro P ψ
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  let hHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun lam n ↦ unwhitenMEstimator (βStar n) (Sigma n) (βHat lam n)
  have hmeas_w : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (hHat lam n) := fun hlam n ↦
    measurable_unwhitenMEstimator (βStar n) (Sigma n) (hmeas hlam n)
  have hopt_w : ∀ {lam : ℝ}, 0 < lam →
      ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat lam n q) :=
    fun hlam n q ↦ isMinOn_unwhitenMEstimator (hSigma n) (βStar n) (hopt hlam n) q.1 q.2
  obtain ⟨C, hC0, hC⟩ := lm_psi_lambda_lip_whitened hγ0 hγ1 hp hρ htun hnoise hmeas_w hopt_w
  refine ⟨C, hC0, fun {lam₁ lam₂} hlam₁ hlam₂ ↦ ?_⟩
  obtain ⟨hw₁, hw₂⟩ := hC hlam₁ hlam₂
  let T : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (whitenDesign (Sigma n) q.1, q.2)
  have hmp : ∀ n : ℕ, MeasurePreserving (T n) (P n)
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)) := fun n ↦
    measurePreserving_whitenPair (hSigma n) F_eps
  let ψ_w := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv (scaledLoss ρ lam)) (q.2 - q.1.toEuclideanLin (hHat lam n q))
  have hψ_eq : ∀ (lam : ℝ) (n : ℕ) (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)),
      ψ lam n q = ψ_w lam n (T n q) := fun lam n q ↦
    mEstimatorResidScore_eq_vecMap_unwhiten (scaledLoss ρ lam) (hSigma n) (βStar n)
      (βHat lam n) q.1 q.2
  have hm_ψ₁ : ∀ n : ℕ, Measurable (ψ_w lam₁ n) := fun n ↦
    measurable_vecMap_resid (hρ.scaledLoss hlam₁) measurable_fst measurable_snd (hmeas_w hlam₁ n)
  have hm_ψ₂ : ∀ n : ℕ, Measurable (ψ_w lam₂ n) := fun n ↦
    measurable_vecMap_resid (hρ.scaledLoss hlam₂) measurable_fst measurable_snd (hmeas_w hlam₂ n)
  refine ⟨hw₁.congr fun n ↦ ?_, hw₂.congr fun n ↦ ?_⟩
  · let S : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
        Real.sqrt (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}
    have hS : MeasurableSet S :=
      measurableSet_le ((hm_ψ₁ n).sub (hm_ψ₂ n)).norm measurable_const
    have hpre : (T n) ⁻¹' S =
        {q | ‖ψ lam₁ n q - ψ lam₂ n q‖ ≤
          Real.sqrt (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))} := by
      ext q; simp [S, hψ_eq]
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hS.nullMeasurableSet]
  · let S : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | |‖ψ_w lam₁ n q‖ ^ 2 - ‖ψ_w lam₂ n q‖ ^ 2| ≤
        (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))}
    have hS : MeasurableSet S :=
      measurableSet_le ((((hm_ψ₁ n).norm.pow_const 2).sub ((hm_ψ₂ n).norm.pow_const 2)).norm)
        measurable_const
    have hpre : (T n) ⁻¹' S =
        {q | |‖ψ lam₁ n q‖ ^ 2 - ‖ψ lam₂ n q‖ ^ 2| ≤
          (n : ℝ) * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))} := by
      ext q; simp [S, hψ_eq]
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hS.nullMeasurableSet]

end PsiLambdaLip

/-! ### 3. Scale-Lipschitz Bound for Jacobian Trace (`lm:tr_lambda_lip`) -/

section TrLambdaLip

/-- Whitened version of `lm_tr_lambda_lip` (`\label{lm:tr_lambda_lip}`, `main.tex:2030-2049`):
via the joint second-order Stein inequality `secondOrderStein_resid_diff_joint` and
`lm_psi_lambda_lip_whitened`, `|tr[V_λ]² - tr[V_{λ'}]²| / n²` satisfies the uniform `1/2`-Hölder
bound with probability `→ 1`. -/
theorem lm_tr_lambda_lip_whitened
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {hHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (hHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat lam n q)) :
    let P_w := fun n ↦
      (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)
    let trV_w := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv (scaledLoss ρ lam))
        (ε' - q.1.toEuclideanLin (hHat lam n (q.1, ε')))) q.2
    ∃ C > (0 : ℝ), ∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ →
      Tendsto (fun n : ℕ ↦ (P_w n).real
        {q | |trV_w lam₁ n q ^ 2 - trV_w lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
          C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))})
        atTop (𝓝 1) := by
  intro P_w trV_w
  have : IsProbabilityMeasure F := hnoise.isProbF
  have : IsProbabilityMeasure F_tilde := hnoise.isProbTilde
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have : IsProbabilityMeasure (logDensityMeasure φ) := by
    rw [← hnoise.eq_logDensity]; exact hnoise.isProbF
  obtain ⟨B, hB0, hB⟩ := hnoise.exists_second_deriv_bound
  obtain ⟨C₁, hC₁_pos, hpsi_lip⟩ :=
    lm_psi_lambda_lip_whitened hγ0 hγ1 hp hρ htun hnoise hmeas hopt
  let C : ℝ := 2 * (Real.sqrt (B + 1) * C₁ + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {lam₁ lam₂} hlam₁ hlam₂ ↦ ?_⟩
  rcases eq_or_ne lam₁ lam₂ with rfl | hne
  · have h_univ : ∀ n : ℕ,
        {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
          |trV_w lam₁ n q ^ 2 - trV_w lam₁ n q ^ 2| / (n : ℝ) ^ 2 ≤
            C * |lam₁ - lam₁| ^ (1 / 2 : ℝ) *
              (1 + lam₁ ^ (1 / 2 : ℝ) + lam₁ ^ (1 / 2 : ℝ))} = Set.univ := fun n ↦ by
      ext q; simp
    simp_rw [h_univ, probReal_univ]
    exact tendsto_const_nhds
  have hd_pos : 0 < |lam₁ - lam₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hρ₁ : AsLoss (scaledLoss ρ lam₁) := hρ.scaledLoss hlam₁
  have hρ₂ : AsLoss (scaledLoss ρ lam₂) := hρ.scaledLoss hlam₂
  have hP_eq : ∀ n : ℕ,
      iidNoiseMeasure F_eps n = cgmtNoiseMeasure F_tilde (logDensityMeasure φ) 1 n := fun n ↦ by
    rw [hnoise.eq_conv, hnoise.eq_logDensity, iidNoiseMeasure_conv_eq_cgmtNoiseMeasure_one]
  let Q := fun n : ℕ ↦ steinJointMeasure n (p n) F_tilde φ
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    isProbabilityMeasure_steinJoint n (p n) F_tilde φ
  let splitMap : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (q.1, steinJointEps 1 q)
  have hmp : ∀ n : ℕ, MeasurePreserving (splitMap n) (Q n) (P_w n) := fun n ↦ by
    dsimp only [P_w, Q, splitMap]
    rw [steinJointMeasure_def, hP_eq n]
    have hfn : (fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        (q.1, steinJointEps 1 q)) =
        Prod.map id (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          WithLp.toLp 2 (fun i : Fin n ↦ p.1 i + 1 * p.2 i)) := by
      funext q
      exact Prod.ext rfl (steinJointEps_def 1 q)
    rw [hfn]
    exact (MeasurePreserving.id (TauCeti.Probability.stdGaussianMatrix n (p n))).prod
      (measurePreserving_cgmtNoise_split F_tilde φ 1 n)
  let err : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun n q ↦ steinJointErr (scaledLoss ρ lam₁) (scaledLoss ρ lam₂) φ 1
      (hHat lam₁ n) (hHat lam₂ n) q
  let M_err : ℝ :=
    B * ((psiSupNorm (scaledLoss ρ lam₁) + psiSupNorm (scaledLoss ρ lam₂)) / 1) ^ 2 + 4
  have hM_nn : 0 ≤ M_err := by positivity
  have herr_meas : ∀ n : ℕ, Measurable (err n) := fun n ↦
    measurable_steinJointErr hρ₁ hρ₂ hnoise.contDiff_phi 1 le_rfl le_rfl
      (hmeas hlam₁ n) (hmeas hlam₂ n)
      (fun G ε' ↦ by
        simpa only [show ridgeMEstimatorObj (scaledLoss ρ lam₁) 0 G ε' =
            mEstimatorObj (scaledLoss ρ lam₁) G ε' from
          funext (ridgeMEstimatorObj_zero_mu _ G ε')] using hopt hlam₁ n (G, ε'))
      (fun G ε' ↦ by
        simpa only [show ridgeMEstimatorObj (scaledLoss ρ lam₂) 0 G ε' =
            mEstimatorObj (scaledLoss ρ lam₂) G ε' from
          funext (ridgeMEstimatorObj_zero_mu _ G ε')] using hopt hlam₂ n (G, ε'))
  have hE_err : Tendsto (fun n : ℕ ↦ (Q n).real
      {q | |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)}) atTop (𝓝 1) := by
    have hlt0 : Tendsto (fun n : ℕ ↦ (Q n).real
        {q | (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) < |err n q|}) atTop (𝓝 0) := by
      have hrate : Tendsto (fun n : ℕ ↦ M_err / ((n : ℝ) * |lam₁ - lam₂|)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const hd_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      obtain ⟨hint, hint_le⟩ := secondOrderStein_resid_diff_joint hn hρ₁ hρ₂ le_rfl le_rfl one_pos
        hnoise.contDiff_phi hB F_tilde (hmeas hlam₁ n) (hmeas hlam₂ n)
        (fun G ε' ↦ by
          simpa only [show ridgeMEstimatorObj (scaledLoss ρ lam₁) 0 G ε' =
              mEstimatorObj (scaledLoss ρ lam₁) G ε' from
            funext (ridgeMEstimatorObj_zero_mu _ G ε')] using hopt hlam₁ n (G, ε'))
        (fun G ε' ↦ by
          simpa only [show ridgeMEstimatorObj (scaledLoss ρ lam₂) 0 G ε' =
              mEstimatorObj (scaledLoss ρ lam₂) G ε' from
            funext (ridgeMEstimatorObj_zero_mu _ G ε')] using hopt hlam₂ n (G, ε'))
      let c : ℝ := (n : ℝ) ^ 2 * |lam₁ - lam₂|
      have hc_pos : 0 < c := by positivity
      have hsub : {q | (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) < |err n q|} ⊆
          {q | c ≤ (err n q) ^ 2} := fun q hq ↦ by
        simp only [mem_ofPred_eq] at hq ⊢
        have hsq_lt := pow_lt_pow_left₀ hq (by positivity) two_ne_zero
        have h_lhs : ((n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)) ^ 2 = c := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hd_pos.le]
        rw [← sq_abs (err n q)]
        exact h_lhs ▸ hsq_lt.le
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint c
      have h1 : c * (Q n).real {q | (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) < |err n q|} ≤
          M_err * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hc_pos.le).trans
          (hmarkov.trans hint_le)
      have h2 := (le_div_iff₀' hc_pos).mpr h1
      refine h2.trans_eq ?_
      dsimp [c]
      field_simp [hn_pos.ne', hd_pos.ne']
    have hcompl : ∀ n : ℕ,
        (Q n).real {q | |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)} =
          1 - (Q n).real {q | (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) < |err n q|} := fun n ↦ by
      have hm : MeasurableSet
          {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
            |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)} :=
        measurableSet_le (herr_meas n).norm measurable_const
      have heq : {q | (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) < |err n q|} =
          ({q | |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)})ᶜ := by
        ext q; simp
      rw [heq, measureReal_compl hm, probReal_univ]; ring
    simp_rw [hcompl]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt0
  have hE_z : Tendsto (fun n : ℕ ↦ (Q n).real
      {q | ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 ≤ (n : ℝ) * (B + 1)}) atTop (𝓝 1) := by
    refine (lem_phi_concentrates hnoise.contDiff_phi hB).2.congr fun n ↦ ?_
    let S : Set (Fin n → ℝ) := {z | ∑ i : Fin n, deriv φ (z i) ^ 2 ≤ (n : ℝ) * (B + 1)}
    have hS : MeasurableSet S := measurableSet_le
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hnoise.contDiff_phi.differentiable_deriv_two.continuous.pow 2).measurable.comp
          (measurable_pi_apply i))
      measurable_const
    have hmp_z : MeasurePreserving
        (fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.2.2)
        (Q n) (prodLogDensityMeasure n φ) := by
      dsimp only [Q]
      rw [steinJointMeasure_def]
      exact measurePreserving_snd.comp measurePreserving_snd
    have hpre : (fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.2.2) ⁻¹' S =
        {q | ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 ≤ (n : ℝ) * (B + 1)} := rfl
    rw [Measure.real, Measure.real, ← hpre, hmp_z.measure_preimage hS.nullMeasurableSet]
  let ψ_w := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv (scaledLoss ρ lam)) (q.2 - q.1.toEuclideanLin (hHat lam n q))
  have hm_ψ₁ : ∀ n : ℕ, Measurable (ψ_w lam₁ n) := fun n ↦
    measurable_vecMap_resid hρ₁ measurable_fst measurable_snd (hmeas hlam₁ n)
  have hm_ψ₂ : ∀ n : ℕ, Measurable (ψ_w lam₂ n) := fun n ↦
    measurable_vecMap_resid hρ₂ measurable_fst measurable_snd (hmeas hlam₂ n)
  have hE_psi : Tendsto (fun n : ℕ ↦ (Q n).real
      {q | ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ ≤
        Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}) atTop (𝓝 1) := by
    refine (hpsi_lip hlam₁ hlam₂).1.congr fun n ↦ ?_
    let S : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | ‖ψ_w lam₁ n q - ψ_w lam₂ n q‖ ≤
        Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}
    have hS : MeasurableSet S :=
      measurableSet_le ((hm_ψ₁ n).sub (hm_ψ₂ n)).norm measurable_const
    have hpre : (splitMap n) ⁻¹' S =
        {q | ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ ≤
          Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))} := rfl
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hS.nullMeasurableSet]
  have hm_err : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ)} := fun n ↦
    measurableSet_le (herr_meas n).norm measurable_const
  have hm_z : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 ≤ (n : ℝ) * (B + 1)} := fun n ↦
    measurableSet_le
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hnoise.contDiff_phi.differentiable_deriv_two.continuous.pow 2).measurable.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      measurable_const
  have hm_psiQ : ∀ n : ℕ, MeasurableSet
      {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ ≤
          Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
            (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))} := fun n ↦
    measurableSet_le
      ((((hm_ψ₁ n).sub (hm_ψ₂ n)).comp (hmp n).measurable).norm) measurable_const
  have hQ_all := tendsto_measureReal_inter_one (fun n ↦ (hm_err n).inter (hm_z n)) hm_psiQ
    (tendsto_measureReal_inter_one hm_err hm_z hE_err hE_z) hE_psi
  have hm_tr₁ : ∀ n : ℕ, Measurable (trV_w lam₁ n) := fun n ↦
    measurable_unregJacobianTrace hρ₁ (hmeas hlam₁ n) fun G ε' ↦ hopt hlam₁ n (G, ε')
  have hm_tr₂ : ∀ n : ℕ, Measurable (trV_w lam₂ n) := fun n ↦
    measurable_unregJacobianTrace hρ₂ (hmeas hlam₂ n) fun G ε' ↦ hopt hlam₂ n (G, ε')
  have hQ_good : Tendsto (fun n : ℕ ↦ (Q n).real
      {q | |trV_w lam₁ n (splitMap n q) ^ 2 - trV_w lam₂ n (splitMap n q) ^ 2| / (n : ℝ) ^ 2 ≤
        C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))})
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hQ_all tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono (fun q ⟨⟨herr_q, hz_q⟩, hpsi_q⟩ ↦ ?_) (measure_ne_top _ _)
    have herr_q' : |err n q| ≤ (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) := herr_q
    have hz_q' : ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 ≤ (n : ℝ) * (B + 1) := hz_q
    have hpsi_q' : ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ ≤
        Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := hpsi_q
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let zScore : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i))
    have hz_norm : ‖zScore‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (B + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt (by positivity)]
      have hsum_eq : ∑ i : Fin n, ‖zScore i‖ ^ 2 = ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [zScore, Real.norm_eq_abs, sq_abs]
      exact hsum_eq.symm ▸ hz_q'
    have htr_sub : |trV_w lam₁ n (splitMap n q) - trV_w lam₂ n (splitMap n q)| ≤
        |⟪zScore, ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)⟫_ℝ| + |err n q| := by
      have hid : trV_w lam₁ n (splitMap n q) - trV_w lam₂ n (splitMap n q) =
          ⟪zScore, ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)⟫_ℝ - err n q := by
        dsimp only [err, trV_w, ψ_w, splitMap, zScore]
        rw [steinJointErr_def, inv_one, one_mul]
        ring
      rw [hid]
      exact abs_sub _ _
    have h_cs : |⟪zScore, ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)⟫_ℝ| ≤
        ‖zScore‖ * ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ :=
      abs_real_inner_le_norm _ _
    have h_one_le : 1 ≤ 1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ) := by
      linarith [Real.rpow_nonneg hlam₁.le (1 / 2 : ℝ), Real.rpow_nonneg hlam₂.le (1 / 2 : ℝ)]
    have h_tr_diff : |trV_w lam₁ n (splitMap n q) - trV_w lam₂ n (splitMap n q)| ≤
        (n : ℝ) * (Real.sqrt (B + 1) * C₁ + 1) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by
      calc |trV_w lam₁ n (splitMap n q) - trV_w lam₂ n (splitMap n q)|
          ≤ ‖zScore‖ * ‖ψ_w lam₁ n (splitMap n q) - ψ_w lam₂ n (splitMap n q)‖ + |err n q| :=
            add_le_add h_cs le_rfl |>.trans' htr_sub
        _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (B + 1)) *
              (Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
                (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))) +
              (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * 1 := by
            refine add_le_add ?_ (by simpa only [mul_one] using herr_q')
            exact mul_le_mul hz_norm hpsi_q' (norm_nonneg _) (by positivity)
        _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (B + 1) * C₁) *
              |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) +
              (n : ℝ) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
                (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by
            have hlin : (Real.sqrt (n : ℝ) * Real.sqrt (B + 1)) *
                  (Real.sqrt (n : ℝ) * C₁ * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
                    (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))) =
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (B + 1) * C₁) *
                  |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by
              ring
            rw [hlin]
            gcongr
        _ = (n : ℝ) * (Real.sqrt (B + 1) * C₁ + 1) * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
              (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
    have h_tr_sum : |trV_w lam₁ n (splitMap n q) + trV_w lam₂ n (splitMap n q)| ≤ 2 * (n : ℝ) := by
      have h1 : |trV_w lam₁ n (splitMap n q)| ≤ (n : ℝ) :=
        abs_unregJacobianTrace_le hρ₁ (fun G ε' ↦ hopt hlam₁ n (G, ε')) _ _
      have h2 : |trV_w lam₂ n (splitMap n q)| ≤ (n : ℝ) :=
        abs_unregJacobianTrace_le hρ₂ (fun G ε' ↦ hopt hlam₂ n (G, ε')) _ _
      exact (abs_add_le _ _).trans (by linarith)
    have h_sq : |trV_w lam₁ n (splitMap n q) ^ 2 - trV_w lam₂ n (splitMap n q) ^ 2| ≤
        (n : ℝ) ^ 2 * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
          (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by
      rw [sq_sub_sq, abs_mul]
      calc |trV_w lam₁ n (splitMap n q) + trV_w lam₂ n (splitMap n q)| *
              |trV_w lam₁ n (splitMap n q) - trV_w lam₂ n (splitMap n q)|
          ≤ (2 * (n : ℝ)) * ((n : ℝ) * (Real.sqrt (B + 1) * C₁ + 1) *
              |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))) :=
            mul_le_mul h_tr_sum h_tr_diff (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
              (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ)) := by dsimp [C]; ring
    exact (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (by linarith)
  refine hQ_good.congr fun n ↦ ?_
  let S : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | |trV_w lam₁ n q ^ 2 - trV_w lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
      C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}
  have hS : MeasurableSet S := measurableSet_le
    (((((hm_tr₁ n).pow_const 2).sub ((hm_tr₂ n).pow_const 2)).norm).div_const _) measurable_const
  have hpre : (splitMap n) ⁻¹' S =
      {q | |trV_w lam₁ n (splitMap n q) ^ 2 - trV_w lam₂ n (splitMap n q) ^ 2| / (n : ℝ) ^ 2 ≤
        C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))} := rfl
  rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hS.nullMeasurableSet]

/-- **Scale-Lipschitz Jacobian trace bound (`\label{lm:tr_lambda_lip}`, `main.tex:2030-2049`)**:
under `AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, `AsTuning ρ`, `(Sigma n).PosDef`, and
`p n / n → γ ∈ (0, 1)`, there exists a constant `C > 0` independent of `λ, λ' > 0` such that
`ℙ(|tr[V_λ]² - tr[V_{λ'}]²| / n² ≤ C |λ - λ'|^(1/2) (1 + λ^(1/2) + λ'^(1/2))) → 1`. -/
theorem lm_tr_lambda_lip
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let trV := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      mEstimatorVTrace (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
    ∃ C > (0 : ℝ), ∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ →
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | |trV lam₁ n q ^ 2 - trV lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
          C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))})
        atTop (𝓝 1) := by
  intro P trV
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  let hHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun lam n ↦ unwhitenMEstimator (βStar n) (Sigma n) (βHat lam n)
  have hmeas_w : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (hHat lam n) := fun hlam n ↦
    measurable_unwhitenMEstimator (βStar n) (Sigma n) (hmeas hlam n)
  have hopt_w : ∀ {lam : ℝ}, 0 < lam →
      ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat lam n q) :=
    fun hlam n q ↦ isMinOn_unwhitenMEstimator (hSigma n) (βStar n) (hopt hlam n) q.1 q.2
  obtain ⟨C, hC0, hC⟩ := lm_tr_lambda_lip_whitened hγ0 hγ1 hp hρ htun hnoise hmeas_w hopt_w
  refine ⟨C, hC0, fun {lam₁ lam₂} hlam₁ hlam₂ ↦ ?_⟩
  let T : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (whitenDesign (Sigma n) q.1, q.2)
  have hmp : ∀ n : ℕ, MeasurePreserving (T n) (P n)
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)) := fun n ↦
    measurePreserving_whitenPair (hSigma n) F_eps
  let trV_w := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    jacobianTrace (fun ε' ↦ vecMap (deriv (scaledLoss ρ lam))
      (ε' - q.1.toEuclideanLin (hHat lam n (q.1, ε')))) q.2
  have htrV_eq : ∀ (lam : ℝ) (n : ℕ) (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)),
      trV lam n q = trV_w lam n (T n q) := fun lam n q ↦
    mEstimatorVTrace_eq_jacobianTrace_unwhiten (scaledLoss ρ lam) (hSigma n) (βStar n)
      (βHat lam n) q.1 q.2
  have hm_tr₁ : ∀ n : ℕ, Measurable (trV_w lam₁ n) := fun n ↦
    measurable_unregJacobianTrace (hρ.scaledLoss hlam₁) (hmeas_w hlam₁ n)
      fun G ε' ↦ hopt_w hlam₁ n (G, ε')
  have hm_tr₂ : ∀ n : ℕ, Measurable (trV_w lam₂ n) := fun n ↦
    measurable_unregJacobianTrace (hρ.scaledLoss hlam₂) (hmeas_w hlam₂ n)
      fun G ε' ↦ hopt_w hlam₂ n (G, ε')
  refine (hC hlam₁ hlam₂).congr fun n ↦ ?_
  let S : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | |trV_w lam₁ n q ^ 2 - trV_w lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
      C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}
  have hS : MeasurableSet S := measurableSet_le
    (((((hm_tr₁ n).pow_const 2).sub ((hm_tr₂ n).pow_const 2)).norm).div_const _) measurable_const
  have hpre : (T n) ⁻¹' S =
      {q | |trV lam₁ n q ^ 2 - trV lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
        C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))} := by
    ext q; simp [S, htrV_eq]
  rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hS.nullMeasurableSet]

end TrLambdaLip

end Papers.arxiv_2312_13257

end
