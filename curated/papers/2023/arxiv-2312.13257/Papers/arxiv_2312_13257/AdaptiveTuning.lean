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

public import Papers.arxiv_2312_13257.AdaptiveTuningBounds
public import Papers.arxiv_2312_13257.AdaptiveTuningBoundsSub
public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.OutOfSampleConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive Scale-Parameter Tuning for Unregularized Robust M-Estimators

Establishes the main adaptive-tuning theory of Section 3 and Appendix B
(`main.tex:2051-2170`), together with the closed-form scaled-Huber nonlinear system formulas of
Remark `rm:how_to_solve_system` (`main.tex:1266-1287`):
1. `th_alpha_lipschitz` (`\label{th:alpha_lipschitz}`, `main.tex:803-812, 2051-2090`): local
   `1/2`-Hölder continuity of `λ ↦ α²(λ)` on `[λ_min, λ_max] ⊂ (0, ∞)`.
2. `continuousOn_systemAlphaSq_Icc` and `exists_isMinOn_systemAlphaSq_Icc` (`main.tex:853-854`):
   continuity of `λ ↦ α²(λ)` and existence of an oracle optimal parameter `λ_opt ∈ [λ_min, λ_max]`.
3. `lm_tuning_delta` (`\label{lm:tuning_delta}`, `main.tex:2094-2143`): for any `δ > 0`, a
   fixed finite log-spaced grid `I_{N_δ}` achieves `|α²(λ̂_{N_δ}) - α²(λ_opt)| < δ` and
   `|R(λ̂_{N_δ}) - α²(λ_opt)| < δ` with probability `→ 1`.
4. `th_lambda_tuning` (`\label{th:lambda_tuning}`, `main.tex:858-868, 2145-2170`): diagonal
   grid refinement `N_n → ∞` gives `R(λ̂_{N_n}) = α²(λ̂_{N_n}) + o_P(1) = α²(λ_opt) + o_P(1)`.
5. `scaledLoss_huberLoss_eq_huberLoss`, `huberScaled_prox_residual`, and `rm_how_to_solve_system`
   (`\label{rm:how_to_solve_system}`, `main.tex:1266-1287`): closed-form proximal residual and
   nonlinear system equations for the scaled Huber loss.

## Main declarations

- `Papers.arxiv_2312_13257.th_alpha_lipschitz`
- `Papers.arxiv_2312_13257.continuousOn_systemAlphaSq_Icc`
- `Papers.arxiv_2312_13257.exists_isMinOn_systemAlphaSq_Icc`
- `Papers.arxiv_2312_13257.lm_tuning_delta`
- `Papers.arxiv_2312_13257.th_lambda_tuning`
- `Papers.arxiv_2312_13257.scaledLoss_huberLoss_eq_huberLoss`
- `Papers.arxiv_2312_13257.huberScaled_prox_residual`
- `Papers.arxiv_2312_13257.rm_how_to_solve_system`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 801–877, 1266–1287,
2051–2170.

## Formalization notes

- Per `main.tex:514-515, 994`, whitening requires `(Sigma n).PosDef` (witnessed by
  `ErrataWitness.lean` and `README.md`).
- In `main.tex:2060`, the squared-norm Hölder factor writes `1 + λ^{1/2} + λ̃^{1/2}` instead of
  `1 + λ^{3/2} + λ̃^{3/2}`; `main.tex:2070, 2073` write `n / p` instead of `p / n`; and
  `main.tex:2078` writes `λ̃` instead of `λ̃²`. In `main.tex:2133, 2135`, `4 L λ_max` omits the
  square `L^2` (`4 L² λ_max`). Theorem `th_alpha_lipschitz`, Lemma `lm_tuning_delta`, and Theorem
  `th_lambda_tuning` themselves hold with the sharp bounds formalized here.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Measurability, Floor Ratio, Infimum, and Grid Helpers -/

section AdaptiveHelpers

private lemma norm_mEstimatorResidScore_sq_le {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {lam : ℝ} (hlam : 0 < lam)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖mEstimatorResidScore (scaledLoss ρ lam) βHat X y‖ ^ 2 ≤
      (n : ℝ) * (lam * psiSupNorm ρ) ^ 2 := by
  have hM_nn : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  have hρl := hρ.scaledLoss hlam
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin n, ‖(mEstimatorResidScore (scaledLoss ρ lam) βHat X y) i‖ ^ 2 ≤
      ∑ _ : Fin n, (lam * psiSupNorm ρ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mEstimatorResidScore_apply, Real.norm_eq_abs]
    have hbd : |deriv (scaledLoss ρ lam)
        (y i - (X.toEuclideanLin (βHat (X, y))) i)| ≤ lam * psiSupNorm ρ :=
      (hρl.abs_deriv_le _).trans_eq (psiSupNorm_scaledLoss hρ.bddDeriv hlam)
    exact sq_le_sq' (by linarith [abs_nonneg (deriv (scaledLoss ρ lam)
      (y i - (X.toEuclideanLin (βHat (X, y))) i))]) hbd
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

private lemma measurable_minNorm_resid_tr_est {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {lam : ℝ} (hlam : 0 < lam)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (hmeas : Measurable βHat)
    (hopt : ∀ X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat (X, y))) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        mEstimatorResidScore (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) ∧
      Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        mEstimatorVTrace (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) ∧
      Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        estOutOfSampleRisk (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) := by
  have hρl := hρ.scaledLoss hlam
  have hy : ∀ q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n),
      linearModelY q.1 0 q.2 = q.2 := fun q ↦ by
    rw [linearModelY_def, map_zero, zero_add]
  have hm_ψ : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      mEstimatorResidScore (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) := by
    have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          mEstimatorResidScore (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) =
        fun q ↦ vecMap (deriv (scaledLoss ρ lam)) (q.2 - q.1.toEuclideanLin (βHat q)) := by
      funext q; rw [hy q, mEstimatorResidScore_def]
    rw [heq]
    exact measurable_vecMap_resid hρl measurable_fst measurable_snd hmeas
  have hm_tr : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      mEstimatorVTrace (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) := by
    have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          mEstimatorVTrace (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) =
        fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv (scaledLoss ρ lam))
          (ε' - q.1.toEuclideanLin (βHat (q.1, ε')))) q.2 := by
      funext q
      rw [hy q, mEstimatorVTrace_def]
      congr 1; funext ε'; exact mEstimatorResidScore_def _ _ _ _
    rw [heq]
    exact measurable_unregJacobianTrace hρl hmeas hopt
  have hm_Rhat : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      estOutOfSampleRisk (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) := by
    have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          estOutOfSampleRisk (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) =
        fun q ↦ (p : ℝ) * ‖mEstimatorResidScore (scaledLoss ρ lam) βHat q.1
            (linearModelY q.1 0 q.2)‖ ^ 2 /
          (mEstimatorVTrace (scaledLoss ρ lam) βHat q.1 (linearModelY q.1 0 q.2)) ^ 2 := by
      funext q; exact estOutOfSampleRisk_def _ _ _ _
    rw [heq]
    exact ((hm_ψ.norm.pow_const 2).const_mul (p : ℝ)).div (hm_tr.pow_const 2)
  exact ⟨hm_ψ, hm_tr, hm_Rhat⟩

private lemma tendsto_floor_mul_div {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ ((Nat.floor (γ * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 γ) := by
  have hlow : Tendsto (fun n : ℕ ↦ γ - (n : ℝ)⁻¹) atTop (𝓝 γ) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := γ)).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfl := Nat.sub_one_lt_floor (γ * (n : ℝ))
    have hdiv := div_le_div_of_nonneg_right hfl.le hn_pos.le
    refine hdiv.trans_eq' ?_
    field_simp [hn_pos.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfl : ((Nat.floor (γ * (n : ℝ)) : ℕ) : ℝ) ≤ γ * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hγ.le (Nat.cast_nonneg n))
    exact (div_le_iff₀ hn_pos).mpr hfl

private lemma abs_inf'_sub_inf'_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) :
    |s.inf' hs f - s.inf' hs g| ≤ ∑ k ∈ s, |f k - g k| := by
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_inf' hs g
  have h1 : s.inf' hs f - s.inf' hs g ≤ ∑ k ∈ s, |f k - g k| := by
    calc s.inf' hs f - s.inf' hs g
        ≤ f b - g b := by linarith [Finset.inf'_le f hb, hgb]
      _ ≤ |f b - g b| := le_abs_self _
      _ ≤ ∑ k ∈ s, |f k - g k| :=
        Finset.single_le_sum (f := fun k ↦ |f k - g k|) (fun k _ ↦ abs_nonneg _) hb
  have h2 : s.inf' hs g - s.inf' hs f ≤ ∑ k ∈ s, |f k - g k| := by
    calc s.inf' hs g - s.inf' hs f
        ≤ g a - f a := by linarith [Finset.inf'_le g ha, hfa]
      _ = -(f a - g a) := by ring
      _ ≤ |f a - g a| := neg_le_abs _
      _ ≤ ∑ k ∈ s, |f k - g k| :=
        Finset.single_le_sum (f := fun k ↦ |f k - g k|) (fun k _ ↦ abs_nonneg _) ha
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma tendsto_measureReal_lt_one_of_tail {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n, Ω n → ℝ} {L δ : ℝ}
    (htail : Tendsto (fun n : ℕ ↦ (P n).real {ω | δ ≤ |f n ω - L|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | |f n ω - L| < δ}) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (P n).real {ω | δ ≤ |f n ω - L|}) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
    fun _ ↦ measureReal_le_one
  have huniv : {ω | |f n ω - L| < δ} ∪ {ω | δ ≤ |f n ω - L|} = Set.univ := by
    ext ω; simp [lt_or_ge]
  have hle : (P n) Set.univ ≤
      (P n) {ω | |f n ω - L| < δ} + (P n) {ω | δ ≤ |f n ω - L|} := by
    simpa only [huniv] using
      measure_union_le {ω | |f n ω - L| < δ} {ω | δ ≤ |f n ω - L|} (μ := P n)
  have hreal : (1 : ℝ) ≤
      (P n).real {ω | |f n ω - L| < δ} + (P n).real {ω | δ ≤ |f n ω - L|} := by
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top (P n) _, measure_ne_top (P n) _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top (P n) _) (measure_ne_top (P n) _)] at htoReal
    change (P n).real Set.univ ≤ _ at htoReal
    rwa [probReal_univ] at htoReal
  linarith

private noncomputable def lamGridPt (lamMin lamMax : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  lamMin * (lamMax / lamMin) ^ ((i : ℝ) / (N : ℝ))

private lemma lamGridPt_mem_logGrid (lamMin lamMax : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    lamGridPt lamMin lamMax N i ∈ logGrid lamMin lamMax N := by
  rw [logGrid_def, Finset.mem_image]
  exact ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩

private lemma exists_lamGridPt_eq {lamMin lamMax : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ logGrid lamMin lamMax N) :
    ∃ i : Fin (N + 1), lamGridPt lamMin lamMax N i = x := by
  rw [logGrid_def, Finset.mem_image] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

end AdaptiveHelpers

/-! ### 2. Local 1/2-Hölder Continuity of `λ ↦ α²(λ)` (`th:alpha_lipschitz`) -/

section AlphaLipschitz

/-- **Theorem 2 (`\label{th:alpha_lipschitz}`, `main.tex:803-812, 2051-2090`)**:
under `AsLoss ρ`, `AsTuning ρ`, and `AsNoise F_eps F F_tilde φ`, the asymptotic out-of-sample risk
limit `λ ↦ α²(λ)` is locally `1/2`-Hölder continuous on every compact interval
`[lamMin, lamMax] ⊂ (0, ∞)`. -/
theorem th_alpha_lipschitz
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    ∃ C > (0 : ℝ), ∀ lam₁ ∈ Icc lamMin lamMax, ∀ lam₂ ∈ Icc lamMin lamMax,
      |(systemAlpha (scaledLoss ρ lam₁) F_eps γ) ^ 2 -
        (systemAlpha (scaledLoss ρ lam₂) F_eps γ) ^ 2| ≤
        C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  let p : ℕ → ℕ := fun n ↦ Nat.floor (γ * (n : ℝ))
  have hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ) :=
    tendsto_floor_mul_div hγ0
  let Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ ↦ 1
  have hSigma : ∀ n : ℕ, (Sigma n).PosDef := fun _ ↦ Matrix.PosDef.one
  let βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)) := fun _ ↦ 0
  let βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun lam n q ↦ if 0 < n then minNormMEstimator (scaledLoss ρ lam) q.1 q.2 else 0
  have hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n) := by
    intro lam hlam n
    have hρl := hρ.scaledLoss hlam
    by_cases hn : 0 < n
    · simp only [βHat, hn, ↓reduceIte]
      exact measurable_minNormMEstimator hn hρl.convex hρl.differentiable hρl.strictMinZero
        hρl.lipschitzOne hρl.abs_deriv_le
    · simp only [βHat, hn, ↓reduceIte, measurable_const]
  have hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y)) := by
    intro lam hlam n X y
    have hρl := hρ.scaledLoss hlam
    by_cases hn : 0 < n
    · simp only [βHat, hn, ↓reduceIte]
      exact isMinOn_minNormMEstimator hn hρl.convex hρl.differentiable hρl.strictMinZero X y
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      intro h _
      simp [mEstimatorObj_def]
  obtain ⟨C_tr, hCtr_pos, htr_bd⟩ :=
    (lm_tr_lambda_bound hγ0 hγ1 hp hSigma βStar hρ hnoise hmeas hopt).2
  obtain ⟨C_psi, hCpsi_pos, hpsi_lip⟩ :=
    lm_psi_lambda_lip hγ0 hγ1 hp hSigma βStar hρ htun hnoise hmeas hopt
  obtain ⟨C_V, hCV_pos, hV_lip⟩ :=
    lm_tr_lambda_lip hγ0 hγ1 hp hSigma βStar hρ htun hnoise hmeas hopt
  obtain ⟨_, _, hsc⟩ := prop_scaled_control hγ0 hγ1 hp hSigma βStar hρ hnoise hmeas hopt
  let K_inv : ℝ := C_tr * (1 + lamMin⁻¹ ^ 2)
  let K_lam₁ : ℝ := 1 + 2 * Real.sqrt lamMax
  let K_lam₃ : ℝ := 1 + 2 * lamMax ^ (3 / 2 : ℝ)
  let M : ℝ := psiSupNorm ρ
  have hM_pos : 0 < M := hρ.psiSupNorm_pos
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hK_inv_pos : 0 < K_inv := by dsimp [K_inv]; positivity
  have hK_lam₁_pos : 0 < K_lam₁ := by dsimp [K_lam₁]; positivity
  have hK_lam₃_pos : 0 < K_lam₃ := by dsimp [K_lam₃]; positivity
  let C : ℝ := K_inv * (C_psi * K_lam₃ + K_inv * C_V * K_lam₁ * (lamMax ^ 2 * M ^ 2))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun lam₁ ⟨hmin₁, hmax₁⟩ lam₂ ⟨hmin₂, hmax₂⟩ ↦ ?_⟩
  rcases eq_or_ne lam₁ lam₂ with rfl | _
  · simp
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hmin hmin₁
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hmin hmin₂
  let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
  let ψ := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    mEstimatorResidScore (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
  let trV := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    mEstimatorVTrace (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
  let Rhat := fun (lam : ℝ) (n : ℕ)
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    estOutOfSampleRisk (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
  let α₁ := systemAlpha (scaledLoss ρ lam₁) F_eps γ
  let α₂ := systemAlpha (scaledLoss ρ lam₂) F_eps γ
  have hK_inv₁ : C_tr * (1 + lam₁⁻¹ ^ 2) ≤ K_inv := by
    have hinv : lam₁⁻¹ ≤ lamMin⁻¹ := inv_anti₀ hmin hmin₁
    have hsq : lam₁⁻¹ ^ 2 ≤ lamMin⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hlam₁).le hinv 2
    dsimp [K_inv]; gcongr
  have hK_inv₂ : C_tr * (1 + lam₂⁻¹ ^ 2) ≤ K_inv := by
    have hinv : lam₂⁻¹ ≤ lamMin⁻¹ := inv_anti₀ hmin hmin₂
    have hsq : lam₂⁻¹ ^ 2 ≤ lamMin⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hlam₂).le hinv 2
    dsimp [K_inv]; gcongr
  have hK_lam₁ : 1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ) ≤ K_lam₁ := by
    have hs1 : lam₁ ^ (1 / 2 : ℝ) ≤ Real.sqrt lamMax := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hmax₁
    have hs2 : lam₂ ^ (1 / 2 : ℝ) ≤ Real.sqrt lamMax := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hmax₂
    dsimp [K_lam₁]; linarith
  have hK_lam₃ : 1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ) ≤ K_lam₃ := by
    have hs1 : lam₁ ^ (3 / 2 : ℝ) ≤ lamMax ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hlam₁.le hmax₁ (by positivity)
    have hs2 : lam₂ ^ (3 / 2 : ℝ) ≤ lamMax ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hlam₂.le hmax₂ (by positivity)
    dsimp [K_lam₃]; linarith
  have hm_pkg₁ := fun n : ℕ ↦
    measurable_minNorm_resid_tr_est hρ hlam₁ (βHat lam₁ n) (hmeas hlam₁ n) (hopt hlam₁ n)
  have hm_pkg₂ := fun n : ℕ ↦
    measurable_minNorm_resid_tr_est hρ hlam₂ (βHat lam₂ n) (hmeas hlam₂ n) (hopt hlam₂ n)
  have hE1_tend := htr_bd hlam₁
  have hE2_tend := htr_bd hlam₂
  have hE3_tend := (hpsi_lip hlam₁ hlam₂).2
  have hE4_tend := hV_lip hlam₁ hlam₂
  have hm_ne : ∀ {lam : ℝ}, 0 < lam → (∀ n, Measurable (trV lam n)) →
      ∀ n : ℕ, MeasurableSet {q | trV lam n q ≠ 0} := fun {lam} _ hmt n ↦ by
    have heq : {q | trV lam n q ≠ 0} = {q | trV lam n q < 0} ∪ {q | 0 < trV lam n q} := by
      ext q; exact ne_iff_lt_or_gt
    rw [heq]
    exact (measurableSet_lt (hmt n) measurable_const).union
      (measurableSet_lt measurable_const (hmt n))
  let E₁ := fun n : ℕ ↦ {q | trV lam₁ n q ≠ 0 ∧ (n : ℝ) ^ 2 / (trV lam₁ n q) ^ 2 ≤
    C_tr * (1 + lam₁⁻¹ ^ 2)}
  let E₂ := fun n : ℕ ↦ {q | trV lam₂ n q ≠ 0 ∧ (n : ℝ) ^ 2 / (trV lam₂ n q) ^ 2 ≤
    C_tr * (1 + lam₂⁻¹ ^ 2)}
  let E₃ := fun n : ℕ ↦ {q | |‖ψ lam₁ n q‖ ^ 2 - ‖ψ lam₂ n q‖ ^ 2| ≤
    (n : ℝ) * C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
      (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ))}
  let E₄ := fun n : ℕ ↦ {q | |trV lam₁ n q ^ 2 - trV lam₂ n q ^ 2| / (n : ℝ) ^ 2 ≤
    C_V * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * (1 + lam₁ ^ (1 / 2 : ℝ) + lam₂ ^ (1 / 2 : ℝ))}
  have hm₁ : ∀ n, MeasurableSet (E₁ n) := fun n ↦
    (hm_ne hlam₁ (fun m ↦ (hm_pkg₁ m).2.1) n).inter
      (measurableSet_le (measurable_const.div ((hm_pkg₁ n).2.1.pow_const 2)) measurable_const)
  have hm₂ : ∀ n, MeasurableSet (E₂ n) := fun n ↦
    (hm_ne hlam₂ (fun m ↦ (hm_pkg₂ m).2.1) n).inter
      (measurableSet_le (measurable_const.div ((hm_pkg₂ n).2.1.pow_const 2)) measurable_const)
  have hm₃ : ∀ n, MeasurableSet (E₃ n) := fun n ↦
    measurableSet_le
      ((((hm_pkg₁ n).1.norm.pow_const 2).sub ((hm_pkg₂ n).1.norm.pow_const 2)).norm)
      measurable_const
  have hm₄ : ∀ n, MeasurableSet (E₄ n) := fun n ↦
    measurableSet_le
      (((((hm_pkg₁ n).2.1.pow_const 2).sub ((hm_pkg₂ n).2.1.pow_const 2)).norm).div_const _)
      measurable_const
  have hE12 := tendsto_measureReal_inter_one hm₁ hm₂ hE1_tend hE2_tend
  have hE123 := tendsto_measureReal_inter_one (fun n ↦ (hm₁ n).inter (hm₂ n)) hm₃ hE12 hE3_tend
  have hE1234 := tendsto_measureReal_inter_one (fun n ↦ ((hm₁ n).inter (hm₂ n)).inter (hm₃ n))
    hm₄ hE123 hE4_tend
  have hp_le_one : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / (n : ℝ) ≤ 1 :=
    hp.eventually (Iic_mem_nhds hγ1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hR1_tail := (tendstoInProbability_def _ _ _).mp (hsc hlam₁).2.2.2 (ε / 2) hε2
  have hR2_tail := (tendstoInProbability_def _ _ _).mp (hsc hlam₂).2.2.2 (ε / 2) hε2
  let E₅ := fun n : ℕ ↦ {q | |Rhat lam₁ n q - α₁ ^ 2| ≤ ε / 2}
  let E₆ := fun n : ℕ ↦ {q | |Rhat lam₂ n q - α₂ ^ 2| ≤ ε / 2}
  have hm₅ : ∀ n, MeasurableSet (E₅ n) := fun n ↦
    measurableSet_le ((hm_pkg₁ n).2.2.sub measurable_const).norm measurable_const
  have hm₆ : ∀ n, MeasurableSet (E₆ n) := fun n ↦
    measurableSet_le ((hm_pkg₂ n).2.2.sub measurable_const).norm measurable_const
  have hE5_tend : Tendsto (fun n : ℕ ↦ (P n).real (E₅ n)) atTop (𝓝 1) := by
    have hcomp : ∀ n : ℕ, (P n).real (E₅ n) =
        1 - (P n).real {q | ε / 2 < |Rhat lam₁ n q - α₁ ^ 2|} := fun n ↦ by
      have heq : {q | ε / 2 < |Rhat lam₁ n q - α₁ ^ 2|} = (E₅ n)ᶜ := by
        ext q; simp [E₅]
      rw [heq, measureReal_compl (hm₅ n), probReal_univ]; ring
    simp_rw [hcomp]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hR1_tail
  have hE6_tend : Tendsto (fun n : ℕ ↦ (P n).real (E₆ n)) atTop (𝓝 1) := by
    have hcomp : ∀ n : ℕ, (P n).real (E₆ n) =
        1 - (P n).real {q | ε / 2 < |Rhat lam₂ n q - α₂ ^ 2|} := fun n ↦ by
      have heq : {q | ε / 2 < |Rhat lam₂ n q - α₂ ^ 2|} = (E₆ n)ᶜ := by
        ext q; simp [E₆]
      rw [heq, measureReal_compl (hm₆ n), probReal_univ]; ring
    simp_rw [hcomp]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hR2_tail
  have hE15 := tendsto_measureReal_inter_one
    (fun n ↦ (((hm₁ n).inter (hm₂ n)).inter (hm₃ n)).inter (hm₄ n)) hm₅ hE1234 hE5_tend
  have hE16 := tendsto_measureReal_inter_one
    (fun n ↦ ((((hm₁ n).inter (hm₂ n)).inter (hm₃ n)).inter (hm₄ n)).inter (hm₅ n)) hm₆ hE15
    hE6_tend
  have hpos_ev : ∀ᶠ n : ℕ in atTop,
      0 < (P n).real (E₁ n ∩ E₂ n ∩ E₃ n ∩ E₄ n ∩ E₅ n ∩ E₆ n) :=
    hE16.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn, hpn_le, hmeas_pos⟩ :=
    ((eventually_ge_atTop 1).and (hp_le_one.and hpos_ev)).exists
  have hne_set : (E₁ n ∩ E₂ n ∩ E₃ n ∩ E₄ n ∩ E₅ n ∩ E₆ n).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty.mp h_empty, measureReal_empty] at hmeas_pos
    exact lt_irrefl 0 hmeas_pos
  obtain ⟨q, ⟨⟨⟨⟨⟨⟨htr₁_ne, hA₁_bd⟩, ⟨htr₂_ne, hA₂_bd⟩⟩, hpsi_q⟩, hV_q⟩, hR1_q⟩, hR2_q⟩⟩ :=
    hne_set
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_diff : |Rhat lam₁ n q - Rhat lam₂ n q| ≤ C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) := by
    let A₁ : ℝ := (n : ℝ) ^ 2 / (trV lam₁ n q) ^ 2
    let A₂ : ℝ := (n : ℝ) ^ 2 / (trV lam₂ n q) ^ 2
    let B₁ : ℝ := ‖ψ lam₁ n q‖ ^ 2 / (n : ℝ)
    let B₂ : ℝ := ‖ψ lam₂ n q‖ ^ 2 / (n : ℝ)
    let V₁ : ℝ := (trV lam₁ n q) ^ 2 / (n : ℝ) ^ 2
    let V₂ : ℝ := (trV lam₂ n q) ^ 2 / (n : ℝ) ^ 2
    have hid : Rhat lam₁ n q - Rhat lam₂ n q =
        ((p n : ℝ) / (n : ℝ)) * (A₁ * (B₁ - B₂) + A₁ * A₂ * (V₂ - V₁) * B₂) := by
      dsimp only [Rhat, ψ, trV, A₁, A₂, B₁, B₂, V₁, V₂]
      dsimp only [trV] at htr₁_ne htr₂_ne
      rw [estOutOfSampleRisk_def, estOutOfSampleRisk_def]
      field_simp [hn_pos.ne', htr₁_ne, htr₂_ne]
      ring
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hA₂_nn : 0 ≤ A₂ := by positivity
    have hB₂_nn : 0 ≤ B₂ := by positivity
    have hA₁_le : A₁ ≤ K_inv := hA₁_bd.trans hK_inv₁
    have hA₂_le : A₂ ≤ K_inv := hA₂_bd.trans hK_inv₂
    have hB₂_le : B₂ ≤ lamMax ^ 2 * M ^ 2 := by
      have hsq := norm_mEstimatorResidScore_sq_le hρ hlam₂ (βHat lam₂ n) q.1
        (linearModelY q.1 (βStar n) q.2)
      have hdiv : B₂ ≤ (lam₂ * M) ^ 2 := (div_le_iff₀ hn_pos).mpr (by
        simpa [B₂, ψ, mul_comm (n : ℝ)] using hsq)
      calc B₂ ≤ lam₂ ^ 2 * M ^ 2 := by linarith [show (lam₂ * M) ^ 2 = lam₂ ^ 2 * M ^ 2 by ring]
        _ ≤ lamMax ^ 2 * M ^ 2 := by gcongr
    have hB_diff : |B₁ - B₂| ≤ C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₃ := by
      have heq : |B₁ - B₂| = |‖ψ lam₁ n q‖ ^ 2 - ‖ψ lam₂ n q‖ ^ 2| / (n : ℝ) := by
        dsimp only [B₁, B₂]
        rw [← sub_div, abs_div, abs_of_pos hn_pos]
      rw [heq, div_le_iff₀ hn_pos]
      calc |‖ψ lam₁ n q‖ ^ 2 - ‖ψ lam₂ n q‖ ^ 2|
          ≤ (n : ℝ) * C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) *
              (1 + lam₁ ^ (3 / 2 : ℝ) + lam₂ ^ (3 / 2 : ℝ)) := hpsi_q
        _ ≤ (n : ℝ) * C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₃ := by gcongr
        _ = C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₃ * (n : ℝ) := by ring
    have hV_diff : |V₂ - V₁| ≤ C_V * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₁ := by
      have heq : |V₂ - V₁| = |trV lam₁ n q ^ 2 - trV lam₂ n q ^ 2| / (n : ℝ) ^ 2 := by
        dsimp only [V₁, V₂]
        rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
      rw [heq]
      exact hV_q.trans (by gcongr)
    have hpn_nn : 0 ≤ (p n : ℝ) / (n : ℝ) := by positivity
    calc |Rhat lam₁ n q - Rhat lam₂ n q|
        = |(p n : ℝ) / (n : ℝ)| * |A₁ * (B₁ - B₂) + A₁ * A₂ * (V₂ - V₁) * B₂| := by
          rw [hid, abs_mul]
      _ ≤ 1 * (|A₁ * (B₁ - B₂)| + |A₁ * A₂ * (V₂ - V₁) * B₂|) := by
          refine mul_le_mul ((abs_of_nonneg hpn_nn).symm ▸ hpn_le) (abs_add_le _ _)
            (abs_nonneg _) zero_le_one
      _ = A₁ * |B₁ - B₂| + A₁ * A₂ * |V₂ - V₁| * B₂ := by
          rw [one_mul, abs_mul, abs_of_nonneg hA₁_nn, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hA₁_nn, abs_of_nonneg hA₂_nn, abs_of_nonneg hB₂_nn]
      _ ≤ K_inv * (C_psi * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₃) +
            K_inv * K_inv * (C_V * |lam₁ - lam₂| ^ (1 / 2 : ℝ) * K_lam₁) *
              (lamMax ^ 2 * M ^ 2) := by
          refine add_le_add (mul_le_mul hA₁_le hB_diff (abs_nonneg _) (by positivity)) ?_
          exact mul_le_mul
            (mul_le_mul (mul_le_mul hA₁_le hA₂_le hA₂_nn (by positivity)) hV_diff
              (abs_nonneg _) (by positivity))
            hB₂_le hB₂_nn (by positivity)
      _ = C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) := by dsimp [C]; ring
  calc |α₁ ^ 2 - α₂ ^ 2|
      ≤ |α₁ ^ 2 - Rhat lam₁ n q| + |Rhat lam₁ n q - Rhat lam₂ n q| +
          |Rhat lam₂ n q - α₂ ^ 2| := by
        have hid : α₁ ^ 2 - α₂ ^ 2 =
            (α₁ ^ 2 - Rhat lam₁ n q) + (Rhat lam₁ n q - Rhat lam₂ n q) +
              (Rhat lam₂ n q - α₂ ^ 2) := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε / 2 + C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) + ε / 2 := by
        rw [abs_sub_comm (α₁ ^ 2) (Rhat lam₁ n q)]
        exact add_le_add (add_le_add hR1_q hR_diff) hR2_q
    _ = C * |lam₁ - lam₂| ^ (1 / 2 : ℝ) + ε := by ring

/-- Continuity of `λ ↦ α²(λ)` on any closed bounded interval `[lamMin, lamMax] ⊂ (0, ∞)`
(`main.tex:853-854`). -/
theorem continuousOn_systemAlphaSq_Icc
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    ContinuousOn (fun lam : ℝ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
      (Icc lamMin lamMax) := by
  obtain ⟨C, hC_pos, hC⟩ := th_alpha_lipschitz hγ0 hγ1 hρ htun hnoise hmin hle
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨(ε / (2 * C)) ^ 2, by positivity, fun y hy hyx ↦ ?_⟩
  rw [Real.dist_eq] at hyx ⊢
  have hyx_sqrt : Real.sqrt |y - x| < ε / (2 * C) := by
    have hs := Real.sqrt_lt_sqrt (abs_nonneg _) hyx
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hlip := hC y hy x hx
  rw [← Real.sqrt_eq_rpow] at hlip
  calc |(systemAlpha (scaledLoss ρ y) F_eps γ) ^ 2 -
          (systemAlpha (scaledLoss ρ x) F_eps γ) ^ 2|
      ≤ C * Real.sqrt |y - x| := hlip
    _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hyx_sqrt hC_pos
    _ = ε / 2 := by field_simp [hC_pos.ne']
    _ < ε := half_lt_self hε

/-- Existence of an oracle optimal scale parameter `lamOpt ∈ [lamMin, lamMax]` minimizing
`λ ↦ α²(λ)` (`main.tex:853-854`). -/
theorem exists_isMinOn_systemAlphaSq_Icc
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    ∃ lamOpt ∈ Icc lamMin lamMax,
      IsMinOn (fun lam : ℝ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
        (Icc lamMin lamMax) lamOpt :=
  isCompact_Icc.exists_isMinOn ⟨lamMin, left_mem_Icc.mpr hle⟩
    (continuousOn_systemAlphaSq_Icc hγ0 hγ1 hρ htun hnoise hmin hle)

end AlphaLipschitz

/-! ### 3. Fixed-Tolerance Grid Selection and Main Tuning Theorem (`lm:tuning_delta`,
`th:lambda_tuning`) -/

section AdaptiveTuningMain

private lemma lm_tuning_delta_tail
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax)
    (βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)))
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y)))
    (lamHat : ∀ _N n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hmem_grid : ∀ N ≥ 1, ∀ n X y, lamHat N n (X, y) ∈ logGrid lamMin lamMax N)
    (hopt_lam : ∀ N ≥ 1, ∀ n X y, ∀ lam ∈ logGrid lamMin lamMax N,
      estOutOfSampleRisk (scaledLoss ρ (lamHat N n (X, y))) (βHat (lamHat N n (X, y)) n) X y ≤
        estOutOfSampleRisk (scaledLoss ρ lam) (βHat lam n) X y)
    {lamOpt : ℝ} (hlamOpt_mem : lamOpt ∈ Icc lamMin lamMax)
    (hlamOpt_min : IsMinOn (fun lam : ℝ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
      (Icc lamMin lamMax) lamOpt)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat lam n (q.1, linearModelY q.1 (βStar n) q.2))
    let αSqOpt := (systemAlpha (scaledLoss ρ lamOpt) F_eps γ) ^ 2
    ∃ N_δ : ℕ, 1 ≤ N_δ ∧
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | δ ≤ |(systemAlpha (scaledLoss ρ
          (lamHat N_δ n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - αSqOpt|})
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | δ ≤ |R (lamHat N_δ n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSqOpt|})
        atTop (𝓝 0) := by
  intro P R αSqOpt
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨L, hL_pos, hL_lip⟩ := th_alpha_lipschitz hγ0 hγ1 hρ htun hnoise hmin hlt.le
  let r : ℝ := lamMax / lamMin
  have hr_gt1 : 1 < r := (one_lt_div hmin).mpr hlt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hlamMax_pos : 0 < lamMax := hmin.trans hlt
  let c : ℝ := δ ^ 2 / (4 * L ^ 2 * lamMax)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have htend_rpow : Tendsto (fun N : ℕ ↦ r ^ ((1 : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hc_rpow : Tendsto (fun t : ℝ ↦ r ^ t) (𝓝 0) (𝓝 (r ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hr_pos.ne').tendsto
    simpa only [Function.comp_def, Real.rpow_zero] using hc_rpow.comp h0
  obtain ⟨N, hN1, hN_pow⟩ := ((eventually_ge_atTop 1).and
    (htend_rpow.eventually (Iic_mem_nhds (by linarith : 1 < 1 + c)))).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let S : Finset ℕ := (Finset.range (N + 1)).filter
    (fun i : ℕ ↦ lamMin * r ^ ((i : ℝ) / (N : ℝ)) ≤ lamOpt)
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ N, ?_⟩
    simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] using hlamOpt_mem.1
  let iStar : ℕ := S.max' ⟨0, h0S⟩
  have hiStar_mem : iStar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hiStar_lt : iStar < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hiStar_mem).1
  let kStar : Fin (N + 1) := ⟨iStar, hiStar_lt⟩
  let lamStar : ℝ := lamGridPt lamMin lamMax N kStar
  have hlamStar_le_opt : lamStar ≤ lamOpt := (Finset.mem_filter.mp hiStar_mem).2
  have hlamStar_mem : lamStar ∈ Icc lamMin lamMax :=
    mem_logGrid_subset_Icc hmin hlt.le N (lamGridPt_mem_logGrid lamMin lamMax N kStar)
  have hrpow_ge1 : 1 ≤ r ^ ((1 : ℝ) / (N : ℝ)) :=
    Real.one_le_rpow hr_gt1.le (by positivity)
  have hdist_opt : lamOpt - lamStar ≤ (r ^ ((1 : ℝ) / (N : ℝ)) - 1) * lamMax := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hiStar_lt) with hiEq | hiLt
    · have hlamStar_eq : lamStar = lamMax := by
        dsimp [lamStar, lamGridPt, kStar]
        rw [hiEq, div_self hN_pos.ne', Real.rpow_one]
        field_simp [hmin.ne']
      have h1 : lamOpt - lamStar ≤ 0 := by linarith [hlamOpt_mem.2]
      have h2 : (0 : ℝ) ≤ (r ^ ((1 : ℝ) / (N : ℝ)) - 1) * lamMax := by
        exact mul_nonneg (sub_nonneg.mpr hrpow_ge1) (by linarith)
      exact h1.trans h2
    · have hi1_range : iStar + 1 ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.add_lt_add_right hiLt 1)
      have hi1_notS : iStar + 1 ∉ S := fun hmem ↦ by
        have hle := Finset.le_max' S (iStar + 1) hmem
        exact Nat.not_succ_le_self iStar hle
      have hopt_lt : lamOpt < lamMin * r ^ (((iStar + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Finset.mem_filter, not_and] at hi1_notS
        exact lt_of_not_ge (hi1_notS hi1_range)
      have hrpow_next : lamMin * r ^ (((iStar + 1 : ℕ) : ℝ) / (N : ℝ)) =
          lamStar * r ^ ((1 : ℝ) / (N : ℝ)) := by
        have hexp : ((iStar + 1 : ℕ) : ℝ) / (N : ℝ) =
            (iStar : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_add hr_pos]
        dsimp [lamStar, lamGridPt, kStar]
        ring
      rw [hrpow_next] at hopt_lt
      calc lamOpt - lamStar
          ≤ lamStar * r ^ ((1 : ℝ) / (N : ℝ)) - lamStar := by linarith
        _ = (r ^ ((1 : ℝ) / (N : ℝ)) - 1) * lamStar := by ring
        _ ≤ (r ^ ((1 : ℝ) / (N : ℝ)) - 1) * lamMax :=
            mul_le_mul_of_nonneg_left hlamStar_mem.2 (sub_nonneg.mpr hrpow_ge1)
  have hgrid_gap : Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (N + 1) ↦ (systemAlpha (scaledLoss ρ (lamGridPt lamMin lamMax N k))
          F_eps γ) ^ 2) - αSqOpt ≤ δ / 2 := by
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin (N + 1) ↦ (systemAlpha (scaledLoss ρ (lamGridPt lamMin lamMax N k))
            F_eps γ) ^ 2) ≤ (systemAlpha (scaledLoss ρ lamStar) F_eps γ) ^ 2 :=
      Finset.inf'_le _ (Finset.mem_univ kStar)
    have hdiff_star : (systemAlpha (scaledLoss ρ lamStar) F_eps γ) ^ 2 - αSqOpt ≤ δ / 2 := by
      have h1 := (le_abs_self _).trans (hL_lip lamStar hlamStar_mem lamOpt hlamOpt_mem)
      have habs : |lamStar - lamOpt| = lamOpt - lamStar := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlamStar_le_opt)]
      have hsub_le : lamOpt - lamStar ≤ c * lamMax :=
        hdist_opt.trans (mul_le_mul_of_nonneg_right (by linarith [hN_pow]) (by linarith))
      have h2 : |lamStar - lamOpt| ≤ (δ / (2 * L)) ^ 2 := by
        rw [habs]
        refine hsub_le.trans_eq ?_
        dsimp [c]
        have hlamMax_pos : 0 < lamMax := by linarith
        field_simp [hL_pos.ne', hlamMax_pos.ne']
        ring
      have hsqrt_le : |lamStar - lamOpt| ^ (1 / 2 : ℝ) ≤ δ / (2 * L) := by
        rw [← Real.sqrt_eq_rpow]
        have hs := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at hs
      calc (systemAlpha (scaledLoss ρ lamStar) F_eps γ) ^ 2 - αSqOpt
          ≤ L * |lamStar - lamOpt| ^ (1 / 2 : ℝ) := h1
        _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left hsqrt_le hL_pos.le
        _ = δ / 2 := by field_simp [hL_pos.ne']
    linarith
  have hgrid_nonneg : ∀ k : Fin (N + 1),
      αSqOpt ≤ (systemAlpha (scaledLoss ρ (lamGridPt lamMin lamMax N k)) F_eps γ) ^ 2 := fun k ↦
    hlamOpt_min (mem_logGrid_subset_Icc hmin hlt.le N (lamGridPt_mem_logGrid lamMin lamMax N k))
  have hinf_ge : αSqOpt ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (N + 1) ↦ (systemAlpha (scaledLoss ρ (lamGridPt lamMin lamMax N k))
        F_eps γ) ^ 2) :=
    (Finset.le_inf'_iff _ _).mpr fun k _ ↦ hgrid_nonneg k
  let L_vec : Fin (N + 1) → ℝ := fun k ↦
    (systemAlpha (scaledLoss ρ (lamGridPt lamMin lamMax N k)) F_eps γ) ^ 2
  let R_grid := fun n (k : Fin (N + 1))
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    outOfSampleRisk (Sigma n) (βStar n)
      (βHat (lamGridPt lamMin lamMax N k) n (q.1, linearModelY q.1 (βStar n) q.2))
  let Rhat_grid := fun n (k : Fin (N + 1))
      (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    estOutOfSampleRisk (scaledLoss ρ (lamGridPt lamMin lamMax N k))
      (βHat (lamGridPt lamMin lamMax N k) n) q.1 (linearModelY q.1 (βStar n) q.2)
  let kHat : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → Fin (N + 1) :=
    fun n q ↦ Classical.choose (exists_lamGridPt_eq
      (hmem_grid N hN1 n q.1 (linearModelY q.1 (βStar n) q.2)))
  have hkHat_eq : ∀ n q, lamGridPt lamMin lamMax N (kHat n q) =
      lamHat N n (q.1, linearModelY q.1 (βStar n) q.2) := fun n q ↦
    Classical.choose_spec (exists_lamGridPt_eq
      (hmem_grid N hN1 n q.1 (linearModelY q.1 (βStar n) q.2)))
  have hopt_k : ∀ n q k, Rhat_grid n (kHat n q) q ≤ Rhat_grid n k q := fun n q k ↦ by
    dsimp only [Rhat_grid]
    rw [hkHat_eq n q]
    exact hopt_lam N hN1 n q.1 (linearModelY q.1 (βStar n) q.2)
      (lamGridPt lamMin lamMax N k) (lamGridPt_mem_logGrid lamMin lamMax N k)
  obtain ⟨_, _, hprop⟩ := prop_scaled_control hγ0 hγ1 hp hSigma βStar hρ hnoise hmeas hopt
  have hcons_Rhat : ∀ k : Fin (N + 1),
      TendstoInProbability P (fun n q ↦ Rhat_grid n k q) (fun _ ↦ L_vec k) := fun k ↦ by
    have hk_pos : 0 < lamGridPt lamMin lamMax N k :=
      lt_of_lt_of_le hmin (mem_logGrid_subset_Icc hmin hlt.le N
        (lamGridPt_mem_logGrid lamMin lamMax N k)).1
    exact (hprop hk_pos).2.2.2
  have hcons_diff : ∀ k : Fin (N + 1),
      TendstoInProbability P (fun n q ↦ R_grid n k q - Rhat_grid n k q) (fun _ ↦ 0) := fun k ↦ by
    have hk_pos : 0 < lamGridPt lamMin lamMax N k :=
      lt_of_lt_of_le hmin (mem_logGrid_subset_Icc hmin hlt.le N
        (lamGridPt_mem_logGrid lamMin lamMax N k)).1
    exact th_ofs hγ0 hγ1 hp hSigma βStar (hρ.scaledLoss hk_pos) hnoise
      (hmeas hk_pos) (hopt hk_pos)
  have hcons_R : ∀ k : Fin (N + 1),
      TendstoInProbability P (fun n q ↦ R_grid n k q) (fun _ ↦ L_vec k) := fun k ↦ by
    have hk_pos : 0 < lamGridPt lamMin lamMax N k :=
      lt_of_lt_of_le hmin (mem_logGrid_subset_Icc hmin hlt.le N
        (lamGridPt_mem_logGrid lamMin lamMax N k)).1
    exact (hprop hk_pos).2.2.1
  have ht_alpha_grid := tendstoInProbability_argmin_sub_inf_det'
    (P := P) L_vec Rhat_grid kHat hopt_k hcons_Rhat
  have ht_R_grid := tendstoInProbability_argmin_sub_inf'
    (P := P) R_grid Rhat_grid kHat hopt_k hcons_diff
  refine ⟨N, hN1, ?_, ?_⟩
  · have hprob3 := (tendstoInProbability_def _ _ _).mp ht_alpha_grid (δ / 3) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprob3
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq, sub_zero] at hq ⊢
    have hlam_eq := hkHat_eq n q
    have hge0 : αSqOpt ≤ L_vec (kHat n q) := hgrid_nonneg (kHat n q)
    have hge_inf : Finset.univ.inf' Finset.univ_nonempty L_vec ≤ L_vec (kHat n q) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    have hgt : δ ≤ L_vec (kHat n q) - αSqOpt := by
      rwa [← hlam_eq, abs_of_nonneg (sub_nonneg.mpr hge0)] at hq
    have h1 : δ / 2 ≤ L_vec (kHat n q) - Finset.univ.inf' Finset.univ_nonempty L_vec := by
      linarith [hgrid_gap]
    rw [abs_of_nonneg (sub_nonneg.mpr hge_inf)]
    linarith
  · have ht_term1 := (tendstoInProbability_def _ _ _).mp ht_R_grid (δ / 4) (by positivity)
    let η : ℝ := δ / (6 * ((N : ℝ) + 1))
    have hη : 0 < η := by positivity
    have hsum_tend : Tendsto (fun n : ℕ ↦
        ∑ k : Fin (N + 1), (P n).real {q | η < |R_grid n k q - L_vec k|}) atTop (𝓝 0) := by
      have hpt : ∀ k : Fin (N + 1),
          Tendsto (fun n : ℕ ↦ (P n).real {q | η < |R_grid n k q - L_vec k|}) atTop (𝓝 0) :=
        fun k ↦ (tendstoInProbability_def _ _ _).mp (hcons_R k) η hη
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun k _ ↦ hpt k
    have htot := by simpa only [add_zero] using ht_term1.add hsum_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsub : {q | δ ≤ |R (lamHat N n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSqOpt|} ⊆
        {q | δ / 4 < |(R_grid n (kHat n q) q -
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q)) - 0|} ∪
        ⋃ k : Fin (N + 1), {q | η < |R_grid n k q - L_vec k|} := fun q hq ↦ by
      by_contra hnot
      rw [mem_union, mem_iUnion, not_or, not_exists] at hnot
      have h1 : |R_grid n (kHat n q) q -
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q)| ≤ δ / 4 := by
        simpa [sub_zero, not_lt] using hnot.1
      have h2_each : ∀ k : Fin (N + 1), |R_grid n k q - L_vec k| ≤ η := fun k ↦ by
        simpa [not_lt] using hnot.2 k
      have h2_inf : |Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q) -
          Finset.univ.inf' Finset.univ_nonempty L_vec| ≤ δ / 6 := by
        refine (abs_inf'_sub_inf'_le_sum Finset.univ Finset.univ_nonempty
          (fun k ↦ R_grid n k q) L_vec).trans ?_
        have hsum_le : ∑ k : Fin (N + 1), |R_grid n k q - L_vec k| ≤
            ∑ _ : Fin (N + 1), η := Finset.sum_le_sum fun k _ ↦ h2_each k
        refine hsum_le.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        dsimp [η]; field_simp
      have h3 : |Finset.univ.inf' Finset.univ_nonempty L_vec - αSqOpt| ≤ δ / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hinf_ge)]
        exact hgrid_gap
      have hR_eq : R (lamHat N n (q.1, linearModelY q.1 (βStar n) q.2)) n q =
          R_grid n (kHat n q) q := by
        dsimp only [R, R_grid]; rw [hkHat_eq n q]
      have htri : |R_grid n (kHat n q) q - αSqOpt| ≤
          |R_grid n (kHat n q) q -
            Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q)| +
          |Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q) -
            Finset.univ.inf' Finset.univ_nonempty L_vec| +
          |Finset.univ.inf' Finset.univ_nonempty L_vec - αSqOpt| := by
        have hid : R_grid n (kHat n q) q - αSqOpt =
            (R_grid n (kHat n q) q -
              Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q)) +
            (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R_grid n k q) -
              Finset.univ.inf' Finset.univ_nonempty L_vec) +
            (Finset.univ.inf' Finset.univ_nonempty L_vec - αSqOpt) := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [mem_ofPred_eq, hR_eq] at hq
      linarith
    have hunion_le : (P n).real (⋃ k : Fin (N + 1), {q | η < |R_grid n k q - L_vec k|}) ≤
        ∑ k : Fin (N + 1), (P n).real {q | η < |R_grid n k q - L_vec k|} := by
      have h_enn := measure_iUnion_le (μ := P n)
        (fun k : Fin (N + 1) ↦ {q | η < |R_grid n k q - L_vec k|})
      have hfin : ∑ k : Fin (N + 1), P n {q | η < |R_grid n k q - L_vec k|} ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top (P n) _
      calc (P n).real (⋃ k : Fin (N + 1), {q | η < |R_grid n k q - L_vec k|})
          ≤ (∑ k : Fin (N + 1), P n {q | η < |R_grid n k q - L_vec k|}).toReal :=
            ENNReal.toReal_mono hfin (by simpa only [tsum_fintype] using h_enn)
        _ = ∑ k : Fin (N + 1), (P n).real {q | η < |R_grid n k q - L_vec k|} :=
            ENNReal.toReal_sum fun k _ ↦ measure_ne_top (P n) _
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hunion_le))

/-- **Lemma (`\label{lm:tuning_delta}`, `main.tex:2094-2143`)**: for any interval
`[lamMin, lamMax] ⊂ (0, ∞)` and any `δ > 0`, there exists a finite grid size `N_δ ≥ 1` such
that `ℙ(|α²(λ̂_{N_δ}) - α²(λ_opt)| < δ) → 1` and `ℙ(|R(λ̂_{N_δ}) - α²(λ_opt)| < δ) → 1`. -/
theorem lm_tuning_delta
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax)
    (βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)))
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y)))
    (lamHat : ∀ _N n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hmem_grid : ∀ N ≥ 1, ∀ n X y, lamHat N n (X, y) ∈ logGrid lamMin lamMax N)
    (hopt_lam : ∀ N ≥ 1, ∀ n X y, ∀ lam ∈ logGrid lamMin lamMax N,
      estOutOfSampleRisk (scaledLoss ρ (lamHat N n (X, y))) (βHat (lamHat N n (X, y)) n) X y ≤
        estOutOfSampleRisk (scaledLoss ρ lam) (βHat lam n) X y)
    {lamOpt : ℝ} (hlamOpt_mem : lamOpt ∈ Icc lamMin lamMax)
    (hlamOpt_min : IsMinOn (fun lam : ℝ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
      (Icc lamMin lamMax) lamOpt)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat lam n (q.1, linearModelY q.1 (βStar n) q.2))
    let αSqOpt := (systemAlpha (scaledLoss ρ lamOpt) F_eps γ) ^ 2
    ∃ N_δ : ℕ, 1 ≤ N_δ ∧
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | |(systemAlpha (scaledLoss ρ
          (lamHat N_δ n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - αSqOpt| < δ})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (P n).real
        {q | |R (lamHat N_δ n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSqOpt| < δ})
        atTop (𝓝 1) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨N_δ, hN1, ht1, ht2⟩ := lm_tuning_delta_tail hγ0 hγ1 hp hSigma βStar hρ htun
    hnoise hmin hlt βHat hmeas hopt lamHat hmem_grid hopt_lam hlamOpt_mem hlamOpt_min hδ
  exact ⟨N_δ, hN1, tendsto_measureReal_lt_one_of_tail ht1,
    tendsto_measureReal_lt_one_of_tail ht2⟩

/-- **Theorem 3 (`\label{th:lambda_tuning}`, `main.tex:858-868, 2145-2170`)**:
under `AsLoss ρ`, `AsTuning ρ`, `AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and
`p n / n → γ ∈ (0, 1)`, for any compact interval `[lamMin, lamMax] ⊂ (0, ∞)` there exists a
sequence of grid sizes `N_n ≥ 1` such that
`R(λ̂_{N_n}) = α²(λ̂_{N_n}) + o_P(1) = α²(λ_opt) + o_P(1)` for every oracle minimizer
`λ_opt ∈ argmin_{λ ∈ [lamMin, lamMax]} α²(λ)`. -/
theorem th_lambda_tuning
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (htun : AsTuning ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax)
    (βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)))
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y)))
    (lamHat : ∀ _N n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hmem_grid : ∀ N ≥ 1, ∀ n X y, lamHat N n (X, y) ∈ logGrid lamMin lamMax N)
    (hopt_lam : ∀ N ≥ 1, ∀ n X y, ∀ lam ∈ logGrid lamMin lamMax N,
      estOutOfSampleRisk (scaledLoss ρ (lamHat N n (X, y))) (βHat (lamHat N n (X, y)) n) X y ≤
        estOutOfSampleRisk (scaledLoss ρ lam) (βHat lam n) X y) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat lam n (q.1, linearModelY q.1 (βStar n) q.2))
    ∃ N_seq : ℕ → ℕ, (∀ n : ℕ, 0 < N_seq n) ∧
      ∀ {lamOpt : ℝ}, lamOpt ∈ Icc lamMin lamMax →
        IsMinOn (fun lam : ℝ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
          (Icc lamMin lamMax) lamOpt →
        TendstoInProbability P
          (fun n q ↦ (systemAlpha (scaledLoss ρ
            (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2)
          (fun _ ↦ (systemAlpha (scaledLoss ρ lamOpt) F_eps γ) ^ 2) ∧
        TendstoInProbability P
          (fun n q ↦ R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q)
          (fun _ ↦ (systemAlpha (scaledLoss ρ lamOpt) F_eps γ) ^ 2) ∧
        TendstoInProbability P
          (fun n q ↦ R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
            (systemAlpha (scaledLoss ρ
              (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2)
          (fun _ ↦ 0) := by
  intro P R
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ :=
    exists_isMinOn_systemAlphaSq_Icc hγ0 hγ1 hρ htun hnoise hmin hlt.le
  let αSq₀ := (systemAlpha (scaledLoss ρ lam₀) F_eps γ) ^ 2
  have hex_k : ∀ k : ℕ, ∃ N_k : ℕ, 1 ≤ N_k ∧
      ∃ n_k : ℕ, ∀ n ≥ n_k,
        (P n).real {q | (1 : ℝ) / ((k : ℝ) + 1) ≤ |(systemAlpha (scaledLoss ρ
          (lamHat N_k n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - αSq₀|} +
        (P n).real {q | (1 : ℝ) / ((k : ℝ) + 1) ≤
          |R (lamHat N_k n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSq₀|} ≤
          (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N_k, hNk1, ht1, ht2⟩ := lm_tuning_delta_tail hγ0 hγ1 hp hSigma βStar hρ htun
      hnoise hmin hlt βHat hmeas hopt lamHat hmem_grid hopt_lam hlam₀_mem hlam₀_min hk_pos
    have hsum : Tendsto (fun n : ℕ ↦
        (P n).real {q | (1 : ℝ) / ((k : ℝ) + 1) ≤ |(systemAlpha (scaledLoss ρ
          (lamHat N_k n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - αSq₀|} +
        (P n).real {q | (1 : ℝ) / ((k : ℝ) + 1) ≤
          |R (lamHat N_k n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSq₀|}) atTop (𝓝 0) := by
      simpa only [add_zero] using ht1.add ht2
    obtain ⟨n_k, hn_k⟩ := eventually_atTop.mp (hsum.eventually (Iic_mem_nhds hk_pos))
    exact ⟨N_k, hNk1, n_k, hn_k⟩
  choose N_fn hN_fn n₀ hn₀ using hex_k
  let m : ℕ → ℕ := Nat.rec (n₀ 0) fun k prev ↦ max (prev + 1) (n₀ (k + 1))
  have hm_succ : ∀ k : ℕ, m k < m (k + 1) := fun k ↦ by
    change m k < max (m k + 1) (n₀ (k + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self (m k)) (le_max_left _ _)
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ hm_succ
  have hn₀_le_m : ∀ k : ℕ, n₀ k ≤ m k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let φ_step : ℕ → ℕ := fun (n : ℕ) ↦
    (Finset.range (n + 1)).sup (fun (k : ℕ) ↦ @ite ℕ (m k ≤ n) (Nat.decLe (m k) n) k 0)
  have hm_φ_le : ∀ n ≥ m 0, m (φ_step n) ≤ n := fun n hn0 ↦ by
    suffices h : ∀ s : Finset ℕ, m (s.sup (fun k ↦ if m k ≤ n then k else 0)) ≤ n from
      h (Finset.range (n + 1))
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty, Nat.bot_eq_zero] using hn0
    | @insert a s has ih =>
      rw [Finset.sup_insert, hm_strict.monotone.map_sup]
      refine sup_le ?_ ih
      split_ifs with hma
      · exact hma
      · exact hn0
  have hK_le_φ : ∀ K n : ℕ, m K ≤ n → K ≤ φ_step n := fun K n hKn ↦ by
    have hKm : K ≤ m K := hm_strict.id_le K
    have hK_range : K ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (lt_of_le_of_lt (hKm.trans hKn) (Nat.lt_succ_self n))
    have hle := Finset.le_sup (f := fun k ↦ if m k ≤ n then k else 0) hK_range
    simpa only [hKn, ↓reduceIte] using hle
  let N_seq : ℕ → ℕ := fun n ↦ N_fn (φ_step n)
  refine ⟨N_seq, fun n ↦ hN_fn (φ_step n), fun {lamOpt} hopt_mem hopt_min ↦ ?_⟩
  have hα_eq : (systemAlpha (scaledLoss ρ lamOpt) F_eps γ) ^ 2 = αSq₀ :=
    le_antisymm (hopt_min hlam₀_mem) (hlam₀_min hopt_mem)
  have hT1 : TendstoInProbability P
      (fun n q ↦ (systemAlpha (scaledLoss ρ
        (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2)
      (fun _ ↦ αSq₀) := by
    rw [tendstoInProbability_def]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hε hη)
    have hK_inv_lt : (1 : ℝ) / ((K : ℝ) + 1) < min ε η := by simpa using hK
    refine ⟨max (m 0) (m K), fun n hn ↦ ?_⟩
    have hn0 : m 0 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : m K ≤ n := le_trans (le_max_right _ _) hn
    have hKφ : K ≤ φ_step n := hK_le_φ K n hnK
    have hmφ : n₀ (φ_step n) ≤ n := (hn₀_le_m (φ_step n)).trans (hm_φ_le n hn0)
    have hinv_le : (1 : ℝ) / ((φ_step n : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) := by
      gcongr
    have hinv_lt_ε : (1 : ℝ) / ((φ_step n : ℝ) + 1) < ε :=
      hinv_le.trans_lt (hK_inv_lt.trans_le (min_le_left _ _))
    have hsub : {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
          ε < |(systemAlpha (scaledLoss ρ
            (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 -
            αSq₀|} ⊆
        {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
          (1 : ℝ) / ((φ_step n : ℝ) + 1) ≤ |(systemAlpha (scaledLoss ρ
            (lamHat (N_fn (φ_step n)) n (q.1, linearModelY q.1 (βStar n) q.2)))
            F_eps γ) ^ 2 - αSq₀|} := fun q hq ↦ by
      simp only [mem_ofPred_eq] at hq ⊢
      exact hinv_lt_ε.le.trans hq.le
    have hbd := (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((le_add_of_nonneg_right measureReal_nonneg).trans (hn₀ (φ_step n) n hmφ))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hbd.trans_lt (hinv_le.trans_lt (hK_inv_lt.trans_le (min_le_right _ _)))
  have hT2 : TendstoInProbability P
      (fun n q ↦ R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q)
      (fun _ ↦ αSq₀) := by
    rw [tendstoInProbability_def]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hε hη)
    have hK_inv_lt : (1 : ℝ) / ((K : ℝ) + 1) < min ε η := by simpa using hK
    refine ⟨max (m 0) (m K), fun n hn ↦ ?_⟩
    have hn0 : m 0 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : m K ≤ n := le_trans (le_max_right _ _) hn
    have hKφ : K ≤ φ_step n := hK_le_φ K n hnK
    have hmφ : n₀ (φ_step n) ≤ n := (hn₀_le_m (φ_step n)).trans (hm_φ_le n hn0)
    have hinv_le : (1 : ℝ) / ((φ_step n : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) := by
      gcongr
    have hinv_lt_ε : (1 : ℝ) / ((φ_step n : ℝ) + 1) < ε :=
      hinv_le.trans_lt (hK_inv_lt.trans_le (min_le_left _ _))
    have hsub : {q | ε < |R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
          αSq₀|} ⊆
        {q | (1 : ℝ) / ((φ_step n : ℝ) + 1) ≤
          |R (lamHat (N_fn (φ_step n)) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
            αSq₀|} := fun q hq ↦ by
      simp only [mem_ofPred_eq] at hq ⊢
      exact hinv_lt_ε.le.trans hq.le
    have hbd := (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((le_add_of_nonneg_left measureReal_nonneg).trans (hn₀ (φ_step n) n hmφ))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hbd.trans_lt (hinv_le.trans_lt (hK_inv_lt.trans_le (min_le_right _ _)))
  have hT3 : TendstoInProbability P
      (fun n q ↦ R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
        (systemAlpha (scaledLoss ρ
          (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2)
      (fun _ ↦ 0) := by
    rw [tendstoInProbability_def]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have ht1 := (tendstoInProbability_def _ _ _).mp hT1 (ε / 2) hε2
    have ht2 := (tendstoInProbability_def _ _ _).mp hT2 (ε / 2) hε2
    have hsum := by simpa only [add_zero] using ht2.add ht1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsub : {q | ε < |R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
          (systemAlpha (scaledLoss ρ
            (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - 0|} ⊆
        {q | ε / 2 < |R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
          αSq₀|} ∪
        {q | ε / 2 < |(systemAlpha (scaledLoss ρ
          (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 - αSq₀|} := by
      intro q hq
      simp only [mem_ofPred_eq, sub_zero, mem_union] at hq ⊢
      by_contra hnot
      rw [not_or, not_lt, not_lt] at hnot
      have htri : |R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q -
            (systemAlpha (scaledLoss ρ
              (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2| ≤
          |R (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2)) n q - αSq₀| +
          |(systemAlpha (scaledLoss ρ
            (lamHat (N_seq n) n (q.1, linearModelY q.1 (βStar n) q.2))) F_eps γ) ^ 2 -
              αSq₀| := by
        exact (abs_sub_le _ αSq₀ _).trans_eq (by rw [abs_sub_comm αSq₀ _])
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [hα_eq]
  exact ⟨hT1, hT2, hT3⟩

end AdaptiveTuningMain

/-! ### 4. Scaled Huber Proximal Formula and Nonlinear System (`rm:how_to_solve_system`) -/

section HuberRemark

/-- For `0 ≤ lam`, `scaledLoss (scalarHuberLoss 1) lam` coincides everywhere with
`scalarHuberLoss lam` (via `ProbabilityTheory.scalarHuberLoss_mul`). -/
theorem scaledLoss_huberLoss_eq_huberLoss {lam : ℝ} (hlam : 0 < lam) :
    scaledLoss (scalarHuberLoss 1) lam = scalarHuberLoss lam := by
  funext x
  rw [scaledLoss_def]
  have h := scalarHuberLoss_mul hlam.le 1 (x / lam)
  rw [mul_one, mul_div_cancel₀ x hlam.ne'] at h
  exact h.symm

/-- Closed-form proximal residual for the scaled Huber loss (`main.tex:1277`):
`x - scalarProx (κ * ρ_λ)(x) = κ λ max (-1) (min 1 (x / (λ (1 + κ))))`. -/
theorem huberScaled_prox_residual {lam κ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (x : ℝ) :
    x - scalarProx (fun u ↦ κ * scaledLoss (scalarHuberLoss 1) lam u) x =
      κ * lam * max (-1) (min 1 (x / (lam * (1 + κ)))) := by
  rw [scaledLoss_huberLoss_eq_huberLoss hlam]
  exact sub_scalarProx_mul_scalarHuberLoss hlam hκ x

/-- **Remark (`\label{rm:how_to_solve_system}`, `main.tex:1266-1287`)**:
for `0 < lam`, the nonlinear system
`IsMEstimatorSystemSol (scaledLoss (scalarHuberLoss 1) lam) F_eps γ α κ`
is equivalent to `0 < α ∧ 0 < κ` together with the two scalar equations written in terms of the
clipping function `ζ(u) = max (-1) (min 1 u)`. -/
theorem rm_how_to_solve_system {F_eps : Measure ℝ} {γ lam α κ : ℝ} (hlam : 0 < lam) :
    IsMEstimatorSystemSol (scaledLoss (scalarHuberLoss 1) lam) F_eps γ α κ ↔
      0 < α ∧ 0 < κ ∧
        α ^ 2 * γ - κ ^ 2 * lam ^ 2 * ∫ p : ℝ × ℝ,
          (max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ))))) ^ 2
            ∂((gaussianReal 0 1).prod F_eps) = 0 ∧
        α * γ - κ * lam * ∫ p : ℝ × ℝ,
          max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ)))) * p.1
            ∂((gaussianReal 0 1).prod F_eps) = 0 := by
  rw [isMEstimatorSystemSol_iff]
  constructor
  · rintro ⟨hα, hκ, h1, h2⟩
    refine ⟨hα, hκ, ?_, ?_⟩
    · have hid1 : (fun p : ℝ × ℝ ↦ ((α * p.1 + p.2) -
            scalarProx (fun u ↦ κ * scaledLoss (scalarHuberLoss 1) lam u)
              (α * p.1 + p.2)) ^ 2) =
          fun p : ℝ × ℝ ↦ (κ ^ 2 * lam ^ 2) *
            (max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ))))) ^ 2 := by
        funext p
        rw [huberScaled_prox_residual hlam hκ]
        ring
      rw [hid1, integral_const_mul] at h1
      linarith
    · have hid2 : (fun p : ℝ × ℝ ↦ ((α * p.1 + p.2) -
            scalarProx (fun u ↦ κ * scaledLoss (scalarHuberLoss 1) lam u)
              (α * p.1 + p.2)) * p.1) =
          fun p : ℝ × ℝ ↦ (κ * lam) *
            (max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ)))) * p.1) := by
        funext p
        rw [huberScaled_prox_residual hlam hκ]
        ring
      rw [hid2, integral_const_mul] at h2
      linarith
  · rintro ⟨hα, hκ, h1, h2⟩
    refine ⟨hα, hκ, ?_, ?_⟩
    · have hid1 : (fun p : ℝ × ℝ ↦ ((α * p.1 + p.2) -
            scalarProx (fun u ↦ κ * scaledLoss (scalarHuberLoss 1) lam u)
              (α * p.1 + p.2)) ^ 2) =
          fun p : ℝ × ℝ ↦ (κ ^ 2 * lam ^ 2) *
            (max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ))))) ^ 2 := by
        funext p
        rw [huberScaled_prox_residual hlam hκ]
        ring
      rw [hid1, integral_const_mul]
      linarith
    · have hid2 : (fun p : ℝ × ℝ ↦ ((α * p.1 + p.2) -
            scalarProx (fun u ↦ κ * scaledLoss (scalarHuberLoss 1) lam u)
              (α * p.1 + p.2)) * p.1) =
          fun p : ℝ × ℝ ↦ (κ * lam) *
            (max (-1) (min 1 ((α * p.1 + p.2) / (lam * (1 + κ)))) * p.1) := by
        funext p
        rw [huberScaled_prox_residual hlam hκ]
        ring
      rw [hid2, integral_const_mul]
      linarith

end HuberRemark

end Papers.arxiv_2312_13257

end
