module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2109_11414.ConcentrationBounds
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-Source Blind Super-Resolution Recovery and Non-Vacuity (`arXiv:2109.11414v3`)

This module completes the end-to-end formalization of `arXiv:2109.11414v3` on the point-source
signal model `groundTruthSignal`, the constrained least-squares recovery objective, the canonical
`ProbabilityTheory.IsIIDSample` statistical interface, lower-tail probability bounds matching the
`"with probability at least 1 - c₁ n^{-c₂}"` formulations, and a concrete non-degenerate multi-spike
blind super-resolution witness satisfying every theorem hypothesis simultaneously:

1. **Exact rank of lifted point-source signals**: `rank_hankelLift_groundTruthSignal_eq` proves
   `rank(ℋ(X^♮)) = r` whenever the left and right Fourier steering matrices `E_L` and `E_R` have
   full column rank `r`, amplitudes `d_k` are nonzero, and point-spread orientations `h_k` have
   unit norm `‖h_k‖ = 1`.
2. **Constrained least-squares recovery objective and Euclidean gradient**: `recoveryObjective`,
   `isMinOn_recoveryObjective_of_rank_eq`, and `recoveryObjective_add_real_smul` formalize the
   rank-constrained least-squares problem and identify `𝒜^*(𝒜(X) - y)` as its Frobenius gradient.
3. **Canonical i.i.d. sensing bridge and lower-tail probability forms**:
   `isIsotropicBoundedSensing_of_isIIDSample`, `local_rip_prob_ge`, `spectral_init_prob_ge`,
   `vhlFiht_stochastic_convergence_prob_ge`, and `vhlFiht_pointSource_convergence`.
4. **Joint non-vacuity witness**: `exists_pointSource_vhlFiht_instance` constructs an explicit
   two-source (`r = 2`), two-dimensional subspace (`s = 2`) blind super-resolution system with
   i.i.d. Rademacher sensing vectors on an infinite-product probability space for which every
   hypothesis of `vhlFiht_pointSource_convergence` holds jointly with strictly positive success
   probability `0 < 1 - 12 * (n : ℝ) ^ (-2 : ℝ)`.

## Main declarations

- `Papers.arxiv_2109_11414.rank_hankelLift_groundTruthSignal_eq`
- `Papers.arxiv_2109_11414.recoveryObjective`,
  `Papers.arxiv_2109_11414.isMinOn_recoveryObjective_of_rank_eq`,
  `Papers.arxiv_2109_11414.recoveryObjective_add_real_smul`
- `Papers.arxiv_2109_11414.isIsotropicBoundedSensing_of_isIIDSample`
- `Papers.arxiv_2109_11414.local_rip_prob_ge`,
  `Papers.arxiv_2109_11414.spectral_init_prob_ge`,
  `Papers.arxiv_2109_11414.vhlFiht_stochastic_convergence_prob_ge`,
  `Papers.arxiv_2109_11414.vhlFiht_pointSource_convergence`
- `Papers.arxiv_2109_11414.exists_pointSource_vhlFiht_instance`

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 1, Eqs. (1.5)–(1.6): `rank_hankelLift_groundTruthSignal_eq`, `recoveryObjective`,
    `isMinOn_recoveryObjective_of_rank_eq`.
  - Section 2, Algorithm 1 line 1: `recoveryObjective_add_real_smul`.
  - Section 3, Assumption 3.1 and Theorem 3.1, and Section 5, Lemmas 5.1–5.2:
    `isIsotropicBoundedSensing_of_isIIDSample`, `local_rip_prob_ge`, `spectral_init_prob_ge`,
    `vhlFiht_stochastic_convergence_prob_ge`, `vhlFiht_pointSource_convergence`,
    `exists_pointSource_vhlFiht_instance`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2109_11414/ErrataCounterexamples.lean`
for the lifted initialization error metric `‖Z^0 - Z^♮‖_F`, Frobenius initialization bound, and
contraction threshold `0 < ε ≤ 4 / 37`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_11414

/-! ### 1. Exact Rank of the Vectorized Hankel Lift on Multi-Spike Signals -/

section ExactRank

private lemma injective_mulVecLin_of_rank_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℂ}
    (hA : A.rank = r) : Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  have hran : Module.finrank ℂ (LinearMap.range A.mulVecLin) = r := hA
  omega

private lemma surjective_transpose_mulVecLin_of_rank_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℂ}
    (hA : A.rank = r) : Function.Surjective Aᵀ.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun ℂ]
  exact (Matrix.rank_transpose A).trans hA

/-- Exact rank `rank(ℋ(X^♮)) = r` of the lifted `r`-source `groundTruthSignal` when the left and
right Fourier steering matrices `E_L` and `E_R` have full column rank `r`, all amplitudes `d k`
are nonzero, and all orientation vectors `h k` have unit norm `‖h k‖ = 1`. -/
theorem rank_hankelLift_groundTruthSignal_eq (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s)) (τ : Fin r → ℝ)
    (hd : ∀ k : Fin r, d k ≠ 0) (hh : ∀ k : Fin r, ‖h k‖ = 1)
    (hEL : Matrix.rank (fun (j : Fin n₁) (k : Fin r) ↦ steeringVec n₁ (τ k) j) = r)
    (hER : Matrix.rank (fun (q : Fin n₂) (k : Fin r) ↦ steeringVec n₂ (τ k) q) = r) :
    (hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ)).rank = r := by
  let EL : Matrix (Fin n₁) (Fin r) ℂ := fun j k ↦ steeringVec n₁ (τ k) j
  let H : Matrix (Fin s) (Fin r) ℂ := fun ℓ k ↦ (h k).ofLp ℓ
  let ER : Matrix (Fin n₂) (Fin r) ℂ := fun q k ↦ steeringVec n₂ (τ k) q
  have hEL_inj : Function.Injective EL.mulVecLin := injective_mulVecLin_of_rank_eq hEL
  have hKR_inj : Function.Injective (khatriRao EL H).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hHc : ∀ (ℓ : Fin s) (k : Fin r), H ℓ k * c k = 0 := by
      intro ℓ
      have hmul : EL.mulVecLin (fun k ↦ H ℓ k * c k) = 0 := by
        ext j
        calc (EL *ᵥ (fun k ↦ H ℓ k * c k)) j
            = ∑ k : Fin r, (EL j k * H ℓ k) * c k := by
              simp [Matrix.mulVec, dotProduct, mul_assoc]
          _ = ∑ k : Fin r, khatriRao EL H (hankelRowEquiv s n₁ (j, ℓ)) k * c k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [khatriRao_hankelRowEquiv]
          _ = ((khatriRao EL H) *ᵥ c) (hankelRowEquiv s n₁ (j, ℓ)) := rfl
          _ = 0 := by rw [hc]; rfl
      have hzero : (fun k ↦ H ℓ k * c k) = 0 := hEL_inj (hmul.trans (map_zero EL.mulVecLin).symm)
      exact fun k ↦ congrFun hzero k
    ext k
    have hhk_ne : h k ≠ 0 := by
      intro h0
      have hn1 := hh k
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have hlex : ∃ ℓ : Fin s, H ℓ k ≠ 0 := by
      by_contra! hall
      apply hhk_ne
      ext ℓ
      exact hall ℓ
    rcases hlex with ⟨ℓ, hℓ⟩
    exact (mul_eq_zero.mp (hHc ℓ k)).resolve_left hℓ
  have hD_inj : Function.Injective (Matrix.diagonal d).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    ext k
    have hk := congrFun hc k
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hd k)
  have hM_inj : Function.Injective (khatriRao EL H * Matrix.diagonal d).mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact hKR_inj.comp hD_inj
  have hER_surj : Function.Surjective ERᵀ.mulVecLin := surjective_transpose_mulVecLin_of_rank_eq hER
  rw [hankelLift_groundTruthSignal_eq]
  change (khatriRao EL H * Matrix.diagonal d * ERᵀ).rank = r
  calc (khatriRao EL H * Matrix.diagonal d * ERᵀ).rank
      = Module.finrank ℂ (LinearMap.range
          ((khatriRao EL H * Matrix.diagonal d).mulVecLin.comp ERᵀ.mulVecLin)) := by
        rw [← Matrix.mulVecLin_mul]; rfl
    _ = Module.finrank ℂ (LinearMap.range (khatriRao EL H * Matrix.diagonal d).mulVecLin) := by
        rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hER_surj)]
    _ = Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_of_inj hM_inj
    _ = r := Module.finrank_fin_fun ℂ

end ExactRank

/-! ### 2. Constrained Least-Squares Objective and Euclidean Gradient Step -/

section RecoveryObjective

/-- Least-squares data-fidelity objective `f(X) = (1 / 2) * ‖y - 𝒜(X)‖₂²` of the rank-constrained
vectorized Hankel recovery problem. -/
@[nolint defsWithUnderscore]
def recoveryObjective {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) (X : Matrix (Fin s) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - sensingOp B X‖ ^ 2

/-- Definitional expansion of `recoveryObjective`. -/
theorem recoveryObjective_def {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) (X : Matrix (Fin s) (Fin n) ℂ) :
    recoveryObjective B y X = (1 / 2 : ℝ) * ‖y - sensingOp B X‖ ^ 2 := by rfl

/-- Nonnegativity of `recoveryObjective`. -/
theorem recoveryObjective_nonneg {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) (X : Matrix (Fin s) (Fin n) ℂ) :
    0 ≤ recoveryObjective B y X := by
  rw [recoveryObjective_def]
  positivity

/-- Under noiseless measurements `y = 𝒜(X_true)` of a matrix with `rank(ℋ(X_true)) = r`, `X_true`
lies in the rank-`r` Hankel constraint set and globally minimizes `recoveryObjective B y` on it
with objective value `0`. -/
theorem isMinOn_recoveryObjective_of_rank_eq (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (X_true : Matrix (Fin s) (Fin n) ℂ)
    (hrank : (hankelLift s n n₁ n₂ hn X_true).rank = r) :
    let y := sensingOp B X_true
    X_true ∈ {X : Matrix (Fin s) (Fin n) ℂ | (hankelLift s n n₁ n₂ hn X).rank = r} ∧
      recoveryObjective B y X_true = 0 ∧
      IsMinOn (recoveryObjective B y)
        {X : Matrix (Fin s) (Fin n) ℂ | (hankelLift s n n₁ n₂ hn X).rank = r} X_true := by
  dsimp only
  have hzero : recoveryObjective B (sensingOp B X_true) X_true = 0 := by
    simp [recoveryObjective_def]
  refine ⟨hrank, hzero, fun X _ ↦ ?_⟩
  change recoveryObjective B (sensingOp B X_true) X_true ≤
    recoveryObjective B (sensingOp B X_true) X
  rw [hzero]
  exact recoveryObjective_nonneg B (sensingOp B X_true) X

/-- Exact second-order directional expansion of `recoveryObjective`, identifying
`𝒜^*(𝒜(X) - y)` as the Euclidean/Frobenius gradient used in the pre-lift gradient step
`X̃^t = X^t - 𝒜^*(𝒜(X^t) - y)`. -/
theorem recoveryObjective_add_real_smul {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) (X Δ : Matrix (Fin s) (Fin n) ℂ) (η : ℝ) :
    recoveryObjective B y (X + η • Δ) =
      recoveryObjective B y X +
        η * (((sensingAdjoint B (sensingOp B X - y))ᴴ * Δ).trace).re +
        (η ^ 2 / 2) * ‖sensingOp B Δ‖ ^ 2 := by
  have hlin_add : sensingOp B (X + η • Δ) = sensingOp B X + (η : ℂ) • sensingOp B Δ := by
    have hsmul : η • Δ = (η : ℂ) • Δ := by ext ℓ j; simp [Complex.real_smul]
    rw [hsmul, ← sensingOpLinearMap_apply, map_add, map_smul, sensingOpLinearMap_apply,
      sensingOpLinearMap_apply]
  let res : EuclideanSpace ℂ (Fin n) := sensingOp B X - y
  have hsub1 : y - sensingOp B X = -res := by simp [res]
  have hsub2 : y - sensingOp B (X + η • Δ) = -(res + (η : ℂ) • sensingOp B Δ) := by
    rw [hlin_add]
    dsimp only [res]
    abel
  have hnorm_sq :
      ‖res + (η : ℂ) • sensingOp B Δ‖ ^ 2 =
        ‖res‖ ^ 2 + 2 * η * (⟪res, sensingOp B Δ⟫_ℂ).re + η ^ 2 * ‖sensingOp B Δ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [recoveryObjective_def, recoveryObjective_def, hsub1, hsub2, norm_neg, norm_neg, hnorm_sq,
    inner_sensingOp_left B Δ res]
  dsimp only [res]
  ring

end RecoveryObjective

/-! ### 3. Canonical `IsIIDSample` Bridge and Lower-Tail Probability Bounds -/

section ProbabilityForms

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {p : ℝ} (hp : μ.real (Eᶜ) ≤ p) :
    1 - p ≤ μ.real E := by
  have hunion : (1 : ℝ) ≤ μ.real E + μ.real (Eᶜ) := by
    have h1 : μ.real Set.univ = 1 := probReal_univ
    have h2 : μ.real (E ∪ Eᶜ) ≤ μ.real E + μ.real (Eᶜ) := by
      simp only [measureReal_def]
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ E, measure_ne_top μ Eᶜ⟩)
        (measure_union_le E Eᶜ)).trans_eq
        (ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ))
    rwa [Set.union_compl_self, h1] at h2
  linarith

/-- Bridge from a canonical `ProbabilityTheory.IsIIDSample B ν μ` sequence whose common marginal
law `ν` is isotropic (`∫ v, v vᴴ ∂ν = I_s`) and entrywise bounded (`‖v_ℓ‖² ≤ μ₀` `ν`-a.e.) to
`IsIsotropicBoundedSensing μ s n B μ₀`. -/
theorem isIsotropicBoundedSensing_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s n : ℕ} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    {ν : Measure (EuclideanSpace ℂ (Fin s))} {μ₀ : ℝ}
    (hIID : ProbabilityTheory.IsIIDSample B ν μ)
    (hiso : ∫ v, Matrix.vecMulVec v.ofLp (star v.ofLp) ∂ν = 1)
    (hbdd : ∀ᵐ v ∂ν, ∀ ℓ : Fin s, ‖v.ofLp ℓ‖ ^ 2 ≤ μ₀) :
    IsIsotropicBoundedSensing μ s n B μ₀ := by
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℂ (Fin s) → (Fin s → ℂ)) :=
    continuous_pi fun ℓ ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) ℓ
  have hcont_mat : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
      Matrix.vecMulVec v.ofLp (star v.ofLp)) := by
    refine continuous_pi fun ℓ ↦ continuous_pi fun ℓ' ↦ ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    exact ((continuous_apply ℓ).comp hcont_ofLp).mul
      (continuous_star.comp ((continuous_apply ℓ').comp hcont_ofLp))
  refine ⟨hIID.iIndepFun, fun j ↦ (hIID.measurable j).aemeasurable, hIID.identDistrib, ?_, ?_⟩
  · intro j
    have hmap := hIID.map_eq j
    rw [← hmap, integral_map (hIID.measurable j).aemeasurable hcont_mat.aestronglyMeasurable]
      at hiso
    exact hiso
  · intro j
    let S : Set (EuclideanSpace ℂ (Fin s)) := {v | ∀ ℓ : Fin s, ‖v.ofLp ℓ‖ ^ 2 ≤ μ₀}
    have hS_closed : IsClosed S := by
      have heq : S = ⋂ ℓ : Fin s, {v | ‖v.ofLp ℓ‖ ^ 2 ≤ μ₀} := by
        ext v; simp [S]
      rw [heq]
      exact isClosed_iInter fun ℓ ↦ isClosed_Iic.preimage
        ((continuous_norm.comp ((continuous_apply ℓ).comp hcont_ofLp)).pow 2)
    have hmap := hIID.map_eq j
    change ∀ᵐ ω ∂μ, B j ω ∈ S
    rw [ae_iff]
    change μ (B j ⁻¹' Sᶜ) = 0
    rw [← Measure.map_apply (hIID.measurable j) hS_closed.measurableSet.compl, hmap]
    exact ae_iff.mp hbdd

/-- Lower-tail probability form `1 - 4 * n^{-2} ≤ μ.real {ω | ...}` of the tangent-space local
restricted isometry concentration bound. -/
theorem local_rip_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound : (n : ℝ) ≥ 24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n)) :
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    1 - 4 * (n : ℝ) ^ (-2 : ℝ) ≤
      μ.real {ω | ∀ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
        Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn (fun j ↦ B j ω) Z_true H) ≤
          ε * Matrix.matrixFrobNorm H} := by
  dsimp only
  refine one_sub_le_measureReal_of_compl_le ?_
  have hraw := local_rip_prob_bound hn₁ hn₂ hn hs hr hε_pos hε_le hB hinc hn_bound
  have heq :
      ({ω | ∀ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
        Matrix.matrixFrobNorm
          (tangentSensingDeviation s n n₁ n₂ hn (fun j ↦ B j ω)
            (hankelLift s n n₁ n₂ hn X_true) H) ≤
          ε * Matrix.matrixFrobNorm H}ᶜ) =
      {ω | ∃ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
        ε * Matrix.matrixFrobNorm H <
          Matrix.matrixFrobNorm
            (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true)
              (hankelNormLift s n n₁ n₂ hn
                (hankelNormAdjoint s n n₁ n₂ hn
                  (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true) H)) -
               hankelNormLift s n n₁ n₂ hn
                 (sensingAdjoint (fun j ↦ B j ω)
                   (sensingOp (fun j ↦ B j ω)
                     (hankelNormAdjoint s n n₁ n₂ hn
                       (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true) H))))))} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
      tangentSensingDeviation_def]
  rw [heq]
  exact hraw

/-- Lower-tail probability form `1 - 8 * n^{-2} ≤ μ.real {ω | ...}` of the spectral initialization
concentration bound. -/
theorem spectral_init_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound :
      let Z_true := hankelLift s n n₁ n₂ hn X_true
      let κ := ‖Z_true‖ / Z_true.minPosSingularValue
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    let Z0 : Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ := fun ω ↦
      vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) (sensingOp (fun j ↦ B j ω) X_true) r
    1 - 8 * (n : ℝ) ^ (-2 : ℝ) ≤
      μ.real {ω |
        ‖Z0 ω - Z_true‖ ≤
          Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) ∧
        Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤
          Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))} := by
  dsimp only
  exact one_sub_le_measureReal_of_compl_le
    (spectral_init_prob_bound hn₁ hn₂ hn hs hr hε_pos hε_le hB hinc hn_bound)

/-- Lower-tail probability form `1 - 12 * n^{-2} ≤ μ.real {ω | ...}` of the main stochastic linear
convergence guarantee for VHL-FIHT. -/
theorem vhlFiht_stochastic_convergence_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 37)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound :
      let Z_true := hankelLift s n n₁ n₂ hn X_true
      let κ := ‖Z_true‖ / Z_true.minPosSingularValue
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    1 - 12 * (n : ℝ) ^ (-2 : ℝ) ≤
      μ.real {ω | ∀ t : ℕ,
        let y := sensingOp (fun j ↦ B j ω) X_true
        let Z0 := vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) y r
        Matrix.matrixFrobNorm
            (vhlFihtIterZ s n n₁ n₂ hn (fun j ↦ B j ω) y r t - Z_true) ≤
          (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true) ∧
        Matrix.matrixFrobNorm
            (vhlFihtIterX s n n₁ n₂ hn (fun j ↦ B j ω) y r t - X_true) ≤
          (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true)} := by
  dsimp only
  exact one_sub_le_measureReal_of_compl_le
    (vhlFiht_stochastic_convergence hn₁ hn₂ hn hs hr hε_pos hε_le hB hinc hn_bound)

/-- End-to-end specialization of stochastic linear convergence of VHL-FIHT to the multi-spike
blind super-resolution signal `groundTruthSignal s n r d h τ`. -/
theorem vhlFiht_pointSource_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r)
    (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s)) (τ : Fin r → ℝ)
    {ε μ₀ μ₁ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 37)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn (groundTruthSignal s n r d h τ) μ₁)
    (hn_bound :
      let Z_true := hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ)
      let κ := ‖Z_true‖ / Z_true.minPosSingularValue
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let X_true := groundTruthSignal s n r d h τ
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    Z_true.rank = r ∧
      1 - 12 * (n : ℝ) ^ (-2 : ℝ) ≤
        μ.real {ω | ∀ t : ℕ,
          let y := sensingOp (fun j ↦ B j ω) X_true
          let Z0 := vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) y r
          Matrix.matrixFrobNorm
              (vhlFihtIterZ s n n₁ n₂ hn (fun j ↦ B j ω) y r t - Z_true) ≤
            (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true) ∧
          Matrix.matrixFrobNorm
              (vhlFihtIterX s n n₁ n₂ hn (fun j ↦ B j ω) y r t - X_true) ≤
            (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true)} := by
  dsimp only
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, hU_inc, hV_inc⟩
  exact ⟨rank_eq_of_isCompactSVD hSVD,
    vhlFiht_stochastic_convergence_prob_ge hn₁ hn₂ hn hs hr hε_pos hε_le hB
      ⟨hμ₁, U, V, σ, hSVD, hU_inc, hV_inc⟩ hn_bound⟩

end ProbabilityForms

/-! ### 4. Concrete Multi-Spike Blind Super-Resolution Non-Vacuity Witness -/

section NonVacuity

private lemma steeringVec_zero_freq (m : ℕ) (j : Fin m) :
    steeringVec m 0 j = 1 := by
  simp [steeringVec_apply]

private lemma steeringVec_half_freq (m : ℕ) (j : Fin m) :
    steeringVec m (1 / 2 : ℝ) j = (-1 : ℂ) ^ j.1 := by
  rw [steeringVec_apply]
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j.1 : ℂ) =
      (j.1 : ℂ) * -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma sum_neg_one_pow_even (k : ℕ) :
    ∑ q : Fin (2 * k), (-1 : ℂ) ^ q.1 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    change ∑ q : Fin (2 * k + 1 + 1), (-1 : ℂ) ^ q.1 = 0
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, zero_add]
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [pow_succ, hpow]
    ring

private def twoSourceRademacherVec (x : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun ℓ : Fin 2 ↦ if ℓ = 0 then (1 : ℂ) else (x : ℂ))

private lemma continuous_twoSourceRademacherVec : Continuous twoSourceRademacherVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun ℓ ↦ ?_)
  fin_cases ℓ
  · simpa using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))
  · simpa using Complex.continuous_ofReal

private lemma isIsotropicBoundedSensing_twoSourceRademacher (n : ℕ) :
    let ν₀ := TauCeti.Probability.rademacherMeasure
    let μ := Measure.infinitePi (Function.const (Fin n) ν₀)
    let ν := Measure.map twoSourceRademacherVec ν₀
    let B : Fin n → (Fin n → ℝ) → EuclideanSpace ℂ (Fin 2) :=
      fun j ω ↦ twoSourceRademacherVec (ω j)
    ProbabilityTheory.IsIIDSample B ν μ ∧ IsIsotropicBoundedSensing μ 2 n B 1 := by
  dsimp only
  let ν₀ := TauCeti.Probability.rademacherMeasure
  let μ := Measure.infinitePi (Function.const (Fin n) ν₀)
  let B : Fin n → (Fin n → ℝ) → EuclideanSpace ℂ (Fin 2) :=
    fun j ω ↦ twoSourceRademacherVec (ω j)
  have hmeas_vec : Measurable twoSourceRademacherVec :=
    continuous_twoSourceRademacherVec.measurable
  have hIID₀ := ProbabilityTheory.isIIDSample_eval_infinitePi (ι := Fin n) ν₀
  have hIID : ProbabilityTheory.IsIIDSample B (Measure.map twoSourceRademacherVec ν₀) μ :=
    hIID₀.comp_measurable hmeas_vec
  refine ⟨hIID, isIsotropicBoundedSensing_of_isIIDSample hIID ?_ ?_⟩
  · have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℂ (Fin 2) → (Fin 2 → ℂ)) :=
      continuous_pi fun ℓ ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) ℓ
    have hcont_mat : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦
        Matrix.vecMulVec v.ofLp (star v.ofLp)) := by
      refine continuous_pi fun ℓ ↦ continuous_pi fun ℓ' ↦ ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      exact ((continuous_apply ℓ).comp hcont_ofLp).mul
        (continuous_star.comp ((continuous_apply ℓ').comp hcont_ofLp))
    rw [integral_map hmeas_vec.aemeasurable hcont_mat.aestronglyMeasurable,
      TauCeti.Probability.integral_rademacherMeasure]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [twoSourceRademacherVec, Matrix.vecMulVec_apply, Complex.real_smul] <;> norm_num
  · let S : Set (EuclideanSpace ℂ (Fin 2)) := {v | ∀ ℓ : Fin 2, ‖v.ofLp ℓ‖ ^ 2 ≤ 1}
    have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℂ (Fin 2) → (Fin 2 → ℂ)) :=
      continuous_pi fun ℓ ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) ℓ
    have hS_closed : IsClosed S := by
      have heq : S = ⋂ ℓ : Fin 2, {v | ‖v.ofLp ℓ‖ ^ 2 ≤ 1} := by ext v; simp [S]
      rw [heq]
      exact isClosed_iInter fun ℓ ↦ isClosed_Iic.preimage
        ((continuous_norm.comp ((continuous_apply ℓ).comp hcont_ofLp)).pow 2)
    have hae_rad : ∀ᵐ x ∂ν₀, twoSourceRademacherVec x ∈ S := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        Measure.map_id] with x hx
      intro ℓ
      fin_cases ℓ
      · simp [twoSourceRademacherVec]
      · rcases hx with rfl | rfl <;> simp [twoSourceRademacherVec]
    change ∀ᵐ v ∂Measure.map twoSourceRademacherVec ν₀, v ∈ S
    rw [ae_iff]
    change (Measure.map twoSourceRademacherVec ν₀) Sᶜ = 0
    rw [Measure.map_apply hmeas_vec hS_closed.measurableSet.compl]
    exact ae_iff.mp hae_rad

/-- Concrete non-degenerate multi-spike blind super-resolution witness (`s = 2`, `r = 2`,
`n₁ = n₂ = 2 * 10 ^ 12`, `n = 4 * 10 ^ 12 - 1`, distinct frequencies `τ = ![0, 1 / 2]`, unit
orientations `‖h k‖ = 1`, nonzero amplitudes `d = ![1, 1]`, and i.i.d. Rademacher sensing vectors)
simultaneously satisfying every hypothesis of `vhlFiht_pointSource_convergence` with strictly
positive success probability `0 < 1 - 12 * (n : ℝ) ^ (-2 : ℝ)`. -/
theorem exists_pointSource_vhlFiht_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
      (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s)) (τ : Fin r → ℝ)
      (B : Fin n → Ω → EuclideanSpace ℂ (Fin s))
      (ν : Measure (EuclideanSpace ℂ (Fin s))) (ε μ₀ μ₁ : ℝ),
      1 < s ∧ 1 < r ∧ 0 < n₁ ∧ 0 < n₂ ∧
      (∀ k : Fin r, d k ≠ 0) ∧ (∀ k : Fin r, ‖h k‖ = 1) ∧ Function.Injective τ ∧
      ProbabilityTheory.IsIIDSample B ν μ ∧
      IsIsotropicBoundedSensing μ s n B μ₀ ∧
      IsHankelIncoherent s n n₁ n₂ r hn (groundTruthSignal s n r d h τ) μ₁ ∧
      0 < ε ∧ ε ≤ 4 / 37 ∧
      (let Z_true := hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ)
       let κ := ‖Z_true‖ / Z_true.minPosSingularValue
       (n : ℝ) ≥
         65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
           (Real.log (s * n)) ^ 2) ∧
      0 < 1 - 12 * (n : ℝ) ^ (-2 : ℝ) ∧
      (let X_true := groundTruthSignal s n r d h τ
       let Z_true := hankelLift s n n₁ n₂ hn X_true
       Z_true.rank = r ∧
         1 - 12 * (n : ℝ) ^ (-2 : ℝ) ≤
           μ.real {ω | ∀ t : ℕ,
             let y := sensingOp (fun j ↦ B j ω) X_true
             let Z0 := vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) y r
             Matrix.matrixFrobNorm
                 (vhlFihtIterZ s n n₁ n₂ hn (fun j ↦ B j ω) y r t - Z_true) ≤
               (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true) ∧
             Matrix.matrixFrobNorm
                 (vhlFihtIterX s n n₁ n₂ hn (fun j ↦ B j ω) y r t - X_true) ≤
               (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true)}) := by
  obtain ⟨k₀, hk₀_pos, hk₀_real⟩ : ∃ k₀ : ℕ, 0 < k₀ ∧ (k₀ : ℝ) = 10 ^ 12 :=
    ⟨10 ^ 12, by positivity, by norm_num⟩
  let n₁ : ℕ := 2 * k₀
  let n₂ : ℕ := 2 * k₀
  let n : ℕ := 4 * k₀ - 1
  have hn : n₁ + n₂ = n + 1 := by dsimp [n₁, n₂, n]; omega
  have hn₁ : 0 < n₁ := by dsimp [n₁]; omega
  have hn₂ : 0 < n₂ := by dsimp [n₂]; omega
  have hn_pos_nat : 0 < n := by dsimp [n]; omega
  have hn_real : (n : ℝ) = 4 * 10 ^ 12 - 1 := by
    have hn_nat : n + 1 = 4 * k₀ := by dsimp [n]; omega
    have hn_cast : (n : ℝ) + 1 = 4 * (k₀ : ℝ) := by exact_mod_cast hn_nat
    linarith [hk₀_real]
  have fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  let ν₀ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let Ω : Type := Fin n → ℝ
  let μ : Measure Ω := Measure.infinitePi (Function.const (Fin n) ν₀)
  let ν : Measure (EuclideanSpace ℂ (Fin 2)) := Measure.map twoSourceRademacherVec ν₀
  let B : Fin n → Ω → EuclideanSpace ℂ (Fin 2) := fun j ω ↦ twoSourceRademacherVec (ω j)
  let d : Fin 2 → ℂ := fun _ ↦ 1
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 (fun ℓ : Fin 2 ↦ if ℓ = k then (1 : ℂ) else 0)
  let τ : Fin 2 → ℝ := ![0, 1 / 2]
  have hd : ∀ k : Fin 2, d k ≠ 0 := fun _ ↦ one_ne_zero
  have hh : ∀ k : Fin 2, ‖h k‖ = 1 := fun k ↦ by
    rw [PiLp.norm_eq_of_L2]
    rcases fin2 k with rfl | rfl <;> simp [h]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl <;> simp [τ] at hab ⊢
  obtain ⟨hIID, hB⟩ := isIsotropicBoundedSensing_twoSourceRademacher n
  let EL : Matrix (Fin n₁) (Fin 2) ℂ := fun j k ↦ steeringVec n₁ (τ k) j
  let H : Matrix (Fin 2) (Fin 2) ℂ := fun ℓ k ↦ (h k).ofLp ℓ
  let ER : Matrix (Fin n₂) (Fin 2) ℂ := fun q k ↦ steeringVec n₂ (τ k) q
  have hH_apply : ∀ ℓ k : Fin 2, H ℓ k = if ℓ = k then 1 else 0 := fun _ _ ↦ rfl
  have hEL_col0 : ∀ j : Fin n₁, EL j 0 = 1 := fun j ↦ steeringVec_zero_freq n₁ j
  have hEL_col1 : ∀ j : Fin n₁, EL j 1 = (-1 : ℂ) ^ j.1 := fun j ↦ steeringVec_half_freq n₁ j
  have hER_col0 : ∀ q : Fin n₂, ER q 0 = 1 := fun q ↦ steeringVec_zero_freq n₂ q
  have hER_col1 : ∀ q : Fin n₂, ER q 1 = (-1 : ℂ) ^ q.1 := fun q ↦ steeringVec_half_freq n₂ q
  let invSqrt : ℂ := ((Real.sqrt (n₁ : ℝ) : ℂ)⁻¹)
  let U : Matrix (Fin (2 * n₁)) (Fin 2) ℂ := invSqrt • khatriRao EL H
  let V : Matrix (Fin n₂) (Fin 2) ℂ := invSqrt • ER
  let σ : Fin 2 → ℝ := fun _ ↦ (n₁ : ℝ)
  have hn₁_pos_real : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hinv_conj_mul : star invSqrt * invSqrt = ((n₁ : ℝ) : ℂ)⁻¹ := by
    have hsq : (Real.sqrt (n₁ : ℝ) : ℂ) * (Real.sqrt (n₁ : ℝ) : ℂ) = (n₁ : ℝ) := by
      exact_mod_cast Real.mul_self_sqrt hn₁_pos_real.le
    dsimp only [invSqrt]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hsq]
  have hmul_neg1 : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m ↦ by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hstar_neg1 : ∀ m : ℕ, star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := fun m ↦ by
    rw [star_pow, star_neg, star_one]
  have hKR_gram :
      (khatriRao EL H)ᴴ * khatriRao EL H = ((n₁ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [Matrix.mul_apply, ← (hankelRowEquiv 2 n₁).sum_comp]
    rw [Fintype.sum_prod_type]
    rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl
    · simp [hEL_col0, hH_apply]
    · simp [hEL_col0, hEL_col1, hH_apply]
    · simp [hEL_col0, hEL_col1, hH_apply]
    · simp [hEL_col1, hH_apply, hmul_neg1]
  have hER_conj : ERᴴ = ERᵀ := by
    ext k q
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rcases fin2 k with rfl | rfl
    · rw [hER_col0, star_one]
    · rw [hER_col1, hstar_neg1]
  have hn2_eq_n1 : (n₂ : ℂ) = ((n₁ : ℝ) : ℂ) := rfl
  have hER_gram : ERᴴ * ER = ((n₁ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [Matrix.mul_apply]
    rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl
    · simpa [hER_col0] using hn2_eq_n1
    · simpa [hER_col0, hER_col1] using sum_neg_one_pow_even k₀
    · simpa [hER_col0, hER_col1, hstar_neg1] using sum_neg_one_pow_even k₀
    · simpa [hER_col1, hmul_neg1] using hn2_eq_n1
  have hn₁_ne_c : ((n₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₁_pos_real.ne'
  have hU_ortho : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKR_gram,
      smul_smul, hinv_conj_mul, inv_mul_cancel₀ hn₁_ne_c, one_smul]
  have hV_ortho : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hER_gram,
      smul_smul, hinv_conj_mul, inv_mul_cancel₀ hn₁_ne_c, one_smul]
  let X_true := groundTruthSignal 2 n 2 d h τ
  let Z_true := hankelLift 2 n n₁ n₂ hn X_true
  have hSVD : IsCompactSVD Z_true 2 U V σ := by
    refine ⟨hU_ortho, hV_ortho, fun _ ↦ hn₁_pos_real, fun _ _ _ ↦ le_rfl, ?_⟩
    have hdiag_d : Matrix.diagonal d = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; simp [d, Matrix.diagonal_apply, Matrix.one_apply]
    have hdiag_σ : Matrix.diagonal (fun k : Fin 2 ↦ (σ k : ℂ)) =
        ((n₁ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; simp [σ, Matrix.diagonal_apply, Matrix.one_apply]
    have hZ_eq := hankelLift_groundTruthSignal_eq 2 n n₁ n₂ 2 hn d h τ
    change Z_true = khatriRao EL H * Matrix.diagonal d * ERᵀ at hZ_eq
    rw [hZ_eq, hdiag_d, Matrix.mul_one, ← hER_conj]
    dsimp only [U, V]
    simp only [hdiag_σ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    have hinv_sq : star invSqrt * (((n₁ : ℝ) : ℂ) * invSqrt) = 1 := by
      calc star invSqrt * (((n₁ : ℝ) : ℂ) * invSqrt)
          = (star invSqrt * invSqrt) * ((n₁ : ℝ) : ℂ) := by ring
        _ = ((n₁ : ℝ) : ℂ)⁻¹ * ((n₁ : ℝ) : ℂ) := by rw [hinv_conj_mul]
        _ = 1 := inv_mul_cancel₀ hn₁_ne_c
    rw [hinv_sq, one_smul]
  have hnorm_inv_sq : ‖invSqrt‖ ^ 2 = (n₁ : ℝ)⁻¹ := by
    dsimp only [invSqrt]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hn₁_pos_real.le]
  have hinc_bound : 2 * (n₁ : ℝ)⁻¹ ≤ 2 * (2 : ℝ) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hle : (n : ℝ) ≤ 2 * (n₁ : ℝ) := by
      have hnat : n ≤ 2 * n₁ := by dsimp [n, n₁]; omega
      exact_mod_cast hnat
    rw [le_div_iff₀ hn_pos]
    calc 2 * (n₁ : ℝ)⁻¹ * (n : ℝ)
        ≤ 2 * (n₁ : ℝ)⁻¹ * (2 * (n₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ((n₁ : ℝ)⁻¹ * (n₁ : ℝ)) := by ring
      _ = 2 * 2 := by rw [inv_mul_cancel₀ hn₁_pos_real.ne']; norm_num
  have hinc : IsHankelIncoherent 2 n n₁ n₂ 2 hn X_true 2 := by
    refine ⟨by norm_num, U, V, σ, hSVD, ?_, ?_⟩
    · intro i
      rw [Matrix.matrixFrobNorm_sq]
      have hsum :
          ∑ ℓ : Fin 2, ∑ k : Fin 2, ‖blockRow U i ℓ k‖ ^ 2 = 2 * ‖invSqrt‖ ^ 2 := by
        simpa [Fin.sum_univ_two, blockRow_apply, U, hEL_col0, hEL_col1, hH_apply] using
          (two_mul (‖invSqrt‖ ^ 2)).symm
      rw [hsum, hnorm_inv_sq]
      exact hinc_bound
    · intro q
      have hsum : ∑ k : Fin 2, ‖V q k‖ ^ 2 = 2 * ‖invSqrt‖ ^ 2 := by
        simpa [Fin.sum_univ_two, V, hER_col0, hER_col1] using (two_mul (‖invSqrt‖ ^ 2)).symm
      rw [hsum, hnorm_inv_sq]
      exact hinc_bound
  have hκ_eq : ‖Z_true‖ / Z_true.minPosSingularValue = 1 := by
    have hmax := l2_opNorm_eq_sigma_zero_of_isCompactSVD hSVD Nat.zero_lt_two
    have hmin := minPosSingularValue_eq_sigma_last_of_isCompactSVD hSVD Nat.zero_lt_two
    rw [hmax, hmin]
    dsimp only [σ]
    exact div_self hn₁_pos_real.ne'
  have hn_sample :
      (n : ℝ) ≥
        65536 * (4 / 37 : ℝ)⁻¹ ^ 2 * (‖Z_true‖ / Z_true.minPosSingularValue) ^ 2 *
          (1 : ℝ) ^ 2 * 2 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (Real.log ((2 : ℕ) * n)) ^ 2 := by
    rw [hκ_eq]
    have h2n : (((2 : ℕ) : ℝ) * (n : ℝ)) = 2 * (n : ℝ) := by norm_num
    rw [h2n]
    have hsn_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith [hn_real]
    have hsn_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith [hn_real]
    have hsn_le_pow : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by
      have hp43 : ((2 : ℝ) ^ (43 : ℕ)) = 8796093022208 := by norm_num
      linarith [hn_real, hp43]
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_le : Real.log (2 * (n : ℝ)) ≤ 43 := by
      calc Real.log (2 * (n : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (43 : ℕ)) := Real.log_le_log hsn_pos hsn_le_pow
        _ = 43 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 43 * 1 := by linarith
        _ = 43 := mul_one 43
    have hlog_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg hsn_ge1
    have hlog_sq : (Real.log (2 * (n : ℝ))) ^ 2 ≤ 1849 := by
      calc (Real.log (2 * (n : ℝ))) ^ 2 ≤ 43 ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_le 2
        _ = 1849 := by norm_num
    have hcoeff :
        (65536 : ℝ) * (4 / 37 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * (1 : ℝ) ^ 2 * 2 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 =
          179437568 := by norm_num
    rw [hcoeff]
    linarith [hn_real, hlog_sq]
  have hprob_pos : 0 < 1 - 12 * (n : ℝ) ^ (-2 : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    have hinv_lt : ((n : ℝ) ^ 2)⁻¹ < 1 / 12 := by
      rw [inv_lt_comm₀ (sq_pos_of_pos hn_pos) (by norm_num)]
      nlinarith [hn_real]
    linarith
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hconv := vhlFiht_pointSource_convergence hn₁ hn₂ hn Nat.zero_lt_two Nat.zero_lt_two d h τ
    (by norm_num : (0 : ℝ) < 4 / 37) le_rfl hB hinc hn_sample
  refine ⟨Ω, inferInstance, μ, inferInstance, 2, n, n₁, n₂, 2, hn, d, h, τ, B, ν,
    4 / 37, 1, 2, one_lt_two, one_lt_two, hn₁, hn₂, hd, hh, hτ_inj, hIID, hB, hinc,
    by norm_num, le_rfl, hn_sample, hprob_pos, hconv⟩

end NonVacuity

end Papers.arxiv_2109_11414

end
