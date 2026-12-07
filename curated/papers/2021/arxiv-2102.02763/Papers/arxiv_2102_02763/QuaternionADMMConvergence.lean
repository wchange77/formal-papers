module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.QuaternionADMM

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Quantitative and Asymptotic Q-ADMM Convergence and Indicator-Projection `q`-Update

Formalizes the convergence guarantees in Section V-D and the `q`-indicator projection in
Section V-E of Flamant, Miron, and Brie (`arXiv:2102.02763v1`) for general extended-real
objectives `f : QVec n → EReal` and `g : QVec m → EReal` under standard Lean axioms:

- **Section V-D quantitative $O(1/N)$ rates and Lyapunov decay**: `qadmm_step_variational_le` and
  `qadmm_ergodic_and_lyapunov_convergence` establish quantitative $O(1/N)$ ergodic convergence rates
  and monotone decay of `qadmmLyapunovEnergy`.
- **Section V-D asymptotic Q-ADMM convergence (lines 1212–1222)**: summability of the Lagrangian
  gap, squared primal residual `‖r(q^(k), p^(k))‖²`, and squared `B`-step `‖B(p^(k+1) - p^(k))‖²`,
  yielding `r(q^(k), p^(k)) → 0`, `f(q^(k)) + g(p^(k)) → f(qStar) + g(pStar)`, and dual
  convergence `λ^(k) → λ_lim` to a saddle multiplier `(qStar, pStar, λ_lim)` (and to `λ*`
  specifically when the dual saddle multiplier is unique).
- **Section V-D dual non-uniqueness counterexample**:
  `erratum_sectionVD_dual_nonuniqueness_counterexample` exhibits a concrete Q-ADMM problem
  satisfying all Section V-D hypotheses with multiple dual saddle multipliers where `λ^(k)`
  converges to a saddle multiplier distinct from `λ* = 0`.
- **Section V-E `q`-indicator projection (lines 1240–1244)**: characterizes `IsScaledQuatAdmmXMin`
  and `IsQuatAdmmXMin` when `f = charIndicator C` for nonempty closed convex `C ⊆ ℍ^n` as the
  nearest-point projection `Π_C(p - u)` (and `Π_C(p - ρ⁻¹ • λ)` in unscaled form).

## Main declarations

- `Papers.«arxiv-2102.02763».qadmm_step_variational_le`
- `Papers.«arxiv-2102.02763».qadmm_ergodic_and_lyapunov_convergence`
- `Papers.«arxiv-2102.02763».qadmm_residual_and_step_summable`
- `Papers.«arxiv-2102.02763».qadmm_asymptotic_primal_convergence`
- `Papers.«arxiv-2102.02763».qadmm_dual_convergence`
- `Papers.«arxiv-2102.02763».qadmm_dual_convergence_unique`
- `Papers.«arxiv-2102.02763».qadmm_asymptotic_convergence`
- `Papers.«arxiv-2102.02763».IsQuatAdmmSaddlePoint.primal_optimal`
- `Papers.«arxiv-2102.02763».erratum_sectionVD_dual_nonuniqueness_counterexample`
- `Papers.«arxiv-2102.02763».isScaledQuatAdmmQMin_charIndicator_iff_nearestPointProj`
- `Papers.«arxiv-2102.02763».isQuatAdmmQMin_charIndicator_iff_nearestPointProj`
- `Papers.«arxiv-2102.02763».qadmmAugLagrangian_qMin_charIndicator_iff_nearestPointProj`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sec:quaternionADMM}`):

- Section V-D (lines 1212–1222): `qadmm_step_variational_le`,
  `qadmm_ergodic_and_lyapunov_convergence`, `qadmm_residual_and_step_summable`,
  `qadmm_asymptotic_primal_convergence`, `qadmm_dual_convergence`,
  `qadmm_dual_convergence_unique`, `qadmm_asymptotic_convergence`,
  `IsQuatAdmmSaddlePoint.primal_optimal`,
  `erratum_sectionVD_dual_nonuniqueness_counterexample`.
- Section V-E (`\label{sub:specialCaseAdmm}`, lines 1240–1244):
  `isScaledQuatAdmmQMin_charIndicator_iff_nearestPointProj`,
  `isQuatAdmmQMin_charIndicator_iff_nearestPointProj`,
  `qadmmAugLagrangian_qMin_charIndicator_iff_nearestPointProj`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix Filter
open scoped RealInnerProductSpace Topology NNReal

public section

/-! ### Variational inequalities and ergodic convergence for extended-real Q-ADMM -/

private lemma widelyAffineMap_sub_toLp {p n : ℕ} (M₁ M₂ M₃ M₄ : Matrix (Fin p) (Fin n) ℍ)
    (u v : QVec n) :
    WithLp.toLp 2 (widelyAffineMap M₁ M₂ M₃ M₄ (u - v)) =
      WithLp.toLp 2 (widelyAffineMap M₁ M₂ M₃ M₄ u) -
        WithLp.toLp 2 (widelyAffineMap M₁ M₂ M₃ M₄ v) := by
  apply (augRealEquiv p).injective
  rw [map_sub, ← realAugLinOfWidely_augRealEquiv, ← realAugLinOfWidely_augRealEquiv,
    ← realAugLinOfWidely_augRealEquiv, map_sub (augRealEquiv n), map_sub]

private lemma qadmm_lagrangian_gap_nonneg {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ}
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar)
    {q : QVec n} (hq_top : f q ≠ ⊤) {pVec : QVec m} (hp_top : g pVec ≠ ⊤) :
    0 ≤ (f q).toReal - (f qStar).toReal + (g pVec).toReal - (g pStar).toReal +
      ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec⟫ := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨q₀, p₀, hq₀, hp₀⟩
  have hL := (isQuatAdmmSaddlePoint_iff.mp hsad).2 q pVec
  rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 lamStar, qadmmLagrangian_def,
    ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_toReal hq_top (hf_bot q), ← EReal.coe_toReal hp_top (hg_bot pVec),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hL
  linarith

private lemma qadmm_step_z_monotone_inner {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    (k : ℕ) :
    0 ≤ ⟪lam (k + 2) - lam (k + 1),
      WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec (k + 2)))⟫ ∧
      ⟪qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2)),
        WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1)))⟫ ≤ 0 := by
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hp1_top : g (pVec (k + 1)) ≠ ⊤ :=
    (isQuatAdmmTraj_iff.mp htraj k).2.1.ne_top_of_ne_top hp₀
  have hp2_top : g (pVec (k + 2)) ≠ ⊤ :=
    (isQuatAdmmTraj_iff.mp htraj (k + 1)).2.1.ne_top_of_ne_top hp₀
  have hsub1 := qadmm_subgrad_of_isQuatAdmmZMin hρ hg_conv hg_bot
    (isQuatAdmmTraj_iff.mp htraj k).2.1 hp2_top
  have hsub2 := qadmm_subgrad_of_isQuatAdmmZMin hρ hg_conv hg_bot
    (isQuatAdmmTraj_iff.mp htraj (k + 1)).2.1 hp1_top
  have hlam1 : lam k + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) =
      lam (k + 1) := by rw [(isQuatAdmmTraj_iff.mp htraj k).2.2, qadmmDualUpdate_def]
  have hlam2 : lam (k + 1) + ρ •
      qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2)) = lam (k + 2) := by
    rw [(isQuatAdmmTraj_iff.mp htraj (k + 1)).2.2, qadmmDualUpdate_def]
  rw [hlam1] at hsub1
  rw [hlam2] at hsub2
  have hB_neg : WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1))) =
      -(WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec (k + 2)))) := by
    rw [widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp]; abel
  rw [hB_neg, inner_neg_right] at hsub1
  have hsumR : 0 ≤ ⟪lam (k + 2) - lam (k + 1),
      WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec (k + 2)))⟫ := by
    rw [inner_sub_left]; linarith
  refine ⟨hsumR, ?_⟩
  have hlam_diff : lam (k + 2) - lam (k + 1) =
      ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2)) := by
    rw [← hlam2]; abel
  rw [hlam_diff, real_inner_smul_left] at hsumR
  have hmul2 := mul_le_mul_of_nonneg_left hsumR (inv_nonneg.mpr hρ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at hmul2
  rw [hB_neg, inner_neg_right]
  linarith

/-- **One-step Q-ADMM variational inequality (Section V-D)**: along an unscaled Q-ADMM trajectory
for extended-real objectives `f, g` with `0 < ρ`, convex epigraphs, and a feasible reference
`(qStar, pStar)` in `dom f × dom g`, the one-step Lagrangian residual is bounded by the Lyapunov
energy drop minus the damping term `(ρ / 2) ‖r(q^(k+1), p^(k))‖²`. -/
theorem qadmm_step_variational_le {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m}
    (hfeas : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar = 0)
    (hqStar_top : f qStar ≠ ⊤) (hpStar_top : g pStar ≠ ⊤)
    (μ : QVec p) (k : ℕ) :
    (f (q (k + 1))).toReal - (f qStar).toReal +
        (g (pVec (k + 1))).toReal - (g pStar).toReal +
        ⟪μ, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ ≤
      (1 / (2 * ρ)) * (‖lam k - μ‖ ^ 2 - ‖lam (k + 1) - μ‖ ^ 2) +
        (ρ / 2) *
          (‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ^ 2 -
            ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pStar))‖ ^ 2) -
        (ρ / 2) *
          ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k)‖ ^ 2 := by
  have hx_sub := qadmm_subgrad_of_isQuatAdmmXMin hρ hf_conv hf_bot
    (isQuatAdmmTraj_iff.mp htraj k).1 hqStar_top
  have hz_sub := qadmm_subgrad_of_isQuatAdmmZMin hρ hg_conv hg_bot
    (isQuatAdmmTraj_iff.mp htraj k).2.1 hpStar_top
  set v : QVec p := lam (k + 1) - μ
  set r : QVec p := qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))
  set qDiff : QVec p := WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pStar))
  set d : QVec p := WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k))
  have hlam_eq : lam (k + 1) = lam k + ρ • r := by
    rw [(isQuatAdmmTraj_iff.mp htraj k).2.2, qadmmDualUpdate_def]
  have hres_split : ∀ (x : QVec n) (z : QVec m),
      qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z =
        WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ x) +
          WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ z) - WithLp.toLp 2 c := fun x z ↦ by
    ext i : 1; simp
  have hr_zk : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k) = r - d := by
    dsimp only [r, d]
    rw [hres_split, hres_split, widelyAffineMap_sub_toLp]
    abel
  have hAq : WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (qStar - q (k + 1))) = qDiff - r := by
    dsimp only [qDiff, r]
    have hfeas' := hfeas
    rw [hres_split, sub_eq_zero] at hfeas'
    rw [widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp, hres_split, ← hfeas']
    abel
  have hBp : WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pStar - pVec (k + 1))) = -qDiff := by
    rw [widelyAffineMap_sub_toLp,
      show qDiff = WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pStar)) from rfl,
      widelyAffineMap_sub_toLp]
    abel
  have hlam_x : lam k + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k) =
      (v + μ) - ρ • d := by
    rw [hr_zk, smul_sub]
    dsimp only [v]
    rw [hlam_eq]
    abel
  have hlam_z : lam k + ρ • r = v + μ := by dsimp only [v]; rw [hlam_eq]; abel
  have hv_sub : lam k - μ = v - ρ • r := by dsimp only [v]; rw [hlam_eq]; abel
  have hq_sub : WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar)) = qDiff - d := by
    rw [widelyAffineMap_sub_toLp,
      show qDiff = WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pStar)) from rfl,
      show d = WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)) from rfl,
      widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp]
    abel
  rw [hlam_x, hAq] at hx_sub
  rw [hlam_z, hBp] at hz_sub
  have hid :
      ⟪(v + μ) - ρ • d, qDiff - r⟫ + ⟪v + μ, -qDiff⟫ + ⟪μ, r⟫ =
        (1 / (2 * ρ)) * (‖v - ρ • r‖ ^ 2 - ‖v‖ ^ 2) +
          (ρ / 2) * (‖qDiff - d‖ ^ 2 - ‖qDiff‖ ^ 2) -
          (ρ / 2) * ‖r - d‖ ^ 2 := by
    have hnr : ‖ρ • r‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    rw [norm_sub_sq_real v (ρ • r), hnr, norm_sub_sq_real qDiff d, norm_sub_sq_real r d]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm d qDiff, real_inner_comm d r]
    field_simp [hρ.ne']
    ring
  rw [hv_sub, hq_sub, hr_zk]
  linarith

/-- **Q-ADMM Quantitative Convergence Theorem (Section V-D)**: under properness and epigraphical
convexity of `f, g : → EReal`, `0 < ρ`, and existence of a quaternion saddle point
`(qStar, pStar, lamStar)`:
1. For every `0 < N`, the ergodic averages `(ADMM.ergodicAvg q N, ADMM.ergodicAvg pVec N)`
   satisfy $O(1/N)$ convergence rates in Lagrangian optimality gap, quaternion residual norm
   `‖qadmmResidual ...‖`, and objective value gap.
2. The quaternion Lyapunov energy `qadmmLyapunovEnergy` is monotonically nonincreasing at every
   step `k`. -/
theorem qadmm_ergodic_and_lyapunov_convergence {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    (∀ {N : ℕ}, 0 < N →
      let D₀ : ℝ :=
        (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
          (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2
      let D₀Plus : ℝ :=
        (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
          (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2
      let gap : ℝ :=
        (f (ADMM.ergodicAvg q N)).toReal + (g (ADMM.ergodicAvg pVec N)).toReal +
          ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c
            (ADMM.ergodicAvg q N) (ADMM.ergodicAvg pVec N)⟫ -
          ((f qStar).toReal + (g pStar).toReal)
      f (ADMM.ergodicAvg q N) ≠ ⊤ ∧ g (ADMM.ergodicAvg pVec N) ≠ ⊤ ∧
        (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
        ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c
          (ADMM.ergodicAvg q N) (ADMM.ergodicAvg pVec N)‖ ≤ D₀Plus / (N : ℝ) ∧
        |(f (ADMM.ergodicAvg q N)).toReal + (g (ADMM.ergodicAvg pVec N)).toReal -
          (f qStar).toReal - (g pStar).toReal| ≤
          (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ)) ∧
    (∀ k : ℕ,
      qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec (k + 1)) (lam (k + 1)) ≤
        qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec k) (lam k)) := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨q₀, p₀, hq₀, hp₀⟩
  have hq_top : ∀ k, f (q (k + 1)) ≠ ⊤ :=
    fun k ↦ (isQuatAdmmTraj_iff.mp htraj k).1.ne_top_of_ne_top hpf.2.1
  have hp_top : ∀ k, g (pVec (k + 1)) ≠ ⊤ :=
    fun k ↦ (isQuatAdmmTraj_iff.mp htraj k).2.1.ne_top_of_ne_top hpf.2.2.2.1
  have hgap_nn : ∀ {x : QVec n} {z : QVec m}, f x ≠ ⊤ → g z ≠ ⊤ →
      0 ≤ (f x).toReal + (g z).toReal +
        ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z⟫ -
        ((f qStar).toReal + (g pStar).toReal) := fun hx_top hz_top ↦ by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      qadmm_lagrangian_gap_nonneg hf_bot ⟨q₀, hq₀⟩ hg_bot ⟨p₀, hp₀⟩ hsad hx_top hz_top
  refine ⟨fun {N} hN ↦ ?_, fun k ↦ ?_⟩
  · have hqBar_top : f (ADMM.ergodicAvg q N) ≠ ⊤ :=
      ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hf_conv) hN fun k _ ↦ hq_top k
    have hpBar_top : g (ADMM.ergodicAvg pVec N) ≠ ⊤ :=
      ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN fun k _ ↦ hp_top k
    set qBar := ADMM.ergodicAvg q N
    set pBar := ADMM.ergodicAvg pVec N
    set rBar := qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qBar pBar
    have hr_avg : rBar =
        ADMM.ergodicAvg (fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) N := by
      apply (augRealEquiv p).injective
      dsimp only [rBar, qBar, pBar]
      conv_lhs =>
        rw [augRealEquiv_qadmmResidual, ADMM.map_ergodicAvg, ADMM.map_ergodicAvg,
          ADMM.map_ergodicAvg, ADMM.map_ergodicAvg,
          ← ADMM.ergodicAvg_const hN (augRealEquiv p (WithLp.toLp 2 c)),
          ← ADMM.ergodicAvg_add, ← ADMM.ergodicAvg_sub]
      conv_rhs => rw [ADMM.map_ergodicAvg]
      exact ADMM.ergodicAvg_congr fun k _ ↦ by rw [← augRealEquiv_qadmmResidual]
    have htele : ∀ μ : QVec p,
        (f qBar).toReal - (f qStar).toReal + (g pBar).toReal - (g pStar).toReal + ⟪μ, rBar⟫ ≤
          ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 +
            (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2) /
            (N : ℝ) := by
      intro μ
      set φ : ℕ → ℝ := fun k ↦
        (1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 +
          (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ^ 2
      have hstep : ∀ k ∈ Finset.range N,
          (f (q (k + 1))).toReal - (f qStar).toReal +
              (g (pVec (k + 1))).toReal - (g pStar).toReal +
              ⟪μ, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ ≤
            φ k - φ (k + 1) := fun k _ ↦ by
        have hv := qadmm_step_variational_le hρ hf_conv hf_bot hg_conv hg_bot htraj
          hpf.2.2.2.2 hpf.2.1 hpf.2.2.2.1 μ k
        have hd : 0 ≤ (ρ / 2) *
            ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k)‖ ^ 2 := by positivity
        dsimp only [φ]; linarith
      have hsum := (Finset.sum_le_sum hstep).trans_eq (Finset.sum_range_sub' φ N)
      have hφN : 0 ≤ φ N := by dsimp only [φ]; positivity
      have hsum0 :
          ∑ k ∈ Finset.range N,
            ((f (q (k + 1))).toReal - (f qStar).toReal +
              (g (pVec (k + 1))).toReal - (g pStar).toReal +
              ⟪μ, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫) ≤
            φ 0 := by linarith
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hconst : ∀ a : ℝ, (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, a = a := fun a ↦ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum0 (inv_nonneg.mpr hN_pos.le)
      have hf_j : (f qBar).toReal ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (f (q (k + 1))).toReal :=
        ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hf_conv hf_bot) hN
          fun k _ ↦ hq_top k
      have hg_j : (g pBar).toReal ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (pVec (k + 1))).toReal :=
        ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN
          fun k _ ↦ hp_top k
      have hin_avg : ⟪μ, rBar⟫ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ⟪μ, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ := by
        rw [hr_avg, ADMM.ergodicAvg_def, real_inner_smul_right, inner_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, hconst,
        ← hin_avg] at hmul
      rw [div_eq_inv_mul]; dsimp only [φ] at hmul; linarith
    set D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
        (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2
    set D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
        (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2
    have hnonneg := hgap_nn hqBar_top hpBar_top
    have hup := htele lamStar
    have hres : ‖rBar‖ ≤ D₀Plus / (N : ℝ) := by
      by_cases hr0 : rBar = 0
      · rw [hr0, norm_zero]; positivity
      · have hr_pos : 0 < ‖rBar‖ := norm_pos_iff.mpr hr0
        set μ : QVec p := lamStar + ‖rBar‖⁻¹ • rBar
        have hμ_sq : ‖lam 0 - μ‖ ^ 2 ≤ (‖lam 0 - lamStar‖ + 1) ^ 2 := by
          have htri : ‖lam 0 - μ‖ ≤ ‖lam 0 - lamStar‖ + 1 := by
            calc ‖lam 0 - μ‖ = ‖(lam 0 - lamStar) - ‖rBar‖⁻¹ • rBar‖ := by
                  congr 1; dsimp only [μ]; abel
              _ ≤ ‖lam 0 - lamStar‖ + ‖‖rBar‖⁻¹ • rBar‖ := norm_sub_le _ _
              _ = ‖lam 0 - lamStar‖ + 1 := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
                    inv_mul_cancel₀ hr_pos.ne']
          nlinarith [norm_nonneg (lam 0 - μ), norm_nonneg (lam 0 - lamStar)]
        have hμ_in : ⟪μ, rBar⟫ = ⟪lamStar, rBar⟫ + ‖rBar‖ := by
          dsimp only [μ]
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hr_pos.ne']
        have hD₀_le :
            (1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 +
              (ρ / 2) * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec 0 - pStar))‖ ^ 2 ≤
              D₀Plus := by
          have : 0 ≤ 1 / (2 * ρ) := by positivity
          dsimp only [D₀Plus]
          nlinarith
        have hball := (htele μ).trans (div_le_div_of_nonneg_right hD₀_le (Nat.cast_nonneg N))
        rw [hμ_in] at hball
        dsimp only [rBar, qBar, pBar] at hnonneg hball ⊢
        linarith
    have hcs1 : -⟪lamStar, rBar⟫ ≤ ‖lamStar‖ * ‖rBar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm lamStar rBar)
    have hcs2 : ⟪lamStar, rBar⟫ ≤ ‖lamStar‖ * ‖rBar‖ := real_inner_le_norm lamStar rBar
    have hmul_r : ‖lamStar‖ * ‖rBar‖ ≤ ‖lamStar‖ * (D₀Plus / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hres (norm_nonneg lamStar)
    refine ⟨hqBar_top, hpBar_top, ⟨hnonneg, by dsimp only [D₀]; linarith⟩, hres, ?_⟩
    rw [show (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) = D₀ / (N : ℝ) + ‖lamStar‖ * (D₀Plus / (N : ℝ))
      by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hv := qadmm_step_variational_le hρ hf_conv hf_bot hg_conv hg_bot htraj
      hpf.2.2.2.2 hpf.2.1 hpf.2.2.2.1 lamStar k
    have hg0 := hgap_nn (hq_top k) (hp_top k)
    have hd : 0 ≤ (ρ / 2) *
        ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k)‖ ^ 2 := by positivity
    have h12 : (1 / (2 * ρ) : ℝ) = (1 / 2 : ℝ) * (1 / ρ) := by ring
    rw [h12] at hv
    rw [qadmmLyapunovEnergy_def, qadmmLyapunovEnergy_def]
    linarith

/-! ### Section V-D: Asymptotic convergence of Q-ADMM -/

/-- **Summability of primal residuals, `B`-steps, and Lagrangian gaps (Section V-D)**:
along any Q-ADMM trajectory under properness and epigraphical convexity of `f, g : → EReal`,
`0 < ρ`, and existence of a saddle point `(qStar, pStar, lamStar)`, the shifted series of
Lagrangian gaps, squared primal residuals, and squared `B`-increments are summable. -/
theorem qadmm_residual_and_step_summable {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    (∀ k : ℕ, f (q (k + 1)) ≠ ⊤) ∧
      (∀ k : ℕ, g (pVec (k + 1)) ≠ ⊤) ∧
      Summable (fun k ↦ (f (q (k + 2))).toReal - (f qStar).toReal +
        (g (pVec (k + 2))).toReal - (g pStar).toReal +
        ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2))⟫) ∧
      Summable (fun k ↦ ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2))‖ ^ 2) ∧
      Summable (fun k ↦
        ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1)))‖ ^ 2) := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨q₀, p₀, hq₀, hp₀⟩
  have hq_top : ∀ k : ℕ, f (q (k + 1)) ≠ ⊤ :=
    fun k ↦ (isQuatAdmmTraj_iff.mp htraj k).1.ne_top_of_ne_top hpf.2.1
  have hp_top : ∀ k : ℕ, g (pVec (k + 1)) ≠ ⊤ :=
    fun k ↦ (isQuatAdmmTraj_iff.mp htraj k).2.1.ne_top_of_ne_top hpf.2.2.2.1
  set gap : ℕ → ℝ := fun k ↦
    (f (q (k + 2))).toReal - (f qStar).toReal + (g (pVec (k + 2))).toReal - (g pStar).toReal +
      ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2))⟫
  set nr : ℕ → ℝ := fun k ↦
    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2))‖ ^ 2
  set nd : ℕ → ℝ := fun k ↦
    ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1)))‖ ^ 2
  set φ : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec (k + 1)) (lam (k + 1))
  have hgap_nonneg : ∀ k : ℕ, 0 ≤ gap k := fun k ↦
    qadmm_lagrangian_gap_nonneg hf_bot ⟨q₀, hq₀⟩ hg_bot ⟨p₀, hp₀⟩ hsad
      (hq_top (k + 1)) (hp_top (k + 1))
  have hnr_nonneg : ∀ k : ℕ, 0 ≤ nr k := fun k ↦ sq_nonneg _
  have hnd_nonneg : ∀ k : ℕ, 0 ≤ nd k := fun k ↦ sq_nonneg _
  have hstep : ∀ k : ℕ, gap k + (ρ / 2) * nr k + (ρ / 2) * nd k ≤ φ k - φ (k + 1) := by
    intro k
    have hvar := qadmm_step_variational_le hρ hf_conv hf_bot hg_conv hg_bot htraj
      hpf.2.2.2.2 hpf.2.1 hpf.2.2.2.1 lamStar (k + 1)
    have hφ_eq :
        (1 / (2 * ρ)) * (‖lam (k + 1) - lamStar‖ ^ 2 - ‖lam (k + 2) - lamStar‖ ^ 2) +
          (ρ / 2) *
            (‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pStar))‖ ^ 2 -
              ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pStar))‖ ^ 2) =
          φ k - φ (k + 1) := by
      dsimp only [φ]; rw [qadmmLyapunovEnergy_def, qadmmLyapunovEnergy_def]; ring
    have hdamp_eq :
        qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 1)) =
          qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2)) -
            WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1))) := by
      rw [widelyAffineMap_sub_toLp]; ext i : 1; simp; abel
    have hinner_le := (qadmm_step_z_monotone_inner hρ hg_conv hg_bot ⟨p₀, hp₀⟩ htraj k).2
    have hsplit : nr k + nd k ≤
        ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 1))‖ ^ 2 := by
      rw [hdamp_eq, norm_sub_sq_real]; dsimp only [nr, nd]; linarith
    have hm_damp : (ρ / 2) * (nr k + nd k) ≤
        (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 1))‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsplit (by positivity)
    rw [hφ_eq] at hvar
    dsimp only [gap]
    linarith
  have hsum_bd :
      ∀ N : ℕ, ∑ k ∈ Finset.range N, (gap k + (ρ / 2) * nr k + (ρ / 2) * nd k) ≤ φ 0 := fun N ↦
    calc ∑ k ∈ Finset.range N, (gap k + (ρ / 2) * nr k + (ρ / 2) * nd k)
        ≤ ∑ k ∈ Finset.range N, (φ k - φ (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = φ 0 - φ N := Finset.sum_range_sub' φ N
      _ ≤ φ 0 := by
        have hφN : 0 ≤ φ N := by dsimp only [φ]; rw [qadmmLyapunovEnergy_def]; positivity
        linarith
  have hsum_all : Summable (fun k ↦ gap k + (ρ / 2) * nr k + (ρ / 2) * nd k) :=
    summable_of_sum_range_le (fun k ↦ by
      have hg0 := hgap_nonneg k; have hr0 := hnr_nonneg k; have hd0 := hnd_nonneg k; positivity)
      hsum_bd
  have hsum_gap : Summable gap :=
    Summable.of_nonneg_of_le hgap_nonneg (fun k ↦ by
      have hr0 : 0 ≤ (ρ / 2) * nr k := mul_nonneg (by positivity) (hnr_nonneg k)
      have hd0 : 0 ≤ (ρ / 2) * nd k := mul_nonneg (by positivity) (hnd_nonneg k)
      linarith) hsum_all
  have hsum_r_scaled : Summable (fun k ↦ (ρ / 2) * nr k) :=
    Summable.of_nonneg_of_le (fun k ↦ by have := hnr_nonneg k; positivity) (fun k ↦ by
      have hg0 := hgap_nonneg k
      have hd0 : 0 ≤ (ρ / 2) * nd k := mul_nonneg (by positivity) (hnd_nonneg k)
      linarith) hsum_all
  have hsum_d_scaled : Summable (fun k ↦ (ρ / 2) * nd k) :=
    Summable.of_nonneg_of_le (fun k ↦ by have := hnd_nonneg k; positivity) (fun k ↦ by
      have hg0 := hgap_nonneg k
      have hr0 : 0 ≤ (ρ / 2) * nr k := mul_nonneg (by positivity) (hnr_nonneg k)
      linarith) hsum_all
  have hsum_r : Summable nr := (hsum_r_scaled.mul_left (2 / ρ)).congr fun k ↦ by
    field_simp [hρ.ne']
  have hsum_d : Summable nd := (hsum_d_scaled.mul_left (2 / ρ)).congr fun k ↦ by
    field_simp [hρ.ne']
  exact ⟨hq_top, hp_top, hsum_gap, hsum_r, hsum_d⟩

/-- **Asymptotic primal and objective convergence (Section V-D, bullets 1–2)**:
under the standard Q-ADMM assumptions with `0 < ρ` and existence of a saddle point
`(qStar, pStar, lamStar)`:
1. `qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k) → 0` as `k → ∞`,
2. `(f (q k)).toReal + (g (pVec k)).toReal → (f qStar).toReal + (g pStar).toReal` as `k → ∞`
   (with `f (q (k + 1))` and `g (pVec (k + 1))` finite for all `k`),
3. `widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k) → 0` as `k → ∞`. -/
theorem qadmm_asymptotic_primal_convergence {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    (∀ k : ℕ, f (q (k + 1)) ≠ ⊤ ∧ f (q (k + 1)) ≠ ⊥) ∧
      (∀ k : ℕ, g (pVec (k + 1)) ≠ ⊤ ∧ g (pVec (k + 1)) ≠ ⊥) ∧
      Tendsto (fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (f (q k)).toReal + (g (pVec k)).toReal)
        atTop (𝓝 ((f qStar).toReal + (g pStar).toReal)) ∧
      Tendsto (fun k ↦ WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)))
        atTop (𝓝 0) := by
  obtain ⟨hq_top, hp_top, hsum_gap, hsum_r, hsum_d⟩ :=
    qadmm_residual_and_step_summable hρ hf_conv hf_bot hf_dom hg_conv hg_bot hg_dom htraj hsad
  have hr_shift :
      Tendsto (fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2)))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hsum_r.tendsto_atTop_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hr_lim := (tendsto_add_atTop_iff_nat
    (f := fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) 2).mp hr_shift
  have hd_shift :
      Tendsto (fun k ↦ WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 2) - pVec (k + 1))))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hsum_d.tendsto_atTop_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hd_lim := (tendsto_add_atTop_iff_nat
    (f := fun k ↦ WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k))) 1).mp
    hd_shift
  have hinner_lim :
      Tendsto (fun k ↦
        ⟪lamStar, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 2)) (pVec (k + 2))⟫)
        atTop (𝓝 0) := by
    simpa [inner_zero_right] using (tendsto_const_nhds (x := lamStar)).inner hr_shift
  have hobj_shift :
      Tendsto (fun k ↦ (f (q (k + 2))).toReal + (g (pVec (k + 2))).toReal)
        atTop (𝓝 ((f qStar).toReal + (g pStar).toReal)) := by
    have hdiff := hsum_gap.tendsto_atTop_zero.sub hinner_lim
    rw [sub_zero] at hdiff
    have hadd := hdiff.add (tendsto_const_nhds (x := (f qStar).toReal + (g pStar).toReal))
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by ring
  have hobj_lim := (tendsto_add_atTop_iff_nat
    (f := fun k ↦ (f (q k)).toReal + (g (pVec k)).toReal) 2).mp hobj_shift
  exact ⟨fun k ↦ ⟨hq_top k, hf_bot _⟩, fun k ↦ ⟨hp_top k, hg_bot _⟩, hr_lim, hobj_lim, hd_lim⟩

private lemma qadmm_cluster_is_saddle {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : QVec p}
    (hlim : Tendsto (fun j ↦ lam (φ j)) atTop (𝓝 μ)) :
    IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar μ := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨q₀, p₀, hq₀, hp₀⟩
  have hprimal := qadmm_asymptotic_primal_convergence hρ hf_conv hf_bot ⟨q₀, hq₀⟩
    hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hsad
  have hr_lim := hprimal.2.2.1
  have hobj_lim := hprimal.2.2.2.1
  have hd_lim := hprimal.2.2.2.2
  have hlyap_decay := (qadmm_ergodic_and_lyapunov_convergence hρ hf_conv hf_bot ⟨q₀, hq₀⟩
    hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hsad).2
  have hV_le0 : ∀ k : ℕ,
      qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec k) (lam k) ≤
        qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec 0) (lam 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hlyap_decay k).trans ih
  let V₀ := qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec 0) (lam 0)
  have hB_bdd : ∀ k : ℕ,
      ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ≤ √(V₀ / ρ) := by
    intro k
    have hVk := hV_le0 k
    rw [qadmmLyapunovEnergy_def] at hVk
    have hlam0 : 0 ≤ (1 / ρ) * ‖lam k - lamStar‖ ^ 2 := by positivity
    have hBsq : ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ^ 2 ≤ V₀ / ρ := by
      have h1 : ρ * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ^ 2 ≤ V₀ := by
        linarith
      exact (le_div_iff₀ hρ).mpr (by linarith)
    exact Real.le_sqrt_of_sq_le hBsq
  have hlam_succ_lim : Tendsto (fun j ↦ lam (φ j + 1)) atTop (𝓝 μ) := by
    have hdiff_zero : Tendsto (fun j ↦ lam (φ j + 1) - lam (φ j)) atTop (𝓝 0) := by
      have hsub : ∀ k : ℕ,
          lam (k + 1) - lam k =
            ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) := by
        intro k
        have hd := (isQuatAdmmTraj_iff.mp htraj k).2.2
        rw [qadmmDualUpdate_def] at hd
        rw [hd]
        abel
      simp_rw [hsub]
      have hres_sub := ((tendsto_add_atTop_iff_nat
        (f := fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) 1).mpr hr_lim).comp
        hφ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := ρ)).smul hres_sub
    simpa using hlim.add hdiff_zero
  rw [isQuatAdmmSaddlePoint_iff]
  refine ⟨fun l ↦ ?_, fun x z ↦ ?_⟩
  · rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 l,
      qadmmLagrangian_of_feasible f g hpf.2.2.2.2 μ]
  · by_cases hx_top : f x = ⊤
    · rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 μ,
        qadmmLagrangian_def, hx_top, EReal.top_add_of_ne_bot (hg_bot z), EReal.top_add_coe]
      exact le_top
    · by_cases hz_top : g z = ⊤
      · rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 μ,
          qadmmLagrangian_def, hz_top, EReal.add_top_of_ne_bot (hf_bot x), EReal.top_add_coe]
        exact le_top
      · rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 μ, qadmmLagrangian_def,
          ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
          ← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hz_top (hg_bot z),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hineq : ∀ k : ℕ,
            (f (q (k + 1))).toReal + (g (pVec (k + 1))).toReal - ((f x).toReal + (g z).toReal) ≤
              ⟪lam (k + 1), qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ -
                ρ * ⟪WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)),
                  qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) +
                    WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - z))⟫ := by
          intro k
          have hx_sub := qadmm_subgrad_of_isQuatAdmmXMin hρ hf_conv hf_bot
            (isQuatAdmmTraj_iff.mp htraj k).1 hx_top
          have hz_sub := qadmm_subgrad_of_isQuatAdmmZMin hρ hg_conv hg_bot
            (isQuatAdmmTraj_iff.mp htraj k).2.1 hz_top
          have hlam_succ : lam k +
              ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) =
              lam (k + 1) := by
            rw [(isQuatAdmmTraj_iff.mp htraj k).2.2, qadmmDualUpdate_def]
          have hres_diff : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k) =
              qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) -
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)) := by
            rw [widelyAffineMap_sub_toLp]; ext i : 1; simp; abel
          have hlam_x : lam k +
              ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec k) =
              lam (k + 1) -
                ρ • WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)) := by
            rw [hres_diff, smul_sub, ← hlam_succ]; abel
          rw [hlam_x, inner_sub_left, real_inner_smul_left] at hx_sub
          rw [hlam_succ] at hz_sub
          have hAB :
              ⟪lam (k + 1), WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (x - q (k + 1)))⟫ +
                ⟪lam (k + 1), WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (z - pVec (k + 1)))⟫ =
              ⟪lam (k + 1), qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ := by
            rw [← inner_add_right, widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp]
            congr 1; ext i : 1; simp; abel
          have hAx :
              WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (x - q (k + 1))) =
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                  qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) +
                  WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - z)) := by
            rw [widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp]
            ext i : 1; simp; abel
          have hadd := add_le_add hx_sub hz_sub
          have hcomb :
              (⟪lam (k + 1), WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (x - q (k + 1)))⟫ -
                  ρ * ⟪WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)),
                    WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (x - q (k + 1)))⟫) +
                ⟪lam (k + 1), WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (z - pVec (k + 1)))⟫ =
              ⟪lam (k + 1), qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1))⟫ -
                ρ * ⟪WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - pVec k)),
                  qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) +
                    WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (k + 1) - z))⟫ := by
            rw [← hAx, ← hAB]; ring
          linarith
        have hlhs_lim : Tendsto (fun j ↦ (f (q (φ j + 1))).toReal + (g (pVec (φ j + 1))).toReal -
            ((f x).toReal + (g z).toReal)) atTop
            (𝓝 (((f qStar).toReal + (g pStar).toReal) - ((f x).toReal + (g z).toReal))) :=
          (((tendsto_add_atTop_iff_nat
            (f := fun k ↦ (f (q k)).toReal + (g (pVec k)).toReal) 1).mpr hobj_lim).comp
            hφ.tendsto_atTop).sub tendsto_const_nhds
        have hr1_lim : Tendsto (fun j ↦ ⟪lam (φ j + 1),
            qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
              qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))⟫)
            atTop (𝓝 ⟪μ, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z⟫) := by
          have hres_lim := ((tendsto_add_atTop_iff_nat
            (f := fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) 1).mpr
            hr_lim).comp hφ.tendsto_atTop
          simpa [sub_zero] using hlam_succ_lim.inner (tendsto_const_nhds.sub hres_lim)
        have hr2_lim : Tendsto (fun j ↦
            ρ * ⟪WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j))),
              qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1)) +
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z))⟫)
            atTop (𝓝 0) := by
          have hnorm_bnd : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
              ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1)) +
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z))‖ ≤ C := by
            have hr_zero := ((tendsto_add_atTop_iff_nat
              (f := fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) 1).mpr
              hr_lim).comp hφ.tendsto_atTop
            have hnorm_zero : Tendsto (fun j ↦
                ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖)
                atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hr_zero
            obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hnorm_zero 1 zero_lt_one
            have hr_sup : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ j : ℕ,
                ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖ ≤ M₁ := by
              let s := (Finset.range (R₁ + 1)).image (fun j ↦
                ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖)
              have hs_ne : s.Nonempty :=
                ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))⟩
              refine ⟨max 1 (s.sup' hs_ne id + 1), by positivity, fun j ↦ ?_⟩
              by_cases hj : R₁ ≤ j
              · have hlt := hR₁ j hj
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
                exact le_max_of_le_left hlt.le
              · push Not at hj
                have hmem :
                    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖ ∈ s :=
                  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
                have hle :
                    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖ ≤
                      s.sup' hs_ne id :=
                  Finset.le_sup' id hmem
                exact le_max_of_le_right (by linarith)
            obtain ⟨M₁, hM₁, hM₁_bd⟩ := hr_sup
            let C := ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z‖ + M₁ +
              √(V₀ / ρ) + ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pStar - z))‖
            refine ⟨C, by positivity, fun j ↦ ?_⟩
            have hBz_split :
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z)) =
                  WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pStar)) +
                    WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pStar - z)) := by
              rw [widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp, widelyAffineMap_sub_toLp]
              abel
            calc ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1)) +
                    WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z))‖
                ≤ ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖ +
                    ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z))‖ :=
                  norm_add_le _ _
              _ ≤ (‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z‖ +
                    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1))‖) +
                    (‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pStar))‖ +
                      ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pStar - z))‖) := by
                  refine add_le_add (norm_sub_le _ _) ?_
                  rw [hBz_split]
                  exact norm_add_le _ _
              _ ≤ C := by
                  have h1 := hM₁_bd j
                  have h2 := hB_bdd (φ j + 1)
                  dsimp only [C]
                  linarith
          obtain ⟨C, hC, hC_bd⟩ := hnorm_bnd
          have hd_norm : Tendsto (fun j ↦
              ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j)))‖)
              atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp (hd_lim.comp hφ.tendsto_atTop)
          have hzero : Tendsto (fun j ↦
              ρ * (‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j)))‖ * C))
              atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := ρ)).mul (hd_norm.mul tendsto_const_nhds)
          have hneg : Tendsto (fun j ↦ -(ρ *
              (‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j)))‖ * C)))
              atTop (𝓝 0) := by
            simpa using hzero.neg
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hzero (fun j ↦ ?_) (fun j ↦ ?_)
          · have hcs := abs_real_inner_le_norm
              (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j))))
              (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1)) +
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z)))
            have hbd := mul_le_mul_of_nonneg_left (hC_bd j) (norm_nonneg
              (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j)))))
            have hle := neg_le_of_abs_le (hcs.trans hbd)
            nlinarith [hρ]
          · have hcs := real_inner_le_norm
              (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j))))
              (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c x z -
                qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (φ j + 1)) (pVec (φ j + 1)) +
                WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - z)))
            have hbd := mul_le_mul_of_nonneg_left (hC_bd j) (norm_nonneg
              (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec (φ j + 1) - pVec (φ j)))))
            nlinarith [hρ]
        have hrhs_lim := hr1_lim.sub hr2_lim
        rw [sub_zero] at hrhs_lim
        have hfin := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
          (Filter.Eventually.of_forall fun j ↦ hineq (φ j))
        linarith

/-- **Asymptotic dual convergence (Section V-D, bullet 3, sharp version)**:
under the standard Q-ADMM assumptions for extended-real objectives `f, g` with `0 < ρ` and a
saddle point `(qStar, pStar, lamStar)`, the dual iterates `lam k` converge to a dual saddle
multiplier `lamLim` such that `(qStar, pStar, lamLim)` is also a saddle point of
`qadmmLagrangian`. -/
theorem qadmm_dual_convergence {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    ∃ lamLim : QVec p,
      IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamLim ∧
      Tendsto lam atTop (𝓝 lamLim) := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hlyap := (qadmm_ergodic_and_lyapunov_convergence hρ hf_conv hf_bot ⟨q₀, hq₀⟩
    hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hsad).2
  set V₀ := qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec 0) (lam 0)
  have hV_le : ∀ k : ℕ,
      qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar (pVec k) (lam k) ≤ V₀ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hlyap k).trans ih
  let R := √(ρ * V₀)
  have hmem_ball : ∀ k : ℕ, lam k ∈ Metric.closedBall lamStar R := by
    intro k
    have hVk := hV_le k
    rw [qadmmLyapunovEnergy_def] at hVk
    have hB0 : 0 ≤ ρ * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec k - pStar))‖ ^ 2 := by
      positivity
    have hsq : ‖lam k - lamStar‖ ^ 2 ≤ ρ * V₀ := by
      have h1 : (1 / ρ) * ‖lam k - lamStar‖ ^ 2 ≤ V₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
      rw [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at h2
      exact h2
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hsq
  have hcomp : IsCompact (Metric.closedBall lamStar R) := isCompact_closedBall lamStar R
  obtain ⟨lamLim, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem_ball
  have hlamLim_sad := qadmm_cluster_is_saddle hρ hf_conv hf_bot ⟨q₀, hq₀⟩
    hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hsad hφ_mono hφ_lim
  have hcluster_eq : ∀ {ψ : ℕ → ℕ} {μ : QVec p},
      StrictMono ψ → Tendsto (fun j ↦ lam (ψ j)) atTop (𝓝 μ) → μ = lamLim := by
    intro ψ μ hψ_mono hψ_lim
    have hμ_sad := qadmm_cluster_is_saddle hρ hf_conv hf_bot ⟨q₀, hq₀⟩
      hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hsad hψ_mono hψ_lim
    let V₁ : ℕ → ℝ := fun k ↦ qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamLim (pVec k) (lam k)
    let V₂ : ℕ → ℝ := fun k ↦ qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar μ (pVec k) (lam k)
    have hV₁_anti : Antitone V₁ := antitone_nat_of_succ_le
      (qadmm_ergodic_and_lyapunov_convergence hρ hf_conv hf_bot ⟨q₀, hq₀⟩
        hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hlamLim_sad).2
    have hV₂_anti : Antitone V₂ := antitone_nat_of_succ_le
      (qadmm_ergodic_and_lyapunov_convergence hρ hf_conv hf_bot ⟨q₀, hq₀⟩
        hg_conv hg_bot ⟨p₀, hp₀⟩ htraj hμ_sad).2
    have hV₁_bdd : BddBelow (Set.range V₁) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only [V₁]; rw [qadmmLyapunovEnergy_def]; positivity⟩
    have hV₂_bdd : BddBelow (Set.range V₂) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only [V₂]; rw [qadmmLyapunovEnergy_def]; positivity⟩
    have hdiff_lim :=
      (tendsto_atTop_ciInf hV₁_anti hV₁_bdd).sub (tendsto_atTop_ciInf hV₂_anti hV₂_bdd)
    have hdiff_eq : ∀ k : ℕ,
        V₁ k - V₂ k = (1 / ρ) * (2 * ⟪lam k, μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2) := by
      intro k
      dsimp only [V₁, V₂]
      rw [qadmmLyapunovEnergy_def, qadmmLyapunovEnergy_def,
        norm_sub_sq_real (lam k) lamLim, norm_sub_sq_real (lam k) μ, inner_sub_right]
      ring
    have h1 := (hdiff_lim.comp hφ_mono.tendsto_atTop).congr fun j ↦ hdiff_eq (φ j)
    have h2 := (hdiff_lim.comp hψ_mono.tendsto_atTop).congr fun j ↦ hdiff_eq (ψ j)
    have h1' : Tendsto (fun j ↦
        (1 / ρ) * (2 * ⟪lam (φ j), μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2))
        atTop (𝓝 ((1 / ρ) * (2 * ⟪lamLim, μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul (hφ_lim.inner tendsto_const_nhds)).add tendsto_const_nhds).sub
          tendsto_const_nhds)
    have h2' : Tendsto (fun j ↦
        (1 / ρ) * (2 * ⟪lam (ψ j), μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2))
        atTop (𝓝 ((1 / ρ) * (2 * ⟪μ, μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul (hψ_lim.inner tendsto_const_nhds)).add tendsto_const_nhds).sub
          tendsto_const_nhds)
    have heq_lim :
        (1 / ρ) * (2 * ⟪lamLim, μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2) =
          (1 / ρ) * (2 * ⟪μ, μ - lamLim⟫ + ‖lamLim‖ ^ 2 - ‖μ‖ ^ 2) :=
      (tendsto_nhds_unique h1' h1).trans (tendsto_nhds_unique h2 h2')
    have hnorm0 : ‖μ - lamLim‖ ^ 2 = 0 := by
      have hmul := congrArg (ρ * ·) heq_lim
      rw [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul,
        ← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at hmul
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith
    have hsq0 : ‖μ - lamLim‖ = 0 := by nlinarith [norm_nonneg (μ - lamLim)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hsq0)
  refine ⟨lamLim, hlamLim_sad, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (lam k) lamLim := fun N ↦ hnot N
  choose next hnext_ge hnext_dist using hex
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hnext_ge (ψ k + 1))
  have hψ_mem : ∀ j : ℕ, lam (ψ j) ∈ Metric.closedBall lamStar R := fun j ↦ hmem_ball (ψ j)
  obtain ⟨μ, _, χ, hχ_mono, hχ_lim⟩ := hcomp.tendsto_subseq hψ_mem
  have hμ_eq : μ = lamLim := hcluster_eq (hψ_mono.comp hχ_mono) hχ_lim
  rw [hμ_eq] at hχ_lim
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hχ_lim ε hε
  have hdist_lt : dist (lam (ψ (χ J))) lamLim < ε := hJ J le_rfl
  have hdist_ge : ε ≤ dist (lam (ψ (χ J))) lamLim := by
    cases hchi : χ J with
    | zero => simpa [ψ, hchi] using hnext_dist 0
    | succ m => simpa [ψ, hchi] using hnext_dist (ψ m + 1)
  linarith

/-- **Asymptotic dual convergence when the saddle multiplier is unique (Section V-D, bullet 3)**:
if `lamStar` is the unique dual multiplier pairing with `(qStar, pStar)` as a saddle point,
then `lam k → lamStar` as `k → ∞`. -/
theorem qadmm_dual_convergence_unique {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar)
    (huniq : ∀ μ : QVec p,
      IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar μ → μ = lamStar) :
    Tendsto lam atTop (𝓝 lamStar) := by
  obtain ⟨lamLim, hlim_sad, hlim_tend⟩ :=
    qadmm_dual_convergence hρ hf_conv hf_bot hf_dom hg_conv hg_bot hg_dom htraj hsad
  rwa [huniq lamLim hlim_sad] at hlim_tend

/-- **Full asymptotic Q-ADMM convergence theorem (Section V-D, lines 1212–1222)**:
for extended-real objectives `f, g` under properness and epigraphical convexity, combines
residual convergence, objective convergence, and dual convergence to a saddle multiplier
`(qStar, pStar, lamLim)`. -/
theorem qadmm_asymptotic_convergence {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p}
    (htraj : IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam)
    {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    Tendsto (fun k ↦ qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q k) (pVec k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (f (q k)).toReal + (g (pVec k)).toReal)
        atTop (𝓝 ((f qStar).toReal + (g pStar).toReal)) ∧
      ∃ lamLim : QVec p,
        IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamLim ∧
        Tendsto lam atTop (𝓝 lamLim) :=
  let hpr := qadmm_asymptotic_primal_convergence hρ hf_conv hf_bot hf_dom hg_conv hg_bot hg_dom
    htraj hsad
  ⟨hpr.2.2.1, hpr.2.2.2.1,
    qadmm_dual_convergence hρ hf_conv hf_bot hf_dom hg_conv hg_bot hg_dom htraj hsad⟩

/-- **Primal optimality at a quaternion saddle point (Section V-D, line 1220)**:
for any saddle point `(qStar, pStar, lamStar)` of `qadmmLagrangian` with proper `f, g`, the
limit `(f qStar).toReal + (g pStar).toReal` equals the constrained optimal value of
`eq:admmQuaternionGeneric`, i.e., `qadmmResidual ... qStar pStar = 0` and
`(((f qStar).toReal + (g pStar).toReal : ℝ) : EReal) ≤ f q + g pVec` for every feasible
`(q, pVec)`. -/
theorem IsQuatAdmmSaddlePoint.primal_optimal {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ p₀, g p₀ ≠ ⊤)
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar = 0 ∧
      ∀ (q : QVec n) (pVec : QVec m),
        qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec = 0 →
        (((f qStar).toReal + (g pStar).toReal : ℝ) : EReal) ≤ f q + g pVec := by
  obtain ⟨q₀, hq₀⟩ := hf_dom
  obtain ⟨p₀, hp₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨q₀, p₀, hq₀, hp₀⟩
  refine ⟨hpf.2.2.2.2, fun q pVec hfeas ↦ ?_⟩
  have hle := (isQuatAdmmSaddlePoint_iff.mp hsad).2 q pVec
  rw [qadmmLagrangian_of_feasible f g hpf.2.2.2.2 lamStar,
    qadmmLagrangian_of_feasible f g hfeas lamStar,
    ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_add] at hle
  exact hle

/-! ### Section V-D counterexample: dual non-uniqueness -/

/-- **Counterexample (Section V-D, line 1221)**: for `p = 2`, `n = m = 1`, `ρ = 1`,
`f(q) = ‖q‖²`, `g(p) = ‖p‖²`, `A₁ = Matrix.of ![ ![1], ![0] ]` (`[1, 0]ᵀ`),
`B₁ = Matrix.of ![ ![-1], ![0] ]` (`[-1, 0]ᵀ`), `c = 0`, the standing
assumptions of Section V-D hold at the saddle point `(0, 0, 0)`, yet the exact Q-ADMM trajectory
initialized at `pVec 0 = 0`, `lam 0 = WithLp.toLp 2 ![0, 1]` stays constant at `lam k = ![0, 1]`
and converges to the distinct saddle multiplier `![0, 1] ≠ 0` rather than `0`. -/
theorem erratum_sectionVD_dual_nonuniqueness_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 1) ℍ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B₁ : Matrix (Fin 2) (Fin 1) ℍ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
    let f : QVec 1 → EReal := fun u ↦ ((‖u‖ ^ 2 : ℝ) : EReal)
    let g : QVec 1 → EReal := fun w ↦ ((‖w‖ ^ 2 : ℝ) : EReal)
    let lam₀ : QVec 2 := WithLp.toLp 2 fun i ↦ if i = 0 then (0 : ℍ) else 1
    let q : ℕ → QVec 1 := fun _ ↦ 0
    let pVec : ℕ → QVec 1 := fun _ ↦ 0
    let lam : ℕ → QVec 2 := fun _ ↦ lam₀
    Convex ℝ {w : QVec 1 × ℝ | f w.1 ≤ (w.2 : EReal)} ∧ LowerSemicontinuous f ∧
      (∀ u, f u ≠ ⊥) ∧ (∃ q₀, f q₀ ≠ ⊤) ∧
      Convex ℝ {w : QVec 1 × ℝ | g w.1 ≤ (w.2 : EReal)} ∧ LowerSemicontinuous g ∧
      (∀ w, g w ≠ ⊥) ∧ (∃ p₀, g p₀ ≠ ⊤) ∧
      IsQuatAdmmTraj f g A₁ 0 0 0 B₁ 0 0 0 0 1 q pVec lam ∧
      IsQuatAdmmSaddlePoint f g A₁ 0 0 0 B₁ 0 0 0 0 0 0 0 ∧
      IsQuatAdmmSaddlePoint f g A₁ 0 0 0 B₁ 0 0 0 0 0 0 lam₀ ∧
      Tendsto lam atTop (𝓝 lam₀) ∧ ¬ Tendsto lam atTop (𝓝 0) := by
  intro A₁ B₁ f g lam₀ q pVec lam
  have hres0 : ∀ (u w : QVec 1),
      qadmmResidual A₁ 0 0 0 B₁ 0 0 0 0 u w =
        WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u 0 - w 0 else 0 := by
    intro u w
    ext i : 1
    fin_cases i
    · simp [A₁, B₁, widelyAffineMap_apply, sub_eq_add_neg]
    · simp [A₁, B₁, widelyAffineMap_apply]
  have hinner0 : ∀ (u w : QVec 1), ⟪lam₀, qadmmResidual A₁ 0 0 0 B₁ 0 0 0 0 u w⟫ = 0 := by
    intro u w
    rw [hres0, PiLp.inner_apply, Fin.sum_univ_two]
    simp [lam₀]
  have hA_inner0 : ∀ u : QVec 1,
      ⟪lam₀, WithLp.toLp 2 (widelyAffineMap A₁ 0 0 0 u)⟫ = 0 := by
    intro u
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [lam₀, A₁, widelyAffineMap_apply]
  have hB_inner0 : ∀ w : QVec 1,
      ⟪lam₀, WithLp.toLp 2 (widelyAffineMap B₁ 0 0 0 w)⟫ = 0 := by
    intro w
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [lam₀, B₁, widelyAffineMap_apply]
  have htraj : IsQuatAdmmTraj f g A₁ 0 0 0 B₁ 0 0 0 0 1 q pVec lam := by
    rw [isQuatAdmmTraj_iff]
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [isQuatAdmmXMin_iff]
      intro y
      rw [hA_inner0, hA_inner0, hres0, hres0]
      dsimp only [q, pVec, f]
      have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then (0 : QVec 1) 0 - (0 : QVec 1) 0 else 0) = 0 := by
        ext i : 1; simp
      rw [h0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        EReal.coe_zero, mul_zero, zero_add, add_zero]
      rw [← EReal.coe_add, EReal.coe_nonneg]
      positivity
    · rw [isQuatAdmmZMin_iff]
      intro w
      rw [hB_inner0, hB_inner0, hres0, hres0]
      dsimp only [q, pVec, g]
      have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then (0 : QVec 1) 0 - (0 : QVec 1) 0 else 0) = 0 := by
        ext i : 1; simp
      rw [h0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        EReal.coe_zero, mul_zero, zero_add, add_zero]
      rw [← EReal.coe_add, EReal.coe_nonneg]
      positivity
    · rw [qadmmDualUpdate_def, hres0]
      dsimp only [lam, q, pVec]
      ext i : 1
      fin_cases i <;> simp [lam₀]
  have hsad0 :
      IsQuatAdmmSaddlePoint f g A₁ 0 0 0 B₁ 0 0 0 0 0 0 0 := by
    rw [isQuatAdmmSaddlePoint_iff]
    refine ⟨fun l ↦ ?_, fun x z ↦ ?_⟩
    · rw [qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp),
        qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp)]
    · rw [qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp),
        qadmmLagrangian_def]
      dsimp only [f, g]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        EReal.coe_zero, add_zero, inner_zero_left]
      rw [← EReal.coe_add, EReal.coe_nonneg]
      positivity
  have hsad_lam0 :
      IsQuatAdmmSaddlePoint f g A₁ 0 0 0 B₁ 0 0 0 0 0 0 lam₀ := by
    rw [isQuatAdmmSaddlePoint_iff]
    refine ⟨fun l ↦ ?_, fun x z ↦ ?_⟩
    · rw [qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp),
        qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp)]
    · rw [qadmmLagrangian_of_feasible f g (by rw [hres0]; ext i : 1; simp),
        qadmmLagrangian_def, hinner0]
      dsimp only [f, g]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        EReal.coe_zero, add_zero]
      rw [← EReal.coe_add, EReal.coe_nonneg]
      positivity
  have hnot_lim0 : ¬ Tendsto lam atTop (𝓝 0) := by
    intro h0
    have hlam_eq : lam₀ = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    have h1 := congrFun (congrArg WithLp.ofLp hlam_eq) 1
    simp [lam₀] at h1
  let fR : QVec 1 → ℝ := fun u ↦ ‖u‖ ^ 2
  have hfR_conv : ConvexOn ℝ Set.univ fR := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    simpa [fR, smul_eq_mul] using hsq1.trans hsq2
  have hf_conv : Convex ℝ {w : QVec 1 × ℝ | f w.1 ≤ (w.2 : EReal)} := by
    have heq : {w : QVec 1 × ℝ | f w.1 ≤ (w.2 : EReal)} =
        {w : QVec 1 × ℝ | w.1 ∈ Set.univ ∧ fR w.1 ≤ w.2} := by
      ext w
      dsimp only [f, fR]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
    rw [heq]
    exact hfR_conv.convex_epigraph
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous
  exact ⟨hf_conv, hf_lsc, fun u ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩,
    hf_conv, hf_lsc, fun w ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩,
    htraj, hsad0, hsad_lam0, tendsto_const_nhds, hnot_lim0⟩

/-! ### Section V-E: Indicator projection `q`-update (`q - p = 0`) -/

/-- **Scaled Q-ADMM `q`-update for `f = charIndicator C` as nearest-point projection
(Section V-E, lines 1240–1244)**: for nonempty closed convex `C : Set (QVec n)` and `0 < ρ`,
`IsScaledQuatAdmmXMin (charIndicator C) 1 0 0 0 (-1) 0 0 0 0 ρ pVec u q` (and equivalently
minimizing `charIndicator C y + (ρ / 2) ‖y - p + u‖₂²` or `‖y - p + u‖₂²` over `y ∈ C`)
holds iff `q = Metric.nearestPointProj C (p - u)`, which equals `prox_{τ ι_C}(p - u)` with
`τ = 1 / ρ`. -/
theorem isScaledQuatAdmmQMin_charIndicator_iff_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (pVec u q : QVec n) :
    (IsScaledQuatAdmmXMin (VariationalAnalysis.charIndicator C)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u q ↔
      q = Metric.nearestPointProj C (pVec - u)) ∧
      (IsMinOn
          (fun y : QVec n ↦
            VariationalAnalysis.charIndicator C y + (((ρ / 2) * ‖y - pVec + u‖ ^ 2 : ℝ) : EReal))
          Set.univ q ↔ q = Metric.nearestPointProj C (pVec - u)) ∧
      ((q ∈ C ∧ IsMinOn (fun y : QVec n ↦ ‖y - pVec + u‖ ^ 2) C q) ↔
        q = Metric.nearestPointProj C (pVec - u)) ∧
      VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C)
          ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - u) =
        Metric.nearestPointProj C (pVec - u) := by
  let τ : ℝ≥0 := ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (div_pos zero_lt_one hρ)
  have hprox_proj :
      VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ (pVec - u) =
        Metric.nearestPointProj C (pVec - u) :=
    proximalOp_charIndicator_eq_nearestPointProj hC_ne hC_closed hC_conv hτ (pVec - u)
  have hdom : ∃ q₀ : QVec n, VariationalAnalysis.charIndicator C q₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := hC_ne
    ⟨z₀, by rw [VariationalAnalysis.charIndicator_of_mem hz₀]; simp⟩
  have hxmin :
      IsScaledQuatAdmmXMin (VariationalAnalysis.charIndicator C)
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u q ↔
        q = Metric.nearestPointProj C (pVec - u) := by
    rw [isScaledQuatAdmmXMin_sub_iff_eq_proximalOp hρ
      (VariationalAnalysis.charIndicator_ne_bot C) hdom
      (convex_epigraph_charIndicator hC_conv) (lowerSemicontinuous_charIndicator hC_closed),
      hprox_proj]
  have hfirst :
      IsMinOn
        (fun y : QVec n ↦
          VariationalAnalysis.charIndicator C y + (((ρ / 2) * ‖y - pVec + u‖ ^ 2 : ℝ) : EReal))
        Set.univ q ↔ q = Metric.nearestPointProj C (pVec - u) := by
    rw [← hxmin, isMinOn_univ_iff, isScaledQuatAdmmXMin_iff]
    refine forall_congr' fun y ↦ ?_
    rw [qadmmResidual_eq_sub, qadmmResidual_eq_sub]
  have hsecond :
      (q ∈ C ∧ IsMinOn (fun y : QVec n ↦ ‖y - pVec + u‖ ^ 2) C q) ↔
        q = Metric.nearestPointProj C (pVec - u) := by
    rw [← hfirst, isMinOn_univ_iff]
    constructor
    · rintro ⟨hqC, hmin⟩ y
      by_cases hyC : y ∈ C
      · rw [VariationalAnalysis.charIndicator_of_mem hqC,
          VariationalAnalysis.charIndicator_of_mem hyC, zero_add, zero_add, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (hmin hyC) (by positivity)
      · rw [VariationalAnalysis.charIndicator_of_notMem hyC, EReal.top_add_coe]
        exact le_top
    · intro hmin
      have hqC : q ∈ C := by
        by_contra hq_not
        obtain ⟨y₀, hy₀⟩ := hC_ne
        have hle := hmin y₀
        rw [VariationalAnalysis.charIndicator_of_notMem hq_not,
          VariationalAnalysis.charIndicator_of_mem hy₀, EReal.top_add_coe, zero_add] at hle
        exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)
      refine ⟨hqC, fun y hyC ↦ ?_⟩
      have hle := hmin y
      rw [VariationalAnalysis.charIndicator_of_mem hqC,
        VariationalAnalysis.charIndicator_of_mem hyC, zero_add, zero_add,
        EReal.coe_le_coe_iff] at hle
      exact (mul_le_mul_iff_right₀ (by positivity)).mp hle
  exact ⟨hxmin, hfirst, hsecond, hprox_proj⟩

/-- **Unscaled Q-ADMM `q`-update for `f = charIndicator C` as nearest-point projection
(Section V-E, lines 1240–1244)**: for nonempty closed convex `C : Set (QVec n)` and `0 < ρ`,
`IsQuatAdmmXMin (charIndicator C) 1 0 0 0 (-1) 0 0 0 0 ρ pVec lam q` (and equivalently
minimizing `charIndicator C y + ⟪lam, y⟫ + (ρ / 2) ‖y - p‖₂²`) holds iff
`q = Metric.nearestPointProj C (p - (1 / ρ) • lam)`. -/
theorem isQuatAdmmQMin_charIndicator_iff_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (pVec lam q : QVec n) :
    (IsQuatAdmmXMin (VariationalAnalysis.charIndicator C)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam q ↔
      q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam)) ∧
      (IsMinOn
          (fun y : QVec n ↦
            VariationalAnalysis.charIndicator C y +
              ((⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2 : ℝ) : EReal))
          Set.univ q ↔
        q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam)) := by
  have hxmin :
      IsQuatAdmmXMin (VariationalAnalysis.charIndicator C)
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam q ↔
        q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam) := by
    rw [isQuatAdmmXMin_iff_scaled hρ.ne',
      (isScaledQuatAdmmQMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ
        pVec ((1 / ρ) • lam) q).1]
  have hmin :
      IsMinOn
          (fun y : QVec n ↦
            VariationalAnalysis.charIndicator C y +
              ((⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2 : ℝ) : EReal))
          Set.univ q ↔
        q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam) := by
    have hscaled := (isScaledQuatAdmmQMin_charIndicator_iff_nearestPointProj
      hC_ne hC_closed hC_conv hρ pVec ((1 / ρ) • lam) q).2.1
    have hquad : ∀ y : QVec n,
        (ρ / 2) * ‖y - pVec + (1 / ρ) • lam‖ ^ 2 =
          ⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2 +
            ((1 / (2 * ρ)) * ‖lam‖ ^ 2 - ⟪lam, pVec⟫) := fun y ↦ by
      rw [show y - pVec + (1 / ρ) • lam = (y - pVec) + (1 / ρ) • lam by rfl,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
        real_inner_smul_right, inner_sub_left, real_inner_comm y lam, real_inner_comm pVec lam]
      field_simp [hρ.ne']
      ring
    rw [← hscaled, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun y ↦ ?_
    have hconst_q :
        ((⟪lam, q⟫ + (ρ / 2) * ‖q - pVec‖ ^ 2 : ℝ) : EReal) +
          (((1 / (2 * ρ)) * ‖lam‖ ^ 2 - ⟪lam, pVec⟫ : ℝ) : EReal) =
        (((ρ / 2) * ‖q - pVec + (1 / ρ) • lam‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, hquad q]
    have hconst_y :
        ((⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2 : ℝ) : EReal) +
          (((1 / (2 * ρ)) * ‖lam‖ ^ 2 - ⟪lam, pVec⟫ : ℝ) : EReal) =
        (((ρ / 2) * ‖y - pVec + (1 / ρ) • lam‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, hquad y]
    constructor
    · intro hle
      rw [← hconst_q, ← hconst_y, ← add_assoc, ← add_assoc]
      exact add_le_add hle le_rfl
    · intro hle
      rw [← hconst_q, ← hconst_y, ← add_assoc, ← add_assoc] at hle
      have hsub :=
        add_le_add hle (le_refl ((-((1 / (2 * ρ)) * ‖lam‖ ^ 2 - ⟪lam, pVec⟫) : ℝ) : EReal))
      simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using hsub
  exact ⟨hxmin, hmin⟩

/-- **Augmented Lagrangian Q-ADMM `q`-update for `f = charIndicator C` (`q - p = 0`)**:
whenever `g pVec` is finite (`g pVec ≠ ⊥ ∧ g pVec ≠ ⊤`), `q` minimizes the augmented Lagrangian
`qadmmAugLagrangian (charIndicator C) g 1 0 0 0 (-1) 0 0 0 0 ρ · pVec lam` over `QVec n` iff
`q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam)`. -/
theorem qadmmAugLagrangian_qMin_charIndicator_iff_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {g : QVec n → EReal} {ρ : ℝ} (hρ : 0 < ρ) {pVec : QVec n}
    (hg_bot : g pVec ≠ ⊥) (hg_top : g pVec ≠ ⊤) (lam q : QVec n) :
    (∀ y : QVec n,
      qadmmAugLagrangian (VariationalAnalysis.charIndicator C) g
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q pVec lam ≤
        qadmmAugLagrangian (VariationalAnalysis.charIndicator C) g
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ y pVec lam) ↔
      q = Metric.nearestPointProj C (pVec - (1 / ρ) • lam) := by
  let c₀ : ℝ := (g pVec).toReal - ⟪lam, pVec⟫
  have hgp : g pVec = ((g pVec).toReal : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
  have heq : ∀ y : QVec n,
      qadmmAugLagrangian (VariationalAnalysis.charIndicator C) g
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ y pVec lam =
        VariationalAnalysis.charIndicator C y +
          ((⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2 : ℝ) : EReal) + (c₀ : EReal) := by
    intro y
    rw [qadmmAugLagrangian_eq, qadmmResidual_eq_sub, inner_sub_right, hgp, add_assoc]
    have hreal :
        (g pVec).toReal + (⟪lam, y⟫ - ⟪lam, pVec⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2) =
          (⟪lam, y⟫ + (ρ / 2) * ‖y - pVec‖ ^ 2) + c₀ := by
      dsimp only [c₀]
      ring
    rw [← EReal.coe_add, hreal, EReal.coe_add, ← add_assoc]
  rw [← (isQuatAdmmQMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ pVec lam q).2,
    isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [heq q, heq y]
  constructor
  · intro hle
    have hsub := add_le_add hle (le_refl ((-c₀ : ℝ) : EReal))
    simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using hsub
  · intro hle
    exact add_le_add hle le_rfl

end

end Papers.arxiv_2102_02763
