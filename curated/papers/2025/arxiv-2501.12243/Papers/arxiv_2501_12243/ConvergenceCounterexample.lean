module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12243.RegretBounds

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to Unconditioned O(√T) Regret and Intended-Domain Non-Vacuity

Formalization under standard Lean axioms of:
1. Compiling counterexamples (`focus_regret_bound_counterexample` for unprojected FOCUS,
   `projectedFocus_regret_bound_counterexample` for box-projected FOCUS, and
   `convexProjectedFocus_regret_bound_counterexample` for general convex-projected FOCUS)
   demonstrating on `EuclideanSpace ℝ (Fin 1)` over `[0, 1]` with `T = 49` that the unconditioned
   `O(√T)` regret bound claimed in Theorem 4.2 and Theorem C.3 of
   `FOCUS.tex` (`arXiv:2501.12243v1`) fails when the diagonal
   preconditioning weights `focusPrecondWeight` are non-monotone.
2. Multi-step (`T = 3`) non-degenerate intended-domain witnesses (`exists_focus_regret_nonvacuous`
   and `exists_convexProjectedFocus_regret_nonvacuous`)
   on `EuclideanSpace ℝ (Fin 2)` with strictly positive parameters `cfg ∈ (0, 1)^6` and strictly
   increasing preconditioning weights `w 1 < w 2 < w 3` showing that all hypotheses of
   `focus_regret_bound_of_monotone_weights`, `projectedFocus_regret_bound_of_monotone_weights`, and
   `convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed` (including on a non-box
   closed bounded convex disk) are jointly consistent and non-vacuous over nontrivial horizons
   `T ≥ 2`.

## Main declarations

- `Papers.arxiv_2501_12243.focus_regret_bound_counterexample`
- `Papers.arxiv_2501_12243.projectedFocus_regret_bound_counterexample`
- `Papers.arxiv_2501_12243.convexProjectedFocus_regret_bound_counterexample`
- `Papers.arxiv_2501_12243.exists_focus_regret_nonvacuous`
- `Papers.arxiv_2501_12243.exists_convexProjectedFocus_regret_nonvacuous`

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`), Section 4
Theorem 4.2 (`FOCUS.tex:308–316`) and Appendix C Theorem C.3 (eq. (18) at
`FOCUS.tex:668–673`).

## Formalization Notes

Documents and verifies the exact counterexample and intended-domain non-vacuity recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_12243

open Optimization

section CounterexamplesAndWitnesses

private noncomputable def ceCfg : FocusParams :=
  { lr := 1 / 2
    beta1 := 1 / 100
    beta2 := 1 / 2
    gamma := 1 / 1000
    lambdaBeta := 1 / 10
    lambdaGamma := 1 / 10 }

private lemma ceCfg_isAdmissible : ceCfg.IsAdmissible := by
  rw [FocusParams.isAdmissible_iff]
  norm_num [ceCfg]

private noncomputable def ceLoss (t : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (if t % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ)) * θ 0

private lemma ceLoss_convexOn (t : ℕ) : ConvexOn ℝ Set.univ (ceLoss t) := by
  let c : ℝ := if t % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ)
  let Llin : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun θ ↦ c * θ 0
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  have heq : ceLoss t = ⇑Llin := rfl
  rw [heq]
  exact Llin.convexOn convex_univ

private lemma ceLoss_hasGradientAt (t : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (ceLoss t)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦
        if t % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ)))
      θ := by
  let c : ℝ := if t % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ)
  let Lclm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have heq : ceLoss t = ⇑Lclm := by
    ext x
    change c * x 0 = c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x
    rfl
  have hd : HasFDerivAt (ceLoss t) Lclm θ := by
    rw [heq]
    exact Lclm.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
  change (h 0) * c = c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) h
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) h = h 0 := rfl
  rw [hp, mul_comm]

private lemma ceLoss_gradient (t : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (ceLoss t) θ =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if t % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ)) :=
  (ceLoss_hasGradientAt t θ).gradient

private lemma ceLoss_gradient_abs_le (t : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    |gradient (ceLoss t) θ i| ≤ 1 := by
  rw [ceLoss_gradient]
  dsimp only
  split_ifs <;> norm_num

private noncomputable def ceAltSeq : ℕ → ℝ
  | 0 => 99 / 100
  | n + 1 =>
    ceAltSeq n - (1 / (2 * Real.sqrt (n + 1 : ℕ))) *
      (if (n + 1) % 2 = 1 then (1 : ℝ) else -1)

private lemma ceAltSeq_two_mul (k : ℕ) :
    49 / 100 < ceAltSeq (2 * k) ∧ ceAltSeq (2 * k) ≤ 99 / 100 ∧
      49 / 100 ≤ ceAltSeq (2 * k + 1) ∧ ceAltSeq (2 * k + 1) < 99 / 100 := by
  induction k with
  | zero =>
    have h1 : ceAltSeq 1 = 49 / 100 := by
      simp [ceAltSeq]
      norm_num
    rw [mul_zero, zero_add, h1]
    norm_num [ceAltSeq]
  | succ k ih =>
    rcases ih with ⟨h0_lo, h0_hi, h1_lo, h1_hi⟩
    have h2k2 : ceAltSeq (2 * (k + 1)) =
        ceAltSeq (2 * k + 1) + 1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ceAltSeq]
      have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
      simp only [hmod, Nat.reduceEqDiff, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]
    have h2k3 : ceAltSeq (2 * (k + 1) + 1) =
        ceAltSeq (2 * k + 1) +
          (1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) -
            1 / (2 * Real.sqrt ((2 * k + 3 : ℕ) : ℝ))) := by
      rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega, ceAltSeq]
      have hmod : (2 * (k + 1) + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, mul_one, h2k2]
      rw [show (2 * (k + 1) : ℕ) = 2 * k + 2 by omega,
        show (2 * k + 2 + 1 : ℕ) = 2 * k + 3 by omega]
      ring
    have h2k2_alt : ceAltSeq (2 * (k + 1)) =
        ceAltSeq (2 * k) -
          (1 / (2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) -
            1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ))) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ceAltSeq, ceAltSeq]
      have hmod1 : (2 * k + 1) % 2 = 1 := by omega
      have hmod2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
      simp only [hmod1, ↓reduceIte, mul_one, hmod2, Nat.reduceEqDiff, mul_neg, sub_neg_eq_add]
      rw [show (2 * k + 1 + 1 : ℕ) = 2 * k + 2 by omega]
      ring
    have hs2_pos : 0 < Real.sqrt ((2 * k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs1_lt : Real.sqrt ((2 * k + 1 : ℕ) : ℝ) < Real.sqrt ((2 * k + 2 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 2))
    have hs2_lt : Real.sqrt ((2 * k + 2 : ℕ) : ℝ) < Real.sqrt ((2 * k + 3 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast (by omega : 2 * k + 2 < 2 * k + 3))
    have hs1_pos : 0 < Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hinv12 : 1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) <
        1 / (2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hinv23 : 1 / (2 * Real.sqrt ((2 * k + 3 : ℕ) : ℝ)) <
        1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h2k2]
      have hpos : 0 < 1 / (2 * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) := by positivity
      linarith
    · rw [h2k2_alt]
      linarith
    · rw [h2k3]
      linarith
    · rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega, ceAltSeq]
      have hmod : (2 * (k + 1) + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, mul_one]
      have hpos : 0 < 1 / (2 * Real.sqrt ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by positivity
      have hle_hi : ceAltSeq (2 * (k + 1)) ≤ 99 / 100 := by
        rw [h2k2_alt]; linarith
      linarith

private lemma ceAltSeq_bounds (n : ℕ) :
    49 / 100 ≤ ceAltSeq n ∧ ceAltSeq n ≤ 99 / 100 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    have h := ceAltSeq_two_mul k
    exact ⟨h.1.le, h.2.1⟩
  · have h := ceAltSeq_two_mul k
    exact ⟨h.2.2.1, h.2.2.2.le⟩

private lemma ce_rollout_interior_and_proj_eq :
    let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (99 / 100 : ℝ))
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let F : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}
    let grad := lossGradOracle ceLoss
    (∀ t : ℕ,
      48 / 100 ≤ (focusOcoRollout ceCfg grad t θ₁).params 0 ∧
        (focusOcoRollout ceCfg grad t θ₁).params 0 ≤ 1) ∧
    (∀ t : ℕ,
      projectedFocusOcoRollout ceCfg a b grad t θ₁ = focusOcoRollout ceCfg grad t θ₁) ∧
    (∀ t : ℕ,
      convexProjectedFocusOcoRollout ceCfg F grad t θ₁ =
        focusOcoRollout ceCfg grad t θ₁) := by
  dsimp only
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (99 / 100 : ℝ))
  let a : Fin 1 → ℝ := fun _ ↦ 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}
  let grad := lossGradOracle ceLoss
  have hm_bound : ∀ t : ℕ, |(focusOcoRollout ceCfg grad t θ₁).firstMoment 0| ≤ 1 := by
    intro t
    exact abs_focusRollout_init_firstMoment_le ceCfg 0 (focusOcoStepSize ceCfg) grad t θ₁ 0 1
      ceCfg_isAdmissible zero_le_one
      (fun k _ _ ↦ by simpa [grad, lossGradOracle_apply] using ceLoss_gradient_abs_le k _ 0)
  have hsign_m : ∀ k : ℕ,
      Real.sign ((focusOcoRollout ceCfg grad (k + 1) θ₁).firstMoment 0) =
        if (k + 1) % 2 = 1 then (1 : ℝ) else -1 := by
    intro k
    rw [focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step]
    have hgrad_eq : grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params 0 =
        if (k + 1) % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ) := by
      simp [grad, lossGradOracle_apply, ceLoss_gradient]
    rw [hgrad_eq]
    have hm_prev := hm_bound k
    have hβ_nonneg : 0 ≤ focusBeta1At ceCfg (k + 1) :=
      focusBeta1At_nonneg ceCfg_isAdmissible.beta1_nonneg ceCfg_isAdmissible.lambdaBeta_nonneg _
    have hβ_le : focusBeta1At ceCfg (k + 1) ≤ 1 / 1000 := by
      rw [focusBeta1At_apply]
      have hpow : ceCfg.lambdaBeta ^ (k + 1) ≤ 1 / 10 := by
        calc
          ceCfg.lambdaBeta ^ (k + 1)
            = ceCfg.lambdaBeta ^ k * ceCfg.lambdaBeta := pow_succ _ _
          _ ≤ 1 * (1 / 10) := by
              have h1 : ceCfg.lambdaBeta ^ k ≤ 1 :=
                pow_le_one₀ ceCfg_isAdmissible.lambdaBeta_nonneg
                  ceCfg_isAdmissible.lambdaBeta_lt_one.le
              have h2 : ceCfg.lambdaBeta ≤ 1 / 10 := by norm_num [ceCfg]
              exact mul_le_mul h1 h2 ceCfg_isAdmissible.lambdaBeta_nonneg zero_le_one
          _ = 1 / 10 := one_mul _
      have hb1 : ceCfg.beta1 = 1 / 100 := rfl
      rw [hb1]
      nlinarith
    rcases abs_le.mp hm_prev with ⟨hm_lo, hm_hi⟩
    split_ifs with hmod
    · have hpos : 0 < focusBeta1At ceCfg (k + 1) *
          (focusOcoRollout ceCfg grad k θ₁).firstMoment 0 +
          (1 - focusBeta1At ceCfg (k + 1)) * 1 := by nlinarith
      exact Real.sign_of_pos hpos
    · have hneg : focusBeta1At ceCfg (k + 1) *
          (focusOcoRollout ceCfg grad k θ₁).firstMoment 0 +
          (1 - focusBeta1At ceCfg (k + 1)) * -(1 / 100 : ℝ) < 0 := by nlinarith
      exact Real.sign_of_neg hneg
  have hdiff_alt : ∀ t : ℕ,
      |(focusOcoRollout ceCfg grad t θ₁).params 0 - ceAltSeq t| ≤
        (1 / 1000 : ℝ) * ∑ s ∈ Finset.Icc 1 t, (1 / 10 : ℝ) ^ s := by
    intro t
    induction t with
    | zero =>
      simp [ceAltSeq, θ₁]
    | succ k ih =>
      rw [focusOcoRollout_succ, focusStep_params_eq_hat, focusOcoRollout_step]
      simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero]
      have hsign_k : Real.sign ((focusStep ceCfg 0 (focusOcoStepSize ceCfg (k + 1))
          (focusOcoRollout ceCfg grad k θ₁)
          (grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params)).firstMoment 0) =
          if (k + 1) % 2 = 1 then (1 : ℝ) else -1 := by
        simpa [focusOcoRollout_succ, focusOcoRollout_step] using hsign_m k
      rw [hsign_k, focusOcoStepSize_apply]
      have hlr : ceCfg.lr = 1 / 2 := rfl
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos k)
      have hη_le : (1 / 2 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hγ_eq : focusGammaAt ceCfg (k + 1) = (1 / 1000 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) := rfl
      set d_k : ℝ := (focusOcoRollout ceCfg grad k θ₁).params 0 -
        focusParamAvgHat ceCfg (focusStep ceCfg 0 (focusOcoStepSize ceCfg (k + 1))
          (focusOcoRollout ceCfg grad k θ₁)
          (grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params)) 0
      have hs_le : |Real.sign d_k| ≤ 1 := abs_sign_le_one d_k
      rw [ceAltSeq, Finset.sum_Icc_succ_top (by omega), mul_add]
      set xk := (focusOcoRollout ceCfg grad k θ₁).params 0
      set yk := ceAltSeq k
      set sg : ℝ := if (k + 1) % 2 = 1 then 1 else -1
      set ηk : ℝ := (1 / 2 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ)
      have hηk_nonneg : 0 ≤ ηk := by positivity
      rw [hlr]
      have hη_mul : (1 : ℝ) / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) = ηk := by
        simp only [ηk]; ring
      have hmul_eq :
          (1 / 2 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) * sg +
            (1 / 2 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (focusGammaAt ceCfg (k + 1) * Real.sign d_k) =
          ηk * (sg + focusGammaAt ceCfg (k + 1) * Real.sign d_k) := by
        change ηk * sg + ηk * (focusGammaAt ceCfg (k + 1) * Real.sign d_k) = _
        ring
      have hdk_eq :
          (xk -
            focusParamAvgHat ceCfg
              (focusStep ceCfg 0 ((1 / 2 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ))
                (focusOcoRollout ceCfg grad k θ₁)
                (grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params))
              0) = d_k := rfl
      rw [hdk_eq, hmul_eq, hη_mul]
      have hstep_diff :
          (xk - ηk * (sg + focusGammaAt ceCfg (k + 1) * Real.sign d_k)) - (yk - ηk * sg) =
            (xk - yk) - ηk * focusGammaAt ceCfg (k + 1) * Real.sign d_k := by
        ring
      calc
        |(xk - ηk * (sg + focusGammaAt ceCfg (k + 1) * Real.sign d_k)) - (yk - ηk * sg)|
          = |(xk - yk) - ηk * focusGammaAt ceCfg (k + 1) * Real.sign d_k| := by rw [hstep_diff]
        _ ≤ |xk - yk| + |ηk * focusGammaAt ceCfg (k + 1) * Real.sign d_k| := abs_sub _ _
        _ = |xk - yk| + ηk * |focusGammaAt ceCfg (k + 1)| * |Real.sign d_k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hηk_nonneg]
        _ = |xk - yk| + ηk * ((1 / 1000 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) * |Real.sign d_k| := by
            have hnn : 0 ≤ (1 / 1000 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) := by positivity
            rw [hγ_eq, abs_of_nonneg hnn]
        _ ≤ ((1 / 1000 : ℝ) * ∑ s ∈ Finset.Icc 1 k, (1 / 10 : ℝ) ^ s) +
              1 * ((1 / 1000 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) * 1 := by
            gcongr
        _ = (1 / 1000 : ℝ) *
              (∑ s ∈ Finset.Icc 1 k, (1 / 10 : ℝ) ^ s + (1 / 10 : ℝ) ^ (k + 1)) := by ring
  have hx_bounds : ∀ t : ℕ,
      48 / 100 ≤ (focusOcoRollout ceCfg grad t θ₁).params 0 ∧
        (focusOcoRollout ceCfg grad t θ₁).params 0 ≤ 1 := by
    intro t
    have hgeom : ∑ s ∈ Finset.Icc 1 t, (1 / 10 : ℝ) ^ s ≤ (1 / 10 : ℝ) / (1 - 1 / 10) :=
      sum_pow_Icc_le (by norm_num) (by norm_num) t
    have hda := abs_sub_le_iff.mp (hdiff_alt t)
    have halt := ceAltSeq_bounds t
    constructor <;> linarith
  have hproj_eq : ∀ t : ℕ,
      projectedFocusOcoRollout ceCfg a b grad t θ₁ = focusOcoRollout ceCfg grad t θ₁ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [projectedFocusOcoRollout_succ, focusOcoRollout_succ, ih, projectedFocusStep_def]
      dsimp only
      set unproj := focusStep ceCfg 0 (focusOcoStepSize ceCfg (k + 1))
        (focusOcoRollout ceCfg grad k θ₁)
        (grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params)
      have hunproj_mem : unproj.params ∈ {θ : Fin 1 → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} := by
        intro i
        fin_cases i
        have hx := hx_bounds (k + 1)
        have ha0 : a 0 = 0 := rfl
        have hb0 : b 0 = 1 := rfl
        have hu_eq : unproj = focusOcoRollout ceCfg grad (k + 1) θ₁ := by
          simp only [unproj, focusOcoRollout_succ]
        change a 0 ≤ unproj.params 0 ∧ unproj.params 0 ≤ b 0
        rw [ha0, hb0, hu_eq]
        exact ⟨by linarith [hx.1], hx.2⟩
      rw [boxClamp_eq_self hunproj_mem]
  have hm_ne_zero : ∀ k : ℕ, (focusOcoRollout ceCfg grad (k + 1) θ₁).firstMoment 0 ≠ 0 := by
    intro k hzero
    have hs := hsign_m k
    rw [hzero, Real.sign_zero] at hs
    split_ifs at hs <;> norm_num at hs
  have hconvex_proj_eq : ∀ t : ℕ,
      convexProjectedFocusOcoRollout ceCfg F grad t θ₁ = focusOcoRollout ceCfg grad t θ₁ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [convexProjectedFocusOcoRollout_succ, focusOcoRollout_succ, ih,
        convexProjectedFocusStep_def, focusOcoRollout_step]
      dsimp only
      set unproj := focusStep ceCfg 0 (focusOcoStepSize ceCfg (k + 1))
        (focusOcoRollout ceCfg grad k θ₁)
        (grad (k + 1) (focusOcoRollout ceCfg grad k θ₁).params)
      have hu_eq : unproj = focusOcoRollout ceCfg grad (k + 1) θ₁ := by
        simp only [unproj, focusOcoRollout_succ]
      have hunproj_mem : WithLp.toLp 2 unproj.params ∈ F := by
        have hx := hx_bounds (k + 1)
        change 0 ≤ unproj.params 0 ∧ unproj.params 0 ≤ 1
        rw [hu_eq]
        exact ⟨by linarith [hx.1], hx.2⟩
      have hw_pos : ∀ i : Fin 1,
          0 < |unproj.firstMoment i| /
            (2 * focusOcoStepSize ceCfg (k + 1) * (1 - focusBeta1At ceCfg (k + 1))) := by
        intro i
        fin_cases i
        have hm_pos : 0 < |unproj.firstMoment 0| := abs_pos.mpr (hu_eq ▸ hm_ne_zero k)
        have hη_pos : 0 < focusOcoStepSize ceCfg (k + 1) :=
          focusOcoStepSize_pos ceCfg_isAdmissible.lr_pos (Nat.succ_ne_zero k)
        have hβ_lt : focusBeta1At ceCfg (k + 1) < 1 :=
          focusBeta1At_lt_one ceCfg_isAdmissible _
        exact div_pos hm_pos (mul_pos (mul_pos two_pos hη_pos) (sub_pos.mpr hβ_lt))
      rw [convexWeightedProj_eq_self_of_pos hunproj_mem hw_pos]
  exact ⟨hx_bounds, hproj_eq, hconvex_proj_eq⟩

private lemma ce_unit_box_diam :
    ∀ x y : EuclideanSpace ℝ (Fin 1),
      (0 ≤ x 0 ∧ x 0 ≤ 1) → (0 ≤ y 0 ∧ y 0 ≤ 1) →
        ‖x - y‖ ≤ 1 ∧ ∀ i : Fin 1, |x i - y i| ≤ 1 := by
  intro x y hx hy
  have habs : |x 0 - y 0| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    have hsq : |x 0 - y 0| ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (x 0 - y 0)]) habs
    simpa [sq_abs] using hsq
  · fin_cases i
    exact habs

private lemma ce_regret_gt_bound {traj : ℕ → EuclideanSpace ℝ (Fin 1)}
    (htraj : ∀ t : ℕ,
      traj t 0 =
        (focusOcoRollout ceCfg (lossGradOracle ceLoss) (t - 1)
          (fun _ : Fin 1 ↦ (99 / 100 : ℝ))).params 0) :
    focusClaimedRegretBound ceCfg 1 1 1 1 49 < staticRegret ceLoss traj 0 49 := by
  have hx_bounds := ce_rollout_interior_and_proj_eq.1
  have hbound_val : focusClaimedRegretBound ceCfg 1 1 1 1 49 < 1165 / 100 := by
    rw [focusClaimedRegretBound_def]
    have h49 : Real.sqrt ((49 : ℕ) : ℝ) = 7 := by
      rw [show ((49 : ℕ) : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h49]
    norm_num [ceCfg]
  have hreg_ge : (1176 / 100 : ℝ) ≤ staticRegret ceLoss traj 0 49 := by
    rw [staticRegret_def]
    have hterm_ge : ∀ t ∈ Finset.Icc 1 49,
        (if t % 2 = 1 then (48 / 100 : ℝ) else -(1 / 100 : ℝ)) ≤
          ceLoss t (traj t) - ceLoss t 0 := by
      intro t _
      have hx := hx_bounds (t - 1)
      have htx := htraj t
      simp only [ceLoss, PiLp.zero_apply, mul_zero, sub_zero]
      rw [htx]
      split_ifs <;> linarith
    have hsum_lb :
        (∑ t ∈ Finset.Icc 1 49, if t % 2 = 1 then (48 / 100 : ℝ) else -(1 / 100 : ℝ)) =
          1176 / 100 := by
      norm_num [Finset.sum_Icc_succ_top]
    exact hsum_lb ▸ Finset.sum_le_sum hterm_ge
  linarith

private lemma ceLoss_sum_nonneg_of_zero_le {θ : EuclideanSpace ℝ (Fin 1)} (hθ0 : 0 ≤ θ 0) :
    ∑ t ∈ Finset.Icc 1 49, ceLoss t 0 ≤ ∑ t ∈ Finset.Icc 1 49, ceLoss t θ := by
  simp only [ceLoss, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [← Finset.sum_mul]
  have hsum_pos :
      0 ≤ ∑ x ∈ Finset.Icc 1 49, if x % 2 = 1 then (1 : ℝ) else -(1 / 100 : ℝ) := by
    norm_num [Finset.sum_Icc_succ_top]
  exact mul_nonneg hsum_pos hθ0

/-- Counterexample showing that `focusClaimedRegretBound` does not hold without weight monotonicity:
on `EuclideanSpace ℝ (Fin 1)` with convex feasible set `F = {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}` (`D = 1`,
`D_∞ = 1`), linear convex losses `L_t` with `‖∇L_t(θ)‖_∞ ≤ 1`, strictly positive admissible
hyperparameters `ceCfg ∈ (0, 1)^6`, unique minimizer `θ^* = 0 ∈ F`, and horizon `T = 49` (where all
iterates remain strictly inside `(0, 1)` so unprojected and box-projected FOCUS coincide), the
realized static regret strictly exceeds `focusClaimedRegretBound`. -/
theorem focus_regret_bound_counterexample :
    ∃ (d : ℕ) (cfg : FocusParams) (F : Set (EuclideanSpace ℝ (Fin d)))
      (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (θ₁ θStar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (GInf D DInf : ℝ),
      0 < d ∧ 0 < T ∧ 0 ≤ GInf ∧ 0 ≤ D ∧ 0 ≤ DInf ∧
        cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧ 0 < cfg.gamma ∧
        0 < cfg.lambdaBeta ∧ 0 < cfg.lambdaGamma ∧
        Convex ℝ F ∧ θ₁ ∈ F ∧ θStar ∈ F ∧
        (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D ∧ ∀ i : Fin d, |x i - y i| ≤ DInf) ∧
        (∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t)) ∧
        (∀ t, Differentiable ℝ (L t)) ∧
        (∀ t θ i, |gradient (L t) θ i| ≤ GInf) ∧
        (∀ θ ∈ F, ∑ t ∈ Finset.Icc 1 T, L t θStar ≤ ∑ t ∈ Finset.Icc 1 T, L t θ) ∧
        (∀ t ≤ T, focusOcoTraj cfg L θ₁ t ∈ F) ∧
        focusClaimedRegretBound cfg d GInf D DInf T <
          staticRegret L (focusOcoTraj cfg L θ₁) θStar T := by
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (99 / 100 : ℝ))
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  have hx_bounds := ce_rollout_interior_and_proj_eq.1
  refine ⟨1, ceCfg, F, ceLoss, θ₁, θStar, 49, 1, 1, 1,
    Nat.one_pos, by norm_num, zero_le_one, zero_le_one, zero_le_one,
    ceCfg_isAdmissible, by norm_num [ceCfg], by norm_num [ceCfg], by norm_num [ceCfg],
    by norm_num [ceCfg], by norm_num [ceCfg], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [F, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · simp [F, θ₁]; norm_num
  · simp [F, θStar]
  · intro x hx y hy
    exact ce_unit_box_diam x y hx hy
  · intro t _
    exact ceLoss_convexOn t
  · intro t θ
    exact (ceLoss_hasGradientAt t θ).differentiableAt
  · intro t θ i
    exact ceLoss_gradient_abs_le t θ i
  · intro θ hθ
    exact ceLoss_sum_nonneg_of_zero_le hθ.1
  · intro t _
    have hx := hx_bounds (t - 1)
    simp only [F, Set.mem_ofPred_eq, focusOcoTraj_apply]
    exact ⟨by linarith, hx.2⟩
  · exact ce_regret_gt_bound fun t ↦ by simp [focusOcoTraj_apply, θ₁]

/-- Box-projected variant of `focus_regret_bound_counterexample`: projecting onto the box
`[a, b] = [0, 1]` does not prevent the `O(√T)` failure when preconditioning weights decrease. -/
theorem projectedFocus_regret_bound_counterexample :
    ∃ (d : ℕ) (cfg : FocusParams) (a b : Fin d → ℝ)
      (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (θ₁ θStar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (GInf D DInf : ℝ),
      0 < d ∧ 0 < T ∧ 0 ≤ GInf ∧ 0 ≤ D ∧ 0 ≤ DInf ∧
        cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧ 0 < cfg.gamma ∧
        0 < cfg.lambdaBeta ∧ 0 < cfg.lambdaGamma ∧
        (∀ i : Fin d, a i ≤ θ₁ i ∧ θ₁ i ≤ b i) ∧
        (∀ i : Fin d, a i ≤ θStar i ∧ θStar i ≤ b i) ∧
        (∀ x y : EuclideanSpace ℝ (Fin d),
          (∀ i, a i ≤ x i ∧ x i ≤ b i) → (∀ i, a i ≤ y i ∧ y i ≤ b i) →
            ‖x - y‖ ≤ D ∧ ∀ i : Fin d, |x i - y i| ≤ DInf) ∧
        (∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t)) ∧
        (∀ t, Differentiable ℝ (L t)) ∧
        (∀ t θ i, |gradient (L t) θ i| ≤ GInf) ∧
        (∀ θ : EuclideanSpace ℝ (Fin d), (∀ i, a i ≤ θ i ∧ θ i ≤ b i) →
          ∑ t ∈ Finset.Icc 1 T, L t θStar ≤ ∑ t ∈ Finset.Icc 1 T, L t θ) ∧
        focusClaimedRegretBound cfg d GInf D DInf T <
          staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar T := by
  let a : Fin 1 → ℝ := fun _ ↦ 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (99 / 100 : ℝ))
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  have hproj_eq := ce_rollout_interior_and_proj_eq.2.1
  refine ⟨1, ceCfg, a, b, ceLoss, θ₁, θStar, 49, 1, 1, 1,
    Nat.one_pos, by norm_num, zero_le_one, zero_le_one, zero_le_one,
    ceCfg_isAdmissible, by norm_num [ceCfg], by norm_num [ceCfg], by norm_num [ceCfg],
    by norm_num [ceCfg], by norm_num [ceCfg], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; simp [a, b, θ₁]; norm_num
  · intro i; fin_cases i; simp [a, b, θStar]
  · intro x y hx hy
    exact ce_unit_box_diam x y (hx 0) (hy 0)
  · intro t _; exact ceLoss_convexOn t
  · intro t θ; exact (ceLoss_hasGradientAt t θ).differentiableAt
  · intro t θ i; exact ceLoss_gradient_abs_le t θ i
  · intro θ hθ
    exact ceLoss_sum_nonneg_of_zero_le (hθ 0).1
  · exact ce_regret_gt_bound fun t ↦ by
      simpa [projectedFocusOcoTraj_apply, θ₁] using
        congrArg (fun st ↦ st.params 0) (hproj_eq (t - 1))

/-- General convex-projected variant of `focus_regret_bound_counterexample`: diagonal-weighted
projection `convexWeightedProj` onto the compact convex feasible set
`F = {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}` does not prevent the `O(√T)` failure when preconditioning weights
decrease. -/
theorem convexProjectedFocus_regret_bound_counterexample :
    ∃ (d : ℕ) (cfg : FocusParams) (F : Set (EuclideanSpace ℝ (Fin d)))
      (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (θ₁ θStar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (GInf D DInf : ℝ),
      0 < d ∧ 0 < T ∧ 0 ≤ GInf ∧ 0 ≤ D ∧ 0 ≤ DInf ∧
        cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧ 0 < cfg.gamma ∧
        0 < cfg.lambdaBeta ∧ 0 < cfg.lambdaGamma ∧
        IsClosed F ∧ Convex ℝ F ∧ θ₁ ∈ F ∧ θStar ∈ F ∧
        (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D ∧ ∀ i : Fin d, |x i - y i| ≤ DInf) ∧
        (∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t)) ∧
        (∀ t, Differentiable ℝ (L t)) ∧
        (∀ t θ i, |gradient (L t) θ i| ≤ GInf) ∧
        (∀ θ ∈ F, ∑ t ∈ Finset.Icc 1 T, L t θStar ≤ ∑ t ∈ Finset.Icc 1 T, L t θ) ∧
        (∀ t : ℕ, convexProjectedFocusOcoTraj cfg F L θ₁ t ∈ F) ∧
        focusClaimedRegretBound cfg d GInf D DInf T <
          staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T := by
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (99 / 100 : ℝ))
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  have hconvex_eq := ce_rollout_interior_and_proj_eq.2.2
  have hclosed : IsClosed F :=
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hconvF : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    simp only [F, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hdiam : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1 ∧ ∀ i : Fin 1, |x i - y i| ≤ 1 :=
    fun x hx y hy ↦ ce_unit_box_diam x y hx hy
  have hcompact : IsCompact F :=
    isCompact_of_isClosed_diam hclosed ⟨θStar, by simp [F, θStar]⟩
      fun x hx y hy ↦ (hdiam x hx y hy).1
  refine ⟨1, ceCfg, F, ceLoss, θ₁, θStar, 49, 1, 1, 1,
    Nat.one_pos, by norm_num, zero_le_one, zero_le_one, zero_le_one,
    ceCfg_isAdmissible, by norm_num [ceCfg], by norm_num [ceCfg], by norm_num [ceCfg],
    by norm_num [ceCfg], by norm_num [ceCfg], hclosed, hconvF, ?_, ?_, hdiam, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [F, θ₁]; norm_num
  · simp [F, θStar]
  · intro t _
    exact ceLoss_convexOn t
  · intro t θ
    exact (ceLoss_hasGradientAt t θ).differentiableAt
  · intro t θ i
    exact ceLoss_gradient_abs_le t θ i
  · intro θ hθ
    exact ceLoss_sum_nonneg_of_zero_le hθ.1
  · intro t
    exact convexProjectedFocusOcoTraj_mem ceCfg hcompact ceLoss
      (by simp [F, θ₁]; norm_num) t
  · exact ce_regret_gt_bound fun t ↦ by
      simpa [convexProjectedFocusOcoTraj_apply, θ₁] using
        congrArg (fun st ↦ st.params 0) (hconvex_eq (t - 1))

/-- Non-degenerate multi-step (`T = 3`) intended-domain witness on `EuclideanSpace ℝ (Fin 2)`:
instantiates all hypotheses of `focus_regret_bound_of_monotone_weights` and
`projectedFocus_regret_bound_of_monotone_weights` simultaneously with all six hyperparameters
strictly in `(0, 1)` and strictly increasing preconditioning weights `w 1 < w 2 < w 3` so that
`Finset.Icc 2 T` is nonempty and non-trivial. -/
theorem exists_focus_regret_nonvacuous :
    ∃ (cfg : FocusParams) (a b : Fin 2 → ℝ)
      (L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ₁ θStar : EuclideanSpace ℝ (Fin 2)) (GInf D DInf : ℝ),
      cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧ 0 < cfg.gamma ∧
        0 < cfg.lambdaBeta ∧ 0 < cfg.lambdaGamma ∧
        (∀ i : Fin 2, a i ≤ θ₁ i ∧ θ₁ i ≤ b i) ∧
        (∀ i : Fin 2, a i ≤ θStar i ∧ θStar i ≤ b i) ∧
        0 ≤ GInf ∧ 0 ≤ D ∧ 0 ≤ DInf ∧
        (∀ t ∈ Finset.Icc 1 3, ConvexOn ℝ Set.univ (L t)) ∧
        (∀ t ∈ Finset.Icc 1 3, DifferentiableAt ℝ (L t) (focusOcoTraj cfg L θ₁ t)) ∧
        (∀ t ∈ Finset.Icc 1 3, ∀ i : Fin 2,
          |gradient (L t) (focusOcoTraj cfg L θ₁ t) i| ≤ GInf) ∧
        ‖θ₁ - θStar‖ ≤ D ∧
        (∀ t ∈ Finset.Icc 1 3, ∀ i : Fin 2,
          |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ DInf) ∧
        (∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
          focusPrecondWeight cfg
            (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) (t - 1) <
          focusPrecondWeight cfg
            (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) t) ∧
        staticRegret L (focusOcoTraj cfg L θ₁) θStar 3 ≤
          focusClaimedRegretBound cfg 2 GInf D DInf 3 ∧
        staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar 3 ≤
          focusClaimedRegretBound cfg 2 GInf D DInf 3 := by
  let cfg : FocusParams :=
    { lr := 1 / 4, beta1 := 1 / 2, beta2 := 1 / 2, gamma := 1 / 2,
      lambdaBeta := 1 / 2, lambdaGamma := 1 / 2 }
  let a : Fin 2 → ℝ := fun _ ↦ -10
  let b : Fin 2 → ℝ := fun _ ↦ 10
  let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ θ 0 + θ 1
  let θ₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  let θStar : EuclideanSpace ℝ (Fin 2) := !₂[-10, -10]
  have hcfg : cfg.IsAdmissible := by rw [FocusParams.isAdmissible_iff]; norm_num [cfg]
  have hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (L t) := by
    intro t
    let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun θ ↦ θ 0 + θ 1
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
    have heq : L t = ⇑Llin := rfl
    rw [heq]
    exact Llin.convexOn convex_univ
  have hgradAt : ∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)),
      HasGradientAt (L t) !₂[1, 1] θ := by
    intro t θ
    let Lclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have heq : L t = ⇑Lclm := by
      ext x
      change x 0 + x 1 =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x
      rfl
    have hd : HasFDerivAt (L t) Lclm θ := by
      rw [heq]
      exact Lclm.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    ext h
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change h 0 * 1 + h 1 * 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) h + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) h = h 0 := rfl
    have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h = h 1 := rfl
    rw [hp0, hp1]
    ring
  have hgrad : ∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)), gradient (L t) θ = !₂[1, 1] :=
    fun t θ ↦ (hgradAt t θ).gradient
  have horacle : lossGradOracle L = fun _ _ _ ↦ (1 : ℝ) := by
    ext s θ i
    rw [lossGradOracle_apply, hgrad s (WithLp.toLp 2 θ)]
    fin_cases i <;> rfl
  have hm1 : ∀ i : Fin 2,
      (focusOcoRollout cfg (lossGradOracle L) 1 θ₁).firstMoment i = 3 / 4 := by
    intro i
    rw [horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step,
      focusOcoRollout_zero, FocusState.init_firstMoment]
    norm_num [cfg]
  have hm2 : ∀ i : Fin 2,
      (focusOcoRollout cfg (lossGradOracle L) 2 θ₁).firstMoment i = 31 / 32 := by
    intro i
    have hm1' : (focusOcoRollout cfg (fun _ _ _ ↦ (1 : ℝ)) 1 θ₁).firstMoment i = 3 / 4 := by
      simpa [horacle] using hm1 i
    rw [horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step, hm1']
    norm_num [cfg]
  have hm3 : ∀ i : Fin 2,
      (focusOcoRollout cfg (lossGradOracle L) 3 θ₁).firstMoment i = 511 / 512 := by
    intro i
    have hm2' : (focusOcoRollout cfg (fun _ _ _ ↦ (1 : ℝ)) 2 θ₁).firstMoment i = 31 / 32 := by
      simpa [horacle] using hm2 i
    rw [horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step, hm2']
    norm_num [cfg]
  have hw_strict : ∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) (t - 1) <
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) t := by
    intro t ht i
    have hmem := Finset.mem_Icc.mp ht
    have ht_cases : t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl
    · simp only [focusPrecondWeight_apply, focusOcoStepSize_apply, hm1 i, hm2 i]
      norm_num [cfg]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) =
          Real.sqrt 2 * (31 / 14) := by
        field_simp [hsqrt2_ne]
        ring
      rw [h2]
      have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 2 * (31 / 14)) ^ 2 := by
        calc
          (2 : ℝ) ^ 2 = 4 := by norm_num
          _ < 2 * (31 / 14 : ℝ) ^ 2 := by norm_num
          _ = (Real.sqrt 2) ^ 2 * (31 / 14 : ℝ) ^ 2 := by rw [hsqrt2]
          _ = (Real.sqrt 2 * (31 / 14)) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · simp only [focusPrecondWeight_apply, focusOcoStepSize_apply, hm2 i, hm3 i]
      norm_num [cfg]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) =
          Real.sqrt 2 * (31 / 14) := by
        field_simp [hsqrt2_ne]
        ring
      have h3 : (511 / 512 : ℝ) / (2 * (1 / 4 / Real.sqrt 3) * (15 / 16)) =
          Real.sqrt 3 * (511 / 240) := by
        field_simp [hsqrt3_ne]
        ring
      change (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) <
        (511 / 512 : ℝ) / (2 * (1 / 4 / Real.sqrt 3) * (15 / 16))
      rw [h2, h3]
      have hsq : (Real.sqrt 2 * (31 / 14)) ^ 2 < (Real.sqrt 3 * (511 / 240)) ^ 2 := by
        calc
          (Real.sqrt 2 * (31 / 14)) ^ 2 = (Real.sqrt 2) ^ 2 * (31 / 14 : ℝ) ^ 2 := by ring
          _ = 2 * (31 / 14 : ℝ) ^ 2 := by rw [hsqrt2]
          _ < 3 * (511 / 240 : ℝ) ^ 2 := by norm_num
          _ = (Real.sqrt 3) ^ 2 * (511 / 240 : ℝ) ^ 2 := by rw [hsqrt3]
          _ = (Real.sqrt 3 * (511 / 240)) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hstep_disp : ∀ (st : FocusState (Fin 2)) (η : ℝ) (g : Fin 2 → ℝ) (i : Fin 2),
      0 ≤ η → |(focusStep cfg 0 η st g).params i - st.params i| ≤ 2 * η := by
    intro st η g i hη
    have hbound := abs_focusStep_params_sub_le cfg 0 η st g i
    simp only [Pi.zero_apply, abs_zero, mul_zero, zero_mul, zero_add] at hbound
    have hγ_le : |focusGammaAt cfg (st.step + 1)| ≤ 1 := by
      calc
        |focusGammaAt cfg (st.step + 1)|
          ≤ |cfg.gamma| := abs_focusGammaAt_le (by norm_num [cfg]) (by norm_num [cfg]) _
        _ ≤ 1 := by norm_num [cfg]
    calc
      |(focusStep cfg 0 η st g).params i - st.params i|
        ≤ |η| * (1 + |focusGammaAt cfg (st.step + 1)|) := hbound
      _ = η * (1 + |focusGammaAt cfg (st.step + 1)|) := by rw [abs_of_nonneg hη]
      _ ≤ η * (1 + 1) := by gcongr
      _ = 2 * η := by ring
  have hdisp_bound : ∀ k : ℕ, ∀ j : Fin 2,
      |(focusOcoRollout cfg (lossGradOracle L) k θ₁).params j - θ₁ j| ≤ k * (1 / 2 : ℝ) := by
    intro k j
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [focusOcoRollout_succ]
      have hd := hstep_disp (focusOcoRollout cfg (lossGradOracle L) m θ₁)
        (focusOcoStepSize cfg (m + 1))
        (lossGradOracle L (m + 1) (focusOcoRollout cfg (lossGradOracle L) m θ₁).params)
        j (focusOcoStepSize_nonneg (by norm_num [cfg]) _)
      have hηm : focusOcoStepSize cfg (m + 1) ≤ 1 / 4 := by
        rw [focusOcoStepSize_apply, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h1 : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos _)
        have hlr : cfg.lr = 1 / 4 := rfl
        nlinarith
      have htri := abs_add_le
        ((focusStep cfg 0 (focusOcoStepSize cfg (m + 1))
          (focusOcoRollout cfg (lossGradOracle L) m θ₁)
          (lossGradOracle L (m + 1) (focusOcoRollout cfg (lossGradOracle L) m θ₁).params)).params
            j -
          (focusOcoRollout cfg (lossGradOracle L) m θ₁).params j)
        ((focusOcoRollout cfg (lossGradOracle L) m θ₁).params j - θ₁ j)
      have hsub_eq :
          (focusStep cfg 0 (focusOcoStepSize cfg (m + 1))
            (focusOcoRollout cfg (lossGradOracle L) m θ₁)
            (lossGradOracle L (m + 1)
              (focusOcoRollout cfg (lossGradOracle L) m θ₁).params)).params j - θ₁ j =
          ((focusStep cfg 0 (focusOcoStepSize cfg (m + 1))
            (focusOcoRollout cfg (lossGradOracle L) m θ₁)
            (lossGradOracle L (m + 1)
              (focusOcoRollout cfg (lossGradOracle L) m θ₁).params)).params j -
            (focusOcoRollout cfg (lossGradOracle L) m θ₁).params j) +
          ((focusOcoRollout cfg (lossGradOracle L) m θ₁).params j - θ₁ j) := by ring
      rw [hsub_eq]
      push_cast
      linarith
  have hparams_mem : ∀ k ≤ 2, ∀ i : Fin 2,
      a i ≤ (focusOcoRollout cfg (lossGradOracle L) k θ₁).params i ∧
        (focusOcoRollout cfg (lossGradOracle L) k θ₁).params i ≤ b i := by
    intro k hk i
    have hkm := abs_sub_le_iff.mp (hdisp_bound k i)
    have hθ1_i : θ₁ i = 2 := by fin_cases i <;> rfl
    have hk_real : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have ha_i : a i = -10 := rfl
    have hb_i : b i = 10 := rfl
    rw [ha_i, hb_i]
    constructor <;> linarith [hkm.1, hkm.2]
  have hdist1 : ‖θ₁ - θStar‖ ≤ 17 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [θ₁, θStar]
    norm_num
  have hdistInf : ∀ t ∈ Finset.Icc 1 3, ∀ i : Fin 2,
      |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ 20 := by
    intro t ht i
    have hmem := Finset.mem_Icc.mp ht
    have htm1 : t - 1 ≤ 2 := by omega
    have hpm := hparams_mem (t - 1) htm1 i
    have hstar : θStar i = -10 := by fin_cases i <;> rfl
    have ha_i : a i = -10 := rfl
    have hb_i : b i = 10 := rfl
    rw [ha_i, hb_i] at hpm
    rw [focusOcoTraj_apply, abs_sub_le_iff]
    constructor <;> linarith [hpm.1, hpm.2]
  have hmono : ∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) t :=
    fun t ht i ↦ (hw_strict t ht i).le
  have hproj_eq : ∀ t : ℕ,
      (projectedFocusOcoRollout cfg a b (lossGradOracle L) t θ₁).firstMoment =
        (focusOcoRollout cfg (lossGradOracle L) t θ₁).firstMoment := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      ext i
      rw [projectedFocusOcoRollout_succ, projectedFocusStep_firstMoment, focusStep_firstMoment,
        focusOcoRollout_succ, focusStep_firstMoment, projectedFocusOcoRollout_step,
        focusOcoRollout_step, ih, horacle]
  have hmono_proj : ∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
      focusPrecondWeight cfg (fun s ↦ (projectedFocusOcoRollout cfg a b
          (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg (fun s ↦ (projectedFocusOcoRollout cfg a b
          (lossGradOracle L) s θ₁).firstMoment i) t := by
    intro t ht i
    simp_rw [hproj_eq]
    exact hmono t ht i
  have hdistInf_proj : ∀ t ∈ Finset.Icc 1 3, ∀ i : Fin 2,
      |projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i| ≤ 20 := by
    intro t ht i
    have hpm := projectedFocusOcoTraj_mem cfg L (θ₁ := θ₁) (a := a) (b := b)
      (fun j ↦ by fin_cases j <;> simp [a, b, θ₁] <;> norm_num) t i
    have hstar : θStar i = -10 := by fin_cases i <;> rfl
    have ha_i : a i = -10 := rfl
    have hb_i : b i = 10 := rfl
    rw [ha_i, hb_i] at hpm
    rw [abs_sub_le_iff]
    constructor <;> linarith [hpm.1, hpm.2]
  refine ⟨cfg, a, b, L, θ₁, θStar, 1, 17, 20, hcfg,
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], ?_, ?_, zero_le_one, by norm_num, by norm_num,
    fun t _ ↦ hconv t, fun t _ ↦ (hgradAt t (focusOcoTraj cfg L θ₁ t)).differentiableAt,
    fun t _ i ↦ by rw [hgrad t (focusOcoTraj cfg L θ₁ t)]; fin_cases i <;> norm_num,
    hdist1, hdistInf, hw_strict, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [a, b, θ₁] <;> norm_num
  · intro i; fin_cases i <;> simp [a, b, θStar]
  · exact focus_regret_bound_of_monotone_weights cfg hcfg θ₁ θStar
      zero_le_one (by norm_num)
      (fun t _ ↦ hconv t) (fun t _ ↦ (hgradAt t (focusOcoTraj cfg L θ₁ t)).differentiableAt)
      (fun t _ i ↦ by rw [hgrad t (focusOcoTraj cfg L θ₁ t)]; fin_cases i <;> norm_num)
      hdist1 hdistInf hmono
  · exact projectedFocus_regret_bound_of_monotone_weights cfg hcfg a b θ₁ θStar
      zero_le_one (by norm_num)
      (fun i ↦ by fin_cases i <;> simp [a, b, θStar])
      (fun t _ ↦ hconv t)
      (fun t _ ↦ (hgradAt t (projectedFocusOcoTraj cfg a b L θ₁ t)).differentiableAt)
      (fun t _ i ↦ by
        rw [hgrad t (projectedFocusOcoTraj cfg a b L θ₁ t)]; fin_cases i <;> norm_num)
      hdist1 hdistInf_proj hmono_proj

/-- Non-degenerate multi-step (`T = 3`) intended-domain witness for general convex-projected FOCUS
on the non-box closed bounded convex Euclidean disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 15`, instantiating all hypotheses of
`convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed` with `cfg ∈ (0, 1)^6` and
strictly increasing preconditioning weights `w 1 < w 2 < w 3`. -/
theorem exists_convexProjectedFocus_regret_nonvacuous :
    ∃ (cfg : FocusParams) (F : Set (EuclideanSpace ℝ (Fin 2)))
      (L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ₁ θStar : EuclideanSpace ℝ (Fin 2)) (GInf D DInf : ℝ),
      cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧ 0 < cfg.gamma ∧
        0 < cfg.lambdaBeta ∧ 0 < cfg.lambdaGamma ∧
        IsClosed F ∧ Convex ℝ F ∧ θ₁ ∈ F ∧ θStar ∈ F ∧
        (¬ ∃ a b : Fin 2 → ℝ, F = {θ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}) ∧
        0 ≤ GInf ∧ 0 ≤ D ∧ 0 ≤ DInf ∧
        (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D ∧ ∀ i : Fin 2, |x i - y i| ≤ DInf) ∧
        (∀ t ∈ Finset.Icc 1 3, ConvexOn ℝ Set.univ (L t)) ∧
        (∀ t ∈ Finset.Icc 1 3,
          DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t)) ∧
        (∀ t ∈ Finset.Icc 1 3, ∀ i : Fin 2,
          |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf) ∧
        (∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
          focusPrecondWeight cfg
            (fun s ↦ (convexProjectedFocusOcoRollout cfg F
              (lossGradOracle L) s θ₁).firstMoment i) (t - 1) <
          focusPrecondWeight cfg
            (fun s ↦ (convexProjectedFocusOcoRollout cfg F
              (lossGradOracle L) s θ₁).firstMoment i) t) ∧
        staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar 3 ≤
          focusClaimedRegretBound cfg 2 GInf D DInf 3 := by
  let cfg : FocusParams :=
    { lr := 1 / 4, beta1 := 1 / 2, beta2 := 1 / 2, gamma := 1 / 2,
      lambdaBeta := 1 / 2, lambdaGamma := 1 / 2 }
  let F : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 15
  let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ θ 0 + θ 1
  let θ₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  let θStar : EuclideanSpace ℝ (Fin 2) := !₂[-10, -10]
  have hcfg : cfg.IsAdmissible := by rw [FocusParams.isAdmissible_iff]; norm_num [cfg]
  have hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (L t) := by
    intro t
    let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun θ ↦ θ 0 + θ 1
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
    have heq : L t = ⇑Llin := rfl
    rw [heq]
    exact Llin.convexOn convex_univ
  have hgradAt : ∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)),
      HasGradientAt (L t) !₂[1, 1] θ := by
    intro t θ
    let Lclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have heq : L t = ⇑Lclm := by
      ext x
      change x 0 + x 1 =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x
      rfl
    have hd : HasFDerivAt (L t) Lclm θ := by
      rw [heq]
      exact Lclm.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    ext h
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change h 0 * 1 + h 1 * 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) h + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) h = h 0 := rfl
    have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h = h 1 := rfl
    rw [hp0, hp1]
    ring
  have hgrad : ∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)), gradient (L t) θ = !₂[1, 1] :=
    fun t θ ↦ (hgradAt t θ).gradient
  have horacle : lossGradOracle L = fun _ _ _ ↦ (1 : ℝ) := by
    ext s θ i
    rw [lossGradOracle_apply, hgrad s (WithLp.toLp 2 θ)]
    fin_cases i <;> rfl
  have hm_eq : ∀ t : ℕ,
      (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) t θ₁).firstMoment =
        (focusOcoRollout cfg (lossGradOracle L) t θ₁).firstMoment := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      ext i
      rw [convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_firstMoment,
        focusStep_firstMoment, focusOcoRollout_succ, focusStep_firstMoment,
        convexProjectedFocusOcoRollout_step, focusOcoRollout_step, ih, horacle]
  have hm1 : ∀ i : Fin 2,
      (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) 1 θ₁).firstMoment i = 3 / 4 := by
    intro i
    rw [hm_eq, horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step,
      focusOcoRollout_zero, FocusState.init_firstMoment]
    norm_num [cfg]
  have hm2 : ∀ i : Fin 2,
      (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) 2 θ₁).firstMoment i =
        31 / 32 := by
    intro i
    rw [hm_eq]
    have hm1' : (focusOcoRollout cfg (fun _ _ _ ↦ (1 : ℝ)) 1 θ₁).firstMoment i = 3 / 4 := by
      simpa [hm_eq, horacle] using hm1 i
    rw [horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step, hm1']
    norm_num [cfg]
  have hm3 : ∀ i : Fin 2,
      (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) 3 θ₁).firstMoment i =
        511 / 512 := by
    intro i
    rw [hm_eq]
    have hm2' : (focusOcoRollout cfg (fun _ _ _ ↦ (1 : ℝ)) 2 θ₁).firstMoment i = 31 / 32 := by
      simpa [hm_eq, horacle] using hm2 i
    rw [horacle, focusOcoRollout_succ, focusStep_firstMoment, focusOcoRollout_step, hm2']
    norm_num [cfg]
  have hw_strict : ∀ t ∈ Finset.Icc 2 3, ∀ i : Fin 2,
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) s θ₁).firstMoment i)
        (t - 1) <
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) s θ₁).firstMoment i)
        t := by
    intro t ht i
    have hmem := Finset.mem_Icc.mp ht
    have ht_cases : t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl
    · simp only [focusPrecondWeight_apply, focusOcoStepSize_apply, hm1 i, hm2 i]
      norm_num [cfg]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) =
          Real.sqrt 2 * (31 / 14) := by
        field_simp [hsqrt2_ne]
        ring
      rw [h2]
      have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 2 * (31 / 14)) ^ 2 := by
        calc
          (2 : ℝ) ^ 2 = 4 := by norm_num
          _ < 2 * (31 / 14 : ℝ) ^ 2 := by norm_num
          _ = (Real.sqrt 2) ^ 2 * (31 / 14 : ℝ) ^ 2 := by rw [hsqrt2]
          _ = (Real.sqrt 2 * (31 / 14)) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · simp only [focusPrecondWeight_apply, focusOcoStepSize_apply, hm2 i, hm3 i]
      norm_num [cfg]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) =
          Real.sqrt 2 * (31 / 14) := by
        field_simp [hsqrt2_ne]
        ring
      have h3 : (511 / 512 : ℝ) / (2 * (1 / 4 / Real.sqrt 3) * (15 / 16)) =
          Real.sqrt 3 * (511 / 240) := by
        field_simp [hsqrt3_ne]
        ring
      change (31 / 32 : ℝ) / (2 * (1 / 4 / Real.sqrt 2) * (7 / 8)) <
        (511 / 512 : ℝ) / (2 * (1 / 4 / Real.sqrt 3) * (15 / 16))
      rw [h2, h3]
      have hsq : (Real.sqrt 2 * (31 / 14)) ^ 2 < (Real.sqrt 3 * (511 / 240)) ^ 2 := by
        calc
          (Real.sqrt 2 * (31 / 14)) ^ 2 = (Real.sqrt 2) ^ 2 * (31 / 14 : ℝ) ^ 2 := by ring
          _ = 2 * (31 / 14 : ℝ) ^ 2 := by rw [hsqrt2]
          _ < 3 * (511 / 240 : ℝ) ^ 2 := by norm_num
          _ = (Real.sqrt 3) ^ 2 * (511 / 240 : ℝ) ^ 2 := by rw [hsqrt3]
          _ = (Real.sqrt 3 * (511 / 240)) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hθ₁_mem : θ₁ ∈ F := by
    simp only [F, Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [θ₁]
    norm_num
  have hθStar_mem : θStar ∈ F := by
    simp only [F, Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [θStar]
    norm_num
  have hdiam : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 30 ∧ ∀ i : Fin 2, |x i - y i| ≤ 30 := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ 15 := by simpa [F, Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 15 := by simpa [F, Metric.mem_closedBall, dist_zero_right] using hy
    have hnorm : ‖x - y‖ ≤ 30 := calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 15 + 15 := add_le_add hx' hy'
      _ = 30 := by norm_num
    refine ⟨hnorm, fun i ↦ ?_⟩
    calc
      |x i - y i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
      _ ≤ 30 := hnorm
  have hnot_box : ¬ ∃ a b : Fin 2 → ℝ, F = {θ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} := by
    rintro ⟨a, b, hEq⟩
    have hp1 : (!₂[(15 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ F := by
      simp only [F, Metric.mem_closedBall, dist_zero_right]
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      norm_num
    have hp2 : (!₂[(0 : ℝ), 15] : EuclideanSpace ℝ (Fin 2)) ∈ F := by
      simp only [F, Metric.mem_closedBall, dist_zero_right]
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      norm_num
    rw [hEq] at hp1 hp2
    have hp12 : (!₂[(15 : ℝ), 15] : EuclideanSpace ℝ (Fin 2)) ∈
        {θ : EuclideanSpace ℝ (Fin 2) | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} := by
      have ha0 : a 0 ≤ 0 := by simpa using (hp2 0).1
      have hb0 : 15 ≤ b 0 := by simpa using (hp1 0).2
      have ha1 : a 1 ≤ 0 := by simpa using (hp1 1).1
      have hb1 : 15 ≤ b 1 := by simpa using (hp2 1).2
      intro i
      fin_cases i
      · simpa using ⟨ha0.trans (by norm_num), hb0⟩
      · simpa using ⟨ha1.trans (by norm_num), hb1⟩
    rw [← hEq] at hp12
    simp only [F, Metric.mem_closedBall, dist_zero_right] at hp12
    have hsq : ‖(!₂[(15 : ℝ), 15] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (15 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp12 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    norm_num at hsq
  refine ⟨cfg, F, L, θ₁, θStar, 1, 30, 30, hcfg,
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], Metric.isClosed_closedBall, convex_closedBall 0 15, hθ₁_mem, hθStar_mem,
    hnot_box, zero_le_one, by norm_num, by norm_num, hdiam, fun t _ ↦ hconv t,
    fun t _ ↦ (hgradAt t (convexProjectedFocusOcoTraj cfg F L θ₁ t)).differentiableAt,
    fun t _ i ↦ by
      rw [hgrad t (convexProjectedFocusOcoTraj cfg F L θ₁ t)]; fin_cases i <;> norm_num,
    hw_strict, ?_⟩
  exact convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed cfg hcfg
    Metric.isClosed_closedBall (convex_closedBall 0 15) θ₁ θStar zero_le_one hθ₁_mem hθStar_mem
    hdiam (fun t _ ↦ hconv t)
    (fun t _ ↦ (hgradAt t (convexProjectedFocusOcoTraj cfg F L θ₁ t)).differentiableAt)
    (fun t _ i ↦ by
      rw [hgrad t (convexProjectedFocusOcoTraj cfg F L θ₁ t)]; fin_cases i <;> norm_num)
    (fun t ht i ↦ (hw_strict t ht i).le)

end CounterexamplesAndWitnesses

end Papers.arxiv_2501_12243

end
