module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Michelle S. Chong, Amr
   Alanwar, Karl H. Johansson, "Secure Set-based State Estimation for Safety-Critical
   Applications under Adversarial Attacks on Sensors", arXiv:2309.05075 (v4),
   https://arxiv.org/abs/2309.05075, DOI: https://doi.org/10.1145/3837859. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05075.Defs
public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Tactic.FinCases

/-!
# 2D 4-Sensor Benchmark (`arXiv:2309.05075v4`) and Supplemental v1 Stability Theory

This module formalizes the concrete two-dimensional four-sensor benchmark system of Section 6.1
(`\label{sec:evaluation}`) in `arXiv:2309.05075v4` (`main_v3.tex`), together with supplemental
set-stability and point-based pruning results retained from `arXiv:2309.05075v1` (omitted in
`arXiv:2309.05075v4`), all under standard Lean axioms:

- **Section 6.1 two-dimensional four-sensor benchmark (`\label{sec:evaluation}`)**:
  `sec71A`, `sec71C`, `sec71W`, `sec71V`, `sec71_isRedundantlyObservable`,
  `sec71_standingAssumptions_witness`, the explicit measurement-driven three-of-four clique
  estimator `sec71SecureEstimator`, `sec71SecureEstimator_isSecurePointEstimator`, and
  `sec71_joint_stability_witness`.
- **Supplemental (v1) set-stability predicate**:
  `maxMeasNoiseRadius` and `IsSetStableEstimate` on canonical `ODE.IsClassKL` and
  `ODE.IsClassKInf` comparison functions.
- **Supplemental (v1) point-based estimator assumptions**:
  `IsSecurePointEstimator`, `IsStrictMinorityAttacked`,
  `IsStrictMinorityAttacked.isMaxAttackedSensors`, and
  `IsStrictMinorityAttacked.lt_card_safeSensors`.
- **Supplemental (v1) modified S3E estimate, minimal overbounding zonotopes, and stability bridge**:
  `pointErrorRadius`, `tendsto_pointErrorRadius`, `modifiedEstimatedSet`,
  `IsMinOverboundingZonotope`, `IsMinOverboundingZonotope.radius_le_pointErrorRadius`,
  `eventually_radius_minOverboundingZonotope_le`, `modifiedEstimatedSet_isSetStableEstimate`,
  and `minOverboundingZonotope_isSetStableEstimate`.
- **Supplemental (v1) modified estimation error bounds and counterexample**:
  `state_mem_modifiedEstimatedSet` and `modified_estimation_error_bounds` proving the exact
  unscaled $\ell_\infty$ bound $\|\hat{c}_x^{\mathrm{mod}}(k) - x(k)\|_\infty \le \Delta_k$,
  the sharp Euclidean $\ell_2$ bound $\|\hat{c}_x^{\mathrm{mod}}(k) - x(k)\|_2 \le
  \sqrt{n_x}\,\Delta_k$, and the pruning-center bound $\|\hat{x}(k) - x(k)\|_2 \le \Delta_k$,
  paired with `counterexample_prop3_unscaled_l2_bound`.

## Main declarations

- `Papers.arxiv_2309_05075.sec71A`, `Papers.arxiv_2309_05075.sec71C`,
  `Papers.arxiv_2309_05075.sec71W`, `Papers.arxiv_2309_05075.sec71V`,
  `Papers.arxiv_2309_05075.sec71_isRedundantlyObservable`,
  `Papers.arxiv_2309_05075.sec71_standingAssumptions_witness`,
  `Papers.arxiv_2309_05075.sec71SecureEstimator`,
  `Papers.arxiv_2309_05075.sec71SecureEstimator_isSecurePointEstimator`,
  `Papers.arxiv_2309_05075.sec71_joint_stability_witness`
- `Papers.arxiv_2309_05075.maxMeasNoiseRadius`,
  `Papers.arxiv_2309_05075.IsSetStableEstimate` (supplemental, v1)
- `Papers.arxiv_2309_05075.IsSecurePointEstimator`,
  `Papers.arxiv_2309_05075.IsStrictMinorityAttacked`,
  `Papers.arxiv_2309_05075.IsStrictMinorityAttacked.isMaxAttackedSensors` (supplemental, v1)
- `Papers.arxiv_2309_05075.pointErrorRadius`,
  `Papers.arxiv_2309_05075.tendsto_pointErrorRadius`,
  `Papers.arxiv_2309_05075.modifiedEstimatedSet`,
  `Papers.arxiv_2309_05075.IsMinOverboundingZonotope`,
  `Papers.arxiv_2309_05075.IsMinOverboundingZonotope.radius_le_pointErrorRadius`,
  `Papers.arxiv_2309_05075.eventually_radius_minOverboundingZonotope_le`,
  `Papers.arxiv_2309_05075.modifiedEstimatedSet_isSetStableEstimate`,
  `Papers.arxiv_2309_05075.minOverboundingZonotope_isSetStableEstimate` (supplemental, v1)
- `Papers.arxiv_2309_05075.state_mem_modifiedEstimatedSet`,
  `Papers.arxiv_2309_05075.modified_estimation_error_bounds`,
  `Papers.arxiv_2309_05075.counterexample_prop3_unscaled_l2_bound` (supplemental, v1)

## Source correspondence

- `main_v3.tex` Section 6.1 (`\label{sec:evaluation}` & `\label{eq:attgen}`): `sec71A`, `sec71C`,
  `sec71W`, `sec71V`, `sec71_isObservable_of_nonempty`, `sec71_isRedundantlyObservable`,
  `sec71_standingAssumptions_witness`, `sec71SecureEstimator`,
  `sec71SecureEstimator_error_le`, `sec71SecureEstimator_isSecurePointEstimator`,
  `sec71_joint_stability_witness`.
- Supplemental (`arXiv:2309.05075v1` Section 6, omitted in `main_v3.tex`):
  `maxMeasNoiseRadius`, `IsSetStableEstimate`, `IsSecurePointEstimator`,
  `IsStrictMinorityAttacked`, `pointErrorRadius`, `modifiedEstimatedSet`,
  `IsMinOverboundingZonotope`, `state_mem_modifiedEstimatedSet`,
  `modified_estimation_error_bounds`, `counterexample_prop3_unscaled_l2_bound`.
-/

public section

open Convex Filter Finset Function Matrix Set Topology
open scoped Pointwise

namespace Papers.arxiv_2309_05075

/-! ### Set-Stability Predicate and Secure Point-Based Estimator Assumptions -/

section SetStabilityAndAssumptions

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}

/-- Aggregate measurement-noise $\ell_\infty$ radius
$\mathrm{rad}(\mathcal{V}) = \max(\mathrm{rad}(\mathcal{V}_1), \dots,
\mathrm{rad}(\mathcal{V}_p))$ (equal to $0$ when $p = 0$). -/
noncomputable def maxMeasNoiseRadius
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))) : ℝ :=
  if hp : (Finset.univ : Finset (Fin p)).Nonempty then
    Finset.univ.sup' hp (fun i ↦ (V i).radius)
  else 0

theorem maxMeasNoiseRadius_def
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))) :
    maxMeasNoiseRadius V =
      if hp : (Finset.univ : Finset (Fin p)).Nonempty then
        Finset.univ.sup' hp (fun i ↦ (V i).radius)
      else 0 := by rfl

/-- `maxMeasNoiseRadius V` is nonnegative for every sensor noise family `V`. -/
theorem maxMeasNoiseRadius_nonneg
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))) :
    0 ≤ maxMeasNoiseRadius V := by
  rw [maxMeasNoiseRadius_def]
  split_ifs with hp
  · obtain ⟨i₀, hi₀⟩ := hp
    exact (V i₀).radius_nonneg.trans (Finset.le_sup' (fun i ↦ (V i).radius) hi₀)
  · exact le_rfl

/-- Every individual sensor noise radius `(V i).radius` is bounded by `maxMeasNoiseRadius V`. -/
theorem radius_le_maxMeasNoiseRadius
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))) (i : Fin p) :
    (V i).radius ≤ maxMeasNoiseRadius V := by
  have hp : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [maxMeasNoiseRadius_def]
  split_ifs
  exact Finset.le_sup' (fun j ↦ (V j).radius) (Finset.mem_univ i)

/-- Every noise vector `v_ik ∈ (V i).toSet` satisfies
`‖(v_ik - (V i).center).ofLp‖ ≤ maxMeasNoiseRadius V`. -/
theorem pi_norm_sub_center_le_maxMeasNoiseRadius
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {i : Fin p} {v_ik : EuclideanSpace ℝ (Fin (m i))} (hv : v_ik ∈ (V i).toSet) :
    ‖(v_ik - (V i).center).ofLp‖ ≤ maxMeasNoiseRadius V :=
  ((Convex.mem_hypercubeSet_iff_pi_norm_le (V i).radius_nonneg).mp
    ((V i).subset_hypercubeSet_radius hv)).trans (radius_le_maxMeasNoiseRadius V i)

/-- Input-to-state set-stability condition for a sequence of estimated sets `X_hat` around
reference centers `c_hat`: `X₀` and each `X_hat k` are bounded and satisfy
$\mathrm{rad}(\hat{\mathcal{X}}_k) \le \beta(\mathrm{rad}(\mathcal{X}_0), k) +
\gamma_1(\mathrm{rad}(\mathcal{W})) + \gamma_2(\mathrm{rad}(\mathcal{V}))$
for a class-$\mathcal{KL}$ function $\beta$ and class-$\mathcal{K}_\infty$ functions
$\gamma_1, \gamma_2$. -/
def IsSetStableEstimate
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x))) (c₀ : EuclideanSpace ℝ (Fin n_x))
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X_hat : ℕ → Set (EuclideanSpace ℝ (Fin n_x)))
    (c_hat : ℕ → EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ODE.IsClassKL β ∧ ODE.IsClassKInf γ₁ ∧ ODE.IsClassKInf γ₂ ∧
    Bornology.IsBounded X₀ ∧ (∀ k : ℕ, Bornology.IsBounded (X_hat k)) ∧
    ∀ k : ℕ,
      Convex.setRadius (X_hat k) (c_hat k) ≤
        β (Convex.setRadius X₀ c₀) k + γ₁ W.radius + γ₂ (maxMeasNoiseRadius V)

theorem isSetStableEstimate_def
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x))) (c₀ : EuclideanSpace ℝ (Fin n_x))
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X_hat : ℕ → Set (EuclideanSpace ℝ (Fin n_x)))
    (c_hat : ℕ → EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ) :
    IsSetStableEstimate X₀ c₀ W V X_hat c_hat β γ₁ γ₂ =
      (ODE.IsClassKL β ∧ ODE.IsClassKInf γ₁ ∧ ODE.IsClassKInf γ₂ ∧
        Bornology.IsBounded X₀ ∧ (∀ k : ℕ, Bornology.IsBounded (X_hat k)) ∧
        ∀ k : ℕ,
          Convex.setRadius (X_hat k) (c_hat k) ≤
            β (Convex.setRadius X₀ c₀) k + γ₁ W.radius + γ₂ (maxMeasNoiseRadius V)) := by rfl

@[simp, grind =]
theorem isSetStableEstimate_iff
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {c₀ : EuclideanSpace ℝ (Fin n_x)}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X_hat : ℕ → Set (EuclideanSpace ℝ (Fin n_x))}
    {c_hat : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {β : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} :
    IsSetStableEstimate X₀ c₀ W V X_hat c_hat β γ₁ γ₂ ↔
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ₁ ∧ ODE.IsClassKInf γ₂ ∧
        Bornology.IsBounded X₀ ∧ (∀ k : ℕ, Bornology.IsBounded (X_hat k)) ∧
        ∀ k : ℕ,
          Convex.setRadius (X_hat k) (c_hat k) ≤
            β (Convex.setRadius X₀ c₀) k + γ₁ W.radius + γ₂ (maxMeasNoiseRadius V) := Iff.rfl

/-- Secure point-based state estimator predicate: $\hat{x}(k) = E(y_1(k), \dots, y_p(k), u(k))$
satisfies the attack-independent Euclidean error bound
$\|\hat{x}(k) - x(k)\| \le \beta(\|\hat{x}(0) - x(0)\|, k) + \alpha \max(\bar{w}, \bar{v})$
under $\ell_\infty$ process and measurement noise bounds $\bar{w}, \bar{v} \ge 0$. -/
def IsSecurePointEstimator
    (E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) : Prop :=
  ODE.IsClassKL β ∧ 0 ≤ α ∧ 0 ≤ w_bar ∧ 0 ≤ v_bar ∧
    (∀ k : ℕ, ‖(w k).ofLp‖ ≤ w_bar) ∧
    (∀ (i : Fin p) (k : ℕ), ‖(v i k).ofLp‖ ≤ v_bar) ∧
    ∀ k : ℕ,
      ‖E (fun i ↦ y i k) (u k) - x k‖ ≤
        β ‖E (fun i ↦ y i 0) (u 0) - x 0‖ k + α * max w_bar v_bar

theorem isSecurePointEstimator_def
    (E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) :
    IsSecurePointEstimator E x u w v y β α w_bar v_bar =
      (ODE.IsClassKL β ∧ 0 ≤ α ∧ 0 ≤ w_bar ∧ 0 ≤ v_bar ∧
        (∀ k : ℕ, ‖(w k).ofLp‖ ≤ w_bar) ∧
        (∀ (i : Fin p) (k : ℕ), ‖(v i k).ofLp‖ ≤ v_bar) ∧
        ∀ k : ℕ,
          ‖E (fun i ↦ y i k) (u k) - x k‖ ≤
            β ‖E (fun i ↦ y i 0) (u 0) - x 0‖ k + α * max w_bar v_bar) := by rfl

@[simp, grind =]
theorem isSecurePointEstimator_iff
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ} :
    IsSecurePointEstimator E x u w v y β α w_bar v_bar ↔
      ODE.IsClassKL β ∧ 0 ≤ α ∧ 0 ≤ w_bar ∧ 0 ≤ v_bar ∧
        (∀ k : ℕ, ‖(w k).ofLp‖ ≤ w_bar) ∧
        (∀ (i : Fin p) (k : ℕ), ‖(v i k).ofLp‖ ≤ v_bar) ∧
        ∀ k : ℕ,
          ‖E (fun i ↦ y i k) (u k) - x k‖ ≤
            β ‖E (fun i ↦ y i 0) (u 0) - x 0‖ k + α * max w_bar v_bar := Iff.rfl

theorem IsSecurePointEstimator.classKL
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (h : IsSecurePointEstimator E x u w v y β α w_bar v_bar) : ODE.IsClassKL β := h.1

theorem IsSecurePointEstimator.alpha_nonneg
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (h : IsSecurePointEstimator E x u w v y β α w_bar v_bar) : 0 ≤ α := h.2.1

theorem IsSecurePointEstimator.w_bar_nonneg
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (h : IsSecurePointEstimator E x u w v y β α w_bar v_bar) : 0 ≤ w_bar := h.2.2.1

theorem IsSecurePointEstimator.error_bound
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (h : IsSecurePointEstimator E x u w v y β α w_bar v_bar) (k : ℕ) :
    ‖E (fun i ↦ y i k) (u k) - x k‖ ≤
      β ‖E (fun i ↦ y i 0) (u 0) - x 0‖ k + α * max w_bar v_bar := h.2.2.2.2.2.2 k

/-- Strict-minority sensor attack bound: $2q < p$ and at most $q$ sensors are attacked at every
time step $k \in \mathbb{N}$. -/
def IsStrictMinorityAttacked
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (q : ℕ) : Prop :=
  2 * q < p ∧ ∀ k : ℕ, (attackedSensors a k).card ≤ q

theorem isStrictMinorityAttacked_def
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (q : ℕ) :
    IsStrictMinorityAttacked a q =
      (2 * q < p ∧ ∀ k : ℕ, (attackedSensors a k).card ≤ q) := by rfl

@[simp, grind =]
theorem isStrictMinorityAttacked_iff
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {q : ℕ} :
    IsStrictMinorityAttacked a q ↔
      2 * q < p ∧ ∀ k : ℕ, (attackedSensors a k).card ≤ q := Iff.rfl

/-- `IsStrictMinorityAttacked` implies `IsMaxAttackedSensors` since $2q < p \implies q < p$. -/
theorem IsStrictMinorityAttacked.isMaxAttackedSensors
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {q : ℕ}
    (ha : IsStrictMinorityAttacked a q) :
    IsMaxAttackedSensors a q :=
  isMaxAttackedSensors_iff.mpr ⟨by have := ha.1; omega, ha.2⟩

/-- Under `IsStrictMinorityAttacked`, strictly more than half of the sensors are uncompromised
at every step $k$: $q < |\mathsf{S}_k|$ and $p < 2 |\mathsf{S}_k|$. -/
theorem IsStrictMinorityAttacked.lt_card_safeSensors
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {q : ℕ}
    (ha : IsStrictMinorityAttacked a q) (k : ℕ) :
    q < (safeSensors a k).card ∧ p < 2 * (safeSensors a k).card := by
  have hsum := card_safeSensors_add_card_attackedSensors a k
  have hle := ha.2 k
  have hlt := ha.1
  omega

end SetStabilityAndAssumptions

/-! ### Modified Estimate, Minimal Overbounding Zonotopes, and Stability Bridges -/

section ModifiedEstimate

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}

/-- Point-based pruning hypercube radius
$\Delta_k := \beta(\|x_0 - \hat{x}_0\|, k) + \alpha \max(\bar{w}, \bar{v})$. -/
noncomputable def pointErrorRadius
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) (k : ℕ) : ℝ :=
  β ‖x₀ - x_hat₀‖ k + α * max w_bar v_bar

theorem pointErrorRadius_def
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) :
    pointErrorRadius x₀ x_hat₀ β α w_bar v_bar =
      fun k : ℕ ↦ β ‖x₀ - x_hat₀‖ k + α * max w_bar v_bar := by rfl

@[simp, grind =]
theorem pointErrorRadius_apply
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) (k : ℕ) :
    pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k =
      β ‖x₀ - x_hat₀‖ k + α * max w_bar v_bar := by rfl

/-- Symmetry of `pointErrorRadius` in `(x₀, x_hat₀)`. -/
theorem pointErrorRadius_symm
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) (k : ℕ) :
    pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k =
      pointErrorRadius x_hat₀ x₀ β α w_bar v_bar k := by
  simp [norm_sub_rev]

/-- Nonnegativity of `pointErrorRadius` whenever $\beta \in \mathcal{KL}$, $\alpha \ge 0$, and
$\bar{w} \ge 0$. -/
theorem pointErrorRadius_nonneg
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    {β : ℝ → ℝ → ℝ} {α w_bar : ℝ} (v_bar : ℝ)
    (hβ : ODE.IsClassKL β) (hα : 0 ≤ α) (hw : 0 ≤ w_bar) (k : ℕ) :
    0 ≤ pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k :=
  add_nonneg (hβ.nonneg (norm_nonneg _) (Nat.cast_nonneg k))
    (mul_nonneg hα (hw.trans (le_max_left w_bar v_bar)))

/-- Nonnegativity of `pointErrorRadius` directly from `IsSecurePointEstimator`. -/
theorem IsSecurePointEstimator.pointErrorRadius_nonneg
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (hE : IsSecurePointEstimator E x u w v y β α w_bar v_bar) (k : ℕ) :
    0 ≤ pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar k :=
  Papers.arxiv_2309_05075.pointErrorRadius_nonneg _ _ v_bar
    hE.classKL hE.alpha_nonneg hE.w_bar_nonneg k

/-- Asymptotic convergence $\lim_{k \to \infty} \Delta_k = \alpha \max(\bar{w}, \bar{v})$
for every $\beta \in \mathcal{KL}$. -/
theorem tendsto_pointErrorRadius
    (x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x))
    {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β) (α w_bar v_bar : ℝ) :
    Tendsto (pointErrorRadius x₀ x_hat₀ β α w_bar v_bar) atTop
      (𝓝 (α * max w_bar v_bar)) := by
  have hlim : Tendsto (fun k : ℕ ↦ β ‖x₀ - x_hat₀‖ (k : ℝ)) atTop (𝓝 0) :=
    (hβ.tendsto_right (norm_nonneg (x₀ - x_hat₀))).comp tendsto_natCast_atTop_atTop
  simpa [pointErrorRadius_def] using hlim.add_const (α * max w_bar v_bar)

/-- Modified set-based state estimate $\hat{\mathcal{X}}_k^{\mathrm{mod}} =
\hat{\mathcal{X}}_k \cap \mathcal{H}(\hat{x}(k), \Delta_k)$. -/
def modifiedEstimatedSet
    (X_est : Set (EuclideanSpace ℝ (Fin n_x)))
    (x_hat : EuclideanSpace ℝ (Fin n_x)) (Δ_k : ℝ) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  X_est ∩ Convex.hypercubeSet x_hat Δ_k

theorem modifiedEstimatedSet_def
    (X_est : Set (EuclideanSpace ℝ (Fin n_x)))
    (x_hat : EuclideanSpace ℝ (Fin n_x)) (Δ_k : ℝ) :
    modifiedEstimatedSet X_est x_hat Δ_k =
      X_est ∩ Convex.hypercubeSet x_hat Δ_k := by rfl

@[simp, grind =]
theorem mem_modifiedEstimatedSet_iff
    {X_est : Set (EuclideanSpace ℝ (Fin n_x))}
    {x_hat x : EuclideanSpace ℝ (Fin n_x)} {Δ_k : ℝ} :
    x ∈ modifiedEstimatedSet X_est x_hat Δ_k ↔
      x ∈ X_est ∧ x ∈ Convex.hypercubeSet x_hat Δ_k := Iff.rfl

/-- Centered-zonotope representation $\hat{\mathcal{X}}_k^{\mathrm{mod}} = \hat{\mathcal{X}}_k
\cap \langle \hat{x}(k), \Delta_k I_{n_x} \rangle$ when $0 \le \Delta_k$. -/
theorem modifiedEstimatedSet_eq_inter_hypercubeZonotope
    (X_est : Set (EuclideanSpace ℝ (Fin n_x)))
    (x_hat : EuclideanSpace ℝ (Fin n_x)) {Δ_k : ℝ} (hΔ : 0 ≤ Δ_k) :
    modifiedEstimatedSet X_est x_hat Δ_k =
      X_est ∩ (CenteredZonotope.hypercubeZonotope x_hat Δ_k).toSet := by
  rw [modifiedEstimatedSet_def, CenteredZonotope.toSet_hypercubeZonotope x_hat hΔ]

/-- Minimal-radius overbounding centered zonotope relation: `Z_bar` contains `S` and minimizes
the $\ell_\infty$ radius among all finite-generator centered zonotopes containing `S`. -/
def IsMinOverboundingZonotope
    (S : Set (EuclideanSpace ℝ (Fin n_x))) {ξ : Type*} [Fintype ξ]
    (Z_bar : CenteredZonotope (Fin n_x) ξ) : Prop :=
  S ⊆ Z_bar.toSet ∧
    ∀ (ξ' : Type) [Fintype ξ'] (Z' : CenteredZonotope (Fin n_x) ξ'),
      S ⊆ Z'.toSet → Z_bar.radius ≤ Z'.radius

theorem isMinOverboundingZonotope_def
    (S : Set (EuclideanSpace ℝ (Fin n_x))) {ξ : Type*} [Fintype ξ]
    (Z_bar : CenteredZonotope (Fin n_x) ξ) :
    IsMinOverboundingZonotope S Z_bar =
      (S ⊆ Z_bar.toSet ∧
        ∀ (ξ' : Type) [Fintype ξ'] (Z' : CenteredZonotope (Fin n_x) ξ'),
          S ⊆ Z'.toSet → Z_bar.radius ≤ Z'.radius) := by rfl

@[simp, grind =]
theorem isMinOverboundingZonotope_iff
    {S : Set (EuclideanSpace ℝ (Fin n_x))} {ξ : Type*} [Fintype ξ]
    {Z_bar : CenteredZonotope (Fin n_x) ξ} :
    IsMinOverboundingZonotope S Z_bar ↔
      S ⊆ Z_bar.toSet ∧
        ∀ (ξ' : Type) [Fintype ξ'] (Z' : CenteredZonotope (Fin n_x) ξ'),
          S ⊆ Z'.toSet → Z_bar.radius ≤ Z'.radius := Iff.rfl

/-- For $0 \le \Delta$, the hypercube zonotope
$\mathcal{H}(c, \Delta) = \langle c, \Delta I_{n_x} \rangle$ has radius at most $\Delta$. -/
theorem hypercubeZonotope_radius_le
    (c : EuclideanSpace ℝ (Fin n_x)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (CenteredZonotope.hypercubeZonotope c Δ).radius ≤ Δ := by
  rw [← CenteredZonotope.subset_hypercubeSet_iff _ hΔ,
    CenteredZonotope.center_hypercubeZonotope,
    CenteredZonotope.toSet_hypercubeZonotope c hΔ]

/-- In positive state dimension $1 \le n_x$ with $0 \le \Delta$, the hypercube zonotope
$\mathcal{H}(c, \Delta)$ has exact radius $\Delta$. -/
theorem hypercubeZonotope_radius_eq (hn : 1 ≤ n_x)
    (c : EuclideanSpace ℝ (Fin n_x)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (CenteredZonotope.hypercubeZonotope c Δ).radius = Δ := by
  refine le_antisymm (hypercubeZonotope_radius_le c hΔ) ?_
  let i₀ : Fin n_x := ⟨0, hn⟩
  let p : EuclideanSpace ℝ (Fin n_x) :=
    c + WithLp.toLp 2 (fun i : Fin n_x ↦ if i = i₀ then Δ else 0)
  have hp_mem : p ∈ (CenteredZonotope.hypercubeZonotope c Δ).toSet := by
    rw [CenteredZonotope.toSet_hypercubeZonotope c hΔ, Convex.mem_hypercubeSet_iff]
    intro i; dsimp [p]; split_ifs <;> simp [abs_of_nonneg hΔ, hΔ]
  have hrad := Convex.mem_hypercubeSet_iff.mp
    ((CenteredZonotope.hypercubeZonotope c Δ).subset_hypercubeSet_radius hp_mem) i₀
  simpa [p, CenteredZonotope.center_hypercubeZonotope, abs_of_nonneg hΔ] using hrad

/-- Every minimal-radius overbounding zonotope of `modifiedEstimatedSet X_est x_hat Δ_k`
($0 \le \Delta_k$) has $\ell_\infty$ radius at most $\Delta_k$. -/
theorem IsMinOverboundingZonotope.radius_le_of_modifiedEstimatedSet {ξ : Type*} [Fintype ξ]
    {X_est : Set (EuclideanSpace ℝ (Fin n_x))}
    {x_hat : EuclideanSpace ℝ (Fin n_x)} {Δ_k : ℝ}
    {X_bar_mod : CenteredZonotope (Fin n_x) ξ}
    (hmin : IsMinOverboundingZonotope (modifiedEstimatedSet X_est x_hat Δ_k) X_bar_mod)
    (hΔ : 0 ≤ Δ_k) :
    X_bar_mod.radius ≤ Δ_k := by
  have hsub : modifiedEstimatedSet X_est x_hat Δ_k ⊆
      (CenteredZonotope.hypercubeZonotope x_hat Δ_k).toSet := by
    rw [modifiedEstimatedSet_eq_inter_hypercubeZonotope X_est x_hat hΔ]
    exact Set.inter_subset_right
  exact (hmin.2 (Fin n_x) (CenteredZonotope.hypercubeZonotope x_hat Δ_k) hsub).trans
    (hypercubeZonotope_radius_le x_hat hΔ)

/-- Every minimal-radius overbounding zonotope $\bar{\mathcal{X}}_k^{\mathrm{mod}}$ of
$\hat{\mathcal{X}}_k^{\mathrm{mod}}$ has $\mathrm{rad}(\bar{\mathcal{X}}_k^{\mathrm{mod}}) \le
\Delta_k$. -/
theorem IsMinOverboundingZonotope.radius_le_pointErrorRadius {ξ : Type*} [Fintype ξ]
    {X_est : Set (EuclideanSpace ℝ (Fin n_x))}
    {x₀ x_hat₀ x_hat : EuclideanSpace ℝ (Fin n_x)}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ} {k : ℕ}
    {X_bar_mod : CenteredZonotope (Fin n_x) ξ}
    (hmin : IsMinOverboundingZonotope
      (modifiedEstimatedSet X_est x_hat (pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k))
      X_bar_mod)
    (hβ : ODE.IsClassKL β) (hα : 0 ≤ α) (hw : 0 ≤ w_bar) :
    X_bar_mod.radius ≤ pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k :=
  hmin.radius_le_of_modifiedEstimatedSet (pointErrorRadius_nonneg x₀ x_hat₀ v_bar hβ hα hw k)

/-- Asymptotic radius upper bound for any sequence of minimal-radius overbounding zonotopes
$\bar{\mathcal{X}}_k^{\mathrm{mod}}$ of $\hat{\mathcal{X}}_k^{\mathrm{mod}}$: for every
$\varepsilon > 0$, eventually $\mathrm{rad}(\bar{\mathcal{X}}_k^{\mathrm{mod}}) \le
\alpha \max(\bar{w}, \bar{v}) + \varepsilon$, independent of the adversarial attack signals. -/
theorem eventually_radius_minOverboundingZonotope_le {ξ : ℕ → Type*} [∀ k, Fintype (ξ k)]
    {X_est : ℕ → Set (EuclideanSpace ℝ (Fin n_x))}
    {x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x)}
    {x_hat : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    {X_bar_mod : ∀ k : ℕ, CenteredZonotope (Fin n_x) (ξ k)}
    (hmin : ∀ k : ℕ, IsMinOverboundingZonotope
      (modifiedEstimatedSet (X_est k) (x_hat k)
        (pointErrorRadius x₀ x_hat₀ β α w_bar v_bar k))
      (X_bar_mod k))
    (hβ : ODE.IsClassKL β) (hα : 0 ≤ α) (hw : 0 ≤ w_bar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (X_bar_mod k).radius ≤ α * max w_bar v_bar + ε := by
  have hev := (tendsto_pointErrorRadius x₀ x_hat₀ hβ α w_bar v_bar).eventually
    (Iio_mem_nhds (by linarith : α * max w_bar v_bar < α * max w_bar v_bar + ε))
  filter_upwards [hev] with k hk
  exact ((hmin k).radius_le_pointErrorRadius hβ hα hw).trans hk.le

private lemma pointErrorRadius_le_comparison_bound
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {c₀ x₀ x_hat₀ : EuclideanSpace ℝ (Fin n_x)}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {β : ℝ → ℝ → ℝ} {α : ℝ}
    (hX₀_compact : IsCompact X₀) (hx₀ : x₀ ∈ X₀)
    (hc₀ : x_hat₀ ∈ Convex.hypercubeSet c₀ (Convex.setRadius X₀ c₀))
    (hβ : ODE.IsClassKL β) (k : ℕ) :
    pointErrorRadius x₀ x_hat₀ β α W.radius (maxMeasNoiseRadius V) k ≤
      β (2 * max 1 (Real.sqrt n_x) * Convex.setRadius X₀ c₀) k +
        max α 1 * W.radius + max α 1 * maxMeasNoiseRadius V := by
  have hr₀ : 0 ≤ Convex.setRadius X₀ c₀ := Convex.setRadius_nonneg X₀ c₀
  have hc_pos : 0 < 2 * max 1 (Real.sqrt n_x) := by
    linarith [le_max_left (1 : ℝ) (Real.sqrt n_x)]
  have hx₀_dist : ‖c₀ - x₀‖ ≤ Real.sqrt n_x * Convex.setRadius X₀ c₀ := by
    simpa using Convex.norm_center_sub_le_sqrt_mul_setRadius hX₀_compact.isBounded c₀ hx₀
  have he₀_dist : ‖x_hat₀ - c₀‖ ≤ Real.sqrt n_x * Convex.setRadius X₀ c₀ := by
    simpa using Convex.norm_sub_le_sqrt_card_mul_of_mem_hypercubeSet hr₀ hc₀
  have htri : ‖x₀ - x_hat₀‖ ≤ ‖c₀ - x₀‖ + ‖x_hat₀ - c₀‖ := by
    have h := norm_add_le (x₀ - c₀) (c₀ - x_hat₀)
    rwa [sub_add_sub_cancel, norm_sub_rev x₀ c₀, norm_sub_rev c₀ x_hat₀] at h
  have hinit_norm : ‖x₀ - x_hat₀‖ ≤ 2 * max 1 (Real.sqrt n_x) * Convex.setRadius X₀ c₀ :=
    calc ‖x₀ - x_hat₀‖ ≤ ‖c₀ - x₀‖ + ‖x_hat₀ - c₀‖ := htri
      _ ≤ Real.sqrt n_x * Convex.setRadius X₀ c₀ +
            Real.sqrt n_x * Convex.setRadius X₀ c₀ := add_le_add hx₀_dist he₀_dist
      _ = 2 * Real.sqrt n_x * Convex.setRadius X₀ c₀ := by ring
      _ ≤ 2 * max 1 (Real.sqrt n_x) * Convex.setRadius X₀ c₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right 1 _) zero_le_two) hr₀
  have hβ_mono : β ‖x₀ - x_hat₀‖ k ≤
      β (2 * max 1 (Real.sqrt n_x) * Convex.setRadius X₀ c₀) k :=
    (hβ.isClassK_left (Nat.cast_nonneg k)).monotoneOn (norm_nonneg _)
      (mul_nonneg hc_pos.le hr₀) hinit_norm
  have hnoise : α * max W.radius (maxMeasNoiseRadius V) ≤
      max α 1 * W.radius + max α 1 * maxMeasNoiseRadius V :=
    calc α * max W.radius (maxMeasNoiseRadius V)
        ≤ max α 1 * max W.radius (maxMeasNoiseRadius V) :=
          mul_le_mul_of_nonneg_right (le_max_left α 1) (W.radius_nonneg.trans (le_max_left _ _))
      _ ≤ max α 1 * (W.radius + maxMeasNoiseRadius V) :=
          mul_le_mul_of_nonneg_left
            (max_le (le_add_of_nonneg_right (maxMeasNoiseRadius_nonneg V))
              (le_add_of_nonneg_left W.radius_nonneg))
            (lt_of_lt_of_le zero_lt_one (le_max_right α 1)).le
      _ = max α 1 * W.radius + max α 1 * maxMeasNoiseRadius V := mul_add _ _ _
  rw [pointErrorRadius_apply]
  linarith

/-- When $\bar{w} = \mathrm{rad}(\mathcal{W})$, $\bar{v} = \mathrm{rad}(\mathcal{V})$, and
the initial point estimate lies in $\mathcal{H}(c_0, \mathrm{rad}(\mathcal{X}_0))$ (in
particular whenever $\hat{x}(0) \in \mathcal{X}_0$), `modifiedEstimatedSet` satisfies
`IsSetStableEstimate` with comparison functions depending only on $(n_x, \beta, \alpha)$. -/
theorem modifiedEstimatedSet_isSetStableEstimate
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {c₀ : EuclideanSpace ℝ (Fin n_x)}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X_est : ℕ → Set (EuclideanSpace ℝ (Fin n_x))}
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α : ℝ}
    (hX₀_compact : IsCompact X₀) (hx₀ : x 0 ∈ X₀)
    (hc₀ : E (fun i ↦ y i 0) (u 0) ∈ Convex.hypercubeSet c₀ (Convex.setRadius X₀ c₀))
    (hE : IsSecurePointEstimator E x u w v y β α W.radius (maxMeasNoiseRadius V)) :
    let c_scale : ℝ := 2 * max 1 (Real.sqrt n_x)
    let β' : ℝ → ℝ → ℝ := fun r t ↦ β (c_scale * r) t
    let γ : ℝ → ℝ := fun r ↦ max α 1 * r
    IsSetStableEstimate X₀ c₀ W V
      (fun k ↦ modifiedEstimatedSet (X_est k) (E (fun i ↦ y i k) (u k))
        (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α
          W.radius (maxMeasNoiseRadius V) k))
      (fun k ↦ E (fun i ↦ y i k) (u k)) β' γ γ := by
  intro c_scale β' γ
  have hc_pos : 0 < c_scale := by
    dsimp [c_scale]; linarith [le_max_left (1 : ℝ) (Real.sqrt n_x)]
  refine ⟨hE.classKL.comp_left (ODE.isClassK_mul_left hc_pos),
    ODE.isClassKInf_mul_left (lt_of_lt_of_le zero_lt_one (le_max_right α 1)),
    ODE.isClassKInf_mul_left (lt_of_lt_of_le zero_lt_one (le_max_right α 1)),
    hX₀_compact.isBounded, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hΔ := hE.pointErrorRadius_nonneg k
    have hsub : modifiedEstimatedSet (X_est k) (E (fun i ↦ y i k) (u k))
        (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α
          W.radius (maxMeasNoiseRadius V) k) ⊆
        (CenteredZonotope.hypercubeZonotope (E (fun i ↦ y i k) (u k))
          (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α
            W.radius (maxMeasNoiseRadius V) k)).toSet := by
      rw [modifiedEstimatedSet_eq_inter_hypercubeZonotope _ _ hΔ]
      exact Set.inter_subset_right
    exact (CenteredZonotope.hypercubeZonotope _ _).isCompact_toSet.isBounded.subset hsub
  · exact (Convex.setRadius_le_of_subset_hypercubeSet (hE.pointErrorRadius_nonneg k)
      Set.inter_subset_right).trans
        (pointErrorRadius_le_comparison_bound hX₀_compact hx₀ hc₀ hE.classKL k)

/-- Any sequence of minimal-radius overbounding zonotopes $\bar{\mathcal{X}}_k^{\mathrm{mod}}$
of `modifiedEstimatedSet` with $\bar{w} = \mathrm{rad}(\mathcal{W})$ and
$\bar{v} = \mathrm{rad}(\mathcal{V})$ satisfies `IsSetStableEstimate`. -/
theorem minOverboundingZonotope_isSetStableEstimate {ξ : ℕ → Type*} [∀ k, Fintype (ξ k)]
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {c₀ : EuclideanSpace ℝ (Fin n_x)}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X_est : ℕ → Set (EuclideanSpace ℝ (Fin n_x))}
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α : ℝ}
    {X_bar_mod : ∀ k : ℕ, CenteredZonotope (Fin n_x) (ξ k)}
    (hX₀_compact : IsCompact X₀) (hx₀ : x 0 ∈ X₀)
    (hc₀ : E (fun i ↦ y i 0) (u 0) ∈ Convex.hypercubeSet c₀ (Convex.setRadius X₀ c₀))
    (hE : IsSecurePointEstimator E x u w v y β α W.radius (maxMeasNoiseRadius V))
    (hmin : ∀ k : ℕ, IsMinOverboundingZonotope
      (modifiedEstimatedSet (X_est k) (E (fun i ↦ y i k) (u k))
        (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α
          W.radius (maxMeasNoiseRadius V) k))
      (X_bar_mod k)) :
    let c_scale : ℝ := 2 * max 1 (Real.sqrt n_x)
    let β' : ℝ → ℝ → ℝ := fun r t ↦ β (c_scale * r) t
    let γ : ℝ → ℝ := fun r ↦ max α 1 * r
    IsSetStableEstimate X₀ c₀ W V
      (fun k ↦ (X_bar_mod k).toSet) (fun k ↦ (X_bar_mod k).center) β' γ γ := by
  intro c_scale β' γ
  have hmod := modifiedEstimatedSet_isSetStableEstimate
    (X_est := X_est) hX₀_compact hx₀ hc₀ hE
  dsimp only at hmod
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2.1,
    fun k ↦ (X_bar_mod k).isCompact_toSet.isBounded, fun k ↦ ?_⟩
  rw [← CenteredZonotope.radius_def]
  exact ((hmin k).radius_le_pointErrorRadius hE.classKL hE.alpha_nonneg hE.w_bar_nonneg).trans
    (pointErrorRadius_le_comparison_bound hX₀_compact hx₀ hc₀ hE.classKL k)

end ModifiedEstimate

/-! ### Modified Estimation Error Bounds and Two-Dimensional Counterexample -/

section ModifiedErrorBounds

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}

private lemma state_mem_s3eEstimatedSet_aux
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    (hx : IsStateTrajectory A B x u w) (hy : IsSensorMeasurement C x v a y)
    (ha : IsMaxAttackedSensors a q) (hcJ : c_J ≤ p - q) (hx₀ : x 0 ∈ X₀)
    (hw : ∀ k : ℕ, w k ∈ W.toSet) (hv : ∀ (i : Fin p) (k : ℕ), v i k ∈ (V i).toSet) :
    ∀ k : ℕ, x k ∈ s3eEstimatedSet A B C W V X₀ c_J u y k
  | 0 => by simpa using hx₀
  | k + 1 => by
      rw [s3eEstimatedSet_succ, s3eTimeUpdateSet_def, mem_estimatedSetFromPred_iff]
      obtain ⟨J, hJ_sub, hJ_card⟩ :=
        Finset.exists_subset_card_eq (hcJ.trans (card_safeSensors_ge ha (k + 1)))
      refine ⟨J, mem_sensorCombinations_iff.mpr hJ_card, mem_agreementSet_iff.mpr fun i hi ↦ ?_⟩
      rw [mem_measUpdateSet_iff]
      refine ⟨?_, ?_⟩
      · rw [isStateTrajectory_iff.mp hx k]
        exact next_state_mem_timeUpdateSet A B (u k)
          (state_mem_s3eEstimatedSet_aux hx hy ha hcJ hx₀ hw hv k) (hw k)
      · have hy_eq := isSensorMeasurement_iff.mp hy i (k + 1)
        rw [mem_safeSensors_iff.mp (hJ_sub hi), add_zero] at hy_eq
        rw [outputMeasSet_eq_singleton_sub, eq_sub_of_add_eq hy_eq.symm]
        exact Set.sub_mem_sub (Set.mem_singleton _) (hv i (k + 1))

private lemma stackedSensorMatrix_mulVec_apply
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ) (J : Finset (Fin p))
    (z : Fin n_x → ℝ) (i : Fin p) (hi : i ∈ J) (r : Fin (m i)) :
    (stackedSensorMatrix C J *ᵥ z) ⟨⟨i, hi⟩, r⟩ = (C i *ᵥ z) r := by
  simp only [Matrix.mulVec, dotProduct, stackedSensorMatrix_apply]

/-- Guaranteed state inclusion $x(k) \in \hat{\mathcal{X}}_k^{\mathrm{mod}}$ at every step
$k \in \mathbb{N}$ under redundant observability, initial state inclusion, bounded process and
measurement noise, a secure point-based estimator, and strict-minority sensor attacks. -/
theorem state_mem_modifiedEstimatedSet
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ}
    (hx : IsStateTrajectory A B x u w) (hy : IsSensorMeasurement C x v a y)
    (hobs : IsRedundantlyObservable A C q c_J) (hx₀ : x 0 ∈ X₀)
    (hw : ∀ k : ℕ, w k ∈ W.toSet) (hv : ∀ (i : Fin p) (k : ℕ), v i k ∈ (V i).toSet)
    (hE : IsSecurePointEstimator E x u w v y β α w_bar v_bar)
    (ha : IsStrictMinorityAttacked a q) (k : ℕ) :
    x k ∈ modifiedEstimatedSet (s3eEstimatedSet A B C W V X₀ c_J u y k)
      (E (fun i ↦ y i k) (u k))
      (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar k) := by
  rw [mem_modifiedEstimatedSet_iff]
  refine ⟨state_mem_s3eEstimatedSet_aux hx hy ha.isMaxAttackedSensors
    (isRedundantlyObservable_iff.mp hobs).1 hx₀ hw hv k,
    Convex.mem_hypercubeSet_iff.mpr fun j ↦ ?_⟩
  have herr := hE.error_bound k
  rw [norm_sub_rev (E (fun i ↦ y i 0) (u 0)) (x 0)] at herr
  calc |x k j - E (fun i ↦ y i k) (u k) j|
      = ‖(x k - E (fun i ↦ y i k) (u k)) j‖ := by rw [Real.norm_eq_abs, PiLp.sub_apply]
    _ ≤ ‖x k - E (fun i ↦ y i k) (u k)‖ := PiLp.norm_apply_le _ j
    _ = ‖E (fun i ↦ y i k) (u k) - x k‖ := norm_sub_rev _ _
    _ ≤ pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar k := herr

/-- Sharp $\ell_\infty$ and $\ell_2$ estimation error bounds on any minimal-radius overbounding
zonotope $\bar{\mathcal{X}}_k^{\mathrm{mod}}$ of $\hat{\mathcal{X}}_k^{\mathrm{mod}}$:
1. $x(k) \in \bar{\mathcal{X}}_k^{\mathrm{mod}}$,
2. $\mathrm{rad}(\bar{\mathcal{X}}_k^{\mathrm{mod}}) \le \Delta_k$,
3. $\|\hat{c}_x^{\mathrm{mod}}(k) - x(k)\|_\infty \le \Delta_k$ (unscaled $\ell_\infty$ bound),
4. $\|\hat{c}_x^{\mathrm{mod}}(k) - x(k)\|_2 \le \sqrt{n_x}\,\Delta_k$ (sharp Euclidean $\ell_2$
   bound),
5. $\|\hat{x}(k) - x(k)\|_2 \le \Delta_k$ for the pruning hypercube center $\hat{x}(k)$
   itself. -/
theorem modified_estimation_error_bounds {ξ : Type*} [Fintype ξ]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
    {E : (∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) →
      EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    {β : ℝ → ℝ → ℝ} {α w_bar v_bar : ℝ} {k : ℕ}
    {X_bar_mod : CenteredZonotope (Fin n_x) ξ}
    (hx : IsStateTrajectory A B x u w) (hy : IsSensorMeasurement C x v a y)
    (hobs : IsRedundantlyObservable A C q c_J) (hx₀ : x 0 ∈ X₀)
    (hw : ∀ k : ℕ, w k ∈ W.toSet) (hv : ∀ (i : Fin p) (k : ℕ), v i k ∈ (V i).toSet)
    (hE : IsSecurePointEstimator E x u w v y β α w_bar v_bar)
    (ha : IsStrictMinorityAttacked a q)
    (hmin : IsMinOverboundingZonotope
      (modifiedEstimatedSet (s3eEstimatedSet A B C W V X₀ c_J u y k)
        (E (fun i ↦ y i k) (u k))
        (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar k))
      X_bar_mod) :
    let Δ_k := pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar k
    x k ∈ X_bar_mod.toSet ∧
      X_bar_mod.radius ≤ Δ_k ∧
      ‖(X_bar_mod.center - x k).ofLp‖ ≤ Δ_k ∧
      ‖X_bar_mod.center - x k‖ ≤ Real.sqrt n_x * Δ_k ∧
      ‖E (fun i ↦ y i k) (u k) - x k‖ ≤ Δ_k := by
  intro Δ_k
  have hx_bar : x k ∈ X_bar_mod.toSet :=
    hmin.1 (state_mem_modifiedEstimatedSet hx hy hobs hx₀ hw hv hE ha k)
  have hrad : X_bar_mod.radius ≤ Δ_k :=
    hmin.radius_le_pointErrorRadius hE.classKL hE.alpha_nonneg hE.w_bar_nonneg
  have hlinf : ‖(X_bar_mod.center - x k).ofLp‖ ≤ Δ_k := by
    have h1 := (Convex.mem_hypercubeSet_iff_pi_norm_le X_bar_mod.radius_nonneg).mp
      (X_bar_mod.subset_hypercubeSet_radius hx_bar)
    have hneg : (X_bar_mod.center - x k).ofLp = -(x k - X_bar_mod.center).ofLp := by ext i; simp
    rw [hneg, norm_neg]
    exact h1.trans hrad
  have hl2 : ‖X_bar_mod.center - x k‖ ≤ Real.sqrt n_x * Δ_k := by
    have h1 : ‖X_bar_mod.center - x k‖ ≤ Real.sqrt n_x * X_bar_mod.radius := by
      simpa using X_bar_mod.norm_sub_center_le_sqrt_mul_radius hx_bar
    exact h1.trans (mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg n_x))
  have hpt : ‖E (fun i ↦ y i k) (u k) - x k‖ ≤ Δ_k := by
    have herr := hE.error_bound k
    rwa [norm_sub_rev (E (fun i ↦ y i 0) (u 0)) (x 0)] at herr
  exact ⟨hx_bar, hrad, hlinf, hl2, hpt⟩

end ModifiedErrorBounds

/-- Two-dimensional counterexample ($n_x = 2, p = 3, q = 1, c_{\mathsf{J}} = 2$) showing that
the unscaled Euclidean bound $\|\hat{c}_x^{\mathrm{mod}}(k) - x(k)\|_2 \le \Delta_k$ does not
hold without the $\sqrt{n_x}$ factor: `StandingAssumptions`, `IsSecurePointEstimator`,
`IsStrictMinorityAttacked`, and `IsMinOverboundingZonotope` all hold at $k = 0$ while
$\|\hat{c}_x^{\mathrm{mod}}(0) - x(0)\|_2 = \sqrt{13/10} > 1 = \Delta_0$. -/
theorem counterexample_prop3_unscaled_l2_bound :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (W : CenteredZonotope (Fin 2) (Fin 2))
      (V : Fin 3 → CenteredZonotope (Fin 2) (Fin 2)) (X₀ : Set (EuclideanSpace ℝ (Fin 2)))
      (E : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → EuclideanSpace ℝ (Fin 2)) (v a y : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2))
      (β : ℝ → ℝ → ℝ) (α w_bar v_bar : ℝ) (X_bar_mod : CenteredZonotope (Fin 2) (Fin 2)),
      StandingAssumptions A B C W V X₀ 1 2 x u w v a y ∧
        IsSecurePointEstimator E x u w v y β α w_bar v_bar ∧
        IsStrictMinorityAttacked a 1 ∧
        IsMinOverboundingZonotope
          (modifiedEstimatedSet (s3eEstimatedSet A B C W V X₀ 2 u y 0)
            (E (fun i ↦ y i 0) (u 0))
            (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar 0))
          X_bar_mod ∧
        pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β α w_bar v_bar 0 <
          ‖X_bar_mod.center - x 0‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let C : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let W : CenteredZonotope (Fin 2) (Fin 2) := CenteredZonotope.hypercubeZonotope 0 0
  let V : Fin 3 → CenteredZonotope (Fin 2) (Fin 2) :=
    fun _ ↦ CenteredZonotope.hypercubeZonotope 0 0
  let c_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := Convex.hypercubeSet c_init 1
  let x_hat₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let E : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun _ u_k ↦ if u_k 0 = 0 then 0 else x_hat₀
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then WithLp.toLp 2 ![1] else 0
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let v : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let a : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i _ ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0
  let y : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i k ↦ WithLp.toLp 2 (C i *ᵥ (x k).ofLp) + v i k + a i k
  let β : ℝ → ℝ → ℝ := fun r t ↦ 1 * r * Real.exp (-1 * t)
  let X_bar_mod : CenteredZonotope (Fin 2) (Fin 2) :=
    CenteredZonotope.hypercubeZonotope (WithLp.toLp 2 ![7 / 10, 9 / 10]) (9 / 10)
  have hβ : ODE.IsClassKL β := ODE.isClassKL_mul_exp zero_lt_one zero_lt_one
  have ha_strict : IsStrictMinorityAttacked a 1 := by
    refine ⟨by omega, fun k ↦ ?_⟩
    have hsub : attackedSensors a k ⊆ ({0} : Finset (Fin 3)) := fun i hi ↦ by
      rw [mem_attackedSensors_iff] at hi
      rw [Finset.mem_singleton]
      by_contra hne; exact hi (by simp [a, hne])
    exact (Finset.card_le_card hsub).trans (by simp)
  have hobs : IsRedundantlyObservable A C 1 2 := by
    rw [isRedundantlyObservable_iff]
    refine ⟨by omega, fun J hJ ↦ Matrix.isObservable_iff_forall_eq_zero.mpr fun z hz ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have hz0 := hz 0
    simp only [pow_zero, Matrix.mul_one] at hz0
    ext r
    have hr := congr_arg (fun f ↦ f ⟨⟨i₀, hi₀⟩, r⟩) hz0
    dsimp only [Pi.zero_apply] at hr
    rw [stackedSensorMatrix_mulVec_apply] at hr
    simpa [C] using hr
  have hX₀_eq : X₀ = (CenteredZonotope.hypercubeZonotope c_init 1).toSet :=
    (CenteredZonotope.toSet_hypercubeZonotope c_init zero_le_one).symm
  have hstand : StandingAssumptions A B C W V X₀ 1 2 x u w v a y :=
    { state_traj := isStateTrajectory_iff.mpr fun _ ↦ by simp [A, B, x, w]
      sensor_meas := isSensorMeasurement_iff.mpr fun _ _ ↦ rfl
      max_attacks := ha_strict.isMaxAttackedSensors
      redundant_obs := hobs
      compact_init :=
        (hX₀_eq ▸ (CenteredZonotope.hypercubeZonotope c_init 1).isCompact_toSet).isBounded
      init_mem := Convex.mem_hypercubeSet_iff.mpr fun i ↦ by fin_cases i <;> simp [x, c_init]
      proc_noise_mem := fun _ ↦ by
        simpa only [w, W, CenteredZonotope.center_hypercubeZonotope] using W.center_mem
      meas_noise_mem := fun i _ ↦ by
        simpa only [v, V, CenteredZonotope.center_hypercubeZonotope] using (V i).center_mem }
  have hnorm_hat₀ : ‖x_hat₀‖ = 1 := by
    have hsq : ‖x_hat₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x_hat₀]; norm_num
    nlinarith [norm_nonneg x_hat₀]
  have he0 : E (fun i ↦ y i 0) (u 0) = x_hat₀ := by simp [E, u]
  have hΔ0 : pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β 0 0 0 0 = 1 := by
    rw [pointErrorRadius_apply, he0]; simp [x, hnorm_hat₀, β]
  have hE : IsSecurePointEstimator E x u w v y β 0 0 0 :=
    ⟨hβ, le_rfl, le_rfl, le_rfl, fun _ ↦ by simp [w], fun _ _ ↦ by simp [v], fun k ↦ by
      rcases k with _ | k
      · rw [he0]; simp [x, hnorm_hat₀, β]
      · have hek : E (fun i ↦ y i (k + 1)) (u (k + 1)) = 0 := by simp [E, u]
        rw [hek, he0]
        simpa [x, hnorm_hat₀] using hβ.nonneg zero_le_one (Nat.cast_nonneg (k + 1))⟩
  have hmin : IsMinOverboundingZonotope
      (modifiedEstimatedSet (s3eEstimatedSet A B C W V X₀ 2 u y 0)
        (E (fun i ↦ y i 0) (u 0))
        (pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β 0 0 0 0)) X_bar_mod := by
    rw [s3eEstimatedSet_zero, hΔ0, he0, isMinOverboundingZonotope_iff]
    refine ⟨?_, fun ξ' _ Z' hZ' ↦ ?_⟩
    · rw [CenteredZonotope.toSet_hypercubeZonotope _ (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      intro z hz
      rw [mem_modifiedEstimatedSet_iff, Convex.mem_hypercubeSet_iff,
        Convex.mem_hypercubeSet_iff] at hz
      refine Convex.mem_hypercubeSet_iff.mpr fun i ↦ ?_
      fin_cases i
      · have h1 := abs_le.mp (hz.1 0); have h2 := abs_le.mp (hz.2 0)
        simp only [c_init, x_hat₀, Matrix.cons_val_zero] at h1 h2
        simp only [Fin.zero_eta, Matrix.cons_val_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h1 := abs_le.mp (hz.1 1); have h2 := abs_le.mp (hz.2 1)
        simp only [c_init, x_hat₀, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ modifiedEstimatedSet X₀ x_hat₀ 1 := by
        rw [mem_modifiedEstimatedSet_iff, Convex.mem_hypercubeSet_iff,
          Convex.mem_hypercubeSet_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [c_init, x_hat₀] <;> norm_num
      have hp1 : WithLp.toLp 2 ![0, 9 / 5] ∈ modifiedEstimatedSet X₀ x_hat₀ 1 := by
        rw [mem_modifiedEstimatedSet_iff, Convex.mem_hypercubeSet_iff,
          Convex.mem_hypercubeSet_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [c_init, x_hat₀] <;> norm_num
      have hb0 := abs_le.mp (Convex.mem_hypercubeSet_iff.mp
        (Z'.subset_hypercubeSet_radius (hZ' hp0)) 1)
      have hb1 := abs_le.mp (Convex.mem_hypercubeSet_iff.mp
        (Z'.subset_hypercubeSet_radius (hZ' hp1)) 1)
      simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hb0 hb1
      exact (hypercubeZonotope_radius_le _ (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans (by linarith)
  have hgt : pointErrorRadius (x 0) (E (fun i ↦ y i 0) (u 0)) β 0 0 0 0 <
      ‖X_bar_mod.center - x 0‖ := by
    rw [hΔ0]
    have hsq : (1 : ℝ) ^ 2 < ‖X_bar_mod.center - x 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [X_bar_mod, x]; norm_num
    nlinarith [norm_nonneg (X_bar_mod.center - x 0)]
  exact ⟨A, B, C, W, V, X₀, E, x, u, w, v, a, y, β, 0, 0, 0, X_bar_mod,
    hstand, hE, ha_strict, hmin, hgt⟩

/-! ### Two-Dimensional Four-Sensor Benchmark and Three-of-Four Clique Estimator -/

/-- Planar state transition matrix $A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$. -/
def sec71A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c : Fin 2 ↦ if r = 0 then (if c = 0 then 1 else 0) else 1

/-- Four-sensor planar observation matrices
$C_1 = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$,
$C_2 = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$,
$C_3 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, and
$C_4 = \begin{bmatrix} 1 & 2 \\ 2 & 1 \end{bmatrix}$. -/
def sec71C : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r c ↦ if r = c then 1 else 0
  | 1 => Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then 0 else 1
  | 2 => Matrix.of fun r c ↦ if r = c then 0 else 1
  | 3 => Matrix.of fun r c ↦ if r = c then 1 else 2

/-- Planar process-noise hypercube zonotope $\mathcal{W} = \langle 0, 0.02 I_2 \rangle$. -/
noncomputable def sec71W : CenteredZonotope (Fin 2) (Fin 2) :=
  CenteredZonotope.hypercubeZonotope 0 (1 / 50)

/-- Four-sensor planar measurement-noise hypercube zonotopes
$\mathcal{V}_i = \langle 0, I_2 \rangle$. -/
noncomputable def sec71V : Fin 4 → CenteredZonotope (Fin 2) (Fin 2) :=
  fun _ ↦ CenteredZonotope.hypercubeZonotope 0 1

private noncomputable def sec71CInv : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r c ↦ if r = c then 1 else 0
  | 1 => Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then 0 else 1) else (if c = 0 then 1 else -1)
  | 2 => Matrix.of fun r c ↦ if r = c then 0 else 1
  | 3 => Matrix.of fun r c ↦ if r = c then -(1 / 3) else 2 / 3

private lemma sec71CInv_mul_sec71C (i : Fin 4) : sec71CInv i * sec71C i = 1 := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [sec71CInv, sec71C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Every nonempty sensor subset $J \subseteq \mathrm{Fin}\,4$ makes
`(sec71A, stackedSensorMatrix sec71C J)` observable. -/
theorem sec71_isObservable_of_nonempty {J : Finset (Fin 4)} (hJ : J.Nonempty) :
    Matrix.IsObservable sec71A (stackedSensorMatrix sec71C J) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro z hz
  obtain ⟨i₀, hi₀⟩ := hJ
  have hz0 := hz 0
  simp only [pow_zero, Matrix.mul_one] at hz0
  have hCi₀ : sec71C i₀ *ᵥ z = 0 := by
    ext r
    have hr := congr_arg (fun f ↦ f ⟨⟨i₀, hi₀⟩, r⟩) hz0
    dsimp only [Pi.zero_apply] at hr
    rwa [stackedSensorMatrix_mulVec_apply] at hr
  calc z = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
    _ = (sec71CInv i₀ * sec71C i₀) *ᵥ z := by rw [sec71CInv_mul_sec71C]
    _ = sec71CInv i₀ *ᵥ (sec71C i₀ *ᵥ z) :=
        (Matrix.mulVec_mulVec z (sec71CInv i₀) (sec71C i₀)).symm
    _ = 0 := by rw [hCi₀, Matrix.mulVec_zero]

/-- Redundant observability of `(sec71A, sec71C)` for $q = 2$ and $c_{\mathsf{J}} = 2$. -/
theorem sec71_isRedundantlyObservable : IsRedundantlyObservable sec71A sec71C 2 2 :=
  isRedundantlyObservable_iff.mpr
    ⟨by omega, fun _ hJ ↦ sec71_isObservable_of_nonempty (Finset.card_pos.mp (by omega))⟩

/-- Redundant observability of `(sec71A, sec71C)` for $q = 1$ and $c_{\mathsf{J}} = 2$. -/
theorem sec71_isRedundantlyObservable_one : IsRedundantlyObservable sec71A sec71C 1 2 :=
  isRedundantlyObservable_iff.mpr
    ⟨by omega, fun _ hJ ↦ sec71_isObservable_of_nonempty (Finset.card_pos.mp (by omega))⟩

/-- Concrete four-sensor witness ($p = 4, q = 2, c_{\mathsf{J}} = 2$) with rotating two-sensor
unboundedly growing attacks: `StandingAssumptions` and exact state inclusion in
`s3eEstimatedSet` hold at every step $k \in \mathbb{N}$, whereas `IsStrictMinorityAttacked`
fails ($2q = p$). -/
theorem sec71_standingAssumptions_witness :
    ∃ (X₀ : Set (EuclideanSpace ℝ (Fin 2))) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (u : ℕ → EuclideanSpace ℝ (Fin 1)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
      (v a y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2)),
      StandingAssumptions sec71A 0 sec71C sec71W sec71V X₀ 2 2 x u w v a y ∧
        (∀ k : ℕ, (attackedSensors a k).card = 2) ∧
        ¬ IsStrictMinorityAttacked a 2 ∧
        ∀ k : ℕ, x k ∈ s3eEstimatedSet sec71A 0 sec71C sec71W sec71V X₀ 2 u y k := by
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := Convex.hypercubeSet 0 1
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 100, -1 / 100]
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![1 / 2, -1 / 2])
      (fun k x_k ↦ WithLp.toLp 2 (sec71A *ᵥ x_k.ofLp) + w k)
  let v : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1 / 2, -1 / 2]
  let a : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) := fun i k ↦
    if i.1 = k % 4 ∨ i.1 = (k + 1) % 4 then (k + 1 : ℝ) • WithLp.toLp 2 ![1, 1] else 0
  let y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i k ↦ WithLp.toLp 2 (sec71C i *ᵥ (x k).ofLp) + v i k + a i k
  have ha_card : ∀ k : ℕ, (attackedSensors a k).card = 2 := fun k ↦ by
    let i₁ : Fin 4 := ⟨k % 4, Nat.mod_lt k (by decide)⟩
    let i₂ : Fin 4 := ⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by decide)⟩
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp [i₁, i₂] at hv; omega
    have hset : attackedSensors a k = {i₁, i₂} := by
      ext i
      rw [mem_attackedSensors_iff, Finset.mem_insert, Finset.mem_singleton]
      dsimp [a]
      split_ifs with hcond
      · have hne : ((k + 1 : ℝ) • WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) ≠ 0 := fun hzero ↦ by
          have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hzero
          simp only [PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero,
            smul_eq_mul, mul_one] at h0
          linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
        refine ⟨fun _ ↦ ?_, fun _ ↦ hne⟩
        rcases hcond with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h2)
      · refine ⟨fun h ↦ (h rfl).elim, fun h ↦ (hcond ?_).elim⟩
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hset, Finset.card_pair hi₁₂]
  have hX₀_eq : X₀ = (CenteredZonotope.hypercubeZonotope 0 1).toSet :=
    (CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one).symm
  have hw_mem : ∀ k : ℕ, w k ∈ sec71W.toSet := fun _ ↦ by
    rw [sec71W, CenteredZonotope.toSet_hypercubeZonotope 0 (by norm_num : (0 : ℝ) ≤ 1 / 50),
      Convex.mem_hypercubeSet_iff]
    intro r; fin_cases r <;> simp [w] <;> norm_num
  have hv_mem : ∀ (i : Fin 4) (k : ℕ), v i k ∈ (sec71V i).toSet := fun _ _ ↦ by
    rw [sec71V, CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one,
      Convex.mem_hypercubeSet_iff]
    intro r; fin_cases r <;> simp [v] <;> norm_num
  have hx_traj : IsStateTrajectory sec71A 0 x u w :=
    isStateTrajectory_iff.mpr fun _ ↦ by simp [x, u]
  have hx₀_mem : x 0 ∈ X₀ :=
    Convex.mem_hypercubeSet_iff.mpr fun r ↦ by fin_cases r <;> simp [x] <;> norm_num
  have hmax : IsMaxAttackedSensors a 2 :=
    isMaxAttackedSensors_iff.mpr ⟨by omega, fun k ↦ (ha_card k).le⟩
  have hstand : StandingAssumptions sec71A 0 sec71C sec71W sec71V X₀ 2 2 x u w v a y :=
    { state_traj := hx_traj, sensor_meas := isSensorMeasurement_iff.mpr fun _ _ ↦ rfl
      max_attacks := hmax, redundant_obs := sec71_isRedundantlyObservable
      compact_init :=
        (hX₀_eq ▸ (CenteredZonotope.hypercubeZonotope 0 1).isCompact_toSet).isBounded
      init_mem := hx₀_mem, proc_noise_mem := hw_mem, meas_noise_mem := hv_mem }
  refine ⟨X₀, x, u, w, v, a, y, hstand, ha_card, ?_, fun k ↦
    state_mem_s3eEstimatedSet_aux hx_traj (isSensorMeasurement_iff.mpr fun _ _ ↦ rfl)
      hmax (by omega) hx₀_mem hw_mem hv_mem k⟩
  rw [isStrictMinorityAttacked_iff]; omega

private noncomputable def sec71Cand
    (y_k : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (sec71CInv i *ᵥ (y_k i).ofLp)

private def sec71Pick (o : Fin 4) : Fin 4 := if o = 0 then 1 else 0

private lemma sec71Pick_mem_erase (o : Fin 4) :
    sec71Pick o ∈ (Finset.univ : Finset (Fin 4)).erase o := by fin_cases o <;> decide

private noncomputable def sec71CliqueScore
    (y_k : Fin 4 → EuclideanSpace ℝ (Fin 2)) (o : Fin 4) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase o,
    ‖sec71Cand y_k (sec71Pick o) - sec71Cand y_k j‖

/-- Explicit measurement-driven secure point-based estimator for the four-sensor planar plant
`(sec71A, sec71C)`: selects the three-of-four sensor clique minimizing total pairwise
disagreement among the inverted sensor readings $C_i^{-1} y_i(k)$. -/
noncomputable def sec71SecureEstimator {n_u : ℕ}
    (y_k : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (_u_k : EuclideanSpace ℝ (Fin n_u)) : EuclideanSpace ℝ (Fin 2) :=
  let hmin := Finset.exists_min_image Finset.univ (sec71CliqueScore y_k) Finset.univ_nonempty
  sec71Cand y_k (sec71Pick (Classical.choose hmin))

private lemma sec71CInv_coord_bound (i : Fin 4) (u : Fin 2 → ℝ) {v_bar : ℝ}
    (hu0 : |u 0| ≤ v_bar) (hu1 : |u 1| ≤ v_bar) (r : Fin 2) :
    |(sec71CInv i *ᵥ u) r| ≤ 2 * v_bar := by
  rw [abs_le] at hu0 hu1 ⊢
  fin_cases i <;> fin_cases r <;>
    simp only [sec71CInv, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one] <;>
    constructor <;> linarith

private lemma sec71Cand_safe_error {x_k : EuclideanSpace ℝ (Fin 2)}
    {v_k a_k y_k : Fin 4 → EuclideanSpace ℝ (Fin 2)} {v_bar : ℝ} (hv_nn : 0 ≤ v_bar)
    (hy_k : ∀ i : Fin 4, y_k i = WithLp.toLp 2 (sec71C i *ᵥ x_k.ofLp) + v_k i + a_k i)
    (hv_bound : ∀ i : Fin 4, ‖(v_k i).ofLp‖ ≤ v_bar) {i : Fin 4} (hsafe : a_k i = 0) :
    ‖sec71Cand y_k i - x_k‖ ≤ 3 * v_bar := by
  have hdiff : sec71Cand y_k i - x_k = WithLp.toLp 2 (sec71CInv i *ᵥ (v_k i).ofLp) := by
    have hyi := hy_k i; rw [hsafe, add_zero] at hyi
    have hmul : sec71CInv i *ᵥ (y_k i).ofLp = x_k.ofLp + sec71CInv i *ᵥ (v_k i).ofLp := by
      have hlin : (y_k i).ofLp = sec71C i *ᵥ x_k.ofLp + (v_k i).ofLp := by rw [hyi]; rfl
      rw [hlin, Matrix.mulVec_add, Matrix.mulVec_mulVec, sec71CInv_mul_sec71C,
        Matrix.one_mulVec]
    ext r
    change (sec71CInv i *ᵥ (y_k i).ofLp) r - x_k r = (sec71CInv i *ᵥ (v_k i).ofLp) r
    rw [hmul, Pi.add_apply, add_sub_cancel_left]
  have hcoord := sec71CInv_coord_bound i (v_k i).ofLp
    ((norm_le_pi_norm (v_k i).ofLp 0).trans (hv_bound i))
    ((norm_le_pi_norm (v_k i).ofLp 1).trans (hv_bound i))
  have hsq : ‖sec71Cand y_k i - x_k‖ ^ 2 ≤ (3 * v_bar) ^ 2 := by
    rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : ‖(sec71CInv i *ᵥ (v_k i).ofLp) 0‖ ^ 2 ≤ (2 * v_bar) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by linarith : 0 ≤ 2 * v_bar)] using hcoord 0)
    have hc1 : ‖(sec71CInv i *ᵥ (v_k i).ofLp) 1‖ ^ 2 ≤ (2 * v_bar) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by linarith : 0 ≤ 2 * v_bar)] using hcoord 1)
    nlinarith
  exact le_of_sq_le_sq hsq (by linarith)

/-- Instantaneous attack-independent Euclidean error bound
$\|\mathrm{sec71SecureEstimator}(y(k), u(k)) - x(k)\|_2 \le 21\,\bar{v}$ under arbitrary
unbounded one-sensor attacks (`IsStrictMinorityAttacked a 1`). -/
theorem sec71SecureEstimator_error_le {n_u : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {v a y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2)} {v_bar : ℝ}
    (hy : IsSensorMeasurement sec71C x v a y) (ha : IsStrictMinorityAttacked a 1)
    (hv_nn : 0 ≤ v_bar) (hv_bound : ∀ (i : Fin 4) (k : ℕ), ‖(v i k).ofLp‖ ≤ v_bar) (k : ℕ) :
    ‖sec71SecureEstimator (fun i ↦ y i k) (u k) - x k‖ ≤ 21 * v_bar := by
  classical
  let y_k : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ y i k
  let hmin := Finset.exists_min_image Finset.univ (sec71CliqueScore y_k) Finset.univ_nonempty
  set o_hat : Fin 4 := Classical.choose hmin
  have ho_min : ∀ o : Fin 4, sec71CliqueScore y_k o_hat ≤ sec71CliqueScore y_k o :=
    fun o ↦ (Classical.choose_spec hmin).2 o (Finset.mem_univ o)
  have hex_o_star : ∃ o_star : Fin 4,
      ∀ j ∈ (Finset.univ : Finset (Fin 4)).erase o_star, a j k = 0 := by
    by_cases hne : (attackedSensors a k).Nonempty
    · obtain ⟨o_star, ho_star⟩ := hne
      refine ⟨o_star, fun j hj ↦ ?_⟩
      by_contra hja
      have hcard2 : 2 ≤ (attackedSensors a k).card := Finset.one_lt_card_iff.mpr
        ⟨j, o_star, mem_attackedSensors_iff.mpr hja, ho_star, (Finset.mem_erase.mp hj).1⟩
      have hle1 := ha.2 k; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun j _ ↦ ?_⟩
      by_contra hja
      have hj_mem : j ∈ attackedSensors a k := mem_attackedSensors_iff.mpr hja
      simp [hne] at hj_mem
  obtain ⟨o_star, ho_star⟩ := hex_o_star
  have hy_step : ∀ i : Fin 4, y_k i = WithLp.toLp 2 (sec71C i *ᵥ (x k).ofLp) + v i k + a i k :=
    fun i ↦ isSensorMeasurement_iff.mp hy i k
  have hscore_star : sec71CliqueScore y_k o_star ≤ 18 * v_bar := by
    have hpick_err := sec71Cand_safe_error hv_nn hy_step (fun i ↦ hv_bound i k)
      (ho_star (sec71Pick o_star) (sec71Pick_mem_erase o_star))
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 4)).erase o_star,
        ‖sec71Cand y_k (sec71Pick o_star) - sec71Cand y_k j‖ ≤ 6 * v_bar := fun j hj ↦ by
      have hj_err := sec71Cand_safe_error hv_nn hy_step (fun i ↦ hv_bound i k) (ho_star j hj)
      have htri : ‖sec71Cand y_k (sec71Pick o_star) - sec71Cand y_k j‖ ≤
          ‖sec71Cand y_k (sec71Pick o_star) - x k‖ + ‖x k - sec71Cand y_k j‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (sec71Cand y_k (sec71Pick o_star) - x k) (x k - sec71Cand y_k j)
      rw [norm_sub_rev (x k)] at htri; linarith
    calc sec71CliqueScore y_k o_star
        = ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase o_star,
            ‖sec71Cand y_k (sec71Pick o_star) - sec71Cand y_k j‖ := rfl
      _ ≤ ((Finset.univ : Finset (Fin 4)).erase o_star).card • (6 * v_bar) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = 18 * v_bar := by
          have hc : ((Finset.univ : Finset (Fin 4)).erase o_star).card = 3 := by simp
          rw [hc, nsmul_eq_mul]; ring
  have hex_safe_in_hat : ∃ s ∈ (Finset.univ : Finset (Fin 4)).erase o_hat, a s k = 0 := by
    by_contra hnone; push Not at hnone
    have hcard_le : 3 ≤ (attackedSensors a k).card := by
      simpa using Finset.card_le_card (s := (Finset.univ : Finset (Fin 4)).erase o_hat)
        (fun s hs ↦ mem_attackedSensors_iff.mpr (hnone s hs))
    have hle1 := ha.2 k; omega
  obtain ⟨s, hs_mem, hs_safe⟩ := hex_safe_in_hat
  have hsingle : ‖sec71Cand y_k (sec71Pick o_hat) - sec71Cand y_k s‖ ≤
      sec71CliqueScore y_k o_hat :=
    Finset.single_le_sum (f := fun j ↦ ‖sec71Cand y_k (sec71Pick o_hat) - sec71Cand y_k j‖)
      (fun _ _ ↦ norm_nonneg _) hs_mem
  have hs_err := sec71Cand_safe_error hv_nn hy_step (fun i ↦ hv_bound i k) hs_safe
  have htri_hat : ‖sec71Cand y_k (sec71Pick o_hat) - x k‖ ≤
      ‖sec71Cand y_k (sec71Pick o_hat) - sec71Cand y_k s‖ + ‖sec71Cand y_k s - x k‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (sec71Cand y_k (sec71Pick o_hat) - sec71Cand y_k s) (sec71Cand y_k s - x k)
  change ‖sec71Cand y_k (sec71Pick o_hat) - x k‖ ≤ 21 * v_bar
  linarith [ho_min o_star]

/-- Universal security of `sec71SecureEstimator`: for every trajectory `(x, u, w)` and every
arbitrary unbounded one-sensor adversarial attack `a` (`IsStrictMinorityAttacked a 1`),
`sec71SecureEstimator` satisfies `IsSecurePointEstimator` with gain $\alpha = 21$ and any
class-$\mathcal{KL}$ function $\beta$. -/
theorem sec71SecureEstimator_isSecurePointEstimator {n_u : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {v a y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2)}
    {β : ℝ → ℝ → ℝ} {w_bar v_bar : ℝ}
    (hy : IsSensorMeasurement sec71C x v a y) (ha : IsStrictMinorityAttacked a 1)
    (hβ : ODE.IsClassKL β) (hw_nn : 0 ≤ w_bar) (hv_nn : 0 ≤ v_bar)
    (hw_bound : ∀ k : ℕ, ‖(w k).ofLp‖ ≤ w_bar)
    (hv_bound : ∀ (i : Fin 4) (k : ℕ), ‖(v i k).ofLp‖ ≤ v_bar) :
    IsSecurePointEstimator sec71SecureEstimator x u w v y β 21 w_bar v_bar :=
  ⟨hβ, by norm_num, hw_nn, hv_nn, hw_bound, hv_bound, fun k ↦ by
    have herr := sec71SecureEstimator_error_le (u := u) hy ha hv_nn hv_bound k
    have hβ_nn := hβ.nonneg (norm_nonneg (sec71SecureEstimator (fun i ↦ y i 0) (u 0) - x 0))
      (Nat.cast_nonneg k)
    have hv_le := le_max_right w_bar v_bar
    linarith⟩

/-- Joint intended-domain stability witness on `(sec71A, sec71C, sec71W, sec71V)`
($p = 4, q = 1, c_{\mathsf{J}} = 2$): under non-zero state evolution, process/measurement
noises, and rotating unboundedly growing one-sensor attacks, `StandingAssumptions`,
`IsStrictMinorityAttacked`, `IsSecurePointEstimator` (via `sec71SecureEstimator`),
attack-independent `IsSetStableEstimate` around the fixed initial center $c_0 = 0$, and exact
state inclusion in `modifiedEstimatedSet` all hold simultaneously. -/
theorem sec71_joint_stability_witness :
    ∃ (X₀ : Set (EuclideanSpace ℝ (Fin 2))) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (u : ℕ → EuclideanSpace ℝ (Fin 1)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
      (v a y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2))
      (β β' : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      StandingAssumptions sec71A 0 sec71C sec71W sec71V X₀ 1 2 x u w v a y ∧
        IsStrictMinorityAttacked a 1 ∧
        IsSecurePointEstimator sec71SecureEstimator x u w v y β 21
          sec71W.radius (maxMeasNoiseRadius sec71V) ∧
        IsSetStableEstimate X₀ 0 sec71W sec71V
          (fun k ↦ modifiedEstimatedSet
            (s3eEstimatedSet sec71A 0 sec71C sec71W sec71V X₀ 2 u y k)
            (sec71SecureEstimator (fun i ↦ y i k) (u k))
            (pointErrorRadius (x 0) (sec71SecureEstimator (fun i ↦ y i 0) (u 0)) β 21
              sec71W.radius (maxMeasNoiseRadius sec71V) k))
          (fun k ↦ sec71SecureEstimator (fun i ↦ y i k) (u k)) β' γ γ ∧
        ∀ k : ℕ, x k ∈ modifiedEstimatedSet
          (s3eEstimatedSet sec71A 0 sec71C sec71W sec71V X₀ 2 u y k)
          (sec71SecureEstimator (fun i ↦ y i k) (u k))
          (pointErrorRadius (x 0) (sec71SecureEstimator (fun i ↦ y i 0) (u 0)) β 21
            sec71W.radius (maxMeasNoiseRadius sec71V) k) := by
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := Convex.hypercubeSet 0 25
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 100, -1 / 100]
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![1 / 2, -1 / 2])
      (fun k x_k ↦ WithLp.toLp 2 (sec71A *ᵥ x_k.ofLp) + w k)
  let v : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1 / 2, -1 / 2]
  let a : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) := fun i k ↦
    if i.1 = k % 4 then (k + 1 : ℝ) • WithLp.toLp 2 ![1, -1] else 0
  let y : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i k ↦ WithLp.toLp 2 (sec71C i *ᵥ (x k).ofLp) + v i k + a i k
  let β : ℝ → ℝ → ℝ := fun r t ↦ 1 * r * Real.exp (-1 * t)
  let c_scale : ℝ := 2 * max 1 (Real.sqrt 2)
  let β' : ℝ → ℝ → ℝ := fun r t ↦ β (c_scale * r) t
  let γ : ℝ → ℝ := fun r ↦ max 21 1 * r
  have hβ : ODE.IsClassKL β := ODE.isClassKL_mul_exp zero_lt_one zero_lt_one
  have ha_strict : IsStrictMinorityAttacked a 1 := by
    refine ⟨by omega, fun k ↦ ?_⟩
    let i₀ : Fin 4 := ⟨k % 4, Nat.mod_lt k (by decide)⟩
    have hsub : attackedSensors a k ⊆ {i₀} := fun i hi ↦ by
      rw [mem_attackedSensors_iff] at hi; rw [Finset.mem_singleton]
      by_contra hne
      exact hi (by simp [a, show i.1 ≠ k % 4 from fun hv ↦ hne (Fin.ext hv)])
    exact (Finset.card_le_card hsub).trans (by simp)
  have hX₀_eq : X₀ = (CenteredZonotope.hypercubeZonotope 0 25).toSet :=
    (CenteredZonotope.toSet_hypercubeZonotope 0 (by norm_num : (0 : ℝ) ≤ 25)).symm
  have hX₀_compact : IsCompact X₀ :=
    hX₀_eq ▸ (CenteredZonotope.hypercubeZonotope 0 25).isCompact_toSet
  have hx₀_mem : x 0 ∈ X₀ :=
    Convex.mem_hypercubeSet_iff.mpr fun r ↦ by fin_cases r <;> simp [x] <;> norm_num
  have hw_mem : ∀ k : ℕ, w k ∈ sec71W.toSet := fun _ ↦ by
    rw [sec71W, CenteredZonotope.toSet_hypercubeZonotope 0 (by norm_num : (0 : ℝ) ≤ 1 / 50),
      Convex.mem_hypercubeSet_iff]
    intro r; fin_cases r <;> simp [w] <;> norm_num
  have hv_mem : ∀ (i : Fin 4) (k : ℕ), v i k ∈ (sec71V i).toSet := fun _ _ ↦ by
    rw [sec71V, CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one,
      Convex.mem_hypercubeSet_iff]
    intro r; fin_cases r <;> simp [v] <;> norm_num
  have hx_traj : IsStateTrajectory sec71A 0 x u w :=
    isStateTrajectory_iff.mpr fun _ ↦ by simp [x, u]
  have hy_meas : IsSensorMeasurement sec71C x v a y := isSensorMeasurement_iff.mpr fun _ _ ↦ rfl
  have hstand : StandingAssumptions sec71A 0 sec71C sec71W sec71V X₀ 1 2 x u w v a y :=
    { state_traj := hx_traj, sensor_meas := hy_meas
      max_attacks := ha_strict.isMaxAttackedSensors
      redundant_obs := sec71_isRedundantlyObservable_one
      compact_init := hX₀_compact.isBounded, init_mem := hx₀_mem
      proc_noise_mem := hw_mem, meas_noise_mem := hv_mem }
  have hw_bound : ∀ k : ℕ, ‖(w k).ofLp‖ ≤ sec71W.radius := fun k ↦ by
    have h := (Convex.mem_hypercubeSet_iff_pi_norm_le sec71W.radius_nonneg).mp
      (sec71W.subset_hypercubeSet_radius (hw_mem k))
    simpa [sec71W] using h
  have hv_bound : ∀ (i : Fin 4) (k : ℕ), ‖(v i k).ofLp‖ ≤ maxMeasNoiseRadius sec71V :=
    fun i k ↦ by
      have h := pi_norm_sub_center_le_maxMeasNoiseRadius (hv_mem i k)
      simpa [sec71V] using h
  have hE : IsSecurePointEstimator sec71SecureEstimator x u w v y β 21
      sec71W.radius (maxMeasNoiseRadius sec71V) :=
    sec71SecureEstimator_isSecurePointEstimator hy_meas ha_strict hβ
      sec71W.radius_nonneg (maxMeasNoiseRadius_nonneg sec71V) hw_bound hv_bound
  have hrad_X₀ : Convex.setRadius X₀ 0 = 25 := by
    have h := hypercubeZonotope_radius_eq (n_x := 2) (by omega) 0 (by norm_num : (0 : ℝ) ≤ 25)
    rw [CenteredZonotope.radius_def, CenteredZonotope.center_hypercubeZonotope, ← hX₀_eq] at h
    exact h
  have hv_max_le : maxMeasNoiseRadius sec71V ≤ 1 := by
    rw [maxMeasNoiseRadius_def]
    split_ifs with hp
    · exact Finset.sup'_le hp _ fun i _ ↦ hypercubeZonotope_radius_le 0 zero_le_one
    · norm_num
  have hc₀ : sec71SecureEstimator (fun i ↦ y i 0) (u 0) ∈
      Convex.hypercubeSet 0 (Convex.setRadius X₀ 0) := by
    rw [hrad_X₀, Convex.mem_hypercubeSet_iff]
    intro r
    have herr0 := sec71SecureEstimator_error_le (u := u) hy_meas ha_strict
      (maxMeasNoiseRadius_nonneg sec71V) hv_bound 0
    have hdiff_r : |sec71SecureEstimator (fun i ↦ y i 0) (u 0) r - x 0 r| ≤ 21 := by
      have h1 : |sec71SecureEstimator (fun i ↦ y i 0) (u 0) r - x 0 r| ≤
          ‖sec71SecureEstimator (fun i ↦ y i 0) (u 0) - x 0‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (sec71SecureEstimator (fun i ↦ y i 0) (u 0) - x 0) r
      linarith
    have hx0_r : |x 0 r| ≤ 1 := by fin_cases r <;> simp [x] <;> norm_num
    have htri := abs_add_le (sec71SecureEstimator (fun i ↦ y i 0) (u 0) r - x 0 r) (x 0 r)
    rw [sub_add_cancel] at htri
    simpa using htri.trans (by linarith)
  have hstab := modifiedEstimatedSet_isSetStableEstimate
    (X_est := s3eEstimatedSet sec71A 0 sec71C sec71W sec71V X₀ 2 u y)
    hX₀_compact hx₀_mem hc₀ hE
  refine ⟨X₀, x, u, w, v, a, y, β, β', γ, hstand, ha_strict, hE, ?_, fun k ↦
    state_mem_modifiedEstimatedSet hx_traj hy_meas sec71_isRedundantlyObservable_one
      hx₀_mem hw_mem hv_mem hE ha_strict k⟩
  simpa [c_scale, β', γ] using hstab

end Papers.arxiv_2309_05075
