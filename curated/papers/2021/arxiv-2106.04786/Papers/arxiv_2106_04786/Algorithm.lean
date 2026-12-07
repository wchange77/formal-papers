module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.ProjectionContainment

/-!
# Inexact Scaled Gradient Method Algorithm Specification

Formalization of Algorithm 2 (Steps 0–3, Eqs. (17)–(21)) in Section 3 (`Sec:SGM`) of
O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), covering:

- Algorithmic hyperparameters `InexProjSGPParameters` and admissibility
  `InexProjSGPParameters.IsAdmissible` matching Step 0 of Algorithm 2.
- Finite termination of Step 2 safeguarded backtracking (`backtrackSeq`, `exists_backtrack_step`,
  `backtrackIndex`, `backtrackSeq_backtrackIndex_satisfies_step2`).
- Trajectory carrier `InexProjSGPTrajectory`, single-step predicates `IsStep1` and `IsStep`,
  finite termination predicate `IsFiniteStop` (`w K = x K`), and infinite execution predicate
  `IsAlgRun` with accessors and finite-stop stationarity (`isStationaryPoint_of_eq_inexactProjP`,
  `InexProjSGPTrajectory.IsFiniteStop.isStationaryPoint`).

## Main declarations

- `Papers.arxiv_2106_04786.InexProjSGPParameters`,
  `Papers.arxiv_2106_04786.InexProjSGPParameters.IsAdmissible`.
- `Papers.arxiv_2106_04786.backtrackSeq`, `Papers.arxiv_2106_04786.exists_backtrack_step`,
  `Papers.arxiv_2106_04786.backtrackIndex`,
  `Papers.arxiv_2106_04786.backtrackSeq_backtrackIndex_satisfies_step2`.
- `Papers.arxiv_2106_04786.InexProjSGPTrajectory`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsStep1`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsStep`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsAlgRun`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsFiniteStop`,
  `Papers.arxiv_2106_04786.isStationaryPoint_of_eq_inexactProjP`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsFiniteStop.isStationaryPoint`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 3:
  - Algorithm 2, Eqs. (17)–(21) (`SGPMNonMon4Junho2021.tex:406–442`):
    `InexProjSGPParameters`, `InexProjSGPTrajectory`, `IsStep1`, `IsStep`, `IsFiniteStop`,
    `IsAlgRun`, `exists_backtrack_step`, `backtrackSeq_backtrackIndex_satisfies_step2`,
    `isStationaryPoint_of_eq_inexactProjP`, `IsFiniteStop.isStationaryPoint`.

## Formalization Notes

- In Step 1 of Algorithm 2, Eq. (17) (`SGPMNonMon4Junho2021.tex:412`) writes
  $\zeta_{\min} < \zeta_k \le 1$ whereas `SGPMNonMon4Junho2021.tex:441` writes
  $\zeta_{\min} \le \zeta_k < 1$; the step specification adopts the inclusive interval
  $\zeta_{\min} \le \zeta_k \le 1$, which subsumes both readings while still ensuring
  $0 < \zeta_{\min} \le \zeta_k$.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### 1. Algorithm Parameters (`Step 0`) -/

section Params

/-- Hyperparameters of the inexact scaled gradient projection method. -/
@[ext]
structure InexProjSGPParameters where
  /-- Sufficient-decrease constant $\sigma \in (0, 1)$. -/
  sigma : ℝ
  /-- Lower forcing parameter bound $\zeta_{\min} \in (0, 1)$. -/
  zetaMin : ℝ
  /-- Lower averaging parameter bound $\delta_{\min} \in [0, 1)$. -/
  deltaMin : ℝ
  /-- Lower backtracking contraction factor $\underline{\omega} \in (0, \bar{\omega})$. -/
  omegaLo : ℝ
  /-- Upper backtracking contraction factor $\bar{\omega} \in (\underline{\omega}, 1)$. -/
  omegaHi : ℝ
  /-- Minimum step scaling $\alpha_{\min} > 0$. -/
  alphaMin : ℝ
  /-- Maximum step scaling $\alpha_{\max} \ge \alpha_{\min}$. -/
  alphaMax : ℝ
  /-- Spectral condition bound $\mu \ge 1$ for $\mathcal{D}_\mu$. -/
  mu : ℝ

attribute [nolint defsWithUnderscore]
  InexProjSGPParameters.sigma InexProjSGPParameters.zetaMin InexProjSGPParameters.deltaMin
  InexProjSGPParameters.omegaLo InexProjSGPParameters.omegaHi InexProjSGPParameters.alphaMin
  InexProjSGPParameters.alphaMax InexProjSGPParameters.mu

/-- Admissibility constraints for `InexProjSGPParameters`. -/
@[nolint defsWithUnderscore]
def InexProjSGPParameters.IsAdmissible (p : InexProjSGPParameters) : Prop :=
  0 < p.sigma ∧ p.sigma < 1 ∧
  0 < p.zetaMin ∧ p.zetaMin < 1 ∧
  0 ≤ p.deltaMin ∧ p.deltaMin < 1 ∧
  0 < p.omegaLo ∧ p.omegaLo < p.omegaHi ∧ p.omegaHi < 1 ∧
  0 < p.alphaMin ∧ p.alphaMin ≤ p.alphaMax ∧
  1 ≤ p.mu

theorem InexProjSGPParameters.isAdmissible_def (p : InexProjSGPParameters) :
    p.IsAdmissible =
      (0 < p.sigma ∧ p.sigma < 1 ∧
      0 < p.zetaMin ∧ p.zetaMin < 1 ∧
      0 ≤ p.deltaMin ∧ p.deltaMin < 1 ∧
      0 < p.omegaLo ∧ p.omegaLo < p.omegaHi ∧ p.omegaHi < 1 ∧
      0 < p.alphaMin ∧ p.alphaMin ≤ p.alphaMax ∧
      1 ≤ p.mu) := by rfl

@[grind =]
theorem InexProjSGPParameters.isAdmissible_iff (p : InexProjSGPParameters) :
    p.IsAdmissible ↔
      0 < p.sigma ∧ p.sigma < 1 ∧
      0 < p.zetaMin ∧ p.zetaMin < 1 ∧
      0 ≤ p.deltaMin ∧ p.deltaMin < 1 ∧
      0 < p.omegaLo ∧ p.omegaLo < p.omegaHi ∧ p.omegaHi < 1 ∧
      0 < p.alphaMin ∧ p.alphaMin ≤ p.alphaMax ∧
      1 ≤ p.mu := by rfl

section ParamAccessors
variable {p : InexProjSGPParameters}

theorem InexProjSGPParameters.IsAdmissible.sigma_pos (hp : p.IsAdmissible) : 0 < p.sigma := hp.1
theorem InexProjSGPParameters.IsAdmissible.sigma_lt_one (hp : p.IsAdmissible) : p.sigma < 1 :=
  hp.2.1
theorem InexProjSGPParameters.IsAdmissible.zetaMin_pos (hp : p.IsAdmissible) : 0 < p.zetaMin :=
  hp.2.2.1
theorem InexProjSGPParameters.IsAdmissible.zetaMin_lt_one (hp : p.IsAdmissible) :
    p.zetaMin < 1 := hp.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.deltaMin_nonneg (hp : p.IsAdmissible) :
    0 ≤ p.deltaMin := hp.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.deltaMin_lt_one (hp : p.IsAdmissible) :
    p.deltaMin < 1 := hp.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.omegaLo_pos (hp : p.IsAdmissible) : 0 < p.omegaLo :=
  hp.2.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.omegaLo_lt_omegaHi (hp : p.IsAdmissible) :
    p.omegaLo < p.omegaHi := hp.2.2.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.omegaHi_lt_one (hp : p.IsAdmissible) :
    p.omegaHi < 1 := hp.2.2.2.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.alphaMin_pos (hp : p.IsAdmissible) : 0 < p.alphaMin :=
  hp.2.2.2.2.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.alphaMin_le_alphaMax (hp : p.IsAdmissible) :
    p.alphaMin ≤ p.alphaMax := hp.2.2.2.2.2.2.2.2.2.2.1
theorem InexProjSGPParameters.IsAdmissible.one_le_mu (hp : p.IsAdmissible) : 1 ≤ p.mu :=
  hp.2.2.2.2.2.2.2.2.2.2.2
theorem InexProjSGPParameters.IsAdmissible.alphaMax_pos (hp : p.IsAdmissible) : 0 < p.alphaMax :=
  hp.alphaMin_pos.trans_le hp.alphaMin_le_alphaMax
theorem InexProjSGPParameters.IsAdmissible.omegaHi_pos (hp : p.IsAdmissible) : 0 < p.omegaHi :=
  hp.omegaLo_pos.trans hp.omegaLo_lt_omegaHi

end ParamAccessors

end Params

/-! ### 2. Backtracking Termination (`Step 2`) -/

section Backtracking

variable {n : ℕ}

/-- Geometric backtracking trial sequence $\tau_0 = 1$, $\tau_{j+1} = \omega_j \tau_j$. -/
@[nolint defsWithUnderscore]
def backtrackSeq (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => ω j * backtrackSeq ω j

@[simp, grind =]
theorem backtrackSeq_zero (ω : ℕ → ℝ) : backtrackSeq ω 0 = 1 := by rfl

@[simp, grind =]
theorem backtrackSeq_succ (ω : ℕ → ℝ) (j : ℕ) :
    backtrackSeq ω (j + 1) = ω j * backtrackSeq ω j := by rfl

theorem backtrackSeq_pos {ω : ℕ → ℝ} (hω : ∀ j, 0 < ω j) (j : ℕ) :
    0 < backtrackSeq ω j := by
  induction j with
  | zero => simp
  | succ j ih => simp [mul_pos (hω j) ih]

theorem backtrackSeq_nonneg {ω : ℕ → ℝ} (hω : ∀ j, 0 ≤ ω j) (j : ℕ) :
    0 ≤ backtrackSeq ω j := by
  induction j with
  | zero => simp
  | succ j ih => exact mul_nonneg (hω j) ih

theorem backtrackSeq_le_pow {ω : ℕ → ℝ} {omegaHi : ℝ} (hω_nn : ∀ j, 0 ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ omegaHi) (j : ℕ) :
    backtrackSeq ω j ≤ omegaHi ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhi_nn : 0 ≤ omegaHi := (hω_nn j).trans (hω_hi j)
    rw [backtrackSeq_succ, pow_succ']
    exact mul_le_mul (hω_hi j) ih (backtrackSeq_nonneg hω_nn j) hhi_nn

theorem backtrackSeq_le_one {ω : ℕ → ℝ} {omegaHi : ℝ} (hω_nn : ∀ j, 0 ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ omegaHi) (hhi_le : omegaHi ≤ 1) (j : ℕ) :
    backtrackSeq ω j ≤ 1 :=
  (backtrackSeq_le_pow hω_nn hω_hi j).trans (pow_le_one₀ ((hω_nn 0).trans (hω_hi 0)) hhi_le)

/-- Finite backtracking termination: whenever $w \in \mathcal{P}_{C,\zeta}^D(x, z)$
with $w \neq x$, the non-monotone Armijo condition terminates in finitely many
safeguarded steps along any shrinkage sequence $\omega_j \in [\underline{\omega}, \bar{\omega}]$.
-/
theorem exists_backtrack_step {p : InexProjSGPParameters} (hp : p.IsAdmissible)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n p.mu)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hdiff : DifferentiableAt ℝ f x)
    {α ζ ν : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (hν : 0 ≤ ν)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hne : w ≠ x) {ω : ℕ → ℝ} (hω_lo : ∀ j, p.omegaLo ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ p.omegaHi) :
    ∃ j : ℕ,
      f (x + backtrackSeq ω j • (w - x)) ≤
        f x + p.sigma * backtrackSeq ω j * ⟪gradient f x, w - x⟫_ℝ + ν := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hp.one_le_mu hD
  have hwn_pos : 0 < Matrix.weightedNorm D (w - x) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 ↦ hne ?_
    exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0)
  have hdesc_le := inner_gradient_sub_le_neg_weightedNorm_sq hp.one_le_mu hD hC_ne hC_closed
    hC_conv hx hα hζ.le hw
  have hdesc : ⟪gradient f x, w - x⟫_ℝ < 0 := by
    have hneg : -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 < 0 := by
      have hpos : 0 < (1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 :=
        mul_pos (one_div_pos.mpr (by positivity)) hwn_pos
      linarith
    linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • (w - x))) ⟪gradient f x, w - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x
    have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x))
        (x + (0 : ℝ) • (w - x)) := by
      simpa only [zero_smul, add_zero] using hdiff.hasGradientAt.hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (w - x)) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, w - x⟫_ℝ) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hω_pos : ∀ j, 0 < ω j := fun j ↦ hp.omegaLo_pos.trans_le (hω_lo j)
  have hτ_pos : ∀ j, 0 < backtrackSeq ω j := backtrackSeq_pos hω_pos
  have hτ_zero : Tendsto (backtrackSeq ω) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hτ_pos j).le)
      (fun j ↦ backtrackSeq_le_pow (fun m ↦ (hω_pos m).le) hω_hi j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp.omegaHi_pos.le hp.omegaHi_lt_one)
  have hτ_within : Tendsto (backtrackSeq ω) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_zero
      (Eventually.of_forall fun j ↦ hτ_pos j)
  have hcomp := hslope.comp hτ_within
  have hlt : ⟪gradient f x, w - x⟫_ℝ < p.sigma * ⟪gradient f x, w - x⟫_ℝ := by
    nlinarith [hp.sigma_lt_one]
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hcomp).2 (p.sigma * ⟪gradient f x, w - x⟫_ℝ) hlt).exists
  refine ⟨j, ?_⟩
  have hτj := hτ_pos j
  have hmul : (backtrackSeq ω j)⁻¹ * (f (x + backtrackSeq ω j • (w - x)) - f x) <
      p.sigma * ⟪gradient f x, w - x⟫_ℝ := hj
  have hle : f (x + backtrackSeq ω j • (w - x)) - f x ≤
      backtrackSeq ω j * (p.sigma * ⟪gradient f x, w - x⟫_ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_left hmul.le hτj.le
    rwa [← mul_assoc, mul_inv_cancel₀ hτj.ne', one_mul] at hmul'
  linarith

/-- Least backtracking count $j$ satisfying the non-monotone Armijo inequality along
`backtrackSeq ω`. -/
@[nolint defsWithUnderscore]
noncomputable def backtrackIndex {p : InexProjSGPParameters} (hp : p.IsAdmissible)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n p.mu)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hdiff : DifferentiableAt ℝ f x)
    {α ζ ν : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (hν : 0 ≤ ν)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hne : w ≠ x) {ω : ℕ → ℝ} (hω_lo : ∀ j, p.omegaLo ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ p.omegaHi) : ℕ := by
  classical
  exact Nat.find (exists_backtrack_step hp hD hC_ne hC_closed hC_conv hx hdiff hα hζ hν hw
    hne hω_lo hω_hi)

/-- Specification of `backtrackIndex`: acceptance at `j` and strict rejection for all `m < j`. -/
theorem backtrackIndex_spec {p : InexProjSGPParameters} (hp : p.IsAdmissible)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n p.mu)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hdiff : DifferentiableAt ℝ f x)
    {α ζ ν : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (hν : 0 ≤ ν)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hne : w ≠ x) {ω : ℕ → ℝ} (hω_lo : ∀ j, p.omegaLo ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ p.omegaHi) :
    let j := backtrackIndex hp hD hC_ne hC_closed hC_conv hx hdiff hα hζ hν hw hne hω_lo hω_hi
    f (x + backtrackSeq ω j • (w - x)) ≤
      f x + p.sigma * backtrackSeq ω j * ⟪gradient f x, w - x⟫_ℝ + ν ∧
      (∀ m < j, f x + p.sigma * backtrackSeq ω m * ⟪gradient f x, w - x⟫_ℝ + ν <
        f (x + backtrackSeq ω m • (w - x))) := by
  classical
  refine ⟨Nat.find_spec (exists_backtrack_step hp hD hC_ne hC_closed hC_conv hx hdiff hα hζ hν
    hw hne hω_lo hω_hi), fun m hm ↦ ?_⟩
  exact not_le.mp (Nat.find_min (exists_backtrack_step hp hD hC_ne hC_closed hC_conv hx hdiff
    hα hζ hν hw hne hω_lo hω_hi) hm)

/-- Realization of the safeguarded backtracking line search via `backtrackIndex` and
`backtrackSeq`: every backtracking requirement on `τ`, `j`, and `τPrev` is satisfied. -/
theorem backtrackSeq_backtrackIndex_satisfies_step2 {p : InexProjSGPParameters}
    (hp : p.IsAdmissible) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n p.mu)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hdiff : DifferentiableAt ℝ f x)
    {α ζ ν : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (hν : 0 ≤ ν)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hne : w ≠ x) {ω : ℕ → ℝ} (hω_lo : ∀ j, p.omegaLo ≤ ω j)
    (hω_hi : ∀ j, ω j ≤ p.omegaHi) :
    let j := backtrackIndex hp hD hC_ne hC_closed hC_conv hx hdiff hα hζ hν hw hne hω_lo hω_hi
    let τ := backtrackSeq ω j
    let τPrev := if j = 0 then (1 : ℝ) else backtrackSeq ω (j - 1)
    0 < τ ∧ τ ≤ 1 ∧ τ ≤ p.omegaHi ^ j ∧ (j = 0 → τ = 1) ∧
      (0 < j →
        0 < τPrev ∧ τPrev ≤ 1 ∧ p.omegaLo * τPrev ≤ τ ∧ τ ≤ p.omegaHi * τPrev ∧
        f x + p.sigma * τPrev * ⟪gradient f x, w - x⟫_ℝ + ν < f (x + τPrev • (w - x))) ∧
      f (x + τ • (w - x)) ≤ f x + p.sigma * τ * ⟪gradient f x, w - x⟫_ℝ + ν := by
  intro j τ τPrev
  have hω_pos : ∀ r, 0 < ω r := fun r ↦ hp.omegaLo_pos.trans_le (hω_lo r)
  have hω_nn : ∀ r, 0 ≤ ω r := fun r ↦ (hω_pos r).le
  have hspec := backtrackIndex_spec hp hD hC_ne hC_closed hC_conv hx hdiff hα hζ hν hw hne
    hω_lo hω_hi
  refine ⟨backtrackSeq_pos hω_pos j,
    backtrackSeq_le_one hω_nn hω_hi hp.omegaHi_lt_one.le j,
    backtrackSeq_le_pow hω_nn hω_hi j,
    fun hj0 ↦ by simp [τ, hj0],
    fun hj_pos ↦ ?_,
    hspec.1⟩
  have hj_ne : j ≠ 0 := hj_pos.ne'
  have hτPrev_eq : τPrev = backtrackSeq ω (j - 1) := by simp [τPrev, hj_ne]
  have hτ_eq : τ = ω (j - 1) * τPrev := by
    have hsucc : j = (j - 1) + 1 := (Nat.sub_add_cancel hj_pos).symm
    dsimp only [τ]
    rw [hτPrev_eq]
    conv_lhs => rw [hsucc]
    rfl
  have hτPrev_pos : 0 < τPrev := hτPrev_eq ▸ backtrackSeq_pos hω_pos (j - 1)
  refine ⟨hτPrev_pos,
    hτPrev_eq ▸ backtrackSeq_le_one hω_nn hω_hi hp.omegaHi_lt_one.le (j - 1),
    ?_, ?_, ?_⟩
  · rw [hτ_eq]
    exact mul_le_mul_of_nonneg_right (hω_lo (j - 1)) hτPrev_pos.le
  · rw [hτ_eq]
    exact mul_le_mul_of_nonneg_right (hω_hi (j - 1)) hτPrev_pos.le
  · rw [hτPrev_eq]
    exact hspec.2 (j - 1) (Nat.sub_lt hj_pos zero_lt_one)

end Backtracking

/-! ### 3. Algorithm Trajectory (`Alg:GeneralSeach`, Finite & Infinite Executions) -/

section Trajectory

variable {n : ℕ}

/-- Data sequence of an execution of the inexact scaled gradient projection method on
$\mathbb{R}^n$. -/
@[ext]
structure InexProjSGPTrajectory (n : ℕ) where
  /-- Primal iterates $x^k \in C$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Feasible inexact projection points $w^k \in \mathcal{P}_{C,\zeta_k}^{D_k}(x^k, z^k)$. -/
  w : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Step scaling parameters $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$. -/
  alpha : ℕ → ℝ
  /-- Inexactness forcing parameters $\zeta_k \in [\zeta_{\min}, 1]$. -/
  zeta : ℕ → ℝ
  /-- Symmetric positive definite scaling matrices $D_k \in \mathcal{D}_\mu$. -/
  D : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Accepted backtracking line-search step sizes $\tau_k \in (0, 1]$. -/
  tau : ℕ → ℝ
  /-- Averaging weights $\delta_k \in [\delta_{\min}, 1]$ indexed at $k + 1$. -/
  delta : ℕ → ℝ
  /-- Non-monotonicity tolerance parameters $\nu_k \ge 0$. -/
  nu : ℕ → ℝ
  /-- Number $j(k)$ of rejected backtracking reductions at iteration $k$. -/
  backtrackCount : ℕ → ℕ
  /-- Rejected trial step size $\hat{\tau}_k$ immediately preceding $\tau_k$ when
  `backtrackCount k > 0` (and $1$ when `backtrackCount k = 0`). -/
  tauPrev : ℕ → ℝ

attribute [nolint defsWithUnderscore]
  InexProjSGPTrajectory.x InexProjSGPTrajectory.w InexProjSGPTrajectory.alpha
  InexProjSGPTrajectory.zeta InexProjSGPTrajectory.D InexProjSGPTrajectory.tau
  InexProjSGPTrajectory.delta InexProjSGPTrajectory.nu InexProjSGPTrajectory.backtrackCount
  InexProjSGPTrajectory.tauPrev

/-- Inexact projection subproblem step at iteration `k`: parameter bounds and feasible inexact
projection membership. -/
@[nolint defsWithUnderscore]
def InexProjSGPTrajectory.IsStep1 (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) : Prop :=
  p.alphaMin ≤ traj.alpha k ∧ traj.alpha k ≤ p.alphaMax ∧
  p.zetaMin ≤ traj.zeta k ∧ traj.zeta k ≤ 1 ∧
  traj.D k ∈ scaledMatrixSet n p.mu ∧
  traj.w k ∈ inexactProjP C (traj.D k) (traj.zeta k) (traj.x k)
    (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))

theorem InexProjSGPTrajectory.isStep1_def (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) :
    traj.IsStep1 f C p k =
      (p.alphaMin ≤ traj.alpha k ∧ traj.alpha k ≤ p.alphaMax ∧
      p.zetaMin ≤ traj.zeta k ∧ traj.zeta k ≤ 1 ∧
      traj.D k ∈ scaledMatrixSet n p.mu ∧
      traj.w k ∈ inexactProjP C (traj.D k) (traj.zeta k) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) :=
  by rfl

@[grind =]
theorem InexProjSGPTrajectory.isStep1_iff (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) :
    traj.IsStep1 f C p k ↔
      p.alphaMin ≤ traj.alpha k ∧ traj.alpha k ≤ p.alphaMax ∧
      p.zetaMin ≤ traj.zeta k ∧ traj.zeta k ≤ 1 ∧
      traj.D k ∈ scaledMatrixSet n p.mu ∧
      traj.w k ∈ inexactProjP C (traj.D k) (traj.zeta k) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))) :=
  by rfl

/-- Full non-terminating iteration step (inexact projection, non-monotone backtracking line search,
and non-monotonicity parameter update) at index `k`. -/
@[nolint defsWithUnderscore]
def InexProjSGPTrajectory.IsStep (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) : Prop :=
  traj.IsStep1 f C p k ∧
  traj.w k ≠ traj.x k ∧
  0 < traj.tau k ∧ traj.tau k ≤ 1 ∧
  traj.tau k ≤ p.omegaHi ^ (traj.backtrackCount k) ∧
  (traj.backtrackCount k = 0 → traj.tau k = 1) ∧
  (0 < traj.backtrackCount k →
    0 < traj.tauPrev k ∧ traj.tauPrev k ≤ 1 ∧
    p.omegaLo * traj.tauPrev k ≤ traj.tau k ∧
    traj.tau k ≤ p.omegaHi * traj.tauPrev k ∧
    f (traj.x k) + p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
      traj.nu k < f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k))) ∧
  f (traj.x k + traj.tau k • (traj.w k - traj.x k)) ≤
    f (traj.x k) + p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
      traj.nu k ∧
  traj.x (k + 1) = traj.x k + traj.tau k • (traj.w k - traj.x k) ∧
  p.deltaMin ≤ traj.delta (k + 1) ∧ traj.delta (k + 1) ≤ 1 ∧
  0 ≤ traj.nu (k + 1) ∧
  traj.nu (k + 1) ≤
    (1 - traj.delta (k + 1)) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1)))

theorem InexProjSGPTrajectory.isStep_def (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) :
    traj.IsStep f C p k =
      (traj.IsStep1 f C p k ∧
      traj.w k ≠ traj.x k ∧
      0 < traj.tau k ∧ traj.tau k ≤ 1 ∧
      traj.tau k ≤ p.omegaHi ^ (traj.backtrackCount k) ∧
      (traj.backtrackCount k = 0 → traj.tau k = 1) ∧
      (0 < traj.backtrackCount k →
        0 < traj.tauPrev k ∧ traj.tauPrev k ≤ 1 ∧
        p.omegaLo * traj.tauPrev k ≤ traj.tau k ∧
        traj.tau k ≤ p.omegaHi * traj.tauPrev k ∧
        f (traj.x k) +
          p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
          traj.nu k < f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k))) ∧
      f (traj.x k + traj.tau k • (traj.w k - traj.x k)) ≤
        f (traj.x k) + p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
          traj.nu k ∧
      traj.x (k + 1) = traj.x k + traj.tau k • (traj.w k - traj.x k) ∧
      p.deltaMin ≤ traj.delta (k + 1) ∧ traj.delta (k + 1) ≤ 1 ∧
      0 ≤ traj.nu (k + 1) ∧
      traj.nu (k + 1) ≤
        (1 - traj.delta (k + 1)) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1)))) :=
  by rfl

@[grind =]
theorem InexProjSGPTrajectory.isStep_iff (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (k : ℕ) :
    traj.IsStep f C p k ↔
      traj.IsStep1 f C p k ∧
      traj.w k ≠ traj.x k ∧
      0 < traj.tau k ∧ traj.tau k ≤ 1 ∧
      traj.tau k ≤ p.omegaHi ^ (traj.backtrackCount k) ∧
      (traj.backtrackCount k = 0 → traj.tau k = 1) ∧
      (0 < traj.backtrackCount k →
        0 < traj.tauPrev k ∧ traj.tauPrev k ≤ 1 ∧
        p.omegaLo * traj.tauPrev k ≤ traj.tau k ∧
        traj.tau k ≤ p.omegaHi * traj.tauPrev k ∧
        f (traj.x k) +
          p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
          traj.nu k < f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k))) ∧
      f (traj.x k + traj.tau k • (traj.w k - traj.x k)) ≤
        f (traj.x k) + p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
          traj.nu k ∧
      traj.x (k + 1) = traj.x k + traj.tau k • (traj.w k - traj.x k) ∧
      p.deltaMin ≤ traj.delta (k + 1) ∧ traj.delta (k + 1) ≤ 1 ∧
      0 ≤ traj.nu (k + 1) ∧
      traj.nu (k + 1) ≤
        (1 - traj.delta (k + 1)) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) :=
  by rfl

/-- Complete step-by-step specification of an infinite execution of the inexact scaled gradient
projection method for minimizing $f$ over $C$. -/
@[nolint defsWithUnderscore]
def InexProjSGPTrajectory.IsAlgRun (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) : Prop :=
  p.IsAdmissible ∧
  traj.x 0 ∈ C ∧
  0 ≤ traj.nu 0 ∧
  ∀ k : ℕ, traj.IsStep f C p k

theorem InexProjSGPTrajectory.isAlgRun_def (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) :
    traj.IsAlgRun f C p =
      (p.IsAdmissible ∧ traj.x 0 ∈ C ∧ 0 ≤ traj.nu 0 ∧ ∀ k : ℕ, traj.IsStep f C p k) := by rfl

@[grind =]
theorem InexProjSGPTrajectory.isAlgRun_iff (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) :
    traj.IsAlgRun f C p ↔
      p.IsAdmissible ∧ traj.x 0 ∈ C ∧ 0 ≤ traj.nu 0 ∧ ∀ k : ℕ, traj.IsStep f C p k :=
  by rfl

/-- Finite termination specification at iteration `K`: all steps `k < K` satisfy `IsStep`, and
the subproblem step at `K` produces `traj.w K = traj.x K`. -/
@[nolint defsWithUnderscore]
def InexProjSGPTrajectory.IsFiniteStop (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (K : ℕ) : Prop :=
  p.IsAdmissible ∧
  traj.x 0 ∈ C ∧
  0 ≤ traj.nu 0 ∧
  (∀ k < K, traj.IsStep f C p k) ∧
  traj.IsStep1 f C p K ∧
  traj.w K = traj.x K

theorem InexProjSGPTrajectory.isFiniteStop_def (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (K : ℕ) :
    traj.IsFiniteStop f C p K =
      (p.IsAdmissible ∧ traj.x 0 ∈ C ∧ 0 ≤ traj.nu 0 ∧
        (∀ k < K, traj.IsStep f C p k) ∧ traj.IsStep1 f C p K ∧ traj.w K = traj.x K) :=
  by rfl

@[grind =]
theorem InexProjSGPTrajectory.isFiniteStop_iff (traj : InexProjSGPTrajectory n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : InexProjSGPParameters) (K : ℕ) :
    traj.IsFiniteStop f C p K ↔
      p.IsAdmissible ∧ traj.x 0 ∈ C ∧ 0 ≤ traj.nu 0 ∧
        (∀ k < K, traj.IsStep f C p k) ∧ traj.IsStep1 f C p K ∧ traj.w K = traj.x K :=
  by rfl

/-- Finite stopping soundness: if the computed inexact projection $w$ equals $x$, then $x$ is
stationary for minimizing $f$ over $C$. -/
theorem isStationaryPoint_of_eq_inexactProjP {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (heq : w = x) :
    IsStationaryPoint f C x := by
  rw [isStationaryPoint_iff_self_mem_inexactProjP hμ hD hC_ne hC_closed hC_conv hx hα hζ]
  exact heq ▸ hw

section RunAccessors

variable {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}

theorem InexProjSGPTrajectory.IsStep1.alpha_bounds {k : ℕ}
    (hs : traj.IsStep1 f C p k) : p.alphaMin ≤ traj.alpha k ∧ traj.alpha k ≤ p.alphaMax :=
  ⟨hs.1, hs.2.1⟩

theorem InexProjSGPTrajectory.IsStep1.zeta_bounds {k : ℕ}
    (hs : traj.IsStep1 f C p k) : p.zetaMin ≤ traj.zeta k ∧ traj.zeta k ≤ 1 :=
  ⟨hs.2.2.1, hs.2.2.2.1⟩

theorem InexProjSGPTrajectory.IsStep1.D_mem {k : ℕ}
    (hs : traj.IsStep1 f C p k) : traj.D k ∈ scaledMatrixSet n p.mu :=
  hs.2.2.2.2.1

theorem InexProjSGPTrajectory.IsStep1.w_mem_inexactProjP {k : ℕ}
    (hs : traj.IsStep1 f C p k) :
    traj.w k ∈ inexactProjP C (traj.D k) (traj.zeta k) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))) :=
  hs.2.2.2.2.2

theorem InexProjSGPTrajectory.IsStep1.w_mem {k : ℕ}
    (hs : traj.IsStep1 f C p k) : traj.w k ∈ C :=
  (mem_inexactProjP_iff.mp hs.w_mem_inexactProjP).1

theorem InexProjSGPTrajectory.IsAlgRun.params_admissible
    (h : traj.IsAlgRun f C p) : p.IsAdmissible := h.1

theorem InexProjSGPTrajectory.IsAlgRun.x_zero_mem
    (h : traj.IsAlgRun f C p) : traj.x 0 ∈ C := h.2.1

theorem InexProjSGPTrajectory.IsAlgRun.alpha_bounds
    (h : traj.IsAlgRun f C p) (k : ℕ) : p.alphaMin ≤ traj.alpha k ∧ traj.alpha k ≤ p.alphaMax :=
  (h.2.2.2 k).1.alpha_bounds

theorem InexProjSGPTrajectory.IsAlgRun.alpha_pos
    (h : traj.IsAlgRun f C p) (k : ℕ) : 0 < traj.alpha k :=
  h.params_admissible.alphaMin_pos.trans_le (h.alpha_bounds k).1

theorem InexProjSGPTrajectory.IsAlgRun.zeta_bounds
    (h : traj.IsAlgRun f C p) (k : ℕ) : p.zetaMin ≤ traj.zeta k ∧ traj.zeta k ≤ 1 :=
  (h.2.2.2 k).1.zeta_bounds

theorem InexProjSGPTrajectory.IsAlgRun.zeta_pos
    (h : traj.IsAlgRun f C p) (k : ℕ) : 0 < traj.zeta k :=
  h.params_admissible.zetaMin_pos.trans_le (h.zeta_bounds k).1

theorem InexProjSGPTrajectory.IsAlgRun.D_mem
    (h : traj.IsAlgRun f C p) (k : ℕ) : traj.D k ∈ scaledMatrixSet n p.mu :=
  (h.2.2.2 k).1.D_mem

theorem InexProjSGPTrajectory.IsAlgRun.w_mem_inexactProjP
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    traj.w k ∈ inexactProjP C (traj.D k) (traj.zeta k) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))) :=
  (h.2.2.2 k).1.w_mem_inexactProjP

theorem InexProjSGPTrajectory.IsAlgRun.w_mem
    (h : traj.IsAlgRun f C p) (k : ℕ) : traj.w k ∈ C :=
  (h.2.2.2 k).1.w_mem

theorem InexProjSGPTrajectory.IsAlgRun.w_ne
    (h : traj.IsAlgRun f C p) (k : ℕ) : traj.w k ≠ traj.x k :=
  (h.2.2.2 k).2.1

theorem InexProjSGPTrajectory.IsAlgRun.tau_pos
    (h : traj.IsAlgRun f C p) (k : ℕ) : 0 < traj.tau k :=
  (h.2.2.2 k).2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.tau_le_one
    (h : traj.IsAlgRun f C p) (k : ℕ) : traj.tau k ≤ 1 :=
  (h.2.2.2 k).2.2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.tau_le_pow
    (h : traj.IsAlgRun f C p) (k : ℕ) : traj.tau k ≤ p.omegaHi ^ (traj.backtrackCount k) :=
  (h.2.2.2 k).2.2.2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.tau_eq_one_of_zero
    (h : traj.IsAlgRun f C p) {k : ℕ} (hk : traj.backtrackCount k = 0) : traj.tau k = 1 :=
  (h.2.2.2 k).2.2.2.2.2.1 hk

theorem InexProjSGPTrajectory.IsAlgRun.backtrack_prev
    (h : traj.IsAlgRun f C p) {k : ℕ} (hk : 0 < traj.backtrackCount k) :
    0 < traj.tauPrev k ∧ traj.tauPrev k ≤ 1 ∧
      p.omegaLo * traj.tauPrev k ≤ traj.tau k ∧
      traj.tau k ≤ p.omegaHi * traj.tauPrev k ∧
      f (traj.x k) + p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
        traj.nu k < f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k)) :=
  (h.2.2.2 k).2.2.2.2.2.2.1 hk

theorem InexProjSGPTrajectory.IsAlgRun.armijo_step
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    f (traj.x k + traj.tau k • (traj.w k - traj.x k)) ≤
      f (traj.x k) + p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
        traj.nu k :=
  (h.2.2.2 k).2.2.2.2.2.2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.x_succ
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    traj.x (k + 1) = traj.x k + traj.tau k • (traj.w k - traj.x k) :=
  (h.2.2.2 k).2.2.2.2.2.2.2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.armijo_succ
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    f (traj.x (k + 1)) ≤
      f (traj.x k) + p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
        traj.nu k := by
  rw [h.x_succ k]; exact h.armijo_step k

theorem InexProjSGPTrajectory.IsAlgRun.delta_bounds
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    p.deltaMin ≤ traj.delta (k + 1) ∧ traj.delta (k + 1) ≤ 1 :=
  ⟨(h.2.2.2 k).2.2.2.2.2.2.2.2.2.1, (h.2.2.2 k).2.2.2.2.2.2.2.2.2.2.1⟩

theorem InexProjSGPTrajectory.IsAlgRun.nu_nonneg
    (h : traj.IsAlgRun f C p) (k : ℕ) : 0 ≤ traj.nu k := by
  cases k with
  | zero => exact h.2.2.1
  | succ k => exact (h.2.2.2 k).2.2.2.2.2.2.2.2.2.2.2.1

theorem InexProjSGPTrajectory.IsAlgRun.nu_succ_le
    (h : traj.IsAlgRun f C p) (k : ℕ) :
    traj.nu (k + 1) ≤
      (1 - traj.delta (k + 1)) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) :=
  (h.2.2.2 k).2.2.2.2.2.2.2.2.2.2.2.2

theorem InexProjSGPTrajectory.IsAlgRun.x_mem
    (h : traj.IsAlgRun f C p) (hC_conv : Convex ℝ C) (k : ℕ) : traj.x k ∈ C := by
  induction k with
  | zero => exact h.x_zero_mem
  | succ k ih =>
    rw [h.x_succ k]
    have hcomb := hC_conv ih (h.w_mem k) (sub_nonneg.mpr (h.tau_le_one k)) (h.tau_pos k).le
      (sub_add_cancel 1 (traj.tau k))
    have heq : (1 - traj.tau k) • traj.x k + traj.tau k • traj.w k =
        traj.x k + traj.tau k • (traj.w k - traj.x k) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rwa [heq] at hcomb

theorem InexProjSGPTrajectory.IsAlgRun.tauPrev_le_div_of_lt_one
    (h : traj.IsAlgRun f C p) {k : ℕ} (hlt : traj.tau k < 1) :
    0 < traj.tauPrev k ∧ traj.tauPrev k ≤ min 1 (traj.tau k / p.omegaLo) ∧
      f (traj.x k) + p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
        traj.nu k < f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k)) := by
  have hpos : 0 < traj.backtrackCount k := by
    by_contra h0
    have heq0 : traj.backtrackCount k = 0 := Nat.eq_zero_of_not_pos h0
    linarith [h.tau_eq_one_of_zero heq0]
  obtain ⟨hp1, hp2, hlo, _, hfail⟩ := h.backtrack_prev hpos
  refine ⟨hp1, le_min hp2 ?_, hfail⟩
  exact (le_div_iff₀ h.params_admissible.omegaLo_pos).mpr (by linarith)

theorem InexProjSGPTrajectory.IsAlgRun.inner_gradient_sub_neg
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (k : ℕ) :
    ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ < 0 := by
  have hD_pos := posDef_of_mem_scaledMatrixSet h.params_admissible.one_le_mu (h.D_mem k)
  have hwn_pos : 0 < Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 ↦ h.w_ne k ?_
    exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0)
  have hle := inner_gradient_sub_le_neg_weightedNorm_sq h.params_admissible.one_le_mu
    (h.D_mem k) hC_ne hC_closed hC_conv (h.x_mem hC_conv k) (h.alpha_pos k)
    (h.zeta_pos k).le (h.w_mem_inexactProjP k)
  have hpos : 0 < (1 / (2 * traj.alpha k)) *
      Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 :=
    mul_pos (one_div_pos.mpr (mul_pos two_pos (h.alpha_pos k))) hwn_pos
  linarith

theorem InexProjSGPTrajectory.IsAlgRun.armijo_descent_gap_pos
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (k : ℕ) :
    0 < -p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ ∧
      -p.sigma * traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ ≤
        f (traj.x k) + traj.nu k - f (traj.x (k + 1)) := by
  have hneg := h.inner_gradient_sub_neg hC_ne hC_closed hC_conv k
  have hpos : 0 < p.sigma * traj.tau k * (-⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ) :=
    mul_pos (mul_pos h.params_admissible.sigma_pos (h.tau_pos k)) (neg_pos.mpr hneg)
  have harm := h.armijo_succ k
  refine ⟨by linarith, by linarith⟩

/-- Primal feasibility along all iterates `k ≤ K` of a finite stopping trajectory `IsFiniteStop`.
-/
theorem InexProjSGPTrajectory.IsFiniteStop.x_mem {K : ℕ}
    (h : traj.IsFiniteStop f C p K) (hC_conv : Convex ℝ C) {k : ℕ} (hk : k ≤ K) :
    traj.x k ∈ C := by
  induction k with
  | zero => exact h.2.1
  | succ k ih =>
    have hlt : k < K := hk
    have hstep := h.2.2.2.1 k hlt
    have hxk : traj.x k ∈ C := ih hlt.le
    have hwk : traj.w k ∈ C := hstep.1.w_mem
    have htau_pos : 0 < traj.tau k := hstep.2.2.1
    have htau_le : traj.tau k ≤ 1 := hstep.2.2.2.1
    have hx_succ : traj.x (k + 1) = traj.x k + traj.tau k • (traj.w k - traj.x k) :=
      hstep.2.2.2.2.2.2.2.2.1
    rw [hx_succ]
    have hcomb := hC_conv hxk hwk (sub_nonneg.mpr htau_le) htau_pos.le (sub_add_cancel 1 _)
    have heq : (1 - traj.tau k) • traj.x k + traj.tau k • traj.w k =
        traj.x k + traj.tau k • (traj.w k - traj.x k) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rwa [heq] at hcomb

/-- Finite termination soundness: any finite run stopping at `K` with `traj.w K = traj.x K`
terminates at a stationary point `traj.x K`. -/
theorem InexProjSGPTrajectory.IsFiniteStop.isStationaryPoint {K : ℕ}
    (h : traj.IsFiniteStop f C p K) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    IsStationaryPoint f C (traj.x K) := by
  have hp := h.1
  have hs := h.2.2.2.2.1
  exact isStationaryPoint_of_eq_inexactProjP hp.one_le_mu hs.D_mem hC_ne hC_closed hC_conv
    (h.x_mem hC_conv le_rfl) (hp.alphaMin_pos.trans_le hs.alpha_bounds.1)
    (hp.zetaMin_pos.trans_le hs.zeta_bounds.1) hs.w_mem_inexactProjP h.2.2.2.2.2

end RunAccessors

end Trajectory

end Papers.arxiv_2106_04786
