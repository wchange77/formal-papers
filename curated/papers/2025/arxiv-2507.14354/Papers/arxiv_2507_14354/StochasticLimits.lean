module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Belabbas, A. Olshevsky,
   "Interpretable Gradient Descent for Kalman Gain", arXiv:2507.14354,
   https://arxiv.org/abs/2507.14354. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14354.Defs
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

/-!
# Steady-State Stochastic Covariance Limits for Linear Filtering

Under a second-order white-noise realization (`ProbabilityTheory.IsSecondOrderRealization`) of the
LTI state-space model with process noise covariance $Q_w$ and measurement noise covariance $R_v$,
this module proves that for any stabilizing gain $L \in \mathcal{S}$, the finite-time estimation
error, innovation, and error–innovation cross-covariance converge as $t \to \infty$ to the
Lyapunov steady-state quantities `steadyStateErrorCov`, `aPrioriErrorCov`, `innovCov`, and
`crossCov`.

## Main declarations

* `IsLTINoiseRealization`, `isLTINoiseRealization_iff`,
  `IsSecondOrderRealization.to_isLTINoiseRealization`: LTI noise realization assumptions derived
  from `ProbabilityTheory.IsSecondOrderRealization`.
* `memLp_filterEstError`, `memLp_filterInnovation`: $L^2(P)$ integrability along filter
  trajectories.
* `vecCov_filterEstError_succ`, `vecCov_filterInnovation`, `vecCrossCov_filter_succ`: exact
  finite-time covariance recursions.
* `tendsto_vecCov_filterEstError`, `tendsto_vecCov_filterInnovation`,
  `tendsto_vecCrossCov_filter`: steady-state convergence as $t \to \infty$ to $P(L)$,
  $\Sigma_\delta(L)$, and $K(L)$ when $L \in \mathcal{S}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14354`): Section 2
(`\eqref{eq:state_dyn}`--`\eqref{eq:update_state}`, steady-state definitions of $\Sigma_\delta(L)$
and $K(L)$) and Section 3.1 (`\eqref{eq:P_lyap}`, `\eqref{eq:pminus}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix

namespace Papers.arxiv_2507_14354

section StochasticMoments

variable {n p Ω : Type*} [Fintype n] [Fintype p] [DecidableEq n] [MeasurableSpace Ω]

/-- Second-order LTI realization assumptions matching Section 2 (`\eqref{eq:state_dyn}`,
`\eqref{eq:meas_dyn}`): uncorrelated zero-mean white noise sequences $w_t$ (covariance $Q_w$)
and $v_t$ (covariance $R_v$), uncorrelated with the $L^2(P)$ initial estimation error
$e_0 = x_0 - \hat{x}_0$. -/
def IsLTINoiseRealization (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) (P : Measure Ω)
    (e₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (v : ℕ → Ω → p → ℝ) : Prop :=
  (∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P) ∧ (∀ t i, MemLp (fun ω ↦ w t ω i) 2 P) ∧
  (∀ t j, MemLp (fun ω ↦ v t ω j) 2 P) ∧
  (∀ t, vecMean P (w t) = 0) ∧ (∀ t, vecMean P (v t) = 0) ∧
  (∀ t, vecCov P (w t) = Qw) ∧ (∀ t, vecCov P (v t) = Rv) ∧
  (∀ t, IsVecUncorrelated P e₀ (w t)) ∧ (∀ t, IsVecUncorrelated P e₀ (v t)) ∧
  (∀ j k, IsVecUncorrelated P (w j) (v k)) ∧
  (∀ j k, j ≠ k → IsVecUncorrelated P (w j) (w k)) ∧
  ∀ j k, j ≠ k → IsVecUncorrelated P (v j) (v k)

omit [Fintype n] [Fintype p] [DecidableEq n] in
/-- Characterization of `IsLTINoiseRealization` by its component white-noise conditions. -/
@[simp, grind =]
lemma isLTINoiseRealization_iff (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) (P : Measure Ω)
    (e₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (v : ℕ → Ω → p → ℝ) :
    IsLTINoiseRealization Qw Rv P e₀ w v ↔
      (∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P) ∧ (∀ t i, MemLp (fun ω ↦ w t ω i) 2 P) ∧
      (∀ t j, MemLp (fun ω ↦ v t ω j) 2 P) ∧
      (∀ t, vecMean P (w t) = 0) ∧ (∀ t, vecMean P (v t) = 0) ∧
      (∀ t, vecCov P (w t) = Qw) ∧ (∀ t, vecCov P (v t) = Rv) ∧
      (∀ t, IsVecUncorrelated P e₀ (w t)) ∧ (∀ t, IsVecUncorrelated P e₀ (v t)) ∧
      (∀ j k, IsVecUncorrelated P (w j) (v k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (w j) (w k)) ∧
      ∀ j k, j ≠ k → IsVecUncorrelated P (v j) (v k) := by
  unfold IsLTINoiseRealization; rfl

omit [Fintype n] [Fintype p] [DecidableEq n] in
/-- Every `ProbabilityTheory.IsSecondOrderRealization` yields an `IsLTINoiseRealization` for a
deterministic initial filter estimate $\hat{x}_0 = m_{\mathrm{init}}$. -/
theorem IsSecondOrderRealization.to_isLTINoiseRealization {P : Measure Ω} [IsProbabilityMeasure P]
    {m₀ : n → ℝ} {P₀ Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Qw) (fun _ ↦ Rv) P x₀ w v)
    (xhat₀ : n → ℝ) :
    IsLTINoiseRealization Qw Rv P (fun ω ↦ x₀ ω - xhat₀) w v := by
  rcases hR with ⟨hx₀, hw, hv, _, hwm, hvm, _, hwv, hvv, hx₀w, hx₀v, hwv_unc, hww, hvv_unc⟩
  refine ⟨fun i ↦ (hx₀ i).sub (memLp_const _), hw, hv, hwm, hvm, hwv, hvv, fun t ↦ ?_,
    fun t ↦ ?_, hwv_unc, hww, hvv_unc⟩
  · exact isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hw t) (hx₀w t)
      (isVecUncorrelated_const_left _ _)
  · exact isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hv t) (hx₀v t)
      (isVecUncorrelated_const_left _ _)

private lemma vecCrossCov_mulVec_mulVec {P : Measure Ω} [IsFiniteMeasure P] {a b c d : Type*}
    [Fintype a] [Fintype b] (M : Matrix c a ℝ) (N : Matrix d b ℝ)
    {X : Ω → a → ℝ} {Y : Ω → b → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ M *ᵥ X ω) (fun ω ↦ N *ᵥ Y ω) = M * vecCrossCov P X Y * Nᵀ := by
  ext i j
  simp only [vecCrossCov_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [covariance_fun_sum_fun_sum (fun u ↦ (hX u).const_mul _) (fun v ↦ (hY v).const_mul _),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

private lemma vecCrossCov_mulVec_self_left {P : Measure Ω} [IsFiniteMeasure P] {a b c : Type*}
    [Fintype a] (M : Matrix b a ℝ) (N : Matrix c a ℝ) {X : Ω → a → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecCrossCov P (fun ω ↦ M *ᵥ X ω) (fun ω ↦ N *ᵥ X ω) = M * vecCov P X * Nᵀ := by
  rw [vecCrossCov_mulVec_mulVec M N hX hX, ProbabilityTheory.vecCrossCov_self]

omit [DecidableEq n] in
/-- Under `IsLTINoiseRealization`, every filter error $e_t$ has coordinatewise $L^2(P)$ moments. -/
theorem memLp_filterEstError {P : Measure Ω} (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v)
    (t : ℕ) (i : n) :
    MemLp (fun ω ↦ filterEstError A C L x xhat₀ y t ω i) 2 P := by
  classical
  rcases hLTI with ⟨he₀, hw, hv, -⟩
  induction t generalizing i with
  | zero =>
    simp only [filterEstError_zero]
    exact he₀ i
  | succ k ih =>
    have heq : (fun ω ↦ filterEstError A C L x xhat₀ y (k + 1) ω i) =
        fun ω ↦ (closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y k ω) i +
          ((1 - L * C) *ᵥ w k ω) i - (L *ᵥ v (k + 1) ω) i := by
      ext ω
      rw [filterEstError_succ A C L x xhat₀ y w v hx hy k ω]
      rfl
    rw [heq]
    exact ((memLp_mulVec (closedLoopF A C L) ih i).add
      (memLp_mulVec (1 - L * C) (hw k) i)).sub (memLp_mulVec L (hv (k + 1)) i)

omit [DecidableEq n] in
/-- Under `IsLTINoiseRealization`, every filter innovation $\delta_{t+1}$ has coordinatewise
$L^2(P)$ moments. -/
theorem memLp_filterInnovation {P : Measure Ω} (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v)
    (t : ℕ) (j : p) :
    MemLp (fun ω ↦ filterInnovation A C L xhat₀ y t ω j) 2 P := by
  have het := memLp_filterEstError A C L hx hy hLTI t
  rcases hLTI with ⟨_, hw, hv, -⟩
  have heq : (fun ω ↦ filterInnovation A C L xhat₀ y t ω j) =
      fun ω ↦ ((C * A) *ᵥ filterEstError A C L x xhat₀ y t ω) j + (C *ᵥ w t ω) j +
        v (t + 1) ω j := by
    ext ω
    rw [filterInnovation_eq A C L x xhat₀ y w v hx hy t ω]
    rfl
  rw [heq]
  exact ((memLp_mulVec (C * A) het j).add (memLp_mulVec C (hw t) j)).add (hv (t + 1) j)

omit [DecidableEq n] in
/-- Uncorrelatedness of $e_t$ with $w_m$ for all $m \ge t$. -/
theorem isVecUncorrelated_filterEstError_processNoise {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v)
    {t m : ℕ} (htm : t ≤ m) :
    IsVecUncorrelated P (filterEstError A C L x xhat₀ y t) (w m) := by
  classical
  have het := fun k ↦ memLp_filterEstError A C L hx hy hLTI k
  rcases hLTI with ⟨_, hw, hv, _, _, _, _, he₀w, _, hwv, hww, _⟩
  induction t generalizing m with
  | zero =>
    have he0 : filterEstError A C L x xhat₀ y 0 = fun ω ↦ x 0 ω - xhat₀ ω :=
      funext (filterEstError_zero A C L x xhat₀ y)
    rw [he0]
    exact he₀w m
  | succ k ih =>
    have heq : filterEstError A C L x xhat₀ y (k + 1) =
        fun ω ↦ (closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y k ω +
          (1 - L * C) *ᵥ w k ω) - L *ᵥ v (k + 1) ω :=
      funext fun ω ↦ filterEstError_succ A C L x xhat₀ y w v hx hy k ω
    rw [heq]
    have hF := memLp_mulVec (closedLoopF A C L) (het k)
    have hW := memLp_mulVec (1 - L * C) (hw k)
    have hV := memLp_mulVec L (hv (k + 1))
    refine isVecUncorrelated_sub_left (fun i ↦ (hF i).add (hW i)) hV (hw m) ?_ ?_
    · refine isVecUncorrelated_add_left hF hW (hw m) ?_ ?_
      · exact isVecUncorrelated_mulVec_left (het k) (hw m)
          (ih (Nat.le_of_succ_le htm)) (closedLoopF A C L)
      · exact isVecUncorrelated_mulVec_left (hw k) (hw m)
          (hww k m (Nat.ne_of_lt htm)) (1 - L * C)
    · exact isVecUncorrelated_mulVec_left (hv (k + 1)) (hw m) (hwv m (k + 1)).symm L

omit [DecidableEq n] in
/-- Uncorrelatedness of $e_t$ with $v_m$ for all $m > t$. -/
theorem isVecUncorrelated_filterEstError_measNoise {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v)
    {t m : ℕ} (htm : t < m) :
    IsVecUncorrelated P (filterEstError A C L x xhat₀ y t) (v m) := by
  classical
  have het := fun k ↦ memLp_filterEstError A C L hx hy hLTI k
  rcases hLTI with ⟨_, hw, hv, _, _, _, _, _, he₀v, hwv, _, hvv⟩
  induction t generalizing m with
  | zero =>
    have he0 : filterEstError A C L x xhat₀ y 0 = fun ω ↦ x 0 ω - xhat₀ ω :=
      funext (filterEstError_zero A C L x xhat₀ y)
    rw [he0]
    exact he₀v m
  | succ k ih =>
    have heq : filterEstError A C L x xhat₀ y (k + 1) =
        fun ω ↦ (closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y k ω +
          (1 - L * C) *ᵥ w k ω) - L *ᵥ v (k + 1) ω :=
      funext fun ω ↦ filterEstError_succ A C L x xhat₀ y w v hx hy k ω
    rw [heq]
    have hF := memLp_mulVec (closedLoopF A C L) (het k)
    have hW := memLp_mulVec (1 - L * C) (hw k)
    have hV := memLp_mulVec L (hv (k + 1))
    refine isVecUncorrelated_sub_left (fun i ↦ (hF i).add (hW i)) hV (hv m) ?_ ?_
    · refine isVecUncorrelated_add_left hF hW (hv m) ?_ ?_
      · exact isVecUncorrelated_mulVec_left (het k) (hv m)
          (ih (Nat.lt_of_succ_lt htm)) (closedLoopF A C L)
      · exact isVecUncorrelated_mulVec_left (hw k) (hv m) (hwv k m) (1 - L * C)
    · exact isVecUncorrelated_mulVec_left (hv (k + 1)) (hv m) (hvv (k + 1) m (Nat.ne_of_lt htm)) L

private lemma vecCov_sub_of_isVecUncorrelated {P : Measure Ω} {n' : Type*} {X Y : Ω → n' → ℝ}
    [IsFiniteMeasure P] (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hXY : IsVecUncorrelated P X Y) :
    vecCov P (fun ω ↦ X ω - Y ω) = vecCov P X + vecCov P Y := by
  have heq : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y) ω := by
    ext ω i; exact sub_eq_add_neg (X ω i) (Y ω i)
  have hY' : ∀ i, MemLp (fun ω ↦ (-Y) ω i) 2 P := fun i ↦ (hY i).neg
  rw [heq, vecCov_add_of_isVecUncorrelated hX hY' (isVecUncorrelated_neg_right hXY)]
  congr 1
  ext i j
  change cov[fun ω ↦ -(Y ω i), fun ω ↦ -(Y ω j); P] = _
  rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg, vecCov_apply]

/-- Exact finite-time Lyapunov recursion for estimation error covariance (`\eqref{eq:P_lyap}`):
$\mathrm{Cov}(e_{t+1}) = F(L)\,\mathrm{Cov}(e_t)\,F(L)^\top + Q_\eta(L)$. -/
theorem vecCov_filterEstError_succ {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) (t : ℕ) :
    vecCov P (filterEstError A C L x xhat₀ y (t + 1)) =
      closedLoopF A C L * vecCov P (filterEstError A C L x xhat₀ y t) * (closedLoopF A C L)ᵀ +
        effectiveNoiseCov C Qw Rv L := by
  let F₁ : Ω → n → ℝ := fun ω ↦ closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y t ω
  let F₂ : Ω → n → ℝ := fun ω ↦ (1 - L * C) *ᵥ w t ω
  let F₃ : Ω → n → ℝ := fun ω ↦ L *ᵥ v (t + 1) ω
  have heq : filterEstError A C L x xhat₀ y (t + 1) = fun ω ↦ (F₁ + F₂) ω - F₃ ω :=
    funext fun ω ↦ filterEstError_succ A C L x xhat₀ y w v hx hy t ω
  rw [heq]
  have het := memLp_filterEstError A C L hx hy hLTI t
  have hwt := hLTI.2.1 t
  have hvt := hLTI.2.2.1 (t + 1)
  have hF : ∀ i, MemLp (fun ω ↦ F₁ ω i) 2 P := memLp_mulVec (closedLoopF A C L) het
  have hW : ∀ i, MemLp (fun ω ↦ F₂ ω i) 2 P := memLp_mulVec (1 - L * C) hwt
  have hV : ∀ i, MemLp (fun ω ↦ F₃ ω i) 2 P := memLp_mulVec L hvt
  have hF12 : ∀ i, MemLp (fun ω ↦ (F₁ + F₂) ω i) 2 P := fun i ↦ (hF i).add (hW i)
  have hew := isVecUncorrelated_filterEstError_processNoise A C L hx hy hLTI (le_refl t)
  have hev := isVecUncorrelated_filterEstError_measNoise A C L hx hy hLTI (Nat.lt_succ_self t)
  have hwv := hLTI.2.2.2.2.2.2.2.2.2.1 t (t + 1)
  have hFW : IsVecUncorrelated P F₁ F₂ :=
    isVecUncorrelated_mulVec_right hF hwt
      (isVecUncorrelated_mulVec_left het hwt hew (closedLoopF A C L)) (1 - L * C)
  have hFV : IsVecUncorrelated P (F₁ + F₂) F₃ :=
    isVecUncorrelated_mulVec_right hF12 hvt
      (isVecUncorrelated_add_left hF hW hvt
        (isVecUncorrelated_mulVec_left het hvt hev (closedLoopF A C L))
        (isVecUncorrelated_mulVec_left hwt hvt hwv (1 - L * C))) L
  rw [vecCov_sub_of_isVecUncorrelated hF12 hV hFV]
  change vecCov P (fun ω ↦ F₁ ω + F₂ ω) + vecCov P F₃ = _
  rw [vecCov_add_of_isVecUncorrelated hF hW hFW,
    vecCov_mulVec (closedLoopF A C L) het,
    vecCov_mulVec (1 - L * C) hwt,
    vecCov_mulVec L hvt,
    hLTI.2.2.2.2.2.1 t, hLTI.2.2.2.2.2.2.1 (t + 1),
    effectiveNoiseCov_def, add_assoc]

omit [DecidableEq n] in
/-- Exact finite-time innovation covariance formula:
$\mathrm{Cov}(\delta_{t+1}) = C A\,\mathrm{Cov}(e_t)\,A^\top C^\top + C Q_w C^\top + R_v$. -/
theorem vecCov_filterInnovation {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) (t : ℕ) :
    vecCov P (filterInnovation A C L xhat₀ y t) =
      (C * A) * vecCov P (filterEstError A C L x xhat₀ y t) * (C * A)ᵀ +
        C * Qw * Cᵀ + Rv := by
  let G₁ : Ω → p → ℝ := fun ω ↦ (C * A) *ᵥ filterEstError A C L x xhat₀ y t ω
  let G₂ : Ω → p → ℝ := fun ω ↦ C *ᵥ w t ω
  have heq : filterInnovation A C L xhat₀ y t = fun ω ↦ (G₁ + G₂) ω + v (t + 1) ω :=
    funext fun ω ↦ filterInnovation_eq A C L x xhat₀ y w v hx hy t ω
  rw [heq]
  have het := memLp_filterEstError A C L hx hy hLTI t
  have hwt := hLTI.2.1 t
  have hvt := hLTI.2.2.1 (t + 1)
  have hCA : ∀ j, MemLp (fun ω ↦ G₁ ω j) 2 P := memLp_mulVec (C * A) het
  have hCW : ∀ j, MemLp (fun ω ↦ G₂ ω j) 2 P := memLp_mulVec C hwt
  have hG12 : ∀ j, MemLp (fun ω ↦ (G₁ + G₂) ω j) 2 P := fun j ↦ (hCA j).add (hCW j)
  have hew := isVecUncorrelated_filterEstError_processNoise A C L hx hy hLTI (le_refl t)
  have hev := isVecUncorrelated_filterEstError_measNoise A C L hx hy hLTI (Nat.lt_succ_self t)
  have hwv := hLTI.2.2.2.2.2.2.2.2.2.1 t (t + 1)
  have hCA_CW : IsVecUncorrelated P G₁ G₂ :=
    isVecUncorrelated_mulVec_right hCA hwt (isVecUncorrelated_mulVec_left het hwt hew (C * A)) C
  have hCAW_V : IsVecUncorrelated P (G₁ + G₂) (v (t + 1)) :=
    isVecUncorrelated_add_left hCA hCW hvt
      (isVecUncorrelated_mulVec_left het hvt hev (C * A))
      (isVecUncorrelated_mulVec_left hwt hvt hwv C)
  rw [vecCov_add_of_isVecUncorrelated hG12 hvt hCAW_V]
  change vecCov P (fun ω ↦ G₁ ω + G₂ ω) + vecCov P (v (t + 1)) = _
  rw [vecCov_add_of_isVecUncorrelated hCA hCW hCA_CW,
    vecCov_mulVec (C * A) het, vecCov_mulVec C hwt,
    hLTI.2.2.2.2.2.1 t, hLTI.2.2.2.2.2.2.1 (t + 1)]

/-- Exact finite-time cross-covariance formula between estimation error $e_{t+1}$ and innovation
$\delta_{t+1}$ (`lem:covlemma_main`):
$\mathrm{Cov}(e_{t+1}, \delta_{t+1}) =
F(L)\,\mathrm{Cov}(e_t)\,A^\top C^\top + (I - L C) Q_w C^\top - L R_v$. -/
theorem vecCrossCov_filter_succ {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) (t : ℕ) :
    vecCrossCov P (filterEstError A C L x xhat₀ y (t + 1))
        (filterInnovation A C L xhat₀ y t) =
      closedLoopF A C L * vecCov P (filterEstError A C L x xhat₀ y t) * Aᵀ * Cᵀ +
        (1 - L * C) * Qw * Cᵀ - L * Rv := by
  classical
  have het := memLp_filterEstError A C L hx hy hLTI t
  have hwt := hLTI.2.1 t
  have hvt := hLTI.2.2.1 (t + 1)
  have hew := isVecUncorrelated_filterEstError_processNoise A C L hx hy hLTI (le_refl t)
  have hev := isVecUncorrelated_filterEstError_measNoise A C L hx hy hLTI (Nat.lt_succ_self t)
  have hwv := hLTI.2.2.2.2.2.2.2.2.2.1 t (t + 1)
  let X₁ : Ω → n → ℝ := fun ω ↦ closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y t ω
  let X₂ : Ω → n → ℝ := fun ω ↦ (1 - L * C) *ᵥ w t ω
  let X₃ : Ω → n → ℝ := fun ω ↦ L *ᵥ v (t + 1) ω
  let Y₁ : Ω → p → ℝ := fun ω ↦ (C * A) *ᵥ filterEstError A C L x xhat₀ y t ω
  let Y₂ : Ω → p → ℝ := fun ω ↦ C *ᵥ w t ω
  let Y₃ : Ω → p → ℝ := v (t + 1)
  have hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P := memLp_mulVec _ het
  have hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P := memLp_mulVec _ hwt
  have hX₃ : ∀ i, MemLp (fun ω ↦ X₃ ω i) 2 P := memLp_mulVec _ hvt
  have hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 P := memLp_mulVec _ het
  have hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 P := memLp_mulVec _ hwt
  have hY₃ : ∀ j, MemLp (fun ω ↦ Y₃ ω j) 2 P := hvt
  have h11 : vecCrossCov P X₁ Y₁ =
      closedLoopF A C L * vecCov P (filterEstError A C L x xhat₀ y t) * Aᵀ * Cᵀ := by
    rw [vecCrossCov_mulVec_self_left (closedLoopF A C L) (C * A) het,
      Matrix.transpose_mul, ← Matrix.mul_assoc]
  have h22 : vecCrossCov P X₂ Y₂ = (1 - L * C) * Qw * Cᵀ := by
    rw [vecCrossCov_mulVec_self_left (1 - L * C) C hwt, hLTI.2.2.2.2.2.1 t]
  have h33 : vecCrossCov P X₃ Y₃ = L * Rv := by
    have hY₃' : Y₃ = fun ω ↦ (1 : Matrix p p ℝ) *ᵥ v (t + 1) ω := by
      ext ω j; simp [Y₃, Matrix.one_mulVec]
    rw [hY₃', vecCrossCov_mulVec_self_left L 1 hvt, Matrix.transpose_one, Matrix.mul_one,
      hLTI.2.2.2.2.2.2.1 (t + 1)]
  have h12 : IsVecUncorrelated P X₁ Y₂ :=
    isVecUncorrelated_mulVec_right hX₁ hwt (isVecUncorrelated_mulVec_left het hwt hew _) C
  have h13 : IsVecUncorrelated P X₁ Y₃ := isVecUncorrelated_mulVec_left het hvt hev _
  have h21 : IsVecUncorrelated P X₂ Y₁ :=
    isVecUncorrelated_mulVec_right hX₂ het (isVecUncorrelated_mulVec_left hwt het hew.symm _) _
  have h23 : IsVecUncorrelated P X₂ Y₃ := isVecUncorrelated_mulVec_left hwt hvt hwv _
  have h31 : IsVecUncorrelated P X₃ Y₁ :=
    isVecUncorrelated_mulVec_right hX₃ het (isVecUncorrelated_mulVec_left hvt het hev.symm _) _
  have h32 : IsVecUncorrelated P X₃ Y₂ :=
    isVecUncorrelated_mulVec_right hX₃ hwt (isVecUncorrelated_mulVec_left hvt hwt hwv.symm _) _
  ext i j
  let f₁ : Ω → ℝ := fun ω ↦ X₁ ω i
  let f₂ : Ω → ℝ := fun ω ↦ X₂ ω i
  let f₃ : Ω → ℝ := fun ω ↦ X₃ ω i
  let g₁ : Ω → ℝ := fun ω ↦ Y₁ ω j
  let g₂ : Ω → ℝ := fun ω ↦ Y₂ ω j
  let g₃ : Ω → ℝ := fun ω ↦ Y₃ ω j
  have hf₁ : MemLp f₁ 2 P := hX₁ i
  have hf₂ : MemLp f₂ 2 P := hX₂ i
  have hg₁ : MemLp g₁ 2 P := hY₁ j
  have hg₂ : MemLp g₂ 2 P := hY₂ j
  have hg₃ : MemLp g₃ 2 P := hY₃ j
  have hf12 : MemLp (fun ω ↦ f₁ ω + f₂ ω) 2 P := hf₁.add hf₂
  have hg12 : MemLp (fun ω ↦ g₁ ω + g₂ ω) 2 P := hg₁.add hg₂
  have hg123 : MemLp (fun ω ↦ g₁ ω + g₂ ω + g₃ ω) 2 P := hg12.add hg₃
  have he_ω : (fun ω ↦ filterEstError A C L x xhat₀ y (t + 1) ω i) =
      fun ω ↦ (f₁ ω + f₂ ω) - f₃ ω := by
    ext ω; exact congrFun (filterEstError_succ A C L x xhat₀ y w v hx hy t ω) i
  have hd_ω : (fun ω ↦ filterInnovation A C L xhat₀ y t ω j) =
      fun ω ↦ (g₁ ω + g₂ ω) + g₃ ω := by
    ext ω; exact congrFun (filterInnovation_eq A C L x xhat₀ y w v hx hy t ω) j
  rw [vecCrossCov_apply, he_ω, hd_ω,
    covariance_fun_sub_left hf12 (hX₃ i) hg123]
  change cov[f₁ + f₂, g₁ + g₂ + g₃; P] - cov[f₃, g₁ + g₂ + g₃; P] = _
  have hg12' : MemLp (g₁ + g₂) 2 P := hg₁.add hg₂
  have hg123' : MemLp (g₁ + g₂ + g₃) 2 P := hg12'.add hg₃
  rw [covariance_add_left hf₁ hf₂ hg123',
    covariance_add_right hf₁ hg12' hg₃,
    covariance_add_right hf₁ hg₁ hg₂,
    covariance_add_right hf₂ hg12' hg₃,
    covariance_add_right hf₂ hg₁ hg₂,
    covariance_add_right (hX₃ i) hg12' hg₃,
    covariance_add_right (hX₃ i) hg₁ hg₂]
  have z12 : cov[f₁, g₂; P] = 0 := h12 i j
  have z13 : cov[f₁, g₃; P] = 0 := h13 i j
  have z21 : cov[f₂, g₁; P] = 0 := h21 i j
  have z23 : cov[f₂, g₃; P] = 0 := h23 i j
  have z31 : cov[f₃, g₁; P] = 0 := h31 i j
  have z32 : cov[f₃, g₂; P] = 0 := h32 i j
  rw [z12, z13, z21, z23, z31, z32]
  change (vecCrossCov P X₁ Y₁ i j + 0 + 0) + (0 + vecCrossCov P X₂ Y₂ i j + 0) -
      (0 + 0 + vecCrossCov P X₃ Y₃ i j) = _
  rw [h11, h22, h33]
  simp only [add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply]

/-- Steady-state convergence of estimation error covariance $\lim_{t \to \infty} \mathrm{Cov}(e_t)
= P(L)$ for $L \in \mathcal{S}$ (`\eqref{eq:P_lyap}`). -/
theorem tendsto_vecCov_filterEstError [Nonempty n] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) :
    Tendsto (fun t ↦ vecCov P (filterEstError A C L x xhat₀ y t)) atTop
      (𝓝 (steadyStateErrorCov A C Qw Rv L)) := by
  rw [steadyStateErrorCov_def]
  exact tendsto_matrix_lyap_iter_of_isSchurStable
    (mem_stabilizingGains_iff_isSchurStable.mp hL)
    (effectiveNoiseCov C Qw Rv L)
    (fun t ↦ vecCov P (filterEstError A C L x xhat₀ y t))
    (vecCov_filterEstError_succ A C L hx hy hLTI)

/-- Steady-state convergence of innovation covariance $\lim_{t \to \infty}
\mathrm{Cov}(\delta_{t+1}) = \Sigma_\delta(L)$ for $L \in \mathcal{S}$ (`\eqref{eq:pminus}`). -/
theorem tendsto_vecCov_filterInnovation [Nonempty n] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) :
    Tendsto (fun t ↦ vecCov P (filterInnovation A C L xhat₀ y t)) atTop
      (𝓝 (innovCov A C Qw Rv L)) := by
  have heq : (fun t ↦ vecCov P (filterInnovation A C L xhat₀ y t)) =
      fun t ↦ (C * A) * vecCov P (filterEstError A C L x xhat₀ y t) * (C * A)ᵀ +
        C * Qw * Cᵀ + Rv :=
    funext (vecCov_filterInnovation A C L hx hy hLTI)
  rw [heq]
  have htarget : innovCov A C Qw Rv L =
      (C * A) * steadyStateErrorCov A C Qw Rv L * (C * A)ᵀ + C * Qw * Cᵀ + Rv := by
    simp only [innovCov_def, aPrioriErrorCov_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htarget]
  have hcont : Continuous fun Z : Matrix n n ℝ ↦ (C * A) * Z * (C * A)ᵀ + C * Qw * Cᵀ + Rv := by
    fun_prop
  exact hcont.continuousAt.tendsto.comp (tendsto_vecCov_filterEstError hL hx hy hLTI)

/-- Steady-state convergence of the error–innovation cross-covariance
$\lim_{t \to \infty} \mathrm{Cov}(e_{t+1}, \delta_{t+1}) = K(L)$ for $L \in \mathcal{S}$. -/
theorem tendsto_vecCrossCov_filter [Nonempty n] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    {x : ℕ → Ω → n → ℝ} {xhat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    {w : ℕ → Ω → n → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (hLTI : IsLTINoiseRealization Qw Rv P (fun ω ↦ x 0 ω - xhat₀ ω) w v) :
    Tendsto
      (fun t ↦ vecCrossCov P (filterEstError A C L x xhat₀ y (t + 1))
        (filterInnovation A C L xhat₀ y t))
      atTop (𝓝 (crossCov A C Qw Rv L)) := by
  have heq : (fun t ↦ vecCrossCov P (filterEstError A C L x xhat₀ y (t + 1))
        (filterInnovation A C L xhat₀ y t)) =
      fun t ↦ closedLoopF A C L * vecCov P (filterEstError A C L x xhat₀ y t) * Aᵀ * Cᵀ +
        (1 - L * C) * Qw * Cᵀ - L * Rv :=
    funext (vecCrossCov_filter_succ A C L hx hy hLTI)
  rw [heq, crossCov_def]
  have hcont : Continuous fun Z : Matrix n n ℝ ↦
      closedLoopF A C L * Z * Aᵀ * Cᵀ + (1 - L * C) * Qw * Cᵀ - L * Rv := by
    fun_prop
  exact hcont.continuousAt.tendsto.comp (tendsto_vecCov_filterEstError hL hx hy hLTI)

end StochasticMoments

end Papers.arxiv_2507_14354
