module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14012.Defs

/-!
# Online Rating Recurrences: KF, vSKF, sSKF, fSKF, and Stochastic Gradient

This module defines the five online skill-rating recurrences and trajectories derived in
Sections III-B (``) and III-C (``) of Szczecinski and Tihon
(`arXiv:2104.14012v1`) on `EuclideanSpace ℝ ι` and `Matrix ι ι ℝ`:

1. **Full-matrix Kalman Filter (`KF`)**: predicted covariance `kfPredCov`, game predictive variance
   `kfPredVar`, mean update `kfMeanUpdate`, rank-one covariance update `kfCovUpdate`, one-shot step
   `kfStep` (plus curvature-reevaluated variant `kfStepReeval`), and recursive sequences
   `kfSeqFrom`, `kfMean`, and `kfCov`.
2. **Vector-covariance Simplified Kalman Filter (`vSKF`)**: diagonal predicted variance
   `vskfPredVarVec`, active-roster variance sum `vskfActiveVarSum`, elementwise mean and variance
   updates `vskfMeanUpdate` and `vskfVarUpdate`, and recursive sequences `vskfSeqFrom`, `vskfMean`,
   and `vskfVar`.
3. **Scalar-covariance, fixed-variance, and Stochastic Gradient filters (`sSKF`, `fSKF`, `SG`)**:
   scalar-variance mean/variance updates `sskfMeanUpdate` and `sskfVarUpdate`, recursive sequences
   `sskfSeqFrom`, `sskfMean`, `sskfVar`, fixed-variance `fskfStep` / `fskfMean`, and Stochastic
   Gradient `sgStep`, `sgStepGain`, and `sgMean`.

## Main declarations

* `Papers.arxiv_2104_14012.kfPredCov`, `Papers.arxiv_2104_14012.kfPredVar`,
  `Papers.arxiv_2104_14012.kfMeanUpdate`, `Papers.arxiv_2104_14012.kfCovUpdate`,
  `Papers.arxiv_2104_14012.kfStep`, `Papers.arxiv_2104_14012.kfStepReeval`,
  `Papers.arxiv_2104_14012.kfSeqFrom`, `Papers.arxiv_2104_14012.kfMean`,
  `Papers.arxiv_2104_14012.kfCov`: full-matrix Kalman Filter rating recurrences.
* `Papers.arxiv_2104_14012.vskfPredVarVec`, `Papers.arxiv_2104_14012.vskfActiveVarSum`,
  `Papers.arxiv_2104_14012.vskfMeanUpdate`, `Papers.arxiv_2104_14012.vskfVarUpdate`,
  `Papers.arxiv_2104_14012.vskfStep`, `Papers.arxiv_2104_14012.vskfSeqFrom`,
  `Papers.arxiv_2104_14012.vskfMean`, `Papers.arxiv_2104_14012.vskfVar`: vector-covariance
  Simplified Kalman Filter recurrences.
* `Papers.arxiv_2104_14012.sskfMeanUpdate`, `Papers.arxiv_2104_14012.sskfVarUpdate`,
  `Papers.arxiv_2104_14012.sskfStep`, `Papers.arxiv_2104_14012.sskfSeqFrom`,
  `Papers.arxiv_2104_14012.sskfMean`, `Papers.arxiv_2104_14012.sskfVar`: scalar-covariance
  Simplified Kalman Filter recurrences.
* `Papers.arxiv_2104_14012.fskfStep`, `Papers.arxiv_2104_14012.fskfSeqFrom`,
  `Papers.arxiv_2104_14012.fskfMean`, `Papers.arxiv_2104_14012.sgStep`,
  `Papers.arxiv_2104_14012.sgStepGain`, `Papers.arxiv_2104_14012.sgSeqFrom`,
  `Papers.arxiv_2104_14012.sgMean`: fixed-variance `fSKF` and Stochastic Gradient `SG`
  recurrences.

## Source correspondence

* ``, ``, ``, ``,
  `` in `main.arxiv.tex` (`arXiv:2104.14012v1`).
* ``, ``, ``,
  ``, ``, ``,
  ``, ``, `` in
  `main.arxiv.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_14012

open Matrix Real BigOperators
open scoped InnerProductSpace

section Algorithms

variable {ι Y : Type*}

/-- Predicted covariance matrix `V̄_t = β_t² V_{t-1} + ε_t I` in the Kalman Filter rating. -/
def kfPredCov [DecidableEq ι] (β_t ε_t : ℝ) (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  β_t ^ 2 • V + ε_t • 1

lemma kfPredCov_def [DecidableEq ι] (β_t ε_t : ℝ) (V : Matrix ι ι ℝ) :
    kfPredCov β_t ε_t V = β_t ^ 2 • V + ε_t • 1 := by rfl

@[simp]
lemma kfPredCov_apply [DecidableEq ι] (β_t ε_t : ℝ) (V : Matrix ι ι ℝ) (i j : ι) :
    kfPredCov β_t ε_t V i j = β_t ^ 2 * V i j + ε_t * (1 : Matrix ι ι ℝ) i j := by rfl

/-- Scalar predictive variance `ω_t = x_tᵀ V̄_t x_t` of the game's skill difference. -/
def kfPredVar [Fintype ι] (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  x.ofLp ⬝ᵥ (Vbar *ᵥ x.ofLp)

lemma kfPredVar_def [Fintype ι] (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfPredVar Vbar x = x.ofLp ⬝ᵥ (Vbar *ᵥ x.ofLp) := by rfl

@[simp]
lemma kfPredVar_apply [Fintype ι] (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfPredVar Vbar x = x.ofLp ⬝ᵥ (Vbar *ᵥ x.ofLp) := by rfl

lemma kfPredVar_eq_inner [Fintype ι] [DecidableEq ι]
    (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfPredVar Vbar x = ⟪x, Vbar.toEuclideanLin x⟫_ℝ := by
  rw [kfPredVar_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Mean update `μ_t = β_t μ_{t-1} + V̄_t x_t (s g_t / (s² + h_t ω_t))` of the Kalman Filter
rating. -/
noncomputable def kfMeanUpdate [Fintype ι] (s β_t g_t h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  β_t • μ + (s * g_t / (s ^ 2 + h_t * kfPredVar Vbar x)) • WithLp.toLp 2 (Vbar *ᵥ x.ofLp)

lemma kfMeanUpdate_def [Fintype ι] (s β_t g_t h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x μ : EuclideanSpace ℝ ι) :
    kfMeanUpdate s β_t g_t h_t Vbar x μ =
      β_t • μ + (s * g_t / (s ^ 2 + h_t * kfPredVar Vbar x)) •
        WithLp.toLp 2 (Vbar *ᵥ x.ofLp) := by rfl

@[simp]
lemma kfMeanUpdate_apply [Fintype ι] (s β_t g_t h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x μ : EuclideanSpace ℝ ι) (m : ι) :
    (kfMeanUpdate s β_t g_t h_t Vbar x μ).ofLp m =
      β_t * μ.ofLp m + (s * g_t / (s ^ 2 + h_t * kfPredVar Vbar x)) * (Vbar *ᵥ x.ofLp) m := by
  rfl

/-- Covariance update `V_t = V̄_t - V̄_t x_t x_tᵀ V̄_t (h_t / (s² + h_t ω_t))` of the Kalman
Filter rating. -/
noncomputable def kfCovUpdate [Fintype ι] (s h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Vbar - (h_t / (s ^ 2 + h_t * kfPredVar Vbar x)) •
    (Vbar * Matrix.vecMulVec x.ofLp x.ofLp * Vbar)

lemma kfCovUpdate_def [Fintype ι] (s h_t : ℝ)
    (Vbar : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kfCovUpdate s h_t Vbar x =
      Vbar - (h_t / (s ^ 2 + h_t * kfPredVar Vbar x)) •
        (Vbar * Matrix.vecMulVec x.ofLp x.ofLp * Vbar) := by rfl

/-- One-step Kalman Filter rating update evaluating `g_t` and `h_t` at the predicted point
`θ_o = β_t μ_{t-1}`. -/
noncomputable def kfStep [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let Vbar := kfPredCov β_t ε_t state.2
  let z_pred := β_t * skillDiff x state.1 / s
  let g_t := g z_pred y
  let h_t := h z_pred y
  (kfMeanUpdate s β_t g_t h_t Vbar x state.1, kfCovUpdate s h_t Vbar x)

lemma kfStep_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    kfStep g h s β_t ε_t x y state =
      let Vbar := kfPredCov β_t ε_t state.2
      let z_pred := β_t * skillDiff x state.1 / s
      (kfMeanUpdate s β_t (g z_pred y) (h z_pred y) Vbar x state.1,
       kfCovUpdate s (h z_pred y) Vbar x) := by rfl

/-- Two-stage Kalman Filter variant re-evaluating `h_t` at `β_t x_tᵀ μ_t / s` before updating the
covariance matrix. -/
noncomputable def kfStepReeval [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let Vbar := kfPredCov β_t ε_t state.2
  let z_pred := β_t * skillDiff x state.1 / s
  let μ_new := kfMeanUpdate s β_t (g z_pred y) (h z_pred y) Vbar x state.1
  let h_new := h (β_t * skillDiff x μ_new / s) y
  (μ_new, kfCovUpdate s h_new Vbar x)

lemma kfStepReeval_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    kfStepReeval g h s β_t ε_t x y state =
      let Vbar := kfPredCov β_t ε_t state.2
      let z_pred := β_t * skillDiff x state.1 / s
      let μ_new := kfMeanUpdate s β_t (g z_pred y) (h z_pred y) Vbar x state.1
      (μ_new, kfCovUpdate s (h (β_t * skillDiff x μ_new / s) y) Vbar x) := by rfl

/-- Recursive Kalman Filter trajectory starting from arbitrary `(μ₀, v₀ • 1)`. -/
noncomputable def kfSeqFrom [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ
  | 0 => (μ₀, v₀ • 1)
  | t + 1 => kfStep g h s (β t) (ε t) (x t) (y t) (kfSeqFrom g h x y β s v₀ ε μ₀ t)

@[simp]
lemma kfSeqFrom_zero [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) :
    kfSeqFrom g h x y β s v₀ ε μ₀ 0 = (μ₀, v₀ • 1) := by rfl

@[simp]
lemma kfSeqFrom_succ [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    kfSeqFrom g h x y β s v₀ ε μ₀ (t + 1) =
      kfStep g h s (β t) (ε t) (x t) (y t) (kfSeqFrom g h x y β s v₀ ε μ₀ t) := by rfl

/-- Kalman Filter mean sequence `μ_t(s, v₀, ε)` initialized at `μ₀ = 0, V₀ = v₀ I` with
time-increment drift `driftVarStep ε τ`. -/
noncomputable def kfMean [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  (kfSeqFrom g h x y β s v₀ (driftVarStep ε τ) 0 t).1

lemma kfMean_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) :
    kfMean g h x y β τ s v₀ ε t =
      (kfSeqFrom g h x y β s v₀ (driftVarStep ε τ) 0 t).1 := by rfl

/-- Kalman Filter covariance sequence `V_t(s, v₀, ε)` initialized at `μ₀ = 0, V₀ = v₀ I` with
time-increment drift `driftVarStep ε τ`. -/
noncomputable def kfCov [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  (kfSeqFrom g h x y β s v₀ (driftVarStep ε τ) 0 t).2

lemma kfCov_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) :
    kfCov g h x y β τ s v₀ ε t =
      (kfSeqFrom g h x y β s v₀ (driftVarStep ε τ) 0 t).2 := by rfl

/-- Predicted variance vector `v̄_t = β_t² v_{t-1} + ε_t 1` in the vector-covariance Simplified
Kalman Filter (`vSKF`). -/
def vskfPredVarVec (β_t ε_t : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun m ↦ β_t ^ 2 * v m + ε_t

lemma vskfPredVarVec_def (β_t ε_t : ℝ) (v : ι → ℝ) :
    vskfPredVarVec β_t ε_t v = fun m ↦ β_t ^ 2 * v m + ε_t := by rfl

@[simp]
lemma vskfPredVarVec_apply (β_t ε_t : ℝ) (v : ι → ℝ) (m : ι) :
    vskfPredVarVec β_t ε_t v m = β_t ^ 2 * v m + ε_t := by rfl

/-- Sum of predicted variances `ω_t = ∑_{m ∈ I_t ∪ J_t} v̄_{t,m}` over participating players in
`vSKF`. -/
def vskfActiveVarSum [DecidableEq ι] (I J : Finset ι) (vbar : ι → ℝ) : ℝ :=
  ∑ m ∈ I ∪ J, vbar m

lemma vskfActiveVarSum_def [DecidableEq ι] (I J : Finset ι) (vbar : ι → ℝ) :
    vskfActiveVarSum I J vbar = ∑ m ∈ I ∪ J, vbar m := by rfl

/-- Elementwise mean update `μ_t = β_t μ_{t-1} + (v̄_t ⊙ x_t) (s g_t / (s² + h_t ω_t))` of
`vSKF`. -/
noncomputable def vskfMeanUpdate (s β_t g_t h_t ω_t : ℝ) (vbar : ι → ℝ)
    (x μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun m ↦
    β_t * μ.ofLp m + vbar m * x.ofLp m * (s * g_t / (s ^ 2 + h_t * ω_t))

lemma vskfMeanUpdate_def (s β_t g_t h_t ω_t : ℝ) (vbar : ι → ℝ)
    (x μ : EuclideanSpace ℝ ι) :
    vskfMeanUpdate s β_t g_t h_t ω_t vbar x μ =
      WithLp.toLp 2 fun m ↦
        β_t * μ.ofLp m + vbar m * x.ofLp m * (s * g_t / (s ^ 2 + h_t * ω_t)) := by rfl

@[simp]
lemma vskfMeanUpdate_apply (s β_t g_t h_t ω_t : ℝ) (vbar : ι → ℝ)
    (x μ : EuclideanSpace ℝ ι) (m : ι) :
    (vskfMeanUpdate s β_t g_t h_t ω_t vbar x μ).ofLp m =
      β_t * μ.ofLp m + vbar m * x.ofLp m * (s * g_t / (s ^ 2 + h_t * ω_t)) := by rfl

/-- Elementwise variance update `v_t = v̄_t ⊙ (1 - (v̄_t ⊙ |x_t|) (h_t / (s² + h_t ω_t)))` of
`vSKF`. -/
noncomputable def vskfVarUpdate (s h_t ω_t : ℝ) (vbar : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ι → ℝ :=
  fun m ↦ vbar m * (1 - vbar m * |x.ofLp m| * (h_t / (s ^ 2 + h_t * ω_t)))

lemma vskfVarUpdate_def (s h_t ω_t : ℝ) (vbar : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    vskfVarUpdate s h_t ω_t vbar x =
      fun m ↦ vbar m * (1 - vbar m * |x.ofLp m| * (h_t / (s ^ 2 + h_t * ω_t))) := by rfl

@[simp]
lemma vskfVarUpdate_apply (s h_t ω_t : ℝ) (vbar : ι → ℝ) (x : EuclideanSpace ℝ ι) (m : ι) :
    vskfVarUpdate s h_t ω_t vbar x m =
      vbar m * (1 - vbar m * |x.ofLp m| * (h_t / (s ^ 2 + h_t * ω_t))) := by rfl

/-- One-step `vSKF` rating update on rosters `(I_t, J_t)`. -/
noncomputable def vskfStep [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (I J : Finset ι) (y : Y)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) :
    EuclideanSpace ℝ ι × (ι → ℝ) :=
  let x := scheduleVec I J
  let vbar := vskfPredVarVec β_t ε_t state.2
  let ω_t := vskfActiveVarSum I J vbar
  let z_pred := β_t * skillDiff x state.1 / s
  let g_t := g z_pred y
  let h_t := h z_pred y
  (vskfMeanUpdate s β_t g_t h_t ω_t vbar x state.1, vskfVarUpdate s h_t ω_t vbar x)

lemma vskfStep_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (I J : Finset ι) (y : Y)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) :
    vskfStep g h s β_t ε_t I J y state =
      let x := scheduleVec I J
      let vbar := vskfPredVarVec β_t ε_t state.2
      let ω_t := vskfActiveVarSum I J vbar
      let z_pred := β_t * skillDiff x state.1 / s
      (vskfMeanUpdate s β_t (g z_pred y) (h z_pred y) ω_t vbar x state.1,
       vskfVarUpdate s (h z_pred y) ω_t vbar x) := by rfl

/-- Recursive `vSKF` trajectory starting from `(μ₀, fun _ ↦ v₀)`. -/
noncomputable def vskfSeqFrom [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × (ι → ℝ)
  | 0 => (μ₀, fun _ ↦ v₀)
  | t + 1 => vskfStep g h s (β t) (ε t) (I t) (J t) (y t)
      (vskfSeqFrom g h I J y β s v₀ ε μ₀ t)

@[simp]
lemma vskfSeqFrom_zero [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) :
    vskfSeqFrom g h I J y β s v₀ ε μ₀ 0 = (μ₀, fun _ ↦ v₀) := by rfl

@[simp]
lemma vskfSeqFrom_succ [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β : ℕ → ℝ) (s v₀ : ℝ) (ε : ℕ → ℝ)
    (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    vskfSeqFrom g h I J y β s v₀ ε μ₀ (t + 1) =
      vskfStep g h s (β t) (ε t) (I t) (J t) (y t)
        (vskfSeqFrom g h I J y β s v₀ ε μ₀ t) := by rfl

/-- `vSKF` mean sequence `μ_t(s, v₀, ε)` initialized at `μ₀ = 0, v₀ 1`. -/
noncomputable def vskfMean [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  (vskfSeqFrom g h I J y β s v₀ (driftVarStep ε τ) 0 t).1

lemma vskfMean_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) :
    vskfMean g h I J y β τ s v₀ ε t =
      (vskfSeqFrom g h I J y β s v₀ (driftVarStep ε τ) 0 t).1 := by rfl

/-- `vSKF` variance sequence `v_t(s, v₀, ε)` initialized at `μ₀ = 0, v₀ 1`. -/
noncomputable def vskfVar [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) : ι → ℝ :=
  (vskfSeqFrom g h I J y β s v₀ (driftVarStep ε τ) 0 t).2

lemma vskfVar_def [Fintype ι] [DecidableEq ι] (g h : ℝ → Y → ℝ)
    (I J : ℕ → Finset ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (s v₀ ε : ℝ) (t : ℕ) :
    vskfVar g h I J y β τ s v₀ ε t =
      (vskfSeqFrom g h I J y β s v₀ (driftVarStep ε τ) 0 t).2 := by rfl

/-- Mean update `μ_t = β_t μ_{t-1} + v̄_t x_t (s g_t / (s² + h_t (2 F v̄_t)))` shared by `sSKF`
and `fSKF`. -/
noncomputable def sskfMeanUpdate (s β_t g_t h_t vbar : ℝ) (F : ℕ)
    (x μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  β_t • μ + (vbar * (s * g_t / (s ^ 2 + h_t * (2 * (F : ℝ) * vbar)))) • x

lemma sskfMeanUpdate_def (s β_t g_t h_t vbar : ℝ) (F : ℕ)
    (x μ : EuclideanSpace ℝ ι) :
    sskfMeanUpdate s β_t g_t h_t vbar F x μ =
      β_t • μ + (vbar * (s * g_t / (s ^ 2 + h_t * (2 * (F : ℝ) * vbar)))) • x := by rfl

/-- Scalar variance update `v_t = v̄_t (1 - (ω_t / M) (h_t / (s² + h_t ω_t)))` with
`ω_t = 2 F v̄_t` in `sSKF`. -/
noncomputable def sskfVarUpdate (s h_t vbar : ℝ) (F M : ℕ) : ℝ :=
  let ω_t := 2 * (F : ℝ) * vbar
  vbar * (1 - (ω_t / (M : ℝ)) * (h_t / (s ^ 2 + h_t * ω_t)))

lemma sskfVarUpdate_def (s h_t vbar : ℝ) (F M : ℕ) :
    sskfVarUpdate s h_t vbar F M =
      vbar * (1 - (2 * (F : ℝ) * vbar / (M : ℝ)) *
        (h_t / (s ^ 2 + h_t * (2 * (F : ℝ) * vbar)))) := by rfl

/-- One-step scalar-covariance `sSKF` update with team size `F` on `Fintype.card ι` players. -/
noncomputable def sskfStep [Fintype ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × ℝ) :
    EuclideanSpace ℝ ι × ℝ :=
  let vbar := β_t ^ 2 * state.2 + ε_t
  let z_pred := β_t * skillDiff x state.1 / s
  let g_t := g z_pred y
  let h_t := h z_pred y
  (sskfMeanUpdate s β_t g_t h_t vbar F x state.1,
   sskfVarUpdate s h_t vbar F (Fintype.card ι))

lemma sskfStep_def [Fintype ι] (g h : ℝ → Y → ℝ)
    (s β_t ε_t : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (state : EuclideanSpace ℝ ι × ℝ) :
    sskfStep g h s β_t ε_t F x y state =
      let vbar := β_t ^ 2 * state.2 + ε_t
      let z_pred := β_t * skillDiff x state.1 / s
      (sskfMeanUpdate s β_t (g z_pred y) (h z_pred y) vbar F x state.1,
       sskfVarUpdate s (h z_pred y) vbar F (Fintype.card ι)) := by rfl

/-- Recursive `sSKF` trajectory starting from `(μ₀, v₀)`. -/
noncomputable def sskfSeqFrom [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s v₀ : ℝ) (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × ℝ
  | 0 => (μ₀, v₀)
  | t + 1 => sskfStep g h s (β t) (ε t) F (x t) (y t)
      (sskfSeqFrom g h x y β F s v₀ ε μ₀ t)

@[simp]
lemma sskfSeqFrom_zero [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s v₀ : ℝ) (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) :
    sskfSeqFrom g h x y β F s v₀ ε μ₀ 0 = (μ₀, v₀) := by rfl

@[simp]
lemma sskfSeqFrom_succ [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s v₀ : ℝ) (ε : ℕ → ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    sskfSeqFrom g h x y β F s v₀ ε μ₀ (t + 1) =
      sskfStep g h s (β t) (ε t) F (x t) (y t)
        (sskfSeqFrom g h x y β F s v₀ ε μ₀ t) := by rfl

/-- `sSKF` mean sequence `μ_t(s, v₀, ε)` initialized at `(0, v₀)`. -/
noncomputable def sskfMean [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ)
    (s v₀ ε : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  (sskfSeqFrom g h x y β F s v₀ (driftVarStep ε τ) 0 t).1

lemma sskfMean_def [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ)
    (s v₀ ε : ℝ) (t : ℕ) :
    sskfMean g h x y β τ F s v₀ ε t =
      (sskfSeqFrom g h x y β F s v₀ (driftVarStep ε τ) 0 t).1 := by rfl

/-- `sSKF` scalar variance sequence `v_t(s, v₀, ε)` initialized at `(0, v₀)`. -/
noncomputable def sskfVar [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ)
    (s v₀ ε : ℝ) (t : ℕ) : ℝ :=
  (sskfSeqFrom g h x y β F s v₀ (driftVarStep ε τ) 0 t).2

lemma sskfVar_def [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ) (F : ℕ)
    (s v₀ ε : ℝ) (t : ℕ) :
    sskfVar g h x y β τ F s v₀ ε t =
      (sskfSeqFrom g h x y β F s v₀ (driftVarStep ε τ) 0 t).2 := by rfl

/-- One-step fixed-variance `fSKF` mean update. -/
noncomputable def fskfStep [Fintype ι] (g h : ℝ → Y → ℝ)
    (s β_t vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let z_pred := β_t * skillDiff x μ / s
  sskfMeanUpdate s β_t (g z_pred y) (h z_pred y) vbar F x μ

lemma fskfStep_def [Fintype ι] (g h : ℝ → Y → ℝ)
    (s β_t vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) :
    fskfStep g h s β_t vbar F x y μ =
      let z_pred := β_t * skillDiff x μ / s
      sskfMeanUpdate s β_t (g z_pred y) (h z_pred y) vbar F x μ := by rfl

/-- Recursive `fSKF` trajectory starting from `μ₀`. -/
noncomputable def fskfSeqFrom [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => μ₀
  | t + 1 => fskfStep g h s (β t) vbar F (x t) (y t)
      (fskfSeqFrom g h x y β F s vbar μ₀ t)

@[simp]
lemma fskfSeqFrom_zero [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) :
    fskfSeqFrom g h x y β F s vbar μ₀ 0 = μ₀ := by rfl

@[simp]
lemma fskfSeqFrom_succ [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    fskfSeqFrom g h x y β F s vbar μ₀ (t + 1) =
      fskfStep g h s (β t) vbar F (x t) (y t)
        (fskfSeqFrom g h x y β F s vbar μ₀ t) := by rfl

/-- `fSKF` mean sequence `μ_t(s, v̄)` initialized at `μ₀ = 0`. -/
noncomputable def fskfMean [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s vbar : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  fskfSeqFrom g h x y β F s vbar 0 t

lemma fskfMean_def [Fintype ι] (g h : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ) (F : ℕ)
    (s vbar : ℝ) (t : ℕ) :
    fskfMean g h x y β F s vbar t = fskfSeqFrom g h x y β F s vbar 0 t := by rfl

/-- One-step Stochastic Gradient (`SG`) rating update `μ_t = μ_{t-1} + (v̄ / s) x_t g_t`, with
`g_t = g(β_t x_tᵀ μ_{t-1} / s; y_t)`. -/
noncomputable def sgStep [Fintype ι] (g : ℝ → Y → ℝ)
    (s β_t vbar : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ + ((vbar / s) * g (β_t * skillDiff x μ / s) y) • x

lemma sgStep_def [Fintype ι] (g : ℝ → Y → ℝ)
    (s β_t vbar : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) :
    sgStep g s β_t vbar x y μ =
      μ + ((vbar / s) * g (β_t * skillDiff x μ / s) y) • x := by rfl

/-- Scale-normalized Stochastic Gradient update `μ_t = μ_{t-1} + K s x_t g_t`, obtained from
`sgStep` via `v̄ = K s²`. -/
noncomputable def sgStepGain [Fintype ι] (g : ℝ → Y → ℝ)
    (s β_t K : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ + (K * s * g (β_t * skillDiff x μ / s) y) • x

lemma sgStepGain_def [Fintype ι] (g : ℝ → Y → ℝ)
    (s β_t K : ℝ) (x : EuclideanSpace ℝ ι) (y : Y)
    (μ : EuclideanSpace ℝ ι) :
    sgStepGain g s β_t K x y μ =
      μ + (K * s * g (β_t * skillDiff x μ / s) y) • x := by rfl

/-- Recursive `SG` trajectory starting from `μ₀`. -/
noncomputable def sgSeqFrom [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => μ₀
  | t + 1 => sgStep g s (β t) vbar (x t) (y t)
      (sgSeqFrom g x y β s vbar μ₀ t)

@[simp]
lemma sgSeqFrom_zero [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) :
    sgSeqFrom g x y β s vbar μ₀ 0 = μ₀ := by rfl

@[simp]
lemma sgSeqFrom_succ [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ)
    (s vbar : ℝ) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    sgSeqFrom g x y β s vbar μ₀ (t + 1) =
      sgStep g s (β t) vbar (x t) (y t) (sgSeqFrom g x y β s vbar μ₀ t) := by rfl

/-- `SG` mean sequence `μ_t(s, v̄)` initialized at `μ₀ = 0`. -/
noncomputable def sgMean [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ)
    (s vbar : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  sgSeqFrom g x y β s vbar 0 t

lemma sgMean_def [Fintype ι] (g : ℝ → Y → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β : ℕ → ℝ)
    (s vbar : ℝ) (t : ℕ) :
    sgMean g x y β s vbar t = sgSeqFrom g x y β s vbar 0 t := by rfl

end Algorithms

end Papers.arxiv_2104_14012
