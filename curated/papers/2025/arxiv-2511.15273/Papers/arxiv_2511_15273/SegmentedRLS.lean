module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "RLS Framework with
   Segmentation of the Forgetting Profile and Low Rank Updates", arXiv:2511.15273,
   https://arxiv.org/abs/2511.15273, DOI: https://doi.org/10.5120/ijca2025925940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2511_15273.HarmonicExcitation
public import «Papers».arxiv_2511_15273.MovingWindowWoodbury
public import «Papers».arxiv_2511_15273.SegmentedProfile

import Mathlib.Tactic.NormNum

/-!
# Recursive Least Squares with Low-Rank Updates for Segmented Forgetting Profiles

Formalization of the recursive least squares algorithm with rank-$(p + 3)$ updates for
three-segment forgetting profiles from Section `\label{reclr}` of *RLS Framework with Segmentation
of the Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`).

At each step $k \ge w + 1$, the capacitance matrix
$$S_k = \lambda D + Q_k^{\mathsf{T}} \Gamma_{k-1} Q_k,$$
inverse information gain recursion
$$\Gamma_k = \frac{1}{\lambda} \bigl[\Gamma_{k-1} - \Gamma_{k-1} Q_k S_k^{-1} Q_k^{\mathsf{T}}
\Gamma_{k-1}\bigr], \qquad \Gamma_w = A_w^{-1},$$
parameter recursion
$$\theta_k = \theta_{k-1} - \Gamma_{k-1} Q_k S_k^{-1} \bigl[Q_k^{\mathsf{T}} \theta_{k-1} -
\tilde{y}_k\bigr],$$
and predicted signal $\hat{y}_k = \varphi_k^{\mathsf{T}} \theta_k$ are shown to track the exact
sliding-window information inverse $A_k^{-1}$ and satisfy the exact normal-equation residual
contraction $A_k \theta_k - b_k = \lambda (A_{k-1} \theta_{k-1} - b_{k-1})$, hence matching the
exact weighted least squares minimizer when initialized at $\theta_w = A_w^{-1} b_w$. Coupled with
multi-harmonic excitation, this guarantees global positive definiteness and exact recursive tracking
for all $k \ge w$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `rlsCapMatrix`: capacitance matrix $S_k = \lambda D + Q_k^{\mathsf{T}} \Gamma_{k-1} Q_k$.
* `rlsGainStep`, `rlsEstimateStep`, `rlsPred`: single-step gain update, parameter estimate
  update, and model prediction $\hat{y}_k = \varphi_k^{\mathsf{T}} \theta_k$.
* `rlsGainSeq`, `rlsEstimateSeq`, `rlsGain`, `rlsEstimate`: offset-indexed and window-indexed
  RLS gain and parameter sequences initialized at $\Gamma_w$ and $\theta_w$.
* `isUnit_rlsCapMatrix_iff_isUnit_batchInfo`, `rlsGainStep_eq_inv_batchInfo`,
  `batchInfo_mulVec_rlsEstimateStep_sub_batchRhs`, `rlsEstimateStep_eq`: single-step Woodbury
  invertibility equivalence, exact precision-inverse tracking, and normal-equation residual
  contraction.
* `rls_induction_spec`, `rls_exact_wls_induction`: multi-step gain inverse and parameter
  optimality induction theorems for all $k \ge w$.
* `batchInfo_eq_of_eq_on_window`, `batchRhs_eq_of_eq_on_window`,
  `rlsEstimate_eq_of_eq_on_window`: finite-window hard memory cutoff and past-outlier
  elimination theorems (Section `\label{win}`, Items 1, 2, 5).
* `expWindowInfo_eq_rankTwo_update`, `expWindowInfo_inv_eq_rankTwo_sub`: rank-two ($d = r = 1$)
  Woodbury update and inverse bridge for pure exponential forgetting `expWindowInfo`
  (Fig. `\label{figcimer1}`).
* `batchInfo_harmonic_posDef`, `rls_harmonic_global_spec`,
  `rls_harmonic_global_spec_of_drop_lt`: global positive definiteness and recursive WLS optimality
  for multi-harmonic regressors over windows of length $w \ge \max(p + 2, 2h + 3)$.
* `rls_harmonic_benchmark_witness`, `rlsCapMatrix_singular_at_drop_boundary`,
  `rlsCapMatrix_singular_at_drop_boundary_posDef`: benchmark `Fin 5` two-harmonic RLS
  verification and boundary-singularity sharpness counterexamples when $\lambda^m = \beta^p$.

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`):
* Section `\label{win}`, Items 1, 2, 5:
  `Papers.«arxiv-2511.15273».batchInfo_eq_of_eq_on_window`,
  `Papers.«arxiv-2511.15273».batchRhs_eq_of_eq_on_window`,
  `Papers.«arxiv-2511.15273».rlsEstimate_eq_of_eq_on_window`.
* Section `\label{fp}`, Fig. `\label{figcimer1}`:
  `Papers.«arxiv-2511.15273».expWindowInfo_eq_rankTwo_update`,
  `Papers.«arxiv-2511.15273».expWindowInfo_inv_eq_rankTwo_sub`.
* Section `\label{reclr}`, Eq. `\label{yhat}`: `Papers.«arxiv-2511.15273».rlsPred`.
* Section `\label{reclr}`, Eq. `\label{gk}`: `Papers.«arxiv-2511.15273».rlsCapMatrix`,
  `Papers.«arxiv-2511.15273».rlsGainStep`, `Papers.«arxiv-2511.15273».rlsGain`,
  `Papers.«arxiv-2511.15273».rlsGainStep_eq_inv_batchInfo`,
  `Papers.«arxiv-2511.15273».rls_induction_spec`.
* Section `\label{reclr}`, Eq. `\label{tk}`: `Papers.«arxiv-2511.15273».rlsEstimateStep`,
  `Papers.«arxiv-2511.15273».rlsEstimate`, `Papers.«arxiv-2511.15273».rlsEstimateStep_eq`,
  `Papers.«arxiv-2511.15273».rls_exact_wls_induction`.
* Full-rank multi-harmonic global recursion:
  `Papers.«arxiv-2511.15273».batchInfo_harmonic_posDef`,
  `Papers.«arxiv-2511.15273».rls_harmonic_global_spec`,
  `Papers.«arxiv-2511.15273».rls_harmonic_global_spec_of_drop_lt`.

## Formalization notes

When $\lambda^m = \beta^p$ (which is permitted by the strict drop inequality
$\lambda^{m+1} < \beta^p$ alone), the signature entry $d_{p+1} = \mathrm{sign}(\lambda^m - \beta^p)$
and the corresponding column of $Q_k$ vanish, making the capacitance matrix $S_k$ singular even
when every batch information matrix $A_s$ is positive definite (see
`rlsCapMatrix_singular_at_drop_boundary_posDef`). Strengthening the condition to
$\lambda^m < \beta^p$ (or assuming $\lambda^m \ne \beta^p$) rules out this boundary singularity
while implying $\lambda^{m+1} < \beta^p$ (`rls_harmonic_global_spec_of_drop_lt`). See
`Papers/arxiv-2511.15273/README.md` for details.
-/

public section

namespace Papers.arxiv_2511_15273

open scoped Matrix

/-! ### RLS Step Operators and Sequence Definitions -/

section StepDefs

variable {n : Type*} [Fintype n]

/-- RLS capacitance matrix $S_k = \lambda D + Q_k^{\mathsf{T}} \Gamma Q_k$ from Section
`\label{reclr}`. -/
noncomputable def rlsCapMatrix (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (Γ : Matrix n n ℝ) : Matrix (Fin (p + 3)) (Fin (p + 3)) ℝ :=
  lam • segSignature p m β lam +
    (augRegressor φ w p m β lam k)ᵀ * Γ * augRegressor φ w p m β lam k

lemma rlsCapMatrix_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (Γ : Matrix n n ℝ) :
    rlsCapMatrix φ w p m β lam k Γ =
      lam • segSignature p m β lam +
        (augRegressor φ w p m β lam k)ᵀ * Γ * augRegressor φ w p m β lam k := by
  unfold rlsCapMatrix; rfl

@[simp, grind =]
lemma rlsCapMatrix_apply (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (Γ : Matrix n n ℝ)
    (a b : Fin (p + 3)) :
    rlsCapMatrix φ w p m β lam k Γ a b =
      (lam • segSignature p m β lam +
        (augRegressor φ w p m β lam k)ᵀ * Γ * augRegressor φ w p m β lam k) a b := by
  unfold rlsCapMatrix; rfl

/-- Single-step RLS inverse-information gain update
$\frac{1}{\lambda} [\Gamma - \Gamma Q_k S_k^{-1} Q_k^{\mathsf{T}} \Gamma]$ from Eq. `\label{gk}`. -/
noncomputable def rlsGainStep (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (Γ : Matrix n n ℝ) : Matrix n n ℝ :=
  lam⁻¹ • (Γ - Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹ *
    (augRegressor φ w p m β lam k)ᵀ * Γ)

lemma rlsGainStep_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (Γ : Matrix n n ℝ) :
    rlsGainStep φ w p m β lam k Γ =
      lam⁻¹ • (Γ - Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹ *
        (augRegressor φ w p m β lam k)ᵀ * Γ) := by
  unfold rlsGainStep; rfl

@[simp, grind =]
lemma rlsGainStep_apply (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (Γ : Matrix n n ℝ)
    (i j : n) :
    rlsGainStep φ w p m β lam k Γ i j =
      (lam⁻¹ • (Γ - Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹ *
        (augRegressor φ w p m β lam k)ᵀ * Γ)) i j := by
  unfold rlsGainStep; rfl

/-- Single-step RLS parameter update
$\theta - \Gamma Q_k S_k^{-1} [Q_k^{\mathsf{T}} \theta - \tilde{y}_k]$ from Eq. `\label{tk}`. -/
noncomputable def rlsEstimateStep (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (Γ : Matrix n n ℝ) (θ : n → ℝ) : n → ℝ :=
  θ - (Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹) *ᵥ
    ((augRegressor φ w p m β lam k)ᵀ *ᵥ θ - augOutput y w p m β lam k)

lemma rlsEstimateStep_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (Γ : Matrix n n ℝ) (θ : n → ℝ) :
    rlsEstimateStep φ y w p m β lam k Γ θ =
      θ - (Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹) *ᵥ
        ((augRegressor φ w p m β lam k)ᵀ *ᵥ θ - augOutput y w p m β lam k) := by
  unfold rlsEstimateStep; rfl

@[simp, grind =]
lemma rlsEstimateStep_apply (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (Γ : Matrix n n ℝ) (θ : n → ℝ) (i : n) :
    rlsEstimateStep φ y w p m β lam k Γ θ i =
      (θ - (Γ * augRegressor φ w p m β lam k * (rlsCapMatrix φ w p m β lam k Γ)⁻¹) *ᵥ
        ((augRegressor φ w p m β lam k)ᵀ *ᵥ θ - augOutput y w p m β lam k)) i := by
  unfold rlsEstimateStep; rfl

/-- Offset-indexed RLS gain sequence initialized at `k₀` with $\Gamma_{k_0} = \Gamma_0$ and
updated at instants $k_0 + 1, k_0 + 2, \dots$. -/
noncomputable def rlsGainSeq (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ)
    (Γ₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Γ₀
  | t + 1 => rlsGainStep φ w p m β lam (k₀ + (t + 1 : ℕ)) (rlsGainSeq φ w p m β lam k₀ Γ₀ t)

lemma rlsGainSeq_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ) (Γ₀ : Matrix n n ℝ) :
    rlsGainSeq φ w p m β lam k₀ Γ₀ =
      Nat.rec Γ₀ fun t Γt ↦ rlsGainStep φ w p m β lam (k₀ + (t + 1 : ℕ)) Γt := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [rlsGainSeq, ih]

@[simp, grind =]
lemma rlsGainSeq_zero (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ) (Γ₀ : Matrix n n ℝ) :
    rlsGainSeq φ w p m β lam k₀ Γ₀ 0 = Γ₀ := by
  simp [rlsGainSeq]

@[simp, grind =]
lemma rlsGainSeq_succ (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ) (Γ₀ : Matrix n n ℝ)
    (t : ℕ) :
    rlsGainSeq φ w p m β lam k₀ Γ₀ (t + 1) =
      rlsGainStep φ w p m β lam (k₀ + (t + 1 : ℕ)) (rlsGainSeq φ w p m β lam k₀ Γ₀ t) := by
  simp [rlsGainSeq]

/-- Offset-indexed RLS parameter estimate sequence initialized at `k₀` with $(\Gamma_0, \theta_0)$
and updated at instants $k_0 + 1, k_0 + 2, \dots$. -/
noncomputable def rlsEstimateSeq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => θ₀
  | t + 1 =>
      rlsEstimateStep φ y w p m β lam (k₀ + (t + 1 : ℕ))
        (rlsGainSeq φ w p m β lam k₀ Γ₀ t)
        (rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ t)

lemma rlsEstimateSeq_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) :
    rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ = Nat.rec θ₀ fun t θt ↦
      rlsEstimateStep φ y w p m β lam (k₀ + (t + 1 : ℕ))
        (rlsGainSeq φ w p m β lam k₀ Γ₀ t) θt := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [rlsEstimateSeq, ih]

@[simp, grind =]
lemma rlsEstimateSeq_zero (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) :
    rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ 0 = θ₀ := by
  simp [rlsEstimateSeq]

@[simp, grind =]
lemma rlsEstimateSeq_succ (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k₀ : ℤ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (t : ℕ) :
    rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ (t + 1) =
      rlsEstimateStep φ y w p m β lam (k₀ + (t + 1 : ℕ))
        (rlsGainSeq φ w p m β lam k₀ Γ₀ t)
        (rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ t) := by
  simp [rlsEstimateSeq]

/-- Window-indexed RLS inverse-information gain $\Gamma_k$ initialized at $\Gamma_w = \Gamma_0$
and following Eq. `\label{gk}` for $k \ge w + 1$. -/
noncomputable def rlsGain (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (Γ₀ : Matrix n n ℝ)
    (k : ℕ) : Matrix n n ℝ :=
  rlsGainSeq φ w p m β lam (w : ℤ) Γ₀ (k - w)

lemma rlsGain_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (Γ₀ : Matrix n n ℝ) (k : ℕ) :
    rlsGain φ w p m β lam Γ₀ k = rlsGainSeq φ w p m β lam (w : ℤ) Γ₀ (k - w) := by
  unfold rlsGain; rfl

@[simp, grind =]
lemma rlsGain_at_window (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (Γ₀ : Matrix n n ℝ) :
    rlsGain φ w p m β lam Γ₀ w = Γ₀ := by
  simp [rlsGain_def]

lemma rlsGain_succ_of_le (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (Γ₀ : Matrix n n ℝ)
    {k : ℕ} (hk : w ≤ k) :
    rlsGain φ w p m β lam Γ₀ (k + 1) =
      rlsGainStep φ w p m β lam ((k + 1 : ℕ) : ℤ) (rlsGain φ w p m β lam Γ₀ k) := by
  rw [rlsGain_def, rlsGain_def, show k + 1 - w = (k - w) + 1 by omega, rlsGainSeq_succ]
  congr 2
  omega

/-- Window-indexed RLS parameter estimate $\theta_k$ initialized at $\theta_w = \theta_0$ and
following Eq. `\label{tk}` for $k \ge w + 1$. -/
noncomputable def rlsEstimate (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  rlsEstimateSeq φ y w p m β lam (w : ℤ) Γ₀ θ₀ (k - w)

lemma rlsEstimate_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (k : ℕ) :
    rlsEstimate φ y w p m β lam Γ₀ θ₀ k =
      rlsEstimateSeq φ y w p m β lam (w : ℤ) Γ₀ θ₀ (k - w) := by
  unfold rlsEstimate; rfl

@[simp, grind =]
lemma rlsEstimate_at_window (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) :
    rlsEstimate φ y w p m β lam Γ₀ θ₀ w = θ₀ := by
  simp [rlsEstimate_def]

lemma rlsEstimate_succ_of_le (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ)
    (Γ₀ : Matrix n n ℝ) (θ₀ : n → ℝ) {k : ℕ} (hk : w ≤ k) :
    rlsEstimate φ y w p m β lam Γ₀ θ₀ (k + 1) =
      rlsEstimateStep φ y w p m β lam ((k + 1 : ℕ) : ℤ)
        (rlsGain φ w p m β lam Γ₀ k) (rlsEstimate φ y w p m β lam Γ₀ θ₀ k) := by
  rw [rlsEstimate_def, rlsEstimate_def, rlsGain_def, show k + 1 - w = (k - w) + 1 by omega,
    rlsEstimateSeq_succ]
  congr 2
  omega

/-- Model prediction $\hat{y}_k = \varphi_k^{\mathsf{T}} \theta_k$ from Eq. `\label{yhat}`. -/
def rlsPred (φ : ℤ → n → ℝ) (θ : ℤ → n → ℝ) (k : ℤ) : ℝ :=
  φ k ⬝ᵥ θ k

lemma rlsPred_def (φ : ℤ → n → ℝ) (θ : ℤ → n → ℝ) (k : ℤ) :
    rlsPred φ θ k = φ k ⬝ᵥ θ k := by
  unfold rlsPred; rfl

@[simp, grind =]
lemma rlsPred_apply (φ : ℤ → n → ℝ) (θ : ℤ → n → ℝ) (k : ℤ) :
    rlsPred φ θ k = φ k ⬝ᵥ θ k := by
  unfold rlsPred; rfl

end StepDefs

/-! ### Single-Step Invertibility, Precision Tracking, and Residual Contraction -/

section StepTheorems

variable {n : Type*} [Fintype n]

/-- Symmetry preservation of the RLS capacitance matrix `rlsCapMatrix`. -/
lemma isSymm_rlsCapMatrix (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    {Γ : Matrix n n ℝ} (hΓ : Γ.IsSymm) : (rlsCapMatrix φ w p m β lam k Γ).IsSymm := by
  rw [rlsCapMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, segSignature_def,
    Matrix.diagonal_transpose, hΓ.eq, Matrix.mul_assoc]

/-- Symmetry preservation of the RLS inverse-gain update step `rlsGainStep`. -/
lemma isSymm_rlsGainStep (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    {Γ : Matrix n n ℝ} (hΓ : Γ.IsSymm) : (rlsGainStep φ w p m β lam k Γ).IsSymm := by
  have hS : (rlsCapMatrix φ w p m β lam k Γ)⁻¹.IsSymm :=
    (isSymm_rlsCapMatrix φ w p m β lam k hΓ).inv
  rw [rlsGainStep_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, hΓ.eq]
  congr 1
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΓ.eq, hS.eq, Matrix.mul_assoc]

variable [DecidableEq n]

private lemma isUnit_smul_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix ι ι ℝ) : IsUnit (c • M) ↔ IsUnit M := by
  have hmul : c • M = (c • (1 : Matrix ι ι ℝ)) * M := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix ι ι ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  rw [hmul, IsUnit.mul_iff]
  exact and_iff_right hcU

private lemma inv_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix ι ι ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := M) c ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  · have hcM : ¬ IsUnit (c • M).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_smul_matrix_iff hc]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • M) hcM,
      Matrix.nonsing_inv_apply_not_isUnit M (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

/-- Scaling relation linking `rlsCapMatrix` at $\Gamma_{k-1} = A_{k-1}^{-1}$ to the Woodbury
capacitance matrix of $\lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$:
`rlsCapMatrix φ w p m β lam k A_{k-1}⁻¹ = lam • windowUpdateCap (lam • A_{k-1}) Q_k D`. -/
lemma rlsCapMatrix_eq_smul_windowUpdateCap (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (hlam : lam ≠ 0) (Aprev : Matrix n n ℝ) :
    rlsCapMatrix φ w p m β lam k Aprev⁻¹ =
      lam • windowUpdateCap (lam • Aprev) (augRegressor φ w p m β lam k)
        (segSignature p m β lam) := by
  rw [rlsCapMatrix_def, windowUpdateCap_def, smul_add, inv_smul_matrix hlam,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- **Single-step Woodbury invertibility equivalence**: provided $p + 2 \le w$, $0 \le \beta$,
$\lambda > 0$, $(p = 0 \lor \beta \ne \lambda)$, $\lambda^m \ne \beta^p$, and $A_{k-1}$ is
invertible, `rlsCapMatrix φ w p m β lam k A_{k-1}⁻¹` is invertible iff $A_k$ is invertible. -/
theorem isUnit_rlsCapMatrix_iff_isUnit_batchInfo (φ : ℤ → n → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k : ℤ)
    (hPrev : IsUnit (batchInfo φ w p m β lam (k - 1))) :
    IsUnit (rlsCapMatrix φ w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹) ↔
      IsUnit (batchInfo φ w p m β lam k) := by
  have hB : IsUnit (lam • batchInfo φ w p m β lam (k - 1)) :=
    (isUnit_smul_matrix_iff hlam.ne' _).mpr hPrev
  rw [rlsCapMatrix_eq_smul_windowUpdateCap φ w p m β lam k hlam.ne',
    isUnit_smul_matrix_iff hlam.ne',
    ← isUnit_add_mul_transpose_of_sq_one (augRegressor φ w p m β lam k)
      (segSignature_mul_self hp hm) hB,
    ← batchInfo_eq_update φ hpw hβ hlam.le k]

/-- **Exact single-step RLS gain tracking (Eq. `\label{gk}`)**: under the segmented telescoping
and signature invertibility assumptions, if $A_{k-1}$ and $A_k$ are invertible then
`rlsGainStep φ w p m β lam k A_{k-1}⁻¹ = A_k⁻¹`. -/
theorem rlsGainStep_eq_inv_batchInfo (φ : ℤ → n → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k : ℤ)
    (hPrev : IsUnit (batchInfo φ w p m β lam (k - 1)))
    (hCur : IsUnit (batchInfo φ w p m β lam k)) :
    rlsGainStep φ w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹ =
      (batchInfo φ w p m β lam k)⁻¹ := by
  set Aprev := batchInfo φ w p m β lam (k - 1)
  set Q := augRegressor φ w p m β lam k
  set D := segSignature p m β lam
  set U := windowUpdateCap (lam • Aprev) Q D
  have hB : IsUnit (lam • Aprev) := (isUnit_smul_matrix_iff hlam.ne' _).mpr hPrev
  have hAeq : batchInfo φ w p m β lam k = lam • Aprev + Q * D * Qᵀ :=
    batchInfo_eq_update φ hpw hβ hlam.le k
  have hU : IsUnit U := by
    refine (isUnit_add_mul_transpose_of_sq_one Q (segSignature_mul_self hp hm) hB).mp ?_
    rwa [← hAeq]
  have hWood := inv_add_mul_transpose_of_sq_one Q (segSignature_mul_self hp hm) hB hU
  rw [← hAeq] at hWood
  rw [hWood, rlsGainStep_def, rlsCapMatrix_eq_smul_windowUpdateCap φ w p m β lam k hlam.ne' Aprev,
    inv_smul_matrix hlam.ne', inv_smul_matrix hlam.ne']
  change lam⁻¹ • (Aprev⁻¹ - Aprev⁻¹ * Q * (lam⁻¹ • U⁻¹) * Qᵀ * Aprev⁻¹) =
    lam⁻¹ • Aprev⁻¹ - (lam⁻¹ • Aprev⁻¹) * Q * U⁻¹ * Qᵀ * (lam⁻¹ • Aprev⁻¹)
  simp only [smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **Exact single-step normal-equation residual contraction**: regardless of whether $\theta_{k-1}$
solves $A_{k-1} \theta_{k-1} = b_{k-1}$, applying `rlsEstimateStep` with
$\Gamma_{k-1} = A_{k-1}^{-1}$ multiplies the residual $A_{k-1} \theta_{k-1} - b_{k-1}$ by
$\lambda$: $A_k \theta_k - b_k = \lambda (A_{k-1} \theta_{k-1} - b_{k-1})$. -/
theorem batchInfo_mulVec_rlsEstimateStep_sub_batchRhs (φ : ℤ → n → ℝ) (y : ℤ → ℝ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k : ℤ)
    (hPrev : IsUnit (batchInfo φ w p m β lam (k - 1)))
    (hCur : IsUnit (batchInfo φ w p m β lam k)) (θ : n → ℝ) :
    batchInfo φ w p m β lam k *ᵥ
        rlsEstimateStep φ y w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹ θ -
      batchRhs φ y w p m β lam k =
      lam • (batchInfo φ w p m β lam (k - 1) *ᵥ θ - batchRhs φ y w p m β lam (k - 1)) := by
  set Aprev := batchInfo φ w p m β lam (k - 1)
  set Q := augRegressor φ w p m β lam k
  set D := segSignature p m β lam
  set S := rlsCapMatrix φ w p m β lam k Aprev⁻¹
  set yt := augOutput y w p m β lam k
  set r := Qᵀ *ᵥ θ - yt
  have hS : IsUnit S :=
    (isUnit_rlsCapMatrix_iff_isUnit_batchInfo φ hpw hβ hlam hp hm k hPrev).mpr hCur
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hAdet := (Matrix.isUnit_iff_isUnit_det Aprev).mp hPrev
  have hDD : D * D = 1 := segSignature_mul_self hp hm
  have hAS : batchInfo φ w p m β lam k * (Aprev⁻¹ * Q) = Q * D * S := by
    rw [batchInfo_eq_update φ hpw hβ hlam.le k]
    change (lam • Aprev + Q * D * Qᵀ) * (Aprev⁻¹ * Q) = Q * D * S
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aprev Aprev⁻¹ Q,
      Matrix.mul_nonsing_inv Aprev hAdet, Matrix.one_mul,
      show S = lam • D + Qᵀ * Aprev⁻¹ * Q from rlsCapMatrix_def _ _ _ _ _ _ _ Aprev⁻¹,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc Q D D, hDD, Matrix.mul_one,
      Matrix.mul_assoc Qᵀ Aprev⁻¹ Q]
  have hAction :
      batchInfo φ w p m β lam k *ᵥ ((Aprev⁻¹ * Q * S⁻¹) *ᵥ r) = Q *ᵥ (D *ᵥ r) := by
    rw [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc (batchInfo φ w p m β lam k) (Aprev⁻¹ * Q) S⁻¹]
    rw [hAS, Matrix.mul_assoc (Q * D) S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one,
      Matrix.mulVec_mulVec]
  rw [rlsEstimateStep_def]
  change batchInfo φ w p m β lam k *ᵥ (θ - (Aprev⁻¹ * Q * S⁻¹) *ᵥ r) -
      batchRhs φ y w p m β lam k =
    lam • (Aprev *ᵥ θ - batchRhs φ y w p m β lam (k - 1))
  rw [Matrix.mulVec_sub, hAction,
    batchInfo_eq_update φ hpw hβ hlam.le k, batchRhs_eq_update φ y hpw hβ hlam.le k,
    Matrix.add_mulVec, Matrix.smul_mulVec]
  change (lam • (Aprev *ᵥ θ) + (Q * D * Qᵀ) *ᵥ θ) - Q *ᵥ (D *ᵥ (Qᵀ *ᵥ θ - yt)) -
      (lam • batchRhs φ y w p m β lam (k - 1) + Q *ᵥ (D *ᵥ yt)) =
    lam • (Aprev *ᵥ θ - batchRhs φ y w p m β lam (k - 1))
  simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_sub]
  abel

/-- **Exact affine decomposition of a single RLS parameter step**: without assuming $A_{k-1}
\theta_{k-1} = b_{k-1}$, `rlsEstimateStep` equals the exact WLS solution plus the $\lambda$-scaled
inverse-mapped residual $A_k^{-1} [\lambda (A_{k-1} \theta - b_{k-1})]$. -/
theorem rlsEstimateStep_eq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k : ℤ)
    (hPrev : IsUnit (batchInfo φ w p m β lam (k - 1)))
    (hCur : IsUnit (batchInfo φ w p m β lam k)) (θ : n → ℝ) :
    rlsEstimateStep φ y w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹ θ =
      (batchInfo φ w p m β lam k)⁻¹ *ᵥ batchRhs φ y w p m β lam k +
        lam • ((batchInfo φ w p m β lam k)⁻¹ *ᵥ
          (batchInfo φ w p m β lam (k - 1) *ᵥ θ - batchRhs φ y w p m β lam (k - 1))) := by
  have hres := batchInfo_mulVec_rlsEstimateStep_sub_batchRhs φ y hpw hβ hlam hp hm k hPrev hCur θ
  have hdet := (Matrix.isUnit_iff_isUnit_det (batchInfo φ w p m β lam k)).mp hCur
  have hmul := congrArg (fun v ↦ (batchInfo φ w p m β lam k)⁻¹ *ᵥ v) hres
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
  exact (eq_add_of_sub_eq hmul).trans (add_comm _ _)

/-- When $\theta$ solves the previous normal equations $A_{k-1} \theta = b_{k-1}$, `rlsEstimateStep`
produces the exact WLS minimizer $A_k^{-1} b_k$. -/
theorem rlsEstimateStep_eq_inv_mulVec_of_normalEq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ}
    {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k : ℤ)
    (hPrev : IsUnit (batchInfo φ w p m β lam (k - 1)))
    (hCur : IsUnit (batchInfo φ w p m β lam k)) {θ : n → ℝ}
    (hnorm : batchInfo φ w p m β lam (k - 1) *ᵥ θ = batchRhs φ y w p m β lam (k - 1)) :
    rlsEstimateStep φ y w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹ θ =
      (batchInfo φ w p m β lam k)⁻¹ *ᵥ batchRhs φ y w p m β lam k := by
  rw [rlsEstimateStep_eq φ y hpw hβ hlam hp hm k hPrev hCur θ, hnorm, sub_self,
    Matrix.mulVec_zero, smul_zero, add_zero]

end StepTheorems

/-! ### Multi-Step Recursive Induction Theorems -/

section RecursiveTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Multi-step offset-indexed RLS induction**: starting from `Γ₀ = (batchInfo ... k₀)⁻¹`, if
`batchInfo ... (k₀ + s)` is invertible for every `0 ≤ s ≤ t`, then at offset `t`:
1. `rlsGainSeq ... t = (batchInfo ... (k₀ + t))⁻¹`,
2. the normal-equation residual contracts geometrically as
   $A_{k_0 + t} \theta_{k_0 + t} - b_{k_0 + t} = \lambda^t (A_{k_0} \theta_0 - b_{k_0})$, and
3. $\theta_{k_0 + t} = A_{k_0 + t}^{-1} b_{k_0 + t} +
   \lambda^t A_{k_0 + t}^{-1} (A_{k_0} \theta_0 - b_{k_0})$. -/
theorem rlsSeq_induction_spec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (k₀ : ℤ) (θ₀ : n → ℝ) (t : ℕ)
    (hUnits : ∀ s ≤ t, IsUnit (batchInfo φ w p m β lam (k₀ + (s : ℤ)))) :
    let Γ₀ := (batchInfo φ w p m β lam k₀)⁻¹
    let A := batchInfo φ w p m β lam (k₀ + (t : ℤ))
    let b := batchRhs φ y w p m β lam (k₀ + (t : ℤ))
    let θt := rlsEstimateSeq φ y w p m β lam k₀ Γ₀ θ₀ t
    rlsGainSeq φ w p m β lam k₀ Γ₀ t = A⁻¹ ∧
      A *ᵥ θt - b = (lam ^ t) • (batchInfo φ w p m β lam k₀ *ᵥ θ₀ -
        batchRhs φ y w p m β lam k₀) ∧
      θt = A⁻¹ *ᵥ b + (lam ^ t) • (A⁻¹ *ᵥ (batchInfo φ w p m β lam k₀ *ᵥ θ₀ -
        batchRhs φ y w p m β lam k₀)) := by
  induction t with
  | zero =>
    have hdet : IsUnit (batchInfo φ w p m β lam k₀).det := by
      simpa using (Matrix.isUnit_iff_isUnit_det _).mp (hUnits 0 le_rfl)
    simp only [rlsGainSeq_zero, rlsEstimateSeq_zero, Nat.cast_zero, add_zero, pow_zero, one_smul]
    refine ⟨trivial, trivial, ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    abel
  | succ t ih =>
    obtain ⟨ihG, ihR, _⟩ := ih fun s hs ↦ hUnits s (Nat.le_succ_of_le hs)
    have hkt : k₀ + ((t + 1 : ℕ) : ℤ) - 1 = k₀ + (t : ℤ) := by push_cast; ring
    have hPrev : IsUnit (batchInfo φ w p m β lam ((k₀ + ((t + 1 : ℕ) : ℤ)) - 1)) := by
      rw [hkt]
      exact hUnits t (Nat.le_succ t)
    have hCur : IsUnit (batchInfo φ w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ))) :=
      hUnits (t + 1) le_rfl
    have ihG' : rlsGainSeq φ w p m β lam k₀ (batchInfo φ w p m β lam k₀)⁻¹ t =
        (batchInfo φ w p m β lam ((k₀ + ((t + 1 : ℕ) : ℤ)) - 1))⁻¹ := by
      rw [hkt]
      exact ihG
    have hG_succ :
        rlsGainSeq φ w p m β lam k₀ (batchInfo φ w p m β lam k₀)⁻¹ (t + 1) =
          (batchInfo φ w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)))⁻¹ := by
      rw [rlsGainSeq_succ, ihG']
      exact rlsGainStep_eq_inv_batchInfo φ hpw hβ hlam hp hm (k₀ + ((t + 1 : ℕ) : ℤ)) hPrev hCur
    have hR_succ :
        batchInfo φ w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)) *ᵥ
            rlsEstimateSeq φ y w p m β lam k₀ (batchInfo φ w p m β lam k₀)⁻¹ θ₀ (t + 1) -
          batchRhs φ y w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)) =
          (lam ^ (t + 1)) •
            (batchInfo φ w p m β lam k₀ *ᵥ θ₀ - batchRhs φ y w p m β lam k₀) := by
      rw [rlsEstimateSeq_succ, ihG',
        batchInfo_mulVec_rlsEstimateStep_sub_batchRhs φ y hpw hβ hlam hp hm
          (k₀ + ((t + 1 : ℕ) : ℤ)) hPrev hCur,
        hkt, ihR, smul_smul, ← pow_succ']
    have hE_succ :
        rlsEstimateSeq φ y w p m β lam k₀ (batchInfo φ w p m β lam k₀)⁻¹ θ₀ (t + 1) =
          (batchInfo φ w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)))⁻¹ *ᵥ
            batchRhs φ y w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)) +
          (lam ^ (t + 1)) • ((batchInfo φ w p m β lam (k₀ + ((t + 1 : ℕ) : ℤ)))⁻¹ *ᵥ
            (batchInfo φ w p m β lam k₀ *ᵥ θ₀ - batchRhs φ y w p m β lam k₀)) := by
      rw [rlsEstimateSeq_succ, ihG',
        rlsEstimateStep_eq φ y hpw hβ hlam hp hm (k₀ + ((t + 1 : ℕ) : ℤ)) hPrev hCur,
        hkt, ihR, Matrix.mulVec_smul, smul_smul, ← pow_succ']
    exact ⟨hG_succ, hR_succ, hE_succ⟩

/-- **Multi-step window-indexed RLS theorem (Eq. `\label{gk}` and `\label{tk}`)**: initialized at
$\Gamma_w = A_w^{-1}$ and arbitrary $\theta_w$, whenever all information matrices $A_s$ for
$w \le s \le k$ are invertible:
1. `rlsGain ... k = A_k⁻¹`,
2. $A_k \theta_k - b_k = \lambda^{k - w} (A_w \theta_w - b_w)$, and
3. $\theta_k = A_k^{-1} b_k + \lambda^{k - w} A_k^{-1} (A_w \theta_w - b_w)$. -/
theorem rls_induction_spec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (θw : n → ℝ) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let Ak := batchInfo φ w p m β lam (k : ℤ)
    let bk := batchRhs φ y w p m β lam (k : ℤ)
    let θk := rlsEstimate φ y w p m β lam Γw θw k
    rlsGain φ w p m β lam Γw k = Ak⁻¹ ∧
      Ak *ᵥ θk - bk = (lam ^ (k - w)) •
        (batchInfo φ w p m β lam (w : ℤ) *ᵥ θw - batchRhs φ y w p m β lam (w : ℤ)) ∧
      θk = Ak⁻¹ *ᵥ bk + (lam ^ (k - w)) •
        (Ak⁻¹ *ᵥ (batchInfo φ w p m β lam (w : ℤ) *ᵥ θw - batchRhs φ y w p m β lam (w : ℤ))) := by
  intro Γw Ak bk θk
  dsimp only [Γw, Ak, bk, θk]
  have hUnits' : ∀ s ≤ k - w, IsUnit (batchInfo φ w p m β lam ((w : ℤ) + (s : ℤ))) := by
    intro s hs
    have hcast : (w : ℤ) + (s : ℤ) = ((w + s : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    exact hUnits (w + s) (Nat.le_add_right w s) (by omega)
  have hspec := rlsSeq_induction_spec φ y hpw hβ hlam hp hm (w : ℤ) θw (k - w) hUnits'
  have hkw : (w : ℤ) + ((k - w : ℕ) : ℤ) = (k : ℤ) := by omega
  rw [rlsGain_def, rlsEstimate_def]
  simpa only [hkw] using hspec

/-- Exact recursive weighted least squares optimality for all $k \ge w$ when initialized at
$\Gamma_w = A_w^{-1}$ and $\theta_w = A_w^{-1} b_w$. -/
theorem rls_exact_wls_induction (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let θw := Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)
    let θk := rlsEstimate φ y w p m β lam Γw θw k
    rlsGain φ w p m β lam Γw k = (batchInfo φ w p m β lam (k : ℤ))⁻¹ ∧
      θk = (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ batchRhs φ y w p m β lam (k : ℤ) ∧
      IsMinOn (segWlsObjective φ y w p m β lam (k : ℤ)) Set.univ θk := by
  intro Γw θw θk
  dsimp only [θk]
  have hw_unit := hUnits w le_rfl hk
  have hw_det := (Matrix.isUnit_iff_isUnit_det _).mp hw_unit
  have hnorm_w : batchInfo φ w p m β lam (w : ℤ) *ᵥ θw = batchRhs φ y w p m β lam (w : ℤ) := by
    dsimp [θw, Γw]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hw_det, Matrix.one_mulVec]
  obtain ⟨hG, _, hE⟩ := rls_induction_spec φ y hpw hβ hlam hp hm θw hk hUnits
  have hθk : rlsEstimate φ y w p m β lam Γw θw k =
      (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ batchRhs φ y w p m β lam (k : ℤ) := by
    rw [hE, hnorm_w, sub_self, Matrix.mulVec_zero, smul_zero, add_zero]
  refine ⟨hG, hθk, ?_⟩
  rw [isMinOn_segWlsObjective_iff_eq_inv_mulVec φ y w p m hβ hlam.le (k : ℤ)
    (hUnits k hk le_rfl)]
  exact hθk

omit [Fintype n] [DecidableEq n] in
/-- **Finite-window hard memory cutoff for information matrices** (Section `\label{win}`,
Item 1): `batchInfo` at instant `k` depends exclusively on regressors inside the sliding window
$\{k - (w - 1), \dots, k\}$. -/
theorem batchInfo_eq_of_eq_on_window {φ φ' : ℤ → n → ℝ} {w p m : ℕ} {β lam : ℝ} {k : ℤ}
    (hφ : ∀ j : Fin w, φ (k - (j.val : ℤ)) = φ' (k - (j.val : ℤ))) :
    batchInfo φ w p m β lam k = batchInfo φ' w p m β lam k := by
  rw [batchInfo_def, batchInfo_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ j]

omit [Fintype n] [DecidableEq n] in
/-- **Finite-window hard memory cutoff for normal-equation vectors** (Section `\label{win}`,
Item 1): `batchRhs` at instant `k` depends exclusively on regressors and outputs inside the
sliding window $\{k - (w - 1), \dots, k\}$. -/
theorem batchRhs_eq_of_eq_on_window {φ φ' : ℤ → n → ℝ} {y y' : ℤ → ℝ} {w p m : ℕ}
    {β lam : ℝ} {k : ℤ}
    (hφ : ∀ j : Fin w, φ (k - (j.val : ℤ)) = φ' (k - (j.val : ℤ)))
    (hy : ∀ j : Fin w, y (k - (j.val : ℤ)) = y' (k - (j.val : ℤ))) :
    batchRhs φ y w p m β lam k = batchRhs φ' y' w p m β lam k := by
  rw [batchRhs_def, batchRhs_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ j, hy j]

/-- **Exact past-outlier elimination** (Section `\label{win}`, Items 1, 2, 5): once two
trajectories $(\varphi, y)$ and $(\varphi', y')$ agree on the current sliding window
$\{k - (w - 1), \dots, k\}$, their exact-initialized recursive least squares parameter estimates
at step $k \ge w$ are identical regardless of arbitrarily corrupted data or outliers prior to
$k - w + 1$. -/
theorem rlsEstimate_eq_of_eq_on_window (φ φ' : ℤ → n → ℝ) (y y' : ℤ → ℝ) {w p m : ℕ}
    {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hUnits' : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ' w p m β lam (s : ℤ)))
    (hφ : ∀ j : Fin w, φ ((k : ℤ) - (j.val : ℤ)) = φ' ((k : ℤ) - (j.val : ℤ)))
    (hy : ∀ j : Fin w, y ((k : ℤ) - (j.val : ℤ)) = y' ((k : ℤ) - (j.val : ℤ))) :
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let θw := Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)
    let Γw' := (batchInfo φ' w p m β lam (w : ℤ))⁻¹
    let θw' := Γw' *ᵥ batchRhs φ' y' w p m β lam (w : ℤ)
    rlsEstimate φ y w p m β lam Γw θw k = rlsEstimate φ' y' w p m β lam Γw' θw' k := by
  intro Γw θw Γw' θw'
  obtain ⟨_, hθk, _⟩ := rls_exact_wls_induction φ y hpw hβ hlam hp hm hk hUnits
  obtain ⟨_, hθk', _⟩ := rls_exact_wls_induction φ' y' hpw hβ hlam hp hm hk hUnits'
  rw [hθk, hθk', batchInfo_eq_of_eq_on_window hφ, batchRhs_eq_of_eq_on_window hφ hy]

end RecursiveTheorems

/-! ### Rank-Two Woodbury Bridge for Single-Rate Exponential Window Forgetting -/

section RankTwoExponentialBridge

/-- **Rank-two ($d = r = 1$) update identity for single-rate exponential window forgetting**:
for $w \ge 1$ and $\lambda \ge 0$, the pure exponential sliding-window information matrix
`expWindowInfo` (Fig. `\label{figcimer1}` black curve) satisfies the rank-two factored recursion
$E_k = \lambda E_{k-1} + Q_k^{(2)} \mathrm{diag}(1, -1) (Q_k^{(2)})^{\mathsf{T}}$ with
$Q_k^{(2)} = [\varphi_k,\; \sqrt{\lambda^w} \varphi_{k-w}]$. -/
theorem expWindowInfo_eq_rankTwo_update {n : Type*} (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℤ) :
    expWindowInfo φ w lam k =
      lam • expWindowInfo φ w lam (k - 1) +
        windowRegressorTwo (φ k) (Real.sqrt (lam ^ w) • φ (k - (w : ℤ))) *
          windowSignatureTwo ℝ *
          (windowRegressorTwo (φ k) (Real.sqrt (lam ^ w) • φ (k - (w : ℤ))))ᵀ := by
  rw [← rankTwo_eq_add_mul_transpose]
  ext i l
  simp only [expWindowInfo_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have h1 :
      (∑ j : Fin w, lam ^ j.val * (φ (k - (j.val : ℤ)) i * φ (k - (j.val : ℤ)) l)) =
        φ k i * φ k l +
          ∑ j ∈ Finset.Ico 1 w, lam ^ j * (φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ lam ^ j * (φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l)),
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hw]
    simp
  have h2 :
      lam * (∑ j : Fin w, lam ^ j.val * (φ (k - 1 - (j.val : ℤ)) i * φ (k - 1 - (j.val : ℤ)) l)) =
        (∑ j ∈ Finset.Ico 1 w, lam ^ j * (φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l)) +
          lam ^ w * (φ (k - (w : ℤ)) i * φ (k - (w : ℤ)) l) := by
    rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ lam ^ j * (φ (k - 1 - (j : ℤ)) i * φ (k - 1 - (j : ℤ)) l)),
      Finset.mul_sum, ← Nat.Ico_zero_eq_range]
    have hshift :
        (∑ j ∈ Finset.Ico 0 w,
            lam * (lam ^ j * (φ (k - 1 - (j : ℤ)) i * φ (k - 1 - (j : ℤ)) l))) =
          ∑ j ∈ Finset.Ico 1 (w + 1), lam ^ j * (φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        have hpow : lam * lam ^ j = lam ^ (j + 1) := by rw [pow_succ']
        have hk : k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [← mul_assoc, hpow, hk]
    rw [hshift, Finset.sum_Ico_succ_top hw]
  have hsqrt :
      Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) i * (Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) l) =
        lam ^ w * (φ (k - (w : ℤ)) i * φ (k - (w : ℤ)) l) := by
    calc
      Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) i * (Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) l) =
          (Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w)) *
            (φ (k - (w : ℤ)) i * φ (k - (w : ℤ)) l) := by ring
      _ = lam ^ w * (φ (k - (w : ℤ)) i * φ (k - (w : ℤ)) l) := by
          rw [Real.mul_self_sqrt (pow_nonneg hlam w)]
  rw [h1, h2, hsqrt]
  ring

/-- **Rank-two ($d = r = 1$) Woodbury inverse formula for single-rate exponential window
forgetting**: when $w \ge 1$, $\lambda > 0$, and both $E_{k-1}$ and $E_k$ are invertible,
$E_k^{-1} = B^{-1} - B^{-1} Q U^{-1} Q^{\mathsf{T}} B^{-1}$ where $B = \lambda E_{k-1}$,
$Q = [\varphi_k,\; \sqrt{\lambda^w} \varphi_{k-w}]$, and
$U = \mathrm{diag}(1, -1) + Q^{\mathsf{T}} B^{-1} Q$. -/
theorem expWindowInfo_inv_eq_rankTwo_sub {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 < lam) (k : ℤ)
    (hPrev : IsUnit (expWindowInfo φ w lam (k - 1)))
    (hCur : IsUnit (expWindowInfo φ w lam k)) :
    let B := lam • expWindowInfo φ w lam (k - 1)
    let Q := windowRegressorTwo (φ k) (Real.sqrt (lam ^ w) • φ (k - (w : ℤ)))
    let U := windowUpdateCap B Q (windowSignatureTwo ℝ)
    (expWindowInfo φ w lam k)⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  intro B Q U
  have hB : IsUnit B := (isUnit_smul_matrix_iff hlam.ne' _).mpr hPrev
  have hEq :
      expWindowInfo φ w lam k =
        B + Matrix.vecMulVec (φ k) (φ k) -
          Matrix.vecMulVec (Real.sqrt (lam ^ w) • φ (k - (w : ℤ)))
            (Real.sqrt (lam ^ w) • φ (k - (w : ℤ))) := by
    rw [expWindowInfo_eq_rankTwo_update φ hw hlam.le k, ← rankTwo_eq_add_mul_transpose]
  have hA :
      IsUnit (B + Matrix.vecMulVec (φ k) (φ k) -
        Matrix.vecMulVec (Real.sqrt (lam ^ w) • φ (k - (w : ℤ)))
          (Real.sqrt (lam ^ w) • φ (k - (w : ℤ)))) := by
    rwa [← hEq]
  rw [hEq]
  exact rankTwo_inv_eq_sub_of_isUnit hB (φ k) (Real.sqrt (lam ^ w) • φ (k - (w : ℤ))) hA

end RankTwoExponentialBridge

/-! ### Global Harmonic Excitation and Exact Multi-Harmonic RLS Tracking -/

section HarmonicGlobal

/-- Under pairwise distinct frequencies $q_0, \dots, q_h \in (0, \pi)$, $w \ge 2h + 3$, and
strictly positive forgetting factors $\beta, \lambda > 0$, the segmented harmonic information matrix
`batchInfo (harmonicRegressor q) w p m β lam k` is symmetric positive definite and invertible at
every time instant $k \in \mathbb{Z}$. -/
theorem batchInfo_harmonic_posDef {h w p m : ℕ} (hw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (k : ℤ) :
    (batchInfo (harmonicRegressor q) w p m β lam k).PosDef := by
  rw [batchInfo_def]
  exact posDef_weighted_harmonicGram hw hq_inj hq_mem (fun j ↦ segWeight_pos hβ hlam j.val) k

/-- Global invertibility of the multi-harmonic segmented information matrix. -/
theorem batchInfo_harmonic_isUnit {h w p m : ℕ} (hw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (k : ℤ) :
    IsUnit (batchInfo (harmonicRegressor q) w p m β lam k) :=
  (batchInfo_harmonic_posDef hw hq_inj hq_mem hβ hlam k).isUnit

/-- **Global multi-harmonic RLS exactness theorem**: when frequencies $q_0, \dots, q_h \in (0, \pi)$
are distinct, $w \ge \max(p + 2, 2h + 3)$, $\beta, \lambda > 0$, $(p = 0 \lor \beta \ne \lambda)$,
and $\lambda^m \ne \beta^p$, for every $k \ge w$:
1. the segmented RLS gain $\Gamma_k = A_k^{-1}$ is symmetric positive definite and invertible,
2. the capacitance matrix $S_k$ is invertible at every step, and
3. the RLS estimator initialized at $\Gamma_w = A_w^{-1}$ and $\theta_w = A_w^{-1} b_w$ equals the
   unique global minimizer of `segWlsObjective` for every $k \ge w$. -/
theorem rls_harmonic_global_spec {h w p m : ℕ} (hpw : p + 2 ≤ w) (hhw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) (y : ℤ → ℝ) (k : ℕ) (hk : w ≤ k) :
    let φ := harmonicRegressor q
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let θw := Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)
    let Γk := rlsGain φ w p m β lam Γw k
    let θk := rlsEstimate φ y w p m β lam Γw θw k
    (batchInfo φ w p m β lam (k : ℤ)).PosDef ∧
      Γk.PosDef ∧
      Γk = (batchInfo φ w p m β lam (k : ℤ))⁻¹ ∧
      IsUnit (rlsCapMatrix φ w p m β lam ((k + 1 : ℕ) : ℤ) Γk) ∧
      θk = (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ batchRhs φ y w p m β lam (k : ℤ) ∧
      IsMinOn (segWlsObjective φ y w p m β lam (k : ℤ)) Set.univ θk ∧
      rlsPred φ (fun t ↦ rlsEstimate φ y w p m β lam Γw θw t.toNat) (k : ℤ) = φ (k : ℤ) ⬝ᵥ θk := by
  intro φ Γw θw Γk θk
  have hPD : ∀ s : ℤ, (batchInfo φ w p m β lam s).PosDef :=
    fun s ↦ batchInfo_harmonic_posDef hhw hq_inj hq_mem hβ hlam s
  have hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)) :=
    fun s _ _ ↦ (hPD (s : ℤ)).isUnit
  obtain ⟨hG, hθ, hmin⟩ := rls_exact_wls_induction φ y hpw hβ.le hlam hp hm hk hUnits
  have hPrev : IsUnit (batchInfo φ w p m β lam (((k + 1 : ℕ) : ℤ) - 1)) := by
    have heq : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
    rw [heq]
    exact (hPD (k : ℤ)).isUnit
  have hCur : IsUnit (batchInfo φ w p m β lam ((k + 1 : ℕ) : ℤ)) := (hPD ((k + 1 : ℕ) : ℤ)).isUnit
  have hCap : IsUnit (rlsCapMatrix φ w p m β lam ((k + 1 : ℕ) : ℤ) Γk) := by
    dsimp only [Γk]
    rw [show rlsGain φ w p m β lam Γw k = (batchInfo φ w p m β lam (((k + 1 : ℕ) : ℤ) - 1))⁻¹ by
      rw [hG]; congr 2; push_cast; ring]
    exact (isUnit_rlsCapMatrix_iff_isUnit_batchInfo φ hpw hβ.le hlam hp hm _ hPrev).mpr hCur
  refine ⟨hPD (k : ℤ), ?_, hG, hCap, hθ, hmin, ?_⟩
  · dsimp only [Γk]
    rw [hG]
    exact (hPD (k : ℤ)).inv
  · rw [rlsPred_apply, Int.toNat_natCast]

/-- **Global multi-harmonic RLS exactness under the sharp drop condition $\lambda^m < \beta^p$**:
when $0 < \beta < \lambda < 1$, $w \ge \max(p + 2, 2h + 3)$, and $\lambda^m < \beta^p$ (which
strengthens $\lambda^{m+1} < \beta^p$ to avoid the drop-boundary singularity $\lambda^m = \beta^p$
while automatically implying $\lambda^{m+1} < \beta^p$), all global positive definiteness,
capacitance invertibility, and WLS optimality properties of `rls_harmonic_global_spec` hold. -/
theorem rls_harmonic_global_spec_of_drop_lt {h w p m : ℕ} (hpw : p + 2 ≤ w)
    (hhw : harmonicDim h ≤ w) {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {β lam : ℝ} (hβ : 0 < β) (hβlam : β < lam) (hlam1 : lam < 1)
    (hdrop : lam ^ m < β ^ p) (y : ℤ → ℝ) (k : ℕ) (hk : w ≤ k) :
    let φ := harmonicRegressor q
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let θw := Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)
    let Γk := rlsGain φ w p m β lam Γw k
    let θk := rlsEstimate φ y w p m β lam Γw θw k
    lam ^ (m + 1) < β ^ p ∧
      (batchInfo φ w p m β lam (k : ℤ)).PosDef ∧
      Γk.PosDef ∧
      Γk = (batchInfo φ w p m β lam (k : ℤ))⁻¹ ∧
      IsUnit (rlsCapMatrix φ w p m β lam ((k + 1 : ℕ) : ℤ) Γk) ∧
      θk = (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ batchRhs φ y w p m β lam (k : ℤ) ∧
      IsMinOn (segWlsObjective φ y w p m β lam (k : ℤ)) Set.univ θk ∧
      rlsPred φ (fun t ↦ rlsEstimate φ y w p m β lam Γw θw t.toNat) (k : ℤ) = φ (k : ℤ) ⬝ᵥ θk := by
  have hlam : 0 < lam := hβ.trans hβlam
  have hdrop1 : lam ^ (m + 1) < β ^ p := by
    rw [pow_succ]
    exact lt_trans (mul_lt_of_lt_one_right (pow_pos hlam m) hlam1) hdrop
  exact ⟨hdrop1, rls_harmonic_global_spec hpw hhw hq_inj hq_mem hβ hlam (Or.inr hβlam.ne)
    hdrop.ne y k hk⟩

end HarmonicGlobal

/-! ### Benchmark Multi-Harmonic Witness and Sharpness Counterexample -/

section Witnesses

/-- Non-vacuous `Fin 5` two-harmonic RLS benchmark witness (`h = 1`, `q = ![π/6, π/3]`, `w = 6`,
`p = 1`, `β = 89/100`, `λ = 99/100`, `m = 250`): verifies joint satisfaction of all
hypotheses in `rls_harmonic_global_spec`, strict positive definiteness of $\Gamma_k$, exact WLS
tracking for all $k \ge 6$, and exact geometric error decay $\lambda^{k - 6}$ under zero
initialization $\theta_6 = 0$. -/
theorem rls_harmonic_benchmark_witness (y : ℤ → ℝ) (k : ℕ) (hk : 6 ≤ k) :
    let w : ℕ := 6
    let p : ℕ := 1
    let m : ℕ := 250
    let β : ℝ := 89 / 100
    let lam : ℝ := 99 / 100
    let q : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]
    let φ := harmonicRegressor q
    let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
    let θw := Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)
    (batchInfo φ w p m β lam (k : ℤ)).PosDef ∧
      (rlsGain φ w p m β lam Γw k).PosDef ∧
      IsMinOn (segWlsObjective φ y w p m β lam (k : ℤ)) Set.univ
        (rlsEstimate φ y w p m β lam Γw θw k) ∧
      batchInfo φ w p m β lam (k : ℤ) *ᵥ (rlsEstimate φ y w p m β lam Γw 0 k) -
          batchRhs φ y w p m β lam (k : ℤ) =
        -(lam ^ (k - w)) • batchRhs φ y w p m β lam (w : ℤ) := by
  intro w p m β lam q φ Γw θw
  obtain ⟨_, hinj, hmem, _⟩ := harmonicExcitation_fin_one_witness 0
  have hβ : 0 < β := by dsimp [β]; norm_num
  have hlam : 0 < lam := by dsimp [lam]; norm_num
  have hp_ne : p = 0 ∨ β ≠ lam := Or.inr (by dsimp [β, lam]; norm_num)
  have hm_ne : lam ^ m ≠ β ^ p := by
    have hlt : lam ^ m < β ^ p := by
      have hlam1 : lam < 1 := by dsimp [lam]; norm_num
      have hpow : lam ^ m < lam ^ 12 :=
        pow_lt_pow_right_of_lt_one₀ hlam hlam1 (by dsimp [m]; omega)
      have h12 : lam ^ 12 < β := by dsimp [β, lam]; norm_num
      dsimp only [p]
      rw [pow_one]
      exact hpow.trans h12
    exact hlt.ne
  obtain ⟨hPD, hΓPD, _, _, _, hmin, _⟩ := rls_harmonic_global_spec (h := 1) (w := 6) (p := 1)
    (m := 250) (by decide) (by decide) hinj hmem hβ hlam hp_ne hm_ne y k hk
  have hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)) :=
    fun s _ _ ↦ (batchInfo_harmonic_posDef (h := 1) (w := 6) (by decide) hinj hmem hβ hlam s).isUnit
  obtain ⟨_, hres0, _⟩ :=
    rls_induction_spec φ y (by decide) hβ.le hlam hp_ne hm_ne 0 (by exact hk : w ≤ k) hUnits
  rw [Matrix.mulVec_zero, zero_sub, smul_neg, ← neg_smul] at hres0
  exact ⟨hPD, hΓPD, hmin, hres0⟩

/-- Sharpness counterexample when $\lambda^m = \beta^p$: at $p = 1, m = 2, \beta = 1/4,
\lambda = 1/2$, the middle signature entry $\mathrm{sign}(\lambda^m - \beta^p) = 0$ vanishes, so
for a regressor with a vanishing column (e.g. $\varphi = 0$) the capacitance matrix
`rlsCapMatrix` is singular ($\det S_k = 0$). -/
theorem rlsCapMatrix_singular_at_drop_boundary (w : ℕ) (k : ℤ) (Γ : Matrix (Fin 1) (Fin 1) ℝ) :
    let p : ℕ := 1
    let m : ℕ := 2
    let β : ℝ := 1 / 4
    let lam : ℝ := 1 / 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 0
    segDiag p m β lam ⟨2, by decide⟩ = 0 ∧
      ¬ IsUnit (rlsCapMatrix φ w p m β lam k Γ) := by
  intro p m β lam φ
  have hd2 : segDiag p m β lam ⟨2, by decide⟩ = 0 := by
    rw [segDiag_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have heq : lam ^ m - β ^ p = 0 := by dsimp [p, m, β, lam]; norm_num
    rw [heq, Real.sign_zero]
  refine ⟨hd2, fun hunit ↦ ?_⟩
  have hq0 : augRegressor φ w p m β lam k = 0 := by
    ext i c
    simp [augRegressor_apply, φ]
  have hS : rlsCapMatrix φ w p m β lam k Γ = lam • segSignature p m β lam := by
    rw [rlsCapMatrix_def, hq0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  rw [hS, segSignature_def] at hunit
  have hdiag : (lam • Matrix.diagonal (segDiag p m β lam)) =
      Matrix.diagonal (fun c ↦ lam * segDiag p m β lam c) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [smul_eq_mul]
    · simp [Matrix.diagonal, hab]
  rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff] at hunit
  exact hunit ⟨2, by decide⟩ (Finset.mem_univ _) (by rw [hd2, mul_zero])

/-- Positive-definite sharpness counterexample when $\lambda^m = \beta^p$: at $w = 4, p = 1,
m = 2, \beta = 1/4, \lambda = 1/2$ with nontrivial constant regressor $\varphi_k = (1)$, all
standing profile inequalities ($0 < \beta < \lambda < 1$, $p + 2 \le w$, $\lambda^{m+1} < \beta^p$)
and strict global positive definiteness $\forall s \in \mathbb{Z},\; A_s \succ 0$ hold, yet
$\lambda^m = \beta^p$ zeroes column $p + 1 = 2$ of both $D$ and $Q_k$, forcing the capacitance
matrix $S_k = \lambda D + Q_k^{\mathsf{T}} A_{k-1}^{-1} Q_k$ to be singular. -/
theorem rlsCapMatrix_singular_at_drop_boundary_posDef (k : ℤ) :
    let w : ℕ := 4
    let p : ℕ := 1
    let m : ℕ := 2
    let β : ℝ := 1 / 4
    let lam : ℝ := 1 / 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    0 < β ∧
      β < lam ∧
      lam < 1 ∧
      p + 2 ≤ w ∧
      lam ^ (m + 1) < β ^ p ∧
      lam ^ m = β ^ p ∧
      (∀ s : ℤ, (batchInfo φ w p m β lam s).PosDef) ∧
      ¬ IsUnit (rlsCapMatrix φ w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹) := by
  intro w p m β lam φ
  have hβ : 0 < β := by dsimp [β]; norm_num
  have hβlam : β < lam := by dsimp [β, lam]; norm_num
  have hlam1 : lam < 1 := by dsimp [lam]; norm_num
  have hlam : 0 < lam := by dsimp [lam]; norm_num
  have hpw : p + 2 ≤ w := by decide
  have hdrop : lam ^ (m + 1) < β ^ p := by dsimp [p, m, β, lam]; norm_num
  have hboundary : lam ^ m = β ^ p := by dsimp [p, m, β, lam]; norm_num
  have hPD : ∀ s : ℤ, (batchInfo φ w p m β lam s).PosDef := by
    intro s
    refine batchInfo_posDef_of_injective φ hβ hlam s fun v hv ↦ ?_
    have h0 := hv ⟨0, by decide⟩
    simp only [φ, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul] at h0
    ext i
    fin_cases i
    exact h0
  have hd2 : segDiag p m β lam ⟨2, by decide⟩ = 0 := by
    rw [segDiag_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      sub_eq_zero.mpr hboundary, Real.sign_zero]
  have hs2 : segScale p m w β lam ⟨2, by decide⟩ = 0 :=
    segScale_eq_zero_of_segDiag_eq_zero hd2
  refine ⟨hβ, hβlam, hlam1, hpw, hdrop, hboundary, hPD, fun hunit ↦ ?_⟩
  have hcol :
      ∀ a : Fin (p + 3),
        rlsCapMatrix φ w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹ a ⟨2, by decide⟩ = 0 := by
    intro a
    simp only [rlsCapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, segSignature_def,
      Matrix.diagonal_apply, Matrix.mul_apply, augRegressor_apply, hs2, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, smul_eq_mul]
    split_ifs with ha
    · subst ha; simp [hd2]
    · exact mul_zero lam
  have hdet :
      (rlsCapMatrix φ w p m β lam k (batchInfo φ w p m β lam (k - 1))⁻¹).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero ⟨2, by decide⟩ hcol
  rw [Matrix.isUnit_iff_isUnit_det, hdet] at hunit
  exact not_isUnit_zero hunit

end Witnesses

end Papers.arxiv_2511_15273
