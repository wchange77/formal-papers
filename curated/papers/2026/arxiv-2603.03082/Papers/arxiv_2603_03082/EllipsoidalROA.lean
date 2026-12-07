module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03082.DomainOfAttraction
public import Papers.arxiv_2603_03082.EllipsoidalMatrix

/-!
# Ellipsoidal Regions of Attraction for Exponentially Stable Equilibria

This module formalizes Appendix F (`\label{sec:Ellipsoidal ROAs}`, and
`\label{eq:LyapunovFunctionDecreasing}`) of Serry,
Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under standard Lean axioms, building on the
matrix, spectral, quadratic Lyapunov, and linearization foundations in
`Papers.arxiv_2603_03082.EllipsoidalMatrix`.

We define the ellipsoidal threshold parameters $e_1$, $d$, $k_1$, $k_2$, and
$c_1 = \min\{k_1, k_2\}$ (where `ellipsoidK1` formalizes the quadratic-bound threshold $k_1$ paired
with $k_2$ in $c_1 = \min\{k_1, k_2\}$ from `ArxiV.tex:2194, 2215`), establish sublevel containment
inside the hyper-rectangle $\mathcal{B}$, prove one-step and trajectory exponential Lyapunov decay,
deduce uniform local $\ell_p$ stability of $\{0\}$, and certify the initial safe robust sublevel ROA
$\mathbb{E}_{c_1}$ in both the nonlinear and zero-remainder regimes.

## Main declarations

- `Papers.arxiv_2603_03082.ellipsoidE1`, `ellipsoidD`, `ellipsoidK1`,
  `quadratic_bound_of_le_ellipsoidK1`, `ellipsoidK2`,
  `sublevelSet_ellipsoidK2_subset_euclidHyperRect`, `ellipsoidC1`: ellipsoidal remainder/margin
  parameters and the sublevel thresholds $k_1$, $k_2$, and $c_1 = \min\{k_1, k_2\}$.
- `Papers.arxiv_2603_03082.quadLyapunov_step_sub_le`, `quadLyapunov_step_le`,
  `quadLyapunov_trajectory_le`, `norm_trajectory_le_initialEllipsoidalROA`: one-step quadratic
  Lyapunov difference and contraction bounds plus multi-step exponential decay along admissible
  trajectories.
- `Papers.arxiv_2603_03082.isUniformlyLocallyLpStable_initialEllipsoidalROA`,
  `isSafeRobustROA_initialEllipsoidalROA`, `isSafeRobustROA_initialEllipsoidalROA_of_eta_zero`:
  uniform local $\ell_p$ stability of `{0}` and initial safe robust ROA certification of
  $\mathbb{E}_{c_1}$ (and $\mathbb{E}_{k_2}$ when the nonlinear remainder vanishes on
  $\mathcal{B} \times W$).

## Source correspondence

- `\label{sec:Ellipsoidal ROAs}`: `ellipsoidE1`, `ellipsoidD`, `ellipsoidK1`, `ellipsoidK2`,
  `ellipsoidC1`.
- `\label{thm:InitialEllipsoidalROA}`: `quadLyapunov_step_sub_le`, `quadLyapunov_step_le`,
  `isUniformlyLocallyLpStable_initialEllipsoidalROA`, `isSafeRobustROA_initialEllipsoidalROA`,
  `isSafeRobustROA_initialEllipsoidalROA_of_eta_zero`.
- `\label{eq:LyapunovFunctionDecreasing}`: `quadLyapunov_trajectory_le`,
  `norm_trajectory_le_initialEllipsoidalROA`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology Matrix MatrixOrder

namespace Papers.arxiv_2603_03082

/-! ### Ellipsoidal ROA Parameters, Trajectory Exponential Decay, and Main Certification -/

section InitialEllipsoidalROA

/-- Quadratic remainder coefficient
$e_1 = \frac{\|\,|P^{1/2}| \eta_{\mathcal{B}}\,\|^2}{4 \underline{\lambda}(P)}$. -/
def ellipsoidE1 {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (ηB : Fin n → ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ ^ 2 /
    (4 * hP.isHermitian.minEigenvalue)

theorem ellipsoidE1_def {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (ηB : Fin n → ℝ) :
    ellipsoidE1 P hP ηB =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ ^ 2 /
        (4 * hP.isHermitian.minEigenvalue) := by rfl

/-- Strict positivity `0 < ellipsoidE1 P hP ηB` whenever `ηB ≥ 0` and `ηB ≠ 0`. -/
theorem ellipsoidE1_pos {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0) :
    0 < ellipsoidE1 P hP ηB := by
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin n, ηB i₀ ≠ 0 := Function.ne_iff.mp hη_ne
  have hi₀_pos : 0 < ηB i₀ := lt_of_le_of_ne (hη_nonneg i₀) (Ne.symm hi₀_ne)
  have hdiag_pos : 0 < CFC.sqrt P i₀ i₀ := (posDef_cfcSqrt_of_posDef hP).diag_pos
  let v : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)
  have hv_pos : 0 < v.ofLp i₀ := by
    simp only [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matAbs_apply]
    have hterm : 0 < |CFC.sqrt P i₀ i₀| * ηB i₀ :=
      mul_pos (abs_pos.mpr hdiag_pos.ne') hi₀_pos
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg _) (hη_nonneg j))
        (Finset.mem_univ i₀))
  have hv_norm_pos : 0 < ‖v‖ := by
    have hle : |v.ofLp i₀| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i₀
    exact (abs_pos.mpr hv_pos.ne').trans_le hle
  rw [ellipsoidE1_def]
  exact div_pos (pow_pos hv_norm_pos 2) (by linarith [hP.minEigenvalue_pos])

/-- Stein margin parameter $d = \min_{i} \underline{\lambda}(Q_i) - \varepsilon$. -/
def ellipsoidD {n : ℕ} [NeZero n] {q : Type*} [Fintype q] [Nonempty q]
    {P : Matrix (Fin n) (Fin n) ℝ} {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) (ε : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue) - ε

theorem ellipsoidD_def {n : ℕ} [NeZero n] {q : Type*} [Fintype q] [Nonempty q]
    {P : Matrix (Fin n) (Fin n) ℝ} {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) (ε : ℝ) :
    ellipsoidD hQ ε =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (hQ i).isHermitian.minEigenvalue) - ε := by
  rfl

theorem ellipsoidD_pos {n : ℕ} [NeZero n] {q : Type*} [Fintype q] [Nonempty q]
    {P : Matrix (Fin n) (Fin n) ℝ} {A : q → Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef} {ε : ℝ}
    (hε : ε < Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (hQ i).isHermitian.minEigenvalue)) :
    0 < ellipsoidD hQ ε := by
  rw [ellipsoidD_def]; linarith

/-- Nonlinear decrease sublevel threshold
$k_1 = \left(\frac{-e_2 + \sqrt{e_2^2 + 4 e_1 d}}{2 e_1}\right)^2$. -/
def ellipsoidK1 (e₁ e₂ d : ℝ) : ℝ :=
  ((-e₂ + Real.sqrt (e₂ ^ 2 + 4 * e₁ * d)) / (2 * e₁)) ^ 2

theorem ellipsoidK1_def (e₁ e₂ d : ℝ) :
    ellipsoidK1 e₁ e₂ d = ((-e₂ + Real.sqrt (e₂ ^ 2 + 4 * e₁ * d)) / (2 * e₁)) ^ 2 := by rfl

/-- Strict positivity `0 < ellipsoidK1 e₁ e₂ d` for `0 < e₁`, `0 ≤ e₂`, and `0 < d`. -/
theorem ellipsoidK1_pos {e₁ e₂ d : ℝ} (he₁ : 0 < e₁) (he₂ : 0 ≤ e₂) (hd : 0 < d) :
    0 < ellipsoidK1 e₁ e₂ d := by
  have hlt : e₂ < Real.sqrt (e₂ ^ 2 + 4 * e₁ * d) := by
    nth_rw 1 [← Real.sqrt_sq he₂]
    exact Real.sqrt_lt_sqrt (sq_nonneg e₂) (by nlinarith)
  rw [ellipsoidK1_def]
  exact pow_pos (div_pos (by linarith) (by linarith)) 2

/-- Root-sublevel inequality: for `0 < e₁`, `0 ≤ e₂`, `0 ≤ d`, and `0 ≤ s ≤ ellipsoidK1 e₁ e₂ d`,
`e₂ * √s + e₁ * s - d ≤ 0`. -/
theorem quadratic_bound_of_le_ellipsoidK1 {e₁ e₂ d s : ℝ} (he₁ : 0 < e₁) (he₂ : 0 ≤ e₂)
    (hd : 0 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ ellipsoidK1 e₁ e₂ d) :
    e₂ * Real.sqrt s + e₁ * s - d ≤ 0 := by
  let disc : ℝ := e₂ ^ 2 + 4 * e₁ * d
  have hdisc_ge : e₂ ^ 2 ≤ disc := by dsimp [disc]; nlinarith
  have hnum_nonneg : 0 ≤ -e₂ + Real.sqrt disc := by
    have : e₂ ≤ Real.sqrt disc := by
      rw [← Real.sqrt_sq he₂]
      exact Real.sqrt_le_sqrt hdisc_ge
    linarith
  let r : ℝ := (-e₂ + Real.sqrt disc) / (2 * e₁)
  have hr_nonneg : 0 ≤ r := div_nonneg hnum_nonneg (by linarith)
  have hu_le_r : Real.sqrt s ≤ r := by
    have h := Real.sqrt_le_sqrt hs
    rwa [ellipsoidK1_def, Real.sqrt_sq hr_nonneg] at h
  have hr_eq : 2 * e₁ * r + e₂ = Real.sqrt disc := by
    dsimp [r]
    have h2e₁ : 2 * e₁ ≠ 0 := by linarith
    field_simp [h2e₁]
    ring
  have hr_quad : e₂ * r + e₁ * r ^ 2 - d = 0 := by
    have hsq : (2 * e₁ * r + e₂) ^ 2 = disc := by
      rw [hr_eq, Real.sq_sqrt (le_trans (sq_nonneg e₂) hdisc_ge)]
    dsimp [disc] at hsq
    nlinarith
  have hs_eq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs0
  have hsq_le : (Real.sqrt s) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg s) hu_le_r 2
  nlinarith

/-- Box-containment sublevel threshold
$k_2 = \min_{i} \frac{R_{\mathcal{B}, i}^2}{P^{-1}_{i, i}}$. -/
def ellipsoidK2 {n : ℕ} [NeZero n] (RB : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (RB i) ^ 2 / P⁻¹ i i)

theorem ellipsoidK2_def {n : ℕ} [NeZero n] (RB : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidK2 RB P =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (RB i) ^ 2 / P⁻¹ i i) := by rfl

/-- Strict positivity `0 < ellipsoidK2 RB P` when `P` is positive definite and `∀ i, 0 < RB i`. -/
theorem ellipsoidK2_pos {n : ℕ} [NeZero n] {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 < RB i)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) : 0 < ellipsoidK2 RB P := by
  rw [ellipsoidK2_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (pow_pos (hRB i) 2) (diag_inv_pos_of_posDef hP i)

/-- Every point of the sublevel ellipsoid
`ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P)` lies inside the
hyper-rectangle `euclidHyperRect RB`. -/
theorem sublevelSet_ellipsoidK2_subset_euclidHyperRect {n : ℕ} [NeZero n] {RB : Fin n → ℝ}
    (hRB : ∀ i : Fin n, 0 ≤ RB i) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P) ⊆ euclidHyperRect RB := by
  intro x hx
  rw [ProbabilityTheory.mem_sublevelSet_iff] at hx
  rw [mem_euclidHyperRect_iff_abs_le]
  intro i
  have hle_i : quadLyapunov P x ≤ (RB i) ^ 2 / P⁻¹ i i :=
    hx.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hdiag_pos : 0 < P⁻¹ i i := diag_inv_pos_of_posDef hP i
  have hmul : P⁻¹ i i * quadLyapunov P x ≤ (RB i) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hle_i hdiag_pos.le
    rwa [mul_div_cancel₀ _ hdiag_pos.ne'] at this
  have hsq : (x.ofLp i) ^ 2 ≤ (RB i) ^ 2 :=
    (sq_ofLp_le_diag_inv_mul_quadLyapunov hP x i).trans hmul
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (hRB i)] at hsqrt

/-- Combined ellipsoidal ROA threshold $c_1 = \min\{k_1, k_2\}$. -/
def ellipsoidC1 (k₁ k₂ : ℝ) : ℝ := min k₁ k₂

theorem ellipsoidC1_def (k₁ k₂ : ℝ) : ellipsoidC1 k₁ k₂ = min k₁ k₂ := by rfl

theorem ellipsoidC1_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) : 0 < ellipsoidC1 k₁ k₂ := by
  exact lt_min hk₁ hk₂

private lemma quadLyapunov_add_sub_quadLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (M : Matrix (Fin n) (Fin n) ℝ) (x h : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x + h) - quadLyapunov P x =
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Mᵀ * P * M - P) x) +
        2 * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P h) +
        quadLyapunov P h := by
  have hPsymm : Pᵀ = P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  rw [quadLyapunov_def, quadLyapunov_def, quadLyapunov_def, map_add, inner_add_left,
    inner_add_right, inner_add_right]
  have h1 :
      inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)) -
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P x) =
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Mᵀ * P * M - P) x) := by
    rw [map_sub, sub_apply, inner_sub_right]
    congr 1
    rw [inner_toEuclideanCLM_transpose, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
      ← map_mul, Matrix.mul_assoc]
  have h2 :
      inner ℝ h (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)) =
        inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P h) := by
    rw [real_inner_comm, inner_toEuclideanCLM_transpose, hPsymm]
  linarith

private lemma two_mul_inner_cross_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (M : Matrix (Fin n) (Fin n) ℝ) {x h : EuclideanSpace ℝ (Fin n)} {ηB : Fin n → ℝ}
    (hh : ∀ i : Fin n, |h.ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i) :
    2 * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P h) ≤
      Real.sqrt (quadLyapunov P x) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P * M * (CFC.sqrt P)⁻¹)‖ *
        ‖x‖ ^ 2 := by
  let S := CFC.sqrt P
  let SM := S * M * S⁻¹
  have hrewrite :
      inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P h) =
        inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) SM
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) S x))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) S h) := by
    dsimp [S, SM]
    nth_rw 1 [← cfcSqrt_mul_self_of_posDef hP]
    rw [map_mul, mul_apply_eq_comp, inner_toEuclideanCLM_right, transpose_cfcSqrt P]
    congr 1
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    congr 2
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cfcSqrt_of_posDef hP, map_one, one_apply_eq_self]
  let u := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) SM
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) S x)
  let v := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) S h
  have hleft : ‖u‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) SM‖ *
      Real.sqrt (quadLyapunov P x) := by
    dsimp [u, S]
    rw [← norm_cfcSqrt_eq_sqrt_quadLyapunov hP x]
    exact ContinuousLinearMap.le_opNorm _ _
  have hright : ‖v‖ ≤ (‖x‖ ^ 2 / 2) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs S) (WithLp.toLp 2 ηB)‖ :=
    norm_toEuclideanCLM_le_of_abs_le S (div_nonneg (sq_nonneg _) zero_le_two) hh
  rw [hrewrite]
  change 2 * inner ℝ u v ≤ _
  calc
    2 * inner ℝ u v ≤ 2 * (‖u‖ * ‖v‖) := by linarith [real_inner_le_norm u v]
    _ ≤ 2 * ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) SM‖ * Real.sqrt (quadLyapunov P x)) *
        ((‖x‖ ^ 2 / 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs S) (WithLp.toLp 2 ηB)‖)) := by
      gcongr
    _ = Real.sqrt (quadLyapunov P x) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs S) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) SM‖ * ‖x‖ ^ 2 := by ring

private lemma quadLyapunov_remainder_le {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x h : EuclideanSpace ℝ (Fin n)} {ηB : Fin n → ℝ}
    (hh : ∀ i : Fin n, |h.ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i) :
    quadLyapunov P h ≤ ellipsoidE1 P hP ηB * ‖x‖ ^ 2 * quadLyapunov P x := by
  let a := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖
  have hright : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P) h‖ ≤
      (‖x‖ ^ 2 / 2) * a :=
    norm_toEuclideanCLM_le_of_abs_le (CFC.sqrt P) (div_nonneg (sq_nonneg _) zero_le_two) hh
  have hsq : quadLyapunov P h ≤ a ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2) / 4 := by
    rw [quadLyapunov_eq_norm_cfcSqrt_sq hP]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hright 2
    linarith [show ((‖x‖ ^ 2 / 2) * a) ^ 2 = a ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2) / 4 by ring]
  have hlam_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hx_le : ‖x‖ ^ 2 ≤ quadLyapunov P x / hP.isHermitian.minEigenvalue :=
    (le_div_iff₀' hlam_pos).mpr (minEigenvalue_mul_norm_sq_le_quadLyapunov hP x)
  calc
    quadLyapunov P h ≤ a ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2) / 4 := hsq
    _ ≤ a ^ 2 * (‖x‖ ^ 2 * (quadLyapunov P x / hP.isHermitian.minEigenvalue)) / 4 := by gcongr
    _ = ellipsoidE1 P hP ηB * ‖x‖ ^ 2 * quadLyapunov P x := by
      rw [ellipsoidE1_def]
      dsimp [a]
      ring

/-- One-step quadratic Lyapunov difference bound $\nu(f(x, w)) - \nu(x) \le -\varepsilon \|x\|^2$
across the ellipsoidal sublevel set $\mathbb{E}_{c_1}$. -/
theorem quadLyapunov_step_sub_le {n : ℕ} [NeZero n] {F : Type*} {q : Type*} [Fintype q]
    [Nonempty q] {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 ≤ RB i)
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ}
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P)
      (ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)))
    {w : F} (hw : w ∈ W) :
    quadLyapunov P (f (x, w)) - quadLyapunov P x ≤ -ε * ‖x‖ ^ 2 := by
  rw [ProbabilityTheory.mem_sublevelSet_iff, ellipsoidC1_def] at hx
  have hx_k1 : quadLyapunov P x ≤ ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε) :=
    hx.trans (min_le_left _ _)
  have hx_k2 : quadLyapunov P x ≤ ellipsoidK2 RB P := hx.trans (min_le_right _ _)
  have hxB : x ∈ euclidHyperRect RB :=
    sublevelSet_ellipsoidK2_subset_euclidHyperRect hRB hP
      (ProbabilityTheory.mem_sublevelSet_iff.mpr hx_k2)
  rw [apply_eq_jacobianAtOrigin_add_nonlinearRemainder f x w, quadLyapunov_add_sub_quadLyapunov hP]
  have hstein := steinQuadratic_le_of_mem_convexHull hP hQ (hjac w hw) x
  have hcross := two_mul_inner_cross_le hP (jacobianAtOrigin f w) (hrem x hxB w hw)
  have hquad := quadLyapunov_remainder_le hP (hrem x hxB w hw)
  have hcross_e2 :
      Real.sqrt (quadLyapunov P x) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ * ‖x‖ ^ 2 ≤
        e₂ * Real.sqrt (quadLyapunov P x) * ‖x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (he₂_bound w hw) (Real.sqrt_nonneg (quadLyapunov P x))
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    linarith
  have he1_pos : 0 < ellipsoidE1 P hP ηB := ellipsoidE1_pos P hP hη_nonneg hη_ne
  have hd_pos : 0 < ellipsoidD hQ ε := ellipsoidD_pos hε_lt_Q
  have hpoly : e₂ * Real.sqrt (quadLyapunov P x) + ellipsoidE1 P hP ηB * quadLyapunov P x -
      ellipsoidD hQ ε ≤ 0 :=
    quadratic_bound_of_le_ellipsoidK1 he1_pos he₂_nonneg hd_pos.le
      (quadLyapunov_nonneg_of_posDef hP x) hx_k1
  have hpoly_x := mul_nonpos_of_nonpos_of_nonneg hpoly (sq_nonneg ‖x‖)
  rw [ellipsoidD_def] at hpoly_x
  linarith

/-- One-step multiplicative contraction
$\nu(f(x, w)) \le \left(1 - \frac{\varepsilon}{\overline{\lambda}(P)}\right) \nu(x)$ across
$\mathbb{E}_{c_1}$. -/
theorem quadLyapunov_step_le {n : ℕ} [NeZero n] {F : Type*} {q : Type*} [Fintype q]
    [Nonempty q] {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 ≤ RB i)
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P)
      (ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)))
    {w : F} (hw : w ∈ W) :
    quadLyapunov P (f (x, w)) ≤ (1 - ε / hP.isHermitian.maxEigenvalue) * quadLyapunov P x := by
  have hsub := quadLyapunov_step_sub_le hRB hη_nonneg hη_ne hrem hjac hP hQ hε_lt_Q he₂_nonneg
    he₂_bound hx hw
  have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
  have hν_div : quadLyapunov P x / hP.isHermitian.maxEigenvalue ≤ ‖x‖ ^ 2 :=
    (div_le_iff₀' hlamMax_pos).mpr (quadLyapunov_le_maxEigenvalue_mul_norm_sq hP x)
  have hmul : ε * (quadLyapunov P x / hP.isHermitian.maxEigenvalue) ≤ ε * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hν_div hε_pos.le
  linarith [show (1 - ε / hP.isHermitian.maxEigenvalue) * quadLyapunov P x =
    quadLyapunov P x - ε * (quadLyapunov P x / hP.isHermitian.maxEigenvalue) by ring]

/-- Multi-step trajectory invariance and exponential Lyapunov decay
$\nu(\varphi_x^{\pi}(j)) \le \left(1 - \frac{\varepsilon}{\overline{\lambda}(P)}\right)^j \nu(x)$
for every $x \in \mathbb{E}_{c_1}$ and admissible disturbance sequence $\pi$. -/
theorem quadLyapunov_trajectory_le {n : ℕ} [NeZero n] {F : Type*} {q : Type*} [Fintype q]
    [Nonempty q] {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 ≤ RB i)
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    (hε_lt_P : ε < hP.isHermitian.maxEigenvalue)
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P)
      (ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)))
    {π : ℕ → F} (hπ : IsAdmissibleDisturbance W π) (j : ℕ) :
    trajectory f x π j ∈ ProbabilityTheory.sublevelSet (quadLyapunov P)
        (ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε))
          (ellipsoidK2 RB P)) ∧
      quadLyapunov P (trajectory f x π j) ≤
        (1 - ε / hP.isHermitian.maxEigenvalue) ^ j * quadLyapunov P x := by
  let ρ : ℝ := 1 - ε / hP.isHermitian.maxEigenvalue
  have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]; linarith [(div_lt_one hlamMax_pos).mpr hε_lt_P]
  have hρ_le_one : ρ ≤ 1 := by
    dsimp [ρ]; linarith [div_pos hε_pos hlamMax_pos]
  induction j with
  | zero => simpa only [trajectory_zero, pow_zero, one_mul] using ⟨hx, le_rfl⟩
  | succ j ih =>
    obtain ⟨hmem_j, hle_j⟩ := ih
    have hw_j : π j ∈ W := (isAdmissibleDisturbance_def W π).mp hπ j
    have hstep := quadLyapunov_step_le hRB hη_nonneg hη_ne hrem hjac hP hQ hε_pos hε_lt_Q
      he₂_nonneg he₂_bound hmem_j hw_j
    have hdecay : quadLyapunov P (trajectory f x π (j + 1)) ≤ ρ ^ (j + 1) * quadLyapunov P x := by
      rw [trajectory_succ]
      calc
        quadLyapunov P (f (trajectory f x π j, π j)) ≤
            ρ * quadLyapunov P (trajectory f x π j) := hstep
        _ ≤ ρ * (ρ ^ j * quadLyapunov P x) := mul_le_mul_of_nonneg_left hle_j hρ_nonneg
        _ = ρ ^ (j + 1) * quadLyapunov P x := by rw [pow_succ', mul_assoc]
    refine ⟨?_, hdecay⟩
    rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
    exact hdecay.trans
      ((mul_le_of_le_one_left (quadLyapunov_nonneg_of_posDef hP x)
        (pow_le_one₀ hρ_nonneg hρ_le_one)).trans hx)

private lemma real_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    Real.sqrt (x ^ j) = (Real.sqrt x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx j), ih, pow_succ]

/-- Euclidean state-norm exponential decay bound along trajectories starting in
$\mathbb{E}_{c_1}$. -/
theorem norm_trajectory_le_initialEllipsoidalROA {n : ℕ} [NeZero n] {F : Type*} {q : Type*}
    [Fintype q] [Nonempty q] {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 ≤ RB i)
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    (hε_lt_P : ε < hP.isHermitian.maxEigenvalue)
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P)
      (ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)))
    {π : ℕ → F} (hπ : IsAdmissibleDisturbance W π) (j : ℕ) :
    ‖trajectory f x π j‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        (Real.sqrt (1 - ε / hP.isHermitian.maxEigenvalue)) ^ j * ‖x‖ := by
  have htraj := (quadLyapunov_trajectory_le hRB hη_nonneg hη_ne hrem hjac hP hQ hε_pos hε_lt_Q
    hε_lt_P he₂_nonneg he₂_bound hx hπ j).2
  have hlamMin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
  have hρ_nonneg : 0 ≤ 1 - ε / hP.isHermitian.maxEigenvalue := by
    linarith [(div_lt_one hlamMax_pos).mpr hε_lt_P]
  have hsq : ‖trajectory f x π j‖ ^ 2 ≤
      (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        (1 - ε / hP.isHermitian.maxEigenvalue) ^ j * ‖x‖ ^ 2 := by
    have hlow := minEigenvalue_mul_norm_sq_le_quadLyapunov hP (trajectory f x π j)
    have hup := quadLyapunov_le_maxEigenvalue_mul_norm_sq hP x
    have h1 : hP.isHermitian.minEigenvalue * ‖trajectory f x π j‖ ^ 2 ≤
        (1 - ε / hP.isHermitian.maxEigenvalue) ^ j *
          (hP.isHermitian.maxEigenvalue * ‖x‖ ^ 2) :=
      hlow.trans (htraj.trans (mul_le_mul_of_nonneg_left hup (pow_nonneg hρ_nonneg j)))
    rw [← le_div_iff₀' hlamMin_pos] at h1
    exact h1.trans_eq (by ring)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (mul_nonneg (div_nonneg hlamMax_pos.le hlamMin_pos.le) (pow_nonneg hρ_nonneg j)),
    Real.sqrt_mul (div_nonneg hlamMax_pos.le hlamMin_pos.le),
    real_sqrt_pow hρ_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Uniform local $\ell_p$ stability (for every exponent `0 < p`) of the origin equilibrium `{0}`
within `Xcal` under the ellipsoidal Lyapunov conditions. -/
theorem isUniformlyLocallyLpStable_initialEllipsoidalROA {n : ℕ} [NeZero n] {F : Type*}
    {q : Type*} [Fintype q] [Nonempty q] {RB : Fin n → ℝ}
    {Xcal : Set (EuclideanSpace ℝ (Fin n))}
    (hRB_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclidHyperRect RB))
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    (hε_lt_P : ε < hP.isHermitian.maxEigenvalue)
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂)
    {p : ℝ} (hp : 0 < p) :
    IsUniformlyLocallyLpStable f W Xcal {(0 : EuclideanSpace ℝ (Fin n))} p := by
  have hRB_pos : ∀ i : Fin n, 0 < RB i := zero_mem_interior_euclidHyperRect_iff.mp hRB_int
  have hRB_nonneg : ∀ i : Fin n, 0 ≤ RB i := fun i ↦ (hRB_pos i).le
  let c₁ : ℝ :=
    ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)
  have hc₁_pos : 0 < c₁ :=
    ellipsoidC1_pos
      (ellipsoidK1_pos (ellipsoidE1_pos P hP hη_nonneg hη_ne) he₂_nonneg
        (ellipsoidD_pos hε_lt_Q))
      (ellipsoidK2_pos hRB_pos hP)
  have hlamMin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
  let r : ℝ := Real.sqrt (c₁ / hP.isHermitian.maxEigenvalue)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc₁_pos hlamMax_pos)
  let M : ℝ := Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue)
  have hM_ge : 1 ≤ M :=
    Real.one_le_sqrt.mpr
      ((one_le_div hlamMin_pos).mpr hP.isHermitian.minEigenvalue_le_maxEigenvalue)
  let b : ℝ := Real.sqrt (1 - ε / hP.isHermitian.maxEigenvalue)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : b < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith [div_pos hε_pos hlamMax_pos])
  refine isUniformlyLocallyLpStable_of_expDecay hr_pos hM_ge hp hb0 hb1 ?_
  intro x _ hx_dist π hπ k
  rw [Metric.infDist_singleton, dist_zero_right] at hx_dist ⊢
  have hx_mem : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P) c₁ := by
    rw [ProbabilityTheory.mem_sublevelSet_iff]
    have hsq : ‖x‖ ^ 2 ≤ c₁ / hP.isHermitian.maxEigenvalue := by
      have hpow := pow_le_pow_left₀ (norm_nonneg x) hx_dist 2
      rwa [Real.sq_sqrt (div_nonneg hc₁_pos.le hlamMax_pos.le)] at hpow
    calc
      quadLyapunov P x ≤ hP.isHermitian.maxEigenvalue * ‖x‖ ^ 2 :=
        quadLyapunov_le_maxEigenvalue_mul_norm_sq hP x
      _ ≤ hP.isHermitian.maxEigenvalue * (c₁ / hP.isHermitian.maxEigenvalue) :=
        mul_le_mul_of_nonneg_left hsq hlamMax_pos.le
      _ = c₁ := mul_div_cancel₀ c₁ hlamMax_pos.ne'
  have htraj := norm_trajectory_le_initialEllipsoidalROA hRB_nonneg hη_nonneg hη_ne hrem hjac
    hP hQ hε_pos hε_lt_Q hε_lt_P he₂_nonneg he₂_bound hx_mem hπ k
  rw [Metric.infDist_singleton, dist_zero_right, expDecayRate_def]
  exact htraj.trans_eq (by dsimp [M, b]; ring)

/-- Initial ellipsoidal safe robust region of attraction certification: the sublevel ellipsoid
$\mathbb{E}_{c_1} = \{x \in \mathbb{R}^n : x^{\top} P x \le c_1\}$ has strictly positive threshold
$c_1 > 0$, is contained in the hyper-rectangle $\mathcal{B} \subseteq \mathcal{X} \cap
\mathbb{X}_v$, and is both a `IsSafeRobustROA` and an `IsInitialSublevelROA` to $\{0\}$. -/
theorem isSafeRobustROA_initialEllipsoidalROA {n : ℕ} [NeZero n] {F : Type*} {q : Type*}
    [Fintype q] [Nonempty q] {RB : Fin n → ℝ} {Xcal Xv : Set (EuclideanSpace ℝ (Fin n))}
    (hB_sub : euclidHyperRect RB ⊆ Xcal ∩ Xv)
    (hRB_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclidHyperRect RB))
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    {ηB : Fin n → ℝ} (hη_nonneg : ∀ i : Fin n, 0 ≤ ηB i) (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt_Q :
      ε < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue))
    (hε_lt_P : ε < hP.isHermitian.maxEigenvalue)
    {e₂ : ℝ} (he₂_nonneg : 0 ≤ e₂)
    (he₂_bound : ∀ w ∈ W,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs (CFC.sqrt P)) (WithLp.toLp 2 ηB)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (CFC.sqrt P * jacobianAtOrigin f w * (CFC.sqrt P)⁻¹)‖ ≤ e₂) :
    let c₁ :=
      ellipsoidC1 (ellipsoidK1 (ellipsoidE1 P hP ηB) e₂ (ellipsoidD hQ ε)) (ellipsoidK2 RB P)
    0 < c₁ ∧
      ProbabilityTheory.sublevelSet (quadLyapunov P) c₁ ⊆ euclidHyperRect RB ∧
      IsSafeRobustROA f W Xcal {(0 : EuclideanSpace ℝ (Fin n))}
        (ProbabilityTheory.sublevelSet (quadLyapunov P) c₁) ∧
      IsInitialSublevelROA f W Xcal Xv {(0 : EuclideanSpace ℝ (Fin n))} (quadLyapunov P) c₁ := by
  intro c₁
  have hRB_pos : ∀ i : Fin n, 0 < RB i := zero_mem_interior_euclidHyperRect_iff.mp hRB_int
  have hRB_nonneg : ∀ i : Fin n, 0 ≤ RB i := fun i ↦ (hRB_pos i).le
  have hc₁_pos : 0 < c₁ :=
    ellipsoidC1_pos
      (ellipsoidK1_pos (ellipsoidE1_pos P hP hη_nonneg hη_ne) he₂_nonneg
        (ellipsoidD_pos hε_lt_Q))
      (ellipsoidK2_pos hRB_pos hP)
  have hsub_B : ProbabilityTheory.sublevelSet (quadLyapunov P) c₁ ⊆ euclidHyperRect RB :=
    (ProbabilityTheory.sublevelSet_mono (quadLyapunov P) (min_le_right _ _)).trans
      (sublevelSet_ellipsoidK2_subset_euclidHyperRect hRB_nonneg hP)
  have hroa : IsSafeRobustROA f W Xcal {(0 : EuclideanSpace ℝ (Fin n))}
      (ProbabilityTheory.sublevelSet (quadLyapunov P) c₁) := by
    rw [isSafeRobustROA_def]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_safeRobustDOA]
      intro π hπ
      have htraj := fun j ↦ quadLyapunov_trajectory_le hRB_nonneg hη_nonneg hη_ne hrem hjac hP
        hQ hε_pos hε_lt_Q hε_lt_P he₂_nonneg he₂_bound hx hπ j
      refine ⟨fun j ↦ (hB_sub (hsub_B (htraj j).1)).1, ?_⟩
      have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
      let b : ℝ := Real.sqrt (1 - ε / hP.isHermitian.maxEigenvalue)
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb1 : b < 1 :=
        (Real.sqrt_lt' zero_lt_one).mpr (by linarith [div_pos hε_pos hlamMax_pos])
      let C : ℝ :=
        Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) * ‖x‖
      have htend_upper : Filter.Tendsto (fun j : ℕ ↦ C * b ^ j) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper
        (fun _ ↦ Metric.infDist_nonneg) fun j ↦ ?_
      rw [Metric.infDist_singleton, dist_zero_right]
      have hnorm_j := norm_trajectory_le_initialEllipsoidalROA hRB_nonneg hη_nonneg hη_ne hrem
        hjac hP hQ hε_pos hε_lt_Q hε_lt_P he₂_nonneg he₂_bound hx hπ j
      exact hnorm_j.trans_eq (by dsimp [C, b]; ring)
    · rw [Set.singleton_subset_iff, ProbabilityTheory.mem_sublevelSet_iff, quadLyapunov_zero]
      exact hc₁_pos.le
    · intro x hx w hw
      have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
      have hρ_le_one : 1 - ε / hP.isHermitian.maxEigenvalue ≤ 1 := by
        linarith [div_pos hε_pos hlamMax_pos]
      have hstep := quadLyapunov_step_le hRB_nonneg hη_nonneg hη_ne hrem hjac hP hQ hε_pos
        hε_lt_Q he₂_nonneg he₂_bound hx hw
      rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
      exact hstep.trans
        ((mul_le_of_le_one_left (quadLyapunov_nonneg_of_posDef hP x) hρ_le_one).trans hx)
  exact ⟨hc₁_pos, hsub_B, hroa, (isInitialSublevelROA_def _ _ _ _ _ _ _).mpr
    ⟨hsub_B.trans hB_sub, hroa⟩⟩

/-- Companion certification for the linear/zero-remainder regime (`ηB = 0`, i.e.,
`nonlinearRemainder f x w = 0` on `euclidHyperRect RB ×ˢ W`), where the box-containment threshold
`ellipsoidK2 RB P` alone certifies
`ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P)` without dividing by `e₁`. -/
theorem isSafeRobustROA_initialEllipsoidalROA_of_eta_zero {n : ℕ} [NeZero n] {F : Type*}
    {q : Type*} [Finite q] [Nonempty q] {RB : Fin n → ℝ}
    {Xcal Xv : Set (EuclideanSpace ℝ (Fin n))} (hB_sub : euclidHyperRect RB ⊆ Xcal ∩ Xv)
    (hRB_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclidHyperRect RB))
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F}
    (hrem_zero : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, nonlinearRemainder f x w = 0)
    {A : q → Matrix (Fin n) (Fin n) ℝ}
    (hjac : ∀ w ∈ W, jacobianAtOrigin f w ∈ convexHull ℝ (Set.range A))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef) :
    0 < ellipsoidK2 RB P ∧
      ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P) ⊆ euclidHyperRect RB ∧
      IsSafeRobustROA f W Xcal {(0 : EuclideanSpace ℝ (Fin n))}
        (ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P)) ∧
      IsInitialSublevelROA f W Xcal Xv {(0 : EuclideanSpace ℝ (Fin n))} (quadLyapunov P)
        (ellipsoidK2 RB P) := by
  let _ := Fintype.ofFinite q
  have hRB_pos : ∀ i : Fin n, 0 < RB i := zero_mem_interior_euclidHyperRect_iff.mp hRB_int
  have hRB_nonneg : ∀ i : Fin n, 0 ≤ RB i := fun i ↦ (hRB_pos i).le
  have hk₂_pos : 0 < ellipsoidK2 RB P := ellipsoidK2_pos hRB_pos hP
  have hsub_B :
      ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P) ⊆ euclidHyperRect RB :=
    sublevelSet_ellipsoidK2_subset_euclidHyperRect hRB_nonneg hP
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (hQ i).isHermitian.minEigenvalue)
  have hμ_pos : 0 < μ := by
    dsimp [μ]; rw [Finset.lt_inf'_iff]; exact fun i _ ↦ (hQ i).minEigenvalue_pos
  let ε : ℝ := min μ hP.isHermitian.maxEigenvalue / 2
  have hlamMax_pos : 0 < hP.isHermitian.maxEigenvalue := maxEigenvalue_pos_of_posDef hP
  have hε_pos : 0 < ε := half_pos (lt_min hμ_pos hlamMax_pos)
  have hε_le_μ : ε ≤ μ := (half_lt_self (lt_min hμ_pos hlamMax_pos)).le.trans (min_le_left _ _)
  have hε_lt_P : ε < hP.isHermitian.maxEigenvalue :=
    (half_lt_self (lt_min hμ_pos hlamMax_pos)).trans_le (min_le_right _ _)
  let ρ : ℝ := 1 - ε / hP.isHermitian.maxEigenvalue
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; linarith [(div_lt_one hlamMax_pos).mpr hε_lt_P]
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith [div_pos hε_pos hlamMax_pos]
  have hstep :
      ∀ x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P), ∀ w ∈ W,
        quadLyapunov P (f (x, w)) ≤ ρ * quadLyapunov P x := by
    intro x hx w hw
    have hxB : x ∈ euclidHyperRect RB := hsub_B hx
    have hf_eq :
        f (x, w) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (jacobianAtOrigin f w) x := by
      rw [apply_eq_jacobianAtOrigin_add_nonlinearRemainder f x w, hrem_zero x hxB w hw, add_zero]
    have hdiff :
        quadLyapunov P (f (x, w)) - quadLyapunov P x =
          inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
            ((jacobianAtOrigin f w)ᵀ * P * jacobianAtOrigin f w - P) x) := by
      have h0 := quadLyapunov_add_sub_quadLyapunov hP (jacobianAtOrigin f w) x 0
      simpa only [add_zero, map_zero, inner_zero_right, mul_zero, quadLyapunov_zero, hf_eq]
        using h0
    have hstein := steinQuadratic_le_of_mem_convexHull hP hQ (hjac w hw) x
    have hμ_x : ε * ‖x‖ ^ 2 ≤ μ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hε_le_μ (sq_nonneg _)
    have hν_div : quadLyapunov P x / hP.isHermitian.maxEigenvalue ≤ ‖x‖ ^ 2 :=
      (div_le_iff₀' hlamMax_pos).mpr (quadLyapunov_le_maxEigenvalue_mul_norm_sq hP x)
    have hε_ν : ε * (quadLyapunov P x / hP.isHermitian.maxEigenvalue) ≤ ε * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hν_div hε_pos.le
    linarith [show ρ * quadLyapunov P x =
      quadLyapunov P x - ε * (quadLyapunov P x / hP.isHermitian.maxEigenvalue) by
        dsimp [ρ]; ring]
  have htraj :
      ∀ x ∈ ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P), ∀ π : ℕ → F,
        IsAdmissibleDisturbance W π → ∀ j : ℕ,
          trajectory f x π j ∈
              ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P) ∧
            quadLyapunov P (trajectory f x π j) ≤ ρ ^ j * quadLyapunov P x := by
    intro x hx π hπ j
    induction j with
    | zero => simpa only [trajectory_zero, pow_zero, one_mul] using ⟨hx, le_rfl⟩
    | succ j ih =>
      obtain ⟨hmem_j, hle_j⟩ := ih
      have hw_j : π j ∈ W := (isAdmissibleDisturbance_def W π).mp hπ j
      have hdecay :
          quadLyapunov P (trajectory f x π (j + 1)) ≤ ρ ^ (j + 1) * quadLyapunov P x := by
        rw [trajectory_succ]
        calc
          quadLyapunov P (f (trajectory f x π j, π j)) ≤
              ρ * quadLyapunov P (trajectory f x π j) := hstep _ hmem_j _ hw_j
          _ ≤ ρ * (ρ ^ j * quadLyapunov P x) := mul_le_mul_of_nonneg_left hle_j hρ_nonneg
          _ = ρ ^ (j + 1) * quadLyapunov P x := by rw [pow_succ', mul_assoc]
      refine ⟨?_, hdecay⟩
      rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
      exact hdecay.trans
        ((mul_le_of_le_one_left (quadLyapunov_nonneg_of_posDef hP x)
          (pow_le_one₀ hρ_nonneg hρ_lt_one.le)).trans hx)
  have hroa : IsSafeRobustROA f W Xcal {(0 : EuclideanSpace ℝ (Fin n))}
      (ProbabilityTheory.sublevelSet (quadLyapunov P) (ellipsoidK2 RB P)) := by
    rw [isSafeRobustROA_def]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_safeRobustDOA]
      intro π hπ
      refine ⟨fun j ↦ (hB_sub (hsub_B (htraj x hx π hπ j).1)).1, ?_⟩
      have hlamMin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
      let C : ℝ := Real.sqrt (quadLyapunov P x / hP.isHermitian.minEigenvalue)
      let b : ℝ := Real.sqrt ρ
      have hb1 : b < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      have htend_upper : Filter.Tendsto (fun j : ℕ ↦ C * b ^ j) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hb1).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper
        (fun _ ↦ Metric.infDist_nonneg) fun j ↦ ?_
      rw [Metric.infDist_singleton, dist_zero_right]
      have hlow := minEigenvalue_mul_norm_sq_le_quadLyapunov hP (trajectory f x π j)
      have hsq : ‖trajectory f x π j‖ ^ 2 ≤
          (quadLyapunov P x / hP.isHermitian.minEigenvalue) * ρ ^ j := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hlamMin_pos]
        exact hlow.trans ((htraj x hx π hπ j).2.trans_eq (by ring))
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (div_nonneg (quadLyapunov_nonneg_of_posDef hP x) hlamMin_pos.le),
        real_sqrt_pow hρ_nonneg] at hsqrt
    · rw [Set.singleton_subset_iff, ProbabilityTheory.mem_sublevelSet_iff, quadLyapunov_zero]
      exact hk₂_pos.le
    · intro x hx w hw
      have h1 := hstep x hx w hw
      rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
      exact h1.trans
        ((mul_le_of_le_one_left (quadLyapunov_nonneg_of_posDef hP x) hρ_lt_one.le).trans hx)
  exact ⟨hk₂_pos, hsub_B, hroa, (isInitialSublevelROA_def _ _ _ _ _ _ _).mpr
    ⟨hsub_B.trans hB_sub, hroa⟩⟩

end InitialEllipsoidalROA

end Papers.arxiv_2603_03082

end
