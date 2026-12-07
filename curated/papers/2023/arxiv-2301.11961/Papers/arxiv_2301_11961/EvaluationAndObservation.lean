module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2301_11961.StateSpaceModels

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Evaluation Metrics and Coordinate Observation Operators

Formalizes the state-space evaluation metrics and
full/partial
coordinate observation operators (`\label{ssec:L63}`, line 557) of Yuming Chen, Daniel Sanz-Alonso,
and Rebecca Willett, *Reduced-Order Autodifferentiable Ensemble Kalman Filters*
(`ROAD-EnKF.tex`, Section 5):
1. **Evaluation metrics**: burn-in horizon `defaultBurnIn`, reconstruction error
   `reconstructionRMSE`, and lead-time forecast error `forecastRMSE` built from
   `ProbabilityTheory.ensembleMean`, with coordinatewise square-sum identities, denominator
   positivity guards, exact zero characterizations, and $L^2$ Minkowski triangle inequalities.
2. **Coordinate observation operators**: `fullObsMatrix` ($I_{d_u}$) and `partialObsMatrix`
   (coordinate submatrix of $I_{d_u}$ selected without replacement via `emb : dy ↪ du`),
   row-orthonormality $H H^\top = I_{d_y}$, full row rank `Fintype.card dy`, and nontrivial
   unobserved kernel whenever `Fintype.card dy < Fintype.card du`.

## Main declarations

- Evaluation metrics: `Papers.arxiv_2301_11961.defaultBurnIn`,
  `Papers.arxiv_2301_11961.defaultBurnIn_lt`,
  `Papers.arxiv_2301_11961.reconstructionRMSE`,
  `Papers.arxiv_2301_11961.reconstructionRMSE_eq_sqrt_coord_sum`,
  `Papers.arxiv_2301_11961.reconstructionRMSE_denom_pos`,
  `Papers.arxiv_2301_11961.reconstructionRMSE_nonneg`,
  `Papers.arxiv_2301_11961.reconstructionRMSE_eq_zero_iff`,
  `Papers.arxiv_2301_11961.reconstructionRMSE_triangle`,
  `Papers.arxiv_2301_11961.forecastRMSE`,
  `Papers.arxiv_2301_11961.forecastRMSE_eq_sqrt_coord_sum`,
  `Papers.arxiv_2301_11961.forecastRMSE_denom_pos`,
  `Papers.arxiv_2301_11961.forecastRMSE_nonneg`,
  `Papers.arxiv_2301_11961.forecastRMSE_eq_zero_iff`,
  `Papers.arxiv_2301_11961.forecastRMSE_triangle`.
- Coordinate observation matrices: `Papers.arxiv_2301_11961.fullObsMatrix`,
  `Papers.arxiv_2301_11961.partialObsMatrix`,
  `Papers.arxiv_2301_11961.partialObsMatrix_mulVec`,
  `Papers.arxiv_2301_11961.toEuclideanLin_partialObsMatrix`,
  `Papers.arxiv_2301_11961.partialObsMatrix_mul_transpose`,
  `Papers.arxiv_2301_11961.surjective_partialObsMatrix_mulVecLin`,
  `Papers.arxiv_2301_11961.rank_partialObsMatrix`,
  `Papers.arxiv_2301_11961.exists_mem_ker_partialObsMatrix_ne_zero`,
  `Papers.arxiv_2301_11961.not_injective_partialObsMatrix_mulVecLin`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 5 (`\label{sec:numerical}`, lines 515–528):
  `defaultBurnIn`, `reconstructionRMSE`, `forecastRMSE`, and their metric properties.
- Subsection 5.1 (`\label{ssec:L63}`, line 557): `fullObsMatrix`, `partialObsMatrix`, and
  their rank/surjectivity/kernel characterizations.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11961

/-! ### 1. Evaluation Metrics: Reconstruction-RMSE and Forecast-RMSE -/

section EvaluationMetrics

/-- Default burn-in length $T_b = \lfloor T / 5 \rfloor$ discarding transient initialization errors
in `reconstructionRMSE` (`ROAD-EnKF.tex`, Section 5, line 521). -/
def defaultBurnIn (T : ℕ) : ℕ := T / 5
lemma defaultBurnIn_def : defaultBurnIn = fun T ↦ T / 5 := rfl
@[simp, grind =] lemma defaultBurnIn_apply (T : ℕ) : defaultBurnIn T = T / 5 := rfl

/-- For every positive horizon $T > 0$, $T_b = \lfloor T / 5 \rfloor < T$. -/
theorem defaultBurnIn_lt {T : ℕ} (hT : 0 < T) : defaultBurnIn T < T :=
  Nat.div_lt_self hT (by decide)

/-- State **Reconstruction-RMSE** over test index set `Itest`, burn-in step
`Tb`, and assimilation horizon `T`, comparing the decoded particle ensemble mean (`ensembleMean`)
against ground-truth trajectories `uTrue`. -/
noncomputable def reconstructionRMSE {ι du : Type*} [Fintype du] {N : ℕ}
    (Itest : Finset ι) (Tb T : ℕ) (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du)
    (uTrue : ι → ℕ → EuclideanSpace ℝ du) : ℝ :=
  Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ) * ((T : ℝ) - (Tb : ℝ)))⁻¹ *
    ∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) - uTrue i t‖ ^ 2)
lemma reconstructionRMSE_def {ι du : Type*} [Fintype du] {N : ℕ} (Itest : Finset ι) (Tb T : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    reconstructionRMSE Itest Tb T uEns uTrue =
      Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ) * ((T : ℝ) - (Tb : ℝ)))⁻¹ *
        ∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
          ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) - uTrue i t‖ ^ 2) := rfl

private lemma norm_sq_mean_sub_eq_coord_sum {du : Type*} [Fintype du] {N : ℕ}
    (ens : Fin N → EuclideanSpace ℝ du) (truth : EuclideanSpace ℝ du) :
    ‖WithLp.toLp 2 (ensembleMean fun n ↦ (ens n).ofLp) - truth‖ ^ 2 =
      ∑ k : du, |ensembleMean (fun n ↦ (ens n).ofLp) k - truth.ofLp k| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm

/-- Coordinatewise square-sum expansion of `reconstructionRMSE`, matching
$\sum_{t=T_b}^T \sum_{i \in \mathcal{I}_{\mathrm{test}}} |\overline{u}_t^i - u_t^{i,\ast}|^2$ in
`\label{eq:RMSE-r}`. -/
theorem reconstructionRMSE_eq_sqrt_coord_sum {ι du : Type*} [Fintype du] {N : ℕ}
    (Itest : Finset ι) (Tb T : ℕ) (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du)
    (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    reconstructionRMSE Itest Tb T uEns uTrue =
      Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ) * ((T : ℝ) - (Tb : ℝ)))⁻¹ *
        ∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest, ∑ k : du,
          |ensembleMean (fun n ↦ (uEns i t n).ofLp) k - (uTrue i t).ofLp k| ^ 2) := by
  rw [reconstructionRMSE_def]; congr 2
  exact Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun i _ ↦ norm_sq_mean_sub_eq_coord_sum (uEns i t) (uTrue i t)

/-- Strict positivity of the normalizing denominator $d_u N_{\mathrm{test}} (T - T_b)$ of
`reconstructionRMSE` when `du` and `Itest` are nonempty and `Tb < T`. -/
theorem reconstructionRMSE_denom_pos {ι du : Type*} [Fintype du] [Nonempty du]
    {Itest : Finset ι} (hI : Itest.Nonempty) {Tb T : ℕ} (hT : Tb < T) :
    0 < (Fintype.card du : ℝ) * (Itest.card : ℝ) * ((T : ℝ) - (Tb : ℝ)) :=
  mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)))
    (sub_pos.mpr (Nat.cast_lt.mpr hT))

/-- Non-negativity of `reconstructionRMSE`. -/
theorem reconstructionRMSE_nonneg {ι du : Type*} [Fintype du] {N : ℕ} (Itest : Finset ι) (Tb T : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    0 ≤ reconstructionRMSE Itest Tb T uEns uTrue :=
  Real.sqrt_nonneg _

/-- Under `[Nonempty du]`, `Itest.Nonempty`, and `Tb < T`, `reconstructionRMSE` vanishes iff the
particle mean matches `uTrue i t` at every post-burn-in step `t ∈ Icc Tb T` and `i ∈ Itest`. -/
theorem reconstructionRMSE_eq_zero_iff {ι du : Type*} [Fintype du] [Nonempty du] {N : ℕ}
    {Itest : Finset ι} (hI : Itest.Nonempty) {Tb T : ℕ} (hT : Tb < T)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    reconstructionRMSE Itest Tb T uEns uTrue = 0 ↔
      ∀ t ∈ Finset.Icc Tb T, ∀ i ∈ Itest,
        WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) = uTrue i t := by
  have hden := reconstructionRMSE_denom_pos (du := du) hI hT
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) - uTrue i t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [reconstructionRMSE_def, Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.mpr hden.le) hsum_nonneg),
    mul_eq_zero, or_iff_right (inv_ne_zero hden.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h t ht i hi ↦ ?_, fun h t ht ↦ ?_⟩
  · have hi_z := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h t ht) i hi
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi_z))
  · refine (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mpr fun i hi ↦ ?_
    rw [h t ht i hi, sub_self, norm_zero, zero_pow two_ne_zero]

private lemma ensembleMean_const {ι : Type*} {N : ℕ} (hN : 0 < N) (v : ι → ℝ) :
    ensembleMean (fun _ : Fin N ↦ v) = v := by
  ext k; have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ensembleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hNne]

/-- If `0 < N` and every particle in `uEns` equals `uTrue` on `Icc Tb T × Itest`, then
`reconstructionRMSE` is zero. -/
theorem reconstructionRMSE_eq_zero_of_forall_eq {ι du : Type*} [Fintype du] [Nonempty du]
    {N : ℕ} (hN : 0 < N) {Itest : Finset ι} (hI : Itest.Nonempty) {Tb T : ℕ} (hT : Tb < T)
    {uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du} {uTrue : ι → ℕ → EuclideanSpace ℝ du}
    (hEq : ∀ t ∈ Finset.Icc Tb T, ∀ i ∈ Itest, ∀ n : Fin N, uEns i t n = uTrue i t) :
    reconstructionRMSE Itest Tb T uEns uTrue = 0 := by
  refine (reconstructionRMSE_eq_zero_iff hI hT uEns uTrue).mpr fun t ht i hi ↦ ?_
  have hfn : (fun n : Fin N ↦ (uEns i t n).ofLp) = fun _ ↦ (uTrue i t).ofLp :=
    funext fun n ↦ congrArg WithLp.ofLp (hEq t ht i hi n)
  rw [hfn, ensembleMean_const hN]

private lemma sqrt_sum_norm_add_sq_le {α E : Type*} [SeminormedAddCommGroup E] (s : Finset α)
    (f g : α → E) :
    Real.sqrt (∑ a ∈ s, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖f a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖g a‖ ^ 2) := by
  classical
  let x : PiLp 2 (fun _ : ↥s ↦ E) := WithLp.toLp 2 fun a ↦ f a.1
  let y : PiLp 2 (fun _ : ↥s ↦ E) := WithLp.toLp 2 fun a ↦ g a.1
  have hx : ‖x‖ = Real.sqrt (∑ a ∈ s, ‖f a‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]; exact congrArg Real.sqrt (Finset.sum_coe_sort s fun a ↦ ‖f a‖ ^ 2)
  have hy : ‖y‖ = Real.sqrt (∑ a ∈ s, ‖g a‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]; exact congrArg Real.sqrt (Finset.sum_coe_sort s fun a ↦ ‖g a‖ ^ 2)
  have hxy : ‖x + y‖ = Real.sqrt (∑ a ∈ s, ‖f a + g a‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_coe_sort s fun a ↦ ‖f a + g a‖ ^ 2)
  simpa only [hx, hy, hxy] using norm_add_le x y

/-- **Minkowski triangle inequality for `reconstructionRMSE`**: for `0 < N`, `[Nonempty du]`,
`Itest.Nonempty`, and `Tb < T`, the reconstruction RMSE between `uEns` and `uTrue` is bounded by
the RMSE against any intermediate reference `uMid` plus the RMSE between the constant `N`-particle
ensemble at `uMid` and `uTrue`. -/
theorem reconstructionRMSE_triangle {ι du : Type*} [Fintype du] [Nonempty du]
    {N : ℕ} (hN : 0 < N) {Itest : Finset ι} (hI : Itest.Nonempty) {Tb T : ℕ} (hT : Tb < T)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uMid uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    reconstructionRMSE Itest Tb T uEns uTrue ≤
      reconstructionRMSE Itest Tb T uEns uMid +
        reconstructionRMSE Itest Tb T (fun i t (_ : Fin N) ↦ uMid i t) uTrue := by
  classical
  have hden := reconstructionRMSE_denom_pos (du := du) hI hT
  set c := ((Fintype.card du : ℝ) * (Itest.card : ℝ) * ((T : ℝ) - (Tb : ℝ)))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hden.le
  let S := Finset.Icc Tb T ×ˢ Itest
  let f : ℕ × ι → EuclideanSpace ℝ du :=
    fun p ↦ WithLp.toLp 2 (ensembleMean fun n ↦ (uEns p.2 p.1 n).ofLp) - uMid p.2 p.1
  let g : ℕ × ι → EuclideanSpace ℝ du := fun p ↦ uMid p.2 p.1 - uTrue p.2 p.1
  have hs1 : (∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) - uTrue i t‖ ^ 2) =
      ∑ p ∈ S, ‖f p + g p‖ ^ 2 := by
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f, g]
  have hs2 : (∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i t n).ofLp) - uMid i t‖ ^ 2) =
      ∑ p ∈ S, ‖f p‖ ^ 2 := by rw [← Finset.sum_product']
  have hs3 : (∑ t ∈ Finset.Icc Tb T, ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun _ : Fin N ↦ (uMid i t).ofLp) - uTrue i t‖ ^ 2) =
      ∑ p ∈ S, ‖g p‖ ^ 2 := by
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [ensembleMean_const hN]
  rw [reconstructionRMSE_def, reconstructionRMSE_def, reconstructionRMSE_def, hs1, hs2, hs3,
    Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_norm_add_sq_le S f g) (Real.sqrt_nonneg c)

/-- Lead-time `t` **Forecast-RMSE** over test index set `Itest` from forecast
origin `T`, comparing the particle ensemble mean (`ensembleMean`) at `T + t` against `uTrue`. -/
noncomputable def forecastRMSE {ι du : Type*} [Fintype du] {N : ℕ}
    (Itest : Finset ι) (T t : ℕ) (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du)
    (uTrue : ι → ℕ → EuclideanSpace ℝ du) : ℝ :=
  Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ))⁻¹ *
    ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) - uTrue i (T + t)‖ ^ 2)
lemma forecastRMSE_def {ι du : Type*} [Fintype du] {N : ℕ} (Itest : Finset ι) (T t : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    forecastRMSE Itest T t uEns uTrue =
      Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ))⁻¹ *
        ∑ i ∈ Itest,
          ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) -
            uTrue i (T + t)‖ ^ 2) := rfl

/-- Coordinatewise square-sum expansion of `forecastRMSE` matching `\label{eq:RMSE-f}`. -/
theorem forecastRMSE_eq_sqrt_coord_sum {ι du : Type*} [Fintype du] {N : ℕ}
    (Itest : Finset ι) (T t : ℕ) (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du)
    (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    forecastRMSE Itest T t uEns uTrue =
      Real.sqrt (((Fintype.card du : ℝ) * (Itest.card : ℝ))⁻¹ *
        ∑ i ∈ Itest, ∑ k : du,
          |ensembleMean (fun n ↦ (uEns i (T + t) n).ofLp) k - (uTrue i (T + t)).ofLp k| ^ 2) := by
  rw [forecastRMSE_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ norm_sq_mean_sub_eq_coord_sum (uEns i (T + t)) _

/-- Strict positivity of the normalizing denominator $d_u N_{\mathrm{test}}$ of `forecastRMSE` when
`du` and `Itest` are nonempty. -/
theorem forecastRMSE_denom_pos {ι du : Type*} [Fintype du] [Nonempty du]
    {Itest : Finset ι} (hI : Itest.Nonempty) :
    0 < (Fintype.card du : ℝ) * (Itest.card : ℝ) :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (Finset.card_pos.mpr hI))

/-- Non-negativity of `forecastRMSE`. -/
theorem forecastRMSE_nonneg {ι du : Type*} [Fintype du] {N : ℕ} (Itest : Finset ι) (T t : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    0 ≤ forecastRMSE Itest T t uEns uTrue :=
  Real.sqrt_nonneg _

/-- Under `[Nonempty du]` and `Itest.Nonempty`, `forecastRMSE` vanishes iff the forecast particle
mean matches `uTrue i (T + t)` for every `i ∈ Itest`. -/
theorem forecastRMSE_eq_zero_iff {ι du : Type*} [Fintype du] [Nonempty du] {N : ℕ}
    {Itest : Finset ι} (hI : Itest.Nonempty) (T t : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    forecastRMSE Itest T t uEns uTrue = 0 ↔
      ∀ i ∈ Itest,
        WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) = uTrue i (T + t) := by
  have hden := forecastRMSE_denom_pos (du := du) hI
  have hsum_nonneg : 0 ≤ ∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) - uTrue i (T + t)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [forecastRMSE_def, Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.mpr hden.le) hsum_nonneg),
    mul_eq_zero, or_iff_right (inv_ne_zero hden.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i hi ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))),
    fun h i hi ↦ ?_⟩
  rw [h i hi, sub_self, norm_zero, zero_pow two_ne_zero]

/-- **Minkowski triangle inequality for `forecastRMSE`** across an intermediate trajectory `uMid`
when `0 < N`, `[Nonempty du]`, and `Itest.Nonempty`. -/
theorem forecastRMSE_triangle {ι du : Type*} [Fintype du] [Nonempty du]
    {N : ℕ} (hN : 0 < N) {Itest : Finset ι} (hI : Itest.Nonempty) (T t : ℕ)
    (uEns : ι → ℕ → Fin N → EuclideanSpace ℝ du) (uMid uTrue : ι → ℕ → EuclideanSpace ℝ du) :
    forecastRMSE Itest T t uEns uTrue ≤
      forecastRMSE Itest T t uEns uMid +
        forecastRMSE Itest T t (fun i s (_ : Fin N) ↦ uMid i s) uTrue := by
  have hden := forecastRMSE_denom_pos (du := du) hI
  set c := ((Fintype.card du : ℝ) * (Itest.card : ℝ))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hden.le
  let f : ι → EuclideanSpace ℝ du :=
    fun i ↦ WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) - uMid i (T + t)
  let g : ι → EuclideanSpace ℝ du := fun i ↦ uMid i (T + t) - uTrue i (T + t)
  have hs1 : (∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun n ↦ (uEns i (T + t) n).ofLp) - uTrue i (T + t)‖ ^ 2) =
      ∑ i ∈ Itest, ‖f i + g i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [f, g]
  have hs3 : (∑ i ∈ Itest,
      ‖WithLp.toLp 2 (ensembleMean fun _ : Fin N ↦ (uMid i (T + t)).ofLp) -
        uTrue i (T + t)‖ ^ 2) = ∑ i ∈ Itest, ‖g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ensembleMean_const hN]
  rw [forecastRMSE_def, forecastRMSE_def, forecastRMSE_def, hs1, hs3,
    Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_norm_add_sq_le Itest f g) (Real.sqrt_nonneg c)

end EvaluationMetrics

/-! ### 2. Full and Partial Coordinate Observation Operators -/

section CoordinateObservationOperators

/-- Full-state linear observation operator $H_t = I_{d_u} \in \mathbb{R}^{d_u \times d_u}$
(`ROAD-EnKF.tex`, Section 5.1, line 557). -/
def fullObsMatrix (du : Type*) [DecidableEq du] : Matrix du du ℝ := 1
lemma fullObsMatrix_def (du : Type*) [DecidableEq du] :
    fullObsMatrix du = (1 : Matrix du du ℝ) := rfl
@[simp, grind =] lemma fullObsMatrix_apply (du : Type*) [DecidableEq du] (i j : du) :
    fullObsMatrix du i j = (1 : Matrix du du ℝ) i j := rfl

@[simp, grind =] theorem fullObsMatrix_mulVec {du : Type*} [Fintype du] [DecidableEq du]
    (u : du → ℝ) : (fullObsMatrix du).mulVec u = u :=
  Matrix.one_mulVec u

@[simp, grind =] theorem toEuclideanLin_fullObsMatrix {du : Type*} [Fintype du] [DecidableEq du]
    (u : EuclideanSpace ℝ du) : (fullObsMatrix du).toEuclideanLin u = u := by
  ext i
  have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (fullObsMatrix du) u) i
  rwa [Matrix.toLin'_apply, fullObsMatrix_mulVec] at h

/-- Partial-state linear observation operator $H_t \in \mathbb{R}^{d_y \times d_u}$ formed as the
row submatrix of $I_{d_u}$ at observed coordinates `emb : dy ↪ du` selected without replacement
(`ROAD-EnKF.tex`, Section 5.1, line 557). -/
def partialObsMatrix {dy du : Type*} [DecidableEq du] (emb : dy ↪ du) : Matrix dy du ℝ :=
  (1 : Matrix du du ℝ).submatrix emb id
lemma partialObsMatrix_def {dy du : Type*} [DecidableEq du] (emb : dy ↪ du) :
    partialObsMatrix emb = (1 : Matrix du du ℝ).submatrix emb id := rfl
@[simp, grind =] lemma partialObsMatrix_apply {dy du : Type*} [DecidableEq du]
    (emb : dy ↪ du) (j : dy) (i : du) :
    partialObsMatrix emb j i = if emb j = i then 1 else 0 := by
  simp [partialObsMatrix_def, Matrix.one_apply]

/-- Applying `partialObsMatrix emb` via `mulVec` extracts the observed coordinates `u ∘ emb`. -/
@[simp, grind =] theorem partialObsMatrix_mulVec {dy du : Type*} [Fintype du] [DecidableEq du]
    (emb : dy ↪ du) (u : du → ℝ) : (partialObsMatrix emb).mulVec u = u ∘ emb := by
  ext j; simp [Matrix.mulVec, dotProduct]

/-- Applying `(partialObsMatrix emb).toEuclideanLin` extracts the observed coordinates
`fun j ↦ u (emb j)` in `EuclideanSpace ℝ dy`. -/
@[simp, grind =] theorem toEuclideanLin_partialObsMatrix {dy du : Type*}
    [Fintype du] [DecidableEq du] (emb : dy ↪ du) (u : EuclideanSpace ℝ du) :
    (partialObsMatrix emb).toEuclideanLin u = WithLp.toLp 2 (fun j ↦ u.ofLp (emb j)) := by
  ext j
  have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (partialObsMatrix emb) u) j
  rwa [Matrix.toLin'_apply, partialObsMatrix_mulVec] at h

/-- Row-orthonormality $H H^\top = I_{d_y}$ of `partialObsMatrix emb` because `emb` samples
distinct coordinates without replacement. -/
@[simp, grind =] theorem partialObsMatrix_mul_transpose {dy du : Type*}
    [Fintype du] [DecidableEq dy] [DecidableEq du] (emb : dy ↪ du) :
    partialObsMatrix emb * (partialObsMatrix emb)ᵀ = (1 : Matrix dy dy ℝ) := by
  ext j₁ j₂; simp [Matrix.mul_apply, Matrix.one_apply, emb.injective.eq_iff, eq_comm]

/-- Surjectivity of `(partialObsMatrix emb).mulVecLin` onto observation space `dy → ℝ`. -/
theorem surjective_partialObsMatrix_mulVecLin {dy du : Type*} [Fintype du] [DecidableEq du]
    (emb : dy ↪ du) : Function.Surjective (partialObsMatrix emb).mulVecLin := by
  classical
  intro y; refine ⟨Function.extend emb y 0, ?_⟩
  rw [Matrix.mulVecLin_apply, partialObsMatrix_mulVec]
  ext j; exact emb.injective.extend_apply y 0 j

/-- Full row rank `(partialObsMatrix emb).rank = Fintype.card dy`. -/
theorem rank_partialObsMatrix {dy du : Type*} [Fintype dy] [Fintype du] [DecidableEq du]
    (emb : dy ↪ du) : (partialObsMatrix emb).rank = Fintype.card dy := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr (surjective_partialObsMatrix_mulVecLin emb),
    finrank_top, Module.finrank_pi]

/-- Whenever `Fintype.card dy < Fintype.card du`, there exists a nonzero unobserved state
`u : EuclideanSpace ℝ du` in the kernel of `(partialObsMatrix emb).toEuclideanLin`. -/
theorem exists_mem_ker_partialObsMatrix_ne_zero {dy du : Type*}
    [Fintype dy] [Fintype du] [DecidableEq du] (emb : dy ↪ du)
    (hcard : Fintype.card dy < Fintype.card du) :
    ∃ u : EuclideanSpace ℝ du, u ≠ 0 ∧ (partialObsMatrix emb).toEuclideanLin u = 0 := by
  classical
  have hsub : Finset.univ.image emb ⊂ (Finset.univ : Finset du) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Finset.card_univ] at hc
    exact hcard.ne hc
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_of_ssubset hsub
  let u : EuclideanSpace ℝ du := EuclideanSpace.single i₀ (1 : ℝ)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun w : EuclideanSpace ℝ du ↦ w.ofLp i₀) h0; simp [u] at hv
  refine ⟨u, hu_ne, ?_⟩
  rw [toEuclideanLin_partialObsMatrix]; ext j
  have hne : emb j ≠ i₀ := fun h ↦ hi₀ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
  simp [u, hne]

/-- Genuine partial observation (`Fintype.card dy < Fintype.card du`) has a non-injective linear
observation map `(partialObsMatrix emb).mulVecLin`. -/
theorem not_injective_partialObsMatrix_mulVecLin {dy du : Type*}
    [Fintype dy] [Fintype du] [DecidableEq du] (emb : dy ↪ du)
    (hcard : Fintype.card dy < Fintype.card du) :
    ¬ Function.Injective (partialObsMatrix emb).mulVecLin := by
  obtain ⟨u, hu_ne, hu_ker⟩ := exists_mem_ker_partialObsMatrix_ne_zero emb hcard
  intro hinj
  have hmul : (partialObsMatrix emb).mulVecLin u.ofLp = (partialObsMatrix emb).mulVecLin 0 := by
    rw [map_zero, Matrix.mulVecLin_apply]
    ext j; simpa using congrArg (fun w : EuclideanSpace ℝ dy ↦ w.ofLp j) hu_ker
  exact hu_ne (WithLp.ofLp_injective 2 (hinj hmul))

end CoordinateObservationOperators

end Papers.arxiv_2301_11961
