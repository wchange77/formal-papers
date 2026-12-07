module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05675.OjaFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous-Time Reduced QR Gauge Relation and Non-Convergence

This module formalizes Section 5 of Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated Kalman
filter using Oja's principal component flow for discrete-time linear systems*
(`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- `IsSkewSymm`: predicate asserting $S^\top = -S$ for real square matrices.
- `IsContinuousQRSol`: solution predicate for the continuous-time reduced QR flow
  $dU'/dt = \varepsilon^{-1} (I_n - U' U'^\top) A U' + U' S(t)$ on $[0, \infty)$.
- `qrGauge_isContinuousQRSol`: if $U(t)$ solves the Oja flow and $W'(t) = W(t) S(t)$ with
  $W(0) = I_r$ and $S(t)^\top = -S(t)$, then $W(t) \in O(r)$,
  $U'(t) = U(t) W(t) \in \mathrm{St}(r, n)$ whenever $U_0 \in \mathrm{St}(r, n)$, and $U'$ solves
  `IsContinuousQRSol A ε U' S`.
- `not_tendsto_qrGauge_const_skew`: when $U(t) \to \bar{U} \in \mathcal{U}(A, r)$ and $S_0 \ne 0$
  is constant skew-symmetric, $U(t) \exp(t S_0)$ converges in set distance to $\mathcal{U}(A, r)$
  but never converges pointwise to any limit matrix.

## Source correspondence

Corresponds to `SICE24.tex`, Section 5 (lines 537–539).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Set Topology
open scoped Matrix.Norms.Frobenius

/-! ### Continuous-Time Reduced QR Gauge Relation (Section 5) -/

section ContinuousQRGauge

private lemma hasDerivWithinAt_matrix_mul_qr {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {U : ℝ → Matrix a b ℝ} {V : ℝ → Matrix b c ℝ} {U' : Matrix a b ℝ} {V' : Matrix b c ℝ}
    {S : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' S t) (hV : HasDerivWithinAt V V' S t) :
    HasDerivWithinAt (fun s ↦ U s * V s) (U' * V t + U t * V') S t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype c := Fintype.ofFinite c
  have hUij : ∀ i k, HasDerivWithinAt (fun s ↦ U s i k) (U' i k) S t := fun i k ↦
    ((Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hU
  have hVij : ∀ k j, HasDerivWithinAt (fun s ↦ V s k j) (V' k j) S t := fun k j ↦
    ((Matrix.entryLinearMap ℝ ℝ k j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hV
  have hpi : HasDerivWithinAt (fun s (i : a) (j : c) ↦ (U s * V s) i j)
      (fun (i : a) (j : c) ↦ (U' * V t + U t * V') i j) S t := by
    have hd : ∀ (i : a) (j : c), HasDerivWithinAt (fun s ↦ (U s * V s) i j)
        ((U' * V t + U t * V') i j) S t := fun i j ↦ by
      simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
        HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ (hUij i k).fun_mul (hVij k j)
    refine (hasFDerivWithinAt_pi.mpr fun i ↦ hasFDerivWithinAt_pi.mpr fun j ↦
      (hd i j).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    ext i j
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  let toMat : (a → c → ℝ) →L[ℝ] Matrix a c ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMat.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma hasDerivWithinAt_matrix_transpose_qr {a b : Type*} [Finite a] [Finite b]
    {U : ℝ → Matrix a b ℝ} {U' : Matrix a b ℝ} {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' S t) : HasDerivWithinAt (fun s ↦ (U s)ᵀ) U'ᵀ S t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype b := Fintype.ofFinite b
  exact (LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }).hasFDerivAt.comp_hasDerivWithinAt t hU

private lemma hasDerivAt_exp_smul_matrix_qr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t :=
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  hasDerivAt_exp_smul_const' M t

private lemma exp_smul_mul_exp_neg_smul_qr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : ℝ) : NormedSpace.exp (a • M) * NormedSpace.exp ((-a) • M) = 1 :=
  (NormedSpace.exp_add_of_commute (((Commute.refl M).smul_left a).smul_right (-a))).symm.trans
    (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero])

private lemma frobenius_norm_sq_eq_trace_transpose_mul {p r : Type*} [Fintype p] [Fintype r]
    (N : Matrix p r ℝ) : ‖N‖ ^ 2 = (Nᵀ * N).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frobenius_norm_le_of_transpose_mul_eq_one_qr {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {M : Matrix m r ℝ} (hM : Mᵀ * M = 1) : ‖M‖ ≤ ‖(1 : Matrix r r ℝ)‖ + 1 := by
  have h1 : ‖M‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul M, hM, Matrix.trace_one]
  have h2 : ‖(1 : Matrix r r ℝ)‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul (1 : Matrix r r ℝ), Matrix.transpose_one,
      Matrix.one_mul, Matrix.trace_one]
  nlinarith [norm_nonneg M, norm_nonneg (1 : Matrix r r ℝ)]

/-- Predicate asserting that a real square matrix `S` is skew-symmetric (`Sᵀ = -S`). -/
def IsSkewSymm {r : Type*} (S : Matrix r r ℝ) : Prop := Sᵀ = -S

/-- Definitional unfolding of `IsSkewSymm`. -/
theorem isSkewSymm_def {r : Type*} (S : Matrix r r ℝ) :
    IsSkewSymm S = (Sᵀ = -S) := by
  unfold IsSkewSymm
  rfl

/-- Characterization of `IsSkewSymm`. -/
@[simp, grind =]
theorem isSkewSymm_iff {r : Type*} (S : Matrix r r ℝ) :
    IsSkewSymm S ↔ Sᵀ = -S := by
  rw [isSkewSymm_def]

/-- Solution predicate for the continuous-time reduced QR decomposition ODE
`dU'/dt = ε⁻¹ (I_n - U' U'ᵀ) A U' + U' S(t)` with skew-symmetric gauge generator `S(t)`. -/
def IsContinuousQRSol {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U' : ℝ → Matrix n r ℝ) (S : ℝ → Matrix r r ℝ) : Prop :=
  ∀ t ≥ 0, IsSkewSymm (S t) ∧
    HasDerivWithinAt U' (ojaVecField A ε (U' t) + U' t * S t) (Set.Ici 0) t

/-- Definitional unfolding of `IsContinuousQRSol`. -/
theorem isContinuousQRSol_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U' : ℝ → Matrix n r ℝ) (S : ℝ → Matrix r r ℝ) :
    IsContinuousQRSol A ε U' S =
      (∀ t ≥ 0, IsSkewSymm (S t) ∧
        HasDerivWithinAt U' (ojaVecField A ε (U' t) + U' t * S t) (Set.Ici 0) t) := by
  unfold IsContinuousQRSol
  rfl

/-- Characterization of `IsContinuousQRSol`. -/
@[simp, grind =]
theorem isContinuousQRSol_iff {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U' : ℝ → Matrix n r ℝ) (S : ℝ → Matrix r r ℝ) :
    IsContinuousQRSol A ε U' S ↔
      ∀ t ≥ 0, IsSkewSymm (S t) ∧
        HasDerivWithinAt U' (ojaVecField A ε (U' t) + U' t * S t) (Set.Ici 0) t := by
  rw [isContinuousQRSol_def]

private lemma tendsto_matrix_mul_qr {a b c : Type*} [Fintype b] {α : Type*} {l : Filter α}
    {f : α → Matrix a b ℝ} {g : α → Matrix b c ℝ} {M : Matrix a b ℝ} {N : Matrix b c ℝ}
    (hf : Tendsto f l (𝓝 M)) (hg : Tendsto g l (𝓝 N)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (M * N)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

/-- **Continuous-time reduced QR gauge equivalence (Section 5)**: if `U` solves the Oja flow from
`U₀` and `W(t)` solves `W'(t) = W(t) S(t)` with `W(0) = 1` and `S(t)ᵀ = -S(t)` for all `t ≥ 0`,
then `W(t) ∈ O(r)` for all `t ≥ 0`, `U'(t) := U(t) W(t)` remains in `St(r, n)` whenever
`U₀ ∈ St(r, n)`, and `U'` solves the continuous-time reduced QR flow `IsContinuousQRSol A ε U' S`.
-/
theorem qrGauge_isContinuousQRSol {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ} {U₀ : Matrix n r ℝ}
    {U : ℝ → Matrix n r ℝ} {W : ℝ → Matrix r r ℝ} {S : ℝ → Matrix r r ℝ}
    (hU : IsOjaSol A ε U₀ U) (hW0 : W 0 = 1)
    (hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W (W t * S t) (Set.Ici 0) t)
    (hS : ∀ t ≥ 0, IsSkewSymm (S t)) :
    (∀ t ≥ 0, W t ∈ Matrix.orthogonalGroup r ℝ) ∧
    (U₀ ∈ Matrix.stiefelMatrixSet n r → ∀ t ≥ 0, U t * W t ∈ Matrix.stiefelMatrixSet n r) ∧
    IsContinuousQRSol A ε (fun t ↦ U t * W t) S := by
  have hW_orth : ∀ t ≥ 0, W t ∈ Matrix.orthogonalGroup r ℝ := by
    let E : ℝ → Matrix r r ℝ := fun t ↦ W t * (W t)ᵀ
    have hE_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E 0 (Set.Ici 0) t := fun t ht ↦ by
      refine (hasDerivWithinAt_matrix_mul_qr (hW_deriv t ht)
        (hasDerivWithinAt_matrix_transpose_qr (hW_deriv t ht))).congr_deriv ?_
      rw [Matrix.transpose_mul, Matrix.mul_assoc (W t), ← Matrix.mul_add (W t),
        ← Matrix.add_mul, (isSkewSymm_iff (S t)).mp (hS t ht), add_neg_cancel, Matrix.zero_mul,
        Matrix.mul_zero]
    intro t ht
    rw [Matrix.mem_orthogonalGroup_iff r ℝ]
    have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hE_deriv u hu).differentiableWithinAt)
      (fun u hu ↦ ((hE_deriv u hu).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Ici 0 u hu)).trans
        (@ContinuousLinearMap.toSpanSingleton_zero ℝ _ (Matrix r r ℝ) _ _ _ _ _)) ht le_rfl
    dsimp [E] at hconst
    rwa [hW0, Matrix.transpose_one, Matrix.mul_one] at hconst
  refine ⟨hW_orth, fun hU₀ t ht ↦ ?_, ?_⟩
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U t)ᵀ,
      (Matrix.isOrthonormalCols_iff).mp
        (Matrix.mem_stiefelMatrixSet_iff.mp (mem_stiefelMatrixSet_of_isOjaSol hU₀ hU t ht)),
      Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff' r ℝ).mp (hW_orth t ht)]
  · rw [isContinuousQRSol_iff]
    intro t ht
    rw [isOjaSol_iff] at hU
    refine ⟨hS t ht, (hasDerivWithinAt_matrix_mul_qr (hU.2 t ht) (hW_deriv t ht)).congr_deriv ?_⟩
    rw [ojaVecField_mul_orthogonal A ε (U t) (hW_orth t ht), Matrix.mul_assoc]

/-- **Set convergence without pointwise equilibrium convergence under persistent skew rotation
(Section 5)**: if `U(t)` converges to `Ubar ∈ ojaPrincipalSet A` as `t → +∞` and `S₀` is a
nonzero constant skew-symmetric matrix, then `U'(t) = U(t) exp(t S₀)` converges in set distance
to `ojaPrincipalSet A` (`Metric.infDist (U' t) (ojaPrincipalSet A) → 0`), yet `U'(t)` fails to
converge pointwise to any limit matrix in `M_{n × r}(ℝ)`. -/
theorem not_tendsto_qrGauge_const_skew {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : ℝ → Matrix n r ℝ} {Ubar : Matrix n r ℝ}
    (hUbar : Ubar ∈ ojaPrincipalSet A) (hU_lim : Tendsto U atTop (𝓝 Ubar))
    {S₀ : Matrix r r ℝ} (hS₀ : IsSkewSymm S₀) (hS₀_ne : S₀ ≠ 0) :
    Tendsto (fun t : ℝ ↦ Metric.infDist (U t * NormedSpace.exp (t • S₀)) (ojaPrincipalSet A))
      atTop (𝓝 0) ∧
    ¬ ∃ L : Matrix n r ℝ, Tendsto (fun t : ℝ ↦ U t * NormedSpace.exp (t • S₀)) atTop (𝓝 L) := by
  have hexp_orth : ∀ t : ℝ, NormedSpace.exp (t • S₀) ∈ Matrix.orthogonalGroup r ℝ := fun t ↦ by
    rw [Matrix.mem_orthogonalGroup_iff r ℝ, ← Matrix.exp_transpose, Matrix.transpose_smul,
      (isSkewSymm_iff S₀).mp hS₀, smul_neg, ← neg_smul]
    exact exp_smul_mul_exp_neg_smul_qr S₀ t
  have hdiff_zero :
      Tendsto (fun t : ℝ ↦ (U t - Ubar) * NormedSpace.exp (t • S₀)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hU_lim).mul_const (‖(1 : Matrix r r ℝ)‖ + 1)))
    filter_upwards with t
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (frobenius_norm_le_of_transpose_mul_eq_one_qr
        ((Matrix.mem_orthogonalGroup_iff' r ℝ).mp (hexp_orth t))) (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero)
    filter_upwards with t
    exact (Metric.infDist_le_dist_of_mem (mul_mem_ojaPrincipalSet hUbar (hexp_orth t))).trans_eq
      (by rw [dist_eq_norm, ← Matrix.sub_mul])
  · rintro ⟨L, hL⟩
    let W_lim := Ubarᵀ * L
    have hW_lim : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • S₀)) atTop (𝓝 W_lim) := by
      have h1 : Tendsto (fun t : ℝ ↦ Ubarᵀ * (U t * NormedSpace.exp (t • S₀) -
          (U t - Ubar) * NormedSpace.exp (t • S₀))) atTop (𝓝 W_lim) := by
        simpa [W_lim] using tendsto_matrix_mul_qr (tendsto_const_nhds (x := Ubarᵀ))
          (hL.sub hdiff_zero)
      exact h1.congr fun t ↦ by
        rw [← Matrix.sub_mul, sub_sub_cancel, ← Matrix.mul_assoc,
          (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1),
          Matrix.one_mul]
    have hWlim_orth : W_lim * W_limᵀ = 1 := by
      have htr : Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • S₀))ᵀ) atTop (𝓝 W_limᵀ) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_lim j) i
      exact (tendsto_const_nhds_iff.mp ((tendsto_matrix_mul_qr hW_lim htr).congr fun t ↦
        (Matrix.mem_orthogonalGroup_iff r ℝ).mp (hexp_orth t))).symm
    have hexp_all_one : ∀ h : ℝ, NormedSpace.exp (h • S₀) = 1 := fun h ↦ by
      have hshift : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • S₀) * NormedSpace.exp (h • S₀))
          atTop (𝓝 W_lim) :=
        (funext fun t ↦ by
          rw [add_smul]
          exact NormedSpace.exp_add_of_commute (((Commute.refl S₀).smul_left t).smul_right h) :
          (fun t : ℝ ↦ NormedSpace.exp ((t + h) • S₀)) =
            (fun t : ℝ ↦ NormedSpace.exp (t • S₀) * NormedSpace.exp (h • S₀))) ▸
          hW_lim.comp (tendsto_atTop_add_const_right atTop h tendsto_id)
      have hcancel := congrArg (W_limᵀ * ·) (tendsto_nhds_unique
        (tendsto_matrix_mul_qr hW_lim (tendsto_const_nhds (x := NormedSpace.exp (h • S₀))))
        hshift)
      have hWtW_lim : W_limᵀ * W_lim = 1 := (Matrix.mem_orthogonalGroup_iff' r ℝ).mp
        ((Matrix.mem_orthogonalGroup_iff r ℝ).mpr hWlim_orth)
      rwa [← Matrix.mul_assoc, hWtW_lim, Matrix.one_mul] at hcancel
    have hS0_zero : S₀ * NormedSpace.exp ((0 : ℝ) • S₀) = 0 :=
      (hasDerivAt_exp_smul_matrix_qr S₀ 0).unique
        ((hasDerivAt_const (0 : ℝ) (1 : Matrix r r ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall hexp_all_one))
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at hS0_zero
    exact hS₀_ne hS0_zero

end ContinuousQRGauge

end Papers.arxiv_2407_05675
