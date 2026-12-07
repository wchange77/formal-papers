module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_1005_2442.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Control.Controllability.Gramian

/-!
# Homogeneous Noise-Free Limit Operator $\bar{g}$ for Intermittent Kalman Filtering

This module defines the kernel orthogonal projection `orthProjKer` and the homogeneous noise-free
limit operator `gBarStep`, along with its multi-step trajectory recursion `gBarRiccati` and
Bernoulli expectation `expectedGBarRiccati`, used to prove openness and initial-covariance
invariance of the intermittent Kalman–Riccati boundedness regime (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Kernel orthogonal projection**: `orthProjKer`, `posSemidef_orthProjKer`, `isSymm_orthProjKer`.
- **Single-step homogeneous limit operator**: `gBarStep`, `posSemidef_gBarStep`,
  `tendsto_intermittentKalmanStep_zero_smul_one`, `gBarStep_le_intermittentKalmanStep`,
  `gBarStep_mono`, `gBarStep_smul`, `gBarStep_add_le`, `gBarStep_le_gain`.
- **Multi-step homogeneous trajectory & expectation**: `gBarRiccati`, `expectedGBarRiccati`,
  `expectedGBarRiccati_add_eq_sum`, `expectedGBarRiccati_le_expectedIntermittentRiccati`,
  `continuous_expectedGBarRiccati`, `continuous_expectedIntermittentRiccati`,
  `exists_linear_upper_approx_gBarRiccati`.

## Source correspondence

`journal2009kalman.tex` (Section II):
supporting homogeneous Riccati limit infrastructure for Sinopoli's critical threshold theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-- Positive-definite lower scalar bound via minimal eigenvalue. -/
theorem posDef_exists_pos_smul_one_le {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : ∃ c : ℝ, 0 < c ∧ c • (1 : Matrix n n ℝ) ≤ M := by
  have := Fintype.ofFinite n
  by_cases hne : Nonempty n
  · let lam := hM.1.eigenvalues; let c : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
    refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i, ?_⟩
    let U : Matrix n n ℝ := (hM.1.eigenvectorUnitary : Matrix n n ℝ)
    have hUU : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    have hspec : M = U * diagonal lam * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hM.1.spectral_theorem
    have hc1 : c • (1 : Matrix n n ℝ) = U * diagonal (fun _ ↦ c) * Uᴴ := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    rw [le_iff, hspec, hc1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [show diagonal lam - diagonal (fun _ ↦ c) = diagonal (fun i ↦ lam i - c) by
      ext i j; by_cases hij : i = j <;> simp [hij], posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (Finset.inf'_le lam (Finset.mem_univ i))
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, by rw [Subsingleton.elim (1 • (1 : Matrix n n ℝ)) M]⟩

/-- Entrywise symmetric matrix bound in the Loewner order. -/
theorem isSymm_neg_card_mul_smul_one_le_of_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) {η : ℝ} (hη : ∀ i j, |E i j| ≤ η) :
    (-((Fintype.card n : ℝ) * η)) • (1 : Matrix n n ℝ) ≤ E := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    have hη0 : 0 ≤ η := (abs_nonneg (E i₀ i₀)).trans (hη i₀ i₀)
    rw [le_iff, show E - (-((Fintype.card n : ℝ) * η)) • (1 : Matrix n n ℝ) =
        E + ((Fintype.card n : ℝ) * η) • (1 : Matrix n n ℝ) by simp]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hE.add (isSymm_one.smul _)) fun x ↦ ?_
    rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      star_trivial]
    have hsum_sq : ∑ i : n, ∑ j : n, (x i ^ 2 + x j ^ 2) / 2 =
        (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
      have hsq : ∀ i : n, (∑ j : n, (x i ^ 2 + x j ^ 2) / 2) =
          ((Fintype.card n : ℝ) * x i ^ 2 + (x ⬝ᵥ x)) / 2 := fun i ↦ by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, dotProduct, sq]
      simp_rw [hsq, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show ∑ i : n, x i ^ 2 = x ⬝ᵥ x by simp [dotProduct, sq]]; ring
    have habs : -(x ⬝ᵥ (E *ᵥ x)) ≤ η * ((Fintype.card n : ℝ) * (x ⬝ᵥ x)) := by
      rw [← hsum_sq, Finset.mul_sum]
      calc -(x ⬝ᵥ (E *ᵥ x)) ≤ |∑ i : n, ∑ j : n, x i * E i j * x j| := by
            simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using neg_le_abs (x ⬝ᵥ (E *ᵥ x))
        _ ≤ ∑ i : n, ∑ j : n, |x i| * |E i j| * |x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul]))
        _ ≤ ∑ i : n, ∑ j : n, η * ((x i ^ 2 + x j ^ 2) / 2) := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ by
              have h1 : |x i| * |E i j| * |x j| ≤ η * (|x i| * |x j|) := by
                calc |x i| * |E i j| * |x j| = |E i j| * (|x i| * |x j|) := by ring
                  _ ≤ η * (|x i| * |x j|) := mul_le_mul_of_nonneg_right (hη i j) (by positivity)
              exact h1.trans (mul_le_mul_of_nonneg_left
                (by nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]) hη0)
        _ = ∑ i : n, η * ∑ j : n, (x i ^ 2 + x j ^ 2) / 2 :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    linarith
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [le_iff, Subsingleton.elim (E - (-((Fintype.card n : ℝ) * η)) • (1 : Matrix n n ℝ)) 0]
    exact PosSemidef.zero

/-- Orthogonal projection onto the kernel of `M : Matrix m n ℝ` via spectral decomposition of
`Mᵀ * M`. -/
noncomputable def orthProjKer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : Matrix n n ℝ :=
  let hM : (Mᵀ * M).IsHermitian := (posSemidef_conjTranspose_mul_self M).isHermitian
  let U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  U * diagonal (fun i ↦ if hM.eigenvalues i = 0 then (1 : ℝ) else 0) * Uᵀ

lemma orthProjKer_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    orthProjKer M =
      let hM : (Mᵀ * M).IsHermitian := (posSemidef_conjTranspose_mul_self M).isHermitian
      let U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
      U * diagonal (fun i ↦ if hM.eigenvalues i = 0 then (1 : ℝ) else 0) * Uᵀ := rfl

@[simp, grind =]
lemma orthProjKer_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (i j : n) :
    orthProjKer M i j =
      (((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun a ↦
          if (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues a = 0
          then (1 : ℝ) else 0) *
        ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary :
          Matrix n n ℝ)ᵀ) i j := rfl

/-- `orthProjKer M` is positive semidefinite. -/
theorem posSemidef_orthProjKer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (orthProjKer M).PosSemidef := by
  rw [orthProjKer_def]; refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num

/-- `orthProjKer M` is symmetric. -/
theorem isSymm_orthProjKer {m n : Type*} [Fintype m] [DecidableEq n] [Fintype n]
    (M : Matrix m n ℝ) : (orthProjKer M).IsSymm :=
  (posSemidef_orthProjKer M).isHermitian

private lemma tendsto_one_sub_transpose_mul_inv_add_smul_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DecidableEq m] (M : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 : Matrix n n ℝ) - Mᵀ * (M * Mᵀ + ε • 1)⁻¹ * M)
      (𝓝[>] 0) (𝓝 (orthProjKer M)) := by
  let hM : (Mᵀ * M).IsHermitian := (posSemidef_conjTranspose_mul_self M).isHermitian
  let U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : Mᵀ * M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  have hlam_nn : ∀ i : n, 0 ≤ hM.eigenvalues i := fun i ↦
    (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i
  let F : (n → ℝ) → Matrix n n ℝ := fun d ↦ U * diagonal d * Uᵀ
  have hF_cont : Continuous F := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    have hsum : ∀ d : n → ℝ, F d r s = ∑ i : n, U r i * d i * U s i := fun d ↦ by
      simp [F, Matrix.mul_apply, diagonal_apply, mul_assoc]
    simp_rw [hsum]; fun_prop
  have hdiag_lim : Tendsto (fun ε : ℝ ↦ fun i : n ↦ (1 + ε⁻¹ * hM.eigenvalues i)⁻¹)
      (𝓝[>] 0) (𝓝 fun i : n ↦ if hM.eigenvalues i = 0 then (1 : ℝ) else 0) := by
    rw [tendsto_pi_nhds]; intro i; by_cases hi : hM.eigenvalues i = 0
    · simp only [hi, mul_zero, add_zero, inv_one, ↓reduceIte]; exact tendsto_const_nhds
    · have hpos : 0 < hM.eigenvalues i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
      have hdiv : Tendsto (fun ε : ℝ ↦ ε / (ε + hM.eigenvalues i)) (𝓝 0)
          (𝓝 (0 / (0 + hM.eigenvalues i))) :=
        tendsto_id.div (tendsto_id.add tendsto_const_nhds) (by simp [hpos.ne'])
      rw [zero_div] at hdiv; simp only [hi, ↓reduceIte]
      refine (hdiv.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hne : ε + hM.eigenvalues i ≠ 0 := by linarith
      field_simp [hε.ne', hne]
  refine ((hF_cont.tendsto _).comp hdiag_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hW := (PosDef.one (n := n) (R := ℝ)).woodbury_inv_add_div_smul_conjTranspose_mul_self
    hε zero_le_one M
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, one_div,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, one_smul] at hW
  rw [add_comm (ε • (1 : Matrix m m ℝ)) (M * Mᵀ)] at hW
  have h1U : (1 : Matrix n n ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by simpa using hUU.symm
  have h1 : (1 : Matrix n n ℝ) + ε⁻¹ • (Mᵀ * M) =
      U * diagonal (fun i ↦ 1 + ε⁻¹ * hM.eigenvalues i) * Uᵀ := by
    have hsm : ε⁻¹ • (Mᵀ * M) = U * diagonal (fun i ↦ ε⁻¹ * hM.eigenvalues i) * Uᵀ := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [congrArg₂ (· + ·) h1U hsm, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  have hprod : (U * diagonal (fun i ↦ 1 + ε⁻¹ * hM.eigenvalues i) * Uᵀ) *
      F (fun i ↦ (1 + ε⁻¹ * hM.eigenvalues i)⁻¹) = 1 := by
    dsimp only [F]
    calc (U * diagonal (fun i ↦ 1 + ε⁻¹ * hM.eigenvalues i) * Uᵀ) *
          (U * diagonal (fun i ↦ (1 + ε⁻¹ * hM.eigenvalues i)⁻¹) * Uᵀ)
        = U * (diagonal (fun i ↦ 1 + ε⁻¹ * hM.eigenvalues i) *
            diagonal (fun i ↦ (1 + ε⁻¹ * hM.eigenvalues i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul]
      _ = 1 := by
          rw [diagonal_mul_diagonal]
          rw [show diagonal (fun i ↦ (1 + ε⁻¹ * hM.eigenvalues i) *
              (1 + ε⁻¹ * hM.eigenvalues i)⁻¹) = 1 by
            ext a b; by_cases hab : a = b
            · subst hab
              have hne : 1 + ε⁻¹ * hM.eigenvalues a ≠ 0 := by
                have := mul_nonneg (inv_nonneg.mpr hε.le) (hlam_nn a); linarith
              simp [mul_inv_cancel₀ hne]
            · simp [hab], Matrix.mul_one, hUU]
  rw [← hW, h1]; exact (Matrix.inv_eq_right_inv hprod).symm

/-! ### 1. Gain Variational Bound -/

private lemma intermittentKalmanStep_true_eq_gain_sub {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef)
    (F : Matrix n m 𝕜) :
    ((A - F * C) * P * (A - F * C)ᴴ + Q + F * R * Fᴴ) -
        intermittentKalmanStep A C Q R P true =
      (F - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹) * (C * P * Cᴴ + R) *
        (F - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹)ᴴ := by
  set S : Matrix m m 𝕜 := C * P * Cᴴ + R; set K : Matrix n m 𝕜 := A * P * Cᴴ * S⁻¹
  have hS_pd : S.PosDef := hR.posSemidef_add (hP.mul_mul_conjTranspose_same C)
  have hKS : K * S = A * P * Cᴴ := by
    rw [show K * S = A * P * Cᴴ * (S⁻¹ * S) by simp only [K, Matrix.mul_assoc],
      nonsing_inv_mul S ((S.isUnit_iff_isUnit_det).mp hS_pd.isUnit), Matrix.mul_one]
  have hSKH : S * Kᴴ = C * P * Aᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hS_pd.1.eq, hP.1.eq,
      Matrix.mul_assoc] using congrArg conjTranspose hKS
  have hKSH : K * S * Kᴴ = A * P * Cᴴ * S⁻¹ * C * P * Aᴴ := by
    rw [hKS]; simp only [K, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hS_pd.1.eq, hP.1.eq, Matrix.mul_assoc]
  have hLHS : ((A - F * C) * P * (A - F * C)ᴴ + Q + F * R * Fᴴ) -
      intermittentKalmanStep A C Q R P true =
      F * C * P * Cᴴ * Fᴴ + F * R * Fᴴ - F * (C * P * Aᴴ) - (A * P * Cᴴ) * Fᴴ +
        K * S * Kᴴ := by
    rw [intermittentKalmanStep_true, conjTranspose_sub, conjTranspose_mul, ← hKSH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hRHS : (F - K) * S * (F - K)ᴴ =
      F * C * P * Cᴴ * Fᴴ + F * R * Fᴴ - F * (C * P * Aᴴ) - (A * P * Cᴴ) * Fᴴ +
        K * S * Kᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc F S Kᴴ, hSKH, hKS]
    simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  exact hLHS.trans hRHS.symm

/-- **Gain-matrix variational upper bound** for `intermittentKalmanStep` (without assuming
`IsUnit A`): for every gain `F : Matrix n m 𝕜`, `P.PosSemidef`, and `R.PosDef`,
`intermittentKalmanStep A C Q R P true ≤ (A - F * C) * P * (A - F * C)ᴴ + Q + F * R * Fᴴ`. -/
theorem intermittentKalmanStep_true_le_gain {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef)
    (F : Matrix n m 𝕜) :
    intermittentKalmanStep A C Q R P true ≤ (A - F * C) * P * (A - F * C)ᴴ + Q + F * R * Fᴴ := by
  rw [le_iff, intermittentKalmanStep_true_eq_gain_sub A C Q hP hR F]
  exact (hR.posSemidef_add
    (hP.mul_mul_conjTranspose_same C)).posSemidef.mul_mul_conjTranspose_same _

private theorem intermittentKalmanStep_true_eq_opt_gain {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) :
    let F := A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹
    intermittentKalmanStep A C Q R P true = (A - F * C) * P * (A - F * C)ᴴ + Q + F * R * Fᴴ := by
  have h := intermittentKalmanStep_true_eq_gain_sub A C Q hP hR (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹)
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at h; exact h.symm

/-! ### 2. Single-Step and Multi-Step Homogeneous Limit Operator $\bar{g}$ -/

section HomogeneousOperator
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

omit [DecidableEq n] in
private lemma covSqrt_zero_eq_zero : covSqrt (0 : Matrix n n ℝ) = 0 :=
  ((PosSemidef.zero.eq_covSqrt_iff PosSemidef.zero).mpr (by simp)).symm

private lemma posSemidef_of_tendsto_nhdsWithin_Ioi {d : Type*}
    {f : ℝ → Matrix d d ℝ} {L : Matrix d d ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hpsd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f ε).PosSemidef) : L.PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto hf hpsd

/-- Single-step homogeneous noise-free limit operator $\bar{g}(X, \gamma)$:
$(A X^{1/2}) P_{\ker(C X^{1/2})} (A X^{1/2})^\top$ when $\gamma = \mathrm{true}$, and
$A X A^\top$ when $\gamma = \mathrm{false}$. -/
noncomputable def gBarStep (A : Matrix n n ℝ) (C : Matrix m n ℝ) (X : Matrix n n ℝ)
    (γ : Bool) : Matrix n n ℝ :=
  if γ then (A * covSqrt X) * orthProjKer (C * covSqrt X) * (A * covSqrt X)ᵀ else A * X * Aᵀ

lemma gBarStep_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (X : Matrix n n ℝ) (γ : Bool) :
    gBarStep A C X γ = if γ then (A * covSqrt X) * orthProjKer (C * covSqrt X) * (A * covSqrt X)ᵀ
      else A * X * Aᵀ := rfl
@[simp, grind =] lemma gBarStep_apply (A : Matrix n n ℝ) (C : Matrix m n ℝ) (X : Matrix n n ℝ)
    (γ : Bool) (i j : n) : gBarStep A C X γ i j = (if γ then
      (A * covSqrt X) * orthProjKer (C * covSqrt X) * (A * covSqrt X)ᵀ else A * X * Aᵀ) i j := rfl
@[simp, grind =] lemma gBarStep_false (A : Matrix n n ℝ) (C : Matrix m n ℝ) (X : Matrix n n ℝ) :
    gBarStep A C X false = A * X * Aᵀ := rfl
@[simp, grind =] lemma gBarStep_true (A : Matrix n n ℝ) (C : Matrix m n ℝ) (X : Matrix n n ℝ) :
    gBarStep A C X true = (A * covSqrt X) * orthProjKer (C * covSqrt X) * (A * covSqrt X)ᵀ := rfl
@[simp, grind =] lemma gBarStep_zero_prior (A : Matrix n n ℝ) (C : Matrix m n ℝ) (γ : Bool) :
    gBarStep A C 0 γ = 0 := by cases γ <;> simp [gBarStep_def, covSqrt_zero_eq_zero]

/-- `gBarStep A C X γ` is positive semidefinite for `X.PosSemidef`. -/
theorem posSemidef_gBarStep (A : Matrix n n ℝ) (C : Matrix m n ℝ) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (γ : Bool) : (gBarStep A C X γ).PosSemidef := by
  cases γ
  · simpa only [gBarStep_false, conjTranspose_eq_transpose_of_trivial] using
      hX.mul_mul_conjTranspose_same A
  · simpa only [gBarStep_true, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_orthProjKer (C * covSqrt X)).mul_mul_conjTranspose_same (A * covSqrt X)

/-- **Limit characterization of `gBarStep`**: for `X.PosSemidef`,
`intermittentKalmanStep A C 0 (ε • 1) X γ → gBarStep A C X γ` as `ε → 0⁺`. -/
theorem tendsto_intermittentKalmanStep_zero_smul_one [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {X : Matrix n n ℝ} (hX : X.PosSemidef) (γ : Bool) :
    Tendsto (fun ε : ℝ ↦ intermittentKalmanStep A C 0 (ε • 1) X γ)
      (𝓝[>] 0) (𝓝 (gBarStep A C X γ)) := by
  cases γ
  · simpa only [intermittentKalmanStep_false, add_zero, conjTranspose_eq_transpose_of_trivial,
      gBarStep_false] using tendsto_const_nhds
  · let S : Matrix n n ℝ := covSqrt X
    have hSS : S * S = X := hX.covSqrt_mul_self; have hSt : Sᵀ = S := isSymm_covSqrt X
    have hcont : Continuous (fun Z : Matrix n n ℝ ↦ (A * S) * Z * (A * S)ᵀ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    refine ((hcont.tendsto _).comp (tendsto_one_sub_transpose_mul_inv_add_smul_one (C * S))).congr
      fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    rw [intermittentKalmanStep_true, add_zero, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial]
    have h1 : (A * S) * (1 : Matrix n n ℝ) * (A * S)ᵀ = A * X * Aᵀ := by
      rw [Matrix.mul_one, transpose_mul, hSt, Matrix.mul_assoc A S (S * Aᵀ),
        ← Matrix.mul_assoc S S Aᵀ, hSS, Matrix.mul_assoc]
    have h2 : (A * S) * ((C * S)ᵀ * ((C * S) * (C * S)ᵀ + ε • 1)⁻¹ * (C * S)) * (A * S)ᵀ =
        A * X * Cᵀ * (C * X * Cᵀ + ε • 1)⁻¹ * C * X * Aᵀ := by
      rw [show (C * S) * (C * S)ᵀ = C * X * Cᵀ by
        rw [transpose_mul, hSt, Matrix.mul_assoc C S (S * Cᵀ), ← Matrix.mul_assoc S S Cᵀ, hSS,
          Matrix.mul_assoc], transpose_mul, transpose_mul, hSt]
      calc (A * S) * (S * Cᵀ * (C * X * Cᵀ + ε • 1)⁻¹ * (C * S)) * (S * Aᵀ)
          = A * (S * S) * Cᵀ * (C * X * Cᵀ + ε • 1)⁻¹ * C * (S * S) * Aᵀ := by
            simp only [Matrix.mul_assoc]
        _ = A * X * Cᵀ * (C * X * Cᵀ + ε • 1)⁻¹ * C * X * Aᵀ := by rw [hSS]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]

/-- `gBarStep` is dominated by `intermittentKalmanStep` with zero process noise and `R.PosDef`. -/
theorem gBarStep_le_intermittentKalmanStep [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {X : Matrix n n ℝ} {R : Matrix m m ℝ} (hX : X.PosSemidef) (hR : R.PosDef) (γ : Bool) :
    gBarStep A C X γ ≤ intermittentKalmanStep A C 0 R X γ := by
  obtain ⟨c, hc, hcR⟩ := posDef_exists_pos_smul_one_le hR
  refine posSemidef_of_tendsto_nhdsWithin_Ioi
    (tendsto_const_nhds.sub (tendsto_intermittentKalmanStep_zero_smul_one A C hX γ)) ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hc)] with ε hε
  exact intermittentKalmanStep_mono_measNoise A C 0 hX (PosDef.one.smul hε.1)
    ((le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hε.2.le))).trans
      hcR) γ

/-- Loewner monotonicity of `gBarStep`. -/
theorem gBarStep_mono (A : Matrix n n ℝ) (C : Matrix m n ℝ) {X₁ X₂ : Matrix n n ℝ}
    (hX₁ : X₁.PosSemidef) (hX : X₁ ≤ X₂) (γ : Bool) :
    gBarStep A C X₁ γ ≤ gBarStep A C X₂ γ := by
  classical
  have hX₂ : X₂.PosSemidef := add_sub_cancel X₁ X₂ ▸ hX₁.add hX
  refine posSemidef_of_tendsto_nhdsWithin_Ioi
    ((tendsto_intermittentKalmanStep_zero_smul_one A C hX₂ γ).sub
      (tendsto_intermittentKalmanStep_zero_smul_one A C hX₁ γ)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact intermittentKalmanStep_mono_left A C 0 hX₁ hX (PosDef.one.smul hε) γ

/-- Positive homogeneity of `gBarStep` for `0 ≤ s`. -/
theorem gBarStep_smul (A : Matrix n n ℝ) (C : Matrix m n ℝ) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (γ : Bool) :
    gBarStep A C (s • X) γ = s • gBarStep A C X γ := by
  classical
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hdiv : Tendsto (fun ε : ℝ ↦ ε / s) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.div_const s).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by simp), by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact div_pos hε hs_pos⟩
    have hR : Tendsto (fun ε : ℝ ↦ intermittentKalmanStep A C 0 (ε • 1) (s • X) γ)
        (𝓝[>] 0) (𝓝 (s • gBarStep A C X γ)) := by
      refine (((continuous_const_smul s).tendsto _).comp
        ((tendsto_intermittentKalmanStep_zero_smul_one A C hX γ).comp hdiv)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _hε
      have hsm := intermittentKalmanStep_smul A C (0 : Matrix n n ℝ)
        ((ε / s) • (1 : Matrix m m ℝ)) X hs_pos γ
      rw [RCLike.ofReal_real_eq_id, id_eq, smul_zero, smul_smul,
        mul_div_cancel₀ ε hs_pos.ne'] at hsm
      exact hsm.symm
    exact tendsto_nhds_unique (tendsto_intermittentKalmanStep_zero_smul_one A C (hX.smul hs) γ) hR

/-- Superadditivity of `gBarStep` on the positive-semidefinite cone. -/
theorem gBarStep_add_le (A : Matrix n n ℝ) (C : Matrix m n ℝ) {X Y : Matrix n n ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (γ : Bool) :
    gBarStep A C X γ + gBarStep A C Y γ ≤ gBarStep A C (X + Y) γ := by
  classical
  cases γ
  · rw [gBarStep_false, gBarStep_false, gBarStep_false, Matrix.mul_add, Matrix.add_mul]
  · have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.div_const (2 : ℝ)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp), by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact half_pos hε⟩
    have hlim : Tendsto (fun ε : ℝ ↦ intermittentKalmanStep A C 0 (ε • 1) (X + Y) true -
        (intermittentKalmanStep A C 0 ((ε / 2) • 1) X true +
          intermittentKalmanStep A C 0 ((ε / 2) • 1) Y true)) (𝓝[>] 0)
        (𝓝 (gBarStep A C (X + Y) true - (gBarStep A C X true + gBarStep A C Y true))) :=
      (tendsto_intermittentKalmanStep_zero_smul_one A C (hX.add hY) true).sub
        (((tendsto_intermittentKalmanStep_zero_smul_one A C hX true).comp hhalf).add
          ((tendsto_intermittentKalmanStep_zero_smul_one A C hY true).comp hhalf))
    refine posSemidef_of_tendsto_nhdsWithin_Ioi hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hR2 : ((ε / 2) • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul (half_pos hε)
    have hR1 : (ε • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul hε
    set F : Matrix n m ℝ := A * (X + Y) * Cᵀ * (C * (X + Y) * Cᵀ + ε • 1)⁻¹
    have h1 := intermittentKalmanStep_true_le_gain A C 0 hX hR2 F
    have h2 := intermittentKalmanStep_true_le_gain A C 0 hY hR2 F
    have heq := intermittentKalmanStep_true_eq_opt_gain A C (0 : Matrix n n ℝ) (hX.add hY) hR1
    simp only [conjTranspose_eq_transpose_of_trivial, add_zero, Matrix.mul_smul,
      Matrix.smul_mul] at h1 h2 heq
    have hsum : ((A - F * C) * X * (A - F * C)ᵀ + (ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ)) +
        ((A - F * C) * Y * (A - F * C)ᵀ + (ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ)) =
        intermittentKalmanStep A C 0 (ε • 1) (X + Y) true := by
      rw [heq]; change _ = (A - F * C) * (X + Y) * (A - F * C)ᵀ + ε • (F * (1 : Matrix m m ℝ) * Fᵀ)
      rw [Matrix.mul_add, Matrix.add_mul,
        show (A - F * C) * X * (A - F * C)ᵀ + (ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ) +
          ((A - F * C) * Y * (A - F * C)ᵀ + (ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ)) =
          (A - F * C) * X * (A - F * C)ᵀ + (A - F * C) * Y * (A - F * C)ᵀ +
            ((ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ) +
              (ε / 2) • (F * (1 : Matrix m m ℝ) * Fᵀ)) by abel, ← add_smul, add_halves]
    rw [← le_iff, ← hsum, le_iff]
    rw [le_iff] at h1 h2; simpa only [add_sub_add_comm] using h1.add h2

/-- Homogeneous gain upper bound: `gBarStep A C X true ≤ (A - L * C) * X * (A - L * C)ᵀ`. -/
theorem gBarStep_le_gain (A : Matrix n n ℝ) (C : Matrix m n ℝ) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (L : Matrix n m ℝ) :
    gBarStep A C X true ≤ (A - L * C) * X * (A - L * C)ᵀ := by
  classical
  have hl : Tendsto (fun ε : ℝ ↦ (A - L * C) * X * (A - L * C)ᵀ + ε • (L * Lᵀ))
      (𝓝[>] 0) (𝓝 ((A - L * C) * X * (A - L * C)ᵀ)) := by
    simpa using (tendsto_const_nhds (x := (A - L * C) * X * (A - L * C)ᵀ)).add
      (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).smul_const
        (L * Lᵀ))
  refine posSemidef_of_tendsto_nhdsWithin_Ioi
    (hl.sub (tendsto_intermittentKalmanStep_zero_smul_one A C hX true)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h := intermittentKalmanStep_true_le_gain A C 0 hX (PosDef.one.smul hε) L
  rw [le_iff] at h
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul] using h

/-- Multi-step trajectory recursion for the homogeneous limit operator $\bar{g}$. -/
noncomputable def gBarRiccati (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (γ : ℕ → Bool) : ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 => gBarStep A C (gBarRiccati A C P₀ γ k) (γ k)

lemma gBarRiccati_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ) (γ : ℕ → Bool) :
    gBarRiccati A C P₀ γ = Nat.rec P₀ fun k Pk ↦ gBarStep A C Pk (γ k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [gBarRiccati, ih]
@[simp, grind =] lemma gBarRiccati_zero (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (γ : ℕ → Bool) : gBarRiccati A C P₀ γ 0 = P₀ := rfl
@[simp, grind =] lemma gBarRiccati_succ (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (γ : ℕ → Bool) (k : ℕ) :
    gBarRiccati A C P₀ γ (k + 1) = gBarStep A C (gBarRiccati A C P₀ γ k) (γ k) := rfl

theorem gBarRiccati_congr (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    {γ₁ γ₂ : ℕ → Bool} {k : ℕ} (hγ : ∀ i < k, γ₁ i = γ₂ i) :
    gBarRiccati A C P₀ γ₁ k = gBarRiccati A C P₀ γ₂ k := by
  induction k with | zero => rfl | succ k ih =>
    rw [gBarRiccati_succ, gBarRiccati_succ, ih fun i hi ↦ hγ i (Nat.lt_succ_of_lt hi),
      hγ k (Nat.lt_succ_self k)]

theorem gBarRiccati_add (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (γ : ℕ → Bool) (k l : ℕ) : gBarRiccati A C P₀ γ (k + l) =
      gBarRiccati A C (gBarRiccati A C P₀ γ k) (fun i ↦ γ (k + i)) l := by
  induction l with | zero => simp | succ l ih =>
    rw [← Nat.add_assoc, gBarRiccati_succ, gBarRiccati_succ, ih]

theorem posSemidef_gBarRiccati (A : Matrix n n ℝ) (C : Matrix m n ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) (γ : ℕ → Bool) (k : ℕ) : (gBarRiccati A C P₀ γ k).PosSemidef := by
  induction k with | zero => exact hP₀ | succ k ih => exact posSemidef_gBarStep A C ih (γ k)

theorem gBarRiccati_mono (A : Matrix n n ℝ) (C : Matrix m n ℝ) {P₀₁ P₀₂ : Matrix n n ℝ}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂) (γ : ℕ → Bool) (k : ℕ) :
    gBarRiccati A C P₀₁ γ k ≤ gBarRiccati A C P₀₂ γ k := by
  induction k with | zero => exact hP₀ | succ k ih =>
    exact gBarStep_mono A C (posSemidef_gBarRiccati A C hP₀₁ γ k) ih (γ k)

theorem gBarRiccati_smul (A : Matrix n n ℝ) (C : Matrix m n ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (γ : ℕ → Bool) (k : ℕ) :
    gBarRiccati A C (s • P₀) γ k = s • gBarRiccati A C P₀ γ k := by
  induction k with | zero => rfl | succ k ih =>
    rw [gBarRiccati_succ, gBarRiccati_succ, ih,
      gBarStep_smul A C (posSemidef_gBarRiccati A C hP₀ γ k) hs (γ k)]

theorem gBarRiccati_add_le (A : Matrix n n ℝ) (C : Matrix m n ℝ) {P₀₁ P₀₂ : Matrix n n ℝ}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀₂ : P₀₂.PosSemidef) (γ : ℕ → Bool) (k : ℕ) :
    gBarRiccati A C P₀₁ γ k + gBarRiccati A C P₀₂ γ k ≤ gBarRiccati A C (P₀₁ + P₀₂) γ k := by
  induction k with | zero => exact le_rfl | succ k ih =>
    have hp₁ := posSemidef_gBarRiccati A C hP₀₁ γ k
    have hp₂ := posSemidef_gBarRiccati A C hP₀₂ γ k
    exact (gBarStep_add_le A C hp₁ hp₂ (γ k)).trans (gBarStep_mono A C (hp₁.add hp₂) ih (γ k))

theorem sum_gBarRiccati_le {ι : Type*} (A : Matrix n n ℝ) (C : Matrix m n ℝ) (s : Finset ι)
    (P : ι → Matrix n n ℝ) (hP : ∀ i ∈ s, (P i).PosSemidef) (γ : ℕ → Bool) (k : ℕ) :
    (∑ i ∈ s, gBarRiccati A C (P i) γ k) ≤ gBarRiccati A C (∑ i ∈ s, P i) γ k := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : gBarRiccati A C 0 γ k = 0 := by
      induction k with | zero => rfl | succ k ih => rw [gBarRiccati_succ, ih, gBarStep_zero_prior]
    rw [h0]
  | insert a s ha ih =>
    have haP : (P a).PosSemidef := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ i ∈ s, (P i).PosSemidef := fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : gBarRiccati A C (P a) γ k + ∑ i ∈ s, gBarRiccati A C (P i) γ k ≤
        gBarRiccati A C (P a) γ k + gBarRiccati A C (∑ i ∈ s, P i) γ k := by
      rw [le_iff] at ih ⊢; simpa [add_sub_add_left_eq_sub] using ih (fun i hi ↦ hsP i hi)
    exact h1.trans (gBarRiccati_add_le A C haP (posSemidef_sum s hsP) γ k)

theorem gBarRiccati_le_intermittentRiccati [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q P₀ : Matrix n n ℝ} {R : Matrix m m ℝ} (hP₀ : P₀.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    gBarRiccati A C P₀ γ k ≤ intermittentRiccati A C Q P₀ R γ k := by
  induction k with | zero => exact le_rfl | succ k ih =>
    rw [gBarRiccati_succ, intermittentRiccati_succ]
    exact ((gBarStep_mono A C (posSemidef_gBarRiccati A C hP₀ γ k) ih (γ k)).trans
      (gBarStep_le_intermittentKalmanStep A C (posSemidef_intermittentRiccati A C hP₀ hQ hR γ k)
        hR (γ k))).trans (intermittentKalmanStep_mono_noise A C hQ.nonneg R _ (γ k))

/-- Expected multi-step homogeneous covariance `E[gBarRiccati A C P₀ γ k]`. -/
noncomputable def expectedGBarRiccati (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (p : ℝ) (k : ℕ) : Matrix n n ℝ :=
  ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ •
    gBarRiccati A C P₀ (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k

lemma expectedGBarRiccati_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (P₀ : Matrix n n ℝ)
    (p : ℝ) (k : ℕ) : expectedGBarRiccati A C P₀ p k = ∑ σ : Fin k → Bool,
      bernoulliPrefixProb p σ •
        gBarRiccati A C P₀ (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k := rfl
@[simp, grind =] lemma expectedGBarRiccati_zero (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (P₀ : Matrix n n ℝ) (p : ℝ) : expectedGBarRiccati A C P₀ p 0 = P₀ := by
  simp [expectedGBarRiccati_def]

theorem posSemidef_expectedGBarRiccati (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (expectedGBarRiccati A C P₀ p k).PosSemidef := by
  rw [expectedGBarRiccati_def]
  exact posSemidef_sum Finset.univ fun σ _ ↦
    (posSemidef_gBarRiccati A C hP₀ _ k).smul (bernoulliPrefixProb_nonneg hp σ)

theorem expectedGBarRiccati_isSymm (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) (p : ℝ) (k : ℕ) :
    (expectedGBarRiccati A C P₀ p k).IsSymm := by
  rw [expectedGBarRiccati_def, Matrix.IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [transpose_smul, (posSemidef_gBarRiccati A C hP₀ _ k).isHermitian.isSymm.eq]

theorem expectedGBarRiccati_mono (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀₁ P₀₂ : Matrix n n ℝ} (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedGBarRiccati A C P₀₁ p k ≤ expectedGBarRiccati A C P₀₂ p k := by
  rw [le_iff, expectedGBarRiccati_def, expectedGBarRiccati_def, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
  rw [← smul_sub]
  exact (le_iff.mp (gBarRiccati_mono A C hP₀₁ hP₀ _ k)).smul (bernoulliPrefixProb_nonneg hp σ)

theorem expectedGBarRiccati_smul (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (k : ℕ) :
    expectedGBarRiccati A C (s • P₀) p k = s • expectedGBarRiccati A C P₀ p k := by
  rw [expectedGBarRiccati_def, expectedGBarRiccati_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [gBarRiccati_smul A C hP₀ hs, smul_comm]

theorem expectedGBarRiccati_add_le (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀₁ P₀₂ : Matrix n n ℝ} (hP₀₁ : P₀₁.PosSemidef) (hP₀₂ : P₀₂.PosSemidef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedGBarRiccati A C P₀₁ p k + expectedGBarRiccati A C P₀₂ p k ≤
      expectedGBarRiccati A C (P₀₁ + P₀₂) p k := by
  rw [le_iff, expectedGBarRiccati_def, expectedGBarRiccati_def, expectedGBarRiccati_def,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
  rw [← smul_add, ← smul_sub]
  exact (le_iff.mp (gBarRiccati_add_le A C hP₀₁ hP₀₂ _ k)).smul (bernoulliPrefixProb_nonneg hp σ)

theorem expectedGBarRiccati_le_expectedIntermittentRiccati [DecidableEq m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q P₀ : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedGBarRiccati A C P₀ p k ≤ expectedIntermittentRiccati A C Q P₀ R p k := by
  rw [le_iff, expectedGBarRiccati_def, expectedIntermittentRiccati_def, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← smul_sub]
  exact (le_iff.mp (gBarRiccati_le_intermittentRiccati A C hP₀ hQ hR _ k)).smul
    (bernoulliPrefixProb_nonneg hp σ)

private lemma continuous_bernoulliPrefixProb (k : ℕ) (σ : Fin k → Bool) :
    Continuous fun p : ℝ ↦ bernoulliPrefixProb p σ := by
  simp only [bernoulliPrefixProb_def]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    refine Continuous.mul ?_ ih
    cases σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; fun_prop

/-- Continuity of `p ↦ expectedGBarRiccati A C P₀ p k`. -/
theorem continuous_expectedGBarRiccati (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (P₀ : Matrix n n ℝ) (k : ℕ) : Continuous fun p : ℝ ↦ expectedGBarRiccati A C P₀ p k := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  have hsum : ∀ p : ℝ, expectedGBarRiccati A C P₀ p k a b =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ *
        gBarRiccati A C P₀ (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k a b := fun p ↦ by
    simp [expectedGBarRiccati_def, Matrix.sum_apply]
  simp_rw [hsum]
  induction (Finset.univ : Finset (Fin k → Bool)) using Finset.induction with
  | empty => simp [continuous_const]
  | insert σ s hσ ih =>
    simp_rw [Finset.sum_insert hσ]
    exact ((continuous_bernoulliPrefixProb k σ).mul continuous_const).add ih

omit [DecidableEq n] in
/-- Continuity of `p ↦ expectedIntermittentRiccati A C Q P₀ R p k` over `ℝ`. -/
theorem continuous_expectedIntermittentRiccati [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (Q P₀ : Matrix n n ℝ) (R : Matrix m m ℝ) (k : ℕ) :
    Continuous fun p : ℝ ↦ expectedIntermittentRiccati A C Q P₀ R p k := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  have hsum : ∀ p : ℝ, expectedIntermittentRiccati A C Q P₀ R p k a b =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ *
        intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k a b :=
    fun p ↦ by simp
  simp_rw [hsum]
  induction (Finset.univ : Finset (Fin k → Bool)) using Finset.induction with
  | empty => simp [continuous_const]
  | insert σ s hσ ih =>
    simp_rw [Finset.sum_insert hσ]
    exact ((continuous_bernoulliPrefixProb k σ).mul continuous_const).add ih

private lemma bernoulliPrefixProb_append_real {p : ℝ} {k l : ℕ} (σ₁ : Fin k → Bool)
    (σ₂ : Fin l → Bool) :
    bernoulliPrefixProb p (Fin.append σ₁ σ₂) =
      bernoulliPrefixProb p σ₁ * bernoulliPrefixProb p σ₂ := by
  simp only [bernoulliPrefixProb_def, Fin.prod_univ_add]
  congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- **Exact Markov conditioning identity** for `expectedGBarRiccati`. -/
theorem expectedGBarRiccati_add_eq_sum (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (P₀ : Matrix n n ℝ) (p : ℝ) (k l : ℕ) :
    expectedGBarRiccati A C P₀ p (k + l) =
      ∑ σ₁ : Fin k → Bool, bernoulliPrefixProb p σ₁ •
        expectedGBarRiccati A C
          (gBarRiccati A C P₀ (fun i ↦ if h : i < k then σ₁ ⟨i, h⟩ else false) k) p l := by
  let e : (Fin k → Bool) × (Fin l → Bool) ≃ (Fin (k + l) → Bool) :=
    { toFun := fun x ↦ Fin.append x.1 x.2
      invFun := fun τ ↦ (fun i ↦ τ (Fin.castAdd l i), fun j ↦ τ (Fin.natAdd k j))
      left_inv := fun ⟨σ₁, σ₂⟩ ↦ by ext i <;> simp
      right_inv := fun τ ↦ by
        ext i; refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i }
  rw [expectedGBarRiccati_def, ← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [expectedGBarRiccati_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  change bernoulliPrefixProb p (Fin.append σ₁ σ₂) •
      gBarRiccati A C P₀ (fun i ↦ if h : i < k + l then Fin.append σ₁ σ₂ ⟨i, h⟩ else false)
        (k + l) = _
  rw [smul_smul, bernoulliPrefixProb_append_real σ₁ σ₂]
  congr 1
  rw [gBarRiccati_add A C P₀ _ k l]
  have hk_eq : gBarRiccati A C P₀ (fun i ↦ if h : i < k + l then Fin.append σ₁ σ₂ ⟨i, h⟩
      else false) k = gBarRiccati A C P₀ (fun i ↦ if h : i < k then σ₁ ⟨i, h⟩ else false) k :=
    gBarRiccati_congr A C P₀ fun i hi ↦ by
      have hik : i < k + l := by omega
      have hcast : (⟨i, hik⟩ : Fin (k + l)) = Fin.castAdd l ⟨i, hi⟩ := by ext; rfl
      simp only [hi, hik, ↓reduceDIte, hcast, Fin.append_left]
  rw [hk_eq]
  exact gBarRiccati_congr A C _ fun i hi ↦ by
    have hik : k + i < k + l := by omega
    have hcast : (⟨k + i, hik⟩ : Fin (k + l)) = Fin.natAdd k ⟨i, hi⟩ := by ext; rfl
    simp only [hi, hik, ↓reduceDIte, hcast, Fin.append_right]

omit [DecidableEq n] in
/-- **Exact Markov conditioning identity** for `expectedIntermittentRiccati` over `ℝ`. -/
theorem expectedIntermittentRiccati_add_eq_sum [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (Q P₀ : Matrix n n ℝ) (R : Matrix m m ℝ) (p : ℝ) (k l : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + l) =
      ∑ σ₁ : Fin k → Bool, bernoulliPrefixProb p σ₁ •
        expectedIntermittentRiccati A C Q
          (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ₁ ⟨i, h⟩ else false) k)
          R p l := by
  let e : (Fin k → Bool) × (Fin l → Bool) ≃ (Fin (k + l) → Bool) :=
    { toFun := fun x ↦ Fin.append x.1 x.2
      invFun := fun τ ↦ (fun i ↦ τ (Fin.castAdd l i), fun j ↦ τ (Fin.natAdd k j))
      left_inv := fun ⟨σ₁, σ₂⟩ ↦ by ext i <;> simp
      right_inv := fun τ ↦ by
        ext i; refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i }
  simp only [expectedIntermittentRiccati_def, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  change bernoulliPrefixProb p (Fin.append σ₁ σ₂) •
      intermittentRiccati A C Q P₀ R
        (fun i ↦ if h : i < k + l then Fin.append σ₁ σ₂ ⟨i, h⟩ else false) (k + l) = _
  rw [smul_smul, bernoulliPrefixProb_append_real σ₁ σ₂]
  congr 1
  rw [intermittentRiccati_add A C Q P₀ R _ k l]
  have hk_eq : intermittentRiccati A C Q P₀ R
      (fun i ↦ if h : i < k + l then Fin.append σ₁ σ₂ ⟨i, h⟩ else false) k =
      intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ₁ ⟨i, h⟩ else false) k :=
    intermittentRiccati_congr A C Q P₀ R fun i hi ↦ by
      have hik : i < k + l := by omega
      have hcast : (⟨i, hik⟩ : Fin (k + l)) = Fin.castAdd l ⟨i, hi⟩ := by ext; rfl
      simp only [hi, hik, ↓reduceDIte, hcast, Fin.append_left]
  rw [hk_eq]
  exact intermittentRiccati_congr A C Q _ R fun i hi ↦ by
    have hik : k + i < k + l := by omega
    have hcast : (⟨k + i, hik⟩ : Fin (k + l)) = Fin.natAdd k ⟨i, hi⟩ := by ext; rfl
    simp only [hi, hik, ↓reduceDIte, hcast, Fin.append_right]

/-- **One-block trace contraction for `expectedGBarRiccati`**: for any `P₀.PosSemidef` and
`p ∈ [0, 1]`,
`(expectedGBarRiccati A C P₀ p K).trace ≤ P₀.trace * (expectedGBarRiccati A C 1 p K).trace`. -/
theorem trace_expectedGBarRiccati_le_mul (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    (expectedGBarRiccati A C P₀ p K).trace ≤
      P₀.trace * (expectedGBarRiccati A C 1 p K).trace := by
  have hP₀_tr : 0 ≤ P₀.trace := by simpa using hP₀.trace_nonneg
  have hP₀_le : P₀ ≤ P₀.trace • (1 : Matrix n n ℝ) := by
    simpa using posSemidef_le_re_trace_smul_one hP₀
  have hmono := expectedGBarRiccati_mono A C hP₀ hP₀_le hp K
  rw [expectedGBarRiccati_smul A C PosSemidef.one hP₀_tr p K] at hmono
  have htr : 0 ≤ (P₀.trace • expectedGBarRiccati A C 1 p K -
      expectedGBarRiccati A C P₀ p K).trace := by
    simpa using (le_iff.mp hmono).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at htr
  exact htr

/-- **Geometric trace contraction along blocks** for `expectedGBarRiccati`: if
`(expectedGBarRiccati A C 1 p K).trace ≤ r`, then for any `P₀.PosSemidef` and `q : ℕ`,
`(expectedGBarRiccati A C P₀ p (q * K)).trace ≤ P₀.trace * r ^ q`. -/
theorem trace_expectedGBarRiccati_mul_le_pow (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {K : ℕ} (hK : (expectedGBarRiccati A C 1 p K).trace ≤ r) (q : ℕ) :
    (expectedGBarRiccati A C P₀ p (q * K)).trace ≤ P₀.trace * r ^ q := by
  have htr0 : 0 ≤ (expectedGBarRiccati A C 1 p K).trace := by
    simpa using (posSemidef_expectedGBarRiccati A C PosSemidef.one hp K).trace_nonneg
  have hr : 0 ≤ r := htr0.trans hK
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, expectedGBarRiccati_add_eq_sum, Matrix.trace_sum]
    have hsum : (∑ σ₁ : Fin (q * K) → Bool, (bernoulliPrefixProb p σ₁ •
        expectedGBarRiccati A C
          (gBarRiccati A C P₀ (fun i ↦ if h : i < q * K then σ₁ ⟨i, h⟩ else false) (q * K))
          p K).trace) ≤
        (expectedGBarRiccati A C P₀ p (q * K)).trace * r := by
      have htr_sum : (expectedGBarRiccati A C P₀ p (q * K)).trace * r =
          ∑ σ₁ : Fin (q * K) → Bool, bernoulliPrefixProb p σ₁ *
            ((gBarRiccati A C P₀ (fun i ↦ if h : i < q * K then σ₁ ⟨i, h⟩ else false)
              (q * K)).trace * r) := by
        rw [expectedGBarRiccati_def, Matrix.trace_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [Matrix.trace_smul, smul_eq_mul, mul_assoc]
      rw [htr_sum]
      refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (bernoulliPrefixProb_nonneg hp σ₁)
      have hpsd := posSemidef_gBarRiccati A C hP₀
        (fun i ↦ if h : i < q * K then σ₁ ⟨i, h⟩ else false) (q * K)
      have htr_nn : 0 ≤ (gBarRiccati A C P₀
          (fun i ↦ if h : i < q * K then σ₁ ⟨i, h⟩ else false) (q * K)).trace := by
        simpa using hpsd.trace_nonneg
      exact (trace_expectedGBarRiccati_le_mul A C hpsd hp K).trans
        (mul_le_mul_of_nonneg_left hK htr_nn)
    exact hsum.trans (by
      calc (expectedGBarRiccati A C P₀ p (q * K)).trace * r
          ≤ (P₀.trace * r ^ q) * r := mul_le_mul_of_nonneg_right ih hr
        _ = P₀.trace * r ^ (q + 1) := by rw [pow_succ, mul_assoc])

omit [DecidableEq n] in
/-- One-step Bernoulli expectation identity for `intermittentRiccati` over `ℝ`. -/
theorem expectedIntermittentRiccati_succ_eq_sum [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (Q P₀ : Matrix n n ℝ) (R : Matrix m m ℝ) (p : ℝ) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + 1) =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ •
        (p • intermittentKalmanStep A C Q R
            (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k)
            true +
          (1 - p) • intermittentKalmanStep A C Q R
            (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k)
            false) := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.snocEquiv (fun _ ↦ Bool)
  let Pσ : (Fin k → Bool) → Matrix n n ℝ := fun σ ↦
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k
  simp only [expectedIntermittentRiccati_def, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Fintype.sum_equiv e _ (fun τ ↦ bernoulliPrefixProb p τ • intermittentRiccati A C Q P₀ R
      (fun i ↦ if h : i < k + 1 then τ ⟨i, h⟩ else false) (k + 1)) fun _ ↦ rfl]
  simp only [e, Fin.snocEquiv_apply, bernoulliPrefixProb_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Fintype.sum_bool]
  have hcongr : ∀ b : Bool,
      intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k + 1 then
        Fin.snoc (α := fun _ ↦ Bool) σ b ⟨i, h⟩ else false) (k + 1) =
      intermittentKalmanStep A C Q R (Pσ σ) b := fun b ↦ by
    rw [intermittentRiccati_succ]
    have hb : (if h : k < k + 1 then
        Fin.snoc (α := fun _ ↦ Bool) σ b ⟨k, h⟩ else false) = b := by simp [Fin.snoc]
    have hk : intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k + 1 then
        Fin.snoc (α := fun _ ↦ Bool) σ b ⟨i, h⟩ else false) k = Pσ σ :=
      intermittentRiccati_congr A C Q P₀ R fun i hi ↦ by
        have hi1 : i < k + 1 := Nat.lt_succ_of_lt hi
        have hcast : (⟨i, hi1⟩ : Fin (k + 1)) = (⟨i, hi⟩ : Fin k).castSucc := rfl
        simp only [hi, hi1, ↓reduceDIte, hcast, Fin.snoc_castSucc]
    rw [hb, hk]
  simp only [hcongr, ↓reduceIte, Bool.false_eq_true, smul_add, smul_smul, mul_comm]
  rfl

omit [DecidableEq n] in
/-- Single-step linear bound: for `P₀.PosSemidef`, `Q.PosSemidef`, `R.PosDef`, and `p ∈ [0, 1]`,
`expectedIntermittentRiccati A C Q P₀ R p (k + 1) ≤
  A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ + Q`. -/
theorem expectedIntermittentRiccati_succ_le_openLoop [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q P₀ : Matrix n n ℝ} {R : Matrix m m ℝ} (hP₀ : P₀.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + 1) ≤
      A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ + Q := by
  let Pσ : (Fin k → Bool) → Matrix n n ℝ := fun σ ↦
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k
  have hrhs : A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ + Q =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ •
        (p • (A * Pσ σ * Aᵀ + Q) + (1 - p) • (A * Pσ σ * Aᵀ + Q)) := by
    rw [show expectedIntermittentRiccati A C Q P₀ R p k =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ • Pσ σ from by
        simp [expectedIntermittentRiccati_def, Pσ],
      Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    conv_lhs => rw [show Q = ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ • Q by
      rw [← Finset.sum_smul, sum_bernoulliPrefixProb, one_smul]]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [expectedIntermittentRiccati_succ_eq_sum, hrhs, le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
  rw [← smul_sub]
  refine PosSemidef.smul ?_ (bernoulliPrefixProb_nonneg hp σ)
  have hPσ : (Pσ σ).PosSemidef := posSemidef_intermittentRiccati A C hP₀ hQ hR _ k
  have htrue : intermittentKalmanStep A C Q R (Pσ σ) true ≤ A * Pσ σ * Aᵀ + Q := by
    simpa only [intermittentKalmanStep_false, conjTranspose_eq_transpose_of_trivial] using
      intermittentKalmanStep_true_le_false A C Q hPσ hR
  have hfalse : intermittentKalmanStep A C Q R (Pσ σ) false = A * Pσ σ * Aᵀ + Q := by
    simp [intermittentKalmanStep_false, conjTranspose_eq_transpose_of_trivial]
  rw [hfalse]
  simpa only [add_sub_add_right_eq_sub, ← smul_sub] using (le_iff.mp htrue).smul hp.1

omit [DecidableEq n] in
/-- **Concavity of `intermittentKalmanStep`** on the positive-semidefinite cone for `t ∈ [0, 1]`. -/
theorem intermittentKalmanStep_concave [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q X Y : Matrix n n ℝ} {R : Matrix m m ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hR : R.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (γ : Bool) :
    t • intermittentKalmanStep A C Q R X γ + (1 - t) • intermittentKalmanStep A C Q R Y γ ≤
      intermittentKalmanStep A C Q R (t • X + (1 - t) • Y) γ := by
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hZ : (t • X + (1 - t) • Y).PosSemidef := (hX.smul ht.1).add (hY.smul ht1)
  cases γ
  · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, intermittentKalmanStep_false,
      conjTranspose_eq_transpose_of_trivial]
    refine le_of_eq ?_
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [show t • (A * X * Aᵀ) + t • Q + ((1 - t) • (A * Y * Aᵀ) + (1 - t) • Q) =
        t • (A * X * Aᵀ) + (1 - t) • (A * Y * Aᵀ) + (t • Q + (1 - t) • Q) by abel,
      ← add_smul, add_sub_cancel, one_smul]
  · let F := A * (t • X + (1 - t) • Y) * Cᵀ * (C * (t • X + (1 - t) • Y) * Cᵀ + R)⁻¹
    have h1 := intermittentKalmanStep_true_le_gain A C Q hX hR F
    have h2 := intermittentKalmanStep_true_le_gain A C Q hY hR F
    have heq := intermittentKalmanStep_true_eq_opt_gain A C Q hZ hR
    simp only [conjTranspose_eq_transpose_of_trivial] at h1 h2 heq
    have hcomb : t • ((A - F * C) * X * (A - F * C)ᵀ + Q + F * R * Fᵀ) +
        (1 - t) • ((A - F * C) * Y * (A - F * C)ᵀ + Q + F * R * Fᵀ) =
        intermittentKalmanStep A C Q R (t • X + (1 - t) • Y) true := by
      rw [heq]; change _ = (A - F * C) * (t • X + (1 - t) • Y) * (A - F * C)ᵀ + Q + F * R * Fᵀ
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [le_iff, ← hcomb]
    simpa only [smul_sub, add_sub_add_comm] using ((le_iff.mp h1).smul ht.1).add
      ((le_iff.mp h2).smul ht1)

/-- **Single-step asymptotic superadditivity**: for `X, Y ≥ 0` and `R > 0`,
`intermittentKalmanStep A C Q R X γ + gBarStep A C Y γ ≤
  intermittentKalmanStep A C Q R (X + Y) γ`. -/
theorem gBarStep_add_intermittentKalmanStep_le [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q X Y : Matrix n n ℝ} {R : Matrix m m ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (hR : R.PosDef) (γ : Bool) :
    intermittentKalmanStep A C Q R X γ + gBarStep A C Y γ ≤
      intermittentKalmanStep A C Q R (X + Y) γ := by
  cases γ
  · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, gBarStep_false,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul]
    exact le_of_eq (by abel)
  · obtain ⟨c, hc, hcR⟩ := posDef_exists_pos_smul_one_le hR
    have ht0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hLHS_lim : Tendsto (fun t : ℝ ↦ (1 - t) • intermittentKalmanStep A C Q R X true +
        (t • Q + intermittentKalmanStep A C 0 ((t * c) • 1) Y true)) (𝓝[>] 0)
        (𝓝 (intermittentKalmanStep A C Q R X true + gBarStep A C Y true)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - t) • intermittentKalmanStep A C Q R X true)
          (𝓝[>] 0) (𝓝 (intermittentKalmanStep A C Q R X true)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul_const
          (intermittentKalmanStep A C Q R X true)
      have h2 : Tendsto (fun t : ℝ ↦ t • Q) (𝓝[>] 0) (𝓝 0) := by
        simpa using ht0.smul_const Q
      have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht0.mul_const c, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos ht hc⟩
      have h3 := (tendsto_intermittentKalmanStep_zero_smul_one A C hY true).comp hmul
      simpa using h1.add (h2.add h3)
    have hRHS_lim : Tendsto (fun t : ℝ ↦
        intermittentKalmanStep A C Q R ((1 - t) • X + Y) true) (𝓝[>] 0)
        (𝓝 (intermittentKalmanStep A C Q R (X + Y) true)) := by
      let Z : ℝ → Matrix n n ℝ := fun t ↦ (1 - t) • X + Y
      let S : ℝ → Matrix m m ℝ := fun t ↦ C * Z t * Cᵀ + R
      have hZ_cont : Continuous Z :=
        ((continuous_const.sub continuous_id).smul continuous_const).add continuous_const
      have hS_cont : Continuous S :=
        ((continuous_const.matrix_mul hZ_cont).matrix_mul continuous_const).add continuous_const
      have hS0_det : (S 0).det ≠ 0 := by
        have hpd : (S 0).PosDef := by
          dsimp only [S, Z]; rw [sub_zero, one_smul]
          exact hR.posSemidef_add (by simpa only [conjTranspose_eq_transpose_of_trivial] using
            (hX.add hY).mul_mul_conjTranspose_same C)
        exact hpd.det_pos.ne'
      have hinv_t : ContinuousAt (fun t : ℝ ↦ (S t)⁻¹) 0 :=
        (continuousAt_matrix_inv (S 0) (by
          have : ContinuousAt Inv.inv (S 0).det := continuousAt_inv₀ hS0_det
          simpa only [Ring.inverse_eq_inv'] using this)).comp hS_cont.continuousAt
      have hstep_at : ContinuousAt (fun t : ℝ ↦
          intermittentKalmanStep A C Q R (Z t) true) 0 := by
        have heq : (fun t : ℝ ↦ intermittentKalmanStep A C Q R (Z t) true) =
            fun t : ℝ ↦ A * Z t * Aᵀ + Q - A * Z t * Cᵀ * (S t)⁻¹ * C * Z t * Aᵀ := by
          ext t i j; simp [S]
        rw [heq]
        refine ContinuousAt.sub (Continuous.continuousAt ?_) ?_
        · exact ((continuous_const.matrix_mul hZ_cont).matrix_mul continuous_const).add
            continuous_const
        · refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
          simp only [Matrix.mul_apply]
          have hinv_elem : ∀ a b : m, ContinuousAt (fun t : ℝ ↦ (S t)⁻¹ a b) 0 := fun a b ↦ by
            have hc : Continuous fun M : Matrix m m ℝ ↦ M a b :=
              (continuous_apply b).comp (continuous_apply a)
            exact hc.continuousAt.comp hinv_t
          have hZ_elem : ∀ a b : n, ContinuousAt (fun t : ℝ ↦ Z t a b) 0 := fun a b ↦
            (hZ_cont.matrix_elem a b).continuousAt
          fun_prop
      have h0 : Z 0 = X + Y := by simp [Z]
      simpa only [h0] using hstep_at.tendsto.mono_left nhdsWithin_le_nhds
    refine posSemidef_of_tendsto_nhdsWithin_Ioi (hRHS_lim.sub hLHS_lim) ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hconc := intermittentKalmanStep_concave A C (Q := Q) (X := t⁻¹ • Y) (Y := X)
      (R := R) (hY.smul (inv_nonneg.mpr ht_pos.le)) hX hR ht_mem true
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_comm Y ((1 - t) • X)] at hconc
    have hscale : t • Q + intermittentKalmanStep A C 0 ((t * c) • 1) Y true ≤
        t • intermittentKalmanStep A C Q R (t⁻¹ • Y) true := by
      have hsm := intermittentKalmanStep_smul A C Q R (t⁻¹ • Y) ht_pos true
      rw [RCLike.ofReal_real_eq_id, id_eq, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul] at hsm
      rw [← hsm, show intermittentKalmanStep A C (t • Q) (t • R) Y true =
          t • Q + intermittentKalmanStep A C 0 (t • R) Y true by
        simp only [intermittentKalmanStep_true, add_zero]; abel]
      have htc_le : (t * c) • (1 : Matrix m m ℝ) ≤ t • R := by
        rw [le_iff, mul_smul, ← smul_sub]; exact (le_iff.mp hcR).smul ht_pos.le
      have hmono := intermittentKalmanStep_mono_measNoise A C 0 hY
        (PosDef.one.smul (mul_pos ht_pos hc)) htc_le true
      rw [le_iff] at hmono ⊢
      simpa only [add_sub_add_left_eq_sub] using hmono
    have htot : (1 - t) • intermittentKalmanStep A C Q R X true +
          (t • Q + intermittentKalmanStep A C 0 ((t * c) • 1) Y true) ≤
        (1 - t) • intermittentKalmanStep A C Q R X true +
          t • intermittentKalmanStep A C Q R (t⁻¹ • Y) true := by
      rw [le_iff] at hscale ⊢; simpa only [add_sub_add_left_eq_sub] using hscale
    rw [add_comm] at hconc
    exact htot.trans hconc

/-- **Trajectory-level asymptotic superadditivity**: for `P₀, Y₀, Q ≥ 0` and `R > 0`,
`intermittentRiccati A C Q P₀ R γ k + gBarRiccati A C Y₀ γ k ≤
  intermittentRiccati A C Q (P₀ + Y₀) R γ k`. -/
theorem intermittentRiccati_add_gBarRiccati_le [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q P₀ Y₀ : Matrix n n ℝ} {R : Matrix m m ℝ} (hP₀ : P₀.PosSemidef)
    (hY₀ : Y₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati A C Q P₀ R γ k + gBarRiccati A C Y₀ γ k ≤
      intermittentRiccati A C Q (P₀ + Y₀) R γ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [intermittentRiccati_succ, gBarRiccati_succ, intermittentRiccati_succ]
    have hPk := posSemidef_intermittentRiccati A C hP₀ hQ hR γ k
    have hYk := posSemidef_gBarRiccati A C hY₀ γ k
    exact (gBarStep_add_intermittentKalmanStep_le A C hPk hYk hR (γ k)).trans
      (intermittentKalmanStep_mono_left A C Q (hPk.add hYk) ih hR (γ k))

/-- **Expectation-level asymptotic superadditivity**: for `p ∈ [0, 1]`,
`expectedIntermittentRiccati A C Q P₀ R p k + expectedGBarRiccati A C Y₀ p k ≤
  expectedIntermittentRiccati A C Q (P₀ + Y₀) R p k`. -/
theorem expectedIntermittentRiccati_add_expectedGBarRiccati_le [DecidableEq m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q P₀ Y₀ : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP₀ : P₀.PosSemidef) (hY₀ : Y₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p k + expectedGBarRiccati A C Y₀ p k ≤
      expectedIntermittentRiccati A C Q (P₀ + Y₀) R p k := by
  rw [le_iff, expectedIntermittentRiccati_def, expectedGBarRiccati_def,
    expectedIntermittentRiccati_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← smul_add, ← smul_sub]
  exact (le_iff.mp (intermittentRiccati_add_gBarRiccati_le A C hP₀ hY₀ hQ hR _ k)).smul
    (bernoulliPrefixProb_nonneg hp σ)

omit [DecidableEq n] in
/-- Multi-step concavity of `intermittentRiccati` in the initial covariance. -/
theorem intermittentRiccati_concave [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q X Y : Matrix n n ℝ} {R : Matrix m m ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℕ → Bool) (k : ℕ) :
    t • intermittentRiccati A C Q X R γ k + (1 - t) • intermittentRiccati A C Q Y R γ k ≤
      intermittentRiccati A C Q (t • X + (1 - t) • Y) R γ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ, intermittentRiccati_succ]
    have hXk := posSemidef_intermittentRiccati A C hX hQ hR γ k
    have hYk := posSemidef_intermittentRiccati A C hY hQ hR γ k
    exact (intermittentKalmanStep_concave A C hXk hYk hR ht (γ k)).trans
      (intermittentKalmanStep_mono_left A C Q
        ((hXk.smul ht.1).add (hYk.smul (sub_nonneg.mpr ht.2))) ih hR (γ k))

omit [DecidableEq n] in
private lemma sum_smul_intermittentRiccati_le {ι : Type*} [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (X : ι → Matrix n n ℝ)
    (hX : ∀ i ∈ s, (X i).PosSemidef) (hsum : ∑ i ∈ s, w i = 1) (γ : ℕ → Bool) (k : ℕ) :
    ∑ i ∈ s, w i • intermittentRiccati A C Q (X i) R γ k ≤
      intermittentRiccati A C Q (∑ i ∈ s, w i • X i) R γ k := by
  classical
  induction s using Finset.induction generalizing w with
  | empty => simp at hsum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢; rw [Finset.sum_insert ha]
    have hwa0 : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws_nn : 0 ≤ ∑ i ∈ s, w i :=
      Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hwa1 : w a ≤ 1 := by linarith
    have haX : (X a).PosSemidef := hX a (Finset.mem_insert_self a s)
    by_cases hs0 : ∑ i ∈ s, w i = 0
    · have hw0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)).mp hs0
      rw [show w a = 1 by linarith, one_smul, one_smul,
        Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi],
        Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi], add_zero, add_zero]
    · let S : ℝ := ∑ i ∈ s, w i
      have hS_pos : 0 < S := lt_of_le_of_ne hws_nn (Ne.symm hs0)
      have hS_eq : S = 1 - w a := by dsimp [S]; linarith
      let w' : ι → ℝ := fun i ↦ w i / S
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦
        div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hS_pos.le
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        dsimp [w']; rw [← Finset.sum_div, div_self hS_pos.ne']
      have hrec := ih w' hw'_nn (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) hw'_sum
      have hrec_smul : ∑ i ∈ s, w i • intermittentRiccati A C Q (X i) R γ k ≤
          (1 - w a) • intermittentRiccati A C Q (∑ i ∈ s, w' i • X i) R γ k := by
        have hsm := (le_iff.mp hrec).smul hS_pos.le
        rw [smul_sub, Finset.smul_sum] at hsm
        have hmul : ∑ x ∈ s, S • (w' x • intermittentRiccati A C Q (X x) R γ k) =
            ∑ x ∈ s, w x • intermittentRiccati A C Q (X x) R γ k :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [w']; rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
        rwa [hmul, hS_eq, ← le_iff] at hsm
      have hY_psd : (∑ i ∈ s, w' i • X i).PosSemidef :=
        posSemidef_sum s fun i hi ↦ (hX i (Finset.mem_insert_of_mem hi)).smul (hw'_nn i hi)
      have hconc := intermittentRiccati_concave A C haX hY_psd hQ hR ⟨hwa0, hwa1⟩ γ k
      have hcomb_X : w a • X a + (1 - w a) • ∑ i ∈ s, w' i • X i =
          w a • X a + ∑ i ∈ s, w i • X i := by
        rw [← hS_eq, Finset.smul_sum]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [w']; rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
      rw [hcomb_X] at hconc
      have hadd : w a • intermittentRiccati A C Q (X a) R γ k +
          ∑ i ∈ s, w i • intermittentRiccati A C Q (X i) R γ k ≤
          w a • intermittentRiccati A C Q (X a) R γ k +
            (1 - w a) • intermittentRiccati A C Q (∑ i ∈ s, w' i • X i) R γ k := by
        rw [le_iff] at hrec_smul ⊢; simpa only [add_sub_add_left_eq_sub] using hrec_smul
      exact hadd.trans hconc

omit [DecidableEq n] in
/-- Jensen submultiplicativity for `expectedIntermittentRiccati`. -/
theorem expectedIntermittentRiccati_add_le_comp [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q P₀ : Matrix n n ℝ} {R : Matrix m m ℝ} (hP₀ : P₀.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k l : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + l) ≤
      expectedIntermittentRiccati A C Q (expectedIntermittentRiccati A C Q P₀ R p k) R p l := by
  classical
  let X : (Fin k → Bool) → Matrix n n ℝ := fun σ₁ ↦
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ₁ ⟨i, h⟩ else false) k
  rw [expectedIntermittentRiccati_add_eq_sum]
  have hswap : (∑ σ₁ : Fin k → Bool, bernoulliPrefixProb p σ₁ •
      expectedIntermittentRiccati A C Q (X σ₁) R p l) =
      ∑ σ₂ : Fin l → Bool, bernoulliPrefixProb p σ₂ •
        (∑ σ₁ : Fin k → Bool, bernoulliPrefixProb p σ₁ •
          intermittentRiccati A C Q (X σ₁) R
            (fun i ↦ if h : i < l then σ₂ ⟨i, h⟩ else false) l) := by
    simp only [expectedIntermittentRiccati_def, RCLike.ofReal_real_eq_id, id_eq, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun σ₁ _ ↦ smul_comm _ _ _
  rw [hswap, le_iff, expectedIntermittentRiccati_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ₂ _ ↦ ?_; rw [← smul_sub]
  refine PosSemidef.smul ?_ (bernoulliPrefixProb_nonneg hp σ₂)
  have hj := sum_smul_intermittentRiccati_le A C hQ hR Finset.univ (bernoulliPrefixProb p)
    (fun σ₁ _ ↦ bernoulliPrefixProb_nonneg hp σ₁) X
    (fun σ₁ _ ↦ posSemidef_intermittentRiccati A C hP₀ hQ hR _ k)
    (sum_bernoulliPrefixProb p k) (fun i ↦ if h : i < l then σ₂ ⟨i, h⟩ else false) l
  rw [show (∑ i : Fin k → Bool, bernoulliPrefixProb p i • X i) =
    expectedIntermittentRiccati A C Q P₀ R p k by simp [expectedIntermittentRiccati_def, X]] at hj
  exact le_iff.mp hj

omit [DecidableEq n] in
/-- Monotonicity of `expectedIntermittentRiccati` in the horizon `k` from zero prior. -/
theorem expectedIntermittentRiccati_zero_prior_mono_step [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {k l : ℕ} (hkl : k ≤ l) :
    expectedIntermittentRiccati A C Q 0 R p k ≤ expectedIntermittentRiccati A C Q 0 R p l := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [add_comm k d, expectedIntermittentRiccati_add_eq_sum]
  have h1 : expectedIntermittentRiccati A C Q 0 R p k =
      ∑ σ₁ : Fin d → Bool, bernoulliPrefixProb p σ₁ •
        expectedIntermittentRiccati A C Q 0 R p k := by
    rw [← Finset.sum_smul, sum_bernoulliPrefixProb, one_smul]
  rw [le_iff, h1, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ₁ _ ↦ ?_; rw [← smul_sub]
  have hXd := posSemidef_intermittentRiccati A C PosSemidef.zero hQ hR
    (fun i ↦ if h : i < d then σ₁ ⟨i, h⟩ else false) d
  exact (le_iff.mp (expectedIntermittentRiccati_mono A C PosSemidef.zero hXd.nonneg hQ le_rfl
    hR le_rfl hp k)).smul (bernoulliPrefixProb_nonneg hp σ₁)

omit [DecidableEq n] in
/-- A `K`-step post-fixed-point `M` (`expectedIntermittentRiccati A C Q M R p K ≤ M`) implies
uniform boundedness from zero prior covariance. -/
theorem isExpectedRiccatiBounded_zero_of_step_fixed_le [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q M : Matrix n n ℝ} {R : Matrix m m ℝ} (hM_psd : M.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {K : ℕ} (hK : 1 ≤ K) (hstep : expectedIntermittentRiccati A C Q M R p K ≤ M) :
    IsExpectedRiccatiBounded A C Q 0 R p := by
  have hmul : ∀ q : ℕ, expectedIntermittentRiccati A C Q 0 R p (q * K) ≤ M := fun q ↦ by
    induction q with
    | zero => simpa using hM_psd.nonneg
    | succ q ih =>
      rw [Nat.succ_mul]
      exact ((expectedIntermittentRiccati_add_le_comp A C PosSemidef.zero hQ hR hp (q * K) K).trans
        (expectedIntermittentRiccati_mono A C
          (posSemidef_expectedIntermittentRiccati A C PosSemidef.zero hQ hR hp (q * K))
          ih hQ le_rfl hR le_rfl hp K)).trans hstep
  refine ⟨M, hM_psd, fun k ↦ ?_⟩; rw [← le_iff]
  exact (expectedIntermittentRiccati_zero_prior_mono_step A C hQ hR hp
    (by nlinarith : k ≤ (k + 1) * K)).trans (hmul (k + 1))

private lemma exists_gain_mul_approx_gBarStep (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (γ : Bool) {η : ℝ} (hη : 0 < η) :
    ∃ L : Matrix n m ℝ, (if γ then A - L * C else A) * X * (if γ then A - L * C else A)ᵀ ≤
      gBarStep A C X γ + η • (1 : Matrix n n ℝ) := by
  classical
  cases γ
  · exact ⟨0, by simp only [Bool.false_eq_true, ↓reduceIte, gBarStep_false, le_iff,
      add_sub_cancel_left]; exact PosSemidef.one.smul hη.le⟩
  · have hlim := tendsto_intermittentKalmanStep_zero_smul_one A C hX true
    let η₀ : ℝ := η / (Fintype.card n + 1 : ℝ)
    have hη₀ : 0 < η₀ := div_pos hη (by positivity)
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : n,
        |(intermittentKalmanStep A C 0 (ε • 1) X true - gBarStep A C X true) i j| < η₀ := by
      have hcoord : ∀ i j : n, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |(intermittentKalmanStep A C 0 (ε • 1) X true - gBarStep A C X true) i j| < η₀ := by
        intro i j
        have hc : Continuous fun Z : Matrix n n ℝ ↦ Z i j :=
          (continuous_apply j).comp (continuous_apply i)
        exact (Metric.tendsto_nhds.mp (hc.continuousAt.tendsto.comp hlim)) η₀ hη₀
      rw [eventually_all]
      exact fun i ↦ eventually_all.mpr fun j ↦ hcoord i j
    obtain ⟨ε, hε_coord, hε_pos⟩ := (hmem.and self_mem_nhdsWithin).exists
    let L : Matrix n m ℝ := A * X * Cᵀ * (C * X * Cᵀ + ε • 1)⁻¹
    have hle_step : (A - L * C) * X * (A - L * C)ᵀ ≤
        intermittentKalmanStep A C 0 (ε • 1) X true := by
      have heq := intermittentKalmanStep_true_eq_opt_gain A C (0 : Matrix n n ℝ) hX
        (PosDef.one.smul hε_pos)
      simp only [conjTranspose_eq_transpose_of_trivial, add_zero] at heq
      rw [heq]
      change _ ≤ (A - L * C) * X * (A - L * C)ᵀ + L * (ε • (1 : Matrix m m ℝ)) * Lᵀ
      rw [le_iff, add_sub_cancel_left]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (PosDef.one.smul hε_pos).posSemidef.mul_mul_conjTranspose_same L
    have hE_symm : (gBarStep A C X true - intermittentKalmanStep A C 0 (ε • 1) X true).IsSymm := by
      have h1 := (posSemidef_gBarStep A C hX true).isHermitian.isSymm
      have h2 := (posSemidef_intermittentKalmanStep A C hX PosSemidef.zero
        (PosDef.one.smul hε_pos) true).isHermitian.isSymm
      rw [Matrix.IsSymm, transpose_sub, h1.eq, h2.eq]
    have hdiff_le : intermittentKalmanStep A C 0 (ε • 1) X true - gBarStep A C X true ≤
        η • (1 : Matrix n n ℝ) := by
      have hloew := isSymm_neg_card_mul_smul_one_le_of_abs_le hE_symm (η := η₀) fun i j ↦ by
        simpa [abs_sub_comm] using (hε_coord i j).le
      rw [le_iff] at hloew ⊢
      rw [show η • (1 : Matrix n n ℝ) -
          (intermittentKalmanStep A C 0 (ε • 1) X true - gBarStep A C X true) =
          ((gBarStep A C X true - intermittentKalmanStep A C 0 (ε • 1) X true) -
            (-((Fintype.card n : ℝ) * η₀)) • (1 : Matrix n n ℝ)) +
          (η - (Fintype.card n : ℝ) * η₀) • (1 : Matrix n n ℝ) by
        simp only [neg_smul, sub_neg_eq_add, sub_smul]; abel]
      refine hloew.add (PosSemidef.one.smul ?_)
      have hle_eta : (Fintype.card n : ℝ) * η₀ ≤ η := by
        dsimp only [η₀]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ Fintype.card n from Nat.cast_nonneg _]
      linarith
    have hfin : intermittentKalmanStep A C 0 (ε • 1) X true ≤
        gBarStep A C X true + η • (1 : Matrix n n ℝ) := by
      rw [le_iff] at hdiff_le ⊢
      rwa [show gBarStep A C X true + η • (1 : Matrix n n ℝ) -
          intermittentKalmanStep A C 0 (ε • 1) X true =
          η • (1 : Matrix n n ℝ) -
            (intermittentKalmanStep A C 0 (ε • 1) X true - gBarStep A C X true) by abel]
    exact ⟨L, hle_step.trans hfin⟩

/-- Linear affine upper approximation of `intermittentRiccati` along a fixed arrival pattern `γ`
within `η • 1` of `gBarRiccati A C 1 γ K`. -/
theorem exists_linear_upper_approx_gBarRiccati [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (K : ℕ) (γ : ℕ → Bool) {η : ℝ} (hη : 0 < η) :
    ∃ (Φ : Matrix n n ℝ) (c : ℝ), 0 ≤ c ∧
      (∀ P₀ : Matrix n n ℝ, P₀.PosSemidef →
        intermittentRiccati A C Q P₀ R γ K ≤ Φ * P₀ * Φᵀ + c • (1 : Matrix n n ℝ)) ∧
      Φ * 1 * Φᵀ ≤ gBarRiccati A C 1 γ K + η • (1 : Matrix n n ℝ) := by
  induction K generalizing η with
  | zero =>
    refine ⟨1, 0, le_rfl, fun _ _ ↦ by simp, ?_⟩
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one, gBarRiccati_zero, le_iff,
      add_sub_cancel_left]
    exact PosSemidef.one.smul hη.le
  | succ K ih =>
    let X := gBarRiccati A C 1 γ K
    have hX : X.PosSemidef := posSemidef_gBarRiccati A C PosSemidef.one γ K
    obtain ⟨L, hL⟩ := exists_gain_mul_approx_gBarStep A C hX (γ K) (half_pos hη)
    let AK : Matrix n n ℝ := if γ K then A - L * C else A
    let W₀ : Matrix n n ℝ := Q + L * R * Lᵀ
    have hW₀_psd : W₀.PosSemidef := by
      simpa only [W₀, conjTranspose_eq_transpose_of_trivial] using
        hQ.add (hR.posSemidef.mul_mul_conjTranspose_same L)
    have hAK_psd : (AK * (1 : Matrix n n ℝ) * AKᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        PosSemidef.one.mul_mul_conjTranspose_same AK
    let a : ℝ := (AK * (1 : Matrix n n ℝ) * AKᵀ).trace + 1
    have ha_pos : 0 < a := by
      have : 0 ≤ (AK * (1 : Matrix n n ℝ) * AKᵀ).trace := by simpa using hAK_psd.trace_nonneg
      linarith
    have hAK1_le : AK * (1 : Matrix n n ℝ) * AKᵀ ≤ a • (1 : Matrix n n ℝ) := by
      have h1 : AK * (1 : Matrix n n ℝ) * AKᵀ ≤
          (AK * (1 : Matrix n n ℝ) * AKᵀ).trace • (1 : Matrix n n ℝ) := by
        simpa using posSemidef_le_re_trace_smul_one hAK_psd
      exact h1.trans (le_iff.mpr (by
        rw [← sub_smul]; exact PosSemidef.one.smul (by dsimp [a]; linarith)))
    let η' : ℝ := η / (2 * a)
    obtain ⟨Φ, c, hc_nn, hrec, hΦ⟩ := ih (div_pos hη (by positivity) : 0 < η')
    refine ⟨AK * Φ, a * c + W₀.trace, by
      have : 0 ≤ W₀.trace := by simpa using hW₀_psd.trace_nonneg
      positivity, fun P₀ hP₀ ↦ ?_, ?_⟩
    · rw [intermittentRiccati_succ]
      have hstep : intermittentKalmanStep A C Q R (intermittentRiccati A C Q P₀ R γ K) (γ K) ≤
          AK * (intermittentRiccati A C Q P₀ R γ K) * AKᵀ + W₀ := by
        have hPk := posSemidef_intermittentRiccati A C hP₀ hQ hR γ K
        cases hγ : γ K
        · simp only [AK, hγ, Bool.false_eq_true, ↓reduceIte, intermittentKalmanStep_false,
            conjTranspose_eq_transpose_of_trivial, W₀]
          rw [le_iff, show A * _ * Aᵀ + (Q + L * R * Lᵀ) - (A * _ * Aᵀ + Q) = L * R * Lᵀ by abel]
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            hR.posSemidef.mul_mul_conjTranspose_same L
        · simp only [AK, hγ, ↓reduceIte, W₀]
          simpa only [conjTranspose_eq_transpose_of_trivial, add_assoc] using
            intermittentKalmanStep_true_le_gain A C Q hPk hR L
      have hmono : AK * (intermittentRiccati A C Q P₀ R γ K) * AKᵀ + W₀ ≤
          AK * (Φ * P₀ * Φᵀ + c • 1) * AKᵀ + W₀ := by
        rw [le_iff, add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (le_iff.mp (hrec P₀ hP₀)).mul_mul_conjTranspose_same AK
      have hnoise : AK * (Φ * P₀ * Φᵀ + c • (1 : Matrix n n ℝ)) * AKᵀ + W₀ ≤
          (AK * Φ) * P₀ * (AK * Φ)ᵀ + (a * c + W₀.trace) • (1 : Matrix n n ℝ) := by
        have hW₀_le : W₀ ≤ W₀.trace • (1 : Matrix n n ℝ) := by
          simpa using posSemidef_le_re_trace_smul_one hW₀_psd
        have hc_le : c • (AK * (1 : Matrix n n ℝ) * AKᵀ) ≤ (a * c) • (1 : Matrix n n ℝ) := by
          rw [mul_comm a c, mul_smul, le_iff, ← smul_sub]
          exact (le_iff.mp hAK1_le).smul hc_nn
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul,
          show AK * (Φ * P₀ * Φᵀ) * AKᵀ = (AK * Φ) * P₀ * (Φᵀ * AKᵀ) by
            simp only [Matrix.mul_assoc], add_assoc, add_smul]
        rw [le_iff] at hc_le hW₀_le ⊢
        rw [show ((AK * Φ) * P₀ * (Φᵀ * AKᵀ) + ((a * c) • 1 + W₀.trace • 1)) -
            ((AK * Φ) * P₀ * (Φᵀ * AKᵀ) + (c • (AK * 1 * AKᵀ) + W₀)) =
            ((a * c) • 1 - c • (AK * 1 * AKᵀ)) + (W₀.trace • 1 - W₀) by abel]
        exact hc_le.add hW₀_le
      exact (hstep.trans hmono).trans hnoise
    · rw [gBarRiccati_succ]
      have h1 : (AK * Φ) * 1 * (AK * Φ)ᵀ = AK * (Φ * 1 * Φᵀ) * AKᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      have h2 : AK * (Φ * 1 * Φᵀ) * AKᵀ ≤ AK * (X + η' • 1) * AKᵀ := by
        rw [le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (le_iff.mp hΦ).mul_mul_conjTranspose_same AK
      have h3 : AK * (X + η' • 1) * AKᵀ ≤ AK * X * AKᵀ + (η / 2) • (1 : Matrix n n ℝ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, le_iff,
          add_sub_add_left_eq_sub]
        have hsm := (le_iff.mp hAK1_le).smul (div_pos hη (by positivity) : 0 < η').le
        rwa [smul_sub, smul_smul, show η' * a = η / 2 by
          dsimp [η']; field_simp [ha_pos.ne']] at hsm
      have h4 : AK * X * AKᵀ + (η / 2) • (1 : Matrix n n ℝ) ≤
          gBarStep A C X (γ K) + η • (1 : Matrix n n ℝ) := by
        rw [le_iff, show gBarStep A C X (γ K) + η • (1 : Matrix n n ℝ) -
            (AK * X * AKᵀ + (η / 2) • 1) =
            (gBarStep A C X (γ K) + (η / 2) • 1 - AK * X * AKᵀ) +
              (η - (η / 2 + η / 2)) • 1 by simp only [sub_smul, add_smul]; abel,
          add_halves, sub_self, zero_smul, add_zero]
        exact le_iff.mp hL
      exact (h1.trans_le h2).trans (h3.trans h4)

end HomogeneousOperator

end Papers.arxiv_1005_2442
