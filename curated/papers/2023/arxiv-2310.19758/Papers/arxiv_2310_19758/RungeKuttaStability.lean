module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import Papers.arxiv_2310_19758.HankelDeterminant
public import Papers.arxiv_2310_19758.RungeKuttaOrder
public import Papers.arxiv_2310_19758.ShortTimeDecay
public import Papers.arxiv_2310_19758.StaircaseMatrix

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed

/-!
# Strong Stability of Explicit Runge--Kutta Methods and Instability for Order $p \in 4\mathbb{N}$

This module completes the formalization of Section 2 and the Appendix of Achleitner, Arnold,
and Jüngel (`arXiv:2310.19758`):
1. `prop_lasm_euclidean`, `HasHCIndexLeWrt`, `LASmWrt`, `IsStronglyStablePAdaptedWrtClass`,
   and `prop_lasm_p_adapted`: repaired forms of Proposition 3 (`\label{prop:LASm}`) showing that
   explicit Runge--Kutta schemes of order $p \ge 2m + 1$ are strongly stable with respect to
   $\mathcal{L}_{AS}^m$ in the Euclidean norm ($\mathbf{P} = \mathbf{I}$) and with respect to the
   $\mathbf{P}$-adapted class $\mathcal{L}_{AS,\mathbf{P}}^m$ in any Lyapunov $\mathbf{P}$-norm.
2. `rkErrorMatrix`, `rkErrorMatrix_isHermitian`, `lem_detM`, and `lem_detM_four`: asymptotic
   expansion $\det \mathbf{M}(\tau) = c \tau^{N^2} + \mathcal{O}(\tau^{N^2 + 1})$ with $c < 0$
   for the error matrix $\mathbf{M}(\tau) = \mathbf{I} - R(\tau \mathbf{L})^* R(\tau \mathbf{L})$
   on the $N \times N$ staircase matrix $\mathbf{L}$ with $N = 1 + p / 2$, $p \in 4\mathbb{N}$,
   including the explicit $p = 4$ witness $\det \mathbf{M}(\tau) = -\tau^9 / 216 +
   \mathcal{O}(\tau^{10})$ (`\label{lem:detM}`, equation (325)).
3. `th_p4N` (`\label{th:p4N}`): explicit Runge--Kutta schemes of order $p \in 4\mathbb{N}$ with
   $s = p$ stages are *not* strongly stable.

## Main declarations

* `prop_lasm_euclidean`
* `HasHCIndexLeWrt`, `hasHCIndexLeWrt_one_iff`, `LASmWrt`,
  `IsStronglyStablePAdaptedWrtClass`, `prop_lasm_p_adapted`
* `rkErrorMatrix`, `rkErrorMatrix_isHermitian`, `lem_detM`, `lem_detM_four`, `th_p4N`

## Source correspondence

* `RK-kreta_arXiv.tex`:
  - `\label{prop:LASm}` -> `prop_lasm_euclidean`, `HasHCIndexLeWrt`, `LASmWrt`,
    `IsStronglyStablePAdaptedWrtClass`, `prop_lasm_p_adapted`
  - `\label{defR}`, `\label{lem:detM}`, `\label{detM-order}` -> `rkErrorMatrix`,
    `rkErrorMatrix_isHermitian`, `lem_detM`, `lem_detM_four`
  - `\label{th:p4N}` -> `th_p4N`

## Formalization notes

* See `README.md#formalization-notes` §1 for the inner-product norm mismatch in Definition 2(b)
  and Proposition 3 (`\label{prop:LASm}`), resolved here by `prop_lasm_euclidean` and
  `prop_lasm_p_adapted` alongside the counterexample `prop_lasm_arbitrary_p_counterexample` in
  `Papers/arxiv-2310.19758/RungeKuttaOrder.lean`.
-/

public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder Matrix

/-! ### 1. Proposition 3 (`\label{prop:LASm}`): Euclidean and $\mathbf{P}$-Adapted Versions -/

section PropositionLASm

private lemma norm_toEuclideanCLM_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) :
    open scoped Matrix.Norms.Elementwise in
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u)‖ ≤
      (n : ℝ) * ‖A‖ * ‖WithLp.toLp 2 u‖ := by
  open scoped Matrix.Norms.Elementwise in
  rw [PiLp.norm_eq_of_L2]
  have hcoord : ∀ i : Fin n, ‖(A *ᵥ u) i‖ ^ 2 ≤ (n : ℝ) * ‖A‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
    intro i
    have hsum : ‖(A *ᵥ u) i‖ ≤ ∑ j : Fin n, ‖A i j‖ * ‖u j‖ := by
      simpa [Matrix.mulVec, dotProduct] using norm_sum_le (Finset.univ : Finset (Fin n))
        (fun j ↦ A i j * u j)
    have hcs :
        (∑ j : Fin n, ‖A i j‖ * ‖u j‖) ^ 2 ≤
          (∑ j : Fin n, ‖A i j‖ ^ 2) * ∑ j : Fin n, ‖u j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖u j‖)
    have hA_sq : ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ (n : ℝ) * ‖A‖ ^ 2 := by
      have hterm : ∀ j : Fin n, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
        have h1 : ‖A i j‖ ≤ ‖A‖ := Matrix.norm_apply_le_norm A
        nlinarith [norm_nonneg (A i j)]
      calc
        ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin n, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (n : ℝ) * ‖A‖ ^ 2 := by simp
    have hu_sq : ∑ j : Fin n, ‖u j‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    calc
      ‖(A *ᵥ u) i‖ ^ 2 ≤ (∑ j : Fin n, ‖A i j‖ * ‖u j‖) ^ 2 := by gcongr
      _ ≤ (∑ j : Fin n, ‖A i j‖ ^ 2) * ∑ j : Fin n, ‖u j‖ ^ 2 := hcs
      _ ≤ ((n : ℝ) * ‖A‖ ^ 2) * ‖WithLp.toLp 2 u‖ ^ 2 := by rw [hu_sq]; gcongr
      _ = (n : ℝ) * ‖A‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
  have htotal :
      ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u)) i‖ ^ 2 ≤
        ((n : ℝ) * ‖A‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
    calc
      ∑ i : Fin n, ‖(A *ᵥ u) i‖ ^ 2 ≤
          ∑ _i : Fin n, ((n : ℝ) * ‖A‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((n : ℝ) * ‖A‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
        simp; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, htotal⟩

private lemma l2Op_expTail_succ_mulVec_norm_le {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (q : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (u₀ : Fin n → ℂ) :
    let nl : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) L‖
    ‖WithLp.toLp 2 ((NormedSpace.expTail (q + 1) ((τ : ℂ) • L)) *ᵥ u₀)‖ ≤
      (nl ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp nl) *
        τ ^ (q + 1) * ‖WithLp.toLp 2 u₀‖ := by
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix (Fin n) (Fin n) ℂ := (τ : ℂ) • L
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hnl : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) L‖ = ‖L‖ := Matrix.l2_opNorm_toEuclideanCLM L
  have h1 := NormedSpace.norm_expTail_succ_le q A
  have hA_l2 : ‖A‖ ≤ ‖L‖ := by
    dsimp only [A]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg L) hτ.2
  have hA_q : ‖A‖ ^ (q + 1) = ‖L‖ ^ (q + 1) * τ ^ (q + 1) := by
    dsimp only [A]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1, mul_pow, mul_comm]
  have hexp_le : Real.exp ‖A‖ ≤ Real.exp ‖L‖ := Real.exp_le_exp.mpr hA_l2
  have hfac_pos : (0 : ℝ) < ((q + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_nonneg :
      0 ≤ ‖L‖ ^ (q + 1) * τ ^ (q + 1) / ((q + 1).factorial : ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg L) _) (pow_nonneg hτ.1 _)) hfac_pos.le
  have hdiv_le :
      Real.exp ‖A‖ * (‖A‖ ^ (q + 1) / ((q + 1).factorial : ℝ)) ≤
        (‖L‖ ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp ‖L‖) * τ ^ (q + 1) := by
    rw [hA_q]
    calc
      Real.exp ‖A‖ * (‖L‖ ^ (q + 1) * τ ^ (q + 1) / ((q + 1).factorial : ℝ)) ≤
          Real.exp ‖L‖ * (‖L‖ ^ (q + 1) * τ ^ (q + 1) / ((q + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_le hnum_nonneg
      _ = (‖L‖ ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp ‖L‖) * τ ^ (q + 1) := by ring
  have htail_l2 : ‖NormedSpace.expTail (q + 1) A‖ ≤
      (‖L‖ ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp ‖L‖) * τ ^ (q + 1) :=
    h1.trans hdiv_le
  have hclm := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.expTail (q + 1) A)) (WithLp.toLp 2 u₀)
  have hop_le :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.expTail (q + 1) A)‖ =
        ‖NormedSpace.expTail (q + 1) A‖ :=
    Matrix.l2_opNorm_toEuclideanCLM _
  dsimp only
  rw [hnl]
  calc
    ‖WithLp.toLp 2 ((NormedSpace.expTail (q + 1) A) *ᵥ u₀)‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.expTail (q + 1) A)
          (WithLp.toLp 2 u₀)‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.expTail (q + 1) A)‖ *
          ‖WithLp.toLp 2 u₀‖ := hclm
    _ = ‖NormedSpace.expTail (q + 1) A‖ * ‖WithLp.toLp 2 u₀‖ := by rw [hop_le]
    _ ≤ (‖L‖ ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp ‖L‖) *
          τ ^ (q + 1) * ‖WithLp.toLp 2 u₀‖ := by gcongr

private lemma norm_rkStepVec_sub_exp_mulVec_le {s p n : ℕ} {T : ComplexButcherTableau s}
    (hT : T.IsExplicit) (hord : T.HasOrder p) (m : ℕ) (hm : 2 * m + 1 ≤ p)
    (L : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C_RK : ℝ, 0 ≤ C_RK ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u₀ : Fin n → ℂ,
        ‖WithLp.toLp 2 (T.rkStepVec L τ u₀) -
            Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L)) (WithLp.toLp 2 u₀)‖ ≤
          C_RK * τ ^ (2 * m + 2) * ‖WithLp.toLp 2 u₀‖ := by
  open scoped Matrix.Norms.Elementwise in
  let q : ℕ := 2 * m + 1
  have hpoly_eq := ((T.hasOrder_iff_stabilityPoly_eq p).mp hord).2
  let c_hi : ℕ → ℂ := fun j ↦
    (j.factorial : ℂ) * ∑ i : Fin s, T.weights i * T.iterStageCoeffC i (j - 1)
  let B_lo : ℝ := ∑ j ∈ Finset.Ico (q + 1) (p + 1),
    ‖((1 : ℂ) / (j.factorial : ℂ))‖ * ‖L ^ j‖
  let B_hi : ℝ := ∑ j ∈ Finset.Icc (p + 1) s,
    ‖c_hi j * ((1 : ℂ) / (j.factorial : ℂ))‖ * ‖L ^ j‖
  let nl : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) L‖
  let B_tail : ℝ := nl ^ (q + 1) / ((q + 1).factorial : ℝ) * Real.exp nl
  have hB_tail_nn : 0 ≤ B_tail := by positivity
  refine ⟨(n : ℝ) * (B_lo + B_hi) + B_tail, by positivity, fun τ hτ u₀ ↦ ?_⟩
  let A : Matrix (Fin n) (Fin n) ℂ := (τ : ℂ) • L
  have hA_norm : ‖A‖ ≤ ‖L‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  have hstep_aeval :
      T.rkStepVec L τ u₀ - (NormedSpace.exp (τ • L)) *ᵥ u₀ =
        (Polynomial.aeval A T.stabilityPoly - NormedSpace.exp A) *ᵥ u₀ := by
    rw [T.rkStepVec_eq_aeval hT L τ u₀, Matrix.sub_mulVec]
    congr 2
  have hdiff_split :
      Polynomial.aeval A T.stabilityPoly - NormedSpace.exp A =
        (∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j) +
        (∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j) -
        NormedSpace.expTail (q + 1) A := by
    have htrunc_eq :
        Polynomial.aeval A
            (∑ j ∈ Finset.range (q + 1),
              Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j) =
          ∑ j ∈ Finset.range (q + 1), ((j.factorial : ℂ)⁻¹) • A ^ j := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, one_div]
    have hico_eq :
        Polynomial.aeval A
            (∑ j ∈ Finset.Ico (q + 1) (p + 1),
              Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j) =
          ∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hicc_eq :
        Polynomial.aeval A
            (∑ j ∈ Finset.Icc (p + 1) s,
              Polynomial.C (c_hi j) *
                (Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j)) =
          ∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [hpoly_eq, map_add, truncExpPoly_def,
      ← Finset.sum_range_add_sum_Ico _ (show q + 1 ≤ p + 1 by omega),
      map_add, htrunc_eq, hico_eq, hicc_eq, NormedSpace.expTail_eq_sub_sum ℂ (q + 1) A]
    abel
  have hpow_le : ∀ j : ℕ, q + 1 ≤ j → ‖A ^ j‖ ≤ ‖L ^ j‖ * τ ^ (2 * m + 2) := by
    intro j hj
    have hAj : A ^ j = ((τ : ℂ) ^ j) • L ^ j := by
      dsimp only [A]; rw [smul_pow]
    rw [hAj, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.1, mul_comm]
    have hτ_pow : τ ^ j ≤ τ ^ (2 * m + 2) :=
      pow_le_pow_of_le_one hτ.1 hτ.2 (by dsimp only [q] at hj; omega)
    exact mul_le_mul_of_nonneg_left hτ_pow (norm_nonneg _)
  have hlo_norm :
      ‖∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j‖ ≤
        B_lo * τ ^ (2 * m + 2) := by
    dsimp only [B_lo]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_ge : q + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [norm_smul]
    calc
      ‖(1 : ℂ) / (j.factorial : ℂ)‖ * ‖A ^ j‖ ≤
          ‖(1 : ℂ) / (j.factorial : ℂ)‖ * (‖L ^ j‖ * τ ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (hpow_le j hj_ge) (norm_nonneg _)
      _ = ‖(1 : ℂ) / (j.factorial : ℂ)‖ * ‖L ^ j‖ * τ ^ (2 * m + 2) := by ring
  have hhi_norm :
      ‖∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j‖ ≤
        B_hi * τ ^ (2 * m + 2) := by
    dsimp only [B_hi]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_ge : q + 1 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1; dsimp only [q]; omega
    rw [norm_smul]
    calc
      ‖c_hi j * ((1 : ℂ) / (j.factorial : ℂ))‖ * ‖A ^ j‖ ≤
          ‖c_hi j * ((1 : ℂ) / (j.factorial : ℂ))‖ * (‖L ^ j‖ * τ ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (hpow_le j hj_ge) (norm_nonneg _)
      _ = ‖c_hi j * ((1 : ℂ) / (j.factorial : ℂ))‖ * ‖L ^ j‖ * τ ^ (2 * m + 2) := by ring
  have htail_op_norm :
      ‖WithLp.toLp 2 ((NormedSpace.expTail (q + 1) A) *ᵥ u₀)‖ ≤
        B_tail * τ ^ (2 * m + 2) * ‖WithLp.toLp 2 u₀‖ := by
    have h0 := l2Op_expTail_succ_mulVec_norm_le L q hτ u₀
    have hq_exp : q + 1 = 2 * m + 2 := rfl
    simpa only [q, A, nl, B_tail, hq_exp] using h0
  have hpoly_norm :
      ‖(∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j) +
        (∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j)‖ ≤
        (B_lo + B_hi) * τ ^ (2 * m + 2) := by
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ B_lo * τ ^ (2 * m + 2) + B_hi * τ ^ (2 * m + 2) := add_le_add hlo_norm hhi_norm
      _ = (B_lo + B_hi) * τ ^ (2 * m + 2) := by ring
  have hvec_eq :
      WithLp.toLp 2 (T.rkStepVec L τ u₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L)) (WithLp.toLp 2 u₀) =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j) +
            (∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j))
            (WithLp.toLp 2 u₀) -
          WithLp.toLp 2 ((NormedSpace.expTail (q + 1) A) *ᵥ u₀) := by
    have hsub_mv :
        (Polynomial.aeval A T.stabilityPoly - NormedSpace.exp A) *ᵥ u₀ =
          ((∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j) +
            (∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j)) *ᵥ
            u₀ -
          (NormedSpace.expTail (q + 1) A) *ᵥ u₀ := by
      rw [hdiff_split, Matrix.sub_mulVec]
    have hdiff_pt :
        T.rkStepVec L τ u₀ - (NormedSpace.exp (τ • L)) *ᵥ u₀ =
          ((∑ j ∈ Finset.Ico (q + 1) (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j) +
            (∑ j ∈ Finset.Icc (p + 1) s, (c_hi j * ((1 : ℂ) / (j.factorial : ℂ))) • A ^ j)) *ᵥ
            u₀ -
          (NormedSpace.expTail (q + 1) A) *ᵥ u₀ :=
      hstep_aeval.trans hsub_mv
    change WithLp.toLp 2 (T.rkStepVec L τ u₀ - (NormedSpace.exp (τ • L)) *ᵥ u₀) =
      WithLp.toLp 2 (_ *ᵥ u₀ - (NormedSpace.expTail (q + 1) A) *ᵥ u₀)
    rw [hdiff_pt]
  rw [hvec_eq]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) _ (WithLp.toLp 2 u₀) -
        WithLp.toLp 2 ((NormedSpace.expTail (q + 1) A) *ᵥ u₀)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) _ (WithLp.toLp 2 u₀)‖ +
        ‖WithLp.toLp 2 ((NormedSpace.expTail (q + 1) A) *ᵥ u₀)‖ := norm_sub_le _ _
    _ ≤ (n : ℝ) * ‖_‖ * ‖WithLp.toLp 2 u₀‖ + B_tail * τ ^ (2 * m + 2) * ‖WithLp.toLp 2 u₀‖ :=
      add_le_add (norm_toEuclideanCLM_mulVec_le _ u₀) htail_op_norm
    _ ≤ (n : ℝ) * ((B_lo + B_hi) * τ ^ (2 * m + 2)) * ‖WithLp.toLp 2 u₀‖ +
          B_tail * τ ^ (2 * m + 2) * ‖WithLp.toLp 2 u₀‖ := by gcongr
    _ = ((n : ℝ) * (B_lo + B_hi) + B_tail) * τ ^ (2 * m + 2) * ‖WithLp.toLp 2 u₀‖ := by ring

/-- **Proposition 3 (Euclidean Norm)** (`\label{prop:LASm}`, `README.md#formalization-notes` §1):
Every explicit Runge--Kutta scheme of order $p \in \mathbb{N}$ ($s \ge p$) is strongly stable in
the Euclidean inner product ($\mathbf{P} = \mathbf{I}$) with respect to $\mathcal{L}_{AS}^m$
whenever $2m + 1 \le p$. -/
theorem prop_lasm_euclidean {s p m : ℕ} {T : ComplexButcherTableau s}
    (hT : T.IsExplicit) (hord : T.HasOrder p) (hm : 2 * m + 1 ≤ p) :
    IsStronglyStableEuclideanWrtClass T (LASm m) := by
  intro n L hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun _ _ u₀ ↦ ?_⟩
    simp [lyapunovNormSq_def]
  · obtain ⟨m₀, hm₀⟩ := (isAsymptoticallyStable_iff_exists_hasHCIndex hL.1).mp hL.2.1
    have hm₀_le : m₀ ≤ m := not_lt.mp fun hlt ↦ hm₀.2 m hlt hL.2.2
    obtain ⟨c, eps₀, C_ODE, hc, heps₀, hCODE, hb_ode⟩ := shortTimeBound_of_hasHCIndex hn hL.1 hm₀
    obtain ⟨C_RK, hCRK, hb_rk⟩ := norm_rkStepVec_sub_exp_mulVec_le hT hord m₀ (by omega) L
    let eps : ℝ := min 1 (min eps₀ (c / (C_ODE + C_RK + 1)))
    have heps : 0 < eps :=
      lt_min zero_lt_one (lt_min heps₀ (div_pos hc (by positivity)))
    refine ⟨eps, heps, fun τ hτ u₀ ↦ ?_⟩
    have hτ1 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, le_trans hτ.2.le (min_le_left _ _)⟩
    have hτ0 : τ ∈ Set.Ico (0 : ℝ) eps₀ :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hτ_small : τ ≤ c / (C_ODE + C_RK + 1) :=
      le_trans hτ.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hode_op := hb_ode τ hτ0
    have hode_norm :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L))‖ ≤
          1 - c * τ ^ (2 * m₀ + 1) + C_ODE * τ ^ (2 * m₀ + 2) := by
      have h1 := (abs_le.mp hode_op).2
      have hexp1 : (2 * (m₀ : ℝ) + 1) = ((2 * m₀ + 1 : ℕ) : ℝ) := by push_cast; ring
      have hexp2 : (((2 * m₀ + 1 : ℕ) : ℝ) + 1) = ((2 * m₀ + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp1, Real.rpow_natCast, hexp2, Real.rpow_natCast] at h1
      linarith
    have htri :
        ‖WithLp.toLp 2 (T.rkStepVec L τ u₀)‖ ≤
          (1 - c * τ ^ (2 * m₀ + 1) + (C_ODE + C_RK) * τ ^ (2 * m₀ + 2)) *
            ‖WithLp.toLp 2 u₀‖ := by
      have h1 := norm_add_le
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L)) (WithLp.toLp 2 u₀))
        (WithLp.toLp 2 (T.rkStepVec L τ u₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L)) (WithLp.toLp 2 u₀))
      rw [add_sub_cancel] at h1
      have h2 := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L))) (WithLp.toLp 2 u₀)
      have h3 := hb_rk τ hτ1 u₀
      calc
        ‖WithLp.toLp 2 (T.rkStepVec L τ u₀)‖ ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (τ • L))‖ * ‖WithLp.toLp 2 u₀‖ +
              C_RK * τ ^ (2 * m₀ + 2) * ‖WithLp.toLp 2 u₀‖ := by linarith
        _ ≤ (1 - c * τ ^ (2 * m₀ + 1) + C_ODE * τ ^ (2 * m₀ + 2)) * ‖WithLp.toLp 2 u₀‖ +
              C_RK * τ ^ (2 * m₀ + 2) * ‖WithLp.toLp 2 u₀‖ := by gcongr
        _ = (1 - c * τ ^ (2 * m₀ + 1) + (C_ODE + C_RK) * τ ^ (2 * m₀ + 2)) *
              ‖WithLp.toLp 2 u₀‖ := by ring
    have hcoeff_le :
        1 - c * τ ^ (2 * m₀ + 1) + (C_ODE + C_RK) * τ ^ (2 * m₀ + 2) ≤ 1 := by
      have hmul : (C_ODE + C_RK) * τ ≤ c := by
        have hpos : (0 : ℝ) < C_ODE + C_RK + 1 := by positivity
        have h1 : τ * (C_ODE + C_RK + 1) ≤ c := (le_div_iff₀ hpos).mp hτ_small
        nlinarith [hτ.1]
      have hpow :
          (C_ODE + C_RK) * τ ^ (2 * m₀ + 2) ≤ c * τ ^ (2 * m₀ + 1) := by
        calc
          (C_ODE + C_RK) * τ ^ (2 * m₀ + 2) =
              ((C_ODE + C_RK) * τ) * τ ^ (2 * m₀ + 1) := by rw [pow_succ]; ring
          _ ≤ c * τ ^ (2 * m₀ + 1) :=
              mul_le_mul_of_nonneg_right hmul (pow_nonneg hτ.1 _)
      linarith
    have hnorm_le : ‖WithLp.toLp 2 (T.rkStepVec L τ u₀)‖ ≤ ‖WithLp.toLp 2 u₀‖ := by
      calc
        ‖WithLp.toLp 2 (T.rkStepVec L τ u₀)‖ ≤
            (1 - c * τ ^ (2 * m₀ + 1) + (C_ODE + C_RK) * τ ^ (2 * m₀ + 2)) *
              ‖WithLp.toLp 2 u₀‖ := htri
        _ ≤ 1 * ‖WithLp.toLp 2 u₀‖ :=
            mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
        _ = ‖WithLp.toLp 2 u₀‖ := one_mul _
    simp only [lyapunovNormSq_def, Matrix.one_mulVec]
    rw [← norm_sq_toLp_eq_re_dotProduct, ← norm_sq_toLp_eq_re_dotProduct]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hnorm_le)

/-- $\mathbf{P}$-adapted hypocoercivity index bound $m_{HC,\mathbf{P}}(\mathbf{L}) \le m$:
there exists an invertible square root $\mathbf{S}$ with $\mathbf{S}^* \mathbf{S} = \mathbf{P}$
such that $\widetilde{\mathbf{L}} = \mathbf{S} \mathbf{L} \mathbf{S}^{-1}$ has
$m_{HC}(\widetilde{\mathbf{L}}) \le m$ (`README.md#formalization-notes` §1). -/
def HasHCIndexLeWrt {n : ℕ} (P L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) : Prop :=
  ∃ S : Matrix (Fin n) (Fin n) ℂ,
    IsUnit S ∧ Sᴴ * S = P ∧ HasHCIndexLe (S * L * S⁻¹) m

/-- For $\mathbf{P} = \mathbf{I}$, `HasHCIndexLeWrt 1 L m` is equivalent to `HasHCIndexLe L m`. -/
theorem hasHCIndexLeWrt_one_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    HasHCIndexLeWrt 1 L m ↔ HasHCIndexLe L m := by
  constructor
  · rintro ⟨S, hS, hS1, hm⟩
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hS_mul_H : S * Sᴴ = 1 := by
      calc
        S * Sᴴ = (S * Sᴴ) * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
        _ = (S * (Sᴴ * S)) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hS_det]
    have hS_inv : S⁻¹ = Sᴴ := by
      calc
        S⁻¹ = S⁻¹ * (S * Sᴴ) := by rw [hS_mul_H, Matrix.mul_one]
        _ = (S⁻¹ * S) * Sᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Sᴴ := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    have hL_tilde : S * L * S⁻¹ = S * L * Sᴴ := by rw [hS_inv]
    have hherm : Matrix.hermitianPart (S * L * Sᴴ) = S * Matrix.hermitianPart L * Sᴴ := by
      simp only [Matrix.hermitianPart_def, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    have hskew : skewPart (S * L * Sᴴ) = S * skewPart L * Sᴴ := by
      simp only [skewPart_def, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    have hpow_skew : ∀ k : ℕ,
        (skewPart (S * L * Sᴴ)) ^ k = S * (skewPart L) ^ k * Sᴴ := by
      intro k
      induction k with
      | zero => simp [hS_mul_H]
      | succ k ih =>
        rw [pow_succ, ih, hskew, pow_succ]
        calc
          (S * (skewPart L) ^ k * Sᴴ) * (S * skewPart L * Sᴴ) =
              S * (skewPart L) ^ k * (Sᴴ * S) * skewPart L * Sᴴ := by
            simp only [Matrix.mul_assoc]
          _ = S * ((skewPart L) ^ k * skewPart L) * Sᴴ := by
            rw [hS1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hop : hcOperator (S * L * Sᴴ) m = S * hcOperator L m * Sᴴ := by
      simp only [hcOperator_def, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.conjTranspose_pow, hpow_skew j, hherm]
      calc
        S * (skewPart L) ^ j * Sᴴ * (S * Matrix.hermitianPart L * Sᴴ) *
            (S * (skewPart L) ^ j * Sᴴ)ᴴ =
          S * (skewPart L) ^ j * (Sᴴ * S) * Matrix.hermitianPart L *
            (Sᴴ * S) * (skewPart L)ᴴ ^ j * Sᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_pow, Matrix.mul_assoc]
        _ = S * ((skewPart L) ^ j * Matrix.hermitianPart L *
              (skewPart L)ᴴ ^ j) * Sᴴ := by
          rw [hS1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hL_tilde, hasHCIndexLe_iff, hop] at hm
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hH_tilde := hm.1
      have h1 : Sᴴ * (-(S * hcOperator L m * Sᴴ))ᴴ * S =
          Sᴴ * (-(S * hcOperator L m * Sᴴ)) * S := by
        rw [hH_tilde.eq]
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul] at h1
      have h2 : (Sᴴ * S) * (hcOperator L m)ᴴ * (Sᴴ * S) =
          (Sᴴ * S) * hcOperator L m * (Sᴴ * S) := by
        simpa only [Matrix.mul_assoc] using neg_inj.mp h1
      rw [hS1, Matrix.one_mul, Matrix.mul_one] at h2
      simpa [Matrix.IsHermitian] using h2
    · let y : Fin n →₀ ℂ := Finsupp.equivFunOnFinite.symm (S *ᵥ ⇑x)
      have hy_fun : (⇑y : Fin n → ℂ) = S *ᵥ ⇑x := rfl
      have hy_ne : y ≠ 0 := by
        intro h0
        have h1 : (Sᴴ * S) *ᵥ ⇑x = 0 := by
          rw [← Matrix.mulVec_mulVec, ← hy_fun, h0, Finsupp.coe_zero, Matrix.mulVec_zero]
        rw [hS1, Matrix.one_mulVec] at h1
        exact hx (Finsupp.ext fun i ↦ congrFun h1 i)
      have hpos := hm.2 (x := y) hy_ne
      have hquad : ∀ (z : Fin n →₀ ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
          (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * M i j * zj) =
            star (⇑z) ⬝ᵥ (M *ᵥ ⇑z) := by
        intro z M
        unfold Finsupp.sum
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_subset (Finset.subset_univ _), Finset.mul_sum]
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
          · intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
        · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
      have heq :
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (-hcOperator L m) i j * xj) =
            (y.sum fun i yi ↦ y.sum fun j yj ↦
              star yi * (-(S * hcOperator L m * Sᴴ)) i j * yj) := by
        rw [hquad x, hquad y, hy_fun, Matrix.neg_mulVec, dotProduct_neg,
          Matrix.neg_mulVec, dotProduct_neg]
        congr 1
        calc
          star (⇑x) ⬝ᵥ (hcOperator L m *ᵥ ⇑x)
            = star ((Sᴴ * S) *ᵥ ⇑x) ⬝ᵥ (hcOperator L m *ᵥ ⇑x) := by rw [hS1, Matrix.one_mulVec]
          _ = star (Sᴴ *ᵥ (S *ᵥ ⇑x)) ⬝ᵥ (hcOperator L m *ᵥ ⇑x) := by rw [Matrix.mulVec_mulVec]
          _ = (star (S *ᵥ ⇑x) ᵥ* Sᴴᴴ) ⬝ᵥ (hcOperator L m *ᵥ ⇑x) := by rw [Matrix.star_mulVec]
          _ = (star (S *ᵥ ⇑x) ᵥ* S) ⬝ᵥ (hcOperator L m *ᵥ ⇑x) := by
              rw [Matrix.conjTranspose_conjTranspose]
          _ = star (S *ᵥ ⇑x) ⬝ᵥ (S *ᵥ (hcOperator L m *ᵥ ⇑x)) :=
              (Matrix.dotProduct_mulVec (star (S *ᵥ ⇑x)) S (hcOperator L m *ᵥ ⇑x)).symm
          _ = star (S *ᵥ ⇑x) ⬝ᵥ ((S * hcOperator L m) *ᵥ ⇑x) := by rw [Matrix.mulVec_mulVec]
          _ = star (S *ᵥ ⇑x) ⬝ᵥ ((S * hcOperator L m) *ᵥ ((Sᴴ * S) *ᵥ ⇑x)) := by
              rw [hS1, Matrix.one_mulVec]
          _ = star (S *ᵥ ⇑x) ⬝ᵥ (((S * hcOperator L m) * (Sᴴ * S)) *ᵥ ⇑x) := by
              rw [Matrix.mulVec_mulVec]
          _ = star (S *ᵥ ⇑x) ⬝ᵥ ((S * hcOperator L m * Sᴴ) *ᵥ (S *ᵥ ⇑x)) := by
              rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rwa [heq]
  · intro hm
    exact ⟨1, isUnit_one, by simp, by simpa using hm⟩

/-- The $\mathbf{P}$-adapted class $\mathcal{L}_{AS,\mathbf{P}}^m$ of asymptotically stable
matrices satisfying `\eqref{ineq:Lyapunov}` and $m_{HC,\mathbf{P}}(\mathbf{L}) \le m$. -/
def LASmWrt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {L | SatisfiesLyapunovWrt P L ∧ IsAsymptoticallyStable L ∧ HasHCIndexLeWrt P L m}

/-- Strong stability with respect to a $\mathbf{P}$-dependent matrix class
$\mathcal{L}_0(\mathbf{P})$, evaluating the step contractivity in the $\mathbf{P}$-norm. -/
def IsStronglyStablePAdaptedWrtClass {s : ℕ} (T : ComplexButcherTableau s)
    (Lclass : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ → Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (n : ℕ) (P L : Matrix (Fin n) (Fin n) ℂ), L ∈ Lclass n P →
    ∃ eps : ℝ, 0 < eps ∧
      ∀ τ ∈ Set.Ico (0 : ℝ) eps, ∀ u₀ : Fin n → ℂ,
        lyapunovNormSq P (T.rkStepVec L τ u₀) ≤ lyapunovNormSq P u₀

/-- **Proposition 3 ($\mathbf{P}$-Adapted Norm)** (`\label{prop:LASm}`,
`README.md#formalization-notes` §1):
For every $\mathbf{P} > 0$, every explicit Runge--Kutta scheme of order $p \in \mathbb{N}$
($s \ge p$) is strongly stable in the $\mathbf{P}$-norm with respect to
$\mathcal{L}_{AS,\mathbf{P}}^m$ whenever $2m + 1 \le p$. -/
theorem prop_lasm_p_adapted {s p m : ℕ} {T : ComplexButcherTableau s}
    (hT : T.IsExplicit) (hord : T.HasOrder p) (hm : 2 * m + 1 ≤ p) :
    IsStronglyStablePAdaptedWrtClass T (fun _ P ↦ LASmWrt P m) := by
  intro n P L ⟨⟨_, hLyap⟩, _, ⟨S, hS, hS_eq, hHC_tilde⟩⟩
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let L_tilde : Matrix (Fin n) (Fin n) ℂ := S * L * S⁻¹
  have hS_inv_conj : (S⁻¹)ᴴ * P = S := by
    rw [← hS_eq, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hS_det,
      Matrix.conjTranspose_one, Matrix.one_mul]
  have hP_inv : P * S⁻¹ = Sᴴ := by
    rw [← hS_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
  have hsd_tilde : IsSemiDissipative L_tilde := by
    have hconj : -(L_tildeᴴ + L_tilde) = (S⁻¹)ᴴ * (-(Lᴴ * P + P * L)) * S⁻¹ := by
      calc
        -(L_tildeᴴ + L_tilde) = -((S⁻¹)ᴴ * Lᴴ * Sᴴ + S * L * S⁻¹) := by
          dsimp only [L_tilde]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = -((S⁻¹)ᴴ * Lᴴ * (P * S⁻¹) + ((S⁻¹)ᴴ * P) * L * S⁻¹) := by
          rw [hP_inv, hS_inv_conj]
        _ = (S⁻¹)ᴴ * (-(Lᴴ * P + P * L)) * S⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
            neg_add, Matrix.mul_assoc]
    have hpsd : (-(L_tildeᴴ + L_tilde)).PosSemidef := by
      rw [hconj]
      exact hLyap.conjTranspose_mul_mul_same S⁻¹
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [Matrix.hermitianPart_def]
      ring
    · have hherm : (-Matrix.hermitianPart L_tilde) = (1 / 2 : ℂ) • (-(L_tildeᴴ + L_tilde)) := by
        ext i j; simp [Matrix.hermitianPart_def, add_comm]; ring
      have hfactor :
          (x.sum fun i xi ↦
            x.sum fun j xj ↦ star xi * (-Matrix.hermitianPart L_tilde) i j * xj) =
            (1 / 2 : ℂ) *
              (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (-(L_tildeᴴ + L_tilde)) i j * xj) := by
        rw [hherm]
        simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor]
      refine mul_nonneg ?_ (hpsd.2 x)
      rw [Complex.le_def]
      norm_num
  have has_tilde : IsAsymptoticallyStable L_tilde := by
    classical
    have hex : ∃ k : ℕ, HasHCIndexLe L_tilde k := ⟨m, hHC_tilde⟩
    exact (isAsymptoticallyStable_iff_exists_hasHCIndex hsd_tilde).mpr
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  obtain ⟨eps, heps, hstab⟩ :=
    prop_lasm_euclidean hT hord hm n L_tilde ⟨hsd_tilde, has_tilde, hHC_tilde⟩
  refine ⟨eps, heps, fun τ hτ u₀ ↦ ?_⟩
  have hnorm_P : ∀ v : Fin n → ℂ, lyapunovNormSq P v = lyapunovNormSq 1 (S *ᵥ v) := by
    intro v
    simp only [lyapunovNormSq_def, Matrix.one_mulVec, ← hS_eq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hstep_conj : S *ᵥ T.rkStepVec L τ u₀ = T.rkStepVec L_tilde τ (S *ᵥ u₀) := by
    rw [T.rkStepVec_eq_aeval hT L τ u₀, T.rkStepVec_eq_aeval hT L_tilde τ (S *ᵥ u₀),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have hpow : ∀ k : ℕ, ((τ : ℂ) • L_tilde) ^ k * S = S * ((τ : ℂ) • L) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          ((τ : ℂ) • L_tilde) ^ (k + 1) * S
            = (((τ : ℂ) • L_tilde) ^ k * ((τ : ℂ) • L_tilde)) * S := by rw [pow_succ]
          _ = ((τ : ℂ) • L_tilde) ^ k * (((τ : ℂ) • L_tilde) * S) := Matrix.mul_assoc _ _ _
          _ = ((τ : ℂ) • L_tilde) ^ k * (S * ((τ : ℂ) • L)) := by
              congr 1
              dsimp only [L_tilde]
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
                Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one]
          _ = (((τ : ℂ) • L_tilde) ^ k * S) * ((τ : ℂ) • L) := (Matrix.mul_assoc _ _ _).symm
          _ = (S * ((τ : ℂ) • L) ^ k) * ((τ : ℂ) • L) := by rw [ih]
          _ = S * (((τ : ℂ) • L) ^ k * ((τ : ℂ) • L)) := Matrix.mul_assoc _ _ _
          _ = S * ((τ : ℂ) • L) ^ (k + 1) := by rw [← pow_succ]
    have haeval :
        Polynomial.aeval ((τ : ℂ) • L_tilde) T.stabilityPoly * S =
          S * Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly := by
      simp only [ComplexButcherTableau.stabilityPoly_def, map_add, map_one, map_sum, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X, add_mul, mul_add, one_mul, mul_one,
        Matrix.sum_mul, Matrix.mul_sum, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hpow (l + 1)]
    exact haeval.symm
  rw [hnorm_P, hstep_conj, hnorm_P]
  exact hstab τ hτ (S *ᵥ u₀)

end PropositionLASm

/-! ### 2. Error Matrix $\mathbf{M}(\tau)$, Lemma 4 (`\label{lem:detM}`),
and Theorem 2 (`\label{th:p4N}`) -/

section CounterexampleOrder4N

open scoped Matrix.Norms.Elementwise

/-- Discrete stability error matrix $\mathbf{M}(\tau) := \mathbf{I} - R(\tau \mathbf{L})^*
R(\tau \mathbf{L})$ (`\label{lem:detM}`). -/
noncomputable def rkErrorMatrix {s n : ℕ} (T : ComplexButcherTableau s)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - (Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly)ᴴ *
    Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly

/-- `rkErrorMatrix T L τ` is always Hermitian. -/
theorem rkErrorMatrix_isHermitian {s n : ℕ} (T : ComplexButcherTableau s)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) :
    (rkErrorMatrix T L τ).IsHermitian := by
  simp [rkErrorMatrix, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

private noncomputable def detPerturbConst {N : ℕ} (C E : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Nat.factorial N : ℝ) * (N : ℝ) * ‖E‖ * (‖C‖ + ‖E‖ + 1) ^ N

private lemma det_sub_det_le {N : ℕ} (C E : Matrix (Fin N) (Fin N) ℂ) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(C + (τ : ℂ) • E).det - C.det‖ ≤ detPerturbConst C E * τ := by
  dsimp only [detPerturbConst]
  let M_norm : ℝ := ‖C‖ + ‖E‖ + 1
  have hM_pos : 0 < M_norm := by positivity
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have hperm : ∀ σ : Equiv.Perm (Fin N),
      ‖Equiv.Perm.sign σ • ∏ i : Fin N, (C + (τ : ℂ) • E) (σ i) i -
        Equiv.Perm.sign σ • ∏ i : Fin N, C (σ i) i‖ ≤
        (N : ℝ) * ‖E‖ * M_norm ^ N * τ := by
    intro σ
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    have hprod_diff : ∀ s : Finset (Fin N),
        ‖∏ i ∈ s, (C + (τ : ℂ) • E) (σ i) i - ∏ i ∈ s, C (σ i) i‖ ≤
          (s.card : ℝ) * ‖E‖ * M_norm ^ s.card * τ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        set x1 := (C + (τ : ℂ) • E) (σ a) a
        set x2 := C (σ a) a
        set y1 := ∏ i ∈ s', (C + (τ : ℂ) • E) (σ i) i
        set y2 := ∏ i ∈ s', C (σ i) i
        have hsplit : x1 * y1 - x2 * y2 = (x1 - x2) * y1 + x2 * (y1 - y2) := by ring
        have hx_diff : ‖x1 - x2‖ ≤ ‖E‖ * τ := by
          have hsub : x1 - x2 = (τ : ℂ) * E (σ a) a := by
            simp [x1, x2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1, mul_comm]
          exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_norm E) hτ.1
        have hx2_le : ‖x2‖ ≤ M_norm :=
          (Matrix.norm_apply_le_norm C).trans
            (by dsimp only [M_norm]; linarith [norm_nonneg E])
        have hy1_le : ‖y1‖ ≤ M_norm ^ s'.card := by
          suffices hprod : ∀ t : Finset (Fin N),
              ‖∏ i ∈ t, (C + (τ : ℂ) • E) (σ i) i‖ ≤ M_norm ^ t.card from hprod s'
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert b u hb ihu =>
            rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, norm_mul, pow_succ']
            have hmem : ‖(C + (τ : ℂ) • E) (σ b) b‖ ≤ M_norm := by
              have h1 : ‖(C + (τ : ℂ) • E) (σ b) b‖ ≤
                  ‖C (σ b) b‖ + ‖((τ : ℂ) • E) (σ b) b‖ := norm_add_le _ _
              have h2 : ‖((τ : ℂ) • E) (σ b) b‖ ≤ ‖E‖ := by
                rw [Matrix.smul_apply, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg hτ.1]
                calc
                  τ * ‖E (σ b) b‖ ≤ 1 * ‖E‖ :=
                    mul_le_mul hτ.2 (Matrix.norm_apply_le_norm E)
                      (norm_nonneg _) zero_le_one
                  _ = ‖E‖ := one_mul _
              have h3 : ‖C (σ b) b‖ ≤ ‖C‖ := Matrix.norm_apply_le_norm C
              dsimp only [M_norm]; linarith
            exact mul_le_mul hmem ihu (norm_nonneg _) hM_pos.le
        rw [hsplit]
        have hM_ge_one : 1 ≤ M_norm := by
          dsimp only [M_norm]; linarith [norm_nonneg C, norm_nonneg E]
        calc
          ‖(x1 - x2) * y1 + x2 * (y1 - y2)‖ ≤
              ‖x1 - x2‖ * ‖y1‖ + ‖x2‖ * ‖y1 - y2‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (‖E‖ * τ) * M_norm ^ s'.card +
                M_norm * ((s'.card : ℝ) * ‖E‖ * M_norm ^ s'.card * τ) := by
            have h1 : ‖x1 - x2‖ * ‖y1‖ ≤ (‖E‖ * τ) * M_norm ^ s'.card :=
              mul_le_mul hx_diff hy1_le (norm_nonneg _) (mul_nonneg (norm_nonneg _) hτ.1)
            have h2 :
                ‖x2‖ * ‖y1 - y2‖ ≤ M_norm * ((s'.card : ℝ) * ‖E‖ * M_norm ^ s'.card * τ) :=
              mul_le_mul hx2_le ih (norm_nonneg _) hM_pos.le
            exact add_le_add h1 h2
          _ ≤ (‖E‖ * τ) * (M_norm ^ s'.card * M_norm) +
                M_norm * ((s'.card : ℝ) * ‖E‖ * M_norm ^ s'.card * τ) := by
            gcongr
            · exact mul_nonneg (norm_nonneg _) hτ.1
            · exact le_mul_of_one_le_right (pow_nonneg hM_pos.le _) hM_ge_one
          _ = ((s'.card + 1 : ℕ) : ℝ) * ‖E‖ * M_norm ^ (s'.card + 1) * τ := by
            push_cast; rw [pow_succ]; ring
    simpa using hprod_diff Finset.univ
  calc
    ‖∑ σ : Equiv.Perm (Fin N), _‖ ≤ ∑ σ : Equiv.Perm (Fin N), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ((N : ℝ) * ‖E‖ * M_norm ^ N * τ) :=
      Finset.sum_le_sum fun σ _ ↦ hperm σ
    _ = (Nat.factorial N : ℝ) * (N : ℝ) * ‖E‖ * M_norm ^ N * τ := by
      simp [Fintype.card_perm]; ring

/-- **Lemma 4** (`\label{lem:detM}`, `\label{detM-order}`):
For $p \in 4\mathbb{N}$, an $s$-stage ($s = p$) Runge--Kutta scheme of order $p$, and the
$(p/2 + 1) \times (p/2 + 1)$ staircase matrix $\mathbf{L}$ (`\eqref{L}`), the error matrix
$\mathbf{M}(\tau) = \mathbf{I} - R(\tau \mathbf{L})^* R(\tau \mathbf{L})$ satisfies
$\det \mathbf{M}(\tau) = c \tau^{(p/2 + 1)^2} + \mathcal{O}(\tau^{(p/2 + 1)^2 + 1})$ as
$\tau \to 0^+$ with $c = \det \mathbf{C}_{p/2} < 0$. -/
theorem lem_detM {p : ℕ} (hp_pos : 0 < p) (hp4 : 4 ∣ p)
    {T : ComplexButcherTableau p} (hord : T.HasOrder p) :
    let m : ℕ := p / 2
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := staircaseMatrixC (m + 1)
    let c : ℝ := ((leadingMatrix m).det : ℝ)
    ∃ eps C : ℝ, c < 0 ∧ 0 < eps ∧ 0 ≤ C ∧
      (∀ τ ∈ Set.Ico (0 : ℝ) eps,
        ‖(rkErrorMatrix T L τ).det - (c : ℂ) * ((τ : ℂ) ^ ((m + 1) ^ 2))‖ ≤
          C * τ ^ ((m + 1) ^ 2 + 1)) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) eps, ((rkErrorMatrix T L τ).det).re < 0) := by
  intro m L c
  have hp_eq : p = 2 * m := by omega
  have hm_ge : 2 ≤ m := by omega
  have hm_even : Even m := by
    obtain ⟨k, hk⟩ := hp4
    exact ⟨k, by omega⟩
  have hc_neg : c < 0 := by
    dsimp only [c]
    exact_mod_cast det_leadingMatrix_neg (by omega : 1 ≤ m)
  have hpoly : T.stabilityPoly = truncExpPoly (2 * m) := by
    rw [← hp_eq]; exact T.stabilityPoly_eq_truncExpPoly_of_eq_stages hord
  let C_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (leadingMatrix m).map Rat.cast
  have hC_det : C_mat.det = (c : ℂ) := by
    dsimp only [C_mat, c]
    exact (RingHom.map_det (Rat.castHom ℂ) (leadingMatrix m)).symm
  let coeffMat : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun ℓ ↦
    -∑ k ∈ Finset.range (ℓ + 1) with k ≤ 2 * m ∧ ℓ - k ≤ 2 * m,
      ((1 : ℂ) / ((k.factorial : ℂ) * ((ℓ - k).factorial : ℂ))) • (Lᴴ ^ k * L ^ (ℓ - k))
  have hM_expand : ∀ τ : ℝ,
      rkErrorMatrix T L τ =
        ∑ ℓ ∈ Finset.Icc 1 (4 * m), ((τ : ℂ) ^ ℓ) • coeffMat ℓ := by
    intro τ
    have haeval :
        Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly =
          ∑ j ∈ Finset.range (2 * m + 1), (((τ : ℂ) ^ j) / (j.factorial : ℂ)) • L ^ j := by
      rw [hpoly, truncExpPoly_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        smul_pow, smul_smul]
      congr 1; ring
    have hadj :
        (Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly)ᴴ =
          ∑ k ∈ Finset.range (2 * m + 1), (((τ : ℂ) ^ k) / (k.factorial : ℂ)) • Lᴴ ^ k := by
      rw [haeval, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, star_div₀,
        Complex.star_def, ← Complex.ofReal_pow, Complex.conj_ofReal]
      simp
    dsimp only [rkErrorMatrix]
    rw [hadj, haeval, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_range_succ' _ (2 * m)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      Matrix.one_mul, Matrix.mul_one]
    have h1sub :
        ∀ a b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
          1 - (a + (b + 1)) = -(b + a) := fun a b ↦ by
      abel
    rw [h1sub, ← Finset.sum_add_distrib]
    have hdiag_split :
        (∑ j ∈ Finset.range (2 * m),
          (((τ : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)) • L ^ (j + 1)) +
        ∑ k ∈ Finset.range (2 * m),
          ((((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1) +
            ∑ j ∈ Finset.range (2 * m),
              ((((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1)) *
                ((((τ : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)) • L ^ (j + 1))) =
        ∑ ℓ ∈ Finset.Icc 1 (4 * m),
          ((τ : ℂ) ^ ℓ) •
            (∑ k ∈ Finset.range (ℓ + 1) with k ≤ 2 * m ∧ ℓ - k ≤ 2 * m,
              ((1 : ℂ) / ((k.factorial : ℂ) * ((ℓ - k).factorial : ℂ))) •
                (Lᴴ ^ k * L ^ (ℓ - k))) := by
      let f : ℕ × ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun p ↦
        (((τ : ℂ) ^ (p.1 + p.2)) / ((p.1.factorial : ℂ) * (p.2.factorial : ℂ))) •
          (Lᴴ ^ p.1 * L ^ p.2)
      have hprod_sum :
          (∑ k ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (2 * m + 1), f (k, j)) =
            f (0, 0) +
              ((∑ j ∈ Finset.range (2 * m),
                  (((τ : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)) • L ^ (j + 1)) +
                ∑ k ∈ Finset.range (2 * m),
                  ((((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1) +
                    ∑ j ∈ Finset.range (2 * m),
                      ((((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1)) *
                        ((((τ : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)) • L ^ (j + 1)))) := by
        rw [Finset.sum_range_succ' _ (2 * m), Finset.sum_range_succ' _ (2 * m)]
        have hinner : ∀ k ∈ Finset.range (2 * m),
            (∑ j ∈ Finset.range (2 * m + 1), f (k + 1, j)) =
              (((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1) +
                ∑ j ∈ Finset.range (2 * m),
                  ((((τ : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) • Lᴴ ^ (k + 1)) *
                    ((((τ : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)) • L ^ (j + 1)) := by
          intro k _
          rw [Finset.sum_range_succ' _ (2 * m), add_comm _ (f (k + 1, 0))]
          congr 1
          · dsimp only [f]; simp
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [f]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
            congr 1; field_simp
        rw [Finset.sum_congr rfl hinner, add_comm _ (f (0, 0)),
          add_comm _ (f (0, 0) + _), add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]; simp
      have hfiber :
          (∑ k ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (2 * m + 1), f (k, j)) =
            f (0, 0) +
              ∑ ℓ ∈ Finset.Icc 1 (4 * m),
                ((τ : ℂ) ^ ℓ) •
                  (∑ k ∈ Finset.range (ℓ + 1) with k ≤ 2 * m ∧ ℓ - k ≤ 2 * m,
                    ((1 : ℂ) / ((k.factorial : ℂ) * ((ℓ - k).factorial : ℂ))) •
                      (Lᴴ ^ k * L ^ (ℓ - k))) := by
        rw [← Finset.sum_product']
        have huniv :
            (Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)) =
              insert (0, 0)
                ((Finset.Icc 1 (4 * m)).biUnion fun ℓ ↦
                  (Finset.range (ℓ + 1)).filter (fun k ↦ k ≤ 2 * m ∧ ℓ - k ≤ 2 * m) |>.image
                    fun k ↦ (k, ℓ - k)) := by
          ext ⟨k, j⟩
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert, Prod.mk.injEq,
            Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨hk, hj⟩
            rcases Nat.eq_zero_or_pos (k + j) with h0 | hpos
            · left; exact ⟨by omega, by omega⟩
            · right; exact ⟨k + j, ⟨by omega, by omega⟩, k, ⟨by omega, by omega, by omega⟩,
                by omega, by omega⟩
          · rintro (⟨rfl, rfl⟩ | ⟨ℓ, ⟨_, _⟩, k', ⟨_, hk', hj'⟩, rfl, rfl⟩) <;> omega
        rw [huniv, Finset.sum_insert (by simp), Finset.sum_biUnion]
        · congr 1
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1), Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          dsimp only [f]
          rw [Nat.add_sub_of_le hle, smul_smul]
          congr 1; ring
        · intro ℓ₁ _ ℓ₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, h1'⟩
          rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, h2'⟩
          have hle1 : k₁ ≤ ℓ₁ :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
          have hle2 : k₂ ≤ ℓ₂ :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
          have ha1 := (Prod.mk.inj h1').1; have hb1 := (Prod.mk.inj h1').2
          have ha2 := (Prod.mk.inj h2').1; have hb2 := (Prod.mk.inj h2').2
          exact hne (by omega)
      exact add_left_cancel (hprod_sum.symm.trans hfiber)
    rw [Finset.sum_add_distrib]
    simp_rw [add_comm _ (((τ : ℂ) ^ (_ + 1) / ((_ + 1).factorial : ℂ)) • Lᴴ ^ (_ + 1))]
    rw [hdiag_split, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [coeffMat]
    rw [← smul_neg]
  have hcoeff_formula : ∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * m + 1) (i j : Fin (m + 1)),
      star (Pi.single i 1) ⬝ᵥ (coeffMat ℓ *ᵥ Pi.single j 1) =
        (-2 : ℂ) / (ℓ.factorial : ℂ) *
          (∑ k ∈ Finset.range ℓ, ((ℓ - 1).choose k : ℂ) *
            (star (Pi.single i 1) ⬝ᵥ
              ((Lᴴ ^ k * Matrix.hermitianPart L * L ^ (ℓ - 1 - k)) *ᵥ Pi.single j 1))) +
        if ℓ = 2 * m + 1 then
          ((1 : ℂ) / ((2 * m + 1).factorial : ℂ)) *
            (star (Pi.single i 1) ⬝ᵥ ((Lᴴ ^ (2 * m + 1) + L ^ (2 * m + 1)) *ᵥ Pi.single j 1))
        else 0 := by
    intro ℓ hℓ1 hℓ2 i j
    have hbin :
        (∑ k ∈ Finset.range (ℓ + 1),
          ((1 : ℂ) / ((k.factorial : ℂ) * ((ℓ - k).factorial : ℂ))) •
            (Lᴴ ^ k * L ^ (ℓ - k))) =
        ((2 : ℂ) / (ℓ.factorial : ℂ)) •
          ∑ k ∈ Finset.range ℓ, ((ℓ - 1).choose k : ℂ) •
            (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (ℓ - 1 - k)) := by
      have h1 :
          (∑ k ∈ Finset.range (ℓ + 1),
            ((1 : ℂ) / ((k.factorial : ℂ) * ((ℓ - k).factorial : ℂ))) •
              (Lᴴ ^ k * L ^ (ℓ - k))) =
          ((1 : ℂ) / (ℓ.factorial : ℂ)) •
            ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : ℂ) • (Lᴴ ^ k * L ^ (ℓ - k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [smul_smul]
        congr 1
        have hch := Nat.choose_mul_factorial_mul_factorial hkl
        have hch_c : (ℓ.choose k : ℂ) * (k.factorial : ℂ) * ((ℓ - k).factorial : ℂ) =
            (ℓ.factorial : ℂ) := by exact_mod_cast hch
        have hfac1 : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac3 : ((ℓ - k).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        rw [← hch_c]
        ring
      rw [h1, sum_choose_conjTranspose_pow_mul_pow L hℓ1, smul_smul]
      congr 1
      ring
    rcases lt_or_eq_of_le hℓ2 with hlt | rfl
    · have hfilt :
          ((Finset.range (ℓ + 1)).filter fun k ↦ k ≤ 2 * m ∧ ℓ - k ≤ 2 * m) =
            Finset.range (ℓ + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      dsimp only [coeffMat]
      rw [hfilt, hbin]
      split_ifs with h
      · omega
      · rw [add_zero, Matrix.neg_mulVec, dotProduct_neg,
          Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]
        have hneg_div : -((2 : ℂ) / (ℓ.factorial : ℂ)) = (-2 : ℂ) / (ℓ.factorial : ℂ) := by ring
        rw [← neg_mul, hneg_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    · have hfilt :
          ((Finset.range (2 * m + 2)).filter fun k ↦ k ≤ 2 * m ∧ 2 * m + 1 - k ≤ 2 * m) =
            Finset.Icc 1 (2 * m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      have hsplit2 :
          (∑ k ∈ Finset.range (2 * m + 2),
            ((1 : ℂ) / ((k.factorial : ℂ) * ((2 * m + 1 - k).factorial : ℂ))) •
              (Lᴴ ^ k * L ^ (2 * m + 1 - k))) =
          ((1 : ℂ) / ((2 * m + 1).factorial : ℂ)) • (L ^ (2 * m + 1) + Lᴴ ^ (2 * m + 1)) +
            ∑ k ∈ Finset.Icc 1 (2 * m),
              ((1 : ℂ) / ((k.factorial : ℂ) * ((2 * m + 1 - k).factorial : ℂ))) •
                (Lᴴ ^ k * L ^ (2 * m + 1 - k)) := by
        rw [Finset.sum_range_succ' _ (2 * m + 1), Finset.sum_range_succ _ (2 * m)]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one,
          Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
        have hico_eq :
            (∑ x ∈ Finset.range (2 * m),
              ((1 : ℂ) / (((x + 1).factorial : ℂ) * ((2 * m - x).factorial : ℂ))) •
                (Lᴴ ^ (x + 1) * L ^ (2 * m - x))) =
            ∑ k ∈ Finset.Icc 1 (2 * m),
              ((1 : ℂ) / ((k.factorial : ℂ) * ((2 * m + 1 - k).factorial : ℂ))) •
                (Lᴴ ^ k * L ^ (2 * m + 1 - k)) := by
          refine Finset.sum_bij (fun x _ ↦ x + 1)
            (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
            (fun _ _ _ _ h ↦ Nat.succ_injective h)
            (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hk; omega), by
              have := Finset.mem_Icc.mp hk; omega⟩)
            (fun x _ ↦ by simp)
        rw [hico_eq, add_assoc,
          add_comm (((1 : ℂ) / ((2 * m + 1).factorial : ℂ)) • Lᴴ ^ (2 * m + 1)), ← smul_add]
        abel
      have hinner_eq :
          coeffMat (2 * m + 1) =
            -((2 : ℂ) / ((2 * m + 1).factorial : ℂ)) •
              (∑ k ∈ Finset.range (2 * m + 1), ((2 * m).choose k : ℂ) •
                (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (2 * m - k))) +
            ((1 : ℂ) / ((2 * m + 1).factorial : ℂ)) • (Lᴴ ^ (2 * m + 1) + L ^ (2 * m + 1)) := by
        dsimp only [coeffMat]
        rw [hfilt]
        simp only [Nat.add_sub_cancel] at hbin
        have hsub :
            (∑ k ∈ Finset.Icc 1 (2 * m),
              ((1 : ℂ) / ((k.factorial : ℂ) * ((2 * m + 1 - k).factorial : ℂ))) •
                (Lᴴ ^ k * L ^ (2 * m + 1 - k))) =
            ((2 : ℂ) / ((2 * m + 1).factorial : ℂ)) •
              (∑ k ∈ Finset.range (2 * m + 1), ((2 * m).choose k : ℂ) •
                (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (2 * m - k))) -
            ((1 : ℂ) / ((2 * m + 1).factorial : ℂ)) • (L ^ (2 * m + 1) + Lᴴ ^ (2 * m + 1)) := by
          rw [← hbin, hsplit2, add_sub_cancel_left]
        rw [hsub, neg_sub, add_comm (L ^ (2 * m + 1)), sub_eq_neg_add, neg_smul]
      rw [hinner_eq]
      simp only [↓reduceIte, Matrix.add_mulVec, dotProduct_add]
      congr 1
      · rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul,
          Nat.add_sub_cancel]
        have hneg_div :
            -((2 : ℂ) / ((2 * m + 1).factorial : ℂ)) =
              (-2 : ℂ) / ((2 * m + 1).factorial : ℂ) := by ring
        rw [hneg_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add]
  have hvanish_lt : ∀ (i j : Fin (m + 1)) (ℓ : ℕ),
      1 ≤ ℓ → ℓ < 2 * m + 1 - (i.1 + j.1) →
        star (Pi.single i 1) ⬝ᵥ (coeffMat ℓ *ᵥ Pi.single j 1) = 0 := by
    intro i j ℓ hℓ1 hℓ_lt
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    rw [hcoeff_formula ℓ hℓ1 (by omega) i j]
    split_ifs with h
    · omega
    · rw [add_zero]
      suffices hs0 :
          ∑ k ∈ Finset.range ℓ, ((ℓ - 1).choose k : ℂ) *
            (star (Pi.single i 1) ⬝ᵥ
              ((Lᴴ ^ k * Matrix.hermitianPart L * L ^ (ℓ - 1 - k)) *ᵥ Pi.single j 1)) = 0 by
        rw [hs0, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < ℓ := Finset.mem_range.mp hk
      have hkr : k < m - i.1 ∨ ℓ - 1 - k < m - j.1 := by omega
      rw [staircaseMatrixC_hermitianPart_inner_eq_zero_of_lt m i j hkr, mul_zero]
  have hlead_eq : ∀ (i j : Fin (m + 1)),
      star (Pi.single i 1) ⬝ᵥ (coeffMat (2 * m + 1 - (i.1 + j.1)) *ᵥ Pi.single j 1) =
        C_mat i j := by
    intro i j
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    let ℓ₀ : ℕ := 2 * m + 1 - (i.1 + j.1)
    rw [hcoeff_formula ℓ₀ (by omega) (by omega) i j]
    have hsingle :
        ∑ k ∈ Finset.range ℓ₀, ((ℓ₀ - 1).choose k : ℂ) *
          (star (Pi.single i 1) ⬝ᵥ
            ((Lᴴ ^ k * Matrix.hermitianPart L * L ^ (ℓ₀ - 1 - k)) *ᵥ Pi.single j 1)) =
        ((ℓ₀ - 1).choose (m - i.1) : ℂ) * (-1 : ℂ) := by
      rw [Finset.sum_eq_single (m - i.1)]
      · have hsub : ℓ₀ - 1 - (m - i.1) = m - j.1 := by dsimp only [ℓ₀]; omega
        rw [hsub, staircaseMatrixC_hermitianPart_inner_eq m i j]
      · intro k hk hne
        have hk_lt : k < ℓ₀ := Finset.mem_range.mp hk
        have hkr : k < m - i.1 ∨ ℓ₀ - 1 - k < m - j.1 := by
          dsimp only [ℓ₀] at hk_lt ⊢; omega
        rw [staircaseMatrixC_hermitianPart_inner_eq_zero_of_lt m i j hkr, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by dsimp only [ℓ₀]; omega)) hnot
    rw [hsingle]
    have hbase :
        (-2 : ℂ) / (ℓ₀.factorial : ℂ) * (((ℓ₀ - 1).choose (m - i.1) : ℂ) * (-1 : ℂ)) =
          ((leadingBaseEntry m i j : ℚ) : ℂ) := by
      rw [leadingBaseEntry_eq_factorial]
      have hle : m - i.1 ≤ ℓ₀ - 1 := by dsimp only [ℓ₀]; omega
      have hsub : ℓ₀ - 1 - (m - i.1) = m - j.1 := by dsimp only [ℓ₀]; omega
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hch
      have hch_c :
          (((ℓ₀ - 1).choose (m - i.1) : ℂ) * ((m - i.1).factorial : ℂ) *
            ((m - j.1).factorial : ℂ)) = ((ℓ₀ - 1).factorial : ℂ) := by
        exact_mod_cast hch
      have hfac_pred : (ℓ₀.factorial : ℂ) = (ℓ₀ : ℂ) * ((ℓ₀ - 1).factorial : ℂ) := by
        have h1 : ℓ₀.factorial = ℓ₀ * (ℓ₀ - 1).factorial :=
          (Nat.mul_factorial_pred (by dsimp only [ℓ₀]; omega)).symm
        exact_mod_cast h1
      have hne1 : (ℓ₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [ℓ₀]; omega)
      have hne2 : ((ℓ₀ - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((m - i.1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne4 : ((m - j.1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [hfac_pred]
      dsimp only [ℓ₀] at hne1 hne2 hch_c ⊢
      field_simp
      rw [← hch_c]
    rw [hbase]
    by_cases hij0 : i = 0 ∧ j = 0
    · rcases hij0 with ⟨rfl, rfl⟩
      split_ifs with h
      · rw [staircaseMatrixC_pow_two_mul_add_one_zero_zero hm_even]
        simp only [C_mat, Matrix.map_apply, leadingMatrix_apply, true_and, ↓reduceIte,
          Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
        ring
      · exact absurd rfl h
    · split_ifs with h
      · have hij_ne : i.1 ≠ 0 ∨ j.1 ≠ 0 := by
          by_contra h0; push Not at h0
          exact hij0 ⟨Fin.ext h0.1, Fin.ext h0.2⟩
        dsimp only [ℓ₀] at h; omega
      · rw [add_zero]
        simp [C_mat, leadingMatrix_apply, hij0]
  let E_mat : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun τ ↦
    Matrix.of fun i j ↦
      ∑ ℓ ∈ Finset.Icc (2 * m + 2 - (i.1 + j.1)) (4 * m),
        ((τ : ℂ) ^ (ℓ - (2 * m + 2 - (i.1 + j.1)))) * (coeffMat ℓ i j)
  have hM_factor : ∀ (τ : ℝ) (i j : Fin (m + 1)),
      rkErrorMatrix T L τ i j =
        ((τ : ℂ) ^ (2 * m + 1 - (i.1 + j.1))) * (C_mat i j + (τ : ℂ) * E_mat τ i j) := by
    intro τ i j
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    let d : ℕ := 2 * m + 1 - (i.1 + j.1)
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hd2 : d + 1 ≤ 4 * m + 1 := by dsimp only [d]; omega
    have hsum_ij :
        rkErrorMatrix T L τ i j =
          ∑ ℓ ∈ Finset.Icc 1 (4 * m), ((τ : ℂ) ^ ℓ) * (coeffMat ℓ i j) := by
      rw [hM_expand τ]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff_ij : ∀ ℓ : ℕ,
        coeffMat ℓ i j = star (Pi.single i 1) ⬝ᵥ (coeffMat ℓ *ᵥ Pi.single j 1) := by
      intro ℓ
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hico4 : Finset.Ico 1 (4 * m + 1) = Finset.Icc 1 (4 * m) :=
      Finset.Ico_succ_right_eq_Icc 1 (4 * m)
    rw [hsum_ij, ← hico4,
      ← Finset.sum_Ico_consecutive _ hd1 (show d ≤ 4 * m + 1 by omega),
      ← Finset.sum_Ico_consecutive _ (show d ≤ d + 1 by omega) hd2,
      Finset.sum_Ico_succ_top (show d ≤ d by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
    have hzero_lo :
        ∑ ℓ ∈ Finset.Ico 1 d, ((τ : ℂ) ^ ℓ) * (coeffMat ℓ i j) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have h1 := (Finset.mem_Ico.mp hℓ).1
      have h2 := (Finset.mem_Ico.mp hℓ).2
      rw [hcoeff_ij ℓ, hvanish_lt i j ℓ h1 h2, mul_zero]
    rw [hzero_lo, zero_add, hcoeff_ij d, hlead_eq i j, mul_add]
    congr 1
    have hicod : Finset.Ico (d + 1) (4 * m + 1) = Finset.Icc (d + 1) (4 * m) :=
      Finset.Ico_succ_right_eq_Icc (d + 1) (4 * m)
    rw [hicod]
    have hd_succ : 2 * m + 2 - (i.1 + j.1) = d + 1 := by dsimp only [d]; omega
    simp only [E_mat, Matrix.of_apply, hd_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hge : d + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hexp : ℓ = d + (1 + (ℓ - (d + 1))) := by omega
    have hpow_eq : (τ : ℂ) ^ ℓ = (τ : ℂ) * ((τ : ℂ) ^ d * (τ : ℂ) ^ (ℓ - (d + 1))) := by
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hpow_eq, mul_assoc, mul_assoc]
    exact mul_left_comm _ _ _
  have hdet_factor : ∀ τ : ℝ,
      (rkErrorMatrix T L τ).det =
        ((τ : ℂ) ^ ((m + 1) ^ 2)) * (C_mat + (τ : ℂ) • E_mat τ).det := by
    intro τ
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hexp_sum :
        (∑ i : Fin (m + 1), (2 * m + 1 - ((σ i).1 + i.1))) = (m + 1) ^ 2 := by
      have hterm : ∀ i : Fin (m + 1),
          ((2 * m + 1 - ((σ i).1 + i.1) : ℕ) : ℤ) =
            (2 * (m : ℤ) + 1) - ((σ i).1 : ℤ) - (i.1 : ℤ) := by
        intro i
        have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
        have hσi : (σ i).1 ≤ m := Nat.lt_succ_iff.mp (σ i).2
        omega
      have hz :
          ((∑ i : Fin (m + 1), (2 * m + 1 - ((σ i).1 + i.1)) : ℕ) : ℤ) =
            (((m + 1) ^ 2 : ℕ) : ℤ) := by
        push_cast
        have hsum_z :
            (∑ i : Fin (m + 1), ((2 * m + 1 - ((σ i).1 + i.1) : ℕ) : ℤ)) =
              ∑ i : Fin (m + 1), ((2 * (m : ℤ) + 1) - ((σ i).1 : ℤ) - (i.1 : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
        rw [hsum_z, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hperm_sum :
            (∑ i : Fin (m + 1), ((σ i).1 : ℤ)) = ∑ i : Fin (m + 1), (i.1 : ℤ) :=
          Equiv.sum_comp σ (fun i : Fin (m + 1) ↦ (i.1 : ℤ))
        rw [hperm_sum]
        have hgauss : 2 * (∑ i : Fin (m + 1), (i.1 : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
          have hnat : 2 * (∑ i ∈ Finset.range (m + 1), i) = (m + 1) * m := by
            induction m with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ]
              linarith
          have hfin : (∑ i : Fin (m + 1), i.1) = ∑ i ∈ Finset.range (m + 1), i :=
            Fin.sum_univ_eq_sum_range (fun k ↦ k) (m + 1)
          have hnat' : 2 * (∑ i : Fin (m + 1), i.1) = m * (m + 1) := by
            rw [hfin, hnat]; ring
          exact_mod_cast hnat'
        set S_z : ℤ := ∑ i : Fin (m + 1), (i.1 : ℤ)
        simp only [Nat.cast_add, Nat.cast_one]
        ring_nf at hgauss ⊢
        linarith
      exact Nat.cast_injective hz
    have hprod :
        (∏ i : Fin (m + 1), rkErrorMatrix T L τ (σ i) i) =
          ((τ : ℂ) ^ ((m + 1) ^ 2)) *
            ∏ i : Fin (m + 1), (C_mat + (τ : ℂ) • E_mat τ) (σ i) i := by
      simp_rw [hM_factor τ]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hexp_sum]
      congr 1
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, hprod]
    ring
  let B_E : ℝ := ∑ ℓ ∈ Finset.Icc 1 (4 * m), ‖coeffMat ℓ‖
  have hE_unif : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖E_mat τ‖ ≤ B_E := by
    intro τ hτ
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    dsimp only [E_mat, B_E]
    rw [Matrix.of_apply]
    have hsub :
        Finset.Icc (2 * m + 2 - (i.1 + j.1)) (4 * m) ⊆ Finset.Icc 1 (4 * m) := by
      intro ℓ hℓ
      have h1 := (Finset.mem_Icc.mp hℓ).1
      have h2 := (Finset.mem_Icc.mp hℓ).2
      have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
      have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    calc
      ‖∑ ℓ ∈ Finset.Icc (2 * m + 2 - (i.1 + j.1)) (4 * m), _‖ ≤
          ∑ ℓ ∈ Finset.Icc (2 * m + 2 - (i.1 + j.1)) (4 * m),
            ‖((τ : ℂ) ^ _) * coeffMat ℓ i j‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ Finset.Icc (2 * m + 2 - (i.1 + j.1)) (4 * m), ‖coeffMat ℓ‖ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        have hentry : ‖coeffMat ℓ i j‖ ≤ ‖coeffMat ℓ‖ :=
          (Matrix.norm_le_iff (norm_nonneg (coeffMat ℓ))).mp le_rfl i j
        calc
          τ ^ _ * ‖coeffMat ℓ i j‖ ≤ 1 * ‖coeffMat ℓ‖ :=
            mul_le_mul (pow_le_one₀ hτ.1 hτ.2) hentry (norm_nonneg _) zero_le_one
          _ = ‖coeffMat ℓ‖ := one_mul _
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (4 * m), ‖coeffMat ℓ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)
  let M_norm : ℝ := ‖C_mat‖ + B_E + 1
  let C_det : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * B_E * M_norm ^ (m + 1)
  have hdet_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖(rkErrorMatrix T L τ).det - (c : ℂ) * ((τ : ℂ) ^ ((m + 1) ^ 2))‖ ≤
        C_det * τ ^ ((m + 1) ^ 2 + 1) := by
    intro τ hτ
    have hB_τ := det_sub_det_le C_mat (E_mat τ) τ hτ
    dsimp only [detPerturbConst] at hB_τ
    have hB_le :
        (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖E_mat τ‖ *
          (‖C_mat‖ + ‖E_mat τ‖ + 1) ^ (m + 1) ≤ C_det := by
      dsimp only [C_det, M_norm]
      have h1 := hE_unif τ hτ
      gcongr
    rw [hdet_factor τ, ← hC_det]
    have hfactor_sub :
        ((τ : ℂ) ^ ((m + 1) ^ 2)) * (C_mat + (τ : ℂ) • E_mat τ).det -
          C_mat.det * ((τ : ℂ) ^ ((m + 1) ^ 2)) =
        ((τ : ℂ) ^ ((m + 1) ^ 2)) * ((C_mat + (τ : ℂ) • E_mat τ).det - C_mat.det) := by ring
    rw [hfactor_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    calc
      τ ^ ((m + 1) ^ 2) * ‖(C_mat + (τ : ℂ) • E_mat τ).det - C_mat.det‖ ≤
          τ ^ ((m + 1) ^ 2) *
            ((Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖E_mat τ‖ *
              (‖C_mat‖ + ‖E_mat τ‖ + 1) ^ (m + 1) * τ) :=
        mul_le_mul_of_nonneg_left hB_τ (pow_nonneg hτ.1 _)
      _ ≤ τ ^ ((m + 1) ^ 2) * (C_det * τ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hB_le hτ.1) (pow_nonneg hτ.1 _)
      _ = C_det * τ ^ ((m + 1) ^ 2 + 1) := by rw [pow_succ]; ring
  let eps : ℝ := min 1 ((-c) / (C_det + 1))
  have heps : 0 < eps := lt_min zero_lt_one (div_pos (neg_pos.mpr hc_neg) (by positivity))
  refine ⟨eps, C_det, hc_neg, heps, by positivity, ?_, ?_⟩
  · intro τ hτ
    exact hdet_bound τ ⟨hτ.1, le_trans hτ.2.le (min_le_left _ _)⟩
  · intro τ hτ
    have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hτ.1.le, le_trans hτ.2.le (min_le_left _ _)⟩
    have hτ_small : τ < (-c) / (C_det + 1) :=
      lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have hb := hdet_bound τ hτ_icc
    have hre_le :
        ((rkErrorMatrix T L τ).det).re - c * τ ^ ((m + 1) ^ 2) ≤
          ‖(rkErrorMatrix T L τ).det - (c : ℂ) * ((τ : ℂ) ^ ((m + 1) ^ 2))‖ := by
      have h1 := Complex.re_le_norm
        ((rkErrorMatrix T L τ).det - (c : ℂ) * ((τ : ℂ) ^ ((m + 1) ^ 2)))
      simpa [← Complex.ofReal_pow] using h1
    have hmul_lt : C_det * τ < -c := by
      have h1 : τ * (C_det + 1) < -c := (lt_div_iff₀ (by positivity)).mp hτ_small
      nlinarith [hτ.1]
    have hpow_pos : 0 < τ ^ ((m + 1) ^ 2) := pow_pos hτ.1 _
    have hpow_lt : C_det * τ ^ ((m + 1) ^ 2 + 1) < (-c) * τ ^ ((m + 1) ^ 2) := by
      calc
        C_det * τ ^ ((m + 1) ^ 2 + 1) = (C_det * τ) * τ ^ ((m + 1) ^ 2) := by
          rw [pow_succ]; ring
        _ < (-c) * τ ^ ((m + 1) ^ 2) := mul_lt_mul_of_pos_right hmul_lt hpow_pos
    linarith [hre_le.trans hb, hpow_lt]

/-- Concrete $p = 4$ ($m = 2$, $N = 3$) leading determinant expansion (`RK-kreta_arXiv.tex:325`):
$\det \mathbf{M}(\tau) = -\frac{\tau^9}{216} + \mathcal{O}(\tau^{10})$ as $\tau \to 0^+$. -/
theorem lem_detM_four {T : ComplexButcherTableau 4} (hord : T.HasOrder 4) :
    let L : Matrix (Fin 3) (Fin 3) ℂ := staircaseMatrixC 3
    ∃ eps C : ℝ, 0 < eps ∧ 0 ≤ C ∧
      ∀ τ ∈ Set.Ico (0 : ℝ) eps,
        ‖(rkErrorMatrix T L τ).det - ((-1 / 216 : ℝ) : ℂ) * ((τ : ℂ) ^ 9)‖ ≤ C * τ ^ 10 := by
  have h := lem_detM (p := 4) (by norm_num) (by norm_num) hord
  dsimp only at h
  obtain ⟨eps, C, _, heps, hC, hb, _⟩ := h
  have hc2 : (((leadingMatrix 2).det : ℝ) : ℂ) = ((-1 / 216 : ℝ) : ℂ) := by
    rw [det_leadingMatrix_two]
    norm_num
  refine ⟨eps, C, heps, hC, fun τ hτ ↦ ?_⟩
  simpa [hc2] using hb τ hτ

/-- **Theorem 2** (`\label{th:p4N}`):
Explicit Runge--Kutta schemes of order $p \in 4\mathbb{N}$ with $s = p$ stages are *not* strongly
stable. -/
theorem th_p4N {p : ℕ} (hp_pos : 0 < p) (hp4 : 4 ∣ p)
    {T : ComplexButcherTableau p} (hT : T.IsExplicit) (hord : T.HasOrder p) :
    ¬ IsStronglyStable T := by
  intro hstab
  let m : ℕ := p / 2
  let N : ℕ := m + 1
  let L : Matrix (Fin N) (Fin N) ℂ := staircaseMatrixC N
  have hN_pos : 0 < N := Nat.succ_pos m
  have hL_as : IsAsymptoticallyStable L := staircaseMatrixC_isAsymptoticallyStable hN_pos
  have hL_sd : IsSemiDissipative L := staircaseMatrixC_isSemiDissipative N
  have hLyap : SatisfiesLyapunovWrt 1 L := by
    rw [satisfiesLyapunovWrt_iff]
    refine ⟨Matrix.PosDef.one, ?_⟩
    have h1 : -(Lᴴ * 1 + 1 * L) = (2 : ℂ) • (-Matrix.hermitianPart L) := by
      ext i j; simp [Matrix.hermitianPart_def, add_comm]; ring
    rw [h1]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp [Matrix.hermitianPart_def]; ring
    · have hx := hL_sd.2 x
      have hfactor :
          (x.sum fun i xi ↦
            x.sum fun j xj ↦ star xi * ((2 : ℂ) • -Matrix.hermitianPart L) i j * xj) =
            (2 : ℂ) * (x.sum fun i xi ↦
              x.sum fun j xj ↦ star xi * (-Matrix.hermitianPart L) i j * xj) := by
        simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor]
      exact mul_nonneg (by norm_num) hx
  obtain ⟨eps₁, heps₁, hstep_le⟩ :=
    hstab N L hL_sd.isLyapunovStable 1 hLyap
  obtain ⟨eps₂, _, _, heps₂, _, _, hdet_neg⟩ := lem_detM hp_pos hp4 hord
  let τ : ℝ := min eps₁ eps₂ / 2
  have hτ_pos : 0 < τ := half_pos (lt_min heps₁ heps₂)
  have hτ_ico : τ ∈ Set.Ico (0 : ℝ) eps₁ :=
    ⟨hτ_pos.le, lt_of_lt_of_le (half_lt_self (lt_min heps₁ heps₂)) (min_le_left _ _)⟩
  have hτ_ioo : τ ∈ Set.Ioo (0 : ℝ) eps₂ :=
    ⟨hτ_pos, lt_of_lt_of_le (half_lt_self (lt_min heps₁ heps₂)) (min_le_right _ _)⟩
  have hM_psd : (rkErrorMatrix T L τ).PosSemidef := by
    refine ⟨rkErrorMatrix_isHermitian T L τ, fun x ↦ ?_⟩
    let u₀ : Fin N → ℂ := fun i ↦ x i
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (rkErrorMatrix T L τ) i j * xj) =
        star u₀ ⬝ᵥ (rkErrorMatrix T L τ *ᵥ u₀) := by
      unfold Finsupp.sum
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, u₀]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_subset (Finset.subset_univ _), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · intro j _ hj
          simp [Finsupp.notMem_support_iff.mp hj]
      · intro i _ hi
        simp [Finsupp.notMem_support_iff.mp hi]
    change 0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (rkErrorMatrix T L τ) i j * xj)
    rw [hsum]
    have hstep := hstep_le τ hτ_ico u₀
    rw [T.rkStepVec_eq_aeval hT L τ u₀] at hstep
    let R_mat := Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly
    have heq :
        star u₀ ⬝ᵥ (rkErrorMatrix T L τ *ᵥ u₀) =
          star u₀ ⬝ᵥ u₀ - star (R_mat *ᵥ u₀) ⬝ᵥ (R_mat *ᵥ u₀) := by
      simp only [rkErrorMatrix, R_mat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      calc
        star u₀ ⬝ᵥ ((R_matᴴ * R_mat) *ᵥ u₀) =
            star u₀ ⬝ᵥ (R_matᴴ *ᵥ (R_mat *ᵥ u₀)) := by rw [Matrix.mulVec_mulVec]
        _ = (star u₀ ᵥ* R_matᴴ) ⬝ᵥ (R_mat *ᵥ u₀) := Matrix.dotProduct_mulVec _ _ _
        _ = star (R_mat *ᵥ u₀) ⬝ᵥ (R_mat *ᵥ u₀) := by rw [Matrix.star_mulVec]
    have hdiff :
        lyapunovNormSq 1 u₀ - lyapunovNormSq 1 (R_mat *ᵥ u₀) =
          (star u₀ ⬝ᵥ (rkErrorMatrix T L τ *ᵥ u₀)).re := by
      have hre := congrArg Complex.re heq
      simpa only [lyapunovNormSq_def, Complex.sub_re, Matrix.one_mulVec] using hre.symm
    have him : (star u₀ ⬝ᵥ (rkErrorMatrix T L τ *ᵥ u₀)).im = 0 := by
      have him_self : ∀ w : Fin N → ℂ, (star w ⬝ᵥ w).im = 0 := by
        intro w
        simp only [dotProduct, Complex.im_sum, Complex.mul_im, Pi.star_apply,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        refine Finset.sum_eq_zero fun i _ ↦ by ring
      rw [heq, Complex.sub_im, him_self u₀, him_self (R_mat *ᵥ u₀), sub_self]
    rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
    exact ⟨by dsimp only [u₀] at hstep hdiff; linarith,
      by dsimp only [u₀] at him; exact him.symm⟩
  set hH := hM_psd.1
  have hdet_nonneg : 0 ≤ ((rkErrorMatrix T L τ).det).re := by
    rw [hH.det_eq_prod_eigenvalues]
    have hprod_real :
        (∏ i : Fin N, (RCLike.ofReal (hH.eigenvalues i) : ℂ)).re =
          ∏ i : Fin N, hH.eigenvalues i := by
      simp [← Complex.ofReal_prod]
    rw [hprod_real]
    exact Finset.prod_nonneg fun i _ ↦ hM_psd.eigenvalues_nonneg i
  exact not_lt_of_ge hdet_nonneg (hdet_neg τ hτ_ioo)

end CounterexampleOrder4N

end Papers.arxiv_2310_19758
