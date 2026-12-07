module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcello Guarro and Ricardo G. Sanfelice,
   "An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization",
   arXiv:2210.10185 (v1), https://arxiv.org/abs/2210.10185. Original paper copyright (c) 2022
   Marcello Guarro and Ricardo G. Sanfelice, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Exponentials, Quadratic Lyapunov Bounds, and Jump LMI Certificates

Formalizes the `2 × 2` matrix exponential algebra, quadratic Lyapunov bounds, Rayleigh-quotient
extrema, jump LMI feasibility, spectral-radius conditions, decay-rate bounds, and algebraic `2 × 2`
LMI criteria for `arXiv:2210.10185v1` under standard Lean axioms.

## Main declarations

- **2×2 matrices and exponentials**: `mat2`, `isHermitian_mat2`, `posDef_mat2_iff`, `driftMat`,
  `gamma1`, `gamma2`, `jumpGainMat`, `hFun`, `rFun`, `driftMat_sq`, `exp_smul_driftMat`,
  `exp_smul_driftMat_add`, `jumpGainMat_mul_exp_smul_driftMat`.
- **Quadratic Lyapunov form and Rayleigh extrema**: `lyapMat`, `lyapQuad`, `lyapQuad_eq`,
  `lyapMat_isHermitian`, `lyapMat_posDef`, `rFun_mem_Icc`, `lyapMinEig`, `lyapMaxEig`,
  `lyapMinEig_pos`, `lyapMinEig_le_lyapMaxEig`, `lyapMinEig_mul_norm_sq_le_lyapQuad`,
  `lyapQuad_le_lyapMaxEig_mul_norm_sq`, `le_lyapMinEig_of_forall`, `lyapMaxEig_le_of_forall`,
  `alpha1Paper`, `alpha1Paper_counterexample`, `alpha2Paper`, `alpha2Paper_counterexample`.
- **Jump LMI and decay bounds**: `jumpLMI`, `IsJumpLyapunovMatrix`, `gammaPaper`,
  `neg_jumpLMI_isHermitian`, `abs_one_sub_mul_gamma2_lt_one_of_isJumpLyapunovMatrix`,
  `exists_posDef_isJumpLyapunovMatrix`, `sigmaMax`, `sigmaMax_pos`, `jumpLMI_quad_le`,
  `sigmaMax_le_lyapMaxEig`, `sigmaMax_lt_lyapMaxEig`, `one_sub_div_lyapMaxEig_mem_Ico`,
  `one_sub_div_lyapMaxEig_mem_Ioo`, `jumpLMI_sigma_paper_counterexample`,
  `isJumpLyapunovMatrix_mat2_iff`, `isJumpLyapunovMatrix_mat2`.

## Source correspondence (`HySendRec_ClockSync.tex`, Sections 5–6)

- , , : `driftMat`, `lyapMat`,
  `lyapQuad`, `lyapMinEig`, `lyapMaxEig`, `lyapMinEig_pos`, `le_lyapMinEig_of_forall`,
  `lyapMaxEig_le_of_forall`.
- , , : `lyapQuad_eq`,
  `alpha2Paper`, `gammaPaper`.
- , , , ,
  , : `gamma1`, `gamma2`, `jumpGainMat`, `jumpLMI`,
  `IsJumpLyapunovMatrix`, `alpha1Paper`, `sigmaMax`, `jumpLMI_quad_le`, `sigmaMax_lt_lyapMaxEig`.

## Formalization Notes

1. In  and Theorem `\ref{thm}`, `alpha1Paper` and `alpha2Paper` take
   extrema over `ν ∈ {0, 1}`, `σ ∈ {0, 1, 2, 3, 4, 5}` using `ν * h(ν)` rather than `[0, 6d]`
   (refuted by `alpha1Paper_counterexample` and `alpha2Paper_counterexample`; repaired by
   `lyapMinEig` and `lyapMaxEig`).
2. In  and , the upper bound for `σ` is written as
   `-λ_min(jumpLMI)` instead of `-λ_max(jumpLMI)` (refuted by `jumpLMI_sigma_paper_counterexample`;
   repaired by `sigmaMax`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10185

open scoped Matrix InnerProductSpace

/-! ### 1. 2×2 Matrices, Parameters, and Exponentials -/

section MatricesAndExponentials

/-- Construct a real `2 × 2` matrix from its four entries `a, b, c, d`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
theorem mat2_def (a b c d : ℝ) : mat2 a b c d =
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d :=
  rfl

@[simp, grind =] theorem mat2_zero_zero (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp, grind =] theorem mat2_zero_one (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp, grind =] theorem mat2_one_zero (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp, grind =] theorem mat2_one_one (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

@[simp] theorem mat2_transpose (a b c d : ℝ) : (mat2 a b c d)ᵀ = mat2 a c b d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem mat2_mul (a b c d e f g h : ℝ) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem mat2_add (a b c d e f g h : ℝ) :
    mat2 a b c d + mat2 e f g h = mat2 (a + e) (b + f) (c + g) (d + h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem mat2_sub (a b c d e f g h : ℝ) :
    mat2 a b c d - mat2 e f g h = mat2 (a - e) (b - f) (c - g) (d - h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem mat2_neg (a b c d : ℝ) : -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem mat2_smul (r a b c d : ℝ) :
    r • mat2 a b c d = mat2 (r * a) (r * b) (r * c) (r * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mat2_zero_eq : mat2 0 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma mat2_one_eq : mat2 1 0 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma eq_mat2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A real `2 × 2` matrix `mat2 a b b d` with equal off-diagonal entries is Hermitian. -/
theorem isHermitian_mat2 (a b d : ℝ) : (mat2 a b b d).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A real `2 × 2` symmetric matrix `mat2 a b b d` is positive definite if and only if `a > 0`
and `a * d - b ^ 2 > 0`. -/
theorem posDef_mat2_iff (a b d : ℝ) :
    (mat2 a b b d).PosDef ↔ 0 < a ∧ 0 < a * d - b ^ 2 := by
  rw [(isHermitian_mat2 a b d).posDef_iff_leadingPrincipalMinor_pos]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hdet⟩ p hp ↦ ?_⟩
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
      Matrix.leadingPrincipalSubmatrix_apply] at h1
    rw [Matrix.leadingPrincipalMinor_self, Matrix.det_fin_two] at h2
    simp only [Fin.castLE_zero, mat2_zero_zero, mat2_one_one, mat2_zero_one,
      mat2_one_zero] at h1 h2
    exact ⟨h1, by linarith⟩
  · interval_cases p
    · rw [Matrix.leadingPrincipalMinor_zero]; norm_num
    · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
        Matrix.leadingPrincipalSubmatrix_apply]; simpa using ha
    · rw [Matrix.leadingPrincipalMinor_self, Matrix.det_fin_two]
      simp only [mat2_zero_zero, mat2_one_one, mat2_zero_one, mat2_one_zero]; linarith

/-- Continuous-time error drift matrix `A_f = [[0, 1], [0, 0]]`. -/
def driftMat : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 0 0
theorem driftMat_def : driftMat = mat2 0 1 0 0 := rfl

/-- Jump-gain offset parameter `γ₁(c, d) = (3 * c + 4 * d) / 2`. -/
noncomputable def gamma1 (c d : ℝ) : ℝ := (3 * c + 4 * d) / 2
theorem gamma1_def (c d : ℝ) : gamma1 c d = (3 * c + 4 * d) / 2 := rfl

/-- Jump-gain skew parameter `γ₂(c, d) = 2 * (c + d)`. -/
def gamma2 (c d : ℝ) : ℝ := 2 * (c + d)
theorem gamma2_def (c d : ℝ) : gamma2 c d = 2 * (c + d) := rfl

/-- Error reset matrix `A_g = [[0, γ₁], [0, 1 - μ * γ₂]]` at protocol completion `p = 5`. -/
def jumpGainMat (γ₁ γ₂ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 γ₁ 0 (1 - μ * γ₂)
theorem jumpGainMat_def (γ₁ γ₂ μ : ℝ) : jumpGainMat γ₁ γ₂ μ = mat2 0 γ₁ 0 (1 - μ * γ₂) := rfl

/-- Timer-rescaling factor `h(q) = 1 + c⁻¹ * (1 - q) * (d - c)` in the Lyapunov exponent. -/
noncomputable def hFun (c d q : ℝ) : ℝ := 1 + c⁻¹ * (1 - q) * (d - c)
theorem hFun_def (c d q : ℝ) : hFun c d q = 1 + c⁻¹ * (1 - q) * (d - c) := rfl

/-- Effective remaining horizon `r(τ, p, q) = τ * h(q) + d * (5 - p)`. -/
noncomputable def rFun (c d τ p q : ℝ) : ℝ := τ * hFun c d q + d * (5 - p)
theorem rFun_def (c d τ p q : ℝ) : rFun c d τ p q = τ * hFun c d q + d * (5 - p) := rfl

/-- The drift matrix `driftMat` is nilpotent of index `2`. -/
theorem driftMat_sq : driftMat ^ 2 = 0 := by
  rw [sq, driftMat_def, mat2_mul]; simpa using mat2_zero_eq

private lemma smul_driftMat_pow_eq_zero (r : ℝ) : ∀ n ≥ 2, (r • driftMat) ^ n = 0 := by
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, smul_pow, smul_pow, driftMat_sq, smul_zero, mul_zero]

/-- Explicit closed form for the matrix exponential `exp (r • driftMat) = [[1, r], [0, 1]]`. -/
theorem exp_smul_driftMat (r : ℝ) : NormedSpace.exp (r • driftMat) = mat2 1 r 0 1 := by
  rw [NormedSpace.exp_eq_tsum_rat]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one, driftMat_def,
      mat2_smul, mul_zero, mul_one]
    rw [← mat2_one_eq, mat2_add]; simp
  · intro n hn
    have hge : n ≥ 2 := by rw [Finset.mem_range] at hn; omega
    rw [smul_driftMat_pow_eq_zero r n hge, smul_zero]

/-- Additivity of the one-parameter exponential group `exp ((r + s) • driftMat)`. -/
theorem exp_smul_driftMat_add (r s : ℝ) :
    NormedSpace.exp ((r + s) • driftMat) =
      NormedSpace.exp (r • driftMat) * NormedSpace.exp (s • driftMat) := by
  rw [exp_smul_driftMat, exp_smul_driftMat, exp_smul_driftMat, mat2_mul]; simp [add_comm]

/-- Right multiplication by `exp (T • driftMat)` fixes `jumpGainMat γ₁ γ₂ μ`. -/
theorem jumpGainMat_mul_exp_smul_driftMat (γ₁ γ₂ μ T : ℝ) :
    jumpGainMat γ₁ γ₂ μ * NormedSpace.exp (T • driftMat) = jumpGainMat γ₁ γ₂ μ := by
  rw [jumpGainMat_def, exp_smul_driftMat, mat2_mul]; simp

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma inner_toEuclideanLin_eq_dot (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two, mul_comm]

private lemma eigenvalues₀_one_mul_norm_sq_le_dot {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin 2)) :
    hA.eigenvalues₀ ⟨1, by decide⟩ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have h := hA.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
  have hidx : (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 2))) = ⟨1, by decide⟩ := by ext; simp
  rwa [hidx, inner_toEuclideanLin_eq_dot] at h

private lemma le_eigenvalues₀_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ v : EuclideanSpace ℝ (Fin 2), c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :
    c ≤ hA.eigenvalues₀ ⟨1, by decide⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2))
  set u : EuclideanSpace ℝ (Fin 2) := b ⟨1, by decide⟩
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨1, by decide⟩
  have heig : A.toEuclideanLin u = hA.eigenvalues₀ ⟨1, by decide⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨1, by decide⟩
  have h1 := hc u
  rw [← inner_toEuclideanLin_eq_dot, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu_norm] at h1
  linarith

end MatricesAndExponentials

/-! ### 2. Quadratic Lyapunov Form and Continuous Rayleigh Bounds -/

section QuadraticLyapunov

/-- Congruent Lyapunov matrix `exp (r • driftMat)ᵀ * P * exp (r • driftMat)`. -/
noncomputable def lyapMat (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (NormedSpace.exp (r • driftMat))ᵀ * P * NormedSpace.exp (r • driftMat)
theorem lyapMat_def (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    lyapMat P r = (NormedSpace.exp (r • driftMat))ᵀ * P * NormedSpace.exp (r • driftMat) := rfl

/-- Quadratic Lyapunov value `εᵀ * lyapMat P r * ε` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lyapQuad (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ε.ofLp ⬝ᵥ (lyapMat P r *ᵥ ε.ofLp)
theorem lyapQuad_def (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P r ε = ε.ofLp ⬝ᵥ (lyapMat P r *ᵥ ε.ofLp) := rfl

private lemma lyapQuad_eq_general (P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P r ε = P 0 0 * (ε 0 + ε 1 * r) ^ 2 +
      (P 0 1 + P 1 0) * ε 1 * (ε 0 + ε 1 * r) + P 1 1 * (ε 1) ^ 2 := by
  rw [lyapQuad_def, lyapMat_def, exp_smul_driftMat, mat2_transpose, eq_mat2 P, mat2_mul, mat2_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one,
    mat2_one_zero, mat2_one_one]
  change ε 0 * _ + ε 1 * _ = _; ring

/-- Explicit quadratic expansion of `lyapQuad` for any real symmetric matrix `P`. -/
theorem lyapQuad_eq {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (r : ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P r ε =
      P 0 0 * (ε 0 + ε 1 * r) ^ 2 + 2 * P 0 1 * ε 1 * (ε 0 + ε 1 * r) + P 1 1 * (ε 1) ^ 2 := by
  have hsym : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP 0) 1
  rw [lyapQuad_eq_general, hsym]; ring

/-- Congruence by `exp (r • driftMat)` preserves symmetry (`IsHermitian`). -/
theorem lyapMat_isHermitian {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (r : ℝ) :
    (lyapMat P r).IsHermitian := by
  rw [lyapMat_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPT : Pᵀ = P := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP.eq
  rw [hPT]

/-- Congruence by `exp (r • driftMat)` preserves positive definiteness (`PosDef`). -/
theorem lyapMat_posDef {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (r : ℝ) :
    (lyapMat P r).PosDef := by
  rw [lyapMat_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp _))

/-- Along the flow/jump state invariants, `rFun c d τ p q` always remains in `[0, 6 * d]`. -/
theorem rFun_mem_Icc {c d τ p q : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hp : p ∈ ({0, 1, 2, 3, 4, 5} : Set ℝ))
    (hq : (q = 0 ∧ τ ∈ Set.Icc 0 c) ∨ (q = 1 ∧ τ ∈ Set.Icc 0 d)) :
    rFun c d τ p q ∈ Set.Icc 0 (6 * d) := by
  have hp_range : 0 ≤ p ∧ p ≤ 5 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  have hd_pos : 0 < d := hc.trans_le hcd
  have htail_nn : 0 ≤ d * (5 - p) := mul_nonneg hd_pos.le (sub_nonneg.mpr hp_range.2)
  have htail_le : d * (5 - p) ≤ 5 * d := by nlinarith
  rw [rFun_def]
  rcases hq with ⟨rfl, hτ0, hτc⟩ | ⟨rfl, hτ0, hτd⟩
  · have hh : hFun c d 0 = d / c := by rw [hFun_def]; field_simp [hc.ne']; ring
    rw [hh]
    have hhead_nn : 0 ≤ τ * (d / c) := mul_nonneg hτ0 (div_nonneg hd_pos.le hc.le)
    have hhead_le : τ * (d / c) ≤ d :=
      (mul_le_mul_of_nonneg_right hτc (div_nonneg hd_pos.le hc.le)).trans_eq
        (by field_simp [hc.ne'])
    exact ⟨by linarith, by linarith⟩
  · have hh : hFun c d 1 = 1 := by rw [hFun_def]; ring
    rw [hh, mul_one]; exact ⟨by linarith, by linarith⟩

/-- Uniform lower Rayleigh extremum of `lyapQuad P r ε` over `r ∈ [0, Tmax]` and `‖ε‖ = 1`. -/
noncomputable def lyapMinEig (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ r ∈ Set.Icc 0 Tmax,
    ∃ ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v = lyapQuad P r ε}
theorem lyapMinEig_def (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) :
    lyapMinEig P Tmax = sInf {v : ℝ | ∃ r ∈ Set.Icc 0 Tmax,
      ∃ ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v = lyapQuad P r ε} := rfl

/-- Uniform upper Rayleigh extremum of `lyapQuad P r ε` over `r ∈ [0, Tmax]` and `‖ε‖ = 1`. -/
noncomputable def lyapMaxEig (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r ∈ Set.Icc 0 Tmax,
    ∃ ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v = lyapQuad P r ε}
theorem lyapMaxEig_def (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) :
    lyapMaxEig P Tmax = sSup {v : ℝ | ∃ r ∈ Set.Icc 0 Tmax,
      ∃ ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v = lyapQuad P r ε} := rfl

private lemma continuous_lyapQuad (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lyapQuad P z.1 z.2) := by
  have hfun : (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lyapQuad P z.1 z.2) =
      fun z ↦ P 0 0 * (z.2 0 + z.2 1 * z.1) ^ 2 +
        (P 0 1 + P 1 0) * z.2 1 * (z.2 0 + z.2 1 * z.1) + P 1 1 * (z.2 1) ^ 2 := by
    funext z; exact lyapQuad_eq_general P z.1 z.2
  rw [hfun]
  have h0 : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd
  have h1 : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 1 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd
  fun_prop

private def lyapRangeSet (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) : Set ℝ :=
  {v : ℝ | ∃ r ∈ Set.Icc 0 Tmax,
    ∃ ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v = lyapQuad P r ε}

private lemma isCompact_lyapRangeSet (P : Matrix (Fin 2) (Fin 2) ℝ) (Tmax : ℝ) :
    IsCompact (lyapRangeSet P Tmax) := by
  have himg : lyapRangeSet P Tmax =
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lyapQuad P z.1 z.2) ''
        (Set.Icc 0 Tmax ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext v; simp only [lyapRangeSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨r, hr, ε, hε, hv⟩ ↦ ⟨r, ε, ⟨hr, hε⟩, hv.symm⟩,
      fun ⟨r, ε, ⟨hr, hε⟩, hv⟩ ↦ ⟨r, hr, ε, hε, hv.symm⟩⟩
  rw [himg]; exact (isCompact_Icc.prod (isCompact_sphere _ _)).image (continuous_lyapQuad P)

private lemma nonempty_lyapRangeSet (P : Matrix (Fin 2) (Fin 2) ℝ) {Tmax : ℝ} (hT : 0 ≤ Tmax) :
    (lyapRangeSet P Tmax).Nonempty :=
  ⟨lyapQuad P 0 (EuclideanSpace.single 0 1), 0, ⟨le_rfl, hT⟩, EuclideanSpace.single 0 1,
    by simp, rfl⟩

/-- For a positive-definite `P` and `0 ≤ Tmax`, the lower Rayleigh bound `lyapMinEig P Tmax`
is strictly positive. -/
theorem lyapMinEig_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) {Tmax : ℝ}
    (hT : 0 ≤ Tmax) : 0 < lyapMinEig P Tmax := by
  obtain ⟨r, -, ε, hε, hmem⟩ :=
    (isCompact_lyapRangeSet P Tmax).sInf_mem (nonempty_lyapRangeSet P hT)
  change 0 < sInf (lyapRangeSet P Tmax); rw [hmem, lyapQuad_def]
  have hε0 : ε.ofLp ≠ 0 := fun hz ↦ by
    have hnorm : ‖ε‖ = 1 := by simpa [Metric.mem_sphere] using hε
    have hzero : ε = 0 := by ext i; exact congrFun hz i
    simp [hzero] at hnorm
  simpa using (lyapMat_posDef hP r).dotProduct_mulVec_pos hε0

/-- On any nonempty horizon `[0, Tmax]`, `lyapMinEig P Tmax ≤ lyapMaxEig P Tmax`. -/
theorem lyapMinEig_le_lyapMaxEig (P : Matrix (Fin 2) (Fin 2) ℝ) {Tmax : ℝ} (hT : 0 ≤ Tmax) :
    lyapMinEig P Tmax ≤ lyapMaxEig P Tmax := by
  have hK := isCompact_lyapRangeSet P Tmax
  exact le_csSup hK.bddAbove (hK.sInf_mem (nonempty_lyapRangeSet P hT))

private lemma lyapQuad_unit_mem_range (P : Matrix (Fin 2) (Fin 2) ℝ) {Tmax r : ℝ}
    (hr : r ∈ Set.Icc 0 Tmax) {ε : EuclideanSpace ℝ (Fin 2)} (hε : ε ≠ 0) :
    lyapQuad P r (‖ε‖⁻¹ • ε) ∈ lyapRangeSet P Tmax ∧
      lyapQuad P r ε = ‖ε‖ ^ 2 * lyapQuad P r (‖ε‖⁻¹ • ε) := by
  have hn : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  refine ⟨⟨r, hr, ‖ε‖⁻¹ • ε, by simp [norm_smul, hn.ne'], rfl⟩, ?_⟩
  have hsmul (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      lyapQuad P r (a • x) = a ^ 2 * lyapQuad P r x := by
    rw [lyapQuad_def, lyapQuad_def]
    change (a • x.ofLp) ⬝ᵥ (lyapMat P r *ᵥ (a • x.ofLp)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  conv_lhs => rw [show ε = ‖ε‖ • (‖ε‖⁻¹ • ε) by simp [smul_smul, hn.ne'], hsmul]

/-- Uniform lower Rayleigh bound `lyapMinEig P Tmax * ‖ε‖ ^ 2 ≤ lyapQuad P r ε` on `[0, Tmax]`. -/
theorem lyapMinEig_mul_norm_sq_le_lyapQuad (P : Matrix (Fin 2) (Fin 2) ℝ) {Tmax r : ℝ}
    (hr : r ∈ Set.Icc 0 Tmax) (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapMinEig P Tmax * ‖ε‖ ^ 2 ≤ lyapQuad P r ε := by
  by_cases hε : ε = 0
  · simp [hε, lyapQuad_def]
  · obtain ⟨hmem, hscale⟩ := lyapQuad_unit_mem_range P hr hε
    rw [hscale, mul_comm (lyapMinEig P Tmax)]
    exact mul_le_mul_of_nonneg_left
      (csInf_le (isCompact_lyapRangeSet P Tmax).bddBelow hmem) (sq_nonneg _)

/-- Uniform upper Rayleigh bound `lyapQuad P r ε ≤ lyapMaxEig P Tmax * ‖ε‖ ^ 2` on `[0, Tmax]`. -/
theorem lyapQuad_le_lyapMaxEig_mul_norm_sq (P : Matrix (Fin 2) (Fin 2) ℝ) {Tmax r : ℝ}
    (hr : r ∈ Set.Icc 0 Tmax) (ε : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad P r ε ≤ lyapMaxEig P Tmax * ‖ε‖ ^ 2 := by
  by_cases hε : ε = 0
  · simp [hε, lyapQuad_def]
  · obtain ⟨hmem, hscale⟩ := lyapQuad_unit_mem_range P hr hε
    rw [hscale, mul_comm (lyapMaxEig P Tmax)]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (isCompact_lyapRangeSet P Tmax).bddAbove hmem) (sq_nonneg _)

/-- Lower bound criterion `c₁ ≤ lyapMinEig P Tmax` from `c₁ * ‖ε‖ ^ 2 ≤ lyapQuad P r ε`. -/
theorem le_lyapMinEig_of_forall {P : Matrix (Fin 2) (Fin 2) ℝ} {Tmax c₁ : ℝ} (hT : 0 ≤ Tmax)
    (h : ∀ r ∈ Set.Icc 0 Tmax, ∀ ε : EuclideanSpace ℝ (Fin 2), c₁ * ‖ε‖ ^ 2 ≤ lyapQuad P r ε) :
    c₁ ≤ lyapMinEig P Tmax := by
  refine le_csInf (nonempty_lyapRangeSet P hT) ?_
  rintro _ ⟨r, hr, ε, hε, rfl⟩
  have hnorm : ‖ε‖ = 1 := by simpa [Metric.mem_sphere] using hε
  simpa [hnorm] using h r hr ε

/-- Upper bound criterion `lyapMaxEig P Tmax ≤ c₂` from `lyapQuad P r ε ≤ c₂ * ‖ε‖ ^ 2`. -/
theorem lyapMaxEig_le_of_forall {P : Matrix (Fin 2) (Fin 2) ℝ} {Tmax c₂ : ℝ} (hT : 0 ≤ Tmax)
    (h : ∀ r ∈ Set.Icc 0 Tmax, ∀ ε : EuclideanSpace ℝ (Fin 2), lyapQuad P r ε ≤ c₂ * ‖ε‖ ^ 2) :
    lyapMaxEig P Tmax ≤ c₂ := by
  refine csSup_le (nonempty_lyapRangeSet P hT) ?_
  rintro _ ⟨r, hr, ε, hε, rfl⟩
  have hnorm : ‖ε‖ = 1 := by simpa [Metric.mem_sphere] using hε
  simpa [hnorm] using h r hr ε

/-- Discrete-grid formula for `α₁`, taking the minimum over the finite grid `ν ∈ {0, 1}`,
`σ ∈ {0, 1, 2, 3, 4, 5}` of `λ_min(lyapMat P (ν * hFun c d ν + d * (5 - σ)))`. -/
noncomputable def alpha1Paper (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := by
  classical
  exact if hP : P.IsHermitian then
    (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ)).inf' ⟨(0, 0), by simp⟩
      fun p ↦
        (lyapMat_isHermitian hP (p.1 * hFun c d p.1 + d * (5 - p.2))).eigenvalues₀ ⟨1, by decide⟩
  else 0
theorem alpha1Paper_def (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    alpha1Paper c d P = by
      classical
      exact if hP : P.IsHermitian then
        (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ)).inf' ⟨(0, 0), by simp⟩
          fun p ↦ (lyapMat_isHermitian hP (p.1 * hFun c d p.1 + d * (5 - p.2))).eigenvalues₀
            ⟨1, by decide⟩
      else 0 := rfl

/-- Discrete-grid formula for `α₂`, taking the maximum over the finite grid `ν ∈ {0, 1}`,
`σ ∈ {0, 1, 2, 3, 4, 5}` of `λ_max(lyapMat P (ν * hFun c d ν + d * (5 - σ)))`. -/
noncomputable def alpha2Paper (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := by
  classical
  exact if hP : P.IsHermitian then
    (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ)).sup' ⟨(0, 0), by simp⟩
      fun p ↦ (lyapMat_isHermitian hP (p.1 * hFun c d p.1 + d * (5 - p.2))).eigenvalues₀ 0
  else 0
theorem alpha2Paper_def (c d : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    alpha2Paper c d P = by
      classical
      exact if hP : P.IsHermitian then
        (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ)).sup' ⟨(0, 0), by simp⟩
          fun p ↦ (lyapMat_isHermitian hP (p.1 * hFun c d p.1 + d * (5 - p.2))).eigenvalues₀ 0
      else 0 := rfl

private lemma grid_r_mem_Icc {p : ℝ × ℝ}
    (hp : p ∈ (({0, 1} : Finset ℝ) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset ℝ))) :
    0 ≤ p.1 * hFun 1 2 p.1 + 2 * (5 - p.2) ∧ p.1 * hFun 1 2 p.1 + 2 * (5 - p.2) ≤ 11 := by
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨hν, hσ⟩
  have hp1 : 0 ≤ p.1 * hFun 1 2 p.1 ∧ p.1 * hFun 1 2 p.1 ≤ 1 := by
    rcases hν with h | h <;> rw [h, hFun_def] <;> constructor <;> norm_num
  have hp2 : 0 ≤ 2 * (5 - p.2) ∧ 2 * (5 - p.2) ≤ 10 := by
    rcases hσ with h | h | h | h | h | h <;> rw [h] <;> constructor <;> norm_num
  exact ⟨by linarith [hp1.1, hp2.1], by linarith [hp1.2, hp2.2]⟩

private lemma lyapQuad_one (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    lyapQuad 1 r v = (v 0 + v 1 * r) ^ 2 + (v 1) ^ 2 := by
  rw [lyapQuad_eq Matrix.isHermitian_one]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]; ring

/-- Counterexample showing `alpha1Paper` overestimates `lyapQuad` for `c = 1, d = 2, P = 1`:
`1 / 125 ≤ alpha1Paper 1 2 1`, so at `r = rFun 1 2 2 0 1 = 12` and `ε = (-12, 1)` we have
`lyapQuad 1 12 ε = 1 < (1 / 125) * 145 ≤ alpha1Paper 1 2 1 * ‖ε‖ ^ 2`. -/
theorem alpha1Paper_counterexample :
    let ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-12, 1]
    rFun 1 2 2 0 1 = 12 ∧ lyapQuad 1 12 ε < alpha1Paper 1 2 1 * ‖ε‖ ^ 2 := by
  classical
  dsimp only; set ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-12, 1]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  have halpha : 1 / 125 ≤ alpha1Paper 1 2 1 := by
    rw [alpha1Paper_def]; simp only [h1, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    set r := p.1 * hFun 1 2 p.1 + 2 * (5 - p.2)
    have hr_sq : r ^ 2 ≤ 121 := by nlinarith [(grid_r_mem_Icc hp).1, (grid_r_mem_Icc hp).2]
    refine le_eigenvalues₀_one (lyapMat_isHermitian h1 r) fun v ↦ ?_
    rw [norm_sq_fin2, ← lyapQuad_def, lyapQuad_one]
    have hsos : (v 0 + v 1 * r) ^ 2 + (v 1) ^ 2 - (1 / 125) * ((v 0) ^ 2 + (v 1) ^ 2) =
        (124 / 125) * (v 0 + (125 / 124) * r * v 1) ^ 2 +
          ((15376 - 125 * r ^ 2) / 15500) * (v 1) ^ 2 := by ring
    nlinarith [sq_nonneg (v 0 + (125 / 124) * r * v 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (15376 - 125 * r ^ 2) / 15500) (sq_nonneg (v 1))]
  have hnorm : ‖ε‖ ^ 2 = 145 := by rw [norm_sq_fin2]; simp [ε]; norm_num
  have hquad : lyapQuad 1 12 ε = 1 := by rw [lyapQuad_one]; simp [ε]
  refine ⟨by rw [rFun_def, hFun_def]; norm_num, ?_⟩; rw [hnorm, hquad]; linarith

/-- Counterexample showing `alpha2Paper` underestimates `lyapQuad` for `c = 1, d = 2, P = 1`:
`alpha2Paper 1 2 1 ≤ 123 < 145 = lyapQuad 1 12 ε` at `r = rFun 1 2 2 0 1 = 12` and `ε = (0, 1)`. -/
theorem alpha2Paper_counterexample :
    let ε : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    rFun 1 2 2 0 1 = 12 ∧ alpha2Paper 1 2 1 * ‖ε‖ ^ 2 < lyapQuad 1 12 ε := by
  classical
  dsimp only; set ε : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  have halpha : alpha2Paper 1 2 1 ≤ 123 := by
    rw [alpha2Paper_def]; simp only [h1, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    set r := p.1 * hFun 1 2 p.1 + 2 * (5 - p.2)
    have htr_le : (lyapMat_isHermitian h1 r).eigenvalues₀ 0 ≤
        (lyapMat (1 : Matrix (Fin 2) (Fin 2) ℝ) r).trace := by
      simpa using (lyapMat_posDef Matrix.PosDef.one r).posSemidef.eigenvalues₀_zero_le_trace
    have htr_eq : (lyapMat (1 : Matrix (Fin 2) (Fin 2) ℝ) r).trace = 2 + r ^ 2 := by
      rw [lyapMat_def, exp_smul_driftMat, mat2_transpose, Matrix.mul_one, mat2_mul]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, mat2_zero_zero, mat2_one_one]; ring
    have hr_sq : r ^ 2 ≤ 121 := by nlinarith [(grid_r_mem_Icc hp).1, (grid_r_mem_Icc hp).2]
    linarith
  have hnorm : ‖ε‖ = 1 := by simp [ε]
  have hquad : lyapQuad 1 12 ε = 145 := by rw [lyapQuad_one]; simp [ε]; norm_num
  refine ⟨by rw [rFun_def, hFun_def]; norm_num, ?_⟩; rw [hnorm, one_pow, mul_one, hquad]; linarith

end QuadraticLyapunov

/-! ### 3. Jump LMI, Spectral Radius, Feasibility, and Decay Bounds -/

section JumpLMI

/-- Jump LMI matrix `A_gᵀ * lyapMat P T * A_g - P` for horizon `T`. -/
noncomputable def jumpLMI (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jumpGainMat (gamma1 c d) (gamma2 c d) μ)ᵀ * lyapMat P T *
    jumpGainMat (gamma1 c d) (gamma2 c d) μ - P
theorem jumpLMI_def (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    jumpLMI c d μ T P = (jumpGainMat (gamma1 c d) (gamma2 c d) μ)ᵀ * lyapMat P T *
      jumpGainMat (gamma1 c d) (gamma2 c d) μ - P := rfl

/-- Predicate expressing `P ≻ 0` and `-jumpLMI c d μ T P ≻ 0`. -/
def IsJumpLyapunovMatrix (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  P.PosDef ∧ (-jumpLMI c d μ T P).PosDef
theorem isJumpLyapunovMatrix_def (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    IsJumpLyapunovMatrix c d μ T P ↔ P.PosDef ∧ (-jumpLMI c d μ T P).PosDef := Iff.rfl
@[simp, grind =] theorem isJumpLyapunovMatrix_iff (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    IsJumpLyapunovMatrix c d μ T P ↔ P.PosDef ∧ (-jumpLMI c d μ T P).PosDef := Iff.rfl

/-- Flow-growth rate parameter `γ(P, c, d, ε)` bounding the continuous-time Lyapunov derivative. -/
noncomputable def gammaPaper (P : Matrix (Fin 2) (Fin 2) ℝ) (c d epsParam : ℝ) : ℝ :=
  |2 * (c - d) / c| *
    max (P 0 0 * epsParam / 2) ((P 0 0 * (6 * d) - P 0 1) + P 0 0 / (2 * epsParam))
theorem gammaPaper_def (P : Matrix (Fin 2) (Fin 2) ℝ) (c d epsParam : ℝ) :
    gammaPaper P c d epsParam = |2 * (c - d) / c| *
      max (P 0 0 * epsParam / 2) ((P 0 0 * (6 * d) - P 0 1) + P 0 0 / (2 * epsParam)) := rfl

private lemma exp_mul_jumpGainMat (c d μ T : ℝ) :
    NormedSpace.exp (T • driftMat) * jumpGainMat (gamma1 c d) (gamma2 c d) μ =
      mat2 0 (gamma1 c d + T * (1 - μ * gamma2 c d)) 0 (1 - μ * gamma2 c d) := by
  rw [exp_smul_driftMat, jumpGainMat_def, mat2_mul]; simp

private lemma neg_jumpLMI_eq (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    -jumpLMI c d μ T P =
      P - (NormedSpace.exp (T • driftMat) * jumpGainMat (gamma1 c d) (gamma2 c d) μ)ᵀ * P *
        (NormedSpace.exp (T • driftMat) * jumpGainMat (gamma1 c d) (gamma2 c d) μ) := by
  rw [jumpLMI_def, lyapMat_def, neg_sub]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma neg_jumpLMI_mat2 (c d μ T a b p22 : ℝ) :
    -jumpLMI c d μ T (mat2 a b b p22) =
      mat2 a b b (p22 - (a * (gamma1 c d + T * (1 - μ * gamma2 c d)) ^ 2 +
        2 * b * (gamma1 c d + T * (1 - μ * gamma2 c d)) * (1 - μ * gamma2 c d) +
        p22 * (1 - μ * gamma2 c d) ^ 2)) := by
  rw [neg_jumpLMI_eq, exp_mul_jumpGainMat, mat2_transpose, mat2_mul, mat2_mul, mat2_sub]
  congr 1 <;> ring

/-- Any `IsJumpLyapunovMatrix c d μ T P` enforces the spectral bound `|1 - μ * gamma2 c d| < 1`. -/
theorem abs_one_sub_mul_gamma2_lt_one_of_isJumpLyapunovMatrix {c d μ T : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hLMI : IsJumpLyapunovMatrix c d μ T P) :
    |1 - μ * gamma2 c d| < 1 := by
  set q : ℝ := 1 - μ * gamma2 c d
  by_cases hq : q = 0
  · simp [hq]
  · set b : ℝ := gamma1 c d + T * q
    set v : Fin 2 → ℝ := ![b, q]
    have hv_ne : v ≠ 0 := fun hv ↦ hq (by simpa [v] using congrFun hv 1)
    set M := NormedSpace.exp (T • driftMat) * jumpGainMat (gamma1 c d) (gamma2 c d) μ
    have hM_eq : M = mat2 0 b 0 q := exp_mul_jumpGainMat c d μ T
    have hMv : M *ᵥ v = q • v := by
      ext i; fin_cases i <;> simp [hM_eq, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    have hneg_pos : 0 < v ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ v) := by
      simpa using hLMI.2.dotProduct_mulVec_pos hv_ne
    have hP_pos : 0 < v ⬝ᵥ (P *ᵥ v) := by simpa using hLMI.1.dotProduct_mulVec_pos hv_ne
    have hquad : v ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ v) = (1 - q ^ 2) * (v ⬝ᵥ (P *ᵥ v)) := by
      rw [neg_jumpLMI_eq c d μ T P, Matrix.sub_mulVec, dotProduct_sub]
      have hcongr : v ⬝ᵥ ((Mᵀ * P * M) *ᵥ v) = q ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hMv, smul_dotProduct,
          Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      change v ⬝ᵥ (P *ᵥ v) - v ⬝ᵥ ((Mᵀ * P * M) *ᵥ v) = _; rw [hcongr]; ring
    rw [hquad] at hneg_pos
    have h1q : 0 < 1 - q ^ 2 := pos_of_mul_pos_left hneg_pos hP_pos.le
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Symmetry of `-jumpLMI c d μ T P` whenever `P` is Hermitian. -/
theorem neg_jumpLMI_isHermitian (c d μ T : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsHermitian) : (-jumpLMI c d μ T P).IsHermitian := by
  rw [neg_jumpLMI_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sub]
  have hPT : Pᵀ = P := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP.eq
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hPT]

/-- Whenever `|1 - μ * gamma2 c d| < 1`, there exists `P` with `IsJumpLyapunovMatrix c d μ T P`. -/
theorem exists_posDef_isJumpLyapunovMatrix (c d μ T : ℝ) (hμ : |1 - μ * gamma2 c d| < 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsJumpLyapunovMatrix c d μ T P := by
  set q : ℝ := 1 - μ * gamma2 c d
  set b : ℝ := gamma1 c d + T * q
  have hq_abs := abs_lt.mp hμ
  have hden : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  set p22 : ℝ := (b ^ 2 + 1) / (1 - q ^ 2)
  have hp22_pos : 0 < p22 := div_pos (by positivity) hden
  have hmul : p22 * (1 - q ^ 2) = b ^ 2 + 1 := div_mul_cancel₀ _ hden.ne'
  refine ⟨mat2 1 0 0 p22, ?_⟩
  rw [isJumpLyapunovMatrix_iff, neg_jumpLMI_mat2, posDef_mat2_iff, posDef_mat2_iff]
  refine ⟨⟨zero_lt_one, by nlinarith⟩, zero_lt_one, ?_⟩
  change 0 < 1 * (p22 - (1 * b ^ 2 + 2 * 0 * b * q + p22 * q ^ 2)) - 0 ^ 2; linarith

/-- Sharp upper endpoint `σ_max = λ_min(-jumpLMI c d μ T P)` for the jump decrease constant `σ`. -/
noncomputable def sigmaMax (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.IsHermitian) : ℝ :=
  (neg_jumpLMI_isHermitian c d μ T hP).eigenvalues₀ ⟨1, by decide⟩
theorem sigmaMax_def (c d μ T : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.IsHermitian) :
    sigmaMax c d μ T P hP = (neg_jumpLMI_isHermitian c d μ T hP).eigenvalues₀ ⟨1, by decide⟩ := rfl

/-- Under `IsJumpLyapunovMatrix c d μ T P`, the sharp bound `sigmaMax` is strictly positive. -/
theorem sigmaMax_pos {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hLMI : IsJumpLyapunovMatrix c d μ T P) :
    0 < sigmaMax c d μ T P hLMI.1.isHermitian := by
  rw [sigmaMax_def,
    ← (neg_jumpLMI_isHermitian c d μ T hLMI.1.isHermitian).eigenvalues_apply_equivOfCardEq]
  exact hLMI.2.eigenvalues_pos _

/-- For every `σ ∈ (0, sigmaMax]`, `εᵀ * jumpLMI c d μ T P * ε ≤ -σ * ‖ε‖ ^ 2`. -/
theorem jumpLMI_quad_le {c d μ T σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ T P hP)) (ε : EuclideanSpace ℝ (Fin 2)) :
    ε.ofLp ⬝ᵥ (jumpLMI c d μ T P *ᵥ ε.ofLp) ≤ -σ * ‖ε‖ ^ 2 := by
  have hray := eigenvalues₀_one_mul_norm_sq_le_dot (neg_jumpLMI_isHermitian c d μ T hP) ε
  change sigmaMax c d μ T P hP * ‖ε‖ ^ 2 ≤ _ at hray
  rw [Matrix.neg_mulVec, dotProduct_neg] at hray
  linarith [mul_le_mul_of_nonneg_right hσ.2 (sq_nonneg ‖ε‖)]

private lemma sigmaMax_le_entry_zero_zero {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsHermitian) : sigmaMax c d μ T P hP ≤ P 0 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hray := eigenvalues₀_one_mul_norm_sq_le_dot (neg_jumpLMI_isHermitian c d μ T hP) e₀
  change sigmaMax c d μ T P hP * ‖e₀‖ ^ 2 ≤ _ at hray
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hdot : e₀.ofLp ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ e₀.ofLp) = P 0 0 := by
    have h0 : e₀.ofLp 0 = 1 := by simp [e₀]
    have h1 : e₀.ofLp 1 = 0 := by simp [e₀]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, mul_one, mul_zero, one_mul,
      zero_mul, add_zero]
    rw [neg_jumpLMI_eq, exp_mul_jumpGainMat]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [he₀_norm, one_pow, mul_one, hdot] at hray; exact hray

/-- On any nonnegative horizon `0 ≤ T`, `sigmaMax c d μ T P hP ≤ lyapMaxEig P T`. -/
theorem sigmaMax_le_lyapMaxEig {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsHermitian) (hT : 0 ≤ T) : sigmaMax c d μ T P hP ≤ lyapMaxEig P T := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hquad : lyapQuad P 0 e₀ = P 0 0 := by rw [lyapQuad_eq hP]; simp [e₀]
  have hle := lyapQuad_le_lyapMaxEig_mul_norm_sq P (r := 0) ⟨le_rfl, hT⟩ e₀
  rw [hquad, he₀_norm, one_pow, mul_one] at hle
  exact (sigmaMax_le_entry_zero_zero hP).trans hle

private lemma entry_zero_zero_lt_lyapMaxEig_of_perturb {P : Matrix (Fin 2) (Fin 2) ℝ}
    {T r a b : ℝ} (hr : r ∈ Set.Icc 0 T) (ha : a ≠ 0)
    (hcoeff : ∀ t : ℝ, lyapQuad P r (WithLp.toLp 2 ![1, t]) =
      P 0 0 * (1 + t ^ 2) + (2 * a * t + b * t ^ 2)) :
    P 0 0 < lyapMaxEig P T := by
  set t : ℝ := a / (|b| + 1)
  have hden : 0 < |b| + 1 := by positivity
  have ht : 0 < 2 * a * t + b * t ^ 2 := by
    have hmid : 0 < 2 * (|b| + 1) + b := by linarith [neg_le_abs b]
    have heq : 2 * a * t + b * t ^ 2 = a ^ 2 * (2 * (|b| + 1) + b) / (|b| + 1) ^ 2 := by
      dsimp only [t]; field_simp [hden.ne']
    rw [heq]; exact div_pos (mul_pos (sq_pos_of_ne_zero ha) hmid) (sq_pos_of_pos hden)
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, t]
  have hn_eq : ‖v‖ ^ 2 = 1 + t ^ 2 := by rw [norm_sq_fin2]; simp [v]
  have hn_pos : 0 < ‖v‖ ^ 2 := by rw [hn_eq]; positivity
  have hle := lyapQuad_le_lyapMaxEig_mul_norm_sq P hr v
  rw [hcoeff t, ← hn_eq] at hle; nlinarith

/-- For `0 < T` and `P.PosDef`, `sigmaMax c d μ T P hP.isHermitian < lyapMaxEig P T`. -/
theorem sigmaMax_lt_lyapMaxEig {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hT : 0 < T) : sigmaMax c d μ T P hP.isHermitian < lyapMaxEig P T := by
  have hP00 : 0 < P 0 0 := by
    have h := hP.dotProduct_mulVec_pos (x := Pi.single 0 1) (by
      intro hz; have := congrFun hz 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hstrict : P 0 0 < lyapMaxEig P T := by
    by_cases h01 : P 0 1 = 0
    · refine entry_zero_zero_lt_lyapMaxEig_of_perturb (b := P 0 0 * T ^ 2 + P 1 1 - P 0 0)
        ⟨hT.le, le_rfl⟩ (mul_pos hP00 hT).ne' fun t ↦ ?_
      rw [lyapQuad_eq hP.isHermitian]
      change P 0 0 * (1 + t * T) ^ 2 + 2 * P 0 1 * t * (1 + t * T) + P 1 1 * t ^ 2 = _
      rw [h01]; ring
    · refine entry_zero_zero_lt_lyapMaxEig_of_perturb (b := P 1 1 - P 0 0)
        ⟨le_rfl, hT.le⟩ h01 fun t ↦ ?_
      rw [lyapQuad_eq hP.isHermitian]
      change P 0 0 * (1 + t * 0) ^ 2 + 2 * P 0 1 * t * (1 + t * 0) + P 1 1 * t ^ 2 = _; ring
  exact (sigmaMax_le_entry_zero_zero hP.isHermitian).trans_lt hstrict

/-- For `σ ∈ (0, sigmaMax]` and `0 ≤ T`, `1 - σ / lyapMaxEig P T ∈ [0, 1)`. -/
theorem one_sub_div_lyapMaxEig_mem_Ico {c d μ T σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hLMI : IsJumpLyapunovMatrix c d μ T P) (hT : 0 ≤ T)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ T P hLMI.1.isHermitian)) :
    0 ≤ 1 - σ / lyapMaxEig P T ∧ 1 - σ / lyapMaxEig P T < 1 := by
  have hmax_pos : 0 < lyapMaxEig P T :=
    (lyapMinEig_pos hLMI.1 hT).trans_le (lyapMinEig_le_lyapMaxEig P hT)
  have hσ_le : σ ≤ lyapMaxEig P T := hσ.2.trans (sigmaMax_le_lyapMaxEig hLMI.1.isHermitian hT)
  exact ⟨sub_nonneg.mpr ((div_le_one hmax_pos).mpr hσ_le), sub_lt_self 1 (div_pos hσ.1 hmax_pos)⟩

/-- For `σ ∈ (0, sigmaMax]` and `0 < T`, `1 - σ / lyapMaxEig P T ∈ (0, 1)`. -/
theorem one_sub_div_lyapMaxEig_mem_Ioo {c d μ T σ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hLMI : IsJumpLyapunovMatrix c d μ T P) (hT : 0 < T)
    (hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ T P hLMI.1.isHermitian)) :
    0 < 1 - σ / lyapMaxEig P T ∧ 1 - σ / lyapMaxEig P T < 1 := by
  have hmax_pos : 0 < lyapMaxEig P T :=
    (lyapMinEig_pos hLMI.1 hT.le).trans_le (lyapMinEig_le_lyapMaxEig P hT.le)
  have hσ_lt : σ < lyapMaxEig P T := hσ.2.trans_lt (sigmaMax_lt_lyapMaxEig hLMI.1 hT)
  exact ⟨sub_pos.mpr ((div_lt_one hmax_pos).mpr hσ_lt), sub_lt_self 1 (div_pos hσ.1 hmax_pos)⟩

/-- Counterexample showing the upper endpoint `-λ_min(jumpLMI)` for `σ` is too large:
for `c = 1, d = 1, μ = 1/4, T = 6, P = mat2 1 0 0 30`, `IsJumpLyapunovMatrix` holds with
`-jumpLMI = mat2 1 0 0 (71/4)`, so `σ = 2` lies in `(0, -λ_min(jumpLMI)) = (0, 71/4)`, yet
at `ε = (1, 0)` we have `εᵀ * jumpLMI * ε = -1 > -2 = -σ * ‖ε‖ ^ 2`. -/
theorem jumpLMI_sigma_paper_counterexample :
    let P := mat2 1 0 0 30
    let ε : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let σ : ℝ := 2
    ∃ hJ : (jumpLMI 1 1 (1 / 4) 6 P).IsHermitian,
      IsJumpLyapunovMatrix 1 1 (1 / 4) 6 P ∧
      -jumpLMI 1 1 (1 / 4) 6 P = mat2 1 0 0 (71 / 4) ∧
      σ ∈ Set.Ioo 0 (-hJ.eigenvalues₀ ⟨1, by decide⟩) ∧
      -σ * ‖ε‖ ^ 2 < ε.ofLp ⬝ᵥ (jumpLMI 1 1 (1 / 4) 6 P *ᵥ ε.ofLp) := by
  dsimp only; set P : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 30
  set ε : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hneg_eq : -jumpLMI 1 1 (1 / 4) 6 P = mat2 1 0 0 (71 / 4) := by
    dsimp only [P]; rw [neg_jumpLMI_mat2, gamma1_def, gamma2_def]; congr 1; norm_num
  have hJ_eq : jumpLMI 1 1 (1 / 4) 6 P = mat2 (-1) 0 0 (-(71 / 4)) := by
    simpa using congrArg Neg.neg hneg_eq
  have hJ : (jumpLMI 1 1 (1 / 4) 6 P).IsHermitian := hJ_eq ▸ isHermitian_mat2 (-1) 0 (-(71 / 4))
  have hLMI : IsJumpLyapunovMatrix 1 1 (1 / 4) 6 P := by
    rw [isJumpLyapunovMatrix_iff, hneg_eq, posDef_mat2_iff, posDef_mat2_iff]; norm_num
  have heig_le : -(71 / 4) ≤ hJ.eigenvalues₀ ⟨1, by decide⟩ := by
    refine le_eigenvalues₀_one hJ fun v ↦ ?_
    have hv_dot : v.ofLp ⬝ᵥ (jumpLMI 1 1 (1 / 4) 6 P *ᵥ v.ofLp) =
        -(v 0) ^ 2 - (71 / 4) * (v 1) ^ 2 := by
      rw [hJ_eq]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_zero_zero,
        mat2_zero_one, mat2_one_zero, mat2_one_one]; change v 0 * _ + v 1 * _ = _; ring
    rw [norm_sq_fin2, hv_dot]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hle_eig : hJ.eigenvalues₀ ⟨1, by decide⟩ ≤ -(71 / 4) := by
    set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hray := eigenvalues₀_one_mul_norm_sq_le_dot hJ e₁
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hdot : e₁.ofLp ⬝ᵥ (jumpLMI 1 1 (1 / 4) 6 P *ᵥ e₁.ofLp) = -(71 / 4) := by
      have h0 : e₁.ofLp 0 = 0 := by simp [e₁]
      have h1 : e₁.ofLp 1 = 1 := by simp [e₁]
      rw [hJ_eq]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0, h1]
    rw [he₁_norm, one_pow, mul_one, hdot] at hray; exact hray
  have heig : hJ.eigenvalues₀ ⟨1, by decide⟩ = -(71 / 4) := le_antisymm hle_eig heig_le
  have hε_norm : ‖ε‖ = 1 := by simp [ε]
  have hquad_ε : ε.ofLp ⬝ᵥ (jumpLMI 1 1 (1 / 4) 6 P *ᵥ ε.ofLp) = -1 := by
    have h0 : ε.ofLp 0 = 1 := by simp [ε]
    have h1 : ε.ofLp 1 = 0 := by simp [ε]
    rw [hJ_eq]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0, h1]
  refine ⟨hJ, hLMI, hneg_eq, by rw [heig]; constructor <;> norm_num, ?_⟩
  rw [hε_norm, one_pow, mul_one, hquad_ε]; norm_num

end JumpLMI

/-! ### 4. Algebraic 2×2 Jump LMI Certificates -/

section NumericalCertificates

/-- Computational characterization of `IsJumpLyapunovMatrix c d μ T (mat2 a b b p22)` in terms of
explicit scalar polynomial inequalities. -/
theorem isJumpLyapunovMatrix_mat2_iff (c d μ T a b p22 : ℝ) :
    IsJumpLyapunovMatrix c d μ T (mat2 a b b p22) ↔
      0 < a ∧ 0 < a * p22 - b ^ 2 ∧
      0 < a * (p22 - (a * (gamma1 c d + T * (1 - μ * gamma2 c d)) ^ 2 +
        2 * b * (gamma1 c d + T * (1 - μ * gamma2 c d)) * (1 - μ * gamma2 c d) +
        p22 * (1 - μ * gamma2 c d) ^ 2)) - b ^ 2 := by
  rw [isJumpLyapunovMatrix_iff, neg_jumpLMI_mat2, posDef_mat2_iff, posDef_mat2_iff]
  exact ⟨fun ⟨⟨ha, hP⟩, ⟨_, hJ⟩⟩ ↦ ⟨ha, hP, hJ⟩, fun ⟨ha, hP, hJ⟩ ↦ ⟨⟨ha, hP⟩, ⟨ha, hJ⟩⟩⟩

/-- Sufficient scalar polynomial criteria for `IsJumpLyapunovMatrix c d μ T (mat2 a b b p22)`. -/
theorem isJumpLyapunovMatrix_mat2 {c d μ T a b p22 : ℝ} (ha : 0 < a) (hP : 0 < a * p22 - b ^ 2)
    (hJ : 0 < a * (p22 - (a * (gamma1 c d + T * (1 - μ * gamma2 c d)) ^ 2 +
      2 * b * (gamma1 c d + T * (1 - μ * gamma2 c d)) * (1 - μ * gamma2 c d) +
      p22 * (1 - μ * gamma2 c d) ^ 2)) - b ^ 2) :
    IsJumpLyapunovMatrix c d μ T (mat2 a b b p22) :=
  (isJumpLyapunovMatrix_mat2_iff c d μ T a b p22).mpr ⟨ha, hP, hJ⟩

end NumericalCertificates

end Papers.arxiv_2210_10185
