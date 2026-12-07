module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Chen, "Synchronization of Frequency
   Modulated Multi-Agent Systems", arXiv:2108.06719 (v1), https://arxiv.org/abs/2108.06719.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2108_06719.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Lyapunov Equations, ISS Asymptotic Gains, Schur Weights, and Kronecker–Riccati Stability

Shared $L^2$ operator-norm, continuous-time Hurwitz Lyapunov equation, scalar differential
comparison, guarded `Filter.limsup` input-to-state stability (ISS) and small-gain contraction,
Perron–Frobenius / Schur network weight bounds, and Kronecker–Riccati Hurwitz criteria for
Zhiyong Chen, *Synchronization of Frequency Modulated Multi-Agent Systems*, `arXiv:2108.06719v1`,
under standard Lean axioms.

## Main declarations

* `norm_toEuclideanLin_le`, `abs_ofLp_le_norm`, `l2_opNorm_one_kronecker_le`, `rowMatrix`,
  `l2_opNorm_row_le`, `l2_opNorm_rowMatrix_le`, `onesEuclid`, `abs_toEuclideanLin_onesEuclid_le`,
  `norm_toEuclideanLin_onesEuclid_le`, `hurwitzLyapunovMatrix`, `hurwitzLyapunovMatrix_isSymm`,
  `inner_hurwitzLyapunovMatrix_eq`, `hurwitzLyapunovMatrix_posDef`,
  `hurwitzLyapunovMatrix_lyapunov_eq`, `two_mul_inner_lyapunov_dissipation`,
  `hasDerivWithinAt_quadForm`, `hasDerivWithinAt_quadForm_Ici`,
  `hasDerivWithinAt_half_quadForm_Ici`, `le_add_div_of_hasDerivWithinAt_le_Icc_zero`,
  `limsup_nonneg_of_eventually_nonneg`, `limsup_const_mul_nonneg`, `limsup_add_le_of_bdd`,
  `limsup_sum_le_of_bdd`, `limsup_mono_of_eventually_le`,
  `tendsto_zero_of_nonneg_of_limsup_le_zero`, `small_gain_tendsto_zero`, `iss_exists_norm_bound`,
  `iss_limsup_norm_le`, `exists_nonneg_matrix_schur_weights`,
  `isHurwitzStable_kronecker_sub_of_eigenvalues`, `exists_pos_le_re_of_neg_isHurwitzStable`,
  `isHurwitzStable_kronecker_of_riccati`.

## Source correspondence

* `FMMAS.tex`, Sections III–V (``, ``,
  ``, ``, ``, Remark 4.1, ``,
  ``, lines 574–1205).
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Kronecker, Row-Slice, and All-Ones $L^2$ Operator Norm Bounds -/

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i; change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]
private lemma l2_opNorm_le_of_forall_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ β, ‖M.toEuclideanLin v‖ ≤ C * ‖v‖) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hC h
theorem norm_toEuclideanLin_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (v : EuclideanSpace ℝ β) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm
    (((toEuclideanLin (𝕜 := ℝ) (m := α) (n := β)).trans LinearMap.toContinuousLinearMap) M) v
theorem abs_ofLp_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v.ofLp i| ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v); rw [sq_abs, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun k ↦ ‖v.ofLp k‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
theorem l2_opNorm_one_kronecker_le {α γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    [Fintype δ] [DecidableEq δ] (B : Matrix γ δ ℝ) : ‖(1 : Matrix α α ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_kronecker]
  have h1 : ‖(1 : Matrix α α ℝ)‖ ≤ 1 := by
    refine l2_opNorm_le_of_forall_le _ zero_le_one fun v ↦ ?_
    rw [one_mul]; refine le_of_eq (congrArg norm (by
      ext i; change ((1 : Matrix α α ℝ) *ᵥ v.ofLp) i = v.ofLp i; simp))
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg B)
/-- The $i$-th row of a matrix $M$ viewed as a $1 \times \beta$ matrix. -/
def rowMatrix {α β : Type*} (M : Matrix α β ℝ) (i : α) : Matrix (Fin 1) β ℝ :=
  Matrix.of fun _ j ↦ M i j
theorem rowMatrix_def {α β : Type*} (M : Matrix α β ℝ) (i : α) : rowMatrix M i = Matrix.of fun _
    j ↦ M i j := by rfl
@[simp] theorem rowMatrix_apply {α β : Type*} (M : Matrix α β ℝ) (i : α) (r : Fin 1) (j : β) :
    rowMatrix M i r j = M i j := by rfl
theorem rowMatrix_mul {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (i : α)
    : rowMatrix M i * N = rowMatrix (M * N) i := by ext _ k; simp [rowMatrix, Matrix.mul_apply]
theorem l2_opNorm_row_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β
    ℝ) (i : α) : ‖Matrix.of (fun (_ : Fin 1) j ↦ M i j)‖ ≤ ‖M‖ := by
  let M_row : Matrix (Fin 1) β ℝ := Matrix.of fun _ j ↦ M i j
  refine l2_opNorm_le_of_forall_le M_row (norm_nonneg M) fun v ↦ ?_
  rw [show ‖M_row.toEuclideanLin v‖ = |(M.toEuclideanLin v).ofLp i| by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]; rfl]
  exact (abs_ofLp_le_norm (M.toEuclideanLin v) i).trans (norm_toEuclideanLin_le M v)
theorem l2_opNorm_rowMatrix_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix
    α β ℝ) (i : α) : ‖rowMatrix M i‖ ≤ ‖M‖ := l2_opNorm_row_le M i
/-- The all-ones vector $\mathbf{1}_n \in \mathbb{R}^n$ in Euclidean $L^2$ space. -/
noncomputable def onesEuclid (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
theorem onesEuclid_def (n : ℕ) : onesEuclid n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl
@[simp] theorem onesEuclid_ofLp (n : ℕ) (i : Fin n) : (onesEuclid n).ofLp i = 1 := by rfl
theorem norm_onesEuclid (n : ℕ) : ‖onesEuclid n‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg (onesEuclid n)), EuclideanSpace.norm_sq_eq]; simp [onesEuclid]
theorem toEuclideanLin_onesEuclid_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A.toEuclideanLin (onesEuclid n)).ofLp i = ∑ j : Fin n, A i j := by
  change (A *ᵥ (onesEuclid n).ofLp) i = _; simp [Matrix.mulVec, dotProduct]
theorem abs_toEuclideanLin_onesEuclid_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    |(A.toEuclideanLin (onesEuclid n)).ofLp i| ≤ ‖A.toEuclideanLin (onesEuclid n)‖ :=
  abs_ofLp_le_norm (A.toEuclideanLin (onesEuclid n)) i
theorem norm_toEuclideanLin_onesEuclid_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.toEuclideanLin (onesEuclid n)‖ ≤ Real.sqrt n * ‖A‖ := by
  simpa only [norm_onesEuclid, mul_comm] using norm_toEuclideanLin_le A (onesEuclid n)

/-! ### 2. Continuous-Time Hurwitz Lyapunov Equation and Quadratic-Form Chain Rule -/

private lemma lyapunovBilinForm_sum_left {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace
    ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) (s : Finset ι) (f : ι
    → H) (v : H) : B.lyapunovBilinForm (∑ i ∈ s, f i) v = ∑ i ∈ s, B.lyapunovBilinForm (f i) v
    := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hB.lyapunovBilinForm_add_left, ih, Finset.sum_insert ha]
private lemma euclid_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℝ
    ι) : u = ∑ i : ι, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k; change u.ofLp k = ((WithLp.linearEquiv 2 ℝ (ι → ℝ))
    (∑ i : ι, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ))) k
  rw [map_sum, Finset.sum_apply]; simp [EuclideanSpace.single, Pi.single_apply]
private lemma inner_transpose_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix
    ι ι ℝ) (u v : EuclideanSpace ℝ ι) : ⟪u, Mᵀ.toEuclideanLin v⟫ = ⟪M.toEuclideanLin u, v⟫ := by
  rw [show Mᵀ = Mᴴ by ext i j; simp, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
private lemma toEuclideanLin_neg_two_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x :
    EuclideanSpace ℝ ι) : (-(2 : ℝ) • (1 : Matrix ι ι ℝ)).toEuclideanLin x = (-2 : ℝ) • x := by
  ext k; change ((-(2 : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ x.ofLp) k = ((-2 : ℝ) • x).ofLp k
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
/-- Canonical symmetric positive-definite Lyapunov matrix $Q$ solving $Q A + A^\top Q = -2 I$. -/
noncomputable def hurwitzLyapunovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι
    ℝ} (_hA : A.IsHurwitzStable) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (2 : ℝ) * (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lyapunovBilinForm
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem hurwitzLyapunovMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA
    : A.IsHurwitzStable) : hurwitzLyapunovMatrix hA = Matrix.of fun i j ↦ (2 : ℝ) *
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lyapunovBilinForm
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl
@[simp] theorem hurwitzLyapunovMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix
    ι ι ℝ} (hA : A.IsHurwitzStable) (i j : ι) : hurwitzLyapunovMatrix hA i j = (2 : ℝ) *
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lyapunovBilinForm
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl
theorem hurwitzLyapunovMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) : (hurwitzLyapunovMatrix hA).IsSymm := by
  ext i j; simp [hurwitzLyapunovMatrix, Matrix.transpose_apply,
    ContinuousLinearMap.lyapunovBilinForm_symm]
theorem inner_hurwitzLyapunovMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι
    ℝ} (hA : A.IsHurwitzStable) (u v : EuclideanSpace ℝ ι) : ⟪u, (hurwitzLyapunovMatrix
    hA).toEuclideanLin v⟫ = 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lyapunovBilinForm u v := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hB := (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA
  have hrhs : 2 * B.lyapunovBilinForm u v = ∑ i : ι, ∑ j : ι, u.ofLp i * v.ofLp j *
      hurwitzLyapunovMatrix hA i j := by
    conv_lhs => rw [euclid_eq_sum_single u, euclid_eq_sum_single v]
    rw [lyapunovBilinForm_sum_left hB, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.lyapunovBilinForm_symm, lyapunovBilinForm_sum_left hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.lyapunovBilinForm_symm,
      ContinuousLinearMap.lyapunovBilinForm_smul_left,
      ContinuousLinearMap.lyapunovBilinForm_smul_right, hurwitzLyapunovMatrix_apply]; ring
  rw [hrhs, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((hurwitzLyapunovMatrix hA).toEuclideanLin v).ofLp i = ∑ j, hurwitzLyapunovMatrix
      hA i j * v.ofLp j := by
    change ((hurwitzLyapunovMatrix hA) *ᵥ v.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, hmul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem hurwitzLyapunovMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) : (hurwitzLyapunovMatrix hA).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (hurwitzLyapunovMatrix_isSymm hA).eq], fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hu : u ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hB := (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA
  rw [show star x ⬝ᵥ (hurwitzLyapunovMatrix hA *ᵥ x) =
      ⟪u, (hurwitzLyapunovMatrix hA).toEuclideanLin u⟫ by
    rw [PiLp.inner_apply]; simp only [star_trivial, dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
    inner_hurwitzLyapunovMatrix_eq hA u u, ← ContinuousLinearMap.lyapunovQuadratic_def]
  linarith [hB.le_lyapunovQuadratic u,
    mul_pos (by positivity : 0 < 1 / (2 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + 1)))
      (sq_pos_of_pos (norm_pos_iff.mpr hu))]
/-- Continuous-time Lyapunov matrix identity $Q A + A^\top Q = -2 I$. -/
theorem hurwitzLyapunovMatrix_lyapunov_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι
    ι ℝ} (hA : A.IsHurwitzStable) : hurwitzLyapunovMatrix hA * A + Aᵀ * hurwitzLyapunovMatrix hA
    = -(2 : ℝ) • 1 := by
  let Q := hurwitzLyapunovMatrix hA; let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hB := (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA
  have hpol (u v : EuclideanSpace ℝ ι) : 2 * B.lyapunovBilinForm u (B v) + 2 *
      B.lyapunovBilinForm v (B u) = -2 * ⟪u, v⟫ := by
    have huv := hB.two_mul_lyapunovBilinForm_apply (u + v)
    rw [map_add, hB.lyapunovBilinForm_add_left, hB.lyapunovBilinForm_add_right,
      hB.lyapunovBilinForm_add_right, norm_add_sq_real] at huv
    linarith [hB.two_mul_lyapunovBilinForm_apply u, hB.two_mul_lyapunovBilinForm_apply v]
  have hentry (M : Matrix ι ι ℝ) (i j : ι) : ⟪EuclideanSpace.single i (1 : ℝ), M.toEuclideanLin
      (EuclideanSpace.single j (1 : ℝ))⟫ = M i j := by
    have hmul (k : ι) : (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp k = M k j := by
      change (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = M k j
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, hmul, EuclideanSpace.single]
  ext i j; let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
  rw [← hentry (Q * A + Aᵀ * Q) i j, ← hentry (-(2 : ℝ) • (1 : Matrix ι ι ℝ)) i j]
  change ⟪ei, (Q * A + Aᵀ * Q).toEuclideanLin ej⟫ =
    ⟪ei, (-(2 : ℝ) • (1 : Matrix ι ι ℝ)).toEuclideanLin ej⟫
  rw [map_add, LinearMap.add_apply, inner_add_right, toEuclideanLin_mul_apply Q A ej,
    toEuclideanLin_mul_apply Aᵀ Q ej, inner_transpose_toEuclideanLin A ei (Q.toEuclideanLin ej),
    ← Matrix.toEuclideanCLM_apply A ej, ← Matrix.toEuclideanCLM_apply A ei,
    inner_hurwitzLyapunovMatrix_eq hA ei (B ej), inner_hurwitzLyapunovMatrix_eq hA (B ei) ej,
    ContinuousLinearMap.lyapunovBilinForm_symm B (B ei) ej, hpol ei ej,
    toEuclideanLin_neg_two_one ej, real_inner_smul_right]
theorem two_mul_inner_lyapunov_dissipation {ι : Type*} [Fintype ι] [DecidableEq ι] {A Q : Matrix
    ι ι ℝ} (hQ : Q.IsSymm) (hlyap : Q * A + Aᵀ * Q = -(2 : ℝ) • 1) (z w : EuclideanSpace ℝ ι) :
    2 * ⟪z, Q.toEuclideanLin (A.toEuclideanLin z + w)⟫ ≤ -‖z‖ ^ 2 + ‖Q.toEuclideanLin w‖ ^ 2 := by
  have hlhs : ⟪z, (Q * A + Aᵀ * Q).toEuclideanLin z⟫ =
      2 * ⟪z, Q.toEuclideanLin (A.toEuclideanLin z)⟫ := by
    rw [map_add, LinearMap.add_apply, inner_add_right, toEuclideanLin_mul_apply Q A z,
      toEuclideanLin_mul_apply Aᵀ Q z, inner_transpose_toEuclideanLin A z (Q.toEuclideanLin z),
      real_inner_comm (Q.toEuclideanLin z) (A.toEuclideanLin z),
      ← inner_transpose_toEuclideanLin Q z (A.toEuclideanLin z), hQ.eq]; ring
  rw [map_add, inner_add_right, mul_add, ← hlhs, hlyap, toEuclideanLin_neg_two_one z,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm z (Q.toEuclideanLin w), sq_nonneg (‖z‖ - ‖Q.toEuclideanLin w‖)]
/-- Chain rule for a symmetric quadratic form $t \mapsto \langle z(t), P z(t) \rangle$. -/
theorem hasDerivWithinAt_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP
    : P.IsSymm) {z : ℝ → EuclideanSpace ℝ ι} {z' : EuclideanSpace ℝ ι} {s : Set ℝ} {t : ℝ} (hz :
    HasDerivWithinAt z z' s t) : HasDerivWithinAt (fun τ ↦ ⟪z τ, P.toEuclideanLin (z τ)⟫) (2 *
    ⟪z t, P.toEuclideanLin z'⟫) s t := by
  have hPz : HasDerivWithinAt (fun τ ↦ P.toEuclideanLin (z τ)) (P.toEuclideanLin z') s t := by
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt.comp_hasDerivWithinAt t hz
  exact (hz.inner ℝ hPz).congr_deriv (by
    rw [← hP.eq, inner_transpose_toEuclideanLin P z' (z t), hP.eq,
      real_inner_comm (z t) (P.toEuclideanLin z'), two_mul])
theorem hasDerivWithinAt_quadForm_Ici {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsSymm) {z : ℝ → EuclideanSpace ℝ ι} {z' : EuclideanSpace ℝ ι} {t : ℝ} (hz :
    HasDerivWithinAt z z' (Ici 0) t) : HasDerivWithinAt (fun τ ↦ ⟪z τ, P.toEuclideanLin (z τ)⟫)
    (2 * ⟪z t, P.toEuclideanLin z'⟫) (Ici 0) t := hasDerivWithinAt_quadForm hP hz
theorem hasDerivWithinAt_half_quadForm_Ici {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι
    ι ℝ} (hP : P.IsSymm) {z : ℝ → EuclideanSpace ℝ ι} {z' : EuclideanSpace ℝ ι} {t : ℝ} (hz :
    HasDerivWithinAt z z' (Ici 0) t) : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪z τ,
    P.toEuclideanLin (z τ)⟫) ⟪z t, P.toEuclideanLin z'⟫ (Ici 0) t :=
  ((hasDerivWithinAt_quadForm_Ici hP hz).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-! ### 3. Scalar Comparison, Guarded `Filter.limsup` Algebra, ISS Gain, and Small Gain -/

/-- Finite-horizon affine differential inequality bound $V(t) \le V(0) + c / \mu$ on $[0, T]$. -/
theorem le_add_div_of_hasDerivWithinAt_le_Icc_zero {V V' : ℝ → ℝ} {T μ c : ℝ} (hT : 0 ≤ T) (hμ :
    0 < μ) (hc : 0 ≤ c) (hV0 : 0 ≤ V 0) (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ t ∈ Ico 0 T,
    HasDerivWithinAt V (V' t) (Ici 0) t) (hle : ∀ t ∈ Ico 0 T, V' t ≤ -μ * V t + c) {t : ℝ} (ht
    : t ∈ Icc 0 T) : V t ≤ V 0 + c / μ := by
  have hcμ : 0 ≤ c / μ := div_nonneg hc hμ.le
  have hIco (s : ℝ) (hs : s ∈ Ico 0 T) : V s ≤ V 0 + c / μ := by
    have hexp := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ
      (hV.mono Ico_subset_Icc_self) (fun r hr ↦ (hVd r hr).mono (Ici_subset_Ici.mpr hr.1)) hle hs
    nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [hs.1] : -μ * s ≤ 0),
      (Real.exp_pos (-μ * s)).le]
  rcases ht.2.eq_or_lt with rfl | hlt
  · rcases hT.eq_or_lt with rfl | hTpos; · linarith
    · have hne : (𝓝[Ico 0 t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hTpos]; infer_instance
      exact le_of_tendsto ((hV t ⟨hT, le_rfl⟩).mono Ico_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hIco)
  · exact hIco t ⟨ht.1, hlt⟩
theorem limsup_nonneg_of_eventually_nonneg {f : ℝ → ℝ} (hf0 : ∀ᶠ t in atTop, 0 ≤ f t) (hfb :
    IsBoundedUnder (· ≤ ·) atTop f) : 0 ≤ Filter.limsup f atTop := le_limsup_of_frequently_le
    hf0.frequently hfb
theorem limsup_const_mul_nonneg {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ᶠ t in atTop, 0 ≤ f t)
    (hfb : IsBoundedUnder (· ≤ ·) atTop f) : Filter.limsup (fun t ↦ c * f t) atTop = c *
    Filter.limsup f atTop :=
  Filter.limsup_const_mul_of_nonneg hc hfb
    (isBoundedUnder_of_eventually_ge hf0).isCoboundedUnder_le
theorem limsup_add_le_of_bdd {f g : ℝ → ℝ} (hf0 : ∀ᶠ t in atTop, 0 ≤ f t) (hfb : IsBoundedUnder
    (· ≤ ·) atTop f) (hg0 : ∀ᶠ t in atTop, 0 ≤ g t) (hgb : IsBoundedUnder (· ≤ ·) atTop g) :
    Filter.limsup (fun t ↦ f t + g t) atTop ≤ Filter.limsup f atTop + Filter.limsup g atTop := by
  obtain ⟨B₁, hB₁⟩ := hfb; obtain ⟨B₂, hB₂⟩ := hgb; rw [Filter.eventually_map] at hB₁ hB₂
  exact Filter.limsup_add_le_of_eventually_mem_Icc (hf0.and hB₁) (hg0.and hB₂)
theorem limsup_sum_le_of_bdd {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf0 : ∀ i ∈ s, ∀ᶠ t in
    atTop, 0 ≤ f i t) (hfb : ∀ i ∈ s, IsBoundedUnder (· ≤ ·) atTop (f i)) : Filter.limsup (fun t
    ↦ ∑ i ∈ s, f i t) atTop ≤ ∑ i ∈ s, Filter.limsup (f i) atTop :=
  Filter.limsup_sum_le_sum_limsup s (fun i hi ↦ isBoundedUnder_of_eventually_ge (hf0 i hi)) hfb
theorem limsup_mono_of_eventually_le {f g : ℝ → ℝ} (hf0 : ∀ᶠ t in atTop, 0 ≤ f t) (hgb :
    IsBoundedUnder (· ≤ ·) atTop g) (hfg : ∀ᶠ t in atTop, f t ≤ g t) : Filter.limsup f atTop ≤
    Filter.limsup g atTop :=
  Filter.limsup_le_limsup hfg (isBoundedUnder_of_eventually_ge hf0).isCoboundedUnder_le hgb
theorem tendsto_zero_of_nonneg_of_limsup_le_zero {g : ℝ → ℝ} (hg0 : ∀ᶠ t in atTop, 0 ≤ g t) (hgb
    : IsBoundedUnder (· ≤ ·) atTop g) (hsup : Filter.limsup g atTop ≤ 0) :
    Tendsto g atTop (𝓝 0) :=
  tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le hgb.isCoboundedUnder_ge hg0) hsup hgb
    (isBoundedUnder_of_eventually_ge hg0)
/-- Small-gain asymptotic convergence for coupled nonnegative bounded signals with $\gamma_1
\gamma_2 < 1$. -/
theorem small_gain_tendsto_zero {g₁ g₂ : ℝ → ℝ} {B₁ B₂ γ₁ γ₂ : ℝ} (hg₁ : ∀ t ∈ Ici (0 : ℝ), 0 ≤
    g₁ t ∧ g₁ t ≤ B₁) (hg₂ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g₂ t ∧ g₂ t ≤ B₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤
    γ₂) (hgain : γ₁ * γ₂ < 1) (h12 : Filter.limsup g₁ atTop ≤ γ₁ * Filter.limsup g₂ atTop) (h21
    : Filter.limsup g₂ atTop ≤ γ₂ * Filter.limsup g₁ atTop) : Tendsto g₁ atTop (𝓝 0) ∧ Tendsto
    g₂ atTop (𝓝 0) := by
  have hev := eventually_ge_atTop (0 : ℝ)
  have hg₁0 := hev.mono fun t ht ↦ (hg₁ t ht).1; have hg₂0 := hev.mono fun t ht ↦ (hg₂ t ht).1
  have hg₁b := isBoundedUnder_of_eventually_le (hev.mono fun t ht ↦ (hg₁ t ht).2)
  have hg₂b := isBoundedUnder_of_eventually_le (hev.mono fun t ht ↦ (hg₂ t ht).2)
  have hL₁0 := limsup_nonneg_of_eventually_nonneg hg₁0 hg₁b
  have hL₁_le : Filter.limsup g₁ atTop ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h21 hγ₁]
  exact ⟨tendsto_zero_of_nonneg_of_limsup_le_zero hg₁0 hg₁b hL₁_le,
    tendsto_zero_of_nonneg_of_limsup_le_zero hg₂0 hg₂b
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hγ₂ hL₁_le])⟩
/-- Global ISS state boundedness under $\dot V \le -\mu V + C \|u\|^2$ and bounded input $u$. -/
theorem iss_exists_norm_bound {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {z : ℝ → E₁} {u : ℝ → E₂} {V V' : ℝ → ℝ} {c₁ μ C : ℝ} (hc₁ : 0 <
    c₁) (hμ : 0 < μ) (hC : 0 ≤ C) (hlow : ∀ t ∈ Ici (0 : ℝ), c₁ * ‖z t‖ ^ 2 ≤ V t) (hVd : ∀ t ∈
    Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici 0) t) (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -μ * V t
    + C * ‖u t‖ ^ 2) (hu_bdd : ∃ B ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ B) : ∃ B_z ≥ 0, ∀ t ∈ Ici (0
    : ℝ), ‖z t‖ ≤ B_z := by
  obtain ⟨B, hB0, hB⟩ := hu_bdd
  have hV0 : 0 ≤ V 0 := (by positivity : 0 ≤ c₁ * ‖z 0‖ ^ 2).trans (hlow 0 le_rfl)
  refine ⟨Real.sqrt ((V 0 + C * B ^ 2 / μ) / c₁), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hexp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := C * B ^ 2) hμ
    (fun s hs ↦ (hVd s hs).continuousWithinAt)
    (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs))
    (fun s hs ↦ (hle s hs).trans (by gcongr; exact hB s hs)) ht
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (div_nonneg (by positivity) hc₁.le), le_div_iff₀ hc₁, mul_comm]
  have he1 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
  have hdiv : 0 ≤ C * B ^ 2 / μ := div_nonneg (by positivity) hμ.le
  exact (hlow t ht).trans (by nlinarith [(Real.exp_pos (-μ * t)).le])
/-- Global ISS asymptotic `limsup` gain theorem on $[0, \infty)$. -/
theorem iss_limsup_norm_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup
    E₂] {z : ℝ → E₁} {u : ℝ → E₂} {V V' : ℝ → ℝ} {c₁ μ C : ℝ} (hc₁ : 0 < c₁) (hμ : 0 < μ) (hC :
    0 ≤ C) (hlow : ∀ t ∈ Ici (0 : ℝ), c₁ * ‖z t‖ ^ 2 ≤ V t) (hVd : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt V (V' t) (Ici 0) t) (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -μ * V t + C * ‖u t‖ ^
    2) (hu_bdd : ∃ B ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ B) : IsBoundedUnder (· ≤ ·) atTop (fun t ↦
    ‖z t‖) ∧ IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖z t‖) ∧ IsBoundedUnder (· ≤ ·) atTop (fun
    t ↦ ‖u t‖) ∧ IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖u t‖) ∧ Filter.limsup (fun t ↦ ‖z t‖)
    atTop ≤ Real.sqrt (C / (c₁ * μ)) * Filter.limsup (fun t ↦ ‖u t‖) atTop := by
  obtain ⟨_, _, hBz⟩ := iss_exists_norm_bound hc₁ hμ hC hlow hVd hle hu_bdd; obtain ⟨_, _, hBu⟩ :=
    hu_bdd
  have hzb := isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hBz)
  have hzc : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖z t‖) := (isBoundedUnder_of_eventually_ge
    (Filter.Eventually.of_forall fun t : ℝ ↦ norm_nonneg (z t))).isCoboundedUnder_le
  have hub := isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hBu)
  have huc : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖u t‖) := (isBoundedUnder_of_eventually_ge
    (Filter.Eventually.of_forall fun t : ℝ ↦ norm_nonneg (u t))).isCoboundedUnder_le
  refine ⟨hzb, hzc, hub, huc, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let K := Real.sqrt (C / (c₁ * μ)); let L_u := Filter.limsup (fun t ↦ ‖u t‖) atTop
  have hLu0 := limsup_nonneg_of_eventually_nonneg
    (Filter.Eventually.of_forall fun t ↦ norm_nonneg (u t)) hub
  let δ := ε / (2 * (K + 1)); let a := L_u + δ
  have hδ : 0 < δ := by positivity
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
    (eventually_lt_of_limsup_lt (show L_u < a by dsimp [a]; linarith) hub)
  let t₀ := max (0 : ℝ) t₁; have ht₀ : 0 ≤ t₀ := le_max_left 0 t₁
  have hexp_bound (t : ℝ) (ht : t ≥ t₀) : V t ≤ V t₀ * Real.exp (-μ * (t - t₀)) + C * a ^ 2 / μ
      := by
    have h1 := ODE.le_affine_exp_of_hasDerivWithinAt_le (a := t₀) (μ := μ) (c := C * a ^ 2) hμ
      (fun s hs ↦ (hVd s (ht₀.trans hs)).continuousWithinAt.mono (Ici_subset_Ici.mpr ht₀))
      (fun s hs ↦ (hVd s (ht₀.trans hs)).mono (Ici_subset_Ici.mpr (ht₀.trans hs)))
      (fun s hs ↦ (hle s (ht₀.trans hs)).trans
        (by gcongr; exact (ht₁ s ((le_max_right 0 t₁).trans hs)).le)) ht
    linarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ C * a ^ 2) hμ.le)
      (Real.exp_pos (-μ * (t - t₀))).le]
  let η := ε / 2; have hη : 0 < η := half_pos hε
  have htend : Tendsto (fun t : ℝ ↦ (V t₀ / c₁) * Real.exp (-μ * (t - t₀))) atTop (𝓝 0) := by
    have h1 := (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hμ)
    simpa [sub_eq_add_neg, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (V t₀ / c₁)
  have hev_z : ∀ᶠ t in atTop, ‖z t‖ ≤ K * a + η := by
    filter_upwards [eventually_ge_atTop t₀,
      htend.eventually (gt_mem_nhds (sq_pos_of_pos hη))] with t ht hexp
    refine le_of_sq_le_sq ?_ (by positivity)
    have hVt := (le_div_iff₀' hc₁).mpr ((hlow t (ht₀.trans ht)).trans (hexp_bound t ht))
    have hsplit : (V t₀ * Real.exp (-μ * (t - t₀)) + C * a ^ 2 / μ) / c₁ = (V t₀ / c₁) *
        Real.exp (-μ * (t - t₀)) + (K * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hc₁.ne', hμ.ne']
    nlinarith [show 0 ≤ K * a by positivity]
  have hsup_le := Filter.limsup_le_of_le hzc hev_z
  have hKδ : K * δ ≤ ε / 2 := by
    dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.sqrt_nonneg (C / (c₁ * μ))]
  dsimp [a, η] at hsup_le; nlinarith

/-! ### 4. Perron–Frobenius / Schur Network Aggregation Weights -/

/-- Perturbed positive-eigenvector Schur test for a nonnegative weight matrix $A$ with column sums
bounded by $(\|A\| + n \varepsilon)^2$. -/
theorem exists_nonneg_matrix_schur_weights {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA :
    A.IsNonnegWeightMatrix) {ε : ℝ} (hε : 0 < ε) : ∃ w : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w i j) ∧
    (∀ i (v : Fin n → EuclideanSpace ℝ (Fin p)), ‖∑ j ∈ neighborFinset A i, A i j • v j‖ ^ 2 ≤ ∑
    j ∈ neighborFinset A i, w i j * ‖v j‖ ^ 2) ∧ (∀ j, ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈
    neighborFinset A i), w i j ≤ (‖A‖ + (n : ℝ) * ε) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ _ ↦ 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let E_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ ε; let A_ε := A + E_mat
  have hAε_pos (i j : Fin n) : 0 < A_ε i j := add_pos_of_nonneg_of_pos (hA.apply_nonneg i j) hε
  have hA_le (i j : Fin n) : A i j ≤ A_ε i j := le_add_of_nonneg_right hε.le
  have hE_norm : ‖E_mat‖ ≤ (n : ℝ) * ε := by
    refine l2_opNorm_le_of_forall_le E_mat (by positivity) fun x ↦ ?_
    have hEq : E_mat.toEuclideanLin x = (ε * ⟪onesEuclid n, x⟫) • onesEuclid n := by
      ext i; change (E_mat *ᵥ x.ofLp) i = _; rw [PiLp.inner_apply]
      simp [E_mat, Matrix.mulVec, dotProduct, Finset.mul_sum, onesEuclid]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, norm_onesEuclid]
    calc ε * |⟪onesEuclid n, x⟫| * Real.sqrt n
        ≤ ε * (‖onesEuclid n‖ * ‖x‖) * Real.sqrt n := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (n : ℝ) * ε * ‖x‖ := by
          rw [norm_onesEuclid, show ε * (Real.sqrt n * ‖x‖) * Real.sqrt n =
            Real.sqrt n ^ 2 * ε * ‖x‖ by ring, Real.sq_sqrt (Nat.cast_nonneg n)]
  let M_ε : Matrix (Fin n) (Fin n) ℝ := A_εᵀ * A_ε
  have hM : M_ε.IsHermitian := by ext j k; simp [M_ε, Matrix.mul_apply, mul_comm]
  have hM_pos (j k : Fin n) : 0 < M_ε j k :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hAε_pos i j) (hAε_pos i k)) Finset.univ_nonempty
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  let lam := hM.eigenvalues k₀; let b := hM.eigenvectorBasis; let u := b k₀
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 k₀
  have hlam_eq : lam = ⟪u, M_ε.toEuclideanLin u⟫ := by
    rw [hM.toEuclideanLin_eigenvectorBasis k₀, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one]; rfl
  have hlam_le : lam ≤ (‖A‖ + (n : ℝ) * ε) ^ 2 := by
    rw [hlam_eq, show M_ε = A_εᵀ * A_ε from rfl, toEuclideanLin_mul_apply,
      inner_transpose_toEuclideanLin A_ε u, real_inner_self_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le A_ε u).trans ?_) 2
    rw [hu_norm, mul_one]; exact (norm_add_le A E_mat).trans (add_le_add_right hE_norm ‖A‖)
  let p_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ |u.ofLp j|
  have hp_norm : ‖p_vec‖ = 1 := by
    have hsq : ‖p_vec‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [p_vec, Real.norm_eq_abs]
    rw [hu_norm, one_pow] at hsq; nlinarith [norm_nonneg p_vec]
  have hp_ge : lam ≤ ⟪p_vec, M_ε.toEuclideanLin p_vec⟫ := by
    rw [hlam_eq, PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
      show (M_ε.toEuclideanLin u).ofLp j = ∑ k, M_ε j k * u.ofLp k by
        change (M_ε *ᵥ u.ofLp) j = _; simp [Matrix.mulVec, dotProduct],
      show (M_ε.toEuclideanLin p_vec).ofLp j = ∑ k, M_ε j k * |u.ofLp k| by
        change (M_ε *ᵥ p_vec.ofLp) j = _; simp [p_vec, Matrix.mulVec, dotProduct],
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      (le_abs_self _).trans_eq (by simp [p_vec, abs_mul, abs_of_pos (hM_pos j k)])
  have hMp : M_ε.toEuclideanLin p_vec = lam • p_vec := by
    have h1 : ⟪p_vec, M_ε.toEuclideanLin p_vec⟫ = ∑ k, hM.eigenvalues k * (b.repr p_vec k) ^ 2
        := by
      have h := hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis (b.repr p_vec)
      rw [b.sum_repr p_vec] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have h2 : ∑ k : Fin n, lam * (b.repr p_vec k) ^ 2 = lam := by
      rw [← Finset.mul_sum, ← show ‖p_vec‖ ^ 2 = ∑ k, (b.repr p_vec k) ^ 2 by
        rw [← b.repr.norm_map p_vec, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs],
        hp_norm, one_pow, mul_one]
    have hnn (m : Fin n) (_ : m ∈ Finset.univ) :=
      mul_nonneg (sub_nonneg.mpr (hk₀ m (Finset.mem_univ m))) (sq_nonneg (b.repr p_vec m))
    have hdiff : ∑ k, (lam - hM.eigenvalues k) * (b.repr p_vec k) ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hnn)
      have hsub : ∑ k, (lam - hM.eigenvalues k) * (b.repr p_vec k) ^ 2 = (∑ k, lam * (b.repr
          p_vec k) ^ 2) - ∑ k, hM.eigenvalues k * (b.repr p_vec k) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hterm (k : Fin n) : hM.eigenvalues k * b.repr p_vec k = lam * b.repr p_vec k := by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k
        (Finset.mem_univ k)) with h0 | h0
      · change lam - hM.eigenvalues k = 0 at h0; rw [(sub_eq_zero.mp h0).symm]
      · rw [sq_eq_zero_iff.mp h0, mul_zero, mul_zero]
    conv_lhs => rw [← b.sum_repr p_vec]
    conv_rhs => rw [← b.sum_repr p_vec]
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, hM.toEuclideanLin_eigenvectorBasis k, smul_smul, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; rw [mul_comm (b.repr p_vec k), hterm k]
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin n, 0 < p_vec.ofLp j₁ := by
    by_contra! hle0
    have hp0 : p_vec = 0 := by ext j; exact le_antisymm (hle0 j) (abs_nonneg (u.ofLp j))
    rw [hp0, norm_zero] at hp_norm; norm_num at hp_norm
  have hp_pos (j : Fin n) : 0 < p_vec.ofLp j := by
    have hsum_pos : 0 < lam * p_vec.ofLp j := by
      rw [show lam * p_vec.ofLp j = ∑ k, M_ε j k * p_vec.ofLp k by
        simpa [Matrix.mulVec, dotProduct] using congrArg (fun w ↦ w.ofLp j) hMp.symm]
      exact lt_of_lt_of_le (mul_pos (hM_pos j j₁) hj₁) (Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (hM_pos j k).le (abs_nonneg _)) (Finset.mem_univ j₁))
    rcases (abs_nonneg (u.ofLp j)).eq_or_lt with h0 | hgt
    · exfalso; change 0 = p_vec.ofLp j at h0; rw [← h0, mul_zero] at hsum_pos; linarith
    · exact hgt
  let q : Fin n → ℝ := fun i ↦ ∑ k, A_ε i k * p_vec.ofLp k
  have hq_pos (i : Fin n) : 0 < q i :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hAε_pos i k) (hp_pos k)) Finset.univ_nonempty
  have hcol_eq (j : Fin n) : ∑ i, A_ε i j * q i = lam * p_vec.ofLp j := by
    rw [← show (M_ε.toEuclideanLin p_vec).ofLp j = lam * p_vec.ofLp j from
      congrArg (fun w ↦ w.ofLp j) hMp]
    change ∑ i, A_ε i j * q i = ((A_εᵀ * A_ε) *ᵥ p_vec.ofLp) j
    rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, q]
  let w : Fin n → Fin n → ℝ := fun i j ↦ q i * A i j / p_vec.ofLp j
  refine ⟨w, fun i j ↦ div_nonneg (mul_nonneg (hq_pos i).le (hA.apply_nonneg i j)) (hp_pos j).le,
    fun i v ↦ ?_, fun j ↦ ?_⟩
  · have htri : ‖∑ j ∈ neighborFinset A i, A i j • v j‖ ^ 2 ≤
        (∑ j ∈ neighborFinset A i, A i j * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hA.apply_nonneg i j)])) 2
    let f : Fin n → ℝ := fun j ↦ Real.sqrt (A i j * p_vec.ofLp j)
    let g : Fin n → ℝ := fun j ↦ Real.sqrt (A i j / p_vec.ofLp j) * ‖v j‖
    have hcs : (∑ j ∈ neighborFinset A i, A i j * ‖v j‖) ^ 2 ≤ (∑ j ∈ neighborFinset A i, A i j
        * p_vec.ofLp j) * ∑ j ∈ neighborFinset A i, (A i j / p_vec.ofLp j) * ‖v j‖ ^ 2 := by
      simp_rw [show ∀ j, A i j * ‖v j‖ = f j * g j from fun j ↦ by
        have hpj := hp_pos j; have haij := hA.apply_nonneg i j
        dsimp [f, g]; rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg haij hpj.le),
          show (A i j * p_vec.ofLp j) * (A i j / p_vec.ofLp j) = A i j ^ 2 by
            field_simp [hpj.ne'], Real.sqrt_sq haij]]
      refine (Finset.sum_mul_sq_le_sq_mul_sq (neighborFinset A i) f g).trans (le_of_eq ?_)
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦
          Real.sq_sqrt (mul_nonneg (hA.apply_nonneg i j) (hp_pos j).le)
      · exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp [g]; rw [mul_pow, Real.sq_sqrt (div_nonneg (hA.apply_nonneg i j) (hp_pos j).le)]
    have hsum_q : ∑ j ∈ neighborFinset A i, A i j * p_vec.ofLp j ≤ q i :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA_le i j) (hp_pos j).le).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (hAε_pos i k).le (hp_pos k).le)
    refine (htri.trans hcs).trans ((mul_le_mul_of_nonneg_right hsum_q (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hA.apply_nonneg i j) (hp_pos j).le) (sq_nonneg _))).trans_eq ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
  · calc ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ neighborFinset A i), w i j
        ≤ ∑ i, w i j := Finset.sum_le_univ_sum_of_nonneg fun i ↦
            div_nonneg (mul_nonneg (hq_pos i).le (hA.apply_nonneg i j)) (hp_pos j).le
      _ = (∑ i, q i * A i j) / p_vec.ofLp j := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ i, A_ε i j * q i) / p_vec.ofLp j := div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ ↦ by
            rw [mul_comm (q i)]; exact mul_le_mul_of_nonneg_right (hA_le i j) (hq_pos i).le)
          (hp_pos j).le
      _ = lam := by rw [hcol_eq j, mul_div_cancel_right₀ _ (hp_pos j).ne']
      _ ≤ (‖A‖ + (n : ℝ) * ε) ^ 2 := hlam_le

/-! ### 5. Kronecker Modal Hurwitz Criterion and Algebraic Riccati Synthesis -/

/-- Modal Hurwitz stability criterion for $I_m \otimes S - H \otimes B M$. -/
theorem isHurwitzStable_kronecker_sub_of_eigenvalues {m p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (H
    : Matrix (Fin m) (Fin m) ℝ) (BM : Matrix (Fin p) (Fin p) ℝ) (hspec : ∀ z : ℂ,
    Polynomial.aeval z H.charpoly = 0 → ∀ μ : ℂ, ∀ v : Fin p → ℂ, v ≠ 0 → (S.map (algebraMap ℝ
    ℂ) - z • BM.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → μ.re < 0) : ((1 : Matrix (Fin m) (Fin m) ℝ)
    ⊗ₖ S - H ⊗ₖ BM).IsHurwitzStable := by
  classical
  let K_mat := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ S - H ⊗ₖ BM
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro μ w hw hmw
  let S_ℂ := S.map (algebraMap ℝ ℂ); let H_ℂ := H.map (algebraMap ℝ ℂ)
  let BM_ℂ := BM.map (algebraMap ℝ ℂ)
  let W : Matrix (Fin p) (Fin m) ℂ := Matrix.of fun a i ↦ w (i, a)
  have hW_ne : W ≠ 0 := fun h0 ↦ hw (by ext ⟨i, a⟩; exact congr_fun (congr_fun h0 a) i)
  have hW_eq : S_ℂ * W - BM_ℂ * W * H_ℂᵀ = μ • W := by
    ext a i
    have hlhs : ((K_mat.map (algebraMap ℝ ℂ)) *ᵥ w) (i, a) = (S_ℂ * W - BM_ℂ * W * H_ℂᵀ) a i := by
      change (∑ jb : Fin m × Fin p,
        ((algebraMap ℝ ℂ) (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ S - H ⊗ₖ BM) (i, a) jb)) * w jb) =
        (∑ b, S_ℂ a b * W b i) - ∑ j, (∑ b, BM_ℂ a b * W b j) * H_ℂ i j
      rw [Fintype.sum_prod_type]; simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply,
        map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
      congr 1
      · rw [Finset.sum_eq_single i]; · simp [S_ℂ, W]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by simp [H_ℂ, BM_ℂ, W]; ring
    rw [← hlhs, congr_fun hmw (i, a)]; rfl
  let T : Module.End ℂ (Fin m → ℂ) := Matrix.mulVecLin H_ℂᵀ
  have hSylv (u : Fin m → ℂ) : S_ℂ *ᵥ (W *ᵥ u) - BM_ℂ *ᵥ (W *ᵥ (T u)) = μ • (W *ᵥ u) := by
    have h := congrArg (· *ᵥ u) hW_eq
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at h
  let N : Submodule ℂ (Fin m → ℂ) :=
    { carrier := {u | ∀ k : ℕ, W *ᵥ ((T ^ k) u) = 0}, zero_mem' := fun _ ↦ by simp
      add_mem' := fun {u₁ u₂} h₁ h₂ k ↦ by rw [map_add, Matrix.mulVec_add, h₁ k, h₂ k, add_zero]
      smul_mem' := fun c {u} hu k ↦ by rw [map_smul, Matrix.mulVec_smul, hu k, smul_zero] }
  have hN_inv (u : Fin m → ℂ) (hu : u ∈ N) : T u ∈ N := fun k ↦ by
    rw [← mul_apply_eq_comp, ← pow_succ]; exact hu (k + 1)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin m → ℂ, u₀ ∉ N := by
    by_contra! hall; apply hW_ne; ext a i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hall (Pi.single i 1) 0) a
  have hquot_nontriv : Nontrivial ((Fin m → ℂ) ⧸ N) :=
    ⟨⟨0, Submodule.Quotient.mk u₀, fun h ↦ hu₀ ((Submodule.Quotient.mk_eq_zero N).mp h.symm)⟩⟩
  obtain ⟨z, hz_eig⟩ := Module.End.exists_eigenvalue (Submodule.mapQ N N T hN_inv)
  obtain ⟨q, hq_mem, hq_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hz_eig)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective N q
  have hu_not_N : u ∉ N := fun hu ↦ hq_ne ((Submodule.Quotient.mk_eq_zero N).mpr hu)
  have hTu_sub : T u - z • u ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul]
    exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hq_mem)
  have hz_char : Polynomial.aeval z H.charpoly = 0 := by
    let f : Module.End ℂ (Fin m → ℂ) := T - z • LinearMap.id
    have hf_not_inj : ¬ Function.Injective f := fun hinj ↦ by
      let fN : N →ₗ[ℂ] N := f.restrict fun x hx ↦ N.sub_mem (hN_inv x hx) (N.smul_mem z hx)
      have hfN_inj : Function.Injective fN := fun x y hxy ↦
        Subtype.ext (hinj (congrArg Subtype.val hxy))
      obtain ⟨n, hn⟩ := (LinearMap.injective_iff_surjective.mp hfN_inj) ⟨f u, hTu_sub⟩
      exact hu_not_N (hinj (congrArg Subtype.val hn) ▸ n.2)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hf_not_inj; push Not at hf_not_inj
    obtain ⟨y, hy0, hy_ne⟩ := hf_not_inj
    have hy_eq : H_ℂᵀ *ᵥ y = z • y := by
      have hk := LinearMap.mem_ker.mp hy0
      simp only [f, T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        Matrix.mulVecLin_apply] at hk
      exact sub_eq_zero.mp hk
    rw [show Polynomial.aeval z H.charpoly = (H_ℂᵀ).charpoly.eval z by
      rw [show H_ℂᵀ = (Hᵀ).map (algebraMap ℝ ℂ) by ext i j; rfl, Matrix.charpoly_map,
        Polynomial.eval_map_algebraMap, Matrix.charpoly_transpose],
      Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨y, hy_ne, by simp [Matrix.sub_mulVec, Matrix.scalar_apply, hy_eq]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, W *ᵥ ((T ^ k) u) ≠ 0 := by by_contra! hall; exact hu_not_N hall
  let uk := (T ^ k) u; let v := W *ᵥ uk
  have hTuk : W *ᵥ (T uk) = z • v := by
    have h0 : W *ᵥ (T uk - z • uk) = 0 := by
      rw [show T uk - z • uk = (T ^ k) (T u - z • u) by
        rw [map_sub, map_smul, ← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]]
      exact hTu_sub k
    rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
  have hs := hSylv uk
  rw [hTuk, Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec] at hs
  exact hspec z hz_char μ v hk hs
/-- Positive lower bound $\lambda^* > 0$ on the real parts of eigenvalues of $H$ when $-H$ is
Hurwitz stable. -/
theorem exists_pos_le_re_of_neg_isHurwitzStable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : (-H).IsHurwitzStable) : ∃ lam_star : ℝ, 0 < lam_star ∧
    ∀ z : ℂ, Polynomial.aeval z H.charpoly = 0 → lam_star ≤ z.re := by
  classical
  let P_ℂ : Polynomial ℂ := H.charpoly.map (algebraMap ℝ ℂ)
  have hP_ne : P_ℂ ≠ 0 := (H.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  let R : Finset ℂ := P_ℂ.roots.toFinset
  have hmem (z : ℂ) : z ∈ R ↔ Polynomial.aeval z H.charpoly = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
  have hpos_root (z : ℂ) (hz : Polynomial.aeval z H.charpoly = 0) : 0 < z.re := by
    have heval : (H.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
      rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at heval
    obtain ⟨v, hv, hmv⟩ := heval
    have hsub : (Matrix.scalar (Fin m) z - H.map (algebraMap ℝ ℂ)) *ᵥ v =
        z • v - (H.map (algebraMap ℝ ℂ)) *ᵥ v := by simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    have hmv' : (H.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := (sub_eq_zero.mp (hsub ▸ hmv)).symm
    have hneg : ((-H).map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      rw [show (-H).map (algebraMap ℝ ℂ) = -(H.map (algebraMap ℝ ℂ)) by ext i j; simp,
        Matrix.neg_mulVec, hmv', neg_smul]
    simpa using (Matrix.isHurwitzStable_iff_forall_eigenvector (-H)).mp hH (-z) v hv hneg
  by_cases hR : R.Nonempty
  · exact ⟨R.inf' hR Complex.re,
      (Finset.lt_inf'_iff hR).mpr fun z hz ↦ hpos_root z ((hmem z).mp hz),
      fun z hz ↦ Finset.inf'_le Complex.re ((hmem z).mpr hz)⟩
  · exact ⟨1, zero_lt_one, fun z hz ↦ (hR ⟨z, (hmem z).mpr hz⟩).elim⟩
private lemma complex_hermitian_quad_re {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℂ) :
    (star v ⬝ᵥ ((X.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
      ((fun i ↦ (v i).re) ⬝ᵥ (X *ᵥ fun i ↦ (v i).re)) +
        ((fun i ↦ (v i).im) ⬝ᵥ (X *ᵥ fun i ↦ (v i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.star_apply, Matrix.map_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
private lemma complex_symm_quad_im_eq_zero {p : ℕ} {X : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.IsSymm) (v : Fin p → ℂ) : (star v ⬝ᵥ ((X.map (algebraMap ℝ ℂ)) *ᵥ v)).im = 0 := by
  have hH : (X.map (algebraMap ℝ ℂ)).IsHermitian := by
    ext i j; simp [show X j i = X i j from congr_fun (congr_fun hX.eq i) j]
  simpa using hH.im_star_dotProduct_mulVec_self v
/-- Algebraic Riccati controller criterion: if $G \succ 0$ solves
$S^\top G + G S - \lambda^* G B B^\top G + \varepsilon I = 0$ with $\varepsilon > 0$ and every
eigenvalue $z$ of $H$ satisfies $\lambda^* \le \mathrm{Re}(z)$, then $M = \frac{1}{2} B^\top G$
renders $I_m \otimes S - H \otimes (B M)$ Hurwitz stable. -/
theorem isHurwitzStable_kronecker_of_riccati {m p d : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin d) ℝ} {H : Matrix (Fin m) (Fin m) ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin d) (Fin p) ℝ} {lam_star ε : ℝ}
    (hH_re : ∀ z : ℂ, Polynomial.aeval z H.charpoly = 0 → lam_star ≤ z.re)
    (hG : G.PosDef) (hε : 0 < ε)
    (hricc : Sᵀ * G + G * S - lam_star • (G * B * Bᵀ * G) + ε • 1 = 0)
    (hM : M = (1 / 2 : ℝ) • (Bᵀ * G)) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ S - H ⊗ₖ (B * M)).IsHurwitzStable := by
  refine isHurwitzStable_kronecker_sub_of_eigenvalues S H (B * M) fun z hz μ v hv hmv ↦ ?_
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, hG.isHermitian.eq]
  let P_mat : Matrix (Fin p) (Fin p) ℝ := G * B * Bᵀ * G
  have hP_symm : P_mat.IsSymm := by
    rw [Matrix.IsSymm]; simp [P_mat, Matrix.transpose_mul, hG_symm.eq, Matrix.mul_assoc]
  let vre : Fin p → ℝ := fun i ↦ (v i).re; let vim : Fin p → ℝ := fun i ↦ (v i).im
  let Qr : Matrix (Fin p) (Fin p) ℝ → ℝ := fun X ↦ (vre ⬝ᵥ (X *ᵥ vre)) + (vim ⬝ᵥ (X *ᵥ vim))
  let G_ℂ := G.map (algebraMap ℝ ℂ)
  have hpair := congrArg (fun y ↦ (star v ⬝ᵥ (G_ℂ *ᵥ y)).re) hmv
  have hrhs : (star v ⬝ᵥ (G_ℂ *ᵥ (μ • v))).re = μ.re * Qr G := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      complex_symm_quad_im_eq_zero hG_symm v, mul_zero, sub_zero, complex_hermitian_quad_re G v]
  have hGBM : G * (B * M) = (1 / 2 : ℝ) • P_mat := by
    rw [hM, Matrix.mul_smul, Matrix.mul_smul]; simp [P_mat, Matrix.mul_assoc]
  have hlhs : 2 * (star v ⬝ᵥ (G_ℂ *ᵥ ((S.map (algebraMap ℝ ℂ) -
      z • (B * M).map (algebraMap ℝ ℂ)) *ᵥ v))).re = Qr (Sᵀ * G + G * S) - z.re * Qr P_mat := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub, Complex.sub_re,
      Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      show G_ℂ *ᵥ (S.map (algebraMap ℝ ℂ) *ᵥ v) = (G * S).map (algebraMap ℝ ℂ) *ᵥ v by
        rw [Matrix.map_mul, Matrix.mulVec_mulVec],
      complex_hermitian_quad_re (G * S) v,
      show G_ℂ *ᵥ ((B * M).map (algebraMap ℝ ℂ) *ᵥ v) =
          (1 / 2 : ℂ) • (P_mat.map (algebraMap ℝ ℂ) *ᵥ v) by
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hGBM]
        ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc],
      dotProduct_smul, smul_eq_mul, ← mul_assoc, Complex.mul_re,
      complex_symm_quad_im_eq_zero hP_symm v, complex_hermitian_quad_re P_mat v]
    have hdot {X : Matrix (Fin p) (Fin p) ℝ} (u : Fin p → ℝ) :
        u ⬝ᵥ (Xᵀ *ᵥ u) = u ⬝ᵥ (X *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hsym_GS : Qr (Sᵀ * G + G * S) = 2 * Qr (G * S) := by
      dsimp [Qr]; simp only [Matrix.add_mulVec, dotProduct_add]
      rw [show Sᵀ * G = (G * S)ᵀ by rw [Matrix.transpose_mul, hG_symm.eq], hdot vre, hdot vim]
      ring
    simp [Complex.mul_re, Complex.mul_im]; linarith
  have hQr_ricc : Qr (Sᵀ * G + G * S) = lam_star * Qr P_mat - ε * Qr 1 := by
    rw [show Sᵀ * G + G * S = lam_star • P_mat - ε • 1 by
      rw [← sub_add_cancel (Sᵀ * G + G * S) (lam_star • P_mat),
        eq_neg_of_add_eq_zero_left hricc]; abel]
    dsimp [Qr]; simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; ring
  have hQr_P_nonneg : 0 ≤ Qr P_mat := by
    have hpsd (u : Fin p → ℝ) : 0 ≤ u ⬝ᵥ (P_mat *ᵥ u) := by
      let y := Bᵀ *ᵥ (G *ᵥ u)
      rw [show P_mat *ᵥ u = G *ᵥ (B *ᵥ y) by
        rw [show P_mat = G * (B * (Bᵀ * G)) by simp [P_mat, Matrix.mul_assoc]]
        simp only [y, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, ← hG_symm.eq, Matrix.vecMul_transpose,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact add_nonneg (hpsd vre) (hpsd vim)
  have hne_re_im : vre ≠ 0 ∨ vim ≠ 0 := by
    by_contra! hboth; apply hv; ext i
    exact Complex.ext (by simpa using congr_fun hboth.1 i) (by simpa using congr_fun hboth.2 i)
  have hQr_pos {X : Matrix (Fin p) (Fin p) ℝ}
      (hX : ∀ u : Fin p → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (X *ᵥ u)) : 0 < Qr X := by
    have hnn (u : Fin p → ℝ) : 0 ≤ u ⬝ᵥ (X *ᵥ u) := by
      by_cases hu : u = 0; · simp [hu]
      · exact (hX u hu).le
    rcases hne_re_im with h | h; · linarith [hX vre h, hnn vim]
    · linarith [hX vim h, hnn vre]
  have hQr_one_pos : 0 < Qr 1 := hQr_pos fun u hu ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu; simp only [Matrix.one_mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀))
  have hQr_G_pos : 0 < Qr G := hQr_pos fun _ hu ↦ hG.dotProduct_mulVec_pos hu
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hH_re z hz)) hQr_P_nonneg,
    mul_pos hε hQr_one_pos]

end Papers.arxiv_2108_06719
