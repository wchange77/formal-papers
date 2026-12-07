module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kit Ian Kou, Yong-Hui Xia, "Linear
   Quaternion Differential Equations: Basic Theory and Fundamental Results", arXiv:1510.02224,
   https://arxiv.org/abs/1510.02224. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Exponential Calculus, Jordan Blocks, and Spectral Triangularization

This module develops the analytic and spectral foundations for constant-coefficient linear
quaternion differential equations over Hamilton's division ring $\mathbb{H}$ of real quaternions
under standard Lean axioms.

First, we establish the calculus of $\exp : \mathbb{H} \to \mathbb{H}$ and
$\exp : M_n(\mathbb{H}) \to M_n(\mathbb{H})$: power-series expansions (extending
`NormedSpace.exp_eq_tsum`), commuting addition laws (`NormedSpace.exp_add_of_commute` and
`Matrix.exp_add_of_commute`), Euler's formula (`Quaternion.exp_eq`) and the $2\pi\mathbb{Z}$
characterization of $\exp(q) = 1$, the noncommutative power derivative
$\frac{\mathrm{d}}{\mathrm{d}t} q(t)^n = \sum_{j=0}^{n-1} q(t)^j q'(t) q(t)^{n-1-j}$, the
commuting chain rule $\frac{\mathrm{d}}{\mathrm{d}t} \exp(A(t)) = \exp(A(t)) A'(t)$ in any real
Banach algebra whenever $[A(t), A'(t)] = 0$, and absolute and compact-interval uniform convergence
of the matrix exponential series.

Second, we formalize diagonal and Jordan-block matrix exponentials
$\exp(t\,\mathrm{diag}(d)) = \mathrm{diag}(\exp(t d_i))$ and
$\exp(t J_k(\lambda)) = \mathrm{diag}(\exp(t \lambda)) \sum_{m=0}^{k-1} \frac{t^m}{m!} N_k^m$,
together with $2 \times 2$ non-commuting splitting witnesses showing why additive Jordan splitting
fails when distinct imaginary quaternion units appear on the diagonal.

Third, we establish the right-eigenvalue spectral theory of quaternionic matrices: quaternion
conjugacy closure of $\sigma_{\mathrm{R}}(A)$, matrix-similarity invariance, right-eigenmode
exponential trajectories $\frac{\mathrm{d}}{\mathrm{d}t}(q \exp(t\mu)) = A(q \exp(t\mu))$,
Baker's right-linear independence theorem for right eigenvectors with pairwise non-similar
eigenvalues over any division ring, characterization of right eigenvalues of upper and lower
triangular quaternionic matrices as similarity orbits of diagonal entries, and Brenner's unitary
Schur triangularization theorem $U^* A U$ over $\mathrm{U}_n(\mathbb{H})$.

## Main declarations

* `exp_quat_eq_tsum`, `exp_quat_add_of_commute`, `exp_quat_euler`, `exp_quat_eq_one_iff`,
  `exp_quat_eq_one_iff_nat`: power-series, addition, Euler, and kernel formulas for $\exp$ on
  `ℍ[ℝ]`.
* `hasDerivAt_pow_noncomm`, `hasDerivWithinAt_pow_noncomm`, `hasDerivAt_quat_pow_of_commute`,
  `exists_real_quat_fun_deriv_pow_ne_missing_chain_factor`, `hasDerivAt_exp_of_commute`,
  `hasDerivAt_exp_quat_of_commute`, `hasDerivAt_exp_smul_quat`: noncommutative power derivatives,
  commuting chain rules for $q(t)^n$ and $\exp(q(t))$, and a counterexample to omitting $q'(t)$.
* `exp_quatMatrix_eq_tsum`, `summable_entrywise_norm_expSeries_quatMatrix`,
  `summable_opNorm_expSeries_quatMatrix`, `tendstoUniformlyOn_expSeries_quatMatrix`,
  `exp_quatMatrix_add_of_commute`, `hasDerivAt_exp_quatMatrix_of_commute`: matrix exponential
  series, absolute and compact-interval uniform convergence, addition law, and commuting chain
  rule.
* `exp_smul_diagonal_quat`, `quatSuperdiagShift`, `quatJordanBlockTwo`, `quatJordanBlock`,
  `exp_smul_quatSuperdiagShift`, `exp_smul_quatJordanBlockTwo`, `exp_smul_quatJordanBlock`,
  `not_commute_diag_ij_smul_imK_quatSuperdiagShift`, `not_commute_diag_ij_quatSuperdiagShift`:
  diagonal and Jordan matrix exponentials and non-commuting splitting obstructions.
* `IsQuatMatSimilar`, `hasDerivAt_rightEigenpair_exp`, `mem_rightEigenvalues_conj_quat`,
  `linearIndependent_rightEigenpairs_divRing`,
  `linearIndependent_rightEigenpairs_of_pairwise_not_similar`,
  `eq_zero_of_rightEigenpairs_not_similar_two`, `mem_rightEigenvalues_iff_of_isUpperTriangular`,
  `diag_mem_rightEigenvalues_of_isUpperTriangular`,
  `mem_rightEigenvalues_iff_of_isLowerTriangular`, `rightEigenvalues_eq_of_isQuatMatSimilar`,
  `exists_unitary_conjTranspose_mul_mul_isUpperTriangular`: similarity, Baker's eigenvector
  independence, triangular characteristic roots, and Brenner's unitary triangularization.

## Source correspondence

* Section 5 (`QDE1-2017-9-1-PRE.tex`, lines 1551–1809):
  - Quaternion exponential and unit kernel (lines 1553–1569): `exp_quat_eq_tsum`,
    `exp_quat_add_of_commute`, `exp_quat_euler`, `exp_quat_eq_one_iff`, `exp_quat_eq_one_iff_nat`
    (extending `NormedSpace.exp_eq_tsum`, `NormedSpace.exp_add_of_commute`, `Quaternion.exp_eq`).
  - Eq. (5.1) and Remark 5.1 (lines 1570–1583):
    `hasDerivAt_pow_noncomm`, `hasDerivWithinAt_pow_noncomm`, `hasDerivAt_quat_pow_of_commute`,
    `exists_real_quat_fun_deriv_pow_ne_missing_chain_factor`.
  - Proposition 5.2 and Remark 5.3 (lines 1585–1764):
    `hasDerivAt_exp_of_commute`, `hasDerivWithinAt_exp_of_commute`,
    `hasDerivAt_exp_quat_of_commute`, `hasDerivWithinAt_exp_quat_of_commute`,
    `hasDerivAt_exp_smul_quat`.
  - Propositions 5.4–5.6 (lines 1767–1809):
    `exp_quatMatrix_eq_tsum`, `summable_entrywise_norm_expSeries_quatMatrix`,
    `tendstoUniformlyOn_expSeries_quatMatrix`, `exp_quatMatrix_add_of_commute`,
    `hasDerivAt_exp_quatMatrix_of_commute` (bridging `Matrix.exp_add_of_commute`).
* Section 6.1 (`QDE1-2017-9-1-PRE.tex`, lines 2098–2416): Theorem 6.1 (`exp_smul_diagonal_quat`,
  bridging `Matrix.exp_diagonal`), Theorems 6.2–6.3 (`quatSuperdiagShift`, `quatJordanBlockTwo`,
  `quatJordanBlock`, `exp_smul_quatJordanBlockTwo`, `exp_smul_quatJordanBlock`), and splitting
  obstructions (`not_commute_diag_ij_smul_imK_quatSuperdiagShift`,
  `not_commute_diag_ij_quatSuperdiagShift`).
* Section 6.2 (`QDE1-2017-9-1-PRE.tex`, lines 2418–2537): right eigenmodes, similarity, and
  Remark 6.4 (`IsQuatMatSimilar`, `hasDerivAt_rightEigenpair_exp`,
  `mem_rightEigenvalues_conj_quat` bridging `Matrix.IsRightEigenpair.smul_right`), Lemma 6.6
  (`linearIndependent_rightEigenpairs_divRing`,
  `linearIndependent_rightEigenpairs_of_pairwise_not_similar`,
  `eq_zero_of_rightEigenpairs_not_similar_two`), and Lemmas 6.8–6.11
  (`mem_rightEigenvalues_iff_of_isUpperTriangular`,
  `diag_mem_rightEigenvalues_of_isUpperTriangular`, `rightEigenvalues_eq_of_isQuatMatSimilar`,
  `exists_unitary_conjTranspose_mul_mul_isUpperTriangular`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the full list of Section 5–6 statement
discrepancies and typographical notes, including:
* In Remark 5.1, Eq. (5.2) (`QDE1-2017-9-1-PRE.tex`, lines 1577–1583, `arXiv:1510.02224`), the
  displayed formula writes $[q^n(t)]' = n q^{n-1}(t)$, omitting the chain-rule derivative factor
  $q'(t)$ (included on line 1607). For the constant real-valued quaternion function $q(t) = 1$ at
  $n = 2$, $t = 0$, $q(0)$ and $q'(0) = 0$ commute, $[q^2(t)]'|_{t=0} = 0$, whereas
  $2 q(0)^1 = 2 \neq 0$ (`exists_real_quat_fun_deriv_pow_ne_missing_chain_factor`); the repaired
  statement with factor $q'(t)$ is proved in `hasDerivAt_quat_pow_of_commute`.
* In Proposition 5.4 (`QDE1-2017-9-1-PRE.tex`, lines 1777 and 1790, `arXiv:1510.02224`), the inline
  sum writes $\exp(At) = \sum_{n=0}^{\infty} \frac{A^n}{n!}$ as a typographical slip for
  $\sum_{n=0}^{\infty} \frac{(At)^n}{n!}$ (written explicitly on lines 1773 and 1788).
-/

public section

open scoped Quaternion Matrix Topology Nat

namespace Papers.arxiv_1510_02224

/-! ### Quaternion exponential calculus -/

section QuatExpCalculus

/-- Power-series expansion of the quaternion exponential
$\exp(q) = \sum_{n=0}^{\infty} (n!)^{-1} q^n$ over $\mathbb{R}$. -/
theorem exp_quat_eq_tsum (q : ℍ[ℝ]) :
    NormedSpace.exp q = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • q ^ n :=
  congr_fun (NormedSpace.exp_eq_tsum ℝ) q

/-- Addition formula for commuting quaternions: if $q r = r q$, then
$\exp(q + r) = \exp(q)\exp(r)$. -/
theorem exp_quat_add_of_commute {q r : ℍ[ℝ]} (h : Commute q r) :
    NormedSpace.exp (q + r) = NormedSpace.exp q * NormedSpace.exp r :=
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  NormedSpace.exp_add_of_commute h

/-- Euler's closed-form formula for the quaternion exponential in terms of $\mathrm{Re}(q)$ and
$\|\mathrm{Im}(q)\|$. -/
theorem exp_quat_euler (q : ℍ[ℝ]) :
    NormedSpace.exp q =
      NormedSpace.exp q.re • (↑(Real.cos ‖q.im‖) + (Real.sin ‖q.im‖ / ‖q.im‖) • q.im) :=
  Quaternion.exp_eq q

/-- A real quaternion satisfies $\exp(q) = 1$ if and only if $\mathrm{Re}(q) = 0$ and
$\|\mathrm{Im}(q)\| = 2 \pi k$ for some integer $k \in \mathbb{Z}$. -/
theorem exp_quat_eq_one_iff (q : ℍ[ℝ]) :
    NormedSpace.exp q = 1 ↔ q.re = 0 ∧ ∃ k : ℤ, ‖q.im‖ = 2 * Real.pi * k := by
  constructor
  · intro hexp
    have hnorm : ‖NormedSpace.exp q‖ = 1 := by rw [hexp, norm_one]
    rw [Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos q.re), Real.exp_eq_one_iff] at hnorm
    refine ⟨hnorm, ?_⟩
    have hre_exp : (NormedSpace.exp q).re = 1 := by rw [hexp]; rfl
    rw [Quaternion.re_exp, ← Real.exp_eq_exp_ℝ, hnorm, Real.exp_zero, one_mul,
      Quaternion.coe_zero, sub_zero] at hre_exp
    have hq_im : q = q.im := by simpa [hnorm] using (Quaternion.re_add_im q).symm
    rw [hq_im] at hre_exp
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff ‖q.im‖).mp hre_exp
    exact ⟨k, by linarith⟩
  · rintro ⟨hre, k, hk⟩
    rw [Quaternion.exp_eq, hre, NormedSpace.exp_zero, one_smul]
    have hcos : Real.cos ‖q.im‖ = 1 := (Real.cos_eq_one_iff ‖q.im‖).mpr ⟨k, by linarith⟩
    have hsin : Real.sin ‖q.im‖ = 0 := by
      rw [hk, show 2 * Real.pi * (k : ℝ) = (2 * k : ℤ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    simp [hcos, hsin]

/-- Nonnegative-integer period form of `exp_quat_eq_one_iff`: since $\|\mathrm{Im}(q)\| \ge 0$,
$\exp(q) = 1$ holds if and only if $\mathrm{Re}(q) = 0$ and $\|\mathrm{Im}(q)\| = 2 \pi k$ for some
$k \in \mathbb{N}$. -/
theorem exp_quat_eq_one_iff_nat (q : ℍ[ℝ]) :
    NormedSpace.exp q = 1 ↔ q.re = 0 ∧ ∃ k : ℕ, ‖q.im‖ = 2 * Real.pi * k := by
  rw [exp_quat_eq_one_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, by exact_mod_cast hk⟩⟩
  have hk_nonneg : 0 ≤ (k : ℝ) :=
    nonneg_of_mul_nonneg_right (hk ▸ norm_nonneg q.im) (by positivity)
  have hk_int : 0 ≤ k := by exact_mod_cast hk_nonneg
  lift k to ℕ using hk_int
  exact ⟨k, by exact_mod_cast hk⟩

/-- Noncommutative power differentiation within a set in any real normed algebra: if $q$ has
derivative $q'$ within $s$ at $t$, then $u \mapsto q(u)^n$ has derivative
$\sum_{j=0}^{n-1} q(t)^j q' q(t)^{n-1-j}$ within $s$ at $t$. -/
theorem hasDerivWithinAt_pow_noncomm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {q : ℝ → 𝔸} {q' : 𝔸} {s : Set ℝ} {t : ℝ} (hq : HasDerivWithinAt q q' s t) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ q u ^ n)
      (∑ j ∈ Finset.range n, q t ^ j * q' * q t ^ (n - 1 - j)) s t := by
  induction n with
  | zero => simpa using hasDerivWithinAt_const t s (1 : 𝔸)
  | succ n ih =>
    simp_rw [pow_succ]
    refine (ih.mul hq).congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ, mul_assoc]

/-- Noncommutative power differentiation in any real normed algebra: if $q$ has derivative $q'$ at
$t$, then $u \mapsto q(u)^n$ has derivative $\sum_{j=0}^{n-1} q(t)^j q' q(t)^{n-1-j}$ at $t$. -/
theorem hasDerivAt_pow_noncomm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {q : ℝ → 𝔸} {q' : 𝔸} {t : ℝ} (hq : HasDerivAt q q' t) (n : ℕ) :
    HasDerivAt (fun u ↦ q u ^ n)
      (∑ j ∈ Finset.range n, q t ^ j * q' * q t ^ (n - 1 - j)) t := by
  rw [← hasDerivWithinAt_univ] at hq ⊢
  exact hasDerivWithinAt_pow_noncomm hq n

/-- Specialization of `hasDerivWithinAt_pow_noncomm` to quaternion-valued curves
$q : \mathbb{R} \to \mathbb{H}$. -/
theorem hasDerivWithinAt_quat_pow_noncomm {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q q' s t) (n : ℕ) :
    HasDerivWithinAt (fun u ↦ q u ^ n)
      (∑ j ∈ Finset.range n, q t ^ j * q' * q t ^ (n - 1 - j)) s t :=
  hasDerivWithinAt_pow_noncomm hq n

/-- Specialization of `hasDerivAt_pow_noncomm` to quaternion-valued curves
$q : \mathbb{R} \to \mathbb{H}$. -/
theorem hasDerivAt_quat_pow_noncomm {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {t : ℝ}
    (hq : HasDerivAt q q' t) (n : ℕ) :
    HasDerivAt (fun u ↦ q u ^ n)
      (∑ j ∈ Finset.range n, q t ^ j * q' * q t ^ (n - 1 - j)) t :=
  hasDerivAt_pow_noncomm hq n

/-- Commuting power chain rule in any real normed algebra: if $q$ has derivative $q'$ at $t$ and
$q(t) q' = q' q(t)$, then $u \mapsto q(u)^n$ has derivative $n \cdot (q(t)^{n-1} q')$ at $t$. -/
theorem hasDerivAt_pow_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {q : ℝ → 𝔸} {q' : 𝔸} {t : ℝ} (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') (n : ℕ) :
    HasDerivAt (fun u ↦ q u ^ n) (n • (q t ^ (n - 1) * q')) t := by
  refine (hasDerivAt_pow_noncomm hq n).congr_deriv ?_
  have hterm : ∀ j ∈ Finset.range n,
      q t ^ j * q' * q t ^ (n - 1 - j) = q t ^ (n - 1) * q' := fun j hj ↦ by
    have hjn : j < n := Finset.mem_range.mp hj
    rw [mul_assoc, (hcomm.symm.pow_right (n - 1 - j)).eq, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le (Nat.le_sub_one_of_lt hjn)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

/-- Commuting power chain rule for quaternion-valued curves $q : \mathbb{R} \to \mathbb{H}$: when
$q(t)$ commutes with $q'(t)$, $\frac{\mathrm{d}}{\mathrm{d}t} q(t)^n = n q(t)^{n-1} q'(t)$. -/
theorem hasDerivAt_quat_pow_of_commute {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {t : ℝ}
    (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') (n : ℕ) :
    HasDerivAt (fun u ↦ q u ^ n) (n • (q t ^ (n - 1) * q')) t :=
  hasDerivAt_pow_of_commute hq hcomm n

/-- Counterexample witnessing that omitting the chain-rule factor $q'(t)$ in the commuting power
derivative fails even for smooth real-valued quaternion functions: for the constant curve
$q(t) = 1$, $q(0)$ commutes with $q'(0) = 0$, while
$\left.\frac{\mathrm{d}}{\mathrm{d}t} q(t)^2\right|_{t=0} = 0 \neq 2 q(0)^1$. -/
theorem exists_real_quat_fun_deriv_pow_ne_missing_chain_factor :
    ∃ q : ℝ → ℍ[ℝ],
      (∀ t, (q t).im = 0) ∧ Differentiable ℝ q ∧ Commute (q 0) (deriv q 0) ∧
      deriv (fun s ↦ q s ^ 2) 0 ≠ (2 : ℕ) • q 0 ^ (2 - 1) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ Quaternion.im_one, differentiable_const 1, by simp [deriv_const], ?_⟩
  intro h
  have h0 : deriv (fun _ : ℝ ↦ (1 : ℍ[ℝ]) ^ 2) 0 = 0 := by simp [deriv_const]
  rw [h0] at h
  have hre := congrArg QuaternionAlgebra.re h
  simp [two_smul] at hre
  norm_num at hre

/-- In any topological ring, if $x$ commutes with $v$, then $\exp(x)$ commutes with $v$. -/
private theorem commute_exp_of_commute {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [T2Space 𝔸] {x v : 𝔸} (h : Commute x v) :
    Commute (NormedSpace.exp x) v :=
  h.exp_left

/-- Fréchet derivative evaluation of `NormedSpace.exp` along a commuting tangent vector in a real
Banach algebra: if `Commute x v`, then `fderiv ℝ NormedSpace.exp x v = NormedSpace.exp x * v`. -/
theorem fderiv_exp_apply_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {x v : 𝔸} (h : Commute x v) :
    fderiv ℝ NormedSpace.exp x v = NormedSpace.exp x * v := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  let g : ℝ → 𝔸 := fun s ↦ NormedSpace.exp (x + s • v)
  have hg_eq : g = fun s ↦ NormedSpace.exp x * NormedSpace.exp (s • v) :=
    funext fun s ↦ NormedSpace.exp_add_of_commute (h.smul_right s)
  have hd₁ : HasDerivAt g (NormedSpace.exp x * v) 0 := by
    rw [hg_eq]
    simpa [zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) v (0 : ℝ)).const_mul (NormedSpace.exp x)
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hexp : HasFDerivAt NormedSpace.exp (fderiv ℝ NormedSpace.exp x) (x + (0 : ℝ) • v) := by
    rw [hx0]; exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).differentiableAt.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hexp.comp_hasDerivAt (0 : ℝ) hlin).unique hd₁

/-- Commuting chain rule for `NormedSpace.exp` within a set in any real Banach algebra: if $q$ has
derivative $q'$ within $s$ at $t$ and $q(t)$ commutes with $q'$, then $u \mapsto \exp(q(u))$ has
derivative $\exp(q(t)) q'$ within $s$ at $t$. -/
theorem hasDerivWithinAt_exp_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {q : ℝ → 𝔸} {q' : 𝔸} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q q' s t) (hcomm : Commute (q t) q') :
    HasDerivWithinAt (fun u ↦ NormedSpace.exp (q u)) (NormedSpace.exp (q t) * q') s t :=
  ((NormedSpace.exp_analytic (𝕂 := ℝ) (q t)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt
    t hq).congr_deriv (fderiv_exp_apply_of_commute hcomm)

/-- Commuting chain rule for `NormedSpace.exp` in any real Banach algebra: if $q$ has derivative
$q'$ at $t$ and $q(t)$ commutes with $q'$, then $u \mapsto \exp(q(u))$ has derivative
$\exp(q(t)) q'$ at $t$. -/
theorem hasDerivAt_exp_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {q : ℝ → 𝔸} {q' : 𝔸} {t : ℝ}
    (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') :
    HasDerivAt (fun u ↦ NormedSpace.exp (q u)) (NormedSpace.exp (q t) * q') t := by
  rw [← hasDerivWithinAt_univ] at hq ⊢
  exact hasDerivWithinAt_exp_of_commute hq hcomm

/-- Left-multiplied form of `hasDerivAt_exp_of_commute` in any real Banach algebra: when $q(t)$
commutes with $q'$, $u \mapsto \exp(q(u))$ also has derivative $q' \exp(q(t))$ at $t$. -/
theorem hasDerivAt_exp_of_commute' {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {q : ℝ → 𝔸} {q' : 𝔸} {t : ℝ}
    (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') :
    HasDerivAt (fun u ↦ NormedSpace.exp (q u)) (q' * NormedSpace.exp (q t)) t :=
  (hasDerivAt_exp_of_commute hq hcomm).congr_deriv (commute_exp_of_commute hcomm).eq

/-- Commuting chain rule for the quaternion exponential within a set: if $q : \mathbb{R} \to
\mathbb{H}$ has derivative $q'$ within $s$ at $t$ and $q(t) q' = q' q(t)$, then
$u \mapsto \exp(q(u))$ has derivative $\exp(q(t)) q'$ within $s$ at $t$. -/
theorem hasDerivWithinAt_exp_quat_of_commute {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q q' s t) (hcomm : Commute (q t) q') :
    HasDerivWithinAt (fun u ↦ NormedSpace.exp (q u)) (NormedSpace.exp (q t) * q') s t :=
  hasDerivWithinAt_exp_of_commute hq hcomm

/-- Commuting chain rule for the quaternion exponential: if $q : \mathbb{R} \to \mathbb{H}$ has
derivative $q'$ at $t$ and $q(t) q' = q' q(t)$, then $u \mapsto \exp(q(u))$ has derivative
$\exp(q(t)) q'$ at $t$. -/
theorem hasDerivAt_exp_quat_of_commute {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {t : ℝ}
    (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') :
    HasDerivAt (fun u ↦ NormedSpace.exp (q u)) (NormedSpace.exp (q t) * q') t :=
  hasDerivAt_exp_of_commute hq hcomm

/-- Left-multiplied form of `hasDerivAt_exp_quat_of_commute`: when $q(t) q' = q' q(t)$,
$u \mapsto \exp(q(u))$ has derivative $q' \exp(q(t))$ at $t$. -/
theorem hasDerivAt_exp_quat_of_commute' {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} {t : ℝ}
    (hq : HasDerivAt q q' t) (hcomm : Commute (q t) q') :
    HasDerivAt (fun u ↦ NormedSpace.exp (q u)) (q' * NormedSpace.exp (q t)) t :=
  hasDerivAt_exp_of_commute' hq hcomm

/-- Derivative of the linear quaternion exponential $t \mapsto \exp(t q)$ for a constant quaternion
$q \in \mathbb{H}$. -/
theorem hasDerivAt_exp_smul_quat (q : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • q)) (NormedSpace.exp (t • q) * q) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) q t

/-- Left-multiplied derivative of the linear quaternion exponential $t \mapsto \exp(t q)$. -/
theorem hasDerivAt_exp_smul_quat' (q : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • q)) (q * NormedSpace.exp (t • q)) t :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) q t

end QuatExpCalculus

/-! ### Quaternionic matrix exponential calculus -/

section QuatMatrixExpCalculus

/-- Power-series expansion of the quaternionic matrix exponential
$\exp(A) = \sum_{k=0}^{\infty} (k!)^{-1} A^k$. -/
theorem exp_quatMatrix_eq_tsum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
  open scoped Matrix.Norms.Operator in
  congr_fun (NormedSpace.exp_eq_tsum ℝ) A

/-- Specialization of `exp_quatMatrix_eq_tsum` to $2 \times 2$ quaternionic matrices. -/
theorem exp_quatMatrix_fin_two_eq_tsum (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
  exp_quatMatrix_eq_tsum A

/-- Time-scaled power-series expansion of the quaternionic matrix exponential
$\exp(t A) = \sum_{k=0}^{\infty} ((k!)^{-1} t^k) A^k$. -/
theorem exp_smul_quatMatrix_eq_tsum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • A) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • A ^ k := by
  rw [exp_quatMatrix_eq_tsum]
  exact tsum_congr fun k ↦ by rw [smul_pow, smul_smul]

/-- Specialization of `exp_smul_quatMatrix_eq_tsum` to $2 \times 2$ quaternionic matrices. -/
theorem exp_smul_quatMatrix_fin_two_eq_tsum (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • A) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • A ^ k :=
  exp_smul_quatMatrix_eq_tsum A t

/-- Absolute convergence of the quaternionic matrix exponential series in the $\ell_\infty$
operator norm. -/
theorem summable_opNorm_expSeries_quatMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    open scoped Matrix.Norms.Operator in
    Summable (fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹) • A ^ k‖) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A

/-- Absolute convergence of the quaternionic matrix exponential series in the entrywise sum norm
$\sum_{i,j} \|((k!)^{-1} A^k)_{i,j}\|$. -/
theorem summable_entrywise_norm_expSeries_quatMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    Summable (fun k : ℕ ↦ ∑ i : n, ∑ j : n, ‖(((k.factorial : ℝ)⁻¹) • A ^ k) i j‖) := by
  open scoped Matrix.Norms.Operator in
  have hsum : Summable (fun k : ℕ ↦ (Fintype.card n : ℝ) * ‖((k.factorial : ℝ)⁻¹) • A ^ k‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).mul_left (Fintype.card n : ℝ)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hsum
  have hrow : ∀ i : n,
      ∑ j : n, ‖(((k.factorial : ℝ)⁻¹) • A ^ k) i j‖ ≤ ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ := fun i ↦ by
    rw [Matrix.linfty_opNorm_def]
    have hle := Finset.le_sup (f := fun r : n ↦ ∑ j : n, ‖(((k.factorial : ℝ)⁻¹) • A ^ k) r j‖₊)
      (Finset.mem_univ i)
    simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle
  calc
    ∑ i : n, ∑ j : n, ‖(((k.factorial : ℝ)⁻¹) • A ^ k) i j‖
        ≤ ∑ _i : n, ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card n : ℝ) * ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform convergence of the partial sums $\sum_{k=0}^{N-1} \frac{t^k}{k!} A^k$ to
$t \mapsto \exp(t A)$ on every compact interval $[a, b] \subset \mathbb{R}$ (where the source
text's inline $\sum A^n / n!$ for $\exp(A t)$ stands for $\sum (A t)^n / n!$). -/
theorem tendstoUniformlyOn_expSeries_quatMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (a b : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * t ^ k) • A ^ k)
      (fun t : ℝ ↦ NormedSpace.exp (t • A))
      Filter.atTop (Set.Icc a b) := by
  open scoped Matrix.Norms.Operator in
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  let u : ℕ → ℝ := fun k ↦ ‖(1 : Matrix n n ℍ[ℝ])‖ * ((M * ‖A‖) ^ k / (k.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (M * ‖A‖)).mul_left _
  rw [funext (exp_smul_quatMatrix_eq_tsum A)]
  refine tendstoUniformlyOn_tsum_nat hu fun k t ht ↦ ?_
  have habs : |t| ≤ M := abs_le.mpr
    ⟨by linarith [ht.1, le_max_left |a| |b|, neg_abs_le a],
      by linarith [ht.2, le_max_right |a| |b|, le_abs_self b]⟩
  have hpow : ‖A ^ k‖ ≤ ‖(1 : Matrix n n ℍ[ℝ])‖ * ‖A‖ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖A ^ (k + 1)‖ = ‖A ^ k * A‖ := by rw [pow_succ]
        _ ≤ ‖A ^ k‖ * ‖A‖ := norm_mul_le _ _
        _ ≤ (‖(1 : Matrix n n ℍ[ℝ])‖ * ‖A‖ ^ k) * ‖A‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg A)
        _ = ‖(1 : Matrix n n ℍ[ℝ])‖ * ‖A‖ ^ (k + 1) := by rw [pow_succ, mul_assoc]
  calc
    ‖((k.factorial : ℝ)⁻¹ * t ^ k) • A ^ k‖
        = (k.factorial : ℝ)⁻¹ * |t| ^ k * ‖A ^ k‖ := by
          rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow]
    _ ≤ (k.factorial : ℝ)⁻¹ * M ^ k * (‖(1 : Matrix n n ℍ[ℝ])‖ * ‖A‖ ^ k) := by gcongr
    _ = u k := by simp only [u, mul_pow, div_eq_mul_inv]; ring

/-- Addition law for commuting quaternionic matrices: if $A B = B A$, then
$\exp(A + B) = \exp(A)\exp(B)$. -/
theorem exp_quatMatrix_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ]} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  Matrix.exp_add_of_commute A B h

/-- Specialization of `exp_quatMatrix_add_of_commute` to $2 \times 2$ quaternionic matrices. -/
theorem exp_quatMatrix_fin_two_add_of_commute {A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  exp_quatMatrix_add_of_commute h

/-- Commuting chain rule for the quaternionic matrix exponential within a set: if
$A : \mathbb{R} \to M_n(\mathbb{H})$ has derivative $A'$ within $s$ at $t$ and
$A(t) A' = A' A(t)$, then $u \mapsto \exp(A(u))$ has derivative $\exp(A(t)) A'$ within $s$ at
$t$. -/
theorem hasDerivWithinAt_exp_quatMatrix_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {A' : Matrix n n ℍ[ℝ]} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hcomm : Commute (A t) A') :
    HasDerivWithinAt (fun u ↦ NormedSpace.exp (A u)) (NormedSpace.exp (A t) * A') s t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivWithinAt_exp_of_commute hA hcomm

/-- Commuting chain rule for the quaternionic matrix exponential: if
$A : \mathbb{R} \to M_n(\mathbb{H})$ has derivative $A'$ at $t$ and $A(t) A' = A' A(t)$, then
$u \mapsto \exp(A(u))$ has derivative $\exp(A(t)) A'$ at $t$. -/
theorem hasDerivAt_exp_quatMatrix_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {A' : Matrix n n ℍ[ℝ]} {t : ℝ}
    (hA : HasDerivAt A A' t) (hcomm : Commute (A t) A') :
    HasDerivAt (fun u ↦ NormedSpace.exp (A u)) (NormedSpace.exp (A t) * A') t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_of_commute hA hcomm

/-- Left-multiplied form of `hasDerivAt_exp_quatMatrix_of_commute`: when $A(t)$ commutes with
$A'$, $u \mapsto \exp(A(u))$ has derivative $A' \exp(A(t))$ at $t$. -/
theorem hasDerivAt_exp_quatMatrix_of_commute' {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {A' : Matrix n n ℍ[ℝ]} {t : ℝ}
    (hA : HasDerivAt A A' t) (hcomm : Commute (A t) A') :
    HasDerivAt (fun u ↦ NormedSpace.exp (A u)) (A' * NormedSpace.exp (A t)) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_of_commute' hA hcomm

/-- Specialization of `hasDerivAt_exp_quatMatrix_of_commute` to $2 \times 2$ quaternionic
matrices. -/
theorem hasDerivAt_exp_quatMatrix_fin_two_of_commute
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {A' : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {t : ℝ}
    (hA : HasDerivAt A A' t) (hcomm : Commute (A t) A') :
    HasDerivAt (fun u ↦ NormedSpace.exp (A u)) (NormedSpace.exp (A t) * A') t :=
  hasDerivAt_exp_quatMatrix_of_commute hA hcomm

end QuatMatrixExpCalculus

/-! ### Diagonal and Jordan-block matrix exponentials -/

section JordanMatrixExp

/-- Exponential of a time-scaled diagonal quaternionic matrix:
$\exp(t\,\mathrm{diag}(d)) = \mathrm{diag}(\exp(t d_i))$. -/
theorem exp_smul_diagonal_quat {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ NormedSpace.exp (t • d i)) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  rfl

/-- Specialization of `exp_smul_diagonal_quat` to $2 \times 2$ diagonal quaternionic matrices. -/
theorem exp_smul_diagonal_quat_fin_two (d : Fin 2 → ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ NormedSpace.exp (t • d i)) :=
  exp_smul_diagonal_quat d t

/-- The $k \times k$ superdiagonal shift matrix $N_k \in M_k(\mathbb{H})$ with ones on the first
superdiagonal $i + 1 = j$ and zeros elsewhere. -/
def quatSuperdiagShift (k : ℕ) : Matrix (Fin k) (Fin k) ℍ[ℝ] :=
  Matrix.of fun i j : Fin k ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Defining formula for `quatSuperdiagShift`. -/
theorem quatSuperdiagShift_def (k : ℕ) :
    quatSuperdiagShift k = Matrix.of fun i j : Fin k ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 :=
  (rfl)

/-- Matrix entry formula for `quatSuperdiagShift`. -/
@[simp, grind =]
theorem quatSuperdiagShift_apply (k : ℕ) (i j : Fin k) :
    quatSuperdiagShift k i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 :=
  (rfl)

/-- The $2 \times 2$ quaternionic Jordan block $\begin{pmatrix} q & 1 \\ 0 & q \end{pmatrix}$. -/
def quatJordanBlockTwo (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then q else if i = 0 ∧ j = 1 then 1 else 0

/-- Defining formula for `quatJordanBlockTwo`. -/
theorem quatJordanBlockTwo_def (q : ℍ[ℝ]) :
    quatJordanBlockTwo q =
      Matrix.of fun i j : Fin 2 ↦ if i = j then q else if i = 0 ∧ j = 1 then 1 else 0 :=
  (rfl)

/-- Matrix entry formula for `quatJordanBlockTwo`. -/
@[simp, grind =]
theorem quatJordanBlockTwo_apply (q : ℍ[ℝ]) (i j : Fin 2) :
    quatJordanBlockTwo q i j = if i = j then q else if i = 0 ∧ j = 1 then 1 else 0 :=
  (rfl)

/-- The $k \times k$ quaternionic Jordan block $J_k(q) = \mathrm{diag}(q, \dots, q) + N_k$. -/
def quatJordanBlock (k : ℕ) (q : ℍ[ℝ]) : Matrix (Fin k) (Fin k) ℍ[ℝ] :=
  Matrix.diagonal (fun _ ↦ q) + quatSuperdiagShift k

/-- Defining formula for `quatJordanBlock`. -/
theorem quatJordanBlock_def (k : ℕ) (q : ℍ[ℝ]) :
    quatJordanBlock k q = Matrix.diagonal (fun _ ↦ q) + quatSuperdiagShift k :=
  (rfl)

/-- Matrix entry formula for `quatJordanBlock`. -/
@[simp, grind =]
theorem quatJordanBlock_apply (k : ℕ) (q : ℍ[ℝ]) (i j : Fin k) :
    quatJordanBlock k q i j =
      (if i = j then q else 0) + (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := by
  simp [quatJordanBlock, Matrix.diagonal_apply]

/-- `quatJordanBlockTwo q` coincides with the $k = 2$ specialization `quatJordanBlock 2 q`. -/
theorem quatJordanBlockTwo_eq_quatJordanBlock (q : ℍ[ℝ]) :
    quatJordanBlockTwo q = quatJordanBlock 2 q := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

/-- Entries of powers of `quatSuperdiagShift`: $(N_k^m)_{i,j} = 1$ if $i + m = j$ and $0$
otherwise. -/
@[simp, grind =]
theorem quatSuperdiagShift_pow_apply (k m : ℕ) (i j : Fin k) :
    (quatSuperdiagShift k ^ m) i j = if (i : ℕ) + m = (j : ℕ) then 1 else 0 := by
  induction m generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, quatSuperdiagShift_apply]
    by_cases hij : (i : ℕ) + (m + 1) = (j : ℕ)
    · rw [ite_eq_left hij]
      let r : Fin k := ⟨(i : ℕ) + m, by omega⟩
      rw [Finset.sum_eq_single r]
      · have hr1 : (r : ℕ) + 1 = (j : ℕ) := by simp [r]; omega
        simp [r, hr1]
      · intro s _ hsr
        simp [show (i : ℕ) + m ≠ (s : ℕ) from fun h ↦ hsr (Fin.ext h.symm)]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases his : (i : ℕ) + m = (s : ℕ)
      · simp [his, show (s : ℕ) + 1 ≠ (j : ℕ) by omega]
      · simp [his]

/-- Nilpotency of `quatSuperdiagShift k`: $N_k^m = 0$ for all $m \ge k$. -/
theorem quatSuperdiagShift_pow_eq_zero_of_le {k m : ℕ} (h : k ≤ m) :
    quatSuperdiagShift k ^ m = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [quatSuperdiagShift_pow_apply, Matrix.zero_apply]
  exact ite_eq_right (by have := j.isLt; omega)

/-- Any constant diagonal quaternionic matrix $\mathrm{diag}(q, \dots, q)$ commutes with
`quatSuperdiagShift k`. -/
theorem commute_diagonal_const_quatSuperdiagShift (k : ℕ) (q : ℍ[ℝ]) :
    Commute (Matrix.diagonal (fun _ : Fin k ↦ q)) (quatSuperdiagShift k) := by
  rw [Commute, SemiconjBy]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [quatSuperdiagShift_apply]
  split_ifs <;> simp

/-- Closed-form matrix exponential of `t • quatSuperdiagShift k`: upper triangular Toeplitz matrix
with $(i, j)$-entry $\frac{t^{j - i}}{(j - i)!}$ for $i \le j$. -/
theorem exp_smul_quatSuperdiagShift (k : ℕ) (t : ℝ) :
    NormedSpace.exp (t • quatSuperdiagShift k) =
      Matrix.of fun i j : Fin k ↦
        if (i : ℕ) ≤ (j : ℕ) then
          (((t ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ) : ℝ) : ℍ[ℝ]))
        else 0 := by
  rw [exp_smul_quatMatrix_eq_tsum, tsum_eq_sum (s := Finset.range k)]
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, quatSuperdiagShift_pow_apply, Matrix.of_apply]
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · rw [ite_eq_left hij]
      let m : ℕ := (j : ℕ) - (i : ℕ)
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left (Nat.add_sub_of_le hij), ← Algebra.algebraMap_eq_smul_one,
          Quaternion.algebraMap_def, div_eq_inv_mul]
      · intro r _ hrm; simp [show (i : ℕ) + r ≠ (j : ℕ) by omega]
      · intro hm; exact (hm (Finset.mem_range.mpr (by have := j.isLt; omega))).elim
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [show (i : ℕ) + r ≠ (j : ℕ) by omega]
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [quatSuperdiagShift_pow_eq_zero_of_le hm, smul_zero]

/-- Closed-form matrix exponential of the $2 \times 2$ quaternionic Jordan block:
$\exp(t J_2(q)) = \mathrm{diag}(\exp(t q), \exp(t q)) \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$.
-/
theorem exp_smul_quatJordanBlockTwo (q : ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • quatJordanBlockTwo q) =
      Matrix.diagonal (fun _ : Fin 2 ↦ NormedSpace.exp (t • q)) *
        Matrix.of (fun i j : Fin 2 ↦
          if i = j then 1 else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) else 0) := by
  rw [quatJordanBlockTwo_eq_quatJordanBlock, quatJordanBlock_def, smul_add,
    exp_quatMatrix_add_of_commute
      (((commute_diagonal_const_quatSuperdiagShift 2 q).smul_left t).smul_right t),
    exp_smul_diagonal_quat, exp_smul_quatSuperdiagShift]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

/-- Closed-form matrix exponential of the $k \times k$ quaternionic Jordan block:
$\exp(t J_k(q)) = \mathrm{diag}(\exp(t q)) \cdot \left(\frac{t^{j-i}}{(j-i)!}\right)_{i \le j}$. -/
theorem exp_smul_quatJordanBlock (k : ℕ) (q : ℍ[ℝ]) (t : ℝ) :
    NormedSpace.exp (t • quatJordanBlock k q) =
      Matrix.diagonal (fun _ : Fin k ↦ NormedSpace.exp (t • q)) *
        Matrix.of (fun i j : Fin k ↦
          if (i : ℕ) ≤ (j : ℕ) then
            (((t ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ) : ℝ) : ℍ[ℝ]))
          else 0) := by
  rw [quatJordanBlock_def, smul_add,
    exp_quatMatrix_add_of_commute
      (((commute_diagonal_const_quatSuperdiagShift k q).smul_left t).smul_right t),
    exp_smul_diagonal_quat, exp_smul_quatSuperdiagShift]

/-- Non-commutativity of the diagonal-nilpotent splitting for
$\begin{pmatrix} \mathbf{i} & \mathbf{k} \\ 0 & \mathbf{j} \end{pmatrix}$:
$\mathrm{diag}(\mathbf{i}, \mathbf{j})$ does not commute with
$\begin{pmatrix} 0 & \mathbf{k} \\ 0 & 0 \end{pmatrix}$. -/
theorem not_commute_diag_ij_smul_imK_quatSuperdiagShift :
    ¬ Commute
        (Matrix.diagonal ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 1, 0⟩])
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) else 0) := by
  intro h
  have h01 := congr_fun₂ h.eq 0 1
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply] at h01
  have himI := congrArg QuaternionAlgebra.imI h01
  norm_num at himI

/-- Non-commutativity of the diagonal-nilpotent splitting for
$\begin{pmatrix} \mathbf{i} & 1 \\ 0 & \mathbf{j} \end{pmatrix}$:
$\mathrm{diag}(\mathbf{i}, \mathbf{j})$ does not commute with `quatSuperdiagShift 2`. -/
theorem not_commute_diag_ij_quatSuperdiagShift :
    ¬ Commute
        (Matrix.diagonal ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 1, 0⟩])
        (quatSuperdiagShift 2) := by
  intro h
  have h01 := congr_fun₂ h.eq 0 1
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, quatSuperdiagShift_apply] at h01
  have himI := congrArg QuaternionAlgebra.imI h01
  norm_num at himI

end JordanMatrixExp

/-! ### Quaternionic matrix similarity, right eigenmodes, and Baker's independence theorem -/

section EigenvaluesAndBaker

/-- Two square quaternionic matrices $A, B \in M_n(\mathbb{H})$ are similar if $A = T^{-1} B T$ for
some invertible matrix $T \in \mathrm{GL}_n(\mathbb{H})$. -/
def IsQuatMatSimilar {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℍ[ℝ]) : Prop :=
  ∃ T : (Matrix n n ℍ[ℝ])ˣ, A = (↑T⁻¹ : Matrix n n ℍ[ℝ]) * B * (↑T : Matrix n n ℍ[ℝ])

/-- Defining formula for `IsQuatMatSimilar`. -/
theorem isQuatMatSimilar_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℍ[ℝ]) :
    IsQuatMatSimilar A B =
      (∃ T : (Matrix n n ℍ[ℝ])ˣ, A = (↑T⁻¹ : Matrix n n ℍ[ℝ]) * B * (↑T : Matrix n n ℍ[ℝ])) :=
  (rfl)

/-- Equivalence characterization of `IsQuatMatSimilar`. -/
@[simp, grind =]
theorem isQuatMatSimilar_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℍ[ℝ]) :
    IsQuatMatSimilar A B ↔
      ∃ T : (Matrix n n ℍ[ℝ])ˣ, A = (↑T⁻¹ : Matrix n n ℍ[ℝ]) * B * (↑T : Matrix n n ℍ[ℝ]) :=
  Iff.rfl

/-- Quaternionic matrix similarity is reflexive. -/
@[refl]
theorem IsQuatMatSimilar.refl {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) : IsQuatMatSimilar A A :=
  ⟨1, by simp⟩

/-- Quaternionic matrix similarity is symmetric. -/
@[symm]
theorem IsQuatMatSimilar.symm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ]} (h : IsQuatMatSimilar A B) : IsQuatMatSimilar B A := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨T⁻¹, by simp [Matrix.mul_assoc]⟩

/-- Quaternionic matrix similarity is transitive. -/
@[trans]
theorem IsQuatMatSimilar.trans {n : Type*} [Fintype n] [DecidableEq n]
    {A B C : Matrix n n ℍ[ℝ]} (hAB : IsQuatMatSimilar A B) (hBC : IsQuatMatSimilar B C) :
    IsQuatMatSimilar A C := by
  obtain ⟨T₁, rfl⟩ := hAB
  obtain ⟨T₂, rfl⟩ := hBC
  exact ⟨T₂ * T₁, by simp [mul_inv_rev, Matrix.mul_assoc]⟩

/-- Right-eigenmode exponential trajectory: if $(q, \mu)$ is a right eigenpair of $A$
($A q = q \mu$), then $x(t) = q \exp(t \mu)$ satisfies $x'(t) = A x(t)$ for all $t \in \mathbb{R}$.
-/
theorem hasDerivAt_rightEigenpair_exp {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ]} {q : n → ℍ[ℝ]} {μ : ℍ[ℝ]}
    (heig : Matrix.IsRightEigenpair A q μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fun i : n ↦ q i * NormedSpace.exp (s • μ))
      (A *ᵥ (fun i : n ↦ q i * NormedSpace.exp (t • μ))) t := by
  obtain ⟨_, hAq_eq⟩ := (Matrix.isRightEigenpair_iff A q μ).mp heig
  rw [hasDerivAt_pi]
  intro i
  have hAq : (A *ᵥ (fun j : n ↦ q j * NormedSpace.exp (t • μ))) i =
      q i * (μ * NormedSpace.exp (t • μ)) := by
    calc
      (A *ᵥ (fun j : n ↦ q j * NormedSpace.exp (t • μ))) i
          = (A *ᵥ q) i * NormedSpace.exp (t • μ) := by
              simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]
      _ = q i * (μ * NormedSpace.exp (t • μ)) := by rw [congr_fun hAq_eq i, mul_assoc]
  rw [hAq]
  exact (hasDerivAt_exp_smul_quat' μ t).const_mul (q i)

/-- Quaternion conjugacy closure of the right spectrum: if $\mu$ is a right eigenvalue of $A$ and
$u \in \mathbb{H}$ is nonzero, then $u^{-1} \mu u$ is also a right eigenvalue of $A$. -/
theorem mem_rightEigenvalues_conj_quat {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ]} {μ u : ℍ[ℝ]} (hμ : μ ∈ A.rightEigenvalues) (hu : u ≠ 0) :
    u⁻¹ * μ * u ∈ A.rightEigenvalues := by
  rw [Matrix.mem_rightEigenvalues_iff] at hμ ⊢
  obtain ⟨x, hx⟩ := hμ
  exact ⟨fun i ↦ x i * u, hx.smul_right hu⟩

/-- **Baker's right-eigenvector independence theorem over an arbitrary division ring**: right
eigenvectors corresponding to pairwise non-conjugate right eigenvalues are linearly independent over
$D^{\mathrm{op}}$ (i.e., right-linearly independent over $D$). -/
theorem linearIndependent_rightEigenpairs_divRing {r n D : Type*} [Fintype n] [DivisionRing D]
    (A : Matrix n n D) (μ : r → D) (q : r → n → D)
    (heig : ∀ k, Matrix.IsRightEigenpair A (q k) (μ k))
    (hsim : Pairwise (fun j k ↦ ∀ u : D, u ≠ 0 → μ k ≠ u⁻¹ * μ j * u)) :
    LinearIndependent Dᵐᵒᵖ q := by
  classical
  have heig' : ∀ k, q k ≠ 0 ∧ A *ᵥ q k = fun i ↦ q k i * μ k :=
    fun k ↦ (Matrix.isRightEigenpair_iff A (q k) (μ k)).mp (heig k)
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ hk ↦ (Finset.notMem_empty _ hk).elim
  | insert a s ha ih =>
    intro g hsum
    let c : r → D := fun k ↦ MulOpposite.unop (g k)
    have hsum_i : ∀ i : n, q a i * c a + ∑ k ∈ s, q k i * c k = 0 := fun i ↦ by
      simpa [Finset.sum_insert ha, Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        c] using congr_fun hsum i
    have hca : c a = 0 := by
      by_contra hca0
      let d : r → D := fun k ↦ -c k * (c a)⁻¹
      have hqa : ∀ i : n, q a i = ∑ k ∈ s, q k i * d k := fun i ↦ by
        calc
          q a i = (q a i * c a) * (c a)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hca0, mul_one]
          _ = (-(∑ k ∈ s, q k i * c k)) * (c a)⁻¹ := by
                rw [eq_neg_of_add_eq_zero_left (hsum_i i)]
          _ = ∑ k ∈ s, q k i * d k := by
                rw [← Finset.sum_neg_distrib, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ ↦ by simp [d, mul_assoc]
      have hmulVec_sum : ∀ i : n,
          (A *ᵥ (fun j : n ↦ ∑ k ∈ s, q k j * d k)) i = ∑ k ∈ s, q k i * (μ k * d k) := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_eig := congr_fun (heig' k).2 i
        simp only [Matrix.mulVec, dotProduct] at hk_eig
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hk_eig, mul_assoc]
      have hrel : ∑ k ∈ s, MulOpposite.op (μ k * d k - d k * μ a) • q k = 0 := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
        have hAqa := congr_fun (heig' a).2 i
        rw [funext hqa] at hAqa
        rw [← hmulVec_sum i, hAqa]
        dsimp only
        rw [Finset.sum_mul]
        simp_rw [mul_assoc]
        exact sub_self _
      have hd_zero : ∀ k ∈ s, d k = 0 := fun k hk ↦ by
        by_contra hdk
        have hcoeff := ih (fun x ↦ MulOpposite.op (μ x * d x - d x * μ a)) hrel k hk
        have heq_mul : μ k * d k = d k * μ a :=
          sub_eq_zero.mp (by simpa using congrArg MulOpposite.unop hcoeff)
        have hconj : μ a = (d k)⁻¹ * μ k * d k := by
          rw [mul_assoc, heq_mul, ← mul_assoc, inv_mul_cancel₀ hdk, one_mul]
        have hne_ka : k ≠ a := fun h ↦ ha (h ▸ hk)
        exact hsim hne_ka (d k) hdk hconj
      exact (heig' a).1 (funext fun i ↦ by
        rw [hqa i]; exact Finset.sum_eq_zero fun k hk ↦ by rw [hd_zero k hk, mul_zero])
    have hg_a : g a = 0 := MulOpposite.unop_injective hca
    have hsum_s : ∑ k ∈ s, g k • q k = 0 := by simpa [Finset.sum_insert ha, hg_a] using hsum
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hg_a
    · exact ih g hsum_s k hks

/-- **Baker's quaternionic right-eigenvector independence theorem**: right eigenvectors of
$A \in M_n(\mathbb{H})$ corresponding to pairwise non-similar right eigenvalues are right-linearly
independent (`LinearIndependent ℍ[ℝ]ᵐᵒᵖ q`). -/
theorem linearIndependent_rightEigenpairs_of_pairwise_not_similar {r n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (μ : r → ℍ[ℝ]) (q : r → n → ℍ[ℝ])
    (heig : ∀ k, Matrix.IsRightEigenpair A (q k) (μ k))
    (hsim : Pairwise (fun j k ↦ ¬ Quaternion.IsQuatSimilar (μ j) (μ k))) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ q :=
  linearIndependent_rightEigenpairs_divRing A μ q heig fun j k hjk u hu hconj ↦
    hsim hjk ((Quaternion.isQuatSimilar_iff (μ j) (μ k)).mpr ⟨u, hu, hconj⟩)

/-- Explicit two-vector right-linear independence corollary of Baker's theorem: if $(q_1, \mu_1)$
and $(q_2, \mu_2)$ are right eigenpairs of $A \in M_n(\mathbb{H})$ with $\mu_1$ and $\mu_2$ not
quaternionic-similar, then $q_1 c_1 + q_2 c_2 = 0$ implies $c_1 = 0$ and $c_2 = 0$. -/
theorem eq_zero_of_rightEigenpairs_not_similar_two {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ]} {q₁ q₂ : n → ℍ[ℝ]} {μ₁ μ₂ : ℍ[ℝ]}
    (heig₁ : Matrix.IsRightEigenpair A q₁ μ₁) (heig₂ : Matrix.IsRightEigenpair A q₂ μ₂)
    (hsim : ¬ Quaternion.IsQuatSimilar μ₁ μ₂) {c₁ c₂ : ℍ[ℝ]}
    (hcomb : (fun i : n ↦ q₁ i * c₁ + q₂ i * c₂) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let μ : Fin 2 → ℍ[ℝ] := ![μ₁, μ₂]
  let q : Fin 2 → n → ℍ[ℝ] := ![q₁, q₂]
  have heig : ∀ k : Fin 2, Matrix.IsRightEigenpair A (q k) (μ k) := fun k ↦ by
    fin_cases k <;> assumption
  have hpair : Pairwise (fun j k : Fin 2 ↦ ¬ Quaternion.IsQuatSimilar (μ j) (μ k)) := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact hsim
    · exact fun h ↦ hsim h.symm
    · exact (hjk rfl).elim
  have hli := linearIndependent_rightEigenpairs_of_pairwise_not_similar A μ q heig hpair
  let g : Fin 2 → ℍ[ℝ]ᵐᵒᵖ := ![MulOpposite.op c₁, MulOpposite.op c₂]
  have hsum : ∑ k : Fin 2, g k • q k = 0 := funext fun i ↦ by
    simpa [Fin.sum_univ_two, g, q, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] using
      congr_fun hcomb i
  have hg := Fintype.linearIndependent_iff.mp hli g hsum
  exact ⟨MulOpposite.op_injective (hg 0), MulOpposite.op_injective (hg 1)⟩

end EigenvaluesAndBaker

/-! ### Triangular characteristic roots, similarity invariance, and Brenner triangularization -/

section TriangularAndBrenner

private def subSumElimEquivFinOneSum (n : Type*) (k : n) :
    {x : n ⊕ n // Sum.elim id id x = k} ≃ Fin 1 ⊕ Fin 1 where
  toFun x := match x.1 with | Sum.inl _ => Sum.inl 0 | Sum.inr _ => Sum.inr 0
  invFun s := match s with | Sum.inl _ => ⟨Sum.inl k, rfl⟩ | Sum.inr _ => ⟨Sum.inr k, rfl⟩
  left_inv := by
    rintro ⟨i | i, hi⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;> subst hi <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

private theorem toSquareBlock_quatToComplex_reindex {n : Type*} (A : Matrix n n ℍ[ℝ]) (k : n) :
    Matrix.reindex (subSumElimEquivFinOneSum n k) (subSumElimEquivFinOneSum n k)
        (A.quatToComplex.toSquareBlock (Sum.elim id id) k) =
      (Matrix.of fun _ _ : Fin 1 ↦ A k k).quatToComplex := by
  refine Matrix.ext fun r s ↦ ?_
  rcases r with i | i <;> rcases s with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [subSumElimEquivFinOneSum, Matrix.toSquareBlock_def]

private theorem blockTriangular_quatToComplex_of_isUpperTriangular {n : Type*} [LT n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsUpperTriangular) :
    A.quatToComplex.BlockTriangular (Sum.elim id id) := by
  rintro (i | i) (j | j) hij <;> (have hji : j < i := hij; simp [hA hji])

private theorem charpoly_quatToComplex_of_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsUpperTriangular) :
    A.quatToComplex.charpoly =
      ∏ k : n, (Matrix.of fun _ _ : Fin 1 ↦ A k k).quatToComplex.charpoly := by
  rw [(blockTriangular_quatToComplex_of_isUpperTriangular hA).charpoly]
  have himg : Finset.image (Sum.elim (@id n) (@id n)) Finset.univ = Finset.univ := by
    ext k; exact ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ Finset.mem_image.mpr ⟨Sum.inl k, by simp⟩⟩
  rw [himg]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [← Matrix.charpoly_reindex (subSumElimEquivFinOneSum n k),
      toSquareBlock_quatToComplex_reindex]

private theorem mem_rightEigenvalues_fin_one_iff (q μ : ℍ[ℝ]) :
    μ ∈ (Matrix.of fun _ _ : Fin 1 ↦ q).rightEigenvalues ↔ Quaternion.IsQuatSimilar q μ := by
  rw [Matrix.mem_rightEigenvalues_iff, Quaternion.isQuatSimilar_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx0, hAx⟩ := (Matrix.isRightEigenpair_iff _ x μ).mp hx
    have hx0' : x 0 ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by fin_cases i; exact h)
    have h0 := congr_fun hAx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply] at h0
    refine ⟨x 0, hx0', ?_⟩
    rw [mul_assoc, h0, ← mul_assoc, inv_mul_cancel₀ hx0', one_mul]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun _ ↦ u, (Matrix.isRightEigenpair_iff _ _ _).mpr
      ⟨fun h0 ↦ hu (congr_fun h0 0), funext fun i ↦ ?_⟩⟩
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
    rw [← mul_assoc u (u⁻¹ * q), ← mul_assoc u u⁻¹, mul_inv_cancel₀ hu, one_mul]

/-- **Right eigenvalues of an upper triangular quaternionic matrix**: $\mu \in \mathbb{H}$ is a
right eigenvalue of an upper triangular matrix $A \in M_n(\mathbb{H})$ if and only if $\mu$ is
quaternionic-similar to at least one diagonal entry $A_{i,i}$. -/
theorem mem_rightEigenvalues_iff_of_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsUpperTriangular) (μ : ℍ[ℝ]) :
    μ ∈ A.rightEigenvalues ↔ ∃ i : n, Quaternion.IsQuatSimilar (A i i) μ := by
  let z : ℂ := Quaternion.stdUpperHalfRep μ
  have hsim : Quaternion.IsQuatSimilar μ (z : ℍ[ℝ]) :=
    Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep μ
  rw [Matrix.mem_rightEigenvalues_iff_of_isQuatSimilar A hsim,
    Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_of_isUpperTriangular hA, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, ← Polynomial.IsRoot.def,
    ← Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    mem_rightEigenvalues_fin_one_iff]
  exact exists_congr fun _ ↦ ⟨fun hi ↦ hi.trans hsim.symm, fun hi ↦ hi.trans hsim⟩

/-- **Diagonal entries of an upper triangular quaternionic matrix are right eigenvalues**: every
diagonal entry $A_{i,i}$ belongs to $A.\mathrm{rightEigenvalues}$. -/
theorem diag_mem_rightEigenvalues_of_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsUpperTriangular) (i : n) :
    A i i ∈ A.rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isUpperTriangular hA (A i i)).mpr
    ⟨i, Quaternion.IsQuatSimilar.refl (A i i)⟩

/-- **Right eigenvalues of a lower triangular quaternionic matrix**: $\mu \in \mathbb{H}$ is a
right eigenvalue of a lower triangular matrix $A \in M_n(\mathbb{H})$ if and only if $\mu$ is
quaternionic-similar to at least one diagonal entry $A_{i,i}$. -/
theorem mem_rightEigenvalues_iff_of_isLowerTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsLowerTriangular) (μ : ℍ[ℝ]) :
    μ ∈ A.rightEigenvalues ↔ ∃ i : n, Quaternion.IsQuatSimilar (A i i) μ := by
  let A' : Matrix nᵒᵈ nᵒᵈ ℍ[ℝ] := Matrix.reindex OrderDual.toDual OrderDual.toDual A
  have hA' : A'.IsUpperTriangular := fun _ _ hij ↦ hA hij
  rw [← Matrix.rightEigenvalues_reindex OrderDual.toDual A,
    mem_rightEigenvalues_iff_of_isUpperTriangular hA']
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨OrderDual.ofDual i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨OrderDual.toDual i, hi⟩⟩

/-- **Diagonal entries of a lower triangular quaternionic matrix are right eigenvalues**. -/
theorem diag_mem_rightEigenvalues_of_isLowerTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsLowerTriangular) (i : n) :
    A i i ∈ A.rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isLowerTriangular hA (A i i)).mpr
    ⟨i, Quaternion.IsQuatSimilar.refl (A i i)⟩

/-- **Similarity invariance of quaternionic right eigenvalues**: similar matrices in
$M_n(\mathbb{H})$ have identical right spectra. -/
theorem rightEigenvalues_eq_of_isQuatMatSimilar {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ]} (h : IsQuatMatSimilar A B) :
    A.rightEigenvalues = B.rightEigenvalues := by
  obtain ⟨T, rfl⟩ := h
  exact Matrix.rightEigenvalues_conj_of_mul_eq_one B (by simp) (by simp)

private def liftFinSuccQuat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℍ[ℝ]) (fun j' ↦ M i' j') j) i

private theorem liftFinSuccQuat_zero_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSuccQuat M 0 0 = 1 := rfl

private theorem liftFinSuccQuat_zero_succ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) (j : Fin k) :
    liftFinSuccQuat M 0 j.succ = 0 := rfl

private theorem liftFinSuccQuat_succ_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i : Fin k) :
    liftFinSuccQuat M i.succ 0 = 0 := rfl

private theorem liftFinSuccQuat_succ_succ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i j : Fin k) :
    liftFinSuccQuat M i.succ j.succ = M i j := rfl

private theorem liftFinSuccQuat_one {k : ℕ} :
    liftFinSuccQuat (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftFinSuccQuat_zero_zero]
  · simp [liftFinSuccQuat_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [liftFinSuccQuat_succ_zero]
  · simp [liftFinSuccQuat_succ_succ, Matrix.one_apply]

private theorem liftFinSuccQuat_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSuccQuat M)ᴴ = liftFinSuccQuat Mᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSuccQuat, Matrix.conjTranspose_apply]

private theorem liftFinSuccQuat_mul {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSuccQuat M * liftFinSuccQuat N = liftFinSuccQuat (M * N) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_zero_zero,
      liftFinSuccQuat_zero_succ, liftFinSuccQuat_succ_zero, liftFinSuccQuat_succ_succ]

private theorem liftFinSuccQuat_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSuccQuat U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [liftFinSuccQuat_conjTranspose, liftFinSuccQuat_mul, liftFinSuccQuat_mul, hU.1, hU.2,
    liftFinSuccQuat_one]
  exact ⟨rfl, rfl⟩

/-- **Brenner's unitary Schur triangularization theorem**: every $k \times k$ quaternionic matrix
$A \in M_k(\mathbb{H})$ is unitarily similar via $U \in \mathrm{U}_k(\mathbb{H})$ to an upper
triangular matrix $U^* A U$. -/
theorem exists_unitary_conjTranspose_mul_mul_isUpperTriangular :
    ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]),
      ∃ U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ]), (Uᴴ * A * U).IsUpperTriangular
  | 0, _ => ⟨1, one_mem _, fun i _ _ ↦ Fin.elim0 i⟩
  | k + 1, A => by
      obtain ⟨μ, hμ⟩ := Matrix.nonempty_rightEigenvalues A
      rw [Matrix.mem_rightEigenvalues_iff] at hμ
      obtain ⟨v, hv⟩ := hμ
      obtain ⟨hv0, hAv⟩ := (Matrix.isRightEigenpair_iff A v μ).mp hv
      let x : PiLp 2 (fun _ : Fin (k + 1) ↦ ℍ[ℝ]) := WithLp.toLp 2 v
      have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
        hv0 (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
      let y : PiLp 2 (fun _ : Fin (k + 1) ↦ ℍ[ℝ]) := (‖x‖⁻¹ : ℝ) • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_ne]
      obtain ⟨U₁, hU₁⟩ :=
        TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (k + 1)) hy_norm
      let u : Fin (k + 1) → ℍ[ℝ] := WithLp.ofLp y
      have hU₁_col : U₁.1 *ᵥ Pi.single 0 1 = u := by
        simpa [TauCeti.quaternionUnitaryIsometry_apply, u] using congrArg WithLp.ofLp hU₁
      have hAu : A *ᵥ u = fun i ↦ u i * μ := funext fun i ↦ by
        change (A *ᵥ ((‖x‖⁻¹ : ℝ) • v)) i = ((‖x‖⁻¹ : ℝ) • v i) * μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, congr_fun hAv i, smul_mul_assoc]
      let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := U₁.1ᴴ * A * U₁.1
      have hU₁_left : U₁.1ᴴ * U₁.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U₁.2.1
      have hA₁_col0 : ∀ i : Fin k, A₁ i.succ 0 = 0 := fun i ↦ by
        have hmul_r : ∀ (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ])
            (w : Fin (k + 1) → ℍ[ℝ]) (q : ℍ[ℝ]),
            M *ᵥ (fun r ↦ w r * q) = fun r ↦ (M *ᵥ w) r * q := fun M w q ↦
          funext fun r ↦ by simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
        have hvec : A₁ *ᵥ Pi.single 0 1 = fun r ↦ (Pi.single 0 (1 : ℍ[ℝ]) : _ → _) r * μ := by
          calc
            A₁ *ᵥ Pi.single 0 1 = U₁.1ᴴ *ᵥ (A *ᵥ (U₁.1 *ᵥ Pi.single 0 1)) := by
              simp only [A₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
            _ = fun r ↦ (U₁.1ᴴ *ᵥ u) r * μ := by rw [hU₁_col, hAu, hmul_r]
            _ = fun r ↦ (Pi.single 0 (1 : ℍ[ℝ]) : _ → _) r * μ := by
              rw [← hU₁_col, Matrix.mulVec_mulVec, hU₁_left, Matrix.one_mulVec]
        have hi := congr_fun hvec i.succ
        rw [Matrix.mulVec_single_one, Matrix.col_apply] at hi
        simpa [Fin.succ_ne_zero] using hi
      obtain ⟨U', hU'_mem, hU'_tri⟩ :=
        exists_unitary_conjTranspose_mul_mul_isUpperTriangular (A₁.submatrix Fin.succ Fin.succ)
      let U₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := liftFinSuccQuat U'
      refine ⟨U₁.1 * U₂, Submonoid.mul_mem _ U₁.2 (liftFinSuccQuat_mem_unitary hU'_mem), ?_⟩
      have hconj : (U₁.1 * U₂)ᴴ * A * (U₁.1 * U₂) = U₂ᴴ * A₁ * U₂ := by
        simp only [Matrix.conjTranspose_mul, A₁, Matrix.mul_assoc]
      rw [hconj]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact fun hij ↦ (Fin.not_lt_zero j hij).elim
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro _
          simp [U₂, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_conjTranspose,
            liftFinSuccQuat_zero_zero, liftFinSuccQuat_succ_zero, hA₁_col0]
        · intro hij
          simpa [U₂, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_conjTranspose,
            liftFinSuccQuat_zero_zero, liftFinSuccQuat_zero_succ, liftFinSuccQuat_succ_zero,
            liftFinSuccQuat_succ_succ] using hU'_tri (Fin.succ_lt_succ_iff.mp hij)

/-- **Brenner's unitary Schur triangularization theorem over any finite linearly ordered index
type**: every $A \in M_n(\mathbb{H})$ is unitarily similar via $U \in \mathrm{U}_n(\mathbb{H})$ to
an upper triangular matrix $U^* A U$. -/
theorem exists_unitary_conjTranspose_mul_mul_isUpperTriangular_fintype {n : Type*}
    [Fintype n] [LinearOrder n] (A : Matrix n n ℍ[ℝ]) :
    ∃ U ∈ unitary (Matrix n n ℍ[ℝ]), (Uᴴ * A * U).IsUpperTriangular := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  obtain ⟨U₀, hU₀, htri₀⟩ :=
    exists_unitary_conjTranspose_mul_mul_isUpperTriangular (Matrix.reindex e.toEquiv.symm
      e.toEquiv.symm A)
  let U : Matrix n n ℍ[ℝ] := Matrix.reindex e.toEquiv e.toEquiv U₀
  have hU : U ∈ unitary (Matrix n n ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU₀ ⊢
    dsimp only [U]
    constructor
    · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ e.toEquiv.symm, hU₀.1, Matrix.submatrix_one_equiv]
    · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ e.toEquiv.symm, hU₀.2, Matrix.submatrix_one_equiv]
  refine ⟨U, hU, fun i j hij ↦ ?_⟩
  have hmul : Uᴴ * A * U =
      Matrix.reindex e.toEquiv e.toEquiv
        (U₀ᴴ * Matrix.reindex e.toEquiv.symm e.toEquiv.symm A * U₀) := by
    have hA_eq : A = (Matrix.reindex e.toEquiv.symm e.toEquiv.symm A).submatrix
        e.toEquiv.symm e.toEquiv.symm := Matrix.ext fun r s ↦ by simp
    conv_lhs => rw [hA_eq]
    simp only [U, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.toEquiv.symm,
      Matrix.submatrix_mul_equiv _ _ _ e.toEquiv.symm]
  rw [hmul, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact htri₀ (e.symm.lt_iff_lt.mpr hij)

end TriangularAndBrenner

end Papers.arxiv_1510_02224
