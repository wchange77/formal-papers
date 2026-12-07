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

public import PaperLib.Analysis.Matrix.SpectralSet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Hypocoercive Linear ODE Systems and Hypocoercivity Index

This module formalizes the foundational definitions and structural results of Section 1 of
Achleitner, Arnold, and Jüngel (`arXiv:2310.19758`):
1. The Hermitian and skew-Hermitian splitting $\mathbf{L} = \mathbf{L}_H + \mathbf{L}_S$ of a
   complex square matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ (using `Matrix.hermitianPart`
   from `PaperLib` and `skewPart`), together with dissipativity, semi-dissipativity,
   hypocoercivity of $-\mathbf{L}$, asymptotic stability, Lyapunov stability, and the hypocoercivity
   index $m_{HC}(\mathbf{L}) \in \mathbb{N}_0$ (`\label{def:HC}`).
2. The linear autonomous ODE solution $u(t) = e^{t\mathbf{L}} u^0$ (`\eqref{ODE}`) and Lyapunov
   norm monotonicity $\frac{\mathrm{d}}{\mathrm{d}t}\|u(t)\|_{\mathbf{P}}^2 \le 0$
   (`\label{ineq:Lyapunov}`, `\label{ineq.monotonicity}`).
3. Equivalence of dissipativity with $m_{HC}(\mathbf{L}) = 0$, the algebraic identity expressing
   $\sum_{k=0}^{\ell} \binom{\ell}{k} (\mathbf{L}^*)^k \mathbf{L}^{\ell - k}$ via $\mathbf{L}_H$,
   the characterization of asymptotic stability via finite HC-index, and the dimension/rank bounds
   $0 \le \frac{n - \mathrm{rank}\,\mathbf{L}_H}{\mathrm{rank}\,\mathbf{L}_H} \le m_{HC}(\mathbf{L})
   \le n - \mathrm{rank}\,\mathbf{L}_H \le n - 1$.

## Main declarations

* `skewPart`, `skewPart_def`, `hermitianPart_add_skewPart`, `skewPart_conjTranspose`
* `IsDissipative`, `IsSemiDissipative`, `IsHypocoercive`, `IsAsymptoticallyStable`,
  `IsLyapunovStable`
* `odeFlow`, `hasDerivAt_odeFlow`, `lyapunovNormSq`, `hasDerivAt_lyapunovNormSq`,
  `lyapunovNormSq_antitone`
* `hcOperator`, `HasHCIndexLe`, `HasHCIndex`, `hcIndex`, `isDissipative_iff_hasHCIndex_zero`
* `sum_choose_conjTranspose_pow_mul_pow`
* `isAsymptoticallyStable_iff_exists_hasHCIndex`, `hcIndex_le_sub_one`, `hcIndex_le_sub_rank`,
  `rank_mul_hcIndex_succ_ge`

## Source correspondence

* `RK-kreta_arXiv.tex` (`\section{Hypocoercive ODEs}`):
  - `\label{ODE}` -> `odeFlow`, `hasDerivAt_odeFlow`
  - `\label{def:HC}` -> `Matrix.hermitianPart`, `skewPart`, `IsDissipative`,
    `IsSemiDissipative`, `IsHypocoercive`, `IsAsymptoticallyStable`, `hcOperator`,
    `HasHCIndexLe`, `HasHCIndex`, `hcIndex`, `isDissipative_iff_hasHCIndex_zero`
  - equation (174) -> `hcIndex_le_sub_one`, `hcIndex_le_sub_rank`, `rank_mul_hcIndex_succ_ge`
  - `\label{ineq:Lyapunov}`, `\label{ineq.monotonicity}` -> `IsLyapunovStable`,
    `lyapunovNormSq`, `hasDerivAt_lyapunovNormSq`, `lyapunovNormSq_antitone`
-/

@[expose] public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Hermitian / Skew-Hermitian Decomposition and Stability Notions -/

section Definitions

variable {n : ℕ}

/-- The skew-Hermitian part $\mathbf{L}_S := (\mathbf{L} - \mathbf{L}^*)/2$ of a complex matrix
(as a skew-Hermitian matrix, distinct from `Matrix.skewHermitianPart` which carries `-i/2`). -/
noncomputable def skewPart (L : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 : ℂ) / 2) • (L - Lᴴ)

/-- Definitional unfolding of `skewPart`. -/
theorem skewPart_def (L : Matrix (Fin n) (Fin n) ℂ) :
    skewPart L = ((1 : ℂ) / 2) • (L - Lᴴ) := by
  unfold skewPart; rfl

/-- Decomposition $\mathbf{L}_H + \mathbf{L}_S = \mathbf{L}$. -/
@[simp]
theorem hermitianPart_add_skewPart (L : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.hermitianPart L + skewPart L = L := by
  ext i j
  simp only [Matrix.hermitianPart_def, skewPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

/-- `skewPart L` is skew-Hermitian: $(\mathbf{L}_S)^* = -\mathbf{L}_S$. -/
theorem skewPart_conjTranspose (L : Matrix (Fin n) (Fin n) ℂ) :
    (skewPart L)ᴴ = -skewPart L := by
  ext i j
  simp only [skewPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_div₀, star_one, star_ofNat,
    star_star]
  ring

/-- A matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ is *dissipative* if $-\mathbf{L}_H > 0$. -/
def IsDissipative (L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (-Matrix.hermitianPart L).PosDef

/-- A matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ is *semi-dissipative* if
$-\mathbf{L}_H \ge 0$. -/
def IsSemiDissipative (L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (-Matrix.hermitianPart L).PosSemidef

/-- Every dissipative matrix is semi-dissipative. -/
theorem IsDissipative.isSemiDissipative {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsDissipative L) :
    IsSemiDissipative L :=
  hL.posSemidef

/-- $-\mathbf{L}$ is *hypocoercive* (positive stable) if there exist $\lambda > 0$ and $c \ge 1$
such that $\|e^{\mathbf{L} t}\|_2 \le c e^{-\lambda t}$ for all $t \ge 0$. -/
def IsHypocoercive (negL : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ lam c : ℝ, 0 < lam ∧ 1 ≤ c ∧ ∀ t : ℝ, 0 ≤ t →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • (-negL)))‖ ≤ c * Real.exp (-lam * t)

/-- A matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ is *asymptotically stable* if every
eigenvalue of $\mathbf{L}$ has strictly negative real part. -/
def IsAsymptoticallyStable (L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → L *ᵥ v = μ • v → μ.re < 0

/-- A matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ is *Lyapunov stable* if there exists a
positive definite Hermitian matrix $\mathbf{P} > 0$ such that
$\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$. -/
def IsLyapunovStable (L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosDef ∧ (-(Lᴴ * P + P * L)).PosSemidef

/-- Every semi-dissipative matrix is Lyapunov stable (with $\mathbf{P} = \mathbf{I}$). -/
theorem IsSemiDissipative.isLyapunovStable {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) :
    IsLyapunovStable L := by
  refine ⟨1, Matrix.PosDef.one, ?_⟩
  have heq : -(Lᴴ * 1 + 1 * L) = (2 : ℝ) • (-Matrix.hermitianPart L) := by
    ext i j
    simp only [Matrix.hermitianPart_def, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [heq]
  exact hL.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- The hypocoercivity test operator $T_m := \sum_{j=0}^m \mathbf{L}_S^j \mathbf{L}_H
(\mathbf{L}_S^*)^j$. -/
noncomputable def hcOperator (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    skewPart L ^ j * Matrix.hermitianPart L * (skewPart L)ᴴ ^ j

/-- `HasHCIndexLe L m` states that $-T_m > 0$. -/
def HasHCIndexLe (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) : Prop :=
  (-hcOperator L m).PosDef

/-- Definitional unfolding of `hcOperator`. -/
theorem hcOperator_def (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    hcOperator L m =
      ∑ j ∈ Finset.range (m + 1),
        skewPart L ^ j * Matrix.hermitianPart L * (skewPart L)ᴴ ^ j := by
  unfold hcOperator; rfl

/-- Definitional characterization of `HasHCIndexLe L m`. -/
theorem hasHCIndexLe_iff (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    HasHCIndexLe L m ↔ (-hcOperator L m).PosDef := by
  unfold HasHCIndexLe; rfl

/-- `HasHCIndex L m` states that $m$ is the smallest integer in $\mathbb{N}_0$ with $-T_m > 0$. -/
def HasHCIndex (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) : Prop :=
  HasHCIndexLe L m ∧ ∀ k < m, ¬ HasHCIndexLe L k

/-- The hypocoercivity index $m_{HC}(\mathbf{L})$ (defaulting to `0` if no $m$ satisfies
$-T_m > 0$). -/
noncomputable def hcIndex (L : Matrix (Fin n) (Fin n) ℂ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, HasHCIndexLe L m then Nat.find h else 0

/-- If `HasHCIndex L m`, then `hcIndex L = m`. -/
theorem HasHCIndex.hcIndex_eq {L : Matrix (Fin n) (Fin n) ℂ} {m : ℕ} (hm : HasHCIndex L m) :
    hcIndex L = m := by
  classical
  have hex : ∃ k : ℕ, HasHCIndexLe L k := ⟨m, hm.1⟩
  simp only [hcIndex, hex, ↓reduceDIte]
  exact le_antisymm (Nat.find_min' hex hm.1) (not_lt.mp fun hlt ↦ hm.2 _ hlt (Nat.find_spec hex))

/-- $\mathbf{L}$ is dissipative if and only if $m_{HC}(\mathbf{L}) = 0$. -/
theorem isDissipative_iff_hasHCIndex_zero (L : Matrix (Fin n) (Fin n) ℂ) :
    IsDissipative L ↔ HasHCIndex L 0 := by
  have h0 : hcOperator L 0 = Matrix.hermitianPart L := by simp [hcOperator]
  simp [IsDissipative, HasHCIndex, HasHCIndexLe, h0]

end Definitions

/-! ### 2. Combinatorial Binomial-Hermitian Identity -/

section BinomialIdentity

variable {n : ℕ}

/-- Key algebraic identity for $\ell \ge 1$:
$\sum_{k=0}^\ell \binom{\ell}{k} (\mathbf{L}^*)^k \mathbf{L}^{\ell - k} =
2 \sum_{k=0}^{\ell - 1} \binom{\ell - 1}{k} (\mathbf{L}^*)^k \mathbf{L}_H
\mathbf{L}^{\ell - 1 - k}$. -/
theorem sum_choose_conjTranspose_pow_mul_pow (L : Matrix (Fin n) (Fin n) ℂ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : ℂ) • (Lᴴ ^ k * L ^ (ℓ - k)) =
      (2 : ℂ) • ∑ k ∈ Finset.range ℓ,
        ((ℓ - 1).choose k : ℂ) • (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (ℓ - 1 - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  simp only [Nat.succ_sub_one]
  have hL : (2 : ℂ) • Matrix.hermitianPart L = L + Lᴴ := by
    ext i j
    simp [Matrix.hermitianPart_def, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hrhs :
      (2 : ℂ) • ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) • (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (m - k)) =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (Lᴴ ^ k * L ^ (m + 1 - k))) +
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k))) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow1 : m + 1 - k = (m - k) + 1 := by omega
    have hterm :
        (2 : ℂ) • ((m.choose k : ℂ) • (Lᴴ ^ k * Matrix.hermitianPart L * L ^ (m - k))) =
          (m.choose k : ℂ) • (Lᴴ ^ k * ((2 : ℂ) • Matrix.hermitianPart L) * L ^ (m - k)) := by
      rw [smul_smul, mul_comm (2 : ℂ), ← smul_smul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hterm, hL, Matrix.mul_add, Matrix.add_mul, smul_add, hpow1, pow_succ',
      ← Matrix.mul_assoc, pow_succ]
  rw [hrhs]
  have hlhs :
      ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℂ) • (Lᴴ ^ k * L ^ (m + 1 - k)) =
        (L ^ (m + 1)) +
          (∑ k ∈ Finset.range m,
            ((m + 1).choose (k + 1) : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k))) +
          Lᴴ ^ (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Matrix.one_mul, Nat.sub_zero,
      one_smul, Nat.choose_self, Nat.sub_self, Matrix.mul_one, Nat.add_sub_add_right]
    ac_rfl
  have hsum1 :
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (Lᴴ ^ k * L ^ (m + 1 - k)) =
        L ^ (m + 1) +
          ∑ k ∈ Finset.range m, (m.choose (k + 1) : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k)) := by
    rw [Finset.sum_range_succ', add_comm]
    simp [Nat.add_sub_add_right]
  have hsum2 :
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k)) =
        (∑ k ∈ Finset.range m, (m.choose k : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k))) +
          Lᴴ ^ (m + 1) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hlhs, hsum1, hsum2]
  have hpascal :
      ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k)) =
        (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k))) +
          (∑ k ∈ Finset.range m, (m.choose k : ℂ) • (Lᴴ ^ (k + 1) * L ^ (m - k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
  rw [hpascal]
  abel

end BinomialIdentity

/-! ### 3. Semi-Dissipative Asymptotic Stability and Finite HC-Index -/

section StabilityAndHCIndex

variable {n : ℕ}

private lemma star_dotProduct_eq (u w : Fin n → ℂ) : star (u ⬝ᵥ w) = star u ⬝ᵥ star w := by
  simp [dotProduct]

private lemma isHermitian_im_dotProduct_zero {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (A *ᵥ v)) = star (star v) ⬝ᵥ star (A *ᵥ v) := star_dotProduct_eq _ _
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [star_star, Matrix.star_mulVec, dotProduct_comm]
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hA.eq, Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma neg_hcOperator_isHermitian (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (-hcOperator L m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hcOperator, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh := Matrix.isHermitian_hermitianPart L
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
    Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]

private lemma re_dotProduct_neg_hcOperator (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (-hcOperator L m *ᵥ v)).re =
      ∑ j ∈ Finset.range (m + 1),
        (star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
          (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v))).re := by
  unfold hcOperator
  rw [← Finset.sum_neg_distrib, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      -(skewPart L ^ j * Matrix.hermitianPart L * (skewPart L)ᴴ ^ j) *ᵥ v =
        skewPart L ^ j *ᵥ
          (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) := by
    calc
      -(skewPart L ^ j * Matrix.hermitianPart L * (skewPart L)ᴴ ^ j) *ᵥ v =
          (skewPart L ^ j * (-Matrix.hermitianPart L) * (skewPart L)ᴴ ^ j) *ᵥ v := by
        rw [Matrix.mul_neg, Matrix.neg_mul]
      _ = skewPart L ^ j *ᵥ (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdot :
      star v ⬝ᵥ
          (skewPart L ^ j *ᵥ (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v))) =
        star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
          (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) := by
    calc
      star v ⬝ᵥ
          (skewPart L ^ j *ᵥ (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v))) =
          (star v ᵥ* skewPart L ^ j) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec]
      _ = star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) := by
        rw [Matrix.star_mulVec, ← Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]
  rw [hmul, hdot]

private lemma posSemidef_neg_hcOperator {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) (m : ℕ) :
    (-hcOperator L m).PosSemidef := by
  refine ⟨neg_hcOperator_isHermitian L m, fun x ↦ ?_⟩
  let v : Fin n → ℂ := fun i ↦ x i
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (-hcOperator L m) i j * xj) =
      star v ⬝ᵥ (-hcOperator L m *ᵥ v) := by
    unfold Finsupp.sum
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_subset (Finset.subset_univ _), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · intro j _ hj
        simp [Finsupp.notMem_support_iff.mp hj]
    · intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [hsum, RCLike.nonneg_iff]
  refine ⟨?_, isHermitian_im_dotProduct_zero (neg_hcOperator_isHermitian L m) v⟩
  change 0 ≤ (star v ⬝ᵥ (-hcOperator L m *ᵥ v)).re
  rw [re_dotProduct_neg_hcOperator]
  exact Finset.sum_nonneg fun j _ ↦ hL.re_dotProduct_nonneg _

/-- Characterization of `HasHCIndexLe L m` via triviality of the iterated skew-Hermitian
kernel $\bigcap_{j=0}^m \ker(\mathbf{L}_H (\mathbf{L}_S^*)^j) = \{0\}$. -/
theorem hasHCIndexLe_iff_ker_eq_bot {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) (m : ℕ) :
    HasHCIndexLe L m ↔
      ∀ v : Fin n → ℂ,
        (∀ j ≤ m, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0) → v = 0 := by
  rw [HasHCIndexLe, Matrix.posDef_iff_dotProduct_mulVec]
  simp only [neg_hcOperator_isHermitian L m, true_and]
  constructor
  · intro hpd v hv
    by_contra hv0
    have hpos : 0 < (star v ⬝ᵥ (-hcOperator L m *ᵥ v)).re := (RCLike.pos_iff.mp (hpd hv0)).1
    rw [re_dotProduct_neg_hcOperator] at hpos
    have hzero :
        ∑ j ∈ Finset.range (m + 1),
          (star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v))).re = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.neg_mulVec, hv j hjm, neg_zero, dotProduct_zero, Complex.zero_re]
    linarith
  · intro hker v hv
    rw [RCLike.pos_iff]
    refine ⟨?_, isHermitian_im_dotProduct_zero (neg_hcOperator_isHermitian L m) v⟩
    change 0 < (star v ⬝ᵥ (-hcOperator L m *ᵥ v)).re
    have hge : 0 ≤ (star v ⬝ᵥ (-hcOperator L m *ᵥ v)).re := by
      rw [re_dotProduct_neg_hcOperator]
      exact Finset.sum_nonneg fun j _ ↦ hL.re_dotProduct_nonneg _
    refine lt_of_le_of_ne hge fun heq ↦ hv (hker v fun j hjm ↦ ?_)
    rw [re_dotProduct_neg_hcOperator, eq_comm] at heq
    have heq' :
        ∑ i ∈ Finset.range (m + 1),
          RCLike.re (star ((skewPart L)ᴴ ^ i *ᵥ v) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ i *ᵥ v))) = 0 := heq
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hL.re_dotProduct_nonneg _)] at heq'
    have hre0 :
        (star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
          (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v))).re = 0 :=
      heq' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
    have him0 := isHermitian_im_dotProduct_zero hL.isHermitian ((skewPart L)ᴴ ^ j *ᵥ v)
    have hdot0 :
        star ((skewPart L)ᴴ ^ j *ᵥ v) ⬝ᵥ
          (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v)) = 0 :=
      Complex.ext hre0 him0
    have hneg0 : -Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0 :=
      (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hL).mp hdot0
    rw [Matrix.neg_mulVec, neg_eq_zero] at hneg0
    exact hneg0

/-- If `IsSemiDissipative L` and `HasHCIndexLe L m`, then `L` is asymptotically stable. -/
theorem IsSemiDissipative.isAsymptoticallyStable_of_hasHCIndexLe {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) {m : ℕ} (hm : HasHCIndexLe L m) :
    IsAsymptoticallyStable L := by
  intro μ v hv0 heig
  by_contra hge
  push Not at hge
  have hv_norm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hne : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
      fun h ↦ hv0 (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
    have hpos : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [EuclideanSpace.norm_sq_eq] at hpos
    have heq : (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply, Complex.sq_norm]
      ring
    rwa [heq]
  have hinnerL : star v ⬝ᵥ (L *ᵥ v) = μ * (star v ⬝ᵥ v) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have him_zero : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, Complex.mul_im, mul_comm]
  have hre_sum :
      (star v ⬝ᵥ (Matrix.hermitianPart L *ᵥ v)).re +
          (star v ⬝ᵥ (skewPart L *ᵥ v)).re =
        μ.re * (star v ⬝ᵥ v).re := by
    have h1 :
        star v ⬝ᵥ (Matrix.hermitianPart L *ᵥ v) + star v ⬝ᵥ (skewPart L *ᵥ v) =
          star v ⬝ᵥ (L *ᵥ v) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hermitianPart_add_skewPart]
    have := congrArg Complex.re h1
    simpa [hinnerL, him_zero] using this
  have hskew_re : (star v ⬝ᵥ (skewPart L *ᵥ v)).re = 0 := by
    have hconj : star (star v ⬝ᵥ (skewPart L *ᵥ v)) =
        -(star v ⬝ᵥ (skewPart L *ᵥ v)) := by
      rw [star_dotProduct_eq, star_star, Matrix.star_mulVec, skewPart_conjTranspose,
        Matrix.vecMul_neg, dotProduct_neg, dotProduct_comm, Matrix.dotProduct_mulVec]
    have := congrArg Complex.re hconj
    simp at this
    linarith
  have hherm_le : (star v ⬝ᵥ (Matrix.hermitianPart L *ᵥ v)).re ≤ 0 := by
    have := hL.re_dotProduct_nonneg v
    simpa [Matrix.neg_mulVec, dotProduct_neg] using this
  have hherm_re0 : (star v ⬝ᵥ (Matrix.hermitianPart L *ᵥ v)).re = 0 := by
    nlinarith
  have hLh_v : Matrix.hermitianPart L *ᵥ v = 0 := by
    have hdot0 : star v ⬝ᵥ (-Matrix.hermitianPart L *ᵥ v) = 0 :=
      Complex.ext (by simp [Matrix.neg_mulVec, dotProduct_neg, hherm_re0])
        (isHermitian_im_dotProduct_zero hL.isHermitian v)
    have hneg0 : -Matrix.hermitianPart L *ᵥ v = 0 :=
      (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hL).mp hdot0
    rw [Matrix.neg_mulVec, neg_eq_zero] at hneg0
    exact hneg0
  have hLs_v : skewPart L *ᵥ v = μ • v := by
    have : (Matrix.hermitianPart L + skewPart L) *ᵥ v = μ • v := by
      rwa [hermitianPart_add_skewPart]
    rw [Matrix.add_mulVec, hLh_v, zero_add] at this
    exact this
  have hLsH_v : (skewPart L)ᴴ *ᵥ v = (-μ) • v := by
    rw [skewPart_conjTranspose, Matrix.neg_mulVec, hLs_v, neg_smul]
  have hpow : ∀ j : ℕ, (skewPart L)ᴴ ^ j *ᵥ v = (-μ) ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hLsH_v, smul_smul,
        pow_succ', mul_comm]
  refine hv0 ((hasHCIndexLe_iff_ker_eq_bot hL m).mp hm v fun j _ ↦ ?_)
  rw [hpow, Matrix.mulVec_smul, hLh_v, smul_zero]

private def hcKernelSubmodule (L : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ j ≤ k, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0}
  zero_mem' j _ := by simp
  add_mem' ha hb j hj := by rw [Matrix.mulVec_add, Matrix.mulVec_add, ha j hj, hb j hj, add_zero]
  smul_mem' c x ha j hj := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ha j hj, smul_zero]

private lemma mem_hcKernelSubmodule (L : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (v : Fin n → ℂ) :
    v ∈ hcKernelSubmodule L k ↔
      ∀ j ≤ k, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0 :=
  Iff.rfl

private lemma hcKernelSubmodule_anti (L : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (hcKernelSubmodule L) :=
  antitone_nat_of_succ_le fun _ _ hv j hj ↦ hv j (Nat.le_succ_of_le hj)

private lemma hcKernelSubmodule_zero (L : Matrix (Fin n) (Fin n) ℂ) :
    hcKernelSubmodule L 0 = LinearMap.ker (Matrix.mulVecLin (Matrix.hermitianPart L)) := by
  ext v
  simp [mem_hcKernelSubmodule]

private lemma hcKernelSubmodule_eq_bot {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L)
    {m : ℕ} (hm : HasHCIndexLe L m) : hcKernelSubmodule L m = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  exact ⟨fun hv ↦ (hasHCIndexLe_iff_ker_eq_bot hL m).mp hm v hv,
    fun hv ↦ hv ▸ Submodule.zero_mem _⟩

/-- If `IsSemiDissipative L` and `IsAsymptoticallyStable L`, then `L` has a finite
hypocoercivity index $m_{HC} \le n - 1$. -/
theorem IsSemiDissipative.exists_hasHCIndex_of_isAsymptoticallyStable
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L) (has : IsAsymptoticallyStable L) :
    ∃ m ≤ n - 1, HasHCIndex L m := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ := (skewPart L)ᴴ
  let K := hcKernelSubmodule L
  have hK_bot : K (n - 1) = ⊥ := by
    by_cases hn0 : n = 0
    · subst hn0
      exact Subsingleton.elim _ _
    · by_contra hne
      have hK0_ne_top : K 0 ≠ ⊤ := by
        intro htop
        have hLh0 : ∀ v : Fin n → ℂ, Matrix.hermitianPart L *ᵥ v = 0 := by
          intro v
          have hv : v ∈ K 0 := htop ▸ Submodule.mem_top
          simpa using hv 0 le_rfl
        have hne_fin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn0)
        have : Nontrivial (Fin n → ℂ) :=
          ⟨⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h hne_fin.some)⟩⟩
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin L)
        obtain ⟨v, hv_eig, hv_ne0⟩ := hμ.exists_hasEigenvector
        have hv_val : L *ᵥ v = μ • v := Module.End.mem_genEigenspace_one.mp hv_eig
        have hre_neg : μ.re < 0 := has μ v hv_ne0 hv_val
        have h1 : star v ⬝ᵥ (L *ᵥ v) = μ * (star v ⬝ᵥ v) := by
          rw [hv_val, dotProduct_smul, smul_eq_mul]
        have hLs_eq : L = skewPart L := by
          have hadd := hermitianPart_add_skewPart L
          have hh0 : Matrix.hermitianPart L = 0 := by
            ext i j
            have hcol := congrFun (hLh0 (Pi.single j 1)) i
            simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hcol
            exact hcol
          rw [hh0, zero_add] at hadd
          exact hadd.symm
        have h2 : star (star v ⬝ᵥ (L *ᵥ v)) = -(star v ⬝ᵥ (L *ᵥ v)) := by
          rw [hLs_eq, star_dotProduct_eq, star_star, Matrix.star_mulVec,
            skewPart_conjTranspose, Matrix.vecMul_neg, dotProduct_neg, dotProduct_comm,
            Matrix.dotProduct_mulVec]
        have h3 := congrArg Complex.re h2
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h3
        have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
          have hne' : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
            fun h ↦ hv_ne0 (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
          have hpos : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hne')
          rw [EuclideanSpace.norm_sq_eq] at hpos
          have heq : (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.normSq_apply, Complex.sq_norm]
            ring
          rwa [heq]
        have h4 : μ.re * (star v ⬝ᵥ v).re = 0 := by
          have := congrArg Complex.re h1
          simp only [Complex.mul_re] at this
          have him : (star v ⬝ᵥ v).im = 0 := by
            simp [dotProduct, Complex.mul_im, mul_comm]
          rw [him, mul_zero, sub_zero] at this
          linarith
        exact hre_neg.ne ((mul_eq_zero.mp h4).resolve_right hnorm_pos.ne')
      have hK0_lt : Module.finrank ℂ (K 0) < n := by
        have hle := Submodule.finrank_le (K 0)
        rw [Module.finrank_pi, Fintype.card_fin] at hle
        refine lt_of_le_of_ne hle fun heq ↦ hK0_ne_top ?_
        exact Submodule.eq_top_of_finrank_eq
          (by rw [Module.finrank_pi, Fintype.card_fin]; exact heq)
      have hfin : ∃ k < n - 1, K (k + 1) = K k := by
        by_contra hstrict
        push Not at hstrict
        have hlt_rank : ∀ k ≤ n - 1, Module.finrank ℂ (K k) + k ≤ n - 1 := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            have hk_lt : k < n - 1 := Nat.lt_of_succ_le hk
            have hle : Module.finrank ℂ (K (k + 1)) ≤ Module.finrank ℂ (K k) :=
              Submodule.finrank_mono (hcKernelSubmodule_anti L (Nat.le_succ k))
            have hne_rank : Module.finrank ℂ (K (k + 1)) ≠ Module.finrank ℂ (K k) :=
              fun heq ↦ hstrict k hk_lt
                (Submodule.eq_of_le_of_finrank_eq (hcKernelSubmodule_anti L (Nat.le_succ k)) heq)
            have hih := ih hk_lt.le
            omega
        have hpos_rank : 0 < Module.finrank ℂ (K (n - 1)) :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
        have hbound := hlt_rank (n - 1) le_rfl
        have h1 : 1 ≤ Module.finrank ℂ (K (n - 1)) := hpos_rank
        have h2 : Module.finrank ℂ (K (n - 1)) + (n - 1) ≤ n - 1 := hbound
        omega
      obtain ⟨k, hk_lt, hKk⟩ := hfin
      have hA_inv : ∀ v ∈ K k, A *ᵥ v ∈ K k := by
        intro v hv
        rw [← hKk] at hv
        intro j hj
        have h1 := hv (j + 1) (Nat.add_le_add_right hj 1)
        rwa [pow_succ, ← Matrix.mulVec_mulVec] at h1
      have hLh_K : ∀ v ∈ K k, Matrix.hermitianPart L *ᵥ v = 0 := fun v hv ↦ by
        simpa using hv 0 (Nat.zero_le k)
      have hK_ne : K k ≠ ⊥ :=
        fun h0 ↦ hne (le_bot_iff.mp (h0 ▸ hcKernelSubmodule_anti L (Nat.le_of_lt hk_lt)))
      let fA : Module.End ℂ (K k) :=
        { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_inv x.1 x.2⟩
          map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
      have : Nontrivial (K k) := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fA
      obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
      have hx_val : A *ᵥ x.1 = μ • x.1 :=
        congrArg Subtype.val (Module.End.mem_genEigenspace_one.mp hx_eig)
      have hx_ne0 : x.1 ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
      have hL_eig : L *ᵥ x.1 = (-μ) • x.1 := by
        have hLs : skewPart L *ᵥ x.1 = (-μ) • x.1 := by
          have : -A *ᵥ x.1 = skewPart L *ᵥ x.1 := by
            simp [A, skewPart_conjTranspose]
          rw [← this, Matrix.neg_mulVec, hx_val, neg_smul]
        rw [← hermitianPart_add_skewPart L, Matrix.add_mulVec, hLh_K x.1 x.2,
          zero_add, hLs]
      have hre_neg : (-μ).re < 0 := has (-μ) x.1 hx_ne0 hL_eig
      have hre_zero : μ.re = 0 := by
        have h1 : star x.1 ⬝ᵥ (A *ᵥ x.1) = μ * (star x.1 ⬝ᵥ x.1) := by
          rw [hx_val, dotProduct_smul, smul_eq_mul]
        have h2 : star (star x.1 ⬝ᵥ (A *ᵥ x.1)) = -(star x.1 ⬝ᵥ (A *ᵥ x.1)) := by
          rw [star_dotProduct_eq, star_star, Matrix.star_mulVec]
          have hAA : Aᴴ = -A := by simp [A, skewPart_conjTranspose]
          rw [hAA, Matrix.vecMul_neg, dotProduct_neg, dotProduct_comm, Matrix.dotProduct_mulVec]
        have h3 := congrArg Complex.re h2
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h3
        have hnorm_pos : 0 < (star x.1 ⬝ᵥ x.1).re := by
          have hne' : (WithLp.toLp 2 x.1 : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
            fun h ↦ hx_ne0 (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
          have hpos : 0 < ‖(WithLp.toLp 2 x.1 : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hne')
          rw [EuclideanSpace.norm_sq_eq] at hpos
          have heq : (star x.1 ⬝ᵥ x.1).re = ∑ i : Fin n, ‖x.1 i‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.normSq_apply, Complex.sq_norm]
            ring
          rwa [heq]
        have h4 : μ.re * (star x.1 ⬝ᵥ x.1).re = 0 := by
          have := congrArg Complex.re h1
          simp only [Complex.mul_re] at this
          have him : (star x.1 ⬝ᵥ x.1).im = 0 := by
            simp [dotProduct, Complex.mul_im, mul_comm]
          rw [him, mul_zero, sub_zero] at this
          linarith
        exact (mul_eq_zero.mp h4).resolve_right hnorm_pos.ne'
      simp [hre_zero] at hre_neg
  have hn1 : HasHCIndexLe L (n - 1) :=
    (hasHCIndexLe_iff_ker_eq_bot hL (n - 1)).mpr fun v hv ↦ by
      have hvK : v ∈ K (n - 1) := hv
      rw [hK_bot] at hvK
      exact hvK
  have hex : ∃ m : ℕ, HasHCIndexLe L m := ⟨n - 1, hn1⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn1, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩

/-- Characterization of asymptotic stability for semi-dissipative matrices via finite HC-index. -/
theorem isAsymptoticallyStable_iff_exists_hasHCIndex {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) :
    IsAsymptoticallyStable L ↔ ∃ m : ℕ, HasHCIndex L m :=
  ⟨fun has ↦ let ⟨m, _, hm⟩ := hL.exists_hasHCIndex_of_isAsymptoticallyStable has; ⟨m, hm⟩,
   fun ⟨_, hm⟩ ↦ hL.isAsymptoticallyStable_of_hasHCIndexLe hm.1⟩

/-- Uniqueness of the hypocoercivity index. -/
theorem HasHCIndex.unique {L : Matrix (Fin n) (Fin n) ℂ} {m₁ m₂ : ℕ}
    (hm₁ : HasHCIndex L m₁) (hm₂ : HasHCIndex L m₂) : m₁ = m₂ := by
  by_contra hne
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact hm₂.2 m₁ hlt hm₁.1
  · exact hne rfl
  · exact hm₁.2 m₂ hgt hm₂.1

/-- Dimension bound $m_{HC}(\mathbf{L}) \le n - 1$ for semi-dissipative matrices
(`RK-kreta_arXiv.tex:175`). -/
theorem hcIndex_le_sub_one {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L)
    {m : ℕ} (hm : HasHCIndex L m) : m ≤ n - 1 := by
  have has : IsAsymptoticallyStable L := hL.isAsymptoticallyStable_of_hasHCIndexLe hm.1
  obtain ⟨m', hm'_le, hm'⟩ := hL.exists_hasHCIndex_of_isAsymptoticallyStable has
  rwa [hm.unique hm']

/-- Rank upper bound $m_{HC}(\mathbf{L}) \le n - \mathrm{rank}(\mathbf{L}_H)$
(`RK-kreta_arXiv.tex:174`). -/
theorem hcIndex_le_sub_rank {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L)
    {m : ℕ} (hm : HasHCIndex L m) :
    m ≤ n - Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
  classical
  let K := hcKernelSubmodule L
  have hrank : Module.finrank ℂ (K 0) =
      n - Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
    have h :=
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.hermitianPart L))
    rw [Module.finrank_pi, Fintype.card_fin, ← hcKernelSubmodule_zero L] at h
    exact Nat.eq_sub_of_add_eq' h
  by_contra hgt
  push Not at hgt
  have hfin : ∃ k < m, K (k + 1) = K k := by
    by_contra hstrict
    push Not at hstrict
    have hlt_rank : ∀ k ≤ m, Module.finrank ℂ (K k) + k ≤ Module.finrank ℂ (K 0) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have hle : Module.finrank ℂ (K (k + 1)) ≤ Module.finrank ℂ (K k) :=
          Submodule.finrank_mono (hcKernelSubmodule_anti L (Nat.le_succ k))
        have hne_rank : Module.finrank ℂ (K (k + 1)) ≠ Module.finrank ℂ (K k) :=
          fun heq ↦ hstrict k hk_lt
            (Submodule.eq_of_le_of_finrank_eq (hcKernelSubmodule_anti L (Nat.le_succ k)) heq)
        have hih := ih hk_lt.le
        omega
    have hbound := hlt_rank m le_rfl
    omega
  obtain ⟨k, hkm, hKk⟩ := hfin
  have hA_inv : ∀ v ∈ K k, (skewPart L)ᴴ *ᵥ v ∈ K k := by
    intro v hv
    rw [← hKk] at hv
    intro j hj
    have h1 := hv (j + 1) (Nat.add_le_add_right hj 1)
    rwa [pow_succ, ← Matrix.mulVec_mulVec] at h1
  have hKk_le : K k ≤ K m := by
    intro v hv j _
    have hpow : ∀ r : ℕ, (skewPart L)ᴴ ^ r *ᵥ v ∈ K k := by
      intro r
      induction r with
      | zero => simpa using hv
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact hA_inv _ ih
    have h0 := hpow j 0 (Nat.zero_le k)
    simpa using h0
  have hKk_bot : K k = ⊥ :=
    le_bot_iff.mp (hKk_le.trans (le_of_eq (hcKernelSubmodule_eq_bot hL hm.1)))
  have hk_le : HasHCIndexLe L k :=
    (hasHCIndexLe_iff_ker_eq_bot hL k).mpr fun v hv ↦ by
      have hvK : v ∈ K k := hv
      rw [hKk_bot] at hvK
      exact hvK
  exact hm.2 k hkm hk_le

/-- Rank lower bound $n \le (m_{HC}(\mathbf{L}) + 1) \cdot \mathrm{rank}(\mathbf{L}_H)$, i.e.,
$\frac{n - \mathrm{rank}(\mathbf{L}_H)}{\mathrm{rank}(\mathbf{L}_H)} \le m_{HC}(\mathbf{L})$
(`RK-kreta_arXiv.tex:174`). -/
theorem rank_mul_hcIndex_succ_ge {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L)
    {m : ℕ} (hm : HasHCIndex L m) :
    n ≤ (m + 1) *
      Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
  classical
  let K := hcKernelSubmodule L
  have hstep : ∀ k : ℕ,
      Module.finrank ℂ (K k) ≤
        Module.finrank ℂ (K (k + 1)) +
          Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
    intro k
    let φ : K k →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun x ↦ Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ (k + 1) *ᵥ x.1)
        map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
    have hker : LinearMap.ker φ ≤ Submodule.comap (K k).subtype (K (k + 1)) := by
      intro x hx j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact x.2 j hjk
      · exact LinearMap.mem_ker.mp hx
    have hker_finrank :
        Module.finrank ℂ (LinearMap.ker φ) ≤ Module.finrank ℂ (K (k + 1)) := by
      refine (Submodule.finrank_mono hker).trans ?_
      rw [← Submodule.finrank_map_subtype_eq (K k) (Submodule.comap (K k).subtype (K (k + 1)))]
      exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
    have hrange_le :
        LinearMap.range φ ≤ LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L)) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(skewPart L)ᴴ ^ (k + 1) *ᵥ x.1, rfl⟩
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_finrank := Submodule.finrank_mono hrange_le
    omega
  have hwalk : ∀ k : ℕ,
      Module.finrank ℂ (K 0) ≤
        Module.finrank ℂ (K k) +
          k * Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      have hmul :
          (k + 1) *
              Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) =
            k * Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) +
              Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
        ring
      omega
  have hrank0 :=
    LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.hermitianPart L))
  rw [Module.finrank_pi, Fintype.card_fin, ← hcKernelSubmodule_zero L] at hrank0
  have hw := hwalk m
  rw [show K m = ⊥ from hcKernelSubmodule_eq_bot hL hm.1, finrank_bot, zero_add] at hw
  have hrank0' :
      Module.finrank ℂ (K 0) +
        Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) = n := by
    linarith [hrank0]
  have hmul1 :
      (m + 1) * Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) =
        m * Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) +
          Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Matrix.hermitianPart L))) := by
    ring
  linarith [hw, hrank0', hmul1]

end StabilityAndHCIndex

/-! ### 4. Linear Autonomous ODE Flow and Lyapunov Monotonicity -/

section ODEFlowAndLyapunov

variable {n : ℕ}

/-- Exact solution $u(t) = e^{t\mathbf{L}} u^0$ of the linear autonomous ODE `\eqref{ODE}`. -/
noncomputable def odeFlow (L : Matrix (Fin n) (Fin n) ℂ) (u₀ : Fin n → ℂ) (t : ℝ) : Fin n → ℂ :=
  NormedSpace.exp (t • L) *ᵥ u₀

/-- The flow $u(t) = e^{t\mathbf{L}} u^0$ solves $\frac{\mathrm{d}u}{\mathrm{d}t} = \mathbf{L} u$
(`\eqref{ODE}`). -/
theorem hasDerivAt_odeFlow (L : Matrix (Fin n) (Fin n) ℂ) (u₀ : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (odeFlow L u₀) (L *ᵥ odeFlow L u₀ t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L)) (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' L t
  let φ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ u₀
        map_add' := fun A B ↦ Matrix.add_mulVec A B u₀
        map_smul' := fun r A ↦ Matrix.smul_mulVec r A u₀ }
  have hφ : ∀ M : Matrix (Fin n) (Fin n) ℂ, φ M = M *ᵥ u₀ := fun _ ↦ rfl
  have hmul : HasDerivAt (fun s : ℝ ↦ φ (NormedSpace.exp (s • L)))
      (φ (L * NormedSpace.exp (t • L))) t :=
    φ.hasFDerivAt.comp_hasDerivAt t hexp
  simp only [hφ] at hmul
  rw [← Matrix.mulVec_mulVec] at hmul
  exact hmul

/-- Squared $\mathbf{P}$-norm $\|u\|_{\mathbf{P}}^2 = \mathrm{Re}\langle u, \mathbf{P} u\rangle$
for a Hermitian positive definite matrix $\mathbf{P}$. -/
def lyapunovNormSq (P : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : ℝ :=
  (star u ⬝ᵥ (P *ᵥ u)).re

/-- Definitional unfolding of `lyapunovNormSq`. -/
theorem lyapunovNormSq_def (P : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    lyapunovNormSq P u = (star u ⬝ᵥ (P *ᵥ u)).re :=
  rfl

/-- Lyapunov dissipation identity `\eqref{ineq.monotonicity}`:
$\frac{\mathrm{d}}{\mathrm{d}t}\|u(t)\|_{\mathbf{P}}^2 =
\mathrm{Re}\langle u(t), (\mathbf{L}^*\mathbf{P} + \mathbf{P}\mathbf{L}) u(t)\rangle$. -/
theorem hasDerivAt_lyapunovNormSq {L P : Matrix (Fin n) (Fin n) ℂ}
    (u₀ : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lyapunovNormSq P (odeFlow L u₀ s))
      (star (odeFlow L u₀ t) ⬝ᵥ ((Lᴴ * P + P * L) *ᵥ odeFlow L u₀ t)).re t := by
  let u := odeFlow L u₀
  have hu : ∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ u s i) ((L *ᵥ u t) i) t := fun i ↦ by
    have hcomp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_odeFlow L u₀ t)
    exact hcomp
  have hstar : ∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ star (u s i)) (star ((L *ᵥ u t) i)) t :=
    fun i ↦ (hu i).star
  have hterm : ∀ i j : Fin n,
      HasDerivAt (fun s : ℝ ↦ star (u s i) * (P i j * u s j))
        (star ((L *ᵥ u t) i) * (P i j * u t j) + star (u t i) * (P i j * (L *ᵥ u t) j)) t := by
    intro i j
    have h2 : HasDerivAt (fun s : ℝ ↦ P i j * u s j) (P i j * (L *ᵥ u t) j) t :=
      (hu j).const_mul (P i j)
    exact (hstar i).mul h2
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, star (u s i) * (P i j * u s j))
        (∑ i : Fin n, ∑ j : Fin n,
          (star ((L *ᵥ u t) i) * (P i j * u t j) + star (u t i) * (P i j * (L *ᵥ u t) j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  have hre :
      HasDerivAt (fun s : ℝ ↦
        (∑ i : Fin n, ∑ j : Fin n, star (u s i) * (P i j * u s j)).re)
        (∑ i : Fin n, ∑ j : Fin n,
          (star ((L *ᵥ u t) i) * (P i j * u t j) + star (u t i) * (P i j * (L *ᵥ u t) j))).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
  have heq : (fun s : ℝ ↦ lyapunovNormSq P (u s)) =
      fun s : ℝ ↦ (∑ i : Fin n, ∑ j : Fin n, star (u s i) * (P i j * u s j)).re := by
    ext s
    unfold lyapunovNormSq
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [heq]
  convert hre using 1
  congr 1
  symm
  have h1 : (∑ i : Fin n, ∑ j : Fin n, star ((L *ᵥ u t) i) * (P i j * u t j)) =
      star (u t) ⬝ᵥ ((Lᴴ * P) *ᵥ u t) := by
    have hdot : star (L *ᵥ u t) ⬝ᵥ (P *ᵥ u t) =
        ∑ i : Fin n, ∑ j : Fin n, star ((L *ᵥ u t) i) * (P i j * u t j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, star (u t i) * (P i j * (L *ᵥ u t) j)) =
      star (u t) ⬝ᵥ ((P * L) *ᵥ u t) := by
    have hdot : star (u t) ⬝ᵥ (P *ᵥ (L *ᵥ u t)) =
        ∑ i : Fin n, ∑ j : Fin n, star (u t i) * (P i j * (L *ᵥ u t) j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← hdot, Matrix.mulVec_mulVec]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec]

/-- Monotonicity of $\|u(t)\|_{\mathbf{P}}^2$ along `\eqref{ODE}` whenever
$\mathbf{L}^*\mathbf{P} + \mathbf{P}\mathbf{L} \le 0$ (`\eqref{ineq.monotonicity}`). -/
theorem lyapunovNormSq_antitone {L P : Matrix (Fin n) (Fin n) ℂ}
    (hLyap : (-(Lᴴ * P + P * L)).PosSemidef) (u₀ : Fin n → ℂ) :
    Antitone (fun t : ℝ ↦ lyapunovNormSq P (odeFlow L u₀ t)) := by
  refine antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_lyapunovNormSq u₀ t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_lyapunovNormSq u₀ t).deriv]
  have hnonneg : 0 ≤ (-(Lᴴ * P + P * L) *ᵥ odeFlow L u₀ t |> fun w ↦
      (star (odeFlow L u₀ t) ⬝ᵥ w).re) := hLyap.re_dotProduct_nonneg (odeFlow L u₀ t)
  dsimp only at hnonneg
  have hneg :
      star (odeFlow L u₀ t) ⬝ᵥ (-(Lᴴ * P + P * L) *ᵥ odeFlow L u₀ t) =
        -(star (odeFlow L u₀ t) ⬝ᵥ ((Lᴴ * P + P * L) *ᵥ odeFlow L u₀ t)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hneg, Complex.neg_re] at hnonneg
  linarith

end ODEFlowAndLyapunov

end Papers.arxiv_2310_19758
