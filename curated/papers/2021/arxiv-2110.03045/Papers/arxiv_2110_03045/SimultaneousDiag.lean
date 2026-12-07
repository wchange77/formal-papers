module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03045.General3DVAR

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Simultaneous Diagonalization Analysis of Iterate-Averaged 3DVAR (`Section 4.2`, `Theorem 1.7`)

Sharp convergence rate analysis of iterate-averaged 3DVAR under the simultaneous
diagonalization hypothesis `Assumption 2'`, where $\Sigma$ and $A^* A$ share an
orthonormal eigenbasis $\{\varphi_i\}_{i \ge 1}$ with polynomial spectral decay
$\sigma_i \asymp i^{-1 - 2\varepsilon}$ and $a_i \asymp i^{-p}$ ($\varepsilon > 0, p > 0$),
without any upper bound on the initial error smoothness $\beta \ge 0$.

## Main declarations

* `Papers.arxiv_2110_03045.AssumptionTwoPrime`: `Assumption 2'`.
* `AssumptionTwoPrime.diag3DVar_bias_norm_sq_le`: Proposition 4.3, establishing
  $\|\bar{I}_n^{\mathrm{bias}}\|_t^2 \lesssim (n/\alpha)^{-2\tau_{\mathrm{b}}}$
  for $\tau_{\mathrm{b}} \le \frac{t(1 + 2\varepsilon) + 2\beta}{2(1 + 2\varepsilon + 2p)}$.
* `AssumptionTwoPrime.diag3DVar_var_mse_le`: Proposition 4.4, establishing
  $\mathbb{E}[\|\bar{I}_n^{\mathrm{var}}\|_t^2] \lesssim
  \frac{\gamma^2}{\alpha}(n/\alpha)^{-\tau_{\mathrm{v}}}$ for
  $\tau_{\mathrm{v}} < \frac{t(1 + 2\varepsilon) + 2\varepsilon}{1 + 2\varepsilon + 2p}$ with
  explicit spectral-tail constant $(1 + \kappa^{-1})$.
* `AssumptionTwoPrime.diag3DVar_mse_le`: Theorem 1.7, combining Propositions 4.3 and 4.4 via
  Corollary 2.7.

## Source correspondence

Corresponds to Assumption $2'$ (`\label{a2p}`, lines 359--383), Theorem 1.7
(`\label{t:msediagonal1}`, lines 385--403), and Section 4.2 (`\label{s:diagonal}`, lines 843--945)
of `main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section SimultaneousDiagonalization

/-- **Assumption $2'$**: simultaneous diagonalization setup in separable real
Hilbert spaces $X, Y$.
* $\Sigma$ and $A^* A$ diagonalize in the same orthonormal basis `bX : HilbertBasis ℕ ℝ X` with
  eigenvalues $\sigma_i \asymp (i + 1)^{-1 - 2\varepsilon}$ and
  $a_i \asymp (i + 1)^{-p}$ ($\varepsilon > 0, p > 0$).
* The initial error $u_0 - u^\dagger$ satisfies
  $\sum_{i=0}^\infty (i + 1)^{2\beta} |u_{0,i} - u^\dagger_i|^2 < \infty$ for $\beta \ge 0$
  (`\eqref{e:sobolev2}`). -/
structure AssumptionTwoPrime {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ℕ ℝ X) (σ a : ℕ → ℝ) (A : X →L[ℝ] Y)
    (α γ ε p β c_low c_high : ℝ) (u₀ u_true : X) : Prop where
  alpha_pos : 0 < α
  gamma_nonneg : 0 ≤ γ
  eps_pos : 0 < ε
  p_pos : 0 < p
  beta_nonneg : 0 ≤ β
  c_low_pos : 0 < c_low
  c_high_pos : 0 < c_high
  c_low_le : c_low ≤ c_high
  sigma_pos : ∀ i : ℕ, 0 < σ i
  sigma_lower : ∀ i : ℕ, c_low * ((i + 1 : ℝ)) ^ (-1 - 2 * ε) ≤ σ i
  sigma_upper : ∀ i : ℕ, σ i ≤ c_high * ((i + 1 : ℝ)) ^ (-1 - 2 * ε)
  a_pos : ∀ i : ℕ, 0 < a i
  a_lower : ∀ i : ℕ, c_low * ((i + 1 : ℝ)) ^ (-p) ≤ a i
  a_upper : ∀ i : ℕ, a i ≤ c_high * ((i + 1 : ℝ)) ^ (-p)
  bddAbove_a_sq : BddAbove (Set.range fun i : ℕ ↦ |(a i) ^ 2|)
  adjoint_comp_eq : A.adjoint.comp A = bX.diagonalCLM (fun i ↦ (a i) ^ 2) bddAbove_a_sq
  init_sobolev : Summable fun i : ℕ ↦ ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2

namespace AssumptionTwoPrime

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {bX : HilbertBasis ℕ ℝ X} {σ a : ℕ → ℝ} {A : X →L[ℝ] Y}
  {α γ ε p β c_low c_high : ℝ} {u₀ u_true : X}

theorem sigma_le_c_high (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    (i : ℕ) : σ i ≤ c_high := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have hm : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
  have hexp : -1 - 2 * ε ≤ 0 := by linarith [h.eps_pos]
  have hp : ((i + 1 : ℝ)) ^ (-1 - 2 * ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hi1 hexp
  calc
    σ i ≤ c_high * ((i + 1 : ℝ)) ^ (-1 - 2 * ε) := h.sigma_upper i
    _ ≤ c_high * 1 := mul_le_mul_of_nonneg_left hp h.c_high_pos.le
    _ = c_high := mul_one _

theorem a_le_c_high (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    (i : ℕ) : a i ≤ c_high := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have hm : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
  have hp : ((i + 1 : ℝ)) ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hi1 (by linarith [h.p_pos])
  calc
    a i ≤ c_high * ((i + 1 : ℝ)) ^ (-p) := h.a_upper i
    _ ≤ c_high * 1 := mul_le_mul_of_nonneg_left hp h.c_high_pos.le
    _ = c_high := mul_one _

theorem bddAbove_abs_sigma (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) :
    BddAbove (Set.range fun i : ℕ ↦ |σ i|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    rw [abs_of_nonneg (h.sigma_pos i).le]
    exact h.sigma_le_c_high i

theorem bddAbove_abs_gramEigval (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) :
    BddAbove (Set.range fun i : ℕ ↦ |σ i * (a i) ^ 2|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    rw [abs_of_nonneg (mul_nonneg (h.sigma_pos i).le (sq_nonneg _))]
    calc
      σ i * (a i) ^ 2 ≤ c_high * c_high ^ 2 :=
        mul_le_mul (h.sigma_le_c_high i)
          (pow_le_pow_left₀ (h.a_pos i).le (h.a_le_c_high i) 2)
          (sq_nonneg _) h.c_high_pos.le

/-- Lower polynomial bound
$\sigma_i a_i^2 \ge c_{\mathrm{low}}^3 (i + 1)^{-(1 + 2\varepsilon + 2p)}$. -/
theorem gramEigval_lower (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    (i : ℕ) :
    c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p)) ≤ σ i * (a i) ^ 2 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have ha_nonneg : 0 ≤ c_low * ((i + 1 : ℝ)) ^ (-p) :=
    mul_nonneg h.c_low_pos.le (Real.rpow_nonneg hi_pos.le _)
  have ha_sq : c_low ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p) ≤ (a i) ^ 2 := by
    have h1 := pow_le_pow_left₀ ha_nonneg (h.a_lower i) 2
    rw [mul_pow, ← Real.rpow_natCast (((i + 1 : ℝ)) ^ (-p)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul hi_pos.le] at h1
    convert h1 using 3
    ring
  calc
    c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p))
        = c_low ^ 3 * (((i + 1 : ℝ)) ^ (-1 - 2 * ε) * ((i + 1 : ℝ)) ^ (-2 * p)) := by
          rw [← Real.rpow_add hi_pos]
          congr 2
          ring
    _ = (c_low * ((i + 1 : ℝ)) ^ (-1 - 2 * ε)) * (c_low ^ 2 * ((i + 1 : ℝ)) ^ (-2 * p)) := by
          ring
    _ ≤ σ i * (a i) ^ 2 :=
        mul_le_mul (h.sigma_lower i) ha_sq
          (mul_nonneg (pow_nonneg h.c_low_pos.le 2) (Real.rpow_nonneg hi_pos.le _))
          (h.sigma_pos i).le

/-- The square root $\Sigma^{1/2}$ of the prior covariance operator in `Assumption 2'`. -/
noncomputable def covSqrtOp (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) :
    X →L[ℝ] X :=
  rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (1 / 2) (by norm_num)

/-- The whitened forward operator $B = A \Sigma^{1/2}$. -/
noncomputable def whitenedOp (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) :
    X →L[ℝ] Y :=
  A.comp h.covSqrtOp

/-- Simultaneous diagonalization of $B^* B$ with eigenvalues $\mu_i = \sigma_i a_i^2$. -/
theorem gramOp_eq_diagonalCLM
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) :
    h.whitenedOp.adjoint.comp h.whitenedOp =
      bX.diagonalCLM (fun i ↦ σ i * (a i) ^ 2) h.bddAbove_abs_gramEigval := by
  ext x
  apply ext_inner_left ℝ
  intro y
  simp only [whitenedOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hSigma_sa : IsSelfAdjoint h.covSqrtOp := by
    dsimp only [covSqrtOp, rpowOp_def]
    exact bX.isSelfAdjoint_diagonalCLM _ _
  rw [← ContinuousLinearMap.adjoint_inner_left A, ← ContinuousLinearMap.comp_apply,
    h.adjoint_comp_eq,
    ← ContinuousLinearMap.adjoint_inner_right (bX.diagonalCLM (fun i ↦ (a i) ^ 2) h.bddAbove_a_sq),
    (bX.isSelfAdjoint_diagonalCLM _ _).adjoint_eq,
    ← ContinuousLinearMap.adjoint_inner_right h.covSqrtOp, hSigma_sa.adjoint_eq]
  rw [← (bX.hasSum_inner_mul_inner y
        (h.covSqrtOp ((bX.diagonalCLM (fun i ↦ (a i) ^ 2) h.bddAbove_a_sq) (h.covSqrtOp x)))
        ).tsum_eq,
      ← (bX.hasSum_inner_mul_inner y
        ((bX.diagonalCLM (fun i ↦ σ i * (a i) ^ 2) h.bddAbove_abs_gramEigval) x)).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [real_inner_comm (bX i) y]
  simp only [← bX.repr_apply_apply, HilbertBasis.repr_diagonalCLM_apply, covSqrtOp, rpowOp_def]
  have hσ_mul : (σ i) ^ (1 / 2 : ℝ) * (σ i) ^ (1 / 2 : ℝ) = σ i := by
    rw [← Real.rpow_add (h.sigma_pos i)]
    norm_num
  calc
    bX.repr y i * ((σ i) ^ (1 / 2 : ℝ) * ((a i) ^ 2 * ((σ i) ^ (1 / 2 : ℝ) * bX.repr x i)))
        = ((σ i) ^ (1 / 2 : ℝ) * (σ i) ^ (1 / 2 : ℝ)) * (a i) ^ 2 *
            (bX.repr x i * bX.repr y i) := by ring
    _ = bX.repr y i * (σ i * (a i) ^ 2 * bX.repr x i) := by rw [hσ_mul]; ring

/-- The 3DVAR gain operator $\mathcal{K} = \alpha^{-1} \Sigma^{1/2} r_{1,\alpha}(B^* B) B^*$. -/
noncomputable def threeDVarGain
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) : Y →L[ℝ] X :=
  α⁻¹ • (h.covSqrtOp.comp
    ((rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
      (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) 1 α h.alpha_pos).comp
      h.whitenedOp.adjoint))

/-- Diagonal action of $I - \mathcal{K} A$ in the simultaneous eigenbasis `bX`. -/
theorem id_sub_threeDVarGain_comp_apply
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) (x : X) :
    (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A) x =
      (rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) 1 α h.alpha_pos) x := by
  apply bX.repr.injective
  ext i
  have hBA_i : bX.repr (h.whitenedOp.adjoint (A x)) i =
      (σ i) ^ (1 / 2 : ℝ) * ((a i) ^ 2 * bX.repr x i) := by
    rw [bX.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    have hcov_bi : h.whitenedOp (bX i) = ((σ i) ^ (1 / 2 : ℝ)) • A (bX i) := by
      dsimp only [whitenedOp, covSqrtOp, rpowOp_def]
      rw [ContinuousLinearMap.comp_apply, bX.diagonalCLM_basis, map_smul]
    rw [hcov_bi, real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left A,
      ← ContinuousLinearMap.comp_apply, h.adjoint_comp_eq,
      bX.inner_diagonalCLM_symm (fun j ↦ (a j) ^ 2) h.bddAbove_a_sq (bX i) x,
      ← bX.repr_apply_apply, HilbertBasis.repr_diagonalCLM_apply]
  have hpos : α + σ i * (a i) ^ 2 ≠ 0 := by
    linarith [h.alpha_pos, mul_nonneg (h.sigma_pos i).le (sq_nonneg (a i))]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    threeDVarGain, smul_apply, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, covSqrtOp, rpowOp_def, rFilterOp_def,
    HilbertBasis.repr_diagonalCLM_apply]
  rw [hBA_i]
  have hσ_mul : (σ i) ^ (1 / 2 : ℝ) * (σ i) ^ (1 / 2 : ℝ) = σ i := by
    rw [← Real.rpow_add (h.sigma_pos i)]
    norm_num
  rw [rFilter_def, pow_one]
  calc
    bX.repr x i - α⁻¹ * ((σ i) ^ (1 / 2 : ℝ) *
        (α / (α + σ i * (a i) ^ 2) * ((σ i) ^ (1 / 2 : ℝ) * ((a i) ^ 2 * bX.repr x i))))
        = bX.repr x i - α⁻¹ * ((σ i) ^ (1 / 2 : ℝ) * (σ i) ^ (1 / 2 : ℝ)) *
            (α / (α + σ i * (a i) ^ 2) * (a i) ^ 2 * bX.repr x i) := by ring
    _ = bX.repr x i - α⁻¹ * σ i * (α / (α + σ i * (a i) ^ 2) * (a i) ^ 2 * bX.repr x i) := by
        rw [hσ_mul]
    _ = α / (α + σ i * (a i) ^ 2) * bX.repr x i := by
        field_simp [h.alpha_pos.ne', hpos]
        ring

/-- Coordinate representation of $\bar{I}_n^{\mathrm{bias}}$ in `bX` (`\eqref{e:bias2}`):
$$\langle \bar{I}_n^{\mathrm{bias}}, \varphi_i \rangle =
  \frac{\alpha}{n} q_{n,\alpha}(\sigma_i a_i^2) (u_{0,i} - u^\dagger_i).$$ -/
theorem threeDVarBiasTerm_repr
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true) (n : ℕ) (i : ℕ) :
    bX.repr (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) i =
      (α / (n : ℝ)) * qFilter n α (σ i * (a i) ^ 2) * bX.repr (u₀ - u_true) i := by
  have hpow : ∀ (k : ℕ) (x : X),
      ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k) x =
        (rFilterOp bX (fun j ↦ σ j * (a j) ^ 2)
          (fun j ↦ mul_nonneg (h.sigma_pos j).le (sq_nonneg _)) k α h.alpha_pos) x := by
    intro k
    induction k with
    | zero => intro x; simp [rFilterOp_zero]
    | succ m ihm =>
      intro x
      rw [pow_succ']
      have hstep :
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) *
            (LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
            x =
          (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A)
            (((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
              x) := rfl
      rw [hstep, ihm, h.id_sub_threeDVarGain_comp_apply]
      apply bX.repr.injective
      ext j
      simp only [rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply, rFilter_succ, rFilter_zero]
      ring
  have heq :
      threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n =
        (α / (n : ℝ)) •
          (qFilterOp bX (fun j ↦ σ j * (a j) ^ 2)
            (fun j ↦ mul_nonneg (h.sigma_pos j).le (sq_nonneg _)) n α h.alpha_pos)
            (u₀ - u_true) := by
    rw [threeDVarBiasTerm_def]
    have hterm : ∀ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) •
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k)
            ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap)
              (u₀ - u_true)) =
        ((n : ℝ)⁻¹) •
          (rFilterOp bX (fun j ↦ σ j * (a j) ^ 2)
            (fun j ↦ mul_nonneg (h.sigma_pos j).le (sq_nonneg _)) (k + 1) α h.alpha_pos)
            (u₀ - u_true) := fun k _ ↦ by
      have h1 :
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k)
            ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap)
              (u₀ - u_true)) =
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^
            (k + 1)) (u₀ - u_true) := by
        rw [pow_succ]
        rfl
      rw [h1, hpow (k + 1)]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
    have hs := congrArg (fun L : X →L[ℝ] X ↦ L (u₀ - u_true))
      (sum_rFilterOp_eq_smul_qFilterOp bX (fun j ↦ σ j * (a j) ^ 2)
        (fun j ↦ mul_nonneg (h.sigma_pos j).le (sq_nonneg _)) n α h.alpha_pos)
    simp only [sum_apply, smul_apply] at hs
    rw [hs, smul_smul, div_eq_inv_mul]
  rw [heq]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, qFilterOp_def,
    HilbertBasis.repr_diagonalCLM_apply]
  ring

/-- **Proposition 4.3**: under `Assumption 2'`, for $t \ge 0$ and
$\tau_{\mathrm{b}} \in [0, 1]$ satisfying `\eqref{e:taucondb}`,
$$\tau_{\mathrm{b}} \le \frac{t(1 + 2\varepsilon) + 2\beta}{2(1 + 2\varepsilon + 2p)},$$
the squared bias satisfies
$$\|\bar{I}_n^{\mathrm{bias}}\|_t^2 \le
  c_{\mathrm{high}}^t c_{\mathrm{low}}^{-6\tau_{\mathrm{b}}}
  \left(\sum_{i=0}^\infty (i + 1)^{2\beta} |u_{0,i} - u^\dagger_i|^2\right)
  \left(\frac{n}{\alpha}\right)^{-2\tau_{\mathrm{b}}}.$$ -/
theorem diag3DVar_bias_norm_sq_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    {τb : ℝ} (hτb0 : 0 ≤ τb) (hτb1 : τb ≤ 1)
    (hτb_le : τb ≤ (t * (1 + 2 * ε) + 2 * β) / (2 * (1 + 2 * ε + 2 * p)))
    {n : ℕ} (hn : 1 ≤ n) :
    bX.hilbertScaleNorm σ (t / 2)
        (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 ≤
      c_high ^ t * c_low ^ (-6 * τb) *
        (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
        ((n : ℝ) / α) ^ (-2 * τb) := by
  have hα_pos : 0 < α := h.alpha_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
  have hcond : 2 * τb * (1 + 2 * ε + 2 * p) - t * (1 + 2 * ε) ≤ 2 * β := by
    have hden : 0 < 2 * (1 + 2 * ε + 2 * p) := by linarith [h.eps_pos, h.p_pos]
    rw [le_div_iff₀ hden] at hτb_le
    linarith
  let C_b : ℝ := c_high ^ t * c_low ^ (-6 * τb)
  have hCb_nonneg : 0 ≤ C_b :=
    mul_nonneg (Real.rpow_nonneg h.c_high_pos.le _) (Real.rpow_nonneg h.c_low_pos.le _)
  have hterm_le : ∀ i : ℕ,
      (σ i) ^ (2 * (t / 2)) *
          (bX.repr
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) i) ^ 2 ≤
        (C_b * ((n : ℝ) / α) ^ (-2 * τb)) *
          (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) := by
    intro i
    rw [h.threeDVarBiasTerm_repr n i]
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t]
    set μi : ℝ := σ i * (a i) ^ 2
    have hμi_pos : 0 < μi := mul_pos (h.sigma_pos i) (sq_pos_of_pos (h.a_pos i))
    have hq_bound : μi ^ τb * qFilter n α μi ≤ ((n : ℝ) / α) ^ (1 - τb) :=
      rpow_mul_qFilter_le_of_le_one n hα_pos hμi_pos.le hτb0 hτb1
    have hq_sq : (α / (n : ℝ)) ^ 2 * qFilter n α μi ^ 2 ≤
        μi ^ (-2 * τb) * ((n : ℝ) / α) ^ (-2 * τb) := by
      have hq_split : qFilter n α μi = μi ^ (-τb) * (μi ^ τb * qFilter n α μi) := by
        rw [← mul_assoc, ← Real.rpow_add hμi_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hq1 : qFilter n α μi ≤ μi ^ (-τb) * ((n : ℝ) / α) ^ (1 - τb) := by
        rw [hq_split]
        exact mul_le_mul_of_nonneg_left hq_bound (Real.rpow_nonneg hμi_pos.le _)
      have hq2 := pow_le_pow_left₀ (qFilter_nonneg n hα_pos hμi_pos.le) hq1 2
      rw [mul_pow, ← Real.rpow_natCast (μi ^ (-τb)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hμi_pos.le, ← Real.rpow_natCast (((n : ℝ) / α) ^ _) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hna_pos.le] at hq2
      have hinv : (α / (n : ℝ)) ^ 2 = ((n : ℝ) / α) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast (α / (n : ℝ)) 2, Nat.cast_ofNat,
          show α / (n : ℝ) = ((n : ℝ) / α) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_div],
          ← Real.rpow_mul hna_pos.le]
        norm_num
      have hmu_exp : μi ^ (-τb * 2) = μi ^ (-2 * τb) := by
        congr 1
        ring
      calc
        (α / (n : ℝ)) ^ 2 * qFilter n α μi ^ 2
            ≤ ((n : ℝ) / α) ^ (-2 : ℝ) *
                (μi ^ (-τb * 2) * ((n : ℝ) / α) ^ ((1 - τb) * 2)) := by
              rw [hinv]
              exact mul_le_mul_of_nonneg_left hq2 (Real.rpow_nonneg hna_pos.le _)
        _ = μi ^ (-τb * 2) *
              (((n : ℝ) / α) ^ (-2 : ℝ) * ((n : ℝ) / α) ^ ((1 - τb) * 2)) := by
              ring
        _ = μi ^ (-2 * τb) * ((n : ℝ) / α) ^ (-2 * τb) := by
              rw [hmu_exp, ← Real.rpow_add hna_pos]
              congr 2
              ring
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hσ_t : (σ i) ^ t ≤ c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) := by
      have h1 := Real.rpow_le_rpow (h.sigma_pos i).le (h.sigma_upper i) ht0
      rw [Real.mul_rpow h.c_high_pos.le (Real.rpow_nonneg hi_pos.le _),
        ← Real.rpow_mul hi_pos.le] at h1
      convert h1 using 3
      ring
    have hμ_tau : μi ^ (-2 * τb) ≤
        c_low ^ (-6 * τb) * ((i + 1 : ℝ)) ^ (2 * τb * (1 + 2 * ε + 2 * p)) := by
      have hlow_pos : 0 < c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p)) :=
        mul_pos (pow_pos h.c_low_pos 3) (Real.rpow_pos_of_pos hi_pos _)
      have h1 : μi ^ (-2 * τb) ≤
          (c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p))) ^ (-2 * τb) :=
        Real.rpow_le_rpow_of_nonpos hlow_pos (h.gramEigval_lower i) (by linarith)
      rw [Real.mul_rpow (pow_nonneg h.c_low_pos.le 3) (Real.rpow_nonneg hi_pos.le _),
        ← Real.rpow_natCast c_low 3, Nat.cast_ofNat, ← Real.rpow_mul h.c_low_pos.le,
        ← Real.rpow_mul hi_pos.le] at h1
      have hexp1 : (3 : ℝ) * (-2 * τb) = -6 * τb := by ring
      have hexp2 : -(1 + 2 * ε + 2 * p) * (-2 * τb) = 2 * τb * (1 + 2 * ε + 2 * p) := by ring
      rwa [hexp1, hexp2] at h1
    have hi_exp :
        ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) * ((i + 1 : ℝ)) ^ (2 * τb * (1 + 2 * ε + 2 * p)) ≤
          ((i + 1 : ℝ)) ^ (2 * β) := by
      rw [← Real.rpow_add hi_pos]
      exact Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
    have hwt : (σ i) ^ t * μi ^ (-2 * τb) ≤ C_b * ((i + 1 : ℝ)) ^ (2 * β) := by
      calc
        (σ i) ^ t * μi ^ (-2 * τb)
            ≤ (c_high ^ t * ((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε))) *
                (c_low ^ (-6 * τb) * ((i + 1 : ℝ)) ^ (2 * τb * (1 + 2 * ε + 2 * p))) :=
              mul_le_mul hσ_t hμ_tau (Real.rpow_nonneg hμi_pos.le _)
                (mul_nonneg (Real.rpow_nonneg h.c_high_pos.le _) (Real.rpow_nonneg hi_pos.le _))
        _ = C_b * (((i + 1 : ℝ)) ^ (-t * (1 + 2 * ε)) *
              ((i + 1 : ℝ)) ^ (2 * τb * (1 + 2 * ε + 2 * p))) := by
              dsimp only [C_b]; ring
        _ ≤ C_b * ((i + 1 : ℝ)) ^ (2 * β) := mul_le_mul_of_nonneg_left hi_exp hCb_nonneg
    calc
      (σ i) ^ t * ((α / (n : ℝ)) * qFilter n α μi * bX.repr (u₀ - u_true) i) ^ 2
          = (σ i) ^ t * ((α / (n : ℝ)) ^ 2 * qFilter n α μi ^ 2) *
              (bX.repr (u₀ - u_true) i) ^ 2 := by
            ring
      _ ≤ (σ i) ^ t * (μi ^ (-2 * τb) * ((n : ℝ) / α) ^ (-2 * τb)) *
            (bX.repr (u₀ - u_true) i) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_sq (Real.rpow_nonneg (h.sigma_pos i).le _))
            (sq_nonneg _)
      _ = ((σ i) ^ t * μi ^ (-2 * τb)) * ((n : ℝ) / α) ^ (-2 * τb) *
            (bX.repr (u₀ - u_true) i) ^ 2 := by ring
      _ ≤ (C_b * ((i + 1 : ℝ)) ^ (2 * β)) * ((n : ℝ) / α) ^ (-2 * τb) *
            (bX.repr (u₀ - u_true) i) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwt (by positivity)) (sq_nonneg _)
      _ = (C_b * ((n : ℝ) / α) ^ (-2 * τb)) *
            (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) := by ring
  rw [bX.hilbertScaleNorm_sq (fun i ↦ (h.sigma_pos i).le)]
  have hrhs_summ : Summable fun i : ℕ ↦
      (C_b * ((n : ℝ) / α) ^ (-2 * τb)) *
        (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) :=
    h.init_sobolev.mul_left _
  have hlhs_summ : Summable fun i : ℕ ↦
      (σ i) ^ (2 * (t / 2)) *
        (bX.repr
          (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) i) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
      hterm_le hrhs_summ
  calc
    ∑' i : ℕ, (σ i) ^ (2 * (t / 2)) *
        (bX.repr
          (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) i) ^ 2
        ≤ ∑' i : ℕ, (C_b * ((n : ℝ) / α) ^ (-2 * τb)) *
            (((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) :=
          hlhs_summ.tsum_le_tsum hterm_le hrhs_summ
    _ = c_high ^ t * c_low ^ (-6 * τb) *
          (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
          ((n : ℝ) / α) ^ (-2 * τb) := by
        rw [tsum_mul_left]
        dsimp only [C_b]
        ring

/-- Cylindrical white-noise variance term $\bar{I}_n^{\mathrm{var}}$ from Lemma 2.7
(`\eqref{e:var2}`) under `Assumption 2'`:
$$\bar{I}_n^{\mathrm{var}}(\omega) =
  \frac{1}{n} \sum_{j=0}^{n-1}
  \left(\Sigma^{1/2} q_{n - j, \alpha}(B^* B) B^* \xi_{j+1}\right)(\omega).$$ -/
noncomputable def threeDVarVarTermCyl
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
    whiteNoiseApply P bY
      (h.covSqrtOp.comp
        ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
          (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - j) α h.alpha_pos).comp
          h.whitenedOp.adjoint))
      ξ (j + 1) ω

/-- Cylindrical white-noise iterate-averaged 3DVAR estimation error
$\bar{v}_n(\omega) = \bar{I}_n^{\mathrm{var}}(\omega) + \bar{I}_n^{\mathrm{bias}}$
under `Assumption 2'`. -/
noncomputable def iterateAvgThreeDVarErrorCyl
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  h.threeDVarVarTermCyl P bY ξ n ω +
    threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n

private lemma threeDVarVarTerm_eq_diag
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    (η : ℕ → Y) (n : ℕ) :
    threeDVarVarTerm h.threeDVarGain.toLinearMap A.toLinearMap η n =
      ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
        h.covSqrtOp
          ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
            (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - j) α h.alpha_pos)
            (h.whitenedOp.adjoint (η (j + 1)))) :=
  threeDVarVarTerm_eq_qFilter h.threeDVarGain.toLinearMap A.toLinearMap
    h.covSqrtOp.toLinearMap h.whitenedOp.adjoint.toLinearMap
    (fun k ↦ (rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
      (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) k α h.alpha_pos).toLinearMap)
    (fun k ↦ (qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
      (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) k α h.alpha_pos).toLinearMap)
    α h.alpha_pos.ne' η n
    (fun _ ↦ rfl)
    (fun k w ↦ by
      have hind : ∀ (m : ℕ) (u : X),
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
            u =
          (rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
            (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α h.alpha_pos) u := by
        intro m
        induction m with
        | zero => intro u; simp [rFilterOp_zero]
        | succ r ihr =>
          intro u
          rw [pow_succ']
          have hstep :
              ((LinearMap.id (R := ℝ) (M := X) -
                  h.threeDVarGain.toLinearMap.comp A.toLinearMap) *
                (LinearMap.id (R := ℝ) (M := X) -
                  h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ r) u =
              (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A)
                (((LinearMap.id (R := ℝ) (M := X) -
                  h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ r) u) := rfl
          rw [hstep, ihr, h.id_sub_threeDVarGain_comp_apply]
          apply bX.repr.injective
          ext j
          simp only [rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply,
            rFilter_succ, rFilter_zero]
          ring
      have hsucc :
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k)
            (h.covSqrtOp
              ((rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
                (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) 1 α h.alpha_pos) w)) =
          h.covSqrtOp
            ((rFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
              (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (k + 1) α h.alpha_pos) w) := by
        rw [hind k]
        apply bX.repr.injective
        ext j
        simp only [covSqrtOp, rpowOp_def, rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply,
          rFilter_succ, rFilter_zero]
        ring
      exact hsucc)
    (fun m w ↦ by
      have hs := sum_rFilterOp_eq_smul_qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α h.alpha_pos
      simpa only [ContinuousLinearMap.coe_coe, sum_apply, smul_apply] using
        congrArg (fun M : X →L[ℝ] X ↦ M w) hs)

/-- Finite-dimensional specialization: when `ιY` is finite, `threeDVarVarTermCyl` agrees almost
surely with `threeDVarVarTerm` applied to the $Y$-valued white-noise process
$\eta_k(\omega) = \sum_m \xi_{k,m}(\omega) b_{Y,m}$. -/
theorem threeDVarVarTermCyl_eq_of_fintype
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [Fintype ιY] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (n : ℕ) :
    h.threeDVarVarTermCyl P bY ξ n =ᵐ[P]
      fun ω ↦ threeDVarVarTerm h.threeDVarGain.toLinearMap A.toLinearMap
        (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n := by
  have hall :
      ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
        whiteNoiseApply P bY
            (h.covSqrtOp.comp
              ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
                (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - j) α h.alpha_pos).comp
                h.whitenedOp.adjoint))
            ξ (j + 1) ω =
          (h.covSqrtOp.comp
            ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
              (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - j) α h.alpha_pos).comp
              h.whitenedOp.adjoint))
            (∑ m : ιY, ξ (j + 1) m ω • bY m) :=
    (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
      whiteNoiseApply_eq_apply_of_fintype hξ bY _ (j + 1)
  filter_upwards [hall] with ω hω
  rw [h.threeDVarVarTerm_eq_diag (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n, threeDVarVarTermCyl]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply] using hω j hj

/-- Finite-dimensional specialization: when `ιY` is finite and `1 ≤ n`,
`iterateAvgThreeDVarErrorCyl` agrees almost surely with `iterateAvg (threeDVarSeq ...) n - u_true`.
-/
theorem iterateAvgThreeDVarErrorCyl_eq_of_fintype
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY Ω : Type*} [Fintype ιY] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    h.iterateAvgThreeDVarErrorCyl P bY ξ n =ᵐ[P]
      fun ω ↦ iterateAvg
        (threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
          (fun k ↦ A u_true + ∑ m : ιY, ξ k m ω • bY m)) n - u_true := by
  filter_upwards [h.threeDVarVarTermCyl_eq_of_fintype bY hξ n] with ω hω
  rw [iterateAvgThreeDVarErrorCyl, hω]
  have h1 := iterateAvg_threeDVarErrorSeq_eq h.threeDVarGain.toLinearMap A.toLinearMap
    u₀ u_true (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n
  have hsub :
      iterateAvg
          (fun k ↦ threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
            (fun j ↦ A.toLinearMap u_true + ∑ m : ιY, ξ j m ω • bY m) k - u_true) n =
        iterateAvg
          (threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
            (fun j ↦ A u_true + ∑ m : ιY, ξ j m ω • bY m)) n - u_true := by
    simp only [iterateAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ n u_true, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    rfl
  rw [← hsub, h1, add_comm]

private lemma summable_diag_whiteNoise_sq
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {ιY : Type*} (bY : HilbertBasis ιY ℝ Y)
    {r_exp : ℝ} (hr0 : 0 ≤ r_exp) (j : ℕ) :
    (Summable fun m : ιY ↦
      ‖((rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((r_exp + 2) / 2)
          (by linarith)).comp
        ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
          (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) j α h.alpha_pos).comp
          A.adjoint)) (bY m)‖ ^ 2) ∧
      (∑' m : ιY,
        ‖((rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((r_exp + 2) / 2)
            (by linarith)).comp
          ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
            (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) j α h.alpha_pos).comp
            A.adjoint)) (bY m)‖ ^ 2) =
        ∑' i : ℕ, (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2 := by
  let M_r : Y →L[ℝ] X :=
    (rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((r_exp + 2) / 2)
      (by linarith)).comp
      ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) j α h.alpha_pos).comp
        A.adjoint)
  have hterm_mi : ∀ (m : ιY) (i : ℕ),
      ‖⟪bX i, M_r (bY m)⟫‖ ^ 2 =
        (σ i) ^ (r_exp + 2) * qFilter j α (σ i * (a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2 := by
    intro m i
    have hcoord : bX.repr (M_r (bY m)) i =
        (σ i) ^ ((r_exp + 2) / 2) * qFilter j α (σ i * (a i) ^ 2) * ⟪A (bX i), bY m⟫ := by
      simp only [M_r, ContinuousLinearMap.comp_apply, rpowOp_def, qFilterOp_def,
        HilbertBasis.repr_diagonalCLM_apply]
      rw [bX.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
      ring
    rw [← bX.repr_apply_apply, hcoord, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul (h.sigma_pos i).le]
    have h2r : (r_exp + 2) / 2 * 2 = r_exp + 2 := by ring
    rw [h2r]
  have henn :
      (∑' m : ιY, ENNReal.ofReal (‖M_r (bY m)‖ ^ 2)) =
        ∑' i : ℕ, ENNReal.ofReal
          ((σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) := by
    calc
      (∑' m : ιY, ENNReal.ofReal (‖M_r (bY m)‖ ^ 2))
          = ∑' m : ιY, ∑' i : ℕ, ENNReal.ofReal (‖⟪bX i, M_r (bY m)⟫‖ ^ 2) := by
            refine tsum_congr fun m ↦ ?_
            rw [← bX.tsum_norm_sq_inner (M_r (bY m)),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
                (bX.summable_norm_sq_inner _)]
      _ = ∑' i : ℕ, ∑' m : ιY,
            ENNReal.ofReal
              ((σ i) ^ (r_exp + 2) * qFilter j α (σ i * (a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2) := by
          rw [tsum_comm]
          refine tsum_congr fun i ↦ tsum_congr fun m ↦ ?_
          rw [hterm_mi m i]
      _ = ∑' i : ℕ, ENNReal.ofReal
            ((σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) := by
          refine tsum_congr fun i ↦ ?_
          have hsumm_m : Summable fun m : ιY ↦
              (σ i) ^ (r_exp + 2) * qFilter j α (σ i * (a i) ^ 2) ^ 2 * ⟪A (bX i), bY m⟫ ^ 2 := by
            have h1 := (bY.summable_norm_sq_inner (A (bX i))).mul_left
              ((σ i) ^ (r_exp + 2) * qFilter j α (σ i * (a i) ^ 2) ^ 2)
            refine h1.congr fun m ↦ ?_
            rw [real_inner_comm (bY m), Real.norm_eq_abs, sq_abs]
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
              (sq_nonneg _)) hsumm_m, tsum_mul_left]
          have ha_parseval : ∑' m : ιY, ⟪A (bX i), bY m⟫ ^ 2 = (a i) ^ 2 := by
            have h1 : ∑' m : ιY, ‖⟪bY m, A (bX i)⟫‖ ^ 2 = ‖A (bX i)‖ ^ 2 :=
              bY.tsum_norm_sq_inner (A (bX i))
            have h2 : (fun m : ιY ↦ ‖⟪bY m, A (bX i)⟫‖ ^ 2) =
                fun m : ιY ↦ ⟪A (bX i), bY m⟫ ^ 2 := by
              ext m; rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
            rw [h2, ← inner_adjoint_comp_self_eq_norm_sq A (bX i), h.adjoint_comp_eq,
              bX.diagonalCLM_basis, inner_smul_left, real_inner_self_eq_norm_sq,
              bX.orthonormal.1 i, one_pow, mul_one] at h1
            exact h1
          rw [ha_parseval]
          congr 1
          ring
  have hnonneg_rhs : ∀ i : ℕ,
      0 ≤ (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2 :=
    fun i ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
      (sq_nonneg _)
  have hrhs_summ : Summable fun i : ℕ ↦
      (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2 := by
    have hs_p : Summable fun i : ℕ ↦ ((i + 1 : ℝ)) ^ (-1 - 2 * ε) := by
      have hs1 := (Real.summable_nat_rpow_inv (p := 1 + 2 * ε)).mpr (by linarith [h.eps_pos])
      have hs2 : Summable fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + 2 * ε))⁻¹ :=
        (summable_nat_add_iff 1).mpr hs1
      refine hs2.congr fun i ↦ ?_
      push_cast; rw [← Real.rpow_neg (by positivity)]; congr 1; ring
    have hconst_nonneg : 0 ≤ c_high ^ (r_exp + 2) * c_high ^ 2 * ((j : ℝ) / α) ^ 2 := by
      have := h.c_high_pos; have := h.alpha_pos; positivity
    refine Summable.of_nonneg_of_le hnonneg_rhs (fun i ↦ ?_)
      (hs_p.mul_left (c_high ^ (r_exp + 2) * c_high ^ 2 * ((j : ℝ) / α) ^ 2))
    have hq_le : qFilter j α (σ i * (a i) ^ 2) ^ 2 ≤ ((j : ℝ) / α) ^ 2 :=
      pow_le_pow_left₀
        (qFilter_nonneg j h.alpha_pos (mul_nonneg (h.sigma_pos i).le (sq_nonneg _)))
        (qFilter_le_div j h.alpha_pos (mul_nonneg (h.sigma_pos i).le (sq_nonneg _))) 2
    have ha_le : (a i) ^ 2 ≤ c_high ^ 2 :=
      pow_le_pow_left₀ (h.a_pos i).le (h.a_le_c_high i) 2
    have hsig_r1 : (σ i) ^ (r_exp + 1) ≤ c_high ^ (r_exp + 1) :=
      Real.rpow_le_rpow (h.sigma_pos i).le (h.sigma_le_c_high i) (by linarith)
    have hsig_r2 : (σ i) ^ (r_exp + 2) ≤
        c_high ^ (r_exp + 2) * ((i + 1 : ℝ)) ^ (-1 - 2 * ε) := by
      have hsplit : (σ i) ^ (r_exp + 2) = (σ i) ^ (r_exp + 1) * σ i := by
        rw [show r_exp + 2 = (r_exp + 1) + 1 by ring, Real.rpow_add (h.sigma_pos i), Real.rpow_one]
      have hch_split : c_high ^ (r_exp + 2) = c_high ^ (r_exp + 1) * c_high := by
        rw [show r_exp + 2 = (r_exp + 1) + 1 by ring, Real.rpow_add h.c_high_pos, Real.rpow_one]
      rw [hsplit, hch_split, mul_assoc]
      exact mul_le_mul hsig_r1 (h.sigma_upper i) (h.sigma_pos i).le
        (Real.rpow_nonneg h.c_high_pos.le _)
    calc
      (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2
          ≤ (c_high ^ (r_exp + 2) * ((i + 1 : ℝ)) ^ (-1 - 2 * ε)) *
              c_high ^ 2 * ((j : ℝ) / α) ^ 2 := by
            have := h.c_high_pos; have := h.alpha_pos
            gcongr
      _ = c_high ^ (r_exp + 2) * c_high ^ 2 * ((j : ℝ) / α) ^ 2 *
            ((i + 1 : ℝ)) ^ (-1 - 2 * ε) := by ring
  have hlhs_summ : Summable fun m : ιY ↦ ‖M_r (bY m)‖ ^ 2 := by
    refine summable_of_sum_le
      (c := ∑' i : ℕ, (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    have hs_le :
        ENNReal.ofReal (∑ m ∈ s, ‖M_r (bY m)‖ ^ 2) ≤
          ENNReal.ofReal
            (∑' i : ℕ, (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) := by
      calc
        ENNReal.ofReal (∑ m ∈ s, ‖M_r (bY m)‖ ^ 2)
            = ∑ m ∈ s, ENNReal.ofReal (‖M_r (bY m)‖ ^ 2) :=
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑' m : ιY, ENNReal.ofReal (‖M_r (bY m)‖ ^ 2) := sum_le_tsum s
        _ = ∑' i : ℕ, ENNReal.ofReal
              ((σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) := henn
        _ = ENNReal.ofReal
              (∑' i : ℕ, (σ i) ^ (r_exp + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) :=
              (ENNReal.ofReal_tsum_of_nonneg hnonneg_rhs hrhs_summ).symm
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnonneg_rhs)).mp hs_le
  refine ⟨hlhs_summ, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
    (tsum_nonneg hnonneg_rhs),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hlhs_summ,
    ENNReal.ofReal_tsum_of_nonneg hnonneg_rhs hrhs_summ]
  exact henn

/-- **Proposition 4.4**: under `Assumption 2'`, for $t \ge 0$ and
$\tau_{\mathrm{v}} \in [0, 1]$ satisfying `\eqref{e:taucondv}`,
$$\tau_{\mathrm{v}} < \frac{t(1 + 2\varepsilon) + 2\varepsilon}{1 + 2\varepsilon + 2p},$$
the expected squared variance error satisfies
$$\mathbb{E}\left[\|\bar{I}_n^{\mathrm{var}}\|_t^2\right] \le
  4 c_{\mathrm{high}}^{t + 1} c_{\mathrm{low}}^{-3\tau_{\mathrm{v}}}
  \left(1 + \frac{1}{(t(1 + 2\varepsilon) + 2\varepsilon) -
    \tau_{\mathrm{v}}(1 + 2\varepsilon + 2p)}\right)
  \frac{\gamma^2}{\alpha} \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem diag3DVar_var_mse_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    {τv : ℝ} (hτv0 : 0 ≤ τv) (hτv1 : τv ≤ 1)
    (hτv_lt : τv < (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p))
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 ∂P ≤
      4 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
        (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
        (γ ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
  have hα_pos : 0 < α := h.alpha_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
  let κ : ℝ := (t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p)
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hden : 0 < 1 + 2 * ε + 2 * p := by linarith [h.eps_pos, h.p_pos]
    rw [lt_div_iff₀ hden] at hτv_lt
    linarith
  let sigmaHalfT : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
  let sigmaHalfT2 : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((t + 2) / 2) (by linarith)
  let K_raw : ℕ → (Y →L[ℝ] X) := fun m ↦
    h.covSqrtOp.comp
      ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α hα_pos).comp
        h.whitenedOp.adjoint)
  -- Define L k : Y →L[ℝ] X for k ∈ Icc 1 n so Σ^{t/2} I_n^{var} = ∑_{k=1}^n L k (ξ k)
  let L : ℕ → (Y →L[ℝ] X) := fun k ↦
    ((n : ℝ)⁻¹) • (sigmaHalfT2.comp
      ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - k + 1) α hα_pos).comp
        A.adjoint))
  have hB_adj : h.whitenedOp.adjoint = h.covSqrtOp.comp A.adjoint := by
    ext z; apply ext_inner_left ℝ; intro w
    dsimp only [whitenedOp, covSqrtOp, rpowOp_def]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← ContinuousLinearMap.adjoint_inner_right A,
      ← ContinuousLinearMap.adjoint_inner_right (bX.diagonalCLM _ _),
      (bX.isSelfAdjoint_diagonalCLM _ _).adjoint_eq]
  have hK_raw_eq : ∀ m : ℕ,
      K_raw m =
        (rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 2) / 2)
          (by linarith)).comp
          ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
            (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α hα_pos).comp
            A.adjoint) := by
    intro m
    have hcov2 :
        h.covSqrtOp.comp h.covSqrtOp =
          rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 2) / 2)
            (by linarith) := by
      dsimp only [covSqrtOp]
      rw [rpowOp_comp_rpowOp]
      congr 1
      norm_num
    ext y
    apply bX.repr.injective
    ext i
    simp only [K_raw, hB_adj, ← hcov2, ContinuousLinearMap.comp_apply, covSqrtOp, rpowOp_def,
      qFilterOp_def, HilbertBasis.repr_diagonalCLM_apply]
    ring
  have hK_raw_summ : ∀ m : ℕ, Summable fun r : ιY ↦ ‖K_raw m (bY r)‖ ^ 2 := fun m ↦ by
    rw [hK_raw_eq m]
    exact (h.summable_diag_whiteNoise_sq bY (r_exp := 0) le_rfl m).1
  have hL_summ : ∀ k ∈ Finset.Icc 1 n, Summable fun r : ιY ↦ ‖L k (bY r)‖ ^ 2 := by
    intro k _
    have ht_summ := (h.summable_diag_whiteNoise_sq bY ht0 (n - k + 1)).1
    refine (ht_summ.mul_left (((n : ℝ)⁻¹) ^ 2)).congr fun r ↦ ?_
    simp only [L, sigmaHalfT2, smul_apply, ContinuousLinearMap.comp_apply,
      norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
  have hae_var :
      (fun ω ↦ bX.hilbertScaleNorm σ (t / 2) (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) =ᵐ[P]
        fun ω ↦ ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2 := by
    have hall :
        ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) =
            whiteNoiseApply P bY ((((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j))) ξ (j + 1) ω :=
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
        whiteNoiseApply_comp_ae hξ bY (hK_raw_summ (n - j)) (((n : ℝ)⁻¹) • sigmaHalfT) (j + 1)
    filter_upwards [hall] with ω hω
    rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith)]
    congr 2
    have hcomp_eq : ∀ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j)) = L (j + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      ext y
      apply bX.repr.injective
      ext i
      simp only [K_raw, L, hB_adj, hsub, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        sigmaHalfT, sigmaHalfT2, covSqrtOp, rpowOp_def, qFilterOp_def,
        HilbertBasis.repr_diagonalCLM_apply]
      have hpow : (σ i) ^ (t / 2) * ((σ i) ^ ((1 : ℝ) / 2) * ((σ i) ^ ((1 : ℝ) / 2))) =
          (σ i) ^ ((t + 2) / 2) := by
        rw [← Real.rpow_add (h.sigma_pos i), ← Real.rpow_add (h.sigma_pos i)]
        congr 1
        ring
      calc
        (n : ℝ)⁻¹ * ((σ i) ^ (t / 2) * ((σ i) ^ ((1 : ℝ) / 2) *
            (qFilter (n - j) α (σ i * (a i) ^ 2) * ((σ i) ^ ((1 : ℝ) / 2) *
              bX.repr (A.adjoint y) i))))
            = (n : ℝ)⁻¹ * (((σ i) ^ (t / 2) * ((σ i) ^ ((1 : ℝ) / 2) * (σ i) ^ ((1 : ℝ) / 2))) *
                (qFilter (n - j) α (σ i * (a i) ^ 2) * bX.repr (A.adjoint y) i)) := by ring
        _ = (n : ℝ)⁻¹ * ((σ i) ^ ((t + 2) / 2) *
              (qFilter (n - j) α (σ i * (a i) ^ 2) * bX.repr (A.adjoint y) i)) := by rw [hpow]
    calc
      sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)
          = ∑ j ∈ Finset.range n,
              (((n : ℝ)⁻¹) • sigmaHalfT)
                (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) := by
            simp only [threeDVarVarTermCyl, K_raw, map_smul, map_sum, Finset.smul_sum, smul_apply]
      _ = ∑ j ∈ Finset.range n, whiteNoiseApply P bY (L (j + 1)) ξ (j + 1) ω := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hω j hj, hcomp_eq j hj]
      _ = ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
            refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hj' := Finset.mem_range.mp hj
              simp only [Finset.mem_Icc]
              omega
            · intro j₁ _ j₂ _ heq
              dsimp only at heq
              omega
            · intro k hk
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
              refine ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
            · intro _ _
              rfl
  rw [integral_congr_ae hae_var, integral_norm_sq_sum_whiteNoiseApply hξ bY L n hL_summ]
  -- Evaluate ∑' m : ιY, ‖L k (bY m)‖^2 =
  --   (n⁻¹)^2 * ∑' i : ℕ, σ_i^{t+2} a_i^2 q_{n-k+1,α}(σ_i a_i^2)^2
  let C_v : ℝ := c_high ^ (t + 1) * c_low ^ (-3 * τv)
  have hCv_nonneg : 0 ≤ C_v :=
    mul_nonneg (Real.rpow_nonneg h.c_high_pos.le _) (Real.rpow_nonneg h.c_low_pos.le _)
  have hmode_bound : ∀ {j : ℕ}, 1 ≤ j →
      (∑' i : ℕ, (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2) ≤
        C_v * (1 + κ⁻¹) * ((j : ℝ) / α) ^ (1 - τv) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hja_pos : 0 < (j : ℝ) / α := div_pos hj_pos hα_pos
    have hterm_i : ∀ i : ℕ,
        (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2 ≤
          (C_v * ((j : ℝ) / α) ^ (1 - τv)) * ((i + 1 : ℝ)) ^ (-1 - κ) := by
      intro i
      set μi : ℝ := σ i * (a i) ^ 2
      have hμi_pos : 0 < μi := mul_pos (h.sigma_pos i) (sq_pos_of_pos (h.a_pos i))
      have hp0 : 0 ≤ (1 + τv) / 2 := by positivity
      have hp1 : (1 + τv) / 2 ≤ 1 := by linarith
      have hq_bound : μi ^ ((1 + τv) / 2) * qFilter j α μi ≤
          ((j : ℝ) / α) ^ (1 - (1 + τv) / 2) :=
        rpow_mul_qFilter_le_of_le_one j hα_pos hμi_pos.le hp0 hp1
      have hq_sq : μi * qFilter j α μi ^ 2 ≤ μi ^ (-τv) * ((j : ℝ) / α) ^ (1 - τv) := by
        have hsplit : μi * qFilter j α μi ^ 2 =
            μi ^ (-τv) * (μi ^ ((1 + τv) / 2) * qFilter j α μi) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (μi ^ _) 2, Nat.cast_ofNat,
            ← Real.rpow_mul hμi_pos.le, ← mul_assoc, ← Real.rpow_add hμi_pos]
          have hexp : -τv + (1 + τv) / 2 * 2 = 1 := by ring
          rw [hexp, Real.rpow_one]
        rw [hsplit]
        have hsq := pow_le_pow_left₀
          (mul_nonneg (Real.rpow_nonneg hμi_pos.le _) (qFilter_nonneg j hα_pos hμi_pos.le))
          hq_bound 2
        rw [← Real.rpow_natCast (((j : ℝ) / α) ^ _) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hja_pos.le] at hsq
        have hexp2 : (1 - (1 + τv) / 2) * 2 = 1 - τv := by ring
        rw [hexp2] at hsq
        exact mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hμi_pos.le _)
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hσ_t1 : (σ i) ^ (t + 1) ≤
          c_high ^ (t + 1) * ((i + 1 : ℝ)) ^ (-(t + 1) * (1 + 2 * ε)) := by
        have h1 : (σ i) ^ (t + 1) ≤ (c_high * ((i + 1 : ℝ)) ^ (-1 - 2 * ε)) ^ (t + 1) :=
          Real.rpow_le_rpow (h.sigma_pos i).le (h.sigma_upper i) (by linarith)
        rw [Real.mul_rpow h.c_high_pos.le (Real.rpow_nonneg hi_pos.le _),
          ← Real.rpow_mul hi_pos.le] at h1
        convert h1 using 3
        ring
      have hμ_tau : μi ^ (-τv) ≤
          c_low ^ (-3 * τv) * ((i + 1 : ℝ)) ^ (τv * (1 + 2 * ε + 2 * p)) := by
        have hlow_pos : 0 < c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p)) :=
          mul_pos (pow_pos h.c_low_pos 3) (Real.rpow_pos_of_pos hi_pos _)
        have h1 : μi ^ (-τv) ≤
            (c_low ^ 3 * ((i + 1 : ℝ)) ^ (-(1 + 2 * ε + 2 * p))) ^ (-τv) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos (h.gramEigval_lower i) (by linarith)
        rw [Real.mul_rpow (pow_nonneg h.c_low_pos.le 3) (Real.rpow_nonneg hi_pos.le _),
          ← Real.rpow_natCast c_low 3, Nat.cast_ofNat, ← Real.rpow_mul h.c_low_pos.le,
          ← Real.rpow_mul hi_pos.le] at h1
        have hexp1 : (3 : ℝ) * (-τv) = -3 * τv := by ring
        have hexp2 : -(1 + 2 * ε + 2 * p) * (-τv) = τv * (1 + 2 * ε + 2 * p) := by ring
        rwa [hexp1, hexp2] at h1
      have hi_exp :
          ((i + 1 : ℝ)) ^ (-(t + 1) * (1 + 2 * ε)) *
              ((i + 1 : ℝ)) ^ (τv * (1 + 2 * ε + 2 * p)) =
            ((i + 1 : ℝ)) ^ (-1 - κ) := by
        rw [← Real.rpow_add hi_pos]
        congr 1
        dsimp only [κ]
        ring
      have hsig_split : (σ i) ^ (t + 2) * (a i) ^ 2 = (σ i) ^ (t + 1) * μi := by
        dsimp only [μi]
        rw [show t + 2 = (t + 1) + 1 by ring, Real.rpow_add (h.sigma_pos i), Real.rpow_one]
        ring
      calc
        (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter j α μi ^ 2
            = (σ i) ^ (t + 1) * (μi * qFilter j α μi ^ 2) := by rw [hsig_split]; ring
        _ ≤ (σ i) ^ (t + 1) * (μi ^ (-τv) * ((j : ℝ) / α) ^ (1 - τv)) :=
            mul_le_mul_of_nonneg_left hq_sq (Real.rpow_nonneg (h.sigma_pos i).le _)
        _ ≤ (c_high ^ (t + 1) * ((i + 1 : ℝ)) ^ (-(t + 1) * (1 + 2 * ε))) *
              ((c_low ^ (-3 * τv) * ((i + 1 : ℝ)) ^ (τv * (1 + 2 * ε + 2 * p))) *
                ((j : ℝ) / α) ^ (1 - τv)) :=
            mul_le_mul hσ_t1
              (mul_le_mul_of_nonneg_right hμ_tau (Real.rpow_nonneg hja_pos.le _))
              (mul_nonneg (Real.rpow_nonneg hμi_pos.le _) (Real.rpow_nonneg hja_pos.le _))
              (mul_nonneg (Real.rpow_nonneg h.c_high_pos.le _) (Real.rpow_nonneg hi_pos.le _))
        _ = (C_v * ((j : ℝ) / α) ^ (1 - τv)) *
              (((i + 1 : ℝ)) ^ (-(t + 1) * (1 + 2 * ε)) *
                ((i + 1 : ℝ)) ^ (τv * (1 + 2 * ε + 2 * p))) := by
              dsimp only [C_v]; ring
        _ = (C_v * ((j : ℝ) / α) ^ (1 - τv)) * ((i + 1 : ℝ)) ^ (-1 - κ) := by rw [hi_exp]
    have hs_p : Summable fun i : ℕ ↦ ((i + 1 : ℝ)) ^ (-1 - κ) := by
      have hs1 := (Real.summable_nat_rpow_inv (p := 1 + κ)).mpr (by linarith)
      have hs2 : Summable fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + κ))⁻¹ :=
        (summable_nat_add_iff 1).mpr hs1
      refine hs2.congr fun i ↦ ?_
      push_cast
      rw [← Real.rpow_neg (by positivity)]
      congr 1; ring
    have hs_lhs : Summable fun i : ℕ ↦
        (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2 :=
      Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
          (sq_nonneg _))
        hterm_i (hs_p.mul_left _)
    calc
      ∑' i : ℕ, (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter j α (σ i * (a i) ^ 2) ^ 2
          ≤ ∑' i : ℕ, (C_v * ((j : ℝ) / α) ^ (1 - τv)) * ((i + 1 : ℝ)) ^ (-1 - κ) :=
            hs_lhs.tsum_le_tsum hterm_i (hs_p.mul_left _)
      _ = (C_v * ((j : ℝ) / α) ^ (1 - τv)) * ∑' i : ℕ, ((i + 1 : ℝ)) ^ (-1 - κ) :=
          tsum_mul_left
      _ ≤ (C_v * ((j : ℝ) / α) ^ (1 - τv)) * (1 + κ⁻¹) :=
          mul_le_mul_of_nonneg_left (tsum_natCast_rpow_le hκ_pos)
            (mul_nonneg hCv_nonneg (Real.rpow_nonneg hja_pos.le _))
      _ = C_v * (1 + κ⁻¹) * ((j : ℝ) / α) ^ (1 - τv) := by ring
  -- Parseval expansion in bX and bY for each k ∈ Icc 1 n
  have hLk_sum : ∀ k ∈ Finset.Icc 1 n,
      (∑' m : ιY, ‖L k (bY m)‖ ^ 2) =
        ((n : ℝ)⁻¹) ^ 2 *
          ∑' i : ℕ, (σ i) ^ (t + 2) * (a i) ^ 2 * qFilter (n - k + 1) α (σ i * (a i) ^ 2) ^ 2 := by
    intro k _
    have hfactor :
        (fun m : ιY ↦ ‖L k (bY m)‖ ^ 2) =
          fun m : ιY ↦ ((n : ℝ)⁻¹) ^ 2 *
            ‖((rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((t + 2) / 2)
                (by linarith)).comp
              ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
                (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) (n - k + 1) α
                h.alpha_pos).comp A.adjoint)) (bY m)‖ ^ 2 := by
      ext m
      simp only [L, sigmaHalfT2, smul_apply, ContinuousLinearMap.comp_apply,
        norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hfactor, tsum_mul_left, (h.summable_diag_whiteNoise_sq bY ht0 (n - k + 1)).2]
  -- Sum over k ∈ Icc 1 n and apply sum_natCast_rpow_le
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2) ≤
        ((n : ℝ)⁻¹) ^ 2 * C_v * (1 + κ⁻¹) *
          (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) := by
    have hterm_k : ∀ k ∈ Finset.Icc 1 n,
        (∑' m : ιY, ‖L k (bY m)‖ ^ 2) ≤
          ((n : ℝ)⁻¹) ^ 2 * (C_v * (1 + κ⁻¹) * (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [hLk_sum k (Finset.mem_Icc.mpr hk)]
      exact mul_le_mul_of_nonneg_left (hmode_bound (by omega)) (sq_nonneg _)
    calc
      (∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 n,
              ((n : ℝ)⁻¹) ^ 2 * (C_v * (1 + κ⁻¹) * (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv)) :=
            Finset.sum_le_sum hterm_k
      _ = ((n : ℝ)⁻¹) ^ 2 * C_v * (1 + κ⁻¹) *
            (∑ k ∈ Finset.Icc 1 n, (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = ((n : ℝ)⁻¹) ^ 2 * C_v * (1 + κ⁻¹) *
            (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) := by
          congr 1
          refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            dsimp only at heq
            rcases Finset.mem_Icc.mp hk₁ with ⟨h1a, h1b⟩
            rcases Finset.mem_Icc.mp hk₂ with ⟨h2a, h2b⟩
            omega
          · intro j hj; have hj' := Finset.mem_range.mp hj
            refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
            have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
            rw [hcast]
  have hseries :
      (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) ≤
        4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
    have hsplit_term : ∀ j : ℕ,
        (((j + 1 : ℝ)) / α) ^ (1 - τv) = α ^ (-(1 - τv)) * ((j + 1 : ℝ)) ^ (1 - τv) := fun j ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hα_pos.le),
        Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le, mul_comm]
    simp_rw [hsplit_term, ← Finset.mul_sum]
    have hsum_rpow := sum_natCast_rpow_le n (r := 1 - τv) (by linarith)
    have hden_ge : (1 : ℝ) ≤ 1 - τv + 1 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hpow_n1 : ((n : ℝ) + 1) ^ (1 - τv + 1) ≤ (2 * (n : ℝ)) ^ (1 - τv + 1) :=
      Real.rpow_le_rpow (by positivity) hn1_le (by linarith)
    have hpow_2 : (2 : ℝ) ^ (1 - τv + 1) ≤ 4 := by
      have h1 : (2 : ℝ) ^ (1 - τv + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      norm_num at h1
      exact h1
    calc
      α ^ (-(1 - τv)) * ∑ j ∈ Finset.range n, ((j + 1 : ℝ)) ^ (1 - τv)
          ≤ α ^ (-(1 - τv)) * (((n : ℝ) + 1) ^ (1 - τv + 1) / (1 - τv + 1)) :=
            mul_le_mul_of_nonneg_left hsum_rpow (Real.rpow_nonneg hα_pos.le _)
      _ ≤ α ^ (-(1 - τv)) * (((2 * (n : ℝ)) ^ (1 - τv + 1)) / 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα_pos.le _)
            exact div_le_div₀ (by positivity) hpow_n1 zero_lt_one hden_ge
      _ = (2 : ℝ) ^ (1 - τv + 1) * (α ^ (-(1 - τv)) * (n : ℝ) ^ (1 - τv + 1)) := by
            rw [div_one, Real.mul_rpow zero_le_two hn_pos.le]
            ring
      _ ≤ 4 * (α ^ (-(1 - τv)) * (n : ℝ) ^ (1 - τv + 1)) :=
            mul_le_mul_of_nonneg_right hpow_2
              (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hn_pos.le _))
      _ = 4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
            have hn_eq : (n : ℝ) ^ (1 - τv + 1) = (n : ℝ) ^ ((2 : ℝ) + -τv) := by congr 1; ring
            have hα_eq : α ^ (-(1 - τv)) = α ^ ((-1 : ℝ) + -(-τv)) := by congr 1; ring
            have hα_inv : α ^ (-(-τv)) = (α⁻¹) ^ (-τv) := by
              rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le]
            have hcombine : α⁻¹ * (α⁻¹) ^ (-τv) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-τv)) =
                ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
              calc
                α⁻¹ * (α⁻¹) ^ (-τv) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-τv))
                    = ((n : ℝ) ^ 2 * α⁻¹) * ((n : ℝ) ^ (-τv) * (α⁻¹) ^ (-τv)) := by ring
                _ = ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
                    rw [← Real.mul_rpow hn_pos.le (inv_nonneg.mpr hα_pos.le),
                      ← div_eq_mul_inv (n : ℝ) α, ← div_eq_mul_inv ((n : ℝ) ^ 2) α]
            rw [hn_eq, hα_eq, Real.rpow_add hn_pos, Real.rpow_add hα_pos, Real.rpow_two,
              Real.rpow_neg_one, hα_inv, mul_assoc 4, hcombine]
  calc
    γ ^ 2 * ∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2
        ≤ γ ^ 2 * (((n : ℝ)⁻¹) ^ 2 * C_v * (1 + κ⁻¹) *
            (4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv))) :=
          mul_le_mul_of_nonneg_left
            (hsum_k.trans (mul_le_mul_of_nonneg_left hseries
              (mul_nonneg (mul_nonneg (sq_nonneg _) hCv_nonneg) (by positivity)))) (sq_nonneg γ)
    _ = 4 * c_high ^ (t + 1) * c_low ^ (-3 * τv) * (1 + κ⁻¹) *
          (γ ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
        dsimp only [C_v]
        field_simp [hn_pos.ne', hα_pos.ne']

/-- **Theorem 1.7**: under `Assumption 2'`, for $t \ge 0$ and
$\tau_{\mathrm{b}}, \tau_{\mathrm{v}} \in [0, 1]$ satisfying `\eqref{e:taucondb}` and
`\eqref{e:taucondv}`,
$$\mathbb{E}\left[\|\bar{u}_n - u^\dagger\|_t^2\right] \le
  2 c_{\mathrm{high}}^t c_{\mathrm{low}}^{-6\tau_{\mathrm{b}}}
  \left(\sum_{i=0}^\infty (i + 1)^{2\beta} |u_{0,i} - u^\dagger_i|^2\right)
  \left(\frac{n}{\alpha}\right)^{-2\tau_{\mathrm{b}}} +
  8 c_{\mathrm{high}}^{t + 1} c_{\mathrm{low}}^{-3\tau_{\mathrm{v}}}
  \left(1 + \frac{1}{(t(1 + 2\varepsilon) + 2\varepsilon) -
    \tau_{\mathrm{v}}(1 + 2\varepsilon + 2p)}\right)
  \frac{\gamma^2}{\alpha} \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem diag3DVar_mse_le
    (h : AssumptionTwoPrime bX σ a A α γ ε p β c_low c_high u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    {τb τv : ℝ} (hτb0 : 0 ≤ τb) (hτb1 : τb ≤ 1)
    (hτb_le : τb ≤ (t * (1 + 2 * ε) + 2 * β) / (2 * (1 + 2 * ε + 2 * p)))
    (hτv0 : 0 ≤ τv) (hτv1 : τv ≤ 1)
    (hτv_lt : τv < (t * (1 + 2 * ε) + 2 * ε) / (1 + 2 * ε + 2 * p))
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P ≤
      2 * c_high ^ t * c_low ^ (-6 * τb) *
          (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
          ((n : ℝ) / α) ^ (-2 * τb) +
        8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
          (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
          (γ ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
  let sigmaHalfT : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
  let K_raw : ℕ → (Y →L[ℝ] X) := fun m ↦
    h.covSqrtOp.comp
      ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
        (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α h.alpha_pos).comp
        h.whitenedOp.adjoint)
  let L : ℕ → (Y →L[ℝ] X) := fun k ↦
    ((n : ℝ)⁻¹) • (sigmaHalfT.comp (K_raw (n - k + 1)))
  have hB_adj : h.whitenedOp.adjoint = h.covSqrtOp.comp A.adjoint := by
    ext z; apply ext_inner_left ℝ; intro w
    dsimp only [whitenedOp, covSqrtOp, rpowOp_def]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← ContinuousLinearMap.adjoint_inner_right A,
      ← ContinuousLinearMap.adjoint_inner_right (bX.diagonalCLM _ _),
      (bX.isSelfAdjoint_diagonalCLM _ _).adjoint_eq]
  have hK_raw_eq : ∀ m : ℕ,
      K_raw m =
        (rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 2) / 2)
          (by linarith)).comp
          ((qFilterOp bX (fun i ↦ σ i * (a i) ^ 2)
            (fun i ↦ mul_nonneg (h.sigma_pos i).le (sq_nonneg _)) m α h.alpha_pos).comp
            A.adjoint) := by
    intro m
    have hcov2 :
        h.covSqrtOp.comp h.covSqrtOp =
          rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 2) / 2)
            (by linarith) := by
      dsimp only [covSqrtOp]
      rw [rpowOp_comp_rpowOp]
      congr 1
      norm_num
    ext y
    apply bX.repr.injective
    ext i
    simp only [K_raw, hB_adj, ← hcov2, ContinuousLinearMap.comp_apply, covSqrtOp, rpowOp_def,
      qFilterOp_def, HilbertBasis.repr_diagonalCLM_apply]
    ring
  have hK_raw_summ : ∀ m : ℕ, Summable fun r : ιY ↦ ‖K_raw m (bY r)‖ ^ 2 := fun m ↦ by
    rw [hK_raw_eq m]
    exact (h.summable_diag_whiteNoise_sq bY (r_exp := 0) le_rfl m).1
  have hae_sum :
      (fun ω ↦ sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)) =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
    have hall :
        ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) =
            whiteNoiseApply P bY ((((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j))) ξ (j + 1) ω :=
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
        whiteNoiseApply_comp_ae hξ bY (hK_raw_summ (n - j)) (((n : ℝ)⁻¹) • sigmaHalfT) (j + 1)
    filter_upwards [hall] with ω hω
    have hcomp_eq : ∀ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j)) = L (j + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      ext y
      simp only [L, smul_apply, ContinuousLinearMap.comp_apply, hsub]
    calc
      sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)
          = ∑ j ∈ Finset.range n,
              (((n : ℝ)⁻¹) • sigmaHalfT)
                (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) := by
            simp only [threeDVarVarTermCyl, K_raw, map_smul, map_sum, Finset.smul_sum, smul_apply]
      _ = ∑ j ∈ Finset.range n, whiteNoiseApply P bY (L (j + 1)) ξ (j + 1) ω := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hω j hj, hcomp_eq j hj]
      _ = ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
            refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hj' := Finset.mem_range.mp hj
              simp only [Finset.mem_Icc]
              omega
            · intro j₁ _ j₂ _ heq
              dsimp only at heq
              omega
            · intro k hk
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
              refine ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
            · intro _ _
              rfl
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hmem_var_sum :
      MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω) 2 P := by
    suffices h_ind : ∀ s : Finset ℕ,
        MemLp (fun ω ↦ ∑ k ∈ s, whiteNoiseApply P bY (L k) ξ k ω) 2 P from h_ind (Finset.Icc 1 n)
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa only [Finset.sum_empty] using (memLp_const (0 : X) : MemLp (fun _ : Ω ↦ (0 : X)) 2 P)
    · intro a s' ha ih
      have heq : (fun ω ↦ ∑ k ∈ insert a s', whiteNoiseApply P bY (L k) ξ k ω) =
          fun ω ↦ whiteNoiseApply P bY (L a) ξ a ω +
            ∑ k ∈ s', whiteNoiseApply P bY (L k) ξ k ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [heq]
      exact (memLp_whiteNoiseApply P bY (L a) ξ a).add ih
  have hvar_int :
      Integrable (fun ω ↦ bX.hilbertScaleNorm σ (t / 2)
        (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) P := by
    have h1 : Integrable (fun ω ↦
        ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2) P := by
      have h := hmem_var_sum.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [h2r, Real.rpow_two] using h
    refine h1.congr ?_
    filter_upwards [hae_sum] with ω hω
    rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith), hω]
  have hint_lhs :
      Integrable (fun ω ↦ bX.hilbertScaleNorm σ (t / 2)
        (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2) P := by
    let bias_vec : X :=
      sigmaHalfT (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n)
    have hmem_err :
        MemLp (fun ω ↦ bias_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω) 2 P :=
      (memLp_const bias_vec).add hmem_var_sum
    have h1 : Integrable (fun ω ↦
        ‖bias_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2) P := by
      have h := hmem_err.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [h2r, Real.rpow_two] using h
    refine h1.congr ?_
    filter_upwards [hae_sum] with ω hω
    rw [AssumptionOne.hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith), iterateAvgThreeDVarErrorCyl, map_add, add_comm, hω]
  have hint_rhs :
      Integrable (fun ω ↦
        2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) P :=
    (integrable_const _).add (hvar_int.const_mul 2)
  have hpointwise : ∀ ω : Ω,
      bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ≤
        2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 := fun ω ↦ by
    rw [iterateAvgThreeDVarErrorCyl, add_comm]
    exact AssumptionOne.hilbertScaleNorm_add_sq_le_of_nonneg bX σ (fun i ↦ (h.sigma_pos i).le)
      h.sigma_le_c_high (by linarith) _ _
  have hbias := h.diag3DVar_bias_norm_sq_le ht0 hτb0 hτb1 hτb_le hn
  have hvar := h.diag3DVar_var_mse_le ht0 hτv0 hτv1 hτv_lt bY hξ hn
  calc
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * bX.hilbertScaleNorm σ (t / 2)
              (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
            2 * bX.hilbertScaleNorm σ (t / 2)
              (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) ∂P :=
          integral_mono hint_lhs hint_rhs hpointwise
    _ = 2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hvar_int.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ 2 * (c_high ^ t * c_low ^ (-6 * τb) *
            (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
            ((n : ℝ) / α) ^ (-2 * τb)) +
          2 * (4 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
            (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
            (γ ^ 2 / α) * ((n : ℝ) / α) ^ (-τv)) := by
        linarith
    _ = 2 * c_high ^ t * c_low ^ (-6 * τb) *
          (∑' i : ℕ, ((i + 1 : ℝ)) ^ (2 * β) * (bX.repr (u₀ - u_true) i) ^ 2) *
          ((n : ℝ) / α) ^ (-2 * τb) +
        8 * c_high ^ (t + 1) * c_low ^ (-3 * τv) *
          (1 + ((t * (1 + 2 * ε) + 2 * ε) - τv * (1 + 2 * ε + 2 * p))⁻¹) *
          (γ ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by ring

end AssumptionTwoPrime

end SimultaneousDiagonalization

end Papers.arxiv_2110_03045
