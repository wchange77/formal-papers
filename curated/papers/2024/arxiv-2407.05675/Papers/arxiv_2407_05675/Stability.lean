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

public import PaperLib.Analysis.Complex.UnitDiskStability
public import Papers.arxiv_2407_05675.LowRankReduction
public import Papers.arxiv_2407_05675.LowRankRiccati

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Closed-Loop Eigenvalue Decomposition and Rank Criterion for Stability

This module formalizes Proposition 6, Theorem 1, error-covariance boundedness equivalence, and a
concrete numerical-witness instantiation from Sections 3.2 and 4 of Daiki Tsuzuki and Kentaro Ohki,
*Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear
systems* (`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Low-rank closed-loop transition matrix and spectral factorization (Proposition 6)**:
  `lowRankClosedLoop`, `charpoly_lowRankClosedLoop_eq_mul_compl`, and
  `roots_charpoly_lowRankClosedLoop_eq`, showing that for every principal Oja equilibrium
  $\bar{U} \in \mathcal{U}(A, r)$ and gain $F \in \mathbb{R}^{r \times p}$, the eigenvalues of
  $A_d (I_n - \bar{U} F C)$ decompose with algebraic multiplicity into the eigenvalues
  $\sigma_1, \dots, \sigma_r$ of $A_{\bar{U}} (I_r - F C_{\bar{U}})$ together with the
  complementary discretized modes $e^{\lambda_{r+1}(A) h}, \dots, e^{\lambda_n(A) h}$.
- **Minimum-rank stability criterion (Theorem 1)**:
  `unstableEigenvalueCount`, `lowRankClosedLoop_isSchurStable_iff`, and
  `lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov`, proving that when $(A_{\bar{U}},
  G_{\bar{U}}, C_{\bar{U}})$ is reachable and observable with $M \succ 0$ and $h > 0$, the
  steady-state low-rank Kalman filter closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$
  is Schur stable if and only if $r \ge r'$, where $r'$ is the number of Hurwitz-unstable
  eigenvalues ($\mathrm{Re}(\lambda) \ge 0$) of $A$.
- **Error-covariance boundedness equivalence**:
  `bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable`, proving that for stationary gain $F$
  and $Q_{\mathrm{eff}} \succ 0$, the one-step prediction error covariance iteration is uniformly
  norm-bounded if and only if $A_d (I_n - \bar{U} F C)$ is Schur stable.
- **Concrete Section 4 witness (`exists_lowRankKalmanFilter_fin_three_witness`)**:
  an explicit $3 \times 3$ continuous-time system with $r' = 2$ unstable modes and $r = 2$,
  verifying jointly that reachability, observability, $\bar{U} \in \mathcal{U}(A, 2)$, positive
  definiteness of $\tilde{R}_{\bar{U}}$, and Schur stability of $A_d (I_3 - \bar{U}
  \tilde{F}_{\bar{U}} C)$ hold simultaneously.

## Source correspondence

Corresponds to `SICE24.tex`:
- Proposition 6 (`prop:LKF_eigenvalue`, Section 3.2, lines 379–413):
  `charpoly_lowRankClosedLoop_eq_mul_compl`, `roots_charpoly_lowRankClosedLoop_eq`.
- Theorem 1 (`therem:stabilitycondtion_rank`, Section 3.2, lines 418–428):
  `unstableEigenvalueCount`, `lowRankClosedLoop_isSchurStable_iff`,
  `lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov`.
- Error-covariance boundedness remark (Section 3.1/3.2, lines 266–268 & 416):
  `bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable`.
- Section 4 numerical verification (lines 433–478):
  `exists_lowRankKalmanFilter_fin_three_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology

/-! ### 1. Closed-Loop Matrix and Eigenvalue Decomposition (Proposition 6) -/

section ClosedLoopDefs

variable {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype r]

/-- Closed-loop error transition matrix $A_d (I_n - U F C) \in \mathbb{R}^{n \times n}$ of the
low-rank Kalman filter for basis $U \in \mathbb{R}^{n \times r}$ and gain
$F \in \mathbb{R}^{r \times p}$. -/
def lowRankClosedLoop (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) : Matrix n n ℝ :=
  Ad * (1 - U * F * C)

/-- Definitional unfolding of `lowRankClosedLoop`. -/
theorem lowRankClosedLoop_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) :
    lowRankClosedLoop Ad C U F = Ad * (1 - U * F * C) := rfl

/-- Entrywise evaluation of `lowRankClosedLoop`. -/
@[simp, grind =]
theorem lowRankClosedLoop_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) (i j : n) :
    lowRankClosedLoop Ad C U F i j = (Ad * ((1 : Matrix n n ℝ) - U * F * C)) i j := rfl

end ClosedLoopDefs

end Papers.arxiv_2407_05675

end

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology

section EigenvalueDecomposition

private lemma mul_diag_of_isUpperTriangular {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (i : Fin d) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [hM hlt, zero_mul]
  · rw [hN hgt, mul_zero]

private lemma roots_charpoly_exp_smul_fin_eq (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    ((NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ)).roots =
      (B.charpoly.map (algebraMap ℝ ℂ)).roots.map
        (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  let Bℂ : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
  obtain ⟨W, hW, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular Bℂ
  set T : Matrix (Fin d) (Fin d) ℂ := star W * Bℂ * W
  have hW_mul_star : W * star W = 1 := Unitary.coe_mul_star_self ⟨W, hW⟩
  have hW_star_mul : star W * W = 1 := Unitary.coe_star_mul_self ⟨W, hW⟩
  have hT_smul : ((h : ℂ) • T).IsUpperTriangular :=
    fun i j hij ↦ by simp [htri hij]
  have hT_pow_tri : ∀ k : ℕ, (((h : ℂ) • T) ^ k).IsUpperTriangular := fun k ↦ by
    induction k with
    | zero =>
      intro i j hij
      simp [ne_of_gt (show j < i from hij)]
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul hT_smul
  have hT_pow_diag : ∀ (k : ℕ) (i : Fin d), (((h : ℂ) • T) ^ k) i i = ((h : ℂ) * T i i) ^ k :=
    fun k i ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_diag_of_isUpperTriangular (hT_pow_tri k) hT_smul i, ih, pow_succ]
        simp [smul_eq_mul]
  have hsumm_expT : Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) • T)
  have hexpT_tri : (NormedSpace.exp ((h : ℂ) • T)).IsUpperTriangular := by
    intro i j hij
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hij_entry :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) j).tsum_eq.symm
    rw [hij_entry]
    have hzero_fn :
        (fun k : ℕ ↦ (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j) = fun _ ↦ 0 := by
      ext k
      rw [Matrix.smul_apply, hT_pow_tri k hij, smul_zero]
    rw [hzero_fn, tsum_zero]
  have hexpT_diag : ∀ i : Fin d,
      (NormedSpace.exp ((h : ℂ) • T)) i i = Complex.exp (T i i * (h : ℂ)) := fun i ↦ by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), mul_comm (T i i) (h : ℂ), Complex.exp_eq_exp_ℂ,
      NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hii_entry :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i i =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i i :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) i).tsum_eq.symm
    rw [hii_entry]
    refine tsum_congr fun k ↦ ?_
    rw [Matrix.smul_apply, hT_pow_diag k i, smul_eq_mul]
  have hconj_pow : ∀ k : ℕ, ((h : ℂ) • T) ^ k = star W * (((h : ℂ) • Bℂ) ^ k) * W := fun k ↦ by
    induction k with
    | zero => simp [hW_star_mul]
    | succ k ih =>
      calc ((h : ℂ) • T) ^ (k + 1)
          = ((h : ℂ) • T) ^ k * ((h : ℂ) • T) := pow_succ _ k
        _ = (star W * (((h : ℂ) • Bℂ) ^ k) * W) * (star W * ((h : ℂ) • Bℂ) * W) := by
            rw [ih]
            simp only [T, Matrix.mul_smul, Matrix.smul_mul]
        _ = star W * ((((h : ℂ) • Bℂ) ^ k) * (W * star W) * ((h : ℂ) • Bℂ)) * W := by
            simp only [Matrix.mul_assoc]
        _ = star W * (((h : ℂ) • Bℂ) ^ (k + 1)) * W := by
            rw [hW_mul_star, Matrix.mul_one, ← pow_succ]
  have hsumm_expBℂ :
      Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) • Bℂ)
  have hexp_conj :
      star W * NormedSpace.exp ((h : ℂ) • Bℂ) * W = NormedSpace.exp ((h : ℂ) • T) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    ext i j
    have hcol : ∀ a : Fin d,
        Summable fun k : ℕ ↦
          ∑ b : Fin d, star W i b * (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a :=
      fun a ↦ summable_sum fun b _ ↦
        ((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).mul_left (star W i b)
    have hsum_ij :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) j).tsum_eq.symm
    rw [hsum_ij]
    calc (star W * (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) * W) i j
        = ∑ a : Fin d, (∑ b : Fin d, star W i b *
            (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          simp [Matrix.mul_apply]
      _ = ∑ a : Fin d, (∑ b : Fin d, star W i b *
            ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * W a j) ?_
          refine Finset.sum_congr rfl fun b _ ↦ congrArg (star W i b * ·) ?_
          exact (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expBℂ.hasSum b) a).tsum_eq.symm
      _ = ∑ a : Fin d, (∑' k : ℕ, ∑ b : Fin d, star W i b *
            (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * W a j) ?_
          have h1 :
              (∑ b : Fin d, star W i b *
                ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) =
                ∑ b : Fin d, ∑' k : ℕ, star W i b *
                  (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a :=
            Finset.sum_congr rfl fun b _ ↦
              (((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).tsum_mul_left _).symm
          rw [h1]
          exact (Summable.tsum_finsetSum fun b _ ↦
            ((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).mul_left _).symm
      _ = ∑' k : ℕ, ∑ a : Fin d, (∑ b : Fin d, star W i b *
            (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          have h2 :
              (∑ a : Fin d, (∑' k : ℕ, ∑ b : Fin d, star W i b *
                (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j) =
                ∑ a : Fin d, ∑' k : ℕ, (∑ b : Fin d, star W i b *
                  (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j :=
            Finset.sum_congr rfl fun a _ ↦ ((hcol a).tsum_mul_right (W a j)).symm
          rw [h2]
          exact (Summable.tsum_finsetSum fun a _ ↦ (hcol a).mul_right (W a j)).symm
      _ = ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j := by
          refine tsum_congr fun k ↦ ?_
          rw [hconj_pow k]
          simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hsumm_expB : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • B)
  have hexp_map :
      (NormedSpace.exp (h • B)).map (algebraMap ℝ ℂ) = NormedSpace.exp ((h : ℂ) • Bℂ) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    ext i j
    have hij_R :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expB.hasSum i) j).tsum_eq.symm
    have hij_C :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expBℂ.hasSum i) j).tsum_eq.symm
    rw [Matrix.map_apply, hij_R, hij_C]
    change Complex.ofRealCLM (∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j) = _
    rw [Complex.ofRealCLM.map_tsum ((Pi.summable.mp (Pi.summable.mp hsumm_expB i)) j)]
    refine tsum_congr fun k ↦ ?_
    have hpow_map : ((h • B) ^ k).map (algebraMap ℝ ℂ) = ((h : ℂ) • Bℂ) ^ k := by
      induction k with
      | zero => ext a b; by_cases hab : a = b <;> simp [hab]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, Bℂ, smul_eq_mul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_mul, map_mul]
        rfl
    have hentry := congrFun (congrFun hpow_map i) j
    simp only [Matrix.map_apply] at hentry
    simp only [Complex.ofRealCLM_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact congrArg (((Nat.factorial k : ℂ)⁻¹) * ·) hentry
  have hchar_expB :
      (NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ) =
        (NormedSpace.exp ((h : ℂ) • Bℂ)).charpoly := by
    rw [← Matrix.charpoly_map (NormedSpace.exp (h • B)) (algebraMap ℝ ℂ), hexp_map]
  have hchar_B :
      B.charpoly.map (algebraMap ℝ ℂ) = Bℂ.charpoly :=
    (Matrix.charpoly_map B (algebraMap ℝ ℂ)).symm
  rw [hchar_expB,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hW
      (hexp_conj ▸ hexpT_tri),
    hchar_B,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hW htri,
    Multiset.map_map]
  refine congrArg (Multiset.map · Finset.univ.val) ?_
  ext i
  change (star W * NormedSpace.exp ((h : ℂ) • Bℂ) * W) i i = Complex.exp (T i i * (h : ℂ))
  rw [hexp_conj, hexpT_diag i]

private lemma roots_charpoly_exp_smul_eq {s : Type*} [Fintype s] [DecidableEq s]
    (B : Matrix s s ℝ) (h : ℝ) :
    ((NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ)).roots =
      (B.charpoly.map (algebraMap ℝ ℂ)).roots.map
        (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let Bfin : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℝ := B.reindex e e
  have hsummB : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • B)
  have hsummBfin : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • Bfin)
  have hexp_reindex :
      (NormedSpace.exp (h • B)).reindex e e = NormedSpace.exp (h • Bfin) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    ext i j
    have h1 :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsummB.hasSum (e.symm i)) (e.symm j)).tsum_eq.symm
    have h2 :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsummBfin.hasSum i) j).tsum_eq.symm
    change (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) = _
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    have hpow : ((h • B) ^ k).reindex e e = (h • Bfin) ^ k := by
      induction k with
      | zero => ext a b; by_cases hab : a = b <;> simp [hab]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.smul_apply, Bfin, smul_eq_mul, Equiv.symm_apply_apply, ← e.sum_comp]
    have hentry := congrFun (congrFun hpow i) j
    change ((h • B) ^ k) (e.symm i) (e.symm j) = ((h • Bfin) ^ k) i j at hentry
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact congrArg (((Nat.factorial k : ℝ)⁻¹) * ·) hentry
  have hchar1 : (NormedSpace.exp (h • B)).charpoly = (NormedSpace.exp (h • Bfin)).charpoly := by
    rw [← hexp_reindex, Matrix.charpoly_reindex]
  have hchar2 : B.charpoly = Bfin.charpoly := (Matrix.charpoly_reindex e B).symm
  rw [hchar1, hchar2]
  exact roots_charpoly_exp_smul_fin_eq (Fintype.card s) Bfin h

/-- **Characteristic polynomial factorization of the low-rank closed-loop matrix (Proposition 6)**:
for any equilibrium $\bar{U} \in \mathbb{S}(A, r)$, orthonormal complement
$U_\perp \in \mathbb{R}^{n \times s}$ with $\bar{U}^\top U_\perp = 0$ and
$\bar{U}\bar{U}^\top + U_\perp U_\perp^\top = I_n$, and gain $F \in \mathbb{R}^{r \times p}$,
$$\det(\lambda I_n - A_d(I_n - \bar{U} F C)) =
\det(\lambda I_r - A_{\bar{U}}(I_r - F C_{\bar{U}}))
\det(\lambda I_s - \exp(h U_\perp^\top A U_\perp)).$$ -/
theorem charpoly_lowRankClosedLoop_eq_mul_compl {n p r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (hUp : Up.IsOrthonormalCols)
    (horth : Ubarᵀ * Up = 0) (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1)
    (h : ℝ) (F : Matrix r p ℝ) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar F).charpoly =
      (reducedStateMat (discretizedStateMat A h) Ubar * (1 - F * reducedObsMat C Ubar)).charpoly *
        (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly := by
  let Ad : Matrix n n ℝ := discretizedStateMat A h
  obtain ⟨Q, hQ_inl, hQ_inr⟩ :
      ∃ Q : Matrix n (r ⊕ s) ℝ,
        (∀ i a, Q i (Sum.inl a) = Ubar i a) ∧ (∀ i b, Q i (Sum.inr b) = Up i b) :=
    ⟨fun i ↦ Sum.elim (Ubar i) (Up i), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hUbar_orth : Ubarᵀ * Ubar = 1 :=
    (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1)
  have hUp_orth : Upᵀ * Up = 1 := (Matrix.isOrthonormalCols_iff).mp hUp
  have hUpUbar : Upᵀ * Ubar = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · have hij := congrFun (congrFun hUbar_orth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun horth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun hUpUbar i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun hUp_orth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    have hij := congrFun (congrFun hsum i) j
    rw [← hij]
    simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr]
  obtain ⟨Mcl, hMcl⟩ : ∃ Mcl : Matrix n n ℝ, Mcl = lowRankClosedLoop Ad C Ubar F := ⟨_, rfl⟩
  let e : (r ⊕ s → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    LinearEquiv.ofLinearMap Q.mulVecLin Qᵀ.mulVecLin
      (LinearMap.ext fun x ↦ by
        change (Q *ᵥ (Qᵀ *ᵥ x)) = x
        rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        change (Qᵀ *ᵥ (Q *ᵥ x)) = x
        rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec])
  have hconj_lin : e.symm.conj Mcl.mulVecLin = (Qᵀ * Mcl * Q).mulVecLin :=
    LinearMap.ext fun x ↦ by
      change Qᵀ *ᵥ (Mcl *ᵥ (Q *ᵥ x)) = (Qᵀ * Mcl * Q) *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have htoMat_rs :
      LinearMap.toMatrix (Pi.basisFun ℝ (r ⊕ s)) (Pi.basisFun ℝ (r ⊕ s))
        (Qᵀ * Mcl * Q).mulVecLin = Qᵀ * Mcl * Q := by
    ext i j
    simp only [LinearMap.toMatrix_eq_toMatrix', Matrix.mulVecLin_mul, Matrix.mulVecLin_transpose,
      LinearMap.toMatrix'_apply, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecBilin_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, LinearMap.flip_apply,
      Matrix.vecMulBilin_apply, Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.col_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htoMat_n :
      LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n) Mcl.mulVecLin = Mcl := by
    ext i j
    simp
  have hconj : (Qᵀ * Mcl * Q).charpoly = Mcl.charpoly := by
    rw [← htoMat_rs,
      LinearMap.charpoly_toMatrix (Qᵀ * Mcl * Q).mulVecLin (Pi.basisFun ℝ (r ⊕ s)),
      ← hconj_lin, e.symm.charpoly_conj Mcl.mulVecLin,
      ← LinearMap.charpoly_toMatrix Mcl.mulVecLin (Pi.basisFun ℝ n), htoMat_n]
  let B₁₁ : Matrix r r ℝ :=
    reducedStateMat Ad Ubar * (1 - F * reducedObsMat C Ubar)
  let B₁₂ : Matrix r s ℝ := Ubarᵀ * lowRankClosedLoop Ad C Ubar F * Up
  let B₂₂ : Matrix s s ℝ := NormedSpace.exp (h • (Upᵀ * A * Up))
  have hB₁₁ : Ubarᵀ * lowRankClosedLoop Ad C Ubar F * Ubar = B₁₁ := by
    simp only [B₁₁, lowRankClosedLoop_def, reducedStateMat_def, reducedObsMat_def,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hUpAdUbar : Upᵀ * (Ad * Ubar) = 0 := by
    dsimp only [Ad]
    rw [discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet hUbar h,
      ← Matrix.mul_assoc Upᵀ Ubar, hUpUbar, Matrix.zero_mul]
  have hB₂₁ : Upᵀ * lowRankClosedLoop Ad C Ubar F * Ubar = 0 := by
    simp only [lowRankClosedLoop_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ad Ubar, ← Matrix.mul_assoc Upᵀ (Ad * Ubar), hUpAdUbar,
      Matrix.zero_mul, sub_zero]
  have hB₂₂ : Upᵀ * lowRankClosedLoop Ad C Ubar F * Up = B₂₂ := by
    simp only [B₂₂, lowRankClosedLoop_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ad Ubar, ← Matrix.mul_assoc Upᵀ (Ad * Ubar), hUpAdUbar,
      Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc Upᵀ Ad Up, ← Matrix.mul_assoc Upᵀ A Up]
    exact compl_reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet hUbar hUp horth hsum h
  have hblocks :
      Qᵀ * lowRankClosedLoop Ad C Ubar F * Q = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, ← hB₁₁, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl]
    · simp only [Matrix.fromBlocks_apply₁₂, B₁₂, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl, hQ_inr]
    · simp only [Matrix.fromBlocks_apply₂₁, ← hB₂₁, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl, hQ_inr]
    · simp only [Matrix.fromBlocks_apply₂₂, ← hB₂₂, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inr]
  rw [← hMcl, ← hconj, hMcl, hblocks, Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Proposition 6 (`prop:LKF_eigenvalue`, complex eigenvalue multiset)**: for every principal
equilibrium $\bar{U} \in \mathcal{U}(A, r)$, complementary orthonormal basis $U_\perp$, and gain
$F \in \mathbb{R}^{r \times p}$, the complex eigenvalues (with algebraic multiplicity) of
$A_d (I_n - \bar{U} F C)$ are the union of the eigenvalues $\sigma_1, \dots, \sigma_r$ of
$A_{\bar{U}} (I_r - F C_{\bar{U}})$ and the exponentials $e^{\lambda h}$ of the complementary
eigenvalues of $U_\perp^\top A U_\perp$ (which together with those of $\bar{U}^\top A \bar{U}$
partition the spectrum of $A$). -/
theorem roots_charpoly_lowRankClosedLoop_eq {n p r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (hUp : Up.IsOrthonormalCols)
    (horth : Ubarᵀ * Up = 0) (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1)
    (h : ℝ) (F : Matrix r p ℝ) :
    ((lowRankClosedLoop (discretizedStateMat A h) C Ubar F).charpoly.map
        (algebraMap ℝ ℂ)).roots =
      ((reducedStateMat (discretizedStateMat A h) Ubar *
          (1 - F * reducedObsMat C Ubar)).charpoly.map (algebraMap ℝ ℂ)).roots +
        ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots.map
          (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  rw [charpoly_lowRankClosedLoop_eq_mul_compl hUbar hUp horth hsum h F, Polynomial.map_mul]
  have h1 : ((reducedStateMat (discretizedStateMat A h) Ubar *
      (1 - F * reducedObsMat C Ubar)).charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic _).map _
  have h2 : ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic _).map _
  rw [Polynomial.roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero),
    roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h]

end EigenvalueDecomposition

/-! ### 2. Minimum-Rank Stability Criterion (Theorem 1) -/

section StabilityRankCriterion

/-- Number $r'$ of Hurwitz-unstable eigenvalues ($\mathrm{Re}(\lambda) \ge 0$) of
$A \in \mathbb{R}^{n \times n}$, counted with algebraic multiplicity. -/
noncomputable def unstableEigenvalueCount {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 0 ≤ z.re)).card

/-- **Theorem 1 (`therem:stabilitycondtion_rank`)**: suppose $h > 0$,
$\bar{U} \in \mathcal{U}(A, r)$ is a principal equilibrium of Oja's flow,
$(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$ is reachable and observable, and $M \succ 0$. Then the
steady-state low-rank Kalman filter closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$
is Schur stable if and only if $r \ge r'$, where $r' = \mathrm{unstableEigenvalueCount}(A)$ is the
number of Hurwitz-unstable eigenvalues of $A$. -/
theorem lowRankClosedLoop_isSchurStable_iff {n p m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype m] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {h : ℝ} (hh : 0 < h)
    (hUbar : Ubar ∈ ojaPrincipalSet A)
    (hReach : Matrix.IsControllable (reducedStateMat (discretizedStateMat A h) Ubar)
      (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
      (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar
      (lowRankSteadyStateGain (discretizedStateMat A h) Gd C M Ubar)).IsSchurStable ↔
      unstableEigenvalueCount A ≤ Fintype.card r := by
  obtain ⟨Up, hUp, horth, hsum⟩ :=
    Matrix.exists_isOrthonormalCols_compl_of_fintype
      (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1)
  let Ftilde := lowRankSteadyStateGain (discretizedStateMat A h) Gd C M Ubar
  have hred_schur :
      (reducedStateMat (discretizedStateMat A h) Ubar *
        (1 - Ftilde * reducedObsMat C Ubar)).IsSchurStable :=
    isSchurStable_lowRankSteadyState hReach hObs hM
  have hchar_split :
      A.charpoly = (Ubarᵀ * A * Ubar).charpoly * (Upᵀ * A * Up).charpoly :=
    charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hUbar.1 hUp horth hsum
  have hexp_disk :
      (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.HasRootsInUnitDisk ↔
        ∀ z : ℂ, Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 → z.re < 0 := by
    rw [Polynomial.hasRootsInUnitDisk_iff]
    constructor
    · intro hdisk z hz
      have hz_mem : z ∈ ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact hz
      have hexp_mem :
          Complex.exp (z * (h : ℂ)) ∈
            ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h]
        exact Multiset.mem_map.mpr ⟨z, hz_mem, rfl⟩
      have hexp_root :
          Polynomial.aeval (Complex.exp (z * (h : ℂ)))
            (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hexp_mem
      have hnorm : ‖Complex.exp (z * (h : ℂ))‖ < 1 := hdisk _ hexp_root
      rw [Complex.norm_exp, Real.exp_lt_one_iff] at hnorm
      have hre_mul : (z * (h : ℂ)).re = z.re * h := by
        simp [Complex.mul_re]
      rw [hre_mul] at hnorm
      exact (mul_neg_iff.mp hnorm).resolve_left (fun h0 ↦ absurd hh (not_lt.mpr h0.2.le)) |>.1
    · intro hneg w hw
      have hw_mem :
          w ∈ ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact hw
      rw [roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h, Multiset.mem_map] at hw_mem
      obtain ⟨z, hz_mem, rfl⟩ := hw_mem
      have hz : Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz_mem
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have hre_mul : (z * (h : ℂ)).re = z.re * h := by
        simp [Complex.mul_re]
      rw [hre_mul]
      exact mul_neg_of_neg_of_pos (hneg z hz) hh
  have hcl_iff :
      (lowRankClosedLoop (discretizedStateMat A h) C Ubar Ftilde).IsSchurStable ↔
        ∀ z : ℂ, Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 → z.re < 0 := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      charpoly_lowRankClosedLoop_eq_mul_compl hUbar.1 hUp horth hsum h Ftilde,
      Polynomial.hasRootsInUnitDisk_mul_iff,
      ← Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, hexp_disk]
    exact ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨hred_schur, h2⟩⟩
  rw [hcl_iff]
  let p₁ℂ : ℂ[X] := (Ubarᵀ * A * Ubar).charpoly.map (algebraMap ℝ ℂ)
  let r₁ : Multiset ℂ := p₁ℂ.roots
  let r₂ : Multiset ℂ := ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots
  have hroots_split : (A.charpoly.map (algebraMap ℝ ℂ)).roots = r₁ + r₂ := by
    rw [hchar_split, Polynomial.map_mul,
      Polynomial.roots_mul
        (mul_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero
          ((Matrix.charpoly_monic _).map _).ne_zero)]
  have hunst_eq :
      unstableEigenvalueCount A =
        (r₁.filter (fun z : ℂ ↦ 0 ≤ z.re)).card +
          (r₂.filter (fun z : ℂ ↦ 0 ≤ z.re)).card := by
    rw [unstableEigenvalueCount, hroots_split, Multiset.filter_add, Multiset.card_add]
  have hr₁_card : r₁.card = Fintype.card r := by
    rw [← (IsAlgClosed.splits p₁ℂ).natDegree_eq_card_roots]
    simp [p₁ℂ, Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  constructor
  · intro hneg
    have hr₂_zero : (r₂.filter (fun z : ℂ ↦ 0 ≤ z.re)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz
      rw [not_le]
      exact hneg z (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz)
    rw [hunst_eq, hr₂_zero, add_zero, ← hr₁_card]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  · intro hle z hz
    by_contra hnonneg
    rw [not_lt] at hnonneg
    rcases hUbar.2 with ⟨θ, hθ_card, hdom, q, hmul, htail⟩
    have hq_eq : q = (Upᵀ * A * Up).charpoly :=
      mul_left_cancel₀ (Matrix.charpoly_monic (Ubarᵀ * A * Ubar)).ne_zero
        (hmul.symm.trans hchar_split)
    have hz_le_θ : z.re ≤ θ := by
      rw [hq_eq] at htail
      exact htail z hz
    have hr₁_all : r₁.filter (fun w : ℂ ↦ 0 ≤ w.re) = r₁ := by
      rw [Multiset.filter_eq_self]
      intro w hw
      have hw_gt : θ < w.re := hdom w (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hw)
      linarith
    have hz_mem_r₂ : z ∈ r₂.filter (fun w : ℂ ↦ 0 ≤ w.re) := by
      rw [Multiset.mem_filter]
      refine ⟨?_, hnonneg⟩
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
        Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hz
    have hr₂_pos : 1 ≤ (r₂.filter (fun w : ℂ ↦ 0 ≤ w.re)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz_mem_r₂⟩
    rw [hunst_eq, hr₁_all, hr₁_card] at hle
    omega

/-- **Corollary of Theorem 1 under full-system reachability and observability**: if $(A, G)$ is
reachable with $h > 0$, $(C, A_d)$ is observable, $\bar{U} \in \mathcal{U}(A, r)$, and $M \succ 0$,
then the steady-state low-rank Kalman filter closed-loop matrix
$A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable if and only if $r \ge r'$. -/
theorem lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov {n p q r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {G : Matrix n q ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {h : ℝ} (hh : 0 < h)
    (hctrl : Matrix.IsControllable A G)
    (hObs : Matrix.IsObservable (discretizedStateMat A h) C)
    (hUbar : Ubar ∈ ojaPrincipalSet A) (hM : M.PosDef) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar
      (lowRankSteadyStateGain (discretizedStateMat A h)
        (discretizedNoiseMat A G h) C M Ubar)).IsSchurStable ↔
      unstableEigenvalueCount A ≤ Fintype.card r :=
  lowRankClosedLoop_isSchurStable_iff hh hUbar
    (isControllable_discretized_and_reduced_of_isControllable hctrl hh
      (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1)).2
    (isObservable_reduced_of_isObservable_discretized hObs hUbar.1)
    hM

end StabilityRankCriterion

/-! ### 3. Error-Covariance Boundedness Equivalence -/

section ErrorCovarianceBoundedness

private lemma re_star_dotProduct_map_mulVec_eq {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re =
      (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) := by
  have hre : ∀ r : ℝ, ((algebraMap ℝ ℂ) r).re = r := fun _ ↦ rfl
  have him : ∀ r : ℝ, ((algebraMap ℝ ℂ) r).im = 0 := fun _ ↦ rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
    Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, him,
    sub_zero, zero_mul, add_zero, neg_mul, sub_neg_eq_add, Finset.mul_sum,
    Finset.sum_add_distrib]

private lemma re_star_dotProduct_map_mulVec_pos {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {w : n → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  rw [re_star_dotProduct_map_mulVec_eq]
  have h1 := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (w i).re)
  have h2 := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (w i).im)
  simp only [star_trivial] at h1 h2
  by_cases hre : (fun i ↦ (w i).re) = 0
  · have him : (fun i ↦ (w i).im) ≠ 0 := by
      intro him
      apply hw
      ext i
      exact Complex.ext (congrFun hre i) (congrFun him i)
    have hp := hM.dotProduct_mulVec_pos him
    simp only [star_trivial] at hp
    linarith
  · have hp := hM.dotProduct_mulVec_pos hre
    simp only [star_trivial] at hp
    linarith

private lemma re_star_dotProduct_map_mulVec_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (w : n → ℂ) :
    0 ≤ (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  rw [re_star_dotProduct_map_mulVec_eq]
  exact add_nonneg
    (hM.dotProduct_mulVec_nonneg (fun i ↦ (w i).re))
    (hM.dotProduct_mulVec_nonneg (fun i ↦ (w i).im))

open scoped Matrix.Norms.Frobenius in
private lemma re_star_dotProduct_map_mulVec_le_frobenius {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re ≤ ‖M‖ * ∑ i : n, ‖w i‖ ^ 2 := by
  rw [re_star_dotProduct_map_mulVec_eq]
  have hquad : ∀ u : n → ℝ, u ⬝ᵥ (M *ᵥ u) ≤ ‖M‖ * ∑ i : n, u i ^ 2 := fun u ↦ by
    have hcs1 :
        ∑ i : n, ∑ j : n, M i j * (u i * u j) ≤
          Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) *
            Real.sqrt (∑ i : n, ∑ j : n, (u i * u j) ^ 2) := by
      simpa only [← Finset.sum_product'] using
        Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
          (fun p : n × n ↦ M p.1 p.2) (fun p : n × n ↦ u p.1 * u p.2)
    have hnormM : Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) = ‖M‖ := by
      rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
      simp [Real.norm_eq_abs, sq_abs]
    have hnormU :
        Real.sqrt (∑ i : n, ∑ j : n, (u i * u j) ^ 2) = ∑ i : n, u i ^ 2 := by
      have hsq : ∑ i : n, ∑ j : n, (u i * u j) ^ 2 = (∑ i : n, u i ^ 2) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]
      rw [hsq, Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))]
    calc u ⬝ᵥ (M *ᵥ u)
        = ∑ i : n, ∑ j : n, M i j * (u i * u j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ‖M‖ * ∑ i : n, u i ^ 2 := by rwa [hnormM, hnormU] at hcs1
  calc (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im)
      ≤ ‖M‖ * ∑ i : n, (w i).re ^ 2 + ‖M‖ * ∑ i : n, (w i).im ^ 2 :=
          add_le_add (hquad _) (hquad _)
    _ = ‖M‖ * ∑ i : n, ‖w i‖ ^ 2 := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine congrArg (‖M‖ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- **Error-covariance boundedness equivalence (Section 3.1/3.2)**: for a stationary basis $\bar{U}$
and gain $F$ with effective innovation-and-process noise covariance
$Q_{\mathrm{eff}} = G_d G_d^\top + (A_d \bar{U} F) M (A_d \bar{U} F)^\top \succ 0$ and
$P_0 \succeq 0$, the discrete Lyapunov error-covariance iteration
$V_{k+1} = A_{\mathrm{cl}} V_k A_{\mathrm{cl}}^\top + Q_{\mathrm{eff}}$ ($V_0 = P_0$) is
uniformly bounded in Frobenius norm if and only if $A_{\mathrm{cl}} = A_d (I_n - \bar{U} F C)$
is Schur stable. -/
theorem bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable {n p m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype m] [Fintype r]
    {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {F : Matrix r p ℝ} {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef)
    (hQeff : (Gd * Gdᵀ + (Ad * Ubar * F) * M * (Ad * Ubar * F)ᵀ).PosDef) :
    (let V : ℕ → Matrix n n ℝ := Nat.rec P₀ fun _ Vk ↦
        lowRankErrorCovStep Ad Gd C M Ubar F Vk
      open scoped Matrix.Norms.Frobenius in
      BddAbove (Set.range fun k : ℕ ↦ ‖V k‖)) ↔
      (lowRankClosedLoop Ad C Ubar F).IsSchurStable := by
  open scoped Matrix.Norms.Frobenius in
  let Acl : Matrix n n ℝ := lowRankClosedLoop Ad C Ubar F
  let Qeff : Matrix n n ℝ := Gd * Gdᵀ + (Ad * Ubar * F) * M * (Ad * Ubar * F)ᵀ
  let V : ℕ → Matrix n n ℝ := Nat.rec P₀ fun _ Vk ↦ lowRankErrorCovStep Ad Gd C M Ubar F Vk
  have hV_step : ∀ k : ℕ, V (k + 1) = Acl * V k * Aclᵀ + Qeff := fun k ↦ by
    dsimp only [V, Acl, Qeff]
    rw [lowRankClosedLoop_def, lowRankErrorCovStep_def, add_assoc]
  have hV_closed : ∀ k : ℕ,
      V k = Acl ^ k * P₀ * (Aclᵀ) ^ k +
        ∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j := fun k ↦ by
    induction k with
    | zero => simp [V]
    | succ k ih =>
      rw [hV_step k, ih, Matrix.mul_add, Matrix.add_mul, Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
        ← Matrix.mul_assoc]
      have hpow_l : ∀ x : ℕ, Acl * Acl ^ x = Acl ^ (x + 1) := fun x ↦ (pow_succ' Acl x).symm
      have hpow_r : ∀ x : ℕ, Aclᵀ ^ x * Aclᵀ = Aclᵀ ^ (x + 1) := fun x ↦ (pow_succ Aclᵀ x).symm
      simp only [Matrix.mul_assoc, hpow_l, hpow_r]
      abel
  constructor
  · rintro ⟨B, hB⟩
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro z v hv heig
    by_contra hge
    rw [not_lt] at hge
    let φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
    let Aclℂ : Matrix n n ℂ := φ Acl
    let Qℂ : Matrix n n ℂ := φ Qeff
    let P₀ℂ : Matrix n n ℂ := φ P₀
    obtain ⟨w, hw_ne, hw_eig⟩ : ∃ w : n → ℂ, w ≠ 0 ∧ Aclℂᴴ *ᵥ w = star z • w := by
      have hdet_z : (Matrix.scalar n z - Aclℂ).det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨v, hv, ?_⟩
        have hmul : Matrix.scalar n z *ᵥ v = z • v := by
          rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
        have heig' : Aclℂ *ᵥ v = z • v := heig
        rw [Matrix.sub_mulVec, hmul, heig', sub_self]
      have hdet_star : (Matrix.scalar n (star z) - Aclℂᴴ).det = 0 := by
        have hconj :
            Matrix.scalar n (star z) - Aclℂᴴ = (Matrix.scalar n z - Aclℂ)ᴴ := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.scalar_apply, Aclℂ]
          · simp [Matrix.scalar_apply, hij, Ne.symm hij, Aclℂ]
        rw [hconj, Matrix.det_conjTranspose, hdet_z, star_zero]
      rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_star
      obtain ⟨w, hw_ne, hw0⟩ := hdet_star
      refine ⟨w, hw_ne, ?_⟩
      have hmul : Matrix.scalar n (star z) *ᵥ w = star z • w := by
        rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
      rw [Matrix.sub_mulVec, hmul, sub_eq_zero] at hw0
      exact hw0.symm
    have hAclT_map : φ (Aclᵀ) = Aclℂᴴ := by
      ext i j
      simp [φ, Aclℂ, Matrix.conjTranspose_apply]
    have hpow_w : ∀ j : ℕ, (Aclℂᴴ) ^ j *ᵥ w = (star z) ^ j • w := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw_eig, smul_smul,
          ← pow_succ]
    have hQ_pos : 0 < (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      re_star_dotProduct_map_mulVec_pos hQeff hw_ne
    have hP₀_nonneg : 0 ≤ (star w ⬝ᵥ (P₀ℂ *ᵥ w)).re :=
      re_star_dotProduct_map_mulVec_nonneg hP₀ w
    have hquad_step : ∀ (j : ℕ) (M₀ : Matrix n n ℝ),
        (star w ⬝ᵥ (φ (Acl ^ j * M₀ * (Aclᵀ) ^ j) *ᵥ w)).re =
          ((‖z‖ ^ 2) ^ j) * (star w ⬝ᵥ (φ M₀ *ᵥ w)).re := fun j M₀ ↦ by
      rw [map_mul, map_mul, map_pow, map_pow, hAclT_map, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hpow_w j]
      have hstar_mul :
          star w ⬝ᵥ (Aclℂ ^ j *ᵥ (φ M₀ *ᵥ ((star z) ^ j • w))) =
            star ((Aclℂᴴ) ^ j *ᵥ w) ⬝ᵥ (φ M₀ *ᵥ ((star z) ^ j • w)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (Aclℂ ^ j),
          ← Matrix.star_mulVec, Matrix.conjTranspose_pow, Matrix.dotProduct_mulVec]
      rw [hstar_mul, hpow_w j, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        star_pow, star_star, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow,
        RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
    have hquad_V : ∀ k : ℕ,
        (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re ≤ (star w ⬝ᵥ (φ (V k) *ᵥ w)).re := fun k ↦ by
      rw [hV_closed k, map_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hquad_step k P₀,
        map_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      have hterm0 : 0 ≤ ((‖z‖ ^ 2) ^ k) * (star w ⬝ᵥ (P₀ℂ *ᵥ w)).re :=
        mul_nonneg (by positivity) hP₀_nonneg
      have hsum_ge :
          (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re ≤
            ∑ j ∈ Finset.range k, (star w ⬝ᵥ (φ (Acl ^ j * Qeff * (Aclᵀ) ^ j) *ᵥ w)).re := by
        calc (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re
            = ∑ _j ∈ Finset.range k, (star w ⬝ᵥ (Qℂ *ᵥ w)).re := by simp [nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range k,
                (star w ⬝ᵥ (φ (Acl ^ j * Qeff * (Aclᵀ) ^ j) *ᵥ w)).re := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [hquad_step j Qeff]
              have hpow_ge : (1 : ℝ) ≤ (‖z‖ ^ 2) ^ j := one_le_pow₀ (one_le_pow₀ hge)
              nlinarith
      linarith
    have hw_sq_pos : 0 < ∑ i : n, ‖w i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    obtain ⟨k, hk⟩ :=
      exists_nat_gt ((max B 0 * ∑ i : n, ‖w i‖ ^ 2) / (star w ⬝ᵥ (Qℂ *ᵥ w)).re)
    have hVk_bd : ‖V k‖ ≤ max B 0 := le_trans (hB ⟨k, rfl⟩) (le_max_left _ _)
    have hquad_le : (star w ⬝ᵥ (φ (V k) *ᵥ w)).re ≤ ‖V k‖ * ∑ i : n, ‖w i‖ ^ 2 :=
      re_star_dotProduct_map_mulVec_le_frobenius (V k) w
    have hk_mul : max B 0 * ∑ i : n, ‖w i‖ ^ 2 < (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      (div_lt_iff₀ hQ_pos).mp hk
    nlinarith [hquad_V k]
  · intro hschur
    obtain ⟨C₀, hC₀, η, hη, hpow⟩ := hschur.exists_frobenius_pow_bound
    have hpowT : ∀ k : ℕ, ‖(Aclᵀ) ^ k‖ ≤ C₀ * η ^ k := fun k ↦ by
      rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]
      exact hpow k
    refine ⟨C₀ ^ 2 * ‖P₀‖ + C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2), ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖V k‖ ≤ _
    rw [hV_closed k]
    have h1 : ‖Acl ^ k * P₀ * (Aclᵀ) ^ k‖ ≤ C₀ ^ 2 * ‖P₀‖ := by
      calc ‖Acl ^ k * P₀ * (Aclᵀ) ^ k‖
          ≤ ‖Acl ^ k‖ * ‖P₀‖ * ‖(Aclᵀ) ^ k‖ :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (C₀ * η ^ k) * ‖P₀‖ * (C₀ * η ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)) (hpowT k)
              (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hη.1.le _)) (norm_nonneg _))
        _ = C₀ ^ 2 * ‖P₀‖ * (η ^ k) ^ 2 := by ring
        _ ≤ C₀ ^ 2 * ‖P₀‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (pow_nonneg hη.1.le _) (pow_le_one₀ hη.1.le hη.2.le))
              (mul_nonneg (sq_nonneg C₀) (norm_nonneg _))
        _ = C₀ ^ 2 * ‖P₀‖ := mul_one _
    have h2 :
        ‖∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j‖ ≤
          C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2) := by
      calc ‖∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j‖
          ≤ ∑ j ∈ Finset.range k, ‖Acl ^ j * Qeff * (Aclᵀ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range k, (C₀ ^ 2 * ‖Qeff‖) * (η ^ 2) ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ‖Acl ^ j * Qeff * (Aclᵀ) ^ j‖
                ≤ ‖Acl ^ j‖ * ‖Qeff‖ * ‖(Aclᵀ) ^ j‖ :=
                  (Matrix.frobenius_norm_mul _ _).trans
                    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              _ ≤ (C₀ * η ^ j) * ‖Qeff‖ * (C₀ * η ^ j) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hpow j) (norm_nonneg _)) (hpowT j)
                    (norm_nonneg _)
                    (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hη.1.le _)) (norm_nonneg _))
              _ = (C₀ ^ 2 * ‖Qeff‖) * (η ^ 2) ^ j := by
                  rw [← pow_mul, mul_comm 2 j, pow_mul]; ring
        _ = (C₀ ^ 2 * ‖Qeff‖) * ∑ j ∈ Finset.range k, (η ^ 2) ^ j := by
            rw [Finset.mul_sum]
        _ ≤ (C₀ ^ 2 * ‖Qeff‖) * (1 / (1 - η ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg C₀) (norm_nonneg _))
            have h1m : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
            rw [le_div_iff₀ h1m]
            have htel :
                (∑ j ∈ Finset.range k, (η ^ 2) ^ j) * (1 - η ^ 2) = 1 - (η ^ 2) ^ k := by
              rw [mul_sub, mul_one, Finset.sum_mul]
              simp only [← pow_succ]
              rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦ (η ^ 2) ^ j) k,
                pow_zero]
            have hpow_nn : 0 ≤ (η ^ 2) ^ k := pow_nonneg (sq_nonneg η) k
            linarith
        _ = C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2) := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end ErrorCovarianceBoundedness

/-! ### 4. Concrete Section 4 Non-Vacuity Witness -/

section ConcreteWitness

/-- **Concrete Section 4 non-vacuity witness**: on the $3 \times 3$ continuous-time system with
$A = \mathrm{diag}(1, 2, -1)$ ($r' = 2$ Hurwitz-unstable eigenvalues), $G = I_3$,
$C = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \end{bmatrix}$, $H = I_2$, $h = 1$, and
$\bar{U} = \begin{bmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{bmatrix}$, all hypotheses of Lemma 4,
Proposition 4, Proposition 5, Proposition 6, and Theorem 1 hold simultaneously:
- `unstableEigenvalueCount A = 2` (`= Fintype.card (Fin 2)`),
- $\bar{U} \in \mathcal{U}(A, 2)$,
- $(A_d, G_d)$ and $(A_{\bar{U}}, G_{\bar{U}})$ are reachable,
- $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$ are observable,
- $\tilde{R}_{\bar{U}} \succ 0$, and
- the full closed-loop matrix $A_d (I_3 - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable. -/
theorem exists_lowRankKalmanFilter_fin_three_witness :
    ∃ (A G : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 2) (Fin 3) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (Ubar : Matrix (Fin 3) (Fin 2) ℝ),
      0 < h ∧
      unstableEigenvalueCount A = 2 ∧
      Ubar ∈ ojaPrincipalSet A ∧
      Matrix.IsControllable A G ∧
      Matrix.IsControllable (discretizedStateMat A h) (discretizedNoiseMat A G h) ∧
      Matrix.IsControllable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedNoiseMat (discretizedNoiseMat A G h) Ubar) ∧
      Matrix.IsObservable (discretizedStateMat A h) C ∧
      Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedObsMat C Ubar) ∧
      (obsNoiseCov H).PosDef ∧
      (lowRankSteadyStateCov (discretizedStateMat A h) (discretizedNoiseMat A G h)
        C (obsNoiseCov H) Ubar).PosDef ∧
      (lowRankClosedLoop (discretizedStateMat A h) C Ubar
        (lowRankSteadyStateGain (discretizedStateMat A h)
          (discretizedNoiseMat A G h) C (obsNoiseCov H) Ubar)).IsSchurStable := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, -1]
  let G : Matrix (Fin 3) (Fin 3) ℝ := 1
  let C : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0]
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ubar : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let Up : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
  have hA_char :
      A.charpoly = (X - Polynomial.C 1) * (X - Polynomial.C 2) * (X + Polynomial.C 1) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
    have hv0 : (![1, 2, -1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, 2, -1] : Fin 3 → ℝ) 1 = 2 := rfl
    have hv2 : (![1, 2, -1] : Fin 3 → ℝ) 2 = -1 := rfl
    rw [hv0, hv1, hv2]
    simp only [map_one, map_ofNat, map_neg]
    ring
  have hA_roots :
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = {(1 : ℂ), (2 : ℂ), (-1 : ℂ)} := by
    rw [hA_char]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    rw [Polynomial.roots_mul
          (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_add_C _)).ne_zero,
      Polynomial.roots_mul ((monic_X_sub_C _).mul (monic_X_sub_C _)).ne_zero,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
    ext z
    simp
  have hunst : unstableEigenvalueCount A = 2 := by
    rw [unstableEigenvalueCount, hA_roots]
    have hfilt :
        (Multiset.filter (fun z : ℂ ↦ 0 ≤ z.re) {(1 : ℂ), (2 : ℂ), (-1 : ℂ)}) =
          {(1 : ℂ), (2 : ℂ)} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_singleton, ite_eq_right (by norm_num)]
      norm_num
    rw [hfilt]
    norm_num
  have hU_st : Ubar ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Matrix.mul_apply, Fin.sum_univ_three]
  have hUp_orth : Up.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Up, Matrix.mul_apply, Fin.sum_univ_three]
  have horth : Ubarᵀ * Up = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Up, Matrix.mul_apply, Fin.sum_univ_three]
  have hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [Ubar, Up]
  have hU_eq : Ubar ∈ ojaEquilibriumSet A := by
    rw [mem_ojaEquilibriumSet_iff]
    refine ⟨hU_st, ?_⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero,
      Matrix.mul_assoc Ubar Ubarᵀ, Matrix.mul_assoc Ubar (Ubarᵀ * A)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hU_mat : Ubarᵀ * A * Ubar = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three]
  have hUp_mat : Upᵀ * A * Up = Matrix.diagonal ![-1] := by
    ext i j; fin_cases i; fin_cases j; simp [A, Up, Matrix.mul_apply, Fin.sum_univ_three]
  have hcard_dom :
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 0 < z.re)).card = 2 := by
    rw [hA_roots]
    have hfilt :
        (Multiset.filter (fun z : ℂ ↦ 0 < z.re) {(1 : ℂ), (2 : ℂ), (-1 : ℂ)}) =
          {(1 : ℂ), (2 : ℂ)} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_singleton, ite_eq_right (by norm_num)]
      norm_num
    rw [hfilt]
    norm_num
  have hU_prin : Ubar ∈ ojaPrincipalSet A := by
    rw [mem_ojaPrincipalSet_iff_compl_charpoly hUp_orth horth hsum]
    refine ⟨hU_eq, 0, hcard_dom, ?_, ?_⟩
    · intro z hz
      rw [hU_mat, Matrix.charpoly_diagonal, Fin.prod_univ_two] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_ofNat,
        map_mul, map_sub, aeval_X, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl <;> norm_num
    · intro z hz
      rw [hUp_mat, Matrix.charpoly_diagonal, Fin.prod_univ_one] at hz
      simp only [Matrix.cons_val_zero, map_neg, map_one, map_sub, aeval_X, sub_eq_zero] at hz
      rw [hz]; norm_num
  have hctrl : Matrix.IsControllable A G := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro x
    have hx : (A ^ 0 * G) *ᵥ x ∈ Matrix.reachableSubmoduleUpTo A G (Fintype.card (Fin 3)) :=
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by simp) x
    simpa [G] using hx
  have hreach_pair :=
    isControllable_discretized_and_reduced_of_isControllable hctrl zero_lt_one
      (Matrix.mem_stiefelMatrixSet_iff.mp hU_st)
  have hAd_diag :
      discretizedStateMat A 1 = Matrix.diagonal ![Real.exp 1, Real.exp 2, Real.exp (-1)] := by
    rw [discretizedStateMat_def, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.exp_diagonal, ← Real.exp_eq_exp_ℝ]
  have hObsAd : Matrix.IsObservable (discretizedStateMat A 1) C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h00 := congrFun (hx 0) 0
    have h01 := congrFun (hx 0) 1
    have h10 := congrFun (hx 1) 0
    simp only [pow_zero, pow_one, hAd_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.isValue, Pi.zero_apply]
      at h00 h01 h10
    norm_num [C] at h00 h01 h10
    have hexp_ne : Real.exp 1 - Real.exp (-1) ≠ 0 := by
      have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hx2 : x 2 = 0 := by
      have hcomb : (Real.exp 1 - Real.exp (-1)) * x 2 =
          Real.exp 1 * (x 0 + x 2) - (Real.exp 1 * x 0 + Real.exp (-1) * x 2) := by ring
      rw [h00, h10, mul_zero, sub_zero, mul_eq_zero] at hcomb
      exact hcomb.resolve_left hexp_ne
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := h01
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  have hObsU :
      Matrix.IsObservable (reducedStateMat (discretizedStateMat A 1) Ubar)
        (reducedObsMat C Ubar) :=
    isObservable_reduced_of_isObservable_discretized hObsAd hU_eq
  have hM : (obsNoiseCov H).PosDef := by
    rw [obsNoiseCov_def]
    simp only [H, Matrix.transpose_one, Matrix.mul_one]
    exact Matrix.PosDef.one
  have hR_pos := posDef_lowRankSteadyStateCov hreach_pair.2 hObsU hM
  have hcl_schur :
      (lowRankClosedLoop (discretizedStateMat A 1) C Ubar
        (lowRankSteadyStateGain (discretizedStateMat A 1)
          (discretizedNoiseMat A G 1) C (obsNoiseCov H) Ubar)).IsSchurStable :=
    (lowRankClosedLoop_isSchurStable_iff zero_lt_one hU_prin hreach_pair.2 hObsU hM).mpr
      (by simp [hunst])
  exact ⟨A, G, C, H, 1, Ubar, zero_lt_one, hunst, hU_prin, hctrl, hreach_pair.1, hreach_pair.2,
    hObsAd, hObsU, hM, hR_pos, hcl_schur⟩

end ConcreteWitness

end Papers.arxiv_2407_05675
