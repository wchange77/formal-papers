module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Shuyu Zhan, Melanie N.
   Zeilinger, Glen Chou, "VISION-SLS: Safe Perception-Based Control from Learned Visual
   Representations via System Level Synthesis", arXiv:2604.24894 (v1),
   https://arxiv.org/abs/2604.24894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24894.Defs
public import Papers.arxiv_2604_24894.SystemLevelParam
public import Papers.arxiv_2604_24894.RiccatiFeasibility
public import Papers.arxiv_2604_24894.InnovationsDecomp

import TauCeti.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double-Riccati LQG Optimality for Output-Feedback SLS (`arXiv:2604.24894v1`)

Optimality half of Proposition 4 (`prop:riccati`) for the finite-horizon output-feedback LQG
program (`eq:lqg`) via backward LQR Riccati completion of squares
(`eq:controller_optimization`), stochastic white-noise equivalence (`eq:lqg_expected_cost`),
and a concrete 2D strict-optimality witness.

## Main declarations

- `le_ctrlInnovCost_of_causal_dynamics`, `innovGain_doubleRiccatiSLSResponse`,
  `ctrlInnovCost_doubleRiccatiSLSResponse`: backward LQR Riccati completion of squares
  (`eq:controller_optimization`).
- `lqgObjectiveCost_doubleRiccatiSLSResponse`, `doubleRiccatiSLSResponse_optimal`, `prop_riccati`:
  closed-form optimal LQG cost and global optimality of `doubleRiccatiSLSResponse` (`prop:riccati`).
- `stochasticLQGCost`, `stochasticLQGCost_eq_lqgObjectiveCost`: equivalence between expected
  quadratic cost under second-order white noise and `lqgObjectiveCost` (`eq:lqg_expected_cost`).
- `exists_doubleRiccati_strictly_optimal_fin_two`: concrete `T = 2`, 2D witness showing strict
  suboptimality of zero-gain feedback relative to `doubleRiccatiSLSResponse`.

## Source correspondence

- `main_arxiv.tex`, Section IV (`eq:lqg`, L442–477), Section VI-A
  (`prop:riccati`, `eq:riccati`–`eq:slp_fast`, L804–864), and Appendix B (`appA_proof_SLP`,
  `eq:lqg_expected_cost`–`eq:observer_optimization`, L1098–1270).

## Formalization Notes

- Uses the repaired causal observer recursion `obsStateResp` / `obsMeasResp` from
  `RiccatiFeasibility.lean` (see `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section RiccatiOptimalityProof

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
  [DecidableEq nx] [DecidableEq nu] [DecidableEq ny]

omit [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma lqr_step_matrix_completion
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {S : Matrix nx nx ℝ}
    (hR : R.PosDef) (hS : S.PosSemidef)
    (X : Matrix nx ny ℝ) (U : Matrix nu ny ℝ) :
    Xᵀ * Q * X + Uᵀ * R * U + (A * X + B * U)ᵀ * S * (A * X + B * U) =
      Xᵀ * Matrix.riccatiStep A B Q R S * X +
        (U + Matrix.lqrGain A B R S * X)ᵀ *
          Matrix.lqrControlHessian B R S * (U + Matrix.lqrGain A B R S * X) := by
  let H := Matrix.lqrControlHessian B R S
  let K := Matrix.lqrGain A B R S
  have hHunit : IsUnit H := Matrix.isUnit_lqrControlHessian B hR hS
  have hHK : H * K = Bᵀ * S * A := Matrix.lqrControlHessian_mul_lqrGain A B hHunit
  have hKTH : Kᵀ * H = Aᵀ * S * B :=
    Matrix.transpose_lqrGain_mul_lqrControlHessian A B hR.1.isSymm hS.1.isSymm hHunit
  have hKTHK : Kᵀ * H * K = Aᵀ * S * B * H⁻¹ * (Bᵀ * S * A) := by
    rw [hKTH]; dsimp only [K, H]; rw [Matrix.lqrGain_def]; simp only [Matrix.mul_assoc]
  rw [Matrix.riccatiStep_def]
  change Xᵀ * Q * X + Uᵀ * R * U + (A * X + B * U)ᵀ * S * (A * X + B * U) =
    Xᵀ * (Q + Aᵀ * S * A - Aᵀ * S * B * H⁻¹ * (Bᵀ * S * A)) * X +
      (U + K * X)ᵀ * H * (U + K * X)
  rw [← hKTHK]
  have hL : (A * X + B * U)ᵀ * S * (A * X + B * U) =
      Xᵀ * (Aᵀ * S * A) * X + Xᵀ * (Aᵀ * S * B) * U + Uᵀ * (Bᵀ * S * A) * X +
        Uᵀ * (Bᵀ * S * B) * U := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have hR1 : Xᵀ * (Q + Aᵀ * S * A - Kᵀ * H * K) * X =
      Xᵀ * Q * X + Xᵀ * (Aᵀ * S * A) * X - Xᵀ * (Kᵀ * H * K) * X := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hR2 : (U + K * X)ᵀ * H * (U + K * X) =
      Uᵀ * R * U + Uᵀ * (Bᵀ * S * B) * U + Uᵀ * (Bᵀ * S * A) * X + Xᵀ * (Aᵀ * S * B) * U +
        Xᵀ * (Kᵀ * H * K) * X := by
    have hHdef : H = R + Bᵀ * S * B := Matrix.lqrControlHessian_def B R S
    calc
      (U + K * X)ᵀ * H * (U + K * X)
          = Uᵀ * H * U + Uᵀ * (H * K) * X + Xᵀ * (Kᵀ * H) * U + Xᵀ * (Kᵀ * H * K) * X := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_assoc]
            abel
      _ = Uᵀ * (R + Bᵀ * S * B) * U + Uᵀ * (Bᵀ * S * A) * X + Xᵀ * (Aᵀ * S * B) * U +
            Xᵀ * (Kᵀ * H * K) * X := by
            rw [hHK, hKTH, ← hHdef]
      _ = Uᵀ * R * U + Uᵀ * (Bᵀ * S * B) * U + Uᵀ * (Bᵀ * S * A) * X + Xᵀ * (Aᵀ * S * B) * U +
            Xᵀ * (Kᵀ * H * K) * X := by
            simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hL, hR1, hR2]
  abel

omit [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma channel_telescope (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    {Gx : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ}
    {Gu : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hStep : ∀ k j : Fin T, j.1 < k.1 →
      blkGet Gx k.succ j = sys.A k * blkGet Gx k.castSucc j + sys.B k * blkGet Gu k j)
    (j : Fin T) (d : ℕ) (hd : j.1 + 1 + d ≤ T) :
    (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + d then
        (blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
          (blkGet Gu k j)ᵀ * R * blkGet Gu k j else 0) +
      (blkGet Gx ⟨j.1 + 1 + d, by omega⟩ j)ᵀ *
        lqrBackRiccatiS sys Q P R ⟨j.1 + 1 + d, by omega⟩ *
        blkGet Gx ⟨j.1 + 1 + d, by omega⟩ j =
    (blkGet Gx j.succ j)ᵀ * lqrBackRiccatiS sys Q P R j.succ * blkGet Gx j.succ j +
      ∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + d then
        (blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j)ᵀ *
          Matrix.lqrControlHessian (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ) *
          (blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j) else 0 := by
  classical
  induction d with
  | zero =>
    have h0 : ∀ k : Fin T, ¬ (j.1 < k.1 ∧ k.1 < j.1 + 1 + 0) := fun k h ↦ by omega
    have hs1 : (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + 0 then
        (blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
          (blkGet Gu k j)ᵀ * R * blkGet Gu k j else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right (h0 k)
    have hs2 : (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + 0 then
        (blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j)ᵀ *
          Matrix.lqrControlHessian (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ) *
          (blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right (h0 k)
    rw [hs1, hs2, zero_add]; conv_rhs => rw [add_zero]
    rfl
  | succ d ih =>
    let k₀ : Fin T := ⟨j.1 + 1 + d, by omega⟩
    have hk₀_gt : j.1 < k₀.1 := by dsimp only [k₀]; omega
    have hsplit_sum : ∀ (f : Fin T → Matrix ny ny ℝ),
        (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + (d + 1) then f k else 0) =
          (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + d then f k else 0) + f k₀ := by
      intro f; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm]
      have hk₀_c : j.1 < k₀.1 ∧ k₀.1 < j.1 + 1 + (d + 1) := ⟨hk₀_gt, by dsimp only [k₀]; omega⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk₀_c h)]; congr 1
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k₀)]
      have hk₀_n : ¬ (j.1 < k₀.1 ∧ k₀.1 < j.1 + 1 + d) := by dsimp only [k₀]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₀_n), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k.1 ≠ k₀.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hiff : (j.1 < k.1 ∧ k.1 < j.1 + 1 + (d + 1)) ↔ (j.1 < k.1 ∧ k.1 < j.1 + 1 + d) := by
        dsimp only [k₀] at hne; omega
      by_cases hc : j.1 < k.1 ∧ k.1 < j.1 + 1 + d
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hc) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hc)]
    rw [hsplit_sum, hsplit_sum]
    have hcomp := lqr_step_matrix_completion (sys.A k₀) (sys.B k₀) Q hR
      (posSemidef_lqrBackRiccatiS sys hQ hP hR k₀.succ)
      (blkGet Gx k₀.castSucc j) (blkGet Gu k₀ j)
    have hsucc_eq : (⟨j.1 + 1 + (d + 1), by omega⟩ : Fin (T + 1)) = k₀.succ := by
      ext; simp [k₀]; omega
    have hcast_eq : (⟨j.1 + 1 + d, by omega⟩ : Fin (T + 1)) = k₀.castSucc := by
      ext; simp [k₀]
    have hgain : blkGet Gu k₀ j +
        Matrix.lqrGain (sys.A k₀) (sys.B k₀) R (lqrBackRiccatiS sys Q P R k₀.succ) *
          blkGet Gx k₀.castSucc j =
        blkGet Gu k₀ j - lqrBackGainK sys Q P R k₀ * blkGet Gx k₀.castSucc j := by
      rw [lqrBackGainK_def, Matrix.neg_mul, sub_neg_eq_add]
    rw [← hStep k₀ j hk₀_gt, ← lqrBackRiccatiS_castSucc, hgain] at hcomp
    calc
      (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + d then
          (blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
            (blkGet Gu k j)ᵀ * R * blkGet Gu k j else 0) +
        ((blkGet Gx k₀.castSucc j)ᵀ * Q * blkGet Gx k₀.castSucc j +
          (blkGet Gu k₀ j)ᵀ * R * blkGet Gu k₀ j) +
        (blkGet Gx ⟨j.1 + 1 + (d + 1), by omega⟩ j)ᵀ *
          lqrBackRiccatiS sys Q P R ⟨j.1 + 1 + (d + 1), by omega⟩ *
          blkGet Gx ⟨j.1 + 1 + (d + 1), by omega⟩ j
          = ((∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + d then
              (blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
                (blkGet Gu k j)ᵀ * R * blkGet Gu k j else 0) +
            (blkGet Gx ⟨j.1 + 1 + d, by omega⟩ j)ᵀ *
              lqrBackRiccatiS sys Q P R ⟨j.1 + 1 + d, by omega⟩ *
              blkGet Gx ⟨j.1 + 1 + d, by omega⟩ j) +
            (blkGet Gu k₀ j - lqrBackGainK sys Q P R k₀ * blkGet Gx k₀.castSucc j)ᵀ *
              Matrix.lqrControlHessian (sys.B k₀) R (lqrBackRiccatiS sys Q P R k₀.succ) *
              (blkGet Gu k₀ j - lqrBackGainK sys Q P R k₀ * blkGet Gx k₀.castSucc j) := by
            rw [hsucc_eq, add_assoc, hcomp, ← add_assoc, hcast_eq]
      _ = _ := by rw [ih (by omega)]; abel

omit [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu] [DecidableEq ny] in
private lemma trace_mul_sandwich {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α α ℝ) (Z : Matrix α β ℝ) (S : Matrix β β ℝ) :
    (W * (Z * S * Zᵀ)).trace = (Zᵀ * W * Z * S).trace := by
  rw [← Matrix.mul_assoc W (Z * S) Zᵀ, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq nx] in
private lemma ctrlInnovCost_channel_completion (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    {Gx : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ}
    {Gu : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hGx_strict : IsStrictBlockLowerTri Gx) (hGu_strict : IsStrictBlockLowerTri Gu)
    (hInit : ∀ j : Fin T, blkGet Gx j.succ j = -(kalmanPredGainL sys j)ᵀ)
    (hStep : ∀ k j : Fin T, j.1 < k.1 →
      blkGet Gx k.succ j = sys.A k * blkGet Gx k.castSucc j + sys.B k * blkGet Gu k j) :
    ctrlInnovCost sys Q P R Gx Gu =
      (∑ j : Fin T, (lqrBackRiccatiS sys Q P R j.succ * (kalmanPredGainL sys j)ᵀ *
        (sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ) *
        kalmanPredGainL sys j).trace) +
      ∑ j : Fin T, ∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1)) then
        ((blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j)ᵀ *
          Matrix.lqrControlHessian (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ) *
          (blkGet Gu k j - lqrBackGainK sys Q P R k * blkGet Gx k.castSucc j) *
          innovCovBlock sys j).trace else 0 := by
  classical
  have hctrl_swap : ctrlInnovCost sys Q P R Gx Gu = ∑ j : Fin T,
      (((∑ k : Fin T, ((blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
          (blkGet Gu k j)ᵀ * R * blkGet Gu k j)) +
        (blkGet Gx (Fin.last T) j)ᵀ * P * blkGet Gx (Fin.last T) j) *
        innovCovBlock sys j).trace := by
    rw [ctrlInnovCost_def]; simp_rw [Matrix.mul_sum, trace_sum]
    have hQsum :
        (∑ k : Fin T, ∑ j : Fin T, (Q * (blkGet Gx k.castSucc j * innovCovBlock sys j *
          (blkGet Gx k.castSucc j)ᵀ)).trace) =
          ∑ j : Fin T, ∑ k : Fin T, ((blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j *
            innovCovBlock sys j).trace := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        trace_mul_sandwich Q (blkGet Gx k.castSucc j) (innovCovBlock sys j)
    have hRsum :
        (∑ k : Fin T, ∑ j : Fin T, (R * (blkGet Gu k j * innovCovBlock sys j *
          (blkGet Gu k j)ᵀ)).trace) =
          ∑ j : Fin T, ∑ k : Fin T,
            ((blkGet Gu k j)ᵀ * R * blkGet Gu k j * innovCovBlock sys j).trace := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        trace_mul_sandwich R (blkGet Gu k j) (innovCovBlock sys j)
    have hPsum :
        (∑ j : Fin T, (P * (blkGet Gx (Fin.last T) j * innovCovBlock sys j *
          (blkGet Gx (Fin.last T) j)ᵀ)).trace) =
          ∑ j : Fin T, ((blkGet Gx (Fin.last T) j)ᵀ * P * blkGet Gx (Fin.last T) j *
            innovCovBlock sys j).trace :=
      Finset.sum_congr rfl fun j _ ↦
        trace_mul_sandwich P (blkGet Gx (Fin.last T) j) (innovCovBlock sys j)
    rw [Finset.sum_add_distrib, hQsum, hRsum, hPsum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
    simp_rw [Matrix.add_mul, trace_add]
    rw [← Finset.sum_add_distrib]
  rw [hctrl_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htel := channel_telescope sys hQ hP hR hStep j (T - (j.1 + 1)) (by omega)
  have hT_eq : (⟨j.1 + 1 + (T - (j.1 + 1)), by omega⟩ : Fin (T + 1)) = Fin.last T := by
    ext; simp [Fin.last]
  have hsum_eq : (∑ k : Fin T, if j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1)) then
      (blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
        (blkGet Gu k j)ᵀ * R * blkGet Gu k j else 0) =
      ∑ k : Fin T, ((blkGet Gx k.castSucc j)ᵀ * Q * blkGet Gx k.castSucc j +
        (blkGet Gu k j)ᵀ * R * blkGet Gu k j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j.1 < k.1
    · have hc : j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1)) := ⟨hjk, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · have hle : k.1 ≤ j.1 := Nat.le_of_not_gt hjk
      have hc : ¬ (j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1))) := fun h ↦ hjk h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        hGx_strict k.castSucc j (by rw [Fin.val_castSucc]; exact hle),
        hGu_strict k j hle, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  rw [hT_eq, lqrBackRiccatiS_last, hsum_eq, hInit j] at htel
  rw [htel, Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
  congr 1
  · rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, neg_neg, ← innovCovBlock_def,
      Matrix.mul_assoc (kalmanPredGainL sys j), Matrix.mul_assoc (kalmanPredGainL sys j),
      Matrix.trace_mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hc : j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1))
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        Matrix.zero_mul, trace_zero]

omit [DecidableEq nx] in
/-- Backward LQR completion-of-squares lower bound on `ctrlInnovCost`
(`eq:controller_optimization`, L1181–1205). -/
theorem le_ctrlInnovCost_of_causal_dynamics (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    {Gx : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ}
    {Gu : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hGx_strict : IsStrictBlockLowerTri Gx) (hGu_strict : IsStrictBlockLowerTri Gu)
    (hInit : ∀ j : Fin T, blkGet Gx j.succ j = -(kalmanPredGainL sys j)ᵀ)
    (hStep : ∀ k j : Fin T, j.1 < k.1 →
      blkGet Gx k.succ j = sys.A k * blkGet Gx k.castSucc j + sys.B k * blkGet Gu k j) :
    ∑ j : Fin T, (lqrBackRiccatiS sys Q P R j.succ * (kalmanPredGainL sys j)ᵀ *
      (sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ) *
      kalmanPredGainL sys j).trace ≤ ctrlInnovCost sys Q P R Gx Gu := by
  classical
  rw [ctrlInnovCost_channel_completion sys hQ hP hR hGx_strict hGu_strict hInit hStep]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
  by_cases hc : j.1 < k.1 ∧ k.1 < j.1 + 1 + (T - (j.1 + 1))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    exact Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg
      (Matrix.posDef_lqrControlHessian (sys.B k) hR
        (posSemidef_lqrBackRiccatiS sys hQ hP hR k.succ)).posSemidef
      (posDef_innovCovBlock sys hF j).posSemidef _
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]

omit [Fintype nu] [DecidableEq nu] in
private lemma innov_obs_proj_identity {p : ℕ} {γ : Type*}
    (sys : LTVSystemData T nx nu ny) (G : Matrix (Fin p × γ) (Fin T × ny) ℝ) :
    G = G * (obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys) + 1) +
      (G * obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys)) * innovGainOp sys := by
  rw [obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp sys, Matrix.mul_neg, Matrix.mul_add,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc, Matrix.mul_neg]; abel_nf

/-- For `doubleRiccatiSLSResponse sys Q P R`, the innovation responses equal
$\mathbf{G}_x = \bar{\mathbf{\Phi}}^{\mathrm{x}} \mathbf{L}_{\mathrm{op}}$ and
$\mathbf{G}_u = \bar{\mathbf{\Phi}}^{\mathrm{u}} \mathbf{L}_{\mathrm{op}}$. -/
theorem innovGain_doubleRiccatiSLSResponse (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    innovStateGain sys (doubleRiccatiSLSResponse sys Q P R) =
        ctrlStateResp sys (lqrBackGainK sys Q P R) * innovGainOp sys ∧
      innovInputGain sys (doubleRiccatiSLSResponse sys Q P R) =
        ctrlInputResp sys (lqrBackGainK sys Q P R) * innovGainOp sys := by
  let ΦStar := doubleRiccatiSLSResponse sys Q P R
  let Φbx := ctrlStateResp sys (lqrBackGainK sys Q P R)
  let Φbu := ctrlInputResp sys (lqrBackGainK sys Q P R)
  let Φhx := obsStateResp sys (kalmanPredGainL sys)
  let Φhy := obsMeasResp sys (kalmanPredGainL sys)
  rcases slpResponse_eq_innov_decomp (isCausalSLSResponse_doubleRiccatiSLSResponse sys Q P R)
    (satisfiesSLPConstraints_doubleRiccatiSLSResponse sys Q P R) with ⟨hxw, huw, hxe, hue⟩
  have hxw_s : ΦStar.Φxw = (Φbx * innovGainOp sys) * obsShiftOp sys * Φhx + Φhx := by
    dsimp only [ΦStar, Φbx, Φhx]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φxw]
    calc
      ctrlStateResp sys (lqrBackGainK sys Q P R) + obsStateResp sys (kalmanPredGainL sys) -
          ctrlStateResp sys (lqrBackGainK sys Q P R) * stateTransitionOp sys *
            obsStateResp sys (kalmanPredGainL sys)
          = ctrlStateResp sys (lqrBackGainK sys Q P R) *
              (1 - stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys)) +
              obsStateResp sys (kalmanPredGainL sys) := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = (ctrlStateResp sys (lqrBackGainK sys Q P R) * innovGainOp sys) *
            obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys) +
            obsStateResp sys (kalmanPredGainL sys) := by
            rw [one_sub_stateTransitionOp_mul_obsStateResp]; simp only [Matrix.mul_assoc]
  have hxe_s : ΦStar.Φxe = (Φbx * innovGainOp sys) * (obsShiftOp sys * Φhy + 1) + Φhy := by
    dsimp only [ΦStar, Φbx, Φhy]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φxe]
    calc
      obsMeasResp sys (kalmanPredGainL sys) -
          ctrlStateResp sys (lqrBackGainK sys Q P R) * stateTransitionOp sys *
            obsMeasResp sys (kalmanPredGainL sys)
          = ctrlStateResp sys (lqrBackGainK sys Q P R) *
              (-(stateTransitionOp sys * obsMeasResp sys (kalmanPredGainL sys))) +
              obsMeasResp sys (kalmanPredGainL sys) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = (ctrlStateResp sys (lqrBackGainK sys Q P R) * innovGainOp sys) *
            (obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys) + 1) +
            obsMeasResp sys (kalmanPredGainL sys) := by
            rw [neg_stateTransitionOp_mul_obsMeasResp, add_comm 1]; simp only [Matrix.mul_assoc]
  have huw_s : ΦStar.Φuw = (Φbu * innovGainOp sys) * obsShiftOp sys * Φhx := by
    dsimp only [ΦStar, Φbu, Φhx]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φuw,
      one_sub_stateTransitionOp_mul_obsStateResp]; simp only [Matrix.mul_assoc]
  have hue_s : ΦStar.Φue = (Φbu * innovGainOp sys) * (obsShiftOp sys * Φhy + 1) := by
    dsimp only [ΦStar, Φbu, Φhy]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φue]
    calc
      -(ctrlInputResp sys (lqrBackGainK sys Q P R) * stateTransitionOp sys *
          obsMeasResp sys (kalmanPredGainL sys))
          = ctrlInputResp sys (lqrBackGainK sys Q P R) *
              (-(stateTransitionOp sys * obsMeasResp sys (kalmanPredGainL sys))) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = (ctrlInputResp sys (lqrBackGainK sys Q P R) * innovGainOp sys) *
            (obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys) + 1) := by
            rw [neg_stateTransitionOp_mul_obsMeasResp, add_comm 1]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · calc
      innovStateGain sys ΦStar =
          (innovStateGain sys ΦStar * (obsShiftOp sys * Φhy + 1)) +
            (innovStateGain sys ΦStar * obsShiftOp sys * Φhx) * innovGainOp sys :=
          innov_obs_proj_identity sys _
      _ = (ΦStar.Φxe - Φhy) + (ΦStar.Φxw - Φhx) * innovGainOp sys := by
          dsimp only [ΦStar, Φhx, Φhy]; rw [hxe, hxw]; abel_nf
      _ = ((Φbx * innovGainOp sys) * (obsShiftOp sys * Φhy + 1)) +
            ((Φbx * innovGainOp sys) * obsShiftOp sys * Φhx) * innovGainOp sys := by
          rw [hxe_s, hxw_s]; abel_nf
      _ = Φbx * innovGainOp sys := (innov_obs_proj_identity sys _).symm
  · calc
      innovInputGain sys ΦStar =
          (innovInputGain sys ΦStar * (obsShiftOp sys * Φhy + 1)) +
            (innovInputGain sys ΦStar * obsShiftOp sys * Φhx) * innovGainOp sys :=
          innov_obs_proj_identity sys _
      _ = ΦStar.Φue + ΦStar.Φuw * innovGainOp sys := by
          dsimp only [ΦStar, Φhx, Φhy]; rw [hue, huw]
      _ = ((Φbu * innovGainOp sys) * (obsShiftOp sys * Φhy + 1)) +
            ((Φbu * innovGainOp sys) * obsShiftOp sys * Φhx) * innovGainOp sys := by
          rw [hue_s, huw_s]
      _ = Φbu * innovGainOp sys := (innov_obs_proj_identity sys _).symm

/-- Exact innovation control cost achieved by `doubleRiccatiSLSResponse sys Q P R`. -/
theorem ctrlInnovCost_doubleRiccatiSLSResponse (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef) :
    ctrlInnovCost sys Q P R
      (innovStateGain sys (doubleRiccatiSLSResponse sys Q P R))
      (innovInputGain sys (doubleRiccatiSLSResponse sys Q P R)) =
      ∑ j : Fin T, (lqrBackRiccatiS sys Q P R j.succ * (kalmanPredGainL sys j)ᵀ *
        (sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ) *
        kalmanPredGainL sys j).trace := by
  have hCausal := isCausalSLSResponse_doubleRiccatiSLSResponse sys Q P R
  have hSLP := satisfiesSLPConstraints_doubleRiccatiSLSResponse sys Q P R
  rcases innovGain_doubleRiccatiSLSResponse sys Q P R with ⟨hGx_eq, hGu_eq⟩
  rw [ctrlInnovCost_channel_completion sys hQ hP hR
    (isStrictBlockLowerTri_innovStateGain hCausal hSLP)
    (isStrictBlockLowerTri_innovInputGain hCausal hSLP)
    (blkGet_innovStateGain_succ hCausal hSLP)
    (fun k j hjk ↦ blkGet_innovStateGain_step_of_lt hCausal hSLP hjk)]
  suffices hzero : ∀ j k : Fin T,
      blkGet (innovInputGain sys (doubleRiccatiSLSResponse sys Q P R)) k j -
        lqrBackGainK sys Q P R k *
          blkGet (innovStateGain sys (doubleRiccatiSLSResponse sys Q P R)) k.castSucc j = 0 by
    simp [hzero]
  intro j k; rw [hGu_eq, hGx_eq, blkGet_mul, blkGet_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [blkGet_ctrlInputResp_apply, Matrix.mul_assoc, sub_self]

/-- Exact closed-form optimal LQG objective value of `doubleRiccatiSLSResponse sys Q P R`
(`prop:riccati`, L804–861). -/
theorem lqgObjectiveCost_doubleRiccatiSLSResponse (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) :
    lqgObjectiveCost sys Q P R (doubleRiccatiSLSResponse sys Q P R) =
      (∑ j : Fin T, (lqrBackRiccatiS sys Q P R j.succ * (kalmanPredGainL sys j)ᵀ *
        (sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ) *
        kalmanPredGainL sys j).trace) + obsErrorCost sys Q P := by
  rw [lqgObjectiveCost_eq_ctrlInnovCost_add_obsErrorCost sys Q P R hF
      (isCausalSLSResponse_doubleRiccatiSLSResponse sys Q P R)
      (satisfiesSLPConstraints_doubleRiccatiSLSResponse sys Q P R),
    ctrlInnovCost_doubleRiccatiSLSResponse sys hQ hP hR]

/-- Global LQG optimality of `doubleRiccatiSLSResponse sys Q P R` over all causal SLP-feasible
responses `Φ` (`prop:riccati`, L804–861, L1098–1270). -/
theorem doubleRiccatiSLSResponse_optimal (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    (Φ : SLSResponse T nx nu ny) (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) :
    lqgObjectiveCost sys Q P R (doubleRiccatiSLSResponse sys Q P R) ≤
      lqgObjectiveCost sys Q P R Φ := by
  rw [lqgObjectiveCost_doubleRiccatiSLSResponse sys hQ hP hR hF,
    lqgObjectiveCost_eq_ctrlInnovCost_add_obsErrorCost sys Q P R hF hCausal hSLP]
  exact add_le_add_left (le_ctrlInnovCost_of_causal_dynamics sys hQ hP hR hF
    (isStrictBlockLowerTri_innovStateGain hCausal hSLP)
    (isStrictBlockLowerTri_innovInputGain hCausal hSLP)
    (blkGet_innovStateGain_succ hCausal hSLP)
    (fun k j hjk ↦ blkGet_innovStateGain_step_of_lt hCausal hSLP hjk)) _

/-- Proposition 4 (`prop:riccati`, L804–861): `doubleRiccatiSLSResponse sys Q P R` is causal,
satisfies all affine SLP constraints (`eq:slp_convex`), and minimizes `lqgObjectiveCost` over all
causal SLP-feasible closed-loop responses. -/
theorem prop_riccati (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) :
    let ΦStar := doubleRiccatiSLSResponse sys Q P R
    IsCausalSLSResponse ΦStar ∧ SatisfiesSLPConstraints sys ΦStar ∧
      ∀ Φ : SLSResponse T nx nu ny, IsCausalSLSResponse Φ → SatisfiesSLPConstraints sys Φ →
        lqgObjectiveCost sys Q P R ΦStar ≤ lqgObjectiveCost sys Q P R Φ :=
  ⟨isCausalSLSResponse_doubleRiccatiSLSResponse sys Q P R,
   satisfiesSLPConstraints_doubleRiccatiSLSResponse sys Q P R,
   doubleRiccatiSLSResponse_optimal sys hQ hP hR hF⟩

end RiccatiOptimalityProof

section StochasticLQGRealization

open MeasureTheory ProbabilityTheory

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
  [DecidableEq nx] [DecidableEq ny]

/-- Expected finite-horizon LQG quadratic cost (`eq:lqg_expected_cost`, L1110–1119) under a
stochastic realization `(w0, w, e)` on `(Ω, P_meas)`. -/
noncomputable def stochasticLQGCost {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω)
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Φ : SLSResponse T nx nu ny)
    (w0 : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (e : ℕ → Ω → ny → ℝ) : ℝ :=
  ∫ ω,
    let wStack : Fin (T + 1) × nx → ℝ :=
      vecOf (Fin.cases (w0 ω) (fun j : Fin T ↦ w j.1 ω))
    let eStack : Fin T × ny → ℝ := vecOf (fun j : Fin T ↦ e j.1 ω)
    let Δx : Fin (T + 1) × nx → ℝ :=
      Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ wStack) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ eStack)
    let Δu : Fin T × nu → ℝ :=
      Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ wStack) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ eStack)
    (∑ k : Fin T,
      (vecGet Δx k.castSucc ⬝ᵥ (Q *ᵥ vecGet Δx k.castSucc) +
        vecGet Δu k ⬝ᵥ (R *ᵥ vecGet Δu k))) +
    vecGet Δx (Fin.last T) ⬝ᵥ (P *ᵥ vecGet Δx (Fin.last T)) ∂P_meas

omit [Fintype nx] [Fintype nu] [Fintype ny] in
private lemma stackedNoise_moments {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {w0 : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {e : ℕ → Ω → ny → ℝ}
    (hReal : IsSecondOrderRealization 0 1 (fun _ ↦ 1) (fun _ ↦ 1) P_meas w0 w e) :
    let wS : Ω → Fin (T + 1) × nx → ℝ :=
      fun ω ↦ vecOf (Fin.cases (w0 ω) (fun j : Fin T ↦ w j.1 ω))
    let eS : Ω → Fin T × ny → ℝ := fun ω ↦ vecOf (fun j : Fin T ↦ e j.1 ω)
    (∀ p, MemLp (fun ω ↦ wS ω p) 2 P_meas) ∧ (∀ q, MemLp (fun ω ↦ eS ω q) 2 P_meas) ∧
      vecMean P_meas wS = 0 ∧ vecMean P_meas eS = 0 ∧
      vecCov P_meas wS = 1 ∧ vecCov P_meas eS = 1 ∧ IsVecUncorrelated P_meas wS eS := by
  rcases hReal with ⟨hw0, hw, he, hw0_m, hw_m, he_m, hw0_c, hw_c, he_c, hw0w, hw0e, hwe, hww, hee⟩
  refine ⟨fun ⟨k, a⟩ ↦ k.cases (hw0 a) (fun j ↦ hw j.1 a), fun ⟨j, b⟩ ↦ he j.1 b,
    funext fun ⟨k, a⟩ ↦ k.cases (congr_fun hw0_m a) (fun j ↦ congr_fun (hw_m j.1) a),
    funext fun ⟨j, b⟩ ↦ congr_fun (he_m j.1) b,
    Matrix.ext fun ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ ↦ ?_, Matrix.ext fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ ↦ ?_,
    fun ⟨k, a⟩ ⟨j, b⟩ ↦ k.cases (hw0e j.1 a b) (fun j' ↦ hwe j'.1 j.1 a b)⟩
  · simp only [vecCov_apply, vecOf_apply, Matrix.one_apply, Prod.mk.injEq]
    cases k₁ using Fin.cases with
    | zero =>
      cases k₂ using Fin.cases with
      | zero => have h := congr_fun (congr_fun hw0_c a₁) a₂; simpa [Matrix.one_apply] using h
      | succ j₂ =>
        have h := hw0w j₂.1 a₁ a₂
        have hne : (0 : Fin (T + 1)) ≠ j₂.succ := (Fin.succ_ne_zero j₂).symm
        simp [h, hne]
    | succ j₁ =>
      cases k₂ using Fin.cases with
      | zero =>
        have h := (hw0w j₁.1).symm a₁ a₂
        have hne : j₁.succ ≠ (0 : Fin (T + 1)) := Fin.succ_ne_zero j₁
        simp [h, hne]
      | succ j₂ =>
        by_cases hj : j₁ = j₂
        · subst hj
          have h := congr_fun (congr_fun (hw_c j₁.1) a₁) a₂; simpa [Matrix.one_apply] using h
        · have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
          have h := hww j₁.1 j₂.1 hne a₁ a₂; simp only [Fin.cases_succ]; rw [h]; simp [hj]
  · simp only [vecCov_apply, vecOf_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j₁ = j₂
    · subst hj; have h := congr_fun (congr_fun (he_c j₁.1) b₁) b₂; simpa [Matrix.one_apply] using h
    · have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
      have h := hee j₁.1 j₂.1 hne b₁ b₂; rw [h]; simp [hj]

omit [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma gram_blkDiagOp_blkGet {m p : ℕ} {α β : Type*} [Fintype β]
    (X : Matrix (Fin m × α) (Fin p × β) ℝ) (D : Fin p → Matrix β β ℝ) (k : Fin m) :
    ∑ j : Fin p, blkGet X k j * D j * (D j)ᵀ * (blkGet X k j)ᵀ =
      blkGet (X * blkDiagOp D * (X * blkDiagOp D)ᵀ) k k := by
  classical
  rw [blkGet_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : blkGet (X * blkDiagOp D) k j = blkGet X k j * D j := by
    rw [blkGet_mul, Finset.sum_eq_single j]
    · rw [blkGet_blkDiagOp_self]
    · intro r _ hr
      rw [blkGet_blkDiagOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [blkGet_transpose, hj, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype nu] in
private lemma block_quad_expectation {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    [IsProbabilityMeasure P_meas]
    {m : ℕ} {α : Type*} [Fintype α] (sys : LTVSystemData T nx nu ny)
    (M : Matrix (Fin m × α) (Fin (T + 1) × nx) ℝ) (N : Matrix (Fin m × α) (Fin T × ny) ℝ)
    (W : Matrix α α ℝ) (k : Fin m)
    {w0 : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {e : ℕ → Ω → ny → ℝ}
    (hReal : IsSecondOrderRealization 0 1 (fun _ ↦ 1) (fun _ ↦ 1) P_meas w0 w e) :
    let wS : Ω → Fin (T + 1) × nx → ℝ :=
      fun ω ↦ vecOf (Fin.cases (w0 ω) (fun j : Fin T ↦ w j.1 ω))
    let eS : Ω → Fin T × ny → ℝ := fun ω ↦ vecOf (fun j : Fin T ↦ e j.1 ω)
    let Z : Ω → α → ℝ := fun ω ↦
      vecGet (M *ᵥ (procNoiseScaleOp sys *ᵥ wS ω) + N *ᵥ (measNoiseScaleOp sys *ᵥ eS ω)) k
    (∀ a, MemLp (fun ω ↦ Z ω a) 2 P_meas) ∧
      ∫ ω, Z ω ⬝ᵥ (W *ᵥ Z ω) ∂P_meas =
        (W * ((∑ j : Fin (T + 1), blkGet M k j * blkGet (procNoiseScaleOp sys) j j *
            (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet M k j)ᵀ) +
          ∑ j : Fin T, blkGet N k j * sys.F j * (sys.F j)ᵀ * (blkGet N k j)ᵀ)).trace := by
  intro wS eS Z
  obtain ⟨hw_lp, he_lp, hw_m, he_m, hw_c, he_c, hwe⟩ := stackedNoise_moments (T := T) hReal
  let Mk : Matrix α (Fin (T + 1) × nx) ℝ := fun a p ↦ (M * procNoiseScaleOp sys) (k, a) p
  let Nk : Matrix α (Fin T × ny) ℝ := fun a q ↦ (N * measNoiseScaleOp sys) (k, a) q
  have hZ_eq : ∀ ω, Z ω = Mk *ᵥ wS ω + Nk *ᵥ eS ω := fun ω ↦ by
    ext a; simp only [Z, Mk, Nk, vecGet_add, vecGet_apply, Pi.add_apply, mulVec_mulVec]; rfl
  have hZ_lp : ∀ a, MemLp (fun ω ↦ Z ω a) 2 P_meas := fun a ↦ by
    have hadd : (fun ω ↦ Z ω a) = (fun ω ↦ (Mk *ᵥ wS ω) a) + (fun ω ↦ (Nk *ᵥ eS ω) a) :=
      funext fun ω ↦ congr_fun (hZ_eq ω) a
    rw [hadd]; exact (memLp_mulVec Mk hw_lp a).add (memLp_mulVec Nk he_lp a)
  refine ⟨hZ_lp, ?_⟩
  have hMk_int : ∀ a, Integrable (fun ω ↦ (Mk *ᵥ wS ω) a) P_meas :=
    fun a ↦ (memLp_mulVec Mk hw_lp a).integrable one_le_two
  have hNk_int : ∀ a, Integrable (fun ω ↦ (Nk *ᵥ eS ω) a) P_meas :=
    fun a ↦ (memLp_mulVec Nk he_lp a).integrable one_le_two
  have hmean : vecMean P_meas Z = 0 := by
    rw [show Z = fun ω ↦ Mk *ᵥ wS ω + Nk *ᵥ eS ω from funext hZ_eq,
      vecMean_add hMk_int hNk_int,
      vecMean_mulVec Mk (fun p ↦ (hw_lp p).integrable one_le_two),
      vecMean_mulVec Nk (fun q ↦ (he_lp q).integrable one_le_two),
      hw_m, he_m, mulVec_zero, mulVec_zero, add_zero]
  have hcov : vecCov P_meas Z =
      blkGet (M * procNoiseScaleOp sys * (M * procNoiseScaleOp sys)ᵀ +
        N * measNoiseScaleOp sys * (N * measNoiseScaleOp sys)ᵀ) k k := by
    rw [show Z = fun ω ↦ Mk *ᵥ wS ω + Nk *ᵥ eS ω from funext hZ_eq,
      vecCov_add_of_isVecUncorrelated (memLp_mulVec Mk hw_lp) (memLp_mulVec Nk he_lp)
        (isVecUncorrelated_mulVec_right (memLp_mulVec Mk hw_lp) he_lp
          (isVecUncorrelated_mulVec_left hw_lp he_lp hwe Mk) Nk),
      vecCov_mulVec Mk hw_lp, vecCov_mulVec Nk he_lp, hw_c, he_c]
    simp only [Matrix.mul_one]; ext a b; rfl
  have hint := integral_sub_vecMean_dotProduct_mulVec W hZ_lp
  simp only [hmean, sub_zero] at hint
  have hP_eq : ∀ j : Fin (T + 1),
      blkGet (procNoiseScaleOp sys) j j = Fin.cases sys.Ξ (fun i ↦ sys.E i) j :=
    fun j ↦ blkGet_blkDiagOp_self _ j
  simp_rw [hP_eq]
  rw [hint, hcov, blkGet_add, gram_blkDiagOp_blkGet M _, gram_blkDiagOp_blkGet N sys.F]
  rfl

omit [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) P_meas) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P_meas := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq]; exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

omit [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) P_meas) :
    (∫ ω, ∑ i ∈ s, g i ω ∂P_meas) = ∑ i ∈ s, ∫ ω, g i ω ∂P_meas := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq, integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

omit [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma integrable_dotProduct_mulVec {Ω α : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    [Fintype α] (Z : Ω → α → ℝ) (W : Matrix α α ℝ)
    (hZ : ∀ a, MemLp (fun ω ↦ Z ω a) 2 P_meas) :
    Integrable (fun ω ↦ Z ω ⬝ᵥ (W *ᵥ Z ω)) P_meas := by
  classical
  simp only [dotProduct]
  refine integrable_finset_sum_fun Finset.univ (fun a ω ↦ Z ω a * (W *ᵥ Z ω) a) fun a _ ↦ ?_
  exact (hZ a).integrable_mul (memLp_mulVec W hZ a)

/-- Equivalence between the expected stochastic LQG objective (`eq:lqg_expected_cost`,
L1110–1119) under any zero-mean unit-covariance second-order realization and `lqgObjectiveCost`. -/
theorem stochasticLQGCost_eq_lqgObjectiveCost {Ω : Type*} [MeasurableSpace Ω]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas]
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Φ : SLSResponse T nx nu ny)
    (w0 : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (e : ℕ → Ω → ny → ℝ)
    (hReal : IsSecondOrderRealization 0 1 (fun _ ↦ 1) (fun _ ↦ 1) P_meas w0 w e) :
    stochasticLQGCost P_meas sys Q P R Φ w0 w e = lqgObjectiveCost sys Q P R Φ := by
  have hx := fun k ↦ block_quad_expectation sys Φ.Φxw Φ.Φxe Q k hReal
  have hu := fun k ↦ block_quad_expectation sys Φ.Φuw Φ.Φue R k hReal
  have hT := block_quad_expectation sys Φ.Φxw Φ.Φxe P (Fin.last T) hReal
  let wS (ω : Ω) := vecOf (Fin.cases (w0 ω) (fun j : Fin T ↦ w j.1 ω))
  let eS (ω : Ω) := vecOf (fun j : Fin T ↦ e j.1 ω)
  let Zx (k : Fin (T + 1)) (ω : Ω) :=
    vecGet (Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ wS ω) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ eS ω)) k
  let Zu (k : Fin T) (ω : Ω) :=
    vecGet (Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ wS ω) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ eS ω)) k
  let fx (k : Fin T) (ω : Ω) := Zx k.castSucc ω ⬝ᵥ (Q *ᵥ Zx k.castSucc ω)
  let fu (k : Fin T) (ω : Ω) := Zu k ω ⬝ᵥ (R *ᵥ Zu k ω)
  let fT (ω : Ω) := Zx (Fin.last T) ω ⬝ᵥ (P *ᵥ Zx (Fin.last T) ω)
  have hint_x (k : Fin T) : Integrable (fx k) P_meas := by
    dsimp only [fx]; exact integrable_dotProduct_mulVec (Zx k.castSucc) Q (hx k.castSucc).1
  have hint_u (k : Fin T) : Integrable (fu k) P_meas := by
    dsimp only [fu]; exact integrable_dotProduct_mulVec (Zu k) R (hu k).1
  have hint_T : Integrable fT P_meas := by
    dsimp only [fT]; exact integrable_dotProduct_mulVec (Zx (Fin.last T)) P hT.1
  have hobj : stochasticLQGCost P_meas sys Q P R Φ w0 w e =
      ∫ ω, (∑ k : Fin T, (fx k ω + fu k ω)) + fT ω ∂P_meas := rfl
  have hsum_int : Integrable (fun ω ↦ ∑ k : Fin T, (fx k ω + fu k ω)) P_meas :=
    integrable_finset_sum_fun Finset.univ _ fun k _ ↦ (hint_x k).add (hint_u k)
  rw [hobj, integral_add hsum_int hint_T,
    integral_finset_sum_fun Finset.univ (fun k ω ↦ fx k ω + fu k ω)
      (fun k _ ↦ (hint_x k).add (hint_u k)),
    hT.2, lqgObjectiveCost_eq_expanded]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (hint_x k) (hint_u k), (hx k.castSucc).2, (hu k).2]

end StochasticLQGRealization

section OptimalityNonVacuityWitness

private noncomputable def sc2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := c • 1

private lemma sc2_mul (a b : ℝ) : sc2 a * sc2 b = sc2 (a * b) := by
  dsimp only [sc2]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]

private lemma sc2_add (a b : ℝ) : sc2 a + sc2 b = sc2 (a + b) := (add_smul a b _).symm
private lemma sc2_neg (a : ℝ) : -sc2 a = sc2 (-a) := (neg_smul a _).symm
private lemma sc2_transpose (a : ℝ) : (sc2 a)ᵀ = sc2 a := by
  dsimp only [sc2]; rw [Matrix.transpose_smul, Matrix.transpose_one]
private lemma sc2_inv {a : ℝ} (ha : a ≠ 0) : (sc2 a)⁻¹ = sc2 a⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [sc2_mul, mul_inv_cancel₀ ha]; simp [sc2]
private lemma sc2_trace (a : ℝ) : (sc2 a).trace = 2 * a := by
  simp [sc2, Matrix.trace]

private noncomputable def unitSys2 : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2) where
  A := fun _ ↦ sc2 1
  B := fun _ ↦ sc2 1
  C := fun _ ↦ sc2 1
  Ξ := sc2 1
  E := fun _ ↦ sc2 1
  F := fun _ ↦ sc2 1

/-- Non-vacuity strict optimality witness on `T = 2`, `nx = nu = ny = Fin 2`: there exist a
well-posed LTV system `sys`, positive-definite cost matrices `(Q, P, R)`, and a causal
SLP-feasible suboptimal controller `Φ_subopt` (zero feedback gain `K = 0`) such that
`doubleRiccatiSLSResponse sys Q P R` achieves strictly smaller LQG cost (`23 / 2 < 12`). -/
theorem exists_doubleRiccati_strictly_optimal_fin_two :
    ∃ (sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2)) (Q P R : Matrix (Fin 2) (Fin 2) ℝ)
      (Φ_subopt : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2)),
      Q.PosDef ∧ P.PosDef ∧ R.PosDef ∧ (∀ j : Fin 2, (sys.F j * (sys.F j)ᵀ).PosDef) ∧
      IsCausalSLSResponse Φ_subopt ∧ SatisfiesSLPConstraints sys Φ_subopt ∧
      lqgObjectiveCost sys Q P R (doubleRiccatiSLSResponse sys Q P R) <
        lqgObjectiveCost sys Q P R Φ_subopt := by
  have h1_pos : (sc2 1).PosDef := by simpa [sc2] using Matrix.PosDef.one
  have hF : ∀ j : Fin 2, (unitSys2.F j * (unitSys2.F j)ᵀ).PosDef := fun _ ↦ by
    dsimp only [unitSys2]; rw [sc2_transpose, sc2_mul, mul_one]; exact h1_pos
  have hPi0 : kalmanPredCov unitSys2 0 = sc2 1 := by
    rw [kalmanPredCov_zero]; dsimp only [unitSys2]; rw [sc2_transpose, sc2_mul, mul_one]
  have hL0 : kalmanPredGainL unitSys2 0 = sc2 (-1 / 2) := by
    rw [kalmanPredGainL_def, show (0 : Fin 2).castSucc = 0 from rfl, hPi0]; dsimp only [unitSys2]
    simp only [sc2_transpose, sc2_mul, sc2_add]
    rw [sc2_inv (by norm_num : (1 * 1 + 1 * 1 * 1 : ℝ) ≠ 0), sc2_neg, sc2_mul]; congr 1; norm_num
  have hPi1 : kalmanPredCov unitSys2 1 = sc2 (3 / 2) := by
    change kalmanPredCov unitSys2 (0 : Fin 2).succ = sc2 (3 / 2)
    rw [kalmanPredCov_succ_eq_paper, show (0 : Fin 2).castSucc = 0 from rfl, hPi0, hL0]
    dsimp only [unitSys2]; simp only [sc2_transpose, sc2_mul, sc2_add]; congr 1; norm_num
  have hL1 : kalmanPredGainL unitSys2 1 = sc2 (-3 / 5) := by
    rw [kalmanPredGainL_def, show (1 : Fin 2).castSucc = 1 from rfl, hPi1]; dsimp only [unitSys2]
    simp only [sc2_transpose, sc2_mul, sc2_add]
    rw [sc2_inv (by norm_num : (1 * 1 + 1 * (3 / 2) * 1 : ℝ) ≠ 0), sc2_neg, sc2_mul]
    congr 1; norm_num
  have hPi2 : kalmanPredCov unitSys2 (Fin.last 2) = sc2 (8 / 5) := by
    change kalmanPredCov unitSys2 (1 : Fin 2).succ = sc2 (8 / 5)
    rw [kalmanPredCov_succ_eq_paper, show (1 : Fin 2).castSucc = 1 from rfl, hPi1, hL1]
    dsimp only [unitSys2]; simp only [sc2_transpose, sc2_mul, sc2_add]; congr 1; norm_num
  have hS2 : lqrBackRiccatiS unitSys2 (sc2 1) (sc2 1) (sc2 1) (Fin.last 2) = sc2 1 :=
    lqrBackRiccatiS_last _ _ _ _
  have hK1 : lqrBackGainK unitSys2 (sc2 1) (sc2 1) (sc2 1) 1 = sc2 (-1 / 2) := by
    rw [lqrBackGainK_eq_paper, show (1 : Fin 2).succ = Fin.last 2 from rfl, hS2]
    dsimp only [unitSys2]; simp only [sc2_transpose, sc2_mul, sc2_add]
    rw [sc2_inv (by norm_num : (1 + 1 * 1 * 1 : ℝ) ≠ 0), sc2_neg, sc2_mul]; congr 1; norm_num
  have hS1 : lqrBackRiccatiS unitSys2 (sc2 1) (sc2 1) (sc2 1) 1 = sc2 (3 / 2) := by
    change lqrBackRiccatiS unitSys2 (sc2 1) (sc2 1) (sc2 1) (1 : Fin 2).castSucc = sc2 (3 / 2)
    rw [lqrBackRiccatiS_castSucc_eq_paper, show (1 : Fin 2).succ = Fin.last 2 from rfl, hS2, hK1]
    dsimp only [unitSys2]; simp only [sc2_transpose, sc2_mul, sc2_add]; congr 1; norm_num
  have hopt : lqgObjectiveCost unitSys2 (sc2 1) (sc2 1) (sc2 1)
      (doubleRiccatiSLSResponse unitSys2 (sc2 1) (sc2 1) (sc2 1)) = 23 / 2 := by
    rw [lqgObjectiveCost_doubleRiccatiSLSResponse unitSys2 h1_pos.posSemidef h1_pos.posSemidef
      h1_pos hF, obsErrorCost_def, Fin.sum_univ_two, Fin.sum_univ_two,
      show (1 : Fin 2).succ = Fin.last 2 from rfl, show (0 : Fin 2).succ = 1 from rfl,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      hPi0, hPi1, hPi2, hS1, hS2, hL0, hL1]
    dsimp only [unitSys2]; simp only [sc2_transpose, sc2_mul, sc2_add, sc2_trace]; norm_num
  let Φ0 : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2) := slpResponseOfGain unitSys2 0
  have hMinv : ∀ k j : Fin 3, blkGet (stateTransitionOp unitSys2)⁻¹ k j =
      if j.1 ≤ k.1 then sc2 1 else 0 := by
    have hmul : stateTransitionOp unitSys2 *
        blkOf (fun k j : Fin 3 ↦ if j.1 ≤ k.1 then sc2 1 else 0) = 1 := by
      refine blkMatrix_ext fun k j ↦ ?_; rw [blkGet_mul, blkGet_one, Fin.sum_univ_three]
      fin_cases k <;> fin_cases j <;>
        simp [blkGet_stateTransitionOp, blkGet_blkOf, unitSys2, sc2, sub_self]
    have hinv := (Matrix.inv_eq_right_inv hmul).symm
    intro k j; rw [← hinv, blkGet_blkOf]
  have hsub : lqgObjectiveCost unitSys2 (sc2 1) (sc2 1) (sc2 1) Φ0 = 12 := by
    rw [lqgObjectiveCost_eq_expanded]
    have hxw : ∀ k j : Fin 3, blkGet Φ0.Φxw k j = if j.1 ≤ k.1 then sc2 1 else 0 := fun k j ↦ by
      dsimp only [Φ0]; rw [slpResponseOfGain_Φxw]; simp [hMinv]
    have hxe : ∀ k : Fin 3, ∀ j : Fin 2, blkGet Φ0.Φxe k j = 0 := fun k j ↦ by
      dsimp only [Φ0]; rw [slpResponseOfGain_Φxe]; simp
    have huw : ∀ k : Fin 2, ∀ j : Fin 3, blkGet Φ0.Φuw k j = 0 := fun k j ↦ by
      dsimp only [Φ0]; rw [slpResponseOfGain_Φuw]; simp
    have hue : ∀ k j : Fin 2, blkGet Φ0.Φue k j = 0 := fun k j ↦ by
      dsimp only [Φ0]; rw [slpResponseOfGain_Φue]; simp
    have hE : ∀ r : Fin 3, blkGet (procNoiseScaleOp unitSys2) r r = sc2 1 := by
      intro r; fin_cases r
      · exact blkGet_procNoiseScaleOp_zero unitSys2
      · exact blkGet_procNoiseScaleOp_succ unitSys2 0
      · exact blkGet_procNoiseScaleOp_succ unitSys2 1
    simp only [hxw, hxe, huw, hue, hE]
    dsimp only [unitSys2]
    simp [Fin.sum_univ_succ, sc2_transpose, sc2_mul, sc2_add, sc2_trace]
    norm_num
  refine ⟨unitSys2, sc2 1, sc2 1, sc2 1, Φ0, h1_pos, h1_pos, h1_pos, hF,
    isCausalSLSResponse_slpResponseOfGain unitSys2 isStrictBlockLowerTri_zero,
    satisfiesSLPConstraints_slpResponseOfGain unitSys2 isBlockLowerTri_zero, ?_⟩
  rw [hopt, hsub]; norm_num

end OptimalityNonVacuityWitness

end

end Papers.arxiv_2604_24894
