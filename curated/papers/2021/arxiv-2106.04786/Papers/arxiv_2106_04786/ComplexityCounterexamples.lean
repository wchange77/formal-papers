module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.EvaluationComplexity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample for Unguarded Variable-Metric Convex Complexity Bounds

Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions of
O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), Section 5.2, proved under standard Lean axioms:

- `counterexample_th_ccconv`: on $C = \mathbb{R}$ and convex smooth objective
  $f(x) = \frac{1}{2} L x^2$ ($L = 10^{-5}$, $\Omega^* = \{0\}$), with admissible parameters
  ($\mu = 10^4$, $\zeta_{\min} = 1 / 2$), strict forcing parameter $\zeta_k \equiv 3 / 4 \in
  (\zeta_{\min}, 1)$, monotone Armijo line search ($\nu_k \equiv 0$), and exact
  $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ projections, switching the scaling matrix once from
  $D_0 = 10^{-4} I_1 \in \mathcal{D}_\mu$ to $D_k = 10^4 I_1 \in \mathcal{D}_\mu$ ($k \ge 1$)
  causes both unguarded convex complexity bounds (without controlling metric growth from $D_k$ to
  $D_{k+1}$) to fail:
  - $\min_{0 \le k < 30} (f(x^k) - f^*) > 4 \times 10^{-6}$, exceeding the unguarded
    $\mathcal{O}(1 / N)$ bound ($< 4 \times 10^{-6}$ at $N = 30$), and
  - every iterate achieving $f(x^k) - f^* \le 4 \times 10^{-6}$ requires strictly more objective
    evaluations than the unguarded $\mathcal{O}(1 / \varepsilon)$ formula ($< 18$ vs. $\ge 32$).

## Main declarations

- `Papers.arxiv_2106_04786.counterexample_th_ccconv`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 5.2
  (`SubSec:IterCompArm`, lines 793–848):
  - Theorem 21 (`SGPMNonMon4Junho2021.tex:793–810`) and Theorem 24 (lines 841–848):
    `counterexample_th_ccconv`.

## Formalization Notes

- Section 5.2 (Theorem 21 at `SGPMNonMon4Junho2021.tex:793` and Theorem 24 at line 841):
  telescoping the quadratic distance terms across iterations requires controlling the change from
  $D_k$ to $D_{k+1}$; repaired under Combettes–Vũ summable metric growth and Loewner-antitone
  metrics in `IterationComplexity.lean` and `EvaluationComplexity.lean`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

private noncomputable def errVec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x]

private noncomputable def cex4L : ℝ := 1 / 100000

private noncomputable def cex4Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (cex4L / 2) * x 0 ^ 2

private noncomputable def cex4Params : InexProjSGPParameters :=
  { sigma := 1 / 2, zetaMin := 1 / 2, deltaMin := 1 / 2, omegaLo := 1 / 2, omegaHi := 3 / 4,
    alphaMin := 1, alphaMax := 1, mu := 10000 }

private noncomputable def cex4DSeq (k : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if k = 0 then (1 / 10000 : ℝ) • 1 else (10000 : ℝ) • 1

private noncomputable def cex4Rate : ℝ := 1 - 1 / 1000000000

private noncomputable def cex4XVal : ℕ → ℝ
  | 0 => 1
  | k + 1 => (9 / 10 : ℝ) * cex4Rate ^ k

private noncomputable def cex4Traj : InexProjSGPTrajectory 1 :=
  { x := fun k ↦ errVec1 (cex4XVal k), w := fun k ↦ errVec1 (cex4XVal (k + 1)),
    alpha := fun _ ↦ 1, zeta := fun _ ↦ 3 / 4, D := cex4DSeq, tau := fun _ ↦ 1,
    delta := fun _ ↦ 1, nu := fun _ ↦ 0, backtrackCount := fun _ ↦ 0, tauPrev := fun _ ↦ 1 }

private lemma cex4Obj_props :
    Differentiable ℝ cex4Obj ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), gradient cex4Obj x = errVec1 (cex4L * x 0)) ∧
      Continuous (gradient cex4Obj) ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
          ‖gradient cex4Obj x - gradient cex4Obj y‖ ≤ cex4L * ‖x - y‖) ∧
      ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) cex4Obj ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ solutionSet cex4Obj Set.univ := by
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hf_diff : Differentiable ℝ cex4Obj := fun x ↦
    ((pr.differentiable.pow 2).const_mul (cex4L / 2)) x
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient cex4Obj x = errVec1 (cex4L * x 0) :=
    fun x ↦ by
      have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (errVec1 1) x := by
        have hL : pr = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (errVec1 1) := by
          ext v; simp [pr, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, errVec1]
        rw [hasGradientAt_iff_hasFDerivAt, ← hL]
        exact pr.hasFDerivAt
      have hsq : HasGradientAt cex4Obj ((cex4L * x 0) • errVec1 1) x := by
        change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (cex4L / 2) * y 0 ^ 2) _ x
        have hpow := (hg1.hasFDerivAt.pow 2).const_mul (cex4L / 2)
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hpow using 1
        ext v; simp; ring
      have heq : ((cex4L * x 0) • errVec1 1) = errVec1 (cex4L * x 0) := by
        ext i; fin_cases i; simp [errVec1, smul_eq_mul]
      rw [heq] at hsq
      exact hsq.gradient
  have hf_grad_cont : Continuous (gradient cex4Obj) := by
    have heq : gradient cex4Obj =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (cex4L * pr x) • errVec1 1 := by
      ext x i; fin_cases i; rw [hf_grad x]; simp [pr, errVec1, smul_eq_mul]
    rw [heq]
    exact (continuous_const.mul pr.continuous).smul continuous_const
  have hf_lip : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ‖gradient cex4Obj x - gradient cex4Obj y‖ ≤ cex4L * ‖x - y‖ := by
    intro x _ y _
    rw [hf_grad x, hf_grad y, ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (by norm_num [cex4L]) (norm_nonneg _)), mul_pow]
    refine Real.sqrt_le_sqrt ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, errVec1,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (cex4L * (x 0 - y 0))]
  have hf_conv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) cex4Obj := by
    rw [convexOn_iff_forall_le_sub_inner_gradient convex_univ fun z _ ↦ hf_diff z]
    intro x _ y _
    rw [hf_grad x]
    have hinner : ⟪errVec1 (cex4L * x 0), y - x⟫_ℝ = cex4L * x 0 * (y 0 - x 0) := by
      simp [PiLp.inner_apply, errVec1]; ring
    rw [hinner]
    dsimp only [cex4Obj]
    nlinarith [sq_nonneg (y 0 - x 0), (by norm_num [cex4L] : 0 ≤ cex4L)]
  have hxStar_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ solutionSet cex4Obj Set.univ :=
    mem_solutionSet_iff.mpr ⟨Set.mem_univ _, isMinOn_iff.mpr fun y _ ↦ by
      simp only [cex4Obj, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (by norm_num [cex4L]) (sq_nonneg _)⟩
  exact ⟨hf_diff, hf_grad, hf_grad_cont, hf_lip, hf_conv, hxStar_mem⟩

private lemma cex4Traj_isAlgRun_and_projR
    (hf_grad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient cex4Obj x = errVec1 (cex4L * x 0)) :
    (∀ k, cex4DSeq k ∈ scaledMatrixSet 1 10000) ∧
      cex4Traj.IsAlgRun cex4Obj Set.univ cex4Params ∧
      (∀ k, cex4Params.zetaMin < cex4Traj.zeta k ∧ cex4Traj.zeta k < 1) ∧
      (∀ k, cex4Traj.w k ∈ inexactProjR Set.univ (cex4Traj.D k) ((1 - cex4Traj.zeta k) / 2)
        (cex4Traj.x k)
        (cex4Traj.x k - cex4Traj.alpha k •
          (cex4Traj.D k)⁻¹.toEuclideanLin (gradient cex4Obj (cex4Traj.x k)))) := by
  have hp : cex4Params.IsAdmissible := by
    rw [InexProjSGPParameters.isAdmissible_iff]; norm_num [cex4Params]
  have hD_mem : ∀ k, cex4DSeq k ∈ scaledMatrixSet 1 10000 := fun k ↦ by
    rw [mem_scaledMatrixSet_iff]; dsimp only [cex4DSeq]
    split_ifs
    · refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, ← sub_smul] <;>
        exact Matrix.PosSemidef.one.smul (by norm_num)
    · refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, ← sub_smul] <;>
        exact Matrix.PosSemidef.one.smul (by norm_num)
  have hD_inv0 : (cex4DSeq 0)⁻¹ = (10000 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [cex4DSeq]; simp only [↓reduceIte]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hD_inv_succ : ∀ k,
      (cex4DSeq (k + 1))⁻¹ = (1 / 10000 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    dsimp only [cex4DSeq]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hstep_exact : ∀ k,
      cex4Traj.x k - (cex4DSeq k)⁻¹.toEuclideanLin (gradient cex4Obj (cex4Traj.x k)) =
        cex4Traj.w k := fun k ↦ by
    rw [hf_grad (cex4Traj.x k)]; ext i; fin_cases i
    cases k with
    | zero =>
      rw [hD_inv0]
      simp only [Fin.zero_eta, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, cex4Traj, errVec1,
        Matrix.cons_val_zero, cex4XVal, cex4L, cex4Rate]
      norm_num
    | succ k =>
      rw [hD_inv_succ k]
      simp only [Fin.zero_eta, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, cex4Traj, errVec1,
        Matrix.cons_val_zero, cex4XVal, cex4L, cex4Rate]
      rw [pow_succ']; ring
  have hA1 : ∀ k, cex4Traj.w k ∈ inexactProjR Set.univ (cex4Traj.D k)
      ((1 - cex4Traj.zeta k) / 2) (cex4Traj.x k)
      (cex4Traj.x k -
        cex4Traj.alpha k • (cex4Traj.D k)⁻¹.toEuclideanLin (gradient cex4Obj (cex4Traj.x k))) :=
    fun k ↦ by
      change cex4Traj.w k ∈ inexactProjR Set.univ (cex4DSeq k) ((1 - (3 / 4 : ℝ)) / 2)
        (cex4Traj.x k)
        (cex4Traj.x k - (1 : ℝ) • (cex4DSeq k)⁻¹.toEuclideanLin (gradient cex4Obj (cex4Traj.x k)))
      rw [one_smul, hstep_exact k]
      refine mem_inexactProjR_iff.mpr ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
      rw [sub_self, map_zero, inner_zero_left]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hx0_pos : ∀ k, 0 < cex4XVal k := fun k ↦ by
    cases k with
    | zero => norm_num [cex4XVal]
    | succ k =>
      dsimp only [cex4XVal]
      exact mul_pos (by norm_num) (pow_pos (by norm_num [cex4Rate]) k)
  have hAlgRun : cex4Traj.IsAlgRun cex4Obj Set.univ cex4Params := by
    rw [InexProjSGPTrajectory.isAlgRun_iff]
    refine ⟨hp, Set.mem_univ _, le_rfl, fun k ↦ ?_⟩
    have hx_dec : cex4XVal (k + 1) < cex4XVal k := by
      cases k with
      | zero => norm_num [cex4XVal]
      | succ k =>
        dsimp only [cex4XVal]
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_right_of_lt_one₀ (by norm_num [cex4Rate]) (by norm_num [cex4Rate])
            (Nat.lt_succ_self k))
          (by norm_num)
    have hw_ne : cex4Traj.w k ≠ cex4Traj.x k := fun heq ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
      simp only [cex4Traj, errVec1, Matrix.cons_val_zero] at h0; linarith
    have harm : cex4Obj (cex4Traj.x k + cex4Traj.tau k • (cex4Traj.w k - cex4Traj.x k)) ≤
        cex4Obj (cex4Traj.x k) +
          cex4Params.sigma * cex4Traj.tau k *
            ⟪gradient cex4Obj (cex4Traj.x k), cex4Traj.w k - cex4Traj.x k⟫_ℝ +
          cex4Traj.nu k := by
      have hw_eq : cex4Traj.x k + cex4Traj.tau k • (cex4Traj.w k - cex4Traj.x k) =
          cex4Traj.x (k + 1) := by simp only [cex4Traj, one_smul]; abel
      rw [hw_eq, hf_grad (cex4Traj.x k)]
      have hinner : ⟪errVec1 (cex4L * (cex4Traj.x k) 0), cex4Traj.w k - cex4Traj.x k⟫_ℝ =
          cex4L * cex4XVal k * (cex4XVal (k + 1) - cex4XVal k) := by
        simp [PiLp.inner_apply, cex4Traj, errVec1]; ring
      rw [hinner]
      have hfxk : cex4Obj (cex4Traj.x k) = (cex4L / 2) * cex4XVal k ^ 2 := by
        simp [cex4Obj, cex4Traj, errVec1]
      have hfxk1 : cex4Obj (cex4Traj.x (k + 1)) = (cex4L / 2) * cex4XVal (k + 1) ^ 2 := by
        simp [cex4Obj, cex4Traj, errVec1]
      rw [hfxk, hfxk1]
      dsimp only [cex4Params, cex4Traj]
      have hprod : cex4XVal (k + 1) * (cex4XVal (k + 1) - cex4XVal k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hx0_pos (k + 1)).le (sub_nonpos.mpr hx_dec.le)
      nlinarith [hprod, (by norm_num [cex4L] : 0 ≤ cex4L)]
    rw [InexProjSGPTrajectory.isStep_iff, InexProjSGPTrajectory.isStep1_iff]
    refine ⟨⟨by norm_num [cex4Params, cex4Traj], by norm_num [cex4Params, cex4Traj],
        by norm_num [cex4Params, cex4Traj], by norm_num [cex4Params, cex4Traj], hD_mem k, ?_⟩,
      hw_ne, by norm_num [cex4Traj], by norm_num [cex4Traj], by norm_num [cex4Traj],
      fun _ ↦ rfl, fun hlt ↦ absurd hlt (by simp [cex4Traj]), harm,
      by simp only [cex4Traj, one_smul]; abel, by norm_num [cex4Params, cex4Traj],
      by norm_num [cex4Params, cex4Traj], le_rfl, by dsimp only [cex4Traj]; norm_num⟩
    exact inexactProjR_subset_inexactProjP (by norm_num [cex4Params]) (hD_mem k)
      Set.univ_nonempty isClosed_univ convex_univ (Set.mem_univ _) _
      (by norm_num [cex4Traj]) (by norm_num [cex4Traj]) (by norm_num [cex4Traj]) (hA1 k)
  exact ⟨hD_mem, hAlgRun, fun _ ↦ ⟨by norm_num [cex4Params, cex4Traj], by norm_num [cex4Traj]⟩,
    hA1⟩

private lemma cex4Traj_violates_unguarded_bounds
    (hD_mem : ∀ k, cex4DSeq k ∈ scaledMatrixSet 1 10000)
    (hxStar_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ solutionSet cex4Obj Set.univ) :
    (Matrix.weightedNorm (cex4Traj.D 0) (cex4Traj.x 0 - 0) ^ 2 +
        xiConst cex4Params *
          (cex4Obj (cex4Traj.x 0) - optimalValue cex4Obj Set.univ + ∑' k, cex4Traj.nu k)) /
      (2 * cex4Params.alphaMin * tauMinConst cex4Params cex4L) / 30 <
      Finset.inf' (Finset.range 30) (Finset.nonempty_range_iff.mpr (by norm_num))
        (fun k ↦ cex4Obj (cex4Traj.x k) - optimalValue cex4Obj Set.univ) ∧
    (∀ k : ℕ, cex4Obj (cex4Traj.x k) - optimalValue cex4Obj Set.univ ≤ (4 / 1000000 : ℝ) →
      1 + ((Matrix.weightedNorm (cex4Traj.D 0) (cex4Traj.x 0 - 0) ^ 2 +
          xiConst cex4Params *
            (cex4Obj (cex4Traj.x 0) - optimalValue cex4Obj Set.univ + ∑' j, cex4Traj.nu j)) /
        (2 * cex4Params.alphaMin * tauMinConst cex4Params cex4L) *
          (1 / (4 / 1000000 : ℝ)) + 1) *
        (Real.log (tauMinConst cex4Params cex4L) / Real.log cex4Params.omegaHi + 1) <
        (evalCount cex4Traj k : ℝ)) := by
  have hopt_eq : optimalValue cex4Obj Set.univ = 0 :=
    (optimalValue_eq_of_mem_solutionSet hxStar_mem).trans (by simp [cex4Obj])
  have hwn0 : Matrix.weightedNorm (cex4Traj.D 0) (cex4Traj.x 0 - 0) ^ 2 = 1 / 10000 := by
    have hpsd := (posDef_of_mem_scaledMatrixSet (by norm_num) (hD_mem 0)).posSemidef
    change Matrix.weightedNorm (cex4DSeq 0) (cex4Traj.x 0 - 0) ^ 2 = 1 / 10000
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd]
    simp only [cex4Traj, cex4DSeq, ↓reduceIte, sub_zero, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, errVec1,
      Matrix.cons_val_zero, cex4XVal]
    norm_num
  have hfx0 : cex4Obj (cex4Traj.x 0) = 1 / 200000 := by
    simp [cex4Obj, cex4Traj, errVec1, cex4XVal, cex4L]; norm_num
  have hxi : xiConst cex4Params = 4 := by rw [xiConst_def]; norm_num [cex4Params]
  have htau : tauMinConst cex4Params cex4L = 1 := by
    rw [tauMinConst_def, min_eq_left]; norm_num [cex4Params, cex4L]
  have hnu0 : (∑' k, cex4Traj.nu k) = 0 := by simp [cex4Traj]
  have hlhs_val :
      (Matrix.weightedNorm (cex4Traj.D 0) (cex4Traj.x 0 - 0) ^ 2 +
          xiConst cex4Params *
            (cex4Obj (cex4Traj.x 0) - optimalValue cex4Obj Set.univ + ∑' k, cex4Traj.nu k)) /
        (2 * cex4Params.alphaMin * tauMinConst cex4Params cex4L) / 30 < (4 / 1000000 : ℝ) := by
    rw [hwn0, hfx0, hopt_eq, hnu0, hxi, htau]; norm_num [cex4Params]
  have hge_30 : ∀ k ∈ Finset.range 30,
      (4 / 1000000 : ℝ) < cex4Obj (cex4Traj.x k) - optimalValue cex4Obj Set.univ := by
    intro k hk
    rw [hopt_eq, sub_zero]
    have hk_lt : k < 30 := Finset.mem_range.mp hk
    cases k with
    | zero =>
      simp only [cex4Obj, cex4Traj, errVec1, Matrix.cons_val_zero, cex4XVal, cex4L]; norm_num
    | succ m =>
      have hm_le : m ≤ 28 := by omega
      have hq_ge : (9999 / 10000 : ℝ) ≤ cex4Rate ^ m := by
        have h1 : 1 - (m : ℝ) * (1 / 1000000000 : ℝ) ≤ cex4Rate ^ m := by
          have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 1000000000)) m
          simpa [cex4Rate, sub_eq_add_neg] using h
        have hm_r : (m : ℝ) ≤ 28 := by exact_mod_cast hm_le
        linarith
      have hval_ge : (899 / 1000 : ℝ) ≤ cex4XVal (m + 1) := by dsimp only [cex4XVal]; linarith
      have hsq_ge : (808 / 1000 : ℝ) ≤ cex4XVal (m + 1) ^ 2 := by nlinarith
      simp only [cex4Obj, cex4Traj, errVec1, Matrix.cons_val_zero, cex4L]
      nlinarith
  have hinf_ge : (4 / 1000000 : ℝ) <
      Finset.inf' (Finset.range 30) (Finset.nonempty_range_iff.mpr (by norm_num))
        (fun k ↦ cex4Obj (cex4Traj.x k) - optimalValue cex4Obj Set.univ) :=
    (Finset.lt_inf'_iff _).mpr hge_30
  refine ⟨hlhs_val.trans hinf_ge, fun k hk_le ↦ ?_⟩
  have hk_ge : 30 ≤ k :=
    not_lt.mp fun hlt ↦ not_lt.mpr hk_le (hge_30 k (Finset.mem_range.mpr hlt))
  have heval_ge : (32 : ℝ) ≤ (evalCount cex4Traj k : ℝ) := by
    rw [evalCount_def]
    simp only [cex4Traj, zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hk_r : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    push_cast; linarith
  have hrhs_bound :
      1 + ((Matrix.weightedNorm (cex4Traj.D 0) (cex4Traj.x 0 - 0) ^ 2 +
          xiConst cex4Params *
            (cex4Obj (cex4Traj.x 0) - optimalValue cex4Obj Set.univ + ∑' j, cex4Traj.nu j)) /
        (2 * cex4Params.alphaMin * tauMinConst cex4Params cex4L) *
          (1 / (4 / 1000000 : ℝ)) + 1) *
        (Real.log (tauMinConst cex4Params cex4L) / Real.log cex4Params.omegaHi + 1) < 18 := by
    rw [hwn0, hfx0, hopt_eq, hnu0, hxi, htau, Real.log_one, zero_div, zero_add, mul_one]
    norm_num [cex4Params]
  linarith

/-- On `EuclideanSpace ℝ (Fin 1)` with $C = \mathbb{R}$, convex smooth $L$-gradient-Lipschitz
objective $f(x) = \frac{1}{2} L x^2$ ($L = 10^{-5}$, $0 \in \Omega^*$), admissible parameters
($\mu = 10^4$, $\zeta_{\min} = 1 / 2$), strict forcing parameter $\zeta_k \equiv 3 / 4 \in
(\zeta_{\min}, 1)$, summable non-monotonicity tolerances ($\nu_k \equiv 0$), and
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, an infinite inexact scaled gradient run
with $D_0 = 10^{-4} I_1$ and $D_k = 10^4 I_1$ ($k \ge 1$) strictly exceeds both the unguarded
$\mathcal{O}(1 / N)$ objective suboptimality bound at $N = 30$ and the unguarded
$\mathcal{O}(1 / \varepsilon)$ evaluation-count bound at $\varepsilon = 4 \times 10^{-6}$. -/
theorem counterexample_th_ccconv :
    ∃ (p : InexProjSGPParameters) (traj : InexProjSGPTrajectory 1)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 1)))
      (xStar : EuclideanSpace ℝ (Fin 1)) (L : ℝ),
      C = Set.univ ∧ Convex ℝ C ∧ IsClosed C ∧ C.Nonempty ∧
      ConvexOn ℝ C f ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧ 0 < L ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
      xStar ∈ solutionSet f C ∧ traj.IsAlgRun f C p ∧
      (∀ k, p.zetaMin < traj.zeta k ∧ traj.zeta k < 1) ∧ Summable traj.nu ∧
      (∀ k, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) ∧
      (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
          xiConst p * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k)) /
        (2 * p.alphaMin * tauMinConst p L) / 30 <
        Finset.inf' (Finset.range 30) (Finset.nonempty_range_iff.mpr (by norm_num))
          (fun k ↦ f (traj.x k) - optimalValue f C) ∧
      (∀ k : ℕ, f (traj.x k) - optimalValue f C ≤ (4 / 1000000 : ℝ) →
        1 + ((Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
            xiConst p * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j)) /
          (2 * p.alphaMin * tauMinConst p L) * (1 / (4 / 1000000 : ℝ)) + 1) *
          (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) < (evalCount traj k : ℝ)) := by
  obtain ⟨hf_diff, hf_grad, hf_grad_cont, hf_lip, hf_conv, hxStar_mem⟩ := cex4Obj_props
  obtain ⟨hD_mem, hAlgRun, hzeta_strict, hA1⟩ := cex4Traj_isAlgRun_and_projR hf_grad
  obtain ⟨hviol_iter, hviol_eval⟩ := cex4Traj_violates_unguarded_bounds hD_mem hxStar_mem
  exact ⟨cex4Params, cex4Traj, cex4Obj, Set.univ, 0, cex4L, rfl, convex_univ, isClosed_univ,
    Set.univ_nonempty, hf_conv, hf_diff, hf_grad_cont, by norm_num [cex4L], hf_lip, hxStar_mem,
    hAlgRun, hzeta_strict, summable_zero, hA1, hviol_iter, hviol_eval⟩

end Papers.arxiv_2106_04786
