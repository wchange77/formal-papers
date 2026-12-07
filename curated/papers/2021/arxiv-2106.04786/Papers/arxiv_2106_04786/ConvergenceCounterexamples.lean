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

public import Papers.arxiv_2106_04786.FullConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variable-Metric Asymptotic Convergence Counterexamples

Formalization under standard Lean axioms of two-dimensional counterexamples on genuine carriers
illustrating why inter-iteration metric-growth control on $(D_k)_{k \in \mathbb{N}} \subset
\mathcal{D}_\mu$ is needed for the full asymptotic convergence results in Section 5.1
(`SubSec:CAnalysisAF`) of O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact
scaled gradient projection method"* (`arXiv:2106.04786v1`):

- `counterexample_section5_unbounded_divergent`: on $C = \mathbb{R}^2$ with the convex, smooth,
  $1$-gradient-Lipschitz objective $f(x_0, x_1) = \frac{1}{2} x_1^2$ ($\Omega^* = U =
  \mathbb{R} \times \{0\} \neq \varnothing$), an admissible run `traj.IsAlgRun f C p` satisfying
  $\zeta_{\min} < \zeta_k < 1$, $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections,
  summable $\nu_k = 2 / (k + 2)^2$, and $D_k \in \mathcal{D}_4$ satisfies $\|x^k\| \to +\infty$
  and has no cluster points.
- `counterexample_section5_bounded_nonconvergent`: under the same hypotheses, reversing the
  off-diagonal sign of $D_k \in \mathcal{D}_4$ keeps $x_0^k \in [-1, 2]$ so $(x^k)$ is bounded
  and has cluster points, yet $x_0^k$ oscillates across $[0, 1]$ and $(x^k)$ fails to converge.

## Main declarations

- `Papers.arxiv_2106_04786.counterexample_section5_unbounded_divergent`
- `Papers.arxiv_2106_04786.counterexample_section5_bounded_nonconvergent`

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 5.1
  (`SubSec:CAnalysisAF`, lines 682–716):
  - Corollary 15 (`SGPMNonMon4Junho2021.tex:682`), Theorem 16 (line 697), and Theorem 18
    (line 711): `counterexample_section5_unbounded_divergent`.
  - Corollary 17 (`SGPMNonMon4Junho2021.tex:704`, together with Corollary 15 and Theorem 18):
    `counterexample_section5_bounded_nonconvergent`.

## Formalization Notes

- Section 5.1 (Corollary 15 at `SGPMNonMon4Junho2021.tex:682`, Theorem 16 at line 697, Corollary 17
  at line 704, and Theorem 18 at line 711): Lemma 14 (`SGPMNonMon4Junho2021.tex:638`) bounds
  $\|x^{k+1} - x\|_{D_k}^2$ against $\|x^k - x\|_{D_k}^2$ in the same metric $D_k$, whereas
  variable-metric quasi-Fejér convergence (Definition 1, `SGPMNonMon4Junho2021.tex:130–132`)
  compares $\|x^{k+1} - x\|_{D_{k+1}}^2$ against $\|x^k - x\|_{D_k}^2$. Without inter-iteration
  metric-growth control relating $D_{k+1}$ to $D_k$, trajectories with $D_k \in \mathcal{D}_\mu$
  need not converge; see `Papers/arxiv_2106_04786/FullConvergence.lean` for the repaired
  convergence theorems under Combettes–Vũ summable metric growth and
  `README.md#formalization-notes` for details.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### 1. Shared Two-Dimensional Variable-Metric Construction -/

private noncomputable def vec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

private noncomputable def cexMatrix (s a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a / (3 * a - 1), -s / (3 * a - 1)], ![-s / (3 * a - 1), 3 / (3 * a - 1)]]

private lemma cexMatrix_inv_mul (s a : ℝ) (hs : s = 1 ∨ s = -1) (ha : 5 / 3 ≤ a) :
    (Matrix.of ![![3, s], ![s, a]] : Matrix (Fin 2) (Fin 2) ℝ) * cexMatrix s a = 1 := by
  have hdet : 3 * a - 1 ≠ 0 := by linarith
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, cexMatrix, Matrix.one_apply]
  · calc 3 * (a / (3 * a - 1)) + s * (-s / (3 * a - 1))
        = (3 * a - s * s) / (3 * a - 1) := by ring
      _ = 1 := by rw [hs2, div_self hdet]
  · change 3 * (-s / (3 * a - 1)) + s * (3 / (3 * a - 1)) = 0; ring
  · change s * (a / (3 * a - 1)) + a * (-s / (3 * a - 1)) = 0; ring
  · calc s * (-s / (3 * a - 1)) + a * (3 / (3 * a - 1))
        = (3 * a - s * s) / (3 * a - 1) := by ring
      _ = 1 := by rw [hs2, div_self hdet]

private lemma cexMatrix_mem_scaledMatrixSet (s a : ℝ) (hs : s = 1 ∨ s = -1)
    (ha_lo : 5 / 3 ≤ a) (ha_hi : a ≤ 2) :
    cexMatrix s a ∈ scaledMatrixSet 2 4 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hB_mem : (Matrix.of ![![3, s], ![s, a]] : Matrix (Fin 2) (Fin 2) ℝ) ∈
      scaledMatrixSet 2 4 := by
    rw [mem_scaledMatrixSet_iff]
    refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun v ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      nlinarith [hs2, sq_nonneg (v 0 + s * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun v ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      nlinarith [hs2, sq_nonneg (v 0 - s * v 1), sq_nonneg (v 1)]
  have hinv_eq : cexMatrix s a = (Matrix.of ![![3, s], ![s, a]])⁻¹ :=
    (Matrix.inv_eq_right_inv (cexMatrix_inv_mul s a hs ha_lo)).symm
  rw [hinv_eq]
  exact inv_mem_scaledMatrixSet (by norm_num) hB_mem

private noncomputable def cexObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x 1 ^ 2

private lemma hasGradientAt_cexObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt cexObj (vec2 0 (x 1)) x := by
  have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (vec2 0 1) x := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hL : L = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vec2 0 1) := by
      ext v
      simp [L, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, vec2]
    rw [hasGradientAt_iff_hasFDerivAt, ← hL]
    exact L.hasFDerivAt
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 1 ^ 2)
      (((1 / 2 : ℝ) * (2 * x 1)) • vec2 0 1) x := by
    have hpow := (hg1.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hpow using 1
    ext v
    simp [smul_eq_mul, mul_assoc]
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 1 ^ 2)
    (vec2 0 (x 1)) x
  convert hsq using 1
  ext i
  fin_cases i <;> simp [vec2]

private lemma gradient_cexObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient cexObj x = vec2 0 (x 1) :=
  (hasGradientAt_cexObj x).gradient

private lemma cexObj_regularity :
    Differentiable ℝ cexObj ∧
    Continuous (gradient cexObj) ∧
    (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖gradient cexObj x - gradient cexObj y‖ ≤ 1 * ‖x - y‖) ∧
    ConvexOn ℝ Set.univ cexObj ∧
    (solutionSet cexObj Set.univ).Nonempty := by
  have hf_diff : Differentiable ℝ cexObj := fun x ↦ (hasGradientAt_cexObj x).differentiableAt
  have hf_grad_cont : Continuous (gradient cexObj) := by
    have heq : gradient cexObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (x 1) :=
      funext gradient_cexObj
    rw [heq]
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact h1])
  have hf_lip : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖gradient cexObj x - gradient cexObj y‖ ≤ 1 * ‖x - y‖ := by
    intro x _ y _
    rw [gradient_cexObj x, gradient_cexObj y, one_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, vec2,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_pow two_ne_zero,
      zero_add, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 0 - y 0)]
  have hf_conv : ConvexOn ℝ Set.univ cexObj := by
    rw [convexOn_iff_forall_le_sub_inner_gradient convex_univ fun z _ ↦ hf_diff z]
    intro x _ y _
    rw [gradient_cexObj x]
    have hinner : ⟪vec2 0 (x 1), y - x⟫_ℝ = x 1 * (y 1 - x 1) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, vec2]
      ring
    rw [hinner]
    dsimp only [cexObj]
    nlinarith [sq_nonneg (y 1 - x 1)]
  have hsol : (solutionSet cexObj Set.univ).Nonempty := by
    refine ⟨0, mem_solutionSet_iff.mpr ⟨Set.mem_univ _, isMinOn_iff.mpr fun y _ ↦ ?_⟩⟩
    simp only [cexObj, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  exact ⟨hf_diff, hf_grad_cont, hf_lip, hf_conv, hsol⟩

private noncomputable def cexParams : InexProjSGPParameters :=
  { sigma := 1 / 4, zetaMin := 1 / 2, deltaMin := 0, omegaLo := 1 / 4, omegaHi := 1 / 2,
    alphaMin := 1, alphaMax := 1, mu := 4 }

private noncomputable def cexCoord1 (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((2 : ℝ) / ((k : ℝ) + 2))

private noncomputable def cexTraj (uSeq x₀Seq : ℕ → ℝ) : InexProjSGPTrajectory 2 :=
  { x := fun k ↦ vec2 (x₀Seq k) (cexCoord1 k)
    w := fun k ↦ vec2 (x₀Seq (k + 1)) (cexCoord1 (k + 1))
    alpha := fun _ ↦ 1, zeta := fun _ ↦ 3 / 4
    D := fun k ↦ cexMatrix ((-1 : ℝ) ^ (k + 1) * uSeq k) (2 - 1 / ((k : ℝ) + 3))
    tau := fun _ ↦ 1, delta := fun _ ↦ 0, nu := fun k ↦ (1 / 2 : ℝ) * cexCoord1 k ^ 2
    backtrackCount := fun _ ↦ 0, tauPrev := fun _ ↦ 1 }

private lemma cexTraj_D_mem_and_inexactProjR {uSeq x₀Seq : ℕ → ℝ}
    (hu_or : ∀ k, uSeq k = 1 ∨ uSeq k = -1)
    (hx₀_succ : ∀ k, x₀Seq (k + 1) = x₀Seq k + uSeq k * (2 / ((k : ℝ) + 2))) :
    (∀ k, (cexTraj uSeq x₀Seq).D k ∈ scaledMatrixSet 2 cexParams.mu) ∧
    (∀ k, (cexTraj uSeq x₀Seq).w k ∈
      inexactProjR Set.univ ((cexTraj uSeq x₀Seq).D k) ((1 - (cexTraj uSeq x₀Seq).zeta k) / 2)
        ((cexTraj uSeq x₀Seq).x k)
        ((cexTraj uSeq x₀Seq).x k - (cexTraj uSeq x₀Seq).alpha k •
          ((cexTraj uSeq x₀Seq).D k)⁻¹.toEuclideanLin
            (gradient cexObj ((cexTraj uSeq x₀Seq).x k)))) := by
  let sSeq : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * uSeq k
  let aSeq : ℕ → ℝ := fun k ↦ 2 - 1 / ((k : ℝ) + 3)
  have hs_or : ∀ k, sSeq k = 1 ∨ sSeq k = -1 := fun k ↦ by
    dsimp only [sSeq]
    rcases neg_one_pow_eq_or ℝ (k + 1) with h1 | h1 <;>
      rcases hu_or k with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have ha_bounds : ∀ k, (5 / 3 : ℝ) ≤ aSeq k ∧ aSeq k ≤ 2 := fun k ↦ by
    dsimp only [aSeq]
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk
    have h2 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 3) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hD_mem : ∀ k, (cexTraj uSeq x₀Seq).D k ∈ scaledMatrixSet 2 cexParams.mu := fun k ↦
    cexMatrix_mem_scaledMatrixSet (sSeq k) (aSeq k) (hs_or k) (ha_bounds k).1 (ha_bounds k).2
  refine ⟨hD_mem, fun k ↦ ?_⟩
  have hB_inv : ((cexTraj uSeq x₀Seq).D k)⁻¹ = Matrix.of ![![3, sSeq k], ![sSeq k, aSeq k]] :=
    Matrix.inv_eq_left_inv (cexMatrix_inv_mul (sSeq k) (aSeq k) (hs_or k) (ha_bounds k).1)
  have hstep_exact :
      (cexTraj uSeq x₀Seq).x k -
        ((cexTraj uSeq x₀Seq).D k)⁻¹.toEuclideanLin
          (gradient cexObj ((cexTraj uSeq x₀Seq).x k)) =
        (cexTraj uSeq x₀Seq).w k := by
    rw [gradient_cexObj ((cexTraj uSeq x₀Seq).x k), hB_inv]
    ext i
    have hx₁_succ : cexCoord1 (k + 1) = cexCoord1 k - aSeq k * cexCoord1 k := by
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      dsimp only [cexCoord1, aSeq]
      have h1 : 1 - (2 - 1 / ((k : ℝ) + 3)) = -(((k : ℝ) + 2) / ((k : ℝ) + 3)) := by
        field_simp [hk3]; ring
      calc (-1 : ℝ) ^ (k + 1) * (2 / (((k + 1 : ℕ) : ℝ) + 2))
          = -((-1 : ℝ) ^ k * (2 / ((k : ℝ) + 3))) := by rw [pow_succ]; push_cast; ring
        _ = (-(((k : ℝ) + 2) / ((k : ℝ) + 3))) * ((-1 : ℝ) ^ k * (2 / ((k : ℝ) + 2))) := by
            field_simp [hk2, hk3]
        _ = ((-1 : ℝ) ^ k * (2 / ((k : ℝ) + 2))) -
              (2 - 1 / ((k : ℝ) + 3)) * ((-1 : ℝ) ^ k * (2 / ((k : ℝ) + 2))) := by
            rw [← h1]; ring
    have hsx : -(sSeq k * cexCoord1 k) = uSeq k * (2 / ((k : ℝ) + 2)) := by
      dsimp only [sSeq, cexCoord1]
      have hpow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
        rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
      calc -(((-1 : ℝ) ^ (k + 1) * uSeq k) * ((-1 : ℝ) ^ k * (2 / ((k : ℝ) + 2))))
          = -(((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (uSeq k * (2 / ((k : ℝ) + 2)))) := by ring
        _ = -((-1 : ℝ) * (uSeq k * (2 / ((k : ℝ) + 2)))) := by rw [hpow]
        _ = uSeq k * (2 / ((k : ℝ) + 2)) := by ring
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, cexTraj, vec2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hx₀_succ k, ← hsx]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, cexTraj, vec2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hx₁_succ]; ring
  have halpha : (cexTraj uSeq x₀Seq).alpha k = 1 := rfl
  rw [halpha, one_smul, hstep_exact, mem_inexactProjR_iff]
  refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
  rw [sub_self, map_zero, inner_zero_left]
  exact mul_nonneg (by norm_num [cexTraj]) (sq_nonneg _)

private lemma cexTraj_armijo_and_nu_bounds (uSeq x₀Seq : ℕ → ℝ) (k : ℕ) :
    (cexObj ((cexTraj uSeq x₀Seq).x k +
        (cexTraj uSeq x₀Seq).tau k • ((cexTraj uSeq x₀Seq).w k - (cexTraj uSeq x₀Seq).x k)) ≤
      cexObj ((cexTraj uSeq x₀Seq).x k) +
        cexParams.sigma * (cexTraj uSeq x₀Seq).tau k *
          ⟪gradient cexObj ((cexTraj uSeq x₀Seq).x k),
            (cexTraj uSeq x₀Seq).w k - (cexTraj uSeq x₀Seq).x k⟫_ℝ +
        (cexTraj uSeq x₀Seq).nu k) ∧
    ((cexTraj uSeq x₀Seq).nu (k + 1) ≤
      (1 - (cexTraj uSeq x₀Seq).delta (k + 1)) *
        (cexObj ((cexTraj uSeq x₀Seq).x k) + (cexTraj uSeq x₀Seq).nu k -
          cexObj ((cexTraj uSeq x₀Seq).x (k + 1)))) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hx1_sq : cexCoord1 k ^ 2 = 4 / ((k : ℝ) + 2) ^ 2 := by
    dsimp only [cexCoord1]
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hsq1, one_mul, div_pow]; norm_num
  have hx11_sq : cexCoord1 (k + 1) ^ 2 = 4 / ((k : ℝ) + 3) ^ 2 := by
    dsimp only [cexCoord1]
    have hsq1 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hsq1, one_mul, div_pow]
    push_cast
    rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]; norm_num
  have hprod : cexCoord1 k * cexCoord1 (k + 1) = -(4 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) := by
    dsimp only [cexCoord1]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
    calc (-1 : ℝ) ^ k * (2 / ((k : ℝ) + 2)) *
          ((-1 : ℝ) ^ (k + 1) * (2 / (((k + 1 : ℕ) : ℝ) + 2)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) * (4 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) := by
          push_cast; field_simp [hk2.ne', hk3.ne']; ring
      _ = -(4 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) := by rw [hpow]; ring
  have hsub1 : (4 / ((k : ℝ) + 3) ^ 2 : ℝ) ≤ 4 / ((k : ℝ) + 2) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hk2) (by nlinarith)
  have hle_prod : 4 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ 4 / ((k : ℝ) + 2) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hk2) (by nlinarith)
  have hw_eq : (cexTraj uSeq x₀Seq).x k +
      (cexTraj uSeq x₀Seq).tau k • ((cexTraj uSeq x₀Seq).w k - (cexTraj uSeq x₀Seq).x k) =
      (cexTraj uSeq x₀Seq).x (k + 1) := by
    change (cexTraj uSeq x₀Seq).x k + (1 : ℝ) •
      ((cexTraj uSeq x₀Seq).x (k + 1) - (cexTraj uSeq x₀Seq).x k) =
      (cexTraj uSeq x₀Seq).x (k + 1)
    rw [one_smul]; abel
  have hgrad_inner : ⟪gradient cexObj ((cexTraj uSeq x₀Seq).x k),
      (cexTraj uSeq x₀Seq).w k - (cexTraj uSeq x₀Seq).x k⟫_ℝ =
      cexCoord1 k * (cexCoord1 (k + 1) - cexCoord1 k) := by
    rw [gradient_cexObj]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.sub_apply, cexTraj, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨?_, ?_⟩
  · rw [hw_eq, hgrad_inner]
    simp only [cexObj, cexTraj, cexParams, vec2, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · simp only [cexObj, cexTraj, vec2, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith

private lemma cexTraj_nu_summable (uSeq x₀Seq : ℕ → ℝ) :
    Summable (cexTraj uSeq x₀Seq).nu := by
  have hnn : ∀ k, 0 ≤ (cexTraj uSeq x₀Seq).nu k := fun k ↦ by
    dsimp only [cexTraj]; positivity
  have hcomp : ∀ k : ℕ,
      (cexTraj uSeq x₀Seq).nu k ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := fun k ↦ by
    dsimp only [cexTraj, cexCoord1]
    have he1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, he1, one_mul]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hid : 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp [hk1.ne', hk2.ne']; ring
    have heq : (1 / 2 : ℝ) * (2 / ((k : ℝ) + 2)) ^ 2 = 2 / ((k : ℝ) + 2) ^ 2 := by
      field_simp [hk2.ne']
    rw [hid, heq]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hk1 hk2) (by nlinarith)
  have htel : Summable (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) := by
    have h0 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_tel : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
              1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
          have h1 := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
          push_cast at h1 ⊢
          convert h1 using 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf
          · simp
        simp_rw [hsum_tel]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hlim
        rwa [sub_zero] at hsub
      · intro k
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hk1 (by linarith))
    exact h0.summable.mul_left 2
  exact Summable.of_nonneg_of_le hnn hcomp htel

private lemma cexTraj_isAlgRun_and_props (uSeq x₀Seq : ℕ → ℝ)
    (hu_or : ∀ k, uSeq k = 1 ∨ uSeq k = -1)
    (hx₀_succ : ∀ k, x₀Seq (k + 1) = x₀Seq k + uSeq k * (2 / ((k : ℝ) + 2))) :
    (cexTraj uSeq x₀Seq).IsAlgRun cexObj Set.univ cexParams ∧
    (∀ k, cexParams.zetaMin < (cexTraj uSeq x₀Seq).zeta k ∧ (cexTraj uSeq x₀Seq).zeta k < 1) ∧
    Summable (cexTraj uSeq x₀Seq).nu ∧
    (∀ k, (cexTraj uSeq x₀Seq).w k ∈
      inexactProjR Set.univ ((cexTraj uSeq x₀Seq).D k) ((1 - (cexTraj uSeq x₀Seq).zeta k) / 2)
        ((cexTraj uSeq x₀Seq).x k)
        ((cexTraj uSeq x₀Seq).x k - (cexTraj uSeq x₀Seq).alpha k •
          ((cexTraj uSeq x₀Seq).D k)⁻¹.toEuclideanLin
            (gradient cexObj ((cexTraj uSeq x₀Seq).x k)))) := by
  obtain ⟨hD_mem, hA1⟩ := cexTraj_D_mem_and_inexactProjR hu_or hx₀_succ
  have hp : cexParams.IsAdmissible := by
    rw [InexProjSGPParameters.isAdmissible_iff]
    norm_num [cexParams]
  have hAlgRun : (cexTraj uSeq x₀Seq).IsAlgRun cexObj Set.univ cexParams := by
    rw [InexProjSGPTrajectory.isAlgRun_iff]
    refine ⟨hp, Set.mem_univ _, by dsimp only [cexTraj]; positivity, fun k ↦ ?_⟩
    rw [InexProjSGPTrajectory.isStep_iff, InexProjSGPTrajectory.isStep1_iff]
    obtain ⟨harm, hnu_step⟩ := cexTraj_armijo_and_nu_bounds uSeq x₀Seq k
    have hw_P : (cexTraj uSeq x₀Seq).w k ∈
        inexactProjP Set.univ ((cexTraj uSeq x₀Seq).D k) ((cexTraj uSeq x₀Seq).zeta k)
          ((cexTraj uSeq x₀Seq).x k)
          ((cexTraj uSeq x₀Seq).x k - (cexTraj uSeq x₀Seq).alpha k •
            ((cexTraj uSeq x₀Seq).D k)⁻¹.toEuclideanLin
              (gradient cexObj ((cexTraj uSeq x₀Seq).x k))) :=
      inexactProjR_subset_inexactProjP (by norm_num [cexParams]) (hD_mem k) Set.univ_nonempty
        isClosed_univ convex_univ (Set.mem_univ _) _ (by norm_num [cexTraj])
        (by norm_num [cexTraj]) (by norm_num [cexTraj]) (hA1 k)
    have hw_ne : (cexTraj uSeq x₀Seq).w k ≠ (cexTraj uSeq x₀Seq).x k := by
      intro heq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
      simp only [cexTraj, vec2, Matrix.cons_val_zero] at h0
      rw [hx₀_succ k] at h0
      have hpos : (0 : ℝ) < 2 / ((k : ℝ) + 2) := by positivity
      rcases hu_or k with hu | hu <;> rw [hu] at h0 <;> linarith
    refine ⟨⟨by norm_num [cexParams, cexTraj], by norm_num [cexParams, cexTraj],
        by norm_num [cexParams, cexTraj], by norm_num [cexParams, cexTraj], hD_mem k, hw_P⟩,
      hw_ne, by norm_num [cexTraj], by norm_num [cexTraj], by norm_num [cexTraj],
      fun _ ↦ rfl, fun hlt ↦ absurd hlt (by simp [cexTraj]), harm, ?_,
      by norm_num [cexParams, cexTraj], by norm_num [cexParams, cexTraj],
      by dsimp only [cexTraj]; positivity, hnu_step⟩
    change (cexTraj uSeq x₀Seq).x (k + 1) =
      (cexTraj uSeq x₀Seq).x k +
        (1 : ℝ) • ((cexTraj uSeq x₀Seq).x (k + 1) - (cexTraj uSeq x₀Seq).x k)
    rw [one_smul]; abel
  exact ⟨hAlgRun, fun _ ↦ by norm_num [cexParams, cexTraj], cexTraj_nu_summable uSeq x₀Seq, hA1⟩

/-! ### 2. Harmonic Divergence and Unbounded Non-Convergent Trajectory -/

private lemma harmonic_partial_sum_unbounded (N : ℕ) :
    ∃ K : ℕ, (N : ℝ) ≤ ∑ j ∈ Finset.range K, (2 : ℝ) / ((j : ℝ) + 2) := by
  have hpow : ∀ m : ℕ,
      ((m : ℝ) / 2 : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ j ∈ Finset.range (2 ^ (m + 1)), (1 : ℝ) / ((j : ℝ) + 1) =
          (∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1)) +
            ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.sum_range_add_sum_Ico (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
      have htail : (1 / 2 : ℝ) ≤
          ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((j : ℝ) + 1) := by
        have hlen : (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
          rw [Nat.card_Ico, pow_succ]; omega
        have hlb : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
            (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤ (1 : ℝ) / ((j : ℝ) + 1) := fun j hj ↦ by
          have hj_lt : j + 1 ≤ 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
          have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hj_lt
          exact one_div_le_one_div_of_le (by positivity) hj1
        have hsum := Finset.sum_le_sum hlb
        rw [Finset.sum_const, hlen, nsmul_eq_mul] at hsum
        have hval : ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) = 1 / 2 := by
          push_cast; rw [pow_succ]
          have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hp]
        linarith
      rw [hsplit]; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (N : ℝ) + 2)
  refine ⟨2 ^ m, ?_⟩
  have h1 := hpow m
  have hshift : ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) =
      1 + ∑ j ∈ Finset.range (2 ^ m - 1), (1 : ℝ) / ((j : ℝ) + 2) := by
    have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
    have hdecomp := Finset.sum_range_succ' (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1)) (2 ^ m - 1)
    rw [Nat.sub_add_cancel hpos] at hdecomp
    rw [hdecomp]
    simp only [Nat.cast_zero, zero_add, div_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf
  have hle_sum : ∑ j ∈ Finset.range (2 ^ m - 1), (1 : ℝ) / ((j : ℝ) + 2) ≤
      ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ 1))
      fun _ _ _ ↦ by positivity
  have h2 : ∑ j ∈ Finset.range (2 ^ m), (2 : ℝ) / ((j : ℝ) + 2) =
      2 * ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Exhibits an admissible inexact scaled gradient trajectory on $C = \mathbb{R}^2$ for the
convex, continuously differentiable, $1$-gradient-Lipschitz objective
$f(x_0, x_1) = \frac{1}{2} x_1^2$ with nonempty optimal solution set and nonempty auxiliary
sublevel set, satisfying strict forcing bounds $\zeta_{\min} < \zeta_k < 1$,
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, and summable non-monotonicity
tolerances $\sum_{k=0}^\infty \nu_k < \infty$ under varying $D_k \in \mathcal{D}_4$, whose
iterates diverge in norm ($\|x^k\| \to +\infty$) and possess no cluster points when metric
growth across iterations is not controlled. -/
theorem counterexample_section5_unbounded_divergent :
    ∃ (p : InexProjSGPParameters) (traj : InexProjSGPTrajectory 2)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))),
      C = Set.univ ∧ Convex ℝ C ∧ IsClosed C ∧ C.Nonempty ∧
      ConvexOn ℝ C f ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ 1 * ‖x - y‖) ∧
      (solutionSet f C).Nonempty ∧ (auxiliaryLevelSet f C traj).Nonempty ∧
      traj.IsAlgRun f C p ∧ (∀ k, p.zetaMin < traj.zeta k ∧ traj.zeta k < 1) ∧
      Summable traj.nu ∧
      (∀ k, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) ∧
      Tendsto (fun k ↦ ‖traj.x k‖) atTop atTop ∧
      (∀ xBar, ¬ MapClusterPt xBar atTop traj.x) := by
  let x₀Seq : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (2 : ℝ) / ((j : ℝ) + 2)
  have hx₀_succ : ∀ k, x₀Seq (k + 1) = x₀Seq k + (1 : ℝ) * (2 / ((k : ℝ) + 2)) := fun k ↦ by
    simp [x₀Seq, Finset.sum_range_succ]
  obtain ⟨hAlgRun, hzeta, hnu_sum, hA1⟩ :=
    cexTraj_isAlgRun_and_props (fun _ ↦ 1) x₀Seq (fun _ ↦ Or.inl rfl) hx₀_succ
  obtain ⟨hf_diff, hf_grad_cont, hf_lip, hf_conv, hsol⟩ := cexObj_regularity
  let traj := cexTraj (fun _ ↦ 1) x₀Seq
  have hnorm_top : Tendsto (fun k ↦ ‖traj.x k‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    obtain ⟨K, hK⟩ := harmonic_partial_sum_unbounded N
    refine ⟨K, fun k hk ↦ ?_⟩
    have hmono : x₀Seq K ≤ x₀Seq k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ by positivity
    have hcomp0 : x₀Seq k ≤ ‖traj.x k‖ := by
      have hx0_nn : 0 ≤ x₀Seq k := Finset.sum_nonneg fun _ _ ↦ by positivity
      calc x₀Seq k = ‖traj.x k 0‖ := by
            simp only [traj, cexTraj, vec2, Matrix.cons_val_zero, Real.norm_eq_abs,
              abs_of_nonneg hx0_nn]
        _ ≤ ‖traj.x k‖ := PiLp.norm_apply_le _ 0
    linarith
  have hno_clust : ∀ xBar, ¬ MapClusterPt xBar atTop traj.x := fun xBar hclust ↦ by
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
    have hbd : Tendsto (fun j ↦ ‖traj.x (φ j)‖) atTop (𝓝 ‖xBar‖) :=
      continuous_norm.continuousAt.tendsto.comp hφ_lim
    have htop := hnorm_top.comp hφ_mono.tendsto_atTop
    have hev1 := (tendsto_atTop.mp htop) (‖xBar‖ + 2)
    have hev2 := Metric.tendsto_nhds.mp hbd 1 zero_lt_one
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    dsimp only [Function.comp_apply] at hj1
    rw [Real.dist_eq, abs_sub_lt_iff] at hj2
    linarith
  have hU_ne : (auxiliaryLevelSet cexObj Set.univ traj).Nonempty :=
    hsol.mono (solutionSet_subset_auxiliaryLevelSet hAlgRun convex_univ)
  exact ⟨cexParams, traj, cexObj, Set.univ, rfl, convex_univ, isClosed_univ, Set.univ_nonempty,
    hf_conv, hf_diff, hf_grad_cont, hf_lip, hsol, hU_ne, hAlgRun, hzeta, hnu_sum, hA1,
    hnorm_top, hno_clust⟩

/-! ### 3. Bounded Oscillating Non-Convergent Trajectory -/

private noncomputable def oscRec : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let prev := oscRec k
    let x0_next := prev.1 + prev.2 * ((2 : ℝ) / ((k : ℝ) + 2))
    let u_next : ℝ := if 1 ≤ x0_next then -1 else if x0_next ≤ 0 then 1 else prev.2
    (x0_next, u_next)

private lemma oscRec_u_or (k : ℕ) : (oscRec k).2 = 1 ∨ (oscRec k).2 = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    dsimp only [oscRec]
    split_ifs
    · right; rfl
    · left; rfl
    · exact ih

private lemma oscRec_bounds (k : ℕ) :
    (-1 : ℝ) ≤ (oscRec k).1 ∧ (oscRec k).1 ≤ 2 := by
  induction k with
  | zero => norm_num [oscRec]
  | succ k ih =>
    have hk_le : (2 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_one_of_le₀ hk (by positivity)
    have hk_pos : (0 : ℝ) < (2 : ℝ) / ((k : ℝ) + 2) := by positivity
    dsimp only [oscRec]
    have hcases :
        ((oscRec k).1 ≤ 0 ∧ (oscRec k).2 = 1) ∨
        (0 < (oscRec k).1 ∧ (oscRec k).1 < 1) ∨
        (1 ≤ (oscRec k).1 ∧ (oscRec k).2 = -1) := by
      cases k with
      | zero => left; norm_num [oscRec]
      | succ m =>
        dsimp only [oscRec]
        split_ifs with h1 h2
        · right; right; exact ⟨h1, rfl⟩
        · left; exact ⟨h2, rfl⟩
        · right; left; exact ⟨not_le.mp h2, not_le.mp h1⟩
    rcases hcases with ⟨hx, hu⟩ | ⟨h0, h1⟩ | ⟨hx, hu⟩
    · rw [hu, one_mul]
      exact ⟨by linarith [ih.1], by linarith⟩
    · rcases oscRec_u_or k with hu | hu <;> rw [hu]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [hu]
      exact ⟨by linarith, by linarith [ih.2]⟩

private lemma oscRec_steps_const (c : ℝ) (k m : ℕ) (hkm : k ≤ m)
    (hu : ∀ j, k ≤ j → j < m → (oscRec j).2 = c) :
    (oscRec m).1 - (oscRec k).1 =
      c * ∑ j ∈ Finset.Ico k m, (2 : ℝ) / ((j : ℝ) + 2) := by
  induction m with
  | zero =>
    have hkeq : k = 0 := by omega
    subst hkeq; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · have hm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have ih' := ih hm (fun j hj1 hj2 ↦ hu j hj1 (by omega))
      have hstep : (oscRec (m + 1)).1 =
          (oscRec m).1 + (oscRec m).2 * ((2 : ℝ) / ((m : ℝ) + 2)) := rfl
      have hm_u : (oscRec m).2 = c := hu m hm (Nat.lt_succ_self m)
      have hico : Finset.Ico k (m + 1) = Finset.Ico k m ∪ {m} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj := Finset.disjoint_singleton_right.mpr (by simp : m ∉ Finset.Ico k m)
      rw [hstep, hm_u, hico, Finset.sum_union hdisj, Finset.sum_singleton, mul_add]
      linarith

private lemma harmonic_tail_unbounded (k : ℕ) (M : ℝ) :
    ∃ m : ℕ, k ≤ m ∧ M ≤ ∑ j ∈ Finset.Ico k m, (2 : ℝ) / ((j : ℝ) + 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + ∑ j ∈ Finset.range k, (2 : ℝ) / ((j : ℝ) + 2))
  obtain ⟨K, hK⟩ := harmonic_partial_sum_unbounded N
  refine ⟨max k K, le_max_left k K, ?_⟩
  have h1 : (∑ j ∈ Finset.range (max k K), (2 : ℝ) / ((j : ℝ) + 2)) =
      (∑ j ∈ Finset.range k, (2 : ℝ) / ((j : ℝ) + 2)) +
        ∑ j ∈ Finset.Ico k (max k K), (2 : ℝ) / ((j : ℝ) + 2) :=
    (Finset.sum_range_add_sum_Ico _ (le_max_left k K)).symm
  have h2 : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j : ℝ) + 2) ≤
      ∑ j ∈ Finset.range (max k K), (2 : ℝ) / ((j : ℝ) + 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right k K))
      fun _ _ _ ↦ by positivity
  linarith

private lemma oscRec_not_eventually_const (c : ℝ) (hc : c = 1 ∨ c = -1) (K : ℕ)
    (hall : ∀ j ≥ K, (oscRec j).2 = c) : False := by
  obtain ⟨m, hm, hsum⟩ := harmonic_tail_unbounded K 4
  have hdiff := oscRec_steps_const c K m hm fun j hj1 _ ↦ hall j hj1
  have hbd_m := oscRec_bounds m
  have hbd_K := oscRec_bounds K
  rcases hc with rfl | rfl <;> linarith

private lemma oscRec_frequently_ge_one (N : ℕ) : ∃ k ≥ N, 1 ≤ (oscRec k).1 := by
  by_contra hnone
  push Not at hnone
  have hpos_ev : ∃ K ≥ N, (oscRec K).2 = 1 := by
    by_contra hno_pos
    push Not at hno_pos
    exact oscRec_not_eventually_const (-1) (Or.inr rfl) N fun j hj ↦
      (oscRec_u_or j).resolve_left (hno_pos j hj)
  obtain ⟨K, hKN, hKu⟩ := hpos_ev
  refine oscRec_not_eventually_const 1 (Or.inl rfl) K fun j hj ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => exact hKu
  | succ d ihd =>
    have hprev : (oscRec (K + d)).2 = 1 := ihd (by omega)
    have hlt1 : (oscRec (K + d + 1)).1 < 1 := hnone (K + d + 1) (by omega)
    change (if 1 ≤ (oscRec (K + d + 1)).1 then (-1 : ℝ)
      else if (oscRec (K + d + 1)).1 ≤ 0 then (1 : ℝ) else (oscRec (K + d)).2) = 1
    split_ifs with h1 h2
    · exfalso; linarith
    · rfl
    · exact hprev

private lemma oscRec_frequently_le_zero (N : ℕ) : ∃ k ≥ N, (oscRec k).1 ≤ 0 := by
  by_contra hnone
  push Not at hnone
  have hneg_ev : ∃ K ≥ N, (oscRec K).2 = -1 := by
    by_contra hno_neg
    push Not at hno_neg
    exact oscRec_not_eventually_const 1 (Or.inl rfl) N fun j hj ↦
      (oscRec_u_or j).resolve_right (hno_neg j hj)
  obtain ⟨K, hKN, hKu⟩ := hneg_ev
  refine oscRec_not_eventually_const (-1) (Or.inr rfl) K fun j hj ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => exact hKu
  | succ d ihd =>
    have hprev : (oscRec (K + d)).2 = -1 := ihd (by omega)
    have hgt0 : 0 < (oscRec (K + d + 1)).1 := hnone (K + d + 1) (by omega)
    change (if 1 ≤ (oscRec (K + d + 1)).1 then (-1 : ℝ)
      else if (oscRec (K + d + 1)).1 ≤ 0 then (1 : ℝ) else (oscRec (K + d)).2) = -1
    split_ifs with h1 h2
    · rfl
    · exfalso; linarith
    · exact hprev

private lemma oscTraj_norm_le_three (k : ℕ) :
    ‖(cexTraj (fun j ↦ (oscRec j).2) (fun j ↦ (oscRec j).1)).x k‖ ≤ 3 := by
  have h0 := oscRec_bounds k
  have hx0_abs : |(oscRec k).1| ≤ 2 := abs_le.mpr ⟨by linarith [h0.1], h0.2⟩
  have hx1_abs : |cexCoord1 k| ≤ 1 := by
    dsimp only [cexCoord1]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hsq : ‖(cexTraj (fun j ↦ (oscRec j).2) (fun j ↦ (oscRec j).1)).x k‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [cexTraj, vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    have hx0_sq : (oscRec k).1 ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx0_abs]
    have hx1_sq : cexCoord1 k ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1_abs]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt hsq

/-- Exhibits an admissible inexact scaled gradient trajectory on $C = \mathbb{R}^2$ for the
convex, continuously differentiable, $1$-gradient-Lipschitz objective
$f(x_0, x_1) = \frac{1}{2} x_1^2$ with nonempty optimal solution set and nonempty auxiliary
sublevel set, satisfying strict forcing bounds $\zeta_{\min} < \zeta_k < 1$,
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, and summable non-monotonicity
tolerances $\sum_{k=0}^\infty \nu_k < \infty$ under varying $D_k \in \mathcal{D}_4$, whose
iterates remain bounded and possess at least one cluster point yet fail to converge when metric
growth across iterations is not controlled. -/
theorem counterexample_section5_bounded_nonconvergent :
    ∃ (p : InexProjSGPParameters) (traj : InexProjSGPTrajectory 2)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))),
      C = Set.univ ∧ Convex ℝ C ∧ IsClosed C ∧ C.Nonempty ∧
      ConvexOn ℝ C f ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ 1 * ‖x - y‖) ∧
      (solutionSet f C).Nonempty ∧ (auxiliaryLevelSet f C traj).Nonempty ∧
      traj.IsAlgRun f C p ∧ (∀ k, p.zetaMin < traj.zeta k ∧ traj.zeta k < 1) ∧
      Summable traj.nu ∧
      (∀ k, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) ∧
      (∃ xBar, MapClusterPt xBar atTop traj.x) ∧
      ¬ ∃ xBar, Tendsto traj.x atTop (𝓝 xBar) := by
  let uSeq : ℕ → ℝ := fun k ↦ (oscRec k).2
  let x₀Seq : ℕ → ℝ := fun k ↦ (oscRec k).1
  obtain ⟨hAlgRun, hzeta, hnu_sum, hA1⟩ :=
    cexTraj_isAlgRun_and_props uSeq x₀Seq oscRec_u_or (fun _ ↦ rfl)
  obtain ⟨hf_diff, hf_grad_cont, hf_lip, hf_conv, hsol⟩ := cexObj_regularity
  let traj := cexTraj uSeq x₀Seq
  have hclust : ∃ xBar, MapClusterPt xBar atTop traj.x := by
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
      isCompact_closedBall 0 3
    have hmem : ∀ k, traj.x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact oscTraj_norm_le_three k
    obtain ⟨xBar, -, hcl⟩ := hcomp.exists_clusterPt
      (tendsto_principal.mpr (Filter.Eventually.of_forall hmem) : Tendsto traj.x atTop _)
    exact ⟨xBar, hcl⟩
  have hnot_conv : ¬ ∃ xBar, Tendsto traj.x atTop (𝓝 xBar) := by
    rintro ⟨xBar, hlim⟩
    have hlim0 : Tendsto x₀Seq atTop (𝓝 (xBar 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) (1 / 4 : ℝ) (by norm_num)
    obtain ⟨k1, hk1, hk1_ge⟩ := oscRec_frequently_ge_one N
    obtain ⟨k2, hk2, hk2_le⟩ := oscRec_frequently_le_zero N
    have hd1 := hN k1 hk1
    have hd2 := hN k2 hk2
    rw [Real.dist_eq, abs_sub_lt_iff] at hd1 hd2
    linarith
  have hU_ne : (auxiliaryLevelSet cexObj Set.univ traj).Nonempty :=
    hsol.mono (solutionSet_subset_auxiliaryLevelSet hAlgRun convex_univ)
  exact ⟨cexParams, traj, cexObj, Set.univ, rfl, convex_univ, isClosed_univ, Set.univ_nonempty,
    hf_conv, hf_diff, hf_grad_cont, hf_lip, hsol, hU_ne, hAlgRun, hzeta, hnu_sum, hA1,
    hclust, hnot_conv⟩

end Papers.arxiv_2106_04786
