module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Alemanno, "Residual subspace
   evolution strategies for nonlinear inverse problems", arXiv:2512.10325 (v1),
   https://arxiv.org/abs/2512.10325v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10325.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Subspace Descent Theory for RSES

This module formalizes Appendix A (Lemma 1, `main.tex:431–469`) of Alemanno (2025), proving that
when `F` agrees with its first-order Taylor expansion along `span(P)`, any minimizer `w*` of the
ridge-regularized subspace objective `Ψ(w)` with `λ ≥ 0` yields a non-increasing residual energy
`φ(x_{t+1}) ≤ φ(x_t)`, with strict decrease `φ(x_{t+1}) < φ(x_t)` whenever the projected gradient
`G = Pᵀ J_tᵀ F(x_t)` is nonzero.

## Main declarations

- `Papers.arxiv_2512_10325.probeSubspace_eq_range_toEuclideanLin`: equality of `probeSubspace P`
  with the range of `P.toEuclideanLin`.
- `Papers.arxiv_2512_10325.residualDiffMatrix_eq_mul_of_mem_probeSubspace`: exact matrix
  factorization `B = J * P` when `F` is affine with linear part `J` on `probeSubspace P`.
- `Papers.arxiv_2512_10325.ridgeObjective_eq_residualEnergy_add`: surrogate identity
  `Ψ(w) = φ(x + P w) + (lam / 2) * ‖w‖ ^ 2`.
- `Papers.arxiv_2512_10325.exists_ridgeObjective_lt_zero_of_ne_zero`: directional quadratic
  line search proving `Ψ` drops strictly below `Ψ(0)` whenever `Bᵀ r ≠ 0` and `0 ≤ lam`.
- `Papers.arxiv_2512_10325.subspace_descent`: main subspace descent lemma
  (`lem:subspace_descent`), establishing `φ(x + P w*) ≤ φ(x)` and strict descent
  `φ(x + P w*) < φ(x)` when `Pᵀ Jᵀ F(x) ≠ 0`.
- `Papers.arxiv_2512_10325.rsesStep_subspace_descent`,
  `Papers.arxiv_2512_10325.rsesIterate_residualEnergy_antitone`: descent corollaries for the
  closed-form RSES step and multi-step rollout.

## Source correspondence

- `main.tex`:
  - Lemma 1 (`main.tex:431–469`): `subspace_descent`.
  - Eq. (35) (`eq:B_equals_JP`, `main.tex:473`): `residualDiffMatrix_eq_mul_of_mem_probeSubspace`.
  - Eq. (36) (`eq:psi_surrogate`, `main.tex:478`): `ridgeObjective_eq_residualEnergy_add`.
  - Eq. (39) (`eq:gradient_identity`, `main.tex:493`): `exists_ridgeObjective_lt_zero_of_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_10325

section SubspaceIdentities

variable {n m k : ℕ}

/-- The probe span `probeSubspace P` coincides with `LinearMap.range P.toEuclideanLin`. -/
theorem probeSubspace_eq_range_toEuclideanLin (P : Matrix (Fin n) (Fin k) ℝ) :
    probeSubspace P = LinearMap.range P.toEuclideanLin := by
  apply le_antisymm
  · rw [probeSubspace_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · rintro _ ⟨w, rfl⟩
    exact toEuclideanLin_mem_probeSubspace P w

/-- **Eq. (`eq:B_equals_JP`).** If `F(x + z) = F(x) + J z` for every `z ∈ probeSubspace P`, then
the residual-difference matrix satisfies `residualDiffMatrix F x P = J * P`. -/
theorem residualDiffMatrix_eq_mul_of_mem_probeSubspace
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ}
    (hlin : ∀ z ∈ probeSubspace P, F (x + z) = F x + J.toEuclideanLin z) :
    residualDiffMatrix F x P = J * P := by
  ext i j
  rw [residualDiffMatrix_apply, hlin _ (col_mem_probeSubspace P j), add_sub_cancel_left]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **Eq. (`eq:psi_surrogate`).** When `F` is affine with linear part `J` on `probeSubspace P`,
the ridge subspace objective equals `φ(x + P w) + (lam / 2) * ‖w‖ ^ 2`. -/
theorem ridgeObjective_eq_residualEnergy_add
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ}
    (hlin : ∀ z ∈ probeSubspace P, F (x + z) = F x + J.toEuclideanLin z)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ridgeObjective (F x) (residualDiffMatrix F x P) lam w =
      residualEnergy F (x + P.toEuclideanLin w) + (lam / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [ridgeObjective_def, residualEnergy_def, residualDiffMatrix_eq_mul_of_mem_probeSubspace hlin,
    hlin (P.toEuclideanLin w) (toEuclideanLin_mem_probeSubspace P w)]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

end SubspaceIdentities

section DescentLemma

variable {n m k : ℕ}

/-- Exact quadratic expansion of `ridgeObjective r B lam` along `-t • (Bᵀ.toEuclideanLin r)`:
`Ψ(-t Bᵀ r) - Ψ(0) = -t ‖Bᵀ r‖² + (t² / 2) (‖B (Bᵀ r)‖² + lam ‖Bᵀ r‖²)`. -/
theorem ridgeObjective_neg_smul_grad_sub_zero (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) (lam t : ℝ) :
    let g := Bᵀ.toEuclideanLin r
    ridgeObjective r B lam (-t • g) - ridgeObjective r B lam 0 =
      -t * ‖g‖ ^ 2 + (t ^ 2 / 2 : ℝ) * (‖B.toEuclideanLin g‖ ^ 2 + lam * ‖g‖ ^ 2) := by
  intro g
  have hinner : ⟪r, B.toEuclideanLin g⟫_ℝ = ‖g‖ ^ 2 := by
    dsimp only [g]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hres : ‖r + B.toEuclideanLin (-t • g)‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * t * ‖g‖ ^ 2 + t ^ 2 * ‖B.toEuclideanLin g‖ ^ 2 := by
    have hsplit : r + B.toEuclideanLin (-t • g) = r - t • B.toEuclideanLin g := by
      rw [map_smul, neg_smul, sub_eq_add_neg]
    rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, hinner]
    ring
  have hw : ‖-t • g‖ ^ 2 = t ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [ridgeObjective_def, ridgeObjective_zero, hres, hw]
  ring

/-- **Strict descent below `Ψ(0)` when `∇Ψ(0) = Bᵀ r ≠ 0`.** For any `0 ≤ lam`, if
`Bᵀ.toEuclideanLin r ≠ 0`, there exists `w : EuclideanSpace ℝ (Fin k)` with
`ridgeObjective r B lam w < ridgeObjective r B lam 0`. -/
theorem exists_ridgeObjective_lt_zero_of_ne_zero (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hg : Bᵀ.toEuclideanLin r ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin k), ridgeObjective r B lam w < ridgeObjective r B lam 0 := by
  set g := Bᵀ.toEuclideanLin r
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
  set denom := ‖B.toEuclideanLin g‖ ^ 2 + (lam + 1) * ‖g‖ ^ 2
  have hdenom_pos : 0 < denom := by positivity
  set t := ‖g‖ ^ 2 / denom
  have ht_pos : 0 < t := div_pos hg_pos hdenom_pos
  refine ⟨-t • g, ?_⟩
  have hexp := ridgeObjective_neg_smul_grad_sub_zero r B lam t
  dsimp only [g] at hexp
  have hnum_le : ‖B.toEuclideanLin g‖ ^ 2 + lam * ‖g‖ ^ 2 ≤ denom := by
    dsimp only [denom]
    nlinarith
  have hquad : -t * ‖g‖ ^ 2 + (t ^ 2 / 2 : ℝ) * (‖B.toEuclideanLin g‖ ^ 2 + lam * ‖g‖ ^ 2) ≤
      -t * ‖g‖ ^ 2 + (t ^ 2 / 2 : ℝ) * denom := by
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith
  have hval : -t * ‖g‖ ^ 2 + (t ^ 2 / 2 : ℝ) * denom = -(‖g‖ ^ 2) ^ 2 / (2 * denom) := by
    dsimp only [t]
    field_simp [hdenom_pos.ne']
    ring
  have hneg : -(‖g‖ ^ 2) ^ 2 / (2 * denom) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith [sq_pos_of_pos hg_pos]
    · positivity
  linarith

/-- **Lemma 1 (`lem:subspace_descent`: Idealised descent on the probe span).**
Assume `F` is Fréchet differentiable at `x` with Jacobian matrix `J` and satisfies the linear
relation `F(x + z) = F(x) + J z` for every `z ∈ probeSubspace P`. Let `lam ≥ 0` and let `w_star`
be a global minimizer of `ridgeObjective (F x) (residualDiffMatrix F x P) lam`. Then
`x_next = x + P w_star` satisfies:
1. `residualEnergy F x_next ≤ residualEnergy F x`;
2. if the projected gradient `G = Pᵀ Jᵀ F(x)` is nonzero, then
   `residualEnergy F x_next < residualEnergy F x`. -/
theorem subspace_descent
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ}
    (_hdiff : HasFDerivAt F J.toEuclideanLin.toContinuousLinearMap x)
    (hlin : ∀ z ∈ probeSubspace P, F (x + z) = F x + J.toEuclideanLin z)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {w_star : EuclideanSpace ℝ (Fin k)}
    (hw_min : ∀ w : EuclideanSpace ℝ (Fin k),
      ridgeObjective (F x) (residualDiffMatrix F x P) lam w_star ≤
        ridgeObjective (F x) (residualDiffMatrix F x P) lam w) :
    let x_next := x + P.toEuclideanLin w_star
    residualEnergy F x_next ≤ residualEnergy F x ∧
      (Pᵀ.toEuclideanLin (Jᵀ.toEuclideanLin (F x)) ≠ 0 →
        residualEnergy F x_next < residualEnergy F x) := by
  intro x_next
  set B := residualDiffMatrix F x P
  have hsurr : ridgeObjective (F x) B lam w_star =
      residualEnergy F x_next + (lam / 2 : ℝ) * ‖w_star‖ ^ 2 :=
    ridgeObjective_eq_residualEnergy_add hlin lam w_star
  have horig : ridgeObjective (F x) B lam 0 = residualEnergy F x := by
    rw [ridgeObjective_zero, residualEnergy_def]
  have hreg_nonneg : 0 ≤ (lam / 2 : ℝ) * ‖w_star‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hle := hw_min 0
    linarith
  · intro hG
    have hB : B = J * P := residualDiffMatrix_eq_mul_of_mem_probeSubspace hlin
    have hgrad : Bᵀ.toEuclideanLin (F x) = Pᵀ.toEuclideanLin (Jᵀ.toEuclideanLin (F x)) := by
      rw [hB, Matrix.transpose_mul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hBgrad : Bᵀ.toEuclideanLin (F x) ≠ 0 := by
      rwa [hgrad]
    obtain ⟨w₁, hw₁⟩ := exists_ridgeObjective_lt_zero_of_ne_zero (F x) B hlam hBgrad
    have hlt : ridgeObjective (F x) B lam w_star < ridgeObjective (F x) B lam 0 :=
      lt_of_le_of_lt (hw_min w₁) hw₁
    linarith

/-- **Subspace descent for `rsesStep`.** Under the hypotheses of Lemma 1 (`lem:subspace_descent`),
when `0 < eps`, the closed-form RSES update `x_next = rsesStep F beta eps x P` satisfies
`residualEnergy F x_next ≤ residualEnergy F x`, with strict descent whenever
`Pᵀ Jᵀ F(x) ≠ 0`. -/
theorem rsesStep_subspace_descent
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ}
    (hdiff : HasFDerivAt F J.toEuclideanLin.toContinuousLinearMap x)
    (hlin : ∀ z ∈ probeSubspace P, F (x + z) = F x + J.toEuclideanLin z)
    (beta : ℝ) {eps : ℝ} (heps : 0 < eps) :
    let x_next := rsesStep F beta eps x P
    residualEnergy F x_next ≤ residualEnergy F x ∧
      (Pᵀ.toEuclideanLin (Jᵀ.toEuclideanLin (F x)) ≠ 0 →
        residualEnergy F x_next < residualEnergy F x) := by
  have hlam : 0 < ridgeSchedule beta eps (F x) := ridgeSchedule_pos beta heps (F x)
  have hw_min : ∀ w : EuclideanSpace ℝ (Fin k),
      ridgeObjective (F x) (residualDiffMatrix F x P) (ridgeSchedule beta eps (F x))
        (ridgeWeights (F x) (residualDiffMatrix F x P) (ridgeSchedule beta eps (F x))) ≤
      ridgeObjective (F x) (residualDiffMatrix F x P) (ridgeSchedule beta eps (F x)) w :=
    fun w ↦ (ridgeWeights_isLeast (F x) (residualDiffMatrix F x P) hlam).2 ⟨w, rfl⟩
  exact subspace_descent hdiff hlin hlam.le hw_min

/-- If `F` is affine with Jacobian `J` everywhere (for example on linear inverse problems),
the residual energy along `rsesIterate` is monotonically non-increasing (`Antitone`). -/
theorem rsesIterate_residualEnergy_antitone
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Matrix (Fin m) (Fin n) ℝ}
    (hdiff : ∀ x, HasFDerivAt F J.toEuclideanLin.toContinuousLinearMap x)
    (haff : ∀ x z, F (x + z) = F x + J.toEuclideanLin z)
    (beta : ℝ) {eps : ℝ} (heps : 0 < eps) (tol : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (P : ℕ → Matrix (Fin n) (Fin k) ℝ) :
    Antitone (fun t ↦ residualEnergy F (rsesIterate F beta eps tol x₀ P t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [rsesIterate_succ]
  dsimp only
  split_ifs with htol
  · exact le_rfl
  · exact (rsesStep_subspace_descent (hdiff _) (fun z _ ↦ haff _ z) beta heps).1

end DescentLemma

end Papers.arxiv_2512_10325
