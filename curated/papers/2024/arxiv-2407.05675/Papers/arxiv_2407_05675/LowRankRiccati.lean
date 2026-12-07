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

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2407_05675.LowRankFilter
public import Papers.arxiv_2407_05675.OjaEigenvalues

/-!
# Reduced-Order Reachability, Steady-State Riccati Uniqueness, and Gauge Invariance

This module formalizes Lemma 4 and Propositions 4–5 from Section 3.2 of Daiki Tsuzuki and
Kentaro Ohki, *Low-rank approximated Kalman filter using Oja's principal component flow for
discrete-time linear systems* (`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Reachability under discretization and Oja reduction (Lemma 4)**:
  `posDef_reducedNoiseCov_of_isControllable`, `isControllable_reduced_of_posDef_noiseCov`,
  and `isControllable_discretized_and_reduced_of_isControllable`.
- **Reduced algebraic Riccati equation, Schur stability, and convergence (Proposition 4)**:
  `lowRankSteadyStateCov`, `lowRankSteadyStateGain`,
  `posDef_and_isSchurStable_of_posSemidef_lowRankDARE`, `existsUnique_posDef_lowRankDARE`,
  `isSchurStable_lowRankSteadyState`, and `tendsto_lowRankPredCov_steadyState`.
- **Orthogonal-gauge uniqueness of steady-state covariance and closed-loop filter (Proposition 5)**:
  `lowRankRiccatiStep_mul_orthogonal`, `lowRankSteadyStateCov_mul_orthogonal`,
  `lowRankSteadyStateApproxCov_eq_of_mem_ojaPrincipalSet`, and
  `lowRankClosedLoop_eq_of_mem_ojaPrincipalSet`.

## Source correspondence

Corresponds to `SICE24.tex`, Section 3.2 (lines 345–376):
- Lemma 4 (`lem:reachable`, lines 345–355): `posDef_reducedNoiseCov_of_isControllable`,
  `isControllable_reduced_of_posDef_noiseCov`,
  `isControllable_discretized_and_reduced_of_isControllable`.
- Proposition 4 (`prop:tildeR_unique`, lines 359–365): `existsUnique_posDef_lowRankDARE`,
  `isSchurStable_lowRankSteadyState`, `tendsto_lowRankPredCov_steadyState`.
- Proposition 5 (`prop:P_uniqueness`, lines 369–376):
  `lowRankSteadyStateApproxCov_eq_of_mem_ojaPrincipalSet`,
  `lowRankClosedLoop_eq_of_mem_ojaPrincipalSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Topology

/-! ### 1. Reachability under Discretization and Oja Reduction (Lemma 4) -/

section ReducedReachability

/-- If $G_d G_d^\top \succ 0$ and $\bar{U} \in \mathrm{St}(r, n)$ has orthonormal columns, then
$G_{\bar{U}} G_{\bar{U}}^\top = \bar{U}^\top (G_d G_d^\top) \bar{U} \succ 0$. -/
theorem posDef_reducedNoiseCov_of_isControllable {n m r : Type*}
    [Fintype n] [Fintype m] [Finite r] [DecidableEq r]
    {Gd : Matrix n m ℝ} {Ubar : Matrix n r ℝ}
    (hQ : (Gd * Gdᵀ).PosDef) (hU : Ubar.IsOrthonormalCols) :
    (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ).PosDef := by
  classical
  have := Fintype.ofFinite r
  rw [reducedNoiseMat_mul_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · have hUx : Ubar *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 : (Ubarᵀ * Ubar) *ᵥ x = 0 := by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rwa [(Matrix.isOrthonormalCols_iff).mp hU, Matrix.one_mulVec] at h1
    have hquad : x ⬝ᵥ ((Ubarᵀ * (Gd * Gdᵀ) * Ubar) *ᵥ x) =
        (Ubar *ᵥ x) ⬝ᵥ ((Gd * Gdᵀ) *ᵥ (Ubar *ᵥ x)) := by
      rw [Matrix.mul_assoc Ubarᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [star_trivial, hquad] using hQ.dotProduct_mulVec_pos hUx

/-- If $G_d G_d^\top \succ 0$ and $\bar{U}$ has orthonormal columns, then the reduced pair
$(A_{\bar{U}}, G_{\bar{U}})$ is reachable. -/
theorem isControllable_reduced_of_posDef_noiseCov {n m r : Type*}
    [Fintype n] [Fintype m] [Fintype r] [DecidableEq r]
    (Ad : Matrix n n ℝ) {Gd : Matrix n m ℝ} {Ubar : Matrix n r ℝ}
    (hQ : (Gd * Gdᵀ).PosDef) (hU : Ubar.IsOrthonormalCols) :
    Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar) := by
  classical
  have hGuGuT := posDef_reducedNoiseCov_of_isControllable hQ hU
  let Gu := reducedNoiseMat Gd Ubar
  have hinv : (Gu * Guᵀ) * (Gu * Guᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hGuGuT.det_pos.ne'.isUnit
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have hx : Gu *ᵥ (Guᵀ *ᵥ ((Gu * Guᵀ)⁻¹ *ᵥ x)) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [← hx]
  exact Matrix.mulVec_mem_reachableSubmodule _ _ _

/-- **Lemma 4 (`lem:reachable`)**: if $(A, G)$ is reachable, $h > 0$, and
$\bar{U} \in \mathrm{St}(r, n)$ has orthonormal columns, then both $(A_d, G_d)$ and
$(A_{\bar{U}}, G_{\bar{U}})$ are reachable. -/
theorem isControllable_discretized_and_reduced_of_isControllable {n q r : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {G : Matrix n q ℝ} {h : ℝ} {Ubar : Matrix n r ℝ}
    (hctrl : Matrix.IsControllable A G) (hh : 0 < h) (hU : Ubar.IsOrthonormalCols) :
    Matrix.IsControllable (discretizedStateMat A h) (discretizedNoiseMat A G h) ∧
      Matrix.IsControllable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedNoiseMat (discretizedNoiseMat A G h) Ubar) := by
  have hQ : (discretizedNoiseMat A G h * (discretizedNoiseMat A G h)ᵀ).PosDef := by
    rw [mul_transpose_discretizedNoiseMat A G hh.le]
    exact posDef_discretizedNoiseCov_of_isControllable hctrl hh
  exact ⟨isControllable_discretized_of_isControllable hctrl hh,
    isControllable_reduced_of_posDef_noiseCov (discretizedStateMat A h) hQ hU⟩

end ReducedReachability

/-! ### 2. Steady-State Reduced Riccati Uniqueness and Convergence (Proposition 4) -/

section ReducedSteadyState

@[expose] public section Defs
variable {n p m r : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- Steady-state reduced predicted error covariance $\tilde{R}_{\bar{U}} \in M_r(\mathbb{R})$,
defined as the Loewner limit of the zero-initialized reduced Riccati iteration. -/
noncomputable def lowRankSteadyStateCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) : Matrix r r ℝ :=
  kalmanSteadyStateCov (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
    (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M

/-- Definitional unfolding of `lowRankSteadyStateCov`. -/
theorem lowRankSteadyStateCov_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) :
    lowRankSteadyStateCov Ad Gd C M Ubar =
      kalmanSteadyStateCov (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
        (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M := rfl

/-- Entrywise evaluation of `lowRankSteadyStateCov`. -/
@[simp, grind =]
theorem lowRankSteadyStateCov_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) (i j : r) :
    lowRankSteadyStateCov Ad Gd C M Ubar i j =
      kalmanSteadyStateCov (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
        (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M i j := rfl

/-- Steady-state reduced Kalman gain
$\tilde{F}_{\bar{U}} = \tilde{R}_{\bar{U}} C_{\bar{U}}^\top
  (C_{\bar{U}} \tilde{R}_{\bar{U}} C_{\bar{U}}^\top + M)^{-1} \in M_{r \times p}(\mathbb{R})$. -/
noncomputable def lowRankSteadyStateGain (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) : Matrix r p ℝ :=
  lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar)

/-- Definitional unfolding of `lowRankSteadyStateGain`. -/
theorem lowRankSteadyStateGain_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) :
    lowRankSteadyStateGain Ad Gd C M Ubar =
      lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) := rfl

/-- Entrywise evaluation of `lowRankSteadyStateGain`. -/
@[simp, grind =]
theorem lowRankSteadyStateGain_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) (i : r) (j : p) :
    lowRankSteadyStateGain Ad Gd C M Ubar i j =
      lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) i j := rfl

end Defs

section Prop4
variable {n p m r : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- Under reachability of $(A_{\bar{U}}, G_{\bar{U}})$ and $M \succ 0$, every positive-semidefinite
solution $\tilde{R}$ of the reduced DARE is positive definite and renders
$A_{\bar{U}}(I_r - \tilde{F} C_{\bar{U}})$ Schur stable. -/
theorem posDef_and_isSchurStable_of_posSemidef_lowRankDARE {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hM : M.PosDef) (hR : R.PosSemidef)
    (hfp : lowRankRiccatiStep Ad Gd C M Ubar R = R) :
    R.PosDef ∧
      (reducedStateMat Ad Ubar *
        (1 - lowRankKalmanGain C M Ubar R * reducedObsMat C Ubar)).IsSchurStable := by
  rw [lowRankRiccatiStep_def] at hfp
  rw [lowRankKalmanGain_def]
  exact ⟨(posDef_and_isSchurStable_of_posSemidef_kalmanDARE hReach hM hR hfp).1,
    (posDef_and_isSchurStable_of_posSemidef_kalmanDARE hReach hM hR hfp).2.1⟩

/-- Fixed-point equation for `lowRankSteadyStateCov Ad Gd C M Ubar`. -/
theorem lowRankRiccatiStep_lowRankSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    lowRankRiccatiStep Ad Gd C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) =
      lowRankSteadyStateCov Ad Gd C M Ubar :=
  kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM

/-- Positive definiteness of `lowRankSteadyStateCov Ad Gd C M Ubar`. -/
theorem posDef_lowRankSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    (lowRankSteadyStateCov Ad Gd C M Ubar).PosDef :=
  posDef_kalmanSteadyStateCov hReach hObs hM

/-- Closed-loop Schur stability of $A_{\bar{U}}(I_r - \tilde{F}_{\bar{U}} C_{\bar{U}})$. -/
theorem isSchurStable_lowRankSteadyState {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    (reducedStateMat Ad Ubar *
      (1 - lowRankSteadyStateGain Ad Gd C M Ubar * reducedObsMat C Ubar)).IsSchurStable :=
  isSchurStable_kalmanSteadyState hReach hObs hM

/-- **Proposition 4 (`prop:tildeR_unique`), part 1**: if $(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$
is reachable and observable and $M \succ 0$, then the reduced algebraic Riccati equation has a
unique positive-definite solution $\tilde{R}$ (namely `lowRankSteadyStateCov Ad Gd C M Ubar`). -/
theorem existsUnique_posDef_lowRankDARE {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    ∃! R : Matrix r r ℝ, R.PosDef ∧ lowRankRiccatiStep Ad Gd C M Ubar R = R :=
  existsUnique_posDef_kalmanDARE hReach hObs hM

/-- **Proposition 4 (`prop:tildeR_unique`), part 2**: under reachability and observability of
$(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$ and $M \succ 0$, for every initial covariance
$\tilde{R}_{0|-1} \succeq 0$, the reduced Riccati iterates $\tilde{R}_{k|k-1}$ converge to
$\tilde{R}_{\bar{U}}$. -/
theorem tendsto_lowRankPredCov_steadyState {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {Ubar : Matrix n r ℝ} {R₀ : Matrix r r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) (hR₀ : R₀.PosSemidef) :
    Tendsto (lowRankPredCov Ad Gd C M (fun _ ↦ Ubar) R₀) atTop
      (𝓝 (lowRankSteadyStateCov Ad Gd C M Ubar)) := by
  have heq : lowRankPredCov Ad Gd C M (fun _ ↦ Ubar) R₀ =
      kalmanPredCov (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
        (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M R₀ := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => rw [lowRankPredCov_succ, kalmanPredCov_succ, ih, lowRankRiccatiStep_def]
  rw [heq]
  exact tendsto_kalmanPredCov_kalmanSteadyStateCov hReach hObs hM hR₀

end Prop4

end ReducedSteadyState

/-! ### 3. Orthogonal-Gauge Invariance of Steady-State Covariance (Proposition 5) -/

section GaugeInvariance
variable {n p m r : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- Orthogonal transformation law of `lowRankKalmanGain` under right multiplication $U \mapsto U W$
for $W \in O(r)$: $\tilde{F}(C, M, U W, W^\top R W) = W^\top \tilde{F}(C, M, U, R)$. -/
theorem lowRankKalmanGain_mul_orthogonal (C : Matrix p n ℝ) (M : Matrix p p ℝ)
    (U : Matrix n r ℝ) (R : Matrix r r ℝ) {W : Matrix r r ℝ}
    (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    lowRankKalmanGain C M (U * W) (Wᵀ * R * W) = Wᵀ * lowRankKalmanGain C M U R := by
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  have hCUW : reducedObsMat C (U * W) = reducedObsMat C U * W := by
    rw [reducedObsMat_def, reducedObsMat_def, Matrix.mul_assoc]
  have hS : reducedObsMat C (U * W) * (Wᵀ * R * W) * (reducedObsMat C (U * W))ᵀ =
      reducedObsMat C U * R * (reducedObsMat C U)ᵀ := by
    rw [hCUW, Matrix.transpose_mul]
    calc (reducedObsMat C U * W) * (Wᵀ * R * W) * (Wᵀ * (reducedObsMat C U)ᵀ)
        = reducedObsMat C U * ((W * Wᵀ) * R * (W * Wᵀ)) * (reducedObsMat C U)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = reducedObsMat C U * R * (reducedObsMat C U)ᵀ := by
          rw [hWWt, Matrix.one_mul, Matrix.mul_one]
  rw [lowRankKalmanGain_eq_mul_inv, lowRankKalmanGain_eq_mul_inv, hS, hCUW, Matrix.transpose_mul]
  calc (Wᵀ * R * W) * (Wᵀ * (reducedObsMat C U)ᵀ) *
        (reducedObsMat C U * R * (reducedObsMat C U)ᵀ + M)⁻¹
      = Wᵀ * (R * (W * Wᵀ) * (reducedObsMat C U)ᵀ *
          (reducedObsMat C U * R * (reducedObsMat C U)ᵀ + M)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = Wᵀ * (R * (reducedObsMat C U)ᵀ *
          (reducedObsMat C U * R * (reducedObsMat C U)ᵀ + M)⁻¹) := by
        rw [hWWt, Matrix.mul_one]

/-- Orthogonal transformation law of `lowRankRiccatiStep` under $U \mapsto U W$ for $W \in O(r)$:
$\mathcal{R}_{U W}(W^\top R W) = W^\top \mathcal{R}_U(R) W$. -/
theorem lowRankRiccatiStep_mul_orthogonal (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : Matrix n r ℝ) (R : Matrix r r ℝ)
    {W : Matrix r r ℝ} (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    lowRankRiccatiStep Ad Gd C M (U * W) (Wᵀ * R * W) =
      Wᵀ * lowRankRiccatiStep Ad Gd C M U R * W := by
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  have hAUW : reducedStateMat Ad (U * W) = Wᵀ * reducedStateMat Ad U * W := by
    rw [reducedStateMat_def, reducedStateMat_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hCUW : reducedObsMat C (U * W) = reducedObsMat C U * W := by
    rw [reducedObsMat_def, reducedObsMat_def, Matrix.mul_assoc]
  have hGUW : reducedNoiseMat Gd (U * W) = Wᵀ * reducedNoiseMat Gd U := by
    rw [reducedNoiseMat_def, reducedNoiseMat_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hFK : lowRankKalmanGain C M (U * W) (Wᵀ * R * W) * reducedObsMat C (U * W) =
      Wᵀ * (lowRankKalmanGain C M U R * reducedObsMat C U) * W := by
    rw [lowRankKalmanGain_mul_orthogonal C M U R hW, hCUW]
    simp only [Matrix.mul_assoc]
  have hmid : (1 - lowRankKalmanGain C M (U * W) (Wᵀ * R * W) * reducedObsMat C (U * W)) *
      (Wᵀ * R * W) =
      Wᵀ * ((1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R) * W := by
    rw [hFK, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᵀ, hWWt, Matrix.one_mul]
  rw [lowRankRiccatiStep_eq_mul, lowRankRiccatiStep_eq_mul,
    Matrix.mul_assoc (reducedStateMat Ad (U * W)), hmid, hAUW, hGUW,
    Matrix.transpose_mul (Wᵀ * reducedStateMat Ad U) W, Matrix.transpose_mul Wᵀ,
    Matrix.transpose_transpose, Matrix.transpose_mul Wᵀ]
  have hterm1 : (Wᵀ * reducedStateMat Ad U * W) *
      (Wᵀ * ((1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R) * W) *
      (Wᵀ * (reducedStateMat Ad U)ᵀ * W) =
      Wᵀ * (reducedStateMat Ad U *
        (1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R *
        (reducedStateMat Ad U)ᵀ) * W := by
    calc (Wᵀ * reducedStateMat Ad U * W) *
          (Wᵀ * ((1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R) * W) *
          (Wᵀ * (reducedStateMat Ad U)ᵀ * W)
        = Wᵀ * (reducedStateMat Ad U * (W * Wᵀ) *
            ((1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R) * (W * Wᵀ) *
            (reducedStateMat Ad U)ᵀ) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᵀ * (reducedStateMat Ad U *
            (1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R *
            (reducedStateMat Ad U)ᵀ) * W := by
          rw [hWWt, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc, Matrix.transpose_transpose] at hterm1 ⊢
  rw [hterm1, ← Matrix.mul_add]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- Orthogonal transformation law of the steady-state reduced covariance $\tilde{R}_{U W} =
W^\top \tilde{R}_U W$ for $W \in O(r)$. -/
theorem lowRankSteadyStateCov_mul_orthogonal {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {U : Matrix n r ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad U) (reducedNoiseMat Gd U))
    (hObs : Matrix.IsObservable (reducedStateMat Ad U) (reducedObsMat C U))
    (hM : M.PosDef) {W : Matrix r r ℝ} (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    lowRankSteadyStateCov Ad Gd C M (U * W) = Wᵀ * lowRankSteadyStateCov Ad Gd C M U * W := by
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hW
  have hAUW : reducedStateMat Ad (U * W) = Wᵀ * reducedStateMat Ad U * W := by
    rw [reducedStateMat_def, reducedStateMat_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hCUW : reducedObsMat C (U * W) = reducedObsMat C U * W := by
    rw [reducedObsMat_def, reducedObsMat_def, Matrix.mul_assoc]
  have hGUW : reducedNoiseMat Gd (U * W) = Wᵀ * reducedNoiseMat Gd U := by
    rw [reducedNoiseMat_def, reducedNoiseMat_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hAUW_pow : ∀ k : ℕ, (reducedStateMat Ad (U * W)) ^ k =
      Wᵀ * ((reducedStateMat Ad U) ^ k) * W := fun k ↦ by
    induction k with
    | zero => simp [hWtW]
    | succ k ih =>
      calc (reducedStateMat Ad (U * W)) ^ (k + 1)
          = (reducedStateMat Ad (U * W)) ^ k * reducedStateMat Ad (U * W) := pow_succ _ k
        _ = (Wᵀ * ((reducedStateMat Ad U) ^ k) * W) *
              (Wᵀ * reducedStateMat Ad U * W) := by rw [ih, hAUW]
        _ = Wᵀ * ((reducedStateMat Ad U) ^ k * (W * Wᵀ) * reducedStateMat Ad U) * W := by
              simp only [Matrix.mul_assoc]
        _ = Wᵀ * ((reducedStateMat Ad U) ^ (k + 1)) * W := by
              rw [hWWt, Matrix.mul_one, ← pow_succ]
  have hReachUW : Matrix.IsControllable (reducedStateMat Ad (U * W))
      (reducedNoiseMat Gd (U * W)) := by
    rw [Matrix.isControllable_iff, eq_top_iff] at hReach ⊢
    intro x _
    have hmem : W *ᵥ x ∈ Matrix.reachableSubmodule (reducedStateMat Ad U) (reducedNoiseMat Gd U) :=
      hReach trivial
    rw [Matrix.mem_reachableSubmodule_iff_exists_control] at hmem ⊢
    obtain ⟨N, u, hu⟩ := hmem
    refine ⟨N, u, ?_⟩
    have htraj : ∀ k : ℕ, Matrix.controlTrajectory (reducedStateMat Ad (U * W))
        (reducedNoiseMat Gd (U * W)) 0 u k =
        Wᵀ *ᵥ Matrix.controlTrajectory (reducedStateMat Ad U) (reducedNoiseMat Gd U) 0 u k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ih, hAUW, hGUW,
          Matrix.mulVec_add, ← Matrix.mulVec_mulVec (u k) Wᵀ (reducedNoiseMat Gd U)]
        congr 1
        calc (Wᵀ * reducedStateMat Ad U * W) *ᵥ
              (Wᵀ *ᵥ Matrix.controlTrajectory (reducedStateMat Ad U) (reducedNoiseMat Gd U) 0 u k)
            = (Wᵀ * (reducedStateMat Ad U * (W * Wᵀ))) *ᵥ
                Matrix.controlTrajectory (reducedStateMat Ad U) (reducedNoiseMat Gd U) 0 u k := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Wᵀ *ᵥ (reducedStateMat Ad U *ᵥ
                Matrix.controlTrajectory (reducedStateMat Ad U) (reducedNoiseMat Gd U) 0 u k) := by
                  rw [hWWt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [htraj N, hu, Matrix.mulVec_mulVec, hWtW, Matrix.one_mulVec]
  have hObsUW : Matrix.IsObservable (reducedStateMat Ad (U * W)) (reducedObsMat C (U * W)) := by
    rw [Matrix.isObservable_iff_forall_eq_zero] at hObs ⊢
    intro x hx
    have hWx0 : W *ᵥ x = 0 := hObs (W *ᵥ x) fun k ↦ by
      have hk := hx k
      rw [hCUW, hAUW_pow k] at hk
      calc (reducedObsMat C U * (reducedStateMat Ad U) ^ k) *ᵥ (W *ᵥ x)
          = (reducedObsMat C U * (W * Wᵀ) * (reducedStateMat Ad U) ^ k * W) *ᵥ x := by
            rw [hWWt, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = (reducedObsMat C U * W * (Wᵀ * (reducedStateMat Ad U) ^ k * W)) *ᵥ x := by
            simp only [Matrix.mul_assoc]
        _ = 0 := hk
    calc x = (Wᵀ * W) *ᵥ x := by rw [hWtW, Matrix.one_mulVec]
      _ = Wᵀ *ᵥ (W *ᵥ x) := (Matrix.mulVec_mulVec x Wᵀ W).symm
      _ = 0 := by rw [hWx0, Matrix.mulVec_zero]
  set R_U := lowRankSteadyStateCov Ad Gd C M U
  have hR_U_pos := posDef_lowRankSteadyStateCov hReach hObs hM
  have hR_U_fp := lowRankRiccatiStep_lowRankSteadyStateCov hReach hObs hM
  have hcand_pos : (Wᵀ * R_U * W).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hR_U_pos.isHermitian.isSymm.eq]
    · have hWx : W *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        calc x = (Wᵀ * W) *ᵥ x := by rw [hWtW, Matrix.one_mulVec]
          _ = Wᵀ *ᵥ (W *ᵥ x) := (Matrix.mulVec_mulVec x Wᵀ W).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hquad : x ⬝ᵥ ((Wᵀ * R_U * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (R_U *ᵥ (W *ᵥ x)) := by
        rw [Matrix.mul_assoc Wᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simpa only [star_trivial, hquad] using hR_U_pos.dotProduct_mulVec_pos hWx
  have hcand_fp : lowRankRiccatiStep Ad Gd C M (U * W) (Wᵀ * R_U * W) = Wᵀ * R_U * W := by
    rw [lowRankRiccatiStep_mul_orthogonal Ad Gd C M U R_U hW, hR_U_fp]
  exact (eq_kalmanSteadyStateCov_of_posSemidef_fixedPoint hReachUW hObsUW hM
    hcand_pos.posSemidef hcand_fp).symm

/-- **Proposition 5 (`prop:P_uniqueness`)**: if $\bar{U}, \bar{U}' \in \mathcal{U}(A, r)$ are any
two principal equilibrium points of Oja's flow and $(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$ is
reachable and observable with $M \succ 0$, then
$\bar{U} \tilde{R}_{\bar{U}} \bar{U}^\top = \bar{U}' \tilde{R}_{\bar{U}'} \bar{U}'^\top$. -/
theorem lowRankSteadyStateApproxCov_eq_of_mem_ojaPrincipalSet [DecidableEq n]
    {A Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar Ubar' : Matrix n r ℝ}
    (hUbar : Ubar ∈ ojaPrincipalSet A) (hUbar' : Ubar' ∈ ojaPrincipalSet A)
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    Ubar * lowRankSteadyStateCov Ad Gd C M Ubar * Ubarᵀ =
      Ubar' * lowRankSteadyStateCov Ad Gd C M Ubar' * Ubar'ᵀ := by
  obtain ⟨W, hW, rfl⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet hUbar hUbar'
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  rw [lowRankSteadyStateCov_mul_orthogonal hReach hObs hM hW, Matrix.transpose_mul]
  calc Ubar * lowRankSteadyStateCov Ad Gd C M Ubar * Ubarᵀ
      = Ubar * ((W * Wᵀ) * lowRankSteadyStateCov Ad Gd C M Ubar * (W * Wᵀ)) * Ubarᵀ := by
        rw [hWWt, Matrix.one_mul, Matrix.mul_one]
    _ = Ubar * W * (Wᵀ * lowRankSteadyStateCov Ad Gd C M Ubar * W) * (Wᵀ * Ubarᵀ) := by
        simp only [Matrix.mul_assoc]

/-- Invariance of the steady-state closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$
across all $\bar{U} \in \mathcal{U}(A, r)$. -/
theorem lowRankClosedLoop_eq_of_mem_ojaPrincipalSet [DecidableEq n]
    {A Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar Ubar' : Matrix n r ℝ}
    (hUbar : Ubar ∈ ojaPrincipalSet A) (hUbar' : Ubar' ∈ ojaPrincipalSet A)
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    Ad * (1 - Ubar * lowRankSteadyStateGain Ad Gd C M Ubar * C) =
      Ad * (1 - Ubar' * lowRankSteadyStateGain Ad Gd C M Ubar' * C) := by
  obtain ⟨W, hW, rfl⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet hUbar hUbar'
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  have hgain : Ubar * W * lowRankSteadyStateGain Ad Gd C M (Ubar * W) =
      Ubar * lowRankSteadyStateGain Ad Gd C M Ubar := by
    rw [lowRankSteadyStateGain_def, lowRankSteadyStateCov_mul_orthogonal hReach hObs hM hW,
      lowRankKalmanGain_mul_orthogonal C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) hW,
      lowRankSteadyStateGain_def]
    calc Ubar * W * (Wᵀ * lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar))
        = Ubar * (W * Wᵀ) * lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) := by
          simp only [Matrix.mul_assoc]
      _ = Ubar * lowRankKalmanGain C M Ubar (lowRankSteadyStateCov Ad Gd C M Ubar) := by
          rw [hWWt, Matrix.mul_one]
  rw [hgain]

end GaugeInvariance

end Papers.arxiv_2407_05675
