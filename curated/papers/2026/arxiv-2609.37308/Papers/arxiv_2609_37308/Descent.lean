module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Gabriella Alfa
   Indahsari, Imam Mukhlash, Hadi Susanto, "Hybrid Joint-Selective Optimization: Reduced-Space
   Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest", arXiv:2609.37308,
   https://arxiv.org/abs/2609.37308. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_37308.Defs

/-!
# Conditional Cycle-Wise Descent and Levenberg-Marquardt Subproblem Properties

This module establishes the Fréchet derivative of the reduced nonlinear least-squares objective,
the symmetry and positive definiteness of the damped Gauss-Newton / Levenberg-Marquardt normal
matrix `Jᵀ J + μ I_q` for `μ > 0`, the Gauss-Newton limit `μ → 0`, and the main conditional
cycle-wise descent theorem (and multi-cycle induction) for HJSO.

## Main declarations

- `hasFDerivAt_reducedLeastSquaresObj`: chain-rule Fréchet derivative of `Φ(r(x)) = (1/2) ‖r(x)‖₂²`.
- `lmRhs_dotProduct`: adjoint gradient identity `⟨Jᵀ r, h⟩ = ⟨r, J h⟩`.
- `lmNormalMatrix_isSymm`, `lmNormalMatrix_posDef`: symmetry and strict positive definiteness of
  `Jᵀ J + μ I_q` for every `J` and `μ > 0`.
- `lmNormalMatrix_tendsto_gaussNewton`: convergence `Jᵀ J + μ I_q → Jᵀ J` as `μ → 0`.
- `foPhase_monotone`, `lmPhase_monotone`: monotonicity of early-stopping phase recursions.
- `conditional_cyclewise_descent`: conditional cycle-wise descent `L(θ^{(k+1)}) ≤ L(θ^{(k)})`.
- `conditional_multicycle_descent`: `T`-cycle descent `L(θ^{(T)}) ≤ L(θ^{(0)})`.

## Source correspondence

- `main.tex` (`arXiv:2609.37308`):
  - Lines 520-523, 533-545 (`eq:lm_system`): `lmNormalMatrix_isSymm`, `lmNormalMatrix_posDef`.
  - Lines 575-597 (`∇_{θ_poi} Φ = J_poiᵀ r`): `hasFDerivAt_reducedLeastSquaresObj`,
    `lmRhs_dotProduct`, `lmNormalMatrix_tendsto_gaussNewton`.
  - Theorem `eq:selective_objective_compatibility` (lines 640-685): `conditional_cyclewise_descent`.
  - Algorithm `alg:hybrid_fo_lm` (lines 695-806): `conditional_multicycle_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37308

open scoped Matrix

/-- Fréchet derivative of the composite reduced least-squares objective
`x ↦ (1 / 2) ‖r(x)‖₂²` at `x`. -/
theorem hasFDerivAt_reducedLeastSquaresObj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {r : E → EuclideanSpace ℝ (Fin m)}
    {J' : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {x : E} (hr : HasFDerivAt r J' x) :
    HasFDerivAt (fun z ↦ reducedLeastSquaresObj (r z)) (innerSL ℝ (r x) ∘L J') x := by
  have hnorm : HasFDerivAt (fun z ↦ ‖r z‖ ^ 2) (2 • (innerSL ℝ (r x)).comp J') x :=
    hr.norm_sq
  have hhalf : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (r x)).comp J')) x :=
    hnorm.const_smul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • (2 • (innerSL ℝ (r x)).comp J') = innerSL ℝ (r x) ∘L J' := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  rw [hsmul] at hhalf
  simpa only [reducedLeastSquaresObj_def] using hhalf

/-- Adjoint gradient identity `(Jᵀ r) ⬝ᵥ h = r ⬝ᵥ (J *ᵥ h)` connecting `lmRhs` to the directional
derivative of `(1 / 2) ‖r‖₂²`. -/
theorem lmRhs_dotProduct {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ)
    (h : Fin q → ℝ) :
    lmRhs J r ⬝ᵥ h = r ⬝ᵥ (J *ᵥ h) := by
  rw [lmRhs_apply, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- The Levenberg-Marquardt normal matrix `Jᵀ J + μ I_q` is symmetric for any `J` and `μ`. -/
theorem lmNormalMatrix_isSymm {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (μ : ℝ) :
    (lmNormalMatrix J μ).IsSymm := by
  rw [lmNormalMatrix_apply, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- For every Jacobian `J ∈ ℝ^{m × q}` and strictly positive damping parameter `μ > 0`,
the Levenberg-Marquardt normal matrix `Jᵀ J + μ I_q` is symmetric positive definite. -/
theorem lmNormalMatrix_posDef {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (lmNormalMatrix J μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨lmNormalMatrix_isSymm J μ, ?_⟩
  intro x hx
  rw [lmNormalMatrix_apply, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial]
  have hgram : 0 ≤ (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hnorm_pos : 0 < x ⬝ᵥ x := by
    rw [dotProduct]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  linarith [mul_pos hμ hnorm_pos]

/-- As the damping parameter `μ → 0`, the Levenberg-Marquardt normal matrix `Jᵀ J + μ I_q`
converges to the Gauss-Newton matrix `Jᵀ J`. -/
theorem lmNormalMatrix_tendsto_gaussNewton {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) :
    Filter.Tendsto (fun μ ↦ lmNormalMatrix J μ) (nhds 0) (nhds (Jᵀ * J)) := by
  have h : (fun μ ↦ lmNormalMatrix J μ) = fun μ ↦ Jᵀ * J + μ • (1 : Matrix (Fin q) (Fin q) ℝ) :=
    funext fun μ ↦ lmNormalMatrix_apply J μ
  rw [h]
  simpa using Filter.Tendsto.add (tendsto_const_nhds (x := Jᵀ * J))
    (Filter.Tendsto.smul (Filter.tendsto_id : Filter.Tendsto (fun μ : ℝ ↦ μ) (nhds 0) (nhds 0))
      tendsto_const_nhds)

/-- If each joint first-order update does not increase `L`, then the entire `foPhase` recursion
(with arbitrary iteration cap `tFO` and stopping predicate `stopFO`) does not increase `L`. -/
theorem foPhase_monotone {p q : ℕ} {L : ParamVec p q → ℝ}
    {foUpdate : ParamVec p q → ParamVec p q} (stopFO : ParamVec p q → Bool)
    (hstep : ∀ ϑ : ParamVec p q, L (foUpdate ϑ) ≤ L ϑ) (tFO : ℕ) (θ : ParamVec p q) :
    L (foPhase foUpdate stopFO tFO θ) ≤ L θ := by
  induction tFO generalizing θ with
  | zero =>
      simp
  | succ j ih =>
      rw [foPhase_succ]
      dsimp only
      split_ifs
      · exact hstep θ
      · exact (ih (foUpdate θ)).trans (hstep θ)

/-- If each selective Levenberg-Marquardt update does not increase `Φ` for frozen `θ̄_r`, then the
entire `lmPhase` recursion (with arbitrary `tLM` and `stopLM`) does not increase `Φ`. -/
theorem lmPhase_monotone {p q : ℕ} {Φ : EuclideanSpace ℝ (Fin q) → ℝ}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    {θrBar : EuclideanSpace ℝ (Fin p)}
    (hstep : ∀ θpoi : EuclideanSpace ℝ (Fin q), Φ (lmUpdate θrBar θpoi) ≤ Φ θpoi)
    (tLM : ℕ) (θpoi : EuclideanSpace ℝ (Fin q)) :
    Φ (lmPhase lmUpdate stopLM θrBar tLM θpoi) ≤ Φ θpoi := by
  induction tLM generalizing θpoi with
  | zero =>
      simp
  | succ j ih =>
      rw [lmPhase_succ]
      dsimp only
      split_ifs
      · exact hstep θpoi
      · exact (ih (lmUpdate θrBar θpoi)).trans (hstep θpoi)

/-- **Theorem 2.1 (Conditional cycle-wise descent)**:
If during one outer cycle of HJSO:
1. the joint phase returns `θ^{(k+1/2)}` satisfying `L(θ^{(k+1/2)}) ≤ L(θ^{(k)})`,
2. with `θ̄_r = remBlock θ^{(k+1/2)}` frozen,
   `L(θ̄_r, θ_poi) = c * Φ(r(θ̄_r, θ_poi)) + C` (`c > 0`),
3. the selective LM phase does not increase `Φ(r(θ̄_r, ·))`,
then the completed outer cycle satisfies `L(θ^{(k+1)}) ≤ L(θ^{(k)})`. -/
theorem conditional_cyclewise_descent {p q m : ℕ} {L : ParamVec p q → ℝ}
    {r : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)}
    {foUpdate : ParamVec p q → ParamVec p q} {stopFO : ParamVec p q → Bool}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool}
    {tFO tLM : ℕ} {θ : ParamVec p q}
    (hJoint : L (foPhase foUpdate stopFO tFO θ) ≤ L θ)
    (hCompat : IsSelectiveCompatible L r (remBlock (foPhase foUpdate stopFO tFO θ)))
    (hSel :
      reducedLeastSquaresObj
        (r (remBlock (foPhase foUpdate stopFO tFO θ))
          (lmPhase lmUpdate stopLM (remBlock (foPhase foUpdate stopFO tFO θ)) tLM
            (poiBlock (foPhase foUpdate stopFO tFO θ)))) ≤
      reducedLeastSquaresObj
        (r (remBlock (foPhase foUpdate stopFO tFO θ))
          (poiBlock (foPhase foUpdate stopFO tFO θ)))) :
    L (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ) ≤ L θ := by
  set θHalf := foPhase foUpdate stopFO tFO θ
  set θrBar := remBlock θHalf
  set θpoiSel := lmPhase lmUpdate stopLM θrBar tLM (poiBlock θHalf)
  rw [isSelectiveCompatible_def] at hCompat
  obtain ⟨c, C, hc, haff⟩ := hCompat
  have h1 : L (recombineBlock θrBar θpoiSel) =
      c * reducedLeastSquaresObj (r θrBar θpoiSel) + C :=
    haff θpoiSel
  have h2 : c * reducedLeastSquaresObj (r θrBar θpoiSel) + C ≤
      c * reducedLeastSquaresObj (r θrBar (poiBlock θHalf)) + C := by
    linarith [mul_le_mul_of_nonneg_left hSel hc.le]
  have h3 : c * reducedLeastSquaresObj (r θrBar (poiBlock θHalf)) + C = L θHalf := by
    rw [← haff (poiBlock θHalf), recombineBlock_remBlock_poiBlock]
  rw [hjsoCycle_def]
  change L (recombineBlock θrBar θpoiSel) ≤ L θ
  linarith

/-- Corollary of conditional cycle-wise descent when every single first-order step and every
single selective LM step is monotone non-increasing on its respective objective. -/
theorem conditional_cyclewise_descent_of_step_monotone {p q m : ℕ} {L : ParamVec p q → ℝ}
    {r : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)}
    {foUpdate : ParamVec p q → ParamVec p q} {stopFO : ParamVec p q → Bool}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool}
    (hFO : ∀ ϑ : ParamVec p q, L (foUpdate ϑ) ≤ L ϑ)
    (hCompat : ∀ θrBar : EuclideanSpace ℝ (Fin p), IsSelectiveCompatible L r θrBar)
    (hLM : ∀ (θrBar : EuclideanSpace ℝ (Fin p)) (θpoi : EuclideanSpace ℝ (Fin q)),
      reducedLeastSquaresObj (r θrBar (lmUpdate θrBar θpoi)) ≤
        reducedLeastSquaresObj (r θrBar θpoi))
    (tFO tLM : ℕ) (θ : ParamVec p q) :
    L (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ) ≤ L θ := by
  apply conditional_cyclewise_descent (r := r)
  · exact foPhase_monotone stopFO hFO tFO θ
  · exact hCompat _
  · exact lmPhase_monotone (Φ := fun θpoi ↦ reducedLeastSquaresObj (r _ θpoi))
      stopLM (hLM _) tLM _

/-- Multi-cycle descent over `T` outer cycles of HJSO (`Algorithm 1`). -/
theorem conditional_multicycle_descent {p q m : ℕ} {L : ParamVec p q → ℝ}
    {r : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)}
    {foUpdate : ParamVec p q → ParamVec p q} {stopFO : ParamVec p q → Bool}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool}
    (hFO : ∀ ϑ : ParamVec p q, L (foUpdate ϑ) ≤ L ϑ)
    (hCompat : ∀ θrBar : EuclideanSpace ℝ (Fin p), IsSelectiveCompatible L r θrBar)
    (hLM : ∀ (θrBar : EuclideanSpace ℝ (Fin p)) (θpoi : EuclideanSpace ℝ (Fin q)),
      reducedLeastSquaresObj (r θrBar (lmUpdate θrBar θpoi)) ≤
        reducedLeastSquaresObj (r θrBar θpoi))
    (tFO tLM T : ℕ) (θ₀ : ParamVec p q) :
    L (hjsoRun foUpdate stopFO lmUpdate stopLM tFO tLM T θ₀) ≤ L θ₀ := by
  induction T generalizing θ₀ with
  | zero =>
      simp
  | succ t ih =>
      rw [hjsoRun_succ]
      exact (ih _).trans
        (conditional_cyclewise_descent_of_step_monotone hFO hCompat hLM tFO tLM θ₀)

end Papers.arxiv_2609_37308
