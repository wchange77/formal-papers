module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.HessianTaylor
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2305_19448.VariableTransformation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
/-!
# Scenario-Specific LQR Terminal Ingredients and Terminal Region Radius
Formalization under standard Lean axioms of Section 4.2.1 of Zawadi Mdoe, Dinesh Krishnamoorthy,
and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`).
## Main declarations
- **Feedback, linearization, and stabilizing LQR**: `terminalFeedbackLaw`,
  `affineTerminalFeedbackLaw`, `linearizedStateMatrix`, `linearizedInputMatrix`, `closedLoopMatrix`,
  `nonlinearResidual`, `closedLoop_split`, `HasStabilizingLQRTerminalLaw`,
  `exists_nonlinearResidual_rpow_bound`, `norm_nonlinearResidual_le_of_lipschitz_hessian`.
- **Infinite-horizon LQR, spherical regions, and terminal radius**: `quadraticCost`,
  `quadraticCost_posDef_sandwich`, `lqrStageCost`, `closedLoopStageMatrix`,
  `existsUnique_posDef_isStabilizingDARE`, `HasSphericalTerminalRegions`, `maxSingularValue`,
  `terminalLambda`, `terminalRadius`, `isPositiveInvariantSet_terminalBall`,
  `quadraticCost_steinSeries_descent_of_mem_terminalBall`,
  `terminalBall_invariance_and_descent_spectral`,
  `hasSphericalTerminalRegions_and_stabilizingLQR_spectral`.
## Source correspondence & errata
- `manuscript.tex` (`arXiv:2305.19448v1`): Section 1
  (`\label{eq:uncertainNLsystem}`, lines 290–299) and Section 4.2.1
  (`\label{sec:terminalingredientsrobusthorizon}`,
  lines 435–488). Equation `\eqref{eq:cf}` requires $1 < q_r$, $0 < M_r$, $0 \le \bar{\sigma}_r$,
  $\bar{\sigma}_r < 1$, and $0 < \epsilon_{LQ} < \underline{\lambda}_{W_r}$ ($q_r = 2$ for $C^2$).
-/
public section
open Filter Set
open scoped Topology InnerProductSpace Matrix BigOperators
namespace Papers.arxiv_2305_19448
open Dynamics Matrix
/-! ## Section 4.2.1: Feedback Laws, Linearization Split, and Stabilizing LQR Assumption -/
section FeedbackAndLinearization
variable {Q : Type*} {nx nu nd : ℕ}
/-- Linear terminal state-feedback control law $\kappa_f(x) = -K x$. -/
noncomputable def terminalFeedbackLaw (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) := -K.toEuclideanLin x
/-- Definitional unfolding of `terminalFeedbackLaw`. -/
theorem terminalFeedbackLaw_def (K : Matrix (Fin nu) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    terminalFeedbackLaw K x = -K.toEuclideanLin x := by rfl
/-- `terminalFeedbackLaw` maps `0` to `0`. -/
@[simp, grind =] lemma terminalFeedbackLaw_zero (K : Matrix (Fin nu) (Fin nx) ℝ) :
    terminalFeedbackLaw K 0 = 0 := by simp [terminalFeedbackLaw_def]
/-- Coordinate representation of `terminalFeedbackLaw` via `Matrix.mulVec`. -/
@[simp, grind =] lemma terminalFeedbackLaw_ofLp (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : (terminalFeedbackLaw K x).ofLp = -(K *ᵥ x.ofLp) := by
  simp [terminalFeedbackLaw_def, toEuclideanLin, toLpLin_apply]
/-- Affine local terminal state-feedback control law $h_f^r(x) = u_f^r - K_r x$ around `uEq`. -/
noncomputable def affineTerminalFeedbackLaw (uEq : EuclideanSpace ℝ (Fin nu))
    (K : Matrix (Fin nu) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nu) := uEq + terminalFeedbackLaw K x
/-- Definitional unfolding of `affineTerminalFeedbackLaw`. -/
theorem affineTerminalFeedbackLaw_def (uEq : EuclideanSpace ℝ (Fin nu))
    (K : Matrix (Fin nu) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    affineTerminalFeedbackLaw uEq K x = uEq + terminalFeedbackLaw K x := by rfl
/-- Subtraction representation $h_f^r(x) = u_f^r - K_r x$ of `affineTerminalFeedbackLaw`. -/
theorem affineTerminalFeedbackLaw_eq_sub (uEq : EuclideanSpace ℝ (Fin nu))
    (K : Matrix (Fin nu) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    affineTerminalFeedbackLaw uEq K x = uEq - K.toEuclideanLin x := by
  rw [affineTerminalFeedbackLaw_def, terminalFeedbackLaw_def, sub_eq_add_neg]
/-- At `uEq = 0`, `affineTerminalFeedbackLaw` reduces to `terminalFeedbackLaw`. -/
@[simp, grind =] lemma affineTerminalFeedbackLaw_zero_left (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : affineTerminalFeedbackLaw 0 K x = terminalFeedbackLaw K x :=
  by simp [affineTerminalFeedbackLaw_def]
/-- At `x = 0`, `affineTerminalFeedbackLaw` evaluates to `uEq`. -/
@[simp, grind =] lemma affineTerminalFeedbackLaw_zero_right (uEq : EuclideanSpace ℝ (Fin nu))
    (K : Matrix (Fin nu) (Fin nx) ℝ) : affineTerminalFeedbackLaw uEq K 0 = uEq := by
  simp [affineTerminalFeedbackLaw_def]
section LinearizationSplit
variable (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx))
/-- `transformedDynamics` under `terminalFeedbackLaw K x` applies `affineTerminalFeedbackLaw`. -/
theorem transformedDynamics_terminalFeedbackLaw (xEq : EuclideanSpace ℝ (Fin nx))
    (uEq : EuclideanSpace ℝ (Fin nu)) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (d : EuclideanSpace ℝ (Fin nd)) :
    transformedDynamics f xEq uEq x (terminalFeedbackLaw K x) d =
      f (x + xEq) (affineTerminalFeedbackLaw uEq K x) d - xEq := by
  rw [transformedDynamics_apply, affineTerminalFeedbackLaw_def, add_comm uEq]
/-- Linearized state matrix $A_r = D_x f(0, 0, d) \in M_{n_x}(\mathbb{R})$ at the origin. -/
noncomputable def linearizedStateMatrix (d : EuclideanSpace ℝ (Fin nd)) : Matrix (Fin nx) (Fin nx) ℝ
    := toEuclideanLin.symm (fderiv ℝ (fun x ↦ f x 0 d) 0).toLinearMap
/-- Definitional unfolding of `linearizedStateMatrix`. -/
theorem linearizedStateMatrix_def (d : EuclideanSpace ℝ (Fin nd)) : linearizedStateMatrix f d =
    toEuclideanLin.symm (fderiv ℝ (fun x ↦ f x 0 d) 0).toLinearMap := by rfl
/-- Action of `linearizedStateMatrix` on `EuclideanSpace` equals `fderiv` in the state argument. -/
@[simp, grind =] lemma toEuclideanLin_linearizedStateMatrix (d : EuclideanSpace ℝ (Fin nd))
    (x : EuclideanSpace ℝ (Fin nx)) :
    (linearizedStateMatrix f d).toEuclideanLin x = fderiv ℝ (fun z ↦ f z 0 d) 0 x := by
  rw [linearizedStateMatrix_def, toEuclideanLin.apply_symm_apply]; rfl
/-- Linearized input matrix $B_r = D_u f(0, 0, d) \in M_{n_x \times n_u}(\mathbb{R})$ at `0`. -/
noncomputable def linearizedInputMatrix (d : EuclideanSpace ℝ (Fin nd)) : Matrix (Fin nx) (Fin nu) ℝ
    := toEuclideanLin.symm (fderiv ℝ (fun u ↦ f 0 u d) 0).toLinearMap
/-- Definitional unfolding of `linearizedInputMatrix`. -/
theorem linearizedInputMatrix_def (d : EuclideanSpace ℝ (Fin nd)) : linearizedInputMatrix f d =
    toEuclideanLin.symm (fderiv ℝ (fun u ↦ f 0 u d) 0).toLinearMap := by rfl
/-- Action of `linearizedInputMatrix` on `EuclideanSpace` equals `fderiv` in the input argument. -/
@[simp, grind =] lemma toEuclideanLin_linearizedInputMatrix (d : EuclideanSpace ℝ (Fin nd))
    (u : EuclideanSpace ℝ (Fin nu)) :
    (linearizedInputMatrix f d).toEuclideanLin u = fderiv ℝ (fun v ↦ f 0 v d) 0 u := by
  rw [linearizedInputMatrix_def, toEuclideanLin.apply_symm_apply]; rfl
/-- Closed-loop linearized transition matrix $A_{K_r} = A_r - B_r K_r$. -/
noncomputable def closedLoopMatrix (d : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  linearizedStateMatrix f d - linearizedInputMatrix f d * K
/-- Definitional unfolding of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def (d : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin nu) (Fin nx) ℝ) :
    closedLoopMatrix f d K = linearizedStateMatrix f d - linearizedInputMatrix f d * K := by rfl
/-- Nonlinear linearization residual $\phi(x, u, d) = f(x, u, d) - (A_r x + B_r u)$. -/
noncomputable def nonlinearResidual (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (d : EuclideanSpace ℝ (Fin nd)) : EuclideanSpace ℝ (Fin nx) :=
  f x u d - ((linearizedStateMatrix f d).toEuclideanLin x +
    (linearizedInputMatrix f d).toEuclideanLin u)
/-- Definitional unfolding of `nonlinearResidual`. -/
theorem nonlinearResidual_def (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (d : EuclideanSpace ℝ (Fin nd)) : nonlinearResidual f x u d = f x u d -
      ((linearizedStateMatrix f d).toEuclideanLin x +
        (linearizedInputMatrix f d).toEuclideanLin u) := by rfl
/-- At `(x, u) = (0, 0)`, `nonlinearResidual` evaluates to `f 0 0 d`. -/
@[simp, grind =] lemma nonlinearResidual_zero (d : EuclideanSpace ℝ (Fin nd)) :
    nonlinearResidual f 0 0 d = f 0 0 d := by simp [nonlinearResidual_def]
/-- Exact closed-loop decomposition $f(x, -K x, d) = A_K x + \phi(x, -K x, d)$. -/
theorem closedLoop_split (d : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : f x (terminalFeedbackLaw K x) d =
      (closedLoopMatrix f d K).toEuclideanLin x +
        nonlinearResidual f x (terminalFeedbackLaw K x) d := by
  rw [closedLoopMatrix_def, nonlinearResidual_def]; ext i
  simp [terminalFeedbackLaw_def, toEuclideanLin, toLpLin_apply, mulVec_neg]; ring
/-- Scenario-indexed stabilizing LQR terminal law condition across `r : Q`. -/
def HasStabilizingLQRTerminalLaw (d : Q → EuclideanSpace ℝ (Fin nd))
    (uEq : Q → EuclideanSpace ℝ (Fin nu)) (K : Q → Matrix (Fin nu) (Fin nx) ℝ)
    (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) : Prop := ∀ r : Q,
  (closedLoopMatrix f (d r) (K r)).IsSchurStable ∧
    ∀ x ∈ Xf r, f x (affineTerminalFeedbackLaw (uEq r) (K r) x) (d r) ∈ Xf r
/-- Definitional unfolding of `HasStabilizingLQRTerminalLaw`. -/
theorem hasStabilizingLQRTerminalLaw_def (d : Q → EuclideanSpace ℝ (Fin nd))
    (uEq : Q → EuclideanSpace ℝ (Fin nu)) (K : Q → Matrix (Fin nu) (Fin nx) ℝ)
    (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) : HasStabilizingLQRTerminalLaw f d uEq K Xf =
      (∀ r : Q, (closedLoopMatrix f (d r) (K r)).IsSchurStable ∧
        ∀ x ∈ Xf r, f x (affineTerminalFeedbackLaw (uEq r) (K r) x) (d r) ∈ Xf r) := by rfl
end LinearizationSplit
variable {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)}
  {d : Q → EuclideanSpace ℝ (Fin nd)} {K : Q → Matrix (Fin nu) (Fin nx) ℝ}
  {Xf : Q → Set (EuclideanSpace ℝ (Fin nx))}
/-- Equivalence characterization of `HasStabilizingLQRTerminalLaw`. -/
@[simp, grind =] lemma hasStabilizingLQRTerminalLaw_iff {uEq : Q → EuclideanSpace ℝ (Fin nu)} :
    HasStabilizingLQRTerminalLaw f d uEq K Xf ↔ ∀ r : Q,
      (closedLoopMatrix f (d r) (K r)).IsSchurStable ∧
        ∀ x ∈ Xf r, f x (affineTerminalFeedbackLaw (uEq r) (K r) x) (d r) ∈ Xf r := by rfl
/-- Specialization of `HasStabilizingLQRTerminalLaw` at zero reference input `uEq = 0`. -/
theorem hasStabilizingLQRTerminalLaw_zero_iff : HasStabilizingLQRTerminalLaw f d 0 K Xf ↔
    ∀ r : Q, (closedLoopMatrix f (d r) (K r)).IsSchurStable ∧
      ∀ x ∈ Xf r, f x (terminalFeedbackLaw (K r) x) (d r) ∈ Xf r := by simp
end FeedbackAndLinearization
/-! ## Linearization Calculus and Taylor Remainder Error Bounds -/
section LinearizationCalculus
variable {nx nu nd : ℕ} {d : EuclideanSpace ℝ (Fin nd)}
  {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)}
private lemma hasFDerivAt_closedLoop_zero (K : Matrix (Fin nu) (Fin nx) ℝ) (hf : DifferentiableAt ℝ
    (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d) (0, 0)) :
    HasFDerivAt (fun z ↦ f z (terminalFeedbackLaw K z) d)
      (closedLoopMatrix f d K).toEuclideanLin.toContinuousLinearMap 0 := by
  let Ex := EuclideanSpace ℝ (Fin nx); let Eu := EuclideanSpace ℝ (Fin nu)
  let F : Ex × Eu → Ex := fun p ↦ f p.1 p.2 d; let D : Ex × Eu →L[ℝ] Ex := fderiv ℝ F (0, 0)
  have hx : HasFDerivAt (fun z : Ex ↦ f z 0 d) (D.comp (.inl ℝ Ex Eu)) 0 := by
    simpa [F, Function.comp_def] using
      hf.hasFDerivAt.comp (0 : Ex) (ContinuousLinearMap.inl ℝ Ex Eu).hasFDerivAt
  have hu : HasFDerivAt (fun v : Eu ↦ f 0 v d) (D.comp (.inr ℝ Ex Eu)) 0 := by
    simpa [F, Function.comp_def] using
      hf.hasFDerivAt.comp (0 : Eu) (ContinuousLinearMap.inr ℝ Ex Eu).hasFDerivAt
  let Φ : Ex →L[ℝ] Ex × Eu := (ContinuousLinearMap.id ℝ Ex).prod
    (-K.toEuclideanLin.toContinuousLinearMap)
  have hfΦ : HasFDerivAt F D (Φ 0) := by rw [show Φ 0 = (0, 0) by simp [Φ]]; exact hf.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Ex ↦ f z (terminalFeedbackLaw K z) d) (D.comp Φ) 0 := by
    simpa [F, Φ, terminalFeedbackLaw_def, Function.comp_def] using hfΦ.comp (0 : Ex) Φ.hasFDerivAt
  refine hcomp.congr_fderiv ?_; ext z i; refine congrArg (fun v : Ex ↦ v i) ?_
  calc D.comp Φ z = D (z, 0) + D (0, -K.toEuclideanLin z) := by
        change D (z, -K.toEuclideanLin z) = _
        rw [show (z, -K.toEuclideanLin z) = (z, (0 : Eu)) + ((0 : Ex), -K.toEuclideanLin z) by simp,
          map_add]
    _ = fderiv ℝ (fun w ↦ f w 0 d) 0 z + fderiv ℝ (fun v ↦ f 0 v d) 0 (-K.toEuclideanLin z) := by
        rw [hx.fderiv, hu.fderiv]; rfl
    _ = (closedLoopMatrix f d K).toEuclideanLin z := by
        rw [← toEuclideanLin_linearizedStateMatrix, ← toEuclideanLin_linearizedInputMatrix,
          ← terminalFeedbackLaw_def, closedLoopMatrix_def]
        ext j; simp [toEuclideanLin, toLpLin_apply, mulVec_neg, sub_eq_add_neg]
/-- Fréchet derivative of $z \mapsto f(z, -K z, d)$ at `0` equals `closedLoopMatrix f d K`. -/
theorem fderiv_closedLoop_zero (K : Matrix (Fin nu) (Fin nx) ℝ) (hf : DifferentiableAt ℝ
    (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d) (0, 0)) :
    fderiv ℝ (fun z ↦ f z (terminalFeedbackLaw K z) d) 0 =
      (closedLoopMatrix f d K).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_closedLoop_zero K hf).fderiv
/-- Closed-loop `nonlinearResidual` coincides with `Convex.taylorRemainder` at `0` when
$f(0, 0, d) = 0$. -/
theorem nonlinearResidual_eq_taylorRemainder (K : Matrix (Fin nu) (Fin nx) ℝ) (hf : DifferentiableAt
    ℝ (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d) (0, 0))
    (hf0 : f 0 0 d = 0) (x : EuclideanSpace ℝ (Fin nx)) :
    nonlinearResidual f x (terminalFeedbackLaw K x) d =
      Convex.taylorRemainder (fun z ↦ f z (terminalFeedbackLaw K z) d) x 0 := by
  rw [(hasFDerivAt_closedLoop_zero K hf).taylorRemainder_eq, sub_zero, terminalFeedbackLaw_zero,
    hf0, sub_zero, nonlinearResidual_def, closedLoopMatrix_def]
  ext i; simp [terminalFeedbackLaw_def, toEuclideanLin, toLpLin_apply, mulVec_neg]; ring
/-- Quadratic bound `(L / 2) * ‖x‖ ^ 2` on `nonlinearResidual` from a segment Hessian bound `L`. -/
theorem norm_nonlinearResidual_le_of_hessian_bound (K : Matrix (Fin nu) (Fin nx) ℝ) (hf : ContDiff ℝ
    2 (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d))
    (hf0 : f 0 0 d = 0) {x : EuclideanSpace ℝ (Fin nx)} {L : ℝ} (hL : ∀ z ∈ segment ℝ 0 x,
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ f w (terminalFeedbackLaw K w) d)) z‖ ≤ L) :
    ‖nonlinearResidual f x (terminalFeedbackLaw K x) d‖ ≤ (L / 2) * ‖x‖ ^ 2 := by
  rw [nonlinearResidual_eq_taylorRemainder K (hf.differentiable (by norm_num) (0, 0)) hf0 x]
  have hg : ContDiff ℝ 2 (fun z ↦ f z (terminalFeedbackLaw K z) d) :=
    hf.comp ((ContinuousLinearMap.id ℝ _).prod (-K.toEuclideanLin.toContinuousLinearMap)).contDiff
  simpa only [sub_zero] using
    Convex.norm_taylorRemainder_le_of_segment isOpen_univ hg.contDiffOn (subset_univ _) hL
/-- Constants $M > 0$ and $q = 2 > 1$ bounding `nonlinearResidual` on any bounded state set `X`. -/
theorem exists_nonlinearResidual_rpow_bound (K : Matrix (Fin nu) (Fin nx) ℝ) (hf : ContDiff ℝ 2
    (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d))
    (hf0 : f 0 0 d = 0) {X : Set (EuclideanSpace ℝ (Fin nx))} (hX : Bornology.IsBounded X) :
    ∃ M : ℝ, 0 < M ∧ ∃ q : ℝ, 1 < q ∧ q = 2 ∧
      ∀ x ∈ X, ‖nonlinearResidual f x (terminalFeedbackLaw K x) d‖ ≤ M * (‖x‖ : ℝ) ^ q := by
  obtain ⟨R₀, hR₀⟩ := hX.subset_closedBall (0 : EuclideanSpace ℝ (Fin nx))
  let R : ℝ := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hXR : X ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hg : ContDiff ℝ 2 (fun z ↦ f z (terminalFeedbackLaw K z) d) :=
    hf.comp ((ContinuousLinearMap.id ℝ _).prod (-K.toEuclideanLin.toContinuousLinearMap)).contDiff
  have hcontH : Continuous (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun w ↦ f w (terminalFeedbackLaw K w) d))
      z‖) := (((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuous).norm
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nx)) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR_nn⟩ hcontH.continuousOn
  let M : ℝ := max (‖fderiv ℝ (fderiv ℝ (fun w ↦ f w (terminalFeedbackLaw K w) d)) z₀‖ / 2) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), 2, one_lt_two, rfl, fun x hx ↦ ?_⟩
  have hseg := (convex_closedBall (0 : EuclideanSpace ℝ (Fin nx)) R).segment_subset
    (Metric.mem_closedBall_self hR_nn) (hXR hx); rw [Real.rpow_two]
  exact (norm_nonlinearResidual_le_of_hessian_bound K hf hf0 fun z hz ↦ hz₀ (hseg hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
/-- Quadratic bound on `nonlinearResidual` on `Metric.closedBall 0 R` under `L_H`-Lipschitz D²f. -/
theorem norm_nonlinearResidual_le_of_lipschitz_hessian (K : Matrix (Fin nu) (Fin nx) ℝ) (hf :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ f p.1 p.2 d))
    (hf0 : f 0 0 d = 0) {L_H : NNReal}
    (hlip : LipschitzWith L_H (fderiv ℝ (fderiv ℝ (fun z ↦ f z (terminalFeedbackLaw K z) d))))
    {R : ℝ} {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ Metric.closedBall 0 R) :
    ‖nonlinearResidual f x (terminalFeedbackLaw K x) d‖ ≤ ((‖fderiv ℝ (fderiv ℝ (fun z ↦
      f z (terminalFeedbackLaw K z) d)) 0‖ + (L_H : ℝ) * R) / 2) * ‖x‖ ^ 2 := by
  have hseg := (convex_closedBall (0 : EuclideanSpace ℝ (Fin nx)) R).segment_subset
    (Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hx))) hx
  refine norm_nonlinearResidual_le_of_hessian_bound K hf hf0 fun z hz ↦ ?_
  let H := fderiv ℝ (fderiv ℝ (fun w ↦ f w (terminalFeedbackLaw K w) d))
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hseg hz
  have hdist : ‖H z - H 0‖ ≤ (L_H : ℝ) * ‖z‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul z 0
  exact (by abel_nf : ‖H z‖ = ‖H 0 + (H z - H 0)‖).trans_le ((norm_add_le _ _).trans
    (add_le_add_right (hdist.trans (mul_le_mul_of_nonneg_left hzR L_H.coe_nonneg)) _))
end LinearizationCalculus
/-! ## Infinite-Horizon LQR Cost and Stabilizing Algebraic Riccati Equation -/
section InfiniteHorizonLQR
variable {nx nu : ℕ}
/-- Quadratic cost functional $x^\top P x = \langle x, P x \rangle_{\mathbb{R}}$. -/
noncomputable def quadraticCost {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪x, P.toEuclideanLin x⟫_ℝ
/-- Definitional unfolding of `quadraticCost`. -/
theorem quadraticCost_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticCost P x = ⟪x, P.toEuclideanLin x⟫_ℝ := by rfl
/-- Dot-product representation `x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)` of `quadraticCost P x`. -/
theorem quadraticCost_eq_dotProduct {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadraticCost P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  simp only [quadraticCost_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin,
    toLpLin_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- `quadraticCost` vanishes at `0`. -/
@[simp, grind =] lemma quadraticCost_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadraticCost P 0 = 0 := by simp [quadraticCost_def]
/-- Rayleigh quotient sandwich `c_lo * ‖x‖ ^ 2 ≤ quadraticCost P x ≤ c_hi * ‖x‖ ^ 2` (`P ≻ 0`). -/
theorem quadraticCost_posDef_sandwich [NeZero nx] {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ ∀ x : EuclideanSpace ℝ (Fin nx),
      c_lo * ‖x‖ ^ 2 ≤ quadraticCost P x ∧ quadraticCost P x ≤ c_hi * ‖x‖ ^ 2 := by
  let idxLo : Fin (Fintype.card (Fin nx)) := ⟨Fintype.card (Fin nx) - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlo : 0 < hP.isHermitian.eigenvalues₀ idxLo := by
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hP.isHermitian idxLo]
    exact hP.eigenvalues_pos _
  exact ⟨_, hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩, hlo,
    hP.isHermitian.eigenvalues₀_antitone (Fin.zero_le _), fun x ↦ by
      rw [quadraticCost_def]; exact hP.isHermitian.rayleigh_sandwich_toEuclideanLin x⟩
/-- Quadratic LQR stage cost $\ell_{\mathrm{LQR}}(x, u) = x^\top Q x + u^\top R u$. -/
noncomputable def lqrStageCost (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) : ℝ :=
  quadraticCost Q x + quadraticCost R u
/-- Definitional unfolding of `lqrStageCost`. -/
theorem lqrStageCost_def (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) :
    lqrStageCost Q R x u = quadraticCost Q x + quadraticCost R u := by rfl
/-- `lqrStageCost` vanishes at `(0, 0)`. -/
@[simp, grind =] lemma lqrStageCost_zero (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) : lqrStageCost Q R 0 0 = 0 := by simp [lqrStageCost_def]
/-- Closed-loop state-feedback weight matrix $W_r := Q + K_r^\top R K_r$. -/
def closedLoopStageMatrix (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ := Q + Kᵀ * R * K
/-- Definitional unfolding of `closedLoopStageMatrix`. -/
theorem closedLoopStageMatrix_def (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) : closedLoopStageMatrix Q R K = Q + Kᵀ * R * K := by rfl
/-- Closed-loop `lqrStageCost` under `terminalFeedbackLaw K` equals `quadraticCost` of `W_r`. -/
@[simp, grind =] lemma lqrStageCost_terminalFeedbackLaw (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : lqrStageCost Q R x (terminalFeedbackLaw K x) =
      quadraticCost (closedLoopStageMatrix Q R K) x := by
  rw [lqrStageCost_def, terminalFeedbackLaw_def, closedLoopStageMatrix_def,
    quadraticCost_eq_dotProduct, quadraticCost_eq_dotProduct, quadraticCost_eq_dotProduct,
    add_mulVec, dotProduct_add]; congr 1; simp only [← quadraticCost_eq_dotProduct,
    quadraticCost_def, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    inner_toEuclideanLin_toEuclideanLin, conjTranspose_eq_transpose_of_trivial]
/-- Positive semidefiniteness of `closedLoopStageMatrix Q R K` when $Q \succeq 0, R \succeq 0$. -/
theorem posSemidef_closedLoopStageMatrix {Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix (Fin nu) (Fin nx) ℝ) : (closedLoopStageMatrix Q R K).PosSemidef := by
  rw [closedLoopStageMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hQ.add (hR.conjTranspose_mul_mul_same K)
/-- Positive definiteness of `closedLoopStageMatrix Q R K` when $Q \succ 0$ and $R \succeq 0$. -/
theorem posDef_closedLoopStageMatrix {Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    (K : Matrix (Fin nu) (Fin nx) ℝ) : (closedLoopStageMatrix Q R K).PosDef := by
  rw [closedLoopStageMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hQ.add_posSemidef (hR.conjTranspose_mul_mul_same K)
private lemma exists_transpose_mul_self_and_isUnit_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : ∃ C : Matrix (Fin n) (Fin n) ℝ, Cᵀ * C = Q ∧ IsUnit C := by
  let U : Matrix (Fin n) (Fin n) ℝ := hQ.isHermitian.eigenvectorUnitary
  have hUmem : U ∈ unitaryGroup (Fin n) ℝ := hQ.isHermitian.eigenvectorUnitary.2
  have hstar : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ √(hQ.isHermitian.eigenvalues i)
  refine ⟨D * Uᵀ, ?_, ?_⟩
  · have hD2 : D * D = diagonal hQ.isHermitian.eigenvalues := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hQ.eigenvalues_pos i).le)
    rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D D Uᵀ, hD2]; conv_rhs => rw [hQ.isHermitian.spectral_theorem]
    simp only [U, Unitary.conjStarAlgAut_apply, hstar, Matrix.mul_assoc]; rfl
  · have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr <| by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hQ.eigenvalues_pos i)).ne'
    exact ((isUnit_iff_isUnit_det D).mpr hDdet).mul ⟨⟨Uᵀ, U,
      by simpa only [hstar] using mem_unitaryGroup_iff'.mp hUmem,
      by simpa only [hstar] using mem_unitaryGroup_iff.mp hUmem⟩, rfl⟩
/-- Existence, uniqueness, and positive definiteness of the stabilizing DARE matrix $P \succ 0$. -/
theorem existsUnique_posDef_isStabilizingDARE {A Q : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosDef)
    (hR : R.PosDef) (hstab : IsStabilizable A B) :
    (∃! P : Matrix (Fin nx) (Fin nx) ℝ, IsStabilizingDARE A B Q R P) ∧
      ∀ P : Matrix (Fin nx) (Fin nx) ℝ, IsStabilizingDARE A B Q R P → P.PosDef := by
  obtain ⟨C, hCQ, hCunit⟩ := exists_transpose_mul_self_and_isUnit_of_posDef hQ
  have hdet : IsDetectable A C := isDetectable_iff.mpr ⟨A * C⁻¹, by
    rw [Matrix.mul_assoc, nonsing_inv_mul C ((isUnit_iff_isUnit_det C).mp hCunit),
      Matrix.mul_one, sub_self]; exact isSchurStable_zero⟩
  refine ⟨hCQ ▸ existsUnique_isStabilizingDARE hR hstab hdet, fun _ hP ↦ ?_⟩
  obtain ⟨hP_psd, hdare, hst⟩ := isStabilizingDARE_iff.mp hP
  rw [hst.eq_steinSeries_of_steinLinearMap_eq
    (steinLinearMap_of_dare hQ.posSemidef hR hP_psd hdare)]
  exact hst.posDef_steinSeries (posDef_closedLoopStageMatrix hQ hR.posSemidef _)
/-- Infinite-horizon LQR cost identity under `lqrGain A B R P`. -/
theorem quadraticCost_eq_tsum_lqrStageCost {A Q P : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) (x : EuclideanSpace ℝ (Fin nx)) :
    let K := lqrGain A B R P; let AK := A - B * K
    quadraticCost P x = ∑' i : ℕ, lqrStageCost Q R ((AK ^ i).toEuclideanLin x)
      (terminalFeedbackLaw K ((AK ^ i).toEuclideanLin x)) := by
  intro K AK
  rw [quadraticCost_eq_dotProduct, ← tsum_stageCost_of_isStabilizingDARE hQ hR hP x.ofLp]
  exact tsum_congr fun _ ↦ by simp only [lqrStageCost_def, quadraticCost_eq_dotProduct,
    terminalFeedbackLaw_ofLp, toEuclideanLin, toLpLin_apply]; rfl
/-- Infinite-horizon LQR optimality lower bound over asymptotically vanishing trajectories. -/
theorem quadraticCost_le_tsum_lqrStageCost {A Q P : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    (hP : IsStabilizingDARE A B Q R P) {x : EuclideanSpace ℝ (Fin nx)}
    {ν : ℕ → EuclideanSpace ℝ (Fin nu)}
    (hx_lim : Tendsto (controlTrajectory A B x.ofLp (fun i ↦ (ν i).ofLp)) atTop (𝓝 0))
    (hsum : Summable fun i ↦ lqrStageCost Q R
      (WithLp.toLp 2 (controlTrajectory A B x.ofLp (fun j ↦ (ν j).ofLp) i)) (ν i)) :
    quadraticCost P x ≤ ∑' i : ℕ, lqrStageCost Q R
      (WithLp.toLp 2 (controlTrajectory A B x.ofLp (fun j ↦ (ν j).ofLp) i)) (ν i) := by
  rw [quadraticCost_eq_dotProduct]
  have hsum' : Summable fun i ↦ controlTrajectory A B x.ofLp (fun j ↦ (ν j).ofLp) i ⬝ᵥ
      (Q *ᵥ controlTrajectory A B x.ofLp (fun j ↦ (ν j).ofLp) i) +
      (ν i).ofLp ⬝ᵥ (R *ᵥ (ν i).ofLp) :=
    hsum.congr fun i ↦ by simp [lqrStageCost_def, quadraticCost_eq_dotProduct]
  exact (le_tsum_stageCost_of_isStabilizingDARE hR hP hx_lim hsum').trans_eq
    (tsum_congr fun i ↦ by simp [lqrStageCost_def, quadraticCost_eq_dotProduct])
end InfiniteHorizonLQR
/-! ## Spherical Terminal Regions and Terminal Region Radius Analysis -/
section SphericalRegions
variable {Q : Type*} {nx : ℕ}
/-- Spherical terminal-region condition `0 < cf r ∧ Xf r = {z | ‖z - xEq r‖ ≤ cf r}`. -/
def HasSphericalTerminalRegions (xEq : Q → EuclideanSpace ℝ (Fin nx)) (cf : Q → ℝ)
    (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  ∀ r : Q, 0 < cf r ∧ Xf r = {z | ‖z - xEq r‖ ≤ cf r}
/-- Definitional unfolding of `HasSphericalTerminalRegions`. -/
theorem hasSphericalTerminalRegions_def (xEq : Q → EuclideanSpace ℝ (Fin nx)) (cf : Q → ℝ)
    (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) : HasSphericalTerminalRegions xEq cf Xf =
      (∀ r : Q, 0 < cf r ∧ Xf r = {z | ‖z - xEq r‖ ≤ cf r}) := by rfl
/-- Equivalence characterization of `HasSphericalTerminalRegions`. -/
@[simp, grind =] lemma hasSphericalTerminalRegions_iff {xEq : Q → EuclideanSpace ℝ (Fin nx)}
    {cf : Q → ℝ} {Xf : Q → Set (EuclideanSpace ℝ (Fin nx))} :
    HasSphericalTerminalRegions xEq cf Xf ↔
      ∀ r : Q, 0 < cf r ∧ Xf r = {z | ‖z - xEq r‖ ≤ cf r} := by rfl
/-- Under `HasSphericalTerminalRegions`, each `Xf r` equals `Metric.closedBall (xEq r) (cf r)`. -/
theorem HasSphericalTerminalRegions.eq_closedBall {xEq : Q → EuclideanSpace ℝ (Fin nx)} {cf : Q → ℝ}
    {Xf : Q → Set (EuclideanSpace ℝ (Fin nx))} (h : HasSphericalTerminalRegions xEq cf Xf) (r : Q) :
    Xf r = Metric.closedBall (xEq r) (cf r) := by
  rw [(h r).2]; ext z; simp [Metric.mem_closedBall, dist_eq_norm]
/-- At `xEq r = 0`, `HasSphericalTerminalRegions` gives `Xf r = Metric.closedBall 0 (cf r)`. -/
theorem HasSphericalTerminalRegions.eq_closedBall_zero {xEq : Q → EuclideanSpace ℝ (Fin nx)}
    {cf : Q → ℝ} {Xf : Q → Set (EuclideanSpace ℝ (Fin nx))}
    (h : HasSphericalTerminalRegions xEq cf Xf) {r : Q} (hx : xEq r = 0) :
    Xf r = Metric.closedBall 0 (cf r) := by rw [h.eq_closedBall r, hx]
/-- Characterization of `HasSphericalTerminalRegions` around the origin `xEq = 0`. -/
theorem hasSphericalTerminalRegions_zero_iff {cf : Q → ℝ}
    {Xf : Q → Set (EuclideanSpace ℝ (Fin nx))} : HasSphericalTerminalRegions 0 cf Xf ↔
      ∀ r : Q, 0 < cf r ∧ Xf r = Metric.closedBall 0 (cf r) := by
  rw [hasSphericalTerminalRegions_iff]; refine forall_congr' fun r ↦ and_congr_right fun _ ↦ ?_
  rw [Pi.zero_apply, show ({z : EuclideanSpace ℝ (Fin nx) | ‖z - 0‖ ≤ cf r} : Set _) =
    Metric.closedBall 0 (cf r) by ext z; simp [Metric.mem_closedBall, dist_zero_right]]
end SphericalRegions
section TerminalRadiusAndLemma2
variable {nx nu nd : ℕ} {d : EuclideanSpace ℝ (Fin nd)} {K : Matrix (Fin nu) (Fin nx) ℝ}
  {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)} {σBar lamMinW lamMaxW εLQ M q : ℝ}
/-- Leading singular value $\bar{\sigma}(A)$ of $A \in M_{n_x}(\mathbb{R})$ (`nx > 0`). -/
noncomputable def maxSingularValue [NeZero nx] (A : Matrix (Fin nx) (Fin nx) ℝ) : ℝ :=
  (canonicalThinSVD A).s ⟨0, by simp [NeZero.pos nx]⟩
/-- Definitional unfolding of `maxSingularValue`. -/
theorem maxSingularValue_def [NeZero nx] (A : Matrix (Fin nx) (Fin nx) ℝ) :
    maxSingularValue A = (canonicalThinSVD A).s ⟨0, by simp [NeZero.pos nx]⟩ := by rfl
/-- Exact equality between `maxSingularValue A` and the Euclidean operator norm of `A`. -/
@[simp, grind =] theorem maxSingularValue_eq_opNorm [NeZero nx] (A : Matrix (Fin nx) (Fin nx) ℝ) :
    maxSingularValue A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [maxSingularValue_def]; exact (isOrderedThinSVD_canonicalThinSVD A
    ).singularValues_zero_eq_l2_opNorm (by simp [NeZero.pos nx])
private lemma maxSingularValue_nonneg [NeZero nx] (A : Matrix (Fin nx) (Fin nx) ℝ) :
    0 ≤ maxSingularValue A := by rw [maxSingularValue_eq_opNorm]; exact norm_nonneg _
private lemma norm_toEuclideanLin_le_maxSingularValue [NeZero nx] (A : Matrix (Fin nx) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : ‖A.toEuclideanLin x‖ ≤ maxSingularValue A * ‖x‖ := by
  rw [maxSingularValue_eq_opNorm]; exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
private lemma norm_pow_toEuclideanLin_le {A : Matrix (Fin nx) (Fin nx) ℝ} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hA : ∀ v : EuclideanSpace ℝ (Fin nx), ‖A.toEuclideanLin v‖ ≤ σ * ‖v‖) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin nx)) : ‖(A ^ k).toEuclideanLin v‖ ≤ σ ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (A ^ (k + 1)).toEuclideanLin v = A.toEuclideanLin ((A ^ k).toEuclideanLin v) by
      ext i; simp [pow_succ', toEuclideanLin, toLpLin_apply], pow_succ']
    exact (hA _).trans ((mul_le_mul_of_nonneg_left ih hσ0).trans_eq (mul_assoc _ _ _).symm)
private lemma norm_transpose_toEuclideanLin_le {B : Matrix (Fin nx) (Fin nx) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hB : ∀ v : EuclideanSpace ℝ (Fin nx), ‖B.toEuclideanLin v‖ ≤ c * ‖v‖)
    (y : EuclideanSpace ℝ (Fin nx)) : ‖Bᵀ.toEuclideanLin y‖ ≤ c * ‖y‖ := by
  by_cases hz0 : ‖Bᵀ.toEuclideanLin y‖ = 0
  · rw [hz0]; exact mul_nonneg hc (norm_nonneg y)
  · have hzpos : 0 < ‖Bᵀ.toEuclideanLin y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hinner : ⟪Bᵀ.toEuclideanLin y, Bᵀ.toEuclideanLin y⟫_ℝ =
        ⟪y, B.toEuclideanLin (Bᵀ.toEuclideanLin y)⟫_ℝ := by
      conv_lhs => rhs; rw [← conjTranspose_eq_transpose_of_trivial,
        toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right B.toEuclideanLin _ y).trans (real_inner_comm _ _)
    have hsq : ‖Bᵀ.toEuclideanLin y‖ ^ 2 ≤ (c * ‖y‖) * ‖Bᵀ.toEuclideanLin y‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner]; exact ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg y))).trans_eq (by ring)
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hzpos
/-- Any matrix whose induced Euclidean operator norm is strictly less than `1` is Schur stable. -/
theorem isSchurStable_of_opNorm_lt_one {A : Matrix (Fin nx) (Fin nx) ℝ}
    (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ < 1) : A.IsSchurStable := by
  let σ : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖; have hσ0 : 0 ≤ σ := norm_nonneg _
  rw [isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨1, zero_lt_one, max σ (1 / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt hA (by norm_num)⟩, fun k x ↦ ?_⟩
  have h1 := norm_pow_toEuclideanLin_le hσ0
    (fun v ↦ A.toEuclideanLin.toContinuousLinearMap.le_opNorm v) k (WithLp.toLp 2 x)
  have heq : (A ^ k).toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 ((A ^ k) *ᵥ x) := rfl
  simpa only [heq, _root_.one_mul] using
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ0 (le_max_left _ _) k) (norm_nonneg _))
/-- Scaling factor $\Lambda_r := \bar{\lambda}_{W_r} / (1 - \bar{\sigma}_r)^2$. -/
noncomputable def terminalLambda (lamMaxW σBar : ℝ) : ℝ := lamMaxW / (1 - σBar) ^ 2
/-- Definitional unfolding of `terminalLambda`. -/
theorem terminalLambda_def (lamMaxW σBar : ℝ) :
    terminalLambda lamMaxW σBar = lamMaxW / (1 - σBar) ^ 2 := by rfl
/-- Euclidean operator norm bounds on `steinSeries AK W`. -/
theorem norm_steinSeries_toEuclideanLin_le {AK W : Matrix (Fin nx) (Fin nx) ℝ} (hσ0 : 0 ≤ σBar)
    (hσ1 : σBar < 1) (hlam0 : 0 ≤ lamMaxW) (hAK_norm : ∀ v, ‖AK.toEuclideanLin v‖ ≤ σBar * ‖v‖)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖) (v : EuclideanSpace ℝ (Fin nx)) :
    ‖(steinSeries AK W).toEuclideanLin v‖ ≤ (lamMaxW / (1 - σBar ^ 2)) * ‖v‖ ∧
      ‖(steinSeries AK W).toEuclideanLin v‖ ≤ terminalLambda lamMaxW σBar * ‖v‖ := by
  have hstab : AK.IsSchurStable := isSchurStable_of_opNorm_lt_one
    ((ContinuousLinearMap.opNorm_le_bound _ hσ0 hAK_norm).trans_lt hσ1)
  let evalCLM : Matrix (Fin nx) (Fin nx) ℝ →L[ℝ] EuclideanSpace ℝ (Fin nx) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun B ↦ B.toEuclideanLin v
      map_add' := fun _ _ ↦ by ext i; simp [toEuclideanLin, toLpLin_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [toEuclideanLin, toLpLin_apply] }
  have hhasSum := (hstab.hasSum_steinSeries W).map evalCLM evalCLM.continuous
  have hterm : ∀ k : ℕ,
      ‖((AKᵀ ^ k) * W * (AK ^ k)).toEuclideanLin v‖ ≤ (lamMaxW * ‖v‖) * (σBar ^ 2) ^ k := fun k ↦ by
    have hpow := norm_pow_toEuclideanLin_le hσ0 hAK_norm k
    rw [show ((AKᵀ ^ k) * W * (AK ^ k)).toEuclideanLin v =
      (AK ^ k)ᵀ.toEuclideanLin (W.toEuclideanLin ((AK ^ k).toEuclideanLin v)) by
        ext i; simp [transpose_pow, toEuclideanLin, toLpLin_apply]]
    exact ((norm_transpose_toEuclideanLin_le (pow_nonneg hσ0 k) hpow _).trans
      (mul_le_mul_of_nonneg_left ((hW_norm _).trans (mul_le_mul_of_nonneg_left (hpow v) hlam0))
        (pow_nonneg hσ0 k))).trans_eq (by ring)
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg σBar)
    (by nlinarith : σBar ^ 2 < 1)).mul_left (lamMaxW * ‖v‖)
  have hle1 : ‖(steinSeries AK W).toEuclideanLin v‖ ≤ (lamMaxW / (1 - σBar ^ 2)) * ‖v‖ :=
    (le_of_tendsto_of_tendsto hhasSum.tendsto_sum_nat.norm hgeom.tendsto_sum_nat <|
      Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ hterm k)).trans_eq (by ring)
  have hdom : lamMaxW / (1 - σBar ^ 2) ≤ terminalLambda lamMaxW σBar := by
    rw [terminalLambda_def]
    exact div_le_div_of_nonneg_left hlam0 (sq_pos_of_pos (sub_pos.mpr hσ1)) (by nlinarith)
  exact ⟨hle1, hle1.trans (mul_le_mul_of_nonneg_right hdom (norm_nonneg v))⟩
/-- Analytical terminal region radius $c_f^r$ from linearization error and Stein bounds. -/
noncomputable def terminalRadius (σBar lamMinW lamMaxW εLQ M q : ℝ) : ℝ :=
  let Λ := terminalLambda lamMaxW σBar
  ((-σBar * Λ + √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ)) / (Λ * M)) ^ (1 / (q - 1))
/-- Definitional unfolding of `terminalRadius`. -/
theorem terminalRadius_def (σBar lamMinW lamMaxW εLQ M q : ℝ) :
    terminalRadius σBar lamMinW lamMaxW εLQ M q = ((-σBar * terminalLambda lamMaxW σBar +
      √((σBar * terminalLambda lamMaxW σBar) ^ 2 + (lamMinW - εLQ) * terminalLambda lamMaxW σBar)) /
        (terminalLambda lamMaxW σBar * M)) ^ (1 / (q - 1)) := by rfl
private lemma terminalRadiusBase_pos (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ)
    (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) :
    let Λ := terminalLambda lamMaxW σBar
    0 < (-σBar * Λ + √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ)) / (Λ * M) := by
  intro Λ
  have hΛ : 0 < Λ := div_pos (hε0.trans (helam.trans_le hlam)) (sq_pos_of_pos (sub_pos.mpr hσ1))
  have hsqrt_gt : σBar * Λ < √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ) := by
    conv_lhs => rw [← Real.sqrt_sq (mul_nonneg hσ0 hΛ.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos (sub_pos.mpr helam) hΛ])
  exact div_pos (by linarith) (mul_pos hΛ hM)
/-- Strict positivity of `terminalRadius` under valid contraction and spectral parameters. -/
theorem terminalRadius_pos (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ)
    (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) (hq : 1 < q) :
    0 < terminalRadius σBar lamMinW lamMaxW εLQ M q := by
  let _ := hq; exact Real.rpow_pos_of_pos (terminalRadiusBase_pos hσ0 hσ1 hε0 helam hlam hM) _
/-- Contraction identity $\bar{\sigma}^2 + (1 - \bar{\sigma})^2 \le 1$ on `[0, 1]`. -/
theorem sq_sigmaBar_add_one_sub_le_one (hσ0 : 0 ≤ σBar) (hσ1 : σBar ≤ 1) :
    σBar ^ 2 + (1 - σBar) ^ 2 = 1 - 2 * σBar * (1 - σBar) ∧ σBar ^ 2 + (1 - σBar) ^ 2 ≤ 1 :=
  ⟨by ring, by nlinarith⟩
private lemma quadratic_delta_bounds_of_norm_le_terminalRadius {r : ℝ} (hσ0 : 0 ≤ σBar)
    (hσ1 : σBar < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW)
    (hM : 0 < M) (hq : 1 < q) (hr0 : 0 ≤ r)
    (hr : r ≤ terminalRadius σBar lamMinW lamMaxW εLQ M q) :
    let δ := M * r ^ (q - 1); let Λ := terminalLambda lamMaxW σBar
    (2 * σBar * δ + δ ^ 2) * Λ ≤ lamMinW - εLQ ∧ σBar + δ ≤ 1 := by
  intro δ Λ; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hΛ : 0 < Λ := div_pos (hε0.trans (helam.trans_le hlam)) (sq_pos_of_pos (sub_pos.mpr hσ1))
  set base := (-σBar * Λ + √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ)) / (Λ * M)
  have hbase_pos : 0 < base := terminalRadiusBase_pos hσ0 hσ1 hε0 helam hlam hM
  have hrpow : r ^ (q - 1) ≤ base := (Real.rpow_le_rpow hr0 hr hq1.le).trans_eq <| by
    rw [terminalRadius_def, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  have hδ0 : 0 ≤ δ := mul_nonneg hM.le (Real.rpow_nonneg hr0 _)
  have hδ_le : (σBar + δ) * Λ ≤ √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ) := by
    have hMbase := (mul_le_mul_of_nonneg_left hrpow hM.le).trans_eq
      (show M * base = (-σBar * Λ + √((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ)) / Λ by
        dsimp [base]; field_simp [hM.ne', hΛ.ne'])
    have hmul := mul_le_mul_of_nonneg_right hMbase hΛ.le
    rw [div_mul_cancel₀ _ hΛ.ne'] at hmul; linarith
  have hsq : ((σBar + δ) * Λ) ^ 2 ≤ (σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ :=
    (pow_le_pow_left₀ (mul_nonneg (add_nonneg hσ0 hδ0) hΛ.le) hδ_le 2).trans_eq
      (Real.sq_sqrt (by positivity [sub_pos.mpr helam, hΛ]))
  refine ⟨le_of_mul_le_mul_right (by linarith : _ * Λ ≤ (lamMinW - εLQ) * Λ) hΛ, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hsq (sq_pos_of_pos hΛ).le
  rw [show ((σBar + δ) * Λ) ^ 2 / Λ ^ 2 = (σBar + δ) ^ 2 by field_simp [hΛ.ne'],
    show ((σBar * Λ) ^ 2 + (lamMinW - εLQ) * Λ) / Λ ^ 2 = σBar ^ 2 + (lamMinW - εLQ) / Λ by
      field_simp [hΛ.ne']] at hdiv
  have h1s : 0 < (1 - σBar) ^ 2 := sq_pos_of_pos (sub_pos.mpr hσ1)
  have hlam_pos : 0 < lamMaxW := hε0.trans (helam.trans_le hlam)
  have hratio : (lamMinW - εLQ) / Λ ≤ (1 - σBar) ^ 2 := by
    rw [show (lamMinW - εLQ) / Λ = ((lamMinW - εLQ) / lamMaxW) * (1 - σBar) ^ 2 by
      dsimp [Λ]; rw [terminalLambda_def]; field_simp [hlam_pos.ne', h1s.ne']]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hlam_pos).mpr (by linarith)) h1s.le
  nlinarith [(sq_sigmaBar_add_one_sub_le_one hσ0 hσ1.le).2]
/-- Contraction-margin upper bound `cf ≤ ((1 - σBar) / M) ^ (1 / (q - 1))`. -/
theorem terminalRadius_le (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ)
    (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) (hq : 1 < q) :
    terminalRadius σBar lamMinW lamMaxW εLQ M q ≤ ((1 - σBar) / M) ^ (1 / (q - 1)) := by
  set cf := terminalRadius σBar lamMinW lamMaxW εLQ M q
  have hcf_pos : 0 < cf := terminalRadius_pos hσ0 hσ1 hε0 helam hlam hM hq
  have hcontr := (quadratic_delta_bounds_of_norm_le_terminalRadius
    hσ0 hσ1 hε0 helam hlam hM hq hcf_pos.le le_rfl).2; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  exact (show cf = (cf ^ (q - 1)) ^ (1 / (q - 1)) by
    rw [← Real.rpow_mul hcf_pos.le, mul_one_div_cancel hq1.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hcf_pos.le _) ((le_div_iff₀' hM).mpr (by linarith))
        (one_div_pos.mpr hq1).le)
private lemma rpow_eq_rpow_sub_one_mul {r : ℝ} (hr : 0 ≤ r) (hq : 1 < q) :
    r ^ q = r ^ (q - 1) * r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [Real.zero_rpow (zero_lt_one.trans hq).ne', mul_zero]
  · conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
/-- Norm contraction `‖f x (-K x) d‖ ≤ ‖x‖ ≤ cf` for every `x` inside `Metric.closedBall 0 cf`. -/
theorem norm_closedLoop_le_of_mem_terminalBall (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ)
    (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) (hq : 1 < q)
    (hAK : ∀ v, ‖(closedLoopMatrix f d K).toEuclideanLin v‖ ≤ σBar * ‖v‖)
    (hres : ∀ z ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * (‖z‖ : ℝ) ^ q)
    {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q)) :
    ‖f x (terminalFeedbackLaw K x) d‖ ≤ ‖x‖ ∧
      ‖x‖ ≤ terminalRadius σBar lamMinW lamMaxW εLQ M q := by
  have hx_le := Metric.mem_closedBall.mp hx; rw [dist_zero_right] at hx_le
  have hcontr := (quadratic_delta_bounds_of_norm_le_terminalRadius
    hσ0 hσ1 hε0 helam hlam hM hq (norm_nonneg x) hx_le).2
  refine ⟨?_, hx_le⟩; rw [closedLoop_split f d K x]
  exact ((norm_add_le _ _).trans (add_le_add (hAK x) (hres x hx))).trans
    ((by rw [rpow_eq_rpow_sub_one_mul (norm_nonneg x) hq]; ring :
      σBar * ‖x‖ + M * (‖x‖ : ℝ) ^ q = (σBar + M * (‖x‖ : ℝ) ^ (q - 1)) * ‖x‖).trans_le
      ((mul_le_mul_of_nonneg_right hcontr (norm_nonneg x)).trans_eq (_root_.one_mul _)))
/-- Positive invariance of `Metric.closedBall 0 cf` inside `X` under `terminalFeedbackLaw K`. -/
theorem isPositiveInvariantSet_terminalBall {X : Set (EuclideanSpace ℝ (Fin nx))} (hσ0 : 0 ≤ σBar)
    (hσ1 : σBar < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M)
    (hq : 1 < q) (hAK : ∀ v, ‖(closedLoopMatrix f d K).toEuclideanLin v‖ ≤ σBar * ‖v‖)
    (hres : ∀ z ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * (‖z‖ : ℝ) ^ q)
    (hX : Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q) ⊆ X) :
    IsPositiveInvariantSet (fun x ↦ f x (terminalFeedbackLaw K x) d) X
      (Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q)) :=
  isPositiveInvariantSet_iff.mpr ⟨hX, fun _ hx ↦ by
    obtain ⟨h1, h2⟩ := norm_closedLoop_le_of_mem_terminalBall hσ0 hσ1 hε0 helam hlam hM hq hAK
      hres hx; simpa [Metric.mem_closedBall, dist_zero_right] using h1.trans h2⟩
/-- One-step Stein Lyapunov cost decrease on `Metric.closedBall 0 cf` for the nonlinear plant. -/
theorem quadraticCost_steinSeries_descent_of_mem_terminalBall {W : Matrix (Fin nx) (Fin nx) ℝ}
    (hW_symm : W.IsSymm) (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) (hq : 1 < q)
    (hAK : ∀ v, ‖(closedLoopMatrix f d K).toEuclideanLin v‖ ≤ σBar * ‖v‖)
    (hW_lo : ∀ v, lamMinW * ‖v‖ ^ 2 ≤ quadraticCost W v)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖)
    (hres : ∀ z ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * (‖z‖ : ℝ) ^ q)
    {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q)) :
    let AK := closedLoopMatrix f d K; let P := steinSeries AK W
    let xNext := f x (terminalFeedbackLaw K x) d
    quadraticCost P xNext - quadraticCost P x ≤ -quadraticCost W x + (lamMinW - εLQ) * ‖x‖ ^ 2 ∧
      quadraticCost P xNext - quadraticCost P x ≤ -εLQ * ‖x‖ ^ 2 := by
  intro AK P xNext; have hlam0 : 0 ≤ lamMaxW := (hε0.trans (helam.trans_le hlam)).le
  have hstab : AK.IsSchurStable :=
    isSchurStable_of_opNorm_lt_one ((ContinuousLinearMap.opNorm_le_bound _ hσ0 hAK).trans_lt hσ1)
  have hP_symm : P.IsSymm := hstab.isSymm_steinSeries hW_symm
  let y := AK.toEuclideanLin x; let φ := nonlinearResidual f x (terminalFeedbackLaw K x) d
  have hP_self_symm : ⟪φ, P.toEuclideanLin y⟫_ℝ = ⟪y, P.toEuclideanLin φ⟫_ℝ := by
    conv_lhs => rhs; rw [show P.toEuclideanLin = LinearMap.adjoint P.toEuclideanLin by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
        hP_symm.eq]]
    exact (LinearMap.adjoint_inner_right P.toEuclideanLin φ y).trans (real_inner_comm _ _)
  have hexpand : quadraticCost P xNext - quadraticCost P x = (quadraticCost P y -
      quadraticCost P x) + 2 * ⟪y, P.toEuclideanLin φ⟫_ℝ + quadraticCost P φ := by
    rw [show xNext = y + φ from closedLoop_split f d K x, quadraticCost_def, quadraticCost_def,
      quadraticCost_def, quadraticCost_def, map_add, inner_add_left, inner_add_right,
      inner_add_right, hP_self_symm]; ring
  have hlin_diff : quadraticCost P y - quadraticCost P x = -quadraticCost W x := by
    have hdot := dotProduct_steinLinearMap_mulVec AK P x.ofLp
    rw [hstab.steinLinearMap_steinSeries W] at hdot
    simp only [y, quadraticCost_eq_dotProduct, toLpLin_apply]; linarith
  let Λ := terminalLambda lamMaxW σBar; let δ := M * (‖x‖ : ℝ) ^ (q - 1)
  have hΛ0 : 0 ≤ Λ := div_nonneg hlam0 (sq_nonneg _)
  have hφ_le : ‖φ‖ ≤ δ * ‖x‖ :=
    (hres x hx).trans_eq (by dsimp [δ]; rw [rpow_eq_rpow_sub_one_mul (norm_nonneg x) hq]; ring)
  have hPφ_le : ‖P.toEuclideanLin φ‖ ≤ Λ * (δ * ‖x‖) := (norm_steinSeries_toEuclideanLin_le
    hσ0 hσ1 hlam0 hAK hW_norm φ).2.trans (mul_le_mul_of_nonneg_left hφ_le hΛ0)
  have hcross : 2 * ⟪y, P.toEuclideanLin φ⟫_ℝ ≤ 2 * σBar * δ * Λ * ‖x‖ ^ 2 := by
    linarith [real_inner_le_norm y (P.toEuclideanLin φ),
      mul_le_mul (hAK x) hPφ_le (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg x))]
  have hquadφ : quadraticCost P φ ≤ δ ^ 2 * Λ * ‖x‖ ^ 2 := by
    rw [quadraticCost_def]; exact (real_inner_le_norm φ (P.toEuclideanLin φ)).trans
      ((mul_le_mul hφ_le hPφ_le (norm_nonneg _) ((norm_nonneg φ).trans hφ_le)).trans_eq (by ring))
  have hx_le := Metric.mem_closedBall.mp hx; rw [dist_zero_right] at hx_le
  have hδ_quad := (quadratic_delta_bounds_of_norm_le_terminalRadius
    hσ0 hσ1 hε0 helam hlam hM hq (norm_nonneg x) hx_le).1
  have hsum_err : 2 * ⟪y, P.toEuclideanLin φ⟫_ℝ + quadraticCost P φ ≤ (lamMinW - εLQ) * ‖x‖ ^ 2 :=
    (by linarith : _ ≤ (2 * σBar * δ + δ ^ 2) * Λ * ‖x‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right hδ_quad (sq_nonneg _))
  exact ⟨by linarith, by linarith [hW_lo x]⟩
/-- Control Lyapunov stage-cost descent on `Metric.closedBall 0 cf`. -/
theorem quadraticCost_steinSeries_le_neg_stage_of_mem_terminalBall {W : Matrix (Fin nx) (Fin nx) ℝ}
    (hW_symm : W.IsSymm) {ℓ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hσ0 : 0 ≤ σBar) (hσ1 : σBar < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : 0 < M) (hq : 1 < q)
    (hAK : ∀ v, ‖(closedLoopMatrix f d K).toEuclideanLin v‖ ≤ σBar * ‖v‖)
    (hW_lo : ∀ v, lamMinW * ‖v‖ ^ 2 ≤ quadraticCost W v)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖)
    (hres : ∀ z ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * (‖z‖ : ℝ) ^ q)
    (hℓ : ∀ z ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q),
      ℓ z (terminalFeedbackLaw K z) ≤ quadraticCost W z - (lamMinW - εLQ) * ‖z‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ Metric.closedBall 0 (terminalRadius σBar lamMinW lamMaxW εLQ M q)) :
    let P := steinSeries (closedLoopMatrix f d K) W
    quadraticCost P (f x (terminalFeedbackLaw K x) d) - quadraticCost P x ≤
      -ℓ x (terminalFeedbackLaw K x) := by
  intro P; linarith [(quadraticCost_steinSeries_descent_of_mem_terminalBall
    hW_symm hσ0 hσ1 hε0 helam hlam hM hq hAK hW_lo hW_norm hres hx).1, hℓ x hx]
/-- Spectral terminal-radius invariance and descent via `maxSingularValue` and `eigenvalues₀`. -/
theorem terminalBall_invariance_and_descent_spectral [NeZero nx]
    {Q_lqr : Matrix (Fin nx) (Fin nx) ℝ} {R_lqr : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q_lqr.PosDef)
    (hR : R_lqr.PosSemidef) (hσ1 : maxSingularValue (closedLoopMatrix f d K) < 1) (hε0 : 0 < εLQ)
    (helam : εLQ < (posSemidef_closedLoopStageMatrix hQ.posSemidef hR K).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin nx) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hM : 0 < M) (hq : 1 < q) :
    let AK := closedLoopMatrix f d K; let W := closedLoopStageMatrix Q_lqr R_lqr K
    let hW := posSemidef_closedLoopStageMatrix hQ.posSemidef hR K; let σBar := maxSingularValue AK
    let lamMinW := hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin nx) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lamMaxW := hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let cf := terminalRadius σBar lamMinW lamMaxW εLQ M q; let P := steinSeries AK W
    0 < cf ∧ P.PosDef ∧ ((∀ z ∈ Metric.closedBall 0 cf,
        ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * (‖z‖ : ℝ) ^ q) →
      ∀ x ∈ Metric.closedBall 0 cf, ‖f x (terminalFeedbackLaw K x) d‖ ≤ ‖x‖ ∧ ‖x‖ ≤ cf ∧
        quadraticCost P (f x (terminalFeedbackLaw K x) d) - quadraticCost P x ≤
          -εLQ * ‖x‖ ^ 2) := by
  intro AK W hW σBar lamMinW lamMaxW cf P; have hσ0 : 0 ≤ σBar := maxSingularValue_nonneg AK
  have hlam : lamMinW ≤ lamMaxW := hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hstab : AK.IsSchurStable :=
    isSchurStable_of_opNorm_lt_one (by rwa [← maxSingularValue_eq_opNorm])
  refine ⟨terminalRadius_pos hσ0 hσ1 hε0 helam hlam hM hq,
    hstab.posDef_steinSeries (posDef_closedLoopStageMatrix hQ hR K), fun hres x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := norm_closedLoop_le_of_mem_terminalBall
    hσ0 hσ1 hε0 helam hlam hM hq (norm_toEuclideanLin_le_maxSingularValue AK) hres hx
  exact ⟨h1, h2, (quadraticCost_steinSeries_descent_of_mem_terminalBall
    hW.isHermitian.isSymm hσ0 hσ1 hε0 helam hlam hM hq (norm_toEuclideanLin_le_maxSingularValue AK)
    (fun v ↦ by rw [quadraticCost_def]; exact (hW.isHermitian.rayleigh_sandwich_toEuclideanLin v).1)
    (fun v ↦ (hW.norm_toEuclideanLin_sandwich v).2) hres hx).2⟩
/-- Spectral terminal balls satisfy spherical-region and stabilizing-LQR terminal conditions. -/
theorem hasSphericalTerminalRegions_and_stabilizingLQR_spectral {Q : Type*} [NeZero nx]
    {dParam : Q → EuclideanSpace ℝ (Fin nd)} {KParam : Q → Matrix (Fin nu) (Fin nx) ℝ}
    {Q_lqr : Matrix (Fin nx) (Fin nx) ℝ} {R_lqr : Matrix (Fin nu) (Fin nu) ℝ}
    {MParam qParam : Q → ℝ} (hQ : Q_lqr.PosDef) (hR : R_lqr.PosSemidef)
    (hσ1 : ∀ r, maxSingularValue (closedLoopMatrix f (dParam r) (KParam r)) < 1) (hε0 : 0 < εLQ)
    (helam : ∀ r, εLQ < (posSemidef_closedLoopStageMatrix hQ.posSemidef hR
      (KParam r)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin nx) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hM : ∀ r, 0 < MParam r) (hq : ∀ r, 1 < qParam r) :
    let hWr := fun r ↦ (posSemidef_closedLoopStageMatrix hQ.posSemidef hR (KParam r)).isHermitian
    let cf : Q → ℝ := fun r ↦ terminalRadius (maxSingularValue (closedLoopMatrix f (dParam r)
      (KParam r))) ((hWr r).eigenvalues₀ ⟨Fintype.card (Fin nx) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ((hWr r).eigenvalues₀ ⟨0, Fintype.card_pos⟩)
          εLQ (MParam r) (qParam r)
    let Xf : Q → Set (EuclideanSpace ℝ (Fin nx)) := fun r ↦ Metric.closedBall 0 (cf r)
    (∀ r : Q, ∀ z ∈ Xf r, ‖nonlinearResidual f z (terminalFeedbackLaw (KParam r) z) (dParam r)‖ ≤
      MParam r * (‖z‖ : ℝ) ^ qParam r) →
      HasSphericalTerminalRegions 0 cf Xf ∧ HasStabilizingLQRTerminalLaw f dParam 0 KParam Xf := by
  intro hWr cf Xf hres
  rw [hasSphericalTerminalRegions_zero_iff, hasStabilizingLQRTerminalLaw_zero_iff]
  refine ⟨fun r ↦ ⟨(terminalBall_invariance_and_descent_spectral hQ hR (hσ1 r) hε0 (helam r)
    (hM r) (hq r)).1, rfl⟩, fun r ↦ ⟨isSchurStable_of_opNorm_lt_one
      (by rw [← maxSingularValue_eq_opNorm]; exact hσ1 r), fun x hx ↦ ?_⟩⟩
  obtain ⟨h1, h2, -⟩ := (terminalBall_invariance_and_descent_spectral hQ hR (hσ1 r) hε0
    (helam r) (hM r) (hq r)).2.2 (hres r) x hx
  change _ ∈ Metric.closedBall 0 (cf r); rw [Metric.mem_closedBall, dist_zero_right]
  exact h1.trans h2
end TerminalRadiusAndLemma2
end Papers.arxiv_2305_19448
