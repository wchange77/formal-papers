module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1908_01027.BoundaryIMEX1D

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# One-Dimensional Benchmark Examples and ARS(4,4,3) Double Butcher Tableau Verification

Exact verification of the five-stage third-order IMEX Runge–Kutta double Butcher tableau and the
three one-dimensional analytical benchmark problems (scalar nonlinear balance law, linear stiff
relaxation system with and without boundary layers, and nonlinear stiff relaxation system with
state-dependent eigendecomposition).

## Main declarations

- `Papers.arxiv_1908_01027.ars443Tableau_entries_spec`.
- `Papers.arxiv_1908_01027.example1ScalarFlux`, `Papers.arxiv_1908_01027.example1ScalarSource`,
  `Papers.arxiv_1908_01027.example1ExactSol`, `Papers.arxiv_1908_01027.example1ExactSol_pde`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_example1`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_example1_Icc`,
  `Papers.arxiv_1908_01027.example1ExactSol_pos`, `Papers.arxiv_1908_01027.deriv_example1Flux_pos`,
  `example1ExactSol_initial`, `example1ExactSol_leftBC`,
  `Papers.arxiv_1908_01027.fderiv_example1ScalarFlux_apply`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_example1`,
  `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst_example1`.
- `relaxationJacobian1D`, `fderiv_relaxationFlux1D_apply`,
  `relaxationLeftEig1D_diagonalize`, `relaxationLayerSol1D`,
  `relaxationLayerInflowBC1D`, `relaxationOutflowRightBC1D`,
  `Papers.arxiv_1908_01027.relaxationSol1D_boundary`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_relaxationLayer`,
  `Papers.arxiv_1908_01027.tendsto_relaxationLayerSol1D_pos`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_relaxationLayer`,
  `Papers.arxiv_1908_01027.bijective_shiftedSourceOp_ars443_relaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageVal_relaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageDeriv_relaxation`.
- `Papers.arxiv_1908_01027.nonlinearRelaxationFlux1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationSource1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationJacobian1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationRightEig1D`,
  `Papers.arxiv_1908_01027.fderiv_nonlinearRelaxationFlux1D_apply`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D_mul_right`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationRightEig1D_mul_left`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D_inv`,
  `Papers.arxiv_1908_01027.nonlinearRelaxation_diagonalize`,
  `Papers.arxiv_1908_01027.one_add_sum_relaxationSol1D_pos`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_nonlinearRelaxation`,
  `Papers.arxiv_1908_01027.one_add_sum_relaxationLayerSol1D_pos`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_nonlinearRelaxationLayer`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_nonlinearRelaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst_nonlinearRelaxation`.

## Source correspondence

`BC_HRS.tex` (`arXiv:1908.01027v1`, Section 6 and Section 6.1):

- Section 6 double Butcher tableau (lines 783–803):
  `Papers.arxiv_1908_01027.ars443Tableau_entries_spec`.
- Example 1, Eq. (6.1): `Papers.arxiv_1908_01027.example1ScalarFlux`,
  `Papers.arxiv_1908_01027.example1ScalarSource`, `Papers.arxiv_1908_01027.example1ExactSol`,
  `Papers.arxiv_1908_01027.example1ExactSol_pde`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_example1`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_example1_Icc`,
  `Papers.arxiv_1908_01027.example1ExactSol_pos`, `Papers.arxiv_1908_01027.deriv_example1Flux_pos`,
  `example1ExactSol_initial`, `example1ExactSol_leftBC`,
  `Papers.arxiv_1908_01027.fderiv_example1ScalarFlux_apply`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_example1`,
  `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst_example1`.
- Example 2, Eqs. (6.3)–(6.7) (Eqs. (6.4), (6.5), (6.6),
  (6.7)): `Papers.arxiv_1908_01027.relaxationJacobian1D`,
  `Papers.arxiv_1908_01027.fderiv_relaxationFlux1D_apply`,
  `relaxationLeftEig1D_diagonalize`, `relaxationLayerSol1D`,
  `relaxationLayerInflowBC1D`, `relaxationOutflowRightBC1D`,
  `Papers.arxiv_1908_01027.relaxationSol1D_boundary`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_relaxationLayer`,
  `Papers.arxiv_1908_01027.tendsto_relaxationLayerSol1D_pos`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_relaxationLayer`,
  `Papers.arxiv_1908_01027.bijective_shiftedSourceOp_ars443_relaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageVal_relaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isFirstBoundaryStageDeriv_relaxation`.
- Example 3, Eq. (6.8): `Papers.arxiv_1908_01027.nonlinearRelaxationFlux1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationSource1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationJacobian1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationRightEig1D`,
  `Papers.arxiv_1908_01027.fderiv_nonlinearRelaxationFlux1D_apply`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D_mul_right`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationRightEig1D_mul_left`,
  `Papers.arxiv_1908_01027.nonlinearRelaxationLeftEig1D_inv`,
  `Papers.arxiv_1908_01027.nonlinearRelaxation_diagonalize`,
  `Papers.arxiv_1908_01027.one_add_sum_relaxationSol1D_pos`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_nonlinearRelaxation`,
  `Papers.arxiv_1908_01027.one_add_sum_relaxationLayerSol1D_pos`,
  `Papers.arxiv_1908_01027.isHyperbolicSourceSolution1D_nonlinearRelaxationLayer`,
  `Papers.arxiv_1908_01027.bijective_ilwKreissLinearMap_nonlinearRelaxation`,
  `Papers.arxiv_1908_01027.existsUnique_isILWBoundaryFirst_nonlinearRelaxation`.
-/

public section

namespace Papers.arxiv_1908_01027

open Filter Matrix Topology

private lemma hasDerivAt_exp_add_left (t x : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (τ + x)) (Real.exp (t + x)) t := by
  have h := (Real.hasDerivAt_exp (t + x)).comp t ((hasDerivAt_id' t).add_const x)
  rw [mul_one] at h
  exact h

private lemma hasDerivAt_exp_add_right (t x : ℝ) :
    HasDerivAt (fun ξ ↦ Real.exp (t + ξ)) (Real.exp (t + x)) x := by
  have h := (Real.hasDerivAt_exp (t + x)).comp x ((hasDerivAt_id' x).const_add t)
  rw [mul_one] at h
  exact h

private lemma hasDerivAt_exp_neg_div (ε x : ℝ) :
    HasDerivAt (fun ξ ↦ Real.exp (-ξ / ε)) (-(1 / ε) * Real.exp (-x / ε)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -ξ / ε) (-1 / ε) x :=
    (hasDerivAt_id' x).fun_neg.div_const ε
  refine ((Real.hasDerivAt_exp (-x / ε)).comp x hlin).congr_deriv ?_
  ring

/-! ### Double Butcher Tableau Entrywise Verification for ARS(4,4,3) -/

section ARS443Verification

/-- Entrywise characterization and structural verification of the 5-stage third-order IMEX
Runge–Kutta double Butcher tableau `ars443Tableau`: shared abscissae, explicit and implicit
weights and rows, diagonal implicitness with explicit convection, node consistency, stiff accuracy,
and order-3 IMEX conditions. -/
theorem ars443Tableau_entries_spec :
    ars443Tableau.explicit.nodes = ![0, 1 / 2, 2 / 3, 1 / 2, 1] ∧
    ars443Tableau.implicit.nodes = ![0, 1 / 2, 2 / 3, 1 / 2, 1] ∧
    ars443Tableau.explicit.weights = ![1 / 4, 7 / 4, 3 / 4, -7 / 4, 0] ∧
    ars443Tableau.implicit.weights = ![0, 3 / 2, -3 / 2, 1 / 2, 1 / 2] ∧
    (fun j ↦ ars443Tableau.explicit.matrix 0 j) = ![0, 0, 0, 0, 0] ∧
    (fun j ↦ ars443Tableau.explicit.matrix 1 j) = ![1 / 2, 0, 0, 0, 0] ∧
    (fun j ↦ ars443Tableau.explicit.matrix 2 j) = ![11 / 18, 1 / 18, 0, 0, 0] ∧
    (fun j ↦ ars443Tableau.explicit.matrix 3 j) = ![5 / 6, -5 / 6, 1 / 2, 0, 0] ∧
    (fun j ↦ ars443Tableau.explicit.matrix 4 j) = ![1 / 4, 7 / 4, 3 / 4, -7 / 4, 0] ∧
    (fun j ↦ ars443Tableau.implicit.matrix 0 j) = ![0, 0, 0, 0, 0] ∧
    (fun j ↦ ars443Tableau.implicit.matrix 1 j) = ![0, 1 / 2, 0, 0, 0] ∧
    (fun j ↦ ars443Tableau.implicit.matrix 2 j) = ![0, 1 / 6, 1 / 2, 0, 0] ∧
    (fun j ↦ ars443Tableau.implicit.matrix 3 j) = ![0, -1 / 2, 1 / 2, 1 / 2, 0] ∧
    (fun j ↦ ars443Tableau.implicit.matrix 4 j) = ![0, 3 / 2, -3 / 2, 1 / 2, 1 / 2] ∧
    ars443Tableau.IsDIRKExplicit ∧
    ars443Tableau.IsNodeConsistent ∧
    ars443Tableau.IsStifflyAccurate ∧
    ars443Tableau.IsIMEXOrderThree := by
  rw [ars443Tableau_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ars443Tableau_isDIRKExplicit, ars443Tableau_isNodeConsistent,
    ars443Tableau_isStifflyAccurate, ars443Tableau_isIMEXOrderThree⟩ <;>
    · ext j; fin_cases j <;> simp

end ARS443Verification

/-! ### Example 1: 1D Scalar Nonlinear Hyperbolic Balance Law -/

section Example1Scalar

/-- Scalar nonlinear quadratic flux `F(u) = (1 / 2) u^2` (`M = 1`). -/
noncomputable def example1ScalarFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ := ![(1 / 2) * u 0 ^ 2]
lemma example1ScalarFlux_def :
    example1ScalarFlux = fun u : Fin 1 → ℝ ↦ ![(1 / 2) * u 0 ^ 2] := by rfl
@[simp, grind =] lemma example1ScalarFlux_apply (u : Fin 1 → ℝ) :
    example1ScalarFlux u = ![(1 / 2) * u 0 ^ 2] := by rfl

/-- Scalar nonlinear source `Q(u) = u^2 + u` (`M = 1`). -/
def example1ScalarSource (u : Fin 1 → ℝ) : Fin 1 → ℝ := ![u 0 ^ 2 + u 0]
lemma example1ScalarSource_def :
    example1ScalarSource = fun u : Fin 1 → ℝ ↦ ![u 0 ^ 2 + u 0] := by rfl
@[simp, grind =] lemma example1ScalarSource_apply (u : Fin 1 → ℝ) :
    example1ScalarSource u = ![u 0 ^ 2 + u 0] := by rfl

/-- Analytical exponential solution `u(t, x) = exp(t + x)` for the scalar nonlinear balance
law. -/
noncomputable def example1ExactSol (t x : ℝ) : ℝ := Real.exp (t + x)
lemma example1ExactSol_def :
    example1ExactSol = fun t x : ℝ ↦ Real.exp (t + x) := by rfl
@[simp, grind =] lemma example1ExactSol_apply (t x : ℝ) :
    example1ExactSol t x = Real.exp (t + x) := by rfl

/-- Direct scalar PDE identity `∂_t u + u ∂_x u = u^2 + u` satisfied by `example1ExactSol`
everywhere on `ℝ × ℝ`. -/
theorem example1ExactSol_pde (t x : ℝ) :
    deriv (fun τ ↦ example1ExactSol τ x) t +
        example1ExactSol t x * deriv (example1ExactSol t) x =
      example1ExactSol t x ^ 2 + example1ExactSol t x := by
  have ht : deriv (fun τ ↦ example1ExactSol τ x) t = Real.exp (t + x) :=
    (hasDerivAt_exp_add_left t x).deriv
  have hx : deriv (example1ExactSol t) x = Real.exp (t + x) :=
    (hasDerivAt_exp_add_right t x).deriv
  rw [ht, hx, example1ExactSol_apply]
  ring

/-- `example1ExactSol` (lifted to `Fin 1 → ℝ`) solves the 1D hyperbolic balance law with flux
`example1ScalarFlux` and source `example1ScalarSource` on `Set.univ`. -/
theorem isHyperbolicSourceSolution1D_example1 :
    IsHyperbolicSourceSolution1D example1ScalarFlux example1ScalarSource
      (fun t x _ ↦ example1ExactSol t x) Set.univ := by
  rw [isHyperbolicSourceSolution1D_iff]
  intro t x _
  have hdt : HasDerivAt (fun τ (_ : Fin 1) ↦ example1ExactSol τ x) ![Real.exp (t + x)] t := by
    rw [hasDerivAt_pi]
    intro m; fin_cases m
    exact hasDerivAt_exp_add_left t x
  have hx_sc : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * Real.exp (t + ξ) ^ 2)
      (Real.exp (t + x) ^ 2) x :=
    (((hasDerivAt_exp_add_right t x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hdx : HasDerivAt (fun ξ ↦ example1ScalarFlux (fun _ ↦ example1ExactSol t ξ))
      ![Real.exp (t + x) ^ 2] x := by
    rw [hasDerivAt_pi]
    intro m; fin_cases m
    exact hx_sc
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ext m; fin_cases m
  simp [example1ScalarSource_apply, example1ExactSol_apply, add_comm]

/-- Restriction of `isHyperbolicSourceSolution1D_example1` to the unit spatial interval
`Set.Icc 0 1`. -/
theorem isHyperbolicSourceSolution1D_example1_Icc :
    IsHyperbolicSourceSolution1D example1ScalarFlux example1ScalarSource
      (fun t x _ ↦ example1ExactSol t x) (Set.Icc 0 1) :=
  isHyperbolicSourceSolution1D_iff.mpr fun t x _ ↦
    (isHyperbolicSourceSolution1D_iff.mp isHyperbolicSourceSolution1D_example1) t x trivial

/-- Strict positivity of `example1ExactSol` at every spacetime point `(t, x)`. -/
theorem example1ExactSol_pos (t x : ℝ) : 0 < example1ExactSol t x := by
  rw [example1ExactSol_apply]; exact Real.exp_pos (t + x)

/-- Along `example1ExactSol`, the scalar flux derivative equals `example1ExactSol t x` and is
strictly positive everywhere (inflow at `x = 0`, outflow at `x = 1`). -/
theorem deriv_example1Flux_pos (t x : ℝ) :
    deriv (fun z : ℝ ↦ (1 / 2) * z ^ 2) (example1ExactSol t x) = example1ExactSol t x ∧
      0 < deriv (fun z : ℝ ↦ (1 / 2) * z ^ 2) (example1ExactSol t x) := by
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2) * z ^ 2) (example1ExactSol t x)
      (example1ExactSol t x) :=
    (((hasDerivAt_id' (example1ExactSol t x)).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp)
  rw [hd.deriv]
  exact ⟨rfl, example1ExactSol_pos t x⟩

/-- Initial condition `u(0, x) = exp x` of `example1ExactSol`. -/
theorem example1ExactSol_initial (x : ℝ) : example1ExactSol 0 x = Real.exp x := by
  rw [example1ExactSol_apply, zero_add]

/-- Left boundary condition `u(t, 0) = exp t` of `example1ExactSol`. -/
theorem example1ExactSol_leftBC (t : ℝ) : example1ExactSol t 0 = Real.exp t := by
  rw [example1ExactSol_apply, add_zero]

private noncomputable def example1FluxCLM (U0 : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ![U0 0 * w 0]
      map_add' := fun a b ↦ by ext m; fin_cases m; simp; ring
      map_smul' := fun c a ↦ by ext m; fin_cases m; simp; ring }

private lemma hasFDerivAt_example1ScalarFlux (U0 : Fin 1 → ℝ) :
    HasFDerivAt example1ScalarFlux (example1FluxCLM U0) U0 := by
  refine hasFDerivAt_pi'' fun m ↦ ?_
  fin_cases m
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    (x := U0)
  have hcomp := (hp.pow 2).const_mul (1 / 2 : ℝ)
  refine hcomp.congr_fderiv ?_
  ext w
  simp [example1FluxCLM]
  ring

/-- Fréchet derivative evaluation for `example1ScalarFlux`: `F'(U0) v = ![U0 0 * v 0]`. -/
theorem fderiv_example1ScalarFlux_apply (U0 v : Fin 1 → ℝ) :
    fderiv ℝ example1ScalarFlux U0 v = ![U0 0 * v 0] := by
  rw [(hasFDerivAt_example1ScalarFlux U0).fderiv]
  rfl

/-- Joint intended-domain Kreiss bijectivity for the scalar nonlinear balance law at
`U0 = ![exp tn]` with inflow boundary condition `B(u, t) = ![u 0 - exp t]`. -/
theorem bijective_ilwKreissLinearMap_example1 (tn : ℝ) :
    Function.Bijective (ilwKreissLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) example1ScalarFlux
      (fun u t ↦ ![u 0 - Real.exp t]) tn ![Real.exp tn]) := by
  let bcCLM : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  have hB_fderiv : fderiv ℝ (fun u : Fin 1 → ℝ ↦ ![u 0 - Real.exp tn]) ![Real.exp tn] = bcCLM := by
    have hsub : (fun u : Fin 1 → ℝ ↦ ![u 0 - Real.exp tn]) =
        fun u ↦ bcCLM u - ![Real.exp tn] := by
      ext u m; fin_cases m; simp [bcCLM]
    rw [hsub]
    exact (bcCLM.hasFDerivAt.sub_const ![Real.exp tn]).fderiv
  have hKreiss_eq : ∀ v : Fin 1 → ℝ,
      ilwKreissLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) example1ScalarFlux
        (fun u t ↦ ![u 0 - Real.exp t]) tn ![Real.exp tn] v =
        (fun m ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) m.1, ![Real.exp tn * v 0]) := by
    intro v
    rw [ilwKreissLinearMap_apply, fderiv_example1ScalarFlux_apply, hB_fderiv]
    simp [bcCLM]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun pq ↦ ![(Real.exp tn)⁻¹ * pq.2 0], fun u ↦ ?_, fun pq ↦ ?_⟩
  · rw [hKreiss_eq]
    ext m; fin_cases m
    simp
  · rw [hKreiss_eq]
    refine Prod.ext ?_ ?_
    · ext ⟨m, hm⟩; exact False.elim (Nat.not_lt_of_ge hm m.2)
    · ext m; fin_cases m
      simp

/-- Unique solvability and exact PDE-to-ILW compatibility of the first-order ILW boundary system for
the scalar nonlinear balance law at `x_b = 0`. -/
theorem existsUnique_isILWBoundaryFirst_example1 (tn : ℝ) (Vstar1 : Fin 1 → ℝ) :
    (∃! U1 : Fin 1 → ℝ, IsILWBoundaryFirst (1 : Matrix (Fin 1) (Fin 1) ℝ) example1ScalarFlux
        example1ScalarSource (fun u t ↦ ![u 0 - Real.exp t]) tn ![Real.exp tn] Vstar1 U1) ∧
      IsILWBoundaryFirst (1 : Matrix (Fin 1) (Fin 1) ℝ) example1ScalarFlux
        example1ScalarSource (fun u t ↦ ![u 0 - Real.exp t]) tn
        (fun _ ↦ example1ExactSol tn 0)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ deriv (fun ξ _ ↦ example1ExactSol tn ξ) 0)
        (deriv (fun ξ _ ↦ example1ExactSol tn ξ) 0) := by
  refine ⟨existsUnique_isILWBoundaryFirst example1ScalarSource Vstar1
    (bijective_ilwKreissLinearMap_example1 tn), ?_⟩
  have hF : DifferentiableAt ℝ example1ScalarFlux (fun _ ↦ example1ExactSol tn 0) :=
    (hasFDerivAt_example1ScalarFlux _).differentiableAt
  have hB : DifferentiableAt ℝ (Function.uncurry fun (u : Fin 1 → ℝ) (t : ℝ) ↦ ![u 0 - Real.exp t])
      (fun _ ↦ example1ExactSol tn 0, tn) := by
    have hdiff : Differentiable ℝ (Function.uncurry fun (u : Fin 1 → ℝ) (t : ℝ) ↦
        ![u 0 - Real.exp t]) := by
      rw [differentiable_pi]
      intro m; fin_cases m
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiable.comp
        differentiable_fst).fun_sub (Real.differentiable_exp.comp differentiable_snd)
    exact hdiff.differentiableAt
  have hUt : DifferentiableAt ℝ (fun τ (_ : Fin 1) ↦ example1ExactSol τ 0) tn := by
    rw [differentiableAt_pi]
    intro m; fin_cases m
    exact (hasDerivAt_exp_add_left tn 0).differentiableAt
  have hUx : DifferentiableAt ℝ (fun ξ (_ : Fin 1) ↦ example1ExactSol tn ξ) 0 := by
    rw [differentiableAt_pi]
    intro m; fin_cases m
    exact (hasDerivAt_exp_add_right tn 0).differentiableAt
  exact (isILWBoundaryFirst_of_solution (1 : Matrix (Fin 1) (Fin 1) ℝ)
    isHyperbolicSourceSolution1D_example1 (Set.mem_univ 0)
    (fun t ↦ by ext m; fin_cases m; simp [example1ExactSol_apply]) hF hB hUt hUx).2

end Example1Scalar

/-! ### Example 2: 1D Linear Stiff Relaxation System -/

section Example2LinearRelaxation

/-- Constant `2 × 2` flux Jacobian matrix `[[0, 1], [1, 0]]` of `relaxationFlux1D`. -/
def relaxationJacobian1D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0
lemma relaxationJacobian1D_def :
    relaxationJacobian1D = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0 := by rfl
@[simp, grind =] lemma relaxationJacobian1D_apply (i j : Fin 2) :
    relaxationJacobian1D i j = if i ≠ j then 1 else 0 := by rfl

/-- Fréchet derivative bridge: `fderiv ℝ relaxationFlux1D U0 v = relaxationJacobian1D *ᵥ v`. -/
theorem fderiv_relaxationFlux1D_apply (U0 v : Fin 2 → ℝ) :
    fderiv ℝ relaxationFlux1D U0 v = relaxationJacobian1D *ᵥ v := by
  let fluxCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := relaxationFlux1D
        map_add' := fun a b ↦ by ext m; fin_cases m <;> simp [relaxationFlux1D_apply]
        map_smul' := fun c a ↦ by ext m; fin_cases m <;> simp [relaxationFlux1D_apply] }
  have hF : fderiv ℝ relaxationFlux1D U0 = fluxCLM := fluxCLM.hasFDerivAt.fderiv
  rw [hF]
  ext m; fin_cases m <;>
    simp [fluxCLM, relaxationFlux1D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      relaxationJacobian1D_apply]

/-- Exact Jacobian diagonalization `L A L⁻¹ = diag(1, -1)` for the linear relaxation system. -/
theorem relaxationLeftEig1D_diagonalize :
    relaxationLeftEig1D * relaxationJacobian1D * relaxationLeftEig1D⁻¹ =
      Matrix.diagonal ![1, -1] := by
  have hR : relaxationLeftEig1D * ((1 / 2 : ℝ) • relaxationLeftEig1D) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, relaxationLeftEig1D_apply]
  rw [Matrix.inv_eq_right_inv hR]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, relaxationLeftEig1D_apply,
      relaxationJacobian1D_apply]

/-- Boundary-layer analytical solution
`U_ε(t, x) = (exp(t + x) + exp(-x / ε), -exp(t + x))`. -/
noncomputable def relaxationLayerSol1D (ε t x : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t + x) + Real.exp (-x / ε), -Real.exp (t + x)]
lemma relaxationLayerSol1D_def (ε : ℝ) :
    relaxationLayerSol1D ε =
      fun t x : ℝ ↦ ![Real.exp (t + x) + Real.exp (-x / ε), -Real.exp (t + x)] := by rfl
@[simp, grind =] lemma relaxationLayerSol1D_apply (ε t x : ℝ) :
    relaxationLayerSol1D ε t x =
      ![Real.exp (t + x) + Real.exp (-x / ε), -Real.exp (t + x)] := by rfl

/-- Left-boundary inflow condition `B(u, t) = ![u 0 - (exp t + 1)]` at `x_b = 0` for
`relaxationLayerSol1D`. -/
noncomputable def relaxationLayerInflowBC1D (u : Fin 2 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  ![u 0 - (Real.exp t + 1)]
lemma relaxationLayerInflowBC1D_def :
    relaxationLayerInflowBC1D = fun (u : Fin 2 → ℝ) (t : ℝ) ↦ ![u 0 - (Real.exp t + 1)] := by rfl
@[simp, grind =] lemma relaxationLayerInflowBC1D_apply (u : Fin 2 → ℝ) (t : ℝ) :
    relaxationLayerInflowBC1D u t = ![u 0 - (Real.exp t + 1)] := by rfl

/-- Right-boundary outflow condition `B_R(u, t) = ![u 1 + exp(t + 1)]` at `x_b = 1`
(`v = -exp(t + 1)`). -/
noncomputable def relaxationOutflowRightBC1D (u : Fin 2 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  ![u 1 + Real.exp (t + 1)]
lemma relaxationOutflowRightBC1D_def :
    relaxationOutflowRightBC1D = fun (u : Fin 2 → ℝ) (t : ℝ) ↦ ![u 1 + Real.exp (t + 1)] := by rfl
@[simp, grind =] lemma relaxationOutflowRightBC1D_apply (u : Fin 2 → ℝ) (t : ℝ) :
    relaxationOutflowRightBC1D u t = ![u 1 + Real.exp (t + 1)] := by rfl

/-- Smooth equilibrium solution `relaxationSol1D` satisfies both the left inflow condition at
`x = 0` (`u(t, 0) = exp t`) and the right inflow condition at `x = 1` (`v(t, 1) = -exp(t + 1)`). -/
theorem relaxationSol1D_boundary (t : ℝ) :
    relaxationSol1D t 0 0 = Real.exp t ∧
      relaxationSol1D t 1 1 = -Real.exp (t + 1) ∧
      relaxationInflowBC1D (relaxationSol1D t 0) t = 0 ∧
      relaxationOutflowRightBC1D (relaxationSol1D t 1) t = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [relaxationSol1D_apply]
  · simp [relaxationSol1D_apply]
  · ext m; fin_cases m; simp [relaxationInflowBC1D_apply, relaxationSol1D_apply]
  · ext m; fin_cases m; simp [relaxationOutflowRightBC1D_apply, relaxationSol1D_apply]

/-- For every positive relaxation parameter `0 < ε`, `relaxationLayerSol1D ε` solves the linear
relaxation balance law on `Set.univ` and satisfies both the left boundary condition
`u(t, 0) = exp t + 1` and the right boundary condition `v(t, 1) = -exp(t + 1)`. -/
theorem isHyperbolicSourceSolution1D_relaxationLayer {ε : ℝ} (hε : 0 < ε) :
    IsHyperbolicSourceSolution1D relaxationFlux1D (relaxationSource1D ε)
        (relaxationLayerSol1D ε) Set.univ ∧
      ∀ t : ℝ,
        relaxationLayerSol1D ε t 0 0 = Real.exp t + 1 ∧
        relaxationLayerSol1D ε t 1 1 = -Real.exp (t + 1) ∧
        relaxationLayerInflowBC1D (relaxationLayerSol1D ε t 0) t = 0 ∧
        relaxationOutflowRightBC1D (relaxationLayerSol1D ε t 1) t = 0 := by
  have hε_pos : 0 < ε := hε
  refine ⟨isHyperbolicSourceSolution1D_iff.mpr fun t x _ ↦ ?_, fun t ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have ht0 := hasDerivAt_exp_add_left t x
    have hx0 := hasDerivAt_exp_add_right t x
    have hlayer := hasDerivAt_exp_neg_div ε x
    have hdt : HasDerivAt (fun τ ↦ relaxationLayerSol1D ε τ x)
        ![Real.exp (t + x), -Real.exp (t + x)] t := by
      rw [hasDerivAt_pi]; intro m; fin_cases m
      · exact ht0.add_const (Real.exp (-x / ε))
      · exact ht0.fun_neg
    have hdx : HasDerivAt (fun ξ ↦ relaxationFlux1D (relaxationLayerSol1D ε t ξ))
        ![-Real.exp (t + x), Real.exp (t + x) + -(1 / ε) * Real.exp (-x / ε)] x := by
      rw [hasDerivAt_pi]; intro m; fin_cases m
      · simp_rw [relaxationFlux1D_apply]; exact hx0.fun_neg
      · simp_rw [relaxationFlux1D_apply]; exact hx0.fun_add hlayer
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv]
    ext m; fin_cases m
    · simp [relaxationSource1D_apply]
    · simp [relaxationSource1D_apply, relaxationLayerSol1D_apply]
  · simp [relaxationLayerSol1D_apply, zero_div]
  · simp [relaxationLayerSol1D_apply]
  · ext m; fin_cases m; simp [relaxationLayerInflowBC1D_apply, relaxationLayerSol1D_apply, zero_div]
  · ext m; fin_cases m; simp [relaxationOutflowRightBC1D_apply, relaxationLayerSol1D_apply]

/-- Boundary-layer structure at `x = 0`: for every `t : ℝ` and `0 < x`, `relaxationLayerSol1D ε t x`
converges to the smooth equilibrium `relaxationSol1D t x` as `ε → 0+` while maintaining the unit
jump `relaxationLayerSol1D ε t 0 0 - relaxationSol1D t 0 0 = 1` at `x = 0` for all `0 < ε`. -/
theorem tendsto_relaxationLayerSol1D_pos (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε ↦ relaxationLayerSol1D ε t x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (relaxationSol1D t x)) ∧
      ∀ ε : ℝ, 0 < ε → relaxationLayerSol1D ε t 0 0 - relaxationSol1D t 0 0 = 1 := by
  refine ⟨tendsto_pi_nhds.mpr fun m ↦ ?_, fun ε _ ↦ ?_⟩
  · fin_cases m
    · have hexp0 : Tendsto (fun ε : ℝ ↦ Real.exp (-x / ε)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hx))).congr
          fun ε ↦ congrArg Real.exp (div_eq_mul_inv (-x) ε).symm
      have hsum := (tendsto_const_nhds (x := Real.exp (t + x))).add hexp0
      rw [add_zero] at hsum
      simp only [relaxationSol1D_apply]
      exact hsum
    · simp only [relaxationSol1D_apply]
      exact tendsto_const_nhds
  · simp [relaxationLayerSol1D_apply, relaxationSol1D_apply, zero_div]

private noncomputable def projFirstCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![u 0]
      map_add' := fun a b ↦ by ext m; fin_cases m; simp
      map_smul' := fun c a ↦ by ext m; fin_cases m; simp }

private lemma fderiv_relaxationInflowBC1D (tn : ℝ) (U0 : Fin 2 → ℝ) :
    fderiv ℝ (fun u ↦ relaxationInflowBC1D u tn) U0 = projFirstCLM := by
  have hsub : (fun u ↦ relaxationInflowBC1D u tn) = fun u ↦ projFirstCLM u - ![Real.exp tn] := by
    ext u m; fin_cases m; simp [relaxationInflowBC1D_apply, projFirstCLM]
  rw [hsub]
  exact (projFirstCLM.hasFDerivAt.sub_const ![Real.exp tn]).fderiv

private lemma fderiv_relaxationLayerInflowBC1D (tn : ℝ) (U0 : Fin 2 → ℝ) :
    fderiv ℝ (fun u ↦ relaxationLayerInflowBC1D u tn) U0 = projFirstCLM := by
  have hsub : (fun u ↦ relaxationLayerInflowBC1D u tn) =
      fun u ↦ projFirstCLM u - ![Real.exp tn + 1] := by
    ext u m; fin_cases m; simp [relaxationLayerInflowBC1D_apply, projFirstCLM]
  rw [hsub]
  exact (projFirstCLM.hasFDerivAt.sub_const ![Real.exp tn + 1]).fderiv

/-- Kreiss bijectivity of `ilwKreissLinearMap` for the linear relaxation system with boundary-layer
inflow condition `relaxationLayerInflowBC1D`. -/
theorem bijective_ilwKreissLinearMap_relaxationLayer (tn : ℝ) (U0 : Fin 2 → ℝ) :
    Function.Bijective (ilwKreissLinearMap relaxationLeftEig1D relaxationFlux1D
      relaxationLayerInflowBC1D tn U0) := by
  have hfun : ilwKreissLinearMap relaxationLeftEig1D relaxationFlux1D
      relaxationLayerInflowBC1D tn U0 =
      ilwKreissLinearMap relaxationLeftEig1D relaxationFlux1D relaxationInflowBC1D tn U0 := by
    refine LinearMap.ext fun v ↦ ?_
    rw [ilwKreissLinearMap_apply, ilwKreissLinearMap_apply,
      fderiv_relaxationLayerInflowBC1D, fderiv_relaxationInflowBC1D]
  rw [hfun]
  exact (bijective_ilwKreissLinearMap_relaxation tn U0).2

private lemma fderiv_relaxationSource1D_apply (ε : ℝ) (U0 v : Fin 2 → ℝ) :
    fderiv ℝ (relaxationSource1D ε) U0 v = ![0, -(1 / ε) * (v 0 + v 1)] := by
  let srcCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := relaxationSource1D ε
        map_add' := fun a b ↦ by ext m; fin_cases m <;> simp [relaxationSource1D_apply]; ring
        map_smul' := fun c a ↦ by ext m; fin_cases m <;> simp [relaxationSource1D_apply]; ring }
  have hQ : fderiv ℝ (relaxationSource1D ε) U0 = srcCLM := srcCLM.hasFDerivAt.fderiv
  rw [hQ]
  simp [srcCLM, relaxationSource1D_apply]

private lemma bijective_shiftedRelaxationPencil {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (U0 : Fin 2 → ℝ) :
    Function.Bijective
      (LinearMap.id - c • (fderiv ℝ (relaxationSource1D ε) U0).toLinearMap :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
  let r : ℝ := c / ε
  have hr_pos : 0 < r := div_pos hc hε
  have h1r_ne : 1 + r ≠ 0 := by linarith
  have happ : ∀ v : Fin 2 → ℝ,
      (LinearMap.id - c • (fderiv ℝ (relaxationSource1D ε) U0).toLinearMap :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) v = ![v 0, r * v 0 + (1 + r) * v 1] := by
    intro v
    ext m; fin_cases m
    · simp [fderiv_relaxationSource1D_apply]
    · simp [fderiv_relaxationSource1D_apply, r, div_eq_mul_inv]; ring
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun w ↦ ![w 0, (w 1 - r * w 0) / (1 + r)], fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [happ]
    ext m; fin_cases m
    · simp
    · simp [add_sub_cancel_left, mul_div_cancel_left₀ _ h1r_ne]
  · rw [happ]
    ext m; fin_cases m
    · simp
    · simp [mul_div_cancel₀ _ h1r_ne]

/-- **Unconditional stiff stage-operator invertibility for `ars443Tableau`**: for every `0 < dt`
and every `0 < ε` (without any smallness bound on `dt / ε`), the shifted implicit stage operator
`LinearMap.id - (dt * ars443Tableau.implicit.matrix i.succ i.succ) •`
`(fderiv ℝ (relaxationSource1D ε) U0).toLinearMap` is bijective for each implicit stage
`i : Fin 4`. -/
theorem bijective_shiftedSourceOp_ars443_relaxation {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (U0 : Fin 2 → ℝ) (i : Fin 4) :
    Function.Bijective
      (LinearMap.id -
        (dt * ars443Tableau.implicit.matrix i.succ i.succ) •
          (fderiv ℝ (relaxationSource1D ε) U0).toLinearMap :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
  rw [ars443Tableau_implicit_diag_succ i]
  exact bijective_shiftedRelaxationPencil (by positivity) hε U0

/-- Unconditional unique solvability of the first boundary stage value equation
`IsFirstBoundaryStageVal (1 / 2) (1 / 2) dt relaxationFlux1D (relaxationSource1D ε) U0 U1` for
every `0 < dt` and `0 < ε` (independent of `dt / ε`). -/
theorem existsUnique_isFirstBoundaryStageVal_relaxation {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (U0 U1 : Fin 2 → ℝ) :
    ∃! Ustage0 : Fin 2 → ℝ,
      IsFirstBoundaryStageVal (1 / 2) (1 / 2) dt relaxationFlux1D (relaxationSource1D ε)
        U0 U1 Ustage0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.id - (dt * (1 / 2 : ℝ)) • (fderiv ℝ (relaxationSource1D ε) U0).toLinearMap
  have hbij : Function.Bijective L := bijective_shiftedRelaxationPencil (by positivity) hε U0
  have heq : ∀ Ustage0 : Fin 2 → ℝ,
      IsFirstBoundaryStageVal (1 / 2) (1 / 2) dt relaxationFlux1D (relaxationSource1D ε)
          U0 U1 Ustage0 ↔
        L Ustage0 = U0 - ((1 / 2 : ℝ) * dt) • (fderiv ℝ relaxationFlux1D U0) U1 := by
    intro Ustage0
    rw [isFirstBoundaryStageVal_iff]
    have hlin : (fderiv ℝ (relaxationSource1D ε) U0) Ustage0 = relaxationSource1D ε Ustage0 := by
      rw [fderiv_relaxationSource1D_apply, relaxationSource1D_apply]
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, hlin]
    constructor <;> intro h
    · conv_lhs => enter [1]; rw [h]
      abel
    · rw [← h]; abel
  simp_rw [heq]
  exact hbij.existsUnique _

/-- Unconditional unique solvability of the differentiated first boundary stage equation
`IsFirstBoundaryStageDeriv (1 / 2) (1 / 2) dt relaxationFlux1D (relaxationSource1D ε)`
`U0 U1 U2 Ustage0` for every `0 < dt` and `0 < ε` (independent of `dt / ε`). -/
theorem existsUnique_isFirstBoundaryStageDeriv_relaxation {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (U0 U1 U2 Ustage0 : Fin 2 → ℝ) :
    ∃! Ustage1 : Fin 2 → ℝ,
      IsFirstBoundaryStageDeriv (1 / 2) (1 / 2) dt relaxationFlux1D (relaxationSource1D ε)
        U0 U1 U2 Ustage0 Ustage1 :=
  existsUnique_isFirstBoundaryStageDeriv (1 / 2) (1 / 2) dt relaxationFlux1D U0 U1 U2
    (bijective_shiftedRelaxationPencil (by positivity) hε Ustage0)

end Example2LinearRelaxation

/-! ### Example 3: 1D Nonlinear Stiff Relaxation System -/

section Example3NonlinearRelaxation

/-- Nonlinear relaxation flux `F(u, v) = (v, u + (1 / 2)(u + v)^2)` (`M = 2`). -/
noncomputable def nonlinearRelaxationFlux1D (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, u 0 + (1 / 2) * (u 0 + u 1) ^ 2]
lemma nonlinearRelaxationFlux1D_def :
    nonlinearRelaxationFlux1D =
      fun u : Fin 2 → ℝ ↦ ![u 1, u 0 + (1 / 2) * (u 0 + u 1) ^ 2] := by rfl
@[simp, grind =] lemma nonlinearRelaxationFlux1D_apply (u : Fin 2 → ℝ) :
    nonlinearRelaxationFlux1D u = ![u 1, u 0 + (1 / 2) * (u 0 + u 1) ^ 2] := by rfl

/-- Nonlinear stiff relaxation source `Q_ε(u, v) = (0, -(1 / ε)(u + v + (u + v)^2))` (`M = 2`). -/
noncomputable def nonlinearRelaxationSource1D (ε : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -(1 / ε) * (u 0 + u 1 + (u 0 + u 1) ^ 2)]
lemma nonlinearRelaxationSource1D_def (ε : ℝ) :
    nonlinearRelaxationSource1D ε =
      fun u : Fin 2 → ℝ ↦ ![0, -(1 / ε) * (u 0 + u 1 + (u 0 + u 1) ^ 2)] := by rfl
@[simp, grind =] lemma nonlinearRelaxationSource1D_apply (ε : ℝ) (u : Fin 2 → ℝ) :
    nonlinearRelaxationSource1D ε u = ![0, -(1 / ε) * (u 0 + u 1 + (u 0 + u 1) ^ 2)] := by rfl

/-- State-dependent flux Jacobian matrix `[[0, 1], [1 + u_0 + u_1, u_0 + u_1]]` of
`nonlinearRelaxationFlux1D`. -/
def nonlinearRelaxationJacobian1D (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 + u 0 + u 1 | _, _ => u 0 + u 1
lemma nonlinearRelaxationJacobian1D_def (u : Fin 2 → ℝ) :
    nonlinearRelaxationJacobian1D u = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 + u 0 + u 1 | _, _ => u 0 + u 1 := by rfl
@[simp, grind =] lemma nonlinearRelaxationJacobian1D_apply (u : Fin 2 → ℝ) (i j : Fin 2) :
    nonlinearRelaxationJacobian1D u i j = match i.1, j.1 with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 + u 0 + u 1 | _, _ => u 0 + u 1 := by rfl

/-- State-dependent left-eigenvector matrix `[[1, 1], [1, -1 / (1 + u_0 + u_1)]]` of the
nonlinear relaxation system. -/
noncomputable def nonlinearRelaxationLeftEig1D (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, _ => 1 | _, 0 => 1 | _, _ => -1 / (1 + u 0 + u 1)
lemma nonlinearRelaxationLeftEig1D_def (u : Fin 2 → ℝ) :
    nonlinearRelaxationLeftEig1D u = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, _ => 1 | _, 0 => 1 | _, _ => -1 / (1 + u 0 + u 1) := by rfl
@[simp, grind =] lemma nonlinearRelaxationLeftEig1D_apply (u : Fin 2 → ℝ) (i j : Fin 2) :
    nonlinearRelaxationLeftEig1D u i j = match i.1, j.1 with
      | 0, _ => 1 | _, 0 => 1 | _, _ => -1 / (1 + u 0 + u 1) := by rfl

/-- State-dependent right-eigenvector matrix `R = L⁻¹` with entries
`[[1 / (2 + s), (1 + s) / (2 + s)], [(1 + s) / (2 + s), -(1 + s) / (2 + s)]]` where
`s = u_0 + u_1`. -/
noncomputable def nonlinearRelaxationRightEig1D (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / (2 + u 0 + u 1) | 0, _ => (1 + u 0 + u 1) / (2 + u 0 + u 1)
    | _, 0 => (1 + u 0 + u 1) / (2 + u 0 + u 1) | _, _ => -(1 + u 0 + u 1) / (2 + u 0 + u 1)
lemma nonlinearRelaxationRightEig1D_def (u : Fin 2 → ℝ) :
    nonlinearRelaxationRightEig1D u = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / (2 + u 0 + u 1) | 0, _ => (1 + u 0 + u 1) / (2 + u 0 + u 1)
      | _, 0 => (1 + u 0 + u 1) / (2 + u 0 + u 1)
      | _, _ => -(1 + u 0 + u 1) / (2 + u 0 + u 1) := by rfl
@[simp, grind =] lemma nonlinearRelaxationRightEig1D_apply (u : Fin 2 → ℝ) (i j : Fin 2) :
    nonlinearRelaxationRightEig1D u i j = match i.1, j.1 with
      | 0, 0 => 1 / (2 + u 0 + u 1) | 0, _ => (1 + u 0 + u 1) / (2 + u 0 + u 1)
      | _, 0 => (1 + u 0 + u 1) / (2 + u 0 + u 1)
      | _, _ => -(1 + u 0 + u 1) / (2 + u 0 + u 1) := by rfl

private lemma hasFDerivAt_nonlinearRelaxationFlux1D (u : Fin 2 → ℝ) :
    HasFDerivAt nonlinearRelaxationFlux1D
      (nonlinearRelaxationJacobian1D u).mulVecLin.toContinuousLinearMap u := by
  refine hasFDerivAt_pi'' fun m ↦ ?_
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := u)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := u)
  fin_cases m
  · refine hp1.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nonlinearRelaxationJacobian1D_apply]
  · have h1 := hp0.fun_add ((((hp0.fun_add hp1).pow 2).const_mul (1 / 2 : ℝ)))
    refine h1.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nonlinearRelaxationJacobian1D_apply]
    ring

/-- Fréchet derivative bridge: for every `u v : Fin 2 → ℝ`,
`fderiv ℝ nonlinearRelaxationFlux1D u v = nonlinearRelaxationJacobian1D u *ᵥ v`. -/
theorem fderiv_nonlinearRelaxationFlux1D_apply (u v : Fin 2 → ℝ) :
    fderiv ℝ nonlinearRelaxationFlux1D u v = nonlinearRelaxationJacobian1D u *ᵥ v := by
  rw [(hasFDerivAt_nonlinearRelaxationFlux1D u).fderiv]
  rfl

/-- Right-inverse identity `L(u) * R(u) = 1` whenever `0 < 1 + u 0 + u 1`. -/
theorem nonlinearRelaxationLeftEig1D_mul_right {u : Fin 2 → ℝ} (hu : 0 < 1 + u 0 + u 1) :
    nonlinearRelaxationLeftEig1D u * nonlinearRelaxationRightEig1D u = 1 := by
  have h1 : 1 + u 0 + u 1 ≠ 0 := hu.ne'
  have h2 : 2 + u 0 + u 1 ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, nonlinearRelaxationLeftEig1D_apply,
      nonlinearRelaxationRightEig1D_apply] <;>
    field_simp <;> ring

/-- Left-inverse identity `R(u) * L(u) = 1` whenever `0 < 1 + u 0 + u 1`. -/
theorem nonlinearRelaxationRightEig1D_mul_left {u : Fin 2 → ℝ} (hu : 0 < 1 + u 0 + u 1) :
    nonlinearRelaxationRightEig1D u * nonlinearRelaxationLeftEig1D u = 1 := by
  have h1 : 1 + u 0 + u 1 ≠ 0 := hu.ne'
  have h2 : 2 + u 0 + u 1 ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, nonlinearRelaxationLeftEig1D_apply,
      nonlinearRelaxationRightEig1D_apply] <;>
    field_simp <;> ring

/-- Explicit matrix inverse `(L(u))⁻¹ = R(u)` whenever `0 < 1 + u 0 + u 1`. -/
theorem nonlinearRelaxationLeftEig1D_inv {u : Fin 2 → ℝ} (hu : 0 < 1 + u 0 + u 1) :
    (nonlinearRelaxationLeftEig1D u)⁻¹ = nonlinearRelaxationRightEig1D u :=
  Matrix.inv_eq_right_inv (nonlinearRelaxationLeftEig1D_mul_right hu)

/-- Exact Jacobian diagonalization `L(u) A(u) R(u) = diag(1 + u_0 + u_1, -1)` whenever
`0 < 1 + u 0 + u 1`. -/
theorem nonlinearRelaxation_diagonalize {u : Fin 2 → ℝ} (hu : 0 < 1 + u 0 + u 1) :
    nonlinearRelaxationLeftEig1D u * nonlinearRelaxationJacobian1D u *
        nonlinearRelaxationRightEig1D u =
      Matrix.diagonal ![1 + u 0 + u 1, -1] := by
  have h1 : 1 + u 0 + u 1 ≠ 0 := hu.ne'
  have h2 : 2 + u 0 + u 1 ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, nonlinearRelaxationLeftEig1D_apply,
      nonlinearRelaxationJacobian1D_apply, nonlinearRelaxationRightEig1D_apply] <;>
    field_simp <;> ring

/-- Hyperbolicity positivity condition `0 < 1 + u + v` along `relaxationSol1D`. -/
theorem one_add_sum_relaxationSol1D_pos (t x : ℝ) :
    0 < 1 + relaxationSol1D t x 0 + relaxationSol1D t x 1 := by
  simp [relaxationSol1D_apply]

/-- `relaxationSol1D` solves the nonlinear relaxation balance law on `Set.univ` for every
positive parameter `0 < ε`. -/
theorem isHyperbolicSourceSolution1D_nonlinearRelaxation {ε : ℝ} (hε : 0 < ε) :
    IsHyperbolicSourceSolution1D nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
      relaxationSol1D Set.univ := by
  have hε_pos : 0 < ε := hε
  rw [isHyperbolicSourceSolution1D_iff]
  intro t x _
  have ht0 := hasDerivAt_exp_add_left t x
  have hx0 := hasDerivAt_exp_add_right t x
  have hdt : HasDerivAt (fun τ ↦ relaxationSol1D τ x)
      ![Real.exp (t + x), -Real.exp (t + x)] t := by
    rw [hasDerivAt_pi]
    intro m; fin_cases m
    · simp_rw [relaxationSol1D_apply]; exact ht0
    · simp_rw [relaxationSol1D_apply]; exact ht0.fun_neg
  have hdx : HasDerivAt (fun ξ ↦ nonlinearRelaxationFlux1D (relaxationSol1D t ξ))
      ![-Real.exp (t + x), Real.exp (t + x)] x := by
    rw [hasDerivAt_pi]
    intro m; fin_cases m
    · simp_rw [nonlinearRelaxationFlux1D_apply, relaxationSol1D_apply]
      exact hx0.fun_neg
    · simp only [nonlinearRelaxationFlux1D_apply, relaxationSol1D_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      exact hx0
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ext m; fin_cases m <;>
    simp [nonlinearRelaxationSource1D_apply, relaxationSol1D_apply]

/-- Hyperbolicity positivity condition `0 < 1 + u + v` along `relaxationLayerSol1D ε` for
`0 < ε`. -/
theorem one_add_sum_relaxationLayerSol1D_pos {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    0 < 1 + relaxationLayerSol1D ε t x 0 + relaxationLayerSol1D ε t x 1 := by
  have hε_pos : 0 < ε := hε
  simp only [relaxationLayerSol1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [Real.exp_pos (-x / ε)]

/-- For every positive relaxation parameter `0 < ε`, `relaxationLayerSol1D ε` solves the nonlinear
relaxation balance law on `Set.univ`. -/
theorem isHyperbolicSourceSolution1D_nonlinearRelaxationLayer {ε : ℝ} (hε : 0 < ε) :
    IsHyperbolicSourceSolution1D nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
      (relaxationLayerSol1D ε) Set.univ := by
  have hε_pos : 0 < ε := hε
  rw [isHyperbolicSourceSolution1D_iff]
  intro t x _
  have ht0 := hasDerivAt_exp_add_left t x
  have hx0 := hasDerivAt_exp_add_right t x
  have hlayer := hasDerivAt_exp_neg_div ε x
  have hsq : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * Real.exp (-ξ / ε) ^ 2)
      (-(1 / ε) * Real.exp (-x / ε) ^ 2) x :=
    ((hlayer.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hdt : HasDerivAt (fun τ ↦ relaxationLayerSol1D ε τ x)
      ![Real.exp (t + x), -Real.exp (t + x)] t := by
    rw [hasDerivAt_pi]; intro m; fin_cases m
    · exact ht0.add_const (Real.exp (-x / ε))
    · exact ht0.fun_neg
  have hdx : HasDerivAt (fun ξ ↦ nonlinearRelaxationFlux1D (relaxationLayerSol1D ε t ξ))
      ![-Real.exp (t + x),
        Real.exp (t + x) + -(1 / ε) * Real.exp (-x / ε) + -(1 / ε) * Real.exp (-x / ε) ^ 2] x := by
    rw [hasDerivAt_pi]; intro m; fin_cases m
    · exact hx0.fun_neg
    · simp only [nonlinearRelaxationFlux1D_apply, relaxationLayerSol1D_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_neg_cancel_comm]
      exact (hx0.fun_add hlayer).fun_add hsq
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ext m; fin_cases m
  · simp [nonlinearRelaxationSource1D_apply]
  · simp [nonlinearRelaxationSource1D_apply, relaxationLayerSol1D_apply]; ring

/-- Kreiss bijectivity for the nonlinear relaxation system under `0 < 1 + U0 0 + U0 1` for both
`relaxationInflowBC1D` and `relaxationLayerInflowBC1D`. -/
theorem bijective_ilwKreissLinearMap_nonlinearRelaxation (tn : ℝ) (U0 : Fin 2 → ℝ)
    (hU0 : 0 < 1 + U0 0 + U0 1) :
    Function.Bijective
        (ilwKreissLinearMap (nonlinearRelaxationLeftEig1D U0) nonlinearRelaxationFlux1D
          relaxationInflowBC1D tn U0) ∧
      Function.Bijective
        (ilwKreissLinearMap (nonlinearRelaxationLeftEig1D U0) nonlinearRelaxationFlux1D
          relaxationLayerInflowBC1D tn U0) := by
  have hbij_of : ∀ (B : (Fin 2 → ℝ) → ℝ → (Fin 1 → ℝ)),
      fderiv ℝ (fun u ↦ B u tn) U0 = projFirstCLM →
      Function.Bijective (ilwKreissLinearMap (nonlinearRelaxationLeftEig1D U0)
        nonlinearRelaxationFlux1D B tn U0) := by
    intro B hB
    have hKreiss_eq : ∀ v : Fin 2 → ℝ,
        ilwKreissLinearMap (nonlinearRelaxationLeftEig1D U0) nonlinearRelaxationFlux1D B tn U0 v =
          (fun m ↦ (nonlinearRelaxationLeftEig1D U0 *ᵥ v) m.1, ![v 1]) := fun v ↦ by
      rw [ilwKreissLinearMap_apply, fderiv_nonlinearRelaxationFlux1D_apply, hB]
      refine Prod.ext rfl ?_
      ext m; fin_cases m
      simp [projFirstCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        nonlinearRelaxationJacobian1D_apply]
    let s : ℝ := 1 + U0 0 + U0 1
    have hs : s ≠ 0 := hU0.ne'
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun pq ↦ ![pq.1 ⟨1, le_rfl⟩ + pq.2 0 / s, pq.2 0], fun v ↦ ?_, fun pq ↦ ?_⟩
    · rw [hKreiss_eq]
      ext m; fin_cases m
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nonlinearRelaxationLeftEig1D_apply, s]
        field_simp; ring
      · simp
    · rw [hKreiss_eq]
      refine Prod.ext ?_ ?_
      · ext ⟨m, hm⟩
        have hm1 : m = 1 := Fin.ext (by omega)
        subst hm1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nonlinearRelaxationLeftEig1D_apply, s]
        field_simp; ring
      · ext m; fin_cases m; rfl
  exact ⟨hbij_of relaxationInflowBC1D (fderiv_relaxationInflowBC1D tn U0),
    hbij_of relaxationLayerInflowBC1D (fderiv_relaxationLayerInflowBC1D tn U0)⟩

/-- Direct instantiation of `existsUnique_isILWBoundaryFirst` and `isILWBoundaryFirst_of_solution`
for both analytical solutions (`relaxationSol1D` and `relaxationLayerSol1D ε`) of the nonlinear
stiff relaxation system at `x_b = 0` for `0 < ε`. -/
theorem existsUnique_isILWBoundaryFirst_nonlinearRelaxation {ε : ℝ} (hε : 0 < ε) (tn : ℝ)
    (Vstar1 : Fin 2 → ℝ) :
    (∃! U1 : Fin 2 → ℝ,
        IsILWBoundaryFirst (nonlinearRelaxationLeftEig1D (relaxationSol1D tn 0))
          nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
          relaxationInflowBC1D tn (relaxationSol1D tn 0) Vstar1 U1) ∧
      IsILWBoundaryFirst (nonlinearRelaxationLeftEig1D (relaxationSol1D tn 0))
        nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
        relaxationInflowBC1D tn (relaxationSol1D tn 0)
        (nonlinearRelaxationLeftEig1D (relaxationSol1D tn 0) *ᵥ deriv (relaxationSol1D tn) 0)
        (deriv (relaxationSol1D tn) 0) ∧
      (∃! U1 : Fin 2 → ℝ,
        IsILWBoundaryFirst (nonlinearRelaxationLeftEig1D (relaxationLayerSol1D ε tn 0))
          nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
          relaxationLayerInflowBC1D tn (relaxationLayerSol1D ε tn 0) Vstar1 U1) ∧
      IsILWBoundaryFirst (nonlinearRelaxationLeftEig1D (relaxationLayerSol1D ε tn 0))
        nonlinearRelaxationFlux1D (nonlinearRelaxationSource1D ε)
        relaxationLayerInflowBC1D tn (relaxationLayerSol1D ε tn 0)
        (nonlinearRelaxationLeftEig1D (relaxationLayerSol1D ε tn 0) *ᵥ
          deriv (relaxationLayerSol1D ε tn) 0)
        (deriv (relaxationLayerSol1D ε tn) 0) := by
  have hF : ∀ U0, DifferentiableAt ℝ nonlinearRelaxationFlux1D U0 := fun U0 ↦
    (hasFDerivAt_nonlinearRelaxationFlux1D U0).differentiableAt
  have hfst : Differentiable ℝ (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiable.comp
      differentiable_fst
  have hsnd : Differentiable ℝ (fun p : (Fin 2 → ℝ) × ℝ ↦ Real.exp p.2) :=
    Real.differentiable_exp.comp differentiable_snd
  have hB1 : DifferentiableAt ℝ (Function.uncurry relaxationInflowBC1D)
      (relaxationSol1D tn 0, tn) := by
    have hfun : Function.uncurry relaxationInflowBC1D =
        fun p : (Fin 2 → ℝ) × ℝ ↦ ![p.1 0 - Real.exp p.2] := by
      ext ⟨u, t⟩ m; fin_cases m; simp [relaxationInflowBC1D_apply]
    rw [hfun]
    exact (differentiable_pi.mpr fun m ↦ by fin_cases m; exact hfst.fun_sub hsnd).differentiableAt
  have hB2 : DifferentiableAt ℝ (Function.uncurry relaxationLayerInflowBC1D)
      (relaxationLayerSol1D ε tn 0, tn) :=
    (differentiable_pi.mpr fun m ↦ by
      fin_cases m; exact hfst.fun_sub (hsnd.add_const 1)).differentiableAt
  have hUt1 : DifferentiableAt ℝ (fun t ↦ relaxationSol1D t 0) tn := by
    rw [relaxationSol1D_def]
    exact differentiableAt_pi.mpr fun m ↦ by
      fin_cases m
      · exact (hasDerivAt_exp_add_left tn 0).differentiableAt
      · exact (hasDerivAt_exp_add_left tn 0).fun_neg.differentiableAt
  have hUx1 : DifferentiableAt ℝ (relaxationSol1D tn) 0 := by
    rw [relaxationSol1D_def]
    exact differentiableAt_pi.mpr fun m ↦ by
      fin_cases m
      · exact (hasDerivAt_exp_add_right tn 0).differentiableAt
      · exact (hasDerivAt_exp_add_right tn 0).fun_neg.differentiableAt
  have hUt2 : DifferentiableAt ℝ (fun t ↦ relaxationLayerSol1D ε t 0) tn :=
    differentiableAt_pi.mpr fun m ↦ by
      fin_cases m
      · exact ((hasDerivAt_exp_add_left tn 0).add_const (Real.exp (-0 / ε))).differentiableAt
      · exact (hasDerivAt_exp_add_left tn 0).fun_neg.differentiableAt
  have hUx2 : DifferentiableAt ℝ (relaxationLayerSol1D ε tn) 0 :=
    differentiableAt_pi.mpr fun m ↦ by
      fin_cases m
      · exact ((hasDerivAt_exp_add_right tn 0).fun_add
          (hasDerivAt_exp_neg_div ε 0)).differentiableAt
      · exact (hasDerivAt_exp_add_right tn 0).fun_neg.differentiableAt
  have hKreiss1 := (bijective_ilwKreissLinearMap_nonlinearRelaxation tn (relaxationSol1D tn 0)
    (one_add_sum_relaxationSol1D_pos tn 0)).1
  have hKreiss2 := (bijective_ilwKreissLinearMap_nonlinearRelaxation tn
    (relaxationLayerSol1D ε tn 0) (one_add_sum_relaxationLayerSol1D_pos hε tn 0)).2
  refine ⟨existsUnique_isILWBoundaryFirst (nonlinearRelaxationSource1D ε) Vstar1 hKreiss1, ?_,
    existsUnique_isILWBoundaryFirst (nonlinearRelaxationSource1D ε) Vstar1 hKreiss2, ?_⟩
  · exact (isILWBoundaryFirst_of_solution (nonlinearRelaxationLeftEig1D (relaxationSol1D tn 0))
      (isHyperbolicSourceSolution1D_nonlinearRelaxation hε) (Set.mem_univ 0)
      (fun t ↦ (relaxationSol1D_boundary t).2.2.1) (hF _) hB1 hUt1 hUx1).2
  · exact (isILWBoundaryFirst_of_solution
      (nonlinearRelaxationLeftEig1D (relaxationLayerSol1D ε tn 0))
      (isHyperbolicSourceSolution1D_nonlinearRelaxationLayer hε) (Set.mem_univ 0)
      (fun t ↦ ((isHyperbolicSourceSolution1D_relaxationLayer hε).2 t).2.2.1)
      (hF _) hB2 hUt2 hUx2).2

end Example3NonlinearRelaxation

end Papers.arxiv_1908_01027
