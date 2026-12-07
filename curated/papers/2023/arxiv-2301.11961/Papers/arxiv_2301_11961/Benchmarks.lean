module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.arxiv_2301_11961.EvaluationAndObservation
public import Papers.arxiv_2301_11961.FourierDecoder
public import Papers.arxiv_2301_11961.WoodburyAndRegularization

/-!
# Numerical Benchmark Models, KS Stencil Consistency, and Joint Witness

Formalizes the three numerical benchmark dynamical systems in Section 5
of Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett, *Reduced-Order Autodifferentiable
Ensemble Kalman Filters* (`ROAD-EnKF.tex`):
1. **Embedded chaotic Lorenz-63**: `lorenz63VectorField`, `stdLorenz63VectorField`, $C^\infty$
   smoothness, complete classification of the origin and chaotic-wing equilibria
   $(\pm 6\sqrt{2}, \pm 6\sqrt{2}, 27)$, $z$-axis rotation equivariance, constant negative
   phase-space divergence $-\frac{41}{3} < 0$, the classical Legendre polynomial design matrix
   `legendreDesignMatrix` (via `Polynomial.legendre`), `lorenz63LegendreDecoder`, failure of literal
   output-rescaling $1$-homogeneity for `2 ≤ du` (benchmark counterexample for Erratum #2), and
   `lorenz63TrueReducedSSM`.
2. **Semi-discrete viscous Burgers equation (`\label{ssec:Burgers}`,
   `\label{eq:burgers}`–`\label{eq:burgers_discretized_init}`)**: `burgersLaplacianTerm`,
   `burgersAdvectionTerm`, `burgersSemiDiscreteRHS`, sinusoidal initial state `burgersSinInit` on
   `uniformSpatialGrid`, homogeneous Dirichlet boundary preservation under `eulerStep` and
   `rk4Step`, discrete summation-by-parts viscous energy dissipation, and exact Laplacian vanishing
   on affine spatial profiles.
3. **Semi-discrete Kuramoto–Sivashinsky equation (`\label{ssec:KS}`,
   `\label{eq:KS}`–`\label{eq:KS_discretized}`) & Source Erratum #3**: disproof of the printed
   fourth-difference stencil `ksFourthDiffPrinted` on smooth linear profiles, sharp polynomial
   consistency of the repaired stencil `ksFourthDiffRepaired` up to degree $4$, Dirichlet–Neumann
   ghost-node extension `ksGhostExtend`, centered boundary-derivative vanishing, and
   `ksSemiDiscreteRHS` boundary preservation under `eulerStep` and `rk4Step`.
4. **Intended-domain partial-observation benchmark witness**:
   `exists_lorenz63_fnd_partialObs_benchmark_witness` jointly instantiating Lorenz-63 RK4 latent
   dynamics, `lorenz63LegendreDecoder 6`, a smooth multi-layer `fourierNeuralDecoder`, partial
   observation `Fin 4 ↪ Fin 6`, $O(N^3)$ Woodbury EnKF updates (`dz = 3`, `N = 3 < dy = 4 < 6`),
   Table 1 Tikhonov augmentation (`σ = 2`), and positive-denominator `reconstructionRMSE` and
   `forecastRMSE`.

## Main declarations

- Embedded Lorenz-63: `Papers.arxiv_2301_11961.lorenz63VectorField`,
  `Papers.arxiv_2301_11961.stdLorenz63VectorField`,
  `Papers.arxiv_2301_11961.stdLorenz63WingPlus`, `Papers.arxiv_2301_11961.stdLorenz63WingMinus`,
  `Papers.arxiv_2301_11961.stdLorenz63VectorField_eq_zero_iff`,
  `Papers.arxiv_2301_11961.lorenz63ZSymmetry`,
  `Papers.arxiv_2301_11961.lorenz63VectorField_zSymmetry`,
  `Papers.arxiv_2301_11961.euclideanDivergence`,
  `Papers.arxiv_2301_11961.euclideanDivergence_lorenz63`,
  `Papers.arxiv_2301_11961.euclideanDivergence_stdLorenz63`,
  `Papers.arxiv_2301_11961.legendreGridNode`, `Papers.arxiv_2301_11961.legendreDesignMatrix`,
  `Papers.arxiv_2301_11961.lorenz63CubicFeatures`,
  `Papers.arxiv_2301_11961.lorenz63LegendreDecoder`,
  `Papers.arxiv_2301_11961.outputRescaledDecoder_lorenz63LegendreDecoder_ne`,
  `Papers.arxiv_2301_11961.lorenz63TrueReducedSSM`.
- Viscous Burgers discretization: `Papers.arxiv_2301_11961.burgersLaplacianTerm`,
  `Papers.arxiv_2301_11961.burgersAdvectionTerm`,
  `Papers.arxiv_2301_11961.burgersSemiDiscreteRHS`, `Papers.arxiv_2301_11961.burgersSinInit`,
  `Papers.arxiv_2301_11961.sum_mul_burgersLaplacianTerm_eq`,
  `Papers.arxiv_2301_11961.burgers_viscous_dissipation_nonpos`,
  `Papers.arxiv_2301_11961.burgersLaplacianTerm_affine_grid_eq_zero`.
- Kuramoto–Sivashinsky discretization & Erratum #3: `Papers.arxiv_2301_11961.ksFourthDiffPrinted`,
  `Papers.arxiv_2301_11961.ksFourthDiffRepaired`,
  `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_eq`,
  `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_ne_zero`,
  `Papers.arxiv_2301_11961.ksFourthDiffRepaired_cubic_eq_zero`,
  `Papers.arxiv_2301_11961.ksFourthDiffRepaired_quartic_eq`,
  `Papers.arxiv_2301_11961.ksGhostExtend`, `Papers.arxiv_2301_11961.ksSemiDiscreteRHS`,
  `Papers.arxiv_2301_11961.exists_lorenz63_fnd_partialObs_benchmark_witness`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Subsection 5.1 (`\label{ssec:L63}`, lines 533–578,
  Table 1 `\label{tb:exp_network_param}`): `lorenz63VectorField`, `stdLorenz63VectorField`,
  `legendreDesignMatrix`, `lorenz63CubicFeatures`, `lorenz63LegendreDecoder`,
  `lorenz63TrueReducedSSM`.
- Subsection 5.2 (`\label{ssec:Burgers}`, lines 650–674):
  `burgersLaplacianTerm`, `burgersAdvectionTerm`, `burgersSemiDiscreteRHS`, `burgersSinInit`,
  `sum_mul_burgersLaplacianTerm_eq`, `burgers_viscous_dissipation_nonpos`.
- Subsection 5.3 (`\label{ssec:KS}`, lines 762–785):
  `ksFourthDiffPrinted`, `ksFourthDiffRepaired`, `ksGhostExtend`, `ksSemiDiscreteRHS`.

## Formalization Notes

- **Erratum #3 (Section 5.3, line 775, `\label{eq:KS_discretized}` — typographic duplicate index in
  fourth-derivative stencil)**:
  1. *Location*: Subsection 5.3, equation `\label{eq:KS_discretized}`, line 775
     prints the fourth-derivative term as
     $-\nu \frac{u^{(i-2)} - 4 u^{(i-1)} + 6 u^{(i)} - 4 u^{(i+2)} + u^{(i+2)}}{\Delta x^4}$,
     repeating $u^{(i+2)}$ instead of $-4 u^{(i+1)} + u^{(i+2)}$.
  2. *Counterexample*: On the smooth linear profile $u(k) = a + b k \Delta x$ (whose analytical
     fourth derivative $\partial_x^4 (a + b x) \equiv 0$), the printed stencil evaluates to
     $-4 b / \Delta x^3 \ne 0$ whenever $b \ne 0$ and $\Delta x \ne 0$, diverging at rate
     $O(\Delta x^{-3})$ as $\Delta x \to 0^+$.
  3. *Lean disproof*: `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_eq` and
     `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_ne_zero`.
  4. *Sharp repair*: `Papers.arxiv_2301_11961.ksFourthDiffRepaired`, which vanishes identically
  on all cubic polynomials
     (`Papers.arxiv_2301_11961.ksFourthDiffRepaired_cubic_eq_zero`) and reproduces the exact
  fourth
     derivative $24 c_4 = 4! c_4$ on all quartic polynomials
     (`Papers.arxiv_2301_11961.ksFourthDiffRepaired_quartic_eq`).
- **Benchmark manifestation of Erratum #2 (Section 4.3, line 441 vs. Section 5.1)**:
  `Papers.arxiv_2301_11961.outputRescaledDecoder_lorenz63LegendreDecoder_ne`
  proves that the paper's own cubic Legendre benchmark decoder `lorenz63LegendreDecoder du`
  (`2 ≤ du`) violates literal output rescaling $\frac{1}{2} D(2 z) = D(z)$ at $z = (40, 0, 0)^\top$.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace

namespace Polynomial

/-- Classical Legendre polynomial $P_n \in \mathbb{Q}[X]$ obtained from
`Polynomial.shiftedLegendre` via the affine change of variable $x \mapsto (1 - x) / 2$. -/
noncomputable def legendre (n : ℕ) : Polynomial ℚ :=
  ((shiftedLegendre n).map (algebraMap ℤ ℚ)).comp (C (1 / 2 : ℚ) * (1 - X))

/-- Evaluation of the classical Legendre polynomial $P_n$ at $1$ equals $1$. -/
theorem aeval_one_legendre {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (1 : R) (legendre n) = 1 := by
  simp only [legendre, aeval_comp, aeval_map_algebraMap, map_mul, aeval_C, map_sub, map_one,
    aeval_X, sub_self, mul_zero]
  rw [shiftedLegendre, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- Evaluation of the classical Legendre polynomial $P_n$ at $-1$ equals $(-1)^n$. -/
theorem aeval_neg_one_legendre {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (-1 : R) (legendre n) = (-1 : R) ^ n := by
  have hhalf : (algebraMap ℚ R) (1 / 2 : ℚ) * (1 - (-1 : R)) = 1 := by
    have h2 : (algebraMap ℚ R) (2 : ℚ) = (2 : R) := map_ofNat (algebraMap ℚ R) 2
    have h12 : (algebraMap ℚ R) (1 / 2 : ℚ) * (2 : R) = 1 := by
      rw [← h2, ← map_mul, one_div_mul_cancel two_ne_zero, map_one]
    simpa [sub_neg_eq_add, one_add_one_eq_two] using h12
  simp only [legendre, aeval_comp, aeval_map_algebraMap, map_mul, aeval_C, map_sub, map_one,
    aeval_X, hhalf]
  rw [shiftedLegendre_eval_symm n (1 : R), sub_self]
  have h0 : aeval (0 : R) (shiftedLegendre n) = 1 := by
    rw [shiftedLegendre, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  rw [h0, mul_one]

end Polynomial

namespace Papers.arxiv_2301_11961

/-! ### 3. Section 5.1: Embedded Chaotic Lorenz-63 and Legendre Cubic Decoder -/

section EmbeddedLorenz63

/-- Three-dimensional Lorenz-63 vector field
$g(z) = (\sigma (z_1 - z_0),\, z_0 (\rho - z_2) - z_1,\, z_0 z_1 - \beta z_2)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenz63VectorField (σ ρ β : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (z.ofLp 1 - z.ofLp 0),
    z.ofLp 0 * (ρ - z.ofLp 2) - z.ofLp 1, z.ofLp 0 * z.ofLp 1 - β * z.ofLp 2]
lemma lorenz63VectorField_def (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VectorField σ ρ β z = WithLp.toLp 2 ![σ * (z.ofLp 1 - z.ofLp 0),
      z.ofLp 0 * (ρ - z.ofLp 2) - z.ofLp 1, z.ofLp 0 * z.ofLp 1 - β * z.ofLp 2] := rfl
@[simp, grind =] lemma lorenz63VectorField_zero_coord (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (lorenz63VectorField σ ρ β z).ofLp 0 = σ * (z.ofLp 1 - z.ofLp 0) := rfl
@[simp, grind =] lemma lorenz63VectorField_one_coord (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (lorenz63VectorField σ ρ β z).ofLp 1 = z.ofLp 0 * (ρ - z.ofLp 2) - z.ofLp 1 := rfl
@[simp, grind =] lemma lorenz63VectorField_two_coord (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (lorenz63VectorField σ ρ β z).ofLp 2 = z.ofLp 0 * z.ofLp 1 - β * z.ofLp 2 := rfl

/-- Standard chaotic Lorenz-63 vector field with $(\sigma, \rho, \beta) = (10, 28, 8/3)$
(`ROAD-EnKF.tex`, lines 538–542). -/
noncomputable def stdLorenz63VectorField : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  lorenz63VectorField 10 28 (8 / 3)
lemma stdLorenz63VectorField_def : stdLorenz63VectorField = lorenz63VectorField 10 28 (8 / 3) := rfl

/-- $C^\infty$ smoothness of `lorenz63VectorField σ ρ β` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_lorenz63VectorField (σ ρ β : ℝ) : ContDiff ℝ ⊤ (lorenz63VectorField σ ρ β) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hc (i : Fin 3) : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul ((hc 1).sub (hc 0))
  · exact ((hc 0).mul (contDiff_const.sub (hc 2))).sub (hc 1)
  · exact ((hc 0).mul (hc 1)).sub (contDiff_const.mul (hc 2))

/-- Global `ℝ`-differentiability of `lorenz63VectorField σ ρ β`. -/
theorem differentiable_lorenz63VectorField (σ ρ β : ℝ) :
    Differentiable ℝ (lorenz63VectorField σ ρ β) :=
  (contDiff_lorenz63VectorField σ ρ β).differentiable (by simp)

/-- $C^\infty$ smoothness of `stdLorenz63VectorField`. -/
theorem contDiff_stdLorenz63VectorField : ContDiff ℝ ⊤ stdLorenz63VectorField :=
  contDiff_lorenz63VectorField 10 28 (8 / 3)

/-- Global `ℝ`-differentiability of `stdLorenz63VectorField`. -/
theorem differentiable_stdLorenz63VectorField : Differentiable ℝ stdLorenz63VectorField :=
  differentiable_lorenz63VectorField 10 28 (8 / 3)

/-- Positive chaotic-wing equilibrium $c_+ = (6\sqrt{2},\, 6\sqrt{2},\, 27)$ of
`stdLorenz63VectorField`. -/
noncomputable def stdLorenz63WingPlus : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![6 * Real.sqrt 2, 6 * Real.sqrt 2, 27]
lemma stdLorenz63WingPlus_def :
    stdLorenz63WingPlus = WithLp.toLp 2 ![6 * Real.sqrt 2, 6 * Real.sqrt 2, 27] := rfl

/-- Negative chaotic-wing equilibrium $c_- = (-6\sqrt{2},\, -6\sqrt{2},\, 27)$ of
`stdLorenz63VectorField`. -/
noncomputable def stdLorenz63WingMinus : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-6 * Real.sqrt 2, -6 * Real.sqrt 2, 27]
lemma stdLorenz63WingMinus_def :
    stdLorenz63WingMinus = WithLp.toLp 2 ![-6 * Real.sqrt 2, -6 * Real.sqrt 2, 27] := rfl

/-- The origin is an equilibrium point of `lorenz63VectorField σ ρ β` for all parameters. -/
@[simp, grind =] theorem lorenz63VectorField_zero (σ ρ β : ℝ) :
    lorenz63VectorField σ ρ β 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- **Complete equilibrium classification of `stdLorenz63VectorField`**: `z` is a fixed point of the
standard Lorenz-63 vector field iff `z = 0`, `z = stdLorenz63WingPlus`, or
`z = stdLorenz63WingMinus`. -/
theorem stdLorenz63VectorField_eq_zero_iff (z : EuclideanSpace ℝ (Fin 3)) :
    stdLorenz63VectorField z = 0 ↔
      z = 0 ∨ z = stdLorenz63WingPlus ∨ z = stdLorenz63WingMinus := by
  have hsq72 : (6 * Real.sqrt 2) ^ 2 = (72 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; norm_num
  constructor
  · intro hz
    have h0 : 10 * (z.ofLp 1 - z.ofLp 0) = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) hz
    have h1 : z.ofLp 0 * (28 - z.ofLp 2) - z.ofLp 1 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) hz
    have h2 : z.ofLp 0 * z.ofLp 1 - 8 / 3 * z.ofLp 2 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) hz
    have hz10 : z.ofLp 1 = z.ofLp 0 := by linarith
    have hprod : z.ofLp 0 * (27 - z.ofLp 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hz0 | hz27
    · left
      have hz1 : z.ofLp 1 = 0 := by linarith
      have hz2 : z.ofLp 2 = 0 := by nlinarith
      ext i; fin_cases i <;> simp [hz0, hz1, hz2]
    · right
      have hz2 : z.ofLp 2 = 27 := by linarith
      have hsq : z.ofLp 0 ^ 2 = (6 * Real.sqrt 2) ^ 2 := by
        rw [hz10, hz2] at h2; rw [hsq72]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left; ext i; fin_cases i <;> simp [stdLorenz63WingPlus_def, hpos, hz10, hz2]
      · right; ext i; fin_cases i <;> simp [stdLorenz63WingMinus_def, hneg, hz10, hz2]
  · rintro (rfl | rfl | rfl)
    · exact lorenz63VectorField_zero 10 28 (8 / 3)
    · ext i; fin_cases i <;> simp [stdLorenz63VectorField_def, stdLorenz63WingPlus_def] <;>
        nlinarith [hsq72]
    · ext i; fin_cases i <;> simp [stdLorenz63VectorField_def, stdLorenz63WingMinus_def] <;>
        nlinarith [hsq72]

/-- $z$-axis $\pi$-rotation involution $(z_0, z_1, z_2) \mapsto (-z_0, -z_1, z_2)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenz63ZSymmetry (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-z.ofLp 0, -z.ofLp 1, z.ofLp 2]
lemma lorenz63ZSymmetry_def (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63ZSymmetry z = WithLp.toLp 2 ![-z.ofLp 0, -z.ofLp 1, z.ofLp 2] := rfl
@[simp, grind =] theorem lorenz63ZSymmetry_involutive (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63ZSymmetry (lorenz63ZSymmetry z) = z := by
  ext i; fin_cases i <;> simp [lorenz63ZSymmetry_def]

/-- `lorenz63ZSymmetry` swaps `stdLorenz63WingPlus` and `stdLorenz63WingMinus`. -/
theorem lorenz63ZSymmetry_wingPlus : lorenz63ZSymmetry stdLorenz63WingPlus = stdLorenz63WingMinus :=
  by ext i; fin_cases i <;> simp [lorenz63ZSymmetry_def, stdLorenz63WingPlus_def,
      stdLorenz63WingMinus_def]

/-- **Equivariance of `lorenz63VectorField` under $z$-axis $\pi$-rotation**:
$g(-z_0, -z_1, z_2) = (-g_0(z), -g_1(z), g_2(z))$. -/
theorem lorenz63VectorField_zSymmetry (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VectorField σ ρ β (lorenz63ZSymmetry z) =
      lorenz63ZSymmetry (lorenz63VectorField σ ρ β z) := by
  ext i; fin_cases i <;> simp [lorenz63ZSymmetry_def] <;> ring

/-- Coordinatewise Euclidean divergence $\nabla \cdot F(z) = \sum_{i : \mathrm{Fin}\,d}
\left.\frac{\mathrm{d}}{\mathrm{d}s} F_i(z + s e_i)\right|_{s=0}$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanDivergence {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, deriv (fun s : ℝ ↦ (F (z + s • EuclideanSpace.single i (1 : ℝ))).ofLp i) 0
lemma euclideanDivergence_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    euclideanDivergence F z =
      ∑ i : Fin d, deriv (fun s : ℝ ↦ (F (z + s • EuclideanSpace.single i (1 : ℝ))).ofLp i) 0 := rfl

/-- **Constant phase-space divergence of Lorenz-63**: $\nabla \cdot g(z) = -(\sigma + 1 + \beta)$ at
every point $z \in \mathbb{R}^3$. -/
theorem euclideanDivergence_lorenz63 (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    euclideanDivergence (lorenz63VectorField σ ρ β) z = -(σ + 1 + β) := by
  rw [euclideanDivergence_def, Fin.sum_univ_three]
  have hd0 : HasDerivAt (fun s : ℝ ↦
      (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 0 (1 : ℝ))).ofLp 0) (-σ) 0 := by
    have hfun : (fun s : ℝ ↦
        (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 0 (1 : ℝ))).ofLp 0) =
        fun s : ℝ ↦ σ * (z.ofLp 1 - z.ofLp 0) + (-σ) * s := by funext s; simp; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-σ)).const_add (σ * (z.ofLp 1 - z.ofLp 0))
  have hd1 : HasDerivAt (fun s : ℝ ↦
      (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 1 (1 : ℝ))).ofLp 1) (-1) 0 := by
    have hfun : (fun s : ℝ ↦
        (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 1 (1 : ℝ))).ofLp 1) =
        fun s : ℝ ↦ (z.ofLp 0 * (ρ - z.ofLp 2) - z.ofLp 1) + (-1) * s := by funext s; simp; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-1)).const_add
      (z.ofLp 0 * (ρ - z.ofLp 2) - z.ofLp 1)
  have hd2 : HasDerivAt (fun s : ℝ ↦
      (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 2 (1 : ℝ))).ofLp 2) (-β) 0 := by
    have hfun : (fun s : ℝ ↦
        (lorenz63VectorField σ ρ β (z + s • EuclideanSpace.single 2 (1 : ℝ))).ofLp 2) =
        fun s : ℝ ↦ (z.ofLp 0 * z.ofLp 1 - β * z.ofLp 2) + (-β) * s := by funext s; simp; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-β)).const_add
      (z.ofLp 0 * z.ofLp 1 - β * z.ofLp 2)
  rw [hd0.deriv, hd1.deriv, hd2.deriv]; ring

/-- **Strict phase-space volume contraction of `stdLorenz63VectorField`**:
$\nabla \cdot g_{\mathrm{std}}(z) = -\frac{41}{3} < 0$ everywhere on $\mathbb{R}^3$. -/
theorem euclideanDivergence_stdLorenz63 (z : EuclideanSpace ℝ (Fin 3)) :
    euclideanDivergence stdLorenz63VectorField z = -(41 / 3 : ℝ) ∧
      euclideanDivergence stdLorenz63VectorField z < 0 := by
  rw [stdLorenz63VectorField_def, euclideanDivergence_lorenz63]; constructor <;> norm_num

/-- Uniform collocation node $x_i = -1 + \frac{2 i}{d_u - 1} \in [-1, 1]$ for discretizing classical
Legendre polynomials over `du` points (`ROAD-EnKF.tex`, Section 5.1, line 545). -/
noncomputable def legendreGridNode (du : ℕ) (i : Fin du) : ℝ :=
  -1 + 2 * (i.val : ℝ) / ((du : ℝ) - 1)
lemma legendreGridNode_def (du : ℕ) (i : Fin du) :
    legendreGridNode du i = -1 + 2 * (i.val : ℝ) / ((du : ℝ) - 1) := rfl
@[simp, grind =] theorem legendreGridNode_zero {du : ℕ} (hdu : 0 < du) :
    legendreGridNode du ⟨0, hdu⟩ = -1 := by simp [legendreGridNode_def]

/-- Right endpoint identity `legendreGridNode du ⟨du - 1, _⟩ = 1` for `2 ≤ du`. -/
theorem legendreGridNode_last {du : ℕ} (hdu : 2 ≤ du) :
    legendreGridNode du ⟨du - 1, by omega⟩ = 1 := by
  rw [legendreGridNode_def]
  have hsub : ((du - 1 : ℕ) : ℝ) = (du : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ du)
  have hne : (du : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (du : ℝ) := by exact_mod_cast hdu
    linarith
  rw [hsub, mul_div_cancel_right₀ 2 hne]; ring

/-- Every `legendreGridNode du i` lies in `[-1, 1]` when `2 ≤ du`. -/
theorem legendreGridNode_mem_Icc {du : ℕ} (hdu : 2 ≤ du) (i : Fin du) :
    legendreGridNode du i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < (du : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (du : ℝ) := by exact_mod_cast hdu
    linarith
  have hi_le : (i.val : ℝ) ≤ (du : ℝ) - 1 := by
    have hcast : (i.val : ℝ) + 1 ≤ (du : ℝ) := by exact_mod_cast i.isLt
    linarith
  rw [legendreGridNode_def]
  refine ⟨by linarith [div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg i.val)) hden.le], ?_⟩
  have hdiv : 2 * (i.val : ℝ) / ((du : ℝ) - 1) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  linarith

/-- Classical Legendre polynomial design matrix $D \in \mathbb{R}^{d_u \times 6}$ whose $(i, j)$
entry evaluates `Polynomial.legendre j.val` at `legendreGridNode du i`. -/
noncomputable def legendreDesignMatrix (du : ℕ) : Matrix (Fin du) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ Polynomial.aeval (legendreGridNode du i) (Polynomial.legendre j.val)
lemma legendreDesignMatrix_def (du : ℕ) :
    legendreDesignMatrix du =
      Matrix.of fun i j ↦ Polynomial.aeval (legendreGridNode du i) (Polynomial.legendre j.val) :=
  rfl
@[simp, grind =] lemma legendreDesignMatrix_apply (du : ℕ) (i : Fin du) (j : Fin 6) :
    legendreDesignMatrix du i j =
      Polynomial.aeval (legendreGridNode du i) (Polynomial.legendre j.val) := rfl

/-- At the left endpoint `i = 0`, `legendreDesignMatrix du` evaluates to $(-1)^j$. -/
theorem legendreDesignMatrix_zero_row {du : ℕ} (hdu : 0 < du) (j : Fin 6) :
    legendreDesignMatrix du ⟨0, hdu⟩ j = (-1 : ℝ) ^ j.val := by
  rw [legendreDesignMatrix_apply, legendreGridNode_zero, Polynomial.aeval_neg_one_legendre]

/-- At the right endpoint `i = du - 1` (`2 ≤ du`), every entry of `legendreDesignMatrix du` equals
`1` via `Polynomial.aeval_one_legendre`. -/
theorem legendreDesignMatrix_last_row {du : ℕ} (hdu : 2 ≤ du) (j : Fin 6) :
    legendreDesignMatrix du ⟨du - 1, by omega⟩ j = 1 := by
  rw [legendreDesignMatrix_apply, legendreGridNode_last hdu, Polynomial.aeval_one_legendre]

/-- Six-dimensional linear-and-cubic feature lift
$[z_0/40,\, z_1/40,\, z_2/40,\, (z_0/40)^3,\, (z_1/40)^3,\, (z_2/40)^3]^\top$ in
`\label{eq:l63_dec}`. -/
noncomputable def lorenz63CubicFeatures (z : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ :=
  ![z.ofLp 0 / 40, z.ofLp 1 / 40, z.ofLp 2 / 40,
    (z.ofLp 0 / 40) ^ 3, (z.ofLp 1 / 40) ^ 3, (z.ofLp 2 / 40) ^ 3]
lemma lorenz63CubicFeatures_def (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63CubicFeatures z = ![z.ofLp 0 / 40, z.ofLp 1 / 40, z.ofLp 2 / 40,
      (z.ofLp 0 / 40) ^ 3, (z.ofLp 1 / 40) ^ 3, (z.ofLp 2 / 40) ^ 3] := rfl
@[simp, grind =] theorem lorenz63CubicFeatures_zero : lorenz63CubicFeatures 0 = 0 := by
  ext j; fin_cases j <;> simp [lorenz63CubicFeatures_def]

/-- Odd parity `lorenz63CubicFeatures (-z) = -lorenz63CubicFeatures z`. -/
theorem lorenz63CubicFeatures_neg (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63CubicFeatures (-z) = -lorenz63CubicFeatures z := by
  ext j; fin_cases j <;> simp [lorenz63CubicFeatures_def] <;> ring

/-- Embedded Lorenz-63 true Legendre cubic decoder $\mathcal{D}_{\mathrm{true}} :
\mathbb{R}^3 \to \mathbb{R}^{d_u}$ mapping `z` to `D * lorenz63CubicFeatures z`
(`\label{eq:l63_dec}`, lines 546–556). -/
noncomputable def lorenz63LegendreDecoder (du : ℕ)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin du) :=
  (legendreDesignMatrix du).toEuclideanLin (WithLp.toLp 2 (lorenz63CubicFeatures z))
lemma lorenz63LegendreDecoder_def (du : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63LegendreDecoder du z =
      (legendreDesignMatrix du).toEuclideanLin (WithLp.toLp 2 (lorenz63CubicFeatures z)) := rfl
@[simp, grind =] lemma lorenz63LegendreDecoder_apply (du : ℕ) (z : EuclideanSpace ℝ (Fin 3))
    (i : Fin du) :
    (lorenz63LegendreDecoder du z).ofLp i =
      ∑ j : Fin 6, legendreDesignMatrix du i j * lorenz63CubicFeatures z j := by
  have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (legendreDesignMatrix du)
    (WithLp.toLp 2 (lorenz63CubicFeatures z))) i
  simpa only [lorenz63LegendreDecoder_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h

@[simp] theorem lorenz63LegendreDecoder_zero (du : ℕ) : lorenz63LegendreDecoder du 0 = 0 := by
  ext i; simp [lorenz63LegendreDecoder_apply]

/-- Odd symmetry `lorenz63LegendreDecoder du (-z) = -lorenz63LegendreDecoder du z`. -/
theorem lorenz63LegendreDecoder_neg (du : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63LegendreDecoder du (-z) = -lorenz63LegendreDecoder du z := by
  have hlp : (WithLp.toLp 2 (lorenz63CubicFeatures (-z)) : EuclideanSpace ℝ (Fin 6)) =
      -WithLp.toLp 2 (lorenz63CubicFeatures z) := by
    ext j; exact congrFun (lorenz63CubicFeatures_neg z) j
  rw [lorenz63LegendreDecoder_def, hlp, map_neg, ← lorenz63LegendreDecoder_def]

/-- $C^\infty$ smoothness of `lorenz63LegendreDecoder du` for every state dimension `du`. -/
theorem contDiff_lorenz63LegendreDecoder (du : ℕ) : ContDiff ℝ ⊤ (lorenz63LegendreDecoder du) := by
  let e := EuclideanSpace.equiv (Fin 6) ℝ
  have hc (k : Fin 3) : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k / 40) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.div_const 40
  have hfeat : ContDiff ℝ ⊤ lorenz63CubicFeatures := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact (hc 0).pow 3
    · exact (hc 1).pow 3
    · exact (hc 2).pow 3
  exact (legendreDesignMatrix du).toEuclideanLin.toContinuousLinearMap.contDiff.comp
    (e.symm.contDiff.comp hfeat)

/-- Global `ℝ`-differentiability of `lorenz63LegendreDecoder du`. -/
theorem differentiable_lorenz63LegendreDecoder (du : ℕ) :
    Differentiable ℝ (lorenz63LegendreDecoder du) :=
  (contDiff_lorenz63LegendreDecoder du).differentiable (by simp)

/-- **Paper-benchmark counterexample to literal output rescaling (Erratum #2)**: for every `2 ≤ du`
and $z = (40, 0, 0)^\top$, `lorenz63LegendreDecoder du` violates `outputRescaledDecoder` invariance
at scale $c = 2$ while satisfying `inputRescaledDecoder` invariance. -/
theorem outputRescaledDecoder_lorenz63LegendreDecoder_ne {du : ℕ} (hdu : 2 ≤ du) :
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![40, 0, 0]
    outputRescaledDecoder 2 (lorenz63LegendreDecoder du) ((2 : ℝ) • z) ≠
      lorenz63LegendreDecoder du z ∧
    inputRescaledDecoder 2 (lorenz63LegendreDecoder du) ((2 : ℝ) • z) =
      lorenz63LegendreDecoder du z := by
  intro z
  refine ⟨fun heq ↦ ?_, inputRescaledDecoder_apply_smul two_ne_zero (lorenz63LegendreDecoder du) z⟩
  let ilast : Fin du := ⟨du - 1, by omega⟩
  have hval := congrArg (fun u : EuclideanSpace ℝ (Fin du) ↦ u.ofLp ilast) heq
  simp only [outputRescaledDecoder_apply, PiLp.smul_apply, smul_eq_mul,
    lorenz63LegendreDecoder_apply, ilast, legendreDesignMatrix_last_row hdu, one_mul,
    Fin.sum_univ_six, lorenz63CubicFeatures_def, z] at hval
  norm_num at hval

/-- Ground-truth reduced-order SSM for the Section 5.1 embedded Lorenz-63 experiment (`S = 0`,
`D = lorenz63LegendreDecoder du`, $R_t = 0.01 I_{d_y}$, $z_0 \sim \mathcal{N}(0, 4 I_3)$, line 557).
-/
noncomputable def lorenz63TrueReducedSSM (du dy : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : ℕ → Matrix (Fin dy) (Fin du) ℝ) : ReducedOrderSSM (Fin 3) (Fin du) (Fin dy) where
  G := G
  S := 0
  D := lorenz63LegendreDecoder du
  H := H
  R := fun _ ↦ (1 / 100 : ℝ) • (1 : Matrix (Fin dy) (Fin dy) ℝ)
  initLaw := multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
lemma lorenz63TrueReducedSSM_def (du dy : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : ℕ → Matrix (Fin dy) (Fin du) ℝ) :
    lorenz63TrueReducedSSM du dy G H =
      { G := G, S := 0, D := lorenz63LegendreDecoder du, H := H,
        R := fun _ ↦ (1 / 100 : ℝ) • (1 : Matrix (Fin dy) (Fin dy) ℝ),
        initLaw := multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) } := rfl

/-- Observation noise covariance $R_t = 0.01 I_{d_y}$ of `lorenz63TrueReducedSSM` is positive
definite at every time step `t`. -/
theorem posDef_lorenz63TrueReducedSSM_R (du dy : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : ℕ → Matrix (Fin dy) (Fin du) ℝ) (t : ℕ) :
    ((lorenz63TrueReducedSSM du dy G H).R t).PosDef :=
  (Matrix.PosDef.one (n := Fin dy) (R := ℝ)).smul (by norm_num)

/-- The initial law $\mathcal{N}(0, 4 I_3)$ of `lorenz63TrueReducedSSM` is a probability measure. -/
instance instIsProbabilityMeasureLorenz63TrueReducedSSM (du dy : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : ℕ → Matrix (Fin dy) (Fin du) ℝ) :
    IsProbabilityMeasure (lorenz63TrueReducedSSM du dy G H).initLaw := by
  dsimp [lorenz63TrueReducedSSM]; infer_instance

end EmbeddedLorenz63

/-! ### 4. Section 5.2: Semi-Discrete Viscous Burgers Equation -/

section SemiDiscreteBurgers

/-- Interior second-order centered finite-difference Laplacian
$\frac{u^{(i+1)} - 2 u^{(i)} + u^{(i-1)}}{\Delta x^2}$ on `Fin M` (`0` at boundary nodes `0` and
`M - 1`). -/
noncomputable def burgersLaplacianTerm (Δx : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin M))
    (i : Fin M) : ℝ :=
  if h : 0 < i.val ∧ i.val + 1 < M then
    (u.ofLp ⟨i.val + 1, h.2⟩ - 2 * u.ofLp i + u.ofLp ⟨i.val - 1, by omega⟩) / (Δx ^ 2)
  else 0
lemma burgersLaplacianTerm_def (Δx : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    burgersLaplacianTerm Δx M u i =
      if h : 0 < i.val ∧ i.val + 1 < M then
        (u.ofLp ⟨i.val + 1, h.2⟩ - 2 * u.ofLp i + u.ofLp ⟨i.val - 1, by omega⟩) / (Δx ^ 2)
      else 0 := rfl

/-- Interior conservative centered advection term
$-\frac{(u^{(i+1)})^2 - (u^{(i-1)})^2}{4 \Delta x}$ on `Fin M` (`0` at boundary nodes). -/
noncomputable def burgersAdvectionTerm (Δx : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin M))
    (i : Fin M) : ℝ :=
  if h : 0 < i.val ∧ i.val + 1 < M then
    -((u.ofLp ⟨i.val + 1, h.2⟩ ^ 2 - u.ofLp ⟨i.val - 1, by omega⟩ ^ 2) / (4 * Δx))
  else 0
lemma burgersAdvectionTerm_def (Δx : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    burgersAdvectionTerm Δx M u i =
      if h : 0 < i.val ∧ i.val + 1 < M then
        -((u.ofLp ⟨i.val + 1, h.2⟩ ^ 2 - u.ofLp ⟨i.val - 1, by omega⟩ ^ 2) / (4 * Δx))
      else 0 := rfl

/-- Semi-discrete ODE vector field for the 1D viscous Burgers equation with homogeneous Dirichlet
boundary conditions (`\label{eq:burgers_discretized}`, lines 660–666). -/
noncomputable def burgersSemiDiscreteRHS (ν Δx : ℝ) (M : ℕ)
    (u : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i : Fin M ↦ burgersAdvectionTerm Δx M u i + ν * burgersLaplacianTerm Δx M u i
lemma burgersSemiDiscreteRHS_def (ν Δx : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin M)) :
    burgersSemiDiscreteRHS ν Δx M u = WithLp.toLp 2 fun i : Fin M ↦
      burgersAdvectionTerm Δx M u i + ν * burgersLaplacianTerm Δx M u i := rfl
@[simp, grind =] lemma burgersSemiDiscreteRHS_apply (ν Δx : ℝ) (M : ℕ)
    (u : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (burgersSemiDiscreteRHS ν Δx M u).ofLp i =
      burgersAdvectionTerm Δx M u i + ν * burgersLaplacianTerm Δx M u i := rfl

/-- Explicit interior stencil evaluation of `burgersSemiDiscreteRHS` matching
`\label{eq:burgers_discretized}` for `0 < i.val` and `i.val + 1 < M`. -/
theorem burgersSemiDiscreteRHS_interior (ν Δx : ℝ) {M : ℕ} (u : EuclideanSpace ℝ (Fin M))
    (i : Fin M) (hi0 : 0 < i.val) (hiM : i.val + 1 < M) :
    (burgersSemiDiscreteRHS ν Δx M u).ofLp i =
      -((u.ofLp ⟨i.val + 1, hiM⟩ ^ 2 - u.ofLp ⟨i.val - 1, by omega⟩ ^ 2) / (4 * Δx)) +
        ν * ((u.ofLp ⟨i.val + 1, hiM⟩ - 2 * u.ofLp i + u.ofLp ⟨i.val - 1, by omega⟩) /
          (Δx ^ 2)) := by
  have h : 0 < i.val ∧ i.val + 1 < M := ⟨hi0, hiM⟩
  simp [burgersSemiDiscreteRHS_apply, burgersAdvectionTerm_def, burgersLaplacianTerm_def, h]

/-- Left boundary rate vanishing `burgersSemiDiscreteRHS ν Δx M u ⟨0, hM⟩ = 0`. -/
theorem burgersSemiDiscreteRHS_zero (ν Δx : ℝ) {M : ℕ} (hM : 0 < M)
    (u : EuclideanSpace ℝ (Fin M)) :
    (burgersSemiDiscreteRHS ν Δx M u).ofLp ⟨0, hM⟩ = 0 := by
  simp [burgersSemiDiscreteRHS_apply, burgersAdvectionTerm_def, burgersLaplacianTerm_def]

/-- Right boundary rate vanishing `burgersSemiDiscreteRHS ν Δx M u ⟨M - 1, _⟩ = 0` for `1 ≤ M`. -/
theorem burgersSemiDiscreteRHS_last (ν Δx : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (u : EuclideanSpace ℝ (Fin M)) :
    (burgersSemiDiscreteRHS ν Δx M u).ofLp ⟨M - 1, by omega⟩ = 0 := by
  rw [burgersSemiDiscreteRHS_apply, burgersAdvectionTerm_def, burgersLaplacianTerm_def]
  dsimp only; split_ifs
  · omega
  · simp

private lemma eulerStep_coord_eq_of_rhs_zero {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {i : Fin M}
    (hf : ∀ w : EuclideanSpace ℝ (Fin M), (f w).ofLp i = 0)
    (h : ℝ) (u : EuclideanSpace ℝ (Fin M)) : (eulerStep f h u).ofLp i = u.ofLp i := by
  simp [eulerStep_apply, hf u]

private lemma rk4Step_coord_eq_of_rhs_zero {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {i : Fin M}
    (hf : ∀ w : EuclideanSpace ℝ (Fin M), (f w).ofLp i = 0)
    (h : ℝ) (u : EuclideanSpace ℝ (Fin M)) : (rk4Step f h u).ofLp i = u.ofLp i := by
  rw [rk4Step_def]; simp [hf]

/-- Homogeneous Dirichlet boundary conditions $u_0 = u_{M-1} = 0$ are preserved by both `eulerStep`
and `rk4Step` for `burgersSemiDiscreteRHS`. -/
theorem burgersSemiDiscreteRHS_dirichlet_preserved (ν Δx h : ℝ) {M : ℕ} (hM : 2 ≤ M)
    {u : EuclideanSpace ℝ (Fin M)}
    (hu0 : u.ofLp ⟨0, by omega⟩ = 0) (huM : u.ofLp ⟨M - 1, by omega⟩ = 0) :
    ((eulerStep (burgersSemiDiscreteRHS ν Δx M) h u).ofLp ⟨0, by omega⟩ = 0 ∧
      (eulerStep (burgersSemiDiscreteRHS ν Δx M) h u).ofLp ⟨M - 1, by omega⟩ = 0) ∧
    ((rk4Step (burgersSemiDiscreteRHS ν Δx M) h u).ofLp ⟨0, by omega⟩ = 0 ∧
      (rk4Step (burgersSemiDiscreteRHS ν Δx M) h u).ofLp ⟨M - 1, by omega⟩ = 0) := by
  have hz := burgersSemiDiscreteRHS_zero ν Δx (M := M) (by omega)
  have hl := burgersSemiDiscreteRHS_last ν Δx (M := M) (by omega)
  exact ⟨⟨(eulerStep_coord_eq_of_rhs_zero hz h u).trans hu0,
      (eulerStep_coord_eq_of_rhs_zero hl h u).trans huM⟩,
    ⟨(rk4Step_coord_eq_of_rhs_zero hz h u).trans hu0,
      (rk4Step_coord_eq_of_rhs_zero hl h u).trans huM⟩⟩

/-- Sinusoidal initial state $u_0^{(i)} = U \sin(2 \pi x_i / \mathsf{L})$ evaluated on
`uniformSpatialGrid L M` (`\label{eq:burgers_discretized_init}`, line 671). -/
noncomputable def burgersSinInit (U L : ℝ) (M : ℕ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i : Fin M ↦ U * Real.sin (2 * Real.pi * uniformSpatialGrid L M i / L)
lemma burgersSinInit_def (U L : ℝ) (M : ℕ) :
    burgersSinInit U L M =
      WithLp.toLp 2 fun i : Fin M ↦ U * Real.sin (2 * Real.pi * uniformSpatialGrid L M i / L) := rfl
@[simp, grind =] lemma burgersSinInit_apply (U L : ℝ) (M : ℕ) (i : Fin M) :
    (burgersSinInit U L M).ofLp i =
      U * Real.sin (2 * Real.pi * uniformSpatialGrid L M i / L) := rfl

/-- `burgersSinInit U L M` satisfies homogeneous Dirichlet boundary conditions at both endpoints
`0` and `M - 1` whenever `2 ≤ M` and `L ≠ 0`. -/
theorem burgersSinInit_dirichlet (U : ℝ) {L : ℝ} (hL : L ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    (burgersSinInit U L M).ofLp ⟨0, by omega⟩ = 0 ∧
      (burgersSinInit U L M).ofLp ⟨M - 1, by omega⟩ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [burgersSinInit_apply, uniformSpatialGrid_zero L (by omega), mul_zero, zero_div,
      Real.sin_zero, mul_zero]
  · rw [burgersSinInit_apply, uniformSpatialGrid_last L hM, mul_div_cancel_right₀ _ hL,
      Real.sin_two_pi, mul_zero]

private lemma sum_range_mul_second_diff {v : ℕ → ℝ} (m : ℕ) (hv0 : v 0 = 0) (hvm : v (m + 1) = 0) :
    ∑ j ∈ Finset.range m, v (j + 1) * (v (j + 2) - 2 * v (j + 1) + v j) =
      -∑ j ∈ Finset.range (m + 1), (v (j + 1) - v j) ^ 2 := by
  let g : ℕ → ℝ := fun j ↦ v j * (v (j + 1) - v j)
  have hpt : ∀ j ∈ Finset.range m, v (j + 1) * (v (j + 2) - 2 * v (j + 1) + v j) =
      (g (j + 1) - g j) - (v (j + 1) - v j) ^ 2 := fun j _ ↦ by dsimp [g]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_range_sub g m,
    Finset.sum_range_succ, show g 0 = 0 by simp [g, hv0],
    show g m = -(v (m + 1) - v m) ^ 2 by simp [g, hvm]; ring]
  ring

/-- **Discrete summation-by-parts identity for `burgersLaplacianTerm`**: for `2 ≤ M` and any state
`u` satisfying homogeneous Dirichlet boundary conditions $u_0 = u_{M-1} = 0$,
$\sum_{i=0}^{M-1} u_i \frac{u_{i+1} - 2 u_i + u_{i-1}}{\Delta x^2} =
-\frac{1}{\Delta x^2} \sum_{k=0}^{M-2} (u_{k+1} - u_k)^2$. -/
theorem sum_mul_burgersLaplacianTerm_eq (Δx : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (u : EuclideanSpace ℝ (Fin M))
    (hu0 : u.ofLp ⟨0, by omega⟩ = 0) (huM : u.ofLp ⟨M - 1, by omega⟩ = 0) :
    ∑ i : Fin M, u.ofLp i * burgersLaplacianTerm Δx M u i =
      -(∑ k : Fin (M - 1),
        (u.ofLp ⟨k.val + 1, by omega⟩ - u.ofLp ⟨k.val, by omega⟩) ^ 2) / (Δx ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  let v : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then u.ofLp ⟨k, hk⟩ else 0
  have hv_eq (k : ℕ) (hk : k < m + 2) : v k = u.ofLp ⟨k, hk⟩ := by simp [v, hk]
  have hv0 : v 0 = 0 := (hv_eq 0 (by omega)).trans hu0
  have hvm : v (m + 1) = 0 := (hv_eq (m + 1) (by omega)).trans huM
  have hlhs : ∑ i : Fin (m + 2), u.ofLp i * burgersLaplacianTerm Δx (m + 2) u i =
      (∑ j ∈ Finset.range m, v (j + 1) * (v (j + 2) - 2 * v (j + 1) + v j)) / (Δx ^ 2) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      show burgersLaplacianTerm Δx (m + 2) u 0 = 0 by simp [burgersLaplacianTerm_def], mul_zero,
      zero_add, Fin.succ_last,
      show burgersLaplacianTerm Δx (m + 2) u (Fin.last (m + 1)) = 0 by
        simp [burgersLaplacianTerm_def, Fin.last],
      mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [burgersLaplacianTerm_def]
    split_ifs with hj_in
    · have hc1 : u.ofLp j.castSucc.succ = v (j.val + 1) := by
        rw [hv_eq (j.val + 1) (by omega)]; exact congrArg u.ofLp (Fin.ext (by simp))
      have hc2 : u.ofLp ⟨j.castSucc.succ.val + 1, hj_in.2⟩ = v (j.val + 2) := by
        rw [hv_eq (j.val + 2) (by omega)]; exact congrArg u.ofLp (Fin.ext (by simp))
      have hc0 : u.ofLp ⟨j.castSucc.succ.val - 1, by omega⟩ = v j.val := by
        rw [hv_eq j.val (by omega)]; exact congrArg u.ofLp (Fin.ext (by simp))
      rw [hc1, hc2, hc0, mul_div_assoc]
    · simp at hj_in
  have hrhs : ∑ k : Fin (m + 2 - 1),
        (u.ofLp ⟨k.val + 1, by omega⟩ - u.ofLp ⟨k.val, by omega⟩) ^ 2 =
      ∑ j ∈ Finset.range (m + 1), (v (j + 1) - v j) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_eq (j.val + 1) (by omega), hv_eq j.val (by omega)]
  rw [hlhs, hrhs, sum_range_mul_second_diff m hv0 hvm]

/-- **Discrete viscous energy dissipation**: for `0 ≤ ν`,
`0 < Δx`, `2 ≤ M`, and any state `u` satisfying homogeneous Dirichlet boundary conditions,
$\sum_{i=0}^{M-1} u_i \cdot (\nu\,\mathrm{burgersLaplacianTerm}\,\Delta x\,M\,u\,i) \le 0$. -/
theorem burgers_viscous_dissipation_nonpos {ν Δx : ℝ} (hν : 0 ≤ ν) (hΔx : 0 < Δx)
    {M : ℕ} (hM : 2 ≤ M) (u : EuclideanSpace ℝ (Fin M))
    (hu0 : u.ofLp ⟨0, by omega⟩ = 0) (huM : u.ofLp ⟨M - 1, by omega⟩ = 0) :
    ∑ i : Fin M, u.ofLp i * (ν * burgersLaplacianTerm Δx M u i) ≤ 0 := by
  have hpull : (∑ i : Fin M, u.ofLp i * (ν * burgersLaplacianTerm Δx M u i)) =
      ν * ∑ i : Fin M, u.ofLp i * burgersLaplacianTerm Δx M u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpull, sum_mul_burgersLaplacianTerm_eq Δx hM u hu0 huM]
  have hsum_nonneg : 0 ≤ ∑ k : Fin (M - 1),
      (u.ofLp ⟨k.val + 1, by omega⟩ - u.ofLp ⟨k.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_nonpos_of_nonneg_of_nonpos hν
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum_nonneg) (sq_pos_of_pos hΔx).le)

/-- Exact vanishing of `burgersLaplacianTerm` on every affine spatial profile
$x_i \mapsto a \cdot x_i + b$ over `uniformSpatialGrid L M`. -/
theorem burgersLaplacianTerm_affine_grid_eq_zero (Δx L a b : ℝ) (M : ℕ) (i : Fin M) :
    burgersLaplacianTerm Δx M
      (WithLp.toLp 2 fun k : Fin M ↦ a * uniformSpatialGrid L M k + b) i = 0 := by
  rw [burgersLaplacianTerm_def]; split_ifs with h
  · have hsub : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ i.val)
    simp only [uniformSpatialGrid_apply, Nat.cast_add, Nat.cast_one, hsub]
    have hnum : (a * (((i.val : ℝ) + 1) * gridStep L M) + b) -
        2 * (a * ((i.val : ℝ) * gridStep L M) + b) +
        (a * (((i.val : ℝ) - 1) * gridStep L M) + b) = 0 := by ring
    rw [hnum, zero_div]
  · rfl

end SemiDiscreteBurgers

/-! ### 5. Section 5.3: Semi-Discrete Kuramoto–Sivashinsky Equation and Source Erratum #3 -/

section SemiDiscreteKuramotoSivashinsky

/-- Literal printed fourth-derivative finite-difference stencil in `\label{eq:KS_discretized}`
(`ROAD-EnKF.tex`, line 775), containing the duplicate index $-4 u^{(i+2)} + u^{(i+2)}$. -/
noncomputable def ksFourthDiffPrinted (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 2) + u (i + 2)) / (Δx ^ 4)
lemma ksFourthDiffPrinted_def (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    ksFourthDiffPrinted Δx u i =
      (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 2) + u (i + 2)) / (Δx ^ 4) := rfl
@[simp, grind =] lemma ksFourthDiffPrinted_apply (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    ksFourthDiffPrinted Δx u i =
      (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 2) + u (i + 2)) / (Δx ^ 4) := rfl

/-- Repaired second-order centered fourth-derivative finite-difference stencil
$\frac{u^{(i-2)} - 4 u^{(i-1)} + 6 u^{(i)} - 4 u^{(i+1)} + u^{(i+2)}}{\Delta x^4}$ repairing line
775 of `\label{eq:KS_discretized}`. -/
noncomputable def ksFourthDiffRepaired (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)) / (Δx ^ 4)
lemma ksFourthDiffRepaired_def (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    ksFourthDiffRepaired Δx u i =
      (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)) / (Δx ^ 4) := rfl
@[simp, grind =] lemma ksFourthDiffRepaired_apply (Δx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    ksFourthDiffRepaired Δx u i =
      (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)) / (Δx ^ 4) := rfl

/-- **Erratum #3 inconsistency formula**: on the smooth linear function $u(k) = a + b k \Delta x$
(whose true fourth derivative $\partial_x^4(a + b x)$ is identically $0$), `ksFourthDiffPrinted`
evaluates to $-4 b / \Delta x^3$ for every $\Delta x \ne 0$. -/
theorem ksFourthDiffPrinted_linear_eq {Δx : ℝ} (hΔx : Δx ≠ 0) (a b : ℝ) (i : ℤ) :
    ksFourthDiffPrinted Δx (fun k : ℤ ↦ a + b * ((k : ℝ) * Δx)) i = -4 * b / (Δx ^ 3) := by
  rw [ksFourthDiffPrinted_apply]; push_cast
  have hnum : (a + b * (((i : ℝ) - 2) * Δx) - 4 * (a + b * (((i : ℝ) - 1) * Δx)) +
      6 * (a + b * ((i : ℝ) * Δx)) - 4 * (a + b * (((i : ℝ) + 2) * Δx)) +
      (a + b * (((i : ℝ) + 2) * Δx))) = (-4 * b) * Δx := by ring
  rw [hnum, show Δx ^ 4 = Δx ^ 3 * Δx by ring, mul_div_mul_right _ _ hΔx]

/-- **Erratum #3 disproof**: for $\Delta x \ne 0$ and $b \ne 0$, `ksFourthDiffPrinted` fails to
vanish on the linear profile $u(k) = a + b k \Delta x$. -/
theorem ksFourthDiffPrinted_linear_ne_zero {Δx : ℝ} (hΔx : Δx ≠ 0) (a : ℝ)
    {b : ℝ} (hb : b ≠ 0) (i : ℤ) :
    ksFourthDiffPrinted Δx (fun k : ℤ ↦ a + b * ((k : ℝ) * Δx)) i ≠ 0 := by
  rw [ksFourthDiffPrinted_linear_eq hΔx]
  exact div_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 3 hΔx)

/-- **Sharp quartic consistency of `ksFourthDiffRepaired`**: for every $\Delta x \ne 0$ and any
quartic polynomial $x_k \mapsto c_0 + c_1 x_k + c_2 x_k^2 + c_3 x_k^3 + c_4 x_k^4$ with
$x_k = x_0 + k \Delta x$, `ksFourthDiffRepaired` equals the exact fourth derivative $24 c_4$. -/
theorem ksFourthDiffRepaired_quartic_eq {Δx : ℝ} (hΔx : Δx ≠ 0)
    (x₀ c₀ c₁ c₂ c₃ c₄ : ℝ) (i : ℤ) :
    let x : ℤ → ℝ := fun k ↦ x₀ + (k : ℝ) * Δx
    ksFourthDiffRepaired Δx
      (fun k ↦ c₀ + c₁ * x k + c₂ * (x k) ^ 2 + c₃ * (x k) ^ 3 + c₄ * (x k) ^ 4) i =
      24 * c₄ := by
  intro x; rw [ksFourthDiffRepaired_apply]; dsimp only [x]; push_cast
  let p : ℝ → ℝ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4
  have hnum : p (x₀ + ((i : ℝ) - 2) * Δx) - 4 * p (x₀ + ((i : ℝ) - 1) * Δx) +
      6 * p (x₀ + (i : ℝ) * Δx) - 4 * p (x₀ + ((i : ℝ) + 1) * Δx) +
      p (x₀ + ((i : ℝ) + 2) * Δx) = (24 * c₄) * (Δx ^ 4) := by dsimp only [p]; ring
  dsimp only [p] at hnum
  rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 4 hΔx)]

/-- **Sharp cubic exactness of `ksFourthDiffRepaired`**: on any polynomial profile
$x_k \mapsto c_0 + c_1 x_k + c_2 x_k^2 + c_3 x_k^3$ of degree $\le 3$ with $x_k = x_0 + k \Delta x$,
`ksFourthDiffRepaired` vanishes identically. -/
theorem ksFourthDiffRepaired_cubic_eq_zero (Δx x₀ c₀ c₁ c₂ c₃ : ℝ) (i : ℤ) :
    let x : ℤ → ℝ := fun k ↦ x₀ + (k : ℝ) * Δx
    ksFourthDiffRepaired Δx
      (fun k ↦ c₀ + c₁ * x k + c₂ * (x k) ^ 2 + c₃ * (x k) ^ 3) i = 0 := by
  intro x
  rcases eq_or_ne Δx 0 with rfl | hΔx
  · simp [ksFourthDiffRepaired_apply]
  · simpa [x] using ksFourthDiffRepaired_quartic_eq hΔx x₀ c₀ c₁ c₂ c₃ 0 i

/-- Dirichlet–Neumann ghost-node extension `ℤ → ℝ` of a state `u : EuclideanSpace ℝ (Fin du)`
implementing lines 777–778 of `\label{eq:KS_discretized}` in 0-based indexing:
- Dirichlet boundaries `u_ext 0 = 0` and `u_ext (du - 1) = 0`,
- interior nodes `u_ext n = u n` for `0 < n < du - 1`,
- Neumann ghost reflections `u_ext (-1) = u 1` and `u_ext du = u (du - 2)` (for `3 ≤ du`, and `0`
  when no interior nodes exist). -/
def ksGhostExtend {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) : ℤ → ℝ
  | Int.ofNat n =>
    if h : 0 < n ∧ n + 1 < du then u.ofLp ⟨n, by omega⟩
    else if h2 : n = du ∧ 3 ≤ du then u.ofLp ⟨du - 2, by omega⟩
    else 0
  | Int.negSucc 0 => if h : 3 ≤ du then u.ofLp ⟨1, by omega⟩ else 0
  | Int.negSucc (_ + 1) => 0
lemma ksGhostExtend_def {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) :
    ksGhostExtend u = fun k ↦ match k with
      | Int.ofNat n =>
        if h : 0 < n ∧ n + 1 < du then u.ofLp ⟨n, by omega⟩
        else if h2 : n = du ∧ 3 ≤ du then u.ofLp ⟨du - 2, by omega⟩
        else 0
      | Int.negSucc 0 => if h : 3 ≤ du then u.ofLp ⟨1, by omega⟩ else 0
      | Int.negSucc (_ + 1) => 0 := rfl

@[simp, grind =] theorem ksGhostExtend_zero {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) :
    ksGhostExtend u 0 = 0 := by
  change (if h : 0 < 0 ∧ 0 + 1 < du then u.ofLp ⟨0, by omega⟩
    else if h2 : 0 = du ∧ 3 ≤ du then u.ofLp ⟨du - 2, by omega⟩ else 0) = 0
  split_ifs <;> first | rfl | omega

/-- Right Dirichlet boundary vanishing `ksGhostExtend u (du - 1) = 0` for `1 ≤ du`. -/
theorem ksGhostExtend_last {du : ℕ} (hdu : 1 ≤ du) (u : EuclideanSpace ℝ (Fin du)) :
    ksGhostExtend u ((du : ℤ) - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hdu
  have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hcast]
  change (if h : 0 < m ∧ m + 1 < m + 1 then u.ofLp ⟨m, by omega⟩
    else if h2 : m = m + 1 ∧ 3 ≤ m + 1 then u.ofLp ⟨m + 1 - 2, by omega⟩ else 0) = 0
  split_ifs <;> first | rfl | omega

/-- Interior agreement `ksGhostExtend u i.val = u i` for `0 < i.val` and `i.val + 1 < du`. -/
theorem ksGhostExtend_interior {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) (i : Fin du)
    (hi0 : 0 < i.val) (hi1 : i.val + 1 < du) :
    ksGhostExtend u (i.val : ℤ) = u.ofLp i := by
  change (if h : 0 < i.val ∧ i.val + 1 < du then u.ofLp ⟨i.val, by omega⟩
    else if h2 : i.val = du ∧ 3 ≤ du then u.ofLp ⟨du - 2, by omega⟩ else 0) = u.ofLp i
  split_ifs <;> first | rfl | omega

/-- Left ghost-node reflection `ksGhostExtend u (-1) = u ⟨1, _⟩` for `3 ≤ du`. -/
theorem ksGhostExtend_neg_one {du : ℕ} (hdu : 3 ≤ du) (u : EuclideanSpace ℝ (Fin du)) :
    ksGhostExtend u (-1) = u.ofLp ⟨1, by omega⟩ := by
  change (if h : 3 ≤ du then u.ofLp ⟨1, by omega⟩ else 0) = u.ofLp ⟨1, by omega⟩
  simp [hdu]

/-- Right ghost-node reflection `ksGhostExtend u du = u ⟨du - 2, _⟩` for `3 ≤ du`. -/
theorem ksGhostExtend_du {du : ℕ} (hdu : 3 ≤ du) (u : EuclideanSpace ℝ (Fin du)) :
    ksGhostExtend u (du : ℤ) = u.ofLp ⟨du - 2, by omega⟩ := by
  change (if h : 0 < du ∧ du + 1 < du then u.ofLp ⟨du, by omega⟩
    else if h2 : du = du ∧ 3 ≤ du then u.ofLp ⟨du - 2, by omega⟩ else 0) =
      u.ofLp ⟨du - 2, by omega⟩
  split_ifs <;> first | rfl | omega

/-- **Neumann centered first-difference vanishing at both boundaries** (`\label{eq:KS}`, line 768
and `\label{eq:KS_discretized}`, line 778): for `2 ≤ du`, the centered first differences of
`ksGhostExtend u` across `k = 0` and `k = du - 1` vanish identically. -/
theorem ksGhostExtend_neumann_centered_diff_zero {du : ℕ} (hdu : 2 ≤ du) (Δx : ℝ)
    (u : EuclideanSpace ℝ (Fin du)) :
    (ksGhostExtend u 1 - ksGhostExtend u (-1)) / (2 * Δx) = 0 ∧
      (ksGhostExtend u (du : ℤ) - ksGhostExtend u ((du : ℤ) - 2)) / (2 * Δx) = 0 := by
  have hleft : ksGhostExtend u 1 = ksGhostExtend u (-1) := by
    by_cases h3 : 3 ≤ du
    · let i1 : Fin du := ⟨1, by omega⟩
      have hi1 : i1.val + 1 < du := by dsimp [i1]; omega
      rw [ksGhostExtend_neg_one h3 u]; exact ksGhostExtend_interior u i1 zero_lt_one hi1
    · have hdu2 : du = 2 := by omega
      subst hdu2; rfl
  have hright : ksGhostExtend u (du : ℤ) = ksGhostExtend u ((du : ℤ) - 2) := by
    by_cases h3 : 3 ≤ du
    · let ir : Fin du := ⟨du - 2, by omega⟩
      have hir0 : 0 < ir.val := by dsimp [ir]; omega
      have hir1 : ir.val + 1 < du := by dsimp [ir]; omega
      have hcast : (du : ℤ) - 2 = (ir.val : ℤ) := by dsimp [ir]; omega
      rw [ksGhostExtend_du h3 u, hcast]; exact (ksGhostExtend_interior u ir hir0 hir1).symm
    · have hdu2 : du = 2 := by omega
      subst hdu2; rfl
  rw [hleft, sub_self, zero_div, hright, sub_self, zero_div]; exact ⟨rfl, rfl⟩

/-- Repaired semi-discrete ODE vector field for the 1D Kuramoto–Sivashinsky equation with
homogeneous Dirichlet and Neumann boundary conditions (`\label{eq:KS_discretized}`, lines 773–780,
using `ksFourthDiffRepaired` and `ksGhostExtend`). -/
noncomputable def ksSemiDiscreteRHS (ν Δx : ℝ) (du : ℕ)
    (u : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  let uExt := ksGhostExtend u
  WithLp.toLp 2 fun i : Fin du ↦
    if 0 < i.val ∧ i.val + 1 < du then
      -ν * ksFourthDiffRepaired Δx uExt (i.val : ℤ) -
        (uExt ((i.val : ℤ) + 1) - 2 * uExt (i.val : ℤ) + uExt ((i.val : ℤ) - 1)) / (Δx ^ 2) -
        ((uExt ((i.val : ℤ) + 1)) ^ 2 - (uExt ((i.val : ℤ) - 1)) ^ 2) / (4 * Δx)
    else 0
lemma ksSemiDiscreteRHS_def (ν Δx : ℝ) (du : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    ksSemiDiscreteRHS ν Δx du u =
      let uExt := ksGhostExtend u
      WithLp.toLp 2 fun i : Fin du ↦
        if 0 < i.val ∧ i.val + 1 < du then
          -ν * ksFourthDiffRepaired Δx uExt (i.val : ℤ) -
            (uExt ((i.val : ℤ) + 1) - 2 * uExt (i.val : ℤ) + uExt ((i.val : ℤ) - 1)) / (Δx ^ 2) -
            ((uExt ((i.val : ℤ) + 1)) ^ 2 - (uExt ((i.val : ℤ) - 1)) ^ 2) / (4 * Δx)
        else 0 := rfl

@[simp, grind =] theorem ksSemiDiscreteRHS_zero (ν Δx : ℝ) {du : ℕ} (hdu : 0 < du)
    (u : EuclideanSpace ℝ (Fin du)) :
    (ksSemiDiscreteRHS ν Δx du u).ofLp ⟨0, hdu⟩ = 0 := by simp [ksSemiDiscreteRHS_def]

@[simp, grind =] theorem ksSemiDiscreteRHS_last (ν Δx : ℝ) {du : ℕ} (hdu : 1 ≤ du)
    (u : EuclideanSpace ℝ (Fin du)) :
    (ksSemiDiscreteRHS ν Δx du u).ofLp ⟨du - 1, by omega⟩ = 0 := by
  rw [ksSemiDiscreteRHS_def]; dsimp only; split_ifs <;> first | rfl | omega

/-- Homogeneous Dirichlet boundary conditions $u_0 = u_{d_u - 1} = 0$ are preserved by both
`eulerStep` and `rk4Step` for `ksSemiDiscreteRHS`. -/
theorem ksSemiDiscreteRHS_dirichlet_preserved (ν Δx h : ℝ) {du : ℕ} (hdu : 2 ≤ du)
    {u : EuclideanSpace ℝ (Fin du)}
    (hu0 : u.ofLp ⟨0, by omega⟩ = 0) (huLast : u.ofLp ⟨du - 1, by omega⟩ = 0) :
    ((eulerStep (ksSemiDiscreteRHS ν Δx du) h u).ofLp ⟨0, by omega⟩ = 0 ∧
      (eulerStep (ksSemiDiscreteRHS ν Δx du) h u).ofLp ⟨du - 1, by omega⟩ = 0) ∧
    ((rk4Step (ksSemiDiscreteRHS ν Δx du) h u).ofLp ⟨0, by omega⟩ = 0 ∧
      (rk4Step (ksSemiDiscreteRHS ν Δx du) h u).ofLp ⟨du - 1, by omega⟩ = 0) := by
  have hz := ksSemiDiscreteRHS_zero ν Δx (du := du) (by omega)
  have hl := ksSemiDiscreteRHS_last ν Δx (du := du) (by omega)
  exact ⟨⟨(eulerStep_coord_eq_of_rhs_zero hz h u).trans hu0,
      (eulerStep_coord_eq_of_rhs_zero hl h u).trans huLast⟩,
    ⟨(rk4Step_coord_eq_of_rhs_zero hz h u).trans hu0,
      (rk4Step_coord_eq_of_rhs_zero hl h u).trans huLast⟩⟩

end SemiDiscreteKuramotoSivashinsky

/-! ### 6. Intended-Domain Partial-Observation Benchmark Witness -/

section BenchmarkWitness

private lemma differentiable_rk4Step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : Differentiable ℝ f) (h : ℝ) :
    Differentiable ℝ (rk4Step f h) := fun u ↦ by
  have hk1 : DifferentiableAt ℝ f u := hf u
  have hk2 : DifferentiableAt ℝ (fun v ↦ f (v + (h / 2) • f v)) u :=
    (hf _).comp u (differentiableAt_id.add (hk1.const_smul (h / 2)))
  have hk3 : DifferentiableAt ℝ (fun v ↦ f (v + (h / 2) • f (v + (h / 2) • f v))) u :=
    (hf _).comp u (differentiableAt_id.add (hk2.const_smul (h / 2)))
  have hk4 : DifferentiableAt ℝ
      (fun v ↦ f (v + h • f (v + (h / 2) • f (v + (h / 2) • f v)))) u :=
    (hf _).comp u (differentiableAt_id.add (hk3.const_smul h))
  exact differentiableAt_id.add
    ((((hk1.add (hk2.const_smul 2)).add (hk3.const_smul 2)).add hk4).const_smul (h / 6))

private lemma exists_benchmark_fnd_params :
    ∃ fndParams : FourierNeuralDecoderParams 3 6 6 2 (fun _ ↦ 2) 2,
      (∀ l : Fin 2, IsWeightConjugateSymmetric (fndParams.layers l).specWeight) ∧
      Differentiable ℝ (fourierNeuralDecoder id fndParams) ∧
      fourierNeuralDecoder id fndParams 0 ≠
        fourierNeuralDecoder id fndParams (WithLp.toLp 2 ![1, 0, 0]) := by
  let W0 : Matrix (Fin 6) (Fin 3) ℂ := Matrix.of fun m j ↦ if m.val = 0 ∧ j.val = 0 then 6 else 0
  let layer0 : FourierLayerParams 1 2 6 :=
    { specWeight := extendHalfSpectrum (fun i _ _ ↦ if i.val = 0 then 1 else 0), convWeight := 0,
      convBias := 0, normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layer1 : FourierLayerParams 2 2 6 :=
    { specWeight := 0, convWeight := 1, convBias := 0,
      normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layers : (l : Fin 2) → FourierLayerParams
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.castSucc)
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.succ) 6 :=
    Fin.cases layer0 (Fin.cases layer1 fun i ↦ Fin.elim0 i)
  let readout : ChannelReadoutParams 2 2 :=
    { weight1 := Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0, bias1 := 0,
      weight2 := fun r ↦ if r.val = 0 then 1 else 0, bias2 := 0 }
  let fndParams : FourierNeuralDecoderParams 3 6 6 2 (fun _ ↦ 2) 2 := ⟨W0, 0, layers, readout⟩
  have hsym : ∀ l : Fin 2, IsWeightConjugateSymmetric (fndParams.layers l).specWeight := fun l ↦ by
    fin_cases l
    · exact isWeightConjugateSymmetric_extendHalfSpectrum
        (Whalf := fun i _ _ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (fun i _ ↦ by split_ifs <;> simp) (fun _ i _ ↦ by split_ifs <;> simp)
    · change IsWeightConjugateSymmetric layer1.specWeight; intro _ _ _; simp [layer1]
  have heps : ∀ l : Fin 2, 0 < (fndParams.layers l).normEps := fun l ↦ by
    fin_cases l <;> exact zero_lt_one
  refine ⟨fndParams, hsym, differentiable_fourierNeuralDecoder differentiable_id heps, fun heq ↦ ?_⟩
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 6) ↦ u 0) heq
  have hz1_lift : latentToInitialChannel 6 W0 0 0 = 0 := by
    ext c x
    have hcl : complexLinearLift W0 0 0 = 0 := by ext m; simp [complexLinearLift_apply]
    have hex : hermitianSpectrumFromLatent 6 W0 0 0 = 0 := by
      ext k; simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
        realProjectSelfConjModes_apply, truncateOrZeroPad_apply, hcl]
    simp [latentToInitialChannel_apply, hex]
  have hz1_val : fourierNeuralDecoder id fndParams 0 0 = 0 := by
    have hl0 : fourierLayer id layer0 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply,
        oneByOneConv_apply, layer0]
    have hl1 : fourierLayer id layer1 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply, layer1]
    change channelTwoLayerMLP id readout
      (fourierLayer id layer1 (fourierLayer id layer0 (latentToInitialChannel 6 W0 0 0))) 0 = 0
    rw [hz1_lift, hl0, hl1]; simp [channelTwoLayerMLP_apply, readout, Matrix.mulVec, dotProduct]
  set z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hz2_spec : hermitianSpectrumFromLatent 6 W0 0 z₂ =
      fun k : Fin 6 ↦ if k.val = 0 then (6 : ℂ) else 0 := by
    ext k; fin_cases k <;> simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
      realProjectSelfConjModes_apply, truncateOrZeroPad_apply, W0, z₂]
  have hz2_init0 : latentToInitialChannel 6 W0 0 z₂ 0 0 = 1 := by
    rw [latentToInitialChannel_apply, hz2_spec, spatialIDFT_apply, Fin.sum_univ_six]; norm_num
  have hz2_l0_pos : 0 < fourierLayer id layer0 (latentToInitialChannel 6 W0 0 z₂) 0 0 := by
    have hmix_eq : specChannelMix layer0.specWeight
        (channelDFT (realToComplexChannels (latentToInitialChannel 6 W0 0 z₂))) =
        fun i : Fin 2 ↦ if i.val = 0 then
          spatialDFT (realToComplexChannels (latentToInitialChannel 6 W0 0 z₂) 0) else 0 := by
      ext i k; rw [specChannelMix_apply, Fin.sum_univ_one]
      fin_cases i <;> simp [layer0, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply,
        channelDFT_apply]
    have hsc0 : specConvLayer layer0.specWeight (latentToInitialChannel 6 W0 0 z₂) 0 0 = 1 := by
      rw [specConvLayer_apply, hmix_eq]; simp only [Fin.val_zero, ↓reduceIte]
      rw [congrFun (spatialIDFT_spatialDFT (by decide : 0 < 6)
        (realToComplexChannels (latentToInitialChannel 6 W0 0 z₂) 0)) 0,
        realToComplexChannels_apply, Complex.ofReal_re, hz2_init0]
    have hsc1 : specConvLayer layer0.specWeight (latentToInitialChannel 6 W0 0 z₂) 1 0 = 0 := by
      rw [specConvLayer_apply, hmix_eq]; simp
    have hob : oneByOneConv layer0.convWeight layer0.convBias
        (latentToInitialChannel 6 W0 0 z₂) = 0 := by ext i x; simp [layer0, oneByOneConv_apply]
    have hmean0 : channelMean (specConvLayer layer0.specWeight
        (latentToInitialChannel 6 W0 0 z₂)) 0 = 1 / 2 := by
      rw [channelMean_apply, Fin.sum_univ_two, hsc0, hsc1]; norm_num
    rw [fourierLayer_apply, hob, add_zero, channelLayerNorm_apply]
    simp only [id_eq, layer0, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero,
      hsc0, hmean0]
    exact div_pos (by norm_num)
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
  have hz2_l0_1 : fourierLayer id layer0 (latentToInitialChannel 6 W0 0 z₂) 1 0 = 0 := by
    simp [fourierLayer_apply, channelLayerNorm_apply, layer0]
  have hz2_val_pos : 0 < fourierNeuralDecoder id fndParams z₂ 0 := by
    set v1 := fourierLayer id layer0 (latentToInitialChannel 6 W0 0 z₂)
    have hv1_sum : specConvLayer layer1.specWeight v1 +
        oneByOneConv layer1.convWeight layer1.convBias v1 = v1 := by
      have hsc_z : specConvLayer layer1.specWeight v1 = 0 := by
        ext i x; simp [specConvLayer_apply, specChannelMix_apply, layer1]
      rw [hsc_z, zero_add]; exact oneByOneConv_one_zero v1
    have hl1_pos : 0 < fourierLayer id layer1 v1 0 0 := by
      have hmean1 : channelMean v1 0 = v1 0 0 / 2 := by
        rw [channelMean_apply, Fin.sum_univ_two, hz2_l0_1]; ring
      rw [fourierLayer_apply, hv1_sum, channelLayerNorm_apply]
      simp only [id_eq, layer1, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero, hmean1]
      exact div_pos (by linarith [hz2_l0_pos])
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
    set v2 := fourierLayer id layer1 v1
    have hv2 : 0 < v2 0 0 := hl1_pos
    change 0 < channelTwoLayerMLP id readout v2 0; clear_value v2
    rw [channelTwoLayerMLP_apply, Fin.sum_univ_two]
    simpa [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv2
  linarith [hcoord, hz1_val, hz2_val_pos]

/-- **Intended-domain Lorenz-63 + Fourier Neural Decoder partial-observation benchmark witness**
(`dz = 3`, `du = 6`, `dy = 4`, `N = 3`, $d_z = N < d_y < d_u$, `h = 6`, `σ = 2` from Table 1):
simultaneously verifies smooth non-constant RK4 Lorenz-63 latent flow, smooth non-constant
`lorenz63LegendreDecoder 6` and multi-layer `fourierNeuralDecoder`, row-orthonormal partial
observation `Fin 4 ↪ Fin 6` with nontrivial unobserved kernel, positive-definite
`enkfInnovationCov` and `enkfEnsembleCapacitance` with exact $O(N^3)$ linear-system particle update
equivalence, Tikhonov Gaussian prior factorization, and positive-denominator `reconstructionRMSE`
and `forecastRMSE` satisfying all metric properties. -/
theorem exists_lorenz63_fnd_partialObs_benchmark_witness :
    ∃ (fndParams : FourierNeuralDecoderParams 3 6 6 2 (fun _ ↦ 2) 2)
      (emb : Fin 4 ↪ Fin 6) (zf : Fin 3 → Fin 3 → ℝ) (yf : Fin 3 → Fin 4 → ℝ)
      (R : Matrix (Fin 4) (Fin 4) ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) (η₀ : Fin 4 → ℝ) (z₀ : EuclideanSpace ℝ (Fin 3))
      (Itest : Finset (Fin 2)) (uEns : Fin 2 → ℕ → Fin 3 → EuclideanSpace ℝ (Fin 6))
      (uMid uTrue : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 6)),
      Differentiable ℝ (rk4Step stdLorenz63VectorField (1 / 20)) ∧
      rk4Step stdLorenz63VectorField (1 / 20) 0 ≠
        rk4Step stdLorenz63VectorField (1 / 20) (WithLp.toLp 2 ![1, 0, 0]) ∧
      Differentiable ℝ (lorenz63LegendreDecoder 6) ∧
      lorenz63LegendreDecoder 6 0 ≠ lorenz63LegendreDecoder 6 (WithLp.toLp 2 ![40, 0, 0]) ∧
      (∀ l : Fin 2, IsWeightConjugateSymmetric (fndParams.layers l).specWeight) ∧
      Differentiable ℝ (fourierNeuralDecoder id fndParams) ∧
      fourierNeuralDecoder id fndParams 0 ≠
        fourierNeuralDecoder id fndParams (WithLp.toLp 2 ![1, 0, 0]) ∧
      partialObsMatrix emb * (partialObsMatrix emb)ᵀ = 1 ∧
      ¬ Function.Injective (partialObsMatrix emb).mulVecLin ∧
      (∀ n : Fin 3, yf n = ((partialObsMatrix emb).toEuclideanLin
        (fourierNeuralDecoder id fndParams (WithLp.toLp 2 (zf n)))).ofLp) ∧
      (enkfInnovationCov yf R).PosDef ∧
      (enkfEnsembleCapacitance yf R).PosDef ∧
      (∀ n : Fin 3, enkfAnalysisParticle zf yf R y.ofLp η₀ n =
        enkfLinearSystemParticle zf yf R (y.ofLp + η₀ - yf n)
          (enkfCapacitanceSol yf R (y.ofLp + η₀ - yf n)) n) ∧
      (augmentedObsCov R 2 : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ).PosDef ∧
      multivariateGaussianPDFReal
          (augmentedObsOp (fun z ↦ (partialObsMatrix emb).toEuclideanLin
            (fourierNeuralDecoder id fndParams z)) z₀)
          (augmentedObsCov R 2) (augmentedObsVec y) =
        multivariateGaussianPDFReal
            ((partialObsMatrix emb).toEuclideanLin (fourierNeuralDecoder id fndParams z₀)) R y *
          multivariateGaussianPDFReal 0 ((2 ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) z₀ ∧
      0 < (Fintype.card (Fin 6) : ℝ) * (Itest.card : ℝ) * ((5 : ℝ) - (defaultBurnIn 5 : ℝ)) ∧
      0 < reconstructionRMSE Itest (defaultBurnIn 5) 5 uEns uTrue ∧
      reconstructionRMSE Itest (defaultBurnIn 5) 5 uEns uTrue ≤
        reconstructionRMSE Itest (defaultBurnIn 5) 5 uEns uMid +
          reconstructionRMSE Itest (defaultBurnIn 5) 5 (fun i t (_ : Fin 3) ↦ uMid i t) uTrue ∧
      0 < forecastRMSE Itest 5 1 uEns uTrue ∧
      forecastRMSE Itest 5 1 uEns uTrue ≤
        forecastRMSE Itest 5 1 uEns uMid +
          forecastRMSE Itest 5 1 (fun i s (_ : Fin 3) ↦ uMid i s) uTrue := by
  obtain ⟨fndParams, hsym, hfnd_diff, hfnd_ne⟩ := exists_benchmark_fnd_params
  let emb : Fin 4 ↪ Fin 6 := Fin.castLEEmb (by decide)
  let zf : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![-1, 1, 0]]
  let yf : Fin 3 → Fin 4 → ℝ := fun n ↦
    ((partialObsMatrix emb).toEuclideanLin
      (fourierNeuralDecoder id fndParams (WithLp.toLp 2 (zf n)))).ofLp
  let R : Matrix (Fin 4) (Fin 4) ℝ := (1 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hR : R.PosDef := (Matrix.PosDef.one (n := Fin 4) (R := ℝ)).smul (by norm_num)
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, -1, 2]
  let η₀ : Fin 4 → ℝ := ![0, 1, 0, -1]
  let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 2]
  let Itest : Finset (Fin 2) := Finset.univ
  let uEns : Fin 2 → ℕ → Fin 3 → EuclideanSpace ℝ (Fin 6) := fun _ _ _ ↦ 0
  let uMid : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 6) :=
    fun _ _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ)
  let uTrue : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 6) := fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  have hrk4_ne : rk4Step stdLorenz63VectorField (1 / 20) 0 ≠
      rk4Step stdLorenz63VectorField (1 / 20) (WithLp.toLp 2 ![1, 0, 0]) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    simp only [rk4Step_def, stdLorenz63VectorField_def, lorenz63VectorField_zero, smul_zero,
      add_zero, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      lorenz63VectorField_zero_coord, lorenz63VectorField_one_coord,
      lorenz63VectorField_two_coord] at h0
    norm_num at h0
  have hleg_ne : lorenz63LegendreDecoder 6 0 ≠
      lorenz63LegendreDecoder 6 (WithLp.toLp 2 ![40, 0, 0]) := by
    intro heq
    have h5 := congrArg (fun u : EuclideanSpace ℝ (Fin 6) ↦ u.ofLp ⟨5, by decide⟩) heq
    rw [lorenz63LegendreDecoder_zero, PiLp.zero_apply, lorenz63LegendreDecoder_apply] at h5
    simp only [show (⟨5, by decide⟩ : Fin 6) = ⟨6 - 1, by omega⟩ from rfl,
      legendreDesignMatrix_last_row (by decide : 2 ≤ 6), one_mul, Fin.sum_univ_six,
      lorenz63CubicFeatures_def] at h5
    norm_num at h5
  have hI_ne : Itest.Nonempty := Finset.univ_nonempty
  have hTb : defaultBurnIn 5 < 5 := defaultBurnIn_lt (by decide)
  have hrec_pos : 0 < reconstructionRMSE Itest (defaultBurnIn 5) 5 uEns uTrue := by
    refine lt_of_le_of_ne (reconstructionRMSE_nonneg _ _ _ _ _) (Ne.symm fun hz ↦ ?_)
    have hmatch := (reconstructionRMSE_eq_zero_iff hI_ne hTb uEns uTrue).mp hz 5
      (Finset.mem_Icc.mpr ⟨hTb.le, le_rfl⟩) 0 (Finset.mem_univ 0)
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w.ofLp 0) hmatch
    simp [uEns, uTrue, ensembleMean_apply] at hc
  have hfor_pos : 0 < forecastRMSE Itest 5 1 uEns uTrue := by
    refine lt_of_le_of_ne (forecastRMSE_nonneg _ _ _ _ _) (Ne.symm fun hz ↦ ?_)
    have hmatch := (forecastRMSE_eq_zero_iff hI_ne 5 1 uEns uTrue).mp hz 0 (Finset.mem_univ 0)
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w.ofLp 0) hmatch
    simp [uEns, uTrue, ensembleMean_apply] at hc
  refine ⟨fndParams, emb, zf, yf, R, y, η₀, z₀, Itest, uEns, uMid, uTrue,
    differentiable_rk4Step differentiable_stdLorenz63VectorField (1 / 20), hrk4_ne,
    differentiable_lorenz63LegendreDecoder 6, hleg_ne, hsym, hfnd_diff, hfnd_ne,
    partialObsMatrix_mul_transpose emb,
    not_injective_partialObsMatrix_mulVecLin emb (by decide),
    fun _ ↦ rfl, posDef_enkfInnovationCov (by decide) yf hR,
    posDef_enkfEnsembleCapacitance yf hR,
    fun n ↦ enkfAnalysisParticle_eq_of_linearSystem (by decide) zf yf hR y.ofLp η₀ n
      ((enkfEnsembleCapacitance_mulVec_eq_iff yf hR (y.ofLp + η₀ - yf n) _).mpr rfl),
    posDef_augmentedObsCov hR two_ne_zero,
    multivariateGaussianPDFReal_augmentedObs_eq_mul hR two_ne_zero _ y z₀,
    reconstructionRMSE_denom_pos (du := Fin 6) hI_ne hTb, hrec_pos,
    reconstructionRMSE_triangle (by decide) hI_ne hTb uEns uMid uTrue,
    hfor_pos, forecastRMSE_triangle (by decide) hI_ne 5 1 uEns uMid uTrue⟩

end BenchmarkWitness


end Papers.arxiv_2301_11961
