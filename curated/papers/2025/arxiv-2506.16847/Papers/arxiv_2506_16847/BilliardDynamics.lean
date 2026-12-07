module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.LogisticErgodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Set.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Billiard Monodromy, Surface Maps, and Ergodic Lyapunov Exponents

Formalization under standard Lean axioms of the chaotic billiard geometries, discrete dynamical
surface constructions, Jacobian derivatives, and ergodic Lyapunov exponent formulas from Moriya
(`arXiv:2506.16847v1`):

1. **Sinai Billiard Monodromy, Surface Height, and Mode Weights**:
   - Linearized transverse reflection matrices (`sinaiReflectionMatrix`, `sinaiInnerReflection`,
     `sinaiOuterReflection`), free-flight propagation (`sinaiFreeFlight`), half-period blocks
     (`sinaiInnerToOuter`, `sinaiOuterToInner`), and the three-reflection composition
     `sinaiPaperFullMonodromy`, together with symplectic determinant identities (`det = 1`) and
     the exact trace formula `trace_sinaiPaperFullMonodromy`.
   - Counterexample `erratum_sinaiMonodromy_trace_counterexample` showing that
     `trace (sinaiPaperFullMonodromy 1 2) = -8 ≠ 10 / 3` (and `< 2` for all `0 < R_in < R_out`).
   - Sharp repaired monodromy theorems: `concentricAnnulus_monodromy_parabolic` (parabolic
     `det = 1`, `trace = 2`, eigenvalue `1`, zero Lyapunov exponent, and global angular-momentum
     conservation `circularReflection_angularMomentum` and `freeFlight_angularMomentum`) and
     `dispersingSinaiBilliard_monodromy_hyperbolic` (hyperbolic `det = 1`,
     `trace = 2 + 4 * (R_out - R_in) / R_in > 2`, explicit unstable eigenvalue `Λ_sinai > 1`,
     explicit eigenvector, and strictly positive Lyapunov exponent).
   - Annular Sinai surface height `sinaiSurfaceHeight` (continuity and amplitude bound) and
     discrete-mode uniform-Lyapunov weight reduction `sinaiChaoticWeight`.
2. **Stadium Billiard Map and Surface**:
   - Elliptical-base chaotic height `stadiumSurfaceHeight`, 4D collision step
     `stadiumBilliardStep`, kinetic speed-squared conservation `stadiumBilliardStep_speed_sq`,
     Fréchet derivative, and unit Jacobian determinants (`det = 1`).
3. **Logistic Map Surfaces and Ergodic Arcsine Lyapunov Exponent**:
   - Logistic iteration `logisticStep` and `logisticOrbit`, unit-interval invariance
     `logisticStep_mem_Icc`, coupled surface height `logisticSurfaceHeight` (continuity and bound),
     and Birkhoff pointwise ergodic convergence of finite-time Lyapunov averages for
     `logisticStep 4` almost everywhere under `Dynamics.arcsineMeasure` to the arcsine density
     integral `logisticLyapunovIntegral` (and to `Real.log 2`).
4. **Hénon Map and Coupled Logistic Maps**:
   - Discrete steps `henonStep` and `coupledLogisticStep`, exact Fréchet derivatives matching
     `henonJacobian` and `coupledLogisticJacobian`, determinant and trace formulas, and diagonal
     synchronization invariance `coupledLogisticStep_diag`.

## Source correspondence

- `ACH_16.tex` (`arXiv:2506.16847v1`):
  - Section 4.1 (`\ref{eq:sinai_surface}`–`\ref{eq:sinai_weights}`): Sinai billiard height,
    diameter-orbit Lyapunov exponent, and discrete-mode weight reduction.
  - Section 4.2 (`\ref{eq:stadium_surface}`–`\ref{eq:stadium_map}`): stadium billiard surface and
    area-preserving collision map.
  - Section 4.3 (`\ref{eq:logistic_map}`–`\ref{eq:logistic_lyapunov}`): logistic map, coupled
    surface height, and invariant-density Lyapunov integral.
  - Appendix C (`\ref{eq:henon_map}`–`\ref{eq:coupled_jacobian}`): 2D Hénon map and coupled
    logistic maps with Jacobian matrices.
  - Appendix D (`\ref{sec:Lyapunov_Exponent}`): linearized reflection and free-flight monodromy
    matrices and diameter-orbit stability analysis.

## Formalization Notes

- In Appendix D (`\ref{sec:Lyapunov_Exponent}`), the composed matrix
  $M_{\mathrm{full}} = C_{\mathrm{in}} M_{\mathrm{out}} M_{\mathrm{in}}$ includes three
  reflections and uses the sign convention $C(\kappa) = \bigl(\begin{smallmatrix} 1 & 0 \\
  -2\kappa & 1 \end{smallmatrix}\bigr)$, giving $\mathrm{tr}(M_{\mathrm{full}}) = -8 \neq 10/3$ at
  $(R_{\mathrm{in}}, R_{\mathrm{out}}) = (1, 2)$ and $\mathrm{tr}(M_{\mathrm{full}}) < 2$ for all
  $0 < R_{\mathrm{in}} < R_{\mathrm{out}}$. Formalized in
  `erratum_sinaiMonodromy_trace_counterexample` alongside the two repaired theorems
  `concentricAnnulus_monodromy_parabolic` and `dispersingSinaiBilliard_monodromy_hyperbolic`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16847

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

private lemma mul_fin_two (a b c d e f g h : ℝ) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mulVec_fin_two (a b c d x y : ℝ) :
    !![a, b; c, d] *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma smul_fin_two (c x y : ℝ) : c • ![x, y] = ![c * x, c * y] := by
  ext i
  fin_cases i <;> simp

private lemma fin_two_eq_iff (a b c d : ℝ) : ![a, b] = ![c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

private lemma sub_one_fin_two (a b c d : ℝ) :
    !![a, b; c, d] - (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![a - 1, b; c, d - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Section 1: Sinai Billiard Monodromy, Surface Height, and Chaotic Weights -/

section SinaiBilliard

/-- Signed curvature $\kappa_{\mathrm{in}} = +1 / R_{\mathrm{in}}$ of the convex inner obstacle
seen from the interior of an annular Sinai billiard. -/
noncomputable def sinaiCurvatureIn (R_in : ℝ) : ℝ := 1 / R_in

/-- Definitional equation for `sinaiCurvatureIn`. -/
theorem sinaiCurvatureIn_def : sinaiCurvatureIn = fun R_in : ℝ ↦ 1 / R_in := rfl

/-- Pointwise evaluation of `sinaiCurvatureIn`. -/
@[simp, grind =]
theorem sinaiCurvatureIn_apply (R_in : ℝ) : sinaiCurvatureIn R_in = 1 / R_in := rfl

/-- Signed curvature $\kappa_{\mathrm{out}} = -1 / R_{\mathrm{out}}$ of the concave outer circular
boundary seen from the interior of an annular Sinai billiard. -/
noncomputable def sinaiCurvatureOut (R_out : ℝ) : ℝ := -(1 / R_out)

/-- Definitional equation for `sinaiCurvatureOut`. -/
theorem sinaiCurvatureOut_def : sinaiCurvatureOut = fun R_out : ℝ ↦ -(1 / R_out) := rfl

/-- Pointwise evaluation of `sinaiCurvatureOut`. -/
@[simp, grind =]
theorem sinaiCurvatureOut_apply (R_out : ℝ) : sinaiCurvatureOut R_out = -(1 / R_out) := rfl

/-- Linearized transverse reflection matrix $\begin{pmatrix} 1 & 0 \\ -2\kappa & 1 \end{pmatrix}$
at a circular boundary of signed curvature $\kappa$. -/
def sinaiReflectionMatrix (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -2 * κ, 1]

/-- Definitional equation for `sinaiReflectionMatrix`. -/
theorem sinaiReflectionMatrix_def (κ : ℝ) :
    sinaiReflectionMatrix κ = !![1, 0; -2 * κ, 1] := rfl

/-- Pointwise entry evaluation of `sinaiReflectionMatrix`. -/
@[simp, grind =]
theorem sinaiReflectionMatrix_apply (κ : ℝ) (i j : Fin 2) :
    sinaiReflectionMatrix κ i j = !![1, 0; -2 * κ, 1] i j := rfl

/-- Inner circular reflection matrix $C_{\mathrm{in}}$ with curvature
$\kappa_{\mathrm{in}} = 1 / R_{\mathrm{in}}$. -/
noncomputable def sinaiInnerReflection (R_in : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiReflectionMatrix (sinaiCurvatureIn R_in)

/-- Definitional equation for `sinaiInnerReflection`. -/
theorem sinaiInnerReflection_def (R_in : ℝ) :
    sinaiInnerReflection R_in = sinaiReflectionMatrix (sinaiCurvatureIn R_in) := rfl

/-- Outer circular reflection matrix $C_{\mathrm{out}}$ with curvature
$\kappa_{\mathrm{out}} = -1 / R_{\mathrm{out}}$. -/
noncomputable def sinaiOuterReflection (R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiReflectionMatrix (sinaiCurvatureOut R_out)

/-- Definitional equation for `sinaiOuterReflection`. -/
theorem sinaiOuterReflection_def (R_out : ℝ) :
    sinaiOuterReflection R_out = sinaiReflectionMatrix (sinaiCurvatureOut R_out) := rfl

/-- Free-flight propagation matrix $M_{\mathrm{flight}}(L) = \begin{pmatrix} 1 & L \\ 0 & 1
\end{pmatrix}$ over horizontal distance $L$. -/
def sinaiFreeFlight (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, L; 0, 1]

/-- Definitional equation for `sinaiFreeFlight`. -/
theorem sinaiFreeFlight_def (L : ℝ) : sinaiFreeFlight L = !![1, L; 0, 1] := rfl

/-- Pointwise entry evaluation of `sinaiFreeFlight`. -/
@[simp, grind =]
theorem sinaiFreeFlight_apply (L : ℝ) (i j : Fin 2) :
    sinaiFreeFlight L i j = !![1, L; 0, 1] i j := rfl

/-- Half-period inner-reflection plus free-flight transfer matrix
$M_{\mathrm{in} \to \mathrm{out}} = M_{\mathrm{flight}}(R_{\mathrm{out}} - R_{\mathrm{in}})
C_{\mathrm{in}}$. -/
noncomputable def sinaiInnerToOuter (R_in R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiFreeFlight (R_out - R_in) * sinaiInnerReflection R_in

/-- Definitional equation for `sinaiInnerToOuter`. -/
theorem sinaiInnerToOuter_def (R_in R_out : ℝ) :
    sinaiInnerToOuter R_in R_out = sinaiFreeFlight (R_out - R_in) * sinaiInnerReflection R_in :=
  rfl

/-- Half-period outer-reflection plus free-flight transfer matrix
$M_{\mathrm{out} \to \mathrm{in}} = M_{\mathrm{flight}}(R_{\mathrm{out}} - R_{\mathrm{in}})
C_{\mathrm{out}}$. -/
noncomputable def sinaiOuterToInner (R_in R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiFreeFlight (R_out - R_in) * sinaiOuterReflection R_out

/-- Definitional equation for `sinaiOuterToInner`. -/
theorem sinaiOuterToInner_def (R_in R_out : ℝ) :
    sinaiOuterToInner R_in R_out =
      sinaiFreeFlight (R_out - R_in) * sinaiOuterReflection R_out := rfl

/-- Composed monodromy matrix $C_{\mathrm{in}} (M_{\mathrm{out} \to \mathrm{in}}
M_{\mathrm{in} \to \mathrm{out}})$ from the linearized diameter-orbit derivation. -/
noncomputable def sinaiPaperFullMonodromy (R_in R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiInnerReflection R_in * (sinaiOuterToInner R_in R_out * sinaiInnerToOuter R_in R_out)

/-- Definitional equation for `sinaiPaperFullMonodromy`. -/
theorem sinaiPaperFullMonodromy_def (R_in R_out : ℝ) :
    sinaiPaperFullMonodromy R_in R_out =
      sinaiInnerReflection R_in * (sinaiOuterToInner R_in R_out * sinaiInnerToOuter R_in R_out) :=
  rfl

/-- Area preservation ($\det = 1$) of `sinaiReflectionMatrix`. -/
@[simp]
theorem det_sinaiReflectionMatrix (κ : ℝ) : (sinaiReflectionMatrix κ).det = 1 := by
  rw [sinaiReflectionMatrix_def, Matrix.det_fin_two_of]
  ring

/-- Area preservation ($\det = 1$) of `sinaiInnerReflection`. -/
@[simp]
theorem det_sinaiInnerReflection (R_in : ℝ) : (sinaiInnerReflection R_in).det = 1 :=
  det_sinaiReflectionMatrix (sinaiCurvatureIn R_in)

/-- Area preservation ($\det = 1$) of `sinaiOuterReflection`. -/
@[simp]
theorem det_sinaiOuterReflection (R_out : ℝ) : (sinaiOuterReflection R_out).det = 1 :=
  det_sinaiReflectionMatrix (sinaiCurvatureOut R_out)

/-- Area preservation ($\det = 1$) of `sinaiFreeFlight`. -/
@[simp]
theorem det_sinaiFreeFlight (L : ℝ) : (sinaiFreeFlight L).det = 1 := by
  rw [sinaiFreeFlight_def, Matrix.det_fin_two_of]
  ring

/-- Area preservation ($\det = 1$) of `sinaiInnerToOuter`. -/
@[simp]
theorem det_sinaiInnerToOuter (R_in R_out : ℝ) : (sinaiInnerToOuter R_in R_out).det = 1 := by
  rw [sinaiInnerToOuter_def, Matrix.det_mul, det_sinaiFreeFlight, det_sinaiInnerReflection, mul_one]

/-- Area preservation ($\det = 1$) of `sinaiOuterToInner`. -/
@[simp]
theorem det_sinaiOuterToInner (R_in R_out : ℝ) : (sinaiOuterToInner R_in R_out).det = 1 := by
  rw [sinaiOuterToInner_def, Matrix.det_mul, det_sinaiFreeFlight, det_sinaiOuterReflection, mul_one]

/-- Area preservation ($\det = 1$) of `sinaiPaperFullMonodromy`. -/
@[simp]
theorem det_sinaiPaperFullMonodromy (R_in R_out : ℝ) :
    (sinaiPaperFullMonodromy R_in R_out).det = 1 := by
  rw [sinaiPaperFullMonodromy_def, Matrix.det_mul, Matrix.det_mul, det_sinaiInnerReflection,
    det_sinaiOuterToInner, det_sinaiInnerToOuter, mul_one, mul_one]

/-- Exact closed-form trace of `sinaiPaperFullMonodromy` for nonzero radii $R_{\mathrm{in}}$ and
$R_{\mathrm{out}}$. -/
theorem trace_sinaiPaperFullMonodromy {R_in R_out : ℝ} (hIn : R_in ≠ 0) (hOut : R_out ≠ 0) :
    (sinaiPaperFullMonodromy R_in R_out).trace =
      2 - 4 * (R_out - R_in) * (4 * R_out - 3 * R_in) / (R_in * R_out) := by
  simp_rw [sinaiPaperFullMonodromy_def, sinaiOuterToInner_def, sinaiInnerToOuter_def,
    sinaiInnerReflection_def, sinaiOuterReflection_def, sinaiReflectionMatrix_def,
    sinaiFreeFlight_def, sinaiCurvatureIn_apply, sinaiCurvatureOut_apply,
    mul_fin_two, Matrix.trace_fin_two_of]
  field_simp
  ring

/-- Counterexample showing that `sinaiPaperFullMonodromy` has trace $-8 \neq 10/3$ at
$(R_{\mathrm{in}}, R_{\mathrm{out}}) = (1, 2)$, and strictly sub-parabolic trace $< 2$ for all
$0 < R_{\mathrm{in}} < R_{\mathrm{out}}$, whereas
$\frac{R_{\mathrm{out}} + R_{\mathrm{in}}}{R_{\mathrm{out}} - R_{\mathrm{in}}} +
\frac{R_{\mathrm{out}} - R_{\mathrm{in}}}{R_{\mathrm{out}} + R_{\mathrm{in}}} > 2$. -/
theorem erratum_sinaiMonodromy_trace_counterexample :
    ((sinaiPaperFullMonodromy 1 2).trace = -8 ∧
      ((2 : ℝ) + 1) / (2 - 1) + (2 - 1) / ((2 : ℝ) + 1) = 10 / 3 ∧
      (sinaiPaperFullMonodromy 1 2).trace ≠
        ((2 : ℝ) + 1) / (2 - 1) + (2 - 1) / ((2 : ℝ) + 1)) ∧
    ∀ {R_in R_out : ℝ}, 0 < R_in → R_in < R_out →
      (sinaiPaperFullMonodromy R_in R_out).trace < 2 ∧
        (2 : ℝ) < (R_out + R_in) / (R_out - R_in) + (R_out - R_in) / (R_out + R_in) := by
  have h12 : (sinaiPaperFullMonodromy 1 2).trace = -8 := by
    rw [trace_sinaiPaperFullMonodromy one_ne_zero two_ne_zero]
    norm_num
  refine ⟨⟨h12, by norm_num, by rw [h12]; norm_num⟩, fun {R_in R_out} hIn hlt ↦ ?_⟩
  have hOut : 0 < R_out := hIn.trans hlt
  rw [trace_sinaiPaperFullMonodromy hIn.ne' hOut.ne']
  have hdiff : 0 < R_out - R_in := sub_pos.mpr hlt
  have hsum : 0 < R_out + R_in := add_pos hOut hIn
  have hlin : 0 < 4 * R_out - 3 * R_in := by linarith
  have hpos_term : 0 < 4 * (R_out - R_in) * (4 * R_out - 3 * R_in) / (R_in * R_out) := by
    positivity
  refine ⟨by linarith, ?_⟩
  have hid :
      (R_out + R_in) / (R_out - R_in) + (R_out - R_in) / (R_out + R_in) - 2 =
        4 * R_in ^ 2 / ((R_out - R_in) * (R_out + R_in)) := by
    field_simp
    ring
  have hsq_pos : 0 < 4 * R_in ^ 2 / ((R_out - R_in) * (R_out + R_in)) := by positivity
  linarith

/-- Physical transverse reflection Jacobian $\begin{pmatrix} 1 & 0 \\ 2\kappa & 1 \end{pmatrix}$ in
lab coordinates $(y, v_y)$ at a boundary of signed curvature $\kappa$ (convex inward $\kappa > 0$,
flat $\kappa = 0$, concave inward $\kappa < 0$). -/
def physicalReflectionMatrix (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 2 * κ, 1]

/-- Definitional equation for `physicalReflectionMatrix`. -/
theorem physicalReflectionMatrix_def (κ : ℝ) :
    physicalReflectionMatrix κ = !![1, 0; 2 * κ, 1] := rfl

/-- Area preservation ($\det = 1$) of `physicalReflectionMatrix`. -/
@[simp]
theorem det_physicalReflectionMatrix (κ : ℝ) : (physicalReflectionMatrix κ).det = 1 := by
  rw [physicalReflectionMatrix_def, Matrix.det_fin_two_of]
  ring

/-- Round-trip Poincaré monodromy matrix for two reflections of curvatures $\kappa_{\mathrm{in}}$
and $\kappa_{\mathrm{out}}$ separated by free-flight distance $L$. -/
def billiardRoundTripMonodromy (κ_in κ_out L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sinaiFreeFlight L * physicalReflectionMatrix κ_out *
    sinaiFreeFlight L * physicalReflectionMatrix κ_in

/-- Definitional equation for `billiardRoundTripMonodromy`. -/
theorem billiardRoundTripMonodromy_def (κ_in κ_out L : ℝ) :
    billiardRoundTripMonodromy κ_in κ_out L =
      sinaiFreeFlight L * physicalReflectionMatrix κ_out *
        sinaiFreeFlight L * physicalReflectionMatrix κ_in := rfl

private lemma billiardRoundTripMonodromy_eq (κ_in κ_out L : ℝ) :
    billiardRoundTripMonodromy κ_in κ_out L =
      !![1 + 4 * κ_in * L + 2 * κ_out * L + 4 * κ_in * κ_out * L ^ 2,
         2 * L + 2 * κ_out * L ^ 2;
         2 * κ_in + 2 * κ_out + 4 * κ_in * κ_out * L,
         1 + 2 * κ_out * L] := by
  simp_rw [billiardRoundTripMonodromy_def, sinaiFreeFlight_def, physicalReflectionMatrix_def,
    mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Area preservation ($\det = 1$) of `billiardRoundTripMonodromy`. -/
@[simp]
theorem det_billiardRoundTripMonodromy (κ_in κ_out L : ℝ) :
    (billiardRoundTripMonodromy κ_in κ_out L).det = 1 := by
  simp [billiardRoundTripMonodromy_def]

/-- Exact trace identity for `billiardRoundTripMonodromy`:
$\mathrm{tr}(M) = 2 + 4(\kappa_{\mathrm{in}} + \kappa_{\mathrm{out}}) L +
4 \kappa_{\mathrm{in}} \kappa_{\mathrm{out}} L^2$. -/
theorem trace_billiardRoundTripMonodromy (κ_in κ_out L : ℝ) :
    (billiardRoundTripMonodromy κ_in κ_out L).trace =
      2 + 4 * (κ_in + κ_out) * L + 4 * κ_in * κ_out * L ^ 2 := by
  rw [billiardRoundTripMonodromy_eq, Matrix.trace_fin_two_of]
  ring

/-- Round-trip monodromy matrix for a concentric circular annulus of inner radius $R_{\mathrm{in}}$
and outer radius $R_{\mathrm{out}}$. -/
noncomputable def annulusMonodromy (R_in R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  billiardRoundTripMonodromy (1 / R_in) (-(1 / R_out)) (R_out - R_in)

/-- Definitional equation for `annulusMonodromy`. -/
theorem annulusMonodromy_def (R_in R_out : ℝ) :
    annulusMonodromy R_in R_out =
      billiardRoundTripMonodromy (1 / R_in) (-(1 / R_out)) (R_out - R_in) := rfl

/-- **Parabolic monodromy of the concentric circular annulus**: with physical reflection signs
$+2 / R_{\mathrm{in}}$ and $-2 / R_{\mathrm{out}}$ and flight distance $L = R_{\mathrm{out}} -
R_{\mathrm{in}}$, the round-trip monodromy matrix has $\det = 1$, $\mathrm{tr} = 2$, unipotent
Jordan relation $(M - I)^2 = 0$, explicit eigenvector $[R_{\mathrm{in}}, -1]^{\mathsf{T}}$ with
eigenvalue $1$, and zero Lyapunov exponent $\ln 1 = 0$. -/
theorem concentricAnnulus_monodromy_parabolic {R_in R_out : ℝ}
    (hIn : R_in ≠ 0) (hOut : R_out ≠ 0) :
    (annulusMonodromy R_in R_out).det = 1 ∧
      (annulusMonodromy R_in R_out).trace = 2 ∧
      (annulusMonodromy R_in R_out - 1) ^ 2 = 0 ∧
      annulusMonodromy R_in R_out *ᵥ ![R_in, -1] = (1 : ℝ) • ![R_in, -1] ∧
      Real.log 1 = 0 := by
  have hdet : (annulusMonodromy R_in R_out).det = 1 :=
    det_billiardRoundTripMonodromy _ _ _
  have htr : (annulusMonodromy R_in R_out).trace = 2 := by
    rw [annulusMonodromy_def, trace_billiardRoundTripMonodromy]
    field_simp
    ring
  have hnil : (annulusMonodromy R_in R_out - 1) ^ 2 = 0 := by
    rw [annulusMonodromy_def, billiardRoundTripMonodromy_eq, sq, sub_one_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> · field_simp; ring
  have heig : annulusMonodromy R_in R_out *ᵥ ![R_in, -1] = (1 : ℝ) • ![R_in, -1] := by
    rw [annulusMonodromy_def, billiardRoundTripMonodromy_eq, mulVec_fin_two, smul_fin_two,
      fin_two_eq_iff]
    refine ⟨?_, ?_⟩ <;> · field_simp; ring
  exact ⟨hdet, htr, hnil, heig, Real.log_one⟩

/-- Specular reflection of velocity `vel` across the radial normal at `pos` on a circle of
radius `R` centered at the origin. -/
noncomputable def circularReflection (R : ℝ) (pos vel : ℝ × ℝ) : ℝ × ℝ :=
  let c := vel.1 * (pos.1 / R) + vel.2 * (pos.2 / R)
  (vel.1 - 2 * c * (pos.1 / R), vel.2 - 2 * c * (pos.2 / R))

/-- Definitional equation for `circularReflection`. -/
theorem circularReflection_def (R : ℝ) (pos vel : ℝ × ℝ) :
    circularReflection R pos vel =
      (vel.1 - 2 * (vel.1 * (pos.1 / R) + vel.2 * (pos.2 / R)) * (pos.1 / R),
       vel.2 - 2 * (vel.1 * (pos.1 / R) + vel.2 * (pos.2 / R)) * (pos.2 / R)) := rfl

/-- Exact conservation of 2D angular momentum $x v_y - y v_x$ under specular reflection across any
origin-centered circle. -/
theorem circularReflection_angularMomentum (R : ℝ) (pos vel : ℝ × ℝ) :
    pos.1 * (circularReflection R pos vel).2 - pos.2 * (circularReflection R pos vel).1 =
      pos.1 * vel.2 - pos.2 * vel.1 := by
  rw [circularReflection_def]
  ring

/-- Exact conservation of 2D angular momentum $x v_y - y v_x$ under free flight
$(x, y) \mapsto (x + t v_x, y + t v_y)$. -/
theorem freeFlight_angularMomentum (t : ℝ) (pos vel : ℝ × ℝ) :
    (pos.1 + t * vel.1) * vel.2 - (pos.2 + t * vel.2) * vel.1 =
      pos.1 * vel.2 - pos.2 * vel.1 := by
  ring

/-- Speed-squared conservation under specular circular reflection on a circle of radius `R ≠ 0`. -/
theorem circularReflection_speed_sq {R : ℝ} {pos vel : ℝ × ℝ}
    (hR : R ≠ 0) (hcirc : pos.1 ^ 2 + pos.2 ^ 2 = R ^ 2) :
    (circularReflection R pos vel).1 ^ 2 + (circularReflection R pos vel).2 ^ 2 =
      vel.1 ^ 2 + vel.2 ^ 2 := by
  rw [circularReflection_def]
  have hunit : (pos.1 / R) ^ 2 + (pos.2 / R) ^ 2 = 1 := by
    field_simp
    exact hcirc
  linear_combination 4 * (vel.1 * (pos.1 / R) + vel.2 * (pos.2 / R)) ^ 2 * hunit

/-- Round-trip monodromy matrix for a dispersing Sinai billiard with convex circular scatterer of
radius $R_{\mathrm{in}}$ and flat outer wall ($\kappa_{\mathrm{out}} = 0$) at distance
$L = R_{\mathrm{out}} - R_{\mathrm{in}}$. -/
noncomputable def dispersingSinaiMonodromy (R_in R_out : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  billiardRoundTripMonodromy (1 / R_in) 0 (R_out - R_in)

/-- Definitional equation for `dispersingSinaiMonodromy`. -/
theorem dispersingSinaiMonodromy_def (R_in R_out : ℝ) :
    dispersingSinaiMonodromy R_in R_out =
      billiardRoundTripMonodromy (1 / R_in) 0 (R_out - R_in) := rfl

/-- Unstable eigenvalue $\Lambda_{\mathrm{Sinai}} = \frac{2 R_{\mathrm{out}} - R_{\mathrm{in}} +
2 \sqrt{R_{\mathrm{out}}(R_{\mathrm{out}} - R_{\mathrm{in}})}}{R_{\mathrm{in}}}$ of the
dispersing Sinai billiard round-trip monodromy matrix. -/
noncomputable def dispersingSinaiEigenvalue (R_in R_out : ℝ) : ℝ :=
  (2 * R_out - R_in + 2 * Real.sqrt (R_out * (R_out - R_in))) / R_in

/-- Definitional equation for `dispersingSinaiEigenvalue`. -/
theorem dispersingSinaiEigenvalue_def (R_in R_out : ℝ) :
    dispersingSinaiEigenvalue R_in R_out =
      (2 * R_out - R_in + 2 * Real.sqrt (R_out * (R_out - R_in))) / R_in := rfl

/-- Unstable eigenvector $[R_{\mathrm{in}}(\Lambda_{\mathrm{Sinai}} - 1), 2]^{\mathsf{T}}$ of
`dispersingSinaiMonodromy R_in R_out`. -/
noncomputable def dispersingSinaiEigenvector (R_in R_out : ℝ) : Fin 2 → ℝ :=
  ![R_in * (dispersingSinaiEigenvalue R_in R_out - 1), 2]

/-- Definitional equation for `dispersingSinaiEigenvector`. -/
theorem dispersingSinaiEigenvector_def (R_in R_out : ℝ) :
    dispersingSinaiEigenvector R_in R_out =
      ![R_in * (dispersingSinaiEigenvalue R_in R_out - 1), 2] := rfl

/-- **Hyperbolic monodromy and positive Lyapunov exponent of the dispersing Sinai billiard**: for a
flat outer boundary ($\kappa_{\mathrm{out}} = 0$) at distance
$L = R_{\mathrm{out}} - R_{\mathrm{in}} > 0$ from a convex circular scatterer
($\kappa_{\mathrm{in}} = 1 / R_{\mathrm{in}} > 0$), the
round-trip monodromy matrix has $\det = 1$, trace $2 + 4(R_{\mathrm{out}} - R_{\mathrm{in}}) /
R_{\mathrm{in}} > 2$, explicit unstable eigenvalue $\Lambda_{\mathrm{Sinai}} > 1$ satisfying
$\Lambda_{\mathrm{Sinai}} + \Lambda_{\mathrm{Sinai}}^{-1} = \mathrm{tr}(M_{\mathrm{Sinai}})$ and
$M_{\mathrm{Sinai}} v = \Lambda_{\mathrm{Sinai}} v$ for $v \neq 0$, and strictly positive
Lyapunov exponent $0 < \ln \Lambda_{\mathrm{Sinai}}$. -/
theorem dispersingSinaiBilliard_monodromy_hyperbolic {R_in R_out : ℝ}
    (hIn : 0 < R_in) (hlt : R_in < R_out) :
    (dispersingSinaiMonodromy R_in R_out).det = 1 ∧
      (dispersingSinaiMonodromy R_in R_out).trace = 2 + 4 * (R_out - R_in) / R_in ∧
      2 < (dispersingSinaiMonodromy R_in R_out).trace ∧
      1 < dispersingSinaiEigenvalue R_in R_out ∧
      dispersingSinaiEigenvalue R_in R_out + (dispersingSinaiEigenvalue R_in R_out)⁻¹ =
        (dispersingSinaiMonodromy R_in R_out).trace ∧
      dispersingSinaiEigenvector R_in R_out ≠ 0 ∧
      dispersingSinaiMonodromy R_in R_out *ᵥ dispersingSinaiEigenvector R_in R_out =
        dispersingSinaiEigenvalue R_in R_out • dispersingSinaiEigenvector R_in R_out ∧
      0 < Real.log (dispersingSinaiEigenvalue R_in R_out) := by
  set S : ℝ := Real.sqrt (R_out * (R_out - R_in))
  set Lam : ℝ := dispersingSinaiEigenvalue R_in R_out
  have hOut : 0 < R_out := hIn.trans hlt
  have hdiff : 0 < R_out - R_in := sub_pos.mpr hlt
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hOut hdiff)
  have hS_sq : S ^ 2 = R_out * (R_out - R_in) := Real.sq_sqrt (mul_pos hOut hdiff).le
  have hdet : (dispersingSinaiMonodromy R_in R_out).det = 1 :=
    det_billiardRoundTripMonodromy _ _ _
  have htr : (dispersingSinaiMonodromy R_in R_out).trace = 2 + 4 * (R_out - R_in) / R_in := by
    rw [dispersingSinaiMonodromy_def, trace_billiardRoundTripMonodromy]
    ring
  have htr_gt : 2 < (dispersingSinaiMonodromy R_in R_out).trace := by
    rw [htr]
    have hterm : 0 < 4 * (R_out - R_in) / R_in := by positivity
    linarith
  have hLam_gt : 1 < Lam := by
    change 1 < (2 * R_out - R_in + 2 * S) / R_in
    rw [lt_div_iff₀ hIn]
    linarith
  have hLam_ne : Lam ≠ 0 := (zero_lt_one.trans hLam_gt).ne'
  have hinv : Lam⁻¹ = (2 * R_out - R_in - 2 * S) / R_in := by
    refine inv_eq_of_mul_eq_one_right ?_
    change ((2 * R_out - R_in + 2 * S) / R_in) * ((2 * R_out - R_in - 2 * S) / R_in) = 1
    have hnum : (2 * R_out - R_in + 2 * S) * (2 * R_out - R_in - 2 * S) = R_in ^ 2 := by
      linear_combination -4 * hS_sq
    rw [div_mul_div_comm, hnum, ← sq, div_self (pow_ne_zero 2 hIn.ne')]
  have hsum : Lam + Lam⁻¹ = (dispersingSinaiMonodromy R_in R_out).trace := by
    rw [htr, hinv]
    change (2 * R_out - R_in + 2 * S) / R_in + (2 * R_out - R_in - 2 * S) / R_in =
      2 + 4 * (R_out - R_in) / R_in
    field_simp
    ring
  have hv_ne : dispersingSinaiEigenvector R_in R_out ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [dispersingSinaiEigenvector_def] at h1
  have heig : dispersingSinaiMonodromy R_in R_out *ᵥ dispersingSinaiEigenvector R_in R_out =
      Lam • dispersingSinaiEigenvector R_in R_out := by
    have hquad : Lam ^ 2 - (2 + 4 * (R_out - R_in) / R_in) * Lam + 1 = 0 := by
      rw [← htr, ← hsum]
      field_simp
      ring
    rw [dispersingSinaiMonodromy_def, billiardRoundTripMonodromy_eq,
      dispersingSinaiEigenvector_def, mulVec_fin_two, smul_fin_two, fin_two_eq_iff]
    change
      (1 + 4 * (1 / R_in) * (R_out - R_in) + 2 * 0 * (R_out - R_in) +
          4 * (1 / R_in) * 0 * (R_out - R_in) ^ 2) * (R_in * (Lam - 1)) +
        (2 * (R_out - R_in) + 2 * 0 * (R_out - R_in) ^ 2) * 2 =
        Lam * (R_in * (Lam - 1)) ∧
      (2 * (1 / R_in) + 2 * 0 + 4 * (1 / R_in) * 0 * (R_out - R_in)) * (R_in * (Lam - 1)) +
        (1 + 2 * 0 * (R_out - R_in)) * 2 = Lam * 2
    have hcancel : (1 / R_in) * R_in = 1 := one_div_mul_cancel hIn.ne'
    refine ⟨?_, ?_⟩
    · linear_combination -R_in * hquad - 4 * (R_out - R_in) * hcancel
    · linear_combination 2 * (Lam - 1) * hcancel
  exact ⟨hdet, htr, htr_gt, hLam_gt, hsum, hv_ne, heig, Real.log_pos hLam_gt⟩

/-- Radial phase $\phi_r = 2\pi r / \Lambda_r$ on an annular optical aperture. -/
noncomputable def sinaiRadialPhase (r Λ_r : ℝ) : ℝ :=
  2 * Real.pi * r / Λ_r

/-- Definitional equation for `sinaiRadialPhase`. -/
theorem sinaiRadialPhase_def (r Λ_r : ℝ) :
    sinaiRadialPhase r Λ_r = 2 * Real.pi * r / Λ_r := rfl

/-- Annular Sinai billiard surface height function
$h_{\mathrm{Sinai}}(r, \theta) = h_0 + \epsilon \sum_{n=0}^N \sum_{m=0}^M
A_{nm} \cos(n \phi_r + m \theta + \phi_{nm})$. -/
noncomputable def sinaiSurfaceHeight (h₀ ε Λ_r : ℝ) (N M : ℕ)
    (A φ : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  h₀ + ε * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (M + 1),
    A n m * Real.cos (n * sinaiRadialPhase r Λ_r + m * θ + φ n m)

/-- Definitional equation for `sinaiSurfaceHeight`. -/
theorem sinaiSurfaceHeight_def (h₀ ε Λ_r : ℝ) (N M : ℕ)
    (A φ : ℕ → ℕ → ℝ) (r θ : ℝ) :
    sinaiSurfaceHeight h₀ ε Λ_r N M A φ r θ =
      h₀ + ε * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (M + 1),
        A n m * Real.cos (n * sinaiRadialPhase r Λ_r + m * θ + φ n m) := rfl

/-- Continuity of `sinaiSurfaceHeight` in polar coordinates $(r, \theta) \in \mathbb{R}^2$. -/
@[continuity, fun_prop]
theorem continuous_sinaiSurfaceHeight (h₀ ε Λ_r : ℝ) (N M : ℕ) (A φ : ℕ → ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ sinaiSurfaceHeight h₀ ε Λ_r N M A φ p.1 p.2) := by
  simp only [sinaiSurfaceHeight_def, sinaiRadialPhase_def]
  fun_prop

/-- Uniform amplitude bound on `sinaiSurfaceHeight` around baseline height $h_0$. -/
theorem abs_sinaiSurfaceHeight_sub_le (h₀ ε Λ_r : ℝ) (N M : ℕ)
    (A φ : ℕ → ℕ → ℝ) (r θ : ℝ) :
    |sinaiSurfaceHeight h₀ ε Λ_r N M A φ r θ - h₀| ≤
      |ε| * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (M + 1), |A n m| := by
  rw [sinaiSurfaceHeight_def, add_sub_cancel_left, abs_mul]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- General mode weight $\sigma_{\mathrm{chaos}}^2 \, F_{nm} \, |A_{nm}|^2 \,
(\lambda_L / |\lambda_L|_{\max})$ prior to uniform-Lyapunov normalization. -/
noncomputable def sinaiChaoticWeightGeneral (σ_sq F_nm A_nm_sq lyapL lyapMax : ℝ) : ℝ :=
  σ_sq * F_nm * A_nm_sq * (lyapL / lyapMax)

/-- Definitional equation for `sinaiChaoticWeightGeneral`. -/
theorem sinaiChaoticWeightGeneral_def (σ_sq F_nm A_nm_sq lyapL lyapMax : ℝ) :
    sinaiChaoticWeightGeneral σ_sq F_nm A_nm_sq lyapL lyapMax =
      σ_sq * F_nm * A_nm_sq * (lyapL / lyapMax) := rfl

/-- Reduced Sinai chaotic mode weight
$\omega_{nm}^{(\mathrm{Sinai})} = |A_{nm}|^2 \, \lambda_L^{(\mathrm{Sinai})} \, F_{nm}$. -/
def sinaiChaoticWeight (A_nm_sq lyapSinai F_nm : ℝ) : ℝ :=
  A_nm_sq * lyapSinai * F_nm

/-- Definitional equation for `sinaiChaoticWeight`. -/
theorem sinaiChaoticWeight_def (A_nm_sq lyapSinai F_nm : ℝ) :
    sinaiChaoticWeight A_nm_sq lyapSinai F_nm = A_nm_sq * lyapSinai * F_nm := rfl

/-- **Discrete-mode spectral delta reduction**: when discrete modes carry distinct spatial
frequencies `freq : ℕ × ℕ → ℝ × ℝ` on `modes : Finset (ℕ × ℕ)`, the discrete-spectrum sum
for mode `nm ∈ modes` collapses to `sinaiChaoticWeightGeneral`. -/
theorem sinaiChaoticWeightGeneral_eq
    {modes : Finset (ℕ × ℕ)} {freq : ℕ × ℕ → ℝ × ℝ}
    (hinj : Set.InjOn freq (modes : Set (ℕ × ℕ)))
    {nm : ℕ × ℕ} (hnm : nm ∈ modes)
    (F_Z : ℝ × ℝ → ℝ) (A_sq : ℕ × ℕ → ℝ) (σ_sq lyapSinai lyapMax : ℝ) :
    (∑ q ∈ modes, σ_sq * F_Z (freq nm) * A_sq q *
      (if freq nm = freq q then (1 : ℝ) else 0) * (lyapSinai / lyapMax)) =
      sinaiChaoticWeightGeneral σ_sq (F_Z (freq nm)) (A_sq nm) lyapSinai lyapMax := by
  rw [Finset.sum_eq_single_of_mem nm hnm]
  · simp [sinaiChaoticWeightGeneral_def]
  · intro q hq hne
    have hfreq : freq nm ≠ freq q := fun h ↦ hne (hinj hnm hq h).symm
    simp [hfreq]

/-- **Discrete-mode uniform-Lyapunov weight reduction**: when discrete modes carry distinct spatial
frequencies `freq : ℕ × ℕ → ℝ × ℝ` on `modes : Finset (ℕ × ℕ)`, the discrete-spectrum sum for
mode `nm ∈ modes` reduces under $\sigma_{\mathrm{chaos}}^2 = \lambda_L^{(\mathrm{Sinai})}$ and
$|\lambda_L|_{\max} = \lambda_L^{(\mathrm{Sinai})} \neq 0$ to `sinaiChaoticWeight`. -/
theorem sinaiChaoticWeight_reduction
    {modes : Finset (ℕ × ℕ)} {freq : ℕ × ℕ → ℝ × ℝ}
    (hinj : Set.InjOn freq (modes : Set (ℕ × ℕ)))
    {nm : ℕ × ℕ} (hnm : nm ∈ modes)
    (F_Z : ℝ × ℝ → ℝ) (A_sq : ℕ × ℕ → ℝ)
    {lyapSinai : ℝ} (hlyap : lyapSinai ≠ 0) :
    (∑ q ∈ modes, lyapSinai * F_Z (freq nm) * A_sq q *
      (if freq nm = freq q then (1 : ℝ) else 0) * (lyapSinai / lyapSinai)) =
      sinaiChaoticWeight (A_sq nm) lyapSinai (F_Z (freq nm)) := by
  rw [sinaiChaoticWeightGeneral_eq hinj hnm, sinaiChaoticWeightGeneral_def,
    sinaiChaoticWeight_def, div_self hlyap, mul_one]
  ring

end SinaiBilliard

/-! ### Section 2: Stadium Billiard Map and Surface -/

section StadiumBilliard

/-- Elliptical mirror height with chaotic stadium-billiard perturbation:
$h_{\mathrm{stadium}}(x, y) = \frac{x^2}{2 R_x} + \frac{y^2}{2 R_y} +
\epsilon \mathcal{H}_{\mathrm{chaos}}(x, y)$. -/
noncomputable def stadiumSurfaceHeight (R_x R_y ε : ℝ) (H_chaos : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x ^ 2 / (2 * R_x) + y ^ 2 / (2 * R_y) + ε * H_chaos x y

/-- Definitional equation for `stadiumSurfaceHeight`. -/
theorem stadiumSurfaceHeight_def (R_x R_y ε : ℝ) (H_chaos : ℝ → ℝ → ℝ) (x y : ℝ) :
    stadiumSurfaceHeight R_x R_y ε H_chaos x y =
      x ^ 2 / (2 * R_x) + y ^ 2 / (2 * R_y) + ε * H_chaos x y := rfl

/-- Continuity of `stadiumSurfaceHeight` when the chaotic perturbation
$\mathcal{H}_{\mathrm{chaos}}$ is continuous. -/
theorem continuous_stadiumSurfaceHeight (R_x R_y ε : ℝ) {H_chaos : ℝ → ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ ↦ H_chaos p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ stadiumSurfaceHeight R_x R_y ε H_chaos p.1 p.2) := by
  simp only [stadiumSurfaceHeight_def]
  fun_prop

/-- Perturbation bound on `stadiumSurfaceHeight` relative to the base elliptical profile. -/
theorem abs_stadiumSurfaceHeight_sub_le (R_x R_y ε : ℝ) {H_chaos : ℝ → ℝ → ℝ} {M : ℝ}
    (hM : ∀ x y, |H_chaos x y| ≤ M) (x y : ℝ) :
    |stadiumSurfaceHeight R_x R_y ε H_chaos x y -
        (x ^ 2 / (2 * R_x) + y ^ 2 / (2 * R_y))| ≤ |ε| * M := by
  rw [stadiumSurfaceHeight_def, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg ε)

/-- Four-dimensional stadium billiard collision step mapping $(x, y, v_x, v_y)$ with free-flight
time $\tau$ and reflection angle $\phi$ to $(x', y', v_x', v_y')$. -/
noncomputable def stadiumBilliardStep (τ φ : ℝ) (state : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (state.1 + state.2.2.1 * τ,
   state.2.1 + state.2.2.2 * τ,
   state.2.2.1 * Real.cos (2 * φ) - state.2.2.2 * Real.sin (2 * φ),
   state.2.2.1 * Real.sin (2 * φ) + state.2.2.2 * Real.cos (2 * φ))

/-- Definitional equation for `stadiumBilliardStep`. -/
theorem stadiumBilliardStep_def (τ φ x y vx vy : ℝ) :
    stadiumBilliardStep τ φ (x, y, vx, vy) =
      (x + vx * τ,
       y + vy * τ,
       vx * Real.cos (2 * φ) - vy * Real.sin (2 * φ),
       vx * Real.sin (2 * φ) + vy * Real.cos (2 * φ)) := rfl

/-- **Kinetic speed preservation** under `stadiumBilliardStep`:
$v_x'^2 + v_y'^2 = v_x^2 + v_y^2$. -/
theorem stadiumBilliardStep_speed_sq (τ φ : ℝ) (state : ℝ × ℝ × ℝ × ℝ) :
    (stadiumBilliardStep τ φ state).2.2.1 ^ 2 + (stadiumBilliardStep τ φ state).2.2.2 ^ 2 =
      state.2.2.1 ^ 2 + state.2.2.2 ^ 2 := by
  rcases state with ⟨x, y, vx, vy⟩
  rw [stadiumBilliardStep_def]
  have hcs := Real.cos_sq_add_sin_sq (2 * φ)
  linear_combination (vx ^ 2 + vy ^ 2) * hcs

/-- Two-by-two velocity reflection Jacobian matrix for reflection angle $\phi$. -/
noncomputable def stadiumVelocityJacobian (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * φ), -Real.sin (2 * φ); Real.sin (2 * φ), Real.cos (2 * φ)]

/-- Definitional equation for `stadiumVelocityJacobian`. -/
theorem stadiumVelocityJacobian_def (φ : ℝ) :
    stadiumVelocityJacobian φ =
      !![Real.cos (2 * φ), -Real.sin (2 * φ); Real.sin (2 * φ), Real.cos (2 * φ)] := rfl

/-- Area preservation ($\det = 1$) of the 2D velocity reflection Jacobian
`stadiumVelocityJacobian`. -/
@[simp]
theorem det_stadiumVelocityJacobian (φ : ℝ) : (stadiumVelocityJacobian φ).det = 1 := by
  rw [stadiumVelocityJacobian_def, Matrix.det_fin_two_of]
  have hcs := Real.cos_sq_add_sin_sq (2 * φ)
  linear_combination hcs

/-- Full 4D phase-space Jacobian matrix of `stadiumBilliardStep τ φ`. -/
noncomputable def stadiumBilliardJacobian (τ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, τ, 0;
     0, 1, 0, τ;
     0, 0, Real.cos (2 * φ), -Real.sin (2 * φ);
     0, 0, Real.sin (2 * φ), Real.cos (2 * φ)]

/-- Definitional equation for `stadiumBilliardJacobian`. -/
theorem stadiumBilliardJacobian_def (τ φ : ℝ) :
    stadiumBilliardJacobian τ φ =
      !![1, 0, τ, 0;
         0, 1, 0, τ;
         0, 0, Real.cos (2 * φ), -Real.sin (2 * φ);
         0, 0, Real.sin (2 * φ), Real.cos (2 * φ)] := rfl

/-- Phase-space Liouville volume preservation ($\det = 1$) of the 4D stadium billiard Jacobian
`stadiumBilliardJacobian`. -/
@[simp]
theorem det_stadiumBilliardJacobian (τ φ : ℝ) : (stadiumBilliardJacobian τ φ).det = 1 := by
  rw [← Matrix.det_transpose, stadiumBilliardJacobian_def, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  rw [Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.succ_one_eq_two, Matrix.cons_val,
    one_mul, Fin.reduceSucc, mul_neg, sub_neg_eq_add, mul_zero, zero_mul, sub_zero, add_zero,
    neg_zero]
  have hcs := Real.cos_sq_add_sin_sq (2 * φ)
  linear_combination hcs

/-- Continuous linear map on $\mathbb{R}^4$ represented by a $4 \times 4$ real matrix. -/
def mat4ToCLM (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun p :=
    (M 0 0 * p.1 + M 0 1 * p.2.1 + M 0 2 * p.2.2.1 + M 0 3 * p.2.2.2,
     M 1 0 * p.1 + M 1 1 * p.2.1 + M 1 2 * p.2.2.1 + M 1 3 * p.2.2.2,
     M 2 0 * p.1 + M 2 1 * p.2.1 + M 2 2 * p.2.2.1 + M 2 3 * p.2.2.2,
     M 3 0 * p.1 + M 3 1 * p.2.1 + M 3 2 * p.2.2.1 + M 3 3 * p.2.2.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  cont := by fun_prop

/-- Exact Fréchet differentiability of `stadiumBilliardStep τ φ` with derivative
`mat4ToCLM (stadiumBilliardJacobian τ φ)`. -/
theorem hasFDerivAt_stadiumBilliardStep (τ φ : ℝ) (state : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (stadiumBilliardStep τ φ)
      (mat4ToCLM (stadiumBilliardJacobian τ φ)) state := by
  have heq : stadiumBilliardStep τ φ = mat4ToCLM (stadiumBilliardJacobian τ φ) := by
    ext p <;> simp [stadiumBilliardStep, mat4ToCLM, stadiumBilliardJacobian_def] <;> ring
  rw [heq]
  exact (mat4ToCLM (stadiumBilliardJacobian τ φ)).hasFDerivAt

end StadiumBilliard

/-! ### Section 3: Logistic Map Surfaces and Ergodic Arcsine Lyapunov Exponent -/

section LogisticSurfaceAndErgodicLyapunov

/-- One step of the logistic map $L_\mu(x) = \mu x (1 - x)$. -/
def logisticStep (μ x : ℝ) : ℝ := μ * x * (1 - x)

/-- Definitional equation for `logisticStep`. -/
theorem logisticStep_def (μ : ℝ) : logisticStep μ = fun x : ℝ ↦ μ * x * (1 - x) := rfl

/-- Pointwise evaluation of `logisticStep`. -/
@[simp, grind =]
theorem logisticStep_apply (μ x : ℝ) : logisticStep μ x = μ * x * (1 - x) := rfl

/-- Coincidence of `logisticStep` with `Dynamics.logisticMap`. -/
@[simp]
theorem logisticStep_eq_logisticMap (μ x : ℝ) :
    logisticStep μ x = Dynamics.logisticMap μ x := rfl

/-- **Unit-interval invariance** of `logisticStep`: when $\mu \in [0, 4]$ and $x \in [0, 1]$,
one has $\mu x (1 - x) \in [0, 1]$. -/
theorem logisticStep_mem_Icc {μ x : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 4)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : logisticStep μ x ∈ Set.Icc (0 : ℝ) 1 :=
  Dynamics.mapsTo_logisticMap_unitInterval hμ.1 hμ.2 hx

/-- $n$-th iterate $x_n = L_\mu^n(x_0)$ of the logistic map starting from $x_0$. -/
def logisticOrbit (μ x₀ : ℝ) (n : ℕ) : ℝ :=
  Nat.iterate (logisticStep μ) n x₀

/-- Definitional equation for `logisticOrbit`. -/
theorem logisticOrbit_def (μ x₀ : ℝ) (n : ℕ) :
    logisticOrbit μ x₀ n = Nat.iterate (logisticStep μ) n x₀ := rfl

/-- Initial state $x_0$ of `logisticOrbit`. -/
@[simp, grind =]
theorem logisticOrbit_zero (μ x₀ : ℝ) : logisticOrbit μ x₀ 0 = x₀ := rfl

/-- Recursive step $x_{n+1} = L_\mu(x_n)$ of `logisticOrbit`. -/
@[simp, grind =]
theorem logisticOrbit_succ (μ x₀ : ℝ) (n : ℕ) :
    logisticOrbit μ x₀ (n + 1) = logisticStep μ (logisticOrbit μ x₀ n) :=
  Function.iterate_succ_apply' (logisticStep μ) n x₀

/-- Transverse spatial coupling phase $\phi_n(y) = 2\pi \sum_{m=0}^n x_m \cos(2\pi m y / L_y)$
generated by a logistic map orbit. -/
noncomputable def logisticCouplingPhase (μ x₀ L_y : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  2 * Real.pi * ∑ m ∈ Finset.range (N + 1),
    logisticOrbit μ x₀ m * Real.cos (2 * Real.pi * m * y / L_y)

/-- Definitional equation for `logisticCouplingPhase`. -/
theorem logisticCouplingPhase_def (μ x₀ L_y : ℝ) (N : ℕ) (y : ℝ) :
    logisticCouplingPhase μ x₀ L_y N y =
      2 * Real.pi * ∑ m ∈ Finset.range (N + 1),
        logisticOrbit μ x₀ m * Real.cos (2 * Real.pi * m * y / L_y) := rfl

/-- Two-dimensional coupled logistic-map surface height function
$h_{\mathrm{logistic}}(x, y) = h_0 \sum_{n=0}^N \frac{1}{n + 1}
\sin(2\pi f_n x + \phi_n(y))$. -/
noncomputable def logisticSurfaceHeight (h₀ μ x₀ L_y : ℝ) (N : ℕ)
    (f : ℕ → ℝ) (x y : ℝ) : ℝ :=
  h₀ * ∑ n ∈ Finset.range (N + 1),
    (1 / ((n : ℝ) + 1)) * Real.sin (2 * Real.pi * f n * x + logisticCouplingPhase μ x₀ L_y n y)

/-- Definitional equation for `logisticSurfaceHeight`. -/
theorem logisticSurfaceHeight_def (h₀ μ x₀ L_y : ℝ) (N : ℕ)
    (f : ℕ → ℝ) (x y : ℝ) :
    logisticSurfaceHeight h₀ μ x₀ L_y N f x y =
      h₀ * ∑ n ∈ Finset.range (N + 1),
        (1 / ((n : ℝ) + 1)) *
          Real.sin (2 * Real.pi * f n * x + logisticCouplingPhase μ x₀ L_y n y) := rfl

/-- Continuity of `logisticSurfaceHeight` in $(x, y) \in \mathbb{R}^2$. -/
@[continuity, fun_prop]
theorem continuous_logisticSurfaceHeight (h₀ μ x₀ L_y : ℝ) (N : ℕ) (f : ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ logisticSurfaceHeight h₀ μ x₀ L_y N f p.1 p.2) := by
  simp only [logisticSurfaceHeight_def, logisticCouplingPhase_def]
  fun_prop

/-- Harmonic-series amplitude bound on `logisticSurfaceHeight`:
$|h_{\mathrm{logistic}}(x, y)| \le |h_0| \sum_{n=0}^N \frac{1}{n + 1}$. -/
theorem abs_logisticSurfaceHeight_le (h₀ μ x₀ L_y : ℝ) (N : ℕ)
    (f : ℕ → ℝ) (x y : ℝ) :
    |logisticSurfaceHeight h₀ μ x₀ L_y N f x y| ≤
      |h₀| * ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1)) := by
  rw [logisticSurfaceHeight_def, abs_mul]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Invariant-density Lyapunov integral
$\lambda_L^{(\mathrm{logistic})}(\mu, \rho) = \int_0^1 \ln|\mu(1 - 2x)| \, \rho(x)\, dx$. -/
noncomputable def logisticLyapunovIntegral (μ : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, Real.log |μ * (1 - 2 * x)| * ρ x

/-- Definitional equation for `logisticLyapunovIntegral`. -/
theorem logisticLyapunovIntegral_def (μ : ℝ) (ρ : ℝ → ℝ) :
    logisticLyapunovIntegral μ ρ =
      ∫ x in Set.Ioo (0 : ℝ) 1, Real.log |μ * (1 - 2 * x)| * ρ x := rfl

private lemma one_sub_two_mul_ulamVonNeumannMap (t : ℝ) :
    1 - 2 * Dynamics.ulamVonNeumannMap t = Real.cos (Real.pi * t) := by
  rw [Dynamics.ulamVonNeumannMap_apply, Real.sin_sq]
  have hcos := Real.cos_two_mul (Real.pi * t / 2)
  rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hcos
  linarith

private lemma log_abs_four_mul_one_sub_two_mul_ulam (t : ℝ) :
    Real.log |4 * (1 - 2 * Dynamics.ulamVonNeumannMap t)| =
      Real.log |4 * Real.cos (Real.pi * t)| := by
  rw [one_sub_two_mul_ulamVonNeumannMap]

private lemma ae_cos_pi_mul_ne_zero :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Real.cos (Real.pi * t) ≠ 0 := by
  have hsingle : volume ({(1 / 2 : ℝ)} : Set ℝ) = 0 := measure_singleton (1 / 2)
  have hsub : {t : ℝ | Real.cos (Real.pi * t) = 0} ∩ Set.Icc (0 : ℝ) 1 ⊆
      ({(1 / 2 : ℝ)} : Set ℝ) := by
    rintro t ⟨htcos, ht0, ht1⟩
    rw [Set.mem_singleton_iff]
    rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at htcos
    rcases htcos with ⟨k, hk⟩
    have hk_eq : t = (k : ℝ) + 1 / 2 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linear_combination hk
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk1 : k ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith
    have hk_zero : k = 0 := le_antisymm hk1 hk0
    subst hk_zero
    norm_num at hk_eq
    exact hk_eq
  rw [ae_iff, Measure.restrict_apply']
  · refine measure_mono_null ?_ hsingle
    intro t ht
    exact hsub ⟨by simpa using ht.1, ht.2⟩
  · exact measurableSet_Icc

private lemma aestronglyMeasurable_log_deriv_fullLogisticMap :
    AEStronglyMeasurable (fun x : ℝ ↦ Real.log |4 * (1 - 2 * x)|) Dynamics.arcsineMeasure :=
  (Real.measurable_log.comp
    (by fun_prop : Continuous fun x : ℝ ↦ |4 * (1 - 2 * x)|).measurable).aestronglyMeasurable

private lemma intervalIntegrable_log_cos_pi_mul :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.cos (Real.pi * t))) volume 0 1 := by
  have h0 : (0 : ℝ) / Real.pi = 0 := zero_div _
  have h1 : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
  simpa only [Function.comp_def, h0, h1] using
    (intervalIntegrable_log_cos (a := (0 : ℝ)) (b := Real.pi)).comp_mul_left (c := Real.pi)

/-- Integrability of $x \mapsto \ln|4(1 - 2x)|$ with respect to the invariant arcsine probability
measure `Dynamics.arcsineMeasure`. -/
theorem integrable_log_deriv_fullLogisticMap_arcsineMeasure :
    Integrable (fun x : ℝ ↦ Real.log |4 * (1 - 2 * x)|) Dynamics.arcsineMeasure := by
  rw [Dynamics.arcsineMeasure_def,
    integrable_map_measure aestronglyMeasurable_log_deriv_fullLogisticMap
      Dynamics.continuous_ulamVonNeumannMap.aemeasurable]
  have hint_cos : IntervalIntegrable (fun t : ℝ ↦ Real.log 4 + Real.log (Real.cos (Real.pi * t)))
      volume 0 1 :=
    intervalIntegrable_const.add intervalIntegrable_log_cos_pi_mul
  have hint_Icc : Integrable (fun t : ℝ ↦ Real.log 4 + Real.log (Real.cos (Real.pi * t)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_cos
  refine hint_Icc.congr ?_
  filter_upwards [ae_cos_pi_mul_ne_zero] with t ht
  dsimp only [Function.comp_def]
  rw [log_abs_four_mul_one_sub_two_mul_ulam, Real.log_abs, Real.log_mul (by norm_num) ht]

/-- Identification of the abstract arcsine integral $\int \ln|4(1 - 2x)| \, d\mu_{\mathrm{arc}}(x)$
with the explicit $(0, 1)$ Lebesgue density integral
$\int_0^1 \ln|4(1 - 2x)| \, (\pi \sqrt{x(1 - x)})^{-1} \, dx$. -/
theorem integral_log_deriv_fullLogisticMap_arcsineMeasure :
    ∫ x, Real.log |4 * (1 - 2 * x)| ∂Dynamics.arcsineMeasure =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        Real.log |4 * (1 - 2 * x)| * (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ := by
  let w : ℝ → ℝ := fun x ↦ (Real.pi * Real.sqrt (x * (1 - x)))⁻¹
  have hw_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (w x) := by fun_prop
  have hw_top : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ENNReal.ofReal (w x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [Dynamics.arcsineMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_top]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hw_nonneg : 0 ≤ w x := by dsimp [w]; positivity
  simp only [w, ENNReal.toReal_ofReal hw_nonneg, smul_eq_mul, mul_comm]

/-- Exact evaluation of the full logistic map Lyapunov integral under `Dynamics.arcsineMeasure`:
$\int \ln|4(1 - 2x)| \, d\mu_{\mathrm{arc}}(x) = \ln 2$. -/
theorem integral_log_deriv_fullLogisticMap_arcsineMeasure_eq_log_two :
    ∫ x, Real.log |4 * (1 - 2 * x)| ∂Dynamics.arcsineMeasure = Real.log 2 := by
  rw [Dynamics.arcsineMeasure_def,
    integral_map Dynamics.continuous_ulamVonNeumannMap.aemeasurable
      aestronglyMeasurable_log_deriv_fullLogisticMap]
  have hae : (fun t : ℝ ↦ Real.log |4 * (1 - 2 * Dynamics.ulamVonNeumannMap t)|) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t : ℝ ↦ Real.log 4 + Real.log (Real.cos (Real.pi * t)) := by
    filter_upwards [ae_cos_pi_mul_ne_zero] with t ht
    rw [log_abs_four_mul_one_sub_two_mul_ulam, Real.log_abs, Real.log_mul (by norm_num) ht]
  rw [integral_congr_ae hae,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log_cos_pi_mul,
    intervalIntegral.integral_const, sub_zero, one_smul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.log (Real.cos θ)) Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcos_int : ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.cos θ) = -Real.log 2 * Real.pi := by
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.cos θ)) volume 0 (Real.pi / 2) :=
      intervalIntegrable_log_cos
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.cos θ)) volume
        (Real.pi / 2) Real.pi := intervalIntegrable_log_cos
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.cos θ) =
        -Real.log 2 * Real.pi / 2 := by
      have heq : (fun θ : ℝ ↦ Real.log (Real.cos θ)) =
          fun θ : ℝ ↦ Real.log (Real.sin (Real.pi / 2 - θ)) := by
        ext θ
        rw [Real.sin_pi_div_two_sub]
      rw [heq]
      have hs := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Real.log (Real.sin u)) (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_self, sub_zero] at hs
      rw [hs, integral_log_sin_zero_pi_div_two]
    have hright : ∫ θ in (Real.pi / 2)..Real.pi, Real.log (Real.cos θ) =
        -Real.log 2 * Real.pi / 2 := by
      have heq : (fun θ : ℝ ↦ Real.log (Real.cos θ)) =
          fun θ : ℝ ↦ Real.log (Real.cos (Real.pi - θ)) := by
        ext θ
        rw [Real.cos_pi_sub, Real.log_neg_eq_log]
      rw [heq]
      have hs := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Real.log (Real.cos u)) Real.pi (a := Real.pi / 2) (b := Real.pi)
      rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hs
      rw [hs, hleft]
    rw [hleft, hright]
    ring
  rw [hsub, hcos_int, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Pointwise ergodic convergence of the logistic Lyapunov exponent**: for
`Dynamics.arcsineMeasure`-almost every $x_0 \in \mathbb{R}$, the finite-time Lyapunov average
$\frac{1}{N} \sum_{n=0}^{N-1} \ln|4(1 - 2 L_4^n(x_0))|$ converges as $N \to \infty$ to
$\int_0^1 \ln|4(1 - 2x)| \, (\pi \sqrt{x(1 - x)})^{-1} \, dx$. -/
theorem ae_tendsto_logistic_lyapunov_arcsineMeasure :
    ∀ᵐ x₀ ∂Dynamics.arcsineMeasure,
      Tendsto
        (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          Real.log |4 * (1 - 2 * Nat.iterate (logisticStep 4) n x₀)|)
        atTop
        (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1,
          Real.log |4 * (1 - 2 * x)| * (Real.pi * Real.sqrt (x * (1 - x)))⁻¹)) := by
  have hbirk := Dynamics.ergodic_fullLogisticMap_arcsineMeasure.ae_tendsto_birkhoffAverage_integral
    integrable_log_deriv_fullLogisticMap_arcsineMeasure
  rw [integral_log_deriv_fullLogisticMap_arcsineMeasure] at hbirk
  refine hbirk.mono fun x₀ hx₀ ↦ ?_
  have hfun : (fun N : ℕ ↦ birkhoffAverage ℝ Dynamics.fullLogisticMap
      (fun x : ℝ ↦ Real.log |4 * (1 - 2 * x)|) N x₀) =
      fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        Real.log |4 * (1 - 2 * Nat.iterate (logisticStep 4) n x₀)| := by
    ext N
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, one_div]
    rfl
  rwa [hfun] at hx₀

/-- Corollary identifying the almost-everywhere finite-time Lyapunov limit of `logisticStep 4` under
`Dynamics.arcsineMeasure` with `Real.log 2`. -/
theorem ae_tendsto_logistic_lyapunov_arcsineMeasure_eq_log_two :
    ∀ᵐ x₀ ∂Dynamics.arcsineMeasure,
      Tendsto
        (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          Real.log |4 * (1 - 2 * Nat.iterate (logisticStep 4) n x₀)|)
        atTop (𝓝 (Real.log 2)) := by
  have hval :
      (∫ x in Set.Ioo (0 : ℝ) 1,
        Real.log |4 * (1 - 2 * x)| * (Real.pi * Real.sqrt (x * (1 - x)))⁻¹) = Real.log 2 :=
    integral_log_deriv_fullLogisticMap_arcsineMeasure.symm.trans
      integral_log_deriv_fullLogisticMap_arcsineMeasure_eq_log_two
  simpa only [hval] using ae_tendsto_logistic_lyapunov_arcsineMeasure

/-- Evaluation of `logisticLyapunovIntegral 4` against the invariant arcsine density
$x \mapsto (\pi \sqrt{x(1 - x)})^{-1}$ as `Real.log 2`. -/
theorem logisticLyapunovIntegral_arcsine_eq :
    logisticLyapunovIntegral 4 (fun x : ℝ ↦ (Real.pi * Real.sqrt (x * (1 - x)))⁻¹) =
      Real.log 2 := by
  rw [logisticLyapunovIntegral_def]
  exact integral_log_deriv_fullLogisticMap_arcsineMeasure.symm.trans
    integral_log_deriv_fullLogisticMap_arcsineMeasure_eq_log_two

end LogisticSurfaceAndErgodicLyapunov

/-! ### Section 4: Two-Dimensional Hénon Map and Coupled Logistic Maps -/

section HenonAndCoupledLogistic

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R}$ represented by a $2 \times 2$ real
matrix. -/
def mat2ToCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ where
  toFun p := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  cont := by fun_prop

/-- Pointwise evaluation of `mat2ToCLM`. -/
@[simp, grind =]
theorem mat2ToCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    mat2ToCLM M p = (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) := rfl

/-- One step of the two-dimensional Hénon map
$(x_{n+1}, y_{n+1}) = (1 - a x_n^2 + y_n, b x_n)$. -/
def henonStep (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * p.1 ^ 2 + p.2, b * p.1)

/-- Definitional equation for `henonStep`. -/
theorem henonStep_def (a b : ℝ) :
    henonStep a b = fun p : ℝ × ℝ ↦ (1 - a * p.1 ^ 2 + p.2, b * p.1) := rfl

/-- Pointwise evaluation of `henonStep`. -/
@[simp, grind =]
theorem henonStep_apply (a b x y : ℝ) :
    henonStep a b (x, y) = (1 - a * x ^ 2 + y, b * x) := rfl

/-- Jacobian matrix $\begin{pmatrix} -2 a x & 1 \\ b & 0 \end{pmatrix}$ of `henonStep a b` at
horizontal coordinate $x$. -/
def henonJacobian (a b x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * a * x, 1; b, 0]

/-- Definitional equation for `henonJacobian`. -/
theorem henonJacobian_def (a b x : ℝ) :
    henonJacobian a b x = !![-2 * a * x, 1; b, 0] := rfl

/-- Exact Fréchet differentiability of `henonStep a b` at every $p \in \mathbb{R}^2$, with
derivative represented by `henonJacobian a b p.1`. -/
theorem hasFDerivAt_henonStep (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (henonStep a b) (mat2ToCLM (henonJacobian a b p.1)) p := by
  have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).const_mul a).const_sub
    1 |>.add (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul b
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ Prod.ext ?_ ?_)
  · simp [henonJacobian_def]
    ring
  · simp [henonJacobian_def]

/-- Jacobian determinant of the Hénon map: $\det J_n = -b$. -/
@[simp]
theorem det_henonJacobian (a b x : ℝ) : (henonJacobian a b x).det = -b := by
  rw [henonJacobian_def, Matrix.det_fin_two_of]
  ring

/-- Jacobian trace of the Hénon map: $\mathrm{tr}(J_n) = -2 a x$. -/
@[simp]
theorem trace_henonJacobian (a b x : ℝ) : (henonJacobian a b x).trace = -2 * a * x := by
  rw [henonJacobian_def, Matrix.trace_fin_two_of, add_zero]

/-- One step of the symmetric coupled logistic map system:
$(x_{n+1}, y_{n+1}) = (\mu_1 x_n(1 - x_n) + \epsilon(y_n - x_n),
\mu_2 y_n(1 - y_n) + \epsilon(x_n - y_n))$. -/
def coupledLogisticStep (μ₁ μ₂ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ₁ * p.1 * (1 - p.1) + ε * (p.2 - p.1),
   μ₂ * p.2 * (1 - p.2) + ε * (p.1 - p.2))

/-- Definitional equation for `coupledLogisticStep`. -/
theorem coupledLogisticStep_def (μ₁ μ₂ ε : ℝ) :
    coupledLogisticStep μ₁ μ₂ ε = fun p : ℝ × ℝ ↦
      (μ₁ * p.1 * (1 - p.1) + ε * (p.2 - p.1),
       μ₂ * p.2 * (1 - p.2) + ε * (p.1 - p.2)) := rfl

/-- Pointwise evaluation of `coupledLogisticStep`. -/
@[simp, grind =]
theorem coupledLogisticStep_apply (μ₁ μ₂ ε x y : ℝ) :
    coupledLogisticStep μ₁ μ₂ ε (x, y) =
      (μ₁ * x * (1 - x) + ε * (y - x),
       μ₂ * y * (1 - y) + ε * (x - y)) := rfl

/-- Jacobian matrix $\begin{pmatrix} \mu_1(1 - 2x) - \epsilon & \epsilon \\
\epsilon & \mu_2(1 - 2y) - \epsilon \end{pmatrix}$ of `coupledLogisticStep`. -/
def coupledLogisticJacobian (μ₁ μ₂ ε x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![μ₁ * (1 - 2 * x) - ε, ε; ε, μ₂ * (1 - 2 * y) - ε]

/-- Definitional equation for `coupledLogisticJacobian`. -/
theorem coupledLogisticJacobian_def (μ₁ μ₂ ε x y : ℝ) :
    coupledLogisticJacobian μ₁ μ₂ ε x y =
      !![μ₁ * (1 - 2 * x) - ε, ε; ε, μ₂ * (1 - 2 * y) - ε] := rfl

/-- Exact Fréchet differentiability of `coupledLogisticStep μ₁ μ₂ ε` at every
$p \in \mathbb{R}^2$, with derivative represented by `coupledLogisticJacobian μ₁ μ₂ ε p.1 p.2`. -/
theorem hasFDerivAt_coupledLogisticStep (μ₁ μ₂ ε : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (coupledLogisticStep μ₁ μ₂ ε)
      (mat2ToCLM (coupledLogisticJacobian μ₁ μ₂ ε p.1 p.2)) p := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul μ₁).mul
    ((hasFDerivAt_const (1 : ℝ) p).sub hasFDerivAt_fst)
    |>.add (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub hasFDerivAt_fst).const_mul ε)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul μ₂).mul
    ((hasFDerivAt_const (1 : ℝ) p).sub hasFDerivAt_snd)
    |>.add (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub hasFDerivAt_snd).const_mul ε)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ Prod.ext ?_ ?_)
  · simp [coupledLogisticJacobian_def]
    ring
  · simp [coupledLogisticJacobian_def]
    ring

/-- Jacobian determinant of `coupledLogisticStep`:
$\det J_n = (\mu_1(1 - 2x) - \epsilon)(\mu_2(1 - 2y) - \epsilon) - \epsilon^2$. -/
theorem det_coupledLogisticJacobian (μ₁ μ₂ ε x y : ℝ) :
    (coupledLogisticJacobian μ₁ μ₂ ε x y).det =
      (μ₁ * (1 - 2 * x) - ε) * (μ₂ * (1 - 2 * y) - ε) - ε ^ 2 := by
  rw [coupledLogisticJacobian_def, Matrix.det_fin_two_of]
  ring

/-- Jacobian trace of `coupledLogisticStep`:
$\mathrm{tr}(J_n) = \mu_1(1 - 2x) + \mu_2(1 - 2y) - 2\epsilon$. -/
theorem trace_coupledLogisticJacobian (μ₁ μ₂ ε x y : ℝ) :
    (coupledLogisticJacobian μ₁ μ₂ ε x y).trace =
      μ₁ * (1 - 2 * x) + μ₂ * (1 - 2 * y) - 2 * ε := by
  rw [coupledLogisticJacobian_def, Matrix.trace_fin_two_of]
  ring

/-- **Synchronization manifold invariance**: when $\mu_1 = \mu_2 = \mu$, the diagonal
$\{(x, x) \mid x \in \mathbb{R}\}$ is forward-invariant under `coupledLogisticStep μ μ ε` and
reduces on both coordinates to `logisticStep μ x`. -/
theorem coupledLogisticStep_diag (μ ε x : ℝ) :
    (coupledLogisticStep μ μ ε (x, x)).1 = logisticStep μ x ∧
      (coupledLogisticStep μ μ ε (x, x)).2 = logisticStep μ x := by
  rw [coupledLogisticStep_apply, logisticStep_apply]
  refine ⟨by ring, by ring⟩

/-- Longitudinal and transverse eigenvectors on the synchronization diagonal: at $x = y$ with
$\mu_1 = \mu_2 = \mu$, $[1, 1]^{\mathsf{T}}$ has eigenvalue $\mu(1 - 2x)$ and
$[1, -1]^{\mathsf{T}}$ has transverse eigenvalue $\mu(1 - 2x) - 2\epsilon$. -/
theorem coupledLogisticJacobian_diag_eigenvectors (μ ε x : ℝ) :
    coupledLogisticJacobian μ μ ε x x *ᵥ ![1, 1] = (μ * (1 - 2 * x)) • ![1, 1] ∧
      coupledLogisticJacobian μ μ ε x x *ᵥ ![1, -1] =
        (μ * (1 - 2 * x) - 2 * ε) • ![1, -1] := by
  rw [coupledLogisticJacobian_def, mulVec_fin_two, mulVec_fin_two, smul_fin_two, smul_fin_two,
    fin_two_eq_iff, fin_two_eq_iff]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end HenonAndCoupledLogistic

end Papers.arxiv_2506_16847
