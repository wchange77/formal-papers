module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan M. Lawrie, "Which Waveguide Network
   Realizes a Prescribed Transmission Profile? An Exact Forward Construction", arXiv:2606.23645
   (v1), https://arxiv.org/abs/2606.23645v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2606_23645.InterfaceScattering

/-!
# Metric Graph Geometry, Magnetic Schrödinger Wavefunctions, and Vertex Scattering

Formalizes the first half of Section III (*Modelling the Filter via Quantum Graph Theory*,
equations (10)–(20)) of Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed
Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`), built on the
canonical `MetricGraph` carrier from `PaperLib.Analysis.MetricGraph.Defs`.

## Main declarations

- `layerMetricGraph1D`: the infinite periodic 1D filter layer metric graph
  `MetricGraph ℤ ℤ (ℤ × Bool)` with vertices $m \in \mathbb{Z}$, internal bonds connecting $m$ to
  $m + p$ of length $\ell_p > 0$, and left/right semi-infinite leads at each vertex.
- `layerStarEquiv`, `layerMetricGraph1D_vertexDegree`, `layerMetricGraph1D_enatVertexDegree`:
  bijection between the canonical incident half-edge star `(layerMetricGraph1D p ℓ_p hℓ_p)` at
  vertex $m$ and `Fin 4` (`0 = l`, `1 = r`, `2 = d`, `3 = u`), establishing valency $4$.
- `magneticDeriv1D`, `magneticSchrodingerResidual1D`: 1D gauge-covariant derivative
  $D_A = -i\partial_z + A$ and magnetic Schrödinger residual $(-i\partial_z + A)^2\psi - k_e^2\psi$.
- `blochEdgeWavefunction`, `blochEdgeWavefunction_solves_magneticSchrodinger`: Bloch plane-wave
  edge solution and proof that it satisfies the 1D magnetic Schrödinger equation.
- `gaugeTransformIntegral1D`, `gaugeTransform1D`, `gaugeTransformIntegral1D_const`,
  `gaugeTransform1D_blochEdgeWavefunction`: integral gauge transformation
  $\Phi_{m,e}(z) = e^{i \int_0^z A_{m,e}(s)\,ds}\psi_{m,e}(z)$.
- `kirchhoffContinuity`, `kirchhoffGradientSum`, `gaugeTransformed_kirchhoff_at_zero_iff`:
  equivalence between the differential Kirchhoff–Neumann conditions $\Phi_{m,i}(0) = \Phi_{m,j}(0)$
  and $\sum_{i=0}^3 \Phi_{m,i}'(0) = 0$ at $z = 0$ and the algebraic star relations.
- `vertexScatteringMatrix`, `vertexScatteringLL`, `vertexScatteringLB`, `vertexScatteringBL`,
  `vertexScatteringBB`, `vertexScatteringMatrix_iff_kirchhoff`: the $4 \times 4$ vertex scattering
  matrix $S_v$, its $2 \times 2$ lead/bond blocks, equivalence with Kirchhoff–Neumann boundary
  conditions, and flux-weighted reciprocity and unitarity.

## Source correspondence

- Compiled LaTeX `main.tex`, Section III (`sec: Modelling the
  Filter via Quantum Graph Theory`, lines 693–798), equations (10)–(20) (`eq:schrodinger`,
  `eq:schrodingersolution`, `eq: Transform`, `eq:gaugetransformedcontinuity`,
  `eq:gaugetransformedkirchoff`), and Figure 2(b) (`Decomposed_Layer_Diagram.pdf`).

## Formalization Notes

None for equations (10)–(20).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex Matrix MeasureTheory

section LayerMetricGraph

/-- Periodic 1D single-layer metric graph $\Gamma_p$ (`MetricGraph ℤ ℤ (ℤ × Bool)`): vertices
$m \in \mathbb{Z}$ are coupled by bounded edges (bonds $\mathcal{B}$) from $m$ to $m + p$ of
metric length $\ell_p > 0$, and each vertex carries left (`false`) and right (`true`) unbounded
rays (leads $\mathcal{L}$). -/
def layerMetricGraph1D (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) :
    MetricGraph ℤ ℤ (ℤ × Bool) :=
  MetricGraph.ofEdgeLen (fun m ↦ m) (fun m ↦ m + (p : ℤ)) (fun _ ↦ ℓ_p) (fun _ ↦ hℓ_p) Prod.fst

lemma layerMetricGraph1D_def (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) :
    layerMetricGraph1D p ℓ_p hℓ_p =
      MetricGraph.ofEdgeLen (fun m ↦ m) (fun m ↦ m + (p : ℤ))
        (fun _ ↦ ℓ_p) (fun _ ↦ hℓ_p) Prod.fst := by rfl

@[simp]
lemma layerMetricGraph1D_src (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).src m = m := by
  rw [layerMetricGraph1D_def]; rfl

@[simp]
lemma layerMetricGraph1D_tgt (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).tgt m = m + (p : ℤ) := by
  rw [layerMetricGraph1D_def]; rfl

@[simp]
lemma layerMetricGraph1D_edgeLen (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).edgeLen m = ℓ_p := by
  rw [layerMetricGraph1D_def]; simp

@[simp]
lemma layerMetricGraph1D_rayOrigin (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (r : ℤ × Bool) :
    (layerMetricGraph1D p ℓ_p hℓ_p).rayOrigin r = r.1 := by
  rw [layerMetricGraph1D_def]; rfl

/-- Canonical bijection identifying the incident half-edge star $\mathcal{S}_m =
\{l_m, r_m, d_m, u_m\}$ of `layerMetricGraph1D p ℓ_p hℓ_p` at vertex $m \in \mathbb{Z}$ with
`Fin 4` (`0 = l_m`, `1 = r_m`, `2 = d_m`, `3 = u_m`). -/
def layerStarEquiv (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).IncidHalfEdge m ≃ Fin 4 where
  toFun
    | .ray (_, false) _ => 0
    | .ray (_, true) _ => 1
    | .inEdge _ _ => 2
    | .outEdge _ _ => 3
  invFun
    | 0 => .ray (m, false) (layerMetricGraph1D_rayOrigin p ℓ_p hℓ_p (m, false))
    | 1 => .ray (m, true) (layerMetricGraph1D_rayOrigin p ℓ_p hℓ_p (m, true))
    | 2 => .inEdge (m - (p : ℤ)) (by simp)
    | 3 => .outEdge m (layerMetricGraph1D_src p ℓ_p hℓ_p m)
  left_inv h := by
    rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨⟨r_m, b⟩, hr⟩
    · simp only [layerMetricGraph1D_src] at he
      subst he; rfl
    · simp only [layerMetricGraph1D_tgt] at he
      have he' : e = m - (p : ℤ) := eq_sub_of_add_eq he
      subst he'; rfl
    · simp only [layerMetricGraph1D_rayOrigin] at hr
      subst hr
      cases b <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Every vertex $m \in \mathbb{Z}$ in a single 1D filter layer has degree $4$ (two external
leads $l_m, r_m$ and two internal bond half-edges $d_m, u_m$). -/
theorem layerMetricGraph1D_vertexDegree (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).vertexDegree m = 4 := by
  rw [MetricGraph.vertexDegree_def, Nat.card_congr (layerStarEquiv p ℓ_p hℓ_p m), Nat.card_fin]

/-- Extended vertex degree `(layerMetricGraph1D p ℓ_p hℓ_p).enatVertexDegree m = 4`. -/
theorem layerMetricGraph1D_enatVertexDegree (p : ℕ) (ℓ_p : ℝ) (hℓ_p : 0 < ℓ_p) (m : ℤ) :
    (layerMetricGraph1D p ℓ_p hℓ_p).enatVertexDegree m = 4 := by
  have : Finite ((layerMetricGraph1D p ℓ_p hℓ_p).IncidHalfEdge m) :=
    Finite.of_equiv _ (layerStarEquiv p ℓ_p hℓ_p m).symm
  rw [MetricGraph.enatVertexDegree_eq_coe_vertexDegree, layerMetricGraph1D_vertexDegree]
  rfl

end LayerMetricGraph

section MagneticSchrodinger

/-- First-order 1D magnetic covariant derivative operator $D_A\psi(z) = -i\psi'(z) + A\psi(z)$. -/
noncomputable def magneticDeriv1D (A : ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -I * deriv ψ z + A * ψ z

lemma magneticDeriv1D_def (A : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    magneticDeriv1D A ψ z = -I * deriv ψ z + A * ψ z := by rfl

/-- Residual $(-i\partial_z + A)^2\psi(z) - k_e^2\psi(z)$ of the 1D magnetic Schrödinger
equation. -/
noncomputable def magneticSchrodingerResidual1D (A k_e : ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  magneticDeriv1D A (magneticDeriv1D A ψ) z - k_e ^ 2 * ψ z

lemma magneticSchrodingerResidual1D_def (A k_e : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    magneticSchrodingerResidual1D A k_e ψ z =
      magneticDeriv1D A (magneticDeriv1D A ψ) z - k_e ^ 2 * ψ z := by rfl

/-- Bloch plane-wave solution on edge $e$ at vertex $m \in \mathbb{Z}$:
$\psi_{m,e}(z) = e^{i(k_y m \ell - A z)}(a^{\mathrm{out}} e^{i k_e z} +
a^{\mathrm{in}} e^{-i k_e z})$. -/
noncomputable def blochEdgeWavefunction (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ) (z : ℝ) : ℂ :=
  exp (I * (k_y * m * ℓ - A * z)) * (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z))

lemma blochEdgeWavefunction_def (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ) (z : ℝ) :
    blochEdgeWavefunction k_y ℓ A k_e aOut aIn m z =
      exp (I * (k_y * m * ℓ - A * z)) *
        (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z)) := by rfl

private lemma hasDerivAt_blochEdgeWavefunction (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ) (z : ℝ) :
    HasDerivAt (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m)
      ((-I * A) * blochEdgeWavefunction k_y ℓ A k_e aOut aIn m z +
        exp (I * (k_y * m * ℓ - A * z)) *
          (aOut * (I * k_e) * exp (I * k_e * z) + aIn * (-I * k_e) * exp (-I * k_e * z))) z := by
  have hz : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ exp (I * (k_y * m * ℓ - A * s)))
      ((-I * A) * exp (I * (k_y * m * ℓ - A * z))) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ I * (k_y * m * ℓ - A * (s : ℂ))) (-I * A) z := by
      simpa [sub_eq_add_neg, mul_add] using
        ((hz.const_mul A).neg.const_add (k_y * m * ℓ)).const_mul I
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.hasDerivAt_exp _).comp z hlin
  have h2a : HasDerivAt (fun s : ℝ ↦ aOut * exp (I * k_e * s))
      (aOut * (I * k_e) * exp (I * k_e * z)) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ I * k_e * (s : ℂ)) (I * k_e) z := by
      simpa using hz.const_mul (I * k_e)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp _).comp z hlin).const_mul aOut
  have h2b : HasDerivAt (fun s : ℝ ↦ aIn * exp (-I * k_e * s))
      (aIn * (-I * k_e) * exp (-I * k_e * z)) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -I * k_e * (s : ℂ)) (-I * k_e) z := by
      simpa using hz.const_mul (-I * k_e)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp _).comp z hlin).const_mul aIn
  have hprod := h1.mul (h2a.fun_add h2b)
  convert hprod using 1
  · ext s; simp [Pi.mul_apply, blochEdgeWavefunction]
  · simp only [blochEdgeWavefunction]; ring

/-- Applying the covariant derivative $D_A = -i\partial_z + A$ to `blochEdgeWavefunction`
scales the outgoing and incoming amplitudes by $k_e$ and $-k_e$, respectively. -/
theorem magneticDeriv1D_blochEdgeWavefunction (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ) (z : ℝ) :
    magneticDeriv1D A (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m) z =
      blochEdgeWavefunction k_y ℓ A k_e (k_e * aOut) (-k_e * aIn) m z := by
  unfold magneticDeriv1D
  rw [(hasDerivAt_blochEdgeWavefunction k_y ℓ A k_e aOut aIn m z).deriv]
  unfold blochEdgeWavefunction
  have hI : I ^ 2 = -1 := I_sq
  calc
    -I * ((-I * A) * (exp (I * (k_y * m * ℓ - A * z)) *
        (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z))) +
        exp (I * (k_y * m * ℓ - A * z)) *
          (aOut * (I * k_e) * exp (I * k_e * z) + aIn * (-I * k_e) * exp (-I * k_e * z))) +
        A * (exp (I * (k_y * m * ℓ - A * z)) *
          (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z)))
      = exp (I * (k_y * m * ℓ - A * z)) *
          (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z)) * A * (I ^ 2 + 1) -
          I ^ 2 * exp (I * (k_y * m * ℓ - A * z)) *
            (k_e * aOut * exp (I * k_e * z) + -k_e * aIn * exp (-I * k_e * z)) := by ring
    _ = exp (I * (k_y * m * ℓ - A * z)) *
          (k_e * aOut * exp (I * k_e * z) + -k_e * aIn * exp (-I * k_e * z)) := by
      rw [hI]; ring

/-- The Bloch edge wavefunction solves the 1D magnetic Schrödinger equation
$(-i\partial_z + A)^2\psi(z) - k_e^2\psi(z) = 0$. -/
theorem blochEdgeWavefunction_solves_magneticSchrodinger (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ)
    (z : ℝ) :
    magneticSchrodingerResidual1D A k_e (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m) z = 0 := by
  unfold magneticSchrodingerResidual1D
  have h1 : magneticDeriv1D A (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m) =
      blochEdgeWavefunction k_y ℓ A k_e (k_e * aOut) (-k_e * aIn) m := by
    funext s
    exact magneticDeriv1D_blochEdgeWavefunction k_y ℓ A k_e aOut aIn m s
  rw [h1, magneticDeriv1D_blochEdgeWavefunction]
  unfold blochEdgeWavefunction
  ring

end MagneticSchrodinger

section KirchhoffVertex

/-- Integral gauge transformation $\Phi_{m,e}(z) = e^{i \int_0^z A(s)\,ds}\psi(z)$ along an
edge. -/
noncomputable def gaugeTransformIntegral1D (A : ℝ → ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  exp (I * ∫ s in (0 : ℝ)..z, A s) * ψ z

lemma gaugeTransformIntegral1D_def (A : ℝ → ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    gaugeTransformIntegral1D A ψ z = exp (I * ∫ s in (0 : ℝ)..z, A s) * ψ z := by rfl

/-- Gauge transformation $\Phi_{m,e}(z) = e^{i A z}\psi_{m,e}(z)$ for a constant magnetic
potential $A$ along an edge. -/
noncomputable def gaugeTransform1D (A : ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  exp (I * A * z) * ψ z

lemma gaugeTransform1D_def (A : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    gaugeTransform1D A ψ z = exp (I * A * z) * ψ z := by rfl

/-- For a constant edge potential $A$, `gaugeTransformIntegral1D (fun _ ↦ A)` reduces to
`gaugeTransform1D A`. -/
@[simp]
theorem gaugeTransformIntegral1D_const (A : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    gaugeTransformIntegral1D (fun _ ↦ A) ψ z = gaugeTransform1D A ψ z := by
  rw [gaugeTransformIntegral1D_def, gaugeTransform1D_def, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul]
  congr 2
  ring

/-- Under `gaugeTransform1D A`, the Bloch edge wavefunction reduces to the zero-potential
plane-wave superposition $e^{i k_y m \ell}(a^{\mathrm{out}} e^{i k_e z} +
a^{\mathrm{in}} e^{-i k_e z})$. -/
theorem gaugeTransform1D_blochEdgeWavefunction (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ) (z : ℝ) :
    gaugeTransform1D A (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m) z =
      exp (I * (k_y * m * ℓ)) * (aOut * exp (I * k_e * z) + aIn * exp (-I * k_e * z)) := by
  unfold gaugeTransform1D blochEdgeWavefunction
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Derivative of the gauge-transformed Bloch edge wavefunction $\Phi_{m,e}(z)$ with respect to
the edge coordinate $z$. -/
theorem deriv_gaugeTransform1D_blochEdgeWavefunction (k_y ℓ A k_e aOut aIn : ℂ) (m : ℤ)
    (z : ℝ) :
    deriv (gaugeTransform1D A (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m)) z =
      exp (I * (k_y * m * ℓ)) *
        (aOut * (I * k_e) * exp (I * k_e * z) + aIn * (-I * k_e) * exp (-I * k_e * z)) := by
  have hfun : gaugeTransform1D A (blochEdgeWavefunction k_y ℓ A k_e aOut aIn m) =
      fun s : ℝ ↦ exp (I * (k_y * m * ℓ)) *
        (aOut * exp (I * k_e * s) + aIn * exp (-I * k_e * s)) := by
    funext s; exact gaugeTransform1D_blochEdgeWavefunction k_y ℓ A k_e aOut aIn m s
  rw [hfun]
  have hz : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ aOut * exp (I * k_e * s))
      (aOut * (I * k_e) * exp (I * k_e * z)) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ I * k_e * (s : ℂ)) (I * k_e) z := by
      simpa using hz.const_mul (I * k_e)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp _).comp z hlin).const_mul aOut
  have h2 : HasDerivAt (fun s : ℝ ↦ aIn * exp (-I * k_e * s))
      (aIn * (-I * k_e) * exp (-I * k_e * z)) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -I * k_e * (s : ℂ)) (-I * k_e) z := by
      simpa using hz.const_mul (-I * k_e)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp _).comp z hlin).const_mul aIn
  exact ((h1.fun_add h2).const_mul (exp (I * (k_y * m * ℓ)))).deriv

/-- Kirchhoff–Neumann wave-function continuity at vertex $z = 0$ across the 4-edge star
$\{l, r, d, u\}$ indexed by `Fin 4` (`0 = l`, `1 = r`, `2 = d`, `3 = u`). -/
def kirchhoffContinuity (aOut aIn : Fin 4 → ℂ) : Prop :=
  aOut 0 + aIn 0 = aOut 1 + aIn 1 ∧
    aOut 1 + aIn 1 = aOut 2 + aIn 2 ∧
    aOut 2 + aIn 2 = aOut 3 + aIn 3

lemma kirchhoffContinuity_iff (aOut aIn : Fin 4 → ℂ) :
    kirchhoffContinuity aOut aIn ↔
      aOut 0 + aIn 0 = aOut 1 + aIn 1 ∧
        aOut 1 + aIn 1 = aOut 2 + aIn 2 ∧
        aOut 2 + aIn 2 = aOut 3 + aIn 3 := by rfl

/-- Kirchhoff–Neumann zero-gradient-sum condition at vertex $z = 0$ with lead wavenumber
$k_l = k_r = k$ and bond wavenumber $k_d = k_u = k_p$. -/
def kirchhoffGradientSum (k k_p : ℂ) (aOut aIn : Fin 4 → ℂ) : Prop :=
  k * (aOut 0 - aIn 0 + aOut 1 - aIn 1) + k_p * (aOut 2 - aIn 2 + aOut 3 - aIn 3) = 0

lemma kirchhoffGradientSum_iff (k k_p : ℂ) (aOut aIn : Fin 4 → ℂ) :
    kirchhoffGradientSum k k_p aOut aIn ↔
      k * (aOut 0 - aIn 0 + aOut 1 - aIn 1) +
        k_p * (aOut 2 - aIn 2 + aOut 3 - aIn 3) = 0 := by rfl

/-- Equivalence between the differential Kirchhoff–Neumann vertex conditions
$\Phi_{m,i}(0) = \Phi_{m,j}(0)$ and $\sum_{i=0}^3 \partial_z\Phi_{m,i}(0) = 0$ on the
gauge-transformed Bloch edge wavefunctions (with wavenumbers $k_0 = k_1 = k$ on leads and
$k_2 = k_3 = k_p$ on bonds) and the algebraic conditions `kirchhoffContinuity` and
`kirchhoffGradientSum`. -/
theorem gaugeTransformed_kirchhoff_at_zero_iff (k_y ℓ k k_p : ℂ) (A aOut aIn : Fin 4 → ℂ)
    (m : ℤ) :
    let kEdge : Fin 4 → ℂ := ![k, k, k_p, k_p]
    let Φ : Fin 4 → ℝ → ℂ := fun i ↦
      gaugeTransform1D (A i) (blochEdgeWavefunction k_y ℓ (A i) (kEdge i) (aOut i) (aIn i) m)
    ((∀ i j : Fin 4, Φ i 0 = Φ j 0) ∧ (∑ i : Fin 4, deriv (Φ i) 0) = 0) ↔
      kirchhoffContinuity aOut aIn ∧ kirchhoffGradientSum k k_p aOut aIn := by
  intro kEdge Φ
  set B : ℂ := exp (I * (k_y * m * ℓ))
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hBI : B * I ≠ 0 := mul_ne_zero hB I_ne_zero
  have hval : ∀ i : Fin 4, Φ i 0 = B * (aOut i + aIn i) := fun i ↦ by
    dsimp [Φ, B]
    rw [gaugeTransform1D_blochEdgeWavefunction]
    simp
  have hder : ∀ i : Fin 4, deriv (Φ i) 0 = B * I * (kEdge i * (aOut i - aIn i)) := fun i ↦ by
    dsimp [Φ, B]
    rw [deriv_gaugeTransform1D_blochEdgeWavefunction]
    simp only [Complex.ofReal_zero, mul_zero, exp_zero, mul_one]
    ring
  refine and_congr ?_ ?_
  · rw [kirchhoffContinuity_iff]
    constructor
    · intro hall
      exact ⟨mul_left_cancel₀ hB (by rw [← hval 0, ← hval 1]; exact hall 0 1),
        mul_left_cancel₀ hB (by rw [← hval 1, ← hval 2]; exact hall 1 2),
        mul_left_cancel₀ hB (by rw [← hval 2, ← hval 3]; exact hall 2 3)⟩
    · rintro ⟨h01, h12, h23⟩ i j
      have hall0 : ∀ idx : Fin 4, aOut idx + aIn idx = aOut 0 + aIn 0 := fun idx ↦ by
        fin_cases idx
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact ((h01.trans h12).trans h23).symm
      rw [hval i, hval j, hall0 i, hall0 j]
  · rw [kirchhoffGradientSum_iff, Fin.sum_univ_four, hder 0, hder 1, hder 2, hder 3]
    dsimp [kEdge]
    have hfac : B * I * (k * (aOut 0 - aIn 0)) + B * I * (k * (aOut 1 - aIn 1)) +
        B * I * (k_p * (aOut 2 - aIn 2)) + B * I * (k_p * (aOut 3 - aIn 3)) =
        (B * I) * (k * (aOut 0 - aIn 0 + aOut 1 - aIn 1) +
          k_p * (aOut 2 - aIn 2 + aOut 3 - aIn 3)) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hBI]

/-- The $4 \times 4$ vertex scattering matrix $S_v$ on $\{l, r, d, u\}$. -/
noncomputable def vertexScatteringMatrix (k k_p : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 4) ↦
    match i, j with
    | 0, 0 => -k_p
    | 0, 1 => k
    | 0, 2 => k_p
    | 0, 3 => k_p
    | 1, 0 => k
    | 1, 1 => -k_p
    | 1, 2 => k_p
    | 1, 3 => k_p
    | 2, 0 => k
    | 2, 1 => k
    | 2, 2 => -k
    | 2, 3 => k_p
    | 3, 0 => k
    | 3, 1 => k
    | 3, 2 => k_p
    | 3, 3 => -k

lemma vertexScatteringMatrix_def (k k_p : ℂ) :
    vertexScatteringMatrix k k_p =
      (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 4) ↦
        match i, j with
        | 0, 0 => -k_p | 0, 1 => k | 0, 2 => k_p | 0, 3 => k_p
        | 1, 0 => k | 1, 1 => -k_p | 1, 2 => k_p | 1, 3 => k_p
        | 2, 0 => k | 2, 1 => k | 2, 2 => -k | 2, 3 => k_p
        | 3, 0 => k | 3, 1 => k | 3, 2 => k_p | 3, 3 => -k := by rfl

/-- Lead-to-lead $2 \times 2$ block $S_{\mathcal{LL}}$ of $S_v$. -/
noncomputable def vertexScatteringLL (k k_p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 2) ↦ if i = j then -k_p else k

lemma vertexScatteringLL_def (k k_p : ℂ) :
    vertexScatteringLL k k_p =
      (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 2) ↦ if i = j then -k_p else k := by rfl

/-- Bond-to-lead $2 \times 2$ block $S_{\mathcal{LB}}$ of $S_v$. -/
noncomputable def vertexScatteringLB (k k_p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (k + k_p)⁻¹ • Matrix.of fun (_ _ : Fin 2) ↦ k_p

lemma vertexScatteringLB_def (k k_p : ℂ) :
    vertexScatteringLB k k_p = (k + k_p)⁻¹ • Matrix.of fun (_ _ : Fin 2) ↦ k_p := by rfl

/-- Lead-to-bond $2 \times 2$ block $S_{\mathcal{BL}}$ of $S_v$. -/
noncomputable def vertexScatteringBL (k k_p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (k + k_p)⁻¹ • Matrix.of fun (_ _ : Fin 2) ↦ k

lemma vertexScatteringBL_def (k k_p : ℂ) :
    vertexScatteringBL k k_p = (k + k_p)⁻¹ • Matrix.of fun (_ _ : Fin 2) ↦ k := by rfl

/-- Bond-to-bond $2 \times 2$ block $S_{\mathcal{BB}}$ of $S_v$. -/
noncomputable def vertexScatteringBB (k k_p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 2) ↦ if i = j then -k else k_p

lemma vertexScatteringBB_def (k k_p : ℂ) :
    vertexScatteringBB k k_p =
      (k + k_p)⁻¹ • Matrix.of fun (i j : Fin 2) ↦ if i = j then -k else k_p := by rfl

/-- Entrywise agreement of the four $2 \times 2$ blocks with `vertexScatteringMatrix`. -/
theorem vertexScatteringMatrix_blocks (k k_p : ℂ) (i j : Fin 2) :
    vertexScatteringLL k k_p i j = vertexScatteringMatrix k k_p (i.castAdd 2) (j.castAdd 2) ∧
      vertexScatteringLB k k_p i j = vertexScatteringMatrix k k_p (i.castAdd 2) (j.natAdd 2) ∧
      vertexScatteringBL k k_p i j = vertexScatteringMatrix k k_p (i.natAdd 2) (j.castAdd 2) ∧
      vertexScatteringBB k k_p i j = vertexScatteringMatrix k k_p (i.natAdd 2) (j.natAdd 2) := by
  fin_cases i <;> fin_cases j <;>
    simp [vertexScatteringMatrix, vertexScatteringLL, vertexScatteringLB,
      vertexScatteringBL, vertexScatteringBB]

/-- Decomposition of `vertexScatteringMatrix k k_p *ᵥ aIn` into its $2$-component lead and bond
block actions. -/
theorem vertexScatteringMatrix_mulVec_blocks (k k_p : ℂ) (aIn : Fin 4 → ℂ) :
    (fun i : Fin 2 ↦ (vertexScatteringMatrix k k_p *ᵥ aIn) (i.castAdd 2)) =
      vertexScatteringLL k k_p *ᵥ (fun j : Fin 2 ↦ aIn (j.castAdd 2)) +
        vertexScatteringLB k k_p *ᵥ (fun j : Fin 2 ↦ aIn (j.natAdd 2)) ∧
    (fun i : Fin 2 ↦ (vertexScatteringMatrix k k_p *ᵥ aIn) (i.natAdd 2)) =
      vertexScatteringBL k k_p *ᵥ (fun j : Fin 2 ↦ aIn (j.castAdd 2)) +
        vertexScatteringBB k k_p *ᵥ (fun j : Fin 2 ↦ aIn (j.natAdd 2)) := by
  refine ⟨?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [vertexScatteringMatrix, vertexScatteringLL, vertexScatteringLB,
        vertexScatteringBL, vertexScatteringBB, mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two] <;>
      ring

/-- The outgoing wave amplitudes satisfy $\mathbf{a}^{\mathrm{out}} = S_v \mathbf{a}^{\mathrm{in}}$
if and only if the Kirchhoff–Neumann continuity and zero-gradient-sum conditions hold at $z = 0$. -/
theorem vertexScatteringMatrix_iff_kirchhoff {k k_p : ℂ} (hsum : k + k_p ≠ 0)
    (hk : k ≠ 0) (hkp : k_p ≠ 0) (aOut aIn : Fin 4 → ℂ) :
    aOut = vertexScatteringMatrix k k_p *ᵥ aIn ↔
      kirchhoffContinuity aOut aIn ∧ kirchhoffGradientSum k k_p aOut aIn := by
  have h0 : (vertexScatteringMatrix k k_p *ᵥ aIn) 0 =
      (k + k_p)⁻¹ * (-k_p * aIn 0 + k * aIn 1 + k_p * aIn 2 + k_p * aIn 3) := by
    simp [vertexScatteringMatrix, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h1 : (vertexScatteringMatrix k k_p *ᵥ aIn) 1 =
      (k + k_p)⁻¹ * (k * aIn 0 + -k_p * aIn 1 + k_p * aIn 2 + k_p * aIn 3) := by
    simp [vertexScatteringMatrix, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h2 : (vertexScatteringMatrix k k_p *ᵥ aIn) 2 =
      (k + k_p)⁻¹ * (k * aIn 0 + k * aIn 1 + -k * aIn 2 + k_p * aIn 3) := by
    simp [vertexScatteringMatrix, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h3 : (vertexScatteringMatrix k k_p *ᵥ aIn) 3 =
      (k + k_p)⁻¹ * (k * aIn 0 + k * aIn 1 + k_p * aIn 2 + -k * aIn 3) := by
    simp [vertexScatteringMatrix, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hkkp : k * k_p ≠ 0 := mul_ne_zero hk hkp
  constructor
  · intro hv
    have hv0 : aOut 0 = _ := (congrFun hv 0).trans h0
    have hv1 : aOut 1 = _ := (congrFun hv 1).trans h1
    have hv2 : aOut 2 = _ := (congrFun hv 2).trans h2
    have hv3 : aOut 3 = _ := (congrFun hv 3).trans h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hv0, hv1]; field_simp [hsum, hkkp]; ring
    · rw [hv1, hv2]; field_simp [hsum, hkkp]; ring
    · rw [hv2, hv3]; field_simp [hsum, hkkp]; ring
    · unfold kirchhoffGradientSum
      rw [hv0, hv1, hv2, hv3]
      field_simp [hsum, hkkp]
      ring
  · rintro ⟨⟨hc01, hc12, hc23⟩, hgrad⟩
    unfold kirchhoffGradientSum at hgrad
    ext i
    fin_cases i
    · change aOut 0 = (vertexScatteringMatrix k k_p *ᵥ aIn) 0
      rw [h0]; field_simp [hsum, hkkp]
      linear_combination k_p * hc01 + k_p * hc12 +
        (1 / 2 : ℂ) * (hgrad + k * hc01 + k_p * hc23)
    · change aOut 1 = (vertexScatteringMatrix k k_p *ᵥ aIn) 1
      rw [h1]; field_simp [hsum, hkkp]
      linear_combination k_p * hc12 +
        (1 / 2 : ℂ) * (hgrad - k * hc01 + k_p * hc23)
    · change aOut 2 = (vertexScatteringMatrix k k_p *ᵥ aIn) 2
      rw [h2]; field_simp [hsum, hkkp]
      linear_combination -k * hc12 +
        (1 / 2 : ℂ) * (hgrad - k * hc01 + k_p * hc23)
    · change aOut 3 = (vertexScatteringMatrix k k_p *ᵥ aIn) 3
      rw [h3]; field_simp [hsum, hkkp]
      linear_combination -k * hc12 - k * hc23 +
        (1 / 2 : ℂ) * (hgrad - k * hc01 - k_p * hc23)

/-- Diagonal flux weight matrix $K = \mathrm{diag}(k, k, k_p, k_p)$ on the star $\{l, r, d, u\}$. -/
noncomputable def fluxWeightMatrix (k k_p : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![k, k, k_p, k_p]

lemma fluxWeightMatrix_def (k k_p : ℂ) :
    fluxWeightMatrix k k_p = Matrix.diagonal ![k, k, k_p, k_p] := by rfl

/-- Flux-weighted reciprocity $(K S_v)^T = K S_v$ holds for all wavenumbers
$k, k_p \in \mathbb{C}$. -/
theorem vertexScatteringMatrix_flux_symmetric (k k_p : ℂ) :
    (fluxWeightMatrix k k_p * vertexScatteringMatrix k k_p)ᵀ =
      fluxWeightMatrix k k_p * vertexScatteringMatrix k k_p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fluxWeightMatrix, vertexScatteringMatrix] <;> ring

/-- When $k_p = k$, the vertex scattering matrix $S_v$ is symmetric: $S_v^T = S_v$. -/
theorem vertexScatteringMatrix_transpose (k : ℂ) :
    (vertexScatteringMatrix k k)ᵀ = vertexScatteringMatrix k k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vertexScatteringMatrix]

/-- Flux-weighted unitarity $S_v^* K S_v = K$ for all real wavenumbers $k, k_p \in \mathbb{R}$
with $k + k_p \neq 0$. -/
theorem vertexScatteringMatrix_flux_unitary_real {k k_p : ℝ} (hsum : k + k_p ≠ 0) :
    (vertexScatteringMatrix (k : ℂ) (k_p : ℂ))ᴴ * fluxWeightMatrix (k : ℂ) (k_p : ℂ) *
      vertexScatteringMatrix (k : ℂ) (k_p : ℂ) = fluxWeightMatrix (k : ℂ) (k_p : ℂ) := by
  have hsumC : (k : ℂ) + (k_p : ℂ) ≠ 0 := by exact_mod_cast hsum
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fluxWeightMatrix, vertexScatteringMatrix, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_four, map_neg, Complex.conj_ofReal] <;>
    field_simp [hsumC] <;>
    ring_nf

/-- Unitarity $S_v^* S_v = 1$ for real wavenumbers when $k_p = k \neq 0$. -/
theorem vertexScatteringMatrix_unitary_real {k : ℝ} (hk : k ≠ 0) :
    (vertexScatteringMatrix (k : ℂ) (k : ℂ))ᴴ * vertexScatteringMatrix (k : ℂ) (k : ℂ) = 1 := by
  have h2k : k + k ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hk
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hflux := vertexScatteringMatrix_flux_unitary_real h2k
  have hflux_eq : fluxWeightMatrix (k : ℂ) (k : ℂ) =
      (k : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fluxWeightMatrix]
  rw [hflux_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hflux
  exact smul_right_injective _ hkC hflux

end KirchhoffVertex

end Papers.arxiv_2606_23645
