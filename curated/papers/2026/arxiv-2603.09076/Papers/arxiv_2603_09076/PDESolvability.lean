module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_09076.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# PEBO PDE Solvability via Time-Varying KKL Transformations

Formalization of Section 3.1 (Proposition 1) of `arXiv:2603.09076` (v2): constructive existence of
`C¹` solutions on `𝒳 × J` to the PEBO first-order transport PDE
`∂φ/∂t(x, t) + (∂φ/∂x)(x, t) f(x, t) = β(h(x), t)` using time-varying Kazantzis–Kravaris–Luenberger
(KKL) observer coordinates `T(x, t)` and the exponential change of coordinates
`φ(x, t) = exp(-A t) T(x, t)`, yielding Eq. (10), together with forward boundedness of the dynamic
extension `ζ(t)` for `t ≥ t₀` under exponentially decaying output weighting
`H(y, t) = exp(-ρ t) y` (Eq. (11)).

## Main declarations

- `altOutputEvolution`: time-varying output evolution `Yₐ(x, t; s) = H(h(X(x, t; s)), s)`.
- `kklTransform`: KKL integral transformation `T(x, t) = ∫₀ᵗ exp(A(t - s)) B Yₐ(x, t; s) ds`.
- `psiTransform`: exponential coordinate transformation `ψ(ξ, t) = exp(-A t) ξ`.
- `peboTransform`: composite PEBO transformation `φ(x, t) = ψ(T(x, t), t)`.
- `peboBeta`: structured injection `β(y, t) = exp(-A t) B H(y, t)`.
- `expDecayOutput`: exponentially decaying auxiliary output `H(y, t) = exp(-ρ t) y`.
- `peboTransform_eq_integral`: integral form `∫₀ᵗ exp(-A s) B Yₐ(x, t; s) ds` on `U × J`
  (Eq. (10)).
- `kklTransform_contDiff`, `peboTransform_contDiff`: joint `C¹` regularity of `T` and `φ` on
  `U × J` for a local flow `IsFlowOn f X U J`.
- `peboTransform_solvesPeboPDE`: `peboTransform` solves `SolvesPeboPDE` for `peboBeta` on
  `𝒳 × [0, ∞)` given a local flow on `𝒳 × J` with `[0, ∞) ⊆ J`.
- `kklTransform_solves_pde`: `T` solves `∂T/∂t + (∂T/∂x) f = A T + B H(h(x), t)` on `U × J`.
- `prop1_pde_solvability`: Proposition 1 (part 1), existence of a `C¹` PEBO PDE solution on
  `𝒳 × J` under a local flow on `𝒳 × J` with `[0, ∞) ⊆ J`.
- `prop1_pde_solvability_integral`: Proposition 1 (part 1) with the explicit Eq. (10) integral
  formula `φ(x, t) = ∫₀ᵗ exp(-A s) B H(h(X(x, t; s)), s) ds` on `𝒳 × J`.
- `isHurwitz_neg_add_smul_one`: every root of `(-(A + ρ I)).charpoly` has negative real part.
- `prop1_bounded_zeta_from`: Proposition 1 (part 2), forward boundedness of `ζ(t)` for `t ≥ t₀`
  along a continuous forward-bounded trajectory `t ↦ X(x₀, 0; t)` (Eq. (11)).
- `prop1_bounded_zeta`: specialization of `prop1_bounded_zeta_from` to `t₀ = 0`.

## Source correspondence

Corresponds to Section 3.1 (`prop:1`, Eqs. (10)–(11)) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory NormedSpace Polynomial Set Topology
open scoped Interval

section Definitions

variable {E F : Type*} {n_z p : ℕ}

/-- Alternative output evolution `Yₐ(x, t; s) = H(h(X(x, t; s)), s)` along the system flow. -/
def altOutputEvolution (h : E → F) (H : F → ℝ → F) (X : E → ℝ → ℝ → E)
    (x : E) (t s : ℝ) : F :=
  H (h (X x t s)) s

theorem altOutputEvolution_def (h : E → F) (H : F → ℝ → F) (X : E → ℝ → ℝ → E)
    (x : E) (t s : ℝ) :
    altOutputEvolution h H X x t s = H (h (X x t s)) s := by rfl

@[simp]
theorem altOutputEvolution_apply (h : E → F) (H : F → ℝ → F) (X : E → ℝ → ℝ → E)
    (x : E) (t s : ℝ) :
    altOutputEvolution h H X x t s = H (h (X x t s)) s := by rfl

/-- Time-varying KKL transformation
`T(x, t) = ∫₀ᵗ exp((t - s) • A) (B H(h(X(x, t; s)), s)) ds`. -/
noncomputable def kklTransform (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) : EuclideanSpace ℝ (Fin n_z) :=
  ∫ s in (0 : ℝ)..t,
    exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (Matrix.toEuclideanLin B (altOutputEvolution h H X x t s))

theorem kklTransform_def (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    kklTransform A B h H X x t =
      ∫ s in (0 : ℝ)..t,
        exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (Matrix.toEuclideanLin B (altOutputEvolution h H X x t s)) := by rfl

/-- Exponential coordinate transformation `ψ(ξ, t) = exp(-A t) ξ` mapping KKL coordinates `ξ`
to PEBO coordinates `z`. -/
noncomputable def psiTransform (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n_z)) (t : ℝ) : EuclideanSpace ℝ (Fin n_z) :=
  exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ξ

theorem psiTransform_def (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n_z)) (t : ℝ) :
    psiTransform A ξ t = exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ξ := by rfl

@[simp]
theorem psiTransform_apply (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n_z)) (t : ℝ) :
    psiTransform A ξ t = exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ξ := by rfl

/-- Composite PEBO transformation `φ(x, t) = ψ(T(x, t), t)`. -/
noncomputable def peboTransform (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) : EuclideanSpace ℝ (Fin n_z) :=
  psiTransform A (kklTransform A B h H X x t) t

theorem peboTransform_def (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    peboTransform A B h H X x t = psiTransform A (kklTransform A B h H X x t) t := by rfl

/-- Structured PEBO right-hand side `β(y, t) = exp(-A t) B H(y, t)` (Proposition 1). -/
noncomputable def peboBeta (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) : EuclideanSpace ℝ (Fin n_z) :=
  exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Matrix.toEuclideanLin B (H y t))

theorem peboBeta_def (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    peboBeta A B H y t =
      exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Matrix.toEuclideanLin B (H y t)) := by rfl

@[simp]
theorem peboBeta_apply (A : Matrix (Fin n_z) (Fin n_z) ℝ)
    (B : Matrix (Fin n_z) (Fin p) ℝ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    peboBeta A B H y t =
      exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Matrix.toEuclideanLin B (H y t)) := by rfl

/-- Exponentially decaying output weighting `H(y, t) = exp(-ρ t) y` (Proposition 1). -/
noncomputable def expDecayOutput (ρ : ℝ) (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  Real.exp (-ρ * t) • y

theorem expDecayOutput_def (ρ : ℝ) (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    expDecayOutput ρ y t = Real.exp (-ρ * t) • y := by rfl

@[simp]
theorem expDecayOutput_apply (ρ : ℝ) (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    expDecayOutput ρ y t = Real.exp (-ρ * t) • y := by rfl

end Definitions

section ParametricIntegralCalculus

private lemma hasFDerivAt_fst_slice {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : P → ℝ → Z} {V : Set P} {J : Set ℝ}
    (hV : IsOpen V) (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J))
    {p : P} (hp : p ∈ V) {s : ℝ} (hs : s ∈ J) :
    HasFDerivAt (fun q ↦ G q s)
      ((fderiv ℝ (fun r : P × ℝ ↦ G r.1 r.2) (p, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) p :=
  HasFDerivAt.comp (g := fun r : P × ℝ ↦ G r.1 r.2) (f := fun q : P ↦ (q, s)) p
    ((hG.contDiffAt ((hV.prod hJ).mem_nhds ⟨hp, hs⟩)).differentiableAt one_ne_zero).hasFDerivAt
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const s p))

private lemma continuousOn_fderiv_fst {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : P → ℝ → Z} {V : Set P} {J : Set ℝ}
    (hV : IsOpen V) (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J)) :
    ContinuousOn (fun q : P × ℝ ↦ fderiv ℝ (fun p ↦ G p q.2) q.1) (V ×ˢ J) := by
  have hcont : ContinuousOn (fun q : P × ℝ ↦
      (fderiv ℝ (fun r : P × ℝ ↦ G r.1 r.2) q).comp (ContinuousLinearMap.inl ℝ P ℝ))
      (V ×ˢ J) :=
    ((ContinuousLinearMap.compL ℝ P (P × ℝ) Z).flip
      (ContinuousLinearMap.inl ℝ P ℝ)).continuous.comp_continuousOn
      (hG.continuousOn_fderiv_of_isOpen (hV.prod hJ) le_rfl)
  exact hcont.congr fun q hq ↦ (hasFDerivAt_fst_slice hV hJ hG hq.1 hq.2).fderiv

/-- Joint Fréchet derivative of a parametric primitive `(u, p) ↦ ∫ s in 0..u, G p s`
on `J ×ˢ V` when `G` is `C¹` on `V ×ˢ J` (`V`, `J` open, `J` convex, `0 ∈ J`). -/
private lemma hasFDerivAt_parametric_primitive {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : P → ℝ → Z} {V : Set P} {J : Set ℝ}
    (hV : IsOpen V) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J))
    {u₀ : ℝ} (hu₀ : u₀ ∈ J) {p₀ : P} (hp₀ : p₀ ∈ V) :
    HasFDerivAt (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s)
      ((ContinuousLinearMap.toSpanSingleton ℝ (G p₀ u₀)).comp (ContinuousLinearMap.fst ℝ ℝ P) +
        (∫ s in (0 : ℝ)..u₀, fderiv ℝ (fun p ↦ G p s) p₀).comp
          (ContinuousLinearMap.snd ℝ ℝ P))
      (u₀, p₀) := by
  let F : ℝ × P → Z := fun q ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s
  let L₁ : ℝ × P →L[ℝ] Z :=
    (ContinuousLinearMap.toSpanSingleton ℝ (G p₀ u₀)).comp (ContinuousLinearMap.fst ℝ ℝ P)
  let I' : P →L[ℝ] Z := ∫ s in (0 : ℝ)..u₀, fderiv ℝ (fun p ↦ G p s) p₀
  let L₂ : ℝ × P →L[ℝ] Z := I'.comp (ContinuousLinearMap.snd ℝ ℝ P)
  have hG_cont : ContinuousOn (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J) := hG.continuousOn
  have hslice : ∀ p ∈ V, ContinuousOn (fun s ↦ G p s) J := fun p hp ↦
    hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp, hs⟩
  have hbound_u : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, G p₀ s) (G p₀ u₀) u₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hslice p₀ hp₀).mono (hJ_conv.ordConnected.uIcc_subset h0 hu₀)).intervalIntegrable
      ((hslice p₀ hp₀).stronglyMeasurableAtFilter hJ u₀ hu₀)
      ((hslice p₀ hp₀).continuousAt (hJ.mem_nhds hu₀))
  have hparam : HasFDerivAt (fun p ↦ ∫ s in (0 : ℝ)..u₀, G p s) I' p₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hV.mem_nhds hp₀)
      (hG.mono (prod_mono_right (hJ_conv.ordConnected.uIcc_subset h0 hu₀)))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set c4 : ℝ := c / 4
  have hc4 : 0 < c4 := div_pos hc (by norm_num)
  have ho_u : ∀ᶠ du : ℝ in 𝓝 (0 : ℝ),
      ‖(∫ s in (0 : ℝ)..(u₀ + du), G p₀ s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) -
        du • G p₀ u₀‖ ≤ c4 * ‖du‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.1
      (hasDerivAt_iff_isLittleO_nhds_zero.1 hbound_u) hc4] with du hdu
    simpa [smul_eq_mul] using hdu
  have ho_p : ∀ᶠ dp : P in 𝓝 (0 : P),
      ‖(∫ s in (0 : ℝ)..u₀, G (p₀ + dp) s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) -
        I' dp‖ ≤ c4 * ‖dp‖ :=
    Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hparam) hc4
  have hfd_at : ContinuousAt (fun q : P × ℝ ↦ fderiv ℝ (fun p ↦ G p q.2) q.1) (p₀, u₀) :=
    (continuousOn_fderiv_fst hV hJ hG).continuousAt ((hV.prod hJ).mem_nhds ⟨hp₀, hu₀⟩)
  obtain ⟨δ_fd, hδ_fd, hfd_ball⟩ := Metric.continuousAt_iff.1 hfd_at (c4 / 2) (by positivity)
  have hG_at : ContinuousAt (fun q : P × ℝ ↦ G q.1 q.2) (p₀, u₀) :=
    hG_cont.continuousAt ((hV.prod hJ).mem_nhds ⟨hp₀, hu₀⟩)
  obtain ⟨δ_G, hδ_G, hG_ball⟩ := Metric.continuousAt_iff.1 hG_at c4 hc4
  obtain ⟨δ_V, hδ_V, hball_V⟩ := Metric.isOpen_iff.1 hV p₀ hp₀
  obtain ⟨δ_J, hδ_J, hball_J⟩ := Metric.isOpen_iff.1 hJ u₀ hu₀
  set δ : ℝ := min 1 (min (min δ_fd δ_G) (min δ_V δ_J))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (lt_min hδ_fd hδ_G) (lt_min hδ_V hδ_J))
  have hδ_fd_le : δ ≤ δ_fd :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_G_le : δ ≤ δ_G :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_V_le : δ ≤ δ_V :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_J_le : δ ≤ δ_J :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnhds_u : ∀ᶠ du : ℝ in 𝓝 (0 : ℝ), ‖du‖ < δ :=
    Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ_pos, fun du hdu ↦ by simpa [dist_zero_right] using hdu⟩
  have hnhds_p : ∀ᶠ dp : P in 𝓝 (0 : P), ‖dp‖ < δ :=
    Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ_pos, fun dp hdp ↦ by simpa [dist_zero_right] using hdp⟩
  have hprod_nhds : ∀ᶠ d : ℝ × P in 𝓝 ((0 : ℝ), (0 : P)),
      (‖(∫ s in (0 : ℝ)..(u₀ + d.1), G p₀ s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) -
          d.1 • G p₀ u₀‖ ≤ c4 * ‖d.1‖) ∧
      (‖(∫ s in (0 : ℝ)..u₀, G (p₀ + d.2) s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) -
          I' d.2‖ ≤ c4 * ‖d.2‖) ∧ ‖d.1‖ < δ ∧ ‖d.2‖ < δ := by
    rw [nhds_prod_eq]
    exact (ho_u.and hnhds_u).prod_mk (ho_p.and hnhds_p) |>.mono fun d hd ↦
      ⟨hd.1.1, hd.2.1, hd.1.2, hd.2.2⟩
  filter_upwards [hprod_nhds] with d ⟨h1, h2, hdu_lt, hdp_lt⟩
  have hp_mem : p₀ + d.2 ∈ V := hball_V (by
    simpa [Metric.mem_ball, dist_eq_norm] using hdp_lt.trans_le hδ_V_le)
  have hu_mem : u₀ + d.1 ∈ J := hball_J (by
    simpa [Metric.mem_ball, dist_eq_norm] using hdu_lt.trans_le hδ_J_le)
  have hint_0u₀ : IntervalIntegrable (fun s ↦ G (p₀ + d.2) s) volume 0 u₀ :=
    ((hslice (p₀ + d.2) hp_mem).mono (hJ_conv.ordConnected.uIcc_subset h0 hu₀)).intervalIntegrable
  have hint_u₀d : IntervalIntegrable (fun s ↦ G (p₀ + d.2) s) volume u₀ (u₀ + d.1) :=
    ((hslice (p₀ + d.2) hp_mem).mono
      (hJ_conv.ordConnected.uIcc_subset hu₀ hu_mem)).intervalIntegrable
  have hint0_0u₀ : IntervalIntegrable (fun s ↦ G p₀ s) volume 0 u₀ :=
    ((hslice p₀ hp₀).mono (hJ_conv.ordConnected.uIcc_subset h0 hu₀)).intervalIntegrable
  have hint0_u₀d : IntervalIntegrable (fun s ↦ G p₀ s) volume u₀ (u₀ + d.1) :=
    ((hslice p₀ hp₀).mono (hJ_conv.ordConnected.uIcc_subset hu₀ hu_mem)).intervalIntegrable
  have hsplit : F ((u₀, p₀) + d) - F (u₀, p₀) - (L₁ + L₂) d =
      ((∫ s in (0 : ℝ)..(u₀ + d.1), G p₀ s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) - d.1 • G p₀ u₀) +
      ((∫ s in (0 : ℝ)..u₀, G (p₀ + d.2) s) - (∫ s in (0 : ℝ)..u₀, G p₀ s) - I' d.2) +
      ((∫ s in u₀..(u₀ + d.1), (G (p₀ + d.2) s - G p₀ s)) -
        d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀) + d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀)) := by
    have hadj : ∫ s in (0 : ℝ)..(u₀ + d.1), G (p₀ + d.2) s =
        (∫ s in (0 : ℝ)..u₀, G (p₀ + d.2) s) + ∫ s in u₀..(u₀ + d.1), G (p₀ + d.2) s :=
      (intervalIntegral.integral_add_adjacent_intervals hint_0u₀ hint_u₀d).symm
    have hadj0 : ∫ s in (0 : ℝ)..(u₀ + d.1), G p₀ s =
        (∫ s in (0 : ℝ)..u₀, G p₀ s) + ∫ s in u₀..(u₀ + d.1), G p₀ s :=
      (intervalIntegral.integral_add_adjacent_intervals hint0_0u₀ hint0_u₀d).symm
    have hsub : ∫ s in u₀..(u₀ + d.1), (G (p₀ + d.2) s - G p₀ s) =
        (∫ s in u₀..(u₀ + d.1), G (p₀ + d.2) s) - ∫ s in u₀..(u₀ + d.1), G p₀ s :=
      intervalIntegral.integral_sub hint_u₀d hint0_u₀d
    simp only [F, Prod.fst_add, Prod.snd_add, L₁, L₂, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    rw [hadj, hadj0, hsub]; abel
  have h3a : ‖(∫ s in u₀..(u₀ + d.1), (G (p₀ + d.2) s - G p₀ s)) -
      d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀)‖ ≤ c4 * ‖d.1‖ := by
    have hsub_c : (∫ s in u₀..(u₀ + d.1), (G (p₀ + d.2) s - G p₀ s)) -
        d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀) =
        ∫ s in u₀..(u₀ + d.1), ((G (p₀ + d.2) s - G p₀ s) - (G (p₀ + d.2) u₀ - G p₀ u₀)) := by
      have hint_d : IntervalIntegrable (fun s ↦ G (p₀ + d.2) s - G p₀ s) volume u₀ (u₀ + d.1) :=
        hint_u₀d.sub hint0_u₀d
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ G (p₀ + d.2) u₀ - G p₀ u₀) volume
          u₀ (u₀ + d.1) := intervalIntegrable_const
      rw [intervalIntegral.integral_sub hint_d hint_c, intervalIntegral.integral_const,
        add_sub_cancel_left]
    rw [hsub_c]
    have hbd_int : ∀ s ∈ Ι u₀ (u₀ + d.1),
        ‖(G (p₀ + d.2) s - G p₀ s) - (G (p₀ + d.2) u₀ - G p₀ u₀)‖ ≤ ‖d.2‖ * c4 := by
      intro s hs
      have hs_uIcc := Set.uIoc_subset_uIcc hs
      have hs_J : s ∈ J := (hJ_conv.ordConnected.uIcc_subset hu₀ hu_mem) hs_uIcc
      let φ : P → Z := fun p ↦ G p s - G p u₀
      have hφ_diff : ∀ p ∈ Metric.closedBall p₀ ‖d.2‖, HasFDerivAt φ
          (fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p) p := fun p hp ↦ by
        have hp_V : p ∈ V := hball_V ((Metric.mem_closedBall.1 hp).trans_lt
          (hdp_lt.trans_le hδ_V_le))
        have h1d := hasFDerivAt_fst_slice hV hJ hG hp_V hs_J
        have h2d := hasFDerivAt_fst_slice hV hJ hG hp_V hu₀
        rw [h1d.fderiv, h2d.fderiv]
        exact h1d.sub h2d
      have hφ_norm : ∀ p ∈ Metric.closedBall p₀ ‖d.2‖,
          ‖fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p‖ ≤ c4 := by
        intro p hp
        have hp_lt : dist p p₀ < δ_fd := (Metric.mem_closedBall.1 hp).trans_lt
          (hdp_lt.trans_le hδ_fd_le)
        have hs_dist : |s - u₀| ≤ |d.1| := by
          rw [Set.mem_uIcc] at hs_uIcc
          rcases hs_uIcc with ⟨h_l, h_r⟩ | ⟨h_l, h_r⟩ <;>
            { rw [abs_sub_le_iff]; constructor <;> linarith [le_abs_self d.1, neg_abs_le d.1] }
        have hs_lt : dist s u₀ < δ_fd := by
          rw [Real.dist_eq]
          have hdu_fd : |d.1| < δ_fd := by
            have h := hdu_lt.trans_le hδ_fd_le
            rwa [Real.norm_eq_abs] at h
          exact hs_dist.trans_lt hdu_fd
        have hd1 : dist (p, s) (p₀, u₀) < δ_fd := max_lt hp_lt hs_lt
        have hd2 : dist (p, u₀) (p₀, u₀) < δ_fd := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hp_lt hδ_fd
        have h1_b : ‖fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p₀‖ < c4 / 2 := by
          simpa [dist_eq_norm] using hfd_ball hd1
        have h2_b : ‖fderiv ℝ (fun q ↦ G q u₀) p - fderiv ℝ (fun q ↦ G q u₀) p₀‖ < c4 / 2 := by
          simpa [dist_eq_norm] using hfd_ball hd2
        calc ‖fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p‖
            = ‖(fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p₀) -
                (fderiv ℝ (fun q ↦ G q u₀) p - fderiv ℝ (fun q ↦ G q u₀) p₀)‖ := by
              congr 1; abel
          _ ≤ ‖fderiv ℝ (fun q ↦ G q s) p - fderiv ℝ (fun q ↦ G q u₀) p₀‖ +
                ‖fderiv ℝ (fun q ↦ G q u₀) p - fderiv ℝ (fun q ↦ G q u₀) p₀‖ := norm_sub_le _ _
          _ ≤ c4 / 2 + c4 / 2 := add_le_add h1_b.le h2_b.le
          _ = c4 := add_halves _
      have hmvt := (convex_closedBall p₀ ‖d.2‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun p hp ↦ (hφ_diff p hp).hasFDerivWithinAt)
        hφ_norm (Metric.mem_closedBall_self (norm_nonneg _))
        (x := p₀) (y := p₀ + d.2) (by simp [Metric.mem_closedBall, dist_eq_norm])
      rw [show (G (p₀ + d.2) s - G p₀ s) - (G (p₀ + d.2) u₀ - G p₀ u₀) =
        φ (p₀ + d.2) - φ p₀ by simp only [φ]; abel]
      simpa [dist_eq_norm, mul_comm c4 ‖d.2‖] using hmvt
    calc ‖∫ s in u₀..(u₀ + d.1), ((G (p₀ + d.2) s - G p₀ s) - (G (p₀ + d.2) u₀ - G p₀ u₀))‖
        ≤ (‖d.2‖ * c4) * |(u₀ + d.1) - u₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      _ = ‖d.2‖ * (c4 * ‖d.1‖) := by simp [Real.norm_eq_abs]; ring
      _ ≤ 1 * (c4 * ‖d.1‖) :=
          mul_le_mul_of_nonneg_right (hdp_lt.le.trans (min_le_left _ _)) (by positivity)
      _ = c4 * ‖d.1‖ := one_mul _
  have h3b : ‖d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀)‖ ≤ c4 * ‖d.1‖ := by
    have hG_le : ‖G (p₀ + d.2) u₀ - G p₀ u₀‖ ≤ c4 := by
      have hdG : dist (p₀ + d.2, u₀) (p₀, u₀) < δ_G := by
        rw [Prod.dist_eq, dist_self]
        simpa [dist_eq_norm] using max_lt (hdp_lt.trans_le hδ_G_le) hδ_G
      simpa [dist_eq_norm] using (hG_ball hdG).le
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)
  have htri : ‖F ((u₀, p₀) + d) - F (u₀, p₀) - (L₁ + L₂) d‖ ≤
      c4 * ‖d.1‖ + c4 * ‖d.2‖ + (c4 * ‖d.1‖ + c4 * ‖d.1‖) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) ?_)
    linarith [norm_add_le ((∫ s in u₀..(u₀ + d.1), (G (p₀ + d.2) s - G p₀ s)) -
      d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀)) (d.1 • (G (p₀ + d.2) u₀ - G p₀ u₀)), h3a, h3b]
  have hd1_le : ‖d.1‖ ≤ ‖d‖ := norm_fst_le d
  have hd2_le : ‖d.2‖ ≤ ‖d‖ := norm_snd_le d
  calc ‖F ((u₀, p₀) + d) - F (u₀, p₀) - (L₁ + L₂) d‖
      ≤ c4 * ‖d.1‖ + c4 * ‖d.2‖ + (c4 * ‖d.1‖ + c4 * ‖d.1‖) := htri
    _ = 3 * c4 * ‖d.1‖ + c4 * ‖d.2‖ := by ring
    _ ≤ 3 * c4 * ‖d‖ + c4 * ‖d‖ := by gcongr
    _ = c * ‖d‖ := by simp only [c4]; ring

/-- Joint `C¹` regularity of a parametric primitive `(u, p) ↦ ∫ s in 0..u, G p s`
on `J ×ˢ V` when `G` is `C¹` on `V ×ˢ J` (`V`, `J` open, `J` convex, `0 ∈ J`). -/
private lemma contDiffOn_parametric_primitive {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : P → ℝ → Z} {V : Set P} {J : Set ℝ}
    (hV : IsOpen V) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J)) :
    ContDiffOn ℝ 1 (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s) (J ×ˢ V) := by
  have hEq : (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s) =
      fun q : ℝ × P ↦ q.1 • ∫ u in (0 : ℝ)..1, G q.2 (q.1 * u) := by
    funext q
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s ↦ G q.2 s)]
    simp
  rw [hEq]
  have hmaps : MapsTo (fun r : (ℝ × P) × ℝ ↦ (r.1.2, r.1.1 * r.2))
      ((J ×ˢ V) ×ˢ [[(0 : ℝ), 1]]) (V ×ˢ J) := by
    rintro ⟨⟨t, p⟩, u⟩ ⟨⟨ht, hp⟩, hu⟩
    rw [Set.uIcc_of_le zero_le_one] at hu
    refine ⟨hp, ?_⟩
    simpa [smul_eq_mul, mul_comm] using
      hJ_conv h0 ht (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  have hint_cd : ContDiffOn ℝ 1
      (fun q : ℝ × P ↦ ∫ u in (0 : ℝ)..1, G q.2 (q.1 * u)) (J ×ˢ V) := by
    refine ContDiffOn.parametric_intervalIntegral (hJ.prod hV) ?_
    exact hG.comp (contDiff_fst.snd.prodMk (contDiff_fst.fst.mul contDiff_snd)).contDiffOn hmaps
  exact contDiff_fst.contDiffOn.smul hint_cd

private lemma contDiffOn_selfLimit_parametric_integral {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J)) :
    ContDiffOn ℝ 1 (fun p : E × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 p.2 s) (U ×ˢ J) :=
  (contDiffOn_parametric_primitive (hU.prod hJ) hJ hJ_conv h0
    (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).comp
    (contDiff_snd.prodMk contDiff_id).contDiffOn
    (fun _ hp ↦ ⟨hp.2, hp⟩)

private lemma intervalIntegrable_fderiv_slice {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) (v : E × ℝ) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t) v) volume 0 t :=
  (((ContinuousLinearMap.apply ℝ Z v).continuous.comp_continuousOn
    ((continuousOn_fderiv_fst (hU.prod hJ) hJ hG).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩)).mono
    (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable

private lemma deriv_time_selfLimit_parametric_integral {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s) t =
      G x t t +
        ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) := by
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, (x, τ))) ((1 : ℝ), (0, (1 : ℝ))) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hd : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s)
      (((ContinuousLinearMap.toSpanSingleton ℝ (G x t t)).comp
          (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)) +
        (∫ s in (0 : ℝ)..t, fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))) ((1 : ℝ), (0, (1 : ℝ)))) t :=
    HasFDerivAt.comp_hasDerivAt
      (l := fun q : ℝ × (E × ℝ) ↦ ∫ s in (0 : ℝ)..q.1, G q.2.1 q.2.2 s)
      (f := fun τ ↦ (τ, (x, τ))) t
      (hasFDerivAt_parametric_primitive (hU.prod hJ) hJ hJ_conv h0
        (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG (u₀ := t) ht (p₀ := (x, t)) ⟨hx, ht⟩)
      hcurve
  have hint_slice : IntervalIntegrable
      (fun s ↦ fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)) volume 0 t :=
    (((continuousOn_fderiv_fst (hU.prod hJ) hJ
        (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩).mono
      (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  rw [hd.deriv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul]
  rw [ContinuousLinearMap.intervalIntegral_apply hint_slice (0, (1 : ℝ))]

private lemma fderiv_space_selfLimit_parametric_integral {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) (v : E) :
    fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s) x v =
      ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (v, (0 : ℝ)) := by
  have hlin : HasFDerivAt (fun y : E ↦ (t, (y, t)))
      ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have hd : HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s)
      (((ContinuousLinearMap.toSpanSingleton ℝ (G x t t)).comp
          (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)) +
        (∫ s in (0 : ℝ)..t, fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))).comp
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)))) x :=
    HasFDerivAt.comp
      (g := fun q : ℝ × (E × ℝ) ↦ ∫ s in (0 : ℝ)..q.1, G q.2.1 q.2.2 s)
      (f := fun y : E ↦ (t, (y, t))) x
      (hasFDerivAt_parametric_primitive (hU.prod hJ) hJ hJ_conv h0
        (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG (u₀ := t) ht (p₀ := (x, t)) ⟨hx, ht⟩)
      hlin
  have hint_slice : IntervalIntegrable
      (fun s ↦ fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)) volume 0 t :=
    (((continuousOn_fderiv_fst (hU.prod hJ) hJ
        (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩).mono
      (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_smul, zero_add]
  rw [ContinuousLinearMap.intervalIntegral_apply hint_slice (v, (0 : ℝ))]

end ParametricIntegralCalculus

section Proposition1PDE

private noncomputable def opB {n_z p : ℕ} (B : Matrix (Fin n_z) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n_z) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)

private lemma opB_apply {n_z p : ℕ} (B : Matrix (Fin n_z) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    opB B y = Matrix.toEuclideanLin B y := rfl

private lemma exp_matrix_contDiff {n_z : ℕ} (A : Matrix (Fin n_z) (Fin n_z) ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) :=
  (NormedSpace.contDiff_exp ℝ).comp (contDiff_id.smul contDiff_const)

private lemma peboTransform_eq_integral_of_continuous {E : Type*} [TopologicalSpace E] {n_z p : ℕ}
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ)
    {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E}
    (hh_cont : Continuous h)
    (hH_cont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    {x : E} {t : ℝ}
    (hX_cont : ContinuousOn (fun s ↦ X x t s) (uIcc (0 : ℝ) t)) :
    peboTransform A B h H X x t =
      ∫ s in (0 : ℝ)..t,
        exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (Matrix.toEuclideanLin B (altOutputEvolution h H X x t s)) := by
  let Aop := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hint : IntervalIntegrable
      (fun s ↦ exp ((t - s) • Aop) (Matrix.toEuclideanLin B (altOutputEvolution h H X x t s)))
      volume 0 t := by
    have hcont_Y : ContinuousOn (fun s ↦ altOutputEvolution h H X x t s) (uIcc (0 : ℝ) t) :=
      hH_cont.comp_continuousOn
        ((hh_cont.comp_continuousOn hX_cont).prodMk continuousOn_id)
    have hcont_exp : ContinuousOn (fun s : ℝ ↦ exp ((t - s) • Aop)) (uIcc (0 : ℝ) t) :=
      ((exp_matrix_contDiff A).continuous.comp (continuous_const.sub continuous_id)).continuousOn
    exact (hcont_exp.clm_apply ((opB B).continuous.comp_continuousOn hcont_Y)).intervalIntegrable
  rw [peboTransform_def, psiTransform_def, kklTransform_def,
    ← (exp ((-t) • Aop)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← ContinuousLinearMap.exp_add_smul_apply Aop (-t) (t - s),
    show (-t) + (t - s) = -s by ring]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n_z p : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Integral representation of the composite PEBO transformation (Eq. (10)) on `U × J`:
`φ(x, t) = ∫₀ᵗ exp(-A s) B H(h(X(x, t; s)), s) ds`. -/
theorem peboTransform_eq_integral
    {f : E → ℝ → E} {U : Set E} {J : Set ℝ}
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ)
    (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E)
    (hX : IsFlowOn f X U J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hh : ContDiff ℝ 1 h) (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    peboTransform A B h H X x t =
      ∫ s in (0 : ℝ)..t,
        exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (Matrix.toEuclideanLin B (altOutputEvolution h H X x t s)) :=
  peboTransform_eq_integral_of_continuous A B hh.continuous hH.continuous
    ((hX.continuousOn_time hx ht).mono (hJ_conv.ordConnected.uIcc_subset h0 ht))

/-- Joint `C¹` regularity of the KKL transformation `T(x, t)` on `U × J`. -/
theorem kklTransform_contDiff
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ) :
    ContDiffOn ℝ 1 (fun q : E × ℝ ↦ kklTransform A B h H X q.1 q.2) (U ×ˢ J) := by
  have hX_cd : ContDiffOn ℝ 1 (fun q : E × ℝ × ℝ ↦ X q.1 q.2.1 q.2.2) (U ×ˢ J ×ˢ J) :=
    hX.contDiffOn (k := 0) hf hU_open hJ_open hJ_conv
  have hY_cd : ContDiffOn ℝ 1
      (fun q : (E × ℝ) × ℝ ↦ altOutputEvolution h H X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) := by
    have h1 : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) :=
      hX_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        (fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
    exact (hH.contDiffOn (s := univ)).comp
      (((hh.contDiffOn (s := univ)).comp h1 (fun _ _ ↦ mem_univ _)).prodMk
        contDiff_snd.contDiffOn)
      (fun _ _ ↦ mem_univ _)
  have hexp_cd : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦
      exp ((q.1.2 - q.2) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) ((U ×ˢ J) ×ˢ J) :=
    ((exp_matrix_contDiff A).comp ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)).contDiffOn
  simpa only [kklTransform_def, opB_apply] using
    contDiffOn_selfLimit_parametric_integral hU_open hJ_open hJ_conv h0
      (G := fun x t s ↦ exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (opB B (altOutputEvolution h H X x t s)))
      (hexp_cd.clm_apply
        (((opB B).contDiff.contDiffOn (s := univ)).comp hY_cd (fun _ _ ↦ mem_univ _)))

/-- Joint `C¹` regularity of the composite PEBO transformation `φ(x, t)` on `U × J`. -/
theorem peboTransform_contDiff
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ) :
    ContDiffOn ℝ 1 (fun q : E × ℝ ↦ peboTransform A B h H X q.1 q.2) (U ×ˢ J) := by
  have hexp_cd : ContDiffOn ℝ 1 (fun q : E × ℝ ↦
      exp ((-q.2) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (U ×ˢ J) :=
    ((exp_matrix_contDiff A).comp contDiff_snd.neg).contDiffOn
  simpa only [peboTransform_def, psiTransform_def] using
    hexp_cd.clm_apply (kklTransform_contDiff hf hh hH hU_open hJ_open hJ_conv h0 hX A B)

private lemma peboTransform_pde_at
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ)
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun p : E × ℝ ↦ peboTransform A B h H X p.1 p.2) (x, t) ∧
    deriv (fun τ ↦ peboTransform A B h H X x τ) t +
      fderiv ℝ (fun y ↦ peboTransform A B h H X y t) x (f x t) = peboBeta A B H (h x) t := by
  have hφ_cd := peboTransform_contDiff hf hh hH hU_open hJ_open hJ_conv h0 hX A B
  refine ⟨(hφ_cd.differentiableOn one_ne_zero).differentiableAt
    ((hU_open.prod hJ_open).mem_nhds ⟨hx, ht⟩), ?_⟩
  let G : E → ℝ → ℝ → EuclideanSpace ℝ (Fin n_z) := fun y τ s ↦
    exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (opB B (altOutputEvolution h H X y τ s))
  have hX_cd : ContDiffOn ℝ 1 (fun q : E × ℝ × ℝ ↦ X q.1 q.2.1 q.2.2) (U ×ˢ J ×ˢ J) :=
    hX.contDiffOn (k := 0) hf hU_open hJ_open hJ_conv
  have hG_cd : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) := by
    have h1 : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) :=
      hX_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        (fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
    have hY_cd : ContDiffOn ℝ 1
        (fun q : (E × ℝ) × ℝ ↦ altOutputEvolution h H X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) :=
      (hH.contDiffOn (s := univ)).comp
        (((hh.contDiffOn (s := univ)).comp h1 (fun _ _ ↦ mem_univ _)).prodMk
          contDiff_snd.contDiffOn)
        (fun _ _ ↦ mem_univ _)
    exact ((exp_matrix_contDiff A).comp contDiff_snd.neg).contDiffOn.clm_apply
      (((opB B).contDiff.contDiffOn (s := univ)).comp hY_cd (fun _ _ ↦ mem_univ _))
  have hpebo_eq : ∀ y ∈ U, ∀ τ ∈ J, peboTransform A B h H X y τ = ∫ s in (0 : ℝ)..τ, G y τ s :=
    fun y hy τ hτ ↦ by
      simpa only [G, opB_apply] using
        peboTransform_eq_integral A B h H X hX hJ_conv h0 hh hH hy hτ
  have hdt : deriv (fun τ ↦ peboTransform A B h H X x τ) t =
      G x t t + ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) := by
    have hev_t : (fun τ ↦ peboTransform A B h H X x τ) =ᶠ[𝓝 t]
        fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s := by
      filter_upwards [hJ_open.mem_nhds ht] with τ hτ
      exact hpebo_eq x hx τ hτ
    rw [hev_t.deriv_eq]
    exact deriv_time_selfLimit_parametric_integral hU_open hJ_open hJ_conv h0 hG_cd hx ht
  have hdx : fderiv ℝ (fun y ↦ peboTransform A B h H X y t) x (f x t) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ)) := by
    have hev_x : (fun y ↦ peboTransform A B h H X y t) =ᶠ[𝓝 x]
        fun y ↦ ∫ s in (0 : ℝ)..t, G y t s := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hpebo_eq y hy t ht
    rw [hev_x.fderiv_eq]
    exact fderiv_space_selfLimit_parametric_integral hU_open hJ_open hJ_conv h0 hG_cd hx ht (f x t)
  have hcancel : ∀ s ∈ J,
      fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) +
        fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ)) = 0 := by
    intro s hs
    let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n_z) :=
      (exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp (opB B)
    let φs : E → EuclideanSpace ℝ (Fin n_z) := fun e ↦ L (H (h e) s)
    have hφs_cd : ContDiff ℝ 1 φs := L.contDiff.comp (hH.comp (hh.prodMk contDiff_const))
    have hX_pair : DifferentiableAt ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t) := by
      have hX_at : ContDiffAt ℝ 1 (fun q : E × ℝ × ℝ ↦ X q.1 q.2.1 q.2.2) (x, t, s) :=
        hX_cd.contDiffAt ((hU_open.prod (hJ_open.prod hJ_open)).mem_nhds ⟨hx, ht, hs⟩)
      exact (hX_at.comp (x, t)
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt).differentiableAt
        one_ne_zero
    have hcomp : fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) =
        (fderiv ℝ φs (X x t s)).comp (fderiv ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t)) := by
      rw [show (fun q : E × ℝ ↦ G q.1 q.2 s) = φs ∘ fun q : E × ℝ ↦ X q.1 q.2 s from rfl]
      exact ((hφs_cd.differentiable one_ne_zero (X x t s)).hasFDerivAt.comp (x, t)
        hX_pair.hasFDerivAt).fderiv
    have hp : ((0 : E), (1 : ℝ)) + (f x t, (0 : ℝ)) = (f x t, (1 : ℝ)) := by simp
    have hpair : fderiv ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t) (f x t, (1 : ℝ)) =
        deriv (fun τ ↦ X x τ s) t + fderiv ℝ (fun y ↦ X y t s) x (f x t) := by
      rw [← hp, map_add]
      congr 1
      · have hcurve : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, (1 : ℝ)) t :=
          (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
        exact (HasFDerivAt.comp_hasDerivAt (l := fun q : E × ℝ ↦ X q.1 q.2 s)
          (f := fun τ ↦ (x, τ)) t hX_pair.hasFDerivAt hcurve).deriv.symm
      · exact (HasFDerivAt.comp (g := fun q : E × ℝ ↦ X q.1 q.2 s)
          (f := fun y : E ↦ (y, t)) x hX_pair.hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv ▸ rfl
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
      ← map_add, hp, hpair, hX.deriv_init_add_fderiv_eq_zero hf hU_open hJ_open hJ_conv hx ht hs,
      map_zero]
  rw [hdt, hdx, add_assoc, ← intervalIntegral.integral_add
    (intervalIntegrable_fderiv_slice hU_open hJ_open hJ_conv h0 hG_cd hx ht (0, (1 : ℝ)))
    (intervalIntegrable_fderiv_slice hU_open hJ_open hJ_conv h0 hG_cd hx ht (f x t, (0 : ℝ)))]
  have hint0 : ∫ s in (0 : ℝ)..t,
      (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) +
        fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ))) = 0 := by
    calc ∫ s in (0 : ℝ)..t,
        (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) +
          fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ)))
        = ∫ _s in (0 : ℝ)..t, (0 : EuclideanSpace ℝ (Fin n_z)) :=
          intervalIntegral.integral_congr fun s hs ↦
            hcancel s (hJ_conv.ordConnected.uIcc_subset h0 ht hs)
      _ = 0 := intervalIntegral.integral_zero
  rw [hint0]
  simp [G, opB_apply, altOutputEvolution_apply, hX.init hx ht, peboBeta_apply]

/-- `peboTransform` solves the PEBO PDE `∂φ/∂t + (∂φ/∂x) f = β(h(x), t)` on `𝒳 × [0, ∞)` for
`β = peboBeta A B H`, given a local `C¹` flow on `𝒳 × J` with `[0, ∞) ⊆ J`. -/
theorem peboTransform_solvesPeboPDE
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ) :
    SolvesPeboPDE f h (peboBeta A B H) (peboTransform A B h H X) 𝒳 := by
  rw [solvesPeboPDE_iff]
  intro x hx t ht
  exact peboTransform_pde_at hf hh hH h𝒳_open hJ_open hJ_conv (hJ_nonneg le_rfl) hX A B
    hx (hJ_nonneg ht)

/-- The KKL transformation `T(x, t)` solves the KKL PDE on `U × J`:
`∂T/∂t(x, t) + (∂T/∂x)(x, t) f(x, t) = A T(x, t) + B H(h(x), t)`. -/
theorem kklTransform_solves_pde
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ)
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    deriv (fun τ ↦ kklTransform A B h H X x τ) t +
        fderiv ℝ (fun y ↦ kklTransform A B h H X y t) x (f x t) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (kklTransform A B h H X x t) +
        Matrix.toEuclideanLin B (H (h x) t) := by
  let Aop := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hpebo_pde := peboTransform_pde_at hf hh hH hU_open hJ_open hJ_conv h0 hX A B hx ht
  have hT_eq : ∀ y τ, kklTransform A B h H X y τ =
      exp (τ • Aop) (peboTransform A B h H X y τ) := fun y τ ↦ by
    rw [peboTransform_def, psiTransform_def, ← ContinuousLinearMap.exp_add_smul_apply Aop τ (-τ),
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  have hdt_T : deriv (fun τ ↦ kklTransform A B h H X x τ) t =
      Aop (exp (t • Aop) (peboTransform A B h H X x t)) +
        exp (t • Aop) (deriv (fun τ ↦ peboTransform A B h H X x τ) t) := by
    rw [show (fun τ ↦ kklTransform A B h H X x τ) =
      fun τ ↦ exp (τ • Aop) (peboTransform A B h H X x τ) from funext (hT_eq x)]
    have hcurve : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hφ_t : HasDerivAt (fun τ ↦ peboTransform A B h H X x τ)
        (deriv (fun τ ↦ peboTransform A B h H X x τ) t) t :=
      (HasFDerivAt.comp_hasDerivAt (l := fun q : E × ℝ ↦ peboTransform A B h H X q.1 q.2)
        (f := fun τ ↦ (x, τ)) t hpebo_pde.1.hasFDerivAt
        hcurve).differentiableAt.hasDerivAt
    have hclm := (hasDerivAt_exp_smul_const' Aop t).clm_apply hφ_t
    rw [hclm.deriv, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hdx_T : fderiv ℝ (fun y ↦ kklTransform A B h H X y t) x (f x t) =
      exp (t • Aop) (fderiv ℝ (fun y ↦ peboTransform A B h H X y t) x (f x t)) := by
    have hφ_x : HasFDerivAt (fun y ↦ peboTransform A B h H X y t)
        ((fderiv ℝ (fun q : E × ℝ ↦ peboTransform A B h H X q.1 q.2) (x, t)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      HasFDerivAt.comp (g := fun q : E × ℝ ↦ peboTransform A B h H X q.1 q.2)
        (f := fun y : E ↦ (y, t)) x hpebo_pde.1.hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    have hc := (exp (t • Aop)).hasFDerivAt.comp x hφ_x
    rw [show (fun y ↦ kklTransform A B h H X y t) =
      ⇑(exp (t • Aop)) ∘ fun y ↦ peboTransform A B h H X y t from funext fun y ↦ hT_eq y t,
      hc.fderiv, hφ_x.fderiv]
    rfl
  rw [hdt_T, hdx_T, add_assoc, ← map_add, hpebo_pde.2, peboBeta_apply, ← hT_eq x t,
    ← ContinuousLinearMap.exp_add_smul_apply Aop t (-t), add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- **Proposition 1 (Part 1 — PEBO PDE Solvability, Eq. (10))**:
For any `C¹` system `ẋ = f(x, t)` with local flow `X` on `𝒳 × J` (where `𝒳` is open and `J` is
open, convex, and contains `[0, ∞)`), `C¹` output map `h`, `C¹` auxiliary weighting `H`, and
matrices `A, B`, the composite KKL–exponential mapping `peboTransform` provides a `C¹` solution
`φ` on `𝒳 × J` to `SolvesPeboPDE f h (peboBeta A B H) φ 𝒳`. -/
theorem prop1_pde_solvability
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ) :
    ∃ φ : E → ℝ → EuclideanSpace ℝ (Fin n_z),
      ContDiffOn ℝ 1 (fun q : E × ℝ ↦ φ q.1 q.2) (𝒳 ×ˢ J) ∧
      SolvesPeboPDE f h (peboBeta A B H) φ 𝒳 :=
  ⟨peboTransform A B h H X,
    peboTransform_contDiff hf hh hH h𝒳_open hJ_open hJ_conv (hJ_nonneg le_rfl) hX A B,
    peboTransform_solvesPeboPDE hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg hX A B⟩

/-- **Proposition 1 (Part 1 — PEBO PDE Solvability with Eq. (10) Integral Representation)**:
For any `C¹` system `ẋ = f(x, t)` with local flow `X` on `𝒳 × J` (where `𝒳` is open and `J` is
open, convex, and contains `[0, ∞)`), `C¹` output map `h`, `C¹` auxiliary weighting `H`, and
matrices `A, B`, there exists a `C¹` solution `φ` on `𝒳 × J` to
`SolvesPeboPDE f h (peboBeta A B H) φ 𝒳` given explicitly on `𝒳 × J` by Eq. (10):
`φ(x, t) = ∫₀ᵗ exp(-A s) B H(h(X(x, t; s)), s) ds`. -/
theorem prop1_pde_solvability_integral
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (B : Matrix (Fin n_z) (Fin p) ℝ) :
    ∃ φ : E → ℝ → EuclideanSpace ℝ (Fin n_z),
      ContDiffOn ℝ 1 (fun q : E × ℝ ↦ φ q.1 q.2) (𝒳 ×ˢ J) ∧
      SolvesPeboPDE f h (peboBeta A B H) φ 𝒳 ∧
      ∀ x ∈ 𝒳, ∀ t ∈ J, φ x t = ∫ s in (0 : ℝ)..t,
        exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (Matrix.toEuclideanLin B (H (h (X x t s)) s)) :=
  ⟨peboTransform A B h H X,
    peboTransform_contDiff hf hh hH h𝒳_open hJ_open hJ_conv (hJ_nonneg le_rfl) hX A B,
    peboTransform_solvesPeboPDE hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg hX A B,
    fun _ hx _ ht ↦ by
      simpa only [altOutputEvolution_apply] using
        peboTransform_eq_integral A B h H X hX hJ_conv (hJ_nonneg le_rfl) hh hH hx ht⟩

end Proposition1PDE

section Proposition1Boundedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n_z p : ℕ}

/-- Spectral-shift stability: if `ρ > -Re(λ)` for every eigenvalue `λ` of `A`, then
every root `w` of `( -(A + ρ I) ).charpoly` has `w.re < 0`. -/
theorem isHurwitz_neg_add_smul_one
    (A : Matrix (Fin n_z) (Fin n_z) ℝ) (ρ : ℝ)
    (hA_rho : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → -z.re < ρ) :
    ∀ w : ℂ, Polynomial.aeval w
      (-(A + ρ • (1 : Matrix (Fin n_z) (Fin n_z) ℝ))).charpoly = 0 → w.re < 0 := by
  intro w hw
  have hdecomp : -(A + ρ • (1 : Matrix (Fin n_z) (Fin n_z) ℝ)) = -(A - Matrix.scalar _ (-ρ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  rw [hdecomp, Matrix.charpoly_neg, Matrix.charpoly_sub_scalar, map_mul, map_pow, map_neg,
    map_one] at hw
  have hcomp0 : Polynomial.aeval w
      ((A.charpoly.comp (Polynomial.X + Polynomial.C (-ρ))).comp (-Polynomial.X)) = 0 :=
    (mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ (by norm_num))
  rw [Polynomial.aeval_comp, Polynomial.aeval_comp] at hcomp0
  have hlt := hA_rho (-w + (-ρ : ℂ)) (by
    simpa [map_add, map_neg, Polynomial.aeval_X, Polynomial.aeval_C] using hcomp0)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hlt
  linarith

/-- **Proposition 1 (Part 2 — Forward Boundedness of `ζ`, Eq. (11))**:
When `H(y, t) = exp(-ρ t) y` with `ρ > -min Re(λ_i(A))`, and the system trajectory `X(x₀, 0; t)`
is continuous on `[0, ∞)` and forward bounded in `𝒳`, any dynamic extension
`ζ̇ = β(h(X(x₀, 0; t)), t)` initialized at `t₀ ≥ 0` remains bounded for all `t ≥ t₀`, with
`‖ζ(t)‖ ≤ ‖ζ(t₀)‖ + (K ‖B‖ M_h / α) exp(-α t₀)`. -/
theorem prop1_bounded_zeta_from [FiniteDimensional ℝ E]
    {h : E → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (hh : ContDiff ℝ 1 h)
    (hX_cont : ContinuousOn (fun t ↦ X x₀ 0 t) (Set.Ici (0 : ℝ)))
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    {A : Matrix (Fin n_z) (Fin n_z) ℝ} {B : Matrix (Fin n_z) (Fin p) ℝ} {ρ : ℝ}
    (hA_rho : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → -z.re < ρ)
    {ζ : ℝ → EuclideanSpace ℝ (Fin n_z)}
    (hζ : IsDynamicExtensionFrom (peboBeta A B (expDecayOutput ρ))
      (fun t ↦ h (X x₀ 0 t)) ζ t₀) :
    Bornology.IsBounded (ζ '' Set.Ici t₀) := by
  let Aop := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let M : Matrix (Fin n_z) (Fin n_z) ℝ := -(A + ρ • (1 : Matrix (Fin n_z) (Fin n_z) ℝ))
  let Mop := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hMop_eq : Mop = -(Aop + ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z))) := by
    ext v i; simp [Mop, M, Aop]
  have hMop_aeval : Polynomial.aeval Mop M.charpoly = 0 := by
    let φ : Matrix (Fin n_z) (Fin n_z) ℝ →ₐ[ℝ]
        (EuclideanSpace ℝ (Fin n_z) →L[ℝ] EuclideanSpace ℝ (Fin n_z)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) :
        Matrix (Fin n_z) (Fin n_z) ℝ ≃⋆ₐ[ℝ] _).toAlgEquiv.toAlgHom
    simpa [Mop, φ, Polynomial.aeval_algHom_apply] using
      congrArg φ (Matrix.aeval_self_charpoly M)
  obtain ⟨K, α, _, hα_pos, hdecay⟩ :=
    Mop.exists_norm_exp_smul_le_of_aeval_eq_zero hMop_aeval
      (isHurwitz_neg_add_smul_one A ρ hA_rho)
  have hcpt : IsCompact (closure (X x₀ 0 '' Set.Ici (0 : ℝ))) :=
    (isForwardBoundedIn_iff.1 hfb).1.isCompact_closure
  obtain ⟨R_h, hR_h⟩ := (hcpt.image hh.continuous).isBounded.subset_closedBall 0
  set M_h : ℝ := max R_h 0
  have hM_h : ∀ τ ≥ (0 : ℝ), ‖h (X x₀ 0 τ)‖ ≤ M_h := fun τ hτ ↦ by
    have hb := Metric.mem_closedBall.1
      (hR_h ⟨X x₀ 0 τ, subset_closure ⟨τ, hτ, rfl⟩, rfl⟩)
    rw [dist_zero_right] at hb
    exact hb.trans (le_max_left _ _)
  let Bop := opB B
  let C : ℝ := ‖ζ t₀‖ + (K * ‖Bop‖ * M_h) / α * Real.exp (-α * t₀)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n_z))]
  refine ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcont_rhs :
      ContinuousOn (fun τ : ℝ ↦ peboBeta A B (expDecayOutput ρ) (h (X x₀ 0 τ)) τ)
        (Set.Ici (0 : ℝ)) := by
    simp_rw [peboBeta_apply, expDecayOutput_apply]
    exact (((exp_matrix_contDiff A).continuous.comp continuous_neg).continuousOn.clm_apply
      (Bop.continuous.comp_continuousOn ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.smul
        (hh.continuous.comp_continuousOn hX_cont))))
  have hftc : ζ t - ζ t₀ =
      ∫ τ in t₀..t, peboBeta A B (expDecayOutput ρ) (h (X x₀ 0 τ)) τ := by
    have hsub : Set.uIcc t₀ t ⊆ Set.Ici (0 : ℝ) := fun τ hτ ↦
      ht₀.trans (Set.uIcc_of_le ht ▸ hτ).1
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
      ((hcont_rhs.mono hsub).intervalIntegrable)).symm
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    exact (isDynamicExtensionFrom_iff.1 hζ) τ hτ.1
  have hint_eq : (fun τ : ℝ ↦ peboBeta A B (expDecayOutput ρ) (h (X x₀ 0 τ)) τ) =
      fun τ : ℝ ↦ exp (τ • Mop) (Bop (h (X x₀ 0 τ))) := by
    ext1 τ
    have hcomm : Commute ((-τ) • Aop) ((-ρ * τ) • ContinuousLinearMap.id ℝ _) := by
      rw [Commute, SemiconjBy]; ext1 v
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      exact smul_comm (-ρ * τ) (-τ) (Aop v)
    have hsmul_M : τ • Mop = (-τ) • Aop + (-ρ * τ) • ContinuousLinearMap.id ℝ _ := by
      rw [hMop_eq]; ext v i; simp [neg_mul]; ring
    have hexp_id : exp ((-ρ * τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z))) =
        Real.exp (-ρ * τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z)) := by
      simp only [← ContinuousLinearMap.one_def]
      exact NormedSpace.exp_real_smul_one (-ρ * τ)
    rw [peboBeta_apply, expDecayOutput_apply, map_smul, map_smul]
    have hclm_eq : Real.exp (-ρ * τ) • exp ((-τ) • Aop) = exp (τ • Mop) := by
      calc Real.exp (-ρ * τ) • exp ((-τ) • Aop)
          = (Real.exp (-ρ * τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z))).comp
              (exp ((-τ) • Aop)) := by ext1 v; simp
        _ = (exp ((-ρ * τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z)))).comp
              (exp ((-τ) • Aop)) := by rw [hexp_id]
        _ = exp ((-ρ * τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_z)) +
              (-τ) • Aop) := by
            rw [← ContinuousLinearMap.mul_def]
            exact (@NormedSpace.exp_add_of_commute _ _
              (NormedAlgebra.restrictScalars ℚ ℝ _) _ _ _ hcomm.symm).symm
        _ = exp (τ • Mop) := by rw [add_comm, hsmul_M]
    exact congrFun (congrArg DFunLike.coe hclm_eq) (Bop (h (X x₀ 0 τ)))
  have hnorm_integrand : ∀ τ ∈ Set.Ioc t₀ t,
      ‖exp (τ • Mop) (Bop (h (X x₀ 0 τ)))‖ ≤ (K * ‖Bop‖ * M_h) * Real.exp (-α * τ) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := ht₀.trans hτ.1.le
    calc ‖exp (τ • Mop) (Bop (h (X x₀ 0 τ)))‖
        ≤ ‖exp (τ • Mop)‖ * ‖Bop (h (X x₀ 0 τ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖exp (τ • Mop)‖ * (‖Bop‖ * ‖h (X x₀ 0 τ)‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * τ)) * (‖Bop‖ * M_h) := by
          gcongr
          · exact hdecay τ hτ0
          · exact hM_h τ hτ0
      _ = (K * ‖Bop‖ * M_h) * Real.exp (-α * τ) := by ring
  have hnorm_int : ‖∫ τ in t₀..t, exp (τ • Mop) (Bop (h (X x₀ 0 τ)))‖ ≤
      ∫ τ in t₀..t, (K * ‖Bop‖ * M_h) * Real.exp (-α * τ) :=
    intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall hnorm_integrand)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable t₀ t)
  have hcalc_exp : ∫ τ in t₀..t, (K * ‖Bop‖ * M_h) * Real.exp (-α * τ) =
      (K * ‖Bop‖ * M_h) * ((Real.exp (-α * t₀) - Real.exp (-α * t)) / α) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv_ant : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ -Real.exp (-α * u) / α)
        (Real.exp (-α * τ)) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-α)
      have h2 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-α * u) / α)
          (-(Real.exp (-α * τ) * -α) / α) τ :=
        ((Real.hasDerivAt_exp (-α * τ)).comp τ h1).neg.div_const α
      exact h2.congr_deriv (by field_simp [hα_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv_ant τ)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t₀ t)]
    ring
  have hexp_le :
      (Real.exp (-α * t₀) - Real.exp (-α * t)) / α ≤ Real.exp (-α * t₀) / α :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * t)]) hα_pos.le
  calc ‖ζ t‖ = ‖ζ t₀ + (ζ t - ζ t₀)‖ := by congr 1; abel
    _ ≤ ‖ζ t₀‖ + ‖ζ t - ζ t₀‖ := norm_add_le _ _
    _ = ‖ζ t₀‖ + ‖∫ τ in t₀..t, exp (τ • Mop) (Bop (h (X x₀ 0 τ)))‖ := by rw [hftc, hint_eq]
    _ ≤ ‖ζ t₀‖ + ∫ τ in t₀..t, (K * ‖Bop‖ * M_h) * Real.exp (-α * τ) := by gcongr
    _ = ‖ζ t₀‖ + (K * ‖Bop‖ * M_h) * ((Real.exp (-α * t₀) - Real.exp (-α * t)) / α) := by
        rw [hcalc_exp]
    _ ≤ ‖ζ t₀‖ + (K * ‖Bop‖ * M_h) * (Real.exp (-α * t₀) / α) := by gcongr
    _ = C := by simp only [C]; ring

/-- **Proposition 1 (Part 2 — Forward Boundedness of `ζ` from `t₀ = 0`, Eq. (11))**:
When `H(y, t) = exp(-ρ t) y` with `ρ > -min Re(λ_i(A))`, and the system trajectory `X(x₀, 0; t)`
is continuous on `[0, ∞)` and forward bounded in `𝒳`, any dynamic extension
`ζ̇ = β(h(X(x₀, 0; t)), t)` remains bounded for all `t ≥ 0`. -/
theorem prop1_bounded_zeta [FiniteDimensional ℝ E]
    {h : E → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E}
    (hh : ContDiff ℝ 1 h)
    (hX_cont : ContinuousOn (fun t ↦ X x₀ 0 t) (Set.Ici (0 : ℝ)))
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    {A : Matrix (Fin n_z) (Fin n_z) ℝ} {B : Matrix (Fin n_z) (Fin p) ℝ} {ρ : ℝ}
    (hA_rho : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → -z.re < ρ)
    {ζ : ℝ → EuclideanSpace ℝ (Fin n_z)}
    (hζ : IsDynamicExtension (peboBeta A B (expDecayOutput ρ)) (fun t ↦ h (X x₀ 0 t)) ζ) :
    Bornology.IsBounded (ζ '' Set.Ici (0 : ℝ)) :=
  prop1_bounded_zeta_from le_rfl hh hX_cont hfb hA_rho (hζ.to_from le_rfl)

end Proposition1Boundedness

end Papers.arxiv_2603_09076

end
