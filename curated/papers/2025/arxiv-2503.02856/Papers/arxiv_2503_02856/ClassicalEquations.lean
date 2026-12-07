module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis P. Lara, "An Extended
   Picard Method to solve non-linear systems of ODE with applications", arXiv:2503.02856 (v1),
   https://arxiv.org/abs/2503.02856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2503_02856.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended Picard Method: Mathieu, Quintic Duffing, and Bratu Equations

This module formalizes the analytical constructions, system reductions, Extended Picard integral
recurrences, and exact solution properties from Section 3 of `arXiv:2503.02856v1`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_02856.vec2`, `Papers.arxiv_2503_02856.harmonicMat`: Two-dimensional
  Euclidean vector helper and companion matrix for $y' = z, z' = -\omega^2 y$.
- `Papers.arxiv_2503_02856.matExp_harmonicMat_one_vec2`: Exact closed form of the harmonic
  oscillator matrix exponential $\exp(t A)$ for $\omega^2 = 1$.
- `Papers.arxiv_2503_02856.mathieuRHS`, `Papers.arxiv_2503_02856.mathieuPerturbation`,
  `Papers.arxiv_2503_02856.mathieuSeed`: Mathieu equation splitting and seed.
- `Papers.arxiv_2503_02856.extendedPicardIter_mathieu_fst`,
  `Papers.arxiv_2503_02856.extendedPicardIter_mathieu_snd`: Exact Duhamel recurrences for the
  Mathieu equation.
- `Papers.arxiv_2503_02856.mathieuEigenSeed`, `Papers.arxiv_2503_02856.mathieuEigenIter`,
  `Papers.arxiv_2503_02856.L2Error`: Eigenvalue iteration for general $r > 0$ and averaged
  $L^2$ error functional.
- `Papers.arxiv_2503_02856.quinticDuffingRHS`,
  `Papers.arxiv_2503_02856.quinticDuffingPerturbation`,
  `Papers.arxiv_2503_02856.duffingSeed`: Quintic Duffing splitting and seed.
- `Papers.arxiv_2503_02856.extendedPicardIter_duffing_fst`,
  `Papers.arxiv_2503_02856.extendedPicardIter_duffing_snd`: Exact Duhamel recurrences for the
  quintic Duffing equation.
- `Papers.arxiv_2503_02856.bratuExact`, `Papers.arxiv_2503_02856.bratuExact_second_deriv`,
  `Papers.arxiv_2503_02856.bratu_critical_param`: Exact Bratu boundary-value solution and
  critical parameter characterization.
- `Papers.arxiv_2503_02856.bratuQuadRHS`, `Papers.arxiv_2503_02856.bratuQuadPerturbation`,
  `Papers.arxiv_2503_02856.bratuHomSeed`,
  `Papers.arxiv_2503_02856.extendedPicardStep_bratuQuad_fst`,
  `Papers.arxiv_2503_02856.extendedPicardStep_bratuQuad_snd`: Quadratic Bratu Extended Picard
  recurrences.

## Source correspondence

- Equations (21)–(32), `PICARD_N.tex` (lines 209–346): Mathieu
  equation, first-order reduction, Duhamel recurrences, $L^2$ error, and eigenvalue iteration.
- Equations (33)–(37), `PICARD_N.tex` (lines 353–436): Quintic
  Duffing system, Duhamel recurrences, and derivative relation $y'_k = z_k$.
- Equations (38)–(49), `PICARD_N.tex` (lines 437–525): Bratu BVP
  exact solution, critical parameter relation, and quadratic Bratu Extended Picard recurrences.

## Formalization Notes

- Equations (26)–(27) of `arXiv:2503.02856v1`: Equation (26) omits `=` between $y_k(x)$ and
  $\cos x$, both equations print $r$ (here $r = 1$) instead of the parameter $q$, and Equation
  (27) prints $z_{k-1}(t)$ instead of $y_{k-1}(t)$ inside the integral (breaking $y'_k = z_k$).
  The theorems here prove the exact corrected formulas derived from `extendedPicardIter`.
- Equation (32) of `arXiv:2503.02856v1`: prints $-2q\cos(2x)y_{k-1}(x)$ instead of
  $+2q\cos(2x)y_{k-1}(x)$ from Equations (21) and (23), and writes the constant vector $(0, 1)$
  as initial seed rather than the homogeneous solution $(\sin(\sqrt{r}x)/\sqrt{r}, \cos(\sqrt{r}x))$
  (which coincides with the first homogeneous ODE iterate from $y_0 \equiv 0$).
- Equation (45) of `arXiv:2503.02856v1`: omits the factor $1/2$ on $y_{k-1}^2(x)$ in $z'_k(x)$,
  whereas Equations (44), (46), and (47) include $1/2$.
-/

public section

namespace Papers.arxiv_2503_02856

open MeasureTheory intervalIntegral

/-! ### Two-dimensional Euclidean helpers and harmonic oscillator exponential -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def vec2 (y z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y, z]

/-- Unfolding lemma for `vec2`. -/
theorem vec2_def (y z : ℝ) : vec2 y z = WithLp.toLp 2 ![y, z] := by
  rfl

@[simp]
theorem vec2_fst (y z : ℝ) : vec2 y z 0 = y := by
  rfl

@[simp]
theorem vec2_snd (y z : ℝ) : vec2 y z 1 = z := by
  rfl

/-- Extensional representation of a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_vec2 (v : EuclideanSpace ℝ (Fin 2)) : v = vec2 (v 0) (v 1) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_inj {y₁ z₁ y₂ z₂ : ℝ} : vec2 y₁ z₁ = vec2 y₂ z₂ ↔ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun v ↦ v 0) h, congrArg (fun v ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem hasDerivAt_euclidean_fin_two_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {x : ℝ} :
    HasDerivAt f f' x ↔
      HasDerivAt (fun t ↦ f t 0) (f' 0) x ∧ HasDerivAt (fun t ↦ f t 1) (f' 1) x := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · have h0 := (hasDerivAt_const x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).clm_apply hf
      simpa using h0
    · have h1 := (hasDerivAt_const x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).clm_apply hf
      simpa using h1
  · rintro ⟨h0, h1⟩
    have hpi : HasDerivAt (fun t ↦ fun i : Fin 2 ↦ f t i) (fun i : Fin 2 ↦ f' i) x := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact h0
      · exact h1
    let E : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hE := (hasDerivAt_const x E).clm_apply hpi
    simpa [E] using hE

private theorem hasDerivAt_vec2_iff {y z : ℝ → ℝ} {y' z' x : ℝ} :
    HasDerivAt (fun t ↦ vec2 (y t) (z t)) (vec2 y' z') x ↔
      HasDerivAt y y' x ∧ HasDerivAt z z' x := by
  simpa using hasDerivAt_euclidean_fin_two_iff
    (f := fun t ↦ vec2 (y t) (z t)) (f' := vec2 y' z') (x := x)

private theorem continuous_vec2 {α : Type*} [TopologicalSpace α] {y z : α → ℝ}
    (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t ↦ vec2 (y t) (z t)) := by
  have hpi : Continuous (fun t (i : Fin 2) ↦ if i = 0 then y t else z t) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa using hy
    · simpa using hz
  have hEq : (fun t ↦ vec2 (y t) (z t)) =
      fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then y t else z t) := by
    funext t
    ext i
    fin_cases i <;> rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private theorem intervalIntegral_euclidean_proj {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : Continuous φ) (a x : ℝ) (i : Fin 2) :
    (∫ s in a..x, φ s) i = ∫ s in a..x, φ s i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).intervalIntegral_comp_comm
    (hφ.intervalIntegrable a x)).symm

/-- Harmonic oscillator $2 \times 2$ companion matrix for $y' = z, z' = -\omega^2 y$. -/
noncomputable def harmonicMat (ω_sq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-ω_sq, 0]]

/-- Unfolding lemma for `harmonicMat`. -/
theorem harmonicMat_def (ω_sq : ℝ) :
    harmonicMat ω_sq = Matrix.of ![![0, 1], ![-ω_sq, 0]] := by
  rfl

/-- Action of `matCLM (harmonicMat ω_sq)` on an arbitrary vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem matCLM_harmonicMat_apply (ω_sq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matCLM (harmonicMat ω_sq) v = vec2 (v 1) (-ω_sq * v 0) := by
  rw [matCLM_apply]
  ext i
  fin_cases i <;>
    simp [harmonicMat_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `matCLM (harmonicMat ω_sq)` on `vec2 y z`. -/
theorem matCLM_harmonicMat_vec2 (ω_sq y z : ℝ) :
    matCLM (harmonicMat ω_sq) (vec2 y z) = vec2 z (-ω_sq * y) := by
  rw [matCLM_harmonicMat_apply, vec2_fst, vec2_snd]

/-- Uniqueness for linear constant-coefficient homogeneous ODEs $\mathbf{w}' = A\mathbf{w}$:
every global solution satisfies $\mathbf{w}(t) = e^{t A}\mathbf{w}(0)$. -/
theorem eq_matExp_of_hasDerivAt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {w : ℝ → EuclideanSpace ℝ (Fin N)} (hw : ∀ t : ℝ, HasDerivAt w (matCLM A (w t)) t)
    (t : ℝ) :
    w t = matExp A t (w 0) := by
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ matExp A (-s) (w s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • matCLM A))
        (NormedSpace.exp ((-s) • matCLM A) * matCLM A) (-s) :=
      hasDerivAt_exp_smul_const (matCLM A) (-s)
    have hexp_neg : HasDerivAt (fun u : ℝ ↦ matExp A (-u))
        ((-1 : ℝ) • (matExp A (-s) * matCLM A)) s := by
      have hcomp := hexp.scomp s (hasDerivAt_neg s)
      have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • matCLM A)) ∘ Neg.neg =
          fun u : ℝ ↦ matExp A (-u) := by
        funext u
        simp [matExp_def]
      rw [hfun, ← matExp_def] at hcomp
      exact hcomp
    have hprod := hexp_neg.clm_apply (hw s)
    have hzero : ((-1 : ℝ) • (matExp A (-s) * matCLM A)) (w s) +
        matExp A (-s) (matCLM A (w s)) = 0 := by
      simp
    simpa [g, hzero] using hprod
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_zero : ∀ s : ℝ, deriv g s = 0 := fun s ↦ (hg_deriv s).deriv
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  have hval : matExp A (-t) (w t) = w 0 := by
    simpa [g] using hconst
  calc
    w t = matExp A t (matExp A (-t) (w t)) := (matExp_apply_matExp_neg A t (w t)).symm
    _ = matExp A t (w 0) := by rw [hval]

/-- Exact closed form for the harmonic oscillator matrix exponential with $\omega^2 = 1$:
$\exp(t A)(u, v) = (u\cos t + v\sin t,\; -u\sin t + v\cos t)$. -/
theorem matExp_harmonicMat_one_vec2 (t u v : ℝ) :
    matExp (harmonicMat 1) t (vec2 u v) =
      vec2 (u * Real.cos t + v * Real.sin t) (-u * Real.sin t + v * Real.cos t) := by
  let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ vec2 (u * Real.cos s + v * Real.sin s) (-u * Real.sin s + v * Real.cos s)
  have hw0 : w 0 = vec2 u v := by
    simp [w]
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (matCLM (harmonicMat 1) (w s)) s := by
    intro s
    rw [matCLM_harmonicMat_vec2]
    refine hasDerivAt_vec2_iff.mpr ⟨?_, ?_⟩
    · have h1 := (Real.hasDerivAt_cos s).const_mul u
      have h2 := (Real.hasDerivAt_sin s).const_mul v
      convert h1.add h2 using 1
      ring
    · have h1 := (Real.hasDerivAt_sin s).const_mul (-u)
      have h2 := (Real.hasDerivAt_cos s).const_mul v
      convert h1.add h2 using 1
      ring
  have heq := eq_matExp_of_hasDerivAt (harmonicMat 1) hw_deriv t
  rw [hw0] at heq
  exact heq.symm

/-- Closed form for `matExp (harmonicMat 1) t v` on an arbitrary vector `v`. -/
theorem matExp_harmonicMat_one_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matExp (harmonicMat 1) t v =
      vec2 (v 0 * Real.cos t + v 1 * Real.sin t) (-v 0 * Real.sin t + v 1 * Real.cos t) := by
  conv_lhs => rw [eq_vec2 v]
  exact matExp_harmonicMat_one_vec2 t (v 0) (v 1)

@[simp]
theorem matExp_harmonicMat_one_vec2_zero_left (t c : ℝ) :
    matExp (harmonicMat 1) t (vec2 0 c) = vec2 (c * Real.sin t) (c * Real.cos t) := by
  simp [matExp_harmonicMat_one_vec2]

private theorem extendedPicardStep_harmonic_components
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (g : ℝ → ℝ → ℝ)
    (hG : ∀ s v, G s v = vec2 0 (g s (v 0)))
    (y₀ y : ℝ → EuclideanSpace ℝ (Fin 2))
    (hgy : Continuous (fun s ↦ g s (y s 0))) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) G 0 y₀ y x 0 =
        y₀ x 0 + ∫ s in (0 : ℝ)..x, g s (y s 0) * Real.sin (x - s) ∧
      extendedPicardStep (harmonicMat 1) G 0 y₀ y x 1 =
        y₀ x 1 + ∫ s in (0 : ℝ)..x, g s (y s 0) * Real.cos (x - s) := by
  have hG_eq : G = fun s v ↦ vec2 0 (g s (v 0)) := funext fun s ↦ funext (hG s)
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ matExp (harmonicMat 1) (x - s) (vec2 0 (g s (y s 0)))
  have hφ_eq : φ = fun s ↦ vec2 (g s (y s 0) * Real.sin (x - s))
      (g s (y s 0) * Real.cos (x - s)) := by
    funext s
    exact matExp_harmonicMat_one_vec2_zero_left (x - s) (g s (y s 0))
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]
    have hsub : Continuous (fun s : ℝ ↦ x - s) := continuous_const.sub continuous_id
    exact continuous_vec2 (hgy.mul (Real.continuous_sin.comp hsub))
      (hgy.mul (Real.continuous_cos.comp hsub))
  have h0 : (∫ s in (0 : ℝ)..x, φ s) 0 = ∫ s in (0 : ℝ)..x, g s (y s 0) * Real.sin (x - s) := by
    rw [intervalIntegral_euclidean_proj hφ_cont 0 x 0]
    simp [φ]
  have h1 : (∫ s in (0 : ℝ)..x, φ s) 1 = ∫ s in (0 : ℝ)..x, g s (y s 0) * Real.cos (x - s) := by
    rw [intervalIntegral_euclidean_proj hφ_cont 0 x 1]
    simp [φ]
  rw [hG_eq]
  refine ⟨?_, ?_⟩
  · rw [extendedPicardStep_def]
    exact congrArg (y₀ x 0 + ·) h0
  · rw [extendedPicardStep_def]
    exact congrArg (y₀ x 1 + ·) h1

/-! ### Section 3.1: The Mathieu Equation -/

/-- Right-hand side of the first-order 2D Mathieu system
$y'(x) = z(x),\; z'(x) = -(r - 2q\cos(2x))\,y(x)$. -/
noncomputable def mathieuRHS (r q x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (v 1) (-(r - 2 * q * Real.cos (2 * x)) * v 0)

/-- Unfolding lemma for `mathieuRHS`. -/
theorem mathieuRHS_def (r q x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mathieuRHS r q x v = vec2 (v 1) (-(r - 2 * q * Real.cos (2 * x)) * v 0) := by
  rfl

/-- Componentwise equivalence for the Mathieu first-order system at a point `x`. -/
theorem hasDerivAt_mathieuSystem_iff (r q x : ℝ) (y z : ℝ → ℝ) :
    HasDerivAt (fun t ↦ vec2 (y t) (z t)) (mathieuRHS r q x (vec2 (y x) (z x))) x ↔
      HasDerivAt y (z x) x ∧ HasDerivAt z (-(r - 2 * q * Real.cos (2 * x)) * y x) x := by
  rw [mathieuRHS_def, vec2_fst, vec2_snd]
  exact hasDerivAt_vec2_iff

/-- Equivalence between the scalar second-order Mathieu ODE
$y''(x) + (r - 2q\cos(2x))\,y(x) = 0$ and the 2D first-order system for `(y, deriv y)`. -/
theorem mathieu_ode_iff_system (r q : ℝ) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y)) :
    (∀ x : ℝ, deriv (deriv y) x + (r - 2 * q * Real.cos (2 * x)) * y x = 0) ↔
      ∀ x : ℝ, HasDerivAt (fun t ↦ vec2 (y t) (deriv y t))
        (mathieuRHS r q x (vec2 (y x) (deriv y x))) x := by
  constructor
  · intro hode x
    refine (hasDerivAt_mathieuSystem_iff r q x y (deriv y)).mpr ⟨(hy x).hasDerivAt, ?_⟩
    have hd : deriv (deriv y) x = -(r - 2 * q * Real.cos (2 * x)) * y x := by
      linarith [hode x]
    rw [← hd]
    exact (hy' x).hasDerivAt
  · intro hsys x
    have h := ((hasDerivAt_mathieuSystem_iff r q x y (deriv y)).mp (hsys x)).2
    linarith [h.deriv]

/-- Nonlinear perturbation term for the $r = 1$ Mathieu splitting:
$\mathbf{G}(x, (y, z)) = (0,\; 2q\cos(2x)\,y)$. -/
noncomputable def mathieuPerturbation (q x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 0 (2 * q * Real.cos (2 * x) * v 0)

/-- Unfolding lemma for `mathieuPerturbation`. -/
theorem mathieuPerturbation_def (q x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mathieuPerturbation q x v = vec2 0 (2 * q * Real.cos (2 * x) * v 0) := by
  rfl

/-- Splitting identity $A \mathbf{v} + \mathbf{G}(x, \mathbf{v}) = \mathbf{F}(x, \mathbf{v})$
for the Mathieu system at $r = 1$ with $A = \mathrm{harmonicMat}(1)$. -/
theorem mathieu_splitting (q x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matCLM (harmonicMat 1) v + mathieuPerturbation q x v = mathieuRHS 1 q x v := by
  rw [matCLM_harmonicMat_apply, mathieuPerturbation_def, mathieuRHS_def]
  ext i
  fin_cases i
  · simp
  · simp
    ring

/-- Joint continuity of the Mathieu perturbation `(x, v) ↦ mathieuPerturbation q x v`. -/
theorem continuous_mathieuPerturbation (q : ℝ) :
    Continuous (Function.uncurry (mathieuPerturbation q)) := by
  have h0 : Continuous (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
  have hcos : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      2 * q * Real.cos (2 * p.1)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
  have hv0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd
  have hfun : Function.uncurry (mathieuPerturbation q) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        vec2 0 (2 * q * Real.cos (2 * p.1) * p.2 0) :=
    funext fun p ↦ mathieuPerturbation_def q p.1 p.2
  have hz : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      2 * q * Real.cos (2 * p.1) * p.2 0) :=
    hcos.mul hv0
  rw [hfun]
  exact continuous_vec2 h0 hz

/-- Homogeneous seed $\mathbf{y}_0(x) = (\cos x, -\sin x)$ for the $r = 1$ Mathieu equation
with initial conditions $y(0) = 1, z(0) = 0$. -/
noncomputable def mathieuSeed (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos x) (-Real.sin x)

/-- Unfolding lemma for `mathieuSeed`. -/
theorem mathieuSeed_def (x : ℝ) :
    mathieuSeed x = vec2 (Real.cos x) (-Real.sin x) := by
  rfl

@[simp]
theorem mathieuSeed_fst (x : ℝ) : mathieuSeed x 0 = Real.cos x := by
  rfl

@[simp]
theorem mathieuSeed_snd (x : ℝ) : mathieuSeed x 1 = -Real.sin x := by
  rfl

@[simp]
theorem mathieuSeed_zero : mathieuSeed 0 = vec2 1 0 := by
  simp [mathieuSeed_def]

/-- Verification that `mathieuSeed` solves the homogeneous harmonic oscillator system. -/
theorem hasDerivAt_mathieuSeed (x : ℝ) :
    HasDerivAt mathieuSeed (matCLM (harmonicMat 1) (mathieuSeed x)) x := by
  rw [matCLM_harmonicMat_apply, mathieuSeed_fst, mathieuSeed_snd]
  have hfun : mathieuSeed = fun t ↦ vec2 (Real.cos t) (-Real.sin t) :=
    funext mathieuSeed_def
  rw [hfun]
  refine hasDerivAt_vec2_iff.mpr ⟨Real.hasDerivAt_cos x, ?_⟩
  have hneg : (fun t : ℝ ↦ -Real.sin t) = fun t ↦ (-1 : ℝ) * Real.sin t := by
    funext t
    ring
  rw [hneg]
  exact (Real.hasDerivAt_sin x).const_mul (-1 : ℝ)

/-- Continuity of `mathieuSeed`. -/
theorem continuous_mathieuSeed : Continuous mathieuSeed := by
  have hfun : mathieuSeed = fun t ↦ vec2 (Real.cos t) (-Real.sin t) :=
    funext mathieuSeed_def
  rw [hfun]
  exact continuous_vec2 Real.continuous_cos Real.continuous_sin.neg

/-- Product-to-sum identity $2\cos(2t)\sin(x-t) = \sin(t+x) - \sin(3t-x)$. -/
theorem two_mul_cos_two_mul_sin_sub (t x : ℝ) :
    2 * Real.cos (2 * t) * Real.sin (x - t) = Real.sin (t + x) - Real.sin (3 * t - x) := by
  have h := Real.two_mul_sin_mul_cos (x - t) (2 * t)
  have h1 : x - t - 2 * t = -(3 * t - x) := by ring
  have h2 : x - t + 2 * t = t + x := by ring
  rw [h1, h2, Real.sin_neg] at h
  linarith

/-- Product-to-sum identity $2\cos(2t)\cos(x-t) = \cos(t+x) + \cos(3t-x)$. -/
theorem two_mul_cos_two_mul_cos_sub (t x : ℝ) :
    2 * Real.cos (2 * t) * Real.cos (x - t) = Real.cos (t + x) + Real.cos (3 * t - x) := by
  have h := Real.two_mul_cos_mul_cos (2 * t) (x - t)
  have h1 : 2 * t - (x - t) = 3 * t - x := by ring
  have h2 : 2 * t + (x - t) = t + x := by ring
  rw [h1, h2] at h
  linarith

private theorem extendedPicardStep_mathieu_fst (q : ℝ) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed y x 0 =
      Real.cos x + q * ∫ t in (0 : ℝ)..x,
        (Real.sin (t + x) - Real.sin (3 * t - x)) * y t 0 := by
  have hgy : Continuous (fun s ↦ 2 * q * Real.cos (2 * s) * y s 0) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy)
  have hstep := (extendedPicardStep_harmonic_components (fun s u ↦ 2 * q * Real.cos (2 * s) * u)
    (mathieuPerturbation_def q) mathieuSeed y hgy x).1
  rw [mathieuSeed_fst] at hstep
  have h_integrand : (fun s : ℝ ↦ (2 * q * Real.cos (2 * s) * y s 0) * Real.sin (x - s)) =
      fun s ↦ q * ((Real.sin (s + x) - Real.sin (3 * s - x)) * y s 0) := by
    funext s
    calc
      (2 * q * Real.cos (2 * s) * y s 0) * Real.sin (x - s)
          = q * ((2 * Real.cos (2 * s) * Real.sin (x - s)) * y s 0) := by ring
      _ = q * ((Real.sin (s + x) - Real.sin (3 * s - x)) * y s 0) := by
          rw [two_mul_cos_two_mul_sin_sub]
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]

private theorem extendedPicardStep_mathieu_snd (q : ℝ) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed y x 1 =
      -Real.sin x + q * ∫ t in (0 : ℝ)..x,
        (Real.cos (t + x) + Real.cos (3 * t - x)) * y t 0 := by
  have hgy : Continuous (fun s ↦ 2 * q * Real.cos (2 * s) * y s 0) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy)
  have hstep := (extendedPicardStep_harmonic_components (fun s u ↦ 2 * q * Real.cos (2 * s) * u)
    (mathieuPerturbation_def q) mathieuSeed y hgy x).2
  rw [mathieuSeed_snd] at hstep
  have h_integrand : (fun s : ℝ ↦ (2 * q * Real.cos (2 * s) * y s 0) * Real.cos (x - s)) =
      fun s ↦ q * ((Real.cos (s + x) + Real.cos (3 * s - x)) * y s 0) := by
    funext s
    calc
      (2 * q * Real.cos (2 * s) * y s 0) * Real.cos (x - s)
          = q * ((2 * Real.cos (2 * s) * Real.cos (x - s)) * y s 0) := by ring
      _ = q * ((Real.cos (s + x) + Real.cos (3 * s - x)) * y s 0) := by
          rw [two_mul_cos_two_mul_cos_sub]
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]

/-- Exact first-component Duhamel recurrence for the $r = 1$ Mathieu Extended Picard iterate
with parameter $q$. -/
theorem extendedPicardIter_mathieu_fst (q : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed (k + 1) x 0 =
      Real.cos x + q * ∫ t in (0 : ℝ)..x, (Real.sin (t + x) - Real.sin (3 * t - x)) *
        extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed k t 0 := by
  have hk := continuous_extendedPicardIter (harmonicMat 1) (continuous_mathieuPerturbation q) 0
    continuous_mathieuSeed k
  simpa [extendedPicardIter_succ] using extendedPicardStep_mathieu_fst q hk x

/-- Exact second-component Duhamel recurrence for the $r = 1$ Mathieu Extended Picard iterate
with parameter $q$ and $y_k(t)$ in the integrand. -/
theorem extendedPicardIter_mathieu_snd (q : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed (k + 1) x 1 =
      -Real.sin x + q * ∫ t in (0 : ℝ)..x, (Real.cos (t + x) + Real.cos (3 * t - x)) *
        extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed k t 0 := by
  have hk := continuous_extendedPicardIter (harmonicMat 1) (continuous_mathieuPerturbation q) 0
    continuous_mathieuSeed k
  simpa [extendedPicardIter_succ] using extendedPicardStep_mathieu_snd q hk x

/-- Consistency $y'_{k+1}(x) = z_{k+1}(x)$ for the Mathieu Extended Picard iterates. -/
theorem hasDerivAt_mathieuIter_fst (q : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun u ↦ extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed (k + 1) u 0)
      (extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed (k + 1) x 1) x := by
  have h := hasDerivAt_extendedPicardIter (harmonicMat 1) (continuous_mathieuPerturbation q) 0
    hasDerivAt_mathieuSeed k x
  rw [matCLM_harmonicMat_apply, mathieuPerturbation_def] at h
  have h0 := (hasDerivAt_euclidean_fin_two_iff.mp h).1
  simpa using h0

/-- Averaged $L^2$ error functional on an arbitrary interval `[a, b]`. -/
noncomputable def avgL2Error (a b : ℝ) (y_exact y_approx : ℝ → ℝ) : ℝ :=
  (1 / (b - a)) * ∫ x in a..b, (y_exact x - y_approx x) ^ 2

/-- Unfolding lemma for `avgL2Error`. -/
theorem avgL2Error_def (a b : ℝ) (y_exact y_approx : ℝ → ℝ) :
    avgL2Error a b y_exact y_approx =
      (1 / (b - a)) * ∫ x in a..b, (y_exact x - y_approx x) ^ 2 := by
  rfl

/-- Nonnegativity of `avgL2Error` whenever `a ≤ b`. -/
theorem avgL2Error_nonneg {a b : ℝ} (hab : a ≤ b) (y_exact y_approx : ℝ → ℝ) :
    0 ≤ avgL2Error a b y_exact y_approx := by
  rw [avgL2Error_def]
  have hpre : 0 ≤ 1 / (b - a) := one_div_nonneg.mpr (sub_nonneg.mpr hab)
  have hint : 0 ≤ ∫ x in a..b, (y_exact x - y_approx x) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun x ↦ sq_nonneg _
  exact mul_nonneg hpre hint

/-- Averaged $L^2$ error functional on $[0, 2\pi]$. -/
noncomputable def L2Error (y_exact y_approx : ℝ → ℝ) : ℝ :=
  avgL2Error 0 (2 * Real.pi) y_exact y_approx

/-- Unfolding lemma for `L2Error`. -/
theorem L2Error_def (y_exact y_approx : ℝ → ℝ) :
    L2Error y_exact y_approx =
      (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (y_exact x - y_approx x) ^ 2 := by
  simp [L2Error, avgL2Error_def]

/-- Nonnegativity of `L2Error`. -/
theorem L2Error_nonneg (y_exact y_approx : ℝ → ℝ) : 0 ≤ L2Error y_exact y_approx :=
  avgL2Error_nonneg (by positivity [Real.pi_pos]) y_exact y_approx

/-- Homogeneous seed for the eigenvalue Mathieu system $y' = z, z' = -ry$ with $r > 0$ and
initial condition $(y(0), z(0)) = (0, 1)$. -/
noncomputable def mathieuEigenSeed (r x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.sin (Real.sqrt r * x) / Real.sqrt r) (Real.cos (Real.sqrt r * x))

/-- Unfolding lemma for `mathieuEigenSeed`. -/
theorem mathieuEigenSeed_def (r x : ℝ) :
    mathieuEigenSeed r x =
      vec2 (Real.sin (Real.sqrt r * x) / Real.sqrt r) (Real.cos (Real.sqrt r * x)) := by
  rfl

@[simp]
theorem mathieuEigenSeed_zero (r : ℝ) : mathieuEigenSeed r 0 = vec2 0 1 := by
  simp [mathieuEigenSeed_def]

/-- Verification that `mathieuEigenSeed r` solves $y' = z, z' = -ry$ whenever $r > 0$. -/
theorem hasDerivAt_mathieuEigenSeed {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (mathieuEigenSeed r) (matCLM (harmonicMat r) (mathieuEigenSeed r x)) x := by
  have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hrhs : matCLM (harmonicMat r) (mathieuEigenSeed r x) =
      vec2 (Real.cos (Real.sqrt r * x)) (-r * (Real.sin (Real.sqrt r * x) / Real.sqrt r)) := by
    rw [matCLM_harmonicMat_apply, mathieuEigenSeed_def, vec2_fst, vec2_snd]
  have hfun : mathieuEigenSeed r =
      fun t ↦ vec2 (Real.sin (Real.sqrt r * t) / Real.sqrt r) (Real.cos (Real.sqrt r * t)) :=
    funext (mathieuEigenSeed_def r)
  rw [hrhs, hfun]
  refine hasDerivAt_vec2_iff.mpr ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun t ↦ Real.sqrt r * t) (Real.sqrt r) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt r)
    have hsin := (Real.hasDerivAt_sin (Real.sqrt r * x)).comp x hlin
    exact (hsin.div_const (Real.sqrt r)).congr_deriv (mul_div_cancel_right₀ _ hsqrt_ne)
  · have hlin : HasDerivAt (fun t ↦ Real.sqrt r * t) (Real.sqrt r) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt r)
    have hcos := (Real.hasDerivAt_cos (Real.sqrt r * x)).comp x hlin
    refine hcos.congr_deriv ?_
    calc
      -Real.sin (Real.sqrt r * x) * Real.sqrt r
          = -(Real.sqrt r * Real.sqrt r) * (Real.sin (Real.sqrt r * x) / Real.sqrt r) := by
            field_simp [hsqrt_ne]
      _ = -r * (Real.sin (Real.sqrt r * x) / Real.sqrt r) := by rw [hsq]

/-- Extended Picard iteration for the Mathieu eigenvalue problem with general $r > 0$,
representing $y'_k = z_k, z'_k = -r y_k + 2q\cos(2x) y_{k-1}$ with $(y_k(0), z_k(0)) = (0, 1)$. -/
noncomputable def mathieuEigenIter (r q : ℝ) : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
  extendedPicardIter (harmonicMat r) (mathieuPerturbation q) 0 (mathieuEigenSeed r)

/-- Unfolding lemma for `mathieuEigenIter`. -/
theorem mathieuEigenIter_def (r q : ℝ) :
    mathieuEigenIter r q =
      extendedPicardIter (harmonicMat r) (mathieuPerturbation q) 0 (mathieuEigenSeed r) := by
  rfl

@[simp]
theorem mathieuEigenIter_at_zero (r q : ℝ) (k : ℕ) :
    mathieuEigenIter r q k 0 = vec2 0 1 := by
  rw [mathieuEigenIter_def, extendedPicardIter_at_left, mathieuEigenSeed_zero]

/-- Each iterate `mathieuEigenIter r q (k + 1)` satisfies the inhomogeneous system
$y'_{k+1} = z_{k+1},\; z'_{k+1} = -r y_{k+1} + 2q\cos(2x) y_k$. -/
theorem hasDerivAt_mathieuEigenIter {r : ℝ} (hr : 0 < r) (q : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (mathieuEigenIter r q (k + 1))
      (vec2 (mathieuEigenIter r q (k + 1) x 1)
        (-r * mathieuEigenIter r q (k + 1) x 0 +
          2 * q * Real.cos (2 * x) * mathieuEigenIter r q k x 0)) x := by
  have h := hasDerivAt_extendedPicardIter (harmonicMat r) (continuous_mathieuPerturbation q) 0
    (hasDerivAt_mathieuEigenSeed hr) k x
  rw [mathieuEigenIter_def]
  convert h using 1
  rw [matCLM_harmonicMat_apply, mathieuPerturbation_def]
  ext i
  fin_cases i <;> simp

/-! ### Section 3.2: Quintic Duffing Equation -/

/-- Right-hand side of the 2D quintic Duffing system $y'(x) = z(x),\; z'(x) = -y(x) - a\,y(x)^5$. -/
noncomputable def quinticDuffingRHS (a_param : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (v 1) (-v 0 - a_param * (v 0) ^ 5)

/-- Unfolding lemma for `quinticDuffingRHS`. -/
theorem quinticDuffingRHS_def (a_param : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    quinticDuffingRHS a_param v = vec2 (v 1) (-v 0 - a_param * (v 0) ^ 5) := by
  rfl

/-- Equivalence between the scalar quintic Duffing ODE $y'' + y + a y^5 = 0$ and the 2D system. -/
theorem quinticDuffing_ode_iff_system (a_param : ℝ) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y)) :
    (∀ x : ℝ, deriv (deriv y) x + y x + a_param * (y x) ^ 5 = 0) ↔
      ∀ x : ℝ, HasDerivAt (fun t ↦ vec2 (y t) (deriv y t))
        (quinticDuffingRHS a_param (vec2 (y x) (deriv y x))) x := by
  constructor
  · intro hode x
    rw [quinticDuffingRHS_def, vec2_fst, vec2_snd]
    refine hasDerivAt_vec2_iff.mpr ⟨(hy x).hasDerivAt, ?_⟩
    have hd : deriv (deriv y) x = -y x - a_param * (y x) ^ 5 := by
      linarith [hode x]
    rw [← hd]
    exact (hy' x).hasDerivAt
  · intro hsys x
    have h := (hasDerivAt_vec2_iff.mp (by
      simpa [quinticDuffingRHS_def] using hsys x)).2
    linarith [h.deriv]

/-- Nonlinear perturbation term for the quintic Duffing equation:
$\mathbf{G}(x, (y, z)) = (0, -a\,y^5)$. -/
noncomputable def quinticDuffingPerturbation (a_param : ℝ) (_x : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 0 (-a_param * (v 0) ^ 5)

/-- Unfolding lemma for `quinticDuffingPerturbation`. -/
theorem quinticDuffingPerturbation_def (a_param x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    quinticDuffingPerturbation a_param x v = vec2 0 (-a_param * (v 0) ^ 5) := by
  rfl

/-- Splitting identity for the quintic Duffing system with $A = \mathrm{harmonicMat}(1)$. -/
theorem quinticDuffing_splitting (a_param x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matCLM (harmonicMat 1) v + quinticDuffingPerturbation a_param x v =
      quinticDuffingRHS a_param v := by
  rw [matCLM_harmonicMat_apply, quinticDuffingPerturbation_def, quinticDuffingRHS_def]
  ext i
  fin_cases i
  · simp
  · simp
    ring

/-- Joint continuity of `quinticDuffingPerturbation`. -/
theorem continuous_quinticDuffingPerturbation (a_param : ℝ) :
    Continuous (Function.uncurry (quinticDuffingPerturbation a_param)) := by
  have h0 : Continuous (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
  have hv0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd
  have hv5 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.2 0) ^ 5) := hv0.pow 5
  have hfun : Function.uncurry (quinticDuffingPerturbation a_param) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (-a_param * (p.2 0) ^ 5) :=
    funext fun p ↦ quinticDuffingPerturbation_def a_param p.1 p.2
  have hz : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -a_param * (p.2 0) ^ 5) :=
    continuous_const.mul hv5
  rw [hfun]
  exact continuous_vec2 h0 hz

/-- Homogeneous seed for the quintic Duffing equation with $y(0) = 1, y'(0) = 0$. -/
noncomputable def duffingSeed : ℝ → EuclideanSpace ℝ (Fin 2) :=
  mathieuSeed

/-- Unfolding lemma for `duffingSeed`. -/
theorem duffingSeed_def : duffingSeed = mathieuSeed := by
  rfl

private theorem extendedPicardStep_duffing_fst (a_param : ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed y x 0 =
      Real.cos x + a_param * ∫ t in (0 : ℝ)..x, (y t 0) ^ 5 * Real.sin (t - x) := by
  have hgy : Continuous (fun s ↦ -a_param * (y s 0) ^ 5) :=
    continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy).pow 5)
  have hstep := (extendedPicardStep_harmonic_components (fun _ u ↦ -a_param * u ^ 5)
    (quinticDuffingPerturbation_def a_param) mathieuSeed y hgy x).1
  rw [mathieuSeed_fst] at hstep
  have h_integrand : (fun s : ℝ ↦ (-a_param * (y s 0) ^ 5) * Real.sin (x - s)) =
      fun s ↦ a_param * ((y s 0) ^ 5 * Real.sin (s - x)) := by
    funext s
    have hsin : Real.sin (s - x) = -Real.sin (x - s) := by
      have h : s - x = -(x - s) := by ring
      rw [h, Real.sin_neg]
    rw [hsin]
    ring
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]

private theorem extendedPicardStep_duffing_snd (a_param : ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed y x 1 =
      -Real.sin x - a_param * ∫ t in (0 : ℝ)..x, (y t 0) ^ 5 * Real.cos (t - x) := by
  have hgy : Continuous (fun s ↦ -a_param * (y s 0) ^ 5) :=
    continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy).pow 5)
  have hstep := (extendedPicardStep_harmonic_components (fun _ u ↦ -a_param * u ^ 5)
    (quinticDuffingPerturbation_def a_param) mathieuSeed y hgy x).2
  rw [mathieuSeed_snd] at hstep
  have h_integrand : (fun s : ℝ ↦ (-a_param * (y s 0) ^ 5) * Real.cos (x - s)) =
      fun s ↦ (-a_param) * ((y s 0) ^ 5 * Real.cos (s - x)) := by
    funext s
    have hcos : Real.cos (s - x) = Real.cos (x - s) := by
      have h : s - x = -(x - s) := by ring
      rw [h, Real.cos_neg]
    rw [hcos]
    ring
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]
  ring

/-- Exact first-component Duhamel recurrence for the quintic Duffing Extended Picard iterate:
$y_{k+1}(x) = \cos x + a \int_0^x y_k(t)^5 \sin(t - x)\,dt$. -/
theorem extendedPicardIter_duffing_fst (a_param : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed
        (k + 1) x 0 =
      Real.cos x + a_param * ∫ t in (0 : ℝ)..x,
        (extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed
          k t 0) ^ 5 * Real.sin (t - x) := by
  have hk := continuous_extendedPicardIter (harmonicMat 1)
    (continuous_quinticDuffingPerturbation a_param) 0 continuous_mathieuSeed k
  simpa [extendedPicardIter_succ] using extendedPicardStep_duffing_fst a_param hk x

/-- Exact second-component Duhamel recurrence for the quintic Duffing Extended Picard iterate:
$z_{k+1}(x) = -\sin x - a \int_0^x y_k(t)^5 \cos(t - x)\,dt$. -/
theorem extendedPicardIter_duffing_snd (a_param : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed
        (k + 1) x 1 =
      -Real.sin x - a_param * ∫ t in (0 : ℝ)..x,
        (extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0 mathieuSeed
          k t 0) ^ 5 * Real.cos (t - x) := by
  have hk := continuous_extendedPicardIter (harmonicMat 1)
    (continuous_quinticDuffingPerturbation a_param) 0 continuous_mathieuSeed k
  simpa [extendedPicardIter_succ] using extendedPicardStep_duffing_snd a_param hk x

/-- Consistency $y'_{k+1}(x) = z_{k+1}(x)$ for all quintic Duffing Extended Picard iterates. -/
theorem hasDerivAt_duffingIter_fst (a_param : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun u ↦ extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0
        mathieuSeed (k + 1) u 0)
      (extendedPicardIter (harmonicMat 1) (quinticDuffingPerturbation a_param) 0
        mathieuSeed (k + 1) x 1) x := by
  have h := hasDerivAt_extendedPicardIter (harmonicMat 1)
    (continuous_quinticDuffingPerturbation a_param) 0 hasDerivAt_mathieuSeed k x
  rw [matCLM_harmonicMat_apply, quinticDuffingPerturbation_def] at h
  have h0 := (hasDerivAt_euclidean_fin_two_iff.mp h).1
  simpa using h0

/-! ### Section 3.3: The Bratu Equation -/

/-- Exact Bratu boundary-value solution
$w(x) = -2\ln\left(\frac{\cosh(\frac{1}{2}(x - \frac{1}{2})\theta)}{\cosh(\theta / 4)}\right)$. -/
noncomputable def bratuExact (θ x : ℝ) : ℝ :=
  -2 * Real.log (Real.cosh ((1 / 2) * (x - 1 / 2) * θ) / Real.cosh (θ / 4))

/-- Unfolding lemma for `bratuExact`. -/
theorem bratuExact_def (θ x : ℝ) :
    bratuExact θ x =
      -2 * Real.log (Real.cosh ((1 / 2) * (x - 1 / 2) * θ) / Real.cosh (θ / 4)) := by
  rfl

/-- Left Dirichlet boundary condition $w(0) = 0$ for `bratuExact`. -/
theorem bratuExact_zero (θ : ℝ) : bratuExact θ 0 = 0 := by
  have harg : (1 / 2 : ℝ) * (0 - 1 / 2) * θ = -(θ / 4) := by ring
  rw [bratuExact_def, harg, Real.cosh_neg, div_self (Real.cosh_pos _).ne', Real.log_one, mul_zero]

/-- Right Dirichlet boundary condition $w(1) = 0$ for `bratuExact`. -/
theorem bratuExact_one (θ : ℝ) : bratuExact θ 1 = 0 := by
  have harg : (1 / 2 : ℝ) * (1 - 1 / 2) * θ = θ / 4 := by ring
  rw [bratuExact_def, harg, div_self (Real.cosh_pos _).ne', Real.log_one, mul_zero]

/-- Exact first derivative of `bratuExact θ` at every `x : ℝ`. -/
theorem hasDerivAt_bratuExact (θ x : ℝ) :
    HasDerivAt (bratuExact θ)
      (-θ * Real.sinh ((1 / 2) * (x - 1 / 2) * θ) / Real.cosh ((1 / 2) * (x - 1 / 2) * θ)) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t - 1 / 2) * θ) ((1 / 2) * θ) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - (1 / 2 : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const (1 / 2)
    exact ((hsub.const_mul (1 / 2 : ℝ)).mul_const θ).congr_deriv (by ring)
  have hdiv := hu.cosh.div_const (Real.cosh (θ / 4))
  have hpos : Real.cosh ((1 / 2) * (x - 1 / 2) * θ) / Real.cosh (θ / 4) ≠ 0 :=
    div_ne_zero (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
  have hscale := (hdiv.log hpos).const_mul (-2 : ℝ)
  have hfun : bratuExact θ = fun t ↦
      -2 * Real.log (Real.cosh ((1 / 2) * (t - 1 / 2) * θ) / Real.cosh (θ / 4)) :=
    funext (bratuExact_def θ)
  rw [hfun]
  refine hscale.congr_deriv ?_
  have hcne : Real.cosh (θ / 4) ≠ 0 := (Real.cosh_pos _).ne'
  have hune : Real.cosh ((1 / 2) * (x - 1 / 2) * θ) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hcne, hune]

/-- Differentiability of `bratuExact θ` everywhere on `ℝ`. -/
theorem differentiable_bratuExact (θ : ℝ) : Differentiable ℝ (bratuExact θ) :=
  fun x ↦ (hasDerivAt_bratuExact θ x).differentiableAt

/-- Exact second derivative of `bratuExact θ` at every `x : ℝ`. -/
theorem hasDerivAt_deriv_bratuExact (θ x : ℝ) :
    HasDerivAt (deriv (bratuExact θ))
      (-(θ ^ 2 / 2) / Real.cosh ((1 / 2) * (x - 1 / 2) * θ) ^ 2) x := by
  have hderiv_eq : deriv (bratuExact θ) = fun t ↦
      -θ * Real.sinh ((1 / 2) * (t - 1 / 2) * θ) / Real.cosh ((1 / 2) * (t - 1 / 2) * θ) :=
    funext fun t ↦ (hasDerivAt_bratuExact θ t).deriv
  rw [hderiv_eq]
  have hu : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t - 1 / 2) * θ) ((1 / 2) * θ) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - (1 / 2 : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const (1 / 2)
    exact ((hsub.const_mul (1 / 2 : ℝ)).mul_const θ).congr_deriv (by ring)
  have hq := (hu.sinh.const_mul (-θ)).div hu.cosh (Real.cosh_pos _).ne'
  refine hq.congr_deriv ?_
  set u := (1 / 2 : ℝ) * (x - 1 / 2) * θ
  have hcne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hhyp : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  rw [div_eq_div_iff (pow_ne_zero 2 hcne) (pow_ne_zero 2 hcne)]
  linear_combination -(θ ^ 2 / 2) * Real.cosh u ^ 2 * hhyp

/-- Twice differentiability of `bratuExact θ` everywhere on `ℝ`. -/
theorem differentiable_deriv_bratuExact (θ : ℝ) : Differentiable ℝ (deriv (bratuExact θ)) :=
  fun x ↦ (hasDerivAt_deriv_bratuExact θ x).differentiableAt

/-- Verification that `bratuExact θ` satisfies the Bratu differential equation
$w''(x) + \alpha e^{w(x)} = 0$ for all $x \in \mathbb{R}$ whenever $\alpha > 0$ and
$\theta = \sqrt{2\alpha}\cosh(\theta/4)$. -/
theorem bratuExact_second_deriv {α θ : ℝ} (hα : 0 < α)
    (hθ : θ = Real.sqrt (2 * α) * Real.cosh (θ / 4)) (x : ℝ) :
    deriv (deriv (bratuExact θ)) x + α * Real.exp (bratuExact θ x) = 0 := by
  have hd2 := (hasDerivAt_deriv_bratuExact θ x).deriv
  set u := Real.cosh ((1 / 2) * (x - 1 / 2) * θ)
  set c := Real.cosh (θ / 4)
  have hu_pos : 0 < u := Real.cosh_pos _
  have hc_pos : 0 < c := Real.cosh_pos _
  have hexp_w : Real.exp (bratuExact θ x) = c ^ 2 / u ^ 2 := by
    have hlog_eq : bratuExact θ x = -(Real.log (u / c) + Real.log (u / c)) := by
      rw [bratuExact_def]
      ring
    rw [hlog_eq, Real.exp_neg, Real.exp_add, Real.exp_log (div_pos hu_pos hc_pos)]
    field_simp [hu_pos.ne', hc_pos.ne']
  have hθ_sq : θ ^ 2 = 2 * α * c ^ 2 := by
    have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
    calc
      θ ^ 2 = (Real.sqrt (2 * α) * c) ^ 2 := by rw [hθ]
      _ = Real.sqrt (2 * α) ^ 2 * c ^ 2 := by ring
      _ = 2 * α * c ^ 2 := by rw [hsq]
  rw [hd2, hexp_w, hθ_sq]
  field_simp [hu_pos.ne']
  ring

/-- Derivative of the implicit parameter map $\theta \mapsto \theta / \cosh(\theta / 4)$. -/
theorem hasDerivAt_bratuParamMap (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.cosh (t / 4))
      ((Real.cosh (θ / 4) - (θ / 4) * Real.sinh (θ / 4)) / Real.cosh (θ / 4) ^ 2) θ := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id θ
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) θ := (hasDerivAt_id θ).div_const 4
  have hq := hid.div hlin.cosh (Real.cosh_pos _).ne'
  refine hq.congr_deriv ?_
  ring

/-- Critical parameter relation for the Bratu BVP: if
$\theta = \sqrt{2\alpha_c}\cosh(\theta/4)$ and $\theta$ is a critical point of
$t \mapsto t / \cosh(t/4)$, then $4 = \sqrt{2\alpha_c}\sinh(\theta/4)$. -/
theorem bratu_critical_param {α_c θ : ℝ}
    (hθ : θ = Real.sqrt (2 * α_c) * Real.cosh (θ / 4))
    (hcrit : deriv (fun t : ℝ ↦ t / Real.cosh (t / 4)) θ = 0) :
    4 = Real.sqrt (2 * α_c) * Real.sinh (θ / 4) := by
  have hc_pos : 0 < Real.cosh (θ / 4) := Real.cosh_pos _
  have hd := (hasDerivAt_bratuParamMap θ).deriv
  rw [hcrit] at hd
  have hnum : Real.cosh (θ / 4) - (θ / 4) * Real.sinh (θ / 4) = 0 := by
    have hsq_ne : Real.cosh (θ / 4) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
    exact (div_eq_zero_iff.mp hd.symm).resolve_right hsq_ne
  have hnum' :
      Real.cosh (θ / 4) - (Real.sqrt (2 * α_c) * Real.cosh (θ / 4) / 4) * Real.sinh (θ / 4) =
        0 := by
    rw [← hθ]
    exact hnum
  have hcancel : Real.cosh (θ / 4) * (4 - Real.sqrt (2 * α_c) * Real.sinh (θ / 4)) = 0 := by
    linarith
  have hfac := (mul_eq_zero.mp hcancel).resolve_left hc_pos.ne'
  linarith

/-- Positivity of $\alpha_c$ and $\theta$ at a critical point of the Bratu parameter map. -/
theorem bratu_critical_pos {α_c θ : ℝ}
    (hθ : θ = Real.sqrt (2 * α_c) * Real.cosh (θ / 4))
    (hcrit : deriv (fun t : ℝ ↦ t / Real.cosh (t / 4)) θ = 0) :
    0 < α_c ∧ 0 < θ := by
  have heq := bratu_critical_param hθ hcrit
  have hsqrt_ne : Real.sqrt (2 * α_c) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heq
    norm_num at heq
  have hsqrt_pos : 0 < Real.sqrt (2 * α_c) := (Real.sqrt_nonneg _).lt_of_ne' hsqrt_ne
  have hα : 0 < α_c := by linarith [Real.sqrt_pos.mp hsqrt_pos]
  have hθ_pos : 0 < θ := by
    rw [hθ]
    exact mul_pos hsqrt_pos (Real.cosh_pos _)
  exact ⟨hα, hθ_pos⟩

/-- Right-hand side of the quadratic Taylor-approximated Bratu system
$y' = z,\; z' = -\alpha(1 + y + \frac{1}{2}y^2)$. -/
noncomputable def bratuQuadRHS (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (v 1) (-α * (1 + v 0 + (1 / 2) * (v 0) ^ 2))

/-- Unfolding lemma for `bratuQuadRHS`. -/
theorem bratuQuadRHS_def (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    bratuQuadRHS α v = vec2 (v 1) (-α * (1 + v 0 + (1 / 2) * (v 0) ^ 2)) := by
  rfl

/-- Equivalence between the quadratic Bratu ODE $y'' = -\alpha(1 + y + \frac{1}{2}y^2)$
and the 2D first-order system. -/
theorem bratuQuad_ode_iff_system (α : ℝ) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y)) :
    (∀ x : ℝ, deriv (deriv y) x = -α * (1 + y x + (1 / 2) * (y x) ^ 2)) ↔
      ∀ x : ℝ, HasDerivAt (fun t ↦ vec2 (y t) (deriv y t))
        (bratuQuadRHS α (vec2 (y x) (deriv y x))) x := by
  constructor
  · intro hode x
    rw [bratuQuadRHS_def, vec2_fst, vec2_snd]
    refine hasDerivAt_vec2_iff.mpr ⟨(hy x).hasDerivAt, ?_⟩
    rw [← hode x]
    exact (hy' x).hasDerivAt
  · intro hsys x
    have h := (hasDerivAt_vec2_iff.mp (by
      simpa [bratuQuadRHS_def] using hsys x)).2
    linarith [h.deriv]

/-- Nonlinear perturbation term for the quadratic Bratu equation at $\alpha = 1$:
$\mathbf{G}(x, (y, z)) = (0, -1 - \frac{1}{2} y^2)$. -/
noncomputable def bratuQuadPerturbation (_x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 0 (-1 - (1 / 2) * (v 0) ^ 2)

/-- Unfolding lemma for `bratuQuadPerturbation`. -/
theorem bratuQuadPerturbation_def (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    bratuQuadPerturbation x v = vec2 0 (-1 - (1 / 2) * (v 0) ^ 2) := by
  rfl

/-- Splitting identity for the $\alpha = 1$ quadratic Bratu system with
$A = \mathrm{harmonicMat}(1)$. -/
theorem bratuQuad_splitting (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matCLM (harmonicMat 1) v + bratuQuadPerturbation x v = bratuQuadRHS 1 v := by
  rw [matCLM_harmonicMat_apply, bratuQuadPerturbation_def, bratuQuadRHS_def]
  ext i
  fin_cases i
  · simp
  · simp
    ring

/-- Joint continuity of `bratuQuadPerturbation`. -/
theorem continuous_bratuQuadPerturbation :
    Continuous (Function.uncurry bratuQuadPerturbation) := by
  have h0 : Continuous (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
  have hv0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd
  have hv2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.2 0) ^ 2) := hv0.pow 2
  have hfun : Function.uncurry bratuQuadPerturbation =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (-1 - (1 / 2) * (p.2 0) ^ 2) :=
    funext fun p ↦ bratuQuadPerturbation_def p.1 p.2
  have hz : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -1 - (1 / 2) * (p.2 0) ^ 2) :=
    continuous_const.sub (continuous_const.mul hv2)
  rw [hfun]
  exact continuous_vec2 h0 hz

/-- Homogeneous seed $\mathbf{y}_0(x) = (u \sin x, u \cos x)$ satisfying $y_0(0) = 0, z_0(0) = u$
and $y_0' = z_0, z_0' = -y_0$. -/
noncomputable def bratuHomSeed (u x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (u * Real.sin x) (u * Real.cos x)

/-- Unfolding lemma for `bratuHomSeed`. -/
theorem bratuHomSeed_def (u x : ℝ) :
    bratuHomSeed u x = vec2 (u * Real.sin x) (u * Real.cos x) := by
  rfl

@[simp]
theorem bratuHomSeed_fst (u x : ℝ) : bratuHomSeed u x 0 = u * Real.sin x := by
  rfl

@[simp]
theorem bratuHomSeed_snd (u x : ℝ) : bratuHomSeed u x 1 = u * Real.cos x := by
  rfl

@[simp]
theorem bratuHomSeed_zero (u : ℝ) : bratuHomSeed u 0 = vec2 0 u := by
  simp [bratuHomSeed_def]

/-- Verification that `bratuHomSeed u` solves the homogeneous harmonic oscillator system. -/
theorem hasDerivAt_bratuHomSeed (u x : ℝ) :
    HasDerivAt (bratuHomSeed u) (matCLM (harmonicMat 1) (bratuHomSeed u x)) x := by
  rw [matCLM_harmonicMat_apply, bratuHomSeed_fst, bratuHomSeed_snd]
  have hfun : bratuHomSeed u = fun t ↦ vec2 (u * Real.sin t) (u * Real.cos t) :=
    funext (bratuHomSeed_def u)
  rw [hfun]
  refine hasDerivAt_vec2_iff.mpr ⟨(Real.hasDerivAt_sin x).const_mul u, ?_⟩
  convert (Real.hasDerivAt_cos x).const_mul u using 1
  ring

/-- Continuity of `bratuHomSeed u`. -/
theorem continuous_bratuHomSeed (u : ℝ) : Continuous (bratuHomSeed u) := by
  have hfun : bratuHomSeed u = fun t ↦ vec2 (u * Real.sin t) (u * Real.cos t) :=
    funext (bratuHomSeed_def u)
  rw [hfun]
  exact continuous_vec2 (continuous_const.mul Real.continuous_sin)
    (continuous_const.mul Real.continuous_cos)

/-- Exact first-component Duhamel formula for one Extended Picard step of the quadratic Bratu
equation starting from a continuous iterate `y`. -/
theorem extendedPicardStep_bratuQuad_fst (u : ℝ) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) y x 0 =
      u * Real.sin x + (1 / 2) * ∫ t in (0 : ℝ)..x, (2 + (y t 0) ^ 2) * Real.sin (t - x) := by
  have hgy : Continuous (fun s ↦ -1 - (1 / 2) * (y s 0) ^ 2) :=
    continuous_const.sub (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy).pow 2))
  have hstep := (extendedPicardStep_harmonic_components (fun _ v ↦ -1 - (1 / 2) * v ^ 2)
    bratuQuadPerturbation_def (bratuHomSeed u) y hgy x).1
  rw [bratuHomSeed_fst] at hstep
  have h_integrand : (fun s : ℝ ↦ (-1 - (1 / 2) * (y s 0) ^ 2) * Real.sin (x - s)) =
      fun s ↦ (1 / 2 : ℝ) * ((2 + (y s 0) ^ 2) * Real.sin (s - x)) := by
    funext s
    have hsin : Real.sin (s - x) = -Real.sin (x - s) := by
      have h : s - x = -(x - s) := by ring
      rw [h, Real.sin_neg]
    rw [hsin]
    ring
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]

/-- Exact second-component Duhamel formula for one Extended Picard step of the quadratic Bratu
equation starting from a continuous iterate `y`. -/
theorem extendedPicardStep_bratuQuad_snd (u : ℝ) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : Continuous y) (x : ℝ) :
    extendedPicardStep (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) y x 1 =
      u * Real.cos x - (1 / 2) * ∫ t in (0 : ℝ)..x, (2 + (y t 0) ^ 2) * Real.cos (t - x) := by
  have hgy : Continuous (fun s ↦ -1 - (1 / 2) * (y s 0) ^ 2) :=
    continuous_const.sub (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hy).pow 2))
  have hstep := (extendedPicardStep_harmonic_components (fun _ v ↦ -1 - (1 / 2) * v ^ 2)
    bratuQuadPerturbation_def (bratuHomSeed u) y hgy x).2
  rw [bratuHomSeed_snd] at hstep
  have h_integrand : (fun s : ℝ ↦ (-1 - (1 / 2) * (y s 0) ^ 2) * Real.cos (x - s)) =
      fun s ↦ (-(1 / 2 : ℝ)) * ((2 + (y s 0) ^ 2) * Real.cos (s - x)) := by
    funext s
    have hcos : Real.cos (s - x) = Real.cos (x - s) := by
      have h : s - x = -(x - s) := by ring
      rw [h, Real.cos_neg]
    rw [hcos]
    ring
  rw [hstep, h_integrand, intervalIntegral.integral_const_mul]
  ring

/-- Exact first-component Duhamel recurrence for the quadratic Bratu Extended Picard iterates. -/
theorem extendedPicardIter_bratuQuad_fst (u : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) (k + 1) x 0 =
      u * Real.sin x + (1 / 2) * ∫ t in (0 : ℝ)..x,
        (2 + (extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0
          (bratuHomSeed u) k t 0) ^ 2) * Real.sin (t - x) := by
  have hk := continuous_extendedPicardIter (harmonicMat 1) continuous_bratuQuadPerturbation 0
    (continuous_bratuHomSeed u) k
  simpa [extendedPicardIter_succ] using extendedPicardStep_bratuQuad_fst u hk x

/-- Exact second-component Duhamel recurrence for the quadratic Bratu Extended Picard iterates. -/
theorem extendedPicardIter_bratuQuad_snd (u : ℝ) (k : ℕ) (x : ℝ) :
    extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) (k + 1) x 1 =
      u * Real.cos x - (1 / 2) * ∫ t in (0 : ℝ)..x,
        (2 + (extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0
          (bratuHomSeed u) k t 0) ^ 2) * Real.cos (t - x) := by
  have hk := continuous_extendedPicardIter (harmonicMat 1) continuous_bratuQuadPerturbation 0
    (continuous_bratuHomSeed u) k
  simpa [extendedPicardIter_succ] using extendedPicardStep_bratuQuad_snd u hk x

/-- Corrected differential recurrence for the quadratic Bratu Extended Picard iterates:
$y'_{k+1}(x) = z_{k+1}(x)$ and $z'_{k+1}(x) = -1 - y_{k+1}(x) - \frac{1}{2} y_k(x)^2$. -/
theorem hasDerivAt_bratuQuadIter (u : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt
      (extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) (k + 1))
      (vec2
        (extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed u) (k + 1) x 1)
        (-1 - extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0
            (bratuHomSeed u) (k + 1) x 0 -
          (1 / 2) * (extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0
            (bratuHomSeed u) k x 0) ^ 2)) x := by
  have h := hasDerivAt_extendedPicardIter (harmonicMat 1) continuous_bratuQuadPerturbation 0
    (hasDerivAt_bratuHomSeed u) k x
  convert h using 1
  rw [matCLM_harmonicMat_apply, bratuQuadPerturbation_def]
  ext i
  fin_cases i
  · simp
  · simp
    ring

end Papers.arxiv_2503_02856
