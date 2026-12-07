module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Periodic Cubic Nonlinear Schrödinger Benchmark and Repaired Discrete Hamiltonian

Formalization of Section 5 Example 5.3 (`\label{ex:schro}`, lines 1813–1968) of Yongsheng Chen,
Wei Guo,
Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic
Neural Networks* (`arXiv:2508.11911`, `ex_article.tex`) under
standard Lean axioms.

## Main declarations

- **Continuous focusing cubic NLS**: `Papers.arxiv_2508_11911.schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.norm_schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.schrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.schrodinger_complex_iff_canonical`,
  `Papers.arxiv_2508_11911.monochromaticWave_solves_schrodinger`.
- **Periodic finite-difference Laplacian & cubic nonlinearity**:
  `Papers.arxiv_2508_11911.periodicNext`, `Papers.arxiv_2508_11911.periodicPrev`,
  `Papers.arxiv_2508_11911.periodicShiftPerm`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix_apply_of_three_le`,
  `Papers.arxiv_2508_11911.isSymm_periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.dotProduct_periodicLaplacianMatrix_mulVec`,
  `Papers.arxiv_2508_11911.dotProduct_periodicLaplacianMatrix_mulVec_nonpos`,
  `Papers.arxiv_2508_11911.schrodingerCubicG`.
- **Printed vs. repaired discrete NLS Hamiltonian & discrete mass conservation**:
  `Papers.arxiv_2508_11911.printedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.not_printedSchrodingerDiscreteHamiltonian_generates_ode`,
  `Papers.arxiv_2508_11911.repairedSchrodingerMatrixL`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian_quadratic_eq`,
  `Papers.arxiv_2508_11911.gradient_repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass`,
  `Papers.arxiv_2508_11911.inner_gradient_discreteSchrodingerMass_ode`,
  `Papers.arxiv_2508_11911.poissonBracket_discreteSchrodingerMass_repairedSchrodinger`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass_conserved`.

## Source correspondence

- Lines 1813–1865: `Papers.arxiv_2508_11911.schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.schrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.schrodinger_complex_iff_canonical`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.schrodingerCubicG`,
  `Papers.arxiv_2508_11911.printedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass`.

## Formalization Notes

- **Printed discrete NLS Hamiltonian (`\label{eq:schro-ham-discre}`, lines 1842–1865)**: The
  printed formula writes quartic terms `(q_{i-1} q_i - q_i^2)^2`, omits the kinetic factor `-1 / 2`,
  replaces `(ε / 4)(p_i^2 + q_i^2)^2` by quadratic `(ε / 4)(p_i^2 + q_i^2)`, and multiplies by
  `Δx` (refuted in
  `Papers.arxiv_2508_11911.not_printedSchrodingerDiscreteHamiltonian_generates_ode` and
  repaired in `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`).
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix MeasureTheory Metric Set
open scoped Gradient Interval RealInnerProductSpace Topology

/-! ### One-dimensional periodic cubic nonlinear Schrödinger equation -/

section NonlinearSchrodinger
private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]; simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm v (Matrix.toEuclideanLin A u),
    inner_toEuclideanLin_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    hA.eq]
private lemma hasGradientAt_quadraticForm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin A y⟫_ℝ)
      (Matrix.toEuclideanLin A x) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).const_mul (1 / 2)).congr_fderiv ?_
  ext v
  have hsym : ⟪x, L v⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := inner_toEuclideanLin_symm hA x v
  have hcomm : ⟪v, L x⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := real_inner_comm (L x) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, toDual_apply_apply]
  linarith
/-- Solitary-wave initial profile `(√2 / cosh(x - x₀)) exp(i c (x - x₀) / x)`. -/
noncomputable def schrodingerInitProfile (c x₀ x : ℝ) : ℂ :=
  ((Real.sqrt 2 / Real.cosh (x - x₀) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c * (x - x₀) / x : ℝ) : ℂ))
theorem schrodingerInitProfile_def (c x₀ x : ℝ) :
    schrodingerInitProfile c x₀ x = ((Real.sqrt 2 / Real.cosh (x - x₀) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * (x - x₀) / x : ℝ) : ℂ)) := by rfl
/-- Modulus envelope `‖schrodingerInitProfile c x₀ x‖ = √2 / cosh(x - x₀)`. -/
theorem norm_schrodingerInitProfile (c x₀ x : ℝ) :
    ‖schrodingerInitProfile c x₀ x‖ = Real.sqrt 2 / Real.cosh (x - x₀) := by
  rw [schrodingerInitProfile_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos (x - x₀)).le)]
/-- Printed continuous functional `∫_0^L ((q_x^2 + p_x^2) + (ε / 2) (q^2 + p^2)^2) dx`. -/
noncomputable def schrodingerContinuousHamiltonian (L ε : ℝ) (q p : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (deriv q x ^ 2 + deriv p x ^ 2 + (ε / 2) * (q x ^ 2 + p x ^ 2) ^ 2)
theorem schrodingerContinuousHamiltonian_def (L ε : ℝ) (q p : ℝ → ℝ) :
    schrodingerContinuousHamiltonian L ε q p =
      ∫ x in (0 : ℝ)..L,
        (deriv q x ^ 2 + deriv p x ^ 2 + (ε / 2) * (q x ^ 2 + p x ^ 2) ^ 2) := by rfl
private lemma hasDerivAt_ofReal_add_I_mul {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ (f τ : ℂ) + Complex.I * (g τ : ℂ))
      (Complex.ofReal f' + Complex.I * Complex.ofReal g') s :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf : HasDerivAt (fun τ ↦ (f τ : ℂ)) _ s).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hg :
      HasDerivAt (fun τ ↦ (g τ : ℂ)) _ s).const_mul Complex.I)
/-- **Canonical real-imaginary decomposition of focusing cubic NLS**: for real `q, p : ℝ → ℝ → ℝ`
differentiable in `t` at `(x, t)` and twice differentiable in `x` at `(x, t)` (with first spatial
derivatives existing near `x`), `u = p + i q` satisfies `i u_t = -u_{xx} - ε ‖u‖^2 u` at `(x, t)`
iff `q_t = p_{xx} + ε (q^2 + p^2) p` and `p_t = -q_{xx} - ε (q^2 + p^2) q` at `(x, t)`. -/
theorem schrodinger_complex_iff_canonical {q p : ℝ → ℝ → ℝ} {ε x t : ℝ}
    (hq_t : DifferentiableAt ℝ (q x) t) (hp_t : DifferentiableAt ℝ (p x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y' ↦ q y' t) y)
    (hp_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y' ↦ p y' t) y)
    (hq_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ q y' t) y) x)
    (hp_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ p y' t) y) x) :
    Complex.I * deriv (fun s ↦ (p x s : ℂ) + Complex.I * (q x s : ℂ)) t =
        -deriv (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) x -
          (ε : ℂ) * ((‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            ((p x t : ℂ) + Complex.I * (q x t : ℂ)) ↔
      deriv (q x) t =
          deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t =
          -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t := by
  have hut := (hasDerivAt_ofReal_add_I_mul hp_t.hasDerivAt hq_t.hasDerivAt).deriv
  have hux_ev : (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) =ᶠ[𝓝 x]
      fun y ↦ Complex.ofReal (deriv (fun y' ↦ p y' t) y) +
        Complex.I * Complex.ofReal (deriv (fun y' ↦ q y' t) y) := by
    filter_upwards [hp_x, hq_x] with y hpy hqy
    exact (hasDerivAt_ofReal_add_I_mul hpy.hasDerivAt hqy.hasDerivAt).deriv
  have huxx :=
    ((hasDerivAt_ofReal_add_I_mul hp_xx.hasDerivAt hq_xx.hasDerivAt).congr_of_eventuallyEq
      hux_ev).deriv
  have hnorm : ‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 = p x t ^ 2 + q x t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hut, huxx, hnorm, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hq_eq, hp_eq⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Intended-domain witness: `p(x, t) = cos(k x - (k^2 - ε) t)` and
`q(x, t) = sin(k x - (k^2 - ε) t)` satisfy `q^2 + p^2 = 1` and solve focusing cubic NLS. -/
theorem monochromaticWave_solves_schrodinger (k ε x t : ℝ) :
    let θ : ℝ → ℝ → ℝ := fun y s ↦ k * y - (k ^ 2 - ε) * s
    let p : ℝ → ℝ → ℝ := fun y s ↦ Real.cos (θ y s)
    let q : ℝ → ℝ → ℝ := fun y s ↦ Real.sin (θ y s)
    q x t ^ 2 + p x t ^ 2 = 1 ∧
      (deriv (q x) t =
          deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t =
          -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t) ∧
      Complex.I * deriv (fun s ↦ (p x s : ℂ) + Complex.I * (q x s : ℂ)) t =
        -deriv (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) x -
          (ε : ℂ) * ((‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            ((p x t : ℂ) + Complex.I * (q x t : ℂ)) := by
  intro θ p q
  have hθ_t : ∀ s, HasDerivAt (θ x) (-(k ^ 2 - ε)) s := fun s ↦
    ((hasDerivAt_const s (k * x)).fun_sub
      ((hasDerivAt_id' s).const_mul (k ^ 2 - ε))).congr_deriv (by ring)
  have hθ_x : ∀ y, HasDerivAt (fun y' ↦ θ y' t) k y := fun y ↦
    (((hasDerivAt_id' y).const_mul k).congr_deriv (mul_one k)).sub_const ((k ^ 2 - ε) * t)
  have hqt := ((hθ_t t).sin).congr_deriv
    (show Real.cos (θ x t) * -(k ^ 2 - ε) = -Real.cos (θ x t) * (k ^ 2 - ε) by ring)
  have hpt := ((hθ_t t).cos).congr_deriv
    (show -Real.sin (θ x t) * -(k ^ 2 - ε) = Real.sin (θ x t) * (k ^ 2 - ε) by ring)
  have hpx1 : ∀ y, HasDerivAt (fun y' ↦ p y' t) (-k * Real.sin (θ y t)) y :=
    fun y ↦ ((hθ_x y).cos).congr_deriv (by ring)
  have hqx1 : ∀ y, HasDerivAt (fun y' ↦ q y' t) (k * Real.cos (θ y t)) y :=
    fun y ↦ ((hθ_x y).sin).congr_deriv (by ring)
  have hpx2 : HasDerivAt (fun y ↦ deriv (fun y' ↦ p y' t) y) (-k ^ 2 * Real.cos (θ x t)) x := by
    rw [funext fun y ↦ (hpx1 y).deriv]; exact (((hθ_x x).sin).const_mul (-k)).congr_deriv (by ring)
  have hqx2 : HasDerivAt (fun y ↦ deriv (fun y' ↦ q y' t) y) (-k ^ 2 * Real.sin (θ x t)) x := by
    rw [funext fun y ↦ (hqx1 y).deriv]; exact (((hθ_x x).cos).const_mul k).congr_deriv (by ring)
  have hmod : q x t ^ 2 + p x t ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ x t)
  have hcan : deriv (q x) t =
        deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
      deriv (p x) t =
        -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t := by
    rw [hqt.deriv, hpt.deriv, hpx2.deriv, hqx2.deriv, hmod]
    dsimp only [p, q]; exact ⟨by ring, by ring⟩
  exact ⟨hmod, hcan, (schrodinger_complex_iff_canonical hqt.differentiableAt hpt.differentiableAt
    (Eventually.of_forall fun y ↦ (hqx1 y).differentiableAt)
    (Eventually.of_forall fun y ↦ (hpx1 y).differentiableAt)
    hqx2.differentiableAt hpx2.differentiableAt).mpr hcan⟩
/-- Modular forward grid shift `i ↦ (i + 1) mod N` on `Fin N`. -/
def periodicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
/-- Modular backward grid shift `i ↦ (i + N - 1) mod N` on `Fin N`. -/
def periodicPrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
theorem periodicNext_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext i = ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl
theorem periodicPrev_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev i = ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl
@[simp, grind =] theorem periodicPrev_periodicNext {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev (periodicNext i) = i := by
  have hN : 0 < N := NeZero.pos N; have hi : (i : ℕ) < N := i.isLt
  ext; simp only [periodicPrev_def, periodicNext_def]
  rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt, show (i : ℕ) + 1 + N - 1 = (i : ℕ) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
@[simp, grind =] theorem periodicNext_periodicPrev {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext (periodicPrev i) = i := by
  have hN : 0 < N := NeZero.pos N; have hi : (i : ℕ) < N := i.isLt
  ext; simp only [periodicPrev_def, periodicNext_def]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · have hm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, zero_add, hm, show N - 1 + 1 = N by omega, Nat.mod_self]
  · have hm : ((i : ℕ) - 1) % N = (i : ℕ) - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right, hm,
      show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, Nat.mod_eq_of_lt hi]
/-- Bundled periodic shift permutation on `Fin N` with inverse `periodicPrev`. -/
def periodicShiftPerm (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun := periodicNext; invFun := periodicPrev
  left_inv := periodicPrev_periodicNext; right_inv := periodicNext_periodicPrev
@[simp, grind =] theorem periodicShiftPerm_apply {N : ℕ} [NeZero N] (i : Fin N) :
    periodicShiftPerm N i = periodicNext i := by rfl
@[simp, grind =] theorem periodicShiftPerm_symm_apply {N : ℕ} [NeZero N] (i : Fin N) :
    (periodicShiftPerm N).symm i = periodicPrev i := by rfl
/-- Periodic central finite-difference Laplacian `D_{xx}` on `Fin N`. -/
noncomputable def periodicLaplacianMatrix (N : ℕ) [NeZero N] (Δx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ ((if j = periodicNext i then (1 : ℝ) else 0) +
    (if j = periodicPrev i then (1 : ℝ) else 0) - (if i = j then (2 : ℝ) else 0)) / Δx ^ 2
theorem periodicLaplacianMatrix_def (N : ℕ) [NeZero N] (Δx : ℝ) :
    periodicLaplacianMatrix N Δx = Matrix.of fun i j : Fin N ↦
      ((if j = periodicNext i then (1 : ℝ) else 0) +
        (if j = periodicPrev i then (1 : ℝ) else 0) -
        (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 := by rfl
@[simp, grind =] theorem periodicLaplacianMatrix_apply (N : ℕ) [NeZero N] (Δx : ℝ) (i j : Fin N) :
    periodicLaplacianMatrix N Δx i j = ((if j = periodicNext i then (1 : ℝ) else 0) +
      (if j = periodicPrev i then (1 : ℝ) else 0) -
      (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 := by rfl
/-- For `3 ≤ N`, `periodicLaplacianMatrix N Δx` has `-2 / Δx^2` on the diagonal, `1 / Δx^2` at
distinct neighbors `periodicNext i` and `periodicPrev i`, and `0` elsewhere. -/
theorem periodicLaplacianMatrix_apply_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (Δx : ℝ)
    (i j : Fin N) :
    periodicLaplacianMatrix N Δx i j =
      if i = j then -2 / Δx ^ 2
      else if j = periodicNext i ∨ j = periodicPrev i then 1 / Δx ^ 2 else 0 := by
  have hi : (i : ℕ) < N := i.isLt
  have hnext_ne : periodicNext i ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [periodicNext_def] at hv
    rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq, Nat.mod_self] at hv; omega
  have hprev_ne : periodicPrev i ≠ i := fun h ↦
    hnext_ne (by simpa using congrArg periodicNext h.symm)
  have hnext_ne_prev : periodicNext i ≠ periodicPrev i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [periodicNext_def, periodicPrev_def] at hv
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · have hm1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (0 + N - 1) % N = N - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0, zero_add, hm1, hm2] at hv; omega
    · have hm2 : ((i : ℕ) - 1) % N = (i : ℕ) - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right, hm2] at hv
      rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [heq, Nat.mod_self] at hv; omega
  rw [periodicLaplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [hnext_ne.symm, hprev_ne.symm, ↓reduceIte]; ring
  · simp only [hij, ↓reduceIte]
    by_cases h1 : j = periodicNext i
    · subst h1; simp only [hnext_ne_prev, true_or, ↓reduceIte]; ring
    · by_cases h2 : j = periodicPrev i
      · subst h2; simp only [h1, or_true, ↓reduceIte]; ring
      · simp [h1, h2]
/-- `periodicLaplacianMatrix N Δx` is symmetric. -/
theorem isSymm_periodicLaplacianMatrix (N : ℕ) [NeZero N] (Δx : ℝ) :
    (periodicLaplacianMatrix N Δx).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, periodicLaplacianMatrix_apply]
  have h1 : (i = periodicNext j) ↔ (j = periodicPrev i) :=
    ⟨fun h ↦ by rw [h, periodicPrev_periodicNext], fun h ↦ by rw [h, periodicNext_periodicPrev]⟩
  have h2 : (i = periodicPrev j) ↔ (j = periodicNext i) :=
    ⟨fun h ↦ by rw [h, periodicNext_periodicPrev], fun h ↦ by rw [h, periodicPrev_periodicNext]⟩
  have ha : (if i = periodicNext j then (1 : ℝ) else 0) = if j = periodicPrev i then 1 else 0 :=
    by by_cases hp : j = periodicPrev i <;> simp [hp, h1]
  have hb : (if i = periodicPrev j then (1 : ℝ) else 0) = if j = periodicNext i then 1 else 0 :=
    by by_cases hp : j = periodicNext i <;> simp [hp, h2]
  have hc : (if j = i then (2 : ℝ) else 0) = if i = j then 2 else 0 :=
    by by_cases hp : i = j <;> simp [hp, eq_comm]
  rw [ha, hb, hc]; ring
/-- Action `(D_{xx} q)_i = (q_{i+1} - 2 q_i + q_{i-1}) / Δx^2` of `periodicLaplacianMatrix`. -/
theorem periodicLaplacianMatrix_mulVec_apply (N : ℕ) [NeZero N] (Δx : ℝ) (q : Fin N → ℝ)
    (i : Fin N) :
    (periodicLaplacianMatrix N Δx *ᵥ q) i =
      (q (periodicNext i) - 2 * q i + q (periodicPrev i)) / Δx ^ 2 := by
  simp only [mulVec, dotProduct, periodicLaplacianMatrix_apply]
  have hsplit : ∀ j : Fin N,
      ((if j = periodicNext i then (1 : ℝ) else 0) + (if j = periodicPrev i then (1 : ℝ) else 0) -
          (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 * q j =
        (if j = periodicNext i then q j / Δx ^ 2 else 0) +
          (if j = periodicPrev i then q j / Δx ^ 2 else 0) -
          (if i = j then 2 * q j / Δx ^ 2 else 0) := fun j ↦ by
    calc ((if j = periodicNext i then (1 : ℝ) else 0) +
            (if j = periodicPrev i then (1 : ℝ) else 0) -
            (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 * q j
        = (if j = periodicNext i then (1 : ℝ) else 0) * (q j / Δx ^ 2) +
            (if j = periodicPrev i then (1 : ℝ) else 0) * (q j / Δx ^ 2) -
            (if i = j then (2 : ℝ) else 0) * (q j / Δx ^ 2) := by ring
      _ = (if j = periodicNext i then q j / Δx ^ 2 else 0) +
            (if j = periodicPrev i then q j / Δx ^ 2 else 0) -
            (if i = j then 2 * q j / Δx ^ 2 else 0) := by
          simp only [ite_mul, one_mul, zero_mul, mul_div_assoc]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Exact periodic finite-difference quadratic-form identity. -/
theorem dotProduct_periodicLaplacianMatrix_mulVec (N : ℕ) [NeZero N] (Δx : ℝ) (q : Fin N → ℝ) :
    q ⬝ᵥ (periodicLaplacianMatrix N Δx *ᵥ q) =
      -∑ i : Fin N, (q i - q (periodicPrev i)) ^ 2 / Δx ^ 2 := by
  simp only [dotProduct, periodicLaplacianMatrix_mulVec_apply]
  have hnext_sum : (∑ i : Fin N, q i * q (periodicNext i) / Δx ^ 2) =
      ∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2 := by
    rw [← (periodicShiftPerm N).symm.sum_comp (fun i ↦ q i * q (periodicNext i) / Δx ^ 2)]; simp
  have hprev_sq : (∑ i : Fin N, q (periodicPrev i) ^ 2 / Δx ^ 2) = ∑ i : Fin N, q i ^ 2 / Δx ^ 2 :=
    (periodicShiftPerm N).symm.sum_comp (fun x ↦ q x ^ 2 / Δx ^ 2)
  have h1 : (∑ i : Fin N, q i * ((q (periodicNext i) - 2 * q i + q (periodicPrev i)) / Δx ^ 2)) =
      (∑ i : Fin N, q i * q (periodicNext i) / Δx ^ 2) - 2 * (∑ i : Fin N, q i ^ 2 / Δx ^ 2) +
        (∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -∑ i : Fin N, (q i - q (periodicPrev i)) ^ 2 / Δx ^ 2 =
      -((∑ i : Fin N, q i ^ 2 / Δx ^ 2) - 2 * (∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2) +
        (∑ i : Fin N, q (periodicPrev i) ^ 2 / Δx ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [h1, h2, hnext_sum, hprev_sq]; ring
/-- `periodicLaplacianMatrix N Δx` is negative semi-definite (`q ⬝ᵥ (D_{xx} *ᵥ q) ≤ 0`). -/
theorem dotProduct_periodicLaplacianMatrix_mulVec_nonpos (N : ℕ) [NeZero N] (Δx : ℝ)
    (q : Fin N → ℝ) : q ⬝ᵥ (periodicLaplacianMatrix N Δx *ᵥ q) ≤ 0 := by
  rw [dotProduct_periodicLaplacianMatrix_mulVec]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Pointwise cubic Schrödinger nonlinearity
`g(q, p) = (((q_i^2 + p_i^2) q_i)_i, ((q_i^2 + p_i^2) p_i)_i)`. -/
noncomputable def schrodingerCubicG {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  phasePair
    (WithLp.toLp 2 fun i : Fin N ↦
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i)
    (WithLp.toLp 2 fun i : Fin N ↦
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i)
theorem schrodingerCubicG_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    schrodingerCubicG z = phasePair
      (WithLp.toLp 2 fun i : Fin N ↦
        (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i)
      (WithLp.toLp 2 fun i : Fin N ↦
        (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i) := by rfl
@[simp, grind =] theorem phaseQ_schrodingerCubicG_apply {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (phaseQ (schrodingerCubicG z)).ofLp i =
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i := by
  simp [schrodingerCubicG_def]
@[simp, grind =] theorem phaseP_schrodingerCubicG_apply {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (phaseP (schrodingerCubicG z)).ofLp i =
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i := by
  simp [schrodingerCubicG_def]
/-- Literally printed discrete nonlinear Schrödinger Hamiltonian sum on periodic `Fin N`. -/
noncomputable def printedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  Δx * ∑ i : Fin N,
    ((((phaseQ z).ofLp (periodicPrev i) * (phaseQ z).ofLp i - ((phaseQ z).ofLp i) ^ 2) ^ 2 +
        ((phaseP z).ofLp (periodicPrev i) * (phaseP z).ofLp i - ((phaseP z).ofLp i) ^ 2) ^ 2) /
      Δx ^ 2 + (ε / 4) * (((phaseP z).ofLp i) ^ 2 + ((phaseQ z).ofLp i) ^ 2))
theorem printedSchrodingerDiscreteHamiltonian_def (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    printedSchrodingerDiscreteHamiltonian N Δx ε z = Δx * ∑ i : Fin N,
      ((((phaseQ z).ofLp (periodicPrev i) * (phaseQ z).ofLp i - ((phaseQ z).ofLp i) ^ 2) ^ 2 +
          ((phaseP z).ofLp (periodicPrev i) * (phaseP z).ofLp i - ((phaseP z).ofLp i) ^ 2) ^ 2) /
        Δx ^ 2 + (ε / 4) * (((phaseP z).ofLp i) ^ 2 + ((phaseQ z).ofLp i) ^ 2)) := by rfl
private lemma phaseQ_coord_eq_innerSL {N : ℕ} (i : Fin N)
    (w : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (phaseQ w).ofLp i = innerSL ℝ (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) w := by
  rw [phaseQ_apply]; simp [EuclideanSpace.inner_single_left]
private lemma phaseP_coord_eq_innerSL {N : ℕ} (i : Fin N)
    (w : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (phaseP w).ofLp i = innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) w := by
  rw [phaseP_apply]; simp [EuclideanSpace.inner_single_left]
/-- **Printed discrete NLS Hamiltonian counterexample**: at `N = 3, Δx = 1, ε = 1`,
`J_6 ∇(printedSchrodingerDiscreteHamiltonian 3 1 1)` fails to generate the semi-discrete focusing
NLS vector field `(D_{xx} p + ε g_P(z), -D_{xx} q - ε g_Q(z))`. -/
theorem not_printedSchrodingerDiscreteHamiltonian_generates_ode :
    ¬ ∀ z : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3),
      Matrix.toEuclideanLin (poissonMatrix 3)
          (gradient (printedSchrodingerDiscreteHamiltonian 3 1 1) z) =
        phasePair
          (Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseP z) +
            (1 : ℝ) • phaseP (schrodingerCubicG z))
          (-Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseQ z) -
            (1 : ℝ) • phaseQ (schrodingerCubicG z)) := by
  intro h
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)
  let z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := phasePair 0 p₁
  let K_print : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → ℝ := fun w ↦ ∑ i : Fin 3,
    (((phaseQ w).ofLp (periodicPrev i) * (phaseQ w).ofLp i - ((phaseQ w).ofLp i) ^ 2) ^ 2 +
      ((phaseP w).ofLp (periodicPrev i) * (phaseP w).ofLp i - ((phaseP w).ofLp i) ^ 2) ^ 2)
  have hQ : ∀ i : Fin 3, Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦
      (phaseQ w).ofLp i) := fun i ↦ by
    rw [funext (phaseQ_coord_eq_innerSL i)]; exact (innerSL ℝ _).differentiable
  have hP : ∀ i : Fin 3, Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦
      (phaseP w).ofLp i) := fun i ↦ by
    rw [funext (phaseP_coord_eq_innerSL i)]; exact (innerSL ℝ _).differentiable
  have hK_diff : Differentiable ℝ K_print := Differentiable.fun_sum fun i _ ↦
    (((((hQ (periodicPrev i)).mul (hQ i)).sub ((hQ i).pow 2)).pow 2).add
      ((((hP (periodicPrev i)).mul (hP i)).sub ((hP i).pow 2)).pow 2))
  have hK_min : IsLocalMin K_print z₀ := Eventually.of_forall fun w ↦ by
    have h0 : K_print z₀ = 0 := by simp [K_print, z₀, p₁]
    rw [h0]; exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgradK : gradient K_print z₀ = 0 := by rw [_root_.gradient, hK_min.fderiv_eq_zero, map_zero]
  have hsplit : printedSchrodingerDiscreteHamiltonian 3 1 1 =
      K_print + fun w ↦ ((1 / 2 : ℝ) / 2) * ‖w‖ ^ 2 + 0 := by
    ext w
    rw [printedSchrodingerDiscreteHamiltonian_def, Pi.add_apply, add_zero,
      norm_sq_eq_phaseQ_add_phaseP, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    simp only [K_print, one_mul, one_pow, div_one, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgradH : gradient (printedSchrodingerDiscreteHamiltonian 3 1 1) z₀ = (1 / 2 : ℝ) • z₀ := by
    rw [hsplit, TauCeti.gradient_add (hK_diff z₀)
      (TauCeti.hasGradientAt_mul_norm_sq_add (1 / 2 : ℝ) 0 z₀).differentiableAt, hgradK, zero_add,
      TauCeti.gradient_mul_norm_sq_add]
  have hz₀ := congrArg (fun v ↦ (phaseQ v).ofLp 0) (h z₀)
  rw [hgradH, map_smul, toEuclideanLin_poissonMatrix_apply] at hz₀
  have hlhs : (phaseQ ((1 / 2 : ℝ) • phasePair (phaseP z₀) (-phaseQ z₀))).ofLp 0 = 1 / 2 := by
    simp [z₀, p₁]
  have hrhs : (phaseQ (phasePair
      (Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseP z₀) +
        (1 : ℝ) • phaseP (schrodingerCubicG z₀))
      (-Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseQ z₀) -
        (1 : ℝ) • phaseQ (schrodingerCubicG z₀)))).ofLp 0 = 1 := by
    rw [phaseQ_phasePair]
    simp only [one_smul, PiLp.add_apply, Matrix.toLpLin_apply,
      periodicLaplacianMatrix_mulVec_apply, phaseP_schrodingerCubicG_apply]
    simp [z₀, p₁]; norm_num
  rw [hlhs, hrhs] at hz₀; norm_num at hz₀
/-- Linear Laplacian block matrix `diag(D_{xx}, D_{xx})` of the periodic NLS benchmark. -/
noncomputable def repairedSchrodingerMatrixL (N : ℕ) [NeZero N] (Δx : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (periodicLaplacianMatrix N Δx) 0 0 (periodicLaplacianMatrix N Δx)
theorem repairedSchrodingerMatrixL_def (N : ℕ) [NeZero N] (Δx : ℝ) :
    repairedSchrodingerMatrixL N Δx =
      Matrix.fromBlocks (periodicLaplacianMatrix N Δx) 0 0 (periodicLaplacianMatrix N Δx) := by rfl
/-- `repairedSchrodingerMatrixL N Δx` is symmetric. -/
theorem isSymm_repairedSchrodingerMatrixL (N : ℕ) [NeZero N] (Δx : ℝ) :
    (repairedSchrodingerMatrixL N Δx).IsSymm := by
  rw [Matrix.IsSymm, repairedSchrodingerMatrixL_def, Matrix.fromBlocks_transpose,
    (isSymm_periodicLaplacianMatrix N Δx).eq]; simp
/-- **Sharp repaired semi-discrete periodic NLS Hamiltonian**
`H_NLS(z) = (1 / 2) (⟪q, D_{xx} q⟫ + ⟪p, D_{xx} p⟫) + (ε / 4) ∑_i (q_i^2 + p_i^2)^2`. -/
noncomputable def repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
      ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) +
    (ε / 4) * ∑ i : Fin N, (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) ^ 2
theorem repairedSchrodingerDiscreteHamiltonian_def (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    repairedSchrodingerDiscreteHamiltonian N Δx ε z =
      (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
          ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) +
        (ε / 4) * ∑ i : Fin N, (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) ^ 2 := by rfl
/-- Explicit finite-difference expansion of the quadratic kinetic part of
`repairedSchrodingerDiscreteHamiltonian`. -/
theorem repairedSchrodingerDiscreteHamiltonian_quadratic_eq (N : ℕ) [NeZero N] (Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
        ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) =
      -∑ i : Fin N, ((((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 +
          ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2) / (2 * Δx ^ 2)) := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_periodicLaplacianMatrix_mulVec, dotProduct_periodicLaplacianMatrix_mulVec]
  rw [show (1 / 2 : ℝ) *
      ((-∑ i : Fin N, ((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2) +
        (-∑ i : Fin N, ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2)) =
    -(((1 / 2 : ℝ) *
        ∑ i : Fin N, ((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2) +
      ((1 / 2 : ℝ) *
        ∑ i : Fin N, ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2)) by ring]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hasGradientAt_schrodingerQuartic {N : ℕ} (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
        (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2)
      (ε • schrodingerCubicG z) z := by
  let lQ : Fin N → EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single (Sum.inl i) (1 : ℝ))
  let lP : Fin N → EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ))
  have hlQ : ∀ i w, lQ i w = (phaseQ w).ofLp i := fun i w ↦ (phaseQ_coord_eq_innerSL i w).symm
  have hlP : ∀ i w, lP i w = (phaseP w).ofLp i := fun i w ↦ (phaseP_coord_eq_innerSL i w).symm
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (((lQ i).hasFDerivAt (x := z) |>.pow 2).fun_add
      ((lP i).hasFDerivAt (x := z) |>.pow 2)).pow 2).const_mul (ε / 4)
  have heq_fn : (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
      (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2) =
      fun w ↦ (ε / 4) * ∑ i ∈ Finset.univ, (lQ i w ^ 2 + lP i w ^ 2) ^ 2 := by
    ext w; simp only [hlQ, hlP]
  rw [hasGradientAt_iff_hasFDerivAt, heq_fn]; refine hsum.congr_fderiv ?_; ext v
  simp only [Nat.reduceSub, pow_one, smul_apply, sum_apply, add_apply, hlQ, hlP, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.mul_sum]
  calc ∑ i : Fin N, (ε / 4) * (2 * ((phaseQ z).ofLp i ^ 2 + (phaseP z).ofLp i ^ 2) *
          (2 * (phaseQ z).ofLp i * (phaseQ v).ofLp i + 2 * (phaseP z).ofLp i * (phaseP v).ofLp i))
      = ∑ i : Fin N,
          ((phaseQ v).ofLp i * (ε • schrodingerCubicG z).ofLp (Sum.inl i) +
            (phaseP v).ofLp i * (ε • schrodingerCubicG z).ofLp (Sum.inr i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [phaseQ_apply, phaseP_apply, schrodingerCubicG_def, phasePair_def]; ring
    _ = ∑ x : Fin N ⊕ Fin N, v.ofLp x * (ε • schrodingerCubicG z).ofLp x := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; simp [phaseQ_apply, phaseP_apply]
/-- The phase-space gradient of `repairedSchrodingerDiscreteHamiltonian N Δx ε` equals
`Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) z + ε • schrodingerCubicG z`. -/
@[simp, grind =] theorem gradient_repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z =
      Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) z + ε • schrodingerCubicG z := by
  have hquad_eq : (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
      (1 / 2) * (⟪phaseQ w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ w)⟫_ℝ +
        ⟪phaseP w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP w)⟫_ℝ)) =
      fun w ↦ (1 / 2) * ⟪w, Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) w⟫_ℝ := by
    ext w; conv_rhs => rw [← phasePair_phaseQ_phaseP w]
    rw [repairedSchrodingerMatrixL_def, toEuclideanLin_fromBlocks_phasePair, inner_phasePair]
    simp [LinearMap.zero_apply]
  have h1 := hasGradientAt_quadraticForm_of_isSymm (isSymm_repairedSchrodingerMatrixL N Δx) z
  rw [← hquad_eq] at h1
  have h2 := hasGradientAt_schrodingerQuartic ε z
  have hH : repairedSchrodingerDiscreteHamiltonian N Δx ε =
      (fun w ↦ (1 / 2) *
        (⟪phaseQ w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ w)⟫_ℝ +
          ⟪phaseP w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP w)⟫_ℝ)) +
      fun w ↦ (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2 :=
    rfl
  rw [hH, TauCeti.gradient_add h1.differentiableAt h2.differentiableAt, h1.gradient, h2.gradient]
/-- `J_{2N} ∇(repairedSchrodingerDiscreteHamiltonian N Δx ε)(z)` generates the exact semi-discrete
canonical periodic NLS vector field `(D_{xx} p + ε g_P(z), -D_{xx} q - ε g_Q(z))`. -/
theorem poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z) =
      phasePair
        (Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z) +
          ε • phaseP (schrodingerCubicG z))
        (-Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z) -
          ε • phaseQ (schrodingerCubicG z)) := by
  rw [gradient_repairedSchrodingerDiscreteHamiltonian, map_add, map_smul]
  conv_lhs => arg 1; arg 2; rw [← phasePair_phaseQ_phaseP z]
  rw [repairedSchrodingerMatrixL_def, toEuclideanLin_fromBlocks_phasePair,
    toEuclideanLin_poissonMatrix_phasePair, toEuclideanLin_poissonMatrix_apply]
  simp [sub_eq_add_neg]
/-- Discrete `L^2` mass invariant `M(z) = ‖z‖^2 = ∑_i (q_i^2 + p_i^2)` on phase space. -/
noncomputable def discreteSchrodingerMass {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ := ‖z‖ ^ 2
theorem discreteSchrodingerMass_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    discreteSchrodingerMass z = ‖z‖ ^ 2 := by rfl
@[simp, grind =] theorem gradient_discreteSchrodingerMass {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : gradient discreteSchrodingerMass z = (2 : ℝ) • z := by
  rw [show (discreteSchrodingerMass : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ) =
      fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 by ext y; rw [discreteSchrodingerMass_def]; ring,
    TauCeti.gradient_mul_norm_sq_add]
/-- Exact orthogonality `⟪∇M(z), J_{2N} ∇H_NLS(z)⟫ = 0`. -/
theorem inner_gradient_discreteSchrodingerMass_ode (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ⟪gradient discreteSchrodingerMass z,
      Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z)⟫_ℝ = 0 := by
  rw [gradient_discreteSchrodingerMass,
    poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian, real_inner_smul_left,
    inner_eq_phaseQ_add_phaseP, phaseQ_phasePair, phaseP_phasePair,
    inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
  have hsym : ⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ =
      ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (isSymm_periodicLaplacianMatrix N Δx), real_inner_comm]
  have hcub : ⟪phaseQ z, phaseP (schrodingerCubicG z)⟫_ℝ =
      ⟪phaseP z, phaseQ (schrodingerCubicG z)⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, phaseP_schrodingerCubicG_apply,
      phaseQ_schrodingerCubicG_apply]; ring
  rw [hsym, hcub]; ring
/-- Vanishing canonical Poisson bracket
`{discreteSchrodingerMass, repairedSchrodingerDiscreteHamiltonian} = 0` on phase space. -/
@[simp, grind =]
theorem poissonBracket_discreteSchrodingerMass_repairedSchrodinger (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (canonicalSymplecticForm N).poissonBracket discreteSchrodingerMass
      (repairedSchrodingerDiscreteHamiltonian N Δx ε) z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_canonicalSymplecticForm,
    ← inner_gradient_left (f := discreteSchrodingerMass) (x := z)]
  exact inner_gradient_discreteSchrodingerMass_ode N Δx ε z
/-- Exact conservation of `discreteSchrodingerMass` along every trajectory `γ` of the repaired
semi-discrete periodic NLS Hamiltonian system. -/
theorem discreteSchrodingerMass_conserved {N : ℕ} [NeZero N] {Δx ε : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hγ : ∀ t, HasDerivAt γ (Matrix.toEuclideanLin (poissonMatrix N)
      (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) (γ t))) t)
    (t₁ t₂ : ℝ) : discreteSchrodingerMass (γ t₁) = discreteSchrodingerMass (γ t₂) := by
  have hdM : ∀ z : EuclideanSpace ℝ (Fin N ⊕ Fin N),
      HasFDerivAt discreteSchrodingerMass (toDual ℝ _ ((2 : ℝ) • z)) z := fun z ↦ by
    rw [show (discreteSchrodingerMass : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ) =
        fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 by ext y; rw [discreteSchrodingerMass_def]; ring,
      ← hasGradientAt_iff_hasFDerivAt]
    exact TauCeti.hasGradientAt_mul_norm_sq_add 2 0 z
  have hderiv : ∀ t, HasDerivAt (discreteSchrodingerMass ∘ γ) 0 t := fun t ↦
    ((hdM (γ t)).comp_hasDerivAt t (hγ t)).congr_deriv
      (by rw [toDual_apply_apply, ← gradient_discreteSchrodingerMass]
          exact inner_gradient_discreteSchrodingerMass_ode N Δx ε (γ t))
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂
end NonlinearSchrodinger

end Papers.arxiv_2508_11911
end
