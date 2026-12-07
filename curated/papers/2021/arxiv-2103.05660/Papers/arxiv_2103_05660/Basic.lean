module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Linear ODE Trajectories, Single-Trajectory Identifiability, and Invariant Subspaces

Foundational trajectory theory, identifiability taxonomy, unidentifiable equivalence classes,
invariant-subspace criteria, generic eigenvalue simplicity, and inhomogeneous ODE homogenization
from Sections 1, 2, and 5 (and Supplementary Section S8) of Qiu, Xu, Soltanalizadeh, and Wu,
*Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory*
(`arXiv:2103.05660v1`):

1. **Homogeneous linear ODE trajectories**: `odeTrajectory` ($e^{tA}\mathbf{x}_0$), initial
   and group laws, power-series expansion, differentiation (`hasDerivAt_odeTrajectory`),
   iterated derivatives (`iteratedDeriv_odeTrajectory_zero`), and IVP uniqueness on
   $\mathbb{R}$ and $[0, T]$.
2. **Identifiability taxonomy and unidentifiable classes**: all six identifiability definitions,
   global identifiability on $M_{d \times d}(\mathbb{R})$ (`isGloballyIdentifiableOn_univ`),
   strict separation on $M_{2 \times 2}(\mathbb{R})$ between pointwise and collective
   single-trajectory identifiability, and `[A]_{x₀}` (`unidentifiableClass`)
   characterizations.
3. **Invariant subspaces, Krylov–Kalman controllability, and generic simple spectrum**:
   `IsInvariantSubspace`, `IsProperInvariantSubspace`, lattice closure, eigenvector
   lines, equivalences of `IsIdentifiableAt` with proper-invariant-subspace avoidance,
   Krylov span, trajectory span on $[0, T]$, and Kalman controllability, plus openness, density,
   Lebesgue-null complement, and Gaussian-null complement of `{A | A.charpoly.Separable}`.
4. **Inhomogeneous linear ODE homogenization**: `augmentedState`,
   `augmentedSystemMatrix`, IVP equivalence on $\mathbb{R}$ and $[0, T]$,
   `inhomogeneousOdeTrajectory`, `inhomogeneousUnidentifiableClass`,
   `lastRowZeroMatrices`, and
   $[A, b]_{\mathbf{x}_0} = [\breve{A}]_{(\mathbf{x}_0, 1)'} \cap M_0$.

## Main declarations

- `odeTrajectory`, `hasDerivAt_odeTrajectory`,
  `iteratedDeriv_odeTrajectory_zero`, `eq_odeTrajectory_of_hasDerivAt`,
  `eqOn_odeTrajectory_of_hasDerivWithinAt_Icc`, `existsUnique_odeTrajectory`.
- `IsGloballyIdentifiableOn`, `isGloballyIdentifiableOn_univ`,
  `IsInitIdentifiable`, `IsStructurallyIdentifiable`,
  `IsSingleTrajectoryIdentifiableOn`, `IsUnconditionallyIdentifiableOn`,
  `IsIdentifiableAt`, `unidentifiableClass`,
  `isIdentifiableAt_iff_unidentifiableClass_eq_singleton`.
- `IsInvariantSubspace`, `IsProperInvariantSubspace`,
  `isIdentifiableAt_iff_forall_isProperInvariantSubspace`,
  `isIdentifiableAt_iff_span_pow_eq_top`,
  `isIdentifiableAt_iff_span_odeTrajectory_Icc_eq_top`,
  `isIdentifiableAt_iff_isControllable`.
- `isOpen_setOf_charpoly_separable`, `dense_setOf_charpoly_separable`,
  `volume_compl_setOf_charpoly_separable`,
  `stdGaussianMatrix_compl_setOf_charpoly_separable`.
- `augmentedState`, `augmentedSystemMatrix`, `inhomogeneousIVP_iff_augmented`,
  `inhomogeneousUnidentifiableClass`, `lastRowZeroMatrices`,
  `mem_inhomogeneousUnidentifiableClass_iff`, `augmentedSystemMatrixEquiv`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 1 (Eqs. (3)–(4), Definitions 1.1–1.6, Remark 1): `odeTrajectory` through
  `exists_isIdentifiableAt_and_not_isSingleTrajectoryIdentifiableOn_univ`.
- Section 2 (Definition 2.1, Eq. (5), Section 2.1) and Supplementary Section S8 (Example S5):
  `unidentifiableClass` through `stdGaussianMatrix_compl_setOf_charpoly_separable`.
- Section 5 (Eqs. (42)–(44)): `augmentedState` through
  `image_augmentedSystemMatrix_inhomogeneousUnidentifiableClass`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05660

open Matrix

open scoped Matrix

/-! ### 1. Linear ODE trajectories -/

section OdeTrajectory
variable {d : ℕ}

/-- Solution trajectory $\mathbf{x}(t \mid A, \mathbf{x}_0) = e^{tA}\mathbf{x}_0$ of the
homogeneous linear ODE $D\mathbf{x}(t) = A\mathbf{x}(t)$ with initial state $\mathbf{x}_0$. -/
noncomputable def odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (t : ℝ) :
    Fin d → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀

/-- Matrix-exponential characterization of `odeTrajectory`. -/
theorem odeTrajectory_def (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (t : ℝ) :
    odeTrajectory A x₀ t = NormedSpace.exp (t • A) *ᵥ x₀ := rfl

/-- At time $t = 0$, `odeTrajectory A x₀` equals the initial state `x₀`. -/
@[simp, grind =]
theorem odeTrajectory_zero (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    odeTrajectory A x₀ 0 = x₀ := by simp [odeTrajectory]

/-- Time-addition semigroup law for `odeTrajectory`: evolving for time $s + t$ equals
evolving for time $s$ and then for time $t$. -/
theorem odeTrajectory_add_time (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (s t : ℝ) :
    odeTrajectory A x₀ (s + t) = odeTrajectory A (odeTrajectory A x₀ s) t := by
  rw [odeTrajectory, odeTrajectory, odeTrajectory, add_comm s t, add_smul,
    Matrix.exp_add_of_commute (t • A) (s • A) (((Commute.refl A).smul_left t).smul_right s),
    mulVec_mulVec]

private lemma exp_neg_smul_mulVec_exp_smul (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ x) = x := by
  rw [mulVec_mulVec, ← Matrix.exp_add_of_commute ((-t) • A) (t • A)
    (((Commute.refl A).smul_left (-t)).smul_right t), ← add_smul, neg_add_cancel,
    zero_smul, NormedSpace.exp_zero, one_mulVec]

private lemma exp_smul_mulVec_exp_neg_smul (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-t) • A) *ᵥ x) = x := by
  simpa using exp_neg_smul_mulVec_exp_smul A x (-t)

/-- Power-series expansion $\sum_{k=0}^\infty (k!)^{-1} t^k A^k \mathbf{x}_0$ of
`odeTrajectory A x₀ t`. -/
theorem hasSum_odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • (A ^ k *ᵥ x₀))
      (odeTrajectory A x₀ t) := by
  open scoped Matrix.Norms.Operator in
  let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X *ᵥ x₀
        map_add' := fun X Y ↦ add_mulVec X Y x₀
        map_smul' := fun c X ↦ smul_mulVec c X x₀ }
  open scoped Matrix.Norms.Operator in
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL ev
  refine hsum.congr_fun fun k ↦ ?_
  change _ = ev ((k.factorial : ℝ)⁻¹ • (t • A) ^ k)
  simp [ev, smul_pow, smul_smul]

/-- `odeTrajectory A x₀` solves $D\mathbf{x}(t) = A\mathbf{x}(t)$ at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (odeTrajectory A x₀) (A *ᵥ odeTrajectory A x₀ t) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  open scoped Matrix.Norms.Operator in
  let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X *ᵥ x₀
        map_add' := fun X Y ↦ add_mulVec X Y x₀
        map_smul' := fun c X ↦ smul_mulVec c X x₀ }
  open scoped Matrix.Norms.Operator in
  have hd := ev.hasFDerivAt.comp_hasDerivAt t hexp
  have heq : ev (A * NormedSpace.exp (t • A)) = A *ᵥ odeTrajectory A x₀ t := by
    change (A * NormedSpace.exp (t • A)) *ᵥ x₀ = A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)
    rw [mulVec_mulVec]
  exact heq ▸ hd

/-- Continuity of `odeTrajectory A x₀` on $\mathbb{R}$. -/
theorem continuous_odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    Continuous (odeTrajectory A x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_odeTrajectory A x₀ t).continuousAt

private lemma hasDerivAt_mulVec_odeTrajectory (A M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ M *ᵥ odeTrajectory A x₀ s) ((M * A) *ᵥ odeTrajectory A x₀ t) t := by
  have htraj := hasDerivAt_pi.mp (hasDerivAt_odeTrajectory A x₀ t)
  rw [hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin d, M i j * odeTrajectory A x₀ s j)
      (∑ j : Fin d, M i j * (A *ᵥ odeTrajectory A x₀ t) j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (htraj j).const_mul (M i j)
  have heq : (∑ j : Fin d, M i j * (A *ᵥ odeTrajectory A x₀ t) j) =
      ((M * A) *ᵥ odeTrajectory A x₀ t) i := by
    rw [← mulVec_mulVec]; rfl
  exact heq ▸ hsum

/-- The $k$-th derivative of `odeTrajectory A x₀` at $t \in \mathbb{R}$ equals
$A^k \mathbf{x}(t \mid A, \mathbf{x}_0)$. -/
theorem iteratedDeriv_odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (odeTrajectory A x₀) t = A ^ k *ᵥ odeTrajectory A x₀ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (odeTrajectory A x₀) =
      fun s ↦ A ^ k *ᵥ odeTrajectory A x₀ s from funext ih]
    simpa [pow_succ] using (hasDerivAt_mulVec_odeTrajectory A (A ^ k) x₀ t).deriv

/-- The $k$-th derivative of `odeTrajectory A x₀` at $t = 0$ equals $A^k \mathbf{x}_0$. -/
@[simp]
theorem iteratedDeriv_odeTrajectory_zero (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (k : ℕ) :
    iteratedDeriv k (odeTrajectory A x₀) 0 = A ^ k *ᵥ x₀ := by
  rw [iteratedDeriv_odeTrajectory, odeTrajectory_zero]

private lemma hasDerivWithinAt_exp_neg_smul_mulVec (A : Matrix (Fin d) (Fin d) ℝ)
    {s : Set ℝ} {x : ℝ → Fin d → ℝ} {t : ℝ} (hx : HasDerivWithinAt x (A *ᵥ x t) s t) :
    HasDerivWithinAt (fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ x r) 0 s t := by
  rw [hasDerivWithinAt_pi] at hx ⊢
  intro i
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ j : Fin d, NormedSpace.exp ((-r) • A) i j * x r j)
      (∑ j : Fin d, ((-(NormedSpace.exp ((-t) • A) * A)) i j * x t j +
        NormedSpace.exp ((-t) • A) i j * (A *ᵥ x t) j)) s t := by
    refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
    have hij : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) i j)
        ((-(NormedSpace.exp ((-t) • A) * A)) i j) t := by
      open scoped Matrix.Norms.Operator in
      let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ X *ᵥ Pi.single j 1
            map_add' := fun X Y ↦ add_mulVec X Y _
            map_smul' := fun c X ↦ smul_mulVec c X _ }
      open scoped Matrix.Norms.Operator in
      have hcomp := (hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_neg t)
      open scoped Matrix.Norms.Operator in
      have hvec : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) *ᵥ Pi.single j 1)
          (ev (-(1 : ℝ) • (NormedSpace.exp ((-t) • A) * A))) t :=
        ev.hasFDerivAt.comp_hasDerivAt t hcomp
      have hi := hasDerivAt_pi.mp hvec i
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp
      · simp [ev]
    exact hij.hasDerivWithinAt.mul (hx j)
  have hzero : (∑ j : Fin d, ((-(NormedSpace.exp ((-t) • A) * A)) i j * x t j +
      NormedSpace.exp ((-t) • A) i j * (A *ᵥ x t) j)) = 0 := by
    have hmul : ((NormedSpace.exp ((-t) • A) * A) *ᵥ x t) i =
        (NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ x t)) i := by rw [mulVec_mulVec]
    change (∑ j : Fin d, (NormedSpace.exp ((-t) • A) * A) i j * x t j) =
      ∑ j : Fin d, NormedSpace.exp ((-t) • A) i j * (A *ᵥ x t) j at hmul
    rw [Finset.sum_add_distrib]
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  change HasDerivWithinAt (fun r ↦ ∑ j : Fin d, NormedSpace.exp ((-r) • A) i j * x r j) 0 s t
  rwa [← hzero]

/-- Uniqueness of differentiable solutions to $D\mathbf{x}(t) = A\mathbf{x}(t)$,
$\mathbf{x}(0) = \mathbf{x}_0$ on $[0, T]$. -/
theorem eqOn_odeTrajectory_of_hasDerivWithinAt_Icc {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (A *ᵥ x t) (Set.Icc 0 T) t) :
    Set.EqOn x (odeTrajectory A x₀) (Set.Icc 0 T) := by
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  let g : ℝ → Fin d → ℝ := fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ x r
  have hg : ∀ r ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) r :=
    fun r hr ↦ hasDerivWithinAt_exp_neg_smul_mulVec A (hx r hr)
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hg (by simp) h0_mem ht
  have hsub : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  have hgt : g t = x₀ := hsub.trans (by simp [g, hx0])
  calc
    x t = NormedSpace.exp (t • A) *ᵥ g t := (exp_smul_mulVec_exp_neg_smul A (x t) t).symm
    _ = odeTrajectory A x₀ t := by rw [hgt, odeTrajectory]

/-- Uniqueness of differentiable solutions to $D\mathbf{x}(t) = A\mathbf{x}(t)$,
$\mathbf{x}(0) = \mathbf{x}_0$ on $\mathbb{R}$. -/
theorem eq_odeTrajectory_of_hasDerivAt {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) :
    x = odeTrajectory A x₀ := by
  let g : ℝ → Fin d → ℝ := fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ x r
  have hg : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    rw [← hasDerivWithinAt_univ]
    exact hasDerivWithinAt_exp_neg_smul_mulVec A (hx r).hasDerivWithinAt
  funext t
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt)
    (fun r ↦ (hg r).deriv) t 0
  have hgt : g t = x₀ := by simpa [g, hx0] using hconst
  calc
    x t = NormedSpace.exp (t • A) *ᵥ g t := (exp_smul_mulVec_exp_neg_smul A (x t) t).symm
    _ = odeTrajectory A x₀ t := by rw [hgt, odeTrajectory]

/-- Existence and uniqueness of a global differentiable solution to
$D\mathbf{x}(t) = A\mathbf{x}(t)$, $\mathbf{x}(0) = \mathbf{x}_0$. -/
theorem existsUnique_odeTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    ∃! x : ℝ → Fin d → ℝ, x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t :=
  ⟨odeTrajectory A x₀, ⟨odeTrajectory_zero A x₀, hasDerivAt_odeTrajectory A x₀⟩,
    fun _ ⟨hx0, hx⟩ ↦ eq_odeTrajectory_of_hasDerivAt hx0 hx⟩

end OdeTrajectory

/-! ### 2. Identifiability taxonomy and unidentifiable classes -/

section Identifiability
variable {d : ℕ}

/-- Global identifiability on $\Omega \subseteq M_{d \times d}(\mathbb{R})$ over horizon $(0, T)$:
distinct matrices in $\Omega$ produce distinct trajectories for some initial state
$\mathbf{x}_0 \in \mathbb{R}^d$ and time $t \in (0, T)$. -/
def IsGloballyIdentifiableOn (Ω : Set (Matrix (Fin d) (Fin d) ℝ)) (T : ℝ) : Prop :=
  ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
    ∃ x₀ : Fin d → ℝ, ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t

/-- Defining proposition for `IsGloballyIdentifiableOn`. -/
theorem isGloballyIdentifiableOn_def (Ω : Set (Matrix (Fin d) (Fin d) ℝ)) (T : ℝ) :
    IsGloballyIdentifiableOn Ω T =
      (∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
        ∃ x₀ : Fin d → ℝ, ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t) := rfl

@[simp, grind =]
theorem isGloballyIdentifiableOn_iff {Ω : Set (Matrix (Fin d) (Fin d) ℝ)} {T : ℝ} :
    IsGloballyIdentifiableOn Ω T ↔
      ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
        ∃ x₀ : Fin d → ℝ, ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t :=
  Iff.rfl

/-- Every homogeneous linear ODE system is globally identifiable on $M_{d \times d}(\mathbb{R})$
over any positive horizon $T > 0$. -/
theorem isGloballyIdentifiableOn_univ {T : ℝ} (hT : 0 < T) :
    IsGloballyIdentifiableOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) T := by
  intro A _ B _ hAB
  by_contra! hEq
  apply hAB
  have ht₀ : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hmulVec : ∀ v : Fin d → ℝ, A *ᵥ v = B *ᵥ v := fun v ↦ by
    let x₀ : Fin d → ℝ := NormedSpace.exp ((-(T / 2)) • A) *ᵥ v
    have hev : odeTrajectory A x₀ =ᶠ[nhds (T / 2)] odeTrajectory B x₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun s hs ↦ hEq x₀ s hs
    have hdA := hasDerivAt_odeTrajectory A x₀ (T / 2)
    have hdB := (hasDerivAt_odeTrajectory B x₀ (T / 2)).congr_of_eventuallyEq hev
    have hderiv := hdA.unique hdB
    have hx₀A : odeTrajectory A x₀ (T / 2) = v := by
      rw [odeTrajectory, exp_smul_mulVec_exp_neg_smul]
    have hx₀B : odeTrajectory B x₀ (T / 2) = v := by rw [← hEq x₀ (T / 2) ht₀, hx₀A]
    rwa [hx₀A, hx₀B] at hderiv
  ext i j
  simpa using congrFun (hmulVec (Pi.single j 1)) i

/-- Locally strong ($\mathbf{x}_0$-)identifiability at $\mathbf{x}_0 \in \mathbb{R}^d$ over
horizon $T$: an open dense $\Omega \subseteq M_{d \times d}(\mathbb{R})$ exists on which distinct
matrices disagree on $(0, \delta t)$ for some $0 < \delta t < T$. -/
def IsInitIdentifiable (x₀ : Fin d → ℝ) (T : ℝ) : Prop :=
  ∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
    ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
      ∃ δt ∈ Set.Ioo 0 T, ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt)

/-- Defining proposition for `IsInitIdentifiable`. -/
theorem isInitIdentifiable_def (x₀ : Fin d → ℝ) (T : ℝ) :
    IsInitIdentifiable x₀ T =
      (∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
        ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
          ∃ δt ∈ Set.Ioo 0 T,
            ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt)) := rfl

@[simp, grind =]
theorem isInitIdentifiable_iff {x₀ : Fin d → ℝ} {T : ℝ} :
    IsInitIdentifiable x₀ T ↔
      ∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
        ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
          ∃ δt ∈ Set.Ioo 0 T,
            ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt) :=
  Iff.rfl

/-- Structural identifiability in dimension $d$ over horizon $T$: open dense subsets
$\Omega \subseteq M_{d \times d}(\mathbb{R})$ and $M^0 \subseteq \mathbb{R}^d$ exist such that
distinct matrices in $\Omega$ disagree from every $\mathbf{x}_0 \in M^0$ on some $(0, \delta t)$. -/
def IsStructurallyIdentifiable (d : ℕ) (T : ℝ) : Prop :=
  ∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
    ∃ M₀ : Set (Fin d → ℝ), IsOpen M₀ ∧ Dense M₀ ∧
      ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ ⦃x₀⦄, x₀ ∈ M₀ →
        ∃ δt ∈ Set.Ioo 0 T, ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt)

/-- Defining proposition for `IsStructurallyIdentifiable`. -/
theorem isStructurallyIdentifiable_def (d : ℕ) (T : ℝ) :
    IsStructurallyIdentifiable d T =
      (∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
        ∃ M₀ : Set (Fin d → ℝ), IsOpen M₀ ∧ Dense M₀ ∧
          ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ ⦃x₀⦄, x₀ ∈ M₀ →
            ∃ δt ∈ Set.Ioo 0 T,
              ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt)) := rfl

@[simp, grind =]
theorem isStructurallyIdentifiable_iff {T : ℝ} :
    IsStructurallyIdentifiable d T ↔
      ∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ), IsOpen Ω ∧ Dense Ω ∧
        ∃ M₀ : Set (Fin d → ℝ), IsOpen M₀ ∧ Dense M₀ ∧
          ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ ⦃x₀⦄, x₀ ∈ M₀ →
            ∃ δt ∈ Set.Ioo 0 T,
              ¬ Set.EqOn (odeTrajectory A x₀) (odeTrajectory B x₀) (Set.Ioo 0 δt) :=
  Iff.rfl

/-- Collective single-trajectory identifiability on $\Omega \subseteq M_{d \times d}(\mathbb{R})$
for a fixed initial state $\mathbf{x}_0 \in \mathbb{R}^d$ over horizon $(0, T)$. -/
def IsSingleTrajectoryIdentifiableOn (Ω : Set (Matrix (Fin d) (Fin d) ℝ)) (x₀ : Fin d → ℝ)
    (T : ℝ) : Prop :=
  ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
    ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t

/-- Defining proposition for `IsSingleTrajectoryIdentifiableOn`. -/
theorem isSingleTrajectoryIdentifiableOn_def (Ω : Set (Matrix (Fin d) (Fin d) ℝ))
    (x₀ : Fin d → ℝ) (T : ℝ) :
    IsSingleTrajectoryIdentifiableOn Ω x₀ T =
      (∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t) := rfl

@[simp, grind =]
theorem isSingleTrajectoryIdentifiableOn_iff {Ω : Set (Matrix (Fin d) (Fin d) ℝ)}
    {x₀ : Fin d → ℝ} {T : ℝ} :
    IsSingleTrajectoryIdentifiableOn Ω x₀ T ↔
      ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t :=
  Iff.rfl

/-- Unconditional identifiability on $\Omega \subseteq M_{d \times d}(\mathbb{R})$ over $(0, T)$:
distinct matrices in $\Omega$ produce distinct trajectories from every nonzero $\mathbf{x}_0$. -/
def IsUnconditionallyIdentifiableOn (Ω : Set (Matrix (Fin d) (Fin d) ℝ)) (T : ℝ) : Prop :=
  ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ x₀ : Fin d → ℝ, x₀ ≠ 0 →
    ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t

/-- Defining proposition for `IsUnconditionallyIdentifiableOn`. -/
theorem isUnconditionallyIdentifiableOn_def (Ω : Set (Matrix (Fin d) (Fin d) ℝ)) (T : ℝ) :
    IsUnconditionallyIdentifiableOn Ω T =
      (∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ x₀ : Fin d → ℝ, x₀ ≠ 0 →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t) := rfl

@[simp, grind =]
theorem isUnconditionallyIdentifiableOn_iff {Ω : Set (Matrix (Fin d) (Fin d) ℝ)} {T : ℝ} :
    IsUnconditionallyIdentifiableOn Ω T ↔
      ∀ ⦃A⦄, A ∈ Ω → ∀ ⦃B⦄, B ∈ Ω → A ≠ B → ∀ x₀ : Fin d → ℝ, x₀ ≠ 0 →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t :=
  Iff.rfl

/-- Pointwise $(A, \mathbf{x}_0)$-identifiability of a single matrix $A$ at $\mathbf{x}_0$ over
$(0, T)$: every $B \ne A$ differs from $A$ along the trajectory from $\mathbf{x}_0$ on $(0, T)$. -/
def IsIdentifiableAt (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) : Prop :=
  ∀ B : Matrix (Fin d) (Fin d) ℝ, B ≠ A →
    ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t

/-- Defining proposition for `IsIdentifiableAt`. -/
theorem isIdentifiableAt_def (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    IsIdentifiableAt A x₀ T =
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B ≠ A →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t) := rfl

@[simp, grind =]
theorem isIdentifiableAt_iff {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} :
    IsIdentifiableAt A x₀ T ↔
      ∀ B : Matrix (Fin d) (Fin d) ℝ, B ≠ A →
        ∃ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t ≠ odeTrajectory B x₀ t :=
  Iff.rfl

/-- Collective single-trajectory identifiability on `Set.univ` implies pointwise
$(A, \mathbf{x}_0)$-identifiability for every matrix $A$. -/
theorem isIdentifiableAt_of_isSingleTrajectoryIdentifiableOn_univ
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ}
    (h : IsSingleTrajectoryIdentifiableOn Set.univ x₀ T) :
    IsIdentifiableAt A x₀ T :=
  fun B hBA ↦ h (Set.mem_univ A) (Set.mem_univ B) hBA.symm

/-- The $(A, \mathbf{x}_0)$-unidentifiable class $[A]_{\mathbf{x}_0}$ over $[0, T]$: all matrices
$B \in M_{d \times d}(\mathbb{R})$ matching the trajectory of $A$ from $\mathbf{x}_0$ on
$[0, T]$. -/
def unidentifiableClass (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {B | ∀ t ∈ Set.Icc 0 T, odeTrajectory A x₀ t = odeTrajectory B x₀ t}

/-- Defining set expression for `unidentifiableClass`. -/
theorem unidentifiableClass_def (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    unidentifiableClass A x₀ T =
      {B | ∀ t ∈ Set.Icc 0 T, odeTrajectory A x₀ t = odeTrajectory B x₀ t} := rfl

@[grind =]
theorem mem_unidentifiableClass_iff {A B : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} :
    B ∈ unidentifiableClass A x₀ T ↔
      ∀ t ∈ Set.Icc 0 T, odeTrajectory A x₀ t = odeTrajectory B x₀ t :=
  Iff.rfl

/-- Every matrix belongs to its own $(A, \mathbf{x}_0)$-unidentifiable class. -/
@[simp]
theorem self_mem_unidentifiableClass (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    A ∈ unidentifiableClass A x₀ T :=
  fun _ _ ↦ rfl

/-- Symmetry of membership in `unidentifiableClass`. -/
theorem mem_unidentifiableClass_symm {A B : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ}
    (h : B ∈ unidentifiableClass A x₀ T) :
    A ∈ unidentifiableClass B x₀ T :=
  fun t ht ↦ (h t ht).symm

/-- Transitivity of membership in `unidentifiableClass`. -/
theorem mem_unidentifiableClass_trans {A B C : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ}
    {T : ℝ} (hAB : B ∈ unidentifiableClass A x₀ T) (hBC : C ∈ unidentifiableClass B x₀ T) :
    C ∈ unidentifiableClass A x₀ T :=
  fun t ht ↦ (hAB t ht).trans (hBC t ht)

/-- Two matrices in the same unidentifiable class share identical unidentifiable classes. -/
theorem unidentifiableClass_eq_of_mem {A B : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ}
    (h : B ∈ unidentifiableClass A x₀ T) :
    unidentifiableClass B x₀ T = unidentifiableClass A x₀ T :=
  Set.ext fun _ ↦ ⟨mem_unidentifiableClass_trans h,
    mem_unidentifiableClass_trans (mem_unidentifiableClass_symm h)⟩

private lemma forall_pow_mulVec_eq_of_eqOn_Ioo {A B : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T)
    (hEq : ∀ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t = odeTrajectory B x₀ t) :
    ∀ k : ℕ, B ^ k *ᵥ x₀ = A ^ k *ᵥ x₀ := by
  have hIoo : ∀ k : ℕ, ∀ t ∈ Set.Ioo 0 T,
      A ^ k *ᵥ odeTrajectory A x₀ t = B ^ k *ᵥ odeTrajectory B x₀ t := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hEq t ht
    | succ k ih =>
      intro t ht
      have hev : (fun s ↦ A ^ k *ᵥ odeTrajectory A x₀ s) =ᶠ[nhds t]
          (fun s ↦ B ^ k *ᵥ odeTrajectory B x₀ s) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih s hs
      have hdA := hasDerivAt_mulVec_odeTrajectory A (A ^ k) x₀ t
      have hdB := (hasDerivAt_mulVec_odeTrajectory B (B ^ k) x₀ t).congr_of_eventuallyEq hev
      simpa [pow_succ] using hdA.unique hdB
  intro k
  have hcontA : Continuous fun t ↦ A ^ k *ᵥ odeTrajectory A x₀ t :=
    (A ^ k).mulVecLin.toContinuousLinearMap.continuous.comp (continuous_odeTrajectory A x₀)
  have hcontB : Continuous fun t ↦ B ^ k *ᵥ odeTrajectory B x₀ t :=
    (B ^ k).mulVecLin.toContinuousLinearMap.continuous.comp (continuous_odeTrajectory B x₀)
  have hcl : Set.Icc 0 T ⊆ {t : ℝ | A ^ k *ᵥ odeTrajectory A x₀ t =
      B ^ k *ᵥ odeTrajectory B x₀ t} := by
    rw [← closure_Ioo hT.ne]
    exact closure_minimal (hIoo k) (isClosed_eq hcontA hcontB)
  simpa using (hcl ⟨le_rfl, hT.le⟩).symm

private lemma odeTrajectory_eq_of_forall_pow_mulVec_eq {A B : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} (hpow : ∀ k : ℕ, B ^ k *ᵥ x₀ = A ^ k *ᵥ x₀) (t : ℝ) :
    odeTrajectory A x₀ t = odeTrajectory B x₀ t :=
  (hasSum_odeTrajectory A x₀ t).unique
    ((hasSum_odeTrajectory B x₀ t).congr_fun fun k ↦ by rw [hpow k])

/-- Over a positive horizon $T > 0$, membership in `unidentifiableClass A x₀ T` is
equivalent to trajectory agreement on $(0, T)$. -/
theorem mem_unidentifiableClass_iff_Ioo {A B : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass A x₀ T ↔
      ∀ t ∈ Set.Ioo 0 T, odeTrajectory A x₀ t = odeTrajectory B x₀ t :=
  ⟨fun h t ht ↦ h t (Set.Ioo_subset_Icc_self ht),
    fun h t _ ↦ odeTrajectory_eq_of_forall_pow_mulVec_eq
      (forall_pow_mulVec_eq_of_eqOn_Ioo hT h) t⟩

/-- Over a positive horizon $T > 0$, $B \in [A]_{\mathbf{x}_0}$ if and only if
$B^k \mathbf{x}_0 = A^k \mathbf{x}_0$ for every $k \in \mathbb{N}$. -/
theorem mem_unidentifiableClass_iff_forall_pow {A B : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass A x₀ T ↔ ∀ k : ℕ, B ^ k *ᵥ x₀ = A ^ k *ᵥ x₀ :=
  ⟨fun h ↦ forall_pow_mulVec_eq_of_eqOn_Ioo hT ((mem_unidentifiableClass_iff_Ioo hT).mp h),
    fun h t _ ↦ odeTrajectory_eq_of_forall_pow_mulVec_eq h t⟩

/-- Over a positive horizon $T > 0$, $B \in [A]_{\mathbf{x}_0}$ if and only if the trajectories
agree across all $t \in \mathbb{R}$. -/
theorem mem_unidentifiableClass_iff_forall_real {A B : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass A x₀ T ↔ ∀ t : ℝ, odeTrajectory A x₀ t = odeTrajectory B x₀ t :=
  ⟨fun h t ↦ odeTrajectory_eq_of_forall_pow_mulVec_eq
      ((mem_unidentifiableClass_iff_forall_pow hT).mp h) t,
    fun h t _ ↦ h t⟩

/-- Over a positive horizon $T > 0$, $A$ is identifiable at $\mathbf{x}_0$ if and only if
$[A]_{\mathbf{x}_0} = \{A\}$. -/
theorem isIdentifiableAt_iff_unidentifiableClass_eq_singleton
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ unidentifiableClass A x₀ T = {A} := by
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h ↦ ⟨self_mem_unidentifiableClass A x₀ T, fun B hB ↦ ?_⟩,
    fun ⟨_, huniq⟩ B hBA ↦ ?_⟩
  · by_contra hBA
    obtain ⟨t, ht, hne⟩ := h B hBA
    exact hne ((mem_unidentifiableClass_iff_Ioo hT).mp hB t ht)
  · by_contra! hEq
    exact hBA (huniq B ((mem_unidentifiableClass_iff_Ioo hT).mpr hEq))

end Identifiability

/-- Pointwise $(A, \mathbf{x}_0)$-identifiability is strictly weaker than collective
single-trajectory identifiability on $M_{2 \times 2}(\mathbb{R})$: there exist
$A \in M_{2 \times 2}(\mathbb{R})$ and $\mathbf{x}_0 \in \mathbb{R}^2$ such that $A$ is
identifiable at $\mathbf{x}_0$ over $(0, 1)$, whereas $M_{2 \times 2}(\mathbb{R})$ is not
collectively identifiable from $\mathbf{x}_0$. -/
theorem exists_isIdentifiableAt_and_not_isSingleTrajectoryIdentifiableOn_univ :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ),
      IsIdentifiableAt A x₀ 1 ∧ ¬ IsSingleTrajectoryIdentifiableOn Set.univ x₀ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let x₀ : Fin 2 → ℝ := Pi.single 0 1
  refine ⟨A, x₀, ?_, ?_⟩
  · rw [isIdentifiableAt_iff_unidentifiableClass_eq_singleton zero_lt_one,
      Set.eq_singleton_iff_unique_mem]
    refine ⟨self_mem_unidentifiableClass A x₀ 1, fun B hB ↦ ?_⟩
    have hpow := (mem_unidentifiableClass_iff_forall_pow zero_lt_one).mp hB
    have hAx₀ : A *ᵥ x₀ = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [A, x₀, mulVec, dotProduct]
    have hBx₀ : B *ᵥ x₀ = Pi.single 1 1 := by simpa [hAx₀] using hpow 1
    have hB2 : B *ᵥ Pi.single 1 1 = 0 := by
      have hA2 : A ^ 2 *ᵥ x₀ = 0 := by
        rw [sq, ← mulVec_mulVec, hAx₀]
        ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
      have h2 := hpow 2
      rwa [sq, ← mulVec_mulVec, hBx₀, hA2] at h2
    ext i j
    fin_cases j
    · simpa [x₀, mulVec, dotProduct, Fin.sum_univ_two] using
        (congrFun hBx₀ i).trans (congrFun hAx₀ i).symm
    · have := congrFun hB2 i
      fin_cases i <;> simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using this
  · intro hcoll
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    have hne : B₁ ≠ B₂ := fun hEq ↦ by
      have := congrFun (congrFun hEq 1) 1; simp [B₁, B₂] at this
    obtain ⟨t, _, ht_ne⟩ := hcoll (Set.mem_univ B₁) (Set.mem_univ B₂) hne
    refine ht_ne (odeTrajectory_eq_of_forall_pow_mulVec_eq (fun k ↦ ?_) t)
    cases k with
    | zero => simp
    | succ k =>
      have hB₂0 : B₂ *ᵥ x₀ = 0 := by
        ext i; fin_cases i <;> simp [B₂, x₀, mulVec, dotProduct]
      rw [pow_succ, ← mulVec_mulVec, hB₂0, mulVec_zero,
        pow_succ, ← mulVec_mulVec, show B₁ *ᵥ x₀ = 0 by simp [B₁], mulVec_zero]

/-! ### 3. Invariant subspaces, Stanhope's criterion, and generic distinct eigenvalues -/

section InvariantSubspace
variable {d : ℕ}

/-- A linear subspace $L \subseteq \mathbb{R}^d$ is $A$-invariant if $A\mathbf{x} \in L$ for all
$\mathbf{x} \in L$. -/
def IsInvariantSubspace (A : Matrix (Fin d) (Fin d) ℝ) (L : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∀ x ∈ L, A *ᵥ x ∈ L

/-- Defining proposition for `IsInvariantSubspace`. -/
theorem isInvariantSubspace_def (A : Matrix (Fin d) (Fin d) ℝ) (L : Submodule ℝ (Fin d → ℝ)) :
    IsInvariantSubspace A L = (∀ x ∈ L, A *ᵥ x ∈ L) := rfl

@[grind =]
theorem isInvariantSubspace_iff {A : Matrix (Fin d) (Fin d) ℝ} {L : Submodule ℝ (Fin d → ℝ)} :
    IsInvariantSubspace A L ↔ ∀ x ∈ L, A *ᵥ x ∈ L :=
  Iff.rfl

/-- A subspace $L \subseteq \mathbb{R}^d$ is a proper invariant subspace of $A$ if it is
$A$-invariant and $L \ne \top$. -/
def IsProperInvariantSubspace (A : Matrix (Fin d) (Fin d) ℝ)
    (L : Submodule ℝ (Fin d → ℝ)) : Prop :=
  IsInvariantSubspace A L ∧ L ≠ ⊤

/-- Defining proposition for `IsProperInvariantSubspace`. -/
theorem isProperInvariantSubspace_def (A : Matrix (Fin d) (Fin d) ℝ)
    (L : Submodule ℝ (Fin d → ℝ)) :
    IsProperInvariantSubspace A L = (IsInvariantSubspace A L ∧ L ≠ ⊤) := rfl

@[simp, grind =]
theorem isProperInvariantSubspace_iff {A : Matrix (Fin d) (Fin d) ℝ}
    {L : Submodule ℝ (Fin d → ℝ)} :
    IsProperInvariantSubspace A L ↔ IsInvariantSubspace A L ∧ L ≠ ⊤ :=
  Iff.rfl

/-- Compatibility between `Module.End.invtSubmodule A.mulVecLin` and
`IsInvariantSubspace`. -/
theorem mem_invtSubmodule_mulVecLin_iff {A : Matrix (Fin d) (Fin d) ℝ}
    {L : Submodule ℝ (Fin d → ℝ)} :
    L ∈ Module.End.invtSubmodule A.mulVecLin ↔ IsInvariantSubspace A L :=
  Iff.rfl

/-- The zero subspace `⊥` is invariant under every matrix $A$. -/
@[simp]
theorem isInvariantSubspace_bot (A : Matrix (Fin d) (Fin d) ℝ) : IsInvariantSubspace A ⊥ :=
  fun _ hx ↦ by rw [(Submodule.mem_bot ℝ).mp hx, mulVec_zero]; exact Submodule.zero_mem ⊥

/-- The full space `⊤` is invariant under every matrix $A$. -/
@[simp]
theorem isInvariantSubspace_top (A : Matrix (Fin d) (Fin d) ℝ) : IsInvariantSubspace A ⊤ :=
  fun _ _ ↦ Submodule.mem_top

/-- The intersection $L_1 \sqcap L_2$ of two $A$-invariant subspaces is $A$-invariant. -/
theorem isInvariantSubspace_inf {A : Matrix (Fin d) (Fin d) ℝ}
    {L₁ L₂ : Submodule ℝ (Fin d → ℝ)} (h₁ : IsInvariantSubspace A L₁)
    (h₂ : IsInvariantSubspace A L₂) :
    IsInvariantSubspace A (L₁ ⊓ L₂) :=
  fun _ hx ↦ ⟨h₁ _ hx.1, h₂ _ hx.2⟩

/-- The linear span $L_1 \sqcup L_2$ of two $A$-invariant subspaces is $A$-invariant. -/
theorem isInvariantSubspace_sup {A : Matrix (Fin d) (Fin d) ℝ}
    {L₁ L₂ : Submodule ℝ (Fin d → ℝ)} (h₁ : IsInvariantSubspace A L₁)
    (h₂ : IsInvariantSubspace A L₂) :
    IsInvariantSubspace A (L₁ ⊔ L₂) :=
  Module.End.invtSubmodule.sup_mem (f := A.mulVecLin) h₁ h₂

/-- If $L$ is $A$-invariant and $\mathbf{x} \in L$, then $A^k \mathbf{x} \in L$ for all
$k \in \mathbb{N}$. -/
theorem pow_mulVec_mem_of_isInvariantSubspace {A : Matrix (Fin d) (Fin d) ℝ}
    {L : Submodule ℝ (Fin d → ℝ)} (hL : IsInvariantSubspace A L) {x : Fin d → ℝ} (hx : x ∈ L)
    (k : ℕ) :
    A ^ k *ᵥ x ∈ L := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hL _ ih

/-- If $L$ is $A$-invariant and $\mathbf{x}_0 \in L$, then $e^{tA}\mathbf{x}_0 \in L$ for all
$t \in \mathbb{R}$. -/
theorem odeTrajectory_mem_of_isInvariantSubspace {A : Matrix (Fin d) (Fin d) ℝ}
    {L : Submodule ℝ (Fin d → ℝ)} (hL : IsInvariantSubspace A L) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ L) (t : ℝ) :
    odeTrajectory A x₀ t ∈ L :=
  L.isClosed_of_finiteDimensional.mem_of_tendsto (hasSum_odeTrajectory A x₀ t)
    (Filter.Eventually.of_forall fun _ ↦
      L.sum_mem fun k _ ↦ L.smul_mem _ (pow_mulVec_mem_of_isInvariantSubspace hL hx₀ k))

/-- $\mathrm{span}_{\mathbb{R}}\{v\}$ is $A$-invariant if and only if $A v = \mu v$ for some
$\mu \in \mathbb{R}$. -/
theorem isInvariantSubspace_span_singleton_iff {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} :
    IsInvariantSubspace A (Submodule.span ℝ {v}) ↔ ∃ μ : ℝ, A *ᵥ v = μ • v := by
  refine ⟨fun h ↦ ?_, fun ⟨μ, hμ⟩ x hx ↦ ?_⟩
  · obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (h v (Submodule.mem_span_singleton_self v))
    exact ⟨μ, hμ.symm⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, hμ]
    exact Submodule.mem_span_singleton.mpr ⟨c * μ, (smul_smul c μ v).symm⟩

/-- One-dimensional $A$-invariant subspaces of $\mathbb{R}^d$ are precisely the lines generated by
real eigenvectors of $A$. -/
theorem isInvariantSubspace_and_finrank_eq_one_iff {A : Matrix (Fin d) (Fin d) ℝ}
    {L : Submodule ℝ (Fin d → ℝ)} :
    IsInvariantSubspace A L ∧ Module.finrank ℝ L = 1 ↔
      ∃ (μ : ℝ) (v : Fin d → ℝ), v ≠ 0 ∧ A *ᵥ v = μ • v ∧ L = Submodule.span ℝ {v} := by
  refine ⟨fun ⟨hL, hdim⟩ ↦ ?_, fun ⟨μ, v, hv, hAv, hL_eq⟩ ↦ ?_⟩
  · obtain ⟨⟨v, hvL⟩, hv_span⟩ := finrank_eq_one_iff'.mp hdim
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_span.1 (Subtype.ext h0)
    have hspan_eq : L = Submodule.span ℝ {v} := by
      refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem v L).mpr hvL)
      obtain ⟨c, hc⟩ := hv_span.2 ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    rw [hspan_eq] at hL
    obtain ⟨μ, hμ⟩ := isInvariantSubspace_span_singleton_iff.mp hL
    exact ⟨μ, v, hv_ne, hμ, hspan_eq⟩
  · subst hL_eq
    exact ⟨isInvariantSubspace_span_singleton_iff.mpr ⟨μ, hAv⟩, finrank_span_singleton hv⟩

/-- The Krylov power span $\mathrm{span}_{\mathbb{R}}\{A^k \mathbf{x}_0 : k \in \mathbb{N}\}$ is
$A$-invariant. -/
theorem isInvariantSubspace_span_pow (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    IsInvariantSubspace A (Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)) := by
  intro x hx
  refine Submodule.span_induction
    (p := fun y _ ↦ A *ᵥ y ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀))
    (fun _ hy ↦ by
      rcases hy with ⟨k, rfl⟩
      rw [mulVec_mulVec, ← pow_succ']
      exact Submodule.subset_span ⟨k + 1, rfl⟩)
    (by simp)
    (fun u v _ _ hu hv ↦ by rw [mulVec_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c hu) hx

/-- The Kalman reachable submodule of `(A, replicateCol Unit x₀)` equals the Krylov subspace
$\mathrm{span}_{\mathbb{R}}\{A^k \mathbf{x}_0 : k \in \mathbb{N}\}$. -/
theorem reachableSubmodule_replicateCol_unit (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    A.reachableSubmodule (Matrix.replicateCol Unit x₀) =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) := by
  rw [reachableSubmodule_def]
  refine le_antisymm (iSup_le fun k ↦ ?_) (Submodule.span_le.mpr ?_)
  · rintro y ⟨u, rfl⟩
    have hu : (A ^ k * Matrix.replicateCol Unit x₀) *ᵥ u = (u ()) • (A ^ k *ᵥ x₀) := by
      ext i
      simp [mulVec, dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply, Finset.mul_sum,
        mul_comm]
    change (A ^ k * Matrix.replicateCol Unit x₀) *ᵥ u ∈ _
    rw [hu]
    exact Submodule.smul_mem _ (u ()) (Submodule.subset_span ⟨k, rfl⟩)
  · rintro y ⟨k, rfl⟩
    refine le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * Matrix.replicateCol Unit x₀).mulVecLin)) k
      ⟨fun _ ↦ 1, ?_⟩
    ext i; simp [mulVec, dotProduct, Matrix.replicateCol_apply]

/-- Over $T > 0$, the trajectory span $\mathrm{span}_{\mathbb{R}}(\mathbf{x}([0, T]))$ equals the
Krylov subspace $\mathrm{span}_{\mathbb{R}}\{A^k \mathbf{x}_0 : k \in \mathbb{N}\}$. -/
theorem span_odeTrajectory_Icc_eq_span_pow (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) :
    Submodule.span ℝ (odeTrajectory A x₀ '' Set.Icc 0 T) =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) := by
  let K_pow : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
  let K_Ioo : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (odeTrajectory A x₀ '' Set.Ioo 0 T)
  let K_Icc : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (odeTrajectory A x₀ '' Set.Icc 0 T)
  have hx₀_pow : x₀ ∈ K_pow := by
    simpa using (Submodule.subset_span ⟨0, rfl⟩ : A ^ 0 *ᵥ x₀ ∈ K_pow)
  have hIcc_le_pow : K_Icc ≤ K_pow := Submodule.span_le.mpr <| by
    rintro _ ⟨t, _, rfl⟩
    exact odeTrajectory_mem_of_isInvariantSubspace (isInvariantSubspace_span_pow A x₀) hx₀_pow t
  have hIoo_le_Icc : K_Ioo ≤ K_Icc :=
    Submodule.span_mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hIoo_inv : IsInvariantSubspace A K_Ioo := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ ↦ A *ᵥ z ∈ K_Ioo) (fun _ hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [mulVec_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c hu) hy
    rcases hz with ⟨t, ht, rfl⟩
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_odeTrajectory A x₀ t)
    have hnhds : {h : ℝ | t + h ∈ Set.Ioo 0 T} ∈ nhds (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_Ioo.mem_nhds ht)
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ,
        h⁻¹ • (odeTrajectory A x₀ (t + h) - odeTrajectory A x₀ t) ∈ K_Ioo := by
      filter_upwards [nhdsWithin_le_nhds hnhds] with h hh
      exact K_Ioo.smul_mem h⁻¹
        (sub_mem (Submodule.subset_span ⟨t + h, hh, rfl⟩) (Submodule.subset_span ⟨t, ht, rfl⟩))
    exact K_Ioo.isClosed_of_finiteDimensional.mem_of_tendsto hslope hev
  have hx₀_Ioo : x₀ ∈ K_Ioo := by
    have hseq : ∀ n : ℕ, T / ((n : ℝ) + 2) ∈ Set.Ioo 0 T := fun n ↦ by
      refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
    have htend : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have htraj_tend : Filter.Tendsto
        (fun n : ℕ ↦ odeTrajectory A x₀ (T / ((n : ℝ) + 2))) Filter.atTop (nhds x₀) := by
      simpa only [Function.comp_def, odeTrajectory_zero] using
        (continuous_odeTrajectory A x₀).continuousAt.tendsto.comp htend
    exact K_Ioo.isClosed_of_finiteDimensional.mem_of_tendsto htraj_tend
      (Filter.Eventually.of_forall fun n ↦ Submodule.subset_span ⟨_, hseq n, rfl⟩)
  have hpow_le_Ioo : K_pow ≤ K_Ioo := Submodule.span_le.mpr <| by
    rintro _ ⟨k, rfl⟩
    exact pow_mulVec_mem_of_isInvariantSubspace hIoo_inv hx₀_Ioo k
  exact le_antisymm hIcc_le_pow (hpow_le_Ioo.trans hIoo_le_Icc)

/-- Over $T > 0$, $A$ is identifiable at $\mathbf{x}_0$ if and only if the Krylov subspace
$\mathrm{span}_{\mathbb{R}}\{A^k \mathbf{x}_0 : k \in \mathbb{N}\}$ equals $\mathbb{R}^d$. -/
theorem isIdentifiableAt_iff_span_pow_eq_top {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔
      Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) = ⊤ := by
  let K : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
  rw [isIdentifiableAt_iff_unidentifiableClass_eq_singleton hT, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun ⟨_, huniq⟩ ↦ ?_, fun htop ↦ ⟨self_mem_unidentifiableClass A x₀ T, fun B hB ↦ ?_⟩⟩
  · by_contra hK_ne
    obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl K
    have hC_ne : C ≠ ⊥ := fun hC0 ↦ hK_ne (by simpa [hC0] using hCompl.sup_eq_top)
    obtain ⟨w, hwC, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let P : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      C.subtype.comp (C.projectionOnto K hCompl.symm)
    let E : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' P
    have hEw : E *ᵥ w = w := by
      simp [E, P, Submodule.projectionOnto_apply_of_mem_left hCompl.symm hwC]
    have hBA : A + E ≠ A := fun hEq ↦ hw_ne <| by
      have hE0 : E = 0 := add_eq_left.mp hEq
      simpa [hE0] using hEw.symm
    have hmem : A + E ∈ unidentifiableClass A x₀ T := by
      rw [mem_unidentifiableClass_iff_forall_pow hT]
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let y : Fin d → ℝ := A ^ k *ᵥ x₀
        have hyK : y ∈ K := Submodule.subset_span ⟨k, rfl⟩
        have hEy : E *ᵥ y = 0 := by
          rw [LinearMap.toMatrix'_mulVec]
          simp [P, Submodule.projectionOnto_apply_of_mem_right hCompl.symm hyK]
        rw [pow_succ', ← mulVec_mulVec, ih, add_mulVec, hEy, add_zero, mulVec_mulVec, ← pow_succ']
    exact hBA (huniq (A + E) hmem)
  · have hpow := (mem_unidentifiableClass_iff_forall_pow hT).mp hB
    have hagree : ∀ v ∈ K, B *ᵥ v = A *ᵥ v := fun v hv ↦
      Submodule.span_induction (p := fun y _ ↦ B *ᵥ y = A *ᵥ y)
        (fun _ hy ↦ by
          rcases hy with ⟨k, rfl⟩
          dsimp only
          calc
            B *ᵥ (A ^ k *ᵥ x₀) = B *ᵥ (B ^ k *ᵥ x₀) := by rw [hpow k]
            _ = B ^ (k + 1) *ᵥ x₀ := by rw [mulVec_mulVec, ← pow_succ']
            _ = A ^ (k + 1) *ᵥ x₀ := hpow (k + 1)
            _ = A *ᵥ (A ^ k *ᵥ x₀) := by rw [pow_succ', mulVec_mulVec])
        (by simp)
        (fun u w _ _ hu hw ↦ by rw [mulVec_add, mulVec_add, hu, hw])
        (fun c u _ hu ↦ by rw [mulVec_smul, mulVec_smul, hu]) hv
    ext i j
    have hj : Pi.single j (1 : ℝ) ∈ K := by
      change Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
      rw [htop]; exact Submodule.mem_top
    simpa using congrFun (hagree (Pi.single j 1) hj) i

/-- Over $T > 0$, $A$ is identifiable at $\mathbf{x}_0$ if and only if $\mathbf{x}_0$ does not
belong to any proper $A$-invariant subspace of $\mathbb{R}^d$. -/
theorem isIdentifiableAt_iff_forall_isProperInvariantSubspace
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ ∀ L, IsProperInvariantSubspace A L → x₀ ∉ L := by
  rw [isIdentifiableAt_iff_span_pow_eq_top hT]
  let K : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
  refine ⟨fun hK L ⟨hL_inv, hL_ne⟩ hx₀ ↦ hL_ne ?_, fun h ↦ ?_⟩
  · refine top_unique (hK ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact pow_mulVec_mem_of_isInvariantSubspace hL_inv hx₀ k
  · by_contra hK_ne
    exact h K ⟨isInvariantSubspace_span_pow A x₀, hK_ne⟩
      (by simpa using (Submodule.subset_span ⟨0, rfl⟩ : A ^ 0 *ᵥ x₀ ∈ K))

/-- Over $T > 0$, $A$ is identifiable at $\mathbf{x}_0$ if and only if the trajectory values
$\{\mathbf{x}(t \mid A, \mathbf{x}_0) : t \in [0, T]\}$ span $\mathbb{R}^d$. -/
theorem isIdentifiableAt_iff_span_odeTrajectory_Icc_eq_top
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔
      Submodule.span ℝ (odeTrajectory A x₀ '' Set.Icc 0 T) = ⊤ := by
  rw [isIdentifiableAt_iff_span_pow_eq_top hT, span_odeTrajectory_Icc_eq_span_pow A x₀ hT]

/-- Over $T > 0$, $A$ is identifiable at $\mathbf{x}_0$ if and only if the single-input pair
`(A, replicateCol Unit x₀)` is Kalman controllable. -/
theorem isIdentifiableAt_iff_isControllable {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ A.IsControllable (Matrix.replicateCol Unit x₀) := by
  rw [isIdentifiableAt_iff_span_pow_eq_top hT, isControllable_iff,
    reachableSubmodule_replicateCol_unit]

end InvariantSubspace

section GenericDistinctEigenvalues
variable {d : ℕ}

private noncomputable def charpolyDiscrMvPoly (d : ℕ) : MvPolynomial (Fin d × Fin d) ℝ :=
  (Matrix.charpoly.univ ℝ (Fin d)).discr

private lemma eval_charpolyDiscrMvPoly (A : Matrix (Fin d) (Fin d) ℝ) :
    MvPolynomial.eval (fun p : Fin d × Fin d ↦ A p.1 p.2) (charpolyDiscrMvPoly d) =
      A.charpoly.discr := by
  let φ : MvPolynomial (Fin d × Fin d) ℝ →+* ℝ :=
    MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun p : Fin d × Fin d ↦ A p.1 p.2)
  have hmap : (Matrix.charpoly.univ ℝ (Fin d)).map φ = A.charpoly := by
    dsimp only [φ]; rw [Matrix.charpoly.univ_map_eval₂Hom]; congr 1
  have hdiscr := (Matrix.charpoly.univ_monic ℝ (Fin d)).discr_map φ
  rw [hmap] at hdiscr
  exact hdiscr.symm

private lemma charpoly_separable_iff_eval_ne_zero (A : Matrix (Fin d) (Fin d) ℝ) :
    A.charpoly.Separable ↔
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ A p.1 p.2) (charpolyDiscrMvPoly d) ≠ 0 := by
  rw [eval_charpolyDiscrMvPoly, A.charpoly_monic.discr_ne_zero_iff]

private lemma charpolyDiscrMvPoly_ne_zero (d : ℕ) : charpolyDiscrMvPoly d ≠ 0 := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i : Fin d ↦ (i : ℝ)
  have hsep : D.charpoly.Separable := by
    rw [Matrix.charpoly_diagonal]
    refine Polynomial.separable_prod' (fun i _ j _ hij ↦ ?_)
      (fun _ _ ↦ Polynomial.separable_X_sub_C)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr fun hEq ↦ hij (Fin.ext (Nat.cast_injective hEq))))
  exact fun h0 ↦ (charpoly_separable_iff_eval_ne_zero D).mp hsep (by simp [h0])

private lemma continuous_mvPolynomial_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ ↦ MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

/-- The set of real $d \times d$ matrices whose characteristic polynomial is separable is open in
$M_{d \times d}(\mathbb{R})$. -/
theorem isOpen_setOf_charpoly_separable :
    IsOpen {A : Matrix (Fin d) (Fin d) ℝ | A.charpoly.Separable} := by
  have heq : {A : Matrix (Fin d) (Fin d) ℝ | A.charpoly.Separable} =
      (fun A : Matrix (Fin d) (Fin d) ℝ ↦
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ A p.1 p.2)
          (charpolyDiscrMvPoly d)) ⁻¹' {0}ᶜ :=
    Set.ext charpoly_separable_iff_eval_ne_zero
  rw [heq]
  refine isOpen_compl_singleton.preimage
    ((continuous_mvPolynomial_eval (charpolyDiscrMvPoly d)).comp (continuous_pi fun p ↦ ?_))
  exact (continuous_apply p.2).comp (continuous_apply p.1)

/-- The set of real $d \times d$ matrices whose characteristic polynomial is not separable has
product Lebesgue measure zero. -/
theorem volume_compl_setOf_charpoly_separable :
    MeasureTheory.volume {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} = 0 := by
  let Pσ : MvPolynomial (Σ _ : Fin d, Fin d) ℝ :=
    MvPolynomial.rename (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm (charpolyDiscrMvPoly d)
  have hPσ : Pσ ≠ 0 :=
    (map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm.injective)).mpr
      (charpolyDiscrMvPoly_ne_zero d)
  let e : Matrix (Fin d) (Fin d) ℝ ≃ᵐ ((Σ _ : Fin d, Fin d) → ℝ) :=
    (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm.trans
      (MeasurableEquiv.piCurry (fun _ : Fin d ↦ fun _ : Fin d ↦ ℝ)).symm
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume := by
    have ho := (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm
      (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ)
    simp only [MeasureTheory.volume_pi] at ho ⊢
    exact ((TauCeti.measurePreserving_piCurry
      (fun _ : Fin d ↦ fun _ : Fin d ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))).symm
      (MeasurableEquiv.piCurry _)).comp ho
  have hpre : {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} =
      e ⁻¹' {x : (Σ _ : Fin d, Fin d) → ℝ | MvPolynomial.eval x Pσ = 0} := by
    ext A
    have hev : MvPolynomial.eval (e A) Pσ =
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ A p.1 p.2) (charpolyDiscrMvPoly d) := by
      rw [MvPolynomial.eval_rename]
      congr 1
    simp [charpoly_separable_iff_eval_ne_zero, hev]
  rw [hpre, hmp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero Pσ).nullMeasurableSet]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero Pσ hPσ

/-- The set of real $d \times d$ matrices whose characteristic polynomial is separable is dense in
$M_{d \times d}(\mathbb{R})$. -/
theorem dense_setOf_charpoly_separable :
    Dense {A : Matrix (Fin d) (Fin d) ℝ | A.charpoly.Separable} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨A₀, hA₀⟩
  by_contra hemp
  let f : (Fin d × Fin d → ℝ) ≃ₜ Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      invFun := fun A p ↦ A p.1 p.2
      left_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun A ↦ by ext i j; rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
      continuous_invFun :=
        continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1) }
  have hpos : MeasureTheory.volume (f ⁻¹' U) ≠ 0 :=
    (hU.preimage f.continuous).measure_ne_zero MeasureTheory.volume ⟨f.symm A₀, by simpa using hA₀⟩
  have hV_sub : f ⁻¹' U ⊆ {x : Fin d × Fin d → ℝ |
      MvPolynomial.eval x (charpolyDiscrMvPoly d) = 0} := fun x hx ↦ by
    have hnot : ¬ (f x).charpoly.Separable := fun hsep ↦ hemp ⟨f x, hx, hsep⟩
    have hfx : (fun p : Fin d × Fin d ↦ f x p.1 p.2) = x := funext fun ⟨_, _⟩ ↦ rfl
    rw [charpoly_separable_iff_eval_ne_zero, not_not, hfx] at hnot
    exact hnot
  exact hpos (MeasureTheory.measure_mono_null hV_sub
    (MvPolynomial.volume_setOfPred_eval_eq_zero (charpolyDiscrMvPoly d)
      (charpolyDiscrMvPoly_ne_zero d)))

/-- Under the standard real Gaussian $d \times d$ matrix law (`stdGaussianMatrix d d`), the set of
matrices whose characteristic polynomial is not separable has probability zero. -/
theorem stdGaussianMatrix_compl_setOf_charpoly_separable :
    (TauCeti.Probability.stdGaussianMatrix d d)
      {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} = 0 := by
  let hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d d
  have hpre : {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} =
      (fun A : Matrix (Fin d) (Fin d) ℝ ↦ fun p : Fin d × Fin d ↦ A p.1 p.2) ⁻¹'
        {x : Fin d × Fin d → ℝ | MvPolynomial.eval x (charpolyDiscrMvPoly d) = 0} := by
    ext A; simp [charpoly_separable_iff_eval_ne_zero]
  rw [hpre, hmp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero (charpolyDiscrMvPoly d)).nullMeasurableSet]
  let _ : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero
    (fun _ : Fin d × Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
    (charpolyDiscrMvPoly d) (charpolyDiscrMvPoly_ne_zero d)

end GenericDistinctEigenvalues

/-! ### 4. Section 5 inhomogeneous linear ODE homogenization -/

section InhomogeneousHomogenization
variable {d : ℕ}

/-- Augmented state vector $\mathbf{z} = (\mathbf{x}, 1)' \in \mathbb{R}^{d+1}$ embedding an
inhomogeneous state $\mathbf{x} \in \mathbb{R}^d$ into $\mathbb{R}^{d+1}$. -/
def augmentedState (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc x 1

/-- Defining expression for `augmentedState`. -/
theorem augmentedState_def (x : Fin d → ℝ) : augmentedState x = Fin.snoc x 1 := rfl

@[simp, grind =]
theorem augmentedState_castSucc (x : Fin d → ℝ) (i : Fin d) :
    augmentedState x i.castSucc = x i := by simp [augmentedState]

@[simp, grind =]
theorem augmentedState_last (x : Fin d → ℝ) : augmentedState x (Fin.last d) = 1 := by
  simp [augmentedState]

/-- Injectivity of `augmentedState`. -/
theorem augmentedState_injective : Function.Injective (@augmentedState d) := fun _ _ hxy ↦ by
  ext i; simpa using congrFun hxy i.castSucc

@[simp]
theorem augmentedState_inj {x y : Fin d → ℝ} : augmentedState x = augmentedState y ↔ x = y :=
  augmentedState_injective.eq_iff

/-- Augmented $(d + 1) \times (d + 1)$ system matrix
$\breve{A} = \bigl[\begin{smallmatrix} A & b \\ 0_d & 0 \end{smallmatrix}\bigr]$ homogenizing the
inhomogeneous linear ODE $D\mathbf{x}(t) = A\mathbf{x}(t) + b$. -/
def augmentedSystemMatrix (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases 0 (fun i₀ ↦ Fin.lastCases (b i₀) (fun j₀ ↦ A i₀ j₀) j) i

/-- Defining block entry formula for `augmentedSystemMatrix`. -/
theorem augmentedSystemMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    augmentedSystemMatrix A b = Matrix.of fun i j ↦
      Fin.lastCases 0 (fun i₀ ↦ Fin.lastCases (b i₀) (fun j₀ ↦ A i₀ j₀) j) i := rfl

@[simp, grind =]
theorem augmentedSystemMatrix_castSucc_castSucc (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (i j : Fin d) :
    augmentedSystemMatrix A b i.castSucc j.castSucc = A i j := by simp [augmentedSystemMatrix]

@[simp, grind =]
theorem augmentedSystemMatrix_castSucc_last (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (i : Fin d) :
    augmentedSystemMatrix A b i.castSucc (Fin.last d) = b i := by simp [augmentedSystemMatrix]

@[simp, grind =]
theorem augmentedSystemMatrix_last (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (j : Fin (d + 1)) :
    augmentedSystemMatrix A b (Fin.last d) j = 0 := by simp [augmentedSystemMatrix]

/-- Action of `augmentedSystemMatrix A b` on `augmentedState x`:
$\breve{A}(\mathbf{x}, 1)' = (A\mathbf{x} + b, 0)'$. -/
@[simp, grind =]
theorem augmentedSystemMatrix_mulVec_augmentedState (A : Matrix (Fin d) (Fin d) ℝ)
    (b x : Fin d → ℝ) :
    augmentedSystemMatrix A b *ᵥ augmentedState x = Fin.snoc (A *ᵥ x + b) 0 := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Pointwise derivative equivalence between $D\mathbf{x}(t) = A\mathbf{x}(t) + b$ and
$D\mathbf{z}(t) = \breve{A}\mathbf{z}(t)$ for $\mathbf{z}(t) = (\mathbf{x}(t), 1)'$. -/
theorem hasDerivAt_augmentedState_iff {A : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    {x : ℝ → Fin d → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ augmentedState (x s))
      (augmentedSystemMatrix A b *ᵥ augmentedState (x t)) t ↔
      HasDerivAt x (A *ᵥ x t + b) t := by
  rw [augmentedSystemMatrix_mulVec_augmentedState, hasDerivAt_pi, hasDerivAt_pi,
    Fin.forall_fin_succ']
  simp [hasDerivAt_const]

/-- Interval derivative equivalence between $D\mathbf{x}(t) = A\mathbf{x}(t) + b$ and the
homogenized augmented system within $S \subseteq \mathbb{R}$. -/
theorem hasDerivWithinAt_augmentedState_iff {A : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    {x : ℝ → Fin d → ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ augmentedState (x s))
      (augmentedSystemMatrix A b *ᵥ augmentedState (x t)) S t ↔
      HasDerivWithinAt x (A *ᵥ x t + b) S t := by
  rw [augmentedSystemMatrix_mulVec_augmentedState, hasDerivWithinAt_pi, hasDerivWithinAt_pi,
    Fin.forall_fin_succ']
  simp [hasDerivWithinAt_const]

/-- Global initial-value problem equivalence: $\mathbf{x}$ solves $\mathbf{x}(0) = \mathbf{x}_0$ and
$D\mathbf{x}(t) = A\mathbf{x}(t) + b$ on $\mathbb{R}$ if and only if $t \mapsto (\mathbf{x}(t), 1)'$
solves the homogeneous ODE with `augmentedSystemMatrix A b` starting at `augmentedState x₀`. -/
theorem inhomogeneousIVP_iff_augmented {A : Matrix (Fin d) (Fin d) ℝ}
    {b x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} :
    (x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + b) t) ↔
      augmentedState (x 0) = augmentedState x₀ ∧
        ∀ t : ℝ, HasDerivAt (fun s ↦ augmentedState (x s))
          (augmentedSystemMatrix A b *ᵥ augmentedState (x t)) t := by
  simp_rw [augmentedState_inj, hasDerivAt_augmentedState_iff]

/-- Compact-interval initial-value problem equivalence on $[0, T]$: $\mathbf{x}$ solves
$\mathbf{x}(0) = \mathbf{x}_0$ and $D\mathbf{x}(t) = A\mathbf{x}(t) + b$ within $[0, T]$ if and
only if $t \mapsto (\mathbf{x}(t), 1)'$ solves the homogeneous augmented system within $[0, T]$. -/
theorem inhomogeneousIVP_Icc_iff_augmented {A : Matrix (Fin d) (Fin d) ℝ}
    {b x₀ : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ} :
    (x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (A *ᵥ x t + b) (Set.Icc 0 T) t) ↔
      augmentedState (x 0) = augmentedState x₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ augmentedState (x s))
          (augmentedSystemMatrix A b *ᵥ augmentedState (x t)) (Set.Icc 0 T) t := by
  simp_rw [augmentedState_inj, hasDerivWithinAt_augmentedState_iff]

private lemma odeTrajectory_augmentedSystemMatrix_last (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (t : ℝ) :
    odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) t (Fin.last d) = 1 := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun r ↦ odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) r (Fin.last d))
      0 s := fun s ↦ by
    simpa [mulVec, dotProduct] using hasDerivAt_pi.mp
      (hasDerivAt_odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) s) (Fin.last d)
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- Solution trajectory $\mathbf{x}(t \mid A, b, \mathbf{x}_0) \in \mathbb{R}^d$ of the
inhomogeneous linear ODE $D\mathbf{x}(t) = A\mathbf{x}(t) + b$ with initial state $\mathbf{x}_0$,
extracted from the homogenized trajectory $e^{t\breve{A}}(\mathbf{x}_0, 1)'$. -/
noncomputable def inhomogeneousOdeTrajectory (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) t i.castSucc

/-- Defining coordinate projection for `inhomogeneousOdeTrajectory`. -/
theorem inhomogeneousOdeTrajectory_def (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (t : ℝ) :
    inhomogeneousOdeTrajectory A b x₀ t =
      fun i ↦ odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) t i.castSucc := rfl

/-- Embedding `inhomogeneousOdeTrajectory A b x₀ t` via `augmentedState` recovers the
homogeneous trajectory of `augmentedSystemMatrix A b` from `augmentedState x₀`. -/
@[simp, grind =]
theorem augmentedState_inhomogeneousOdeTrajectory (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (t : ℝ) :
    augmentedState (inhomogeneousOdeTrajectory A b x₀ t) =
      odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) t := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [odeTrajectory_augmentedSystemMatrix_last]
  · simp [inhomogeneousOdeTrajectory]

/-- At time $t = 0$, `inhomogeneousOdeTrajectory A b x₀` equals `x₀`. -/
@[simp, grind =]
theorem inhomogeneousOdeTrajectory_zero (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : Fin d → ℝ) :
    inhomogeneousOdeTrajectory A b x₀ 0 = x₀ :=
  augmentedState_injective (by simp)

/-- `inhomogeneousOdeTrajectory A b x₀` solves $D\mathbf{x}(t) = A\mathbf{x}(t) + b$ at
every $t \in \mathbb{R}$. -/
theorem hasDerivAt_inhomogeneousOdeTrajectory (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (inhomogeneousOdeTrajectory A b x₀)
      (A *ᵥ inhomogeneousOdeTrajectory A b x₀ t + b) t := by
  rw [← hasDerivAt_augmentedState_iff]
  simpa only [augmentedState_inhomogeneousOdeTrajectory] using
    hasDerivAt_odeTrajectory (augmentedSystemMatrix A b) (augmentedState x₀) t

/-- Uniqueness of differentiable solutions to $D\mathbf{x}(t) = A\mathbf{x}(t) + b$,
$\mathbf{x}(0) = \mathbf{x}_0$ on $\mathbb{R}$. -/
theorem eq_inhomogeneousOdeTrajectory_of_hasDerivAt {A : Matrix (Fin d) (Fin d) ℝ}
    {b x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + b) t) :
    x = inhomogeneousOdeTrajectory A b x₀ := by
  obtain ⟨hz0, hz⟩ := inhomogeneousIVP_iff_augmented.mp ⟨hx0, hx⟩
  have hz_eq := eq_odeTrajectory_of_hasDerivAt hz0 hz
  funext t
  exact augmentedState_injective
    ((congrFun hz_eq t).trans (augmentedState_inhomogeneousOdeTrajectory A b x₀ t).symm)

/-- Uniqueness of differentiable solutions to $D\mathbf{x}(t) = A\mathbf{x}(t) + b$,
$\mathbf{x}(0) = \mathbf{x}_0$ on $[0, T]$. -/
theorem eqOn_inhomogeneousOdeTrajectory_of_hasDerivWithinAt_Icc
    {A : Matrix (Fin d) (Fin d) ℝ} {b x₀ : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (A *ᵥ x t + b) (Set.Icc 0 T) t) :
    Set.EqOn x (inhomogeneousOdeTrajectory A b x₀) (Set.Icc 0 T) := by
  obtain ⟨hz0, hz⟩ := inhomogeneousIVP_Icc_iff_augmented.mp ⟨hx0, hx⟩
  have hz_eq := eqOn_odeTrajectory_of_hasDerivWithinAt_Icc hz0 hz
  exact fun t ht ↦ augmentedState_injective
    ((hz_eq ht).trans (augmentedState_inhomogeneousOdeTrajectory A b x₀ t).symm)

/-- Set $M_0 \subseteq M_{(d+1) \times (d+1)}(\mathbb{R})$ of $(d + 1) \times (d + 1)$ matrices
whose last row vanishes identically. -/
def lastRowZeroMatrices (d : ℕ) : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
  {M | ∀ j : Fin (d + 1), M (Fin.last d) j = 0}

/-- Defining set expression for `lastRowZeroMatrices`. -/
theorem lastRowZeroMatrices_def (d : ℕ) :
    lastRowZeroMatrices d = {M | ∀ j : Fin (d + 1), M (Fin.last d) j = 0} := rfl

@[simp, grind =]
theorem mem_lastRowZeroMatrices_iff {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} :
    M ∈ lastRowZeroMatrices d ↔ ∀ j : Fin (d + 1), M (Fin.last d) j = 0 :=
  Iff.rfl

/-- Every `augmentedSystemMatrix A b` belongs to `lastRowZeroMatrices d`. -/
theorem augmentedSystemMatrix_mem_lastRowZeroMatrices (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) :
    augmentedSystemMatrix A b ∈ lastRowZeroMatrices d :=
  augmentedSystemMatrix_last A b

/-- Canonical bijection between $(A, b) \in M_{d \times d}(\mathbb{R}) \times \mathbb{R}^d$ and
`lastRowZeroMatrices d`. -/
def augmentedSystemMatrixEquiv (d : ℕ) :
    (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) ≃ lastRowZeroMatrices d where
  toFun p := ⟨augmentedSystemMatrix p.1 p.2, augmentedSystemMatrix_mem_lastRowZeroMatrices p.1 p.2⟩
  invFun M := (Matrix.of fun i j ↦ M.1 i.castSucc j.castSucc, fun i ↦ M.1 i.castSucc (Fin.last d))
  left_inv := fun ⟨_, _⟩ ↦ by ext i j <;> simp
  right_inv := fun ⟨M, hM⟩ ↦ by
    ext i j
    refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i
    exact (augmentedSystemMatrix_last _ _ j).trans (hM j).symm

@[simp, grind =]
theorem coe_augmentedSystemMatrixEquiv_apply (p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :
    ((augmentedSystemMatrixEquiv d p : lastRowZeroMatrices d) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = augmentedSystemMatrix p.1 p.2 := rfl

@[simp, grind =]
theorem augmentedSystemMatrixEquiv_symm_apply (M : lastRowZeroMatrices d) :
    (augmentedSystemMatrixEquiv d).symm M =
      (Matrix.of fun i j ↦ M.1 i.castSucc j.castSucc,
        fun i ↦ M.1 i.castSucc (Fin.last d)) := rfl

/-- Unidentifiability class $[A, b]_{\mathbf{x}_0}$ of an inhomogeneous linear ODE system
$(A, b, \mathbf{x}_0)$ over $[0, T]$. -/
def inhomogeneousUnidentifiableClass (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : Fin d → ℝ) (T : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
  {p | ∀ t ∈ Set.Icc 0 T,
    inhomogeneousOdeTrajectory A b x₀ t = inhomogeneousOdeTrajectory p.1 p.2 x₀ t}

/-- Defining set expression for `inhomogeneousUnidentifiableClass`. -/
theorem inhomogeneousUnidentifiableClass_def (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : Fin d → ℝ) (T : ℝ) :
    inhomogeneousUnidentifiableClass A b x₀ T =
      {p | ∀ t ∈ Set.Icc 0 T,
        inhomogeneousOdeTrajectory A b x₀ t = inhomogeneousOdeTrajectory p.1 p.2 x₀ t} := rfl

@[simp, grind =]
theorem mem_inhomogeneousUnidentifiableClass_iff_trajectory
    {A A' : Matrix (Fin d) (Fin d) ℝ} {b b' x₀ : Fin d → ℝ} {T : ℝ} :
    (A', b') ∈ inhomogeneousUnidentifiableClass A b x₀ T ↔
      ∀ t ∈ Set.Icc 0 T,
        inhomogeneousOdeTrajectory A b x₀ t = inhomogeneousOdeTrajectory A' b' x₀ t :=
  Iff.rfl

/-- Homogenized characterization of the inhomogeneous unidentifiability class:
$(A', b') \in [A, b]_{\mathbf{x}_0}$ if and only if
$\breve{A}' \in [\breve{A}]_{(\mathbf{x}_0, 1)'} \cap M_0$. -/
theorem mem_inhomogeneousUnidentifiableClass_iff
    {A A' : Matrix (Fin d) (Fin d) ℝ} {b b' x₀ : Fin d → ℝ} {T : ℝ} :
    (A', b') ∈ inhomogeneousUnidentifiableClass A b x₀ T ↔
      augmentedSystemMatrix A' b' ∈
        unidentifiableClass (augmentedSystemMatrix A b) (augmentedState x₀) T ∩
          lastRowZeroMatrices d := by
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, augmentedSystemMatrix_mem_lastRowZeroMatrices A' b'⟩,
    fun ⟨h, _⟩ t ht ↦ augmentedState_injective ?_⟩
  · rw [← augmentedState_inhomogeneousOdeTrajectory, ← augmentedState_inhomogeneousOdeTrajectory,
      h t ht]
  · rw [augmentedState_inhomogeneousOdeTrajectory, augmentedState_inhomogeneousOdeTrajectory,
      h t ht]

/-- Under $(A', b') \mapsto \breve{A}'$, the image of `inhomogeneousUnidentifiableClass A b x₀ T`
equals $[\breve{A}]_{(\mathbf{x}_0, 1)'} \cap M_0$. -/
theorem image_augmentedSystemMatrix_inhomogeneousUnidentifiableClass
    (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : Fin d → ℝ) (T : ℝ) :
    (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ augmentedSystemMatrix p.1 p.2) ''
        inhomogeneousUnidentifiableClass A b x₀ T =
      unidentifiableClass (augmentedSystemMatrix A b) (augmentedState x₀) T ∩
        lastRowZeroMatrices d := by
  ext M
  refine ⟨?_, fun hM ↦ ?_⟩
  · rintro ⟨⟨A', b'⟩, hp, rfl⟩
    exact mem_inhomogeneousUnidentifiableClass_iff.mp hp
  · let p := (augmentedSystemMatrixEquiv d).symm ⟨M, hM.2⟩
    have hpM : augmentedSystemMatrix p.1 p.2 = M :=
      congrArg Subtype.val ((augmentedSystemMatrixEquiv d).apply_symm_apply ⟨M, hM.2⟩)
    refine ⟨p, ?_, hpM⟩
    rcases p with ⟨A', b'⟩
    rw [mem_inhomogeneousUnidentifiableClass_iff, hpM]
    exact hM

end InhomogeneousHomogenization

end Papers.arxiv_2103_05660
