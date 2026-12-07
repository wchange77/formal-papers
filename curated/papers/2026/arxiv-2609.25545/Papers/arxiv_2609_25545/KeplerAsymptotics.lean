module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact 3D Keplerian Asymptotics: Bound, Parabolic, and Hyperbolic Regimes

Formalization of the exact nonlinear two-body orbital separation bounds and outgoing asymptotics
from `arXiv:2609.25545` (`cor:classnull`(ii)--(iii), `proof:classnull`) under standard Lean axioms:
1. 3D cross product, Newtonian two-body ODE (`IsKeplerTrajectory`), conservation of `angMom`,
   `keplerEnergy`, `lrlVector`, and the radial energy ODE (`radial_ode_sq`).
2. Bound orbits (`E < 0`): `0 ≤ e < 1`, apsidal bounds, `exact_bound_bound_separation_le`, `o(t)`.
3. Hyperbolic orbits (`E > 0`): `‖r t‖ / t → √(2 * E)`, `v(t) - vInf = O(t⁻¹)`,
   `r(t) - t • vInf = O(log t)`, and `hyperbolic_hyperbolic_asymptotic`.
4. Parabolic orbits (`E = 0`): Barker's representation/equation, `D = x - x⁻¹ + O(x⁻³)`,
   `r(t) = -(9μ/2)^{1/3} t^{2/3} P + (6√μ)^{1/3} √p t^{1/3} Q + O(1)`, and mixed/pairwise limits.
5. Explicit 3D conic non-vacuity witnesses (`μ = 1`) and `qualitative_properties_distinct`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_25545

open Filter Set Topology Asymptotics
open scoped InnerProductSpace

public section

noncomputable section

/-! ### Part 1: 3D Cross Product and Newtonian Two-Body ODE -/

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def vecCross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)
/-- Unapplied definitional equality for `vecCross`. -/
theorem vecCross_def :
    vecCross = fun a b : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) :=
  by rfl
/-- Pointwise evaluation of `vecCross`. -/
theorem vecCross_apply (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b = WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) := by rfl
/-- Underlying tuple of `vecCross`. -/
@[simp] theorem vecCross_ofLp (a b : EuclideanSpace ℝ (Fin 3)) :
    (vecCross a b).ofLp = crossProduct a.ofLp b.ofLp := by rfl

private theorem vecCross_0 (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [vecCross_apply, crossProduct]
private theorem vecCross_1 (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [vecCross_apply, crossProduct]
private theorem vecCross_2 (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [vecCross_apply, crossProduct]
private theorem inner_fin3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
private theorem norm_sq_fin3 (a : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_fin3]; ring

/-- The cross product of any 3D vector with itself is zero. -/
@[simp] theorem vecCross_self (a : EuclideanSpace ℝ (Fin 3)) : vecCross a a = 0 := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring

/-- Anticommutativity of the 3D cross product. -/
theorem vecCross_anticomm (a b : EuclideanSpace ℝ (Fin 3)) : vecCross a b = -vecCross b a := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring

private theorem vecCross_zero_right (a : EuclideanSpace ℝ (Fin 3)) : vecCross a 0 = 0 := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2]
private theorem vecCross_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross (c • a) b = c • vecCross a b := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring
private theorem vecCross_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (c • b) = c • vecCross a b := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring
private theorem vecCross_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 3)) :
    vecCross (a₁ + a₂) b = vecCross a₁ b + vecCross a₂ b := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring
private theorem vecCross_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (b₁ + b₂) = vecCross a b₁ + vecCross a b₂ := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2] <;> ring
private theorem inner_vecCross_swap (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, vecCross b c⟫_ℝ = ⟪vecCross a b, c⟫_ℝ := by
  rw [inner_fin3, inner_fin3, vecCross_0, vecCross_1, vecCross_2,
    vecCross_0, vecCross_1, vecCross_2]; ring

/-- Orthogonality of `vecCross a b` to its first argument `a`. -/
theorem inner_vecCross_left (a b : EuclideanSpace ℝ (Fin 3)) : ⟪vecCross a b, a⟫_ℝ = 0 := by
  rw [inner_fin3, vecCross_0, vecCross_1, vecCross_2]; ring
/-- Orthogonality of `vecCross a b` to its second argument `b`. -/
theorem inner_vecCross_right (a b : EuclideanSpace ℝ (Fin 3)) : ⟪vecCross a b, b⟫_ℝ = 0 := by
  rw [inner_fin3, vecCross_0, vecCross_1, vecCross_2]; ring
/-- Lagrange's identity `‖a × b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2`. -/
theorem norm_vecCross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖vecCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [norm_sq_fin3, norm_sq_fin3, norm_sq_fin3, inner_fin3,
    vecCross_0, vecCross_1, vecCross_2]; ring
/-- Vector triple product (BAC--CAB) identity `a × (b × c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c`. -/
theorem vecCross_triple (a b c : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (vecCross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i; fin_cases i <;> simp [vecCross_0, vecCross_1, vecCross_2, inner_fin3] <;> ring

private theorem hasDerivAt_euclideanSpace_iff {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t :=
  ⟨fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf,
   fun h ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
     (hasDerivAt_pi.mpr h)⟩

/-- Product rule for the 3D cross product along differentiable curves. -/
theorem HasDerivAt.vecCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vecCross (f s) (g s)) (vecCross f' (g t) + vecCross (f t) g') t := by
  rw [hasDerivAt_euclideanSpace_iff] at hf hg ⊢; intro i; fin_cases i
  · exact (((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))).congr_deriv (by simp [vecCross_0]; ring)
  · exact (((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))).congr_deriv (by simp [vecCross_1]; ring)
  · exact (((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))).congr_deriv (by simp [vecCross_2]; ring)

/-- Exact 3D Newtonian two-body Kepler ODE: `r t ≠ 0`, `r' = v`, `v' = -(μ / ‖r‖ ^ 3) • r`. -/
def IsKeplerTrajectory (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t
/-- Unapplied definitional equality for `IsKeplerTrajectory`. -/
theorem isKeplerTrajectory_def :
    IsKeplerTrajectory = fun (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) ↦
      ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t := by rfl
/-- Pointwise characterization of `IsKeplerTrajectory`. -/
theorem isKeplerTrajectory_iff (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsKeplerTrajectory μ r v ↔
      ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t := by rfl

/-- Specific orbital angular momentum `h = r × v`. -/
def angMom (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := vecCross r v
/-- Unapplied definitional equality for `angMom`. -/
theorem angMom_def : angMom = fun r v ↦ vecCross r v := by rfl
/-- Pointwise evaluation of `angMom`. -/
@[simp] theorem angMom_apply (r v : EuclideanSpace ℝ (Fin 3)) : angMom r v = vecCross r v := by rfl

/-- Specific two-body mechanical energy `E = ‖v‖ ^ 2 / 2 - μ / ‖r‖`. -/
def keplerEnergy (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖v‖ ^ 2 / 2 - μ / ‖r‖
/-- Unapplied definitional equality for `keplerEnergy`. -/
theorem keplerEnergy_def : keplerEnergy = fun μ r v ↦ ‖v‖ ^ 2 / 2 - μ / ‖r‖ := by rfl
/-- Pointwise evaluation of `keplerEnergy`. -/
@[simp] theorem keplerEnergy_apply (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerEnergy μ r v = ‖v‖ ^ 2 / 2 - μ / ‖r‖ := by rfl

/-- Eccentricity / Laplace--Runge--Lenz vector `e = (1 / μ) • (v × (r × v)) - (1 / ‖r‖) • r`. -/
def lrlVector (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / μ) • vecCross v (vecCross r v) - (1 / ‖r‖) • r
/-- Unapplied definitional equality for `lrlVector`. -/
theorem lrlVector_def :
    lrlVector = fun μ r v ↦ (1 / μ) • vecCross v (vecCross r v) - (1 / ‖r‖) • r := by rfl
/-- Pointwise evaluation of `lrlVector`. -/
@[simp] theorem lrlVector_apply (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    lrlVector μ r v = (1 / μ) • vecCross v (vecCross r v) - (1 / ‖r‖) • r := by rfl

private theorem hasDerivAt_norm_of_ne_zero {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hr : r t ≠ 0) (hd : HasDerivAt r v t) :
    HasDerivAt (fun s ↦ ‖r s‖) (⟪r t, v⟫_ℝ / ‖r t‖) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hsqrt := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
  rw [show (fun s ↦ √(‖r s‖ ^ 2)) = fun s ↦ ‖r s‖ from funext fun s ↦ Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt.congr_deriv (by field_simp)

/-- Conservation of specific angular momentum along any Kepler trajectory. -/
theorem IsKeplerTrajectory.angMom_const {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk : IsKeplerTrajectory μ r v) (t : ℝ) : angMom (r t) (v t) = angMom (r 0) (v 0) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ angMom (r u) (v u)) 0 s := fun s ↦
    (HasDerivAt.vecCross (hk s).2.1 (hk s).2.2).congr_deriv
      (by rw [vecCross_self, zero_add, vecCross_smul_right, vecCross_self, smul_zero])
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Conservation of specific mechanical energy along any Kepler trajectory. -/
theorem IsKeplerTrajectory.keplerEnergy_const {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk : IsKeplerTrajectory μ r v) (t : ℝ) :
    keplerEnergy μ (r t) (v t) = keplerEnergy μ (r 0) (v 0) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ keplerEnergy μ (r u) (v u)) 0 s := fun s ↦ by
    obtain ⟨hr0, hr, hv⟩ := hk s; have hn : ‖r s‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
    refine ((hv.norm_sq.div_const 2).sub
      ((hasDerivAt_const s μ).div (hasDerivAt_norm_of_ne_zero hr0 hr) hn)).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm (r s) (v s)]; field_simp; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Conservation of the Laplace--Runge--Lenz vector along any Kepler trajectory (`μ ≠ 0`). -/
theorem IsKeplerTrajectory.lrlVector_const {μ : ℝ} (hμ : μ ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v) (t : ℝ) :
    lrlVector μ (r t) (v t) = lrlVector μ (r 0) (v 0) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ lrlVector μ (r u) (v u)) 0 s := fun s ↦ by
    obtain ⟨hr0, hr, hv⟩ := hk s; have hn : ‖r s‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
    have hang : HasDerivAt (fun u ↦ vecCross (r u) (v u)) 0 s := by
      rw [show (fun u ↦ vecCross (r u) (v u)) = fun _ ↦ angMom (r 0) (v 0) from
        funext fun u ↦ hk.angMom_const u]; exact hasDerivAt_const s _
    have h1 : HasDerivAt (fun u ↦ (1 / μ) • vecCross (v u) (vecCross (r u) (v u)))
        ((1 / ‖r s‖) • v s - (⟪r s, v s⟫_ℝ / ‖r s‖ ^ 3) • r s) s := by
      refine ((HasDerivAt.vecCross hv hang).const_smul (1 / μ)).congr_deriv ?_
      rw [vecCross_zero_right, add_zero, vecCross_smul_left, vecCross_triple,
        real_inner_self_eq_norm_sq]
      simp only [smul_sub, smul_smul]
      rw [show 1 / μ * (-(μ / ‖r s‖ ^ 3) * ⟪r s, v s⟫_ℝ) = -(⟪r s, v s⟫_ℝ / ‖r s‖ ^ 3) by
            field_simp,
          show 1 / μ * (-(μ / ‖r s‖ ^ 3) * ‖r s‖ ^ 2) = -(1 / ‖r s‖) by field_simp]
      simp only [neg_smul]; abel
    have hinv : HasDerivAt (fun u ↦ 1 / ‖r u‖) (-(⟪r s, v s⟫_ℝ / ‖r s‖ ^ 3)) s :=
      ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_norm_of_ne_zero hr0 hr) hn).congr_deriv
        (by field_simp; ring)
    exact (h1.sub ((hinv.smul hr).congr_deriv (by rw [neg_smul]; abel))).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Squared norm identity `‖e‖ ^ 2 = 1 + 2 * E * ‖h‖ ^ 2 / μ ^ 2` along a Kepler trajectory. -/
theorem IsKeplerTrajectory.norm_lrlVector_sq {μ : ℝ} (hμ : μ ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v) (t : ℝ) :
    ‖lrlVector μ (r t) (v t)‖ ^ 2 =
      1 + 2 * keplerEnergy μ (r t) (v t) * ‖angMom (r t) (v t)‖ ^ 2 / μ ^ 2 := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hk t).1; set h := vecCross (r t) (v t)
  have hvh : ‖vecCross (v t) h‖ ^ 2 = ‖v t‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_vecCross_sq, real_inner_comm h (v t), inner_vecCross_right]; ring
  have hinner : ⟪vecCross (v t) h, r t⟫_ℝ = ‖h‖ ^ 2 := by
    rw [real_inner_comm (r t), inner_vecCross_swap, real_inner_self_eq_norm_sq]
  simp only [lrlVector_apply, keplerEnergy_apply, angMom_apply]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hvh, hinner]
  field_simp; ring

/-- Orbit-equation projection `⟪r t, e⟫ = ‖h‖ ^ 2 / μ - ‖r t‖` along a Kepler trajectory. -/
theorem IsKeplerTrajectory.inner_pos_lrlVector {μ : ℝ} (hμ : μ ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v) (t : ℝ) :
    ⟪r t, lrlVector μ (r t) (v t)⟫_ℝ = ‖angMom (r t) (v t)‖ ^ 2 / μ - ‖r t‖ := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hk t).1
  simp only [lrlVector_apply, angMom_apply]
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_vecCross_swap,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; field_simp

/-- Exact radial energy equation `r' ^ 2 = 2 * E + 2 * μ / ‖r‖ - ‖h‖ ^ 2 / ‖r‖ ^ 2`. -/
theorem IsKeplerTrajectory.radial_ode_sq {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk : IsKeplerTrajectory μ r v) (t : ℝ) :
    (deriv (fun s ↦ ‖r s‖) t) ^ 2 =
      2 * keplerEnergy μ (r 0) (v 0) + 2 * μ / ‖r t‖ -
        ‖angMom (r 0) (v 0)‖ ^ 2 / ‖r t‖ ^ 2 := by
  obtain ⟨hr0, hr, _⟩ := hk t; have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
  rw [(hasDerivAt_norm_of_ne_zero hr0 hr).deriv, ← hk.keplerEnergy_const t, ← hk.angMom_const t]
  simp only [keplerEnergy_apply, angMom_apply]
  rw [div_pow, show ⟪r t, v t⟫_ℝ ^ 2 = ‖r t‖ ^ 2 * ‖v t‖ ^ 2 - ‖vecCross (r t) (v t)‖ ^ 2 by
    linarith [norm_vecCross_sq (r t) (v t)]]; field_simp; ring

private theorem isLittleO_id_of_inv_smul_tendsto_zero {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ • r t) atTop (𝓝 0)) : r =o[atTop] (id : ℝ → ℝ) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h c hc
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  have h1 := hN t ht
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0),
    inv_mul_eq_div, div_lt_iff₀ ht0] at h1
  simpa [Real.norm_eq_abs, abs_of_pos ht0] using h1.le

private theorem tendsto_norm_div_of_inv_smul {f : ℝ → EuclideanSpace ℝ (Fin 3)} {g : ℝ → ℝ}
    {L : EuclideanSpace ℝ (Fin 3)} (hg : ∀ᶠ t in atTop, 0 < g t)
    (h : Tendsto (fun t ↦ (g t)⁻¹ • f t) atTop (𝓝 L)) :
    Tendsto (fun t ↦ ‖f t‖ / g t) atTop (𝓝 ‖L‖) :=
  h.norm.congr' (by filter_upwards [hg] with t ht
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div])

private theorem one_le_rpow_third {u : ℝ} (hu : 1 ≤ u) : 1 ≤ u ^ (1 / 3 : ℝ) :=
  (Real.one_rpow _).symm.trans_le (Real.rpow_le_rpow zero_le_one hu (by norm_num))

/-! ### Part 2: Exact Bound Orbits (`E < 0`) and Bound--Bound Separation -/

/-- Along any negative-energy Kepler trajectory with nonzero angular momentum, `0 ≤ e < 1`. -/
theorem IsKeplerTrajectory.bound_eccentricity_lt_one {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) < 0) :
    0 ≤ ‖lrlVector μ (r 0) (v 0)‖ ∧ ‖lrlVector μ (r 0) (v 0)‖ < 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  have hsq := hk.norm_lrlVector_sq hμ.ne' 0
  have hneg : 2 * keplerEnergy μ (r 0) (v 0) * ‖angMom (r 0) (v 0)‖ ^ 2 / μ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (norm_pos_iff.mpr hh))) (sq_pos_of_pos hμ)
  nlinarith [norm_nonneg (lrlVector μ (r 0) (v 0))]

/-- Exact apsidal radial bounds `a * (1 - e) ≤ ‖r t‖ ≤ a * (1 + e)` for all `t : ℝ` along a
bound Kepler trajectory with semimajor axis `a = -μ / (2 * E)` and eccentricity `e = ‖e_LRL‖`. -/
theorem IsKeplerTrajectory.bound_norm_bounds {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) < 0) (t : ℝ) :
    let a := -μ / (2 * keplerEnergy μ (r 0) (v 0))
    let e := ‖lrlVector μ (r 0) (v 0)‖
    a * (1 - e) ≤ ‖r t‖ ∧ ‖r t‖ ≤ a * (1 + e) := by
  intro a e
  have he := hk.bound_eccentricity_lt_one hμ hh hE
  have hEne : keplerEnergy μ (r 0) (v 0) ≠ 0 := hE.ne
  have hsq := hk.norm_lrlVector_sq hμ.ne' 0
  have hp : ‖angMom (r 0) (v 0)‖ ^ 2 / μ = a * (1 - e ^ 2) := by
    rw [show 1 - e ^ 2 = -(2 * keplerEnergy μ (r 0) (v 0) * ‖angMom (r 0) (v 0)‖ ^ 2 / μ ^ 2) by
      linarith]; dsimp only [a]; field_simp
  have hproj := hk.inner_pos_lrlVector hμ.ne' t
  rw [hk.lrlVector_const hμ.ne' t, hk.angMom_const t, hp] at hproj
  have hcs := abs_le.mp (hproj ▸ abs_real_inner_le_norm (r t) (lrlVector μ (r 0) (v 0)))
  have hfac : a * (1 - e ^ 2) = a * (1 - e) * (1 + e) := by ring
  exact ⟨le_of_mul_le_mul_right (a := 1 + e) (by linarith [hcs.2]) (by linarith [he.1]),
    le_of_mul_le_mul_right (a := 1 - e) (by linarith [hcs.1]) (by linarith [he.2])⟩

/-- Exact bound--bound separation inequality (`cor:classnull`(ii)): two exact bound Kepler
trajectories remain uniformly separated by at most `a₁ * (1 + e₁) + a₀ * (1 + e₀)` for all time. -/
theorem exact_bound_bound_separation_le {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hh₀ : angMom (r₀ 0) (v₀ 0) ≠ 0) (hh₁ : angMom (r₁ 0) (v₁ 0) ≠ 0)
    (hE₀ : keplerEnergy μ (r₀ 0) (v₀ 0) < 0) (hE₁ : keplerEnergy μ (r₁ 0) (v₁ 0) < 0) (t : ℝ) :
    let a₀ := -μ / (2 * keplerEnergy μ (r₀ 0) (v₀ 0))
    let a₁ := -μ / (2 * keplerEnergy μ (r₁ 0) (v₁ 0))
    let e₀ := ‖lrlVector μ (r₀ 0) (v₀ 0)‖
    let e₁ := ‖lrlVector μ (r₁ 0) (v₁ 0)‖
    ‖r₁ t - r₀ t‖ ≤ a₁ * (1 + e₁) + a₀ * (1 + e₀) :=
  (norm_sub_le _ _).trans
    (add_le_add (hk₁.bound_norm_bounds hμ hh₁ hE₁ t).2 (hk₀.bound_norm_bounds hμ hh₀ hE₀ t).2)

/-- Any bound Kepler trajectory satisfies `t⁻¹ • r t → 0` as `t → ∞`. -/
theorem IsKeplerTrajectory.bound_div_t_tendsto_zero {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) < 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • r t) atTop (𝓝 0) := by
  set M := (-μ / (2 * keplerEnergy μ (r 0) (v 0))) * (1 + ‖lrlVector μ (r 0) (v 0)‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ t⁻¹ * M) ?_
    (by simpa using tendsto_inv_atTop_zero.mul_const M)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left (hk.bound_norm_bounds hμ hh hE t).2 (inv_pos.mpr ht).le

/-- Any bound Kepler trajectory satisfies `r = o(t)` as `t → ∞`. -/
theorem IsKeplerTrajectory.bound_isLittleO_id {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) < 0) :
    r =o[atTop] (id : ℝ → ℝ) :=
  isLittleO_id_of_inv_smul_tendsto_zero (hk.bound_div_t_tendsto_zero hμ hh hE)

/-! ### Part 3: Exact Hyperbolic Orbits (`E > 0`) and Outgoing Expansion -/

private theorem tendsto_div_id_of_hasDerivAt {g g' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ t, HasDerivAt g (g' t) t) (hlim : Tendsto g' atTop (𝓝 L)) :
    Tendsto (fun t ↦ g t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
  obtain ⟨T₀, hT₀⟩ := hlim (ε / 2) (half_pos hε); set T := max T₀ 1; set C := |g T - L * T|
  refine ⟨max (T + 1) (2 * C / ε + 1), fun t ht ↦ ?_⟩
  have htT : T < t := lt_of_lt_of_le (by linarith) (le_of_max_le_left ht)
  have ht0 : 0 < t := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)) htT
  let h : ℝ → ℝ := fun s ↦ g s - L * s
  have hh : ∀ s, HasDerivAt h (g' s - L) s := fun s ↦
    (hd s).sub ((hasDerivAt_id s).const_mul L |>.congr_deriv (mul_one L))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ g' s - L) htT
    (fun s _ ↦ (hh s).continuousAt.continuousWithinAt) (fun s _ ↦ hh s)
  have hgc : |g' c - L| < ε / 2 := by
    simpa [Real.dist_eq] using hT₀ c (le_trans (le_max_left T₀ 1) hc.1.le)
  have hdiff : h t - h T = (g' c - L) * (t - T) := by
    have : t - T ≠ 0 := sub_ne_zero.mpr htT.ne'; field_simp at hslope; linarith
  have habs : |h t| ≤ C + ε / 2 * t := by
    have h1 : |h t - h T| ≤ ε / 2 * (t - T) := by
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr htT)]
      exact mul_le_mul_of_nonneg_right hgc.le (sub_pos.mpr htT).le
    have h2 : |h t| ≤ |h t - h T| + |h T| := by
      simpa [sub_add_cancel] using abs_add_le (h t - h T) (h T)
    nlinarith [le_trans zero_le_one (le_max_right T₀ 1)]
  have hbound : C / t < ε / 2 := (div_lt_iff₀ ht0).mpr
    (by nlinarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le (by linarith) (le_of_max_le_right ht))])
  rw [Real.dist_eq, show g t / t - L = h t / t by dsimp only [h]; field_simp, abs_div,
    abs_of_pos ht0]
  have hle : |h t| / t ≤ C / t + ε / 2 :=
    (div_le_div_of_nonneg_right habs ht0.le).trans_eq (by field_simp)
  linarith

/-- Quadratic radial growth and eventual strictly outgoing radial velocity along any positive-energy
Kepler trajectory (`E > 0`). -/
theorem IsKeplerTrajectory.hyperbolic_radial_growth {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hE : 0 < keplerEnergy μ (r 0) (v 0)) :
    let E := keplerEnergy μ (r 0) (v 0)
    (∀ t : ℝ, HasDerivAt (fun s ↦ ⟪r s, v s⟫_ℝ) (2 * E + μ / ‖r t‖) t) ∧
    (∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < ⟪r t, v t⟫_ℝ) ∧
    (∀ t ≥ 0, 2 * E * t ^ 2 + 2 * ⟪r 0, v 0⟫_ℝ * t + ‖r 0‖ ^ 2 ≤ ‖r t‖ ^ 2) := by
  intro E
  have hdd : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪r s, v s⟫_ℝ) (2 * E + μ / ‖r t‖) t := fun t ↦ by
    obtain ⟨hr0, hr, hv⟩ := hk t; have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
    have hEn : ‖v t‖ ^ 2 / 2 - μ / ‖r t‖ = E := hk.keplerEnergy_const t
    refine (HasDerivAt.inner ℝ hr hv).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖v t‖ ^ 2 = 2 * E + 2 * μ / ‖r t‖ by rw [mul_div_assoc]; linarith]; field_simp; ring
  have hvel : ∀ t ≥ 0, ⟪r 0, v 0⟫_ℝ + 2 * E * t ≤ ⟪r t, v t⟫_ℝ := fun t ht ↦ by
    have hd1 : ∀ s, HasDerivAt (fun u ↦ ⟪r u, v u⟫_ℝ - (⟪r 0, v 0⟫_ℝ + 2 * E * u))
        (μ / ‖r s‖) s := fun s ↦ ((hdd s).sub ((hasDerivAt_const s _).add
          ((hasDerivAt_id s).const_mul (2 * E)))).congr_deriv (by ring)
    have h0 := monotone_of_deriv_nonneg (fun s ↦ (hd1 s).differentiableAt)
      (fun s ↦ by rw [(hd1 s).deriv]; exact div_nonneg hμ.le (norm_nonneg _)) ht
    simp only [mul_zero, add_zero, sub_self] at h0; linarith
  refine ⟨hdd, ⟨max 0 ((-⟪r 0, v 0⟫_ℝ) / (2 * E) + 1), fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) ht)
      (by positivity : 0 ≤ 2 * E)
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (2 * E) ≠ 0)] at hmul
    linarith [hvel t (le_trans (le_max_left _ _) ht)]
  · have hd2 : ∀ s, HasDerivAt
        (fun u ↦ ‖r u‖ ^ 2 - (2 * E * u ^ 2 + 2 * ⟪r 0, v 0⟫_ℝ * u + ‖r 0‖ ^ 2))
        (2 * (⟪r s, v s⟫_ℝ - (⟪r 0, v 0⟫_ℝ + 2 * E * s))) s := fun s ↦
      ((hk s).2.1.norm_sq.sub ((((hasDerivAt_pow 2 s).const_mul (2 * E)).add
        ((hasDerivAt_id s).const_mul (2 * ⟪r 0, v 0⟫_ℝ))).add (hasDerivAt_const s _))).congr_deriv
        (by ring)
    have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hd2 s).continuousAt).continuousOn
      (fun s _ ↦ (hd2 s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd2 s).deriv]; linarith [hvel s (interior_subset hs)])
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    simp only [sq, mul_zero, add_zero, zero_add, sub_self] at h0; linarith

/-- Along any positive-energy Kepler trajectory (`E > 0`), `‖r t‖ / t → √(2 * E)` as `t → ∞`. -/
theorem IsKeplerTrajectory.hyperbolic_norm_div_t_tendsto {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hE : 0 < keplerEnergy μ (r 0) (v 0)) :
    Tendsto (fun t : ℝ ↦ ‖r t‖ / t) atTop (𝓝 √(2 * keplerEnergy μ (r 0) (v 0))) := by
  set E := keplerEnergy μ (r 0) (v 0)
  obtain ⟨_, ⟨t₀, ht₀⟩, hquad⟩ := hk.hyperbolic_radial_growth hμ hE
  have hnorm_atTop : Tendsto (fun t : ℝ ↦ ‖r t‖) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨max (max 0 (2 * |⟪r 0, v 0⟫_ℝ| / E + 1)) (|b| / √E + 1), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht) hE.le
    rw [mul_add, mul_div_cancel₀ _ hE.ne'] at hmul
    have hsq : (√E * t) ^ 2 ≤ ‖r t‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE.le]
      nlinarith [hquad t ht0, neg_abs_le ⟪r 0, v 0⟫_ℝ, sq_nonneg ‖r 0‖]
    have hrt : √E * t ≤ ‖r t‖ := by
      nlinarith [norm_nonneg (r t), mul_nonneg (Real.sqrt_nonneg E) ht0]
    have hb := (div_lt_iff₀ (Real.sqrt_pos.mpr hE)).mp
      (lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht))
    linarith [le_abs_self b]
  have hsq_lim : Tendsto (fun t : ℝ ↦ (deriv (fun s ↦ ‖r s‖) t) ^ 2) atTop (𝓝 (2 * E)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * E + 2 * μ / ‖r t‖ -
        ‖angMom (r 0) (v 0)‖ ^ 2 / ‖r t‖ ^ 2) atTop (𝓝 (2 * E + 0 - 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnorm_atTop)).sub
        (tendsto_const_nhds.div_atTop
          (by simpa [sq] using hnorm_atTop.atTop_mul_atTop₀ hnorm_atTop))
    simpa using h1.congr fun t ↦ (hk.radial_ode_sq t).symm
  refine tendsto_div_id_of_hasDerivAt (g' := fun t ↦ deriv (fun s ↦ ‖r s‖) t)
    (fun t ↦ by have h := hasDerivAt_norm_of_ne_zero (hk t).1 (hk t).2.1; rw [h.deriv]; exact h)
    (hsq_lim.sqrt.congr' ?_)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Real.sqrt_sq (by rw [(hasDerivAt_norm_of_ne_zero (hk t).1 (hk t).2.1).deriv]
                       exact div_nonneg (ht₀ t ht).le (norm_nonneg _))]

/-- Outgoing hyperbolic asymptotics (`cor:classnull`(iii)): every positive-energy Kepler
trajectory possesses an outgoing velocity `vInf` with `‖vInf‖ = √(2 * E)`,
`v(t) - vInf = O(t⁻¹)`, and `r(t) - t • vInf = O(log t)`. -/
theorem IsKeplerTrajectory.hyperbolic_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hE : 0 < keplerEnergy μ (r 0) (v 0)) :
    ∃ vInf : EuclideanSpace ℝ (Fin 3),
      Tendsto v atTop (𝓝 vInf) ∧ ‖vInf‖ = √(2 * keplerEnergy μ (r 0) (v 0)) ∧
      (fun t : ℝ ↦ v t - vInf) =O[atTop] (fun t : ℝ ↦ t⁻¹) ∧
      (fun t : ℝ ↦ r t - t • vInf) =O[atTop] Real.log := by
  set E := keplerEnergy μ (r 0) (v 0); set c := √(2 * E) / 2
  have hc : 0 < c := half_pos (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp (hk.hyperbolic_norm_div_t_tendsto hμ hE)) c hc
  set T₀ := max T₁ 2; set C₁ := μ / c ^ 2
  have hT₀2 : 2 ≤ T₀ := le_max_right _ _; have hC₁ : 0 < C₁ := div_pos hμ (sq_pos_of_pos hc)
  have hrc : ∀ t ≥ T₀, c * t ≤ ‖r t‖ := fun t ht ↦ by
    have h1 := hT₁ t (le_trans (le_max_left _ _) ht); rw [Real.dist_eq, abs_lt] at h1
    exact ((lt_div_iff₀ (by linarith)).mp (by dsimp only [c] at h1 ⊢; linarith)).le
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun u ↦ (hk u).2.1.continuousAt
  have hv_cont : Continuous (fun u ↦ -(μ / ‖r u‖ ^ 3) • r u) := ((continuous_const.div
    (hr_cont.norm.pow 3) fun u ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hk u).1)).neg).smul hr_cont
  have hdiff : ∀ s t, T₀ ≤ s → s ≤ t → ‖v t - v s‖ ≤ C₁ / s := fun s t hs hst ↦ by
    have hcont2 : ContinuousOn (fun u ↦ C₁ / u ^ 2) (uIcc s t) := by
      rw [uIcc_of_le hst]
      exact continuousOn_const.div (continuousOn_pow 2)
        fun u hu ↦ pow_ne_zero 2 (by linarith [hu.1])
    have hftc2 : ∫ u in s..t, C₁ / u ^ 2 = C₁ / s - C₁ / t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -C₁ / x) (fun u hu ↦ by
        rw [uIcc_of_le hst] at hu
        exact ((hasDerivAt_const u (-C₁)).div (hasDerivAt_id' u)
          (by linarith [hu.1])).congr_deriv (by field_simp; ring)) hcont2.intervalIntegrable]; ring
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hk u).2.2)
      (hv_cont.intervalIntegrable s t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le hst (Eventually.of_forall fun u hu ↦ by
      have hu0 : 0 < u := by linarith [hu.1]
      have hr0 : 0 < ‖r u‖ := norm_pos_iff.mpr (hk u).1
      rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hμ.le (pow_nonneg hr0.le 3)),
        show μ / ‖r u‖ ^ 3 * ‖r u‖ = μ / ‖r u‖ ^ 2 by field_simp]
      exact (div_le_div_of_nonneg_left hμ.le (sq_pos_of_pos (mul_pos hc hu0))
        (pow_le_pow_left₀ (mul_nonneg hc.le hu0.le) (hrc u (le_trans hs hu.1.le)) 2)).trans_eq
        (by dsimp only [C₁]; field_simp)) hcont2.intervalIntegrable).trans ?_
    rw [hftc2]; exact sub_le_self _ (div_nonneg hC₁.le (by linarith))
  have hcauchy : CauchySeq (fun n : ℕ ↦ v n) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    refine ⟨max ⌈T₀⌉₊ (⌈C₁ / ε⌉₊ + 1), fun m hm n hn ↦ ?_⟩
    have hT : ∀ k : ℕ, max ⌈T₀⌉₊ (⌈C₁ / ε⌉₊ + 1) ≤ k → T₀ ≤ (k : ℝ) ∧ C₁ / (k : ℝ) < ε :=
      fun k hk ↦ by
        have hkT := le_trans (Nat.le_ceil T₀) (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk))
        have hkε : C₁ / ε < k := by
          have : (⌈C₁ / ε⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
          linarith [Nat.le_ceil (C₁ / ε)]
        exact ⟨hkT, (div_lt_iff₀ (by linarith)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hkε])⟩
    rw [dist_eq_norm]
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [norm_sub_rev]; exact (hdiff m n (hT m hm).1 hmn).trans_lt (hT m hm).2
    · exact (hdiff n m (hT n hn).1 hnm).trans_lt (hT n hn).2
  obtain ⟨vInf, hvInf_seq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_bound : ∀ s ≥ T₀, ‖v s - vInf‖ ≤ C₁ / s := fun s hs ↦ by
    rw [norm_sub_rev]; refine le_of_tendsto (hvInf_seq.sub tendsto_const_nhds).norm ?_
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    exact hdiff s n hs (le_trans (Nat.le_ceil s) (Nat.cast_le.mpr hn))
  have hv_tendsto : Tendsto v atTop (𝓝 vInf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C₁ * t⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C₁)
    filter_upwards [eventually_ge_atTop T₀] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]; exact hv_bound t ht
  have hvInf_norm : ‖vInf‖ = √(2 * E) := by
    have hr_atTop : Tendsto (fun t : ℝ ↦ ‖r t‖) atTop atTop := tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop T₀] with t ht; exact hrc t ht)
      (tendsto_id.const_mul_atTop hc)
    have h2 : Tendsto (fun t : ℝ ↦ ‖v t‖ ^ 2) atTop (𝓝 (2 * E)) :=
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hr_atTop) :
        Tendsto (fun t : ℝ ↦ 2 * E + 2 * μ / ‖r t‖) atTop (𝓝 (2 * E))).congr fun t ↦ by
        have hEn : ‖v t‖ ^ 2 / 2 - μ / ‖r t‖ = E := hk.keplerEnergy_const t
        rw [mul_div_assoc]; linarith
    rw [← tendsto_nhds_unique (hv_tendsto.norm.pow 2) h2, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨vInf, hv_tendsto, hvInf_norm, IsBigO.of_bound C₁ ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop T₀] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), ← div_eq_mul_inv]
    exact hv_bound t ht
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine IsBigO.of_bound (‖r T₀ - T₀ • vInf‖ / Real.log 2 + C₁) ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have hlogT₀ := Real.log_le_log (by norm_num) hT₀2
    have hlogt := Real.log_le_log (by linarith) ht
    have hcont : ContinuousOn (fun u ↦ C₁ / u) (uIcc T₀ t) := by
      rw [uIcc_of_le ht]; exact continuousOn_const.div continuousOn_id fun u hu ↦ by linarith [hu.1]
    have hftc : ∫ u in T₀..t, (v u - vInf) = (r t - t • vInf) - (r T₀ - T₀ • vInf) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ r u - u • vInf)
        (fun u _ ↦ ((hk u).2.1).sub
          ((hasDerivAt_id u).smul_const vInf |>.congr_deriv (one_smul ℝ vInf)))
        (((continuous_iff_continuousAt.mpr fun u ↦ (hk u).2.2.continuousAt).sub
          continuous_const).intervalIntegrable T₀ t)
    have hftc_log : ∫ u in T₀..t, C₁ / u = C₁ * Real.log t - C₁ * Real.log T₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [uIcc_of_le ht] at hu
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (by linarith [hu.1])).const_mul C₁)
        hcont.intervalIntegrable
    have hint_le : ‖(r t - t • vInf) - (r T₀ - T₀ • vInf)‖ ≤ C₁ * Real.log t := by
      rw [← hftc]
      exact (intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun u hu ↦ hv_bound u hu.1.le) hcont.intervalIntegrable).trans
        (by rw [hftc_log]; exact sub_le_self _ (mul_nonneg hC₁.le (by linarith)))
    have htri := norm_add_le ((r t - t • vInf) - (r T₀ - T₀ • vInf)) (r T₀ - T₀ • vInf)
    rw [sub_add_cancel] at htri
    have hconst : ‖r T₀ - T₀ • vInf‖ ≤ (‖r T₀ - T₀ • vInf‖ / Real.log 2) * Real.log t := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left
        ((one_le_div hlog2).mpr (le_trans hlogT₀ hlogt)) (norm_nonneg (r T₀ - T₀ • vInf))
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlog2 (le_trans hlogT₀ hlogt))]; linarith

/-- Hyperbolic asymptotics specialized to a given outgoing velocity `vInf` satisfying
`Tendsto v atTop (𝓝 vInf)`. -/
theorem IsKeplerTrajectory.hyperbolic_of_tendsto_vel {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hE : 0 < keplerEnergy μ (r 0) (v 0)) {vInf : EuclideanSpace ℝ (Fin 3)}
    (hv : Tendsto v atTop (𝓝 vInf)) :
    ‖vInf‖ = √(2 * keplerEnergy μ (r 0) (v 0)) ∧
    (fun t : ℝ ↦ v t - vInf) =O[atTop] (fun t : ℝ ↦ t⁻¹) ∧
    (fun t : ℝ ↦ r t - t • vInf) =O[atTop] Real.log ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ • r t) atTop (𝓝 vInf) := by
  obtain ⟨vInf', hv', hnorm, hvO, hrO⟩ := hk.hyperbolic_asymptotic hμ hE
  obtain rfl : vInf' = vInf := tendsto_nhds_unique hv' hv
  refine ⟨hnorm, hvO, hrO, ?_⟩
  obtain ⟨C, hC⟩ := hrO.bound
  have hlog : Tendsto (fun t : ℝ ↦ C * (Real.log t / t)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h; simpa using h.const_mul C
  have hrem : Tendsto (fun t : ℝ ↦ t⁻¹ • (r t - t • vInf')) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * (Real.log t / t)) ?_ hlog
    filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with t ht h1
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht0)]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1.le)] at ht
    exact (mul_le_mul_of_nonneg_left ht (inv_pos.mpr ht0).le).trans_eq (by ring)
  have hadd : Tendsto (fun t ↦ vInf' + t⁻¹ • (r t - t • vInf')) atTop (𝓝 vInf') := by
    simpa using tendsto_const_nhds.add hrem
  refine hadd.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  rw [smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul, add_sub_cancel]

/-- Exact hyperbolic--hyperbolic pairwise comparison (`cor:classnull`(iii)):
for hyperbolic trajectories with outgoing velocities `vInf₁, vInf₀`,
`(r₁ - r₀) - t • (vInf₁ - vInf₀) = O(log t)`, `t⁻¹ • (r₁ - r₀) → vInf₁ - vInf₀`,
`‖r₁ - r₀‖ / t → ‖vInf₁ - vInf₀‖`, and when `vInf₁ = vInf₀`, `r₁ - r₀ = O(log t)`. -/
theorem hyperbolic_hyperbolic_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hE₀ : 0 < keplerEnergy μ (r₀ 0) (v₀ 0)) (hE₁ : 0 < keplerEnergy μ (r₁ 0) (v₁ 0))
    {vInf₀ vInf₁ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : Tendsto v₀ atTop (𝓝 vInf₀)) (hv₁ : Tendsto v₁ atTop (𝓝 vInf₁)) :
    ((fun t : ℝ ↦ (r₁ t - r₀ t) - t • (vInf₁ - vInf₀)) =O[atTop] Real.log) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ • (r₁ t - r₀ t)) atTop (𝓝 (vInf₁ - vInf₀)) ∧
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t) atTop (𝓝 ‖vInf₁ - vInf₀‖) ∧
    (vInf₁ = vInf₀ → (fun t : ℝ ↦ r₁ t - r₀ t) =O[atTop] Real.log) := by
  obtain ⟨_, _, hrO₀, hdiv₀⟩ := hk₀.hyperbolic_of_tendsto_vel hμ hE₀ hv₀
  obtain ⟨_, _, hrO₁, hdiv₁⟩ := hk₁.hyperbolic_of_tendsto_vel hμ hE₁ hv₁
  have hsubO : (fun t : ℝ ↦ (r₁ t - r₀ t) - t • (vInf₁ - vInf₀)) =O[atTop] Real.log := by
    rw [show (fun t : ℝ ↦ (r₁ t - r₀ t) - t • (vInf₁ - vInf₀)) =
      fun t ↦ (r₁ t - t • vInf₁) - (r₀ t - t • vInf₀) from funext fun t ↦ by rw [smul_sub]; abel]
    exact hrO₁.sub hrO₀
  have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ • (r₁ t - r₀ t)) atTop (𝓝 (vInf₁ - vInf₀)) := by
    simpa [smul_sub] using hdiv₁.sub hdiv₀
  exact ⟨hsubO, hdiv, tendsto_norm_div_of_inv_smul (eventually_gt_atTop 0) hdiv,
    fun heq ↦ by simpa [heq] using hsubO⟩

/-! ### Part 4: Exact Parabolic Orbits (`E = 0`, Barker's Equation) and Mixed Comparisons -/

private theorem eq_of_pow_three_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) :
    a = b := by
  rcases mul_eq_zero.mp (show (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 by linarith) with h1 | h2
  · linarith
  · have : a = 0 ∧ b = 0 := ⟨by nlinarith, by nlinarith⟩; linarith

private theorem rpow_third_pow_three {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 3 : ℝ)) ^ 3 = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

private theorem barker_cubic_bounds {x D : ℝ} (hx : 0 < x) (hcub : x ^ 3 = D ^ 3 + 3 * D) :
    0 < D ∧ D < x ∧ x - D ≤ 3 / x := by
  have hD : 0 < D := by
    by_contra hle; push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (by positivity : 0 ≤ D ^ 2 + 3), pow_pos hx 3]
  have hfac : (x - D) * (x ^ 2 + x * D + D ^ 2) = 3 * D := by linarith
  have hDx : D < x := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg (show x - D ≤ 0 by linarith)
      (by positivity : 0 ≤ x ^ 2 + x * D + D ^ 2)]
  refine ⟨hD, hDx, (le_div_iff₀ hx).mpr ?_⟩
  have h1 : (x - D) * x ^ 2 ≤ (x - D) * (x ^ 2 + x * D + D ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

private theorem orthonormal_expansion_fin3 {P Q uH x : EuclideanSpace ℝ (Fin 3)}
    (hP : ‖P‖ = 1) (huH : ‖uH‖ = 1) (hPuH : ⟪uH, P⟫_ℝ = 0) (hQ : Q = vecCross uH P) :
    x = ⟪x, P⟫_ℝ • P + ⟪x, Q⟫_ℝ • Q + ⟪x, uH⟫_ℝ • uH := by
  have hQnorm : ‖Q‖ = 1 := by
    have : ‖Q‖ ^ 2 = 1 := by rw [hQ, norm_vecCross_sq, huH, hP, hPuH]; ring
    nlinarith [norm_nonneg Q]
  have hPQ : ⟪P, Q⟫_ℝ = 0 := by rw [hQ, real_inner_comm, inner_vecCross_right]
  have huHQ : ⟪uH, Q⟫_ℝ = 0 := by rw [hQ, real_inner_comm, inner_vecCross_left]
  set w := x - (⟪x, P⟫_ℝ • P + ⟪x, Q⟫_ℝ • Q + ⟪x, uH⟫_ℝ • uH)
  have hwP : ⟪w, P⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hP, real_inner_comm P Q, hPQ, hPuH]; ring
  have hwQ : ⟪w, Q⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hQnorm, hPQ, huHQ]; ring
  have hwuH : ⟪w, uH⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, huH, real_inner_comm uH P, hPuH, real_inner_comm uH Q, huHQ]; ring
  have h0 : ‖vecCross uH (vecCross w P)‖ ^ 2 = 0 := by
    rw [vecCross_triple, hPuH, real_inner_comm w uH, hwuH]; simp
  rw [norm_vecCross_sq, huH, norm_vecCross_sq, hP, hwP, vecCross_anticomm w P, inner_neg_right,
    inner_vecCross_swap, ← hQ, real_inner_comm w Q, hwQ] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- Exact perifocal Barker representation and Barker's time equation for any parabolic Kepler
trajectory (`μ > 0`, `h ≠ 0`, `E = 0`). -/
theorem IsKeplerTrajectory.parabolic_barker_representation {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    let h := angMom (r 0) (v 0)
    let p := ‖h‖ ^ 2 / μ
    let P := lrlVector μ (r 0) (v 0)
    let Q := vecCross ((1 / ‖h‖) • h) P
    let D := fun t : ℝ ↦ ⟪r t, Q⟫_ℝ / p
    ‖P‖ = 1 ∧ ‖Q‖ = 1 ∧ ⟪P, Q⟫_ℝ = 0 ∧
    (∀ t : ℝ, r t = ((p / 2) * (1 - D t ^ 2)) • P + (p * D t) • Q) ∧
    (∃ t_p : ℝ, ∀ t : ℝ, t - t_p = (p ^ (3 / 2 : ℝ) / (2 * √μ)) * (D t + D t ^ 3 / 3)) := by
  intro h p P Q D
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hp : 0 < p := div_pos (sq_pos_of_pos hhpos) hμ
  set uH := (1 / ‖h‖) • h
  have huH : ‖uH‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hhpos),
      one_div_mul_cancel hhpos.ne']
  have hP : ‖P‖ = 1 := by
    have hsq := hk.norm_lrlVector_sq hμ.ne' 0
    rw [hE] at hsq; simp only [mul_zero, zero_mul, zero_div, add_zero] at hsq
    nlinarith [norm_nonneg P]
  have hPuH : ⟪uH, P⟫_ℝ = 0 := by
    dsimp only [uH, P, lrlVector, h, angMom]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (vecCross (v 0) (vecCross (r 0) (v 0))) (vecCross (r 0) (v 0)),
      inner_vecCross_right, inner_vecCross_left]; ring
  have hQ : ‖Q‖ = 1 := by
    have : ‖Q‖ ^ 2 = 1 := by dsimp only [Q]; rw [norm_vecCross_sq, huH, hP, hPuH]; ring
    nlinarith [norm_nonneg Q]
  have hPQ : ⟪P, Q⟫_ℝ = 0 := by dsimp only [Q]; rw [real_inner_comm, inner_vecCross_right]
  have hrep : ∀ t : ℝ, r t = ((p / 2) * (1 - D t ^ 2)) • P + (p * D t) • Q := fun t ↦ by
    have hruH : ⟪r t, uH⟫_ℝ = 0 := by
      dsimp only [uH]
      rw [real_inner_smul_right, show h = angMom (r t) (v t) from (hk.angMom_const t).symm,
        angMom_apply, real_inner_comm, inner_vecCross_left, mul_zero]
    have hexp := orthonormal_expansion_fin3 hP huH hPuH (Q := Q) rfl (x := r t)
    rw [hruH, zero_smul, add_zero] at hexp
    have hrQ : ⟪r t, Q⟫_ℝ = p * D t := by dsimp only [D]; field_simp
    have hnorm_sq : ‖r t‖ ^ 2 = ⟪r t, P⟫_ℝ ^ 2 + ⟪r t, Q⟫_ℝ ^ 2 := by
      conv_lhs => rw [hexp]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hP, hQ,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hPQ]; ring
    have hproj := hk.inner_pos_lrlVector hμ.ne' t
    rw [hk.lrlVector_const hμ.ne' t, hk.angMom_const t] at hproj
    have hrP : ⟪r t, P⟫_ℝ = (p / 2) * (1 - D t ^ 2) := by
      rw [show ‖r t‖ = p - ⟪r t, P⟫_ℝ by linarith, hrQ] at hnorm_sq
      have : 2 * p * ⟪r t, P⟫_ℝ = p ^ 2 * (1 - D t ^ 2) := by nlinarith
      field_simp at this ⊢; linarith
    rw [hexp, hrP, hrQ]
  refine ⟨hP, hQ, hPQ, hrep, ?_⟩
  have hPQ_cross : vecCross P Q = uH := by
    rw [show Q = vecCross uH P from rfl, vecCross_triple, real_inner_self_eq_norm_sq, hP,
      real_inner_comm uH P, hPuH]; simp
  have hp32 : p ^ (3 / 2 : ℝ) * √μ = p * ‖h‖ := by
    have : (p ^ (3 / 2 : ℝ) * √μ) ^ 2 = (p * ‖h‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num; dsimp only [p]; field_simp
    nlinarith [mul_nonneg (Real.rpow_nonneg hp.le (3 / 2 : ℝ)) (Real.sqrt_nonneg μ),
      mul_nonneg hp.le hhpos.le]
  have hBd : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (p ^ (3 / 2 : ℝ) / (2 * √μ)) * (D s + D s ^ 3 / 3) - s) 0 t := fun t ↦ by
    have hD : HasDerivAt D (⟪v t, Q⟫_ℝ / p) t :=
      ((HasDerivAt.inner ℝ (hk t).2.1 (hasDerivAt_const t Q)).congr_deriv (by simp)).div_const p
    set d' := ⟪v t, Q⟫_ℝ / p
    have hv_eq : v t = (-p * D t * d') • P + (p * d') • Q := (hk t).2.1.unique (by
      rw [show r = fun s ↦ ((p / 2) * (1 - D s ^ 2)) • P + (p * D s) • Q from funext hrep]
      exact (((((hasDerivAt_const t (1 : ℝ)).sub (hD.pow 2)).const_mul (p / 2)).congr_deriv
        (by ring)).smul_const P).add ((hD.const_mul p).smul_const Q))
    have hcross : angMom (r t) (v t) = ((p ^ 2 / 2) * (1 + D t ^ 2) * d') • uH := by
      rw [angMom_apply, hrep t, hv_eq, vecCross_add_left, vecCross_add_right, vecCross_add_right,
        vecCross_smul_left, vecCross_smul_right, vecCross_smul_left, vecCross_smul_right,
        vecCross_smul_left, vecCross_smul_right, vecCross_smul_left, vecCross_smul_right,
        vecCross_self, vecCross_self, vecCross_anticomm Q P, hPQ_cross]
      simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul]; module
    have hproj_h : ‖h‖ = (p ^ 2 / 2) * (1 + D t ^ 2) * d' := by
      have h1 : ⟪angMom (r t) (v t), uH⟫_ℝ = ⟪h, uH⟫_ℝ := by rw [hk.angMom_const t]
      rw [hcross, real_inner_smul_left, real_inner_self_eq_norm_sq, huH] at h1
      have h2 : ⟪h, uH⟫_ℝ = ‖h‖ := by
        dsimp only [uH]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      linarith
    have hcoeff : (p ^ (3 / 2 : ℝ) / (2 * √μ)) * ((1 + D t ^ 2) * d') = 1 := by
      have hμs : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have h4 : √μ * (p * (p ^ (3 / 2 : ℝ) * ((1 + D t ^ 2) * d'))) = √μ * (p * (2 * √μ)) := calc
        √μ * (p * (p ^ (3 / 2 : ℝ) * ((1 + D t ^ 2) * d')))
            = p * (p ^ (3 / 2 : ℝ) * √μ) * ((1 + D t ^ 2) * d') := by ring
        _ = ‖h‖ * (p ^ 2 * ((1 + D t ^ 2) * d')) := by rw [hp32]; ring
        _ = 2 * (p * μ) := by rw [show p ^ 2 * ((1 + D t ^ 2) * d') = 2 * ‖h‖ by linarith]
                              dsimp only [p]; field_simp
        _ = √μ * (p * (2 * √μ)) := by nlinarith [Real.mul_self_sqrt hμ.le]
      have := mul_left_cancel₀ hp.ne' (mul_left_cancel₀ hμs h4); field_simp; linarith
    exact (((hD.add ((hD.pow 3).div_const 3)).const_mul
      (p ^ (3 / 2 : ℝ) / (2 * √μ))).sub (hasDerivAt_id t)).congr_deriv
      (by linear_combination hcoeff)
  refine ⟨-((p ^ (3 / 2 : ℝ) / (2 * √μ)) * (D 0 + D 0 ^ 3 / 3)), fun t ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hBd s).differentiableAt)
    (fun s ↦ (hBd s).deriv) t 0
  simp only [sub_zero] at hconst; linarith

/-- Sharp asymptotic inversion of Barker's cubic equation (`proof:classnull`):
if `t - t_p = (p^{3/2} / (2√μ)) * (D t + D t^3 / 3)` and
`x t = (6√μ (t - t_p) / p^{3/2})^{1/3}`, then `D t - (x t - (x t)⁻¹) = O((x t)⁻¹ ^ 3)`. -/
theorem barker_asymptotic_inversion {μ p t_p : ℝ} (hμ : 0 < μ) (hp : 0 < p) {D : ℝ → ℝ}
    (hB : ∀ t : ℝ, t - t_p = (p ^ (3 / 2 : ℝ) / (2 * √μ)) * (D t + D t ^ 3 / 3)) :
    let x := fun t : ℝ ↦ (6 * √μ * (t - t_p) / p ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
    (fun t : ℝ ↦ D t - (x t - (x t)⁻¹)) =O[atTop] (fun t : ℝ ↦ (x t)⁻¹ ^ 3) := by
  intro x
  have hμs : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hp32 : 0 < p ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
  refine IsBigO.of_bound 9 ?_
  filter_upwards [eventually_gt_atTop (t_p + p ^ (3 / 2 : ℝ) / (6 * √μ))] with t ht
  have harg : 1 ≤ 6 * √μ * (t - t_p) / p ^ (3 / 2 : ℝ) := by
    have h2 := (div_lt_iff₀ (by positivity : 0 < 6 * √μ)).mp
      (show p ^ (3 / 2 : ℝ) / (6 * √μ) < t - t_p by linarith)
    rw [one_le_div hp32]; linarith
  have hx1 : 1 ≤ x t := one_le_rpow_third harg
  have hx0 : 0 < x t := by linarith
  have hcub : x t ^ 3 = D t ^ 3 + 3 * D t := by
    rw [rpow_third_pow_three (by linarith)]; have hb := hB t; field_simp at hb ⊢; linarith
  obtain ⟨hDt, hDx, hxd_le⟩ := barker_cubic_bounds hx0 hcub
  have hden_pos : 0 < x t ^ 2 + x t * D t + D t ^ 2 := by positivity
  have hid : D t - (x t - (x t)⁻¹) = (x t - D t) ^ 2 / (x t * (x t ^ 2 + x t * D t + D t ^ 2)) := by
    have hxne := hx0.ne'; have hdne := hden_pos.ne'
    have h3 : x t * (x t ^ 3 - D t ^ 3) = x t * (3 * D t) := by rw [hcub]; ring
    field_simp; linear_combination -h3
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hx0 hden_pos).le),
    Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hx0) 3)]
  have hnum : (x t - D t) ^ 2 ≤ 9 / x t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith) hxd_le 2; rw [div_pow] at h1; norm_num at h1; exact h1
  calc (x t - D t) ^ 2 / (x t * (x t ^ 2 + x t * D t + D t ^ 2))
      ≤ (9 / x t ^ 2) / x t ^ 3 :=
        div_le_div₀ (by positivity) hnum (pow_pos hx0 3) (by nlinarith only [hx0, hDt])
    _ = 9 * (x t)⁻¹ ^ 5 := by field_simp
    _ ≤ 9 * (x t)⁻¹ ^ 3 := by
        have hinv1 := inv_le_one_of_one_le₀ hx1; have hinv0 := (inv_pos.mpr hx0).le
        nlinarith only [show (x t)⁻¹ ^ 2 ≤ 1 by nlinarith only [hinv0, hinv1], pow_nonneg hinv0 3]

private theorem parabolic_barker_expansion_core {μ p t_p : ℝ} (hμ : 0 < μ) (hp : 0 < p)
    {P Q : EuclideanSpace ℝ (Fin 3)} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    {D : ℝ → ℝ} {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hrep : ∀ t : ℝ, r t = ((p / 2) * (1 - D t ^ 2)) • P + (p * D t) • Q)
    (hB : ∀ t : ℝ, t - t_p = (p ^ (3 / 2 : ℝ) / (2 * √μ)) * (D t + D t ^ 3 / 3)) :
    (fun t : ℝ ↦ r t - (-((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) • P +
      ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (1 / 3 : ℝ)) • Q)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hμs : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hp32 : 0 < p ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
  set c := (6 * √μ / p ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos (by positivity) hp32) _
  have hc3 : c ^ 3 = 6 * √μ / p ^ (3 / 2 : ℝ) := rpow_third_pow_three (by positivity)
  have hcP : (p / 2) * c ^ 2 = (9 * μ / 2) ^ (1 / 3 : ℝ) := by
    refine eq_of_pow_three_eq (by positivity) (Real.rpow_nonneg (by positivity) _) ?_
    have hp3 : (p ^ (3 / 2 : ℝ)) ^ 2 = p ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    rw [mul_pow, show (c ^ 2) ^ 3 = (c ^ 3) ^ 2 by ring, hc3, div_pow, div_pow, mul_pow,
      Real.sq_sqrt hμ.le, hp3, rpow_third_pow_three (by positivity)]; field_simp; ring
  have hcQ : p * c = (6 * √μ) ^ (1 / 3 : ℝ) * √p := by
    refine eq_of_pow_three_eq (by positivity) (by positivity) ?_
    have hp3 : (√p) ^ 3 = p ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hp32sq : p ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ) = p ^ 3 := by
      rw [← Real.rpow_add hp]; norm_num
    rw [mul_pow, mul_pow, hc3, rpow_third_pow_three (by positivity), hp3]; field_simp; linarith
  refine IsBigO.of_bound (p / 2 + 3 * p + (p / 2) * c ^ 2 * |t_p| + p * (3 / c + c * |t_p|)) ?_
  filter_upwards [eventually_ge_atTop (max 1 (t_p + 1))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_tp1 : 1 ≤ t - t_p := by linarith [le_trans (le_max_right _ _) ht]
  set a := (t - t_p) ^ (1 / 3 : ℝ); set b := t ^ (1 / 3 : ℝ); set xt := c * a
  have ha1 := one_le_rpow_third ht_tp1; have hb1 := one_le_rpow_third ht1
  have ha3 : a ^ 3 = t - t_p := rpow_third_pow_three (by linarith)
  have hb3 : b ^ 3 = t := rpow_third_pow_three (by linarith)
  have hb2 : b ^ 2 = t ^ (2 / 3 : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hxt_pos : 0 < xt := mul_pos hc (by linarith)
  have hxt3 : xt ^ 3 = D t ^ 3 + 3 * D t := by
    rw [mul_pow, hc3, ha3]; have hb := hB t; field_simp at hb ⊢; linarith
  obtain ⟨hDt_pos, hDx, hxd⟩ := barker_cubic_bounds hxt_pos hxt3
  have hsq_diff : |D t ^ 2 - xt ^ 2| ≤ 6 := by
    rw [show D t ^ 2 - xt ^ 2 = -((xt - D t) * (xt + D t)) by ring, abs_neg,
      abs_of_nonneg (by nlinarith only [hDt_pos, hDx])]
    nlinarith only [(le_div_iff₀ hxt_pos).mp hxd, hDt_pos, hDx]
  have hden_ge : a + b ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith only [ha1, hb1]
  have hab_id : |a - b| * (a ^ 2 + a * b + b ^ 2) = |t_p| := by
    rw [← abs_of_pos (by linarith : 0 < a ^ 2 + a * b + b ^ 2), ← abs_mul,
      show (a - b) * (a ^ 2 + a * b + b ^ 2) = -t_p by linarith, abs_neg]
  have hab_diff : |a - b| ≤ |t_p| := by
    nlinarith only [hab_id, hden_ge, ha1, hb1, abs_nonneg (a - b)]
  have hab_sq : |a ^ 2 - b ^ 2| ≤ |t_p| := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_pos (by linarith : 0 < a + b)]
    nlinarith only [hab_id, hden_ge, abs_nonneg (a - b)]
  have hdiff_vec :
      r t - (-((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) • P +
        ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (1 / 3 : ℝ)) • Q) =
      (p / 2 - (p / 2) * (D t ^ 2 - xt ^ 2) - (p / 2) * c ^ 2 * (a ^ 2 - b ^ 2)) • P +
      (p * (D t - xt) + p * c * (a - b)) • Q := by
    rw [hrep t, ← hcP, ← hcQ, ← hb2]
    rw [← show (p / 2) * (1 - D t ^ 2) + (p / 2) * c ^ 2 * b ^ 2 =
        p / 2 - (p / 2) * (D t ^ 2 - xt ^ 2) - (p / 2) * c ^ 2 * (a ^ 2 - b ^ 2) by
        dsimp only [xt]; ring,
      ← show p * D t - p * c * b = p * (D t - xt) + p * c * (a - b) by dsimp only [xt]; ring]
    module
  have hDxt : |D t - xt| ≤ 3 / c := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact hxd.trans (div_le_div_of_nonneg_left (by norm_num) hc (le_mul_of_one_le_right hc.le ha1))
  have hPbound : |p / 2 - (p / 2) * (D t ^ 2 - xt ^ 2) - (p / 2) * c ^ 2 * (a ^ 2 - b ^ 2)| ≤
      p / 2 + 3 * p + (p / 2) * c ^ 2 * |t_p| := by
    have h1 := (abs_sub (p / 2 - (p / 2) * (D t ^ 2 - xt ^ 2))
      ((p / 2) * c ^ 2 * (a ^ 2 - b ^ 2))).trans
      (add_le_add (abs_sub (p / 2) ((p / 2) * (D t ^ 2 - xt ^ 2))) le_rfl)
    rw [abs_mul, abs_mul, abs_of_pos (half_pos hp), abs_of_pos (by positivity : 0 < p / 2 * c ^ 2)]
      at h1
    linarith [mul_le_mul_of_nonneg_left hsq_diff (half_pos hp).le,
      mul_le_mul_of_nonneg_left hab_sq (by positivity : 0 ≤ p / 2 * c ^ 2)]
  have hQbound : |p * (D t - xt) + p * c * (a - b)| ≤ p * (3 / c + c * |t_p|) := by
    have h1 := abs_add_le (p * (D t - xt)) (p * c * (a - b))
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (mul_pos hp hc)] at h1
    linarith [mul_le_mul_of_nonneg_left hDxt hp.le,
      mul_le_mul_of_nonneg_left hab_diff (mul_pos hp hc).le]
  rw [hdiff_vec, norm_one, mul_one]
  have htri := norm_add_le
    ((p / 2 - (p / 2) * (D t ^ 2 - xt ^ 2) - (p / 2) * c ^ 2 * (a ^ 2 - b ^ 2)) • P)
    ((p * (D t - xt) + p * c * (a - b)) • Q)
  simp only [norm_smul, Real.norm_eq_abs, hP, hQ, mul_one] at htri; linarith

/-- Exact outgoing parabolic position expansion (`cor:classnull`(iii)):
`r(t) = -(9μ/2)^{1/3} t^{2/3} P + (6√μ)^{1/3} √p t^{1/3} Q + O(1)`. -/
theorem IsKeplerTrajectory.parabolic_asymptotic_expansion {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    let h := angMom (r 0) (v 0); let p := ‖h‖ ^ 2 / μ
    let P := lrlVector μ (r 0) (v 0); let Q := vecCross ((1 / ‖h‖) • h) P
    (fun t : ℝ ↦ r t - (-((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) • P +
      ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (1 / 3 : ℝ)) • Q)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h p P Q
  obtain ⟨hP, hQ, _, hrep, ⟨t_p, hB⟩⟩ := hk.parabolic_barker_representation hμ hh hE
  exact parabolic_barker_expansion_core hμ (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hh)) hμ)
    hP hQ hrep hB

private theorem tendsto_inv_rpow_two_thirds_smul_zero {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : f =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    Tendsto (fun t : ℝ ↦ (t ^ (2 / 3 : ℝ))⁻¹ • f t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.bound; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * t ^ (-(2 / 3 : ℝ))) ?_
    (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul C)
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht0 _)), ← Real.rpow_neg ht0.le, mul_comm]
  rw [norm_one, mul_one] at ht; exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ht0.le _)

private theorem parabolic_scaled_rpow_tendsto {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    Tendsto (fun t : ℝ ↦ (t ^ (2 / 3 : ℝ))⁻¹ • r t) atTop
      (𝓝 (-((9 * μ / 2) ^ (1 / 3 : ℝ)) • lrlVector μ (r 0) (v 0))) := by
  set h := angMom (r 0) (v 0); set p := ‖h‖ ^ 2 / μ
  set P := lrlVector μ (r 0) (v 0); set Q := vecCross ((1 / ‖h‖) • h) P
  have hrem := tendsto_inv_rpow_two_thirds_smul_zero (hk.parabolic_asymptotic_expansion hμ hh hE)
  have hQterm : Tendsto (fun t : ℝ ↦ ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (-(1 / 3 : ℝ))) • Q)
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul
      ((6 * √μ) ^ (1 / 3 : ℝ) * √p)).smul_const Q
  have htot : Tendsto (fun t : ℝ ↦ (-((9 * μ / 2) ^ (1 / 3 : ℝ))) • P +
      ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (-(1 / 3 : ℝ))) • Q +
      (t ^ (2 / 3 : ℝ))⁻¹ • (r t - (-((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) • P +
        ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (1 / 3 : ℝ)) • Q)))
      atTop (𝓝 ((-((9 * μ / 2) ^ (1 / 3 : ℝ))) • P)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hQterm).add hrem
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  have hp23 : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have hpow : (t ^ (2 / 3 : ℝ))⁻¹ * t ^ (1 / 3 : ℝ) = t ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; norm_num
  rw [smul_sub, smul_add, smul_smul, smul_smul,
    show (t ^ (2 / 3 : ℝ))⁻¹ * -((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) =
      -((9 * μ / 2) ^ (1 / 3 : ℝ)) by field_simp,
    show (t ^ (2 / 3 : ℝ))⁻¹ * ((6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (1 / 3 : ℝ)) =
      (6 * √μ) ^ (1 / 3 : ℝ) * √p * t ^ (-(1 / 3 : ℝ)) by rw [← hpow]; ring]
  abel

/-- Norm asymptotic `‖r t‖ / t^{2/3} → (9μ/2)^{1/3}` for any parabolic Kepler trajectory. -/
theorem IsKeplerTrajectory.parabolic_norm_div_rpow_tendsto {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    Tendsto (fun t : ℝ ↦ ‖r t‖ / t ^ (2 / 3 : ℝ)) atTop (𝓝 ((9 * μ / 2) ^ (1 / 3 : ℝ))) := by
  have hP := (hk.parabolic_barker_representation hμ hh hE).1
  rw [show (9 * μ / 2) ^ (1 / 3 : ℝ) =
      ‖(-((9 * μ / 2) ^ (1 / 3 : ℝ))) • lrlVector μ (r 0) (v 0)‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      hP, mul_one]]
  exact tendsto_norm_div_of_inv_smul
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (parabolic_scaled_rpow_tendsto hμ hk hh hE)

/-- Any parabolic Kepler trajectory satisfies `t⁻¹ • r t → 0` as `t → ∞`. -/
theorem IsKeplerTrajectory.parabolic_div_t_tendsto_zero {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • r t) atTop (𝓝 0) := by
  have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).smul
    (parabolic_scaled_rpow_tendsto hμ hk hh hE)
  rw [zero_smul] at h3; refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  rw [smul_smul, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]

/-- Any parabolic Kepler trajectory satisfies `r = o(t)` as `t → ∞`. -/
theorem IsKeplerTrajectory.parabolic_isLittleO_id {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsKeplerTrajectory μ r v)
    (hh : angMom (r 0) (v 0) ≠ 0) (hE : keplerEnergy μ (r 0) (v 0) = 0) :
    r =o[atTop] (id : ℝ → ℝ) :=
  isLittleO_id_of_inv_smul_tendsto_zero (hk.parabolic_div_t_tendsto_zero hμ hh hE)

/-- Mixed hyperbolic vs. bound/parabolic comparison (`cor:classnull`(iii)):
if `(r₁, v₁)` is hyperbolic with outgoing velocity `vInf₁` and `(r₀, v₀)` is bound (`E₀ < 0`)
or parabolic (`E₀ = 0`), then `t⁻¹ • (r₁ - r₀) → vInf₁` and `‖r₁ - r₀‖ / t → ‖vInf₁‖ > 0`. -/
theorem mixed_hyperbolic_bound_or_parabolic_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hh₀ : angMom (r₀ 0) (v₀ 0) ≠ 0) (hE₀ : keplerEnergy μ (r₀ 0) (v₀ 0) ≤ 0)
    (hE₁ : 0 < keplerEnergy μ (r₁ 0) (v₁ 0)) {vInf₁ : EuclideanSpace ℝ (Fin 3)}
    (hv₁ : Tendsto v₁ atTop (𝓝 vInf₁)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (r₁ t - r₀ t)) atTop (𝓝 vInf₁) ∧
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t) atTop (𝓝 ‖vInf₁‖) ∧
    ‖vInf₁‖ = √(2 * keplerEnergy μ (r₁ 0) (v₁ 0)) ∧ 0 < ‖vInf₁‖ := by
  obtain ⟨hnorm₁, _, _, hdiv₁⟩ := hk₁.hyperbolic_of_tendsto_vel hμ hE₁ hv₁
  have hdiv₀ : Tendsto (fun t : ℝ ↦ t⁻¹ • r₀ t) atTop (𝓝 0) :=
    (lt_or_eq_of_le hE₀).elim (hk₀.bound_div_t_tendsto_zero hμ hh₀)
      (hk₀.parabolic_div_t_tendsto_zero hμ hh₀)
  have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ • (r₁ t - r₀ t)) atTop (𝓝 vInf₁) := by
    simpa [smul_sub] using hdiv₁.sub hdiv₀
  exact ⟨hdiv, tendsto_norm_div_of_inv_smul (eventually_gt_atTop 0) hdiv, hnorm₁,
    hnorm₁.symm ▸ Real.sqrt_pos.mpr (by linarith)⟩

/-- Symmetric mixed comparison (`cor:classnull`(iii)): when the reference `(r₀, v₀)` is hyperbolic
with outgoing velocity `vInf₀` and `(r₁, v₁)` is bound or parabolic, `t⁻¹ • (r₁ - r₀) → -vInf₀`
and `‖r₁ - r₀‖ / t → ‖vInf₀‖ = √(2 * E₀) > 0`. -/
theorem mixed_bound_or_parabolic_hyperbolic_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hE₀ : 0 < keplerEnergy μ (r₀ 0) (v₀ 0)) {vInf₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : Tendsto v₀ atTop (𝓝 vInf₀))
    (hh₁ : angMom (r₁ 0) (v₁ 0) ≠ 0) (hE₁ : keplerEnergy μ (r₁ 0) (v₁ 0) ≤ 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (r₁ t - r₀ t)) atTop (𝓝 (-vInf₀)) ∧
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t) atTop (𝓝 ‖vInf₀‖) ∧
    ‖vInf₀‖ = √(2 * keplerEnergy μ (r₀ 0) (v₀ 0)) ∧ 0 < ‖vInf₀‖ := by
  obtain ⟨hdiv, hnorm, hnorm₀, hpos⟩ :=
    mixed_hyperbolic_bound_or_parabolic_asymptotic hμ hk₁ hk₀ hh₁ hE₁ hE₀ hv₀
  exact ⟨by simpa [← smul_neg, neg_sub] using hdiv.neg, by simpa [norm_sub_rev] using hnorm,
    hnorm₀, hpos⟩

/-- Parabolic--bound separation asymptotic (`cor:classnull`(iii)):
if `(r₀, v₀)` is parabolic and `(r₁, v₁)` is bound, then
`‖r₁ t - r₀ t‖ / t^{2/3} → (9μ/2)^{1/3}`. -/
theorem parabolic_bound_separation_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hh₀ : angMom (r₀ 0) (v₀ 0) ≠ 0) (hE₀ : keplerEnergy μ (r₀ 0) (v₀ 0) = 0)
    (hh₁ : angMom (r₁ 0) (v₁ 0) ≠ 0) (hE₁ : keplerEnergy μ (r₁ 0) (v₁ 0) < 0) :
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t ^ (2 / 3 : ℝ)) atTop
      (𝓝 ((9 * μ / 2) ^ (1 / 3 : ℝ))) := by
  have h1 := tendsto_inv_rpow_two_thirds_smul_zero (IsBigO.of_bound
    ((-μ / (2 * keplerEnergy μ (r₁ 0) (v₁ 0))) * (1 + ‖lrlVector μ (r₁ 0) (v₁ 0)‖))
    (Eventually.of_forall fun t ↦ by
      simpa [norm_one, mul_one] using (hk₁.bound_norm_bounds hμ hh₁ hE₁ t).2))
  have hsub : Tendsto (fun t : ℝ ↦ (t ^ (2 / 3 : ℝ))⁻¹ • (r₁ t - r₀ t)) atTop
      (𝓝 ((9 * μ / 2) ^ (1 / 3 : ℝ) • lrlVector μ (r₀ 0) (v₀ 0))) := by
    have hs := h1.sub (parabolic_scaled_rpow_tendsto hμ hk₀ hh₀ hE₀)
    rw [zero_sub, neg_smul, neg_neg] at hs; exact hs.congr fun t ↦ (smul_sub _ _ _).symm
  rw [show (9 * μ / 2) ^ (1 / 3 : ℝ) = ‖(9 * μ / 2) ^ (1 / 3 : ℝ) • lrlVector μ (r₀ 0) (v₀ 0)‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      (hk₀.parabolic_barker_representation hμ hh₀ hE₀).1, mul_one]]
  exact tendsto_norm_div_of_inv_smul
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    hsub

/-- Parabolic--parabolic separation asymptotics (`cor:classnull`(iii)):
for two parabolic trajectories, `r₁ - r₀ = O(t^{2/3})`,
`‖r₁ - r₀‖ / t^{2/3} → (9μ/2)^{1/3} * ‖P₁ - P₀‖`, `r₁ - r₀ = O(t^{1/3})` when `P₁ = P₀`,
and `r₁ - r₀ = O(1)` when additionally `√p₁ • Q₁ = √p₀ • Q₀`. -/
theorem parabolic_parabolic_separation_asymptotic {μ : ℝ} (hμ : 0 < μ)
    {r₀ v₀ r₁ v₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₀ : IsKeplerTrajectory μ r₀ v₀) (hk₁ : IsKeplerTrajectory μ r₁ v₁)
    (hh₀ : angMom (r₀ 0) (v₀ 0) ≠ 0) (hE₀ : keplerEnergy μ (r₀ 0) (v₀ 0) = 0)
    (hh₁ : angMom (r₁ 0) (v₁ 0) ≠ 0) (hE₁ : keplerEnergy μ (r₁ 0) (v₁ 0) = 0) :
    let h₀ := angMom (r₀ 0) (v₀ 0); let h₁ := angMom (r₁ 0) (v₁ 0)
    let p₀ := ‖h₀‖ ^ 2 / μ; let p₁ := ‖h₁‖ ^ 2 / μ
    let P₀ := lrlVector μ (r₀ 0) (v₀ 0); let P₁ := lrlVector μ (r₁ 0) (v₁ 0)
    let Q₀ := vecCross ((1 / ‖h₀‖) • h₀) P₀; let Q₁ := vecCross ((1 / ‖h₁‖) • h₁) P₁
    ((fun t : ℝ ↦ r₁ t - r₀ t) =O[atTop] (fun t : ℝ ↦ t ^ (2 / 3 : ℝ))) ∧
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t ^ (2 / 3 : ℝ)) atTop
      (𝓝 ((9 * μ / 2) ^ (1 / 3 : ℝ) * ‖P₁ - P₀‖)) ∧
    (P₁ = P₀ → (fun t : ℝ ↦ r₁ t - r₀ t) =O[atTop] (fun t : ℝ ↦ t ^ (1 / 3 : ℝ))) ∧
    (P₁ = P₀ → √p₁ • Q₁ = √p₀ • Q₀ →
      (fun t : ℝ ↦ r₁ t - r₀ t) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro h₀ h₁ p₀ p₁ P₀ P₁ Q₀ Q₁
  have hsubO : (fun t : ℝ ↦ (r₁ t - r₀ t) -
      (-((9 * μ / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) • (P₁ - P₀) +
        ((6 * √μ) ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) • (√p₁ • Q₁ - √p₀ • Q₀))) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hk₁.parabolic_asymptotic_expansion hμ hh₁ hE₁).sub
      (hk₀.parabolic_asymptotic_expansion hμ hh₀ hE₀)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only [P₁, P₀, Q₁, Q₀, p₁, p₀, h₁, h₀]; module)
      (Eventually.of_forall fun _ ↦ rfl)
  have hsub_lim : Tendsto (fun t : ℝ ↦ (t ^ (2 / 3 : ℝ))⁻¹ • (r₁ t - r₀ t)) atTop
      (𝓝 ((-((9 * μ / 2) ^ (1 / 3 : ℝ))) • (P₁ - P₀))) := by
    have h := (parabolic_scaled_rpow_tendsto hμ hk₁ hh₁ hE₁).sub
      (parabolic_scaled_rpow_tendsto hμ hk₀ hh₀ hE₀)
    simpa only [← smul_sub] using h
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖r₁ t - r₀ t‖ / t ^ (2 / 3 : ℝ)) atTop
      (𝓝 ((9 * μ / 2) ^ (1 / 3 : ℝ) * ‖P₁ - P₀‖)) := by
    rw [show (9 * μ / 2) ^ (1 / 3 : ℝ) * ‖P₁ - P₀‖ =
        ‖(-((9 * μ / 2) ^ (1 / 3 : ℝ))) • (P₁ - P₀)‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]]
    exact tendsto_norm_div_of_inv_smul
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
      hsub_lim
  have hbigO23 : (fun t : ℝ ↦ r₁ t - r₀ t) =O[atTop] (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) := by
    obtain ⟨C, hC⟩ := (Metric.tendsto_atTop.mp hnorm_lim) 1 one_pos
    refine IsBigO.of_bound ((9 * μ / 2) ^ (1 / 3 : ℝ) * ‖P₁ - P₀‖ + 1) ?_
    filter_upwards [eventually_ge_atTop (max C 1)] with t ht
    have hp23 : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith [le_max_right C 1]) _
    have h1 := hC t (le_trans (le_max_left _ _) ht); rw [Real.dist_eq, abs_lt] at h1
    rw [Real.norm_eq_abs, abs_of_pos hp23]; exact (div_le_iff₀ hp23).mp (by linarith)
  refine ⟨hbigO23, hnorm_lim, fun hPeq ↦ ?_, fun hPeq hQeq ↦ by simpa [hPeq, hQeq] using hsubO⟩
  obtain ⟨C, hC⟩ := hsubO.bound
  refine IsBigO.of_bound ((6 * √μ) ^ (1 / 3 : ℝ) * ‖√p₁ • Q₁ - √p₀ • Q₀‖ + |C|) ?_
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have hp13 := one_le_rpow_third ht1
  simp only [hPeq, sub_self, smul_zero, zero_add, norm_one, mul_one] at ht
  have htri := norm_add_le ((r₁ t - r₀ t) -
    ((6 * √μ) ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) • (√p₁ • Q₁ - √p₀ • Q₀))
    (((6 * √μ) ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) • (√p₁ • Q₁ - √p₀ • Q₀))
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))] at htri
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t ^ (1 / 3 : ℝ))]
  nlinarith only [ht, htri, hp13, le_abs_self C, abs_nonneg C]

/-! ### Part 5: Explicit 3D Non-Vacuity Witnesses (Bound, Parabolic, Hyperbolic at `μ = 1`) -/

private theorem invFun_deriv_of_deriv_ge_one {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x) (hge : ∀ x, 1 ≤ f' x) :
    (∀ t, f (Function.invFun f t) = t) ∧ (Function.invFun f 0 = 0) ∧
    (∀ t, HasDerivAt (Function.invFun f) (1 / f' (Function.invFun f t)) t) := by
  have hsm : StrictMono f := strictMono_of_deriv_pos fun x ↦ by rw [(hd x).deriv]; linarith [hge x]
  have hd_sub : ∀ x, HasDerivAt (fun y ↦ f y - y) (f' x - 1) x :=
    fun x ↦ (hd x).sub (hasDerivAt_id x)
  have hmono : Monotone (fun x ↦ f x - x) := monotone_of_deriv_nonneg
    (fun x ↦ (hd_sub x).differentiableAt) (fun x ↦ by rw [(hd_sub x).deriv]; linarith [hge x])
  have hsurj : Function.Surjective f := fun t ↦ by
    have hlo : f (-|t|) ≤ t := by
      have := hmono (neg_nonpos.mpr (abs_nonneg t)); simp only [hf0, sub_zero] at this
      linarith [neg_abs_le t]
    have hhi : t ≤ f |t| := by
      have := hmono (abs_nonneg t); simp only [hf0, sub_zero] at this; linarith [le_abs_self t]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith [abs_nonneg t] : -|t| ≤ |t|)
      (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hright := Function.rightInverse_invFun hsurj
  have hcont : Continuous (Function.invFun f) := by
    let iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hsm hsurj
    have hsymm : (iso.symm : ℝ → ℝ) = Function.invFun f :=
      funext fun t ↦ hsm.injective (by rw [hright t]; exact iso.apply_symm_apply t)
    exact hsymm ▸ iso.symm.continuous
  refine ⟨hright, hsm.injective (by rw [hright 0, hf0]), fun t ↦ ?_⟩
  simpa [one_div] using HasDerivAt.of_local_left_inverse hcont.continuousAt
    (hd (Function.invFun f t)) (by linarith [hge (Function.invFun f t)])
    (Eventually.of_forall hright)

/-- Circular unit-radius bound orbit position `r(t) = (cos t, sin t, 0)` for `μ = 1`. -/
def circularOrbitPos (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]
/-- Circular unit-radius bound orbit velocity `v(t) = (-sin t, cos t, 0)` for `μ = 1`. -/
def circularOrbitVel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0]

/-- Non-vacuity witness for the bound regime (`μ = 1`, `h ≠ 0`, `E = -1/2 < 0`). -/
theorem isKeplerTrajectory_circular :
    IsKeplerTrajectory 1 circularOrbitPos circularOrbitVel ∧
    angMom (circularOrbitPos 0) (circularOrbitVel 0) ≠ 0 ∧
    keplerEnergy 1 (circularOrbitPos 0) (circularOrbitVel 0) = -1 / 2 := by
  have hnorm : ∀ t, ‖circularOrbitPos t‖ = 1 := fun t ↦ by
    have hsq : ‖circularOrbitPos t‖ ^ 2 = 1 := by
      rw [norm_sq_fin3]; simp [circularOrbitPos, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (circularOrbitPos t)]
  refine ⟨fun t ↦ ⟨norm_ne_zero_iff.mp (by rw [hnorm t]; norm_num), ?_, ?_⟩, ?_, ?_⟩
  · rw [hasDerivAt_euclideanSpace_iff]; intro i; fin_cases i
    · simpa [circularOrbitPos, circularOrbitVel] using Real.hasDerivAt_cos t
    · simpa [circularOrbitPos, circularOrbitVel] using Real.hasDerivAt_sin t
    · simpa [circularOrbitPos, circularOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · rw [hasDerivAt_euclideanSpace_iff]; intro i; rw [hnorm t]; fin_cases i
    · exact (((Real.hasDerivAt_sin t).const_mul (-1)).congr_deriv
        (by simp [circularOrbitPos])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [circularOrbitVel])
    · simpa [circularOrbitPos, circularOrbitVel] using Real.hasDerivAt_cos t
    · simpa [circularOrbitPos, circularOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · intro h0
    have h2 : angMom (circularOrbitPos 0) (circularOrbitVel 0) 2 = 0 := by rw [h0]; rfl
    simp [angMom_apply, vecCross_2, circularOrbitPos, circularOrbitVel] at h2
  · have hv0 : ‖circularOrbitVel 0‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [circularOrbitVel]
    simp [keplerEnergy_apply, hv0, hnorm 0]; ring

private def barkerTimeMap (d : ℝ) : ℝ := √2 * (d + d ^ 3 / 3)
private def barkerParam (t : ℝ) : ℝ := Function.invFun barkerTimeMap t

/-- Explicit parabolic orbit position `r(t) = (1 - D(t)^2, 2 D(t), 0)` (`μ = 1, p = 2`). -/
def barkerOrbitPos (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - barkerParam t ^ 2, 2 * barkerParam t, 0]
/-- Explicit parabolic orbit velocity (`μ = 1, p = 2`). -/
def barkerOrbitVel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(-2 * barkerParam t) / (√2 * (1 + barkerParam t ^ 2)),
    2 / (√2 * (1 + barkerParam t ^ 2)), 0]

/-- Non-vacuity witness for the parabolic regime (`μ = 1`, `h ≠ 0`, `E = 0`). -/
theorem isKeplerTrajectory_barker :
    IsKeplerTrajectory 1 barkerOrbitPos barkerOrbitVel ∧
    angMom (barkerOrbitPos 0) (barkerOrbitVel 0) ≠ 0 ∧
    keplerEnergy 1 (barkerOrbitPos 0) (barkerOrbitVel 0) = 0 := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨_, hD0, hDderiv⟩ := invFun_deriv_of_deriv_ge_one (f := barkerTimeMap)
    (f' := fun d ↦ √2 * (1 + d ^ 2)) (by simp [barkerTimeMap])
    (fun d ↦ ((((hasDerivAt_id d).add ((hasDerivAt_pow 3 d).div_const 3)).const_mul √2).congr_deriv
      (by ring)))
    (fun d ↦ by have : (1 : ℝ) ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
                nlinarith [sq_nonneg d])
  change barkerParam 0 = 0 at hD0
  change ∀ t, HasDerivAt barkerParam (1 / (√2 * (1 + barkerParam t ^ 2))) t at hDderiv
  have hnorm : ∀ t, ‖barkerOrbitPos t‖ = 1 + barkerParam t ^ 2 := fun t ↦ by
    have hsq : ‖barkerOrbitPos t‖ ^ 2 = (1 + barkerParam t ^ 2) ^ 2 := by
      rw [norm_sq_fin3]; simp [barkerOrbitPos]; ring
    nlinarith [norm_nonneg (barkerOrbitPos t), sq_nonneg (barkerParam t)]
  refine ⟨fun t ↦ ⟨norm_ne_zero_iff.mp (by rw [hnorm t]; positivity), ?_, ?_⟩, ?_, ?_⟩
  · rw [hasDerivAt_euclideanSpace_iff]; intro i; fin_cases i
    · exact ((hasDerivAt_const t (1 : ℝ)).sub ((hDderiv t).pow 2)).congr_deriv
        (by simp [barkerOrbitVel]; field_simp)
    · exact ((hDderiv t).const_mul 2).congr_deriv (by simp [barkerOrbitVel]; field_simp)
    · simpa [barkerOrbitPos, barkerOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · rw [hasDerivAt_euclideanSpace_iff]
    set d := barkerParam t; set q := 1 + d ^ 2
    have hden : √2 * q ≠ 0 := (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)).ne'
    have hqd : HasDerivAt (fun s ↦ √2 * (1 + barkerParam s ^ 2))
        (√2 * (2 * d * (1 / (√2 * q)))) t :=
      (((hasDerivAt_const t (1 : ℝ)).add ((hDderiv t).pow 2)).const_mul √2).congr_deriv (by ring)
    intro i; rw [hnorm t]; fin_cases i
    · exact (((hDderiv t).const_mul (-2)).div hqd hden).congr_deriv (by
        simp only [barkerOrbitPos, PiLp.smul_apply, smul_eq_mul, neg_mul]
        change _ = -((1 / q ^ 3) * (1 - d ^ 2)); dsimp only [d, q]; field_simp; rw [hsq2]; ring)
    · exact ((hasDerivAt_const t (2 : ℝ)).div hqd hden).congr_deriv (by
        simp only [barkerOrbitPos, PiLp.smul_apply, smul_eq_mul, neg_mul]
        change _ = -((1 / q ^ 3) * (2 * d)); dsimp only [d, q]; field_simp; rw [hsq2]; ring)
    · simpa [barkerOrbitPos, barkerOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · intro h0
    have h2 : angMom (barkerOrbitPos 0) (barkerOrbitVel 0) 2 = 0 := by rw [h0]; rfl
    simp [angMom_apply, vecCross_2, barkerOrbitPos, barkerOrbitVel, hD0] at h2
  · have hv0 : ‖barkerOrbitVel 0‖ ^ 2 = 2 := by
      rw [norm_sq_fin3]; simp [barkerOrbitVel, hD0, hsq2]
    simp [keplerEnergy_apply, hv0, hnorm 0, hD0]

private def hypTimeMap (H : ℝ) : ℝ := 2 * Real.sinh H - H
private def hypAnomaly (t : ℝ) : ℝ := Function.invFun hypTimeMap t

/-- Explicit hyperbolic orbit position `r(t) = (2 - cosh H(t), √3 sinh H(t), 0)` (`μ = 1`). -/
def hyperbolicOrbitPos (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 - Real.cosh (hypAnomaly t), √3 * Real.sinh (hypAnomaly t), 0]
/-- Explicit hyperbolic orbit velocity (`μ = 1, a = 1, e = 2`). -/
def hyperbolicOrbitVel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(-1 * Real.sinh (hypAnomaly t)) / (2 * Real.cosh (hypAnomaly t) - 1),
    √3 * Real.cosh (hypAnomaly t) / (2 * Real.cosh (hypAnomaly t) - 1), 0]

/-- Non-vacuity witness for the hyperbolic regime (`μ = 1`, `h ≠ 0`, `E = 1/2 > 0`). -/
theorem isKeplerTrajectory_hyperbolic :
    IsKeplerTrajectory 1 hyperbolicOrbitPos hyperbolicOrbitVel ∧
    angMom (hyperbolicOrbitPos 0) (hyperbolicOrbitVel 0) ≠ 0 ∧
    keplerEnergy 1 (hyperbolicOrbitPos 0) (hyperbolicOrbitVel 0) = 1 / 2 := by
  have hge : ∀ H, 1 ≤ 2 * Real.cosh H - 1 := fun H ↦ by linarith [Real.one_le_cosh H]
  obtain ⟨_, hH0, hHderiv⟩ := invFun_deriv_of_deriv_ge_one (f := hypTimeMap)
    (f' := fun H ↦ 2 * Real.cosh H - 1) (by simp [hypTimeMap])
    (fun H ↦ ((Real.hasDerivAt_sinh H).const_mul 2).sub (hasDerivAt_id H)) hge
  change hypAnomaly 0 = 0 at hH0
  change ∀ t, HasDerivAt hypAnomaly (1 / (2 * Real.cosh (hypAnomaly t) - 1)) t at hHderiv
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ t, ‖hyperbolicOrbitPos t‖ = 2 * Real.cosh (hypAnomaly t) - 1 := fun t ↦ by
    have hsq : ‖hyperbolicOrbitPos t‖ ^ 2 = (2 * Real.cosh (hypAnomaly t) - 1) ^ 2 := by
      rw [norm_sq_fin3]; simp [hyperbolicOrbitPos, mul_pow, hsq3]
      linarith [Real.cosh_sq_sub_sinh_sq (hypAnomaly t)]
    nlinarith [norm_nonneg (hyperbolicOrbitPos t), hge (hypAnomaly t)]
  refine ⟨fun t ↦ ⟨norm_ne_zero_iff.mp (by rw [hnorm t]; linarith [hge (hypAnomaly t)]),
      ?_, ?_⟩, ?_, ?_⟩
  · rw [hasDerivAt_euclideanSpace_iff]; intro i; fin_cases i
    · exact ((hasDerivAt_const t (2 : ℝ)).sub
        ((Real.hasDerivAt_cosh (hypAnomaly t)).comp t (hHderiv t))).congr_deriv
        (by simp [hyperbolicOrbitVel]; ring)
    · exact (((Real.hasDerivAt_sinh (hypAnomaly t)).comp t (hHderiv t)).const_mul √3).congr_deriv
        (by simp [hyperbolicOrbitVel]; ring)
    · simpa [hyperbolicOrbitPos, hyperbolicOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · rw [hasDerivAt_euclideanSpace_iff]
    set H := hypAnomaly t; set q := 2 * Real.cosh H - 1
    have hq : q ≠ 0 := by linarith [hge H]
    have hsinh : HasDerivAt (Real.sinh ∘ hypAnomaly) (Real.cosh H * (1 / q)) t :=
      (Real.hasDerivAt_sinh H).comp t (hHderiv t)
    have hcosh : HasDerivAt (Real.cosh ∘ hypAnomaly) (Real.sinh H * (1 / q)) t :=
      (Real.hasDerivAt_cosh H).comp t (hHderiv t)
    have hqd : HasDerivAt (fun s ↦ 2 * Real.cosh (hypAnomaly s) - 1)
        (2 * (Real.sinh H * (1 / q))) t :=
      ((hcosh.const_mul 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    intro i; rw [hnorm t]; fin_cases i
    · exact ((hsinh.const_mul (-1)).div hqd hq).congr_deriv (by
        simp only [hyperbolicOrbitPos, PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
        change ((-1 * (Real.cosh H * (1 / q))) * q -
          (-1 * Real.sinh H) * (2 * (Real.sinh H * (1 / q)))) / q ^ 2 =
          -(1 / q ^ 3) * (2 - Real.cosh H)
        field_simp [hq]; dsimp only [q]; linear_combination -2 * Real.cosh_sq_sub_sinh_sq H)
    · exact ((hcosh.const_mul √3).div hqd hq).congr_deriv (by
        simp only [hyperbolicOrbitPos, PiLp.smul_apply, smul_eq_mul, neg_mul, Function.comp_apply]
        change ((√3 * (Real.sinh H * (1 / q))) * q -
          (√3 * Real.cosh H) * (2 * (Real.sinh H * (1 / q)))) / q ^ 2 =
          -((1 / q ^ 3) * (√3 * Real.sinh H))
        field_simp [hq]; dsimp only [q]; ring)
    · simpa [hyperbolicOrbitPos, hyperbolicOrbitVel] using hasDerivAt_const t (0 : ℝ)
  · intro h0
    have h2 : angMom (hyperbolicOrbitPos 0) (hyperbolicOrbitVel 0) 2 = 0 := by rw [h0]; rfl
    simp [angMom_apply, vecCross_2, hyperbolicOrbitPos, hyperbolicOrbitVel, hH0] at h2
    norm_num at h2
  · have hv0 : ‖hyperbolicOrbitVel 0‖ ^ 2 = 3 := by
      rw [norm_sq_fin3]; norm_num [hyperbolicOrbitVel, hH0, hsq3]
    simp [keplerEnergy_apply, hv0, hnorm 0, hH0]; ring

/-! ### Part 6: Distinctness of Bounded Separation, Crossing, Recurrence, and Convergence -/

/-- A separation curve `d` has globally bounded separation (`∃ M, ∀ t, ‖d t‖ ≤ M`). -/
def HasBoundedSeparation {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ, ‖d t‖ ≤ M
/-- Unapplied definitional equality for `HasBoundedSeparation`. -/
theorem hasBoundedSeparation_def {E : Type*} [NormedAddCommGroup E] :
    (HasBoundedSeparation (E := E)) = fun d ↦ ∃ M : ℝ, ∀ t : ℝ, ‖d t‖ ≤ M := by rfl
/-- Pointwise characterization of `HasBoundedSeparation`. -/
theorem hasBoundedSeparation_iff {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) :
    HasBoundedSeparation d ↔ ∃ M : ℝ, ∀ t : ℝ, ‖d t‖ ≤ M := by rfl

/-- A separation curve `d` experiences a positive-time crossing (`∃ t > 0, d t = 0`). -/
def HasCrossing {E : Type*} [Zero E] (d : ℝ → E) : Prop := ∃ t : ℝ, 0 < t ∧ d t = 0
/-- Unapplied definitional equality for `HasCrossing`. -/
theorem hasCrossing_def {E : Type*} [Zero E] :
    (HasCrossing (E := E)) = fun d ↦ ∃ t : ℝ, 0 < t ∧ d t = 0 := by rfl
/-- Pointwise characterization of `HasCrossing`. -/
theorem hasCrossing_iff {E : Type*} [Zero E] (d : ℝ → E) :
    HasCrossing d ↔ ∃ t : ℝ, 0 < t ∧ d t = 0 := by rfl

/-- A separation curve `d` is recurrent near `0` as `t → ∞`. -/
def IsRecurrent {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) : Prop :=
  ∀ T : ℝ, ∀ ε > 0, ∃ t ≥ T, ‖d t‖ < ε
/-- Unapplied definitional equality for `IsRecurrent`. -/
theorem isRecurrent_def {E : Type*} [NormedAddCommGroup E] :
    (IsRecurrent (E := E)) = fun d ↦ ∀ T : ℝ, ∀ ε > 0, ∃ t ≥ T, ‖d t‖ < ε := by rfl
/-- Pointwise characterization of `IsRecurrent`. -/
theorem isRecurrent_iff {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) :
    IsRecurrent d ↔ ∀ T : ℝ, ∀ ε > 0, ∃ t ≥ T, ‖d t‖ < ε := by rfl

/-- A separation curve `d` converges to `0` as `t → ∞`. -/
def ConvergesToZero {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) : Prop :=
  Tendsto d atTop (𝓝 0)
/-- Unapplied definitional equality for `ConvergesToZero`. -/
theorem convergesToZero_def {E : Type*} [NormedAddCommGroup E] :
    (ConvergesToZero (E := E)) = fun d ↦ Tendsto d atTop (𝓝 0) := by rfl
/-- Pointwise characterization of `ConvergesToZero`. -/
theorem convergesToZero_iff {E : Type*} [NormedAddCommGroup E] (d : ℝ → E) :
    ConvergesToZero d ↔ Tendsto d atTop (𝓝 0) := by rfl

/-- Convergence to zero implies recurrence. -/
theorem ConvergesToZero.isRecurrent {E : Type*} [NormedAddCommGroup E] {d : ℝ → E}
    (h : ConvergesToZero d) : IsRecurrent d := by
  rw [convergesToZero_iff, Metric.tendsto_atTop] at h
  intro T ε hε; obtain ⟨N, hN⟩ := h ε hε
  exact ⟨max T N, le_max_left _ _, by simpa [dist_zero_right] using hN (max T N) (le_max_right _ _)⟩

private theorem exists_ge_sin_eq_one (B : ℝ) : ∃ t : ℝ, B ≤ t ∧ Real.sin t = 1 := by
  set n : ℕ := ⌈max B 0 / (2 * Real.pi)⌉₊ + 1
  refine ⟨(n : ℝ) * (2 * Real.pi) + Real.pi / 2, ?_,
    by rw [add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]⟩
  have h1 : max B 0 / (2 * Real.pi) ≤ n := by
    push_cast [n]; linarith [Nat.le_ceil (max B 0 / (2 * Real.pi))]
  linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1, le_max_left B 0, Real.pi_pos]

private theorem exists_ge_sin_eq_zero (B : ℝ) : ∃ t : ℝ, B ≤ t ∧ Real.sin t = 0 := by
  set n : ℕ := ⌈max B 0 / Real.pi⌉₊ + 1
  refine ⟨(n : ℝ) * Real.pi, ?_, Real.sin_nat_mul_pi n⟩
  have h1 : max B 0 / Real.pi ≤ n := by push_cast [n]; linarith [Nat.le_ceil (max B 0 / Real.pi)]
  linarith [(div_le_iff₀ Real.pi_pos).mp h1, le_max_left B 0]

/-- Distinctness of bounded separation, crossing, recurrence, and convergence
(`cor:classnull`(iii)): concrete 3D separation curves witness every non-implication among the four
qualitative properties. -/
theorem qualitative_properties_distinct :
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      HasBoundedSeparation d ∧ ¬HasCrossing d ∧ ¬IsRecurrent d ∧ ¬ConvergesToZero d) ∧
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      HasCrossing d ∧ ¬HasBoundedSeparation d ∧ ¬IsRecurrent d ∧ ¬ConvergesToZero d) ∧
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      HasBoundedSeparation d ∧ HasCrossing d ∧ IsRecurrent d ∧ ¬ConvergesToZero d) ∧
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      HasBoundedSeparation d ∧ ¬HasCrossing d ∧ IsRecurrent d ∧ ConvergesToZero d) ∧
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      HasBoundedSeparation d ∧ HasCrossing d ∧ ¬IsRecurrent d ∧ ¬ConvergesToZero d) ∧
    (∃ d : ℝ → EuclideanSpace ℝ (Fin 3),
      ¬HasBoundedSeparation d ∧ ¬HasCrossing d ∧ IsRecurrent d ∧ ¬ConvergesToZero d) := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; norm_num)
  have hns : ∀ c : ℝ, ‖c • e₀‖ = |c| := fun c ↦ by rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnr : ¬IsRecurrent (fun _ : ℝ ↦ e₀) := fun h ↦ by
      obtain ⟨_, _, hlt⟩ := h 0 (1 / 2) (by norm_num); rw [he₀] at hlt; linarith
    exact ⟨fun _ ↦ e₀, ⟨1, fun _ ↦ he₀.le⟩, fun ⟨_, _, h⟩ ↦ he₀_ne h, hnr, (hnr ·.isRecurrent)⟩
  · have hnr : ¬IsRecurrent (fun t : ℝ ↦ (t - 1) • e₀) := fun h ↦ by
      obtain ⟨t, ht, hlt⟩ := h 2 (1 / 2) (by norm_num); rw [hns, abs_of_pos (by linarith)] at hlt
      linarith
    refine ⟨fun t ↦ (t - 1) • e₀, ⟨1, one_pos, by simp⟩, fun ⟨M, hM⟩ ↦ ?_, hnr,
      (hnr ·.isRecurrent)⟩
    have h := hM (max M 0 + 2); rw [hns] at h
    linarith [le_abs_self (max M 0 + 2 - 1), le_max_left M 0, le_max_right M 0]
  · refine ⟨fun t ↦ Real.sin t • e₀, ⟨1, fun t ↦ by rw [hns]; exact Real.abs_sin_le_one t⟩,
      ⟨Real.pi, Real.pi_pos, by simp⟩, fun T ε hε ↦ by
        obtain ⟨t, ht, hsin⟩ := exists_ge_sin_eq_zero T
        exact ⟨t, ht, by rw [hns, hsin, abs_zero]; exact hε⟩,
      fun hc ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (1 / 2) (by norm_num)
        obtain ⟨t, ht, hsin⟩ := exists_ge_sin_eq_one N
        have hlt := hN t ht; rw [dist_zero_right, hns, hsin, abs_one] at hlt; linarith⟩
  · have hconv : ConvergesToZero (fun t : ℝ ↦ (1 / (1 + t ^ 2)) • e₀) := by
      rw [convergesToZero_iff, tendsto_zero_iff_norm_tendsto_zero]
      refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_left atTop 1
          (by simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id))).congr
        fun t ↦ by rw [hns, abs_of_pos (by positivity), sq]
    exact ⟨fun t ↦ (1 / (1 + t ^ 2)) • e₀,
      ⟨1, fun t ↦ by rw [hns, abs_of_pos (by positivity)]
                     exact div_le_one_of_le₀ (by nlinarith) (by positivity)⟩,
      fun ⟨t, _, h0⟩ ↦ (div_pos one_pos (by positivity : 0 < 1 + t ^ 2)).ne'
        ((smul_eq_zero.mp h0).resolve_right he₀_ne), hconv.isRecurrent, hconv⟩
  · have hnr : ¬IsRecurrent (fun t : ℝ ↦ ((t - 1) ^ 2 / (1 + (t - 1) ^ 2)) • e₀) := fun h ↦ by
      obtain ⟨t, ht, hlt⟩ := h 2 (1 / 2) (by norm_num)
      rw [hns, abs_of_nonneg (by positivity)] at hlt
      have : 1 / 2 ≤ (t - 1) ^ 2 / (1 + (t - 1) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact ⟨fun t ↦ ((t - 1) ^ 2 / (1 + (t - 1) ^ 2)) • e₀,
      ⟨1, fun t ↦ by rw [hns, abs_of_nonneg (by positivity)]
                     exact div_le_one_of_le₀ (by nlinarith) (by positivity)⟩,
      ⟨1, one_pos, by simp⟩, hnr, (hnr ·.isRecurrent)⟩
  · refine ⟨fun t ↦ (t ^ 2 * Real.sin t ^ 2 + 1 / (1 + t ^ 2)) • e₀, fun ⟨M, hM⟩ ↦ ?_,
      fun ⟨t, _, h0⟩ ↦ ?_, fun T ε hε ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨t, ht, hsin⟩ := exists_ge_sin_eq_one (max M 0 + 1)
      have h := hM t; rw [hns, hsin, one_pow, mul_one, abs_of_pos (by positivity)] at h
      have : (0 : ℝ) < 1 / (1 + t ^ 2) := by positivity
      nlinarith [le_max_left M 0, le_max_right M 0]
    · have := (smul_eq_zero.mp h0).resolve_right he₀_ne
      linarith [show (0 : ℝ) < t ^ 2 * Real.sin t ^ 2 + 1 / (1 + t ^ 2) by positivity]
    · obtain ⟨t, ht, hsin⟩ := exists_ge_sin_eq_zero (max (max T 0) (1 / √ε + 1))
      have h2 : 1 < t * √ε := by
        linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr hε)).mp
          (lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht))]
      have h3 : 1 < t ^ 2 * ε := by
        have := mul_lt_mul'' h2 h2 zero_le_one zero_le_one; nlinarith [Real.sq_sqrt hε.le]
      refine ⟨t, le_trans (le_trans (le_max_left T 0) (le_max_left _ _)) ht, ?_⟩
      rw [hns, hsin, zero_pow two_ne_zero, mul_zero, zero_add, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]; nlinarith
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc 1 one_pos
      obtain ⟨t, ht, hsin⟩ := exists_ge_sin_eq_one (max N 1)
      have hlt := hN t (le_trans (le_max_left N 1) ht)
      rw [dist_zero_right, hns, hsin, one_pow, mul_one, abs_of_pos (by positivity)] at hlt
      have : (0 : ℝ) < 1 / (1 + t ^ 2) := by positivity
      nlinarith [le_max_right N 1]

end

end

end Papers.arxiv_2609_25545
