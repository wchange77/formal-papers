module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxin Qiu, Aaron Bendickson, Joshua
   Kalyanapu, Jue Yan, "Accuracy and Architecture Studies of Residual Neural Network solving
   Ordinary Differential Equations", arXiv:2101.03583, https://arxiv.org/abs/2101.03583.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03583.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear, Non-Autonomous, and Differential-Algebraic ODE Benchmark Systems

This module formalizes Section 4 (Examples 4.5–4.10) of Changxin Qiu, Aaron Bendickson, Joshua
Kalyanapu, and Jue Yan, *Accuracy and Architecture Studies of Residual Neural Network solving
Ordinary Differential Equations* (`arXiv:2101.03583v1`,
`Accuracy_and_architecture_studies_of_DNN.tex`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Example 4.5 (``): `modifiedLotkaVolterraField`, `lotkaVolterraDomain`,
  `contDiffOn_modifiedLotkaVolterraField`, `modifiedLotkaVolterraField_eq_zero_iff`,
  `equilibria_mem_lotkaVolterraDomain`.
- Example 4.6 (``, ``): `augmentAutonomous`,
  `isAutonomousIVPSolution_augmentAutonomous_iff`, `ex6NonautoField`, `ex6AutoField`, `ex6Domain`,
  `contDiff_ex6AutoField`, `lipschitzOnWith_ex6AutoField`,
  `isAutonomousIVPSolution_ex6AutoField_iff`.
- Example 4.7 (``, ``): `vanDerPolField`, `vanDerPol_firstOrder_iff`,
  `vanDerPol_secondOrder_iff`, `vanDerPolField_eq_zero_iff`, `vanDerPol_origin_unstable_spiral`.
- Example 4.8 (``): `fitzhughNagumoField`, `existsUnique_fitzhughNagumo_equilibrium`,
  `fitzhughNagumo_equilibrium_enclosure`, `fitzhughNagumo_equilibrium_unstable_spiral`.
- Example 4.9 (``): `IsGeneticToggleDAESolution`, `geneticToggleReducedField`,
  `geneticToggle_denominators_ge_one`, `geneticToggle_dae_to_ode_iff`, `scaleBy20`,
  `bijOn_scaleBy20_geneticToggleDomain`, `isAutonomousIVPSolution_scaleBy20_iff`.
- Example 4.10 (``): `IsElectricNetworkDAESolution`, `electricNetworkReducedField`,
  `isElectricNetworkDAESolution_iff`, `exists_lipschitzWith_electricNetworkReducedField`,
  `existsUnique_electricNetwork_dae`, `existsUnique_pulchElectricNetwork_ivp`.

## Formalization Notes
None.
-/

public section
open scoped ContDiff Matrix
namespace Papers.arxiv_2101_03583

/-! ### Coordinatewise Calculus and Planar Jacobian Helpers -/
private lemma hasDerivAt_piLp {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ γ s i) (v i) t := by
  refine ⟨fun h i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h,
    fun h ↦ ?_⟩
  have hcomp := (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin n ↦ ℝ)
    (fun i ↦ γ t i)).comp_hasDerivAt t (hasDerivAt_pi.2 h)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasFDerivAt_planar {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 0)
      (a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        b • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x)
    (h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 1)
      (c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        d • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x) :
    HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, b; c, d]) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i; rw [hasFDerivWithinAt_univ]
  fin_cases i
  · exact h0.congr_fderiv (by ext y; simp; rfl)
  · exact h1.congr_fderiv (by ext y; simp; rfl)
private lemma toLinearMap_toEuclideanCLM_eq_toLin (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap = Matrix.toLin
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A :=
  by rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]; ext; simp [Matrix.toEuclideanCLM_apply]
private lemma trace_toEuclideanCLM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap = A.trace := by
  rw [toLinearMap_toEuclideanCLM_eq_toLin,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    LinearMap.toMatrix_toLin]
private lemma det_toLinearMap_toEuclideanCLM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap = A.det := by
  rw [toLinearMap_toEuclideanCLM_eq_toLin, LinearMap.det_toLin]
private lemma sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg a) h 2
private lemma contDiff_coord {n : ℕ} (j : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := contDiff_piLp_apply 2

/-! ### Modified Lotka–Volterra Predator–Prey System -/

/-- Planar vector field of the modified Lotka–Volterra predator–prey ODE model. -/
noncomputable def modifiedLotkaVolterraField
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 * (1 - (1 / 5 : ℝ) * x 0 - 2 * x 1 / (x 0 + 6)),
    x 1 * (-(1 / 4 : ℝ) + x 0 / (x 0 + 6))]
theorem modifiedLotkaVolterraField_def : modifiedLotkaVolterraField = fun x ↦
    WithLp.toLp 2 ![x 0 * (1 - (1 / 5 : ℝ) * x 0 - 2 * x 1 / (x 0 + 6)),
      x 1 * (-(1 / 4 : ℝ) + x 0 / (x 0 + 6))] := by rfl
@[simp, grind =] theorem modifiedLotkaVolterraField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedLotkaVolterraField x 0 = x 0 * (1 - (1 / 5 : ℝ) * x 0 - 2 * x 1 / (x 0 + 6)) := by rfl
@[simp, grind =] theorem modifiedLotkaVolterraField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedLotkaVolterraField x 1 = x 1 * (-(1 / 4 : ℝ) + x 0 / (x 0 + 6)) := by rfl
/-- Domain of interest `[0, 5] × [0, 5]` for the modified Lotka–Volterra predator–prey model. -/
def lotkaVolterraDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 5 ∧ x 1 ∈ Set.Icc 0 5}
theorem lotkaVolterraDomain_def :
    lotkaVolterraDomain = {x | x 0 ∈ Set.Icc 0 5 ∧ x 1 ∈ Set.Icc 0 5} := by rfl
@[simp, grind =] theorem mem_lotkaVolterraDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lotkaVolterraDomain ↔ x 0 ∈ Set.Icc 0 5 ∧ x 1 ∈ Set.Icc 0 5 := by rfl
/-- Strict positivity of the denominator `x 0 + 6` across `lotkaVolterraDomain`. -/
theorem add_six_pos_of_mem_lotkaVolterraDomain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ lotkaVolterraDomain) : 0 < x 0 + 6 := by
  linarith [(mem_lotkaVolterraDomain_iff.mp hx).1.1]
/-- Smoothness (`C^∞`) of `modifiedLotkaVolterraField` on the open half-plane `{x | -6 < x 0}`. -/
theorem contDiffOn_modifiedLotkaVolterraField_halfspace :
    ContDiffOn ℝ ∞ modifiedLotkaVolterraField {x | -6 < x 0} := by
  rw [contDiffOn_piLp]
  have hx0 := (contDiff_coord (n := 2) 0).contDiffOn (s := {x | -6 < x 0})
  have hx1 := (contDiff_coord (n := 2) 1).contDiffOn (s := {x | -6 < x 0})
  have hden := hx0.add (contDiffOn_const (c := (6 : ℝ)))
  have hne : ∀ x ∈ ({x : EuclideanSpace ℝ (Fin 2) | -6 < x 0}), x 0 + 6 ≠ 0 :=
    fun x hx ↦ by change -6 < x 0 at hx; linarith
  intro i; fin_cases i
  · exact hx0.mul ((contDiffOn_const.sub (contDiffOn_const.mul hx0)).sub
      ((contDiffOn_const.mul hx1).div hden hne))
  · exact hx1.mul (contDiffOn_const.add (hx0.div hden hne))
/-- Smoothness (`C^∞`) of `modifiedLotkaVolterraField` on `lotkaVolterraDomain`. -/
theorem contDiffOn_modifiedLotkaVolterraField :
    ContDiffOn ℝ ∞ modifiedLotkaVolterraField lotkaVolterraDomain :=
  contDiffOn_modifiedLotkaVolterraField_halfspace.mono fun x hx ↦ by
    change -6 < x 0; linarith [(mem_lotkaVolterraDomain_iff.mp hx).1.1]
/-- Equilibria `(0, 0)`, `(5, 0)`, `(2, 12 / 5)` of `modifiedLotkaVolterraField` for `-6 < x 0`. -/
theorem modifiedLotkaVolterraField_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : -6 < x 0) :
    modifiedLotkaVolterraField x = 0 ↔
      x = 0 ∨ x = WithLp.toLp 2 ![5, 0] ∨ x = WithLp.toLp 2 ![2, 12 / 5] := by
  have hden : x 0 + 6 ≠ 0 := by linarith
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl <;> (ext i; fin_cases i <;> simp <;> norm_num)⟩
  have h0 : x 0 * (1 - (1 / 5 : ℝ) * x 0 - 2 * x 1 / (x 0 + 6)) = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : x 1 * (-(1 / 4 : ℝ) + x 0 / (x 0 + 6)) = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  rcases mul_eq_zero.mp h1 with hx1 | hx0_eq
  · rw [hx1] at h0; rcases mul_eq_zero.mp h0 with hx0 | hprey
    · left; ext i; fin_cases i <;> simp [hx0, hx1]
    · right; left; simp only [mul_zero, zero_div, sub_zero] at hprey
      ext i; fin_cases i <;> simp [show x 0 = 5 by linarith, hx1]
  · right; right; have hx0_two : x 0 = 2 := by field_simp [hden] at hx0_eq; linarith
    rw [hx0_two] at h0; have hx1_val : x 1 = 12 / 5 := by norm_num at h0; linarith
    ext i; fin_cases i <;> simp [hx0_two, hx1_val]
/-- All three equilibria `(0, 0)`, `(5, 0)`, and `(2, 12 / 5)` lie in `lotkaVolterraDomain`. -/
theorem equilibria_mem_lotkaVolterraDomain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ lotkaVolterraDomain ∧
      WithLp.toLp 2 ![5, 0] ∈ lotkaVolterraDomain ∧
      WithLp.toLp 2 ![2, 12 / 5] ∈ lotkaVolterraDomain :=
  ⟨by simp [mem_lotkaVolterraDomain_iff], by simp [mem_lotkaVolterraDomain_iff],
    by rw [mem_lotkaVolterraDomain_iff]; constructor <;> simp <;> norm_num⟩

/-! ### Non-Autonomous State Augmentation and 4D Benchmark System -/
section Augmentation
variable {n : ℕ}
/-- Projection of an `(n + 1)`-dimensional state onto its first `n` physical coordinates. -/
def stateProj (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z i.castSucc)
theorem stateProj_def :
    stateProj (n := n) = fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ z i.castSucc) := by rfl
@[simp, grind =] theorem stateProj_apply (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    stateProj z i = z i.castSucc := by rfl
/-- Augmentation of an `n`-dimensional state `x` with an auxiliary scalar time coordinate `t`. -/
def augmentState (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t)
theorem augmentState_def : augmentState (n := n) =
    fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦ WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t) := by
  rfl
@[simp, grind =] theorem augmentState_apply_castSucc (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin n) : augmentState x t i.castSucc = x i := by simp [augmentState_def]
@[simp, grind =] theorem augmentState_apply_last (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    augmentState x t (Fin.last n) = t := by simp [augmentState_def]
@[simp, grind =] theorem stateProj_augmentState (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    stateProj (augmentState x t) = x := by ext i; simp
/-- Autonomous vector field on `ℝ^(n+1)` appending the auxiliary coordinate `z_{n+1}' = 1`. -/
def augmentAutonomous (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  augmentState (F (stateProj z) (z (Fin.last n))) 1
theorem augmentAutonomous_def (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    augmentAutonomous F = fun z ↦ augmentState (F (stateProj z) (z (Fin.last n))) 1 := by rfl
@[simp, grind =] theorem augmentAutonomous_apply_castSucc
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    augmentAutonomous F z i.castSucc = F (stateProj z) (z (Fin.last n)) i := by
  simp [augmentAutonomous_def]
@[simp, grind =] theorem augmentAutonomous_apply_last
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    augmentAutonomous F z (Fin.last n) = 1 := by simp [augmentAutonomous_def]
/-- Equivalence between the `(n + 1)`-dimensional augmented IVP and the non-autonomous IVP. -/
theorem isAutonomousIVPSolution_augmentAutonomous_iff
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ (Fin.last n) = t₀)
    {z : ℝ → EuclideanSpace ℝ (Fin (n + 1))} :
    IsAutonomousIVPSolution (augmentAutonomous F) t₀ z₀ z ↔ (∀ t : ℝ, z t (Fin.last n) = t) ∧
      IsNonautoIVPSolution F t₀ (stateProj z₀) (fun t ↦ stateProj (z t)) := by
  rw [isAutonomousIVPSolution_iff, isNonautoIVPSolution_iff]; constructor
  · rintro ⟨hinit, hderiv⟩
    have hlast : ∀ t : ℝ, z t (Fin.last n) = t := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ z s (Fin.last n) - s) 0 t := fun t ↦ by
        have h1 : HasDerivAt (fun s ↦ z s (Fin.last n)) 1 t := by
          simpa using (hasDerivAt_piLp.mp (hderiv t)) (Fin.last n)
        have hsub := h1.sub (hasDerivAt_id' t); rw [sub_self] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
        (fun t ↦ (hd t).deriv)
      intro t; have ht := hconst t t₀; simp only [hinit, hz₀, sub_self] at ht; linarith
    exact ⟨hlast, by rw [hinit], fun t ↦ hasDerivAt_piLp.mpr fun i ↦ by
      simpa [hlast t] using (hasDerivAt_piLp.mp (hderiv t)) i.castSucc⟩
  · rintro ⟨hlast, hinit, hderiv⟩; refine ⟨?_, fun t ↦ hasDerivAt_piLp.mpr fun j ↦ ?_⟩
    · ext j; exact Fin.lastCases (by rw [hlast t₀, hz₀])
        (fun i ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hinit) j
    · exact Fin.lastCases (by simpa [hlast] using hasDerivAt_id' t)
        (fun i ↦ by simpa [hlast t] using (hasDerivAt_piLp.mp (hderiv t)) i) j
/-- Lifting bijection between `x` and `t ↦ augmentState (x t) t` for `augmentAutonomous F`. -/
theorem isAutonomousIVPSolution_augmentState_iff
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAutonomousIVPSolution (augmentAutonomous F) t₀ (augmentState x₀ t₀)
        (fun t ↦ augmentState (x t) t) ↔ IsNonautoIVPSolution F t₀ x₀ x := by
  simpa using isAutonomousIVPSolution_augmentAutonomous_iff (F := F)
    (z₀ := augmentState x₀ t₀) (augmentState_apply_last x₀ t₀) (z := fun t ↦ augmentState (x t) t)
end Augmentation
/-- Three-variable non-autonomous ODE field with explicit affine and `exp(-t)` forcing. -/
noncomputable def ex6NonautoField (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x 0 + x 2 - t + Real.exp (-t), x 0 + x 1 + 5,
      -2 * x 0 - x 2 - 2 * t - Real.exp (-t)]
theorem ex6NonautoField_def : ex6NonautoField = fun x t ↦ WithLp.toLp 2
    ![x 0 + x 2 - t + Real.exp (-t), x 0 + x 1 + 5,
      -2 * x 0 - x 2 - 2 * t - Real.exp (-t)] := by rfl
@[simp, grind =] theorem ex6NonautoField_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ex6NonautoField x t 0 = x 0 + x 2 - t + Real.exp (-t) := by rfl
@[simp, grind =] theorem ex6NonautoField_apply_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ex6NonautoField x t 1 = x 0 + x 1 + 5 := by rfl
@[simp, grind =] theorem ex6NonautoField_apply_two (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ex6NonautoField x t 2 = -2 * x 0 - x 2 - 2 * t - Real.exp (-t) := by rfl
/-- Four-variable autonomous vector field obtained by state-augmenting `ex6NonautoField`. -/
noncomputable def ex6AutoField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  augmentAutonomous ex6NonautoField
theorem ex6AutoField_def : ex6AutoField = augmentAutonomous ex6NonautoField := by rfl
@[simp, grind =] theorem ex6AutoField_apply_zero (z : EuclideanSpace ℝ (Fin 4)) :
    ex6AutoField z 0 = z 0 + z 2 - z 3 + Real.exp (-z 3) := by rfl
@[simp, grind =] theorem ex6AutoField_apply_one (z : EuclideanSpace ℝ (Fin 4)) :
    ex6AutoField z 1 = z 0 + z 1 + 5 := by rfl
@[simp, grind =] theorem ex6AutoField_apply_two (z : EuclideanSpace ℝ (Fin 4)) :
    ex6AutoField z 2 = -2 * z 0 - z 2 - 2 * z 3 - Real.exp (-z 3) := by rfl
@[simp, grind =] theorem ex6AutoField_apply_three (z : EuclideanSpace ℝ (Fin 4)) :
    ex6AutoField z 3 = 1 := by rfl
/-- Domain of interest `[-5, 5] × [-10, 0] × [-6, 4] × [1, 2]` for `ex6AutoField`. -/
def ex6Domain : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | z 0 ∈ Set.Icc (-5) 5 ∧ z 1 ∈ Set.Icc (-10) 0 ∧ z 2 ∈ Set.Icc (-6) 4 ∧ z 3 ∈ Set.Icc 1 2}
theorem ex6Domain_def : ex6Domain = {z | z 0 ∈ Set.Icc (-5) 5 ∧ z 1 ∈ Set.Icc (-10) 0 ∧
    z 2 ∈ Set.Icc (-6) 4 ∧ z 3 ∈ Set.Icc 1 2} := by rfl
@[simp, grind =] theorem mem_ex6Domain_iff {z : EuclideanSpace ℝ (Fin 4)} :
    z ∈ ex6Domain ↔ z 0 ∈ Set.Icc (-5) 5 ∧ z 1 ∈ Set.Icc (-10) 0 ∧ z 2 ∈ Set.Icc (-6) 4 ∧
      z 3 ∈ Set.Icc 1 2 := by rfl
/-- Global `C^∞` smoothness of `ex6AutoField` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_ex6AutoField : ContDiff ℝ ∞ ex6AutoField := by
  rw [contDiff_piLp]; intro j; fin_cases j
  · exact (((contDiff_coord 0).add (contDiff_coord 2)).sub (contDiff_coord 3)).add
      (Real.contDiff_exp.comp (contDiff_coord 3).neg)
  · exact ((contDiff_coord 0).add (contDiff_coord 1)).add contDiff_const
  · exact (((contDiff_const.mul (contDiff_coord 0)).sub (contDiff_coord 2)).sub
      (contDiff_const.mul (contDiff_coord 3))).sub (Real.contDiff_exp.comp (contDiff_coord 3).neg)
  · exact contDiff_const
private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hderiv : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id' s).neg).exp
  have hbound : ∀ s ∈ Set.Ici (1 : ℝ), ‖-Real.exp (-s)‖ ≤ (1 : ℝ) := fun s hs ↦ by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hs])
  simpa [Real.norm_eq_abs] using (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound hb ha
/-- Lipschitz continuity (`K = 8`) of `ex6AutoField` on the half-space strip `{z | 1 ≤ z 3}`. -/
theorem lipschitzOnWith_ex6AutoField_strip :
    LipschitzOnWith 8 ex6AutoField {z : EuclideanSpace ℝ (Fin 4) | 1 ≤ z 3} := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun y hy z hz ↦ ?_
  have hc : ∀ j : Fin 4, -(‖y - z‖) ≤ y j - z j ∧ y j - z j ≤ ‖y - z‖ := fun j ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) j)
  have hexp := abs_le.mp ((abs_exp_neg_sub_le hy hz).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 3))
  have h0 : |(ex6AutoField y - ex6AutoField z) 0| ≤ 4 * ‖y - z‖ := abs_le.mpr
    ⟨by simp; linarith [hc 0, hc 2, hc 3, hexp], by simp; linarith [hc 0, hc 2, hc 3, hexp]⟩
  have h1 : |(ex6AutoField y - ex6AutoField z) 1| ≤ 2 * ‖y - z‖ :=
    abs_le.mpr ⟨by simp; linarith [hc 0, hc 1], by simp; linarith [hc 0, hc 1]⟩
  have h2 : |(ex6AutoField y - ex6AutoField z) 2| ≤ 6 * ‖y - z‖ := abs_le.mpr
    ⟨by simp; linarith [hc 0, hc 2, hc 3, hexp], by simp; linarith [hc 0, hc 2, hc 3, hexp]⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
  rw [norm_sq_eq_sum, Fin.sum_univ_four, show (ex6AutoField y - ex6AutoField z) 3 = 0 by simp]
  push_cast
  nlinarith [sq_le_of_abs_le h0, sq_le_of_abs_le h1, sq_le_of_abs_le h2, sq_nonneg ‖y - z‖]
/-- Lipschitz continuity (`K = 8`) of `ex6AutoField` on `ex6Domain`. -/
theorem lipschitzOnWith_ex6AutoField : LipschitzOnWith 8 ex6AutoField ex6Domain :=
  lipschitzOnWith_ex6AutoField_strip.mono fun _ hz ↦ (mem_ex6Domain_iff.mp hz).2.2.2.1
/-- The augmented initial state `(2, -9, 0, 11 / 10)` lies in `ex6Domain`. -/
theorem ex6Init_mem_ex6Domain : WithLp.toLp 2 ![2, -9, 0, 11 / 10] ∈ ex6Domain := by
  rw [mem_ex6Domain_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
/-- Trajectory equivalence at `(2, -9, 0)` and `t₀ = 11 / 10` for `ex6AutoField`. -/
theorem isAutonomousIVPSolution_ex6AutoField_iff {z : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsAutonomousIVPSolution ex6AutoField (11 / 10) (WithLp.toLp 2 ![2, -9, 0, 11 / 10]) z ↔
      (∀ t : ℝ, z t 3 = t) ∧ IsNonautoIVPSolution ex6NonautoField (11 / 10)
        (WithLp.toLp 2 ![2, -9, 0]) (fun t ↦ stateProj (z t)) := by
  have hproj : stateProj (WithLp.toLp 2 ![2, -9, 0, 11 / 10] : EuclideanSpace ℝ (Fin 4)) =
      WithLp.toLp 2 ![2, -9, 0] := by ext i; fin_cases i <;> rfl
  rw [ex6AutoField_def, isAutonomousIVPSolution_augmentAutonomous_iff (by rfl), hproj]; rfl

/-! ### Van der Pol Oscillator -/

/-- Planar first-order vector field of the Van der Pol oscillator with damping parameter `μ`. -/
def vanDerPolField (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0 + μ * (1 - (x 0) ^ 2) * x 1]
theorem vanDerPolField_def (μ : ℝ) :
    vanDerPolField μ = fun x ↦ WithLp.toLp 2 ![x 1, -x 0 + μ * (1 - (x 0) ^ 2) * x 1] := by rfl
@[simp, grind =] theorem vanDerPolField_apply_zero (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField μ x 0 = x 1 := by rfl
@[simp, grind =] theorem vanDerPolField_apply_one (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField μ x 1 = -x 0 + μ * (1 - (x 0) ^ 2) * x 1 := by rfl
/-- Domain of interest `[-3, 3] × [-20, 20]` for the Van der Pol oscillator. -/
def vanDerPolDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-3) 3 ∧ x 1 ∈ Set.Icc (-20) 20}
theorem vanDerPolDomain_def :
    vanDerPolDomain = {x | x 0 ∈ Set.Icc (-3) 3 ∧ x 1 ∈ Set.Icc (-20) 20} := by rfl
@[simp, grind =] theorem mem_vanDerPolDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vanDerPolDomain ↔ x 0 ∈ Set.Icc (-3) 3 ∧ x 1 ∈ Set.Icc (-20) 20 := by rfl
/-- Global `C^∞` smoothness of `vanDerPolField μ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_vanDerPolField (μ : ℝ) : ContDiff ℝ ∞ (vanDerPolField μ) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact contDiff_coord 1
  · exact (contDiff_coord 0).neg.add ((contDiff_const.mul
      (contDiff_const.sub ((contDiff_coord 0).pow 2))).mul (contDiff_coord 1))
/-- First-order ODE pair `(u, u')` equivalence with `vanDerPolField μ` trajectories. -/
theorem vanDerPol_firstOrder_iff {μ : ℝ} {u u' : ℝ → ℝ} :
    (∀ t : ℝ, HasDerivAt u (u' t) t ∧ HasDerivAt u' (-u t + μ * (1 - (u t) ^ 2) * u' t) t) ↔
      IsAutonomousIVPSolution (vanDerPolField μ) 0 (WithLp.toLp 2 ![u 0, u' 0])
        (fun t ↦ WithLp.toLp 2 ![u t, u' t]) := by
  rw [isAutonomousIVPSolution_iff]
  refine ⟨fun h ↦ ⟨rfl, fun t ↦ hasDerivAt_piLp.mpr fun i ↦ ?_⟩,
    fun ⟨_, h⟩ t ↦ ⟨(hasDerivAt_piLp.mp (h t)) 0, (hasDerivAt_piLp.mp (h t)) 1⟩⟩
  fin_cases i; exacts [(h t).1, (h t).2]
/-- Scalar second-order Van der Pol equation equivalence with `vanDerPolField μ`. -/
theorem vanDerPol_secondOrder_iff {μ : ℝ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) :
    (∀ t : ℝ, deriv (deriv u) t - μ * (1 - (u t) ^ 2) * deriv u t + u t = 0) ↔
      IsAutonomousIVPSolution (vanDerPolField μ) 0 (WithLp.toLp 2 ![u 0, deriv u 0])
        (fun t ↦ WithLp.toLp 2 ![u t, deriv u t]) := by
  rw [← vanDerPol_firstOrder_iff]
  refine forall_congr' fun t ↦ ⟨fun heq ↦ ?_, fun ⟨_, hd2⟩ ↦ by linarith [hd2.deriv]⟩
  have h2 : deriv (deriv u) t = -u t + μ * (1 - (u t) ^ 2) * deriv u t := by linarith
  exact ⟨(hu t).hasDerivAt, h2 ▸ (hu' t).hasDerivAt⟩
/-- The origin `(0, 0)` is the unique equilibrium of `vanDerPolField μ`. -/
theorem vanDerPolField_eq_zero_iff (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField μ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i; fin_cases i <;> simp⟩
  have hx1 : x 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hx0 : -x 0 + μ * (1 - (x 0) ^ 2) * x 1 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  rw [hx1] at hx0; have hx0' : x 0 = 0 := by linarith
  ext i; fin_cases i <;> simp [hx0', hx1]
/-- Jacobian `fderiv` of `vanDerPolField μ` at the origin `(0, 0)`. -/
theorem fderiv_vanDerPolField_zero (μ : ℝ) :
    fderiv ℝ (vanDerPolField μ) 0 = Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, 1; -1, μ] := by
  refine (hasFDerivAt_planar (a := 0) (b := 1) (c := -1) (d := μ) ?_ ?_).fderiv
  · simpa using (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  · let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 0 := p0.hasFDerivAt
    have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ μ * (1 - (y 0) ^ 2))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin 2)) := by
      simpa using ((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).sub
        (hp0.pow 2)).const_mul μ
    exact (hp0.neg.add (hquad.mul p1.hasFDerivAt)).congr_fderiv (by ext y; simp [p0, p1])
/-- Unstable spiral classification (`trace = 1/5`, `det = 1`, `Δ = -99/25`) at `μ = 1 / 5`. -/
theorem vanDerPol_origin_unstable_spiral :
    let J := (fderiv ℝ (vanDerPolField (1 / 5)) 0).toLinearMap
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) J = 1 / 5 ∧
      LinearMap.det J = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) J ^ 2 - 4 * LinearMap.det J = -99 / 25 := by
  dsimp only
  rw [fderiv_vanDerPolField_zero, trace_toEuclideanCLM, det_toLinearMap_toEuclideanCLM,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of]; norm_num

/-! ### FitzHugh–Nagumo Equation -/

/-- Planar vector field of the FitzHugh–Nagumo excitable-membrane ODE model with stimulus `k`. -/
noncomputable def fitzhughNagumoField (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * (x 0 + x 1 - (1 / 3 : ℝ) * (x 0) ^ 3 - k),
    -(1 / 3 : ℝ) * (x 0 + (4 / 5 : ℝ) * x 1 - 7 / 10)]
theorem fitzhughNagumoField_def (k : ℝ) : fitzhughNagumoField k = fun x ↦
    WithLp.toLp 2 ![3 * (x 0 + x 1 - (1 / 3 : ℝ) * (x 0) ^ 3 - k),
      -(1 / 3 : ℝ) * (x 0 + (4 / 5 : ℝ) * x 1 - 7 / 10)] := by rfl
@[simp, grind =] theorem fitzhughNagumoField_apply_zero (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoField k x 0 = 3 * (x 0 + x 1 - (1 / 3 : ℝ) * (x 0) ^ 3 - k) := by rfl
@[simp, grind =] theorem fitzhughNagumoField_apply_one (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoField k x 1 = -(1 / 3 : ℝ) * (x 0 + (4 / 5 : ℝ) * x 1 - 7 / 10) := by rfl
/-- Domain of interest `[-5, 5] × [-5, 5]` for the FitzHugh–Nagumo ODE system. -/
def fitzhughNagumoDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-5) 5 ∧ x 1 ∈ Set.Icc (-5) 5}
theorem fitzhughNagumoDomain_def :
    fitzhughNagumoDomain = {x | x 0 ∈ Set.Icc (-5) 5 ∧ x 1 ∈ Set.Icc (-5) 5} := by rfl
@[simp, grind =] theorem mem_fitzhughNagumoDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fitzhughNagumoDomain ↔ x 0 ∈ Set.Icc (-5) 5 ∧ x 1 ∈ Set.Icc (-5) 5 := by rfl
/-- Global `C^∞` smoothness of `fitzhughNagumoField k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_fitzhughNagumoField (k : ℝ) : ContDiff ℝ ∞ (fitzhughNagumoField k) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact contDiff_const.mul ((((contDiff_coord 0).add (contDiff_coord 1)).sub
      (contDiff_const.mul ((contDiff_coord 0).pow 3))).sub contDiff_const)
  · exact contDiff_const.mul (((contDiff_coord 0).add (contDiff_const.mul (contDiff_coord 1))).sub
      contDiff_const)

private lemma strictMono_fhnCubic : StrictMono (fun u : ℝ ↦ 8 * u ^ 3 + 6 * u - 9) :=
  fun _ _ hab ↦ by linarith [Odd.strictMono_pow (by decide : Odd 3) hab]

private lemma fhn_eq_zero_iff_cubic {x : EuclideanSpace ℝ (Fin 2)} :
    fitzhughNagumoField (1 / 2) x = 0 ↔
      8 * (x 0) ^ 3 + 6 * x 0 - 9 = 0 ∧ x 1 = (7 - 10 * x 0) / 8 := by
  refine ⟨fun h ↦ ?_, fun ⟨hcub, hx1⟩ ↦ ?_⟩
  · have h0 : 3 * (x 0 + x 1 - (1 / 3 : ℝ) * (x 0) ^ 3 - 1 / 2) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : -(1 / 3 : ℝ) * (x 0 + (4 / 5 : ℝ) * x 1 - 7 / 10) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hx1 : x 1 = (7 - 10 * x 0) / 8 := by linarith
    exact ⟨by rw [hx1] at h0; linarith, hx1⟩
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, fitzhughNagumoField_apply_zero, PiLp.zero_apply, hx1]; linarith
    · simp only [Fin.mk_one, fitzhughNagumoField_apply_one, PiLp.zero_apply, hx1]; ring

private lemma exists_fhnRoot :
    ∃ u₀ ∈ Set.Ioo (4 / 5 : ℝ) (17 / 20), 8 * u₀ ^ 3 + 6 * u₀ - 9 = 0 := by
  let p : ℝ → ℝ := fun u ↦ 8 * u ^ 3 + 6 * u - 9
  obtain ⟨u₀, hu_mem, hu₀⟩ := intermediate_value_Icc (by norm_num : (4 / 5 : ℝ) ≤ 17 / 20)
    (by fun_prop : ContinuousOn p _)
    (by simp only [p, Set.mem_Icc]; constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  refine ⟨u₀, ⟨lt_of_le_of_ne hu_mem.1 fun h ↦ ?_, lt_of_le_of_ne hu_mem.2 fun h ↦ ?_⟩, hu₀⟩
  · rw [← h] at hu₀; norm_num [p] at hu₀
  · rw [h] at hu₀; norm_num [p] at hu₀

/-- Existence and uniqueness of the critical point of `fitzhughNagumoField (1 / 2)`. -/
theorem existsUnique_fitzhughNagumo_equilibrium :
    ∃! xStar : EuclideanSpace ℝ (Fin 2), fitzhughNagumoField (1 / 2) xStar = 0 := by
  obtain ⟨u₀, _, hu₀⟩ := exists_fhnRoot
  refine ⟨WithLp.toLp 2 ![u₀, (7 - 10 * u₀) / 8], ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [fhn_eq_zero_iff_cubic]; exact ⟨hu₀, rfl⟩
  · dsimp only at hy; rw [fhn_eq_zero_iff_cubic] at hy
    have hy0 : y 0 = u₀ := strictMono_fhnCubic.injective (hy.1.trans hu₀.symm)
    ext i; fin_cases i <;> simp [hy0, hy.2]
/-- Tight rational enclosure `xStar 0 ∈ (4 / 5, 17 / 20)` for the equilibrium at `k = 1 / 2`. -/
theorem fitzhughNagumo_equilibrium_enclosure {xStar : EuclideanSpace ℝ (Fin 2)}
    (hx : fitzhughNagumoField (1 / 2) xStar = 0) :
    xStar 0 ∈ Set.Ioo (4 / 5) (17 / 20) ∧ xStar 1 = (7 - 10 * xStar 0) / 8 := by
  obtain ⟨hcub, hx1⟩ := fhn_eq_zero_iff_cubic.mp hx
  obtain ⟨u₀, hu_ioo, hu₀⟩ := exists_fhnRoot
  exact ⟨strictMono_fhnCubic.injective (hcub.trans hu₀.symm) ▸ hu_ioo, hx1⟩
/-- Any equilibrium of `fitzhughNagumoField (1 / 2)` lies inside `fitzhughNagumoDomain`. -/
theorem fitzhughNagumo_equilibrium_mem_domain {xStar : EuclideanSpace ℝ (Fin 2)}
    (hx : fitzhughNagumoField (1 / 2) xStar = 0) : xStar ∈ fitzhughNagumoDomain := by
  obtain ⟨⟨hlo, hhi⟩, hx1⟩ := fitzhughNagumo_equilibrium_enclosure hx
  exact mem_fitzhughNagumoDomain_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
/-- Exact Jacobian `fderiv` of `fitzhughNagumoField k` at an arbitrary state `x`. -/
theorem fderiv_fitzhughNagumoField (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fitzhughNagumoField k) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![3 - 3 * (x 0) ^ 2, 3; -(1 / 3), -(4 / 15)] := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  refine (hasFDerivAt_planar (a := 3 - 3 * (x 0) ^ 2) (b := 3)
    (c := -(1 / 3)) (d := -(4 / 15)) ?_ ?_).fderiv
  · exact ((((hp0.add hp1).sub ((hp0.pow 3).const_mul (1 / 3 : ℝ))).sub
      (hasFDerivAt_const k x)).const_mul 3).congr_fderiv (by ext y; simp [p0, p1]; ring)
  · exact ((((hp0.add (hp1.const_mul (4 / 5 : ℝ))).sub
      (hasFDerivAt_const (7 / 10 : ℝ) x))).const_mul (-(1 / 3 : ℝ))).congr_fderiv
      (by ext y; simp [p0, p1]; ring)
/-- Unstable spiral classification (`trace > 0`, `det > 0`, `Δ < 0`) for `k = 1 / 2`. -/
theorem fitzhughNagumo_equilibrium_unstable_spiral {xStar : EuclideanSpace ℝ (Fin 2)}
    (hx : fitzhughNagumoField (1 / 2) xStar = 0) :
    let J := (fderiv ℝ (fitzhughNagumoField (1 / 2)) xStar).toLinearMap
    0 < LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) J ∧
      0 < LinearMap.det J ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) J ^ 2 - 4 * LinearMap.det J < 0 := by
  obtain ⟨⟨hlo, hhi⟩, _⟩ := fitzhughNagumo_equilibrium_enclosure hx
  dsimp only; rw [fderiv_fitzhughNagumoField, trace_toEuclideanCLM,
    det_toLinearMap_toEuclideanCLM, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have hsq_lo : (16 / 25 : ℝ) < (xStar 0) ^ 2 := by nlinarith
  have hsq_hi : (xStar 0) ^ 2 < 289 / 400 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-! ### Genetic Toggle Switch DAE and Domain Rescaling -/

section GeneticToggle
variable (α₁ α₂ β γ iptg K η : ℝ)
/-- Semi-explicit DAE solution predicate for the genetic toggle switch model. -/
def IsGeneticToggleDAESolution (x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ x t 1 ∧ 0 < 1 + iptg / K ∧ 1 + (x t 1) ^ β ≠ 0 ∧ 1 + z t * γ ≠ 0 ∧
    HasDerivAt (fun s ↦ x s 0) (α₁ / (1 + (x t 1) ^ β) - x t 0) t ∧
    HasDerivAt (fun s ↦ x s 1) (α₂ / (1 + z t * γ) - x t 1) t ∧ z t = x t 0 / (1 + iptg / K) ^ η
theorem isGeneticToggleDAESolution_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) :
    IsGeneticToggleDAESolution α₁ α₂ β γ iptg K η x z = ∀ t : ℝ,
      0 ≤ x t 1 ∧ 0 < 1 + iptg / K ∧ 1 + (x t 1) ^ β ≠ 0 ∧ 1 + z t * γ ≠ 0 ∧
      HasDerivAt (fun s ↦ x s 0) (α₁ / (1 + (x t 1) ^ β) - x t 0) t ∧
      HasDerivAt (fun s ↦ x s 1) (α₂ / (1 + z t * γ) - x t 1) t ∧
      z t = x t 0 / (1 + iptg / K) ^ η := by rfl
@[simp, grind =] theorem isGeneticToggleDAESolution_iff {α₁ α₂ β γ iptg K η : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ → ℝ} :
    IsGeneticToggleDAESolution α₁ α₂ β γ iptg K η x z ↔ ∀ t : ℝ,
      0 ≤ x t 1 ∧ 0 < 1 + iptg / K ∧ 1 + (x t 1) ^ β ≠ 0 ∧ 1 + z t * γ ≠ 0 ∧
      HasDerivAt (fun s ↦ x s 0) (α₁ / (1 + (x t 1) ^ β) - x t 0) t ∧
      HasDerivAt (fun s ↦ x s 1) (α₂ / (1 + z t * γ) - x t 1) t ∧
      z t = x t 0 / (1 + iptg / K) ^ η := by rfl
/-- Reduced planar ODE vector field obtained by eliminating `z` from the genetic toggle DAE. -/
noncomputable def geneticToggleReducedField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![α₁ / (1 + (x 1) ^ β) - x 0, α₂ / (1 + (x 0 / (1 + iptg / K) ^ η) * γ) - x 1]
theorem geneticToggleReducedField_def : geneticToggleReducedField α₁ α₂ β γ iptg K η = fun x ↦
    WithLp.toLp 2 ![α₁ / (1 + (x 1) ^ β) - x 0,
      α₂ / (1 + (x 0 / (1 + iptg / K) ^ η) * γ) - x 1] := by rfl
@[simp, grind =] theorem geneticToggleReducedField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    geneticToggleReducedField α₁ α₂ β γ iptg K η x 0 = α₁ / (1 + (x 1) ^ β) - x 0 := by rfl
@[simp, grind =] theorem geneticToggleReducedField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    geneticToggleReducedField α₁ α₂ β γ iptg K η x 1 =
      α₂ / (1 + (x 0 / (1 + iptg / K) ^ η) * γ) - x 1 := by rfl
end GeneticToggle
/-- Domain of interest `D = [0, 20] × [0, 20]` for the genetic toggle switch concentrations. -/
def geneticToggleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20}
theorem geneticToggleDomain_def :
    geneticToggleDomain = {x | x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20} := by rfl
@[simp, grind =] theorem mem_geneticToggleDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ geneticToggleDomain ↔ x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20 := by rfl
/-- Rescaled training domain `D' = [0, 1] × [0, 1]` for the genetic toggle switch. -/
def geneticToggleUnitDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Icc 0 1 ∧ u 1 ∈ Set.Icc 0 1}
theorem geneticToggleUnitDomain_def :
    geneticToggleUnitDomain = {u | u 0 ∈ Set.Icc 0 1 ∧ u 1 ∈ Set.Icc 0 1} := by rfl
@[simp, grind =] theorem mem_geneticToggleUnitDomain_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ geneticToggleUnitDomain ↔ u 0 ∈ Set.Icc 0 1 ∧ u 1 ∈ Set.Icc 0 1 := by rfl
/-- Lower bound `≥ 1` on all genetic toggle DAE denominators across `0 ≤ x 0`, `0 ≤ x 1`. -/
theorem geneticToggle_denominators_ge_one {β γ iptg K : ℝ} (hγ : 0 ≤ γ) (hK : 0 < K)
    (hiptg : 0 ≤ iptg) (η : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    1 ≤ 1 + iptg / K ∧ 1 ≤ 1 + (x 1) ^ β ∧ 1 ≤ 1 + (x 0 / (1 + iptg / K) ^ η) * γ := by
  have hind := Real.rpow_pos_of_pos (by linarith [div_nonneg hiptg hK.le] : 0 < 1 + iptg / K) η
  exact ⟨by linarith [div_nonneg hiptg hK.le], by linarith [Real.rpow_nonneg hx1 β],
    by linarith [mul_nonneg (div_nonneg hx0 hind.le) hγ]⟩
/-- Experimental toggle-switch denominator bounds on `geneticToggleDomain`. -/
theorem geneticToggle_benchmark_denominators_ge_one (η : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ geneticToggleDomain) : 1 ≤ 1 + (x 1) ^ (5 / 2 : ℝ) ∧
      1 ≤ 1 + (x 0 / (1 + (1 / 100000 : ℝ) / (29618 / 1000000000 : ℝ)) ^ η) * 1 := by
  have hx' := mem_geneticToggleDomain_iff.mp hx
  exact (geneticToggle_denominators_ge_one (β := 5 / 2) (γ := 1) (iptg := 1 / 100000)
    (K := 29618 / 1000000000) (by norm_num) (by norm_num) (by norm_num) η hx'.1.1 hx'.2.1).2
/-- Equivalence on `0 ≤ x 0`, `0 ≤ x 1` between the toggle DAE and `geneticToggleReducedField`. -/
theorem geneticToggle_dae_to_ode_iff {α₁ α₂ β γ iptg K η : ℝ} (hγ : 0 ≤ γ) (hK : 0 < K)
    (hiptg : 0 ≤ iptg) {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : ∀ t : ℝ, 0 ≤ x t 0 ∧ 0 ≤ x t 1) {z : ℝ → ℝ} :
    (x t₀ = x₀ ∧ IsGeneticToggleDAESolution α₁ α₂ β γ iptg K η x z) ↔
      IsAutonomousIVPSolution (geneticToggleReducedField α₁ α₂ β γ iptg K η) t₀ x₀ x ∧
        ∀ t : ℝ, z t = x t 0 / (1 + iptg / K) ^ η := by
  rw [isGeneticToggleDAESolution_iff, isAutonomousIVPSolution_iff]
  refine ⟨fun ⟨hinit, hdae⟩ ↦ ⟨⟨hinit, fun t ↦ hasDerivAt_piLp.mpr fun i ↦ ?_⟩,
    fun t ↦ (hdae t).2.2.2.2.2.2⟩, fun ⟨⟨hinit, hode⟩, hz⟩ ↦ ⟨hinit, fun t ↦ ?_⟩⟩
  · obtain ⟨_, _, _, _, hd0, hd1, hz⟩ := hdae t; fin_cases i
    exacts [hd0, by simpa [hz] using hd1]
  · obtain ⟨hden0, hden1, hden2⟩ :=
      geneticToggle_denominators_ge_one hγ hK hiptg η (hx t).1 (hx t).2
    have ht := hasDerivAt_piLp.mp (hode t)
    exact ⟨(hx t).2, by linarith, by linarith, by rw [hz t]; linarith, ht 0,
      by rw [hz t]; exact ht 1, hz t⟩
/-- Coordinate rescaling operator `x ↦ (1 / 20) • x` mapping `[0, 20]^2` onto `[0, 1]^2`. -/
noncomputable def scaleBy20 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 20 : ℝ) • x
theorem scaleBy20_def : scaleBy20 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 20 : ℝ) • x := by rfl
@[simp, grind =] theorem scaleBy20_apply (x : EuclideanSpace ℝ (Fin 2)) :
    scaleBy20 x = (1 / 20 : ℝ) • x := by rfl
@[grind =] theorem scaleBy20_apply_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    scaleBy20 x i = (1 / 20 : ℝ) * x i := by rfl
/-- `scaleBy20` maps `geneticToggleDomain` bijectively onto `geneticToggleUnitDomain`. -/
theorem bijOn_scaleBy20_geneticToggleDomain :
    Set.BijOn scaleBy20 geneticToggleDomain geneticToggleUnitDomain := by
  refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun u hu ↦ ?_⟩
  · have hx' := mem_geneticToggleDomain_iff.mp hx; rw [mem_geneticToggleUnitDomain_iff]
    exact ⟨⟨by linarith [hx'.1.1, scaleBy20_apply_coord x 0],
      by linarith [hx'.1.2, scaleBy20_apply_coord x 0]⟩,
      ⟨by linarith [hx'.2.1, scaleBy20_apply_coord x 1],
      by linarith [hx'.2.2, scaleBy20_apply_coord x 1]⟩⟩
  · ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy
    simp only [scaleBy20_apply_coord] at hi; linarith
  · have hu' := mem_geneticToggleUnitDomain_iff.mp hu; refine ⟨(20 : ℝ) • u, ?_, by ext i; simp⟩
    rw [mem_geneticToggleDomain_iff]; simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩,
      ⟨by linarith [hu'.2.1], by linarith [hu'.2.2]⟩⟩
/-- Exact trajectory conjugation under `scaleBy20` between `F` and `u ↦ (1 / 20) • F (20 • u)`. -/
theorem isAutonomousIVPSolution_scaleBy20_iff
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAutonomousIVPSolution (fun u ↦ (1 / 20 : ℝ) • F ((20 : ℝ) • u)) t₀ (scaleBy20 x₀)
        (fun t ↦ scaleBy20 (x t)) ↔ IsAutonomousIVPSolution F t₀ x₀ x := by
  rw [isAutonomousIVPSolution_iff, isAutonomousIVPSolution_iff]
  have h20 : ∀ v : EuclideanSpace ℝ (Fin 2), (20 : ℝ) • scaleBy20 v = v := fun v ↦ by
    rw [scaleBy20_apply, smul_smul]; norm_num
  constructor
  · rintro ⟨hinit, hderiv⟩
    refine ⟨by rw [← h20 (x t₀), hinit, h20], fun t ↦ hasDerivAt_piLp.mpr fun i ↦ ?_⟩
    have hi := ((hasDerivAt_piLp.mp (hderiv t)) i).const_mul (20 : ℝ)
    rw [h20 (x t), show (20 : ℝ) * (((1 / 20 : ℝ) • F (x t)) i) = F (x t) i by
      simp [PiLp.smul_apply]] at hi
    exact hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
  · rintro ⟨hinit, hderiv⟩
    refine ⟨by rw [hinit], fun t ↦ hasDerivAt_piLp.mpr fun i ↦ ?_⟩; rw [h20 (x t)]
    exact (((hasDerivAt_piLp.mp (hderiv t)) i).const_mul (1 / 20 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### Nonlinear Electric Network Index-1 DAE -/
section ElectricNetwork
variable (C L U₀ G₀ Ginf : ℝ)
/-- Semi-explicit index-1 DAE solution predicate for the nonlinear electric network. -/
def IsElectricNetworkDAESolution (x : ℝ → EuclideanSpace ℝ (Fin 2)) (v₁ v₂ : ℝ → ℝ) : Prop :=
  C ≠ 0 ∧ L ≠ 0 ∧ U₀ ≠ 0 ∧ ∀ t : ℝ,
    HasDerivAt (fun s ↦ x s 0) (v₂ t / C) t ∧ HasDerivAt (fun s ↦ x s 1) (x t 0 / L) t ∧
    0 = v₁ t - (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) - Ginf * x t 0 ∧
    0 = v₂ t + x t 1 + v₁ t
theorem isElectricNetworkDAESolution_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) (v₁ v₂ : ℝ → ℝ) :
    IsElectricNetworkDAESolution C L U₀ G₀ Ginf x v₁ v₂ = (C ≠ 0 ∧ L ≠ 0 ∧ U₀ ≠ 0 ∧ ∀ t : ℝ,
      HasDerivAt (fun s ↦ x s 0) (v₂ t / C) t ∧ HasDerivAt (fun s ↦ x s 1) (x t 0 / L) t ∧
      0 = v₁ t - (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) - Ginf * x t 0 ∧
      0 = v₂ t + x t 1 + v₁ t) := by rfl
@[simp, grind =] theorem isElectricNetworkDAESolution_iff_forall {C L U₀ G₀ Ginf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v₁ v₂ : ℝ → ℝ} :
    IsElectricNetworkDAESolution C L U₀ G₀ Ginf x v₁ v₂ ↔ C ≠ 0 ∧ L ≠ 0 ∧ U₀ ≠ 0 ∧ ∀ t : ℝ,
      HasDerivAt (fun s ↦ x s 0) (v₂ t / C) t ∧ HasDerivAt (fun s ↦ x s 1) (x t 0 / L) t ∧
      0 = v₁ t - (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) - Ginf * x t 0 ∧
      0 = v₂ t + x t 1 + v₁ t := by rfl
/-- Reduced planar vector field of the nonlinear electric network after eliminating `v₁, v₂`. -/
noncomputable def electricNetworkReducedField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 1 + (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) + Ginf * x 0) / C, x 0 / L]
theorem electricNetworkReducedField_def : electricNetworkReducedField C L U₀ G₀ Ginf = fun x ↦
    WithLp.toLp 2 ![-(x 1 + (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) + Ginf * x 0) / C,
      x 0 / L] := by rfl
@[simp, grind =] theorem electricNetworkReducedField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    electricNetworkReducedField C L U₀ G₀ Ginf x 0 =
      -(x 1 + (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) + Ginf * x 0) / C := by rfl
@[simp, grind =] theorem electricNetworkReducedField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    electricNetworkReducedField C L U₀ G₀ Ginf x 1 = x 0 / L := by rfl
end ElectricNetwork
/-- Domain of interest `[-2, 2] × [-1 / 5, 1 / 5]` for the nonlinear electric network. -/
def electricNetworkDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-(1 / 5)) (1 / 5)}
theorem electricNetworkDomain_def : electricNetworkDomain =
    {x | x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-(1 / 5)) (1 / 5)} := by rfl
@[simp, grind =] theorem mem_electricNetworkDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ electricNetworkDomain ↔ x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-(1 / 5)) (1 / 5) := by rfl
/-- Unique algebraic elimination of branch currents `v₁, v₂` in terms of `(x 0, x 1)`. -/
theorem electricNetwork_algebraic_iff {U₀ G₀ Ginf : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {v₁ v₂ : ℝ} :
    (0 = v₁ - (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) - Ginf * x 0 ∧ 0 = v₂ + x 1 + v₁) ↔
    (v₁ = (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) + Ginf * x 0 ∧
      v₂ = -(x 1 + (G₀ - Ginf) * U₀ * Real.tanh (x 0 / U₀) + Ginf * x 0)) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Equivalence (`C ≠ 0`, `L ≠ 0`, `U₀ ≠ 0`) between electric DAE and reduced ODE solutions. -/
theorem isElectricNetworkDAESolution_iff {C L U₀ G₀ Ginf : ℝ} (hC : C ≠ 0) (hL : L ≠ 0)
    (hU₀ : U₀ ≠ 0) {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v₁ v₂ : ℝ → ℝ} :
    (x t₀ = x₀ ∧ IsElectricNetworkDAESolution C L U₀ G₀ Ginf x v₁ v₂) ↔
      IsAutonomousIVPSolution (electricNetworkReducedField C L U₀ G₀ Ginf) t₀ x₀ x ∧
        (∀ t : ℝ, v₁ t = (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0) ∧
        (∀ t : ℝ,
          v₂ t = -(x t 1 + (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0)) := by
  rw [isElectricNetworkDAESolution_iff_forall, isAutonomousIVPSolution_iff]
  constructor
  · rintro ⟨hinit, _, _, _, hdae⟩
    have hv1 : ∀ t, v₁ t = (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0 :=
      fun t ↦ by linarith [(hdae t).2.2.1]
    have hv2 : ∀ t, v₂ t = -(x t 1 + (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0) :=
      fun t ↦ by linarith [(hdae t).2.2.1, (hdae t).2.2.2]
    refine ⟨⟨hinit, fun t ↦ hasDerivAt_piLp.mpr fun i ↦ ?_⟩, hv1, hv2⟩
    fin_cases i; exacts [by simpa [hv2 t] using (hdae t).1, (hdae t).2.1]
  · rintro ⟨⟨hinit, hode⟩, hv1, hv2⟩; refine ⟨hinit, hC, hL, hU₀, fun t ↦ ?_⟩
    have ht := hasDerivAt_piLp.mp (hode t)
    exact ⟨by simpa [hv2 t] using ht 0, ht 1, by linarith [hv1 t], by linarith [hv1 t, hv2 t]⟩
/-- Global `C^∞` smoothness of `electricNetworkReducedField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_electricNetworkReducedField (C L U₀ G₀ Ginf : ℝ) :
    ContDiff ℝ ∞ (electricNetworkReducedField C L U₀ G₀ Ginf) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact ((((contDiff_coord 1).add (contDiff_const.mul (Real.contDiff_tanh.comp
      ((contDiff_coord 0).div_const U₀)))).add
      (contDiff_const.mul (contDiff_coord 0))).neg).div_const C
  · exact (contDiff_coord 0).div_const L
private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (Real.hasDerivAt_tanh u).differentiableAt)
    fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.deriv_tanh, NNReal.coe_one,
    abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh u]) (by positivity)
/-- Global Lipschitz continuity of `electricNetworkReducedField` when `C, L, U₀ > 0`. -/
theorem exists_lipschitzWith_electricNetworkReducedField {C L U₀ : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hU₀ : 0 < U₀) (G₀ Ginf : ℝ) :
    ∃ K : NNReal, LipschitzWith K (electricNetworkReducedField C L U₀ G₀ Ginf) := by
  let F := electricNetworkReducedField C L U₀ G₀ Ginf
  let M : ℝ := (1 + |G₀ - Ginf| + |Ginf|) / C + 1 / L
  have hM : 0 ≤ M := by positivity
  refine ⟨M.toNNReal, lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩; rw [Real.coe_toNNReal M hM]
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hc1 := abs_le.mp (show |x 1 - y 1| ≤ ‖x - y‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1)
  have htanh : |U₀ * Real.tanh (x 0 / U₀) - U₀ * Real.tanh (y 0 / U₀)| ≤ ‖x - y‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos hU₀]
    have hlip := lipschitzWith_iff_norm_sub_le.mp lipschitzWith_tanh (x 0 / U₀) (y 0 / U₀)
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hU₀] at hlip
    exact ((mul_le_mul_of_nonneg_left hlip hU₀.le).trans_eq (mul_div_cancel₀ _ hU₀.ne')).trans hc0
  have ht2 := abs_le.mp (show |(G₀ - Ginf) *
      (U₀ * Real.tanh (x 0 / U₀) - U₀ * Real.tanh (y 0 / U₀))| ≤ |G₀ - Ginf| * ‖x - y‖ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left htanh (abs_nonneg _))
  have ht3 := abs_le.mp (show |Ginf * (x 0 - y 0)| ≤ |Ginf| * ‖x - y‖ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc0 (abs_nonneg _))
  have h0 : |(F x - F y) 0| ≤ ((1 + |G₀ - Ginf| + |Ginf|) / C) * ‖x - y‖ := by
    rw [show (F x - F y) 0 = -((x 1 - y 1) + (G₀ - Ginf) *
      (U₀ * Real.tanh (x 0 / U₀) - U₀ * Real.tanh (y 0 / U₀)) + Ginf * (x 0 - y 0)) / C by
        simp [F]; ring, neg_div, abs_neg, abs_div, abs_of_pos hC, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hC.le
  have h1 : |(F x - F y) 1| ≤ (1 / L) * ‖x - y‖ := by
    rw [show (F x - F y) 1 = (x 0 - y 0) / L by simp [F]; ring, abs_div, abs_of_pos hL,
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hc0 hL.le
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg _)); rw [norm_sq_eq_sum, Fin.sum_univ_two]
  have hposA : 0 ≤ (1 + |G₀ - Ginf| + |Ginf|) / C := by positivity
  have hposB : 0 ≤ 1 / L := by positivity
  nlinarith [sq_le_of_abs_le h0, sq_le_of_abs_le h1, mul_nonneg hposA hposB, sq_nonneg ‖x - y‖]
/-- Global existence and uniqueness of IVP solutions to `electricNetworkReducedField`. -/
theorem existsUnique_electricNetwork_ivp {C L U₀ : ℝ} (hC : 0 < C) (hL : 0 < L) (hU₀ : 0 < U₀)
    (G₀ Ginf t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAutonomousIVPSolution (electricNetworkReducedField C L U₀ G₀ Ginf) t₀ x₀ x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_electricNetworkReducedField hC hL hU₀ G₀ Ginf
  exact existsUnique_isAutonomousIVPSolution hK t₀ x₀
/-- Global existence and uniqueness of the full 4-variable DAE solution `(x, v₁, v₂)`. -/
theorem existsUnique_electricNetwork_dae {C L U₀ : ℝ} (hC : 0 < C) (hL : 0 < L) (hU₀ : 0 < U₀)
    (G₀ Ginf t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! sol : (ℝ → EuclideanSpace ℝ (Fin 2)) × (ℝ → ℝ) × (ℝ → ℝ),
      sol.1 t₀ = x₀ ∧ IsElectricNetworkDAESolution C L U₀ G₀ Ginf sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_electricNetwork_ivp hC hL hU₀ G₀ Ginf t₀ x₀
  refine ⟨(x, fun t ↦ (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0,
    fun t ↦ -(x t 1 + (G₀ - Ginf) * U₀ * Real.tanh (x t 0 / U₀) + Ginf * x t 0)),
    (isElectricNetworkDAESolution_iff hC.ne' hL.ne' hU₀.ne').mpr ⟨hx, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun ⟨y, v₁, v₂⟩ hsol ↦ ?_⟩
  obtain ⟨hy, hv1, hv2⟩ := (isElectricNetworkDAESolution_iff hC.ne' hL.ne' hU₀.ne').mp hsol
  have hy_eq : y = x := hx_uniq y hy; subst hy_eq
  exact Prod.ext rfl (Prod.ext (funext hv1) (funext hv2))
/-- Global existence and uniqueness for the benchmark electric network DAE at `(1, 3 / 20)`. -/
theorem existsUnique_pulchElectricNetwork_ivp :
    WithLp.toLp 2 ![1, 3 / 20] ∈ electricNetworkDomain ∧
      ∃! sol : (ℝ → EuclideanSpace ℝ (Fin 2)) × (ℝ → ℝ) × (ℝ → ℝ),
        sol.1 0 = WithLp.toLp 2 ![1, 3 / 20] ∧
          IsElectricNetworkDAESolution (1 / 100) 1 1 (-1 / 10) (1 / 4) sol.1 sol.2.1 sol.2.2 := by
  refine ⟨?_, existsUnique_electricNetwork_dae (by norm_num) (by norm_num) (by norm_num)
    (-1 / 10) (1 / 4) 0 (WithLp.toLp 2 ![1, 3 / 20])⟩
  rw [mem_electricNetworkDomain_iff]; constructor <;> simp <;> norm_num
end Papers.arxiv_2101_03583
