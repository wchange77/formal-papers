module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04998.SplittingDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Symplectic Integrators: Forest–Ruth, PEFRL, and Composition Methods

Formalizes Sections 3.2 and 3.3 of Srinivasan and Castillo (`arXiv:2310.04998v1`), covering the
Forest–Ruth fourth-order splitting algorithm, the Omelyan–Mryglod–Folk position-extended
Forest–Ruth-like (PEFRL) integrator, the staggered second-order Leapfrog method, and the
McLachlan–Verwer–Vandekerckhove concatenated fourth-order composition method (`s = 5`), under
standard Lean axioms.

## Main declarations
- Forest–Ruth: `forestRuthX`, `forestRuthC`, `forestRuthD`, `forestRuthStep`,
  `forestRuthLiteralStep`, `forestRuthWeights`, `forestRuth_theta_inv_eq`,
  `forestRuth_yoshida_cubic_eq_zero`, `forestRuthStep_eq_splittingStep`, `forestRuthStep_neg_self`,
  `isSymplecticFDerivAt_forestRuthStep`, `forestRuth_algebra_order_four`,
  `forestRuth_linear_order_four`, `leapfrogKDK_hasSmoothLocalOrder_two`,
  `forestRuthStep_hasSmoothLocalOrder_four`.
- PEFRL: `pefrlXi`, `pefrlLambda`, `pefrlChi`, `pefrlParamStep`, `pefrlStep`, `pefrlLiteralStep`,
  `pefrlParamStep_neg_self`, `isSymplecticFDerivAt_pefrlParamStep`, `pefrlParam_linear_order_two`,
  `pefrlParam_linear_order_four_iff`, `pefrl_order_four_residual_lt`,
  `fullSplittingJet4_pefrlParamWeights`, `pefrlParamStep_hasSmoothLocalOrder_two`,
  `pefrlParamStep_hasSmoothLocalOrder_four_of_polys`, `exists_pefrlOrderPolys_eq_zero`,
  `pefrlStep_hasSmoothLocalOrder_two`, `pefrlStep_nonlinear_jet4_residual_lt`,
  `pefrlStep_iteratedDeriv_sub_ode_norm_le`, `pefrlLiteralStep_ne_equilibrium`,
  `not_isSymplecticFDerivAt_pefrlLiteralStep`.
- Composition: `leapfrogHalfStep`, `sympEulerA`, `sympEulerB`, `compConcatStep`,
  `compLiteralOscillatorStep`, `compConcatStep_eq_sympEuler_fold`, `comp4Alpha`, `comp4Beta`,
  `comp4Step`, `comp4Step_neg_self`, `isSymplecticFDerivAt_comp4Step`,
  `comp4Step_linear_order_four`, `fullSplittingJet4_comp4Weights`,
  `comp4Step_hasSmoothLocalOrder_four`.

## Source correspondence (`SymplecticMethods_Report.tex`)
- Section 3.2, lines 263–270 (Forest–Ruth, Eq. 32): `forestRuthX`, `forestRuthC`, `forestRuthD`,
  `forestRuthStep`, `forestRuthLiteralStep`, `forestRuthWeights`, `forestRuth_theta_inv_eq`,
  `forestRuth_yoshida_cubic_eq_zero`, `forestRuthX_pos`, `forestRuthC_one_neg`,
  `forestRuthD_one_neg`, `driftCount_forestRuthWeights`, `forestRuthStep_neg_self`,
  `isSymplecticFDerivAt_forestRuthStep`, `forestRuth_algebra_order_four`,
  `forestRuth_linear_order_four`, `forestRuthStep_hasSmoothLocalOrder_four`.
- Section 3.2, lines 272–280 (PEFRL, Eq. 33): `pefrlXi`, `pefrlLambda`, `pefrlChi`,
  `pefrlParamStep`, `pefrlStep`, `pefrlLiteralStep`, `pefrlParamWeights`,
  `driftCount_pefrlParamWeights`, `pefrlParamStep_neg_self`, `isSymplecticFDerivAt_pefrlParamStep`,
  `pefrlParam_linear_order_two`, `pefrlParam_linear_order_four_iff`,
  `pefrl_order_four_residual_lt`, `pefrlParamStep_hasSmoothLocalOrder_two`,
  `pefrlParamStep_hasSmoothLocalOrder_four_of_polys`, `exists_pefrlOrderPolys_eq_zero`,
  `pefrlStep_nonlinear_jet4_residual_lt`, `pefrlStep_iteratedDeriv_sub_ode_norm_le`.
- Section 3.3, lines 282–299 (Leapfrog & composition, Eqs. 34–36): `leapfrogHalfStep`,
  `leapfrogHalfStep_conj_eq_splittingStep_kdk`, `sympEulerA`, `sympEulerB`, `compConcatStep`,
  `compLiteralOscillatorStep`, `compConcatStep_eq_sympEuler_fold`, `comp4Alpha`, `comp4Beta`,
  `comp4Step`, `comp4Step_neg_self`, `isSymplecticFDerivAt_comp4Step`,
  `comp4Step_linear_order_four`, `comp4Step_hasSmoothLocalOrder_four`.
See `README.md` (`## Formalization Notes`) for notes on Eqs. (32)–(36) and time-reversibility.
-/

public section

namespace Papers.arxiv_2310_04998

/-! ### 1. Forest–Ruth Fourth-Order Symplectic Integrator (Section 3.2, Eq. 32) -/

section ForestRuth

/-- Auxiliary cube-root parameter `x = (2^(1/3) + 2^(-1/3) - 1) / 6` of the Forest–Ruth scheme. -/
noncomputable def forestRuthX : ℝ :=
  ((2 : ℝ) ^ (1 / 3 : ℝ) + (2 : ℝ) ^ (-(1 / 3 : ℝ)) - 1) / 6

lemma forestRuthX_def :
    forestRuthX = ((2 : ℝ) ^ (1 / 3 : ℝ) + (2 : ℝ) ^ (-(1 / 3 : ℝ)) - 1) / 6 := by rfl

/-- Four-stage velocity-update coefficients `c = ![x + 1/2, -x, -x, x + 1/2]` of Forest–Ruth. -/
noncomputable def forestRuthC : Fin 4 → ℝ :=
  ![forestRuthX + 1 / 2, -forestRuthX, -forestRuthX, forestRuthX + 1 / 2]

lemma forestRuthC_def :
    forestRuthC = ![forestRuthX + 1 / 2, -forestRuthX, -forestRuthX, forestRuthX + 1 / 2] := by rfl

@[simp, grind =] lemma forestRuthC_zero : forestRuthC 0 = forestRuthX + 1 / 2 := by rfl
@[simp, grind =] lemma forestRuthC_one : forestRuthC 1 = -forestRuthX := by rfl
@[simp, grind =] lemma forestRuthC_two : forestRuthC 2 = -forestRuthX := by rfl
@[simp, grind =] lemma forestRuthC_three : forestRuthC 3 = forestRuthX + 1 / 2 := by rfl

/-- Four-stage force-update coefficients `d = ![2x + 1, -4x - 1, 2x + 1, 0]` of Forest–Ruth. -/
noncomputable def forestRuthD : Fin 4 → ℝ :=
  ![2 * forestRuthX + 1, -4 * forestRuthX - 1, 2 * forestRuthX + 1, 0]
lemma forestRuthD_def :
    forestRuthD = ![2 * forestRuthX + 1, -4 * forestRuthX - 1, 2 * forestRuthX + 1, 0] := by rfl
@[simp, grind =] lemma forestRuthD_zero : forestRuthD 0 = 2 * forestRuthX + 1 := by rfl
@[simp, grind =] lemma forestRuthD_one : forestRuthD 1 = -4 * forestRuthX - 1 := by rfl
@[simp, grind =] lemma forestRuthD_two : forestRuthD 2 = 2 * forestRuthX + 1 := by rfl
@[simp, grind =] lemma forestRuthD_three : forestRuthD 3 = 0 := by rfl

private lemma rpow_two_third_cubed : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma rpow_two_neg_third_eq :
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / 2 := by
  have hmul : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hpos : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  apply mul_right_cancel₀ hpos; rw [hmul]; linear_combination -(1 / 2 : ℝ) * rpow_two_third_cubed

/-- Exact inverse identity `(2 - 2^(1/3)) * (2 * forestRuthX + 1) = 1` relating `forestRuthX` to
Yoshida's triple-jump parameter `θ = 1 / (2 - 2^(1/3))`. -/
theorem forestRuth_theta_inv_eq : (2 - (2 : ℝ) ^ (1 / 3 : ℝ)) * (2 * forestRuthX + 1) = 1 := by
  rw [forestRuthX_def, rpow_two_neg_third_eq]
  linear_combination -(1 / 6 : ℝ) * rpow_two_third_cubed

/-- Exact ratio `forestRuthD 1 = -2^(1/3) * forestRuthD 0` between interior and outer weights. -/
theorem forestRuthD_one_eq_neg_rpow_mul :
    forestRuthD 1 = -(2 : ℝ) ^ (1 / 3 : ℝ) * forestRuthD 0 := by
  simp only [forestRuthD_one, forestRuthD_zero, forestRuthX_def, rpow_two_neg_third_eq]
  linear_combination (1 / 6 : ℝ) * rpow_two_third_cubed

/-- Yoshida's fourth-order triple-jump cubic cancellation `2 * d_0^3 + d_1^3 = 0`. -/
theorem forestRuth_yoshida_cubic_eq_zero : 2 * (forestRuthD 0) ^ 3 + (forestRuthD 1) ^ 3 = 0 := by
  rw [forestRuthD_one_eq_neg_rpow_mul]
  linear_combination -(forestRuthD 0) ^ 3 * rpow_two_third_cubed

/-- Consistency sum `∑ i, forestRuthC i = 1` of the Forest–Ruth velocity weights. -/
theorem sum_forestRuthC : ∑ i : Fin 4, forestRuthC i = 1 := by simp [Fin.sum_univ_four]; ring
/-- Consistency sum `∑ i, forestRuthD i = 1` of the Forest–Ruth force weights. -/
theorem sum_forestRuthD : ∑ i : Fin 4, forestRuthD i = 1 := by simp [Fin.sum_univ_four]; ring

/-- Strict positivity `0 < forestRuthX` of the Forest–Ruth parameter. -/
theorem forestRuthX_pos : 0 < forestRuthX := by
  rw [forestRuthX_def]; set α : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_gt_one : 1 < α := by nlinarith [rpow_two_third_cubed, sq_nonneg α]
  rw [Real.rpow_neg (by norm_num) (1 / 3 : ℝ)]
  have hsum : 2 < α + α⁻¹ := by
    have hsq : 0 < (α - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα_gt_one)
    have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
    have hdiv : 0 < (α - 1) ^ 2 * α⁻¹ := mul_pos hsq (inv_pos.mpr hα_pos)
    nlinarith
  linarith

/-- Positive outer velocity weight `0 < forestRuthC 0`. -/
theorem forestRuthC_zero_pos : 0 < forestRuthC 0 := by
  rw [forestRuthC_zero]; linarith [forestRuthX_pos]
/-- Positive outer force weight `0 < forestRuthD 0`. -/
theorem forestRuthD_zero_pos : 0 < forestRuthD 0 := by
  rw [forestRuthD_zero]; linarith [forestRuthX_pos]
/-- Strictly negative second velocity substep `forestRuthC 1 < 0`. -/
theorem forestRuthC_one_neg : forestRuthC 1 < 0 := by
  rw [forestRuthC_one]; linarith [forestRuthX_pos]
/-- Strictly negative third velocity substep `forestRuthC 2 < 0`. -/
theorem forestRuthC_two_neg : forestRuthC 2 < 0 := by
  rw [forestRuthC_two]; linarith [forestRuthX_pos]
/-- Strictly negative interior force substep `forestRuthD 1 < 0` (backward time march). -/
theorem forestRuthD_one_neg : forestRuthD 1 < 0 := by
  rw [forestRuthD_one]; linarith [forestRuthX_pos]

/-- Four-stage Forest–Ruth one-step map on `U × V` for `u_t = vel v`, `v_t = force u`. -/
noncomputable def forestRuthStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  Fin.foldl 4 (fun w i ↦
    let uNext := w.1 + (forestRuthC i * dt) • vel w.2
    (uNext, w.2 + (forestRuthD i * dt) • force uNext)) z
lemma forestRuthStep_def {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : forestRuthStep vel force dt z =
      Fin.foldl 4 (fun w i ↦ let uNext := w.1 + (forestRuthC i * dt) • vel w.2
        (uNext, w.2 + (forestRuthD i * dt) • force uNext)) z := by rfl

/-- Literal sign-printed Forest–Ruth update `u_{i+1} = u_i - c_i * dt • v_i`,
`v_{i+1} = v_i + d_i * dt • F(u_{i+1})` on `E × E` (`vel v = -v`). -/
noncomputable def forestRuthLiteralStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (dt : ℝ) (z : E × E) : E × E := forestRuthStep (fun v ↦ -v) F dt z
lemma forestRuthLiteralStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (dt : ℝ) (z : E × E) :
    forestRuthLiteralStep F dt z = forestRuthStep (fun v ↦ -v) F dt z := by rfl
@[simp, grind =] lemma forestRuthLiteralStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (dt : ℝ) (z : E × E) :
    forestRuthLiteralStep F dt z = forestRuthStep (fun v ↦ -v) F dt z := by rfl

/-- Seven-stage palindromic splitting weight list `[c_0, d_0, c_1, d_1, c_2, d_2, c_3]` of
Forest–Ruth (`d_3 = 0` omitted). -/
noncomputable def forestRuthWeights : List (ℝ ⊕ ℝ) :=
  SeparableSplitting.sbabStages [forestRuthC 0, forestRuthC 1, forestRuthC 2, forestRuthC 3]
    [forestRuthD 0, forestRuthD 1, forestRuthD 2]
lemma forestRuthWeights_def : forestRuthWeights = SeparableSplitting.sbabStages
    [forestRuthC 0, forestRuthC 1, forestRuthC 2, forestRuthC 3]
    [forestRuthD 0, forestRuthD 1, forestRuthD 2] := by rfl
/-- Explicit 7-stage expansion of `forestRuthWeights`. -/
theorem forestRuthWeights_eq : forestRuthWeights =
    [Sum.inr (forestRuthC 0), Sum.inl (forestRuthD 0), Sum.inr (forestRuthC 1),
     Sum.inl (forestRuthD 1), Sum.inr (forestRuthC 2), Sum.inl (forestRuthD 2),
     Sum.inr (forestRuthC 3)] := by rfl

/-- Exact representation of `forestRuthStep` as `SeparableSplitting.splittingStep`. -/
theorem forestRuthStep_eq_splittingStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    forestRuthStep vel force dt z =
      SeparableSplitting.splittingStep force vel forestRuthWeights dt z := by
  rw [forestRuthStep_def, forestRuthWeights_eq]
  simp [Fin.foldl_succ, SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def]

/-- First-order consistency of `forestRuthWeights`: both weight sums equal `1`. -/
theorem isConsistentWeights_forestRuthWeights :
    SeparableSplitting.IsConsistentWeights forestRuthWeights := by
  rw [forestRuthWeights_def, SeparableSplitting.isConsistentWeights_sbabStages_iff]
  constructor <;> (simp; ring)

/-- Palindromic time-symmetry of `forestRuthWeights`. -/
theorem isTimeSymmetricWeights_forestRuthWeights :
    SeparableSplitting.IsTimeSymmetricWeights forestRuthWeights := by
  rw [forestRuthWeights_def]
  refine SeparableSplitting.isTimeSymmetricWeights_sbabStages rfl ?_ ?_ <;> simp

/-- Forest–Ruth requires exactly 3 force (`force`) evaluations per step (`d_3 = 0` omitted). -/
theorem driftCount_forestRuthWeights : SeparableSplitting.driftCount forestRuthWeights = 3 := by
  rw [forestRuthWeights_def, SeparableSplitting.driftCount_sbabStages]; rfl
/-- Forest–Ruth performs 4 velocity (`vel`) updates per step. -/
theorem kickCount_forestRuthWeights : SeparableSplitting.kickCount forestRuthWeights = 4 := by
  rw [forestRuthWeights_def, SeparableSplitting.kickCount_sbabStages]; rfl

/-- Exact time-reversibility of `forestRuthStep` (resolving the Section 3.3 line 283 remark). -/
@[simp, grind =] theorem forestRuthStep_neg_self {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    forestRuthStep vel force (-dt) (forestRuthStep vel force dt z) = z := by
  rw [forestRuthStep_eq_splittingStep, forestRuthStep_eq_splittingStep]
  exact isTimeSymmetricWeights_forestRuthWeights.splittingStep_neg_self force vel dt z
/-- Exact time-reversibility of `forestRuthLiteralStep`. -/
@[grind =] theorem forestRuthLiteralStep_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (dt : ℝ) (z : E × E) :
    forestRuthLiteralStep F (-dt) (forestRuthLiteralStep F dt z) = z :=
  forestRuthStep_neg_self (fun v ↦ -v) F dt z

/-- Fréchet symplecticity of `forestRuthStep` on any real inner-product phase space `E × E`. -/
theorem isSymplecticFDerivAt_forestRuthStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forestRuthStep vel force dt) z := by
  have hfun : forestRuthStep vel force dt =
      SeparableSplitting.splittingStep force vel forestRuthWeights dt :=
    funext (forestRuthStep_eq_splittingStep vel force dt)
  rw [hfun]
  exact SeparableSplitting.isSymplecticFDerivAt_splittingStep hforce hvel forestRuthWeights dt z

/-- Fréchet symplecticity of `forestRuthLiteralStep` whenever `F` has symmetric Fréchet
derivatives. -/
theorem isSymplecticFDerivAt_forestRuthLiteralStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E}
    (hF : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt F L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forestRuthLiteralStep F dt) z := by
  refine isSymplecticFDerivAt_forestRuthStep (fun v ↦ ⟨-ContinuousLinearMap.id ℝ E, ?_, ?_⟩) hF dt z
  · exact (hasFDerivAt_id v).neg
  · intro x y; simp [inner_neg_left, inner_neg_right]

/-- Sign-orientation witness for literal Eq. (32): at `(0, 1)` with restoring force
`F u = -u` on `ℝ`, `forestRuthStep id (fun u ↦ -u) (1/2) (0, 1)` advances positively while
`forestRuthLiteralStep (fun u ↦ -u) (1/2) (0, 1)` advances negatively (`u'' = +u`), and
`forestRuthLiteralStep id dt (0, 1)` matches `u' = -v, v' = u`. -/
theorem forestRuthLiteralStep_first_order_neg (dt : ℝ) :
    (forestRuthStep (id : ℝ → ℝ) (fun u : ℝ ↦ -u) (1 / 2) (0, 1)).1 > 0 ∧
      (forestRuthLiteralStep (fun u : ℝ ↦ -u) (1 / 2) (0, 1)).1 < 0 ∧
      forestRuthLiteralStep (id : ℝ → ℝ) dt (0, 1) =
        ((forestRuthStep (id : ℝ → ℝ) (fun u : ℝ ↦ -u) dt (0, -1)).1,
         -(forestRuthStep (id : ℝ → ℝ) (fun u : ℝ ↦ -u) dt (0, -1)).2) := by
  have hx_pos := forestRuthX_pos
  have hx_lt : forestRuthX < 1 / 4 := by
    rw [forestRuthX_def, rpow_two_neg_third_eq]; set α : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
    have hα_lt : α < 4 / 3 := by nlinarith [rpow_two_third_cubed, sq_nonneg (α - 4 / 3)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [forestRuthStep_eq_splittingStep, forestRuthWeights_eq]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
      SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def, forestRuthC_zero,
      forestRuthC_one, forestRuthC_two, forestRuthC_three, forestRuthD_zero, forestRuthD_one,
      forestRuthD_two, id_eq, smul_eq_mul]
    set x := forestRuthX
    have hx2_lt : x ^ 2 < 1 / 16 := by nlinarith [sq_nonneg x]
    have hx4 : x ^ 4 < 1 / 256 := by nlinarith [sq_nonneg x]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx_pos.le 3
    have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx_pos.le 6; have hx7 : 0 ≤ x ^ 7 := pow_nonneg hx_pos.le 7
    ring_nf; linarith
  · rw [forestRuthLiteralStep_def, forestRuthStep_eq_splittingStep, forestRuthWeights_eq]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
      SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def, forestRuthC_zero,
      forestRuthC_one, forestRuthC_two, forestRuthC_three, forestRuthD_zero, forestRuthD_one,
      forestRuthD_two, smul_eq_mul]
    set x := forestRuthX
    have hx2 : x ^ 2 < 1 / 16 := by nlinarith [sq_nonneg x]
    have hx3 : x ^ 3 < 1 / 64 := by nlinarith [sq_nonneg x]
    have hx4 : x ^ 4 < 1 / 256 := by nlinarith [sq_nonneg x]
    have hx5 : x ^ 5 < 1 / 1024 := by
      rw [show x ^ 5 = x ^ 4 * x by ring]; nlinarith [pow_nonneg hx_pos.le 4]
    have hx6 : x ^ 6 < 1 / 4096 := by
      rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]; nlinarith [pow_nonneg hx_pos.le 4, sq_nonneg x]
    have hx7 : x ^ 7 < 1 / 16384 := by
      rw [show x ^ 7 = x ^ 6 * x by ring]; nlinarith [pow_nonneg hx_pos.le 6]
    ring_nf; linarith
  · rw [forestRuthLiteralStep_def, forestRuthStep_eq_splittingStep,
      forestRuthStep_eq_splittingStep, forestRuthWeights_eq]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
      SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def, id_eq, smul_eq_mul]
    ext <;> ring

/-- Exact degree-4 word jet identity for `forestRuthWeights`: all eight words through degree 4
match `exp(dt (A + B))` identically. -/
theorem splittingJet4_forestRuthWeights :
    splittingJet4 forestRuthWeights = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩ := by
  have hc0 : forestRuthC 0 = forestRuthD 0 / 2 := by rw [forestRuthC_zero, forestRuthD_zero]; ring
  have hc1 : forestRuthC 1 = (forestRuthD 0 + forestRuthD 1) / 2 := by
    rw [forestRuthC_one, forestRuthD_zero, forestRuthD_one]; ring
  have hd1 : forestRuthD 1 = 1 - 2 * forestRuthD 0 := by
    rw [forestRuthD_one, forestRuthD_zero]; ring
  have hcub : 2 * (forestRuthD 0) ^ 3 + (1 - 2 * forestRuthD 0) ^ 3 = 0 := by
    rw [← hd1]; exact forestRuth_yoshida_cubic_eq_zero
  rw [forestRuthWeights_eq, splittingJet4_def, hc0, hc1, show forestRuthC 2 = _ from hc1,
    show forestRuthC 3 = _ from hc0, show forestRuthD 2 = forestRuthD 0 from rfl, hd1]
  simp only [List.foldl_cons, List.foldl_nil, SplittingJet4.step_inr, SplittingJet4.step_inl]
  congr 1
  · ring
  · ring
  · ring
  · ring
  · linear_combination (1 / 12 : ℝ) * hcub
  · linear_combination -(1 / 6 : ℝ) * hcub
  · linear_combination -(1 / 24 : ℝ) * hcub
  · linear_combination -(1 / 24 : ℝ) * hcub

/-- Fourth-order algebraic local accuracy of Forest–Ruth in any associative `ℝ`-algebra `ℛ`
generated by square-zero elements `A, B` (`A ^ 2 = 0`, `B ^ 2 = 0`). -/
theorem forestRuth_algebra_order_four {ℛ : Type*} [Ring ℛ] [Algebra ℝ ℛ] {A B : ℛ}
    (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) (dt : ℝ) :
    algebraSplittingProd A B forestRuthWeights dt - algebraTaylor4 A B dt =
      dt ^ 5 • algebraRem4 A B forestRuthWeights dt :=
  algebraSplittingProd_sub_taylor4 hA hB forestRuthWeights splittingJet4_forestRuthWeights dt

/-- Exact fourth-order local accuracy of `forestRuthStep` on every continuous linear split system
`u_t = L_v v`, `v_t = L_u u` on `E × E`. -/
theorem forestRuth_linear_order_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    forestRuthStep L_v L_u dt z - blockTaylor4 L_v L_u dt z =
      dt ^ 5 • splittingRem4 L_v L_u forestRuthWeights dt z := by
  rw [forestRuthStep_eq_splittingStep]
  exact splittingStep_sub_blockTaylor4_of_jet4 L_v L_u forestRuthWeights
    splittingJet4_forestRuthWeights dt z

section NonlinearOrder
open scoped ContDiff

/-- **Nonlinear Second-Order Local Accuracy of Staggered Leapfrog**: for arbitrary $C^\infty$
`vel, force : E → E`, the KDK leapfrog splitting `splittingStep force vel leapfrogKDKWeights` has
global smooth local order `2` for `fun z ↦ (vel z.2, force z.1)` on `E × E`. -/
theorem leapfrogKDK_hasSmoothLocalOrder_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vel force : E → E} (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 2
      (fun dt z ↦ SeparableSplitting.splittingStep force vel
        SeparableSplitting.leapfrogKDKWeights dt z) := by
  refine splittingStep_hasSmoothLocalOrder_of_series hvel hforce _ 2 ?_
  intro w hw1 hw2
  rw [splittingSeriesCoeff_eq_fullSplittingJet4 _ w hw1 (by omega)]
  exact fullSplittingJet4_leapfrogKDK_eval2 w hw1 hw2

private lemma forestRuthStep_eq_composeStep_yoshida {U V : Type*} [AddCommGroup U]
    [AddCommGroup V] [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ)
    (z : U × V) :
    forestRuthStep vel force dt z =
      SymmetricComposition.composeStep
        (SeparableSplitting.splittingStep force vel SeparableSplitting.leapfrogKDKWeights)
        (SymmetricComposition.yoshidaTripleWeights 1) dt z := by
  have hα : (2 - Real.rpow 2 ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)))⁻¹ = forestRuthD 0 := by
    have h13 : ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    change (2 - (2 : ℝ) ^ ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)))⁻¹ = forestRuthD 0
    rw [h13, forestRuthD_zero]; exact inv_eq_of_mul_eq_one_right forestRuth_theta_inv_eq
  have hβ : 1 - 2 * forestRuthD 0 = forestRuthD 1 := by rw [forestRuthD_zero, forestRuthD_one]; ring
  have hc0 : (1 / 2 : ℝ) * (forestRuthD 0 * dt) = forestRuthC 0 * dt := by
    rw [forestRuthC_zero, forestRuthD_zero]; ring
  have hc1 : forestRuthC 0 * dt + (1 / 2 : ℝ) * (forestRuthD 1 * dt) = forestRuthC 1 * dt := by
    rw [forestRuthC_zero, forestRuthC_one, forestRuthD_one]; ring
  have hc2 : (1 / 2 : ℝ) * (forestRuthD 1 * dt) + forestRuthC 0 * dt = forestRuthC 2 * dt := by
    rw [forestRuthC_zero, forestRuthC_two, forestRuthD_one]; ring
  have hc3 : forestRuthC 3 = forestRuthC 0 := by rw [forestRuthC_three, forestRuthC_zero]
  have hd2 : forestRuthD 2 = forestRuthD 0 := by rfl
  rw [SymmetricComposition.yoshidaTripleWeights, SymmetricComposition.composeStep_cons,
    SymmetricComposition.composeStep_cons, SymmetricComposition.composeStep_cons,
    SymmetricComposition.composeStep_nil, hα, hβ]
  simp only [SeparableSplitting.splittingStep_leapfrogKDK, forestRuthStep_eq_splittingStep,
    forestRuthWeights_eq, SeparableSplitting.splittingStep_cons,
    SeparableSplitting.splittingStep_nil, SeparableSplitting.elemStage_inl,
    SeparableSplitting.elemStage_inr, SeparableSplitting.driftStep_def,
    SeparableSplitting.kickStep_def]
  have hsmul : ∀ (a b : ℝ) (v u : U), (u + a • v) + b • v = u + (a + b) • v :=
    fun a b v u ↦ by rw [add_assoc, ← add_smul]
  rw [hc0]; simp only [hsmul, hc1, hc2, hc3, hd2]

/-- **Nonlinear Fourth-Order Local Accuracy of Forest–Ruth**: for arbitrary $C^\infty$
`vel, force : E → E`, `forestRuthStep vel force` has global smooth local order `4` for
`fun z ↦ (vel z.2, force z.1)` on `E × E`. -/
theorem forestRuthStep_hasSmoothLocalOrder_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vel force : E → E} (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 4
      (fun dt z ↦ forestRuthStep vel force dt z) := by
  have hcd : ContDiff ℝ ∞ (Function.uncurry
      (SeparableSplitting.splittingStep force vel SeparableSplitting.leapfrogKDKWeights)) :=
    contDiff_splittingStep hvel hforce _
  have hord := SymmetricComposition.HasSmoothLocalOrderFor.composeStep_of_yoshidaSuzuki
    (n := 1) le_rfl hcd (fun w ↦ SeparableSplitting.splittingStep_zero force vel _ w)
    (fun h w ↦ SeparableSplitting.isTimeSymmetricWeights_leapfrogKDKWeights.splittingStep_neg_self
      force vel h w)
    (leapfrogKDK_hasSmoothLocalOrder_two hvel hforce)
    (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights (n := 1) le_rfl)
  have hfn : SymmetricComposition.composeStep
        (SeparableSplitting.splittingStep force vel SeparableSplitting.leapfrogKDKWeights)
        (SymmetricComposition.yoshidaTripleWeights 1) =
      fun dt z ↦ forestRuthStep vel force dt z :=
    funext fun dt ↦ funext fun z ↦ (forestRuthStep_eq_composeStep_yoshida vel force dt z).symm
  simpa only [show (2 * 1 + 2 : ℕ) = 4 from rfl, hfn] using hord

end NonlinearOrder
end ForestRuth

/-! ### 3. Position-Extended Forest–Ruth-Like (PEFRL) Integrator (Section 3.2, Eq. 33) -/

section PEFRL

/-- Omelyan–Mryglod–Folk PEFRL outer drift parameter `ξ = +0.1644986515575760`. -/
noncomputable def pefrlXi : ℝ := 1644986515575760 / 10000000000000000
lemma pefrlXi_def : pefrlXi = 1644986515575760 / 10000000000000000 := by rfl

/-- Omelyan–Mryglod–Folk PEFRL interior kick parameter `λ = -0.02094333910398989`. -/
noncomputable def pefrlLambda : ℝ := -2094333910398989 / 100000000000000000
lemma pefrlLambda_def : pefrlLambda = -2094333910398989 / 100000000000000000 := by rfl

/-- Omelyan–Mryglod–Folk PEFRL intermediate drift parameter `χ = +1.235692651138917`. -/
noncomputable def pefrlChi : ℝ := 1235692651138917 / 1000000000000000
lemma pefrlChi_def : pefrlChi = 1235692651138917 / 1000000000000000 := by rfl

/-- Strictly negative PEFRL interior kick weight `pefrlLambda < 0` (backward substep). -/
theorem pefrlLambda_neg : pefrlLambda < 0 := by rw [pefrlLambda_def]; norm_num
/-- Strictly negative PEFRL central position weight `1 - 2 * (pefrlChi + pefrlXi) < 0`. -/
theorem pefrl_mid_drift_neg : 1 - 2 * (pefrlChi + pefrlXi) < 0 := by
  rw [pefrlChi_def, pefrlXi_def]; norm_num
/-- Strict positivity `0 < pefrlXi` of the outer PEFRL drift parameter. -/
theorem pefrlXi_pos : 0 < pefrlXi := by rw [pefrlXi_def]; norm_num

/-- Parametric repaired explicit PEFRL step on `U × V` with final drift
`u^{n+1} = u_4 + (ξ * dt) • vel v^{n+1}`. -/
noncomputable def pefrlParamStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (ξ lam χ : ℝ) (vel : V → U) (force : U → V) (dt : ℝ)
    (z : U × V) : U × V :=
  let u1 := z.1 + (ξ * dt) • vel z.2; let v1 := z.2 + (((1 - 2 * lam) / 2) * dt) • force u1
  let u2 := u1 + (χ * dt) • vel v1; let v2 := v1 + (lam * dt) • force u2
  let u3 := u2 + ((1 - 2 * (χ + ξ)) * dt) • vel v2; let v3 := v2 + (lam * dt) • force u3
  let u4 := u3 + (χ * dt) • vel v3; let vNext := v3 + (((1 - 2 * lam) / 2) * dt) • force u4
  (u4 + (ξ * dt) • vel vNext, vNext)

lemma pefrlParamStep_def {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (ξ lam χ : ℝ) (vel : V → U) (force : U → V) (dt : ℝ)
    (z : U × V) : pefrlParamStep ξ lam χ vel force dt z =
      let u1 := z.1 + (ξ * dt) • vel z.2; let v1 := z.2 + (((1 - 2 * lam) / 2) * dt) • force u1
      let u2 := u1 + (χ * dt) • vel v1; let v2 := v1 + (lam * dt) • force u2
      let u3 := u2 + ((1 - 2 * (χ + ξ)) * dt) • vel v2; let v3 := v2 + (lam * dt) • force u3
      let u4 := u3 + (χ * dt) • vel v3
      let vNext := v3 + (((1 - 2 * lam) / 2) * dt) • force u4
      (u4 + (ξ * dt) • vel vNext, vNext) := by rfl

/-- Repaired explicit PEFRL one-step integrator specialized to
`(pefrlXi, pefrlLambda, pefrlChi)`. -/
noncomputable def pefrlStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  pefrlParamStep pefrlXi pefrlLambda pefrlChi vel force dt z
lemma pefrlStep_def {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlStep vel force dt z = pefrlParamStep pefrlXi pefrlLambda pefrlChi vel force dt z := by rfl
@[simp, grind =] lemma pefrlStep_apply {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlStep vel force dt z = pefrlParamStep pefrlXi pefrlLambda pefrlChi vel force dt z := by rfl

/-- Nine-stage palindromic splitting weight list of the parametric PEFRL scheme. -/
noncomputable def pefrlParamWeights (ξ lam χ : ℝ) : List (ℝ ⊕ ℝ) :=
  SeparableSplitting.sbabStages [ξ, χ, 1 - 2 * (χ + ξ), χ, ξ]
    [(1 - 2 * lam) / 2, lam, lam, (1 - 2 * lam) / 2]
lemma pefrlParamWeights_def (ξ lam χ : ℝ) : pefrlParamWeights ξ lam χ =
    SeparableSplitting.sbabStages [ξ, χ, 1 - 2 * (χ + ξ), χ, ξ]
      [(1 - 2 * lam) / 2, lam, lam, (1 - 2 * lam) / 2] := by rfl
/-- Explicit 9-stage expansion of `pefrlParamWeights`. -/
theorem pefrlParamWeights_eq (ξ lam χ : ℝ) : pefrlParamWeights ξ lam χ =
    [Sum.inr ξ, Sum.inl ((1 - 2 * lam) / 2), Sum.inr χ, Sum.inl lam,
     Sum.inr (1 - 2 * (χ + ξ)), Sum.inl lam, Sum.inr χ,
     Sum.inl ((1 - 2 * lam) / 2), Sum.inr ξ] := by rfl

/-- Exact bridge between `pefrlParamStep` and `SeparableSplitting.splittingStep`. -/
theorem pefrlParamStep_eq_splittingStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (ξ lam χ : ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlParamStep ξ lam χ vel force dt z =
      SeparableSplitting.splittingStep force vel (pefrlParamWeights ξ lam χ) dt z := by
  rw [pefrlParamStep_def, pefrlParamWeights_eq]
  simp [SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def]

/-- Exact weight consistency of `pefrlParamWeights` for all `ξ lam χ : ℝ`. -/
theorem isConsistentWeights_pefrlParamWeights (ξ lam χ : ℝ) :
    SeparableSplitting.IsConsistentWeights (pefrlParamWeights ξ lam χ) := by
  rw [pefrlParamWeights_def, SeparableSplitting.isConsistentWeights_sbabStages_iff]
  constructor <;> (simp; ring)

/-- Palindromic symmetry of `pefrlParamWeights` for all `ξ lam χ : ℝ`. -/
theorem isTimeSymmetricWeights_pefrlParamWeights (ξ lam χ : ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (pefrlParamWeights ξ lam χ) := by
  rw [pefrlParamWeights_def]; exact SeparableSplitting.isTimeSymmetricWeights_sbabStages rfl rfl rfl

/-- PEFRL performs exactly 4 force (`force`) evaluations per step. -/
theorem driftCount_pefrlParamWeights (ξ lam χ : ℝ) :
    SeparableSplitting.driftCount (pefrlParamWeights ξ lam χ) = 4 := by
  rw [pefrlParamWeights_def, SeparableSplitting.driftCount_sbabStages]; rfl
/-- PEFRL performs 5 velocity (`vel`) updates per step. -/
theorem kickCount_pefrlParamWeights (ξ lam χ : ℝ) :
    SeparableSplitting.kickCount (pefrlParamWeights ξ lam χ) = 5 := by
  rw [pefrlParamWeights_def, SeparableSplitting.kickCount_sbabStages]; rfl

/-- Exact time-reversibility of `pefrlParamStep` for all `ξ lam χ : ℝ`. -/
@[simp, grind =] theorem pefrlParamStep_neg_self {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (ξ lam χ : ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlParamStep ξ lam χ vel force (-dt) (pefrlParamStep ξ lam χ vel force dt z) = z := by
  rw [pefrlParamStep_eq_splittingStep, pefrlParamStep_eq_splittingStep]
  exact (isTimeSymmetricWeights_pefrlParamWeights ξ lam χ).splittingStep_neg_self force vel dt z
/-- Exact time-reversibility of `pefrlStep`. -/
@[grind =] theorem pefrlStep_neg_self {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlStep vel force (-dt) (pefrlStep vel force dt z) = z :=
  pefrlParamStep_neg_self pefrlXi pefrlLambda pefrlChi vel force dt z

/-- Fréchet symplecticity of `pefrlParamStep` on `E × E` for all `ξ lam χ : ℝ`. -/
theorem isSymplecticFDerivAt_pefrlParamStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ lam χ : ℝ) {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (pefrlParamStep ξ lam χ vel force dt) z := by
  have hfun : pefrlParamStep ξ lam χ vel force dt =
      SeparableSplitting.splittingStep force vel (pefrlParamWeights ξ lam χ) dt :=
    funext (pefrlParamStep_eq_splittingStep ξ lam χ vel force dt)
  rw [hfun]
  exact SeparableSplitting.isSymplecticFDerivAt_splittingStep hforce hvel
    (pefrlParamWeights ξ lam χ) dt z

/-- Fréchet symplecticity of `pefrlStep` on `E × E`. -/
theorem isSymplecticFDerivAt_pefrlStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) : SeparableSplitting.IsSymplecticFDerivAt (pefrlStep vel force dt) z :=
  isSymplecticFDerivAt_pefrlParamStep pefrlXi pefrlLambda pefrlChi hvel hforce dt z

/-- First cubic fourth-order condition polynomial `ξ(1 - ξ) + 2λχ(1 - χ - 2ξ) - 1/6` of PEFRL
(governing the `A B A` word). -/
noncomputable def pefrlOrderPoly1 (ξ lam χ : ℝ) : ℝ :=
  ξ * (1 - ξ) + 2 * lam * χ * (1 - χ - 2 * ξ) - 1 / 6
lemma pefrlOrderPoly1_def (ξ lam χ : ℝ) :
    pefrlOrderPoly1 ξ lam χ = ξ * (1 - ξ) + 2 * lam * χ * (1 - χ - 2 * ξ) - 1 / 6 := by rfl
@[simp, grind =] lemma pefrlOrderPoly1_apply (ξ lam χ : ℝ) :
    pefrlOrderPoly1 ξ lam χ = ξ * (1 - ξ) + 2 * lam * χ * (1 - χ - 2 * ξ) - 1 / 6 := by rfl

/-- Second cubic fourth-order condition polynomial `1/12 - ξ/2 - 2λ^2χ` of PEFRL
(governing the `B A B` word). -/
noncomputable def pefrlOrderPoly2 (ξ lam χ : ℝ) : ℝ := 1 / 12 - ξ / 2 - 2 * lam ^ 2 * χ
lemma pefrlOrderPoly2_def (ξ lam χ : ℝ) :
    pefrlOrderPoly2 ξ lam χ = 1 / 12 - ξ / 2 - 2 * lam ^ 2 * χ := by rfl
@[simp, grind =] lemma pefrlOrderPoly2_apply (ξ lam χ : ℝ) :
    pefrlOrderPoly2 ξ lam χ = 1 / 12 - ξ / 2 - 2 * lam ^ 2 * χ := by rfl

/-- Closed-form degree-4 word jet of `pefrlParamWeights ξ lam χ`: orders 1 and 2 match `exp`
identically, and order-4 residuals are half the sum of the two order-3 residuals. -/
theorem splittingJet4_pefrlParamWeights (ξ lam χ : ℝ) : splittingJet4 (pefrlParamWeights ξ lam χ) =
    ⟨1, 1, 1 / 2, 1 / 2, 1 / 6 + pefrlOrderPoly1 ξ lam χ, 1 / 6 + pefrlOrderPoly2 ξ lam χ,
     1 / 24 + (pefrlOrderPoly1 ξ lam χ + pefrlOrderPoly2 ξ lam χ) / 2,
     1 / 24 + (pefrlOrderPoly1 ξ lam χ + pefrlOrderPoly2 ξ lam χ) / 2⟩ := by
  rw [pefrlParamWeights_eq, splittingJet4_def, pefrlOrderPoly1_def, pefrlOrderPoly2_def]
  simp only [List.foldl_cons, List.foldl_nil, SplittingJet4.step_inr, SplittingJet4.step_inl]
  congr 1 <;> ring

/-- Exact second-order local Taylor agreement of `pefrlParamStep` for all `ξ lam χ : ℝ`. -/
theorem pefrlParam_linear_order_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ lam χ : ℝ) (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : ∃ rem2 : E × E,
      pefrlParamStep ξ lam χ L_v L_u dt z - blockTaylor2 L_v L_u dt z = dt ^ 3 • rem2 := by
  let j := splittingJet4 (pefrlParamWeights ξ lam χ)
  let r4 := splittingRem4 L_v L_u (pefrlParamWeights ξ lam χ) dt z
  refine ⟨(j.wABA • L_v (L_u (L_v z.2)) + (dt * j.wABAB) • L_v (L_u (L_v (L_u z.1))) +
             dt ^ 2 • r4.1,
           j.wBAB • L_u (L_v (L_u z.1)) + (dt * j.wBABA) • L_u (L_v (L_u (L_v z.2))) +
             dt ^ 2 • r4.2), ?_⟩
  have hj := splittingJet4_pefrlParamWeights ξ lam χ
  have hwA : j.wA = 1 := congr_arg SplittingJet4.wA hj
  have hwB : j.wB = 1 := congr_arg SplittingJet4.wB hj
  have hwAB : j.wAB = 1 / 2 := congr_arg SplittingJet4.wAB hj
  have hwBA : j.wBA = 1 / 2 := congr_arg SplittingJet4.wBA hj
  rw [pefrlParamStep_eq_splittingStep, splittingStep_eq_jet4, blockTaylor2_eq]
  change (z.1 + (dt * j.wA) • L_v z.2 + (dt ^ 2 * j.wAB) • L_v (L_u z.1) +
            (dt ^ 3 * j.wABA) • L_v (L_u (L_v z.2)) +
            (dt ^ 4 * j.wABAB) • L_v (L_u (L_v (L_u z.1))),
          z.2 + (dt * j.wB) • L_u z.1 + (dt ^ 2 * j.wBA) • L_u (L_v z.2) +
            (dt ^ 3 * j.wBAB) • L_u (L_v (L_u z.1)) +
            (dt ^ 4 * j.wBABA) • L_u (L_v (L_u (L_v z.2)))) + dt ^ 5 • r4 -
         (z.1 + dt • L_v z.2 + (dt ^ 2 / 2) • L_v (L_u z.1),
          z.2 + dt • L_u z.1 + (dt ^ 2 / 2) • L_u (L_v z.2)) = _
  rw [hwA, hwB, hwAB, hwBA]
  have e4a : dt ^ 4 * j.wABAB = dt ^ 3 * (dt * j.wABAB) := by ring
  have e4b : dt ^ 4 * j.wBABA = dt ^ 3 * (dt * j.wBABA) := by ring
  have e5 : dt ^ 5 = dt ^ 3 * dt ^ 2 := by ring
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, mul_one, ← div_eq_mul_one_div,
      smul_add, smul_smul, e4a, e5]; abel
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, mul_one, ← div_eq_mul_one_div,
      smul_add, smul_smul, e4b, e5]; abel

/-- Exact characterization of the fourth-order splitting jet condition for `pefrlParamWeights`. -/
theorem pefrlParam_jet4_iff (ξ lam χ : ℝ) :
    splittingJet4 (pefrlParamWeights ξ lam χ) =
        ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩ ↔
      pefrlOrderPoly1 ξ lam χ = 0 ∧ pefrlOrderPoly2 ξ lam χ = 0 := by
  rw [splittingJet4_pefrlParamWeights]
  constructor
  · intro h; have h1 := congr_arg SplittingJet4.wABA h; have h2 := congr_arg SplittingJet4.wBAB h
    dsimp only at h1 h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; congr 1 <;> norm_num

/-- Whenever `(ξ, lam, χ)` satisfies `pefrlOrderPoly1 ξ lam χ = 0` and
`pefrlOrderPoly2 ξ lam χ = 0`, `pefrlParamStep` achieves fourth-order local accuracy on linear
systems. -/
theorem pefrlParam_linear_order_four_of_polys {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ lam χ : ℝ} (hp1 : pefrlOrderPoly1 ξ lam χ = 0) (hp2 : pefrlOrderPoly2 ξ lam χ = 0)
    (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    pefrlParamStep ξ lam χ L_v L_u dt z - blockTaylor4 L_v L_u dt z =
      dt ^ 5 • splittingRem4 L_v L_u (pefrlParamWeights ξ lam χ) dt z := by
  rw [pefrlParamStep_eq_splittingStep]
  exact splittingStep_sub_blockTaylor4_of_jet4 L_v L_u (pefrlParamWeights ξ lam χ)
    ((pefrlParam_jet4_iff ξ lam χ).mpr ⟨hp1, hp2⟩) dt z

/-- Equivalence between universal fourth-order Taylor agreement of `pefrlParamStep ξ lam χ` and
`pefrlOrderPoly1 ξ lam χ = 0 ∧ pefrlOrderPoly2 ξ lam χ = 0`. -/
theorem pefrlParam_linear_order_four_iff (ξ lam χ : ℝ) :
    (∀ (L_v L_u : ℝ →L[ℝ] ℝ) (dt : ℝ) (z : ℝ × ℝ),
      pefrlParamStep ξ lam χ L_v L_u dt z - blockTaylor4 L_v L_u dt z =
        dt ^ 5 • splittingRem4 L_v L_u (pefrlParamWeights ξ lam χ) dt z) ↔
      pefrlOrderPoly1 ξ lam χ = 0 ∧ pefrlOrderPoly2 ξ lam χ = 0 := by
  constructor
  · intro hall
    have hu := congr_arg Prod.fst
      (hall (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 (0, 1))
    have hv := congr_arg Prod.snd
      (hall (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 (1, 0))
    rw [pefrlParamStep_eq_splittingStep, splittingStep_eq_jet4,
      splittingJet4_pefrlParamWeights, blockTaylor4_eq] at hu hv
    simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, ContinuousLinearMap.id_apply,
      one_pow, one_mul, one_smul, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at hu hv
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp1, hp2⟩ L_v L_u dt z; exact pefrlParam_linear_order_four_of_polys hp1 hp2 L_v L_u dt z

/-- Double-precision fourth-order accuracy verification for `(pefrlXi, pefrlLambda, pefrlChi)`
(line 280): both residuals are `< 10 ^ (-16)`. -/
theorem pefrl_order_four_residual_lt :
    |pefrlOrderPoly1 pefrlXi pefrlLambda pefrlChi| < (1 : ℝ) / 10 ^ 16 ∧
      |pefrlOrderPoly2 pefrlXi pefrlLambda pefrlChi| < (1 : ℝ) / 10 ^ 16 := by
  rw [pefrlOrderPoly1_def, pefrlOrderPoly2_def, pefrlXi_def, pefrlLambda_def, pefrlChi_def]
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

section NonlinearPEFRL
open scoped ContDiff Topology

/-- Full 30-word degree-`≤ 4` Lie-series jet of `pefrlParamWeights ξ lam χ` expressed
explicitly in terms of `p1 = pefrlOrderPoly1 ξ lam χ` and `p2 = pefrlOrderPoly2 ξ lam χ`. -/
theorem fullSplittingJet4_pefrlParamWeights (ξ lam χ : ℝ) :
    fullSplittingJet4 (pefrlParamWeights ξ lam χ) =
      let p1 := pefrlOrderPoly1 ξ lam χ; let p2 := pefrlOrderPoly2 ξ lam χ
      { cA := 1, cB := 1, cAA := 1 / 2, cAB := 1 / 2, cBA := 1 / 2, cBB := 1 / 2
        cAAA := 1 / 6, cAAB := 1 / 6 - p1 / 2, cABA := 1 / 6 + p1, cABB := 1 / 6 - p2 / 2
        cBAA := 1 / 6 - p1 / 2, cBAB := 1 / 6 + p2, cBBA := 1 / 6 - p2 / 2, cBBB := 1 / 6
        cAAAA := 1 / 24, cAAAB := 1 / 24 - p1 / 4, cAABA := 1 / 24 + p1 / 4
        cAABB := 1 / 24 - (p1 + p2) / 4, cABAA := 1 / 24 + p1 / 4
        cABAB := 1 / 24 + (p1 + p2) / 2, cABBA := 1 / 24 - p2 / 2, cABBB := 1 / 24 - p2 / 4
        cBAAA := 1 / 24 - p1 / 4, cBAAB := 1 / 24 - p1 / 2, cBABA := 1 / 24 + (p1 + p2) / 2
        cBABB := 1 / 24 + p2 / 4, cBBAA := 1 / 24 - (p1 + p2) / 4, cBBAB := 1 / 24 + p2 / 4
        cBBBA := 1 / 24 - p2 / 4, cBBBB := 1 / 24 } := by
  have h2 : algebraMap ℚ ℝ (1 / 2) = 1 / 2 := by norm_num
  have h6 : algebraMap ℚ ℝ (1 / 6) = 1 / 6 := by norm_num
  have h24 : algebraMap ℚ ℝ (1 / 24) = 1 / 24 := by norm_num
  rw [pefrlParamWeights_eq, pefrlOrderPoly1_def, pefrlOrderPoly2_def]
  simp only [fullSplittingJet4_inl, fullSplittingJet4_inr, fullSplittingJet4_nil,
    FullSplittingJet4.consB_def, FullSplittingJet4.consA_def, FullSplittingJet4.zero_def,
    h2, h6, h24]
  congr 1 <;> ring

/-- **Unconditional Nonlinear Second-Order Accuracy of PEFRL**: for all real parameters
`ξ, lam, χ` and all $C^\infty$ `vel, force : E → E`, `pefrlParamStep ξ lam χ vel force` has
global smooth local order `2` for `fun z ↦ (vel z.2, force z.1)` on `E × E`. -/
theorem pefrlParamStep_hasSmoothLocalOrder_two (ξ lam χ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 2
      (fun dt z ↦ pefrlParamStep ξ lam χ vel force dt z) := by
  have hfn : (fun dt z ↦ pefrlParamStep ξ lam χ vel force dt z) =
      fun dt z ↦ SeparableSplitting.splittingStep force vel (pefrlParamWeights ξ lam χ) dt z :=
    funext fun dt ↦ funext fun z ↦ pefrlParamStep_eq_splittingStep ξ lam χ vel force dt z
  rw [hfn]; refine splittingStep_hasSmoothLocalOrder_of_series hvel hforce _ 2 ?_
  intro w hw1 hw2
  rw [splittingSeriesCoeff_eq_fullSplittingJet4 _ w hw1 (by omega),
    fullSplittingJet4_pefrlParamWeights]
  exact FullSplittingJet4.eval_eq_of_deg2 rfl rfl rfl rfl rfl rfl w hw1 hw2

/-- **Nonlinear Fourth-Order Accuracy of Parametric PEFRL**: whenever `(ξ, lam, χ)` satisfies
`pefrlOrderPoly1 ξ lam χ = 0` and `pefrlOrderPoly2 ξ lam χ = 0`, `pefrlParamStep ξ lam χ`
achieves global smooth local order `4` on every $C^\infty$ separable Hamiltonian system
`u_t = vel v`, `v_t = force u`. -/
theorem pefrlParamStep_hasSmoothLocalOrder_four_of_polys {ξ lam χ : ℝ}
    (hp1 : pefrlOrderPoly1 ξ lam χ = 0) (hp2 : pefrlOrderPoly2 ξ lam χ = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {vel force : E → E}
    (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 4
      (fun dt z ↦ pefrlParamStep ξ lam χ vel force dt z) := by
  have hfn : (fun dt z ↦ pefrlParamStep ξ lam χ vel force dt z) =
      fun dt z ↦ SeparableSplitting.splittingStep force vel (pefrlParamWeights ξ lam χ) dt z :=
    funext fun dt ↦ funext fun z ↦ pefrlParamStep_eq_splittingStep ξ lam χ vel force dt z
  rw [hfn]; refine splittingStep_hasSmoothLocalOrder_four_of_fullJet4 hvel hforce _ ?_
  rw [fullSplittingJet4_pefrlParamWeights, hp1, hp2, fullSplittingJet4Target_real_eq]
  simp

/-- **Exact Root Existence (Non-Vacuity Witness) for PEFRL**: fixing `χ = pefrlChi`, the 4th-order
PEFRL polynomial system `pefrlOrderPoly1 ξ lam χ = 0 ∧ pefrlOrderPoly2 ξ lam χ = 0` admits an
exact solution `(ξ, lam, χ)` with `0 < ξ`, `lam < 0`, and `0 < χ`. -/
theorem exists_pefrlOrderPolys_eq_zero :
    ∃ ξ lam χ : ℝ, pefrlOrderPoly1 ξ lam χ = 0 ∧ pefrlOrderPoly2 ξ lam χ = 0 ∧
      0 < ξ ∧ lam < 0 ∧ 0 < χ := by
  let ξFn : ℝ → ℝ := fun lam ↦ 1 / 6 - 4 * lam ^ 2 * pefrlChi
  let g : ℝ → ℝ := fun lam ↦ pefrlOrderPoly1 (ξFn lam) lam pefrlChi
  have hab : (-21 / 1000 : ℝ) ≤ -208 / 10000 := by norm_num
  have hcont : ContinuousOn g (Set.Icc (-21 / 1000 : ℝ) (-208 / 10000)) :=
    (show Continuous g by dsimp [g, ξFn, pefrlOrderPoly1]; fun_prop).continuousOn
  have ha : (0 : ℝ) ≤ g (-21 / 1000) := by dsimp [g, ξFn]; rw [pefrlChi_def]; norm_num
  have hb : g (-208 / 10000) ≤ 0 := by dsimp [g, ξFn]; rw [pefrlChi_def]; norm_num
  obtain ⟨lam, hmem, hlam⟩ := intermediate_value_Icc' hab hcont ⟨hb, ha⟩
  have hχ : 0 < pefrlChi := by rw [pefrlChi_def]; norm_num
  have hlam2 : lam ^ 2 ≤ (21 / 1000 : ℝ) ^ 2 := by nlinarith [hmem.1, hmem.2]
  have hχub : pefrlChi ≤ 2 := by rw [pefrlChi_def]; norm_num
  refine ⟨ξFn lam, lam, pefrlChi, hlam, ?_, ?_, lt_of_le_of_lt hmem.2 (by norm_num), hχ⟩
  · dsimp [ξFn, pefrlOrderPoly2]; ring
  · dsimp [ξFn]; nlinarith

/-- **Nonlinear Second-Order Local Accuracy of `pefrlStep`**. -/
theorem pefrlStep_hasSmoothLocalOrder_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vel force : E → E} (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 2
      (fun dt z ↦ pefrlStep vel force dt z) :=
  pefrlParamStep_hasSmoothLocalOrder_two pefrlXi pefrlLambda pefrlChi hvel hforce

/-- All 30 nonlinear Lie-series coefficients of `pefrlStep` through degree 4 agree with the
exact exponential weights `1 / |w|!` within `< 10 ^ (-16)`. -/
theorem pefrlStep_nonlinear_jet4_residual_lt (w : List SplittingLetter)
    (hw1 : 1 ≤ w.length) (hw4 : w.length ≤ 4) :
    |splittingSeriesCoeff (pefrlParamWeights pefrlXi pefrlLambda pefrlChi) w -
        1 / (w.length.factorial : ℝ)| < (1 : ℝ) / 10 ^ 16 := by
  rw [splittingSeriesCoeff_eq_fullSplittingJet4 _ w hw1 hw4, fullSplittingJet4_pefrlParamWeights]
  obtain ⟨hp1, hp2⟩ := pefrl_order_four_residual_lt
  rcases abs_lt.mp hp1 with ⟨hp1L, hp1R⟩; rcases abs_lt.mp hp2 with ⟨hp2L, hp2R⟩
  refine FullSplittingJet4.eval_sub_inv_fact_lt ?_ w hw1 hw4
  repeat' apply And.intro
  all_goals dsimp only; rw [abs_lt]; constructor <;> linarith

/-- **Nonlinear Degree-3/4 Local Error Residual Bound for `pefrlStep`**: along every global
$C^\infty$ trajectory `y` solving `y' = (vel y.2, force y.1)` near `0`, the `k`-th local truncation
derivative (`1 ≤ k ≤ 4`) is bounded by `(k! / 10^16)` times the Lie-word norm sum. -/
theorem pefrlStep_iteratedDeriv_sub_ode_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) {y : ℝ → E × E} (hy_cd : ContDiff ℝ ∞ y)
    (hy_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = (vel (y t).2, force (y t).1))
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ‖iteratedDeriv k (fun t ↦ pefrlStep vel force t (y 0) - y t) 0‖ ≤
      ((k.factorial : ℝ) / 10 ^ 16) *
        ∑ w ∈ (wordsOfLen k).toFinset, ‖evalSplittingWord vel force w id (y 0)‖ := by
  let z := y 0; let st := pefrlParamWeights pefrlXi pefrlLambda pefrlChi
  have hfn : (fun t ↦ pefrlStep vel force t z) =
      fun t ↦ SeparableSplitting.splittingStep force vel st t z :=
    funext fun t ↦ pefrlParamStep_eq_splittingStep pefrlXi pefrlLambda pefrlChi vel force t z
  have hpef : ContDiff ℝ ∞ (fun t ↦ pefrlStep vel force t z) := by
    rw [hfn]; exact (contDiff_splittingStep hvel hforce _).comp (contDiff_id.prodMk contDiff_const)
  have hsub : iteratedDeriv k (fun t ↦ pefrlStep vel force t z - y t) 0 =
      iteratedDeriv k (fun t ↦ pefrlStep vel force t z) 0 - iteratedDeriv k y 0 :=
    iteratedDeriv_sub (hpef.contDiffAt.of_le (by simp)) (hy_cd.contDiffAt.of_le (by simp))
  have h1 := iteratedDeriv_splittingStep hvel hforce
    (contDiff_id : ContDiff ℝ ∞ (id : E × E → E × E)) st k z
  have h2 := iteratedDeriv_ode_splitting hvel hforce
    (contDiff_id : ContDiff ℝ ∞ (id : E × E → E × E))
    ⟨Set.univ, Filter.univ_mem, hy_cd.contDiffOn⟩ hy_ode k
  simp only [id_eq] at h1 h2
  rw [hsub, hfn, h1, h2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w hw ↦ ?_
  have hwlen : w.length = k := mem_wordsOfLen_iff.mp (List.mem_toFinset.mp hw)
  have hdiff : ((k.factorial : ℝ) * splittingSeriesCoeff st w) •
        evalSplittingWord vel force w id z - evalSplittingWord vel force w id z =
      ((k.factorial : ℝ) *
        (splittingSeriesCoeff st w - 1 / (w.length.factorial : ℝ))) •
        evalSplittingWord vel force w id z := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcoe : (k.factorial : ℝ) *
        (splittingSeriesCoeff st w - 1 / (w.length.factorial : ℝ)) =
        (k.factorial : ℝ) * splittingSeriesCoeff st w - 1 := by
      rw [hwlen]; field_simp
    rw [hcoe, sub_smul, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k.factorial)]
  have hres : (k.factorial : ℝ) *
      |splittingSeriesCoeff st w - 1 / (w.length.factorial : ℝ)| ≤
      (k.factorial : ℝ) / 10 ^ 16 :=
    calc (k.factorial : ℝ) * |splittingSeriesCoeff st w - 1 / (w.length.factorial : ℝ)|
      _ ≤ (k.factorial : ℝ) * ((1 : ℝ) / 10 ^ 16) := mul_le_mul_of_nonneg_left
            (le_of_lt (pefrlStep_nonlinear_jet4_residual_lt w (by omega) (by omega)))
            (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) / 10 ^ 16 := by ring
  exact mul_le_mul_of_nonneg_right hres (norm_nonneg _)

end NonlinearPEFRL

/-- Literal printed Eq. (33) PEFRL step solving `u^{n+1} = u_4 + dt * pefrlXi • u^{n+1}` as
`(1 - dt * pefrlXi)⁻¹ • u_4` instead of `u_4 + dt * pefrlXi • vel v^{n+1}`. -/
noncomputable def pefrlLiteralStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  let u1 := z.1 + (pefrlXi * dt) • vel z.2
  let v1 := z.2 + (((1 - 2 * pefrlLambda) / 2) * dt) • force u1
  let u2 := u1 + (pefrlChi * dt) • vel v1; let v2 := v1 + (pefrlLambda * dt) • force u2
  let u3 := u2 + ((1 - 2 * (pefrlChi + pefrlXi)) * dt) • vel v2
  let v3 := v2 + (pefrlLambda * dt) • force u3; let u4 := u3 + (pefrlChi * dt) • vel v3
  let vNext := v3 + (((1 - 2 * pefrlLambda) / 2) * dt) • force u4
  ((1 - dt * pefrlXi)⁻¹ • u4, vNext)

lemma pefrlLiteralStep_def {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    pefrlLiteralStep vel force dt z =
      let u1 := z.1 + (pefrlXi * dt) • vel z.2
      let v1 := z.2 + (((1 - 2 * pefrlLambda) / 2) * dt) • force u1
      let u2 := u1 + (pefrlChi * dt) • vel v1; let v2 := v1 + (pefrlLambda * dt) • force u2
      let u3 := u2 + ((1 - 2 * (pefrlChi + pefrlXi)) * dt) • vel v2
      let v3 := v2 + (pefrlLambda * dt) • force u3; let u4 := u3 + (pefrlChi * dt) • vel v3
      let vNext := v3 + (((1 - 2 * pefrlLambda) / 2) * dt) • force u4
      ((1 - dt * pefrlXi)⁻¹ • u4, vNext) := by rfl

/-- On zero force (`force = 0`, `vel 0 = 0`), `pefrlLiteralStep` rescales `(u₀, 0)` to
`((1 - dt * pefrlXi)⁻¹ • u₀, 0)`. -/
@[simp, grind =] lemma pefrlLiteralStep_zero_force {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] {vel : V → U} (hvel0 : vel 0 = 0) (dt : ℝ) (u₀ : U) :
    pefrlLiteralStep vel (0 : U → V) dt (u₀, 0) = ((1 - dt * pefrlXi)⁻¹ • u₀, 0) := by
  rw [pefrlLiteralStep_def]; simp [hvel0]

/-- Non-equilibrium witness for literal Eq. (33): for every `dt ≠ 0` with `1 - dt * pefrlXi ≠ 0` and
every nonzero `u₀ ≠ 0`, `pefrlLiteralStep id 0 dt` fails to preserve the equilibrium `(u₀, 0)`. -/
theorem pefrlLiteralStep_ne_equilibrium {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {u₀ : E} (hu₀ : u₀ ≠ 0) {dt : ℝ} (hdt : dt ≠ 0)
    (_hden : 1 - dt * pefrlXi ≠ 0) :
    pefrlLiteralStep (id : E → E) (0 : E → E) dt (u₀, 0) ≠ (u₀, 0) := by
  rw [pefrlLiteralStep_zero_force rfl]; intro hEq
  have hfst : (1 - dt * pefrlXi)⁻¹ • u₀ = (1 : ℝ) • u₀ := by
    simpa using congr_arg Prod.fst hEq
  have h1 : 1 - dt * pefrlXi = 1 := inv_eq_one.mp (smul_left_injective ℝ hu₀ hfst)
  rcases mul_eq_zero.mp (by linarith : dt * pefrlXi = 0) with rfl | hxi
  · exact hdt rfl
  · exact pefrlXi_pos.ne' hxi

/-- Non-symplecticity witness for literal Eq. (33): on any nontrivial real inner-product space
`E`, for
every `dt ≠ 0` with `1 - dt * pefrlXi ≠ 0`, `pefrlLiteralStep id 0 dt` is NOT Fréchet symplectic at
`(0, 0)`. -/
theorem not_isSymplecticFDerivAt_pefrlLiteralStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {dt : ℝ} (hdt : dt ≠ 0)
    (_hden : 1 - dt * pefrlXi ≠ 0) :
    ¬ SeparableSplitting.IsSymplecticFDerivAt
        (pefrlLiteralStep (id : E → E) (0 : E → E) dt) (0, 0) := by
  set s : ℝ := (1 - dt * pefrlXi)⁻¹
  set cSum : ℝ := pefrlXi * dt + pefrlChi * dt + (1 - 2 * (pefrlChi + pefrlXi)) * dt + pefrlChi * dt
  have hform : pefrlLiteralStep (id : E → E) (0 : E → E) dt =
      fun z : E × E ↦ (s • (z.1 + cSum • z.2), z.2) := by
    funext z; rw [pefrlLiteralStep_def]
    ext
    · simp only [Pi.zero_apply, smul_zero, add_zero, id_eq, cSum]; congr 1; module
    · simp
  rw [hform]; rintro ⟨L, hL, hsym⟩
  let L₀ : (E × E) →L[ℝ] (E × E) :=
    (s • (ContinuousLinearMap.fst ℝ E E + cSum • ContinuousLinearMap.snd ℝ E E)).prod
      (ContinuousLinearMap.snd ℝ E E)
  have hL₀ : HasFDerivAt (fun z : E × E ↦ (s • (z.1 + cSum • z.2), z.2)) L₀ (0, 0) :=
    ((hasFDerivAt_fst.add (hasFDerivAt_snd.const_smul cSum)).const_smul s).prodMk hasFDerivAt_snd
  rw [hL.unique hL₀] at hsym
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hpos : 0 < Inner.inner ℝ e e := real_inner_self_pos.mpr he
  have heval := hsym (e, 0) (0, e)
  simp only [SeparableSplitting.pairingSymplecticForm_apply, L₀, ContinuousLinearMap.prod_apply,
    smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_zero, add_zero, zero_add, inner_zero_right, sub_zero, real_inner_smul_left] at heval
  have hs1 : s = 1 := mul_right_cancel₀ hpos.ne' (by linarith)
  have h1 : 1 - dt * pefrlXi = 1 := inv_eq_one.mp hs1
  rcases mul_eq_zero.mp (by linarith : dt * pefrlXi = 0) with rfl | hxi
  · exact hdt rfl
  · exact pefrlXi_pos.ne' hxi
end PEFRL

/-! ### 4. Staggered Leapfrog and Fourth-Order Composition Method (Section 3.3, Eqs. 34–36) -/

section CompositionMethods

/-- Staggered Leapfrog half-step update (Eq. 34): `u^{n+1/2} = u^{n-1/2} + dt • vel v^n`,
`v^{n+1} = v^n + dt • force u^{n+1/2}` on `U × V`. -/
def leapfrogHalfStep {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  let uHalf := z.1 + dt • vel z.2; (uHalf, z.2 + dt • force uHalf)
lemma leapfrogHalfStep_def {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : leapfrogHalfStep vel force dt z =
      (z.1 + dt • vel z.2, z.2 + dt • force (z.1 + dt • vel z.2)) := by rfl
@[simp, grind =] lemma leapfrogHalfStep_fst {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    (leapfrogHalfStep vel force dt z).1 = z.1 + dt • vel z.2 := by rfl
@[simp, grind =] lemma leapfrogHalfStep_snd {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    (leapfrogHalfStep vel force dt z).2 = z.2 + dt • force (z.1 + dt • vel z.2) := by rfl

/-- First-order symplectic Euler map `Φ_A(h)` updating `u` then `v`. -/
def sympEulerA {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) : U × V :=
  SeparableSplitting.driftStep force h (SeparableSplitting.kickStep vel h z)
lemma sympEulerA_def {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) : sympEulerA vel force h z =
      SeparableSplitting.driftStep force h (SeparableSplitting.kickStep vel h z) := by rfl
@[simp, grind =] lemma sympEulerA_apply {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) :
    sympEulerA vel force h z = (z.1 + h • vel z.2, z.2 + h • force (z.1 + h • vel z.2)) := by rfl

/-- Adjoint first-order symplectic Euler map `Φ_B(h) = Φ_A^* (h)` updating `v` then `u`. -/
def sympEulerB {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) : U × V :=
  SeparableSplitting.kickStep vel h (SeparableSplitting.driftStep force h z)
lemma sympEulerB_def {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) : sympEulerB vel force h z =
      SeparableSplitting.kickStep vel h (SeparableSplitting.driftStep force h z) := by rfl
@[simp, grind =] lemma sympEulerB_apply {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) :
    sympEulerB vel force h z = (z.1 + h • vel (z.2 + h • force z.1), z.2 + h • force z.1) := by rfl

/-- Exact equality `leapfrogHalfStep = sympEulerA`. -/
theorem leapfrogHalfStep_eq_sympEulerA {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    leapfrogHalfStep vel force dt z = sympEulerA vel force dt z := by rfl

/-- Conjugating the staggered `leapfrogHalfStep` by a half-step drift `kickStep vel (-dt/2)`
recovers the collocated integer-step palindromic Störmer–Verlet splitting
`splittingStep force vel leapfrogKDKWeights dt`. -/
theorem leapfrogHalfStep_conj_eq_splittingStep_kdk {U V : Type*} [AddCommGroup U]
    [AddCommGroup V] [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ)
    (z : U × V) : SeparableSplitting.kickStep vel ((1 / 2 : ℝ) * dt)
        (leapfrogHalfStep vel force dt
          (SeparableSplitting.kickStep vel (-((1 / 2 : ℝ) * dt)) z)) =
      SeparableSplitting.splittingStep force vel SeparableSplitting.leapfrogKDKWeights dt z := by
  rw [leapfrogHalfStep_eq_sympEulerA, sympEulerA_def, SeparableSplitting.splittingStep_leapfrogKDK,
    SeparableSplitting.kickStep_kickStep]
  have hhalf : dt + -(1 / 2 * dt) = 1 / 2 * dt := by ring
  rw [hhalf]; simp [SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def]

/-- Exact adjointness `sympEulerB vel force (-h) (sympEulerA vel force h z) = z`. -/
@[grind =] theorem sympEulerB_neg_sympEulerA {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) :
    sympEulerB vel force (-h) (sympEulerA vel force h z) = z := by
  rw [sympEulerB_def, sympEulerA_def, SeparableSplitting.driftStep_neg_driftStep,
    SeparableSplitting.kickStep_neg_kickStep]
/-- Dual adjointness `sympEulerA vel force (-h) (sympEulerB vel force h z) = z`. -/
@[grind =] theorem sympEulerA_neg_sympEulerB {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (h : ℝ) (z : U × V) :
    sympEulerA vel force (-h) (sympEulerB vel force h z) = z := by
  rw [sympEulerA_def, sympEulerB_def, SeparableSplitting.kickStep_neg_kickStep,
    SeparableSplitting.driftStep_neg_driftStep]

/-- Fréchet symplecticity of `leapfrogHalfStep` on `E × E`. -/
theorem isSymplecticFDerivAt_leapfrogHalfStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (leapfrogHalfStep vel force dt) z := by
  have hfun : leapfrogHalfStep vel force dt =
      SeparableSplitting.driftStep force dt ∘ SeparableSplitting.kickStep vel dt := by rfl
  rw [hfun]
  obtain ⟨L_v, hLv, hsym_v⟩ := hvel z.2
  obtain ⟨L_u, hLu, hsym_u⟩ := hforce (SeparableSplitting.kickStep vel dt z).1
  exact (SeparableSplitting.isSymplecticFDerivAt_driftStep hLu hsym_u dt).comp
    (SeparableSplitting.isSymplecticFDerivAt_kickStep hLv hsym_v dt)

/-- Concatenated `s`-stage McLachlan–Verwer–Vandekerckhove composition recurrence (Eqs. 35–36). -/
def compConcatStep {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (s : ℕ) (α β : Fin s → ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  if hs : 0 < s then
    let wS := Fin.foldl s (fun w (k : Fin s) ↦
      let αPrev : ℝ := if _hk : k.1 = 0 then 0 else α ⟨k.1 - 1, by omega⟩
      let uNext := w.1 + ((β k + αPrev) * dt) • vel w.2
      (uNext, w.2 + ((β k + α k) * dt) • force uNext)) z
    (wS.1 + (α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ * dt) • vel wS.2, wS.2)
  else z
lemma compConcatStep_def {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (s : ℕ) (α β : Fin s → ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    compConcatStep s α β vel force dt z =
      if hs : 0 < s then
        let wS := Fin.foldl s (fun w (k : Fin s) ↦
          let αPrev : ℝ := if _hk : k.1 = 0 then 0 else α ⟨k.1 - 1, by omega⟩
          let uNext := w.1 + ((β k + αPrev) * dt) • vel w.2
          (uNext, w.2 + ((β k + α k) * dt) • force uNext)) z
        (wS.1 + (α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ * dt) • vel wS.2, wS.2)
      else z := by rfl
@[simp, grind =] lemma compConcatStep_zero {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (α β : Fin 0 → ℝ) (vel : V → U) (force : U → V)
    (dt : ℝ) (z : U × V) : compConcatStep 0 α β vel force dt z = z := by rfl

/-- Literal harmonic-oscillator specialization of Eqs. (35)–(36) (`vel v = -v`, `force u = u`). -/
def compLiteralOscillatorStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (α β : Fin s → ℝ) (dt : ℝ) (z : E × E) : E × E :=
  compConcatStep s α β (fun v ↦ -v) id dt z
lemma compLiteralOscillatorStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (α β : Fin s → ℝ) (dt : ℝ) (z : E × E) :
    compLiteralOscillatorStep s α β dt z = compConcatStep s α β (fun v ↦ -v) id dt z := by rfl
@[simp, grind =] lemma compLiteralOscillatorStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (α β : Fin s → ℝ) (dt : ℝ) (z : E × E) :
    compLiteralOscillatorStep s α β dt z = compConcatStep s α β (fun v ↦ -v) id dt z := by rfl

/-- Unconcatenated `s`-fold composition `Φ_B(α_{s-1} dt) ∘ Φ_A(β_{s-1} dt) ∘ ⋯ ∘ Φ_B(α_0 dt) ∘
Φ_A(β_0 dt)` of adjoint symplectic Euler pairs. -/
def sympEulerCompFold {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (s : ℕ) (α β : Fin s → ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  Fin.foldl s (fun w k ↦ sympEulerB vel force (α k * dt) (sympEulerA vel force (β k * dt) w)) z
lemma sympEulerCompFold_def {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (s : ℕ) (α β : Fin s → ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    sympEulerCompFold s α β vel force dt z = Fin.foldl s
      (fun w k ↦ sympEulerB vel force (α k * dt) (sympEulerA vel force (β k * dt) w)) z := by rfl
@[simp, grind =] lemma sympEulerCompFold_zero {U V : Type*} [Add U] [Add V] [SMul ℝ U] [SMul ℝ V]
    (α β : Fin 0 → ℝ) (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    sympEulerCompFold 0 α β vel force dt z = z := by rfl

/-- First-Same-As-Last (FSAL) Concatenation Theorem: for every stage count `s` and all parameter
vectors `α, β : Fin s → ℝ`, `compConcatStep` equals `sympEulerCompFold`. -/
theorem compConcatStep_eq_sympEuler_fold {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (s : ℕ) (α β : Fin s → ℝ) (vel : V → U) (force : U → V)
    (dt : ℝ) (z : U × V) :
    compConcatStep s α β vel force dt z = sympEulerCompFold s α β vel force dt z := by
  cases s with
  | zero => rfl
  | succ m =>
  rw [compConcatStep_def, dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    sympEulerCompFold_def]
  let stepCat := fun (w : U × V) (k : Fin (m + 1)) ↦
    let αPrev : ℝ := if _hk : k.1 = 0 then 0 else α ⟨k.1 - 1, by omega⟩
    let uNext := w.1 + ((β k + αPrev) * dt) • vel w.2
    (uNext, w.2 + ((β k + α k) * dt) • force uNext)
  let stepEul := fun (w : U × V) (k : Fin (m + 1)) ↦
    sympEulerB vel force (α k * dt) (sympEulerA vel force (β k * dt) w)
  have hinv : ∀ (n : ℕ) (hn : n ≤ m),
      SeparableSplitting.kickStep vel (α ⟨n, by omega⟩ * dt)
          (Fin.foldl (n + 1) (fun w (i : Fin (n + 1)) ↦ stepCat w ⟨i.1, by omega⟩) z) =
        Fin.foldl (n + 1) (fun w (i : Fin (n + 1)) ↦ stepEul w ⟨i.1, by omega⟩) z := by
    intro n; induction n with
    | zero =>
      intro hn
      simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last, stepCat, stepEul,
        dite_true, add_zero, sympEulerB_def, sympEulerA_def, SeparableSplitting.kickStep_def,
        SeparableSplitting.driftStep_def]
      have hadd : (β ⟨0, by omega⟩ + α ⟨0, by omega⟩) * dt =
          β ⟨0, by omega⟩ * dt + α ⟨0, by omega⟩ * dt := by ring
      rw [hadd, add_smul]; ext <;> abel_nf
    | succ n ih =>
      intro hn; have prev := ih (Nat.le_of_succ_le hn)
      have hfold_cat : Fin.foldl (n + 2) (fun w (i : Fin (n + 2)) ↦ stepCat w ⟨i.1, by omega⟩)
          z = stepCat (Fin.foldl (n + 1) (fun w (i : Fin (n + 1)) ↦
            stepCat w ⟨i.1, by omega⟩) z) ⟨n + 1, by omega⟩ := by rw [Fin.foldl_succ_last]; rfl
      have hfold_eul : Fin.foldl (n + 2) (fun w (i : Fin (n + 2)) ↦ stepEul w ⟨i.1, by omega⟩)
          z = stepEul (Fin.foldl (n + 1) (fun w (i : Fin (n + 1)) ↦
            stepEul w ⟨i.1, by omega⟩) z) ⟨n + 1, by omega⟩ := by rw [Fin.foldl_succ_last]; rfl
      rw [hfold_cat, hfold_eul, ← prev]; dsimp only [stepCat, stepEul]
      have hk0 : ¬ (n + 1 = 0) := Nat.succ_ne_zero n
      simp only [hk0, dite_false, Nat.add_sub_cancel, sympEulerB_def, sympEulerA_def,
        SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def]
      have hadd1 : (β ⟨n + 1, by omega⟩ + α ⟨n, by omega⟩) * dt =
          α ⟨n, by omega⟩ * dt + β ⟨n + 1, by omega⟩ * dt := by ring
      have hadd2 : (β ⟨n + 1, by omega⟩ + α ⟨n + 1, by omega⟩) * dt =
          β ⟨n + 1, by omega⟩ * dt + α ⟨n + 1, by omega⟩ * dt := by ring
      rw [hadd1, hadd2]; ext <;> (simp only [add_smul]; abel_nf)
  have hm := hinv m (le_refl m)
  dsimp only [stepCat, stepEul] at hm; simp only [Fin.eta] at hm
  simpa only [SeparableSplitting.kickStep_def, Nat.add_sub_cancel] using hm

/-- Stage-list encoding of `compConcatStep (m + 1) α β` as a `(2m + 3)`-stage `sbabStages` list
(requiring exactly `m + 1` force evaluations). -/
def compConcatWeights (m : ℕ) (α β : Fin (m + 1) → ℝ) : List (ℝ ⊕ ℝ) :=
  SeparableSplitting.sbabStages (List.ofFn (fun i : Fin (m + 2) ↦
    if _hi0 : i.1 = 0 then β 0
    else if _hiM : i.1 = m + 1 then α ⟨m, Nat.lt_succ_self m⟩
    else β ⟨i.1, by omega⟩ + α ⟨i.1 - 1, by omega⟩))
    (List.ofFn (fun k : Fin (m + 1) ↦ β k + α k))
lemma compConcatWeights_def (m : ℕ) (α β : Fin (m + 1) → ℝ) :
    compConcatWeights m α β = SeparableSplitting.sbabStages (List.ofFn (fun i : Fin (m + 2) ↦
      if _hi0 : i.1 = 0 then β 0
      else if _hiM : i.1 = m + 1 then α ⟨m, Nat.lt_succ_self m⟩
      else β ⟨i.1, by omega⟩ + α ⟨i.1 - 1, by omega⟩))
      (List.ofFn (fun k : Fin (m + 1) ↦ β k + α k)) := by rfl

/-- Exact force-evaluation count of `compConcatWeights m α β`: `m + 1` evaluations. -/
theorem driftCount_compConcatWeights (m : ℕ) (α β : Fin (m + 1) → ℝ) :
    SeparableSplitting.driftCount (compConcatWeights m α β) = m + 1 := by
  rw [compConcatWeights_def, SeparableSplitting.driftCount_sbabStages, List.length_ofFn]

/-- Fréchet symplecticity of `compConcatStep` on `E × E` for every `s : ℕ` and all `α, β`. -/
theorem isSymplecticFDerivAt_compConcatStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℕ) (α β : Fin s → ℝ) {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (compConcatStep s α β vel force dt) z := by
  have hfun : compConcatStep s α β vel force dt = sympEulerCompFold s α β vel force dt :=
    funext (compConcatStep_eq_sympEuler_fold s α β vel force dt)
  rw [hfun]
  have hAB : ∀ (a b : ℝ) (w : E × E),
      SeparableSplitting.IsSymplecticFDerivAt
        (sympEulerB vel force a ∘ sympEulerA vel force b) w := by
    intro a b w
    have hA : sympEulerA vel force b =
        SeparableSplitting.driftStep force b ∘ SeparableSplitting.kickStep vel b := by rfl
    have hB : sympEulerB vel force a =
        SeparableSplitting.kickStep vel a ∘ SeparableSplitting.driftStep force a := by rfl
    rw [hA, hB]; obtain ⟨Lv1, hLv1, hsv1⟩ := hvel w.2
    let w1 := SeparableSplitting.kickStep vel b w; obtain ⟨Lu1, hLu1, hsu1⟩ := hforce w1.1
    let w2 := SeparableSplitting.driftStep force b w1; obtain ⟨Lu2, hLu2, hsu2⟩ := hforce w2.1
    let w3 := SeparableSplitting.driftStep force a w2; obtain ⟨Lv2, hLv2, hsv2⟩ := hvel w3.2
    exact ((SeparableSplitting.isSymplecticFDerivAt_kickStep hLv2 hsv2 a).comp
        (SeparableSplitting.isSymplecticFDerivAt_driftStep hLu2 hsu2 a)).comp
      ((SeparableSplitting.isSymplecticFDerivAt_driftStep hLu1 hsu1 b).comp
        (SeparableSplitting.isSymplecticFDerivAt_kickStep hLv1 hsv1 b))
  have hfold : ∀ (n : ℕ) (α' β' : Fin n → ℝ) (w : E × E),
      SeparableSplitting.IsSymplecticFDerivAt (sympEulerCompFold n α' β' vel force dt) w := by
    intro n; induction n with
    | zero => intro _ _ w; exact SeparableSplitting.isSymplecticFDerivAt_id w
    | succ k ih =>
      intro α' β' w
      have hf : sympEulerCompFold (k + 1) α' β' vel force dt =
          (sympEulerB vel force (α' (Fin.last k) * dt) ∘
            sympEulerA vel force (β' (Fin.last k) * dt)) ∘
          sympEulerCompFold k (fun i ↦ α' i.castSucc) (fun i ↦ β' i.castSucc) vel force dt := by
        funext x; simp [sympEulerCompFold_def, Fin.foldl_succ_last]
      rw [hf]; exact (hAB _ _ _).comp (ih _ _ w)
  exact hfold s α β z

/-- Exact time-reversibility of any palindromic concatenated composition scheme satisfying
`∀ k : Fin s, β k = α (Fin.rev k)`. -/
theorem compConcatStep_neg_self_of_rev {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] {s : ℕ} {α β : Fin s → ℝ}
    (hpal : ∀ k : Fin s, β k = α (Fin.rev k))
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    compConcatStep s α β vel force (-dt) (compConcatStep s α β vel force dt z) = z := by
  rw [compConcatStep_eq_sympEuler_fold, compConcatStep_eq_sympEuler_fold]
  have hgen : ∀ (n : ℕ) (α' β' : Fin n → ℝ) (w : U × V),
      sympEulerCompFold n (fun k ↦ β' (Fin.rev k)) (fun k ↦ α' (Fin.rev k)) vel force (-dt)
        (sympEulerCompFold n α' β' vel force dt w) = w := by
    intro n; induction n with
    | zero => intro _ _ w; rfl
    | succ k ih =>
      intro α' β' w; rw [sympEulerCompFold_def, Fin.foldl_succ]
      simp only [Fin.rev_zero, Fin.rev_succ]
      have hfold : sympEulerCompFold (k + 1) α' β' vel force dt w =
          sympEulerB vel force (α' (Fin.last k) * dt)
            (sympEulerA vel force (β' (Fin.last k) * dt)
              (sympEulerCompFold k (fun i ↦ α' i.castSucc) (fun i ↦ β' i.castSucc)
                vel force dt w)) := by rw [sympEulerCompFold_def, Fin.foldl_succ_last]; rfl
      rw [hfold]
      have hcancel : sympEulerB vel force (β' (Fin.last k) * -dt)
            (sympEulerA vel force (α' (Fin.last k) * -dt)
              (sympEulerB vel force (α' (Fin.last k) * dt)
                (sympEulerA vel force (β' (Fin.last k) * dt)
                  (sympEulerCompFold k (fun i ↦ α' i.castSucc) (fun i ↦ β' i.castSucc)
                    vel force dt w)))) =
          sympEulerCompFold k (fun i ↦ α' i.castSucc) (fun i ↦ β' i.castSucc) vel force dt w := by
        rw [mul_neg, mul_neg, sympEulerA_neg_sympEulerB, sympEulerB_neg_sympEulerA]
      rw [hcancel]; exact ih (fun i ↦ α' i.castSucc) (fun i ↦ β' i.castSucc) w
  have hα : (fun k ↦ β (Fin.rev k)) = α := funext fun k ↦ by rw [hpal, Fin.rev_rev]
  have hβ : (fun k ↦ α (Fin.rev k)) = β := funext fun k ↦ (hpal k).symm
  have h := hgen s α β z; rwa [hα, hβ] at h

/-- McLachlan–Verwer–Vandekerckhove fourth-order `s = 5` parameter vector `α : Fin 5 → ℝ`
(line 297). -/
noncomputable def comp4Alpha : Fin 5 → ℝ :=
  ![(146 + 5 * Real.sqrt 19) / 540, (-2 + 10 * Real.sqrt 19) / 135, 1 / 5,
    (-23 - 20 * Real.sqrt 19) / 270, (14 - Real.sqrt 19) / 108]
lemma comp4Alpha_def : comp4Alpha = ![(146 + 5 * Real.sqrt 19) / 540,
    (-2 + 10 * Real.sqrt 19) / 135, 1 / 5, (-23 - 20 * Real.sqrt 19) / 270,
    (14 - Real.sqrt 19) / 108] := by rfl
@[simp, grind =] lemma comp4Alpha_zero : comp4Alpha 0 = (146 + 5 * Real.sqrt 19) / 540 := by rfl
@[simp, grind =] lemma comp4Alpha_one : comp4Alpha 1 = (-2 + 10 * Real.sqrt 19) / 135 := by rfl
@[simp, grind =] lemma comp4Alpha_two : comp4Alpha 2 = 1 / 5 := by rfl
@[simp, grind =] lemma comp4Alpha_three : comp4Alpha 3 = (-23 - 20 * Real.sqrt 19) / 270 := by rfl
@[simp, grind =] lemma comp4Alpha_four : comp4Alpha 4 = (14 - Real.sqrt 19) / 108 := by rfl

/-- McLachlan–Verwer–Vandekerckhove fourth-order `s = 5` parameter vector `β : Fin 5 → ℝ`
(line 297). -/
noncomputable def comp4Beta : Fin 5 → ℝ :=
  ![(14 - Real.sqrt 19) / 108, (-23 - 20 * Real.sqrt 19) / 270, 1 / 5,
    (-2 + 10 * Real.sqrt 19) / 135, (146 + 5 * Real.sqrt 19) / 540]
lemma comp4Beta_def : comp4Beta = ![(14 - Real.sqrt 19) / 108, (-23 - 20 * Real.sqrt 19) / 270,
    1 / 5, (-2 + 10 * Real.sqrt 19) / 135, (146 + 5 * Real.sqrt 19) / 540] := by rfl
@[simp, grind =] lemma comp4Beta_zero : comp4Beta 0 = (14 - Real.sqrt 19) / 108 := by rfl
@[simp, grind =] lemma comp4Beta_one : comp4Beta 1 = (-23 - 20 * Real.sqrt 19) / 270 := by rfl
@[simp, grind =] lemma comp4Beta_two : comp4Beta 2 = 1 / 5 := by rfl
@[simp, grind =] lemma comp4Beta_three : comp4Beta 3 = (-2 + 10 * Real.sqrt 19) / 135 := by rfl
@[simp, grind =] lemma comp4Beta_four : comp4Beta 4 = (146 + 5 * Real.sqrt 19) / 540 := by rfl

/-- Fourth-order 5-stage concatenated composition one-step map `comp4Step`. -/
noncomputable def comp4Step {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) : U × V :=
  compConcatStep 5 comp4Alpha comp4Beta vel force dt z
lemma comp4Step_def {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    comp4Step vel force dt z = compConcatStep 5 comp4Alpha comp4Beta vel force dt z := by rfl
@[simp, grind =] lemma comp4Step_apply {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    comp4Step vel force dt z = compConcatStep 5 comp4Alpha comp4Beta vel force dt z := by rfl

/-- Palindromic reversal relation `comp4Beta k = comp4Alpha (Fin.rev k)` for all `k : Fin 5`. -/
theorem comp4Beta_eq_comp4Alpha_rev (k : Fin 5) : comp4Beta k = comp4Alpha (Fin.rev k) := by
  fin_cases k <;> rfl
/-- Half-sum identity `∑ k : Fin 5, comp4Alpha k = 1 / 2`. -/
theorem sum_comp4Alpha : ∑ k : Fin 5, comp4Alpha k = 1 / 2 := by
  simp only [Fin.sum_univ_five, comp4Alpha_zero, comp4Alpha_one, comp4Alpha_two, comp4Alpha_three,
    comp4Alpha_four]; ring
/-- Half-sum identity `∑ k : Fin 5, comp4Beta k = 1 / 2`. -/
theorem sum_comp4Beta : ∑ k : Fin 5, comp4Beta k = 1 / 2 := by
  simp only [Fin.sum_univ_five, comp4Beta_zero, comp4Beta_one, comp4Beta_two, comp4Beta_three,
    comp4Beta_four]; ring
/-- Full consistency sum `∑ k : Fin 5, (comp4Beta k + comp4Alpha k) = 1`. -/
theorem sum_comp4Beta_add_comp4Alpha : ∑ k : Fin 5, (comp4Beta k + comp4Alpha k) = 1 := by
  rw [Finset.sum_add_distrib, sum_comp4Beta, sum_comp4Alpha]; norm_num

/-- Exact time-reversibility of `comp4Step`. -/
@[grind =] theorem comp4Step_neg_self {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    comp4Step vel force (-dt) (comp4Step vel force dt z) = z :=
  compConcatStep_neg_self_of_rev comp4Beta_eq_comp4Alpha_rev vel force dt z

/-- Fréchet symplecticity of `comp4Step` on `E × E`. -/
theorem isSymplecticFDerivAt_comp4Step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vel force : E → E}
    (hvel : ∀ v : E, ∃ L_v : E →L[ℝ] E, HasFDerivAt vel L_v v ∧
      ∀ x y : E, Inner.inner ℝ (L_v x) y = Inner.inner ℝ x (L_v y))
    (hforce : ∀ u : E, ∃ L_u : E →L[ℝ] E, HasFDerivAt force L_u u ∧
      ∀ x y : E, Inner.inner ℝ (L_u x) y = Inner.inner ℝ x (L_u y))
    (dt : ℝ) (z : E × E) : SeparableSplitting.IsSymplecticFDerivAt (comp4Step vel force dt) z :=
  isSymplecticFDerivAt_compConcatStep 5 comp4Alpha comp4Beta hvel hforce dt z

/-- Eleven-stage palindromic splitting weight list `compConcatWeights 4 comp4Alpha comp4Beta` of
`comp4Step` (6 velocity drifts interleaved with 5 rational force kicks). -/
noncomputable def comp4Weights : List (ℝ ⊕ ℝ) := compConcatWeights 4 comp4Alpha comp4Beta
lemma comp4Weights_def : comp4Weights = compConcatWeights 4 comp4Alpha comp4Beta := by rfl
/-- Exact 5-evaluation force count `driftCount comp4Weights = 5`. -/
theorem driftCount_comp4Weights : SeparableSplitting.driftCount comp4Weights = 5 :=
  driftCount_compConcatWeights 4 comp4Alpha comp4Beta

/-- Explicit 11-stage list expansion of `comp4Weights`. -/
theorem comp4Weights_eq : comp4Weights =
    [Sum.inr (comp4Beta 0), Sum.inl (comp4Beta 0 + comp4Alpha 0),
     Sum.inr (comp4Beta 1 + comp4Alpha 0), Sum.inl (comp4Beta 1 + comp4Alpha 1),
     Sum.inr (comp4Beta 2 + comp4Alpha 1), Sum.inl (comp4Beta 2 + comp4Alpha 2),
     Sum.inr (comp4Beta 3 + comp4Alpha 2), Sum.inl (comp4Beta 3 + comp4Alpha 3),
     Sum.inr (comp4Beta 4 + comp4Alpha 3), Sum.inl (comp4Beta 4 + comp4Alpha 4),
     Sum.inr (comp4Alpha 4)] := by rfl

/-- Exact bridge between `comp4Step` and `SeparableSplitting.splittingStep` over `comp4Weights`. -/
theorem comp4Step_eq_splittingStep {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (vel : V → U) (force : U → V) (dt : ℝ) (z : U × V) :
    comp4Step vel force dt z = SeparableSplitting.splittingStep force vel comp4Weights dt z := by
  rw [comp4Step_def, compConcatStep_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 5)),
    comp4Weights_eq]
  simp [Fin.foldl_succ, SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def]

/-- Exact degree-4 word jet identity for `comp4Weights`: using `(Real.sqrt 19) ^ 2 = 19`, all eight
words through degree 4 match `exp(dt (A + B))` identically. -/
theorem splittingJet4_comp4Weights :
    splittingJet4 comp4Weights = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩ := by
  have h19 : (Real.sqrt 19) ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  rw [comp4Weights_eq, splittingJet4_def]
  simp only [List.foldl_cons, List.foldl_nil, SplittingJet4.step_inr, SplittingJet4.step_inl,
    comp4Alpha_zero, comp4Alpha_one, comp4Alpha_two, comp4Alpha_three, comp4Alpha_four,
    comp4Beta_zero, comp4Beta_one, comp4Beta_two, comp4Beta_three, comp4Beta_four]
  congr 1 <;> (first | ring1 | (ring_nf; simp only [h19]; norm_num))

/-- Fourth-order algebraic local accuracy of `comp4Weights` in any associative `ℝ`-algebra `ℛ`
generated by square-zero elements `A ^ 2 = 0`, `B ^ 2 = 0`. -/
theorem comp4_algebra_order_four {ℛ : Type*} [Ring ℛ] [Algebra ℝ ℛ] {A B : ℛ}
    (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) (dt : ℝ) :
    algebraSplittingProd A B comp4Weights dt - algebraTaylor4 A B dt =
      dt ^ 5 • algebraRem4 A B comp4Weights dt :=
  algebraSplittingProd_sub_taylor4 hA hB comp4Weights splittingJet4_comp4Weights dt

/-- Exact fourth-order local accuracy of `comp4Step` on every continuous linear split system
`u_t = L_v v`, `v_t = L_u u` on `E × E`. -/
theorem comp4Step_linear_order_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    comp4Step L_v L_u dt z - blockTaylor4 L_v L_u dt z =
      dt ^ 5 • splittingRem4 L_v L_u comp4Weights dt z := by
  rw [comp4Step_eq_splittingStep]
  exact splittingStep_sub_blockTaylor4_of_jet4 L_v L_u comp4Weights
    splittingJet4_comp4Weights dt z

section NonlinearComp4
open scoped ContDiff

private abbrev ZSqrt19 := ℤ × ℤ
private def zadd (x y : ZSqrt19) : ZSqrt19 := (x.1 + y.1, x.2 + y.2)
private def zmul (x y : ZSqrt19) : ZSqrt19 := (x.1 * y.1 + 19 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def zsm (k : ℤ) (x : ZSqrt19) : ZSqrt19 := (k * x.1, k * x.2)
private noncomputable def zToReal (x : ZSqrt19) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 19
private lemma zToReal_zadd (x y : ZSqrt19) : zToReal (zadd x y) = zToReal x + zToReal y := by
  dsimp [zToReal, zadd]; push_cast; ring
private lemma zToReal_zsm (k : ℤ) (x : ZSqrt19) : zToReal (zsm k x) = (k : ℝ) * zToReal x := by
  dsimp [zToReal, zsm]; push_cast; ring
private lemma zToReal_zmul (x y : ZSqrt19) : zToReal (zmul x y) = zToReal x * zToReal y := by
  have h19 : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
  dsimp [zToReal, zmul]; push_cast; linear_combination -((x.2 : ℝ) * (y.2 : ℝ)) * h19

private structure ZJet4 where
  (cA cB cAA cAB cBA cBB cAAA cAAB cABA cABB cBAA cBAB cBBA cBBB : ZSqrt19)
  (cAAAA cAAAB cAABA cAABB cABAA cABAB cABBA cABBB
   cBAAA cBAAB cBABA cBABB cBBAA cBBAB cBBBA cBBBB : ZSqrt19)
  deriving DecidableEq

private def ZJet4.zero : ZJet4 :=
  ⟨(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
   (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
   (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)⟩

private def ZJet4.consA (c : ZSqrt19) (j : ZJet4) : ZJet4 :=
  let c2 := zmul c c; let c3 := zmul c2 c; let c4 := zmul c2 c2
  ⟨zadd j.cA c, j.cB, zadd (zadd j.cAA (zsm 2 (zmul c j.cA))) c2,
   zadd j.cAB (zsm 2 (zmul c j.cB)), j.cBA, j.cBB,
   zadd (zadd (zadd j.cAAA (zsm 3 (zmul c j.cAA))) (zsm 3 (zmul c2 j.cA))) c3,
   zadd (zadd j.cAAB (zsm 3 (zmul c j.cAB))) (zsm 3 (zmul c2 j.cB)),
   zadd j.cABA (zsm 3 (zmul c j.cBA)), zadd j.cABB (zsm 3 (zmul c j.cBB)),
   j.cBAA, j.cBAB, j.cBBA, j.cBBB,
   zadd (zadd (zadd (zadd j.cAAAA (zsm 4 (zmul c j.cAAA))) (zsm 6 (zmul c2 j.cAA)))
     (zsm 4 (zmul c3 j.cA))) c4,
   zadd (zadd (zadd j.cAAAB (zsm 4 (zmul c j.cAAB))) (zsm 6 (zmul c2 j.cAB)))
     (zsm 4 (zmul c3 j.cB)),
   zadd (zadd j.cAABA (zsm 4 (zmul c j.cABA))) (zsm 6 (zmul c2 j.cBA)),
   zadd (zadd j.cAABB (zsm 4 (zmul c j.cABB))) (zsm 6 (zmul c2 j.cBB)),
   zadd j.cABAA (zsm 4 (zmul c j.cBAA)), zadd j.cABAB (zsm 4 (zmul c j.cBAB)),
   zadd j.cABBA (zsm 4 (zmul c j.cBBA)), zadd j.cABBB (zsm 4 (zmul c j.cBBB)),
   j.cBAAA, j.cBAAB, j.cBABA, j.cBABB, j.cBBAA, j.cBBAB, j.cBBBA, j.cBBBB⟩

private def ZJet4.consB (d : ZSqrt19) (j : ZJet4) : ZJet4 :=
  let d2 := zmul d d; let d3 := zmul d2 d; let d4 := zmul d2 d2
  ⟨j.cA, zadd j.cB d, j.cAA, j.cAB, zadd j.cBA (zsm 2 (zmul d j.cA)),
   zadd (zadd j.cBB (zsm 2 (zmul d j.cB))) d2, j.cAAA, j.cAAB, j.cABA, j.cABB,
   zadd j.cBAA (zsm 3 (zmul d j.cAA)), zadd j.cBAB (zsm 3 (zmul d j.cAB)),
   zadd (zadd j.cBBA (zsm 3 (zmul d j.cBA))) (zsm 3 (zmul d2 j.cA)),
   zadd (zadd (zadd j.cBBB (zsm 3 (zmul d j.cBB))) (zsm 3 (zmul d2 j.cB))) d3,
   j.cAAAA, j.cAAAB, j.cAABA, j.cAABB, j.cABAA, j.cABAB, j.cABBA, j.cABBB,
   zadd j.cBAAA (zsm 4 (zmul d j.cAAA)), zadd j.cBAAB (zsm 4 (zmul d j.cAAB)),
   zadd j.cBABA (zsm 4 (zmul d j.cABA)), zadd j.cBABB (zsm 4 (zmul d j.cABB)),
   zadd (zadd j.cBBAA (zsm 4 (zmul d j.cBAA))) (zsm 6 (zmul d2 j.cAA)),
   zadd (zadd j.cBBAB (zsm 4 (zmul d j.cBAB))) (zsm 6 (zmul d2 j.cAB)),
   zadd (zadd (zadd j.cBBBA (zsm 4 (zmul d j.cBBA))) (zsm 6 (zmul d2 j.cBA)))
     (zsm 4 (zmul d3 j.cA)),
   zadd (zadd (zadd (zadd j.cBBBB (zsm 4 (zmul d j.cBBB))) (zsm 6 (zmul d2 j.cBB)))
     (zsm 4 (zmul d3 j.cB))) d4⟩

private noncomputable def ZJet4.toReal (j : ZJet4) : FullSplittingJet4 ℝ :=
  let f := zToReal; let s1 : ℝ := 540; let s2 : ℝ := 2 * 540 ^ 2
  let s3 : ℝ := 6 * 540 ^ 3; let s4 : ℝ := 24 * 540 ^ 4
  ⟨f j.cA / s1, f j.cB / s1, f j.cAA / s2, f j.cAB / s2, f j.cBA / s2, f j.cBB / s2,
   f j.cAAA / s3, f j.cAAB / s3, f j.cABA / s3, f j.cABB / s3, f j.cBAA / s3, f j.cBAB / s3,
   f j.cBBA / s3, f j.cBBB / s3, f j.cAAAA / s4, f j.cAAAB / s4, f j.cAABA / s4,
   f j.cAABB / s4, f j.cABAA / s4, f j.cABAB / s4, f j.cABBA / s4, f j.cABBB / s4,
   f j.cBAAA / s4, f j.cBAAB / s4, f j.cBABA / s4, f j.cBABB / s4, f j.cBBAA / s4,
   f j.cBBAB / s4, f j.cBBBA / s4, f j.cBBBB / s4⟩

private lemma ZJet4.toReal_consA (c : ZSqrt19) (j : ZJet4) :
    (j.consA c).toReal = j.toReal.consA (zToReal c / 540) := by
  dsimp [ZJet4.toReal, ZJet4.consA]; rw [FullSplittingJet4.consA_def]
  simp only [map_div₀, map_one, map_ofNat, zToReal_zadd, zToReal_zmul, zToReal_zsm,
    Int.cast_ofNat]
  congr 1 <;> ring

private lemma ZJet4.toReal_consB (d : ZSqrt19) (j : ZJet4) :
    (j.consB d).toReal = j.toReal.consB (zToReal d / 540) := by
  dsimp [ZJet4.toReal, ZJet4.consB]; rw [FullSplittingJet4.consB_def]
  simp only [map_div₀, map_one, map_ofNat, zToReal_zadd, zToReal_zmul, zToReal_zsm,
    Int.cast_ofNat]
  congr 1 <;> ring

private lemma ZJet4.toReal_zfold (l : List (ZSqrt19 ⊕ ZSqrt19)) :
    (l.foldr (fun st j ↦ match st with | Sum.inl d => j.consB d | Sum.inr c => j.consA c)
      ZJet4.zero).toReal =
    fullSplittingJet4 (l.map (Sum.map (fun d ↦ zToReal d / 540) (fun c ↦ zToReal c / 540))) := by
  induction l with
  | nil => simp [ZJet4.toReal, ZJet4.zero, FullSplittingJet4.zero_def, zToReal]
  | cons x xs ih =>
    cases x with
    | inl d => simp only [List.foldr_cons, List.map_cons, Sum.map_inl, fullSplittingJet4_inl,
        ZJet4.toReal_consB, ih]
    | inr c => simp only [List.foldr_cons, List.map_cons, Sum.map_inr, fullSplittingJet4_inr,
        ZJet4.toReal_consA, ih]

private def comp4WeightsZ : List (ZSqrt19 ⊕ ZSqrt19) :=
  [Sum.inr (70, -5), Sum.inl (216, 0), Sum.inr (100, -35), Sum.inl (-54, 0), Sum.inr (100, 40),
   Sum.inl (216, 0), Sum.inr (100, 40), Sum.inl (-54, 0), Sum.inr (100, -35), Sum.inl (216, 0),
   Sum.inr (70, -5)]

/-- Full 30-word degree-`≤ 4` Lie-series jet identity for `comp4Weights`: exact `ℤ[√19]`
verification pushes forward to `fullSplittingJet4 comp4Weights = fullSplittingJet4Target ℝ`. -/
theorem fullSplittingJet4_comp4Weights :
    fullSplittingJet4 comp4Weights = fullSplittingJet4Target ℝ := by
  have hZ : comp4WeightsZ.foldr
        (fun st j ↦ match st with | Sum.inl d => j.consB d | Sum.inr c => j.consA c)
        ZJet4.zero =
      let m1 : ZSqrt19 := (540, 0); let m2 : ZSqrt19 := (540 ^ 2, 0)
      let m3 : ZSqrt19 := (540 ^ 3, 0); let m4 : ZSqrt19 := (540 ^ 4, 0)
      ⟨m1, m1, m2, m2, m2, m2, m3, m3, m3, m3, m3, m3, m3, m3,
       m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4, m4⟩ := by decide
  have hmap :
      comp4WeightsZ.map (Sum.map (fun d ↦ zToReal d / 540) (fun c ↦ zToReal c / 540)) =
      comp4Weights := by
    rw [comp4Weights_eq]
    simp only [comp4WeightsZ, List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr, zToReal,
      comp4Alpha_zero, comp4Alpha_one, comp4Alpha_two, comp4Alpha_three, comp4Alpha_four,
      comp4Beta_zero, comp4Beta_one, comp4Beta_two, comp4Beta_three, comp4Beta_four,
      List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true]
    repeat' apply And.intro
    all_goals push_cast; ring
  rw [← hmap, ← ZJet4.toReal_zfold, hZ]
  simp only [ZJet4.toReal, zToReal, fullSplittingJet4Target_real_eq]; congr 1 <;> norm_num

/-- **Nonlinear Fourth-Order Local Accuracy of `comp4Step`**: for arbitrary $C^\infty$
`vel, force : E → E`, `comp4Step vel force` achieves global smooth local order `4` for
`fun z ↦ (vel z.2, force z.1)` on `E × E` (hence `O(dt ^ 5)` local error along every local
$C^\infty$ Hamiltonian trajectory). -/
theorem comp4Step_hasSmoothLocalOrder_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vel force : E → E} (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 4
      (fun dt z ↦ comp4Step vel force dt z) := by
  have hfn : (fun dt z ↦ comp4Step vel force dt z) =
      fun dt z ↦ SeparableSplitting.splittingStep force vel comp4Weights dt z :=
    funext fun dt ↦ funext fun z ↦ comp4Step_eq_splittingStep vel force dt z
  rw [hfn]
  exact splittingStep_hasSmoothLocalOrder_four_of_fullJet4 hvel hforce comp4Weights
    fullSplittingJet4_comp4Weights

end NonlinearComp4

end CompositionMethods

attribute [nolint defsWithUnderscore] forestRuthX forestRuthC forestRuthD forestRuthStep
  forestRuthLiteralStep forestRuthWeights pefrlXi pefrlLambda pefrlChi pefrlParamStep pefrlStep
  pefrlParamWeights pefrlOrderPoly1 pefrlOrderPoly2 pefrlLiteralStep leapfrogHalfStep sympEulerA
  sympEulerB compConcatStep compLiteralOscillatorStep sympEulerCompFold compConcatWeights comp4Alpha
  comp4Beta comp4Step comp4Weights

end Papers.arxiv_2310_04998
