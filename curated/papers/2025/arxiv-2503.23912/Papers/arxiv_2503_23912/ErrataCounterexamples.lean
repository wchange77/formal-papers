module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Solanki, Nikolaus Vertovec, Yannik
   Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate, "Certified Approximate
   Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets",
   arXiv:2503.23912 (v1), https://arxiv.org/abs/2503.23912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2503_23912.CertifiedReachability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Counterexamples to Errata in `arXiv:2503.23912v1`

Formal Lean 4 counterexamples constructed on genuine `IsGameDynamics` and `IsTargetCost` systems
satisfying every standing and local assumption of `arXiv:2503.23912v1` (zero artificial types),
disproving four unguarded statements in the compiled paper text:

1. `sec5_e_accurate.tex` (`\label{theorem_viscosity_sol_hjiPde}`, Theorem 1):
   * `upperValueFun_not_isBackwardHJSupersolutionOn_min`: `\overline{V}` fails the global
     backward supersolution inequality of `∂_t w + min ε₂ (H + ε₂) = 0` at obstacle contact
     `\overline{V} = g` (`f ≡ 0, g ≡ 0, T = 1, ε₂ = 1`).
   * `lowerValueFun_not_isBackwardHJSubsolutionOn_min_strict`: `\underline{V}` fails the backward
     subsolution inequality of `∂_t w + min (-ε₂) (H - ε₂) = 0` on the strict sub-obstacle
     region `{\underline{V} < g}` (`f ≡ 1, g(x) = clampBound 2 (x 0 / 2), T = 2, ε₂ = 1`).
   * `lowerValueFun_not_isBackwardHJSubsolutionOn_min_contact`: `\underline{V}` also fails the
     backward subsolution inequality at obstacle contact `{\underline{V} = g}`
     (`f ≡ -2, g(x) = clampBound 2 (-x 0), T = 2, ε₂ = 1`).
2. `sec5_e_accurate.tex` (`\eqref{eqn:Vtheta_bnds}`):
   * `vtheta_not_le_upperValueFun_global` and `lowerValueFun_not_le_vtheta_global`: smooth `C^∞`
     autonomous functions `V_θ` satisfying exact `ε₁`-terminal and strict `ε₂`-PDE residual bounds
     everywhere on `[0, 1] × ℝ` still violate `V_θ ≤ \overline{V}` and `\underline{V} ≤ V_θ`
     globally.
3. `appedix.tex` (`\label{lemma_value_func_monotonic}`) and `sec2_Problem_Setup.tex`
   (`\eqref{eq_hjb_Pde_star}`):
   * `valueFun_not_mono_time_nonautonomous`: non-autonomous dynamics `f(t) = 2 * t - 5 / 2` on
     `[0, 2]` with `g(x) = clampBound 4 (-x 0)` violates `V(1, 0) ≤ V(2, 0) + ε`.
   * `valueFunStar_not_isBackwardHJSolutionOn_nonautonomous` and
     `vtheta_zero_residual_not_eq_valueFunStar_nonautonomous`: the same non-autonomous system
     violates `\eqref{eq_hjb_Pde_star}` and shows zero deepreach PDE/boundary loss does not
     determine `V^*` when `f` depends on time.
4. `appedix.tex` (`\label{coro_value_function_decreasing}`, Corollary 1):
   * `coro_value_function_decreasing_false`: with `U = {0}, D = [-1, 1], f = d,
     g(x) = clampBound 4 (2 * x 0)` on `[0, 2]` at `t = 0, τ = 1, x = 0, ε = 1`, taking `x(·)`
     along `β₀ ≡ 1` yields `V(1, x(1)) + 1 = 2 > -1 = inf_β sup_u (1 + g(x_{u, β}(1)))`.

## Main declarations

* `Papers.«arxiv-2503.23912».vec1`
* `Papers.«arxiv-2503.23912».upperValueFun_not_isBackwardHJSupersolutionOn_min`
* `Papers.«arxiv-2503.23912».lowerValueFun_not_isBackwardHJSubsolutionOn_min_strict`
* `Papers.«arxiv-2503.23912».lowerValueFun_not_isBackwardHJSubsolutionOn_min_contact`
* `Papers.«arxiv-2503.23912».vtheta_not_le_upperValueFun_global`
* `Papers.«arxiv-2503.23912».lowerValueFun_not_le_vtheta_global`
* `Papers.«arxiv-2503.23912».valueFun_not_mono_time_nonautonomous`
* `Papers.«arxiv-2503.23912».valueFunStar_not_isBackwardHJSolutionOn_nonautonomous`
* `Papers.«arxiv-2503.23912».vtheta_zero_residual_not_eq_valueFunStar_nonautonomous`
* `Papers.«arxiv-2503.23912».coro_value_function_decreasing_false`

## Source correspondence

* `sec5_e_accurate.tex` (`\label{theorem_viscosity_sol_hjiPde}`, `\eqref{eqn:Vtheta_bnds}`)
* `sec2_Problem_Setup.tex` (`\eqref{eq_hjb_Pde_star}`)
* `appedix.tex` (`\label{lemma_value_func_monotonic}`, `\label{coro_value_function_decreasing}`)
-/

public section

open Filter Function InnerProductSpace Metric Set intervalIntegral
open scoped Gradient NNReal Topology

namespace Papers.arxiv_2503_23912

section CommonHelpers

/-- Embedding `a ↦ (a,)` into `EuclideanSpace ℝ (Fin 1)` (exposed so public theorems
using `vec1` remain transparently typed). -/
@[expose]
noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ a)

/-- Coordinate evaluation `vec1 a i = a`. -/
@[simp]
theorem vec1_apply (a : ℝ) (i : Fin 1) : vec1 a i = a := rfl

private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by
  have hsq : ‖vec1 a‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hsqrt

private lemma inner_vec1 (a b : EuclideanSpace ℝ (Fin 1)) : ⟪a, b⟫_ℝ = a 0 * b 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma contDiff_coord0 :
    ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
  ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _)).contDiff

private lemma mem_nhdsWithin_Ioo_prod_abs_lt {a b t r : ℝ} (ht : t ∈ Ioo a b) (hr : 0 < r)
    (s : Set (ℝ × EuclideanSpace ℝ (Fin 1))) :
    Ioo a b ×ˢ {x : EuclideanSpace ℝ (Fin 1) | |x 0| < r} ∈ 𝓝[s] (t, 0) := by
  have hS_open : IsOpen (Ioo a b ×ˢ {x : EuclideanSpace ℝ (Fin 1) | |x 0| < r}) :=
    isOpen_Ioo.prod
      (isOpen_lt (Continuous.abs (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)) continuous_const)
  exact nhdsWithin_le_nhds <| hS_open.mem_nhds ⟨ht, by simp [hr]⟩

private lemma hasDerivAt_const_add_linear (a b t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a + b * r) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

private lemma hasGradientAt_linear1 (α c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ α * y 0 + c) (vec1 α) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ α * y 0 + c) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪vec1 α, y⟫_ℝ + c := by
    ext y; rw [inner_vec1]; simp
  rw [heq]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 α)).hasFDerivAt.add_const c

private lemma isTargetCost_clamp_linear (B α : ℝ) (hB : 0 ≤ B) :
    IsTargetCost (fun x : EuclideanSpace ℝ (Fin 1) ↦ clampBound B (α * x 0)) (max B |α|) := by
  rw [isTargetCost_iff]
  refine ⟨le_max_of_le_left hB, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (abs_clampBound_le hB _).trans (le_max_left _ _)
  · calc |clampBound B (α * x 0) - clampBound B (α * y 0)|
        ≤ |α * x 0 - α * y 0| := abs_clampBound_sub_le B _ _
      _ = |α| * |x 0 - y 0| := by rw [← mul_sub, abs_mul]
      _ ≤ max B |α| * ‖x - y‖ := by
          refine mul_le_mul (le_max_right _ _) ?_ (abs_nonneg _) (le_max_of_le_left hB)
          have h1 := PiLp.norm_apply_le (x - y) 0
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using h1

private lemma isTargetCost_zero : IsTargetCost (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 := by
  rw [isTargetCost_iff]
  simp

private lemma isGameDynamics_constField (v t₀ T : ℝ) (ht₀T : t₀ ≤ T) :
    IsGameDynamics (fun _ _ _ _ ↦ vec1 v) ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) t₀ T |v| 0 := by
  rw [isGameDynamics_iff]
  refine ⟨abs_nonneg _, le_rfl, ht₀T, isCompact_singleton, singleton_nonempty 0,
    isCompact_singleton, singleton_nonempty 0, continuousOn_const, ?_, ?_⟩
  · intro _ _ _ _ _ _ _; rw [norm_vec1]
  · intro _ _ _ _ _ _ _; simp

private lemma caratheodoryTraj_constField {v t₀ T a b : ℝ} (hf : IsGameDynamics
    (fun _ _ _ _ ↦ vec1 v) ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) t₀ T |v| 0)
    (ha : a ∈ Icc t₀ T) (hb : b ∈ Icc t₀ T) (hab : a ≤ b)
    {u d : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsControlOn ({(0 : EuclideanSpace ℝ (Fin 1))}) a b u)
    (hd : IsDisturbanceOn ({(0 : EuclideanSpace ℝ (Fin 1))}) a b d)
    (x₀ : EuclideanSpace ℝ (Fin 1)) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    caratheodoryTraj (fun _ _ _ _ ↦ vec1 v) a x₀ u d b τ = x₀ + (τ - a) • vec1 v := by
  have hf_ab := hf.mono_interval ha hb hab
  have hsol : IsCaratheodorySol (fun _ _ _ _ ↦ vec1 v) a b x₀ u d
      (fun r ↦ x₀ + (r - a) • vec1 v) := by
    rw [isCaratheodorySol_iff]
    refine ⟨Continuous.continuousOn (by fun_prop), fun s _ ↦ ?_⟩
    rw [intervalIntegral.integral_const]
  exact caratheodoryTraj_eq_of_isCaratheodorySol hf_ab hu hd hsol hτ

private lemma hamiltonian_constField (v t : ℝ) (x p : EuclideanSpace ℝ (Fin 1)) :
    hamiltonian (fun _ _ _ _ ↦ vec1 v) ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) t x p = v * p 0 := by
  rw [hamiltonian_def, Set.image_singleton, Set.image_singleton, csInf_singleton, csSup_singleton,
    inner_vec1]
  rfl

private lemma singleton_game_valueFun_eq {v : ℝ}
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (c : ℝ) {t₀ T : ℝ} (hf : IsGameDynamics (fun _ _ _ _ ↦ vec1 v)
      ({(0 : EuclideanSpace ℝ (Fin 1))}) ({(0 : EuclideanSpace ℝ (Fin 1))}) t₀ T |v| 0)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x : EuclideanSpace ℝ (Fin 1)) :
    valueFun (fun _ _ _ _ ↦ vec1 v) ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) g c t T x =
      sInf ((fun τ ↦ c * (τ - t) + g (x + (τ - t) • vec1 v)) '' Icc t T) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  have htraj_eq : ∀ u d, IsControlOn U t T u → IsDisturbanceOn D t T d →
      ∀ τ ∈ Icc t T,
        trajCost (fun _ _ _ _ ↦ vec1 v) g c t T x u d τ =
          c * (τ - t) + g (x + (τ - t) • vec1 v) := fun u d hu hd τ hτ ↦ by
    rw [trajCost_def,
      caratheodoryTraj_constField hf ht (right_mem_Icc.mpr hf.le_time) ht.2 hu hd x hτ]
  have hpc_eq : ∀ u d, IsControlOn U t T u → IsDisturbanceOn D t T d →
      playerCost (fun _ _ _ _ ↦ vec1 v) g c t T x u d =
        sInf ((fun τ ↦ c * (τ - t) + g (x + (τ - t) • vec1 v)) '' Icc t T) :=
    fun u d hu hd ↦ by
      rw [playerCost_def]
      congr 1
      ext r
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨τ, hτ, hr⟩
        exact ⟨τ, hτ, by rw [← hr, htraj_eq u d hu hd τ hτ]⟩
      · rintro ⟨τ, hτ, hr⟩
        exact ⟨τ, hτ, by rw [← hr, htraj_eq u d hu hd τ hτ]⟩
  have hsp_eq : ∀ β, IsNonanticipative U D t T β →
      strategyPayoff (fun _ _ _ _ ↦ vec1 v) U g c t T x β =
        sInf ((fun τ ↦ c * (τ - t) + g (x + (τ - t) • vec1 v)) '' Icc t T) := by
    intro β hβ
    rw [strategyPayoff_def]
    have hset : {r | ∃ u, IsControlOn U t T u ∧
        r = playerCost (fun _ _ _ _ ↦ vec1 v) g c t T x u (β u)} =
        {sInf ((fun τ ↦ c * (τ - t) + g (x + (τ - t) • vec1 v)) '' Icc t T)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu, hr⟩ ↦
          hr.trans (hpc_eq u (β u) hu ((isNonanticipative_iff.mp hβ).1 u hu)),
        fun hr ↦ ⟨_, isControlOn_const rfl,
          hr.trans (hpc_eq _ _ (isControlOn_const rfl)
            ((isNonanticipative_iff.mp hβ).1 _ (isControlOn_const rfl))).symm⟩⟩
    rw [hset, csSup_singleton]
  rw [valueFun_def]
  have hset : {r | ∃ β, IsNonanticipative U D t T β ∧
      r = strategyPayoff (fun _ _ _ _ ↦ vec1 v) U g c t T x β} =
      {sInf ((fun τ ↦ c * (τ - t) + g (x + (τ - t) • vec1 v)) '' Icc t T)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨β, hβ, hr⟩ ↦ hr.trans (hsp_eq β hβ),
      fun hr ↦ ⟨_, isNonanticipative_const rfl,
        hr.trans (hsp_eq _ (isNonanticipative_const rfl)).symm⟩⟩
  rw [hset, csInf_singleton]

end CommonHelpers

/-! ### Section 1: Erratum 1 (`sec5_e_accurate.tex`, `\label{theorem_viscosity_sol_hjiPde}`) -/

section Theorem1Counterexamples

/-- Counterexample 1a (`theorem_viscosity_sol_hjiPde`): even for autonomous zero dynamics `f ≡ 0`
and zero cost `g ≡ 0` with `T = 1` and `ε₂ = 1`, `\overline{V}` equals `0` everywhere and therefore
fails the global backward viscosity **supersolution** inequality of
`∂_t w + min ε₂ (H + ε₂) = 0` at obstacle contact `\overline{V} = g` (where the test function
`φ ≡ 0` gives `0 + min 1 1 = 1 > 0`). -/
theorem upperValueFun_not_isBackwardHJSupersolutionOn_min :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 0
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    IsGameDynamics f U D 0 1 |0| 0 ∧ IsAutonomousGame f ∧ IsTargetCost g 0 ∧
      ¬ TauCeti.PDE.IsBackwardHJSupersolutionOn
        (fun t x _ p ↦ min 1 (hamiltonian f U D t x p + 1))
        (Ioo 0 1) Set.univ (fun t x ↦ upperValueFun f U D g 1 t 1 x) := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have hf := isGameDynamics_constField 0 0 1 zero_le_one
  have haut : IsAutonomousGame f := by rw [isAutonomousGame_iff]; intro _ _ _ _ _; rfl
  have hg : IsTargetCost g 0 := isTargetCost_zero
  refine ⟨hf, haut, hg, fun hsup ↦ ?_⟩
  have hupper_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, upperValueFun f U D g 1 t 1 x = 0 := fun t ht x ↦ by
    rw [upperValueFun_def, singleton_game_valueFun_eq g 1 hf ht x]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by
          rintro _ ⟨τ, hτ, rfl⟩
          dsimp only
          simp only [g, one_mul, add_zero]
          linarith [hτ.1]⟩
        ⟨t, left_mem_Icc.mpr ht.2, by simp [g]⟩
    · exact le_csInf ⟨_, t, left_mem_Icc.mpr ht.2, rfl⟩
        (by
          rintro _ ⟨τ, hτ, rfl⟩
          dsimp only
          simp only [g, one_mul, add_zero]
          linarith [hτ.1])
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (1 / 2, 0) := contDiffAt_const
  have htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo 0 1) Set.univ
      (fun t x ↦ upperValueFun f U D g 1 t 1 x) φ (1 / 2) 0 := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, trivial,
      (hupper_eq (1 / 2) ⟨by norm_num, by norm_num⟩ 0), ?_⟩
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
      isOpen_Ioo.prod isOpen_univ
    exact Filter.mem_of_superset (nhdsWithin_le_nhds <|
      hopen.mem_nhds ⟨⟨by norm_num, by norm_num⟩, trivial⟩)
      fun q hq ↦ by
        rcases hq with ⟨ht, _⟩
        change φ q.1 q.2 ≤ upperValueFun f U D g 1 q.1 1 q.2
        rw [hupper_eq q.1 (Ioo_subset_Icc_self ht) q.2]
  have hineq := (TauCeti.PDE.isBackwardHJSupersolutionOn_iff.mp hsup) (1 / 2) 0 φ hφ htouch
  have hd : deriv (fun r ↦ φ r 0) (1 / 2) = 0 := deriv_const _ _
  rw [hd, hamiltonian_constField] at hineq
  norm_num at hineq

/-- Counterexample 1b (`theorem_viscosity_sol_hjiPde`, interior): for autonomous `f ≡ 1`,
`g(x) = clampBound 2 (x 0 / 2)`, `T = 2`, `ε₂ = 1`, inside the strict sub-obstacle open set
`{1 < t < 2, |x₀| < 1}`, `\underline{V}(t, x) = x₀ / 2 - (2 - t) / 2 < g(x)`, yet `\underline{V}`
has `∂_t \underline{V} + min (-1) (H - 1) = 1 / 2 + min (-1) (1 / 2 - 1) = -1 / 2 < 0` and thus
fails the backward **subsolution** condition of `∂_t w + min (-ε₂) (H - ε₂) = 0`. -/
theorem lowerValueFun_not_isBackwardHJSubsolutionOn_min_strict :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 2 (x 0 / 2)
    IsGameDynamics f U D 0 2 |1| 0 ∧ IsAutonomousGame f ∧ IsTargetCost g (max 2 |(1 / 2 : ℝ)|) ∧
      ∃ t ∈ Ioo (0 : ℝ) 2, ∃ x : EuclideanSpace ℝ (Fin 1),
        lowerValueFun f U D g 1 t 2 x < g x ∧
        ¬ TauCeti.PDE.IsBackwardHJSubsolutionOn
          (fun t x _ p ↦ min (-1) (hamiltonian f U D t x p - 1))
          (Ioo 0 2) Set.univ (fun t x ↦ lowerValueFun f U D g 1 t 2 x) := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 1
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 2 (x 0 / 2)
  have hf := isGameDynamics_constField 1 0 2 (by norm_num)
  have haut : IsAutonomousGame f := by rw [isAutonomousGame_iff]; intro _ _ _ _ _; rfl
  have hg : IsTargetCost g (max 2 |(1 / 2 : ℝ)|) := by
    simpa [g, div_eq_inv_mul] using isTargetCost_clamp_linear 2 (1 / 2) (by norm_num)
  have hlower_eq : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| < 1 →
      lowerValueFun f U D g 1 t 2 x = x 0 / 2 - (2 - t) / 2 := fun t ht x hx ↦ by
    rw [lowerValueFun_def, singleton_game_valueFun_eq g (-1) hf ⟨by linarith [ht.1], ht.2⟩ x]
    have heval : ∀ τ ∈ Icc t 2,
        (-1 : ℝ) * (τ - t) + g (x + (τ - t) • vec1 1) = x 0 / 2 - (τ - t) / 2 := fun τ hτ ↦ by
      have hxτ : |(x 0 + (τ - t)) / 2| ≤ 2 := by
        rw [abs_le]
        have h1 := abs_lt.mp hx
        constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2]
      have hcoord : (x + (τ - t) • vec1 1) 0 = x 0 + (τ - t) := by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [g]
      rw [hcoord, clampBound_eq_self_of_abs_le hxτ]
      ring
    refine le_antisymm ?_ ?_
    · have hmem : (-1 : ℝ) * (2 - t) + g (x + (2 - t) • vec1 1) ∈
          (fun τ ↦ -1 * (τ - t) + g (x + (τ - t) • vec1 1)) '' Icc t 2 :=
        ⟨2, ⟨ht.2, le_rfl⟩, rfl⟩
      have hle := csInf_le ⟨x 0 / 2 - (2 - t) / 2, by
          rintro _ ⟨τ, hτ, rfl⟩
          dsimp only
          rw [heval τ hτ]
          linarith [hτ.2]⟩ hmem
      exact hle.trans_eq (heval 2 ⟨ht.2, le_rfl⟩)
    · refine le_csInf ⟨_, t, left_mem_Icc.mpr ht.2, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      dsimp only
      rw [heval τ hτ]
      linarith [hτ.2]
  refine ⟨hf, haut, hg, 3 / 2, ⟨by norm_num, by norm_num⟩, 0, ?_, fun hsub ↦ ?_⟩
  · rw [hlower_eq (3 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)]
    have hcl0 : clampBound 2 ((0 : EuclideanSpace ℝ (Fin 1)) 0 / 2) = 0 := by
      simpa using clampBound_eq_self_of_abs_le (B := 2) (v := (0 : EuclideanSpace ℝ (Fin 1)) 0 / 2)
        (by simp)
    dsimp only [g]
    rw [hcl0]
    norm_num
  · let φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ x 0 / 2 - (2 - t) / 2
    have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (3 / 2, 0) :=
      ((contDiff_coord0.div_const 2).sub
        ((contDiff_const.sub contDiff_fst).div_const 2)).contDiffAt
    have htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo 0 2) Set.univ
        (fun t x ↦ lowerValueFun f U D g 1 t 2 x) φ (3 / 2) 0 := by
      rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
      refine ⟨⟨by norm_num, by norm_num⟩, trivial,
        (hlower_eq (3 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)).trans (by simp [φ]), ?_⟩
      exact Filter.mem_of_superset
        (mem_nhdsWithin_Ioo_prod_abs_lt (a := 1) (b := 2) ⟨by norm_num, by norm_num⟩ zero_lt_one _)
        fun q hq ↦ by
          rcases hq with ⟨ht, hx⟩
          change lowerValueFun f U D g 1 q.1 2 q.2 ≤ φ q.1 q.2
          exact (hlower_eq q.1 (Ioo_subset_Icc_self ht) q.2 hx).le
    have hineq := (TauCeti.PDE.isBackwardHJSubsolutionOn_iff.mp hsub) (3 / 2) 0 φ hφ htouch
    have hdt : deriv (fun r ↦ φ r 0) (3 / 2) = 1 / 2 := by
      have heq : (fun r : ℝ ↦ φ r 0) = fun r ↦ -(1 : ℝ) + (1 / 2) * r := by
        ext r; simp [φ]; ring
      rw [heq]
      exact (hasDerivAt_const_add_linear (-1) (1 / 2) (3 / 2)).deriv
    have hgrad : gradient (φ (3 / 2)) 0 = vec1 (1 / 2) := by
      have heq : φ (3 / 2) = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * y 0 + (-1 / 4) := by
        ext y; simp [φ]; ring
      rw [heq]
      exact (hasGradientAt_linear1 (1 / 2) (-1 / 4) 0).gradient
    rw [hdt, hamiltonian_constField, hgrad] at hineq
    simp only [vec1_apply] at hineq
    norm_num at hineq

/-- Counterexample 1c (`theorem_viscosity_sol_hjiPde`, obstacle contact): even at points of
obstacle contact `\underline{V} = g` (where `f ≡ -2, g(x) = clampBound 2 (-x 0), T = 2, ε₂ = 1`),
`g(x) = \underline{V}(t, x)` is smooth with `H(t, x, ∇_x g) = 2`, so testing with `φ(t, x) = g(x)`
yields `∂_t φ + min (-ε₂) (H - ε₂) = 0 + min (-1) (2 - 1) = -1 < 0`, violating the subsolution
condition. -/
theorem lowerValueFun_not_isBackwardHJSubsolutionOn_min_contact :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 (-2)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 2 (-x 0)
    IsGameDynamics f U D 0 2 |-2| 0 ∧ IsAutonomousGame f ∧ IsTargetCost g (max 2 |(-1 : ℝ)|) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ 1 →
        lowerValueFun f U D g 1 t 2 x = g x) ∧
      ¬ TauCeti.PDE.IsBackwardHJSubsolutionOn
        (fun t x _ p ↦ min (-1) (hamiltonian f U D t x p - 1))
        (Ioo 0 2) Set.univ (fun t x ↦ lowerValueFun f U D g 1 t 2 x) := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 (-2)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 2 (-x 0)
  have hf := isGameDynamics_constField (-2) 0 2 (by norm_num)
  have haut : IsAutonomousGame f := by rw [isAutonomousGame_iff]; intro _ _ _ _ _; rfl
  have hg : IsTargetCost g (max 2 |(-1 : ℝ)|) := by
    simpa [g] using isTargetCost_clamp_linear 2 (-1) (by norm_num)
  have hlower_eq : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ 1 →
      lowerValueFun f U D g 1 t 2 x = g x := fun t ht x hx ↦ by
    rw [lowerValueFun_def]
    refine le_antisymm (valueFun_le_target hf hg (-1) ⟨by linarith [ht.1], ht.2⟩ x) ?_
    rw [singleton_game_valueFun_eq g (-1) hf ⟨by linarith [ht.1], ht.2⟩ x]
    refine le_csInf ⟨_, t, left_mem_Icc.mpr ht.2, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hx_le : |x 0| ≤ 2 := hx.trans (by norm_num)
    have h1 := abs_le.mp hx
    have hxneg : |-x 0| ≤ 2 := by simpa [abs_neg] using hx_le
    have hcl_x : g x = -x 0 := clampBound_eq_self_of_abs_le hxneg
    have hcoord : (x + (τ - t) • vec1 (-2)) 0 = x 0 - 2 * (τ - t) := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    dsimp only
    rw [hcl_x]
    dsimp only [g]
    rw [hcoord]
    by_cases hbd : -(x 0 - 2 * (τ - t)) ≤ 2
    · have hge2 : -2 ≤ -(x 0 - 2 * (τ - t)) := by linarith [h1.2, hτ.1]
      rw [clampBound_eq_self_of_abs_le (abs_le.mpr ⟨hge2, hbd⟩)]
      linarith [hτ.1]
    · have hgt2 : 2 < -(x 0 - 2 * (τ - t)) := lt_of_not_ge hbd
      have hmin : min 2 (-(x 0 - 2 * (τ - t))) = 2 := min_eq_left hgt2.le
      rw [clampBound_def, hmin, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
      linarith [h1.1, hτ.2, ht.1]
  refine ⟨hf, haut, hg, hlower_eq, fun hsub ↦ ?_⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -(x 0)
  have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (3 / 2, 0) :=
    contDiff_coord0.neg.contDiffAt
  have htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo 0 2) Set.univ
      (fun t x ↦ lowerValueFun f U D g 1 t 2 x) φ (3 / 2) 0 := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, trivial, ?_, ?_⟩
    · rw [hlower_eq (3 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)]
      have hcl0 : g 0 = 0 := by
        dsimp only [g]; simpa using clampBound_eq_self_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 2)
      rw [hcl0]; simp [φ]
    · exact Filter.mem_of_superset
        (mem_nhdsWithin_Ioo_prod_abs_lt (a := 1) (b := 2) ⟨by norm_num, by norm_num⟩ zero_lt_one _)
        fun q hq ↦ by
          rcases hq with ⟨ht, hx⟩
          change lowerValueFun f U D g 1 q.1 2 q.2 ≤ φ q.1 q.2
          have hx' : |q.2 0| < 1 := hx
          rw [hlower_eq q.1 (Ioo_subset_Icc_self ht) q.2 hx'.le]
          have hcl : g q.2 = -(q.2 0) := by
            dsimp only [g]
            exact clampBound_eq_self_of_abs_le
              (by simpa [abs_neg] using hx'.le.trans (by norm_num : (1 : ℝ) ≤ 2))
          rw [hcl]
  have hineq := (TauCeti.PDE.isBackwardHJSubsolutionOn_iff.mp hsub) (3 / 2) 0 φ hφ htouch
  have hdt : deriv (fun r ↦ φ r 0) (3 / 2) = 0 := deriv_const _ _
  have hgrad : gradient (φ (3 / 2)) 0 = vec1 (-1) := by
    have heq : φ (3 / 2) = fun y : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ) * y 0 + 0 := by
      ext y; simp [φ]
    rw [heq]
    exact (hasGradientAt_linear1 (-1) 0 0).gradient
  rw [hdt, hamiltonian_constField, hgrad] at hineq
  simp only [vec1_apply] at hineq
  norm_num at hineq

end Theorem1Counterexamples

/-! ### Section 2: Erratum 2 (`sec5_e_accurate.tex`, `\eqref{eqn:Vtheta_bnds}`) -/

section VThetaBoundsCounterexamples

/-- Counterexample 2a (`\eqref{eqn:Vtheta_bnds}`): for autonomous zero dynamics `f ≡ 0`, `g ≡ 0`
on `[0, 1] × ℝ`, `ε₁ = 1 / 10`, `ε₂ = 2`, the `C^∞` function `V_θ(t, x) = (3 / 2) * (1 - t)`
satisfies exact boundary loss `0 < 1 / 10` and strict interior PDE loss `3 / 2 < 2` globally, yet
`V_θ(0, 0) = 3 / 2 > 0 = \overline{V}(0, 0)`, contradicting `V_θ ≤ \overline{V}`. -/
theorem vtheta_not_le_upperValueFun_global :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 0
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (3 / 2) * (1 - t)
    IsGameDynamics f U D 0 1 |0| 0 ∧ IsAutonomousGame f ∧ IsTargetCost g 0 ∧
      ContDiff ℝ 1 (Function.uncurry Vθ) ∧
      (∀ x, deepreachBoundaryLoss Vθ g 1 x < 1 / 10) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, deepreachPdeLoss f U D Vθ t x < 2) ∧
      upperValueFun f U D g 2 0 1 0 < Vθ 0 0 := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (3 / 2) * (1 - t)
  have hf := isGameDynamics_constField 0 0 1 zero_le_one
  have haut : IsAutonomousGame f := by rw [isAutonomousGame_iff]; intro _ _ _ _ _; rfl
  have hg : IsTargetCost g 0 := isTargetCost_zero
  have hcd : ContDiff ℝ 1 (Function.uncurry Vθ) :=
    contDiff_const.mul (contDiff_const.sub contDiff_fst)
  refine ⟨hf, haut, hg, hcd, fun x ↦ ?_, fun t _ x ↦ ?_, ?_⟩
  · rw [deepreachBoundaryLoss_def]; norm_num [Vθ, g]
  · rw [deepreachPdeLoss_def]
    have hdt : deriv (fun r ↦ Vθ r x) t = -(3 / 2) := by
      have heq : (fun r : ℝ ↦ Vθ r x) = fun r ↦ (3 / 2 : ℝ) + (-(3 / 2 : ℝ)) * r := by
        ext r; simp [Vθ]; ring
      rw [heq]
      exact (hasDerivAt_const_add_linear (3 / 2) (-(3 / 2)) t).deriv
    have hgr : gradient (Vθ t) x = 0 := gradient_const _ _
    rw [hdt, hamiltonian_constField, hgr]
    norm_num
  · have hup_eq : upperValueFun f U D g 2 0 1 0 = 0 := by
      rw [upperValueFun_def, singleton_game_valueFun_eq g 2 hf (left_mem_Icc.mpr zero_le_one) 0]
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, by
            rintro _ ⟨τ, hτ, rfl⟩
            dsimp only
            simp only [g, add_zero, sub_zero]
            linarith [hτ.1]⟩
          ⟨0, left_mem_Icc.mpr zero_le_one, by simp [g]⟩
      · exact le_csInf ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
          (by rintro _ ⟨τ, hτ, rfl⟩; dsimp only; simp only [g, add_zero, sub_zero]; linarith [hτ.1])
    rw [hup_eq]
    norm_num [Vθ]

/-- Counterexample 2b (`\eqref{eqn:Vtheta_bnds}`): for autonomous drift `f ≡ 1`, target
`g(x) = 2 * Real.arctan (x 0)` on `[0, 1] × ℝ`, `ε₁ = 1 / 10`, `ε₂ = 1`, the `C^∞` candidate
`V_θ(t, x) = 2 * Real.arctan (x 0) - (1 / 2) * (1 - t)` satisfies boundary loss `0 < 1 / 10` and
strict interior PDE loss `1 / 2 < 1` globally, yet `V_θ(0, 0) = -1 / 2 < 0 = \underline{V}(0, 0)`,
contradicting `\underline{V} ≤ V_θ`. -/
theorem lowerValueFun_not_le_vtheta_global :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.arctan (x 0)
    let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t x ↦ 2 * Real.arctan (x 0) - (1 / 2) * (1 - t)
    IsGameDynamics f U D 0 1 |1| 0 ∧ IsAutonomousGame f ∧ IsTargetCost g (Real.pi + 2) ∧
      ContDiff ℝ 1 (Function.uncurry Vθ) ∧
      (∀ x, deepreachBoundaryLoss Vθ g 1 x < 1 / 10) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, deepreachPdeLoss f U D Vθ t x < 1) ∧
      Vθ 0 0 < lowerValueFun f U D g 1 0 1 0 := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ vec1 1
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.arctan (x 0)
  let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ 2 * Real.arctan (x 0) - (1 / 2) * (1 - t)
  have hf := isGameDynamics_constField 1 0 1 zero_le_one
  have haut : IsAutonomousGame f := by rw [isAutonomousGame_iff]; intro _ _ _ _ _; rfl
  have hg : IsTargetCost g (Real.pi + 2) := by
    rw [isTargetCost_iff]
    refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : |Real.arctan (x 0)| ≤ Real.pi / 2 :=
        (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      dsimp only [g]
      rw [abs_mul, abs_two]
      linarith
    · have h_lip : |Real.arctan (x 0) - Real.arctan (y 0)| ≤ |x 0 - y 0| := by
        rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hgt
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
            (fun r ↦ (1 : ℝ) / (1 + r ^ 2)) hlt Real.continuous_arctan.continuousOn
            (fun r _ ↦ by simpa using (hasDerivAt_id r).arctan)
          have hinv_le : (1 : ℝ) / (1 + ξ ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [sq_nonneg ξ]
          have harc : Real.arctan (y 0) - Real.arctan (x 0) =
              ((1 : ℝ) / (1 + ξ ^ 2)) * (y 0 - x 0) :=
            (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
          rw [abs_sub_comm (Real.arctan (x 0)), abs_sub_comm (x 0), harc, abs_mul,
            abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (abs_nonneg _) hinv_le
        · rw [heq]; simp
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
            (fun r ↦ (1 : ℝ) / (1 + r ^ 2)) hgt Real.continuous_arctan.continuousOn
            (fun r _ ↦ by simpa using (hasDerivAt_id r).arctan)
          have hinv_le : (1 : ℝ) / (1 + ξ ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [sq_nonneg ξ]
          have harc : Real.arctan (x 0) - Real.arctan (y 0) =
              ((1 : ℝ) / (1 + ξ ^ 2)) * (x 0 - y 0) :=
            (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
          rw [harc, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (abs_nonneg _) hinv_le
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        have h := PiLp.norm_apply_le (x - y) 0
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using h
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_two]
      have h2 : 2 * |x 0 - y 0| ≤ (Real.pi + 2) * ‖x - y‖ := by
        calc 2 * |x 0 - y 0| ≤ 2 * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord (by norm_num)
          _ ≤ (Real.pi + 2) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (norm_nonneg _)
      linarith
  have hcd : ContDiff ℝ 1 (Function.uncurry Vθ) :=
    (contDiff_const.mul contDiff_coord0.arctan).sub
      (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  refine ⟨hf, haut, hg, hcd, fun x ↦ ?_, fun t _ x ↦ ?_, ?_⟩
  · rw [deepreachBoundaryLoss_def]; norm_num [Vθ, g]
  · rw [deepreachPdeLoss_def]
    have hdt : deriv (fun r ↦ Vθ r x) t = 1 / 2 := by
      have heq : (fun r : ℝ ↦ Vθ r x) =
          fun r ↦ (2 * Real.arctan (x 0) - 1 / 2) + (1 / 2) * r := by
        ext r; simp [Vθ]; ring
      rw [heq]
      exact (hasDerivAt_const_add_linear _ (1 / 2) t).deriv
    have hgrad_pos : 0 ≤ (gradient (Vθ t) x) 0 := by
      have hg_x : HasGradientAt (Vθ t) (vec1 (2 / (1 + (x 0) ^ 2))) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap) x :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
        have harc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.arctan (y 0))
            ((2 * (1 + (x 0) ^ 2)⁻¹) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                (PiLp.continuousLinearEquiv 2 ℝ
                  (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap)) x := by
          have ha := hproj.arctan
          have hsmul : (2 : ℝ) • ((1 / (1 + (x 0) ^ 2)) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                (PiLp.continuousLinearEquiv 2 ℝ
                  (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap)) =
              (2 * (1 + (x 0) ^ 2)⁻¹) •
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                  (PiLp.continuousLinearEquiv 2 ℝ
                    (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap) := by
            rw [smul_smul, one_div]
          rw [← hsmul]
          exact ha.const_mul 2
        have hlin : (toDual ℝ (EuclideanSpace ℝ (Fin 1))) (vec1 (2 / (1 + (x 0) ^ 2))) =
            (2 * (1 + (x 0) ^ 2)⁻¹) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
                (PiLp.continuousLinearEquiv 2 ℝ
                  (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap) := by
          ext y
          change ⟪vec1 (2 / (1 + (x 0) ^ 2)), y⟫_ℝ = _
          rw [inner_vec1]
          simp [div_eq_mul_inv, mul_assoc]
        have heq : Vθ t = fun y : EuclideanSpace ℝ (Fin 1) ↦
            2 * Real.arctan (y 0) + (-(1 / 2 * (1 - t))) := by
          ext y; simp [Vθ, sub_eq_add_neg]
        rw [heq, hlin]
        exact harc.add_const (-(1 / 2 * (1 - t)))
      rw [hg_x.gradient, vec1_apply]
      positivity
    rw [hdt, hamiltonian_constField, one_mul, min_eq_left hgrad_pos]
    norm_num
  · have hlow_eq : lowerValueFun f U D g 1 0 1 0 = 0 := by
      rw [lowerValueFun_def, singleton_game_valueFun_eq g (-1) hf (left_mem_Icc.mpr zero_le_one) 0]
      have hge_zero : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ -1 * (τ - 0) + g (0 + (τ - 0) • vec1 1) := by
        intro τ hτ
        have hcoord : (0 + (τ - 0) • vec1 1) 0 = τ := by
          simp [PiLp.smul_apply, smul_eq_mul]
        dsimp only [g]
        rw [hcoord, sub_zero]
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
        · simp
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
            (fun r ↦ (1 : ℝ) / (1 + r ^ 2)) hτ_pos Real.continuous_arctan.continuousOn
            (fun r _ ↦ by simpa using (hasDerivAt_id r).arctan)
          have hξ_le : 1 + ξ ^ 2 ≤ 2 := by nlinarith [hξ.1, hξ.2, hτ.2]
          have hder_ge : (1 / 2 : ℝ) ≤ 1 / (1 + ξ ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          have harc_ge : (Real.arctan τ - Real.arctan 0) / (τ - 0) = 1 / (1 + ξ ^ 2) :=
            hslope.symm
          rw [Real.arctan_zero, sub_zero, sub_zero, div_eq_iff hτ_pos.ne'] at harc_ge
          nlinarith
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact hge_zero τ hτ⟩
          ⟨0, left_mem_Icc.mpr zero_le_one, by simp [g]⟩
      · exact le_csInf ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
          (by rintro _ ⟨τ, hτ, rfl⟩; exact hge_zero τ hτ)
    rw [hlow_eq]
    norm_num [Vθ]

end VThetaBoundsCounterexamples

/-! ### Section 3: Erratum 3 (`lemma_value_func_monotonic` and `\eqref{eq_hjb_Pde_star}`) -/

section NonautonomousCounterexamples

/-- Non-autonomous 1D drift `f(t, x, u, d) = 3 - 3 * t` used in Erratum 3 counterexamples. -/
@[expose]
noncomputable def quadDriftDyn : ℝ → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun t _ _ _ ↦ vec1 (3 - 3 * t)

private lemma isGameDynamics_quadDriftDyn :
    IsGameDynamics quadDriftDyn ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) 0 2 3 0 := by
  rw [isGameDynamics_iff]
  refine ⟨by norm_num, le_rfl, by norm_num, isCompact_singleton, singleton_nonempty 0,
    isCompact_singleton, singleton_nonempty 0, ?_, ?_, ?_⟩
  · have heq : (fun q : (ℝ × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        quadDriftDyn q.1.1 q.1.2 q.2.1 q.2.2) =
        fun q ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 3 - 3 * q.1.1) := rfl
    rw [heq]
    have hcont : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 3 - 3 * q.1.1)) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_const.sub
          (continuous_const.mul (continuous_fst.comp continuous_fst)))
    exact hcont.continuousOn
  · intro t ht _ _ _ _ _
    dsimp only [quadDriftDyn]
    rw [norm_vec1, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · intro _ _ _ _ _ _ _; simp [quadDriftDyn]

private lemma caratheodoryTraj_quadDriftDyn {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 2)
    (hb : b ∈ Icc (0 : ℝ) 2) (hab : a ≤ b)
    {u d : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsControlOn ({(0 : EuclideanSpace ℝ (Fin 1))}) a b u)
    (hd : IsDisturbanceOn ({(0 : EuclideanSpace ℝ (Fin 1))}) a b d)
    (x₀ : EuclideanSpace ℝ (Fin 1)) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    caratheodoryTraj quadDriftDyn a x₀ u d b τ =
      x₀ + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * a - 3 / 2 * a ^ 2)) • vec1 1 := by
  have hf_ab := isGameDynamics_quadDriftDyn.mono_interval ha hb hab
  let sol : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ x₀ + ((3 * r - 3 / 2 * r ^ 2) - (3 * a - 3 / 2 * a ^ 2)) • vec1 1
  have hsol : IsCaratheodorySol quadDriftDyn a b x₀ u d sol := by
    rw [isCaratheodorySol_iff]
    refine ⟨Continuous.continuousOn (by fun_prop), fun s _ ↦ ?_⟩
    have hvec : ∀ r : ℝ, quadDriftDyn r (sol r) (u r) (d r) = (3 - 3 * r) • vec1 1 := fun r ↦ by
      ext i; simp [quadDriftDyn]
    have heq_fn : (fun r ↦ quadDriftDyn r (sol r) (u r) (d r)) =
        fun r ↦ (3 - 3 * r) • vec1 1 := funext hvec
    rw [heq_fn, intervalIntegral.integral_smul_const]
    have hint : ∫ r in a..s, (3 - 3 * r) =
        (3 * s - 3 / 2 * s ^ 2) - (3 * a - 3 / 2 * a ^ 2) := by
      have hderiv : ∀ r ∈ uIcc a s,
          HasDerivAt (fun z : ℝ ↦ 3 * z - 3 / 2 * z ^ 2) (3 - 3 * r) r :=
        fun r _ ↦ by
          have h1 : HasDerivAt (fun z : ℝ ↦ 3 * z) 3 r := by
            simpa using (hasDerivAt_id r).const_mul 3
          have h2 : HasDerivAt (fun z : ℝ ↦ 3 / 2 * z ^ 2) (3 / 2 * (2 * r)) r := by
            simpa using ((hasDerivAt_id r).pow 2).const_mul (3 / 2)
          exact (h1.sub h2).congr_deriv (by ring)
      have hcont : ContinuousOn (fun r : ℝ ↦ 3 - 3 * r) (uIcc a s) := by fun_prop
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hint]
  exact caratheodoryTraj_eq_of_isCaratheodorySol hf_ab hu hd hsol hτ

private lemma quadDriftDyn_valueFun_eq (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    valueFun quadDriftDyn ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) g c t 2 x =
      sInf ((fun τ ↦ c * (τ - t) +
        g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  have htraj : ∀ u d, IsControlOn U t 2 u → IsDisturbanceOn D t 2 d → ∀ τ ∈ Icc t 2,
      trajCost quadDriftDyn g c t 2 x u d τ =
        c * (τ - t) + g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1) :=
    fun u d hu hd τ hτ ↦ by
      rw [trajCost_def, caratheodoryTraj_quadDriftDyn ht (right_mem_Icc.mpr (by norm_num))
        ht.2 hu hd x hτ]
  have hpc : ∀ u d, IsControlOn U t 2 u → IsDisturbanceOn D t 2 d →
      playerCost quadDriftDyn g c t 2 x u d =
        sInf ((fun τ ↦ c * (τ - t) +
          g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2) :=
    fun u d hu hd ↦ by
      rw [playerCost_def]
      congr 1
      ext r
      simp only [Set.mem_image]
      exact ⟨fun ⟨τ, hτ, hr⟩ ↦ ⟨τ, hτ, by rw [← hr, htraj u d hu hd τ hτ]⟩,
        fun ⟨τ, hτ, hr⟩ ↦ ⟨τ, hτ, by rw [← hr, htraj u d hu hd τ hτ]⟩⟩
  have hsp : ∀ β, IsNonanticipative U D t 2 β →
      strategyPayoff quadDriftDyn U g c t 2 x β =
        sInf ((fun τ ↦ c * (τ - t) +
          g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2) :=
    fun β hβ ↦ by
      rw [strategyPayoff_def]
      have hset : {r | ∃ u, IsControlOn U t 2 u ∧
          r = playerCost quadDriftDyn g c t 2 x u (β u)} =
          {sInf ((fun τ ↦ c * (τ - t) +
            g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2)} :=
        by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨u, hu, hr⟩ ↦ hr.trans (hpc u (β u) hu ((isNonanticipative_iff.mp hβ).1 u hu)),
            fun hr ↦ ⟨_, isControlOn_const rfl,
              hr.trans (hpc _ _ (isControlOn_const rfl)
                ((isNonanticipative_iff.mp hβ).1 _ (isControlOn_const rfl))).symm⟩⟩
      rw [hset, csSup_singleton]
  rw [valueFun_def]
  have hset : {r | ∃ β, IsNonanticipative U D t 2 β ∧
      r = strategyPayoff quadDriftDyn U g c t 2 x β} =
      {sInf ((fun τ ↦ c * (τ - t) +
        g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨β, hβ, hr⟩ ↦ hr.trans (hsp β hβ),
      fun hr ↦ ⟨_, isNonanticipative_const rfl,
        hr.trans (hsp _ (isNonanticipative_const rfl)).symm⟩⟩
  rw [hset, csInf_singleton]

private lemma hamiltonian_quadDriftDyn (t : ℝ) (x p : EuclideanSpace ℝ (Fin 1)) :
    hamiltonian quadDriftDyn ({(0 : EuclideanSpace ℝ (Fin 1))})
      ({(0 : EuclideanSpace ℝ (Fin 1))}) t x p = (3 - 3 * t) * p 0 := by
  rw [hamiltonian_def, Set.image_singleton, Set.image_singleton, csInf_singleton, csSup_singleton,
    inner_vec1]
  simp [quadDriftDyn]

/-- Counterexample 3a (`lemma_value_func_monotonic`): without `IsAutonomousGame f`, the
monotonicity inequality `V(t, x) ≤ V(t + σ, x) + ∫_t^{t+σ} ε ds` fails for
`f(t) = 3 - 3 * t` on `[0, 2]`, `U = D = {0}`, `g(x) = clampBound 4 (x 0)`, `ε = 1 / 4` at
`t = 0, σ = 1, x = 0` (`V(0, 0) = 0 > -1 ≥ V(1, 0) + ∫_0^1 (1 / 4) ds`). -/
theorem valueFun_not_mono_time_nonautonomous :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
    IsGameDynamics quadDriftDyn U D 0 2 3 0 ∧ IsTargetCost g (max 4 |1|) ∧
      valueFun quadDriftDyn U D g (1 / 4) 1 2 0 + ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) <
        valueFun quadDriftDyn U D g (1 / 4) 0 2 0 := by
  dsimp only
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
  have hf := isGameDynamics_quadDriftDyn
  have hg : IsTargetCost g (max 4 |1|) := by
    simpa [g] using isTargetCost_clamp_linear 4 1 (by norm_num)
  have hV0_ge : 0 ≤ valueFun quadDriftDyn U D g (1 / 4) 0 2 0 := by
    rw [quadDriftDyn_valueFun_eq g (1 / 4) (left_mem_Icc.mpr (by norm_num)) 0]
    refine le_csInf ⟨_, 0, left_mem_Icc.mpr (by norm_num), rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    dsimp only [g]
    have hcoord : ((0 : EuclideanSpace ℝ (Fin 1)) +
        ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 0 - 3 / 2 * (0 : ℝ) ^ 2)) • vec1 1) 0 =
        3 / 2 * τ * (2 - τ) := by
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, vec1_apply]; ring
    rw [sub_zero, hcoord]
    have hnonneg : 0 ≤ 3 / 2 * τ * (2 - τ) := by nlinarith [hτ.1, hτ.2]
    have hg_nn : 0 ≤ clampBound 4 (3 / 2 * τ * (2 - τ)) := by
      rw [clampBound_def]
      exact le_max_of_le_right (le_min (by norm_num) hnonneg)
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hτ.1]
  have hV1_le : valueFun quadDriftDyn U D g (1 / 4) 1 2 0 ≤ -(5 / 4) := by
    rw [quadDriftDyn_valueFun_eq g (1 / 4) ⟨by norm_num, by norm_num⟩ 0]
    have hmem : (1 / 4 : ℝ) * (2 - 1) +
        g (0 + ((3 * 2 - 3 / 2 * (2 : ℝ) ^ 2) - (3 * 1 - 3 / 2 * (1 : ℝ) ^ 2)) • vec1 1) ∈
        (fun τ ↦ (1 / 4 : ℝ) * (τ - 1) +
          g (0 + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 1 - 3 / 2 * (1 : ℝ) ^ 2)) • vec1 1)) ''
          Icc 1 2 :=
      ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hbdd : BddBelow ((fun τ ↦ (1 / 4 : ℝ) * (τ - 1) +
        g (0 + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 1 - 3 / 2 * (1 : ℝ) ^ 2)) • vec1 1)) ''
        Icc 1 2) := by
      refine ⟨-4, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      have h1 : -4 ≤ g (0 + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 1 - 3 / 2 * (1 : ℝ) ^ 2)) • vec1 1) :=
        (abs_le.mp (abs_clampBound_le (by norm_num : (0 : ℝ) ≤ 4) _)).1
      linarith [hτ.1]
    have hle := csInf_le hbdd hmem
    have hcoord2 : ((0 : EuclideanSpace ℝ (Fin 1)) +
        ((3 * 2 - 3 / 2 * (2 : ℝ) ^ 2) - (3 * 1 - 3 / 2 * (1 : ℝ) ^ 2)) • vec1 1) 0 =
        -(3 / 2) := by
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, vec1_apply]; norm_num
    have hcl : clampBound 4 (-(3 / 2 : ℝ)) = -(3 / 2) :=
      clampBound_eq_self_of_abs_le (by norm_num)
    dsimp only [g] at hle
    rw [hcoord2, hcl] at hle
    linarith
  have hint : ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) = 1 / 4 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num
  refine ⟨hf, hg, ?_⟩
  rw [hint]
  linarith

/-- Counterexample 3b (`\eqref{eq_hjb_Pde_star}`): for the non-autonomous dynamics `quadDriftDyn`,
`valueFunStar` satisfies `valueFunStar(t, x) = x 0 - (3 / 2) * t * (2 - t)` on
`[0, 2] × {|x 0| ≤ 1}` and therefore violates `\eqref{eq_hjb_Pde_star}` (`∂_t V^* + min 0 H = 0`):
at `(1 / 2, 0)`, `∂_t V^* = -3 / 2` and `min 0 H = 0`. -/
theorem valueFunStar_not_isBackwardHJSolutionOn_nonautonomous :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
    IsGameDynamics quadDriftDyn U D 0 2 3 0 ∧ IsTargetCost g (max 4 |1|) ∧
      ¬ TauCeti.PDE.IsBackwardHJSolutionOn
        (fun t x _ p ↦ min 0 (hamiltonian quadDriftDyn U D t x p))
        (Ioo 0 2) Set.univ (fun t x ↦ valueFunStar quadDriftDyn U D g t 2 x) := by
  dsimp only
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
  have hf := isGameDynamics_quadDriftDyn
  have hg : IsTargetCost g (max 4 |1|) := by
    simpa [g] using isTargetCost_clamp_linear 4 1 (by norm_num)
  have hstar_eq : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ 1 →
      valueFunStar quadDriftDyn U D g t 2 x = x 0 - 3 / 2 * t * (2 - t) := fun t ht x hx ↦ by
    rw [valueFunStar_def, quadDriftDyn_valueFun_eq g 0 ht x]
    have hpoly_nn : ∀ τ ∈ Icc (0 : ℝ) 2, 0 ≤ 3 * τ - 3 / 2 * τ ^ 2 := fun τ hτ ↦ by
      have heq : 3 * τ - 3 / 2 * τ ^ 2 = 3 / 2 * τ * (2 - τ) := by ring
      rw [heq]; nlinarith [hτ.1, hτ.2]
    have hx_bd : |x 0 - 3 / 2 * t * (2 - t)| ≤ 4 := by
      have h1 := abs_le.mp hx
      have ht_nn : 0 ≤ 3 / 2 * t * (2 - t) := by nlinarith [ht.1, ht.2]
      have ht_le : 3 / 2 * t * (2 - t) ≤ 3 / 2 := by
        have hsq : 3 / 2 - 3 / 2 * t * (2 - t) = 3 / 2 * (t - 1) ^ 2 := by ring
        nlinarith [sq_nonneg (t - 1)]
      rw [abs_le]; constructor <;> linarith
    have hcoord2 : (x + ((3 * 2 - 3 / 2 * (2 : ℝ) ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1) 0 =
        x 0 - 3 / 2 * t * (2 - t) := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hg2 : g (x + ((3 * 2 - 3 / 2 * (2 : ℝ) ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1) =
        x 0 - 3 / 2 * t * (2 - t) := by
      dsimp only [g]
      rw [hcoord2]
      exact clampBound_eq_self_of_abs_le hx_bd
    have hlower : ∀ τ ∈ Icc t 2,
        x 0 - 3 / 2 * t * (2 - t) ≤
          0 * (τ - t) + g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1) :=
      fun τ hτ ↦ by
        have hτ02 : τ ∈ Icc (0 : ℝ) 2 := ⟨ht.1.trans hτ.1, hτ.2⟩
        have hcoord : (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1) 0 =
            x 0 - 3 / 2 * t * (2 - t) + (3 * τ - 3 / 2 * τ ^ 2) := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hmono : clampBound 4 (x 0 - 3 / 2 * t * (2 - t)) ≤
            clampBound 4 (x 0 - 3 / 2 * t * (2 - t) + (3 * τ - 3 / 2 * τ ^ 2)) := by
          have hp := hpoly_nn τ hτ02
          rw [clampBound_def, clampBound_def]
          exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
        rw [zero_mul, zero_add]
        dsimp only [g]
        rw [hcoord]
        rwa [clampBound_eq_self_of_abs_le hx_bd] at hmono
    refine le_antisymm ?_ ?_
    · have hmem : 0 * (2 - t) + g (x + ((3 * 2 - 3 / 2 * (2 : ℝ) ^ 2) -
          (3 * t - 3 / 2 * t ^ 2)) • vec1 1) ∈
          (fun τ ↦ 0 * (τ - t) +
            g (x + ((3 * τ - 3 / 2 * τ ^ 2) - (3 * t - 3 / 2 * t ^ 2)) • vec1 1)) '' Icc t 2 :=
        ⟨2, ⟨ht.2, le_rfl⟩, rfl⟩
      have hle := csInf_le ⟨x 0 - 3 / 2 * t * (2 - t), by rintro _ ⟨τ, hτ, rfl⟩; exact hlower τ hτ⟩
        hmem
      dsimp only at hle
      rwa [zero_mul, zero_add, hg2] at hle
    · refine le_csInf ⟨_, 2, ⟨ht.2, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact hlower τ hτ
  refine ⟨hf, hg, fun hsol ↦ ?_⟩
  have hsub := (TauCeti.PDE.isBackwardHJSolutionOn_iff.mp hsol).1
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ x 0 - 3 / 2 * t * (2 - t)
  have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (1 / 2, 0) :=
    (contDiff_coord0.sub
      ((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst))).contDiffAt
  have htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo 0 2) Set.univ
      (fun t x ↦ valueFunStar quadDriftDyn U D g t 2 x) φ (1 / 2) 0 := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, trivial,
      (hstar_eq (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)).trans (by simp [φ]), ?_⟩
    exact Filter.mem_of_superset
      (mem_nhdsWithin_Ioo_prod_abs_lt (a := 0) (b := 2) ⟨by norm_num, by norm_num⟩ zero_lt_one _)
      fun q hq ↦ by
        rcases hq with ⟨ht, hx⟩
        change valueFunStar quadDriftDyn U D g q.1 2 q.2 ≤ φ q.1 q.2
        exact (hstar_eq q.1 (Ioo_subset_Icc_self ht) q.2 hx.le).le
  have hineq := (TauCeti.PDE.isBackwardHJSubsolutionOn_iff.mp hsub) (1 / 2) 0 φ hφ htouch
  have hdt : deriv (fun r ↦ φ r 0) (1 / 2) = -(3 / 2) := by
    have heq : (fun r : ℝ ↦ φ r 0) = fun r ↦ -3 * r + 3 / 2 * r ^ 2 := by
      ext r; simp [φ]; ring
    rw [heq]
    have h1 : HasDerivAt (fun r : ℝ ↦ -3 * r) (-3) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (-3)
    have h2 : HasDerivAt (fun r : ℝ ↦ 3 / 2 * r ^ 2) (3 / 2 * (2 * (1 / 2))) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).pow 2).const_mul (3 / 2)
    have h12 : HasDerivAt (fun r : ℝ ↦ -3 * r + 3 / 2 * r ^ 2) (-(3 / 2)) (1 / 2) :=
      (h1.add h2).congr_deriv (by norm_num)
    exact h12.deriv
  have hgrad : gradient (φ (1 / 2)) 0 = vec1 1 := by
    have heq : φ (1 / 2) = fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 * y 0 + (-(9 / 8)) := by
      ext y; simp [φ]; ring
    rw [heq]
    exact (hasGradientAt_linear1 1 (-(9 / 8)) 0).gradient
  rw [hdt, hamiltonian_quadDriftDyn, hgrad] at hineq
  simp only [vec1_apply] at hineq
  norm_num at hineq

/-- Counterexample 3c: without `IsAutonomousGame f`, even a `C¹` function `V_θ` on `[0, 2] × Ω`
(`Ω = ball 0 4`) with exact zero boundary loss `deepreachBoundaryLoss = 0` on `Ω` and exact zero
PDE residual `deepreachPdeLoss = 0` on `[0, 2] × Ω` need not equal `valueFunStar`
(`|V^*(0, 0) - V_θ(0, 0)| = 3 / 2 > 0`). -/
theorem vtheta_zero_residual_not_eq_valueFunStar_nonautonomous :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 4
    let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t x ↦ x 0 + (if t ≤ 1 then -(3 / 2) else -(3 / 2) + 3 / 2 * (t - 1) ^ 2)
    IsGameDynamics quadDriftDyn U D 0 2 3 0 ∧ IsTargetCost g (max 4 |1|) ∧
      HasBoundedDeepreachLoss quadDriftDyn U D Ω 0 2 0 0 Vθ g ∧
      valueFunStar quadDriftDyn U D g 0 2 0 ≠ Vθ 0 0 := by
  dsimp only
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ clampBound 4 (x 0)
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 4
  let Vθ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ x 0 + (if t ≤ 1 then -(3 / 2) else -(3 / 2) + 3 / 2 * (t - 1) ^ 2)
  have hf := isGameDynamics_quadDriftDyn
  have hg : IsTargetCost g (max 4 |1|) := by
    simpa [g] using isTargetCost_clamp_linear 4 1 (by norm_num)
  have hcert : HasBoundedDeepreachLoss quadDriftDyn U D Ω 0 2 0 0 Vθ g := by
    rw [hasBoundedDeepreachLoss_iff]
    refine ⟨fun x hx ↦ ?_, fun t ht x _ ↦ ?_⟩
    · have hnorm : |x 0| ≤ 4 := by
        have h1 := PiLp.norm_apply_le x 0
        have h2 : ‖x‖ < 4 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
        exact (by simpa [Real.norm_eq_abs] using h1 : |x 0| ≤ ‖x‖).trans h2.le
      rw [deepreachBoundaryLoss_def]
      dsimp only [Vθ, g]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by norm_num at h)),
        clampBound_eq_self_of_abs_le hnorm]
      ring_nf; simp
    · rw [deepreachPdeLoss_def]
      have hgrad : gradient (Vθ t) x = vec1 1 := by
        have heq : Vθ t = fun y : EuclideanSpace ℝ (Fin 1) ↦
            1 * y 0 + (if t ≤ 1 then -(3 / 2) else -(3 / 2) + 3 / 2 * (t - 1) ^ 2) := by
          ext y; simp [Vθ]
        rw [heq]
        exact (hasGradientAt_linear1 1 _ x).gradient
      rw [hamiltonian_quadDriftDyn, hgrad, vec1_apply, mul_one]
      let φt : ℝ → ℝ := fun r ↦ if r ≤ 1 then -(3 / 2) else -(3 / 2) + 3 / 2 * (r - 1) ^ 2
      have hderiv_φt : HasDerivAt φt (if t ≤ 1 then 0 else 3 * (t - 1)) t := by
        rcases lt_trichotomy t 1 with hlt | rfl | hgt
        · have hev : φt =ᶠ[𝓝 t] fun _ ↦ -(3 / 2 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with r hr
            dsimp only [φt]; exact ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hr.le))
          have h0 : HasDerivAt (fun _ : ℝ ↦ -(3 / 2 : ℝ)) 0 t := hasDerivAt_const t _
          rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hlt.le))]
          exact h0.congr_of_eventuallyEq hev
        · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn le_rfl))]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have h0 : (fun z : ℝ ↦ z⁻¹ • (φt (1 + z) - φt 1)) =ᶠ[𝓝[≠] 0]
              fun z ↦ if z ≤ 0 then 0 else 3 / 2 * z := by
            refine Filter.Eventually.of_forall fun z ↦ ?_
            dsimp only [φt]
            rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn le_rfl))]
            by_cases hz : z ≤ 0
            · have hle1 : 1 + z ≤ 1 := by linarith
              rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hz)),
                ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hle1)), sub_self, smul_zero]
            · have hgt1 : ¬ 1 + z ≤ 1 := by linarith
              rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (hz hn)),
                ite_eq_right_iff.mpr (fun hn ↦ False.elim (hgt1 hn)),
                add_sub_cancel_left, smul_eq_mul]
              have hz_ne : z ≠ 0 := by linarith
              field_simp [hz_ne]
              ring
          have htend : Tendsto (fun z : ℝ ↦ if z ≤ 0 then (0 : ℝ) else 3 / 2 * z) (𝓝[≠] 0) (𝓝 0) :=
            by
            refine tendsto_nhdsWithin_of_tendsto_nhds ?_
            have hbd : ∀ z : ℝ, |if z ≤ 0 then (0 : ℝ) else 3 / 2 * z| ≤ 3 / 2 * |z| := fun z ↦ by
              split_ifs
              · simp
              · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
            rw [Metric.tendsto_nhds]
            intro ε hε
            refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 2)) ?_
            intro z hz
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
            change dist _ _ < ε
            rw [Real.dist_eq, sub_zero]
            exact (hbd z).trans_lt (by nlinarith)
          exact htend.congr' h0.symm
        · have hev : φt =ᶠ[𝓝 t] fun r ↦ -(3 / 2 : ℝ) + 3 / 2 * (r - 1) ^ 2 := by
            filter_upwards [Ioi_mem_nhds hgt] with r hr
            dsimp only [φt]; exact ite_eq_right_iff.mpr (fun hn ↦ False.elim ((not_le_of_gt hr) hn))
          have hd : HasDerivAt (fun r : ℝ ↦ -(3 / 2 : ℝ) + 3 / 2 * (r - 1) ^ 2)
              (3 * (t - 1)) t := by
            have h1 := ((hasDerivAt_id t).sub_const 1).pow 2
            have h2 := (h1.const_mul (3 / 2 : ℝ)).const_add (-(3 / 2 : ℝ))
            have h2' : HasDerivAt (fun r : ℝ ↦ -(3 / 2 : ℝ) + 3 / 2 * (r - 1) ^ 2)
                (3 * (t - 1)) t := by
              simpa using h2.congr_deriv (by simp; ring)
            exact h2'
          rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim ((not_le_of_gt hgt) hn))]
          exact hd.congr_of_eventuallyEq hev
      have hderiv_V : deriv (fun r ↦ Vθ r x) t = if t ≤ 1 then 0 else 3 * (t - 1) := by
        have heq : (fun r ↦ Vθ r x) = fun r ↦ x 0 + φt r := rfl
        rw [heq]
        exact (hderiv_φt.const_add (x 0)).deriv
      rw [hderiv_V]
      by_cases ht1 : t ≤ 1
      · have hpos : 0 ≤ 3 - 3 * t := by linarith
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht1)), zero_add, min_eq_left hpos, abs_zero]
      · have hneg : 3 - 3 * t ≤ 0 := by linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht1 h)), min_eq_right hneg]
        have hzero : 3 * (t - 1) + (3 - 3 * t) = 0 := by ring
        rw [hzero, abs_zero]
  have hVstar0 : valueFunStar quadDriftDyn U D g 0 2 0 = 0 := by
    rw [valueFunStar_def, quadDriftDyn_valueFun_eq g 0 (left_mem_Icc.mpr (by norm_num)) 0]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨0, left_mem_Icc.mpr (by norm_num), ?_⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        dsimp only [g]
        have hc : ((0 : EuclideanSpace ℝ (Fin 1)) +
            ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 0 - 3 / 2 * (0 : ℝ) ^ 2)) • vec1 1) 0 =
            3 / 2 * τ * (2 - τ) := by
          simp only [zero_add, PiLp.smul_apply, smul_eq_mul, vec1_apply]; ring
        rw [sub_zero, hc, zero_mul, zero_add, clampBound_def]
        exact le_max_of_le_right (le_min (by norm_num) (by nlinarith [hτ.1, hτ.2]))
      · have hcl0 : clampBound 4 (0 : ℝ) = 0 := clampBound_eq_self_of_abs_le (by norm_num)
        dsimp only [g]
        simp [hcl0]
    · refine le_csInf ⟨_, 0, left_mem_Icc.mpr (by norm_num), rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      dsimp only [g]
      have hc : ((0 : EuclideanSpace ℝ (Fin 1)) +
          ((3 * τ - 3 / 2 * τ ^ 2) - (3 * 0 - 3 / 2 * (0 : ℝ) ^ 2)) • vec1 1) 0 =
          3 / 2 * τ * (2 - τ) := by
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul, vec1_apply]; ring
      rw [sub_zero, hc, zero_mul, zero_add, clampBound_def]
      exact le_max_of_le_right (le_min (by norm_num) (by nlinarith [hτ.1, hτ.2]))
  refine ⟨hf, hg, hcert, ?_⟩
  rw [hVstar0]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num : (0 : ℝ) ≤ 1)))]
  norm_num

end NonautonomousCounterexamples

/-! ### Section 4: Erratum 4 (`appedix.tex`, `\label{coro_value_function_decreasing}`) -/

section Corollary1Counterexample

/-- Counterexample 4 (`coro_value_function_decreasing`): with `U = {0}`, `D = closedBall 0 1`,
`f(t, x, u, d) = d`, `T = 2`, `g(y) = clampBound 4 (2 * y 0)`, `ε = 1`, `t = 0`, `τ = 1`, `x = 0`,
along the trajectory `x_{u, β₀}` induced by constant `β₀ ≡ vec1 1`, `x(1) = vec1 1` satisfies
`V(1, x(1)) + ∫_0^1 1 ds ≥ 2 > -1 ≥ inf_β sup_u (∫_0^1 1 ds + g(x_{u, β}(1)))`,
contradicting the decoupled outer evaluation `V(τ, x(τ))` of
`\label{coro_value_function_decreasing}`. -/
theorem coro_value_function_decreasing_false :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ d ↦ d
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ clampBound 4 (2 * y 0)
    let β₀ : (ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) :=
      fun _ _ ↦ vec1 1
    IsGameDynamics f U D 0 2 1 0 ∧ IsTargetCost g (max 4 |2|) ∧
      IsNonanticipative U D 0 2 β₀ ∧
      (∀ u, IsControlOn U 0 2 u → caratheodoryTraj f 0 0 u (β₀ u) 2 1 = vec1 1) ∧
      sInf {r | ∃ β, IsNonanticipative U D 0 2 β ∧
        r = sSup {q | ∃ u, IsControlOn U 0 2 u ∧
          q = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + g (caratheodoryTraj f 0 0 u (β u) 2 1)}} <
        valueFun f U D g 1 1 2 (vec1 1) +
          sInf {r | ∃ _β, IsNonanticipative U D 0 2 _β ∧
            r = sSup {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = ∫ _ in (0 : ℝ)..1, (1 : ℝ)}} := by
  dsimp only
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ d ↦ d
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ clampBound 4 (2 * y 0)
  let β₀ : (ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) :=
    fun _ _ ↦ vec1 1
  have hf : IsGameDynamics f U D 0 2 1 0 := by
    rw [isGameDynamics_iff]
    refine ⟨zero_le_one, le_rfl, by norm_num, isCompact_singleton, singleton_nonempty 0,
      isCompact_closedBall 0 1, ⟨0, mem_closedBall_self zero_le_one⟩,
      (continuous_snd.comp continuous_snd).continuousOn, ?_, ?_⟩
    · intro _ _ _ _ _ d hd
      dsimp only [f]
      simpa [D, mem_closedBall, dist_zero_right] using hd
    · intro _ _ _ _ _ _ _; simp [f]
  have hg : IsTargetCost g (max 4 |2|) := isTargetCost_clamp_linear 4 2 (by norm_num)
  have h1_mem : vec1 1 ∈ D := by
    rw [mem_closedBall, dist_zero_right, norm_vec1]; norm_num
  have hm1_mem : vec1 (-1) ∈ D := by
    rw [mem_closedBall, dist_zero_right, norm_vec1]; norm_num
  have hβ₀ : IsNonanticipative U D 0 2 β₀ := isNonanticipative_const h1_mem
  have htraj_const : ∀ d₀ ∈ D, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 2 → b ∈ Icc (0 : ℝ) 2 → a ≤ b →
      ∀ x₀ u, IsControlOn U a b u →
      ∀ τ ∈ Icc a b, caratheodoryTraj f a x₀ u (fun _ ↦ d₀) b τ = x₀ + (τ - a) • d₀ :=
    fun d₀ hd₀ a b ha hb hab x₀ u hu τ hτ ↦ by
      have hf_ab := hf.mono_interval ha hb hab
      have hsol : IsCaratheodorySol f a b x₀ u (fun _ ↦ d₀) (fun r ↦ x₀ + (r - a) • d₀) := by
        rw [isCaratheodorySol_iff]
        refine ⟨Continuous.continuousOn (by fun_prop), fun s _ ↦ ?_⟩
        rw [intervalIntegral.integral_const]
      exact caratheodoryTraj_eq_of_isCaratheodorySol hf_ab hu (isDisturbanceOn_const hd₀) hsol hτ
  have htraj_β₀ : ∀ u, IsControlOn U 0 2 u → caratheodoryTraj f 0 0 u (β₀ u) 2 1 = vec1 1 :=
    fun u hu ↦ by
      rw [htraj_const (vec1 1) h1_mem 0 2 (left_mem_Icc.mpr (by norm_num))
        (right_mem_Icc.mpr (by norm_num)) (by norm_num) 0 u hu 1 ⟨by norm_num, by norm_num⟩]
      simp
  have h_rhs_ge : 2 ≤ valueFun f U D g 1 1 2 (vec1 1) +
      sInf {r | ∃ _β, IsNonanticipative U D 0 2 _β ∧
        r = sSup {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = ∫ _ in (0 : ℝ)..1, (1 : ℝ)}} := by
    have hint1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hset_int : {r | ∃ _β, IsNonanticipative U D 0 2 _β ∧
        r = sSup {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = (1 : ℝ)}} = {(1 : ℝ)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, _, hr⟩ ↦ ?_, fun hr ↦ ⟨β₀, hβ₀, ?_⟩⟩
      · have hq : {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = (1 : ℝ)} = {(1 : ℝ)} := by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hq⟩ ↦ hq, fun hq ↦ ⟨_, isControlOn_const rfl, hq⟩⟩
        rw [hr, hq, csSup_singleton]
      · have hq : {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = (1 : ℝ)} = {(1 : ℝ)} := by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hq⟩ ↦ hq, fun hq ↦ ⟨_, isControlOn_const rfl, hq⟩⟩
        rw [hr, hq, csSup_singleton]
    have hsInf_int : sInf {r | ∃ _β, IsNonanticipative U D 0 2 _β ∧
        r = sSup {q | ∃ _u, IsControlOn U 0 2 _u ∧ q = ∫ _ in (0 : ℝ)..1, (1 : ℝ)}} = 1 := by
      simp only [hint1, hset_int, csInf_singleton]
    have hV_ge1 : 1 ≤ valueFun f U D g 1 1 2 (vec1 1) := by
      rw [valueFun_def]
      refine le_csInf (nonempty_strategyPayoff_set f U hf.nonempty_D g 1 1 2 (vec1 1)) ?_
      rintro _ ⟨β, hβ, rfl⟩
      rw [strategyPayoff_def]
      refine le_trans ?_ (le_csSup (bddAbove_playerCost_set f U hg 1 (by norm_num) (vec1 1) β)
        ⟨_, isControlOn_const (rfl : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U), rfl⟩)
      rw [playerCost_def]
      refine le_csInf (Set.Nonempty.image _ ⟨1, left_mem_Icc.mpr (by norm_num)⟩) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      rw [trajCost_def]
      have hd_mem : IsDisturbanceOn D 1 2 (β (fun _ ↦ 0)) :=
        (isNonanticipative_iff.mp hβ).1 _ (isControlOn_const rfl)
      have hf_12 : IsGameDynamics f U D 1 2 1 0 :=
        hf.mono_interval ⟨by norm_num, by norm_num⟩ (right_mem_Icc.mpr (by norm_num)) (by norm_num)
      have hdist_le : ‖caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ - vec1 1‖ ≤
          1 * (τ - 1) :=
        norm_caratheodoryTraj_sub_init_le hf_12 (isControlOn_const rfl) hd_mem (vec1 1) hτ
      have hcoord_sub :
          |caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ 0 - 1| ≤ τ - 1 := by
        have h1 := PiLp.norm_apply_le
          (caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ - vec1 1) 0
        simpa [PiLp.sub_apply, Real.norm_eq_abs, one_mul] using h1.trans hdist_le
      have hcoord_ge : 2 - τ ≤
          caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ 0 := by
        linarith [(abs_le.mp hcoord_sub).1]
      have h2coord_ge : 2 * (2 - τ) ≤
          2 * caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ 0 := by linarith
      have hg_ge : 2 * (2 - τ) ≤
          g (caratheodoryTraj f 1 (vec1 1) (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 τ) := by
        have hcl_2 : clampBound 4 (2 * (2 - τ)) = 2 * (2 - τ) :=
          clampBound_eq_self_of_abs_le (abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        dsimp only [g]
        rw [← hcl_2, clampBound_def, clampBound_def]
        exact max_le_max le_rfl (min_le_min le_rfl h2coord_ge)
      linarith [hτ.2]
    linarith [hV_ge1, hsInf_int]
  have h_lhs_le : sInf {r | ∃ β, IsNonanticipative U D 0 2 β ∧
      r = sSup {q | ∃ u, IsControlOn U 0 2 u ∧
        q = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + g (caratheodoryTraj f 0 0 u (β u) 2 1)}} ≤ -1 := by
    let Rset : Set ℝ := {r | ∃ β, IsNonanticipative U D 0 2 β ∧
      r = sSup {q | ∃ u, IsControlOn U 0 2 u ∧
        q = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + g (caratheodoryTraj f 0 0 u (β u) 2 1)}}
    have hbdd : BddBelow Rset := by
      refine ⟨1 - (max 4 |2| : ℝ), ?_⟩
      rintro _ ⟨β, _, rfl⟩
      have h1 : 1 - (max 4 |2| : ℝ) ≤
          (∫ _ in (0 : ℝ)..1, (1 : ℝ)) +
            g (caratheodoryTraj f 0 0 (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 1) := by
        have hint1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        rw [hint1]
        have hlow := (abs_le.mp (hg.norm_le
          (caratheodoryTraj f 0 0 (fun _ ↦ 0) (β (fun _ ↦ 0)) 2 1))).1
        linarith
      have hbdd_u : BddAbove {q | ∃ u, IsControlOn U 0 2 u ∧
          q = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + g (caratheodoryTraj f 0 0 u (β u) 2 1)} := by
        refine ⟨1 + (max 4 |2| : ℝ), ?_⟩
        rintro _ ⟨u, _, rfl⟩
        have hint1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        rw [hint1]
        linarith [(abs_le.mp (hg.norm_le (caratheodoryTraj f 0 0 u (β u) 2 1))).2]
      exact h1.trans (le_csSup hbdd_u ⟨_, isControlOn_const rfl, rfl⟩)
    let βneg : (ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) :=
      fun _ _ ↦ vec1 (-1)
    have hβneg : IsNonanticipative U D 0 2 βneg := isNonanticipative_const hm1_mem
    have hmem : sSup {q | ∃ u, IsControlOn U 0 2 u ∧
        q = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + g (caratheodoryTraj f 0 0 u (βneg u) 2 1)} ∈ Rset :=
      ⟨βneg, hβneg, rfl⟩
    refine (csInf_le hbdd hmem).trans ?_
    refine csSup_le ⟨_, _, isControlOn_const rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hint1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have htraj_neg : caratheodoryTraj f 0 0 u (βneg u) 2 1 = vec1 (-1) := by
      rw [htraj_const (vec1 (-1)) hm1_mem 0 2 (left_mem_Icc.mpr (by norm_num))
        (right_mem_Icc.mpr (by norm_num)) (by norm_num) 0 u hu 1 ⟨by norm_num, by norm_num⟩]
      simp
    have hcl_m2 : clampBound 4 (2 * (vec1 (-1) 0)) = -2 := by
      rw [vec1_apply]
      simpa using clampBound_eq_self_of_abs_le (B := 4) (v := 2 * (-1 : ℝ)) (by norm_num)
    rw [hint1, htraj_neg]
    dsimp only [g]
    rw [hcl_m2]
    norm_num
  refine ⟨hf, hg, hβ₀, htraj_β₀, ?_⟩
  linarith [h_lhs_le, h_rhs_ge]

end Corollary1Counterexample

end Papers.arxiv_2503_23912
