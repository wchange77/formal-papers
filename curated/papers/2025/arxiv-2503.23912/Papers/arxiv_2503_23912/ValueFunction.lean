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

public import Papers.arxiv_2503_23912.GameDynamics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Backward Reachable Tubes, Differential Game Hamiltonian, and Value Functions

Formalization of the target cost, open-loop and nonanticipative backward reachable tubes, game
Hamiltonian, running-cost-perturbed differential game value functions `V_c`, `V^*`, `\overline{V}`,
`\underline{V}`, and their structural properties: boundedness, cost monotonicity and perturbation
bounds, terminal values, and pointwise/trajectory obstacle bounds.

## Main declarations

* `Papers.«arxiv-2503.23912».IsTargetCost`, `Papers.«arxiv-2503.23912».targetSet`,
  `Papers.«arxiv-2503.23912».openLoopBRT`, `Papers.«arxiv-2503.23912».strategyBRT`:
  bounded Lipschitz target costs, subzero target set, open-loop and strategy-based backward
  reachable tubes, with `openLoopBRT_subset_strategyBRT`, `strictSubzero_subset_strategyBRT`, and
  `strategyBRT_subset_subzero`.
* `Papers.«arxiv-2503.23912».hamiltonian`: differential game Hamiltonian with
  `hamiltonian_add_const`, `abs_hamiltonian_sub_le`, `hamiltonian_sub_le_of_lip`,
  `hamiltonian_autonomous`, and `continuousOn_hamiltonian`.
* `Papers.«arxiv-2503.23912».trajCost`, `Papers.«arxiv-2503.23912».playerCost`,
  `Papers.«arxiv-2503.23912».strategyPayoff`, `Papers.«arxiv-2503.23912».valueFun`,
  `Papers.«arxiv-2503.23912».valueFunStar`, `Papers.«arxiv-2503.23912».upperValueFun`,
  `Papers.«arxiv-2503.23912».lowerValueFun`: game payoffs and value functions with boundedness
  API, `abs_valueFun_le`, `valueFun_mono_cost`, `abs_valueFun_sub_valueFun_le`,
  `lowerValueFun_le_valueFunStar`, `valueFunStar_le_upperValueFun`,
  `upperValueFun_sub_le_valueFunStar`, `valueFunStar_le_lowerValueFun_add`, `valueFun_terminal`,
  `valueFun_le_target`, and `sInf_sSup_valueFun_add_cost_le`.

## Source correspondence

* `sec2_Problem_Setup.tex` (`\label{sec2:problem_setup}`): target set, backward reachable tube,
  value function `V^*`, and Hamiltonian `\mathcal{H}`.
* `sec5_e_accurate.tex` (`\label{sec5:main_theorem}`): modified value functions `\overline{V}`,
  `\underline{V}` and perturbation inequalities.
* `appedix.tex`: boundedness (`\label{lemma_bounded_value_fnc}`), terminal value, and
  trajectory-wise obstacle bound (`\label{coro_value_function_decreasing}`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set intervalIntegral
open scoped Gradient Nat NNReal Topology

namespace Papers.arxiv_2503_23912

/-! ### Section 1: Target Cost, Target Set, and Backward Reachable Tubes -/

/-- Target cost function `g : ℝ^m → ℝ` with uniform bound `|g x| ≤ C_g` and global Lipschitz
constant `C_g ≥ 0`. -/
def IsTargetCost {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) (C_g : ℝ) : Prop :=
  0 ≤ C_g ∧ (∀ x, |g x| ≤ C_g) ∧ (∀ x y, |g x - g y| ≤ C_g * ‖x - y‖)

/-- Definitional unfolding of `IsTargetCost`. -/
theorem isTargetCost_def {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) (C_g : ℝ) :
    IsTargetCost g C_g =
      (0 ≤ C_g ∧ (∀ x, |g x| ≤ C_g) ∧ (∀ x y, |g x - g y| ≤ C_g * ‖x - y‖)) := by
  rw [IsTargetCost]

/-- Characterization of `IsTargetCost`. -/
@[simp, grind =]
theorem isTargetCost_iff {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} :
    IsTargetCost g C_g ↔
      0 ≤ C_g ∧ (∀ x, |g x| ≤ C_g) ∧ (∀ x y, |g x - g y| ≤ C_g * ‖x - y‖) := by
  rw [isTargetCost_def]

/-- Nonnegativity of the target cost bound `C_g`. -/
theorem IsTargetCost.nonneg {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ}
    (hg : IsTargetCost g C_g) : 0 ≤ C_g :=
  hg.1

/-- Uniform bound `|g x| ≤ C_g` for a target cost function. -/
theorem IsTargetCost.norm_le {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ}
    (hg : IsTargetCost g C_g) (x : EuclideanSpace ℝ (Fin m)) : |g x| ≤ C_g :=
  hg.2.1 x

/-- Global Lipschitz bound `|g x - g y| ≤ C_g * ‖x - y‖` for a target cost function. -/
theorem IsTargetCost.lip_le {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ}
    (hg : IsTargetCost g C_g) (x y : EuclideanSpace ℝ (Fin m)) :
    |g x - g y| ≤ C_g * ‖x - y‖ :=
  hg.2.2 x y

/-- Global continuity of a target cost function. -/
theorem IsTargetCost.continuous {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ}
    (hg : IsTargetCost g C_g) : Continuous g :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal C_g hg.nonneg, dist_eq_norm]
    exact hg.lip_le x y).continuous

/-- Subzero target set `{x | g x ≤ 0}` encoded by `g`. -/
def targetSet {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | g x ≤ 0}

/-- Definitional unfolding of `targetSet`. -/
theorem targetSet_def {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    targetSet g = {x | g x ≤ 0} := by
  rw [targetSet]

/-- Membership characterization for `targetSet`. -/
@[simp, grind =]
theorem mem_targetSet_iff {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ targetSet g ↔ g x ≤ 0 := by
  rw [targetSet_def, Set.mem_ofPred_eq]

/-- Open-loop backward reachable tube on `[t₀, T]` of states from which some admissible open-loop
disturbance drives the trajectory into `targetSet g` against every admissible control. -/
def openLoopBRT {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ d, IsDisturbanceOn D t₀ T d ∧ ∀ u, IsControlOn U t₀ T u →
    ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u d T s ∈ targetSet g}

/-- Definitional unfolding of `openLoopBRT`. -/
theorem openLoopBRT_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    openLoopBRT f U D t₀ T g =
      {x | ∃ d, IsDisturbanceOn D t₀ T d ∧ ∀ u, IsControlOn U t₀ T u →
        ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u d T s ∈ targetSet g} := by
  rw [openLoopBRT]

/-- Membership characterization for `openLoopBRT`. -/
@[simp, grind =]
theorem mem_openLoopBRT_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ openLoopBRT f U D t₀ T g ↔
      ∃ d, IsDisturbanceOn D t₀ T d ∧ ∀ u, IsControlOn U t₀ T u →
        ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u d T s ∈ targetSet g := by
  rw [openLoopBRT_def, Set.mem_ofPred_eq]

/-- Strategy-based backward reachable tube on `[t₀, T]` of states from which some nonanticipative
disturbance strategy drives the trajectory into `targetSet g` against every admissible control. -/
def strategyBRT {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ β, IsNonanticipative U D t₀ T β ∧ ∀ u, IsControlOn U t₀ T u →
    ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u (β u) T s ∈ targetSet g}

/-- Definitional unfolding of `strategyBRT`. -/
theorem strategyBRT_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    strategyBRT f U D t₀ T g =
      {x | ∃ β, IsNonanticipative U D t₀ T β ∧ ∀ u, IsControlOn U t₀ T u →
        ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u (β u) T s ∈ targetSet g} := by
  rw [strategyBRT]

/-- Membership characterization for `strategyBRT`. -/
@[simp, grind =]
theorem mem_strategyBRT_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ strategyBRT f U D t₀ T g ↔
      ∃ β, IsNonanticipative U D t₀ T β ∧ ∀ u, IsControlOn U t₀ T u →
        ∃ s ∈ Icc t₀ T, caratheodoryTraj f t₀ x u (β u) T s ∈ targetSet g := by
  rw [strategyBRT_def, Set.mem_ofPred_eq]

/-- Every state in the open-loop backward reachable tube lies in the nonanticipative-strategy
backward reachable tube. -/
theorem openLoopBRT_subset_strategyBRT {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    openLoopBRT f U D t₀ T g ⊆ strategyBRT f U D t₀ T g := by
  rintro x ⟨d, hd, hx⟩
  refine ⟨fun _ ↦ d, ?_, hx⟩
  rw [isNonanticipative_iff]
  exact ⟨fun _ _ ↦ hd, fun _ _ _ _ _ _ _ ↦ EventuallyEq.rfl⟩

/-! ### Section 2: Differential Game Hamiltonian -/

/-- Differential game Hamiltonian `sup_{u ∈ U} inf_{d ∈ D} ⟪f t x u d, p⟫`. -/
noncomputable def hamiltonian {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D)) '' U)

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin m)) :
    hamiltonian f U D t x p =
      sSup ((fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D)) '' U) := by
  rw [hamiltonian]

section HamiltonianHelpers

private lemma sInf_add_const_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {F : α → ℝ} (hF : BddBelow (F '' S)) (c : ℝ) :
    sInf ((fun a ↦ F a + c) '' S) = sInf (F '' S) + c := by
  obtain ⟨m, hm⟩ := hF
  have hFc : BddBelow ((fun a ↦ F a + c) '' S) :=
    ⟨m + c, by rintro _ ⟨a, ha, rfl⟩; linarith [hm ⟨a, ha, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hS.image F) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [sub_le_iff_le_add]
    exact csInf_le hFc ⟨a, ha, rfl⟩
  · refine le_csInf (hS.image (fun a ↦ F a + c)) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [csInf_le ⟨m, hm⟩ ⟨a, ha, rfl⟩]

private lemma sSup_add_const_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {F : α → ℝ} (hF : BddAbove (F '' S)) (c : ℝ) :
    sSup ((fun a ↦ F a + c) '' S) = sSup (F '' S) + c := by
  obtain ⟨M, hM⟩ := hF
  have hFc : BddAbove ((fun a ↦ F a + c) '' S) :=
    ⟨M + c, by rintro _ ⟨a, ha, rfl⟩; linarith [hM ⟨a, ha, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS.image (fun a ↦ F a + c)) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [le_csSup ⟨M, hM⟩ ⟨a, ha, rfl⟩]
  · rw [← le_sub_iff_add_le]
    refine csSup_le (hS.image F) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [le_sub_iff_add_le]
    exact le_csSup hFc ⟨a, ha, rfl⟩

private lemma bddBelow_inner_image {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ U) :
    BddBelow ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D) := by
  refine ⟨-(C₁ * ‖p‖), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hnorm : |⟪f t x u d, p⟫_ℝ| ≤ C₁ * ‖p‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hf.norm_le t ht x u hu d hd) (norm_nonneg p))
  exact (abs_le.mp hnorm).1

private lemma bddAbove_sInf_inner_image {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D)) '' U) := by
  refine ⟨C₁ * ‖p‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
  have hle : ⟪f t x u d₀, p⟫_ℝ ≤ C₁ * ‖p‖ :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_right (hf.norm_le t ht x u hu d₀ hd₀) (norm_nonneg p)
  exact (csInf_le (bddBelow_inner_image hf ht x p hu) ⟨d₀, hd₀, rfl⟩).trans hle

private lemma sSup_sInf_sub_le_of_le {α β : Type*}
    {U : Set α} {D : Set β} (hU : U.Nonempty) (hD : D.Nonempty)
    {F G : α → β → ℝ}
    (hF_inf : ∀ u ∈ U, BddBelow (F u '' D))
    (hG_sup : BddAbove ((fun u ↦ sInf (G u '' D)) '' U))
    {M : ℝ} (hFG : ∀ u ∈ U, ∀ d ∈ D, F u d - G u d ≤ M) :
    sSup ((fun u ↦ sInf (F u '' D)) '' U) -
      sSup ((fun u ↦ sInf (G u '' D)) '' U) ≤ M := by
  rw [sub_le_iff_le_add']
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hinf : sInf (F u '' D) ≤ M + sInf (G u '' D) := by
    rw [← sub_le_iff_le_add']
    refine le_csInf (hD.image _) ?_
    rintro _ ⟨d, hd, rfl⟩
    rw [sub_le_iff_le_add']
    calc sInf (F u '' D) ≤ F u d := csInf_le (hF_inf u hu) ⟨d, hd, rfl⟩
      _ ≤ M + G u d := by linarith [hFG u hu d hd]
  linarith [le_csSup hG_sup ⟨u, hu, rfl⟩]

private lemma abs_sSup_sInf_sub_le_of_abs_le {α β : Type*}
    {U : Set α} {D : Set β} (hU : U.Nonempty) (hD : D.Nonempty)
    {F G : α → β → ℝ}
    (hF_inf : ∀ u ∈ U, BddBelow (F u '' D))
    (hG_inf : ∀ u ∈ U, BddBelow (G u '' D))
    (hF_sup : BddAbove ((fun u ↦ sInf (F u '' D)) '' U))
    (hG_sup : BddAbove ((fun u ↦ sInf (G u '' D)) '' U))
    {M : ℝ} (hFG : ∀ u ∈ U, ∀ d ∈ D, |F u d - G u d| ≤ M) :
    |sSup ((fun u ↦ sInf (F u '' D)) '' U) -
      sSup ((fun u ↦ sInf (G u '' D)) '' U)| ≤ M := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · exact sSup_sInf_sub_le_of_le hU hD hF_inf hG_sup fun u hu d hd ↦
      (abs_sub_le_iff.mp (hFG u hu d hd)).1
  · exact sSup_sInf_sub_le_of_le hU hD hG_inf hF_sup fun u hu d hd ↦
      (abs_sub_le_iff.mp (hFG u hu d hd)).2

end HamiltonianHelpers

/-- Shifting the inner product inside the Hamiltonian by a constant `c` shifts the Hamiltonian
by `c`. -/
theorem hamiltonian_add_const {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    sSup ((fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ + c) '' D)) '' U) =
      hamiltonian f U D t x p + c := by
  have h1 : (fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ + c) '' D)) '' U =
      (fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D) + c) '' U := by
    ext r
    simp only [Set.mem_image]
    constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
    · exact (sInf_add_const_image hf.nonempty_D (bddBelow_inner_image hf ht x p hu) c).symm
    · exact sInf_add_const_image hf.nonempty_D (bddBelow_inner_image hf ht x p hu) c
  rw [h1, sSup_add_const_image hf.nonempty_U (bddAbove_sInf_inner_image hf ht x p) c,
    hamiltonian_def]

/-- Lipschitz continuity of the Hamiltonian in the adjoint variable `p` with constant `C₁`. -/
theorem abs_hamiltonian_sub_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p₁ p₂ : EuclideanSpace ℝ (Fin m)) :
    |hamiltonian f U D t x p₁ - hamiltonian f U D t x p₂| ≤ C₁ * ‖p₁ - p₂‖ := by
  rw [hamiltonian_def, hamiltonian_def]
  refine abs_sSup_sInf_sub_le_of_abs_le hf.nonempty_U hf.nonempty_D
    (fun u hu ↦ bddBelow_inner_image hf ht x p₁ hu)
    (fun u hu ↦ bddBelow_inner_image hf ht x p₂ hu)
    (bddAbove_sInf_inner_image hf ht x p₁)
    (bddAbove_sInf_inner_image hf ht x p₂) ?_
  intro u hu d hd
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hf.norm_le t ht x u hu d hd) (norm_nonneg _))

/-- Spatial Lipschitz comparison for the Hamiltonian along `α • (x - y)` with `α ≥ 0`. -/
theorem hamiltonian_sub_le_of_lip {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x y : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 ≤ α) :
    hamiltonian f U D t x (α • (x - y)) - hamiltonian f U D t y (α • (x - y)) ≤
      C₂ * (α * ‖x - y‖ ^ 2) := by
  rw [hamiltonian_def, hamiltonian_def]
  refine sSup_sInf_sub_le_of_le hf.nonempty_U hf.nonempty_D
    (fun u hu ↦ bddBelow_inner_image hf ht x (α • (x - y)) hu)
    (bddAbove_sInf_inner_image hf ht y (α • (x - y))) ?_
  intro u hu d hd
  rw [← inner_sub_left]
  calc ⟪f t x u d - f t y u d, α • (x - y)⟫_ℝ
      ≤ ‖f t x u d - f t y u d‖ * ‖α • (x - y)‖ := real_inner_le_norm _ _
    _ = ‖f t x u d - f t y u d‖ * (α * ‖x - y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hα]
    _ ≤ (C₂ * ‖x - y‖) * (α * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right (hf.lip_le t ht x y u hu d hd)
          (mul_nonneg hα (norm_nonneg _))
    _ = C₂ * (α * ‖x - y‖ ^ 2) := by ring

/-- Time-independence of the Hamiltonian when the game dynamics are autonomous. -/
theorem hamiltonian_autonomous {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (haut : IsAutonomousGame f)
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₁ t₂ : ℝ) (x p : EuclideanSpace ℝ (Fin m)) :
    hamiltonian f U D t₁ x p = hamiltonian f U D t₂ x p := by
  simp only [hamiltonian_def, isAutonomousGame_iff.mp haut t₁ t₂]

/-- Joint continuity of the Hamiltonian on `([t₀, T] × ℝ^m) × ℝ^m`. -/
theorem continuousOn_hamiltonian {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        hamiltonian f U D q.1.1 q.1.2 q.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ) := by
  intro q₀ hq₀
  rcases q₀ with ⟨⟨t, x⟩, p⟩
  have ht : t ∈ Icc t₀ T := hq₀.1.1
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K₁ : Set ((ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :=
    (Icc t₀ T ×ˢ Metric.closedBall x 1) ×ˢ Metric.closedBall p 1
  let K : Set (((ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) :=
    K₁ ×ˢ (U ×ˢ D)
  have hK₁ : IsCompact K₁ :=
    (isCompact_Icc.prod (isCompact_closedBall x 1)).prod (isCompact_closedBall p 1)
  have hK : IsCompact K := hK₁.prod (hf.isCompact_U.prod hf.isCompact_D)
  let Φ : (((ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) → ℝ :=
    fun z ↦ ⟪f z.1.1.1 z.1.1.2 z.2.1 z.2.2, z.1.2⟫_ℝ
  have hΦ_cont : ContinuousOn Φ K := by
    have hmap : ContinuousOn
        (fun z : (((ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) ↦
          ((z.1.1, z.2), z.1.2)) K :=
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hf_cont : ContinuousOn
        (fun w : ((ℝ × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) ×
          EuclideanSpace ℝ (Fin m) ↦
          ⟪f w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2, w.2⟫_ℝ)
        (((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) ×ˢ Set.univ) :=
      (hf.continuousOn.comp
        (continuousOn_fst : ContinuousOn Prod.fst
          (((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) ×ˢ Set.univ))
        (fun _ hw ↦ hw.1)).inner continuous_snd.continuousOn
    refine hf_cont.comp hmap ?_
    rintro ⟨⟨⟨t', x'⟩, p'⟩, ⟨u, d⟩⟩ ⟨⟨⟨ht', _⟩, _⟩, ⟨hu, hd⟩⟩
    exact ⟨⟨⟨ht', trivial⟩, ⟨hu, hd⟩⟩, trivial⟩
  have hΦ_uc : UniformContinuousOn Φ K := hK.uniformContinuousOn_of_continuous hΦ_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, ?_⟩
  rintro ⟨⟨t', x'⟩, p'⟩ hmem hdist
  have hdist_lt1 : dist ((t', x'), p') ((t, x), p) < 1 :=
    hdist.trans_le (min_le_right δ 1)
  have hdist_ltδ : dist ((t', x'), p') ((t, x), p) < δ :=
    hdist.trans_le (min_le_left δ 1)
  have hq'_K₁ : ((t', x'), p') ∈ K₁ := by
    refine ⟨⟨hmem.1.1, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall]
      exact (le_max_right (dist t' t) (dist x' x)).trans
        ((le_max_left (dist (t', x') (t, x)) (dist p' p)).trans hdist_lt1.le)
    · rw [Metric.mem_closedBall]
      exact (le_max_right (dist (t', x') (t, x)) (dist p' p)).trans hdist_lt1.le
  have hq₀_K₁ : ((t, x), p) ∈ K₁ :=
    ⟨⟨ht, Metric.mem_closedBall_self zero_le_one⟩, Metric.mem_closedBall_self zero_le_one⟩
  have ht' : t' ∈ Icc t₀ T := hmem.1.1
  rw [Real.dist_eq, hamiltonian_def, hamiltonian_def]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine abs_sSup_sInf_sub_le_of_abs_le hf.nonempty_U hf.nonempty_D
    (fun u hu ↦ bddBelow_inner_image hf ht' x' p' hu)
    (fun u hu ↦ bddBelow_inner_image hf ht x p hu)
    (bddAbove_sInf_inner_image hf ht' x' p')
    (bddAbove_sInf_inner_image hf ht x p) ?_
  intro u hu d hd
  have hdist_prod : dist (((t', x'), p'), (u, d)) (((t, x), p), (u, d)) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hdist_ltδ hδ_pos
  have hlt := hδ (((t', x'), p'), (u, d)) ⟨hq'_K₁, ⟨hu, hd⟩⟩
    (((t, x), p), (u, d)) ⟨hq₀_K₁, ⟨hu, hd⟩⟩ hdist_prod
  rw [Real.dist_eq] at hlt
  exact hlt.le

/-! ### Section 3: Payoffs and Value Functions -/

/-- Trajectory cost `c * (τ - t) + g(φ(τ; t, x, u, d))` at stopping time `τ`. -/
noncomputable def trajCost {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (τ : ℝ) : ℝ :=
  c * (τ - t) + g (caratheodoryTraj f t x u d T τ)

/-- Definitional unfolding of `trajCost`. -/
theorem trajCost_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (τ : ℝ) :
    trajCost f g c t T x u d τ = c * (τ - t) + g (caratheodoryTraj f t x u d T τ) := by
  rw [trajCost]

/-- Integral representation of `trajCost` rewriting `c * (τ - t)` as `∫ s in t..τ, c`. -/
theorem trajCost_eq_integral {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (τ : ℝ) :
    trajCost f g c t T x u d τ = (∫ _ in t..τ, c) + g (caratheodoryTraj f t x u d T τ) := by
  rw [trajCost_def, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Uniform bound on `|trajCost f g c t T x u d τ|` for `τ ∈ [t, T]`. -/
theorem abs_trajCost_le {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    {τ : ℝ} (hτ : τ ∈ Icc t T) :
    |trajCost f g c t T x u d τ| ≤ |c| * (T - t) + C_g := by
  rw [trajCost_def]
  have h1 : |c * (τ - t)| ≤ |c| * (T - t) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t) (abs_nonneg c)
  exact (abs_add_le _ _).trans (add_le_add h1 (hg.norm_le _))

/-- The image of `trajCost` over `[t, T]` is bounded below. -/
theorem bddBelow_trajCost_image {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l)) :
    BddBelow (trajCost f g c t T x u d '' Icc t T) := by
  refine ⟨-(|c| * (T - t) + C_g), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact (abs_le.mp (abs_trajCost_le f hg c t T x u d hτ)).1

/-- The image of `trajCost` over `[t, T]` is bounded above. -/
theorem bddAbove_trajCost_image {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l)) :
    BddAbove (trajCost f g c t T x u d '' Icc t T) := by
  refine ⟨|c| * (T - t) + C_g, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact (abs_le.mp (abs_trajCost_le f hg c t T x u d hτ)).2

/-- Player payoff `inf_{τ ∈ [t, T]} (c * (τ - t) + g(φ(τ; t, x, u, d)))` for fixed `u, d`. -/
noncomputable def playerCost {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l)) : ℝ :=
  sInf (trajCost f g c t T x u d '' Icc t T)

/-- Definitional unfolding of `playerCost`. -/
theorem playerCost_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l)) :
    playerCost f g c t T x u d = sInf (trajCost f g c t T x u d '' Icc t T) := by
  rw [playerCost]

/-- Uniform bound on `|playerCost f g c t T x u d|` for `t ≤ T`. -/
theorem abs_playerCost_le {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l)) :
    |playerCost f g c t T x u d| ≤ |c| * (T - t) + C_g := by
  rw [playerCost_def, abs_le]
  have hne : (Icc t T).Nonempty := ⟨t, left_mem_Icc.mpr htT⟩
  refine ⟨le_csInf (hne.image _) ?_, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (abs_le.mp (abs_trajCost_le f hg c t T x u d hτ)).1
  · exact (csInf_le (bddBelow_trajCost_image f hg c t T x u d)
      ⟨t, left_mem_Icc.mpr htT, rfl⟩).trans
      (abs_le.mp (abs_trajCost_le f hg c t T x u d (left_mem_Icc.mpr htT))).2

/-- Worst-case control payoff `sup_{u ∈ M_[t, T]} playerCost f g c t T x u (β u)` for a
strategy `β`. -/
noncomputable def strategyPayoff {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) : ℝ :=
  sSup {r | ∃ u, IsControlOn U t T u ∧ r = playerCost f g c t T x u (β u)}

/-- Definitional unfolding of `strategyPayoff`. -/
theorem strategyPayoff_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    strategyPayoff f U g c t T x β =
      sSup {r | ∃ u, IsControlOn U t T u ∧ r = playerCost f g c t T x u (β u)} := by
  rw [strategyPayoff]

/-- Nonemptiness of the admissible-control payoff set when `U` is nonempty. -/
theorem nonempty_playerCost_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U.Nonempty)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    {r | ∃ u, IsControlOn U t T u ∧ r = playerCost f g c t T x u (β u)}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hU
  exact ⟨_, _, isControlOn_const hu₀, rfl⟩

/-- Upper boundedness of the admissible-control payoff set for `t ≤ T`. -/
theorem bddAbove_playerCost_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    BddAbove {r | ∃ u, IsControlOn U t T u ∧ r = playerCost f g c t T x u (β u)} := by
  refine ⟨|c| * (T - t) + C_g, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact (abs_le.mp (abs_playerCost_le f hg c htT x u (β u))).2

/-- Lower boundedness of the admissible-control payoff set for `t ≤ T`. -/
theorem bddBelow_playerCost_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    BddBelow {r | ∃ u, IsControlOn U t T u ∧ r = playerCost f g c t T x u (β u)} := by
  refine ⟨-(|c| * (T - t) + C_g), ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact (abs_le.mp (abs_playerCost_le f hg c htT x u (β u))).1

/-- Uniform bound on `|strategyPayoff f U g c t T x β|` when `U` is nonempty and `t ≤ T`. -/
theorem abs_strategyPayoff_le {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U.Nonempty)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m))
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    |strategyPayoff f U g c t T x β| ≤ |c| * (T - t) + C_g := by
  rw [strategyPayoff_def, abs_le]
  have ⟨u₀, hu₀⟩ := hU
  refine ⟨?_, csSup_le (nonempty_playerCost_set f hU g c t T x β) ?_⟩
  · exact (abs_le.mp (abs_playerCost_le f hg c htT x _ (β _))).1.trans
      (le_csSup (bddAbove_playerCost_set f U hg c htT x β)
        ⟨_, isControlOn_const hu₀, rfl⟩)
  · rintro _ ⟨u, _, rfl⟩
    exact (abs_le.mp (abs_playerCost_le f hg c htT x u (β u))).2

/-- Perturbed differential game value function `V_c(t, x)` with running cost `c`. -/
noncomputable def valueFun {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf {r | ∃ β, IsNonanticipative U D t T β ∧ r = strategyPayoff f U g c t T x β}

/-- Definitional unfolding of `valueFun`. -/
theorem valueFun_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c t T x =
      sInf {r | ∃ β, IsNonanticipative U D t T β ∧ r = strategyPayoff f U g c t T x β} := by
  rw [valueFun]

/-- Nonemptiness of the nonanticipative-strategy payoff set when `D` is nonempty. -/
theorem nonempty_strategyPayoff_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    {D : Set (EuclideanSpace ℝ (Fin l))} (hD : D.Nonempty)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (c t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    {r | ∃ β, IsNonanticipative U D t T β ∧ r = strategyPayoff f U g c t T x β}.Nonempty := by
  obtain ⟨d₀, hd₀⟩ := hD
  exact ⟨_, _, isNonanticipative_const hd₀, rfl⟩

/-- Lower boundedness of the nonanticipative-strategy payoff set when `U` is nonempty and `t ≤ T`.
-/
theorem bddBelow_strategyPayoff_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U.Nonempty)
    (D : Set (EuclideanSpace ℝ (Fin l)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    BddBelow {r | ∃ β, IsNonanticipative U D t T β ∧ r = strategyPayoff f U g c t T x β} := by
  refine ⟨-(|c| * (T - t) + C_g), ?_⟩
  rintro _ ⟨β, _, rfl⟩
  exact (abs_le.mp (abs_strategyPayoff_le f hU hg c htT x β)).1

/-- Upper boundedness of the nonanticipative-strategy payoff set when `U` is nonempty and `t ≤ T`.
-/
theorem bddAbove_strategyPayoff_set {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U.Nonempty)
    (D : Set (EuclideanSpace ℝ (Fin l)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C_g : ℝ} (hg : IsTargetCost g C_g)
    (c : ℝ) {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    BddAbove {r | ∃ β, IsNonanticipative U D t T β ∧ r = strategyPayoff f U g c t T x β} := by
  refine ⟨|c| * (T - t) + C_g, ?_⟩
  rintro _ ⟨β, _, rfl⟩
  exact (abs_le.mp (abs_strategyPayoff_le f hU hg c htT x β)).2

/-- True backward reachability value function `V^*(t, x) = V_0(t, x)`. -/
noncomputable def valueFunStar {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  valueFun f U D g 0 t T x

/-- Definitional unfolding of `valueFunStar`. -/
theorem valueFunStar_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    valueFunStar f U D g t T x = valueFun f U D g 0 t T x := by
  rw [valueFunStar]

/-- Upper perturbed value function `\overline{V}(t, x) = V_{ε₂}(t, x)`. -/
noncomputable def upperValueFun {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε₂ t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  valueFun f U D g ε₂ t T x

/-- Definitional unfolding of `upperValueFun`. -/
theorem upperValueFun_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε₂ t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    upperValueFun f U D g ε₂ t T x = valueFun f U D g ε₂ t T x := by
  rw [upperValueFun]

/-- Lower perturbed value function `\underline{V}(t, x) = V_{-ε₂}(t, x)`. -/
noncomputable def lowerValueFun {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε₂ t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  valueFun f U D g (-ε₂) t T x

/-- Definitional unfolding of `lowerValueFun`. -/
theorem lowerValueFun_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε₂ t T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lowerValueFun f U D g ε₂ t T x = valueFun f U D g (-ε₂) t T x := by
  rw [lowerValueFun]

/-- Strict subzero level set `{x | V^*(t₀, x) < 0}` is contained in `strategyBRT`. -/
theorem strictSubzero_subset_strategyBRT {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ}
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g) :
    {x | valueFunStar f U D g t₀ T x < 0} ⊆ strategyBRT f U D t₀ T g := by
  intro x hx
  rw [Set.mem_ofPred_eq, valueFunStar_def, valueFun_def] at hx
  obtain ⟨r, ⟨β, hβ, rfl⟩, hr⟩ :=
    (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg 0 hf.le_time x)
      (nonempty_strategyPayoff_set f U hf.nonempty_D g 0 t₀ T x)).mp hx
  refine mem_strategyBRT_iff.mpr ⟨β, hβ, fun u hu ↦ ?_⟩
  have hpc : playerCost f g 0 t₀ T x u (β u) < 0 :=
    (le_csSup (bddAbove_playerCost_set f U hg 0 hf.le_time x β) ⟨u, hu, rfl⟩).trans_lt hr
  rw [playerCost_def] at hpc
  obtain ⟨y, ⟨s, hs, rfl⟩, hy⟩ :=
    (csInf_lt_iff (bddBelow_trajCost_image f hg 0 t₀ T x u (β u))
      (Set.Nonempty.image _ ⟨t₀, left_mem_Icc.mpr hf.le_time⟩)).mp hpc
  rw [trajCost_def, zero_mul, zero_add] at hy
  exact ⟨s, hs, mem_targetSet_iff.mpr hy.le⟩

/-- `strategyBRT` is contained in the nonstrict subzero level set `{x | V^*(t₀, x) ≤ 0}`. -/
theorem strategyBRT_subset_subzero {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ}
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g) :
    strategyBRT f U D t₀ T g ⊆ {x | valueFunStar f U D g t₀ T x ≤ 0} := by
  intro x hx
  obtain ⟨β, hβ, hreach⟩ := mem_strategyBRT_iff.mp hx
  rw [Set.mem_ofPred_eq, valueFunStar_def, valueFun_def]
  refine (csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg 0 hf.le_time x)
    ⟨β, hβ, rfl⟩).trans ?_
  rw [strategyPayoff_def]
  refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g 0 t₀ T x β) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, hs, hgs⟩ := hreach u hu
  rw [playerCost_def]
  refine (csInf_le (bddBelow_trajCost_image f hg 0 t₀ T x u (β u)) ⟨s, hs, rfl⟩).trans ?_
  rw [trajCost_def, zero_mul, zero_add]
  exact mem_targetSet_iff.mp hgs

/-! ### Section 4: Boundedness, Cost Perturbation, Terminal Value, and Target Bounds -/

/-- Uniform bound `|valueFun f U D g c t T x| ≤ |c| * (T - t) + C_g` when `t ≤ T`. -/
theorem abs_valueFun_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    |valueFun f U D g c t T x| ≤ |c| * (T - t) + C_g := by
  rw [valueFun_def, abs_le]
  rcases hf.nonempty_D with ⟨d₀, hd₀⟩
  refine ⟨le_csInf (nonempty_strategyPayoff_set f U hf.nonempty_D g c t T x) ?_, ?_⟩
  · rintro _ ⟨β, _, rfl⟩
    exact (abs_le.mp (abs_strategyPayoff_le f hf.nonempty_U hg c htT x β)).1
  · exact (csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htT x)
      ⟨_, isNonanticipative_const hd₀, rfl⟩).trans
      (abs_le.mp (abs_strategyPayoff_le f hf.nonempty_U hg c htT x _)).2

/-- Monotonicity of `valueFun` with respect to the running cost `c` when `t ≤ T`. -/
theorem valueFun_mono_cost {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c₁ t T x ≤ valueFun f U D g c₂ t T x := by
  rw [valueFun_def, valueFun_def]
  refine le_csInf (nonempty_strategyPayoff_set f U hf.nonempty_D g c₂ t T x) ?_
  rintro _ ⟨β, hβ, rfl⟩
  refine (csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c₁ htT x)
    ⟨β, hβ, rfl⟩).trans ?_
  rw [strategyPayoff_def, strategyPayoff_def]
  refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g c₁ t T x β) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_trans ?_ (le_csSup (bddAbove_playerCost_set f U hg c₂ htT x β) ⟨u, hu, rfl⟩)
  rw [playerCost_def, playerCost_def]
  refine le_csInf (Set.Nonempty.image _ ⟨t, left_mem_Icc.mpr htT⟩) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine (csInf_le (bddBelow_trajCost_image f hg c₁ t T x u (β u)) ⟨τ, hτ, rfl⟩).trans ?_
  rw [trajCost_def, trajCost_def]
  linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hτ.1)]

/-- Perturbation Lipschitz bound `|V_{c₁}(t, x) - V_{c₂}(t, x)| ≤ |c₁ - c₂| * (T - t)`. -/
theorem abs_valueFun_sub_valueFun_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c₁ c₂ : ℝ) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    |valueFun f U D g c₁ t T x - valueFun f U D g c₂ t T x| ≤ |c₁ - c₂| * (T - t) := by
  have hle : ∀ a b : ℝ, valueFun f U D g a t T x - valueFun f U D g b t T x ≤ |a - b| * (T - t) :=
    fun a b ↦ by
      let M : ℝ := |a - b| * (T - t)
      have htraj : ∀ u d, ∀ τ ∈ Icc t T,
          trajCost f g a t T x u d τ ≤ trajCost f g b t T x u d τ + M := fun u d τ hτ ↦ by
        rw [trajCost_def, trajCost_def]
        have hdiff : a * (τ - t) - b * (τ - t) ≤ M := by
          calc a * (τ - t) - b * (τ - t) = (a - b) * (τ - t) := by ring
            _ ≤ |a - b| * (τ - t) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hτ.1)
            _ ≤ |a - b| * (T - t) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t) (abs_nonneg _)
        linarith
      have hpc : ∀ u d, playerCost f g a t T x u d ≤ playerCost f g b t T x u d + M :=
        fun u d ↦ by
          rw [← sub_le_iff_le_add, playerCost_def, playerCost_def]
          refine le_csInf (Set.Nonempty.image _ ⟨t, left_mem_Icc.mpr htT⟩) ?_
          rintro _ ⟨τ, hτ, rfl⟩
          have h1 := csInf_le (bddBelow_trajCost_image f hg a t T x u d) ⟨τ, hτ, rfl⟩
          linarith [htraj u d τ hτ]
      have hsp : ∀ β, strategyPayoff f U g a t T x β ≤ strategyPayoff f U g b t T x β + M :=
        fun β ↦ by
          rw [strategyPayoff_def, strategyPayoff_def]
          refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g a t T x β) ?_
          rintro _ ⟨u, hu, rfl⟩
          have h1 := le_csSup (bddAbove_playerCost_set f U hg b htT x β) ⟨u, hu, rfl⟩
          linarith [hpc u (β u)]
      rw [sub_le_comm, valueFun_def, valueFun_def]
      refine le_csInf (nonempty_strategyPayoff_set f U hf.nonempty_D g b t T x) ?_
      rintro _ ⟨β, hβ, rfl⟩
      have h1 := csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg a htT x) ⟨β, hβ, rfl⟩
      linarith [hsp β]
  exact abs_sub_le_iff.mpr ⟨hle c₁ c₂, by rw [abs_sub_comm]; exact hle c₂ c₁⟩

/-- Ordering `\underline{V}(t, x) ≤ V^*(t, x)` for `0 ≤ ε₂` and `t ≤ T`. -/
theorem lowerValueFun_le_valueFunStar {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    lowerValueFun f U D g ε₂ t T x ≤ valueFunStar f U D g t T x :=
  valueFun_mono_cost hf hg (by linarith) htT x

/-- Ordering `V^*(t, x) ≤ \overline{V}(t, x)` for `0 ≤ ε₂` and `t ≤ T`. -/
theorem valueFunStar_le_upperValueFun {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    valueFunStar f U D g t T x ≤ upperValueFun f U D g ε₂ t T x :=
  valueFun_mono_cost hf hg hε₂ htT x

/-- Perturbation lower bound `\overline{V}(t, x) - ε₂ * (T - t) ≤ V^*(t, x)` for `0 ≤ ε₂` and
`t ≤ T`. -/
theorem upperValueFun_sub_le_valueFunStar {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    upperValueFun f U D g ε₂ t T x - ε₂ * (T - t) ≤ valueFunStar f U D g t T x := by
  have h := (abs_sub_le_iff.mp (abs_valueFun_sub_valueFun_le hf hg ε₂ 0 htT x)).1
  rw [sub_zero, abs_of_nonneg hε₂] at h
  rw [upperValueFun_def, valueFunStar_def]
  linarith

/-- Perturbation upper bound `V^*(t, x) ≤ \underline{V}(t, x) + ε₂ * (T - t)` for `0 ≤ ε₂` and
`t ≤ T`. -/
theorem valueFunStar_le_lowerValueFun_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin m)) :
    valueFunStar f U D g t T x ≤ lowerValueFun f U D g ε₂ t T x + ε₂ * (T - t) := by
  have h := (abs_sub_le_iff.mp (abs_valueFun_sub_valueFun_le hf hg 0 (-ε₂) htT x)).1
  rw [zero_sub, neg_neg, abs_of_nonneg hε₂] at h
  rw [lowerValueFun_def, valueFunStar_def]
  linarith

/-- Terminal value identity `valueFun f U D g c T T x = g x`. -/
theorem valueFun_terminal {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c T T x = g x := by
  have hf_TT : IsGameDynamics f U D T T C₁ C₂ :=
    hf.mono_interval (right_mem_Icc.mpr hf.le_time) (right_mem_Icc.mpr hf.le_time) le_rfl
  have hpc : ∀ u d, IsControlOn U T T u → IsDisturbanceOn D T T d →
      playerCost f g c T T x u d = g x := fun u d hu hd ↦ by
    rw [playerCost_def, Icc_self, Set.image_singleton, trajCost_def, sub_self, mul_zero, zero_add,
      caratheodoryTraj_init hf_TT hu hd x, csInf_singleton]
  rcases hf.nonempty_U with ⟨u₀, hu₀⟩
  rcases hf.nonempty_D with ⟨d₀, hd₀⟩
  have hsp : ∀ β, IsNonanticipative U D T T β → strategyPayoff f U g c T T x β = g x :=
    fun β hβ ↦ by
      rw [strategyPayoff_def]
      have hset : {r | ∃ u, IsControlOn U T T u ∧ r = playerCost f g c T T x u (β u)} = {g x} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu, hr⟩ ↦ hr.trans (hpc u (β u) hu ((isNonanticipative_iff.mp hβ).1 u hu)),
          fun hr ↦ ⟨_, isControlOn_const hu₀, hr.trans (hpc _ _ (isControlOn_const hu₀)
            ((isNonanticipative_iff.mp hβ).1 _ (isControlOn_const hu₀))).symm⟩⟩
      rw [hset, csSup_singleton]
  rw [valueFun_def]
  have hset : {r | ∃ β, IsNonanticipative U D T T β ∧ r = strategyPayoff f U g c T T x β} = {g x} :=
    by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨β, hβ, hr⟩ ↦ hr.trans (hsp β hβ),
        fun hr ↦ ⟨_, isNonanticipative_const hd₀,
          hr.trans (hsp _ (isNonanticipative_const hd₀)).symm⟩⟩
  rw [hset, csInf_singleton]

/-- Pointwise obstacle bound `valueFun f U D g c t T x ≤ g x` for `t ∈ [t₀, T]`. -/
theorem valueFun_le_target {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c t T x ≤ g x := by
  rcases hf.nonempty_D with ⟨d₀, hd₀⟩
  have hf_tT : IsGameDynamics f U D t T C₁ C₂ :=
    hf.mono_interval ht (right_mem_Icc.mpr hf.le_time) ht.2
  rw [valueFun_def]
  refine (csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c ht.2 x)
    ⟨_, isNonanticipative_const hd₀, rfl⟩).trans ?_
  rw [strategyPayoff_def]
  refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g c t T x _) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [playerCost_def]
  refine (csInf_le (bddBelow_trajCost_image f hg c t T x u _)
    ⟨t, left_mem_Icc.mpr ht.2, rfl⟩).trans ?_
  rw [trajCost_def, sub_self, mul_zero, zero_add,
    caratheodoryTraj_init hf_tT hu (isDisturbanceOn_const hd₀) x]

/-- Trajectory-wise obstacle inequality along `[t, T]` (`coro_value_function_decreasing`). -/
theorem sInf_sSup_valueFun_add_cost_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t τ : ℝ} (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T)
    (x : EuclideanSpace ℝ (Fin m)) :
    sInf {r | ∃ β, IsNonanticipative U D t T β ∧
      r = sSup {q | ∃ u, IsControlOn U t T u ∧
        q = valueFun f U D g c τ T (caratheodoryTraj f t x u (β u) T τ) +
          ∫ _ in t..τ, c}} ≤
    sInf {r | ∃ β, IsNonanticipative U D t T β ∧
      r = sSup {q | ∃ u, IsControlOn U t T u ∧
        q = (∫ _ in t..τ, c) + g (caratheodoryTraj f t x u (β u) T τ)}} := by
  have hτ_mem : τ ∈ Icc t₀ T := ⟨ht.1.trans hτ.1, hτ.2⟩
  let Lβ : ((ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) → Set ℝ :=
    fun β ↦ {q | ∃ u, IsControlOn U t T u ∧
      q = valueFun f U D g c τ T (caratheodoryTraj f t x u (β u) T τ) + ∫ _ in t..τ, c}
  let Rβ : ((ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) → Set ℝ :=
    fun β ↦ {q | ∃ u, IsControlOn U t T u ∧
      q = (∫ _ in t..τ, c) + g (caratheodoryTraj f t x u (β u) T τ)}
  let L : Set ℝ := {r | ∃ β, IsNonanticipative U D t T β ∧ r = sSup (Lβ β)}
  let R : Set ℝ := {r | ∃ β, IsNonanticipative U D t T β ∧ r = sSup (Rβ β)}
  change sInf L ≤ sInf R
  have hbdd_L : BddBelow L := by
    refine ⟨-(|c| * (T - τ) + C_g) + ∫ _ in t..τ, c, ?_⟩
    rintro _ ⟨β, _, rfl⟩
    rcases hf.nonempty_U with ⟨u₀, hu₀⟩
    have hbdd_u : BddAbove (Lβ β) := by
      refine ⟨(|c| * (T - τ) + C_g) + ∫ _ in t..τ, c, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      linarith [(abs_le.mp (abs_valueFun_le hf hg c hτ.2
        (caratheodoryTraj f t x u (β u) T τ))).2]
    have h1 := le_csSup hbdd_u ⟨_, isControlOn_const hu₀, rfl⟩
    linarith [(abs_le.mp (abs_valueFun_le hf hg c hτ.2
      (caratheodoryTraj f t x (fun _ ↦ u₀) (β (fun _ ↦ u₀)) T τ))).1]
  rcases hf.nonempty_D with ⟨d₀, hd₀⟩
  have hne_R : R.Nonempty := ⟨_, _, isNonanticipative_const hd₀, rfl⟩
  refine le_csInf hne_R ?_
  rintro _ ⟨β, hβ, rfl⟩
  refine (csInf_le hbdd_L ⟨β, hβ, rfl⟩).trans ?_
  have hbdd_u : BddAbove (Rβ β) := by
    refine ⟨(∫ _ in t..τ, c) + C_g, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    linarith [(abs_le.mp (hg.norm_le (caratheodoryTraj f t x u (β u) T τ))).2]
  rcases hf.nonempty_U with ⟨u₀, hu₀⟩
  have hne_u : (Lβ β).Nonempty := ⟨_, _, isControlOn_const hu₀, rfl⟩
  refine csSup_le hne_u ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_trans ?_ (le_csSup hbdd_u ⟨u, hu, rfl⟩)
  linarith [valueFun_le_target hf hg c hτ_mem (caratheodoryTraj f t x u (β u) T τ)]

end Papers.arxiv_2503_23912
