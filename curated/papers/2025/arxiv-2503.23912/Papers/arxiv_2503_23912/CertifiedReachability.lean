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

public import PaperLib.Analysis.Viscosity.HamiltonJacobiComparison
public import PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi
public import Papers.arxiv_2503_23912.ViscositySolution

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Certified Approximate Reachability (CARe) Error Bounds and Double-Integrator Case Study

Formalization of the DeepReach training losses, quantifier-free SMT certification queries,
certified error bounds on the true reachability value function `V^*`, backward reachable tube
over- and under-approximations, curriculum training objective and Algorithm 1 transitions, and the
Section 6 double-integrator verification case study:

1. DeepReach terminal residual `deepreachBoundaryLoss`, PDE residual `deepreachPdeLoss`, and total
   weighted loss `deepreachLoss` (`\eqref{eq_deepreach_loss_func}`).
2. Quantifier-free SMT falsification predicates `IsSmtBoundaryCex`, `IsSmtPdeCex`, and
   `IsSmtCounterexample`, absolute-value query splitting (`isSmtBoundaryCex_iff_split`,
   `isSmtPdeCex_iff_split`), and certified uniform loss bounds `HasBoundedDeepreachLoss` deduced
   from SMT unsatisfiability (`hasBoundedDeepreachLoss_of_unsat`).
3. Direct finite-speed cone and global comparison bounds (`valueFunStar_le_nn_add_on_cone`,
   `nn_sub_le_valueFunStar_on_cone`, `abs_valueFunStar_sub_nn_le_on_cone`,
   `abs_valueFunStar_sub_nn_le_on_cone_of_unsat`, `abs_valueFunStar_sub_nn_le`) proving
   `\eqref{eq_value_func_star_nn_bounded}` without assuming global viscosity properties of the
   auxiliary value functions `\overline{V}` and `\underline{V}`, together with certified BRT
   under- and over-approximations (`underApproxBRT_subset_strategyBRT_cone`,
   `strategyBRT_inter_subset_overApproxBRT_cone`, `underApproxBRT_subset_strategyBRT`,
   `strategyBRT_subset_overApproxBRT`) and exact recovery at zero loss.
4. Minimax batch training objective (`careBatchObjective`), curriculum algorithm phases and step
   transitions (`TrainingPhase`, `CurriculumIterate`, `alg1Step`), and complete end-to-end
   certification of the Section 6 double-integrator system (`doubleIntegratorDynamics`,
   `doubleIntegratorTarget`, `hamiltonian_doubleIntegrator`, `doubleIntegrator_care_certification`).

## Main declarations

* `Papers.«arxiv-2503.23912».deepreachBoundaryLoss`, `Papers.«arxiv-2503.23912».deepreachPdeLoss`,
  `Papers.«arxiv-2503.23912».deepreachLoss`, `Papers.«arxiv-2503.23912».IsSmtCounterexample`,
  `Papers.«arxiv-2503.23912».HasBoundedDeepreachLoss`.
* `Papers.«arxiv-2503.23912».abs_valueFunStar_sub_nn_le_on_cone`,
  `Papers.«arxiv-2503.23912».abs_valueFunStar_sub_nn_le_on_cone_of_unsat`,
  `Papers.«arxiv-2503.23912».abs_valueFunStar_sub_nn_le`,
  `Papers.«arxiv-2503.23912».underApproxBRT_subset_strategyBRT_cone`,
  `Papers.«arxiv-2503.23912».strategyBRT_inter_subset_overApproxBRT_cone`.
* `Papers.«arxiv-2503.23912».careBatchObjective`, `Papers.«arxiv-2503.23912».TrainingPhase`,
  `Papers.«arxiv-2503.23912».CurriculumIterate`, `Papers.«arxiv-2503.23912».alg1Step`,
  `Papers.«arxiv-2503.23912».doubleIntegratorDynamics`,
  `Papers.«arxiv-2503.23912».doubleIntegratorTarget`,
  `Papers.«arxiv-2503.23912».doubleIntegrator_care_certification`.

## Source correspondence

* `sec3_deepreach.tex` (`\eqref{eq_deepreach_loss_func}`): `deepreachBoundaryLoss`,
  `deepreachPdeLoss`, `deepreachLoss`.
* `sec4_SMT.tex` (`\eqref{formula_1}`–`\eqref{formula_2}`) and `sec6_case_study.tex`:
  `IsSmtBoundaryCex`, `IsSmtPdeCex`, `IsSmtCounterexample`, `isSmtBoundaryCex_iff_split`,
  `HasBoundedDeepreachLoss`, `hasBoundedDeepreachLoss_of_unsat`.
* `sec5_e_accurate.tex` (`\eqref{eq_value_func_star_nn_bounded}`):
  `abs_valueFunStar_sub_nn_le_on_cone`, `abs_valueFunStar_sub_nn_le`, and BRT inclusion theorems.
* `sec6_case_study.tex` (`\label{alg:1}`): `careBatchObjective`, `TrainingPhase`,
  `CurriculumIterate`, `alg1Step`, `doubleIntegratorDynamics`, `doubleIntegratorTarget`,
  `doubleIntegrator_care_certification`.
-/

public section

open Filter Function InnerProductSpace Metric Set
open scoped BigOperators Gradient NNReal Topology

namespace Papers.arxiv_2503_23912

/-! ### Section 1: DeepReach Losses and Quantifier-Free SMT Queries -/

section DeepreachAndSMT

/-- DeepReach terminal boundary residual `|V_θ(T, x) - g(x)|` (`\mathcal{L}_1` in
`\eqref{eq_deepreach_loss_func}`). -/
def deepreachBoundaryLoss {m : ℕ}
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  |Vθ T x - g x|

/-- Definitional unfolding of `deepreachBoundaryLoss`. -/
theorem deepreachBoundaryLoss_def {m : ℕ}
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    deepreachBoundaryLoss Vθ g T x = |Vθ T x - g x| := by
  rw [deepreachBoundaryLoss]

/-- Nonnegativity of `deepreachBoundaryLoss`. -/
@[simp]
theorem deepreachBoundaryLoss_nonneg {m : ℕ}
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ deepreachBoundaryLoss Vθ g T x := by
  rw [deepreachBoundaryLoss_def]
  exact abs_nonneg _

/-- DeepReach HJB-PDE residual `|∂_t V_θ(t, x) + min 0 (H(t, x, ∇_x V_θ))|` (`\mathcal{L}_2` in
`\eqref{eq_deepreach_loss_func}`). -/
noncomputable def deepreachPdeLoss {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  |deriv (fun r ↦ Vθ r x) t + min 0 (hamiltonian f U D t x (gradient (Vθ t) x))|

/-- Definitional unfolding of `deepreachPdeLoss`. -/
theorem deepreachPdeLoss_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    deepreachPdeLoss f U D Vθ t x =
      |deriv (fun r ↦ Vθ r x) t + min 0 (hamiltonian f U D t x (gradient (Vθ t) x))| := by
  rw [deepreachPdeLoss]

/-- Nonnegativity of `deepreachPdeLoss`. -/
@[simp]
theorem deepreachPdeLoss_nonneg {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ deepreachPdeLoss f U D Vθ t x := by
  rw [deepreachPdeLoss_def]
  exact abs_nonneg _

/-- Combined DeepReach training loss `\1(t = T) \mathcal{L}_1 + \lambda \mathcal{L}_2`
(`\eqref{eq_deepreach_loss_func}`). -/
noncomputable def deepreachLoss {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T lam t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (if t = T then deepreachBoundaryLoss Vθ g T x else 0) + lam * deepreachPdeLoss f U D Vθ t x

/-- Definitional unfolding of `deepreachLoss`. -/
theorem deepreachLoss_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T lam t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    deepreachLoss f U D Vθ g T lam t x =
      (if t = T then deepreachBoundaryLoss Vθ g T x else 0) +
        lam * deepreachPdeLoss f U D Vθ t x := by
  rw [deepreachLoss]

/-- Terminal-time evaluation of `deepreachLoss`. -/
@[simp]
theorem deepreachLoss_terminal {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T lam : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    deepreachLoss f U D Vθ g T lam T x =
      deepreachBoundaryLoss Vθ g T x + lam * deepreachPdeLoss f U D Vθ T x := by
  rw [deepreachLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Interior-time evaluation of `deepreachLoss` for `t ≠ T`. -/
theorem deepreachLoss_ne_terminal {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T lam : ℝ) {t : ℝ} (ht : t ≠ T) (x : EuclideanSpace ℝ (Fin m)) :
    deepreachLoss f U D Vθ g T lam t x = lam * deepreachPdeLoss f U D Vθ t x := by
  rw [deepreachLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht, zero_add]

/-- Nonnegativity of `deepreachLoss` when `0 ≤ lam`. -/
theorem deepreachLoss_nonneg {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ deepreachLoss f U D Vθ g T lam t x := by
  rw [deepreachLoss_def]
  have h1 : 0 ≤ if t = T then deepreachBoundaryLoss Vθ g T x else 0 := by
    split_ifs
    · exact deepreachBoundaryLoss_nonneg Vθ g T x
    · exact le_rfl
  exact add_nonneg h1 (mul_nonneg hlam (deepreachPdeLoss_nonneg f U D Vθ t x))

/-- SMT boundary counterexample predicate (`\eqref{formula_1}`): `x ∈ X` with
`|V_θ(T, x) - g(x)| > ε₁`. -/
def IsSmtBoundaryCex {m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T ε₁ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ X ∧ ε₁ < deepreachBoundaryLoss Vθ g T x

/-- Definitional unfolding of `IsSmtBoundaryCex`. -/
theorem isSmtBoundaryCex_def {m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (T ε₁ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    IsSmtBoundaryCex X Vθ g T ε₁ x = (x ∈ X ∧ ε₁ < deepreachBoundaryLoss Vθ g T x) := by
  rw [IsSmtBoundaryCex]

/-- Characterization of `IsSmtBoundaryCex`. -/
@[simp, grind =]
theorem isSmtBoundaryCex_iff {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {T ε₁ : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    IsSmtBoundaryCex X Vθ g T ε₁ x ↔ x ∈ X ∧ ε₁ < deepreachBoundaryLoss Vθ g T x := by
  rw [isSmtBoundaryCex_def]

/-- Parallel split of the SMT boundary query (`sec6_case_study.tex:72-75`) into signed linear
inequalities `V_θ(T, x) - g(x) > ε₁` and `V_θ(T, x) - g(x) < -ε₁`. -/
theorem isSmtBoundaryCex_iff_split {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {T ε₁ : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    IsSmtBoundaryCex X Vθ g T ε₁ x ↔
      (x ∈ X ∧ ε₁ < Vθ T x - g x) ∨ (x ∈ X ∧ Vθ T x - g x < -ε₁) := by
  rw [isSmtBoundaryCex_iff, deepreachBoundaryLoss_def, lt_abs, lt_neg]
  tauto

/-- SMT PDE counterexample predicate (`\eqref{formula_2}`): `(t, x) ∈ [t₀, T] × X` with
`|∂_t V_θ(t, x) + min 0 (H(t, x, ∇_x V_θ))| > ε₂`. -/
def IsSmtPdeCex {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₂ : ℝ) (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ X ∧ t ∈ Icc t₀ T ∧ ε₂ < deepreachPdeLoss f U D Vθ t x

/-- Definitional unfolding of `IsSmtPdeCex`. -/
theorem isSmtPdeCex_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₂ : ℝ) (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    IsSmtPdeCex f U D X t₀ T ε₂ Vθ t x =
      (x ∈ X ∧ t ∈ Icc t₀ T ∧ ε₂ < deepreachPdeLoss f U D Vθ t x) := by
  rw [IsSmtPdeCex]

/-- Characterization of `IsSmtPdeCex`. -/
@[simp, grind =]
theorem isSmtPdeCex_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₂ : ℝ} {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    IsSmtPdeCex f U D X t₀ T ε₂ Vθ t x ↔
      x ∈ X ∧ t ∈ Icc t₀ T ∧ ε₂ < deepreachPdeLoss f U D Vθ t x := by
  rw [isSmtPdeCex_def]

/-- Combined SMT falsification formula (`\eqref{formula_1} ∨ \eqref{formula_2}`). -/
def IsSmtCounterexample {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₁ ε₂ : ℝ)
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsSmtBoundaryCex X Vθ g T ε₁ x ∨ IsSmtPdeCex f U D X t₀ T ε₂ Vθ t x

/-- Definitional unfolding of `IsSmtCounterexample`. -/
theorem isSmtCounterexample_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₁ ε₂ : ℝ)
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    IsSmtCounterexample f U D X t₀ T ε₁ ε₂ Vθ g t x =
      (IsSmtBoundaryCex X Vθ g T ε₁ x ∨ IsSmtPdeCex f U D X t₀ T ε₂ Vθ t x) := by
  rw [IsSmtCounterexample]

/-- Characterization of `IsSmtCounterexample`. -/
@[simp, grind =]
theorem isSmtCounterexample_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₁ ε₂ : ℝ}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    IsSmtCounterexample f U D X t₀ T ε₁ ε₂ Vθ g t x ↔
      IsSmtBoundaryCex X Vθ g T ε₁ x ∨ IsSmtPdeCex f U D X t₀ T ε₂ Vθ t x := by
  rw [isSmtCounterexample_def]

/-- Uniform formal loss certificate: `deepreachBoundaryLoss ≤ ε₁` on `X` and
`deepreachPdeLoss ≤ ε₂` on `[t₀, T] × X`. -/
def HasBoundedDeepreachLoss {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₁ ε₂ : ℝ)
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ x ∈ X, deepreachBoundaryLoss Vθ g T x ≤ ε₁) ∧
    ∀ t ∈ Icc t₀ T, ∀ x ∈ X, deepreachPdeLoss f U D Vθ t x ≤ ε₂

/-- Definitional unfolding of `HasBoundedDeepreachLoss`. -/
theorem hasBoundedDeepreachLoss_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (t₀ T ε₁ ε₂ : ℝ)
    (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    HasBoundedDeepreachLoss f U D X t₀ T ε₁ ε₂ Vθ g =
      ((∀ x ∈ X, deepreachBoundaryLoss Vθ g T x ≤ ε₁) ∧
        ∀ t ∈ Icc t₀ T, ∀ x ∈ X, deepreachPdeLoss f U D Vθ t x ≤ ε₂) := by
  rw [HasBoundedDeepreachLoss]

/-- Characterization of `HasBoundedDeepreachLoss`. -/
@[simp, grind =]
theorem hasBoundedDeepreachLoss_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₁ ε₂ : ℝ}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    HasBoundedDeepreachLoss f U D X t₀ T ε₁ ε₂ Vθ g ↔
      (∀ x ∈ X, deepreachBoundaryLoss Vθ g T x ≤ ε₁) ∧
        ∀ t ∈ Icc t₀ T, ∀ x ∈ X, deepreachPdeLoss f U D Vθ t x ≤ ε₂ := by
  rw [hasBoundedDeepreachLoss_def]

/-- Equivalence between `HasBoundedDeepreachLoss` and unsatisfiability of `IsSmtCounterexample`. -/
theorem hasBoundedDeepreachLoss_iff_not_smtCounterexample {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₁ ε₂ : ℝ}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    HasBoundedDeepreachLoss f U D X t₀ T ε₁ ε₂ Vθ g ↔
      ∀ t x, ¬ IsSmtCounterexample f U D X t₀ T ε₁ ε₂ Vθ g t x := by
  rw [hasBoundedDeepreachLoss_iff]
  constructor
  · rintro ⟨h1, h2⟩ t x (hb | hp)
    · exact not_lt_of_ge (h1 x (isSmtBoundaryCex_iff.mp hb).1) (isSmtBoundaryCex_iff.mp hb).2
    · have hp' := isSmtPdeCex_iff.mp hp
      exact not_lt_of_ge (h2 t hp'.2.1 x hp'.1) hp'.2.2
  · intro hunsat
    refine ⟨fun x hx ↦ le_of_not_gt fun hgt ↦ hunsat 0 x (Or.inl ⟨hx, hgt⟩),
      fun t ht x hx ↦ le_of_not_gt fun hgt ↦ hunsat t x (Or.inr ⟨hx, ht, hgt⟩)⟩

/-- Soundness of SMT unsatisfiability certification: if no counterexample exists for
`\eqref{formula_1} ∨ \eqref{formula_2}`, then `HasBoundedDeepreachLoss` holds. -/
theorem hasBoundedDeepreachLoss_of_unsat {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₁ ε₂ : ℝ}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hunsat : ∀ t x, ¬ IsSmtCounterexample f U D X t₀ T ε₁ ε₂ Vθ g t x) :
    HasBoundedDeepreachLoss f U D X t₀ T ε₁ ε₂ Vθ g :=
  hasBoundedDeepreachLoss_iff_not_smtCounterexample.mpr hunsat

/-- Domain restriction monotonicity for `HasBoundedDeepreachLoss`. -/
theorem HasBoundedDeepreachLoss.mono {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {X X' : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ T ε₁ ε₂ : ℝ}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : HasBoundedDeepreachLoss f U D X t₀ T ε₁ ε₂ Vθ g) (hsub : X' ⊆ X) :
    HasBoundedDeepreachLoss f U D X' t₀ T ε₁ ε₂ Vθ g :=
  ⟨fun x hx ↦ (hasBoundedDeepreachLoss_iff.mp h).1 x (hsub hx),
    fun t ht x hx ↦ (hasBoundedDeepreachLoss_iff.mp h).2 t ht x (hsub hx)⟩

end DeepreachAndSMT

/-! ### Section 2: Certified Value Bounds (`\eqref{eq_value_func_star_nn_bounded}`) and BRTs -/

section CertifiedBounds

private lemma contDiffOn_add_affine_time {m : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} (hV : ContDiffOn ℝ 1 (Function.uncurry Vθ) (I ×ˢ Ω))
    (a b T : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ Vθ t x + a + b * (T - t)) (I ×ˢ Ω) := by
  have hlin : ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ a + b * (T - q.1))
      (I ×ˢ Ω) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))).contDiffOn
  have heq : Function.uncurry (fun t x ↦ Vθ t x + a + b * (T - t)) =
      fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ Function.uncurry Vθ q + (a + b * (T - q.1)) := by
    ext ⟨t, x⟩
    simp only [Function.uncurry_def]
    ring
  rw [heq]
  exact hV.add hlin

private lemma continuousOn_add_affine_time {m : ℕ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV : ContinuousOn (Function.uncurry Vθ) (I ×ˢ Ω)) (a b T : ℝ) :
    ContinuousOn (Function.uncurry fun t x ↦ Vθ t x + a + b * (T - t)) (I ×ˢ Ω) := by
  have hlin : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ a + b * (T - q.1))
      (I ×ˢ Ω) :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_fst)))
      |>.continuousOn
  have heq : Function.uncurry (fun t x ↦ Vθ t x + a + b * (T - t)) =
      fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ Function.uncurry Vθ q + (a + b * (T - q.1)) := by
    ext ⟨t, x⟩
    simp only [Function.uncurry_def]
    ring
  rw [heq]
  exact hV.add hlin

private lemma deriv_add_affine_time {m : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hIΩ : IsOpen (I ×ˢ Ω)) {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV : ContDiffOn ℝ 1 (Function.uncurry Vθ) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Ω) (a b T : ℝ) :
    deriv (fun r ↦ Vθ r x + a + b * (T - r)) t = deriv (fun r ↦ Vθ r x) t - b := by
  have hdiffV : DifferentiableAt ℝ (fun r ↦ Vθ r x) t := by
    have hcd := hV.contDiffAt (hIΩ.mem_nhds (mk_mem_prod ht hx))
    have hline : DifferentiableAt ℝ (fun r : ℝ ↦ (r, x)) t :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x)
    exact (hcd.differentiableAt one_ne_zero).comp t hline
  have hlin : HasDerivAt (fun r : ℝ ↦ a + b * (T - r)) (-b) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t := (hasDerivAt_id t).const_sub T
    simpa using (h1.const_mul b).const_add a
  have hsum : HasDerivAt (fun r ↦ Vθ r x + a + b * (T - r))
      (deriv (fun r ↦ Vθ r x) t - b) t := by
    have hadd : HasDerivAt (fun r ↦ Vθ r x + (a + b * (T - r)))
        (deriv (fun r ↦ Vθ r x) t - b) t :=
      (hdiffV.hasDerivAt.add hlin).congr_deriv (by ring)
    have hfn : (fun r ↦ Vθ r x + (a + b * (T - r))) =
        fun r ↦ Vθ r x + a + b * (T - r) := by
      ext r; ring
    exact hfn ▸ hadd
  exact hsum.deriv

private lemma gradient_add_affine_time {m : ℕ} (Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (t a b T : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y ↦ Vθ t y + a + b * (T - t)) x = gradient (Vθ t) x := by
  have hf : fderiv ℝ (fun y ↦ Vθ t y + a + b * (T - t)) x = fderiv ℝ (Vθ t) x := by
    have heq : (fun y ↦ Vθ t y + a + b * (T - t)) = fun y ↦ Vθ t y + (a + b * (T - t)) := by
      ext y; ring
    rw [heq]
    exact fderiv_add_const _
  simp only [gradient, hf]

private lemma min_hamiltonian_comparison_hyps {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        min 0 (hamiltonian f U D q.1.1 q.1.2 q.2.2))
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) ∧
    (∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ (r₁ r₂ : ℝ) (p : EuclideanSpace ℝ (Fin m)),
      r₁ ≤ r₂ → min 0 (hamiltonian f U D t x p) ≤ min 0 (hamiltonian f U D t x p)) ∧
    (∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ (_ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin m)),
      |min 0 (hamiltonian f U D t x p₁) - min 0 (hamiltonian f U D t x p₂)| ≤
        C₁ * ‖p₁ - p₂‖) ∧
    ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r : ℝ, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        min 0 (hamiltonian f U D t x (α • (x - y))) -
          min 0 (hamiltonian f U D t y (α • (x - y))) ≤
          ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · simpa only [add_zero] using continuousOn_min_hamiltonian_add hf Ω 0 0
  · intro t ht x _ _ p₁ p₂
    simpa only [add_zero] using
      abs_min_hamiltonian_add_sub_le hf 0 0 (Ioo_subset_Icc_self ht) x p₁ p₂
  · intro M hM
    obtain ⟨ω, hω1, hω2⟩ := exists_modulus_min_hamiltonian_add hf Ω 0 0 M hM
    exact ⟨ω, hω1, fun t ht x hx y hy r hr α hα ↦ by
      simpa only [add_zero] using hω2 t ht x hx y hy r hr α hα⟩

/-- Certified upper bound on `V^*` on a finite-speed cone: if `V_θ` satisfies one-sided terminal
and PDE residual bounds `g x ≤ V_θ(T, x) + ε₁` on `closedBall x₁ (C₁ * (T - t₁) + ρ)` and
`∂_t V_θ + min 0 H ≤ ε₂` on `(t₀, T) × Ω`, then `V^*(t₁, x₁) ≤ V_θ(t₁, x₁) + ε₁ + ε₂ (T - t₁)`.
-/
theorem valueFunStar_le_nn_add_on_cone {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {x₁ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : closedBall x₁ (C₁ * (T - t₁) + ρ) ⊆ Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ}
    (hbd_term : ∀ x ∈ closedBall x₁ (C₁ * (T - t₁) + ρ), g x ≤ Vθ T x + ε₁)
    (hbd_pde : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω,
      deriv (fun r ↦ Vθ r x) t + min 0 (hamiltonian f U D t x (gradient (Vθ t) x)) ≤ ε₂) :
    valueFunStar f U D g t₁ T x₁ ≤ Vθ t₁ x₁ + ε₁ + ε₂ * (T - t₁) := by
  let V_upper : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun t x ↦ Vθ t x + ε₁ + ε₂ * (T - t)
  have hIΩ : IsOpen (Ioo t₀ T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hV_upper_sup : TauCeti.PDE.IsBackwardHJSupersolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p)) (Ioo t₀ T) Ω V_upper := by
    rw [TauCeti.PDE.isBackwardHJSupersolutionOn_iff_classical hIΩ
      (contDiffOn_add_affine_time hV_cd ε₁ ε₂ T)]
    intro t ht x hx
    rw [deriv_add_affine_time hIΩ hV_cd ht hx, gradient_add_affine_time]
    linarith [hbd_pde t ht x hx]
  have hVstar_sub : TauCeti.PDE.IsBackwardHJSubsolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p)) (Ioo t₀ T) Ω
      (fun t x ↦ valueFunStar f U D g t T x) :=
    (TauCeti.PDE.isBackwardHJSolutionOn_iff.mp
      (valueFunStar_isBackwardHJSolutionOn haut hf hg)).1.mono hIΩ Subset.rfl (subset_univ _)
  have hterm : ∀ x ∈ closedBall x₁ (C₁ * (T - t₁) + ρ),
      valueFunStar f U D g T T x ≤ V_upper T x := fun x hx ↦ by
    rw [valueFunStar_def, valueFun_terminal hf 0 x]
    dsimp only [V_upper]
    simpa [sub_self, mul_zero, add_zero] using hbd_term x hx
  obtain ⟨hF_cont, hF_anti, hF_speed, hF_mod⟩ := min_hamiltonian_comparison_hyps hf Ω
  exact TauCeti.PDE.le_on_cone_of_isBackwardHJSubsolutionOn ht₀T ht₁ hf.nonneg_bound hρ hcone
    ((continuousOn_valueFunStar hf hg).mono (prod_mono Subset.rfl (subset_univ _)))
    (continuousOn_add_affine_time hV_cont ε₁ ε₂ T)
    hVstar_sub hV_upper_sup hterm hF_cont hF_anti hF_speed hF_mod

/-- Certified lower bound on `V^*` on a finite-speed cone: if `V_θ` satisfies one-sided terminal
and PDE residual bounds `V_θ(T, x) - ε₁ ≤ g x` on `closedBall x₁ (C₁ * (T - t₁) + ρ)` and
`-ε₂ ≤ ∂_t V_θ + min 0 H` on `(t₀, T) × Ω`, then `V_θ(t₁, x₁) - ε₁ - ε₂ (T - t₁) ≤ V^*(t₁, x₁)`.
-/
theorem nn_sub_le_valueFunStar_on_cone {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {x₁ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : closedBall x₁ (C₁ * (T - t₁) + ρ) ⊆ Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ}
    (hbd_term : ∀ x ∈ closedBall x₁ (C₁ * (T - t₁) + ρ), Vθ T x - ε₁ ≤ g x)
    (hbd_pde : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω,
      -ε₂ ≤ deriv (fun r ↦ Vθ r x) t + min 0 (hamiltonian f U D t x (gradient (Vθ t) x))) :
    Vθ t₁ x₁ - ε₁ - ε₂ * (T - t₁) ≤ valueFunStar f U D g t₁ T x₁ := by
  let V_lower : ℝ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun t x ↦ Vθ t x + (-ε₁) + (-ε₂) * (T - t)
  have hIΩ : IsOpen (Ioo t₀ T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hV_lower_sub : TauCeti.PDE.IsBackwardHJSubsolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p)) (Ioo t₀ T) Ω V_lower := by
    rw [TauCeti.PDE.isBackwardHJSubsolutionOn_iff_classical hIΩ
      (contDiffOn_add_affine_time hV_cd (-ε₁) (-ε₂) T)]
    intro t ht x hx
    rw [deriv_add_affine_time hIΩ hV_cd ht hx, gradient_add_affine_time]
    linarith [hbd_pde t ht x hx]
  have hVstar_sup : TauCeti.PDE.IsBackwardHJSupersolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p)) (Ioo t₀ T) Ω
      (fun t x ↦ valueFunStar f U D g t T x) :=
    (TauCeti.PDE.isBackwardHJSolutionOn_iff.mp
      (valueFunStar_isBackwardHJSolutionOn haut hf hg)).2.mono hIΩ Subset.rfl (subset_univ _)
  have hterm : ∀ x ∈ closedBall x₁ (C₁ * (T - t₁) + ρ),
      V_lower T x ≤ valueFunStar f U D g T T x := fun x hx ↦ by
    rw [valueFunStar_def, valueFun_terminal hf 0 x]
    dsimp only [V_lower]
    simpa [sub_self, mul_zero, add_zero, ← sub_eq_add_neg] using hbd_term x hx
  obtain ⟨hF_cont, hF_anti, hF_speed, hF_mod⟩ := min_hamiltonian_comparison_hyps hf Ω
  have hres := TauCeti.PDE.le_on_cone_of_isBackwardHJSubsolutionOn ht₀T ht₁ hf.nonneg_bound hρ
    hcone (continuousOn_add_affine_time hV_cont (-ε₁) (-ε₂) T)
    ((continuousOn_valueFunStar hf hg).mono (prod_mono Subset.rfl (subset_univ _)))
    hV_lower_sub hVstar_sup hterm hF_cont hF_anti hF_speed hF_mod
  linarith

/-- Certified two-sided error bound on a finite-speed cone
(`\eqref{eq_value_func_star_nn_bounded}`): if `HasBoundedDeepreachLoss` holds on an open domain `Ω`
containing the backward dependence cone `closedBall x₁ (C₁ * (T - t₁) + ρ)`, then
`|V^*(t₁, x₁) - V_θ(t₁, x₁)| ≤ ε₁ + ε₂ * (T - t₁)`. -/
theorem abs_valueFunStar_sub_nn_le_on_cone {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {x₁ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : closedBall x₁ (C₁ * (T - t₁) + ρ) ⊆ Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Ω t₀ T ε₁ ε₂ Vθ g) :
    |valueFunStar f U D g t₁ T x₁ - Vθ t₁ x₁| ≤ ε₁ + ε₂ * (T - t₁) := by
  have h1 : ∀ x ∈ closedBall x₁ (C₁ * (T - t₁) + ρ), |Vθ T x - g x| ≤ ε₁ := fun x hx ↦ by
    simpa [deepreachBoundaryLoss_def] using (hasBoundedDeepreachLoss_iff.mp hcert).1 x (hcone hx)
  have h2 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, deepreachPdeLoss f U D Vθ t x ≤ ε₂ := fun t ht x hx ↦
    (hasBoundedDeepreachLoss_iff.mp hcert).2 t (Ioo_subset_Icc_self ht) x hx
  have hupper := valueFunStar_le_nn_add_on_cone (ε₁ := ε₁) (ε₂ := ε₂)
    ht₀T haut hf hg hΩ ht₁ hρ hcone hV_cont hV_cd
    (fun x hx ↦ by linarith [(abs_le.mp (h1 x hx)).1])
    (fun t ht x hx ↦ (abs_le.mp (by simpa [deepreachPdeLoss_def] using h2 t ht x hx)).2)
  have hlower := nn_sub_le_valueFunStar_on_cone (ε₁ := ε₁) (ε₂ := ε₂)
    ht₀T haut hf hg hΩ ht₁ hρ hcone hV_cont hV_cd
    (fun x hx ↦ by linarith [(abs_le.mp (h1 x hx)).2])
    (fun t ht x hx ↦ (abs_le.mp (by simpa [deepreachPdeLoss_def] using h2 t ht x hx)).1)
  rw [abs_le]
  constructor <;> linarith

/-- End-to-end cone certification from SMT unsatisfiability: if `IsSmtCounterexample` is
unsatisfiable on `[t₀, T] × Ω`, then `|V^*(t₁, x₁) - V_θ(t₁, x₁)| ≤ ε₁ + ε₂ * (T - t₁)` on every
point whose backward cone `closedBall x₁ (C₁ * (T - t₁) + ρ)` lies in `Ω`. -/
theorem abs_valueFunStar_sub_nn_le_on_cone_of_unsat {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {x₁ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : closedBall x₁ (C₁ * (T - t₁) + ρ) ⊆ Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ}
    (hunsat : ∀ t x, ¬ IsSmtCounterexample f U D Ω t₀ T ε₁ ε₂ Vθ g t x) :
    |valueFunStar f U D g t₁ T x₁ - Vθ t₁ x₁| ≤ ε₁ + ε₂ * (T - t₁) :=
  abs_valueFunStar_sub_nn_le_on_cone ht₀T haut hf hg hΩ ht₁ hρ hcone hV_cont hV_cd
    (hasBoundedDeepreachLoss_of_unsat hunsat)

/-- Global certified error bound `\eqref{eq_value_func_star_nn_bounded}` on `[t₀, T] × ℝ^m`. -/
theorem abs_valueFunStar_sub_nn_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Set.univ))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Set.univ))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Set.univ t₀ T ε₁ ε₂ Vθ g)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (x₁ : EuclideanSpace ℝ (Fin m)) :
    |valueFunStar f U D g t₁ T x₁ - Vθ t₁ x₁| ≤ ε₁ + ε₂ * (T - t₁) :=
  abs_valueFunStar_sub_nn_le_on_cone ht₀T haut hf hg isOpen_univ ht₁ zero_lt_one (subset_univ _)
    hV_cont hV_cd hcert

/-- Global certified error bound `\eqref{eq_value_func_star_nn_bounded}` from SMT unsatisfiability
on `[t₀, T] × ℝ^m`. -/
theorem abs_valueFunStar_sub_nn_le_of_unsat {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Set.univ))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Set.univ))
    {ε₁ ε₂ : ℝ}
    (hunsat : ∀ t x, ¬ IsSmtCounterexample f U D Set.univ t₀ T ε₁ ε₂ Vθ g t x)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (x₁ : EuclideanSpace ℝ (Fin m)) :
    |valueFunStar f U D g t₁ T x₁ - Vθ t₁ x₁| ≤ ε₁ + ε₂ * (T - t₁) :=
  abs_valueFunStar_sub_nn_le ht₀T haut hf hg hV_cont hV_cd
    (hasBoundedDeepreachLoss_of_unsat hunsat) ht₁ x₁

/-- Exact recovery of `valueFunStar` on a finite-speed cone when `ε₁ = 0` and `ε₂ = 0`. -/
theorem valueFunStar_eq_nn_on_cone_of_zero_loss {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {x₁ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hcone : closedBall x₁ (C₁ * (T - t₁) + ρ) ⊆ Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    (hcert : HasBoundedDeepreachLoss f U D Ω t₀ T 0 0 Vθ g) :
    valueFunStar f U D g t₁ T x₁ = Vθ t₁ x₁ := by
  have hbd := abs_valueFunStar_sub_nn_le_on_cone ht₀T haut hf hg hΩ ht₁ hρ hcone hV_cont hV_cd hcert
  rw [zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at hbd
  exact hbd

/-- Cone-localized certified BRT under-approximation: states whose backward cone lies inside the
certified open domain `Ω` and satisfy `V_θ(t₀, x) < -(ε₁ + ε₂ * (T - t₀))` belong to
`strategyBRT f U D t₀ T g`. -/
theorem underApproxBRT_subset_strategyBRT_cone {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Ω t₀ T ε₁ ε₂ Vθ g) :
    {x | (∃ ρ > 0, closedBall x (C₁ * (T - t₀) + ρ) ⊆ Ω) ∧
        Vθ t₀ x < -(ε₁ + ε₂ * (T - t₀))} ⊆
      strategyBRT f U D t₀ T g := by
  rintro x ⟨⟨ρ, hρ, hcone⟩, hx_lt⟩
  have hbd := abs_valueFunStar_sub_nn_le_on_cone ht₀T haut hf hg hΩ (left_mem_Icc.mpr ht₀T.le)
    hρ hcone hV_cont hV_cd hcert
  have hstar_lt : valueFunStar f U D g t₀ T x < 0 := by linarith [(abs_le.mp hbd).2]
  exact strictSubzero_subset_strategyBRT hf hg hstar_lt

/-- Cone-localized certified BRT over-approximation: states in `strategyBRT f U D t₀ T g` whose
backward cone lies inside the certified open domain `Ω` satisfy `V_θ(t₀, x) ≤ ε₁ + ε₂ * (T - t₀)`.
-/
theorem strategyBRT_inter_subset_overApproxBRT_cone {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Ω))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Ω))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Ω t₀ T ε₁ ε₂ Vθ g) :
    strategyBRT f U D t₀ T g ∩ {x | ∃ ρ > 0, closedBall x (C₁ * (T - t₀) + ρ) ⊆ Ω} ⊆
      {x | Vθ t₀ x ≤ ε₁ + ε₂ * (T - t₀)} := by
  rintro x ⟨hx_brt, ρ, hρ, hcone⟩
  have hstar_le : valueFunStar f U D g t₀ T x ≤ 0 := strategyBRT_subset_subzero hf hg hx_brt
  have hbd := abs_valueFunStar_sub_nn_le_on_cone ht₀T haut hf hg hΩ (left_mem_Icc.mpr ht₀T.le)
    hρ hcone hV_cont hV_cd hcert
  rw [Set.mem_ofPred_eq]
  linarith [(abs_le.mp hbd).1]

/-- Global certified BRT under-approximation on `ℝ^m`. -/
theorem underApproxBRT_subset_strategyBRT {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Set.univ))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Set.univ))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Set.univ t₀ T ε₁ ε₂ Vθ g) :
    {x | Vθ t₀ x < -(ε₁ + ε₂ * (T - t₀))} ⊆ strategyBRT f U D t₀ T g := by
  intro x hx
  exact underApproxBRT_subset_strategyBRT_cone ht₀T haut hf hg isOpen_univ hV_cont hV_cd hcert
    ⟨⟨1, zero_lt_one, subset_univ _⟩, hx⟩

/-- Global certified BRT over-approximation on `ℝ^m`. -/
theorem strategyBRT_subset_overApproxBRT {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {Vθ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry Vθ) (Icc t₀ T ×ˢ Set.univ))
    (hV_cd : ContDiffOn ℝ 1 (Function.uncurry Vθ) (Ioo t₀ T ×ˢ Set.univ))
    {ε₁ ε₂ : ℝ} (hcert : HasBoundedDeepreachLoss f U D Set.univ t₀ T ε₁ ε₂ Vθ g) :
    strategyBRT f U D t₀ T g ⊆ {x | Vθ t₀ x ≤ ε₁ + ε₂ * (T - t₀)} := by
  intro x hx
  exact strategyBRT_inter_subset_overApproxBRT_cone ht₀T haut hf hg isOpen_univ hV_cont hV_cd hcert
    ⟨hx, 1, zero_lt_one, subset_univ _⟩

end CertifiedBounds

/-! ### Section 3: Minimax Batch Training, Curriculum Algorithm 1, and Double Integrator -/

section TrainingObjectiveAndAlgorithm

/-- Batch mean sample loss `(1 / N) ∑ i, lossVal i` over a finite batch `Fin n`. -/
noncomputable def batchMeanLoss {n : ℕ} (lossVal : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lossVal i) / (n : ℝ)

/-- Batch maximum sample loss `max_{i : Fin n} lossVal i` over a nonempty finite batch. -/
noncomputable def batchMaxLoss {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty lossVal

/-- Minimax batch training objective `L_mean + λ_max * L_max` (`sec6_case_study.tex:29`). -/
noncomputable def careBatchObjective {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ)
    (lamMax : ℝ) : ℝ :=
  batchMeanLoss lossVal + lamMax * batchMaxLoss lossVal

/-- Definitional unfolding of `batchMeanLoss`. -/
theorem batchMeanLoss_def {n : ℕ} (lossVal : Fin n → ℝ) :
    batchMeanLoss lossVal = (∑ i : Fin n, lossVal i) / (n : ℝ) := by
  rw [batchMeanLoss]

/-- Definitional unfolding of `batchMaxLoss`. -/
theorem batchMaxLoss_def {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ) :
    batchMaxLoss lossVal = Finset.univ.sup' Finset.univ_nonempty lossVal := by
  rw [batchMaxLoss]

/-- Definitional unfolding of `careBatchObjective`. -/
theorem careBatchObjective_def {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ) (lamMax : ℝ) :
    careBatchObjective lossVal lamMax = batchMeanLoss lossVal + lamMax * batchMaxLoss lossVal := by
  rw [careBatchObjective]

/-- Pointwise domination of each batch sample loss by `batchMaxLoss`. -/
theorem le_batchMaxLoss {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ) (i : Fin n) :
    lossVal i ≤ batchMaxLoss lossVal := by
  rw [batchMaxLoss_def]
  exact Finset.le_sup' lossVal (Finset.mem_univ i)

/-- Nonnegativity of `batchMaxLoss` when all sample losses are nonnegative. -/
theorem batchMaxLoss_nonneg {n : ℕ} [NeZero n] {lossVal : Fin n → ℝ}
    (hnn : ∀ i, 0 ≤ lossVal i) : 0 ≤ batchMaxLoss lossVal :=
  (hnn ⟨0, NeZero.pos n⟩).trans (le_batchMaxLoss lossVal ⟨0, NeZero.pos n⟩)

/-- Upper bound on `batchMeanLoss` by `batchMaxLoss`. -/
theorem batchMeanLoss_le_batchMaxLoss {n : ℕ} [NeZero n] (lossVal : Fin n → ℝ) :
    batchMeanLoss lossVal ≤ batchMaxLoss lossVal := by
  rw [batchMeanLoss_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn_pos]
  calc ∑ i : Fin n, lossVal i
      ≤ ∑ _i : Fin n, batchMaxLoss lossVal :=
        Finset.sum_le_sum fun i _ ↦ le_batchMaxLoss lossVal i
    _ = batchMaxLoss lossVal * (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `batchMeanLoss` is bounded above by `careBatchObjective` for nonnegative weights and losses. -/
theorem batchMeanLoss_le_careBatchObjective {n : ℕ} [NeZero n] {lossVal : Fin n → ℝ}
    {lamMax : ℝ} (hlam : 0 ≤ lamMax) (hnn : ∀ i, 0 ≤ lossVal i) :
    batchMeanLoss lossVal ≤ careBatchObjective lossVal lamMax := by
  rw [careBatchObjective_def]
  linarith [mul_nonneg hlam (batchMaxLoss_nonneg hnn)]

/-- Uniform upper bound on `careBatchObjective` when every sample loss is bounded by `B`. -/
theorem careBatchObjective_le_of_le {n : ℕ} [NeZero n] {lossVal : Fin n → ℝ}
    {lamMax B : ℝ} (hlam : 0 ≤ lamMax) (hB : ∀ i, lossVal i ≤ B) :
    careBatchObjective lossVal lamMax ≤ (1 + lamMax) * B := by
  have hmax : batchMaxLoss lossVal ≤ B := by
    rw [batchMaxLoss_def]
    exact Finset.sup'_le _ _ fun i _ ↦ hB i
  have hmean : batchMeanLoss lossVal ≤ B := (batchMeanLoss_le_batchMaxLoss lossVal).trans hmax
  rw [careBatchObjective_def]
  nlinarith

/-- Curriculum training phase in Algorithm 1 (`\label{alg:1}`). -/
inductive TrainingPhase : Type
  | pretraining
  | curriculum
  | finetune
  deriving DecidableEq, Repr

/-- Iteration record of the three-phase curriculum training loop (`\label{alg:1}`). -/
@[ext]
structure CurriculumIterate where
  /-- Current training phase (`pretraining`, `curriculum`, or `finetune`). -/
  phase : TrainingPhase
  /-- Active lower horizon endpoint `t_current` in `[t₀, T]`. -/
  tCurrent : ℝ
  /-- Finetuning patience counter `p`. -/
  patience : ℕ
  /-- Stopping flag indicating completion of the finetuning phase. -/
  stopped : Bool

/-- Initial iterate at the start of Algorithm 1 with `t_current = T`. -/
def initCurriculum (T : ℝ) : CurriculumIterate :=
  { phase := .pretraining, tCurrent := T, patience := 0, stopped := false }

/-- Definitional unfolding of `initCurriculum`. -/
theorem initCurriculum_def (T : ℝ) :
    initCurriculum T =
      { phase := .pretraining, tCurrent := T, patience := 0, stopped := false } := by
  rw [initCurriculum]

/-- Single transition step of Algorithm 1 (`sec6_case_study.tex:33-60`) given thresholds `ε₁, ε₂`,
patience tolerance factor `λ_ε`, horizon step `Δ_t`, target horizon start `t₀`, and observed batch
maxima `maxL₁, maxL₂`. -/
noncomputable def alg1Step (s : CurriculumIterate) (t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ) :
    CurriculumIterate :=
  if s.stopped then s
  else if s.phase = .pretraining ∧ maxL₁ < ε₁ then
    { s with phase := .curriculum }
  else if s.phase = .curriculum ∧ maxL₂ < ε₂ then
    if s.tCurrent - Δt ≤ t₀ then
      { s with phase := .finetune, tCurrent := t₀, patience := 0 }
    else
      { s with tCurrent := s.tCurrent - Δt }
  else if s.phase = .finetune ∧ maxL₂ < lamEps * ε₂ then
    let pNext := s.patience + 1
    if 1000 < pNext then
      { s with patience := pNext, stopped := true }
    else
      { s with patience := pNext }
  else s

/-- Pretraining-to-curriculum phase transition lemma for `alg1Step`. -/
theorem alg1Step_pretraining_to_curriculum {s : CurriculumIterate}
    (hs : ¬ s.stopped) (hp : s.phase = .pretraining)
    {t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ} (hL₁ : maxL₁ < ε₁) :
    alg1Step s t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ = { s with phase := .curriculum } := by
  have hs' : ¬ (s.stopped = true) := by simpa using hs
  have hc : s.phase = .pretraining ∧ maxL₁ < ε₁ := ⟨hp, hL₁⟩
  rw [alg1Step, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc))]

/-- Curriculum horizon contraction step while `t₀ < s.tCurrent - Δt`. -/
theorem alg1Step_curriculum_decay {s : CurriculumIterate}
    (hs : ¬ s.stopped) (hp : s.phase = .curriculum)
    {t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ} (hL₂ : maxL₂ < ε₂) (ht : t₀ < s.tCurrent - Δt) :
    alg1Step s t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ = { s with tCurrent := s.tCurrent - Δt } := by
  have hs' : ¬ (s.stopped = true) := by simpa using hs
  have h1 : ¬ (s.phase = .pretraining ∧ maxL₁ < ε₁) := fun h ↦ by
    have : TrainingPhase.curriculum = .pretraining := hp.symm.trans h.1
    cases this
  have h2 : s.phase = .curriculum ∧ maxL₂ < ε₂ := ⟨hp, hL₂⟩
  rw [alg1Step, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt ht) h))]

/-- Curriculum-to-finetune transition when `s.tCurrent - Δt ≤ t₀`. -/
theorem alg1Step_curriculum_to_finetune {s : CurriculumIterate}
    (hs : ¬ s.stopped) (hp : s.phase = .curriculum)
    {t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ} (hL₂ : maxL₂ < ε₂) (ht : s.tCurrent - Δt ≤ t₀) :
    alg1Step s t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ =
      { s with phase := .finetune, tCurrent := t₀, patience := 0 } := by
  have hs' : ¬ (s.stopped = true) := by simpa using hs
  have h1 : ¬ (s.phase = .pretraining ∧ maxL₁ < ε₁) := fun h ↦ by
    have : TrainingPhase.curriculum = .pretraining := hp.symm.trans h.1
    cases this
  have h2 : s.phase = .curriculum ∧ maxL₂ < ε₂ := ⟨hp, hL₂⟩
  rw [alg1Step, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]

/-- Finetune patience increment when `s.patience + 1 ≤ 1000`. -/
theorem alg1Step_finetune_patience {s : CurriculumIterate}
    (hs : ¬ s.stopped) (hp : s.phase = .finetune)
    {t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ} (hL₂ : maxL₂ < lamEps * ε₂)
    (hp_le : s.patience + 1 ≤ 1000) :
    alg1Step s t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ = { s with patience := s.patience + 1 } := by
  have hs' : ¬ (s.stopped = true) := by simpa using hs
  have h1 : ¬ (s.phase = .pretraining ∧ maxL₁ < ε₁) := fun h ↦ by
    have : TrainingPhase.finetune = .pretraining := hp.symm.trans h.1
    cases this
  have h2 : ¬ (s.phase = .curriculum ∧ maxL₂ < ε₂) := fun h ↦ by
    have : TrainingPhase.finetune = .curriculum := hp.symm.trans h.1
    cases this
  have h3 : s.phase = .finetune ∧ maxL₂ < lamEps * ε₂ := ⟨hp, hL₂⟩
  rw [alg1Step, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3))]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hp_le) h))]

/-- Finetune termination once the patience counter exceeds `1000`. -/
theorem alg1Step_finetune_stops {s : CurriculumIterate}
    (hs : ¬ s.stopped) (hp : s.phase = .finetune)
    {t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂ : ℝ} (hL₂ : maxL₂ < lamEps * ε₂)
    (hp_gt : 1000 ≤ s.patience) :
    (alg1Step s t₀ ε₁ ε₂ lamEps Δt maxL₁ maxL₂).stopped = true := by
  have hs' : ¬ (s.stopped = true) := by simpa using hs
  have h1 : ¬ (s.phase = .pretraining ∧ maxL₁ < ε₁) := fun h ↦ by
    have : TrainingPhase.finetune = .pretraining := hp.symm.trans h.1
    cases this
  have h2 : ¬ (s.phase = .curriculum ∧ maxL₂ < ε₂) := fun h ↦ by
    have : TrainingPhase.finetune = .curriculum := hp.symm.trans h.1
    cases this
  have h3 : s.phase = .finetune ∧ maxL₂ < lamEps * ε₂ := ⟨hp, hL₂⟩
  have hp_lt : 1000 < s.patience + 1 := by omega
  rw [alg1Step, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3))]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp_lt))]

end TrainingObjectiveAndAlgorithm

section DoubleIntegratorCaseStudy

/-- Symmetric saturation `max (-B) (min B v)` clamping `v` to `[-B, B]` for bounded Carathéodory
dynamics while preserving `v` on `|v| ≤ B`. -/
def clampBound (B v : ℝ) : ℝ := max (-B) (min B v)

/-- Definitional unfolding of `clampBound`. -/
theorem clampBound_def (B v : ℝ) : clampBound B v = max (-B) (min B v) := by
  rw [clampBound]

/-- Global uniform bound `|clampBound B v| ≤ B` when `0 ≤ B`. -/
theorem abs_clampBound_le {B : ℝ} (hB : 0 ≤ B) (v : ℝ) : |clampBound B v| ≤ B := by
  rw [clampBound_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `1`-Lipschitz continuity of `clampBound B`. -/
theorem abs_clampBound_sub_le (B v w : ℝ) : |clampBound B v - clampBound B w| ≤ |v - w| := by
  have h1 : ∀ a b : ℝ, max (-B) (min B a) - max (-B) (min B b) ≤ |a - b| := fun a b ↦ by
    have hmin : min B a ≤ min B b + |a - b| := by
      have hle : min B a ≤ min (B + |a - b|) (b + |a - b|) :=
        min_le_min (by linarith [abs_nonneg (a - b)]) (by linarith [le_abs_self (a - b)])
      rw [min_add_add_right] at hle
      exact hle
    have hmax : max (-B) (min B a) ≤ max (-B + |a - b|) (min B b + |a - b|) :=
      max_le (le_max_of_le_left (by linarith [abs_nonneg (a - b)]))
        (hmin.trans (le_max_right _ _))
    rw [max_add_add_right] at hmax
    linarith
  rw [clampBound_def, clampBound_def, abs_sub_le_iff]
  exact ⟨h1 v w, by rw [abs_sub_comm]; exact h1 w v⟩

/-- Identity `clampBound B v = v` on `|v| ≤ B`. -/
theorem clampBound_eq_self_of_abs_le {B v : ℝ} (hv : |v| ≤ B) : clampBound B v = v := by
  rw [clampBound_def]
  have h1 := abs_le.mp hv
  rw [min_eq_right h1.2, max_eq_right h1.1]

/-- Continuity of `clampBound B`. -/
theorem continuous_clampBound (B : ℝ) : Continuous (clampBound B) := by
  have heq : clampBound B = fun v ↦ max (-B) (min B v) := rfl
  rw [heq]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Section 6 double-integrator dynamics `\dot{x}_1 = x_2, \dot{x}_2 = u` (with velocity
saturation `vBound` outside `|x_2| ≤ vBound` for global boundedness). -/
noncomputable def doubleIntegratorDynamics (vBound : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x u _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i ↦ if i = 0 then clampBound vBound (x 1) else u 0)

/-- Definitional unfolding of `doubleIntegratorDynamics`. -/
theorem doubleIntegratorDynamics_def (vBound : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u d : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorDynamics vBound t x u d =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ if i = 0 then clampBound vBound (x 1) else u 0) := by
  rw [doubleIntegratorDynamics]

/-- Coordinatewise evaluation of `doubleIntegratorDynamics`. -/
@[simp]
theorem doubleIntegratorDynamics_apply (vBound : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u d : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    doubleIntegratorDynamics vBound t x u d i =
      if i = 0 then clampBound vBound (x 1) else u 0 := by
  rw [doubleIntegratorDynamics_def]
  rfl

/-- Coordinatewise agreement of `doubleIntegratorDynamics` with `(x 1, u 0)` on `|x 1| ≤ vBound`.
-/
theorem doubleIntegratorDynamics_eq_unclamped {vBound : ℝ}
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : |x 1| ≤ vBound)
    (u d : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorDynamics vBound t x u d =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then x 1 else u 0) := by
  rw [doubleIntegratorDynamics_def, clampBound_eq_self_of_abs_le hx]

/-- Autonomy of `doubleIntegratorDynamics`. -/
theorem doubleIntegratorDynamics_isAutonomousGame (vBound : ℝ) :
    IsAutonomousGame (doubleIntegratorDynamics vBound) := by
  rw [isAutonomousGame_iff]
  intro _ _ _ _ _
  rfl

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have h1 := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using h1

private lemma norm_fin2_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `IsGameDynamics` verification for `doubleIntegratorDynamics vBound` with control set
`closedBall 0 uMax` and singleton disturbance `{0}`. -/
theorem doubleIntegratorDynamics_isGameDynamics {vBound uMax t₀ T : ℝ}
    (hv : 0 ≤ vBound) (hu : 0 ≤ uMax) (ht₀T : t₀ ≤ T) :
    IsGameDynamics (doubleIntegratorDynamics vBound)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax)
      ({0} : Set (EuclideanSpace ℝ (Fin 1)))
      t₀ T (Real.sqrt (vBound ^ 2 + uMax ^ 2)) 1 := by
  rw [isGameDynamics_iff]
  refine ⟨Real.sqrt_nonneg _, zero_le_one, ht₀T, isCompact_closedBall 0 uMax,
    ⟨0, mem_closedBall_self hu⟩, isCompact_singleton, singleton_nonempty 0, ?_, ?_, ?_⟩
  · have hcont : Continuous
        (fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) ×
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          doubleIntegratorDynamics vBound q.1.1 q.1.2 q.2.1 q.2.2) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact (continuous_clampBound vBound).comp
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (continuous_snd.comp continuous_fst))
      · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (continuous_fst.comp continuous_snd)
    exact hcont.continuousOn
  · intro t _ x u hu_mem _ _
    have hu0 : |u 0| ≤ uMax := by
      have h1 := abs_coord_le_norm u 0
      have h2 : ‖u‖ ≤ uMax := by simpa [mem_closedBall, dist_zero_right] using hu_mem
      exact h1.trans h2
    have hsq : ‖doubleIntegratorDynamics vBound t x u 0‖ ^ 2 ≤ vBound ^ 2 + uMax ^ 2 := by
      rw [norm_fin2_eq, doubleIntegratorDynamics_apply, doubleIntegratorDynamics_apply]
      simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
      have hvb : (clampBound vBound (x 1)) ^ 2 ≤ vBound ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hv] using abs_clampBound_le hv (x 1))
      have hub : (u 0) ^ 2 ≤ uMax ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hu] using hu0)
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  · intro t _ x y u _ _ _
    have hsq : ‖doubleIntegratorDynamics vBound t x u 0 -
        doubleIntegratorDynamics vBound t y u 0‖ ^ 2 ≤ (1 * ‖x - y‖) ^ 2 := by
      rw [norm_fin2_eq]
      simp only [PiLp.sub_apply, doubleIntegratorDynamics_apply, Fin.isValue,
        ite_true, Fin.reduceEq, ite_false, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, one_mul]
      have hcl := abs_clampBound_sub_le vBound (x 1) (y 1)
      have hcoord : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply] using abs_coord_le_norm (x - y) 1
      have hle_norm : |clampBound vBound (x 1) - clampBound vBound (y 1)| ≤ ‖x - y‖ :=
        hcl.trans hcoord
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hle_norm)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_one (norm_nonneg _))]
      at hsqrt

/-- Exact closed-form Hamiltonian of the double integrator on `U = closedBall 0 uMax`, `D = {0}`:
`H(t, x, p) = clampBound vBound (x 1) * p 0 + uMax * |p 1|`. -/
theorem hamiltonian_doubleIntegrator {vBound uMax : ℝ} (hu : 0 ≤ uMax)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonian (doubleIntegratorDynamics vBound)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax)
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) t x p =
      clampBound vBound (x 1) * p 0 + uMax * |p 1| := by
  have hinner : ∀ u d : EuclideanSpace ℝ (Fin 1),
      ⟪doubleIntegratorDynamics vBound t x u d, p⟫_ℝ =
        clampBound vBound (x 1) * p 0 + u 0 * p 1 := fun u d ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [doubleIntegratorDynamics_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      RCLike.inner_apply, conj_trivial]
    ring
  have heq_set : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      sInf ((fun d ↦ ⟪doubleIntegratorDynamics vBound t x u d, p⟫_ℝ) '' ({0} : Set _))) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax =
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ clampBound vBound (x 1) * p 0 + u 0 * p 1) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax := by
    ext r
    simp only [Set.mem_image, Set.image_singleton, csInf_singleton, hinner]
  rw [hamiltonian_def, heq_set]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax).Nonempty :=
    ⟨0, mem_closedBall_self hu⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu_mem, rfl⟩
    have hu0 : |u 0| ≤ uMax := (abs_coord_le_norm u 0).trans
      (by simpa [mem_closedBall, dist_zero_right] using hu_mem)
    have hmul : u 0 * p 1 ≤ uMax * |p 1| :=
      (le_abs_self _).trans <|
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu0 (abs_nonneg _))
    linarith
  · let sgn : ℝ := if 0 ≤ p 1 then 1 else -1
    let uStar : EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ sgn * uMax)
    have huStar0 : uStar 0 = sgn * uMax := rfl
    have huStar_mem : uStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax := by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖uStar‖ ^ 2 = uMax ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, huStar0, Real.norm_eq_abs, sq_abs]
        rcases le_or_gt 0 (p 1) with hp | hp <;> simp [sgn, hp]
      have hsqrt := Real.sqrt_le_sqrt hsq.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hu] at hsqrt
    have huStar_val : uStar 0 * p 1 = uMax * |p 1| := by
      rw [huStar0]
      rcases le_or_gt 0 (p 1) with hp | hp
      · simp [sgn, hp, abs_of_nonneg hp, mul_comm]
      · simp [sgn, not_le.mpr hp, abs_of_neg hp]
    have hbdd : BddAbove ((fun u : EuclideanSpace ℝ (Fin 1) ↦
        clampBound vBound (x 1) * p 0 + u 0 * p 1) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax) := by
      refine ⟨clampBound vBound (x 1) * p 0 + uMax * |p 1|, ?_⟩
      rintro _ ⟨u, hu_mem, rfl⟩
      have hu0 : |u 0| ≤ uMax := (abs_coord_le_norm u 0).trans
        (by simpa [mem_closedBall, dist_zero_right] using hu_mem)
      have hmul : u 0 * p 1 ≤ uMax * |p 1| :=
        (le_abs_self _).trans <|
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu0 (abs_nonneg _))
      linarith
    have hmem : clampBound vBound (x 1) * p 0 + uMax * |p 1| ∈
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ clampBound vBound (x 1) * p 0 + u 0 * p 1) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax :=
      ⟨uStar, huStar_mem, by dsimp only; rw [huStar_val]⟩
    exact le_csSup hbdd hmem

/-- Section 6 quadratic target cost `(min R₀ ‖x‖)^2 - Rsq` (`g(x) = x₁² + x₂² - R²` inside
`‖x‖ ≤ R₀` with Lipschitz cutoff outside radius `R₀`). -/
noncomputable def doubleIntegratorTarget (R₀ Rsq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (min R₀ ‖x‖) ^ 2 - Rsq

/-- Definitional unfolding of `doubleIntegratorTarget`. -/
theorem doubleIntegratorTarget_def (R₀ Rsq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntegratorTarget R₀ Rsq x = (min R₀ ‖x‖) ^ 2 - Rsq := by
  rw [doubleIntegratorTarget]

/-- Equality `doubleIntegratorTarget R₀ Rsq x = (x 0)^2 + (x 1)^2 - Rsq` whenever `‖x‖ ≤ R₀`. -/
theorem doubleIntegratorTarget_eq_sq_sub {R₀ Rsq : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ R₀) :
    doubleIntegratorTarget R₀ Rsq x = (x 0) ^ 2 + (x 1) ^ 2 - Rsq := by
  rw [doubleIntegratorTarget_def, min_eq_right hx, norm_fin2_eq]

/-- `IsTargetCost` verification for `doubleIntegratorTarget R₀ Rsq` with `0 ≤ R₀`. -/
theorem doubleIntegratorTarget_isTargetCost {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (Rsq : ℝ) :
    IsTargetCost (doubleIntegratorTarget R₀ Rsq) (max (R₀ ^ 2 + |Rsq|) (2 * R₀)) := by
  rw [isTargetCost_iff]
  refine ⟨le_max_of_le_right (by linarith), fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [doubleIntegratorTarget_def]
    have hmin_nn : 0 ≤ min R₀ ‖x‖ := le_min hR₀ (norm_nonneg _)
    have hmin_le : min R₀ ‖x‖ ≤ R₀ := min_le_left _ _
    have hsq : (min R₀ ‖x‖) ^ 2 ≤ R₀ ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ (min R₀ ‖x‖) ^ 2 := sq_nonneg _
    have hRsq : -|Rsq| ≤ Rsq ∧ Rsq ≤ |Rsq| := abs_le.mp le_rfl
    have h1 : |(min R₀ ‖x‖) ^ 2 - Rsq| ≤ R₀ ^ 2 + |Rsq| := by
      rw [abs_le]
      exact ⟨by linarith [hsq_nn, hRsq.2], by linarith [hsq, hRsq.1]⟩
    exact h1.trans (le_max_left _ _)
  · rw [doubleIntegratorTarget_def, doubleIntegratorTarget_def]
    have heq : ((min R₀ ‖x‖) ^ 2 - Rsq) - ((min R₀ ‖y‖) ^ 2 - Rsq) =
        (min R₀ ‖x‖ + min R₀ ‖y‖) * (min R₀ ‖x‖ - min R₀ ‖y‖) := by ring
    rw [heq, abs_mul]
    have hx_nn : 0 ≤ min R₀ ‖x‖ := le_min hR₀ (norm_nonneg _)
    have hy_nn : 0 ≤ min R₀ ‖y‖ := le_min hR₀ (norm_nonneg _)
    have hsum : |min R₀ ‖x‖ + min R₀ ‖y‖| ≤ 2 * R₀ := by
      rw [abs_of_nonneg (add_nonneg hx_nn hy_nn)]
      linarith [min_le_left R₀ ‖x‖, min_le_left R₀ ‖y‖]
    have hdiff : |min R₀ ‖x‖ - min R₀ ‖y‖| ≤ ‖x - y‖ := by
      have h1 : |min R₀ ‖x‖ - min R₀ ‖y‖| ≤ |‖x‖ - ‖y‖| := by
        rw [abs_sub_le_iff]
        constructor
        · have hle : min R₀ ‖x‖ ≤ min (R₀ + |‖x‖ - ‖y‖|) (‖y‖ + |‖x‖ - ‖y‖|) :=
            min_le_min (by linarith [abs_nonneg (‖x‖ - ‖y‖)])
              (by linarith [le_abs_self (‖x‖ - ‖y‖)])
          rw [min_add_add_right] at hle; linarith
        · have hle : min R₀ ‖y‖ ≤ min (R₀ + |‖x‖ - ‖y‖|) (‖x‖ + |‖x‖ - ‖y‖|) :=
            min_le_min (by linarith [abs_nonneg (‖x‖ - ‖y‖)]) (by linarith [neg_le_abs (‖x‖ - ‖y‖)])
          rw [min_add_add_right] at hle; linarith
      exact h1.trans (abs_norm_sub_norm_le x y)
    have hmul := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Joint intended-domain CARe certification witness on the Section 6 double integrator
(`vBound = 1, uMax = 1, t₀ = 0, T = 1, R₀ = 2, Rsq = 1 / 2`, open domain `Ω = ball 0 2`, smooth
candidate `V_θ(t, x) = x₁² + x₂² - 1 / 2`, `ε₁ = 0`, `ε₂ = 8`), certifying both the value error
bound `|V^*(t₁, 0) - (-1 / 2)| ≤ 8 * (1 - t₁)` for all `t₁ ∈ [0, 1]` and BRT under-approximation
at `t₁ = 31 / 32`. -/
theorem doubleIntegrator_care_certification :
    let f := doubleIntegratorDynamics 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let g := doubleIntegratorTarget 2 (1 / 2)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let Vθ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1 / 2
    IsGameDynamics f U D 0 1 (Real.sqrt (1 ^ 2 + 1 ^ 2)) 1 ∧
    IsAutonomousGame f ∧
    IsTargetCost g (max (2 ^ 2 + |(1 / 2 : ℝ)|) (2 * 2)) ∧
    HasBoundedDeepreachLoss f U D Ω 0 1 0 8 Vθ g ∧
    (∀ t x, ¬ IsSmtCounterexample f U D Ω 0 1 0 8 Vθ g t x) ∧
    (∀ t₁ ∈ Icc (0 : ℝ) 1, |valueFunStar f U D g t₁ 1 0 - Vθ t₁ 0| ≤ 8 * (1 - t₁)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ strategyBRT f U D (31 / 32) 1 g := by
  dsimp only
  let f := doubleIntegratorDynamics 1
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let g := doubleIntegratorTarget 2 (1 / 2)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let Vθ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1 / 2
  have hf : IsGameDynamics f U D 0 1 (Real.sqrt (1 ^ 2 + 1 ^ 2)) 1 :=
    doubleIntegratorDynamics_isGameDynamics zero_le_one zero_le_one zero_le_one
  have haut : IsAutonomousGame f := doubleIntegratorDynamics_isAutonomousGame 1
  have hg : IsTargetCost g (max (2 ^ 2 + |(1 / 2 : ℝ)|) (2 * 2)) :=
    doubleIntegratorTarget_isTargetCost (by norm_num) (1 / 2)
  have hV_cd_all : ContDiff ℝ 1 (Function.uncurry Vθ) := by
    have heq : Function.uncurry Vθ =
        fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖q.2 - 0‖ ^ 2 - 1 / 2 := by
      ext ⟨_, x⟩
      simp [Vθ, norm_fin2_eq]
    rw [heq]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).sub contDiff_const
  have hV_grad : ∀ t x, gradient (Vθ t) x = (2 : ℝ) • x := fun t x ↦ by
    have heq : Vθ t = fun y ↦ ‖y - 0‖ ^ 2 - 1 / 2 := by
      ext y; simp [Vθ, norm_fin2_eq]
    rw [heq]
    have hg0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2 - 1 / 2)
        ((2 : ℝ) • (x - 0)) x :=
      (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x).sub_const _
    simpa [sub_zero] using hg0.gradient
  have hcert : HasBoundedDeepreachLoss f U D Ω 0 1 0 8 Vθ g := by
    rw [hasBoundedDeepreachLoss_iff]
    refine ⟨fun x hx ↦ ?_, fun t _ x hx ↦ ?_⟩
    · have hnorm : ‖x‖ ≤ 2 := by
        have hlt : dist x 0 < 2 := Metric.mem_ball.mp hx
        simpa [dist_zero_right] using hlt.le
      rw [deepreachBoundaryLoss_def]
      dsimp only [g, Vθ]
      rw [doubleIntegratorTarget_eq_sq_sub hnorm, sub_self, abs_zero]
    · have hnorm_lt : ‖x‖ < 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
      have hx0 : |x 0| < 2 := (abs_coord_le_norm x 0).trans_lt hnorm_lt
      have hx1 : |x 1| < 2 := (abs_coord_le_norm x 1).trans_lt hnorm_lt
      rw [deepreachPdeLoss_def]
      have hderiv : deriv (fun r ↦ Vθ r x) t = 0 := deriv_const t _
      rw [hderiv, zero_add, hV_grad t x, hamiltonian_doubleIntegrator zero_le_one]
      have hmin_abs : abs (min 0 (clampBound 1 (x 1) * ((2 : ℝ) • x) 0 +
          1 * abs (((2 : ℝ) • x) 1))) ≤
          abs (clampBound 1 (x 1) * ((2 : ℝ) • x) 0 + 1 * abs (((2 : ℝ) • x) 1)) := by
        rcases min_cases 0 (clampBound 1 (x 1) * ((2 : ℝ) • x) 0 +
            1 * abs (((2 : ℝ) • x) 1)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1, abs_zero]; exact abs_nonneg _
        · rw [h1]
      have hbound : abs (clampBound 1 (x 1) * ((2 : ℝ) • x) 0 +
          1 * abs (((2 : ℝ) • x) 1)) ≤ 8 := by
        have hc1 : abs (clampBound 1 (x 1)) ≤ 1 := abs_clampBound_le zero_le_one (x 1)
        have hp0 : abs (((2 : ℝ) • x) 0) ≤ 4 := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_two]
          linarith
        have hp1 : abs (((2 : ℝ) • x) 1) ≤ 4 := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_two]
          linarith
        have hterm1 : abs (clampBound 1 (x 1) * ((2 : ℝ) • x) 0) ≤ 4 := by
          rw [abs_mul]
          calc abs (clampBound 1 (x 1)) * abs (((2 : ℝ) • x) 0)
              ≤ 1 * 4 := mul_le_mul hc1 hp0 (abs_nonneg _) zero_le_one
            _ = 4 := one_mul 4
        have hterm2 : abs (1 * abs (((2 : ℝ) • x) 1)) ≤ 4 := by
          rw [one_mul, abs_abs]; exact hp1
        exact (abs_add_le _ _).trans (by linarith)
      exact hmin_abs.trans hbound
  have hcone_all : ∀ t₁ ∈ Icc (0 : ℝ) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (1 ^ 2 + 1 ^ 2) * (1 - t₁) + 1 / 4) ⊆
        Ω := by
    intro t₁ ht₁ x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsqrt : Real.sqrt (1 ^ 2 + 1 ^ 2) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have ht_nonneg : 0 ≤ 1 - t₁ := sub_nonneg.mpr ht₁.2
    have ht_le : 1 - t₁ ≤ 1 := by linarith [ht₁.1]
    have hrad : Real.sqrt (1 ^ 2 + 1 ^ 2) * (1 - t₁) + 1 / 4 < 2 := by
      nlinarith
    have hx_lt : dist x 0 < 2 := by
      rw [dist_zero_right]
      exact hx.trans_lt hrad
    exact Metric.mem_ball.mpr hx_lt
  have hbrt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ strategyBRT f U D (31 / 32) 1 g := by
    have hf_sub : IsGameDynamics f U D (31 / 32) 1 (Real.sqrt (1 ^ 2 + 1 ^ 2)) 1 :=
      hf.mono_interval ⟨by norm_num, by norm_num⟩ (right_mem_Icc.mpr zero_le_one) (by norm_num)
    have hcert_sub : HasBoundedDeepreachLoss f U D Ω (31 / 32) 1 0 8 Vθ g :=
      ⟨(hasBoundedDeepreachLoss_iff.mp hcert).1, fun t ht x hx ↦
        (hasBoundedDeepreachLoss_iff.mp hcert).2 t ⟨by linarith [ht.1], ht.2⟩ x hx⟩
    exact underApproxBRT_subset_strategyBRT_cone (by norm_num) haut hf_sub hg isOpen_ball
      hV_cd_all.continuous.continuousOn (hV_cd_all.contDiffOn) hcert_sub
      ⟨⟨1 / 4, by norm_num, hcone_all (31 / 32) ⟨by norm_num, by norm_num⟩⟩, by norm_num [Vθ]⟩
  refine ⟨hf, haut, hg, hcert,
    hasBoundedDeepreachLoss_iff_not_smtCounterexample.mp hcert,
    fun t₁ ht₁ ↦ ?_, hbrt⟩
  have hbound := abs_valueFunStar_sub_nn_le_on_cone zero_lt_one haut hf hg isOpen_ball ht₁
    (by norm_num : (0 : ℝ) < 1 / 4) (hcone_all t₁ ht₁)
    hV_cd_all.continuous.continuousOn hV_cd_all.contDiffOn hcert
  simpa only [zero_add] using hbound

end DoubleIntegratorCaseStudy

end Papers.arxiv_2503_23912
