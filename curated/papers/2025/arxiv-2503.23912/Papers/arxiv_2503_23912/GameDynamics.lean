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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Gronwall

/-!
# Differential Game Dynamics, Strategies, and Carathéodory Trajectories

Formalization of the continuous-time two-player differential game framework for reachability:
compact control and disturbance input sets `U` and `D`, bounded uniformly state-Lipschitz vector
fields `f`, measurable admissible controls and disturbances, nonanticipative strategies, and
Carathéodory ODE trajectories with existence, uniqueness, semigroup, Grönwall stability, and
differentiation along smooth test functions.

## Main declarations

* `Papers.«arxiv-2503.23912».IsGameDynamics`: bounded, continuous, state-Lipschitz differential game
  dynamics on a compact time interval and compact nonempty input sets `U`, `D`, with
  `IsGameDynamics.mono_interval` and `IsAutonomousGame`.
* `Papers.«arxiv-2503.23912».IsControlOn`, `Papers.«arxiv-2503.23912».IsDisturbanceOn`,
  `Papers.«arxiv-2503.23912».IsNonanticipative`: measurable controls, measurable disturbances, and
  nonanticipative strategies with constant, feedback, restriction, piecewise splicing, and
  time-shift combinators.
* `Papers.«arxiv-2503.23912».IsCaratheodorySol`, `Papers.«arxiv-2503.23912».caratheodoryTraj`:
  Carathéodory ODE trajectories with `existsUnique_caratheodorySol`,
  `continuousOn_caratheodoryTraj`, `caratheodoryTraj_eq_integral`, `caratheodoryTraj_init`,
  `caratheodoryTraj_eq_of_isCaratheodorySol`, `caratheodoryTraj_congr_ae`,
  `caratheodoryTraj_congr_end`, `caratheodoryTraj_semigroup`, `caratheodoryTraj_shift`,
  `norm_caratheodoryTraj_sub_init_le`, `norm_caratheodoryTraj_sub_le`,
  `hasDerivAt_ae_caratheodoryTraj`, and `comp_contDiffAt_caratheodoryTraj_integral`.

## Source correspondence

* `sec2_Problem_Setup.tex` (`\label{sec2:problem_setup}`): dynamics assumptions, measurable
  control/disturbance sets, nonanticipative strategies, and Carathéodory trajectories.
* `appedix.tex`: Grönwall trajectory comparison, trajectory splicing, and integral expansion along
  smooth test functions.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set intervalIntegral
open scoped Gradient Nat NNReal Topology

namespace Papers.arxiv_2503_23912

/-! ### Section 1: Differential Game Dynamics and Autonomy -/

/-- Bounded, jointly continuous, uniformly state-Lipschitz differential game dynamics `f` on
`[t₀, T] × ℝ^m × U × D` with compact nonempty input sets `U ⊆ ℝ^k` and `D ⊆ ℝ^l`, norm bound
`C₁`, and spatial Lipschitz constant `C₂`. -/
def IsGameDynamics {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T C₁ C₂ : ℝ) : Prop :=
  0 ≤ C₁ ∧ 0 ≤ C₂ ∧ t₀ ≤ T ∧ IsCompact U ∧ U.Nonempty ∧ IsCompact D ∧ D.Nonempty ∧
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
        f q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) ∧
    (∀ t ∈ Icc t₀ T, ∀ x, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d‖ ≤ C₁) ∧
    (∀ t ∈ Icc t₀ T, ∀ x y, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖)

/-- Definitional unfolding of `IsGameDynamics`. -/
theorem isGameDynamics_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (D : Set (EuclideanSpace ℝ (Fin l)))
    (t₀ T C₁ C₂ : ℝ) :
    IsGameDynamics f U D t₀ T C₁ C₂ =
      (0 ≤ C₁ ∧ 0 ≤ C₂ ∧ t₀ ≤ T ∧ IsCompact U ∧ U.Nonempty ∧ IsCompact D ∧ D.Nonempty ∧
        ContinuousOn
          (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
            f q.1.1 q.1.2 q.2.1 q.2.2)
          ((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) ∧
        (∀ t ∈ Icc t₀ T, ∀ x, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d‖ ≤ C₁) ∧
        (∀ t ∈ Icc t₀ T, ∀ x y, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖)) := by
  rw [IsGameDynamics]

/-- Characterization of `IsGameDynamics`. -/
@[simp, grind =]
theorem isGameDynamics_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} :
    IsGameDynamics f U D t₀ T C₁ C₂ ↔
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ t₀ ≤ T ∧ IsCompact U ∧ U.Nonempty ∧ IsCompact D ∧ D.Nonempty ∧
        ContinuousOn
          (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
            f q.1.1 q.1.2 q.2.1 q.2.2)
          ((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) ∧
        (∀ t ∈ Icc t₀ T, ∀ x, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d‖ ≤ C₁) ∧
        (∀ t ∈ Icc t₀ T, ∀ x y, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖) := by
  rw [isGameDynamics_def]

/-- Nonnegativity of the dynamics norm bound `C₁`. -/
theorem IsGameDynamics.nonneg_bound {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : 0 ≤ C₁ :=
  hf.1

/-- Nonnegativity of the spatial Lipschitz constant `C₂`. -/
theorem IsGameDynamics.nonneg_lip {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : 0 ≤ C₂ :=
  hf.2.1

/-- Ordering `t₀ ≤ T` of the dynamics time interval. -/
theorem IsGameDynamics.le_time {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : t₀ ≤ T :=
  hf.2.2.1

/-- Compactness of the control input set `U`. -/
theorem IsGameDynamics.isCompact_U {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : IsCompact U :=
  hf.2.2.2.1

/-- Nonemptiness of the control input set `U`. -/
theorem IsGameDynamics.nonempty_U {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : U.Nonempty :=
  hf.2.2.2.2.1

/-- Compactness of the disturbance input set `D`. -/
theorem IsGameDynamics.isCompact_D {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : IsCompact D :=
  hf.2.2.2.2.2.1

/-- Nonemptiness of the disturbance input set `D`. -/
theorem IsGameDynamics.nonempty_D {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) : D.Nonempty :=
  hf.2.2.2.2.2.2.1

/-- Joint continuity of the differential game vector field on `[t₀, T] × ℝ^m × U × D`. -/
theorem IsGameDynamics.continuousOn {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
        f q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ (U ×ˢ D)) :=
  hf.2.2.2.2.2.2.2.1

/-- Uniform norm bound `‖f t x u d‖ ≤ C₁` for admissible inputs on `[t₀, T]`. -/
theorem IsGameDynamics.norm_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ∀ t ∈ Icc t₀ T, ∀ x, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d‖ ≤ C₁ :=
  hf.2.2.2.2.2.2.2.2.1

/-- Uniform spatial Lipschitz bound `‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖` on `[t₀, T]`. -/
theorem IsGameDynamics.lip_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ∀ t ∈ Icc t₀ T, ∀ x y, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖ :=
  hf.2.2.2.2.2.2.2.2.2

private lemma isGameDynamics_bound {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ∀ t ∈ Icc t₀ T, ∀ x, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d‖ ≤ C₁ :=
  hf.norm_le

private lemma isGameDynamics_lip {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) :
    ∀ t ∈ Icc t₀ T, ∀ x y, ∀ u ∈ U, ∀ d ∈ D, ‖f t x u d - f t y u d‖ ≤ C₂ * ‖x - y‖ :=
  hf.lip_le

/-- Restricting `IsGameDynamics` to a subinterval `[a, b] ⊆ [t₀, T]` with `a ≤ b`. -/
theorem IsGameDynamics.mono_interval {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ a b : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (ha : a ∈ Icc t₀ T) (hb : b ∈ Icc t₀ T) (hab : a ≤ b) :
    IsGameDynamics f U D a b C₁ C₂ := by
  rcases hf with ⟨hC₁, hC₂, _, hU, hUne, hD, hDne, hcont, hbound, hlip⟩
  have hsub : Icc a b ⊆ Icc t₀ T := Icc_subset_Icc ha.1 hb.2
  refine ⟨hC₁, hC₂, hab, hU, hUne, hD, hDne, ?_, ?_, ?_⟩
  · exact hcont.mono (prod_mono (prod_mono hsub Subset.rfl) Subset.rfl)
  · exact fun t ht ↦ hbound t (hsub ht)
  · exact fun t ht ↦ hlip t (hsub ht)

/-- Time-independence of the differential game vector field `f`. -/
def IsAutonomousGame {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t₁ t₂ x u d, f t₁ x u d = f t₂ x u d

/-- Definitional unfolding of `IsAutonomousGame`. -/
theorem isAutonomousGame_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)) :
    IsAutonomousGame f = (∀ t₁ t₂ x u d, f t₁ x u d = f t₂ x u d) := by
  rw [IsAutonomousGame]

/-- Characterization of `IsAutonomousGame`. -/
@[simp, grind =]
theorem isAutonomousGame_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)} :
    IsAutonomousGame f ↔ ∀ t₁ t₂ x u d, f t₁ x u d = f t₂ x u d := by
  rw [isAutonomousGame_def]

/-- Time-shifting an autonomous game dynamics interval by `σ`. -/
theorem IsGameDynamics.shift_of_isAutonomousGame {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    (haut : IsAutonomousGame f) (σ : ℝ) :
    IsGameDynamics f U D (a + σ) (b + σ) C₁ C₂ := by
  rcases hf with ⟨hC₁, hC₂, hab, hU, hUne, hD, hDne, hcont, hbound, hlip⟩
  refine ⟨hC₁, hC₂, by linarith, hU, hUne, hD, hDne, ?_, ?_, ?_⟩
  · let sh : (ℝ × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) →
        (ℝ × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) :=
      fun q ↦ ((q.1.1 - σ, q.1.2), q.2)
    have hsh_cont : Continuous sh :=
      ((continuous_fst.comp continuous_fst).sub continuous_const).prodMk
        (continuous_snd.comp continuous_fst) |>.prodMk continuous_snd
    have hmaps : MapsTo sh ((Icc (a + σ) (b + σ) ×ˢ Set.univ) ×ˢ (U ×ˢ D))
        ((Icc a b ×ˢ Set.univ) ×ˢ (U ×ˢ D)) := by
      rintro ⟨⟨t, x⟩, ⟨u, d⟩⟩ ⟨⟨ht, _⟩, ⟨hu, hd⟩⟩
      exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩, ⟨hu, hd⟩⟩
    have hcomp := hcont.comp hsh_cont.continuousOn hmaps
    refine hcomp.congr ?_
    rintro ⟨⟨t, x⟩, ⟨u, d⟩⟩ _
    exact haut t (t - σ) x u d
  · intro t _ x u hu d hd
    rw [haut t a x u d]
    exact hbound a (left_mem_Icc.mpr hab) x u hu d hd
  · intro t _ x y u hu d hd
    rw [haut t a x u d, haut t a y u d]
    exact hlip a (left_mem_Icc.mpr hab) x y u hu d hd

/-! ### Section 2: Admissible Controls, Disturbances, and Nonanticipative Strategies -/

/-- A control function `u : ℝ → ℝ^k` is admissible on `[a, b]` if it is measurable and takes
values in `U` on `[a, b]`. -/
def IsControlOn {k : ℕ} (U : Set (EuclideanSpace ℝ (Fin k))) (a b : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) : Prop :=
  Measurable u ∧ ∀ s ∈ Icc a b, u s ∈ U

/-- Definitional unfolding of `IsControlOn`. -/
theorem isControlOn_def {k : ℕ} (U : Set (EuclideanSpace ℝ (Fin k))) (a b : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    IsControlOn U a b u = (Measurable u ∧ ∀ s ∈ Icc a b, u s ∈ U) := by
  rw [IsControlOn]

/-- Characterization of `IsControlOn`. -/
@[simp, grind =]
theorem isControlOn_iff {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} :
    IsControlOn U a b u ↔ Measurable u ∧ ∀ s ∈ Icc a b, u s ∈ U := by
  rw [isControlOn_def]

/-- A constant control inside `U` is admissible on any interval `[a, b]`. -/
theorem isControlOn_const {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ U) :
    IsControlOn U a b (fun _ ↦ u₀) :=
  ⟨measurable_const, fun _ _ ↦ hu₀⟩

/-- An admissible control on `[a, b]` remains admissible on any subinterval `[c, d] ⊆ [a, b]`. -/
theorem isControlOn_mono {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b c d : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} (hu : IsControlOn U a b u)
    (hsub : Icc c d ⊆ Icc a b) :
    IsControlOn U c d u :=
  ⟨hu.1, fun s hs ↦ hu.2 s (hsub hs)⟩

/-- Splicing two admissible controls on `[a, c]` and `[c, b]` at time `c` yields an admissible
control on `[a, b]`. -/
theorem isControlOn_ite {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b c : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu₁ : IsControlOn U a c u₁) (hu₂ : IsControlOn U c b u₂) :
    IsControlOn U a b (fun s ↦ if s < c then u₁ s else u₂ s) := by
  refine ⟨Measurable.ite (measurableSet_Iio : MeasurableSet (Iio c)) hu₁.1 hu₂.1, fun s hs ↦ ?_⟩
  dsimp only
  split_ifs with hsc
  · exact hu₁.2 s ⟨hs.1, hsc.le⟩
  · exact hu₂.2 s ⟨le_of_not_gt hsc, hs.2⟩

/-- Time-shifting an admissible control by `σ`. -/
theorem isControlOn_shift {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b σ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} :
    IsControlOn U a b (fun s ↦ u (s + σ)) ↔ IsControlOn U (a + σ) (b + σ) u := by
  constructor
  · rintro ⟨hm, hU⟩
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have hcomp : u = (fun s ↦ u (s + σ)) ∘ (fun s ↦ s - σ) := by
        ext s; simp
      rw [hcomp]
      exact hm.comp (measurable_id.sub_const σ)
    · simpa using hU (s - σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨hm, hU⟩
    exact ⟨hm.comp (measurable_id.add_const σ),
      fun s hs ↦ hU (s + σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- Time-shifting an admissible control by `-σ`. -/
theorem isControlOn_shift_sub {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {a b σ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} :
    IsControlOn U (a + σ) (b + σ) (fun s ↦ u (s - σ)) ↔ IsControlOn U a b u := by
  rw [← isControlOn_shift (σ := σ)]
  simp

/-- A disturbance function `d : ℝ → ℝ^l` is admissible on `[a, b]` if it is measurable and takes
values in `D` on `[a, b]`. -/
def IsDisturbanceOn {l : ℕ} (D : Set (EuclideanSpace ℝ (Fin l))) (a b : ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  Measurable d ∧ ∀ s ∈ Icc a b, d s ∈ D

/-- Definitional unfolding of `IsDisturbanceOn`. -/
theorem isDisturbanceOn_def {l : ℕ} (D : Set (EuclideanSpace ℝ (Fin l))) (a b : ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsDisturbanceOn D a b d = (Measurable d ∧ ∀ s ∈ Icc a b, d s ∈ D) := by
  rw [IsDisturbanceOn]

/-- Characterization of `IsDisturbanceOn`. -/
@[simp, grind =]
theorem isDisturbanceOn_iff {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b : ℝ}
    {d : ℝ → EuclideanSpace ℝ (Fin l)} :
    IsDisturbanceOn D a b d ↔ Measurable d ∧ ∀ s ∈ Icc a b, d s ∈ D := by
  rw [isDisturbanceOn_def]

/-- A constant disturbance inside `D` is admissible on any interval `[a, b]`. -/
theorem isDisturbanceOn_const {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b : ℝ}
    {d₀ : EuclideanSpace ℝ (Fin l)} (hd₀ : d₀ ∈ D) :
    IsDisturbanceOn D a b (fun _ ↦ d₀) :=
  ⟨measurable_const, fun _ _ ↦ hd₀⟩

/-- An admissible disturbance on `[a, b]` remains admissible on any subinterval `[c, d] ⊆ [a, b]`.
-/
theorem isDisturbanceOn_mono {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b c d : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} (hd : IsDisturbanceOn D a b w)
    (hsub : Icc c d ⊆ Icc a b) :
    IsDisturbanceOn D c d w :=
  ⟨hd.1, fun s hs ↦ hd.2 s (hsub hs)⟩

/-- Splicing two admissible disturbances on `[a, c]` and `[c, b]` at time `c` yields an
admissible disturbance on `[a, b]`. -/
theorem isDisturbanceOn_ite {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b c : ℝ}
    {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hd₁ : IsDisturbanceOn D a c d₁) (hd₂ : IsDisturbanceOn D c b d₂) :
    IsDisturbanceOn D a b (fun s ↦ if s < c then d₁ s else d₂ s) := by
  refine ⟨Measurable.ite (measurableSet_Iio : MeasurableSet (Iio c)) hd₁.1 hd₂.1, fun s hs ↦ ?_⟩
  dsimp only
  split_ifs with hsc
  · exact hd₁.2 s ⟨hs.1, hsc.le⟩
  · exact hd₂.2 s ⟨le_of_not_gt hsc, hs.2⟩

/-- Time-shifting an admissible disturbance by `σ`. -/
theorem isDisturbanceOn_shift {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b σ : ℝ}
    {d : ℝ → EuclideanSpace ℝ (Fin l)} :
    IsDisturbanceOn D a b (fun s ↦ d (s + σ)) ↔ IsDisturbanceOn D (a + σ) (b + σ) d := by
  constructor
  · rintro ⟨hm, hD⟩
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have hcomp : d = (fun s ↦ d (s + σ)) ∘ (fun s ↦ s - σ) := by
        ext s; simp
      rw [hcomp]
      exact hm.comp (measurable_id.sub_const σ)
    · simpa using hD (s - σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨hm, hD⟩
    exact ⟨hm.comp (measurable_id.add_const σ),
      fun s hs ↦ hD (s + σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- Time-shifting an admissible disturbance by `-σ`. -/
theorem isDisturbanceOn_shift_sub {l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))} {a b σ : ℝ}
    {d : ℝ → EuclideanSpace ℝ (Fin l)} :
    IsDisturbanceOn D (a + σ) (b + σ) (fun s ↦ d (s - σ)) ↔ IsDisturbanceOn D a b d := by
  rw [← isDisturbanceOn_shift (σ := σ)]
  simp

/-- A strategy `β` mapping controls to disturbances is nonanticipative on `[a, b]` if it maps
admissible controls on `[a, b]` to admissible disturbances on `[a, b]`, and whenever two
admissible controls agree almost everywhere on `[a, s]` (`s ∈ [a, b]`), their images under `β`
agree almost everywhere on `[a, s]`. -/
def IsNonanticipative {k l : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin k))) (D : Set (EuclideanSpace ℝ (Fin l)))
    (a b : ℝ)
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) : Prop :=
  (∀ u, IsControlOn U a b u → IsDisturbanceOn D a b (β u)) ∧
    ∀ s ∈ Icc a b, ∀ u₁ u₂, IsControlOn U a b u₁ → IsControlOn U a b u₂ →
      u₁ =ᵐ[volume.restrict (Icc a s)] u₂ →
      β u₁ =ᵐ[volume.restrict (Icc a s)] β u₂

/-- Definitional unfolding of `IsNonanticipative`. -/
theorem isNonanticipative_def {k l : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin k))) (D : Set (EuclideanSpace ℝ (Fin l)))
    (a b : ℝ)
    (β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) :
    IsNonanticipative U D a b β =
      ((∀ u, IsControlOn U a b u → IsDisturbanceOn D a b (β u)) ∧
        ∀ s ∈ Icc a b, ∀ u₁ u₂, IsControlOn U a b u₁ → IsControlOn U a b u₂ →
          u₁ =ᵐ[volume.restrict (Icc a s)] u₂ →
          β u₁ =ᵐ[volume.restrict (Icc a s)] β u₂) := by
  rw [IsNonanticipative]

/-- Characterization of `IsNonanticipative`. -/
@[simp, grind =]
theorem isNonanticipative_iff {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b : ℝ}
    {β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))} :
    IsNonanticipative U D a b β ↔
      (∀ u, IsControlOn U a b u → IsDisturbanceOn D a b (β u)) ∧
        ∀ s ∈ Icc a b, ∀ u₁ u₂, IsControlOn U a b u₁ → IsControlOn U a b u₂ →
          u₁ =ᵐ[volume.restrict (Icc a s)] u₂ →
          β u₁ =ᵐ[volume.restrict (Icc a s)] β u₂ := by
  rw [isNonanticipative_def]

private lemma ae_restrict_Icc_ite_left {α : Type*} {a s c : ℝ} {f₁ f₂ : ℝ → α}
    (hsc : s ≤ c) :
    (fun τ ↦ if τ < c then f₁ τ else f₂ τ) =ᵐ[volume.restrict (Icc a s)] f₁ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ τ : ℝ, τ ≠ c := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with τ hτne hτ
  have hlt : τ < c := lt_of_le_of_ne (hτ.2.trans hsc) hτne
  simp [hlt]

private lemma ae_restrict_Icc_split_ite {α : Type*} {a c s : ℝ} {f₁ f₂ g₁ g₂ : ℝ → α}
    (h1 : f₁ =ᵐ[volume.restrict (Icc a c)] g₁)
    (h2 : f₂ =ᵐ[volume.restrict (Icc c s)] g₂) :
    (fun τ ↦ if τ < c then f₁ τ else f₂ τ) =ᵐ[volume.restrict (Icc a s)]
      (fun τ ↦ if τ < c then g₁ τ else g₂ τ) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h1 h2 ⊢
  filter_upwards [h1, h2] with τ hτ1 hτ2 hτs
  split_ifs with hτc
  · exact hτ1 ⟨hτs.1, hτc.le⟩
  · exact hτ2 ⟨le_of_not_gt hτc, hτs.2⟩

private lemma ae_restrict_Icc_mono {α : Type*} {S₁ S₂ : Set ℝ} {f₁ f₂ : ℝ → α}
    (hsub : S₁ ⊆ S₂) (h : f₁ =ᵐ[volume.restrict S₂] f₂) :
    f₁ =ᵐ[volume.restrict S₁] f₂ :=
  h.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))

private lemma ae_restrict_Icc_shift_sub {α : Type*} {a s σ : ℝ} {f₁ f₂ : ℝ → α}
    (h : f₁ =ᵐ[volume.restrict (Icc a s)] f₂) :
    (fun r ↦ f₁ (r - σ)) =ᵐ[volume.restrict (Icc (a + σ) (s + σ))] (fun r ↦ f₂ (r - σ)) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h ⊢
  have hmp : MeasurePreserving (fun r : ℝ ↦ r - σ) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-σ)
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with r hr hrs
  exact hr ⟨by linarith [hrs.1], by linarith [hrs.2]⟩

/-- A constant disturbance defines a nonanticipative strategy. -/
theorem isNonanticipative_const {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b : ℝ} {d₀ : EuclideanSpace ℝ (Fin l)} (hd₀ : d₀ ∈ D) :
    IsNonanticipative U D a b (fun _ _ ↦ d₀) :=
  ⟨fun _ _ ↦ isDisturbanceOn_const hd₀, fun _ _ _ _ _ _ _ ↦ EventuallyEq.rfl⟩

/-- Any measurable state/control feedback `β₁ : ℝ^k → ℝ^l` mapping `U` into `D` induces a
nonanticipative strategy. -/
theorem isNonanticipative_of_measurable_feedback {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b : ℝ} {β₁ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)}
    (hβ₁ : Measurable β₁) (hD : ∀ u ∈ U, β₁ u ∈ D) :
    IsNonanticipative U D a b (fun u s ↦ β₁ (u s)) := by
  refine ⟨fun u hu ↦ ⟨hβ₁.comp hu.1, fun s hs ↦ hD (u s) (hu.2 s hs)⟩, ?_⟩
  intro s _ u₁ u₂ _ _ hae
  exact hae.fun_comp β₁

/-- Restricting a nonanticipative strategy on `[a, b]` to `[a, c]` by fixing an admissible tail
control `u₂` on `[c, b]`. -/
theorem isNonanticipative_restrict_left {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b c : ℝ} {β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))}
    {u₂ : ℝ → EuclideanSpace ℝ (Fin k)} (hβ : IsNonanticipative U D a b β)
    (hcb : c ≤ b) (hu₂ : IsControlOn U c b u₂) :
    IsNonanticipative U D a c (fun u₁ ↦ β (fun s ↦ if s < c then u₁ s else u₂ s)) := by
  refine ⟨fun u₁ hu₁ ↦ ?_, fun s hs u₁ u₁' hu₁ hu₁' hae ↦ ?_⟩
  · exact isDisturbanceOn_mono (hβ.1 _ (isControlOn_ite hu₁ hu₂)) (Icc_subset_Icc_right hcb)
  · have hae' : (fun τ ↦ if τ < c then u₁ τ else u₂ τ) =ᵐ[volume.restrict (Icc a s)]
        (fun τ ↦ if τ < c then u₁' τ else u₂ τ) := by
      exact (ae_restrict_Icc_ite_left hs.2).trans
        (hae.trans (ae_restrict_Icc_ite_left hs.2).symm)
    exact hβ.2 s ⟨hs.1, hs.2.trans hcb⟩ _ _
      (isControlOn_ite hu₁ hu₂) (isControlOn_ite hu₁' hu₂) hae'

/-- Restricting a nonanticipative strategy on `[a, b]` to `[c, b]` by fixing an admissible
prefix control `u₁` on `[a, c]`. -/
theorem isNonanticipative_restrict_right {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b c : ℝ} {β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))}
    {u₁ : ℝ → EuclideanSpace ℝ (Fin k)} (hβ : IsNonanticipative U D a b β)
    (hac : a ≤ c) (hu₁ : IsControlOn U a c u₁) :
    IsNonanticipative U D c b (fun u₂ ↦ β (fun s ↦ if s < c then u₁ s else u₂ s)) := by
  refine ⟨fun u₂ hu₂ ↦ ?_, fun s hs u₂ u₂' hu₂ hu₂' hae ↦ ?_⟩
  · exact isDisturbanceOn_mono (hβ.1 _ (isControlOn_ite hu₁ hu₂)) (Icc_subset_Icc_left hac)
  · have hae' : (fun τ ↦ if τ < c then u₁ τ else u₂ τ) =ᵐ[volume.restrict (Icc a s)]
        (fun τ ↦ if τ < c then u₁ τ else u₂' τ) :=
      ae_restrict_Icc_split_ite EventuallyEq.rfl hae
    have hres := hβ.2 s ⟨hac.trans hs.1, hs.2⟩ _ _
      (isControlOn_ite hu₁ hu₂) (isControlOn_ite hu₁ hu₂') hae'
    exact ae_restrict_Icc_mono (Icc_subset_Icc_left hac) hres

/-- Splicing a strategy `β₁` on `[a, c]` with a prefix-invariant family `β₂ u` of strategies on
`[c, b]` produces a nonanticipative strategy on `[a, b]`. -/
theorem isNonanticipative_piecewise_of_prefix {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b c : ℝ}
    {β₁ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))}
    {β₂ : (ℝ → EuclideanSpace ℝ (Fin k)) →
      (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hβ₁ : IsNonanticipative U D a c β₁)
    (hβ₂ : ∀ u, IsControlOn U a c u → IsNonanticipative U D c b (β₂ u))
    (hprefix : ∀ u₁ u₂, IsControlOn U a c u₁ → IsControlOn U a c u₂ →
      u₁ =ᵐ[volume.restrict (Icc a c)] u₂ →
      ∀ w, IsControlOn U c b w → β₂ u₁ w =ᵐ[volume.restrict (Icc c b)] β₂ u₂ w) :
    IsNonanticipative U D a b (fun u s ↦ if s < c then β₁ u s else β₂ u u s) := by
  refine ⟨fun u hu ↦ ?_, fun s hs u₁ u₂ hu₁ hu₂ hae ↦ ?_⟩
  · have huc : IsControlOn U a c u := isControlOn_mono hu (Icc_subset_Icc_right hcb)
    have hcb_u : IsControlOn U c b u := isControlOn_mono hu (Icc_subset_Icc_left hac)
    exact isDisturbanceOn_ite (hβ₁.1 u huc) ((hβ₂ u huc).1 u hcb_u)
  · have hu₁c := isControlOn_mono hu₁ (Icc_subset_Icc_right hcb)
    have hu₂c := isControlOn_mono hu₂ (Icc_subset_Icc_right hcb)
    rcases le_or_gt s c with hsc | hcs
    · have h1 : β₁ u₁ =ᵐ[volume.restrict (Icc a s)] β₁ u₂ :=
        hβ₁.2 s ⟨hs.1, hsc⟩ u₁ u₂ hu₁c hu₂c hae
      exact (ae_restrict_Icc_ite_left hsc).trans (h1.trans (ae_restrict_Icc_ite_left hsc).symm)
    · have hae_ac : u₁ =ᵐ[volume.restrict (Icc a c)] u₂ :=
        ae_restrict_Icc_mono (Icc_subset_Icc_right hcs.le) hae
      have h1 : β₁ u₁ =ᵐ[volume.restrict (Icc a c)] β₁ u₂ :=
        hβ₁.2 c (right_mem_Icc.mpr hac) u₁ u₂ hu₁c hu₂c hae_ac
      have hae_cs : u₁ =ᵐ[volume.restrict (Icc c s)] u₂ :=
        ae_restrict_Icc_mono (Icc_subset_Icc_left hac) hae
      have hu₁cb := isControlOn_mono hu₁ (Icc_subset_Icc_left hac)
      have hu₂cb := isControlOn_mono hu₂ (Icc_subset_Icc_left hac)
      have hpre_cs : β₂ u₁ u₁ =ᵐ[volume.restrict (Icc c s)] β₂ u₂ u₁ :=
        ae_restrict_Icc_mono (Icc_subset_Icc_right hs.2)
          (hprefix u₁ u₂ hu₁c hu₂c hae_ac u₁ hu₁cb)
      have h2_cs : β₂ u₂ u₁ =ᵐ[volume.restrict (Icc c s)] β₂ u₂ u₂ :=
        (hβ₂ u₂ hu₂c).2 s ⟨hcs.le, hs.2⟩ u₁ u₂ hu₁cb hu₂cb hae_cs
      exact ae_restrict_Icc_split_ite h1 (hpre_cs.trans h2_cs)

/-- Splicing a nonanticipative strategy `β₁` on `[a, b]` and `β₂` on `[c, b]` at time `c`. -/
theorem isNonanticipative_ite {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b c : ℝ}
    {β₁ β₂ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hβ₁ : IsNonanticipative U D a b β₁) (hβ₂ : IsNonanticipative U D c b β₂) :
    IsNonanticipative U D a b (fun u s ↦ if s < c then β₁ u s else β₂ u s) := by
  refine ⟨fun u hu ↦ ?_, fun s hs u₁ u₂ hu₁ hu₂ hae ↦ ?_⟩
  · exact isDisturbanceOn_ite
      (isDisturbanceOn_mono (hβ₁.1 u hu) (Icc_subset_Icc_right hcb))
      (hβ₂.1 u (isControlOn_mono hu (Icc_subset_Icc_left hac)))
  · rcases le_or_gt s c with hsc | hcs
    · exact (ae_restrict_Icc_ite_left hsc).trans
        ((hβ₁.2 s hs u₁ u₂ hu₁ hu₂ hae).trans (ae_restrict_Icc_ite_left hsc).symm)
    · have h1 : β₁ u₁ =ᵐ[volume.restrict (Icc a c)] β₁ u₂ :=
        hβ₁.2 c ⟨hac, hcb⟩ u₁ u₂ hu₁ hu₂
          (ae_restrict_Icc_mono (Icc_subset_Icc_right hcs.le) hae)
      have h2 : β₂ u₁ =ᵐ[volume.restrict (Icc c s)] β₂ u₂ :=
        hβ₂.2 s ⟨hcs.le, hs.2⟩ u₁ u₂
          (isControlOn_mono hu₁ (Icc_subset_Icc_left hac))
          (isControlOn_mono hu₂ (Icc_subset_Icc_left hac))
          (ae_restrict_Icc_mono (Icc_subset_Icc_left hac) hae)
      exact ae_restrict_Icc_split_ite h1 h2

/-- Time-shifting a nonanticipative strategy by `σ`. -/
theorem isNonanticipative_shift {k l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b σ : ℝ}
    {β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))} :
    IsNonanticipative U D a b (fun u s ↦ β (fun r ↦ u (r - σ)) (s + σ)) ↔
      IsNonanticipative U D (a + σ) (b + σ) β := by
  constructor
  · rintro ⟨hd, hna⟩
    refine ⟨fun v hv ↦ ?_, fun s hs v₁ v₂ hv₁ hv₂ hae ↦ ?_⟩
    · have hu : IsControlOn U a b (fun r ↦ v (r + σ)) := isControlOn_shift.mpr hv
      have hd_shift := hd _ hu
      rw [isDisturbanceOn_shift] at hd_shift
      simpa using hd_shift
    · have hu₁ : IsControlOn U a b (fun r ↦ v₁ (r + σ)) := isControlOn_shift.mpr hv₁
      have hu₂ : IsControlOn U a b (fun r ↦ v₂ (r + σ)) := isControlOn_shift.mpr hv₂
      have hae_sub : (fun r ↦ v₁ (r + σ)) =ᵐ[volume.restrict (Icc a (s - σ))]
          (fun r ↦ v₂ (r + σ)) := by
        simpa [sub_eq_add_neg] using ae_restrict_Icc_shift_sub (σ := -σ) hae
      have hres := hna (s - σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ _ hu₁ hu₂ hae_sub
      have hres' := ae_restrict_Icc_shift_sub (σ := σ) hres
      simpa using hres'
  · rintro ⟨hd, hna⟩
    refine ⟨fun u hu ↦ ?_, fun s hs u₁ u₂ hu₁ hu₂ hae ↦ ?_⟩
    · have hu' : IsControlOn U (a + σ) (b + σ) (fun r ↦ u (r - σ)) := by
        rw [← isControlOn_shift]
        simpa using hu
      exact isDisturbanceOn_shift.mpr (hd _ hu')
    · have hu₁' : IsControlOn U (a + σ) (b + σ) (fun r ↦ u₁ (r - σ)) :=
        isControlOn_shift.mp (by simpa using hu₁)
      have hu₂' : IsControlOn U (a + σ) (b + σ) (fun r ↦ u₂ (r - σ)) :=
        isControlOn_shift.mp (by simpa using hu₂)
      have hres := hna (s + σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ _ hu₁' hu₂'
        (ae_restrict_Icc_shift_sub hae)
      have hres' := ae_restrict_Icc_shift_sub (σ := -σ) hres
      simpa using hres'

/-! ### Section 3: Carathéodory ODE Trajectories -/

/-- A curve `x : ℝ → ℝ^m` is a Carathéodory solution to `x' = f(s, x, u(s), d(s))` with initial
value `x₀` at `a` on `[a, b]` if it is continuous on `[a, b]` and satisfies the integral equation
`x τ = x₀ + ∫ s in a..τ, f s (x s) (u s) (d s)` for all `τ ∈ [a, b]`. -/
def IsCaratheodorySol {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (a b : ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContinuousOn x (Icc a b) ∧
    ∀ τ ∈ Icc a b, x τ = x₀ + ∫ s in a..τ, f s (x s) (u s) (d s)

/-- Definitional unfolding of `IsCaratheodorySol`. -/
theorem isCaratheodorySol_def {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (a b : ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsCaratheodorySol f a b x₀ u d x =
      (ContinuousOn x (Icc a b) ∧
        ∀ τ ∈ Icc a b, x τ = x₀ + ∫ s in a..τ, f s (x s) (u s) (d s)) := by
  rw [IsCaratheodorySol]

/-- Characterization of `IsCaratheodorySol`. -/
@[simp, grind =]
theorem isCaratheodorySol_iff {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {a b : ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsCaratheodorySol f a b x₀ u d x ↔
      ContinuousOn x (Icc a b) ∧
        ∀ τ ∈ Icc a b, x τ = x₀ + ∫ s in a..τ, f s (x s) (u s) (d s) := by
  rw [isCaratheodorySol_def]

/-- Canonical Carathéodory trajectory on `[a, b]` starting from `x₀` at `a` under control `u` and
disturbance `d`, chosen via `Classical.epsilon`. -/
noncomputable def caratheodoryTraj {m k l : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (d : ℝ → EuclideanSpace ℝ (Fin l))
    (b : ℝ) : ℝ → EuclideanSpace ℝ (Fin m) :=
  Classical.epsilon (IsCaratheodorySol f a b x₀ u d)

section CaratheodoryHelpers

private lemma integrableOn_gameField {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    {x : ℝ → EuclideanSpace ℝ (Fin m)} (hx : ContinuousOn x (Icc a b)) :
    IntegrableOn (fun s ↦ f s (x s) (u s) (d s)) (Icc a b) := by
  rcases hf with ⟨hC₁, _, _, _, _, _, _, hcont, hbound, _⟩
  let g : (ℝ × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) →
      EuclideanSpace ℝ (Fin m) := fun q ↦ f q.1.1 q.1.2 q.2.1 q.2.2
  let S : Set ((ℝ × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) :=
    (Icc a b ×ˢ Set.univ) ×ˢ (U ×ˢ D)
  have hS_meas : Measurable (S.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  let q : Icc a b → S := fun s ↦
    ⟨((s.1, x s.1), (u s.1, d s.1)),
      ⟨⟨s.2, trivial⟩, ⟨hu.2 s.1 s.2, hd.2 s.1 s.2⟩⟩⟩
  have hq_meas : Measurable q :=
    Measurable.subtype_mk
      ((measurable_subtype_coe.prodMk
        (continuousOn_iff_continuous_domRestrict.mp hx).measurable).prodMk
        ((hu.1.comp measurable_subtype_coe).prodMk (hd.1.comp measurable_subtype_coe)))
  have hcomp_meas : Measurable (fun s : Icc a b ↦ f s.1 (x s.1) (u s.1) (d s.1)) :=
    hS_meas.comp hq_meas
  have hae : AEStronglyMeasurable (fun s ↦ f s (x s) (u s) (d s))
      (volume.restrict (Icc a b)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hcomp_meas).aestronglyMeasurable
  refine (integrableOn_const (C := C₁) isCompact_Icc.measure_lt_top.ne).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hbound s hs (x s) (u s) (hu.2 s hs) (d s) (hd.2 s hs)

private lemma intervalIntegrable_gameField {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    {x : ℝ → EuclideanSpace ℝ (Fin m)} (hx : ContinuousOn x (Icc a b))
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Icc a b) (hτ₂ : τ₂ ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ f s (x s) (u s) (d s)) volume τ₁ τ₂ :=
  (integrableOn_gameField hf hu hd hx).mono_set (uIcc_subset_Icc hτ₁ hτ₂) |>.intervalIntegrable

private noncomputable def picardNext {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) (y : C(Icc a b, EuclideanSpace ℝ (Fin m))) :
    C(Icc a b, EuclideanSpace ℝ (Fin m)) where
  toFun t := x₀ + ∫ s in a..t.1, f s (IccExtend hf.2.2.1 y s) (u s) (d s)
  continuous_toFun := by
    have hI : IntegrableOn (fun s ↦ f s (IccExtend hf.2.2.1 y s) (u s) (d s)) (uIcc a b) := by
      rw [uIcc_of_le hf.2.2.1]
      exact integrableOn_gameField hf hu hd y.continuous.Icc_extend'.continuousOn
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hf.2.2.1] at h
    exact (continuousOn_const.add h).comp_continuous continuous_subtype_val Subtype.prop

private lemma picardNext_apply {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) (y : C(Icc a b, EuclideanSpace ℝ (Fin m)))
    (t : Icc a b) :
    picardNext hf hu hd x₀ y t =
      x₀ + ∫ s in a..t.1, f s (IccExtend hf.2.2.1 y s) (u s) (d s) :=
  rfl

private lemma dist_iterate_picardNext_apply_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (y z : C(Icc a b, EuclideanSpace ℝ (Fin m))) (t : Icc a b) :
    dist ((picardNext hf hu hd x₀)^[n] y t) ((picardNext hf hu hd x₀)^[n] z t) ≤
      (C₂ * (t.1 - a)) ^ n / n ! * dist y z := by
  have hab : a ≤ b := hf.2.2.1
  have hC₂ : 0 ≤ C₂ := hf.2.1
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ n ih =>
    set Y := (picardNext hf hu hd x₀)^[n] y
    set Z := (picardNext hf hu hd x₀)^[n] z
    have hint : ∀ W : C(Icc a b, EuclideanSpace ℝ (Fin m)), IntervalIntegrable
        (fun s ↦ f s (IccExtend hab W s) (u s) (d s)) volume a t.1 := fun W ↦
      intervalIntegrable_gameField hf hu hd W.continuous.Icc_extend'.continuousOn
        (left_mem_Icc.mpr hab) t.2
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm,
      picardNext_apply, picardNext_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc _ ≤ ∫ s in a..t.1, C₂ * ((C₂ * (s - a)) ^ n / n ! * dist y z) := by
          refine norm_integral_le_of_norm_le t.2.1 ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          filter_upwards with s hst
          have hs : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans t.2.2⟩
          rw [IccExtend_of_mem hab _ hs, IccExtend_of_mem hab _ hs]
          refine (isGameDynamics_lip hf s hs (Y ⟨s, hs⟩) (Z ⟨s, hs⟩)
            (u s) (hu.2 s hs) (d s) (hd.2 s hs)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC₂
          simpa [dist_eq_norm] using ih ⟨s, hs⟩
      _ = (C₂ * (t.1 - a)) ^ (n + 1) / (n + 1)! * dist y z := by
          have hpull : ∫ s in a..t.1, C₂ * ((C₂ * (s - a)) ^ n / n ! * dist y z) =
              C₂ ^ (n + 1) * dist y z / n ! * ∫ s in a..t.1, (s - a) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1
            ext s
            rw [mul_pow, pow_succ]
            ring
          rw [hpull, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ n), integral_pow,
            sub_self, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast
          field_simp

private lemma exists_contractingWith_iterate_picardNext {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (n : ℕ) (K : ℝ≥0), ContractingWith K (picardNext hf hu hd x₀)^[n] := by
  have hab : a ≤ b := hf.2.2.1
  have hC₂ : 0 ≤ C₂ := hf.2.1
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (C₂ * (b - a))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have hnonneg : 0 ≤ (C₂ * (b - a)) ^ n / n ! := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  refine ⟨n, ((C₂ * (b - a)) ^ n / n !).toNNReal, Real.toNNReal_lt_one.mpr hn,
    LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [Real.coe_toNNReal _ hnonneg, ContinuousMap.dist_le (by positivity)]
  intro t
  refine (dist_iterate_picardNext_apply_le hf hu hd x₀ n y z t).trans ?_
  have h1 : 0 ≤ C₂ * (t.1 - a) := mul_nonneg hC₂ (sub_nonneg.mpr t.2.1)
  have h2 : C₂ * (t.1 - a) ≤ C₂ * (b - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hC₂
  gcongr

private lemma isFixedPt_picardNext {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsCaratheodorySol f a b x₀ u d x) :
    IsFixedPt (picardNext hf hu hd x₀) ⟨(Icc a b).domRestrict x, hx.1.domRestrict⟩ := by
  refine ContinuousMap.ext fun t ↦ ?_
  rw [picardNext_apply, ContinuousMap.coe_mk, domRestrict_apply, hx.2 t t.2]
  refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have hs' : s ∈ Icc a b := uIcc_subset_Icc ⟨le_rfl, hf.2.2.1⟩ t.2 hs
  simp [IccExtend_of_mem hf.2.2.1 _ hs']

end CaratheodoryHelpers

/-- Existence and uniqueness on `[a, b]` of a Carathéodory solution to the differential game ODE,
established via Banach's fixed-point theorem for an iterate of the Picard operator on
`C([a, b], ℝ^m)`. -/
theorem existsUnique_caratheodorySol {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ x, IsCaratheodorySol f a b x₀ u d x ∧
      ∀ y, IsCaratheodorySol f a b x₀ u d y → EqOn y x (Icc a b) := by
  obtain ⟨n, K, hK⟩ := exists_contractingWith_iterate_picardNext hf hu hd x₀
  obtain ⟨y, hy⟩ : ∃ y, IsFixedPt (picardNext hf hu hd x₀) y :=
    ⟨_, hK.isFixedPt_fixedPoint_iterate⟩
  have hab : a ≤ b := hf.2.2.1
  have hsol : IsCaratheodorySol f a b x₀ u d (IccExtend hab y) := by
    refine ⟨y.continuous.Icc_extend'.continuousOn, fun t ht ↦ ?_⟩
    rw [IccExtend_of_mem hab _ ht]
    conv_lhs => rw [← hy]
    rw [picardNext_apply]
  refine ⟨IccExtend hab y, hsol, fun z hz t ht ↦ ?_⟩
  have hfp_z := (isFixedPt_picardNext hf hu hd x₀ hz).iterate n
  have hfp_y := (isFixedPt_picardNext hf hu hd x₀ hsol).iterate n
  have heq := hK.fixedPoint_unique' hfp_z hfp_y
  exact congrArg (fun w : C(Icc a b, EuclideanSpace ℝ (Fin m)) ↦ w ⟨t, ht⟩) heq

/-- `caratheodoryTraj` is a valid Carathéodory solution on `[a, b]`. -/
theorem isCaratheodorySol_caratheodoryTraj {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    IsCaratheodorySol f a b x₀ u d (caratheodoryTraj f a x₀ u d b) :=
  Classical.epsilon_spec (let ⟨x, hx, _⟩ := existsUnique_caratheodorySol hf hu hd x₀; ⟨x, hx⟩)

/-- Continuity of `caratheodoryTraj` on `[a, b]`. -/
theorem continuousOn_caratheodoryTraj {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (caratheodoryTraj f a x₀ u d b) (Icc a b) :=
  (isCaratheodorySol_caratheodoryTraj hf hu hd x₀).1

/-- Integral equation satisfied by `caratheodoryTraj` on `[a, b]`. -/
theorem caratheodoryTraj_eq_integral {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    caratheodoryTraj f a x₀ u d b τ =
      x₀ + ∫ s in a..τ, f s (caratheodoryTraj f a x₀ u d b s) (u s) (d s) :=
  (isCaratheodorySol_caratheodoryTraj hf hu hd x₀).2 τ hτ

/-- Initial value property `caratheodoryTraj f a x₀ u d b a = x₀`. -/
theorem caratheodoryTraj_init {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    caratheodoryTraj f a x₀ u d b a = x₀ := by
  rw [caratheodoryTraj_eq_integral hf hu hd x₀ (left_mem_Icc.mpr hf.2.2.1),
    intervalIntegral.integral_same, add_zero]

/-- Any Carathéodory solution on `[a, b]` agrees with `caratheodoryTraj` on `[a, b]`. -/
theorem caratheodoryTraj_eq_of_isCaratheodorySol {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    {x₀ : EuclideanSpace ℝ (Fin m)} {x : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsCaratheodorySol f a b x₀ u d x) :
    EqOn (caratheodoryTraj f a x₀ u d b) x (Icc a b) := by
  obtain ⟨y, _, hy_uniq⟩ := existsUnique_caratheodorySol hf hu hd x₀
  have h1 := hy_uniq (caratheodoryTraj f a x₀ u d b)
    (isCaratheodorySol_caratheodoryTraj hf hu hd x₀)
  have h2 := hy_uniq x hx
  exact fun τ hτ ↦ (h1 hτ).trans (h2 hτ).symm

/-- Almost-everywhere congruence of trajectories under a.e.-agreeing controls and disturbances. -/
theorem caratheodoryTraj_congr_ae {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin k)} {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu₁ : IsControlOn U a b u₁) (hu₂ : IsControlOn U a b u₂)
    (hd₁ : IsDisturbanceOn D a b d₁) (hd₂ : IsDisturbanceOn D a b d₂)
    (hu_ae : u₁ =ᵐ[volume.restrict (Icc a b)] u₂)
    (hd_ae : d₁ =ᵐ[volume.restrict (Icc a b)] d₂)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    EqOn (caratheodoryTraj f a x₀ u₁ d₁ b) (caratheodoryTraj f a x₀ u₂ d₂ b) (Icc a b) := by
  let x := caratheodoryTraj f a x₀ u₁ d₁ b
  have hsol : IsCaratheodorySol f a b x₀ u₂ d₂ x := by
    refine ⟨continuousOn_caratheodoryTraj hf hu₁ hd₁ x₀, fun τ hτ ↦ ?_⟩
    dsimp [x]
    rw [caratheodoryTraj_eq_integral hf hu₁ hd₁ x₀ hτ]
    congr 1
    refine intervalIntegral.integral_congr_ae' ?_
      (Filter.Eventually.of_forall fun s hs ↦ absurd (hs.1.trans_le hs.2) (not_lt.mpr hτ.1))
    have hsub : Ioc a τ ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)
    have hu' := ae_restrict_Icc_mono hsub hu_ae
    have hd' := ae_restrict_Icc_mono hsub hd_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hu' hd'
    filter_upwards [hu', hd'] with s hsu hsd hs
    rw [hsu hs, hsd hs]
  exact fun τ hτ ↦ (caratheodoryTraj_eq_of_isCaratheodorySol hf hu₂ hd₂ hsol hτ).symm

/-- Agreement of trajectories truncated at an earlier terminal time `b₁ ≤ b₂`. -/
theorem caratheodoryTraj_congr_end {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b₁ b₂ C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b₂ C₁ C₂)
    (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b₂ u) (hd : IsDisturbanceOn D a b₂ d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    EqOn (caratheodoryTraj f a x₀ u d b₁) (caratheodoryTraj f a x₀ u d b₂) (Icc a b₁) := by
  have hsub : Icc a b₁ ⊆ Icc a b₂ := Icc_subset_Icc_right hb₁₂
  have hf₁ : IsGameDynamics f U D a b₁ C₁ C₂ :=
    hf.mono_interval (left_mem_Icc.mpr hf.2.2.1) ⟨hab₁, hb₁₂⟩ hab₁
  have hsol : IsCaratheodorySol f a b₁ x₀ u d (caratheodoryTraj f a x₀ u d b₂) :=
    ⟨(continuousOn_caratheodoryTraj hf hu hd x₀).mono hsub,
      fun τ hτ ↦ caratheodoryTraj_eq_integral hf hu hd x₀ (hsub hτ)⟩
  exact caratheodoryTraj_eq_of_isCaratheodorySol hf₁
    (isControlOn_mono hu hsub) (isDisturbanceOn_mono hd hsub) hsol

/-- Semigroup property of Carathéodory trajectories: for `a ≤ r ≤ τ ≤ b`, evolving from `a` to
`τ` equals evolving from `a` to `r` and then from `r` to `τ`. -/
theorem caratheodoryTraj_semigroup {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b r τ C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    (har : a ≤ r) (hrτ : r ≤ τ) (hτb : τ ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    caratheodoryTraj f a x₀ u d b τ =
      caratheodoryTraj f r (caratheodoryTraj f a x₀ u d b r) u d b τ := by
  let x := caratheodoryTraj f a x₀ u d b
  have hrb : r ≤ b := hrτ.trans hτb
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left har
  have hf_rb : IsGameDynamics f U D r b C₁ C₂ :=
    hf.mono_interval ⟨har, hrb⟩ (right_mem_Icc.mpr hf.2.2.1) hrb
  have hsol : IsCaratheodorySol f r b (x r) u d x := by
    refine ⟨(continuousOn_caratheodoryTraj hf hu hd x₀).mono hsub, fun s hs ↦ ?_⟩
    have hx_c := continuousOn_caratheodoryTraj hf hu hd x₀
    have hint₁ := intervalIntegrable_gameField hf hu hd hx_c
      (left_mem_Icc.mpr hf.2.2.1) ⟨har, hrb⟩
    have hint₂ := intervalIntegrable_gameField hf hu hd hx_c ⟨har, hrb⟩ (hsub hs)
    dsimp [x]
    rw [caratheodoryTraj_eq_integral hf hu hd x₀ (hsub hs),
      caratheodoryTraj_eq_integral hf hu hd x₀ ⟨har, hrb⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  exact (caratheodoryTraj_eq_of_isCaratheodorySol hf_rb
    (isControlOn_mono hu hsub) (isDisturbanceOn_mono hd hsub) hsol ⟨hrτ, hτb⟩).symm

/-- Time-shift invariance of Carathéodory trajectories for autonomous game dynamics. -/
theorem caratheodoryTraj_shift {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b σ τ C₁ C₂ : ℝ} (hf : IsGameDynamics f U D (a + σ) (b + σ) C₁ C₂)
    (haut : IsAutonomousGame f)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U (a + σ) (b + σ) u) (hd : IsDisturbanceOn D (a + σ) (b + σ) d)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hτ : τ ∈ Icc a b) :
    caratheodoryTraj f a x₀ (fun s ↦ u (s + σ)) (fun s ↦ d (s + σ)) b τ =
      caratheodoryTraj f (a + σ) x₀ u d (b + σ) (τ + σ) := by
  let y : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ caratheodoryTraj f (a + σ) x₀ u d (b + σ) (s + σ)
  have hf_ab : IsGameDynamics f U D a b C₁ C₂ := by
    simpa using hf.shift_of_isAutonomousGame haut (-σ)
  have hsol : IsCaratheodorySol f a b x₀ (fun s ↦ u (s + σ)) (fun s ↦ d (s + σ)) y := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · exact (continuousOn_caratheodoryTraj hf hu hd x₀).comp
        (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · dsimp [y]
      rw [caratheodoryTraj_eq_integral hf hu hd x₀ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        ← intervalIntegral.integral_comp_add_right]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      exact haut (r + σ) r (y r) (u (r + σ)) (d (r + σ))
  exact caratheodoryTraj_eq_of_isCaratheodorySol hf_ab
    (isControlOn_shift.mpr hu) (isDisturbanceOn_shift.mpr hd) hsol hτ

/-- Backward time-shift invariance of Carathéodory trajectories for autonomous game dynamics. -/
theorem caratheodoryTraj_shift_sub {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b σ τ C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    (haut : IsAutonomousGame f)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hτ : τ ∈ Icc a b) :
    caratheodoryTraj f (a + σ) x₀ (fun s ↦ u (s - σ)) (fun s ↦ d (s - σ)) (b + σ) (τ + σ) =
      caratheodoryTraj f a x₀ u d b τ := by
  have h := caratheodoryTraj_shift (hf.shift_of_isAutonomousGame haut σ) haut
    (isControlOn_shift_sub.mpr hu) (isDisturbanceOn_shift_sub.mpr hd) x₀ hτ
  simpa using h.symm

/-- Distance from the initial state along a Carathéodory trajectory is bounded by `C₁ * (τ - a)`.
-/
theorem norm_caratheodoryTraj_sub_init_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    ‖caratheodoryTraj f a x₀ u d b τ - x₀‖ ≤ C₁ * (τ - a) := by
  rw [caratheodoryTraj_eq_integral hf hu hd x₀ hτ, add_sub_cancel_left]
  calc ‖∫ s in a..τ, f s (caratheodoryTraj f a x₀ u d b s) (u s) (d s)‖
      ≤ C₁ * |τ - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le hτ.1] at hs
        have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hτ.2⟩
        exact isGameDynamics_bound hf s hs_ab _ (u s) (hu.2 s hs_ab) (d s) (hd.2 s hs_ab)
    _ = C₁ * (τ - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]

/-- Lipschitz continuity in time of a Carathéodory trajectory with constant `C₁` on `[a, b]`. -/
theorem lipschitzOnWith_caratheodoryTraj {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    LipschitzOnWith C₁.toNNReal (caratheodoryTraj f a x₀ u d b) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal C₁ hf.1, Real.dist_eq,
    caratheodoryTraj_eq_integral hf hu hd x₀ hτ₁,
    caratheodoryTraj_eq_integral hf hu hd x₀ hτ₂, add_sub_add_left_eq_sub]
  have hx_c := continuousOn_caratheodoryTraj hf hu hd x₀
  have h1 := intervalIntegrable_gameField hf hu hd hx_c (left_mem_Icc.mpr hf.2.2.1) hτ₁
  have h2 := intervalIntegrable_gameField hf hu hd hx_c (left_mem_Icc.mpr hf.2.2.1) hτ₂
  rw [intervalIntegral.integral_interval_sub_left h1 h2]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  have hs_ab : s ∈ Icc a b := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hτ₂ hτ₁)) hs
  exact isGameDynamics_bound hf s hs_ab _ (u s) (hu.2 s hs_ab) (d s) (hd.2 s hs_ab)

/-- Grönwall stability of Carathéodory trajectories with respect to initial state under
a.e.-agreeing disturbances and shared control. -/
theorem norm_caratheodoryTraj_sub_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd₁ : IsDisturbanceOn D a b d₁) (hd₂ : IsDisturbanceOn D a b d₂)
    (hd_ae : d₁ =ᵐ[volume.restrict (Icc a b)] d₂)
    (x₁ x₂ : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    ‖caratheodoryTraj f a x₁ u d₁ b τ - caratheodoryTraj f a x₂ u d₂ b τ‖ ≤
      ‖x₁ - x₂‖ * Real.exp (C₂ * (τ - a)) := by
  let traj₁ := caratheodoryTraj f a x₁ u d₁ b
  let traj₂ := caratheodoryTraj f a x₂ u d₁ b
  have hcongr : traj₂ τ = caratheodoryTraj f a x₂ u d₂ b τ :=
    caratheodoryTraj_congr_ae hf hu hu hd₁ hd₂ EventuallyEq.rfl hd_ae x₂ hτ
  rw [← hcongr]
  let ψ : ℝ → ℝ := fun s ↦ ‖traj₁ s - traj₂ s‖
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    ((continuousOn_caratheodoryTraj hf hu hd₁ x₁).sub
      (continuousOn_caratheodoryTraj hf hu hd₁ x₂)).norm
  have hgron : ∀ t ∈ Icc a b, ψ t ≤ ‖x₁ - x₂‖ + C₂ * ∫ s in a..t, ψ s := by
    intro t ht
    have hint₁ := intervalIntegrable_gameField hf hu hd₁
      (continuousOn_caratheodoryTraj hf hu hd₁ x₁) (left_mem_Icc.mpr hf.2.2.1) ht
    have hint₂ := intervalIntegrable_gameField hf hu hd₁
      (continuousOn_caratheodoryTraj hf hu hd₁ x₂) (left_mem_Icc.mpr hf.2.2.1) ht
    have hsub : traj₁ t - traj₂ t = (x₁ - x₂) +
        ∫ s in a..t, (f s (traj₁ s) (u s) (d₁ s) - f s (traj₂ s) (u s) (d₁ s)) := by
      dsimp [traj₁, traj₂]
      rw [caratheodoryTraj_eq_integral hf hu hd₁ x₁ ht,
        caratheodoryTraj_eq_integral hf hu hd₁ x₂ ht,
        add_sub_add_comm, ← intervalIntegral.integral_sub hint₁ hint₂]
    have hint_ψ : IntervalIntegrable (fun s ↦ C₂ * ψ s) volume a t :=
      (ContinuousOn.const_mul hψ_cont C₂).mono (uIcc_subset_Icc (left_mem_Icc.mpr hf.2.2.1) ht)
        |>.intervalIntegrable
    calc ψ t = ‖(x₁ - x₂) +
          ∫ s in a..t, (f s (traj₁ s) (u s) (d₁ s) - f s (traj₂ s) (u s) (d₁ s))‖ :=
          by rw [← hsub]
      _ ≤ ‖x₁ - x₂‖ +
          ‖∫ s in a..t, (f s (traj₁ s) (u s) (d₁ s) - f s (traj₂ s) (u s) (d₁ s))‖ :=
          norm_add_le _ _
      _ ≤ ‖x₁ - x₂‖ + ∫ s in a..t, C₂ * ψ s := by
          gcongr
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hint_ψ
          filter_upwards with s hs
          have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
          exact isGameDynamics_lip hf s hs_ab (traj₁ s) (traj₂ s)
            (u s) (hu.2 s hs_ab) (d₁ s) (hd₁.2 s hs_ab)
      _ = ‖x₁ - x₂‖ + C₂ * ∫ s in a..t, ψ s := by
          rw [intervalIntegral.integral_const_mul]
  exact TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hf.2.1 hgron τ hτ

/-- Almost-everywhere differentiability of a Carathéodory trajectory on `[a, b]`. -/
theorem hasDerivAt_ae_caratheodoryTraj {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {a b C₁ C₂ : ℝ} (hf : IsGameDynamics f U D a b C₁ C₂)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U a b u) (hd : IsDisturbanceOn D a b d)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∀ᵐ τ, τ ∈ Icc a b →
      HasDerivAt (caratheodoryTraj f a x₀ u d b)
        (f τ (caratheodoryTraj f a x₀ u d b τ) (u τ) (d τ)) τ := by
  let traj := caratheodoryTraj f a x₀ u d b
  have hab : a ≤ b := hf.2.2.1
  have hint := intervalIntegrable_gameField hf hu hd (continuousOn_caratheodoryTraj hf hu hd x₀)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hae := hint.ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at hae
  have hna : ∀ᵐ τ : ℝ, τ ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ τ : ℝ, τ ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hae, hna, hnb] with τ hτ hτa hτb hmem
  have hIoo : Ioo a b ∈ 𝓝 τ :=
    Ioo_mem_nhds (lt_of_le_of_ne hmem.1 hτa.symm) (lt_of_le_of_ne hmem.2 hτb)
  have hev : traj =ᶠ[𝓝 τ] fun r ↦ x₀ + ∫ s in a..r, f s (traj s) (u s) (d s) := by
    filter_upwards [hIoo] with r hr
    exact caratheodoryTraj_eq_integral hf hu hd x₀ (Ioo_subset_Icc_self hr)
  have hd_int := (hτ hmem a (left_mem_Icc.mpr hab)).const_add x₀
  exact hd_int.congr_of_eventuallyEq hev

private lemma deriv_comp_contDiffAt_caratheodoryTraj {m : ℕ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {traj : ℝ → EuclideanSpace ℝ (Fin m)}
    {s : ℝ} {v : EuclideanSpace ℝ (Fin m)}
    (hcd : ContDiffAt ℝ 1 (Function.uncurry ψ) (s, traj s))
    (htraj : HasDerivAt traj v s) :
    deriv (fun r ↦ ψ r (traj r)) s =
      deriv (fun r ↦ ψ r (traj s)) s + ⟪v, gradient (ψ s) (traj s)⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry ψ) (s, traj s) :=
    hcd.differentiableAt one_ne_zero
  have ht_line : HasDerivAt (fun r : ℝ ↦ (r, traj s)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (traj s))
  have ht_h := hdiff.hasFDerivAt.comp_hasDerivAt s ht_line
  change HasDerivAt (fun r ↦ ψ r (traj s)) _ s at ht_h
  have ht_deriv : deriv (fun r ↦ ψ r (traj s)) s =
      fderiv ℝ (Function.uncurry ψ) (s, traj s) (1, 0) := ht_h.deriv
  have hx_line : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (s, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))) (traj s) :=
    (hasFDerivAt_const s (traj s)).prodMk (hasFDerivAt_id (traj s))
  have hx_h := hdiff.hasFDerivAt.comp (traj s) hx_line
  change HasFDerivAt (ψ s) _ (traj s) at hx_h
  have hgrad_inner : ⟪v, gradient (ψ s) (traj s)⟫_ℝ =
      fderiv ℝ (Function.uncurry ψ) (s, traj s) (0, v) := by
    rw [real_inner_comm, inner_gradient_left, hx_h.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  have hpath_deriv : HasDerivAt (fun r ↦ (r, traj r)) (1, v) s :=
    (hasDerivAt_id s).prodMk htraj
  have htot_h := hdiff.hasFDerivAt.comp_hasDerivAt s hpath_deriv
  change HasDerivAt (fun r ↦ ψ r (traj r)) _ s at htot_h
  have hsplit : ((1 : ℝ), v) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) + ((0 : ℝ), v) :=
    Prod.ext (by simp) (by simp)
  rw [htot_h.deriv, hsplit, map_add, ht_deriv, hgrad_inner]

private lemma comp_contDiffAt_caratheodoryTraj_integral_step {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {t σ C₁ r : ℝ} {K : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin m)}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    {traj : ℝ → EuclideanSpace ℝ (Fin m)}
    (hC₁ : 0 ≤ C₁) (hσ_pos : 0 < σ) (hσr : σ < r) (hCσr : C₁ * σ < r)
    (hLip : LipschitzOnWith K (Function.uncurry ψ) (Metric.ball (t, x₀) r))
    (hcd_ball : ∀ q ∈ Metric.ball (t, x₀) r, ContDiffAt ℝ 1 (Function.uncurry ψ) q)
    (htraj_init : traj t = x₀)
    (htraj_bound : ∀ s ∈ Icc t (t + σ), ‖traj s - x₀‖ ≤ C₁ * (s - t))
    (htraj_lip : LipschitzOnWith C₁.toNNReal traj (Icc t (t + σ)))
    (htraj_deriv : ∀ᵐ s, s ∈ Icc t (t + σ) →
      HasDerivAt traj (f s (traj s) (u s) (d s)) s) :
    IntervalIntegrable
      (fun s ↦ deriv (fun r ↦ ψ r (traj s)) s +
        ⟪f s (traj s) (u s) (d s), gradient (ψ s) (traj s)⟫_ℝ)
      volume t (t + σ) ∧
    ψ (t + σ) (traj (t + σ)) - ψ t x₀ =
      ∫ s in t..(t + σ),
        (deriv (fun r ↦ ψ r (traj s)) s +
          ⟪f s (traj s) (u s) (d s), gradient (ψ s) (traj s)⟫_ℝ) := by
  have ht_le : t ≤ t + σ := by linarith
  have hmaps : MapsTo (fun s ↦ (s, traj s)) (uIcc t (t + σ)) (Metric.ball (t, x₀) r) := by
    intro s hs
    rw [uIcc_of_le ht_le] at hs
    have hst : dist s t < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hφx : dist (traj s) x₀ < r := by
      rw [dist_eq_norm]
      have h1 : C₁ * (s - t) ≤ C₁ * σ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC₁
      exact (htraj_bound s hs).trans_lt (h1.trans_lt hCσr)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hst, hφx⟩
  have hpath_lip : LipschitzOnWith (max 1 C₁.toNNReal) (fun s ↦ (s, traj s)) (uIcc t (t + σ)) :=
    by
    rw [uIcc_of_le ht_le]
    exact (LipschitzWith.id.lipschitzOnWith).prodMk htraj_lip
  have hcomp_ac : AbsolutelyContinuousOnInterval
      ((Function.uncurry ψ) ∘ (fun s ↦ (s, traj s))) t (t + σ) :=
    hLip.comp_absolutelyContinuousOnInterval (g := fun s ↦ (s, traj s))
      hmaps hpath_lip.absolutelyContinuousOnInterval
  have h_chain : ∀ᵐ s, s ∈ uIoc t (t + σ) →
      deriv (fun r ↦ ψ r (traj r)) s =
        deriv (fun r ↦ ψ r (traj s)) s +
          ⟪f s (traj s) (u s) (d s), gradient (ψ s) (traj s)⟫_ℝ := by
    filter_upwards [htraj_deriv] with s hs_ae hs_uIoc
    have hs : s ∈ Icc t (t + σ) := by
      rw [← uIcc_of_le ht_le]
      exact uIoc_subset_uIcc hs_uIoc
    have hball : (s, traj s) ∈ Metric.ball (t, x₀) r := hmaps (by rwa [uIcc_of_le ht_le])
    exact deriv_comp_contDiffAt_caratheodoryTraj (hcd_ball (s, traj s) hball) (hs_ae hs)
  refine ⟨hcomp_ac.intervalIntegrable_deriv.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr h_chain), ?_⟩
  have hftc := hcomp_ac.integral_deriv_eq_sub
  dsimp only [Function.comp_def, Function.uncurry] at hftc
  rw [htraj_init] at hftc
  rw [← hftc]
  exact intervalIntegral.integral_congr_ae h_chain

/-- Integral chain rule along a Carathéodory trajectory for a function `ψ : ℝ × ℝ^m → ℝ` that is
`C¹` at `(t, x₀)`: for small `σ > 0` (`t + σ ≤ T`) and any admissible control/disturbance pair on
`[t, t + σ]`, the increment `ψ (t + σ) (traj (t + σ)) - ψ t x₀` equals the integral of
`∂_t ψ + ⟨f, ∇_x ψ⟩` along `traj`. -/
theorem comp_contDiffAt_caratheodoryTraj_integral {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ t : ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (ht : t ∈ Icc t₀ T)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t, x₀)) :
    ∃ σ₀ > 0, ∀ σ ∈ Ioc 0 σ₀, t + σ ≤ T →
      ∀ u d, IsControlOn U t (t + σ) u → IsDisturbanceOn D t (t + σ) d →
        IntervalIntegrable
          (fun s ↦ deriv (fun r ↦ ψ r (caratheodoryTraj f t x₀ u d (t + σ) s)) s +
            ⟪f s (caratheodoryTraj f t x₀ u d (t + σ) s) (u s) (d s),
              gradient (ψ s) (caratheodoryTraj f t x₀ u d (t + σ) s)⟫_ℝ)
          volume t (t + σ) ∧
        ψ (t + σ) (caratheodoryTraj f t x₀ u d (t + σ) (t + σ)) - ψ t x₀ =
          ∫ s in t..(t + σ),
            (deriv (fun r ↦ ψ r (caratheodoryTraj f t x₀ u d (t + σ) s)) s +
              ⟪f s (caratheodoryTraj f t x₀ u d (t + σ) s) (u s) (d s),
                gradient (ψ s) (caratheodoryTraj f t x₀ u d (t + σ) s)⟫_ℝ) := by
  obtain ⟨K, s_lip, hs_lip, hLip⟩ := hψ.exists_lipschitzOnWith
  have hs_cd : {q : ℝ × EuclideanSpace ℝ (Fin m) |
      ContDiffAt ℝ 1 (Function.uncurry ψ) q} ∈ 𝓝 (t, x₀) :=
    hψ.eventually (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_lip hs_cd)
  let σ₀ : ℝ := min (r / 2) (r / (2 * (C₁ + 1)))
  have hC₁ : 0 ≤ C₁ := hf.1
  have hσ₀_pos : 0 < σ₀ := lt_min (by positivity) (by positivity)
  refine ⟨σ₀, hσ₀_pos, fun σ hσ hσT u d hu hd ↦ ?_⟩
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1, hσ.1], hσT⟩
  have hf_sub : IsGameDynamics f U D t (t + σ) C₁ C₂ :=
    hf.mono_interval ht htσ_mem (by linarith [hσ.1])
  have hσr : σ < r := by linarith [hσ.2.trans (min_le_left (r / 2) (r / (2 * (C₁ + 1))))]
  have hCσr : C₁ * σ < r := by
    have h1 : σ ≤ r / (2 * (C₁ + 1)) := hσ.2.trans (min_le_right _ _)
    have h2 : C₁ * σ ≤ C₁ * (r / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁
    have h3 : C₁ * (r / (2 * (C₁ + 1))) < r / 2 := by
      have hpos : 0 < C₁ + 1 := by linarith
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  exact comp_contDiffAt_caratheodoryTraj_integral_step hC₁ hσ.1 hσr hCσr
    (hLip.mono fun q hq ↦ (hr_sub hq).1) (fun q hq ↦ (hr_sub hq).2)
    (caratheodoryTraj_init hf_sub hu hd x₀)
    (fun s hs ↦ norm_caratheodoryTraj_sub_init_le hf_sub hu hd x₀ hs)
    (lipschitzOnWith_caratheodoryTraj hf_sub hu hd x₀)
    (hasDerivAt_ae_caratheodoryTraj hf_sub hu hd x₀)

end Papers.arxiv_2503_23912
