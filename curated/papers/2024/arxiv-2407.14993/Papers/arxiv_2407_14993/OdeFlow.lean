module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.Smoothness
public import TauCeti.Analysis.ODE.GlobalSolution

import TauCeti.Analysis.ODE.Gronwall

/-!
# Autonomous ODE Flows, Observation Schedules, and Snake Parameter Classes

This module develops the autonomous ordinary differential equation flow API, observation-time
regularity conditions, trajectory tubes, the snake parameter class, one-sided Hausdorff distance,
and the continuous integral Grönwall inequality for `arXiv:2407.14993v1`.

## Main declarations

* `odeFlow`, `odeFlow_eq_globalSolution`, `odeFlow_zero`, `hasDerivAt_odeFlow`,
  `eq_odeFlow_of_hasDerivAt`, `odeFlow_eq_integral`, `odeFlow_semigroup`: global flow of an
  autonomous Lipschitz vector field on `EuclideanSpace ℝ (Fin d)` and specializations to
  `odeSmoothClass`.
* `IsEquidistantTime`, `HasCoverTime`, `hasCoverTime_of_isEquidistantTime`: observation-time
  assumptions and verification of `HasCoverTime` with constant `3` for equidistant schedules.
* `trajectoryTube`, `trajectoryTube_eq_empty_of_deriv_eq_zero`, `tubeDist`, `TrajectoryFamily`,
  `snakeBaseClass`, `snakeParamClass`, `oneSidedHausdorffDist`,
  `tubeDist_le_oneSidedHausdorffDist_of_linear`: trajectory tubes, extended-nonnegative tube
  distance, multi-trajectory ODE configurations, and codimension-one Hausdorff covering bounds.
* `gronwall_integral_Icc`: continuous integral Grönwall inequality on `[a, b]`.

## Source correspondence

* Section 2.2, Eq. (1) (`sec_model.tex`) — `odeFlow`, `odeFlow_semigroup`.
* Assumption `EquidistantTime` (`sec_stubble.tex`) — `IsEquidistantTime`.
* Definition 4.1 (`\label{def:tube}`, `sec_snake.tex`) — `trajectoryTube`, `tubeDist`.
* Remark 4.2 (`\label{rem:snake:lower:tube}`, `sec_snake.tex`) —
  `trajectoryTube_eq_empty_of_deriv_eq_zero`.
* Definition 4.3 (`\label{def:snake:smoothnessclass}`, `sec_snake.tex`) — `TrajectoryFamily`,
  `snakeBaseClass`, `snakeParamClass`.
* Assumption `CoverTime` and Remark 4.6(i) (`\label{ass:snake:lower:cover}`, `sec_snake.tex`) —
  `HasCoverTime`, `hasCoverTime_of_isEquidistantTime`.
* Definition D.2 (`\label{def:hausdorff}`, `sec_app_snake.tex`) — `oneSidedHausdorffDist`.
* Lemma A.10 (`\label{lem:snake:lower:Gronwall}`, `sec_app_kernel.tex`) — `gronwall_integral_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### Autonomous ODE flow on `EuclideanSpace ℝ (Fin d)` -/

/-- Global flow `U(f, x, t)` of the autonomous initial value problem `u'(t) = f(u(t))`, `u(0) = x`
on `EuclideanSpace ℝ (Fin d)` when `f` is globally Lipschitz, defaulting to `x` otherwise. -/
def odeFlow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ K : ℝ≥0, LipschitzWith K f then ODE.globalSolution f h.choose_spec x t else x

lemma odeFlow_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow f x t = @dite _ (∃ K : ℝ≥0, LipschitzWith K f) (Classical.propDecidable _)
      (fun h ↦ ODE.globalSolution f h.choose_spec x t) (fun _ ↦ x) := by rfl

/-- On any `K`-Lipschitz vector field `f`, `odeFlow f` agrees with `ODE.globalSolution f hf`. -/
theorem odeFlow_eq_globalSolution {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow f x t = ODE.globalSolution f hf x t := by
  classical
  have hex : ∃ K' : ℝ≥0, LipschitzWith K' f := ⟨K, hf⟩
  rw [odeFlow_def, dite_eq_left_of_eq_true (eq_true hex),
    ODE.globalSolution_congr f hex.choose_spec hf x]

/-- Initial condition law `U(f, x, 0) = x`. -/
@[simp, grind =]
theorem odeFlow_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : odeFlow f x 0 = x := by
  classical
  by_cases h : ∃ K : ℝ≥0, LipschitzWith K f
  · rw [odeFlow_eq_globalSolution h.choose_spec, ODE.globalSolution_zero]
  · rw [odeFlow_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Every trajectory `t ↦ odeFlow f x t` is continuous on `ℝ`. -/
theorem continuous_odeFlow_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (odeFlow f x) := by
  classical
  by_cases h : ∃ K : ℝ≥0, LipschitzWith K f
  · rw [funext (odeFlow_eq_globalSolution h.choose_spec x)]
    exact ODE.continuous_globalSolution_apply f h.choose_spec x
  · rw [show odeFlow f x = fun _ ↦ x from funext fun t ↦ by
      rw [odeFlow_def, dite_eq_right_of_eq_false (eq_false h)]]
    exact continuous_const

/-- Joint continuity of `(t, x) ↦ odeFlow f x t` when `f` is globally Lipschitz. -/
theorem continuous_odeFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ odeFlow f p.2 p.1 := by
  rcases hf with ⟨K, hK⟩
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ odeFlow f p.2 p.1) =
    fun p ↦ ODE.globalSolution f hK p.2 p.1 from
      funext fun p ↦ odeFlow_eq_globalSolution hK p.2 p.1]
  exact ODE.continuous_globalSolution f hK

/-- For a globally Lipschitz vector field `f`, `t ↦ odeFlow f x t` solves `u'(t) = f(u(t))`. -/
theorem hasDerivAt_odeFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (odeFlow f x) (f (odeFlow f x t)) t := by
  rcases hf with ⟨K, hK⟩
  rw [funext (odeFlow_eq_globalSolution hK x)]; exact ODE.hasDerivAt_globalSolution f hK x t

/-- Derivative formula `deriv (odeFlow f x) t = f (odeFlow f x t)` for globally Lipschitz `f`. -/
theorem deriv_odeFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (odeFlow f x) t = f (odeFlow f x t) :=
  (hasDerivAt_odeFlow hf x t).deriv

/-- Global uniqueness: any curve `γ : ℝ → ℝ^d` solving `γ'(t) = f(γ(t))` everywhere equals
`odeFlow f (γ 0)`. -/
theorem eq_odeFlow_of_hasDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) : γ = odeFlow f (γ 0) := by
  rcases hf with ⟨K, hK⟩
  funext t; rw [odeFlow_eq_globalSolution hK]; exact congrFun (ODE.eq_globalSolution f hK hγ) t

/-- Duhamel integral identity `odeFlow f x t = x + ∫ s in 0..t, f (odeFlow f x s)`. -/
theorem odeFlow_eq_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow f x t = x + ∫ s in (0 : ℝ)..t, f (odeFlow f x s) := by
  rcases hf with ⟨K, hK⟩
  rw [funext (odeFlow_eq_globalSolution hK x)]; exact ODE.globalSolution_eq_integral f hK x t

/-- Semigroup property `U(f, U(f, x, s), t) = U(f, x, s + t)` of the autonomous ODE flow. -/
theorem odeFlow_semigroup {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    odeFlow f (odeFlow f x s) t = odeFlow f x (s + t) := by
  rcases hf with ⟨K, hK⟩
  simp only [odeFlow_eq_globalSolution hK]; exact (ODE.globalSolution_add f hK x s t).symm

/-- Time-reversal identity `odeFlow f x (-t) = odeFlow (-f) x t` for globally Lipschitz `f`. -/
theorem odeFlow_neg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow f x (-t) = odeFlow (-f) x t := by
  rcases hf with ⟨K, hK⟩
  rw [odeFlow_eq_globalSolution hK, odeFlow_eq_globalSolution hK.neg]
  exact ODE.globalSolution_neg f hK x t

/-- Flow of a constant vector field `x ↦ v` is affine translation `x + t • v`. -/
theorem odeFlow_const {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow (fun _ ↦ v) x t = x + t • v := by
  have hlip : ∃ K : ℝ≥0, LipschitzWith K (fun _ : EuclideanSpace ℝ (Fin d) ↦ v) :=
    ⟨0, LipschitzWith.const v⟩
  have hγ : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  simpa using (congrFun (eq_odeFlow_of_hasDerivAt hlip hγ) t).symm

/-- Flow of the zero vector field fixes every initial condition. -/
@[simp, grind =]
theorem odeFlow_zero_field {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x t = x := by
  change odeFlow (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) x t = x
  rw [odeFlow_const, smul_zero, add_zero]

/-- Monotonicity of `odeSmoothClass d β L Lβ` in the top Hölder constant `Lβ`. -/
lemma odeSmoothClass_mono_Lbeta {d : ℕ} {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ₁ Lβ₂ : ℝ} (hLβ : Lβ₁ ≤ Lβ₂) :
    odeSmoothClass d β L Lβ₁ ⊆ odeSmoothClass d β L Lβ₂ := by
  intro f hf; rw [mem_odeSmoothClass_iff] at hf ⊢; intro j
  rcases mem_holderClassScalar_iff.mp (hf j) with ⟨hβ₁, hk⟩
  exact mem_holderClassScalar_iff.mpr ⟨holderSeminormClass_mono hLβ hβ₁, hk⟩

/-- Every `f ∈ odeSmoothClass d β L Lβ` with `1 ≤ β` and nonnegative constants is globally
Lipschitz. -/
theorem exists_lipschitzWith_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) : ∃ K : ℝ≥0, LipschitzWith K f := by
  rw [odeSmoothClass_def] at hf; exact exists_lipschitzWith_of_mem_holderClassVec hβ hL hLβ hf

/-- Specialization of `hasDerivAt_odeFlow` to `f ∈ odeSmoothClass d β L Lβ` (`1 ≤ β`). -/
theorem hasDerivAt_odeFlow_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (odeFlow f x) (f (odeFlow f x t)) t :=
  hasDerivAt_odeFlow (exists_lipschitzWith_of_mem_odeSmoothClass hβ hL hLβ hf) x t

/-- Specialization of `deriv_odeFlow` to `f ∈ odeSmoothClass d β L Lβ` (`1 ≤ β`). -/
theorem deriv_odeFlow_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (odeFlow f x) t = f (odeFlow f x t) :=
  (hasDerivAt_odeFlow_of_mem_odeSmoothClass hβ hL hLβ hf x t).deriv

/-- Specialization of `eq_odeFlow_of_hasDerivAt` to `f ∈ odeSmoothClass d β L Lβ` (`1 ≤ β`). -/
theorem eq_odeFlow_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) : γ = odeFlow f (γ 0) :=
  eq_odeFlow_of_hasDerivAt (exists_lipschitzWith_of_mem_odeSmoothClass hβ hL hLβ hf) hγ

/-- Specialization of `odeFlow_eq_integral` to `f ∈ odeSmoothClass d β L Lβ` (`1 ≤ β`). -/
theorem odeFlow_eq_integral_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow f x t = x + ∫ s in (0 : ℝ)..t, f (odeFlow f x s) :=
  odeFlow_eq_integral (exists_lipschitzWith_of_mem_odeSmoothClass hβ hL hLβ hf) x t

/-- Specialization of `odeFlow_semigroup` to `f ∈ odeSmoothClass d β L Lβ` (`1 ≤ β`). -/
theorem odeFlow_semigroup_of_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ odeSmoothClass d β L Lβ) (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    odeFlow f (odeFlow f x s) t = odeFlow f x (s + t) :=
  odeFlow_semigroup (exists_lipschitzWith_of_mem_odeSmoothClass hβ hL hLβ hf) x s t

/-! ### Observation-time assumptions (`IsEquidistantTime`, `HasCoverTime`) -/

/-- Equidistant observation schedule with step size `dt > 0`: for every trajectory `j`,
`T j = nObs j * dt` and the `i`-th observation occurs at `t j i = (i + 1) * dt`
(corresponding to `t_{j, 0} = 0`, `t_{j, n_j} = T_j`, and `t_{j, i} - t_{j, i - 1} = dt`). -/
def IsEquidistantTime {m : ℕ} {nObs : Fin m → ℕ} (T : Fin m → ℝ)
    (t : (j : Fin m) → Fin (nObs j) → ℝ) (dt : ℝ) : Prop :=
  0 < dt ∧ (∀ j : Fin m, T j = (nObs j : ℝ) * dt) ∧
    ∀ (j : Fin m) (i : Fin (nObs j)), t j i = ((i.1 + 1 : ℕ) : ℝ) * dt

lemma isEquidistantTime_def {m : ℕ} {nObs : Fin m → ℕ} (T : Fin m → ℝ)
    (t : (j : Fin m) → Fin (nObs j) → ℝ) (dt : ℝ) :
    IsEquidistantTime T t dt ↔ 0 < dt ∧ (∀ j : Fin m, T j = (nObs j : ℝ) * dt) ∧
      ∀ (j : Fin m) (i : Fin (nObs j)), t j i = ((i.1 + 1 : ℕ) : ℝ) * dt := by rfl

@[simp, grind =]
lemma isEquidistantTime_iff {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ} :
    IsEquidistantTime T t dt ↔ 0 < dt ∧ (∀ j : Fin m, T j = (nObs j : ℝ) * dt) ∧
      ∀ (j : Fin m) (i : Fin (nObs j)), t j i = ((i.1 + 1 : ℕ) : ℝ) * dt := by rfl

/-- Under `IsEquidistantTime T t dt`, every observation time `t j i` lies in `[0, T j]`. -/
lemma IsEquidistantTime.mem_Icc {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ}
    (heq : IsEquidistantTime T t dt) (j : Fin m) (i : Fin (nObs j)) :
    t j i ∈ Set.Icc 0 (T j) := by
  rcases heq with ⟨hdt, hT, ht⟩; rw [ht j i, hT j]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.2) hdt.le⟩

/-- Under `IsEquidistantTime T t dt`, total time satisfies `∑ k, T k = (∑ k, nObs k) * dt`. -/
lemma IsEquidistantTime.sum_T_eq {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ} (heq : IsEquidistantTime T t dt) :
    ∑ k : Fin m, T k = ((∑ k : Fin m, nObs k : ℕ) : ℝ) * dt := by
  rcases heq with ⟨_, hT, _⟩; simp [hT, ← Finset.sum_mul]

/-- Under `IsEquidistantTime T t dt` with `0 < ∑ k, nObs k`, the average observation density
`(∑ k, nObs k) / (∑ k, T k)` equals `dt⁻¹`. -/
lemma IsEquidistantTime.sum_nObs_div_sum_T {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ} (heq : IsEquidistantTime T t dt)
    (hn : 0 < ∑ k : Fin m, nObs k) :
    ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k) = dt⁻¹ := by
  have hn_pos : (0 : ℝ) < ((∑ k : Fin m, nObs k : ℕ) : ℝ) := by exact_mod_cast hn
  rw [heq.sum_T_eq]; field_simp [hn_pos.ne', heq.1.ne']

/-- Time-covering assumption `CoverTime`: on every subinterval
`[a, b] ⊆ [0, T j]` with `a < b`, the number of observations on trajectory `j` is bounded by
`max 1 (Ccvrtm * (b - a) * n / Tsum)`. -/
def HasCoverTime {m : ℕ} {nObs : Fin m → ℕ} (T : Fin m → ℝ)
    (t : (j : Fin m) → Fin (nObs j) → ℝ) (Ccvrtm : ℝ) : Prop :=
  0 < Ccvrtm ∧ ∀ (j : Fin m) ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T j →
    ((Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b).card : ℝ) ≤
      max 1 (Ccvrtm * (b - a) * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k))

lemma hasCoverTime_def {m : ℕ} {nObs : Fin m → ℕ} (T : Fin m → ℝ)
    (t : (j : Fin m) → Fin (nObs j) → ℝ) (Ccvrtm : ℝ) :
    HasCoverTime T t Ccvrtm ↔ 0 < Ccvrtm ∧ ∀ (j : Fin m) ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T j →
      ((Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b).card : ℝ) ≤
        max 1 (Ccvrtm * (b - a) * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k)) := by rfl

@[simp, grind =]
lemma hasCoverTime_iff {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {Ccvrtm : ℝ} :
    HasCoverTime T t Ccvrtm ↔ 0 < Ccvrtm ∧ ∀ (j : Fin m) ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T j →
      ((Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b).card : ℝ) ≤
        max 1 (Ccvrtm * (b - a) * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k)) := by rfl

/-- Unrestricted interval bound from `HasCoverTime`: when all observation times on trajectory `j`
lie in `[0, T j]` with `0 < T j` and `0 ≤ ∑ k, T k`, the `HasCoverTime` cardinality bound holds on
every closed interval `[a, b] ⊆ ℝ`, without requiring `[a, b] ⊆ [0, T j]`. -/
theorem HasCoverTime.card_filter_mem_Icc_le {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {Ccvrtm : ℝ} (hcov : HasCoverTime T t Ccvrtm)
    {j : Fin m} (hTj : 0 < T j) (hTsum : 0 ≤ ∑ k : Fin m, T k)
    (ht_mem : ∀ i : Fin (nObs j), t j i ∈ Set.Icc 0 (T j)) (a b : ℝ) :
    ((Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b).card : ℝ) ≤
      max 1 (Ccvrtm * (b - a) * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k)) := by
  rcases hcov with ⟨hC, hcov_bound⟩
  let a' := max 0 a; let b' := min (T j) b
  have hfilter_eq : (Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b) =
      Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a' b' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, a', b', max_le_iff,
      le_min_iff]
    exact ⟨fun h ↦ ⟨⟨(ht_mem i).1, h.1⟩, ⟨(ht_mem i).2, h.2⟩⟩, fun h ↦ ⟨h.1.2, h.2.2⟩⟩
  rw [hfilter_eq]
  rcases lt_trichotomy a' b' with hlt | heq | hgt
  · refine (hcov_bound j (le_max_left 0 a) hlt (min_le_left (T j) b)).trans (max_le_max le_rfl ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) (le_max_right _ _)) hC.le)
      (Nat.cast_nonneg _)) hTsum
  · rw [heq]
    have hb'_mem : b' ∈ Set.Icc 0 (T j) := ⟨heq ▸ le_max_left 0 a, min_le_left (T j) b⟩
    let D := Ccvrtm * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k)
    let ε := min (T j / 2) (if 0 < D then D⁻¹ else 1)
    have hε_pos : 0 < ε := lt_min (half_pos hTj) (by split_ifs with hD <;> positivity)
    have hDε : Ccvrtm * ε * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k) ≤ 1 := by
      rw [show Ccvrtm * ε * ((∑ k : Fin m, nObs k : ℕ) : ℝ) / (∑ k : Fin m, T k) = ε * D by
        dsimp [D]; ring]
      by_cases hD : 0 < D
      · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by simp [hD])) hD.le).trans
          (inv_mul_cancel₀ hD.ne').le
      · nlinarith [not_lt.mp hD, hε_pos.le]
    refine le_trans ?_ (le_max_left _ _)
    by_cases hleft : b' + ε ≤ T j
    · have hsub : (Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc b' b') ⊆
          Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc b' (b' + ε) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi ⊢
        exact ⟨hi.1, hi.2.trans (by linarith)⟩
      have h1 := hcov_bound j hb'_mem.1 (by linarith) hleft
      rw [add_sub_cancel_left] at h1
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h1.trans (max_le le_rfl hDε))
    · have hright : 0 ≤ b' - ε := by linarith [min_le_left (T j / 2) (if 0 < D then D⁻¹ else 1),
        hb'_mem.2]
      have hsub : (Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc b' b') ⊆
          Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc (b' - ε) b' := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi ⊢
        exact ⟨by linarith [hi.1], hi.2⟩
      have h1 := hcov_bound j hright (by linarith) hb'_mem.2
      rw [sub_sub_cancel] at h1
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h1.trans (max_le le_rfl hDε))
  · have hemp : (Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a' b') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ by linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero]; exact zero_le_one.trans (le_max_left _ _)

/-- **Remark 4.6(i)**: any equidistant observation schedule (`IsEquidistantTime T t dt`) with at
least one total observation satisfies `HasCoverTime T t 3`. -/
theorem hasCoverTime_of_isEquidistantTime {m : ℕ} {nObs : Fin m → ℕ} {T : Fin m → ℝ}
    {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ}
    (heq : IsEquidistantTime T t dt) (hn : 0 < ∑ k : Fin m, nObs k) :
    HasCoverTime T t 3 := by
  refine ⟨by norm_num, fun j a b _ _ _ ↦ ?_⟩
  let S := Finset.univ.filter fun i : Fin (nObs j) ↦ t j i ∈ Set.Icc a b
  by_cases hcard : S.card ≤ 1
  · exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ 1).trans (le_max_left _ _)
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let imin := S.min' hne; let imax := S.max' hne
    have hmap_sub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Icc imin.1 imax.1 := fun k hk ↦ by
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (S.min'_le i hi), Fin.le_def.mp (S.le_max' i hi)⟩
    have hcard_le : S.card ≤ imax.1 + 1 - imin.1 := by
      have hc := Finset.card_le_card hmap_sub; rwa [Finset.card_map, Nat.card_Icc] at hc
    have himin_le : imin.1 ≤ imax.1 := Fin.le_def.mp (S.min'_le imax (S.max'_mem hne))
    have hnat_diff : ((S.card - 1 : ℕ) : ℝ) ≤ (imax.1 : ℝ) - (imin.1 : ℝ) :=
      (Nat.cast_le.mpr (by omega : S.card - 1 ≤ imax.1 - imin.1)).trans_eq (Nat.cast_sub himin_le)
    have hmin_mem := (Finset.mem_filter.mp (S.min'_mem hne)).2
    have hmax_mem := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hdt_span : ((S.card - 1 : ℕ) : ℝ) * dt ≤ b - a := by
      calc ((S.card - 1 : ℕ) : ℝ) * dt ≤ ((imax.1 : ℝ) - (imin.1 : ℝ)) * dt :=
            mul_le_mul_of_nonneg_right hnat_diff heq.1.le
        _ = t j imax - t j imin := by rw [heq.2.2 j imax, heq.2.2 j imin]; push_cast; ring
        _ ≤ b - a := sub_le_sub hmax_mem.2 hmin_mem.1
    have hcard_real : (S.card : ℝ) ≤ 3 * ((S.card - 1 : ℕ) : ℝ) := by
      have hsub_cast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ S.card)
      have h2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ S.card)
      linarith
    refine le_trans ?_ (le_max_right _ _)
    rw [mul_div_assoc, heq.sum_nObs_div_sum_T hn]
    calc (S.card : ℝ) ≤ 3 * ((S.card - 1 : ℕ) : ℝ) := hcard_real
      _ = 3 * (((S.card - 1 : ℕ) : ℝ) * dt) * dt⁻¹ := by field_simp [heq.1.ne']
      _ ≤ 3 * (b - a) * dt⁻¹ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdt_span (by norm_num)) (inv_pos.mpr heq.1).le

/-! ### Trajectory tubes, snake parameter class, and one-sided Hausdorff distance -/

/-- Closed normal tube `\mathcal{T}(u, δ)` of radius `δ` around a trajectory `u : ℝ → ℝ^d` over
`[0, T]` (`\label{def:tube}`(i)): points `u(t) + v` with `t ∈ [0, T]`, `deriv u t ≠ 0`,
`⟪v, deriv u t⟫_ℝ = 0`, and `‖v‖ ≤ δ`. -/
def trajectoryTube {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (T δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ t ∈ Set.Icc 0 T, ∃ v : EuclideanSpace ℝ (Fin d),
    deriv u t ≠ 0 ∧ inner ℝ v (deriv u t) = 0 ∧ ‖v‖ ≤ δ ∧ y = u t + v}

lemma trajectoryTube_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (T δ : ℝ) :
    trajectoryTube u T δ = {y | ∃ t ∈ Set.Icc 0 T, ∃ v : EuclideanSpace ℝ (Fin d),
      deriv u t ≠ 0 ∧ inner ℝ v (deriv u t) = 0 ∧ ‖v‖ ≤ δ ∧ y = u t + v} := by rfl

@[simp, grind =]
lemma mem_trajectoryTube_iff {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {T δ : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ trajectoryTube u T δ ↔ ∃ t ∈ Set.Icc 0 T, ∃ v : EuclideanSpace ℝ (Fin d),
      deriv u t ≠ 0 ∧ inner ℝ v (deriv u t) = 0 ∧ ‖v‖ ≤ δ ∧ y = u t + v := by rfl

/-- Monotonicity of `trajectoryTube u T δ` in the radius `δ`. -/
lemma trajectoryTube_mono_radius {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {T δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : trajectoryTube u T δ₁ ⊆ trajectoryTube u T δ₂ := by
  rintro y ⟨t, ht, v, hdu, horth, hv, rfl⟩; exact ⟨t, ht, v, hdu, horth, hv.trans hδ, rfl⟩

/-- Monotonicity of `trajectoryTube u T δ` in the time horizon `T`. -/
lemma trajectoryTube_mono_time {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {T₁ T₂ δ : ℝ}
    (hT : T₁ ≤ T₂) : trajectoryTube u T₁ δ ⊆ trajectoryTube u T₂ δ := by
  rintro y ⟨t, ht, v, hdu, horth, hv, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.trans hT⟩, v, hdu, horth, hv, rfl⟩

/-- **Remark 4.2**: if `deriv u t = 0` for all `t ∈ [0, T]`, then
`trajectoryTube u T δ = ∅`. -/
theorem trajectoryTube_eq_empty_of_deriv_eq_zero {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {T δ : ℝ} (hzero : ∀ t ∈ Set.Icc 0 T, deriv u t = 0) : trajectoryTube u T δ = ∅ := by
  ext y; simp only [mem_trajectoryTube_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun t ht _ hdu ↦ False.elim (hdu (hzero t ht))

/-- Extended-nonnegative tube covering distance `d_{\mathcal{T}}(A, θ)` (`\label{def:tube}`(ii)),
defined in `ℝ≥0∞` as the infimum of `ENNReal.ofReal δ` over all `δ > 0` whose trajectory tubes
cover `A` (evaluating to `⊤` when no finite radius covers `A`). -/
def tubeDist {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (T : Fin m → ℝ) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ) (_ : A ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) δ),
    ENNReal.ofReal δ

lemma tubeDist_def {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (T : Fin m → ℝ) :
    tubeDist A f xInit T =
      ⨅ (δ : ℝ) (_ : 0 < δ) (_ : A ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) δ),
        ENNReal.ofReal δ := by rfl

/-- If `A` is covered by the `δ`-tubes (`0 < δ`), then `tubeDist A f xInit T ≤ ENNReal.ofReal δ`. -/
theorem tubeDist_le_ofReal_of_subset {d m : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcov : A ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) δ) :
    tubeDist A f xInit T ≤ ENNReal.ofReal δ :=
  iInf₂_le_of_le δ hδ (iInf_le _ hcov)

/-- Characterization of `tubeDist A f xInit T ≤ ENNReal.ofReal δ` for `0 ≤ δ`. -/
theorem tubeDist_le_ofReal_iff {d m : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    tubeDist A f xInit T ≤ ENNReal.ofReal δ ↔
      ∀ δ' > δ, A ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) δ' := by
  constructor
  · intro hle δ' hδ'
    have hlt : tubeDist A f xInit T < ENNReal.ofReal δ' :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hδ hδ')).mpr hδ')
    rw [tubeDist_def, iInf_lt_iff] at hlt; rcases hlt with ⟨r, hr_lt⟩
    rw [iInf_lt_iff] at hr_lt; rcases hr_lt with ⟨_, hr_lt⟩
    rw [iInf_lt_iff] at hr_lt; rcases hr_lt with ⟨hcov, hof⟩
    exact hcov.trans (Set.iUnion_mono fun _ ↦ trajectoryTube_mono_radius
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hδ hδ')).mp hof).le)
  · intro h; refine le_of_forall_gt fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact (tubeDist_le_ofReal_of_subset (by linarith) (h (δ + 1) (by linarith))).trans_lt
        ENNReal.ofReal_lt_top
    · have hδ_lt_c : δ < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hδ hc_top).mp hc
      let δ' := (δ + c.toReal) / 2
      have hδ'_lt : ENNReal.ofReal δ' < c := by
        rw [← ENNReal.ofReal_toReal hc_top, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        dsimp [δ']; linarith
      exact (tubeDist_le_ofReal_of_subset (by dsimp [δ']; linarith)
        (h δ' (by dsimp [δ']; linarith))).trans_lt hδ'_lt

/-- Multi-trajectory autonomous ODE configuration `θ = (f, x_{1..m}, T_{1..m})` in `ℝ^d`. -/
@[ext]
structure TrajectoryFamily (d : ℕ) where
  /-- Number of observed trajectories `m`. -/
  m : ℕ
  /-- Autonomous ODE vector field `f : ℝ^d → ℝ^d`. -/
  f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Initial conditions `x_1, …, x_m ∈ ℝ^d`. -/
  xInit : Fin m → EuclideanSpace ℝ (Fin d)
  /-- Maximum observation times `T_1, …, T_m ∈ ℝ`. -/
  T : Fin m → ℝ

/-- Base snake parameter set `\Theta^{snake}_{d, β, m}(L_0, …, L_ℓ, L_β)` with fixed trajectory
count `m`. -/
def snakeBaseClass (d m : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    Set (TrajectoryFamily d) :=
  {θ | θ.m = m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ ∀ j : Fin θ.m, 0 < θ.T j}

lemma snakeBaseClass_def (d m : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    snakeBaseClass d m β L Lβ =
      {θ | θ.m = m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ ∀ j : Fin θ.m, 0 < θ.T j} := by rfl

@[simp, grind =]
lemma mem_snakeBaseClass_iff {d m : ℕ} {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    {θ : TrajectoryFamily d} :
    θ ∈ snakeBaseClass d m β L Lβ ↔
      θ.m = m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ ∀ j : Fin θ.m, 0 < θ.T j := by rfl

/-- Snake parameter class `\Theta^{snake}_{d, β}(L_0, …, L_ℓ, L_β, δ, T_sum)`. -/
def snakeParamClass (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ δ Tsum : ℝ) :
    Set (TrajectoryFamily d) :=
  {θ | 0 < θ.m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ (∀ j : Fin θ.m, 0 < θ.T j) ∧
    (∑ j : Fin θ.m, θ.T j = Tsum) ∧ tubeDist (unitCube d) θ.f θ.xInit θ.T ≤ ENNReal.ofReal δ}

lemma snakeParamClass_def (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ δ Tsum : ℝ) :
    snakeParamClass d β L Lβ δ Tsum =
      {θ | 0 < θ.m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ (∀ j : Fin θ.m, 0 < θ.T j) ∧
        (∑ j : Fin θ.m, θ.T j = Tsum) ∧
          tubeDist (unitCube d) θ.f θ.xInit θ.T ≤ ENNReal.ofReal δ} := by rfl

@[simp, grind =]
lemma mem_snakeParamClass_iff {d : ℕ} {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ δ Tsum : ℝ} {θ : TrajectoryFamily d} :
    θ ∈ snakeParamClass d β L Lβ δ Tsum ↔
      0 < θ.m ∧ θ.f ∈ odeSmoothClass d β L Lβ ∧ (∀ j : Fin θ.m, 0 < θ.T j) ∧
        (∑ j : Fin θ.m, θ.T j = Tsum) ∧
          tubeDist (unitCube d) θ.f θ.xInit θ.T ≤ ENNReal.ofReal δ := by rfl

/-- Monotonicity of `snakeParamClass` in the Hölder seminorm constant `Lβ`. -/
lemma snakeParamClass_mono_Lbeta {d : ℕ} {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ₁ Lβ₂ δ Tsum : ℝ} (hLβ : Lβ₁ ≤ Lβ₂) :
    snakeParamClass d β L Lβ₁ δ Tsum ⊆ snakeParamClass d β L Lβ₂ δ Tsum := by
  intro θ hθ; rcases mem_snakeParamClass_iff.mp hθ with ⟨hm, hf, hT, hsum, hcov⟩
  exact mem_snakeParamClass_iff.mpr ⟨hm, odeSmoothClass_mono_Lbeta hLβ hf, hT, hsum, hcov⟩

/-- One-sided Hausdorff distance `d_⊂(A, B) = ⨆ a ∈ A, ⨅ b ∈ B, edist a b`
between subsets of `EuclideanSpace ℝ (Fin k)`. -/
def oneSidedHausdorffDist {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k))) : ℝ≥0∞ :=
  ⨆ a ∈ A, ⨅ b ∈ B, edist a b

lemma oneSidedHausdorffDist_def {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k))) :
    oneSidedHausdorffDist A B = ⨆ a ∈ A, ⨅ b ∈ B, edist a b := by rfl

/-- Upper bound criterion for `oneSidedHausdorffDist A B`. -/
lemma oneSidedHausdorffDist_le_of_forall {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    {c : ℝ≥0∞} (h : ∀ a ∈ A, ∃ b ∈ B, edist a b ≤ c) : oneSidedHausdorffDist A B ≤ c := by
  rw [oneSidedHausdorffDist_def]; refine iSup₂_le fun a ha ↦ ?_
  rcases h a ha with ⟨b, hb, hbc⟩; exact iInf₂_le_of_le b hb hbc

/-- For trajectories moving linearly along `basisVec ⟨0, hd⟩` at speed `b > 0` from initial points
with `(xInit j).ofLp 0 = 0` over horizons `T j ≥ b⁻¹`, the tube distance to `unitCube d` is at
most the codimension-one `oneSidedHausdorffDist` on `unitCube (d - 1)`. -/
theorem tubeDist_le_oneSidedHausdorffDist_of_linear {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ} {b : ℝ} (hb : 0 < b)
    (hx0 : ∀ j : Fin m, (xInit j).ofLp ⟨0, hd⟩ = 0) (hT : ∀ j : Fin m, b⁻¹ ≤ T j)
    (hlin : ∀ (j : Fin m) (t : ℝ), odeFlow f (xInit j) t = xInit j + (b * t) • basisVec ⟨0, hd⟩) :
    tubeDist (unitCube d) f xInit T ≤ oneSidedHausdorffDist (unitCube (d - 1))
      (Set.range fun j : Fin m ↦ deleteCoordProj ⟨0, hd⟩ (xInit j)) := by
  have hmem_tube : ∀ (j : Fin m) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCube d) {r : ℝ}
      (hr : ‖deleteCoordProj ⟨0, hd⟩ (y - xInit j)‖ ≤ r),
      y ∈ trajectoryTube (odeFlow f (xInit j)) (T j) r := by
    intro j y hy r hr; rw [mem_trajectoryTube_iff]
    let t := y.ofLp ⟨0, hd⟩ / b
    have hy0 := mem_unitCube_iff.mp hy ⟨0, hd⟩
    have ht_mem : t ∈ Set.Icc 0 (T j) := ⟨div_nonneg hy0.1 hb.le,
      (div_le_div_of_nonneg_right hy0.2 hb.le).trans ((one_div b).le.trans (hT j))⟩
    have hderiv : deriv (odeFlow f (xInit j)) t = b • basisVec ⟨0, hd⟩ := by
      rw [funext (hlin j)]
      simpa using ((((hasDerivAt_id t).const_mul b).smul_const (basisVec ⟨0, hd⟩)).const_add
        (xInit j)).deriv
    let v := y - odeFlow f (xInit j) t
    have hv0 : coordProj ⟨0, hd⟩ v = 0 := by
      simp [v, hlin j t, hx0 j, t, mul_div_cancel₀ _ hb.ne']
    refine ⟨t, ht_mem, v, ?_, ?_, ?_, by simp [v]⟩
    · rw [hderiv]; intro h0; have hnorm := congrArg norm h0; simp [norm_smul, hb.ne'] at hnorm
    · rw [hderiv, real_inner_smul_right, ← coordProj_eq_inner, hv0, mul_zero]
    · have hsq := norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq ⟨0, hd⟩ v
      have hdel : deleteCoordProj ⟨0, hd⟩ v = deleteCoordProj ⟨0, hd⟩ (y - xInit j) := by
        have hv_eq : v = (y - xInit j) - (b * t) • basisVec ⟨0, hd⟩ := by
          rw [show v = y - odeFlow f (xInit j) t from rfl, hlin j t]; abel
        have hb0 : deleteCoordProj ⟨0, hd⟩ (basisVec ⟨0, hd⟩) = 0 := by
          ext k; rw [deleteCoordProj_ofLp, PiLp.zero_apply, basisVec_ofLp, ite_eq_right_iff]
          intro hk_eq; have hval := congrArg Fin.val hk_eq; simp only [Fin.val_cast] at hval
          exact False.elim ((Fin.succAbove_ne _ k) (Fin.ext hval))
        rw [hv_eq, deleteCoordProj_sub, deleteCoordProj_smul, hb0, smul_zero, sub_zero]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [hsq, hv0, hdel]; ring)).le.trans hr
  refine le_of_forall_gt fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · let j₀ : Fin m := ⟨0, hm⟩
    let δ₀ : ℝ := ‖deleteCoordProj ⟨0, hd⟩ (xInit j₀)‖ + (d : ℝ) + 1
    have hcov : unitCube d ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) δ₀ := by
      intro y hy; refine Set.mem_iUnion.mpr ⟨j₀, hmem_tube j₀ hy ?_⟩
      have hy_norm : ‖deleteCoordProj ⟨0, hd⟩ y‖ ≤ (d : ℝ) := by
        calc ‖deleteCoordProj ⟨0, hd⟩ y‖ ≤ ‖y‖ := norm_deleteCoordProj_le _ _
          _ ≤ Real.sqrt d := by
              rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
              calc ∑ i : Fin d, ‖y.ofLp i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum
                    fun i _ ↦ by
                      have hi := mem_unitCube_iff.mp hy i
                      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]; nlinarith [hi.1, hi.2]
                _ = d := by simp
          _ ≤ d := Real.sqrt_le_iff.mpr
              ⟨by positivity, le_self_pow₀ (by exact_mod_cast hd) two_ne_zero⟩
      rw [deleteCoordProj_sub]
      linarith [norm_sub_le (deleteCoordProj ⟨0, hd⟩ y) (deleteCoordProj ⟨0, hd⟩ (xInit j₀))]
    exact (tubeDist_le_ofReal_of_subset (by positivity) hcov).trans_lt ENNReal.ofReal_lt_top
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (bot_le.trans_lt hc).ne' hc_top
    let H := oneSidedHausdorffDist (unitCube (d - 1))
      (Set.range fun j : Fin m ↦ deleteCoordProj ⟨0, hd⟩ (xInit j))
    have hH_top : H ≠ ⊤ := (hc.trans_le le_top).ne_top
    have hH_lt_c : H.toReal < c.toReal := (ENNReal.toReal_lt_toReal hH_top hc_top).mpr hc
    let r := (H.toReal + c.toReal) / 2
    have hr_pos : 0 < r := by have := ENNReal.toReal_nonneg (a := H); dsimp [r]; linarith
    have hr_gt : H < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hH_top, ENNReal.ofReal_lt_ofReal_iff hr_pos]; dsimp [r]; linarith
    have hr_lt_c : ENNReal.ofReal r < c := by
      rw [← ENNReal.ofReal_toReal hc_top, ENNReal.ofReal_lt_ofReal_iff hc_pos]; dsimp [r]; linarith
    have hcov : unitCube d ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f (xInit j)) (T j) r := by
      intro y hy
      have hy_del : deleteCoordProj ⟨0, hd⟩ y ∈ unitCube (d - 1) := mem_unitCube_iff.mpr fun i ↦ by
        rw [deleteCoordProj_ofLp]; exact mem_unitCube_iff.mp hy _
      have hlt : (⨅ x ∈ Set.range (fun j : Fin m ↦ deleteCoordProj ⟨0, hd⟩ (xInit j)),
          edist (deleteCoordProj ⟨0, hd⟩ y) x) < ENNReal.ofReal r :=
        (le_iSup₂ (f := fun a (_ : a ∈ unitCube (d - 1)) ↦
          ⨅ x ∈ Set.range (fun j : Fin m ↦ deleteCoordProj ⟨0, hd⟩ (xInit j)), edist a x)
          (deleteCoordProj ⟨0, hd⟩ y) hy_del).trans_lt hr_gt
      rw [iInf_lt_iff] at hlt; rcases hlt with ⟨_, hlt2⟩
      rw [iInf_lt_iff] at hlt2; rcases hlt2 with ⟨⟨j, rfl⟩, hedist⟩
      rw [edist_dist, dist_eq_norm, ← deleteCoordProj_sub] at hedist
      exact Set.mem_iUnion.mpr ⟨j, hmem_tube j hy
        ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hedist).le⟩
    exact (tubeDist_le_ofReal_of_subset hr_pos hcov).trans_lt hr_lt_c

/-! ### Continuous integral Grönwall inequality -/

/-- **Lemma A.10**: continuous integral Grönwall inequality on
`[a, b]`. If `v` is continuous on `[a, b]`, `0 < B`, and `v t ≤ A + B * ∫ s in a..t, v s` for all
`t ∈ [a, b]`, then `v t ≤ A * Real.exp (B * (t - a))` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_Icc {v : ℝ → ℝ} {a b A B : ℝ}
    (hv : ContinuousOn v (Set.Icc a b)) (hB : 0 < B)
    (hbound : ∀ t ∈ Set.Icc a b, v t ≤ A + B * ∫ s in a..t, v s) :
    ∀ t ∈ Set.Icc a b, v t ≤ A * Real.exp (B * (t - a)) :=
  TauCeti.le_mul_exp_of_le_add_mul_integral hv hB.le hbound

end

end Papers.arxiv_2407_14993

end
