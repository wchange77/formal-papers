module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Plant Model, Steady-State Equilibria, Lyapunov Stability, and Perception Maps

This module formalizes Section 2 (`\label{S:problem-formulation}`) and Subsection 2.1
(`\label{SS:perceptionMaps}`) of Cothren, Bianchin, Dean, and Dall'Anese,
*Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.IsPlantVectorFieldLipschitzOn`,
  `Papers.arxiv_2211_10020.IsPlantSolution`: continuous-time plant dynamics
  `\dot x = f(x, u, w)` (Eq. (1), `\eqref{eq:general-plant}`).
- `Papers.arxiv_2211_10020.IsSteadyStateEquilibriumMap`: Assumption 1
  (`\label{as:steady-state-map}`), existence, uniqueness, additive decomposition
  `h(u, w) = h_u(u) + h_w(w)`, and Lipschitz continuity of the steady-state equilibrium map.
- `Papers.arxiv_2211_10020.IsCompactDisturbanceSignal`: Assumption 2
  (`\label{as:restrict-control-inputs}`), continuous disturbance taking values in a compact set
  `\mathcal{W}_c \subseteq \mathcal{W}`.
- `Papers.arxiv_2211_10020.equilibriumSet`,
  `Papers.arxiv_2211_10020.isCompact_equilibriumSet`,
  `Papers.arxiv_2211_10020.norm_fderiv_steadyState_le`,
  `Papers.arxiv_2211_10020.thickenedEquilibriumSet`,
  `Papers.arxiv_2211_10020.closedThickenedEquilibriumSet`: the steady-state equilibrium set
  `\mathcal{X}_{eq} := \{h(\bar u, \bar w) : \bar u \in \mathcal{U}_c, \bar w \in \mathcal{W}_c\}`,
  its compactness, the Jacobian norm bound `\|\nabla_u h(u, \bar w)\| \le \ell_{h_u}`, and the
  thickened neighborhoods `\mathcal{X}_r` and `\mathcal{X}_{\mathrm{tr}}`.
- `Papers.arxiv_2211_10020.IsPlantLyapunovFunction`,
  `Papers.arxiv_2211_10020.lyapunov_diff_ineq_interval_bound`,
  `Papers.arxiv_2211_10020.lyapunov_exp_decay_bound`,
  `Papers.arxiv_2211_10020.constant_input_iss_bound`: Assumption 3
  (`\label{as:class-K-straight-assumption}`) and its exponential input-to-state stability
  consequence for constant control inputs (repairing the omitted `\sqrt{\sigma_w}` documented in
  `README.md#formalization-notes`, Section 7).
- `Papers.arxiv_2211_10020.IsPerceptionObservationPair`,
  `Papers.arxiv_2211_10020.perceptionNoise`: Assumption 4 (`\label{as:observable-Map}`),
  compactness-preserving generative observation map `q` and perception map `p` with uniform
  state-reconstruction error bound `\bar\varepsilon`.

## Source correspondence

- `main-corrected-2.tex`, lines 244–333:
  `\label{S:problem-formulation}`, Eq. (1) (`\label{eq:general-plant}`),
  `\label{as:steady-state-map}`, `\label{as:restrict-control-inputs}`,
  `\label{as:class-K-straight-assumption}`, `\label{SS:perceptionMaps}`,
  `\label{as:observable-Map}`.
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal

namespace Papers.arxiv_2211_10020

/-! ### Section 2.1: Model of the Plant (`\label{SS:model-of-the-plant}`) -/

section PlantModel

variable {E_x E_u E_w : Type*}
  [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]

/-- Separate Lipschitz continuity of the plant vector field `f : E_x → E_u → E_w → E_x` on
`X × U × W` with Lipschitz constants `L_x`, `L_u`, and `L_w` (`main-corrected-2.tex`,
lines 255–259). -/
def IsPlantVectorFieldLipschitzOn (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w) (L_x L_u L_w : ℝ) : Prop :=
  0 ≤ L_x ∧ 0 ≤ L_u ∧ 0 ≤ L_w ∧
    ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ‖f x₁ u₁ w₁ - f x₂ u₂ w₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_u * ‖u₁ - u₂‖ + L_w * ‖w₁ - w₂‖

omit [NormedSpace ℝ E_x] [NormedSpace ℝ E_u] [NormedSpace ℝ E_w] in
theorem isPlantVectorFieldLipschitzOn_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w) (L_x L_u L_w : ℝ) :
    IsPlantVectorFieldLipschitzOn f X U W L_x L_u L_w =
      (0 ≤ L_x ∧ 0 ≤ L_u ∧ 0 ≤ L_w ∧
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
          ‖f x₁ u₁ w₁ - f x₂ u₂ w₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_u * ‖u₁ - u₂‖ + L_w * ‖w₁ - w₂‖) := by
  rfl

omit [NormedSpace ℝ E_x] [NormedSpace ℝ E_u] [NormedSpace ℝ E_w] in
@[simp] theorem isPlantVectorFieldLipschitzOn_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w} {L_x L_u L_w : ℝ} :
    IsPlantVectorFieldLipschitzOn f X U W L_x L_u L_w ↔
      0 ≤ L_x ∧ 0 ≤ L_u ∧ 0 ≤ L_w ∧
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
          ‖f x₁ u₁ w₁ - f x₂ u₂ w₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_u * ‖u₁ - u₂‖ + L_w * ‖w₁ - w₂‖ :=
  Iff.rfl

/-- Solution trajectory of the continuous-time plant `\dot x(t) = f(x(t), u(t), w(t))` with
initial state `x(0) = x₀` on `[0, \infty)` (`\eqref{eq:general-plant}`, line 224). -/
def IsPlantSolution (f : E_x → E_u → E_w → E_x) (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (u : ℝ → E_u) (w : ℝ → E_w) (x₀ : E_x) (x : ℝ → E_x) : Prop :=
  x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ X ∧ u t ∈ U_c ∧ w t ∈ W ∧ HasDerivAt x (f (x t) (u t) (w t)) t

omit [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
theorem isPlantSolution_def (f : E_x → E_u → E_w → E_x) (X : Set E_x) (U_c : Set E_u)
    (W : Set E_w) (u : ℝ → E_u) (w : ℝ → E_w) (x₀ : E_x) (x : ℝ → E_x) :
    IsPlantSolution f X U_c W u w x₀ x =
      (x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ X ∧ u t ∈ U_c ∧ w t ∈ W ∧
        HasDerivAt x (f (x t) (u t) (w t)) t) := by
  rfl

omit [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
@[simp] theorem isPlantSolution_iff {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U_c : Set E_u}
    {W : Set E_w} {u : ℝ → E_u} {w : ℝ → E_w} {x₀ : E_x} {x : ℝ → E_x} :
    IsPlantSolution f X U_c W u w x₀ x ↔
      x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ X ∧ u t ∈ U_c ∧ w t ∈ W ∧
        HasDerivAt x (f (x t) (u t) (w t)) t :=
  Iff.rfl

/-- **Assumption 1** (`\label{as:steady-state-map}`, lines 235–238): existence and uniqueness of a
continuously differentiable steady-state equilibrium map `h : E_u → E_w → E_x` on `U × W` such that
`f(h(\bar u, \bar w), \bar u, \bar w) = 0`, together with the additive decomposition
`h(u, w) = h_u(u) + h_w(w)` where `h_u` and `h_w` are Lipschitz continuous on `U` and `W` with
constants `\ell_{h_u}` and `\ell_{h_w}`. -/
def IsSteadyStateEquilibriumMap (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w)
    (h : E_u → E_w → E_x) (h_u : E_u → E_x) (h_w : E_w → E_x) (ℓ_hu ℓ_hw : ℝ≥0) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry h) (U ×ˢ W) ∧
    (∀ u ∈ U, ∀ w ∈ W, h u w ∈ X ∧ f (h u w) u w = 0) ∧
    (∀ u ∈ U, ∀ w ∈ W, ∀ x ∈ X, f x u w = 0 → x = h u w) ∧
    (∀ u ∈ U, ∀ w ∈ W, h u w = h_u u + h_w w) ∧
    LipschitzOnWith ℓ_hu h_u U ∧
    LipschitzOnWith ℓ_hw h_w W

theorem isSteadyStateEquilibriumMap_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w)
    (h : E_u → E_w → E_x) (h_u : E_u → E_x) (h_w : E_w → E_x) (ℓ_hu ℓ_hw : ℝ≥0) :
    IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw =
      (ContDiffOn ℝ 1 (Function.uncurry h) (U ×ˢ W) ∧
        (∀ u ∈ U, ∀ w ∈ W, h u w ∈ X ∧ f (h u w) u w = 0) ∧
        (∀ u ∈ U, ∀ w ∈ W, ∀ x ∈ X, f x u w = 0 → x = h u w) ∧
        (∀ u ∈ U, ∀ w ∈ W, h u w = h_u u + h_w w) ∧
        LipschitzOnWith ℓ_hu h_u U ∧
        LipschitzOnWith ℓ_hw h_w W) := by
  rfl

@[simp] theorem isSteadyStateEquilibriumMap_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0} :
    IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw ↔
      ContDiffOn ℝ 1 (Function.uncurry h) (U ×ˢ W) ∧
        (∀ u ∈ U, ∀ w ∈ W, h u w ∈ X ∧ f (h u w) u w = 0) ∧
        (∀ u ∈ U, ∀ w ∈ W, ∀ x ∈ X, f x u w = 0 → x = h u w) ∧
        (∀ u ∈ U, ∀ w ∈ W, h u w = h_u u + h_w w) ∧
        LipschitzOnWith ℓ_hu h_u U ∧
        LipschitzOnWith ℓ_hw h_w W :=
  Iff.rfl

/-- Under Assumption 1, `h(\cdot, w)` is `\ell_{h_u}`-Lipschitz on `U` for every `w \in W`. -/
theorem IsSteadyStateEquilibriumMap.norm_sub_left_le
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    {u₁ u₂ : E_u} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) {w : E_w} (hw : w ∈ W) :
    ‖h u₁ w - h u₂ w‖ ≤ (ℓ_hu : ℝ) * ‖u₁ - u₂‖ := by
  rcases hh with ⟨_, _, _, hdecomp, hlip_u, _⟩
  rw [hdecomp u₁ hu₁ w hw, hdecomp u₂ hu₂ w hw, add_sub_add_right_eq_sub]
  simpa [dist_eq_norm] using hlip_u.dist_le_mul u₁ hu₁ u₂ hu₂

/-- Under Assumption 1, `h(u, \cdot)` is `\ell_{h_w}`-Lipschitz on `W` for every `u \in U`. -/
theorem IsSteadyStateEquilibriumMap.norm_sub_right_le
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    {u : E_u} (hu : u ∈ U) {w₁ w₂ : E_w} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ‖h u w₁ - h u w₂‖ ≤ (ℓ_hw : ℝ) * ‖w₁ - w₂‖ := by
  rcases hh with ⟨_, _, _, hdecomp, _, hlip_w⟩
  rw [hdecomp u hu w₁ hw₁, hdecomp u hu w₂ hw₂, add_sub_add_left_eq_sub]
  simpa [dist_eq_norm] using hlip_w.dist_le_mul w₁ hw₁ w₂ hw₂

/-- **Assumption 2** (`\label{as:restrict-control-inputs}`, lines 242–247): for all
`t \in \mathbb{R}_{\ge 0}`, `w(t) \in \mathcal{W}_c`, where `\mathcal{W}_c \subseteq \mathcal{W}` is
compact, and `t \mapsto w(t)` is continuous on `\mathbb{R}_{\ge 0}`. -/
def IsCompactDisturbanceSignal (W W_c : Set E_w) (w : ℝ → E_w) : Prop :=
  W_c ⊆ W ∧ IsCompact W_c ∧ ContinuousOn w (Ici 0) ∧ ∀ t ≥ 0, w t ∈ W_c

omit [NormedSpace ℝ E_w] in
theorem isCompactDisturbanceSignal_def (W W_c : Set E_w) (w : ℝ → E_w) :
    IsCompactDisturbanceSignal W W_c w =
      (W_c ⊆ W ∧ IsCompact W_c ∧ ContinuousOn w (Ici 0) ∧ ∀ t ≥ 0, w t ∈ W_c) := by
  rfl

omit [NormedSpace ℝ E_w] in
@[simp] theorem isCompactDisturbanceSignal_iff {W W_c : Set E_w} {w : ℝ → E_w} :
    IsCompactDisturbanceSignal W W_c w ↔
      W_c ⊆ W ∧ IsCompact W_c ∧ ContinuousOn w (Ici 0) ∧ ∀ t ≥ 0, w t ∈ W_c :=
  Iff.rfl

/-- The steady-state equilibrium set
`\mathcal{X}_{eq} := \{h(\bar u, \bar w) : \bar u \in \mathcal{U}_c, \bar w \in \mathcal{W}_c\}`
(`main-corrected-2.tex`, lines 276–280). -/
def equilibriumSet (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w) : Set E_x :=
  Function.uncurry h '' (U_c ×ˢ W_c)

omit [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
theorem equilibriumSet_def (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w) :
    equilibriumSet h U_c W_c = Function.uncurry h '' (U_c ×ˢ W_c) := by
  rfl

omit [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
@[simp] theorem mem_equilibriumSet_iff {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    {x : E_x} :
    x ∈ equilibriumSet h U_c W_c ↔ ∃ u ∈ U_c, ∃ w ∈ W_c, h u w = x := by
  simp [equilibriumSet]

omit [NormedSpace ℝ E_x] [NormedSpace ℝ E_u] [NormedSpace ℝ E_w] in
/-- Compactness of the steady-state equilibrium set `\mathcal{X}_{eq}` when `\mathcal{U}_c` and
`\mathcal{W}_c` are compact and `h` is continuous on `\mathcal{U}_c \times \mathcal{W}_c`
(`main-corrected-2.tex`, lines 276–280, citing Rudin Theorem 4.14). -/
theorem isCompact_equilibriumSet {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    (hU : IsCompact U_c) (hW : IsCompact W_c)
    (hh : ContinuousOn (Function.uncurry h) (U_c ×ˢ W_c)) :
    IsCompact (equilibriumSet h U_c W_c) :=
  (hU.prod hW).image_of_continuousOn hh

/-- Bound `\|\nabla_u h(u, \bar w)\| \le \ell_{h_u}` on the partial Fréchet derivative of the
steady-state map with respect to `u` on an open control domain `U` (`main-corrected-2.tex`,
lines 276–280). -/
theorem norm_fderiv_steadyState_le {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    (hU_open : IsOpen U)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    {u : E_u} (hu : u ∈ U) {w : E_w} (hw : w ∈ W) :
    ‖fderiv ℝ (fun u' ↦ h u' w) u‖ ≤ (ℓ_hu : ℝ) := by
  by_cases hd : DifferentiableAt ℝ (fun u' ↦ h u' w) u
  · set L := fderiv ℝ (fun u' ↦ h u' w) u
    have hL : HasFDerivAt (fun u' ↦ h u' w) L u := hd.hasFDerivAt
    refine ContinuousLinearMap.opNorm_le_bound L (NNReal.coe_nonneg ℓ_hu) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_ev1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u + t • v ∈ U := by
      have hcont : Continuous (fun t : ℝ ↦ u + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : u + (0 : ℝ) • v ∈ U := by simpa using hu
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (hU_open.mem_nhds hmem))
    have h_ev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ‖h (u + t • v) w - h u w - L (t • v)‖ ≤ (ε / ‖v‖) * ‖t • v‖ := by
      have h_iso := hL.isLittleO.bound (div_pos hε hv_pos)
      have htend : Tendsto (fun t : ℝ ↦ u + t • v) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
        have hcont : Continuous (fun t : ℝ ↦ u + t • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : Tendsto (fun t : ℝ ↦ u + t • v) (𝓝 (0 : ℝ)) (𝓝 (u + (0 : ℝ) • v)) :=
          hcont.continuousAt.tendsto
        simpa using h0.mono_left nhdsWithin_le_nhds
      filter_upwards [htend.eventually h_iso] with t ht
      simpa only [add_sub_cancel_left] using ht
    have h_ev3 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    rcases (h_ev1.and (h_ev2.and h_ev3)).exists with ⟨t, htU, hdiff, ht_pos⟩
    have hlip_t : ‖h (u + t • v) w - h u w‖ ≤ (ℓ_hu : ℝ) * ‖(u + t • v) - u‖ :=
      hh.norm_sub_left_le htU hu hw
    rw [add_sub_cancel_left] at hlip_t
    have h_tri : ‖L (t • v)‖ ≤
        ‖h (u + t • v) w - h u w‖ + ‖h (u + t • v) w - h u w - L (t • v)‖ := by
      have heq : L (t • v) =
          (h (u + t • v) w - h u w) - (h (u + t • v) w - h u w - L (t • v)) := by abel
      calc ‖L (t • v)‖
          = ‖(h (u + t • v) w - h u w) - (h (u + t • v) w - h u w - L (t • v))‖ :=
            congrArg norm heq
        _ ≤ ‖h (u + t • v) w - h u w‖ + ‖h (u + t • v) w - h u w - L (t • v)‖ := norm_sub_le _ _
    have h_bound_t : ‖L (t • v)‖ ≤ ((ℓ_hu : ℝ) * ‖v‖ + ε) * t := by
      have h_norm_tv : ‖t • v‖ = t * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      rw [h_norm_tv] at hlip_t hdiff
      have h_cancel : (ε / ‖v‖) * (t * ‖v‖) = ε * t := by
        field_simp [ne_of_gt hv_pos]
      rw [h_cancel] at hdiff
      linarith
    have h_lhs : ‖L (t • v)‖ = t * ‖L v‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    rw [h_lhs] at h_bound_t
    nlinarith
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg ℓ_hu

/-- Open neighborhood `\mathcal{X}_r := \mathcal{X}_{eq} + \mathcal{B}_n(r)` of the equilibrium set
(`main-corrected-2.tex`, line 282). -/
def thickenedEquilibriumSet (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w) (r : ℝ) :
    Set E_x :=
  equilibriumSet h U_c W_c + Metric.ball (0 : E_x) r

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
theorem thickenedEquilibriumSet_def (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r : ℝ) :
    thickenedEquilibriumSet h U_c W_c r = equilibriumSet h U_c W_c + Metric.ball (0 : E_x) r := by
  rfl

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
@[simp] theorem mem_thickenedEquilibriumSet_iff {h : E_u → E_w → E_x} {U_c : Set E_u}
    {W_c : Set E_w} {r : ℝ} {x : E_x} :
    x ∈ thickenedEquilibriumSet h U_c W_c r ↔
      ∃ x_eq ∈ equilibriumSet h U_c W_c, ∃ y : E_x, ‖y‖ < r ∧ x_eq + y = x := by
  rw [thickenedEquilibriumSet, Set.mem_add]
  simp only [Metric.mem_ball, dist_zero_right]

/-- Closed neighborhood
`\mathcal{X}_{\mathrm{tr}} := \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]`
of the equilibrium set (`main-corrected-2.tex`, line 448). -/
def closedThickenedEquilibriumSet (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r : ℝ) : Set E_x :=
  equilibriumSet h U_c W_c + Metric.closedBall (0 : E_x) r

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
theorem closedThickenedEquilibriumSet_def (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r : ℝ) :
    closedThickenedEquilibriumSet h U_c W_c r =
      equilibriumSet h U_c W_c + Metric.closedBall (0 : E_x) r := by
  rfl

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
@[simp] theorem mem_closedThickenedEquilibriumSet_iff {h : E_u → E_w → E_x} {U_c : Set E_u}
    {W_c : Set E_w} {r : ℝ} {x : E_x} :
    x ∈ closedThickenedEquilibriumSet h U_c W_c r ↔
      ∃ x_eq ∈ equilibriumSet h U_c W_c, ∃ y : E_x, ‖y‖ ≤ r ∧ x_eq + y = x := by
  rw [closedThickenedEquilibriumSet, Set.mem_add]
  simp only [Metric.mem_closedBall, dist_zero_right]

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- Monotonicity of thickened equilibrium sets with respect to the radius:
`r₁ ≤ r₂` implies
`\mathcal{X}_{eq} + \mathcal{B}_n(r₁) \subseteq \mathcal{X}_{eq} + \mathcal{B}_n[r₂]`. -/
theorem thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    thickenedEquilibriumSet h U_c W_c r₁ ⊆ closedThickenedEquilibriumSet h U_c W_c r₂ := by
  intro x hx
  rcases mem_thickenedEquilibriumSet_iff.mp hx with ⟨x_eq, hx_eq, y, hy, rfl⟩
  exact mem_closedThickenedEquilibriumSet_iff.mpr ⟨x_eq, hx_eq, y, le_trans (le_of_lt hy) hr, rfl⟩

omit [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- Monotonicity of closed thickened equilibrium sets with respect to open thickened sets:
`r₁ < r₂` implies
`\mathcal{X}_{eq} + \mathcal{B}_n[r₁] \subseteq \mathcal{X}_{eq} + \mathcal{B}_n(r₂)`. -/
theorem closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    closedThickenedEquilibriumSet h U_c W_c r₁ ⊆ thickenedEquilibriumSet h U_c W_c r₂ := by
  intro x hx
  rcases mem_closedThickenedEquilibriumSet_iff.mp hx with ⟨x_eq, hx_eq, y, hy, rfl⟩
  exact mem_thickenedEquilibriumSet_iff.mpr ⟨x_eq, hx_eq, y, lt_of_le_of_lt hy hr, rfl⟩

/-- **Assumption 3** (`\label{as:class-K-straight-assumption}`, lines 260–269): existence of a
continuously differentiable Lyapunov function `V : E_x → E_u → E_w → ℝ` with constants
`d₁, d₂, d₃ > 0` and a class-`\mathcal{K}` function `\sigma_w` such that:
1. For all `x \in X`, `u \in U`, and `w \in W`,
   `d₁ \|x - h(u, w)\|^2 \le V(x - h(u, w), u, w) \le d₂ \|x - h(u, w)\|^2`;
2. Along any constant-input plant trajectory `(x(t), u, w(t))` on `[t₀, t₁]` with `u \in U` and
   differentiable disturbance `w` (`\dot w = w'`), the time derivative of
   `t \mapsto V(x(t) - h(u, w(t)), u, w(t))` satisfies
   `\dot V(x(t), u, w(t)) \le -d₃ V(x(t), u, w(t)) + \sigma_w(\|\dot w(t)\|)`. -/
def IsPlantLyapunovFunction (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w)
    (h : E_u → E_w → E_x) (V : E_x → E_u → E_w → ℝ) (d₁ d₂ d₃ : ℝ) (σ_w : ℝ → ℝ) : Prop :=
  0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ODE.IsClassK σ_w ∧
    ContDiffOn ℝ 1 (fun p : E_x × E_u × E_w ↦ V (p.1 - h p.2.1 p.2.2) p.2.1 p.2.2)
      (X ×ˢ (U ×ˢ W)) ∧
    (∀ x ∈ X, ∀ u ∈ U, ∀ w ∈ W,
      d₁ * ‖x - h u w‖ ^ 2 ≤ V (x - h u w) u w ∧
        V (x - h u w) u w ≤ d₂ * ‖x - h u w‖ ^ 2) ∧
    ∀ {t₀ t₁ : ℝ} {u : E_u} {x : ℝ → E_x} {w w' : ℝ → E_w},
      t₀ ≤ t₁ → u ∈ U →
      ContinuousOn x (Icc t₀ t₁) → ContinuousOn w (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁, x t ∈ X ∧ w t ∈ W) →
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt x (f (x t) u (w t)) t ∧ HasDerivAt w (w' t) t) →
      ContinuousOn (fun t ↦ V (x t - h u (w t)) u (w t)) (Icc t₀ t₁) ∧
      ∃ v' : ℝ → ℝ, ∀ t ∈ Ioo t₀ t₁,
        HasDerivAt (fun s ↦ V (x s - h u (w s)) u (w s)) (v' t) t ∧
          v' t ≤ -d₃ * V (x t - h u (w t)) u (w t) + σ_w ‖w' t‖

theorem isPlantLyapunovFunction_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U : Set E_u) (W : Set E_w)
    (h : E_u → E_w → E_x) (V : E_x → E_u → E_w → ℝ) (d₁ d₂ d₃ : ℝ) (σ_w : ℝ → ℝ) :
    IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w =
      (0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ODE.IsClassK σ_w ∧
        ContDiffOn ℝ 1 (fun p : E_x × E_u × E_w ↦ V (p.1 - h p.2.1 p.2.2) p.2.1 p.2.2)
          (X ×ˢ (U ×ˢ W)) ∧
        (∀ x ∈ X, ∀ u ∈ U, ∀ w ∈ W,
          d₁ * ‖x - h u w‖ ^ 2 ≤ V (x - h u w) u w ∧
            V (x - h u w) u w ≤ d₂ * ‖x - h u w‖ ^ 2) ∧
        ∀ {t₀ t₁ : ℝ} {u : E_u} {x : ℝ → E_x} {w w' : ℝ → E_w},
          t₀ ≤ t₁ → u ∈ U →
          ContinuousOn x (Icc t₀ t₁) → ContinuousOn w (Icc t₀ t₁) →
          (∀ t ∈ Icc t₀ t₁, x t ∈ X ∧ w t ∈ W) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt x (f (x t) u (w t)) t ∧ HasDerivAt w (w' t) t) →
          ContinuousOn (fun t ↦ V (x t - h u (w t)) u (w t)) (Icc t₀ t₁) ∧
          ∃ v' : ℝ → ℝ, ∀ t ∈ Ioo t₀ t₁,
            HasDerivAt (fun s ↦ V (x s - h u (w s)) u (w s)) (v' t) t ∧
              v' t ≤ -d₃ * V (x t - h u (w t)) u (w t) + σ_w ‖w' t‖) := by
  rfl

@[simp] theorem isPlantLyapunovFunction_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ} :
    IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w ↔
      0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ODE.IsClassK σ_w ∧
        ContDiffOn ℝ 1 (fun p : E_x × E_u × E_w ↦ V (p.1 - h p.2.1 p.2.2) p.2.1 p.2.2)
          (X ×ˢ (U ×ˢ W)) ∧
        (∀ x ∈ X, ∀ u ∈ U, ∀ w ∈ W,
          d₁ * ‖x - h u w‖ ^ 2 ≤ V (x - h u w) u w ∧
            V (x - h u w) u w ≤ d₂ * ‖x - h u w‖ ^ 2) ∧
        ∀ {t₀ t₁ : ℝ} {u : E_u} {x : ℝ → E_x} {w w' : ℝ → E_w},
          t₀ ≤ t₁ → u ∈ U →
          ContinuousOn x (Icc t₀ t₁) → ContinuousOn w (Icc t₀ t₁) →
          (∀ t ∈ Icc t₀ t₁, x t ∈ X ∧ w t ∈ W) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt x (f (x t) u (w t)) t ∧ HasDerivAt w (w' t) t) →
          ContinuousOn (fun t ↦ V (x t - h u (w t)) u (w t)) (Icc t₀ t₁) ∧
          ∃ v' : ℝ → ℝ, ∀ t ∈ Ioo t₀ t₁,
            HasDerivAt (fun s ↦ V (x s - h u (w s)) u (w s)) (v' t) t ∧
              v' t ≤ -d₃ * V (x t - h u (w t)) u (w t) + σ_w ‖w' t‖ :=
  Iff.rfl

/-- Under Assumption 3 on a nonempty domain `X × U × W` containing a non-equilibrium state
`x \ne h(u, w)`, the quadratic sandwich constants satisfy `d₁ \le d₂`. -/
theorem IsPlantLyapunovFunction.le_of_exists_ne {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    {x : E_x} (hx : x ∈ X) {u : E_u} (hu : u ∈ U) {w : E_w} (hw : w ∈ W) (hne : x ≠ h u w) :
    d₁ ≤ d₂ := by
  have hbounds := hV.2.2.2.2.2.1 x hx u hu w hw
  have hpos : 0 < ‖x - h u w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact le_of_mul_le_mul_right (le_trans hbounds.1 hbounds.2) hpos

omit [NormedSpace ℝ E_w] in
/-- Differential inequality comparison lemma for Assumption 3(2)
(`\eqref{eq:lyap-Florian-As2-bound}`, lines 686–695): if `v : ℝ → ℝ` is continuous on `[t₀, t]`
and satisfies `\dot v(s) \le -d₃ v(s) + \sigma_w(\|\dot w(s)\|)` on `(t₀, t)` with
`\|\dot w(s)\| \le \bar w`, then `v(t) \le v(t₀) e^{-d₃(t - t₀)} + (t - t₀) \sigma_w(\bar w)`. -/
theorem lyapunov_diff_ineq_interval_bound {v v' : ℝ → ℝ} {w' : ℝ → E_w} {d₃ : ℝ} {σ_w : ℝ → ℝ}
    {t₀ t w_bar : ℝ} (hd₃ : 0 < d₃) (hσ : ODE.IsClassK σ_w) (ht : t₀ ≤ t)
    (hw_bar : 0 ≤ w_bar) (hv_cont : ContinuousOn v (Icc t₀ t))
    (hv_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt v (v' s) s)
    (hv_ineq : ∀ s ∈ Ioo t₀ t, v' s ≤ -d₃ * v s + σ_w ‖w' s‖)
    (hw_bound : ∀ s ∈ Ioo t₀ t, ‖w' s‖ ≤ w_bar) :
    v t ≤ v t₀ * Real.exp (-d₃ * (t - t₀)) + (t - t₀) * σ_w w_bar := by
  let C : ℝ := σ_w w_bar * Real.exp (d₃ * (t - t₀))
  let g : ℝ → ℝ := fun s ↦ v s * Real.exp (d₃ * (s - t₀)) - C * (s - t₀)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (hv_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hg_deriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt g ((v' s + d₃ * v s) * Real.exp (d₃ * (s - t₀)) - C) s := by
    intro s hs
    have h1 := hv_deriv s hs
    have h2 : HasDerivAt (fun r ↦ d₃ * (r - t₀)) d₃ s := by
      simpa using (hasDerivAt_id s).sub_const t₀ |>.const_mul d₃
    have h3 : HasDerivAt (fun r ↦ Real.exp (d₃ * (r - t₀)))
        (Real.exp (d₃ * (s - t₀)) * d₃) s := h2.exp
    have h4 : HasDerivAt (fun r ↦ C * (r - t₀)) C s := by
      simpa using (hasDerivAt_id s).sub_const t₀ |>.const_mul C
    convert (h1.mul h3).sub h4 using 1
    ring
  have hg_le : ∀ s ∈ Ioo t₀ t, (v' s + d₃ * v s) * Real.exp (d₃ * (s - t₀)) - C ≤ 0 := by
    intro s hs
    have h_step1 : v' s + d₃ * v s ≤ σ_w ‖w' s‖ := by linarith [hv_ineq s hs]
    have h_step2 : σ_w ‖w' s‖ ≤ σ_w w_bar :=
      hσ.monotoneOn (norm_nonneg _) hw_bar (hw_bound s hs)
    have h_exp_le : Real.exp (d₃ * (s - t₀)) ≤ Real.exp (d₃ * (t - t₀)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_lt hs.2) t₀) (le_of_lt hd₃)
    have h_σ_nonneg : 0 ≤ σ_w w_bar := hσ.nonneg hw_bar
    have h_prod : (v' s + d₃ * v s) * Real.exp (d₃ * (s - t₀)) ≤ C :=
      calc (v' s + d₃ * v s) * Real.exp (d₃ * (s - t₀))
          ≤ σ_w w_bar * Real.exp (d₃ * (s - t₀)) :=
            mul_le_mul_of_nonneg_right (le_trans h_step1 h_step2) (Real.exp_nonneg _)
        _ ≤ σ_w w_bar * Real.exp (d₃ * (t - t₀)) :=
            mul_le_mul_of_nonneg_left h_exp_le h_σ_nonneg
    linarith
  have hanti : AntitoneOn g (Icc t₀ t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hg_cont
    · rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg_deriv s hs).deriv]
      exact hg_le s hs
  have hgt_le := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hgt : v t * Real.exp (d₃ * (t - t₀)) ≤
      v t₀ + σ_w w_bar * Real.exp (d₃ * (t - t₀)) * (t - t₀) := by
    dsimp [g, C] at hgt_le
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hgt_le
    linarith
  have hexp_pos : 0 < Real.exp (-d₃ * (t - t₀)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt hexp_pos)
  have hexp_cancel : Real.exp (d₃ * (t - t₀)) * Real.exp (-d₃ * (t - t₀)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc v t = (v t * Real.exp (d₃ * (t - t₀))) * Real.exp (-d₃ * (t - t₀)) := by
        rw [mul_assoc, hexp_cancel, mul_one]
    _ ≤ (v t₀ + σ_w w_bar * Real.exp (d₃ * (t - t₀)) * (t - t₀)) *
          Real.exp (-d₃ * (t - t₀)) := hmul
    _ = v t₀ * Real.exp (-d₃ * (t - t₀)) + (t - t₀) * σ_w w_bar := by
        calc (v t₀ + σ_w w_bar * Real.exp (d₃ * (t - t₀)) * (t - t₀)) *
              Real.exp (-d₃ * (t - t₀))
            = v t₀ * Real.exp (-d₃ * (t - t₀)) +
                σ_w w_bar * (t - t₀) *
                  (Real.exp (d₃ * (t - t₀)) * Real.exp (-d₃ * (t - t₀))) := by ring
          _ = v t₀ * Real.exp (-d₃ * (t - t₀)) + (t - t₀) * σ_w w_bar := by
            rw [hexp_cancel]
            ring

omit [NormedSpace ℝ E_w] in
/-- Sharp exponential integrating-factor comparison lemma for Assumption 3(2)
(`main-corrected-2.tex`, lines 294–302): if `\dot v(s) \le -d₃ v(s) + \sigma_w(\|\dot w(s)\|)` on
`(t₀, t)` with `\|\dot w(s)\| \le \bar w`, then
`v(t) \le v(t₀) e^{-d₃(t - t₀)} + \frac{1}{d₃} \sigma_w(\bar w)`. -/
theorem lyapunov_exp_decay_bound {v v' : ℝ → ℝ} {w' : ℝ → E_w} {d₃ : ℝ} {σ_w : ℝ → ℝ}
    {t₀ t w_bar : ℝ} (hd₃ : 0 < d₃) (hσ : ODE.IsClassK σ_w) (ht : t₀ ≤ t)
    (hw_bar : 0 ≤ w_bar) (hv_cont : ContinuousOn v (Icc t₀ t))
    (hv_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt v (v' s) s)
    (hv_ineq : ∀ s ∈ Ioo t₀ t, v' s ≤ -d₃ * v s + σ_w ‖w' s‖)
    (hw_bound : ∀ s ∈ Ioo t₀ t, ‖w' s‖ ≤ w_bar) :
    v t ≤ v t₀ * Real.exp (-d₃ * (t - t₀)) + σ_w w_bar / d₃ := by
  let g : ℝ → ℝ := fun s ↦ (v s - σ_w w_bar / d₃) * Real.exp (d₃ * (s - t₀))
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (hv_cont.sub continuousOn_const).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hg_deriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt g ((v' s + d₃ * v s - σ_w w_bar) * Real.exp (d₃ * (s - t₀))) s := by
    intro s hs
    have h1 : HasDerivAt (fun r ↦ v r - σ_w w_bar / d₃) (v' s) s :=
      (hv_deriv s hs).sub_const _
    have h2 : HasDerivAt (fun r ↦ d₃ * (r - t₀)) d₃ s := by
      simpa using (hasDerivAt_id s).sub_const t₀ |>.const_mul d₃
    have h3 : HasDerivAt (fun r ↦ Real.exp (d₃ * (r - t₀)))
        (Real.exp (d₃ * (s - t₀)) * d₃) s := h2.exp
    convert h1.mul h3 using 1
    have hd₃_ne : d₃ ≠ 0 := ne_of_gt hd₃
    field_simp
    ring
  have hg_le : ∀ s ∈ Ioo t₀ t,
      (v' s + d₃ * v s - σ_w w_bar) * Real.exp (d₃ * (s - t₀)) ≤ 0 := by
    intro s hs
    have h1 : v' s + d₃ * v s ≤ σ_w ‖w' s‖ := by linarith [hv_ineq s hs]
    have h2 : σ_w ‖w' s‖ ≤ σ_w w_bar :=
      hσ.monotoneOn (norm_nonneg _) hw_bar (hw_bound s hs)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hanti : AntitoneOn g (Icc t₀ t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hg_cont
    · rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg_deriv s hs).deriv]
      exact hg_le s hs
  have hgt_le := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hgt : (v t - σ_w w_bar / d₃) * Real.exp (d₃ * (t - t₀)) ≤ v t₀ - σ_w w_bar / d₃ := by
    simpa [g] using hgt_le
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_nonneg (-d₃ * (t - t₀)))
  have hexp_cancel : Real.exp (d₃ * (t - t₀)) * Real.exp (-d₃ * (t - t₀)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have h_sub : v t - σ_w w_bar / d₃ ≤ (v t₀ - σ_w w_bar / d₃) * Real.exp (-d₃ * (t - t₀)) := by
    calc v t - σ_w w_bar / d₃
        = (v t - σ_w w_bar / d₃) * Real.exp (d₃ * (t - t₀)) *
            Real.exp (-d₃ * (t - t₀)) := by rw [mul_assoc, hexp_cancel, mul_one]
      _ ≤ (v t₀ - σ_w w_bar / d₃) * Real.exp (-d₃ * (t - t₀)) := hmul
  have h_drop : (v t₀ - σ_w w_bar / d₃) * Real.exp (-d₃ * (t - t₀)) ≤
      v t₀ * Real.exp (-d₃ * (t - t₀)) := by
    have h_σ_nonneg : 0 ≤ σ_w w_bar / d₃ := div_nonneg (hσ.nonneg hw_bar) (le_of_lt hd₃)
    nlinarith [Real.exp_pos (-d₃ * (t - t₀))]
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply Real.sqrt_le_sqrt
  have h_cross : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by linarith
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/-- Constant-input exponential input-to-state stability consequence of Assumption 3
(`main-corrected-2.tex`, lines 294–302): with `k := \sqrt{d₂ / d₁}`, `a := d₃ / 2`, and
`\gamma := 1 / \sqrt{d₁ d₃}`, any constant-control plant trajectory satisfying Assumption 3
satisfies
`\|\tilde x(t)\| \le k \|\tilde x(0)\| e^{-a t} + \gamma \sqrt{\sigma_w(\bar w)}`. -/
theorem constant_input_iss_bound {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    {x : ℝ → E_x} {u : E_u} {w w' : ℝ → E_w} {t w_bar : ℝ}
    (ht : 0 ≤ t) (hw_bar : 0 ≤ w_bar) (hu : u ∈ U)
    (hx_cont : ContinuousOn x (Icc 0 t)) (hw_cont : ContinuousOn w (Icc 0 t))
    (hmem : ∀ s ∈ Icc 0 t, x s ∈ X ∧ w s ∈ W)
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt x (f (x s) u (w s)) s ∧ HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) :
    ‖x t - h u (w t)‖ ≤
      Real.sqrt (d₂ / d₁) * ‖x 0 - h u (w 0)‖ * Real.exp (-(d₃ / 2) * t) +
        (1 / Real.sqrt (d₁ * d₃)) * Real.sqrt (σ_w w_bar) := by
  rcases hV with ⟨hd₁, hd₂, hd₃, hσ, _, hquad, hlyap⟩
  rcases hlyap ht hu hx_cont hw_cont hmem hderiv with ⟨hv_cont, v', hv_all⟩
  have hVt := lyapunov_exp_decay_bound hd₃ hσ ht hw_bar hv_cont
    (fun s hs ↦ (hv_all s hs).1) (fun s hs ↦ (hv_all s hs).2) hw_bound
  rw [sub_zero] at hVt
  have hmem0 := hmem 0 (left_mem_Icc.mpr ht)
  have hmemt := hmem t (right_mem_Icc.mpr ht)
  have hq0 := (hquad (x 0) hmem0.1 u hu (w 0) hmem0.2).2
  have hqt := (hquad (x t) hmemt.1 u hu (w t) hmemt.2).1
  have h_div : ‖x t - h u (w t)‖ ^ 2 ≤
      (d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) +
        σ_w w_bar / (d₁ * d₃) := by
    have h1 : d₁ * ‖x t - h u (w t)‖ ^ 2 ≤
        d₂ * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) + σ_w w_bar / d₃ := by
      have hV0_mul : V (x 0 - h u (w 0)) u (w 0) * Real.exp (-d₃ * t) ≤
          d₂ * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) :=
        mul_le_mul_of_nonneg_right hq0 (Real.exp_nonneg _)
      linarith
    have h2 := (div_le_div_iff_of_pos_right hd₁).mpr h1
    calc ‖x t - h u (w t)‖ ^ 2
        = (d₁ * ‖x t - h u (w t)‖ ^ 2) / d₁ := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hd₁)]
      _ ≤ (d₂ * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) + σ_w w_bar / d₃) / d₁ := h2
      _ = (d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) + σ_w w_bar / (d₁ * d₃) := by
          ring
  have h_lhs : ‖x t - h u (w t)‖ = Real.sqrt (‖x t - h u (w t)‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hA_nonneg : 0 ≤ (d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) :=
    mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hd₂) (le_of_lt hd₁)) (sq_nonneg _))
      (Real.exp_nonneg _)
  have hB_nonneg : 0 ≤ σ_w w_bar / (d₁ * d₃) :=
    div_nonneg (hσ.nonneg hw_bar) (mul_nonneg (le_of_lt hd₁) (le_of_lt hd₃))
  rw [h_lhs]
  calc Real.sqrt (‖x t - h u (w t)‖ ^ 2)
      ≤ Real.sqrt ((d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) +
          σ_w w_bar / (d₁ * d₃)) := Real.sqrt_le_sqrt h_div
    _ ≤ Real.sqrt ((d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t)) +
          Real.sqrt (σ_w w_bar / (d₁ * d₃)) := sqrt_add_le_sqrt_add_sqrt hA_nonneg hB_nonneg
    _ = Real.sqrt (d₂ / d₁) * ‖x 0 - h u (w 0)‖ * Real.exp (-(d₃ / 2) * t) +
          (1 / Real.sqrt (d₁ * d₃)) * Real.sqrt (σ_w w_bar) := by
        congr 1
        · have hexp_sq : Real.exp (-d₃ * t) = Real.exp (-(d₃ / 2) * t) ^ 2 := by
            rw [sq, ← Real.exp_add]
            ring_nf
          have h_prod : (d₂ / d₁) * ‖x 0 - h u (w 0)‖ ^ 2 * Real.exp (-d₃ * t) =
              (Real.sqrt (d₂ / d₁) * ‖x 0 - h u (w 0)‖ * Real.exp (-(d₃ / 2) * t)) ^ 2 := by
            rw [hexp_sq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hd₂) (le_of_lt hd₁))]
          rw [h_prod, Real.sqrt_sq]
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
        · rw [Real.sqrt_div (hσ.nonneg hw_bar)]
          ring

end PlantModel

/-! ### Section 2.2: Generative and Perception Maps (`\label{SS:perceptionMaps}`) -/

section PerceptionMaps

variable {E_x E_z : Type*}
  [NormedAddCommGroup E_x]
  [TopologicalSpace E_z]

/-- **Assumption 4** (`\label{as:observable-Map}`, lines 298–302): the generative map
`q : E_x → E_z` maps every compact subset `\mathcal{X}' \subseteq \mathcal{X}` to a compact image
`q(\mathcal{X}')`, and the perception map `p : E_z → E_x` satisfies
`p(q(x)) = x + \varepsilon(x)` with `\|\varepsilon(x)\| \le \bar\varepsilon` for all
`x \in \mathcal{X}` and a finite `\bar\varepsilon \ge 0`. -/
def IsPerceptionObservationPair (X : Set E_x) (q : E_x → E_z) (p : E_z → E_x)
    (ε_bar : ℝ) : Prop :=
  0 ≤ ε_bar ∧
    (∀ K ⊆ X, IsCompact K → IsCompact (q '' K)) ∧
    ∀ x ∈ X, ‖p (q x) - x‖ ≤ ε_bar

theorem isPerceptionObservationPair_def (X : Set E_x) (q : E_x → E_z) (p : E_z → E_x)
    (ε_bar : ℝ) :
    IsPerceptionObservationPair X q p ε_bar =
      (0 ≤ ε_bar ∧
        (∀ K ⊆ X, IsCompact K → IsCompact (q '' K)) ∧
        ∀ x ∈ X, ‖p (q x) - x‖ ≤ ε_bar) := by
  rfl

@[simp] theorem isPerceptionObservationPair_iff {X : Set E_x} {q : E_x → E_z} {p : E_z → E_x}
    {ε_bar : ℝ} :
    IsPerceptionObservationPair X q p ε_bar ↔
      0 ≤ ε_bar ∧
        (∀ K ⊆ X, IsCompact K → IsCompact (q '' K)) ∧
        ∀ x ∈ X, ‖p (q x) - x‖ ≤ ε_bar :=
  Iff.rfl

/-- Intrinsic perception error `\varepsilon(x) := p(q(x)) - x` (`main-corrected-2.tex`, line
325). -/
def perceptionNoise (q : E_x → E_z) (p : E_z → E_x) (x : E_x) : E_x :=
  p (q x) - x

omit [TopologicalSpace E_z] in
theorem perceptionNoise_def (q : E_x → E_z) (p : E_z → E_x) (x : E_x) :
    perceptionNoise q p x = p (q x) - x := by
  rfl

omit [TopologicalSpace E_z] in
theorem perception_comp_generative_eq (q : E_x → E_z) (p : E_z → E_x) (x : E_x) :
    p (q x) = x + perceptionNoise q p x := by
  simp [perceptionNoise]

theorem IsPerceptionObservationPair.norm_perceptionNoise_le {X : Set E_x} {q : E_x → E_z}
    {p : E_z → E_x} {ε_bar : ℝ} (hp : IsPerceptionObservationPair X q p ε_bar)
    {x : E_x} (hx : x ∈ X) :
    ‖perceptionNoise q p x‖ ≤ ε_bar :=
  hp.2.2 x hx

end PerceptionMaps

end Papers.arxiv_2211_10020
