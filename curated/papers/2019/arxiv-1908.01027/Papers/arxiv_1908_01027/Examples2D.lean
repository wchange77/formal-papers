module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1908_01027.BoundaryEuler2D
public import Papers.arxiv_1908_01027.WenoExtrapolation

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two-Dimensional Reactive Euler Benchmark Problems and Intended-Domain Solvability

Formalization of the two-dimensional reactive Euler numerical benchmark configurations, shifted
Cartesian mesh geometry, thermodynamic positivity properties, normal slip-wall coordinate-rotation
identities, and intended-domain boundary stage-derivative solvability from Subsection 6.2
(Examples 4–7) of Weifeng Zhao and Juntao Huang, *Boundary treatment of implicit-explicit
Runge-Kutta method for hyperbolic systems with source terms* (`arXiv:1908.01027v1`).

## Main declarations

- Standard Wang–Zhang–Shu–Ning reactive Euler parameters (`γ = 6 / 5`, `q = 50`, `T̃ = 50`,
  `K̃ = 25664 / 10`): `wangEulerGamma`, `wangEulerHeat`,
  `Papers.arxiv_1908_01027.wangEulerActTemp`, `Papers.arxiv_1908_01027.wangEulerRate`,
  `Papers.arxiv_1908_01027.wangEulerGamma_gt_one`, `Papers.arxiv_1908_01027.wangEulerGamma_ne_one`.
- Smooth traveling-wave periodicity, slip-wall conditions, shifted mesh offsets, and rotated PDE
  solutions (Example 4, Eq. (6.9), Fig. 2):
  `Papers.arxiv_1908_01027.reactiveEulerWave2D_periodic_x`,
  `Papers.arxiv_1908_01027.reactiveEulerWave2D_periodic_y`,
  `Papers.arxiv_1908_01027.reactiveEulerWave2D_periodic_time`,
  `Papers.arxiv_1908_01027.eulerVelX_reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.eulerVelY_reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.eulerMassFrac_reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.eulerPressure_reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.eulerTemperature_reactiveEulerWave2D_pos`,
  `Papers.arxiv_1908_01027.shiftedGridLine2D`, `Papers.arxiv_1908_01027.shiftedGridLine2D_zero`,
  `Papers.arxiv_1908_01027.one_sub_shiftedGridLine2D_of_mesh`,
  `shiftedGridLine2D_half`, `shiftedGridLine2D_mem_Ioo`,
  `Papers.arxiv_1908_01027.contDiff_reactiveEulerWave2D_time`,
  `Papers.arxiv_1908_01027.contDiff_reactiveEulerWave2D_space`,
  `Papers.arxiv_1908_01027.isReactiveEulerSolution2D_rotated_reactiveEulerWave2D`.
- Joint intended-domain non-vacuity for 2D boundary stage-derivative solvability:
  `Papers.arxiv_1908_01027.fderiv_eulerArrheniusSource_of_fourth_eq_zero`,
  `Papers.arxiv_1908_01027.fderiv_eulerArrheniusSource_of_massFrac_zero`,
  `Papers.arxiv_1908_01027.bijective_eulerSourcePencil_of_massFrac_zero`,
  `Papers.arxiv_1908_01027.existsUnique_boundaryStage2DDerivXY_reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.existsUnique_boundaryStage2DDerivXY_wangEuler`.
- Radial discontinuity initial data (Example 5, Eq. (6.10)):
  `eulerExample5Init`, `eulerDensity_eulerExample5Init`,
  `eulerVelX_eulerExample5Init`, `eulerVelY_eulerExample5Init`,
  `Papers.arxiv_1908_01027.ten_le_eulerPressure_eulerExample5Init`,
  `Papers.arxiv_1908_01027.eulerPressure_eulerExample5Init_pos`,
  `Papers.arxiv_1908_01027.eulerTemperature_eulerExample5Init_pos`,
  `Papers.arxiv_1908_01027.eulerExample5Init_wangEuler_energy_pos`.
- Detonation diffraction initial configuration and thermodynamic positivity (Example 6):
  `eulerExample6Init`, `eulerDensity_eulerExample6Init_pos`,
  `Papers.arxiv_1908_01027.eulerPressure_wangEuler_eulerExample6Init_of_lt`,
  `Papers.arxiv_1908_01027.eulerPressure_wangEuler_eulerExample6Init_of_ge`,
  `Papers.arxiv_1908_01027.thirty_le_eulerPressure_wangEuler_eulerExample6Init`,
  `Papers.arxiv_1908_01027.eulerPressure_wangEuler_eulerExample6Init_pos`,
  `Papers.arxiv_1908_01027.eulerTemperature_wangEuler_eulerExample6Init_pos`.
- Multiple-obstacle domain and normal slip-wall rotation equivalence (Example 7):
  `eulerExample7Domain`, `eulerExample7Domain_nonempty`,
  `Papers.arxiv_1908_01027.eulerExample5Init_wangEuler_pos_on_eulerExample7Domain`,
  `Papers.arxiv_1908_01027.normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero`,
  `Papers.arxiv_1908_01027.dotProduct_normal_eulerVel_eq_zero_iff_rotated_eulerVelX_eq_zero`,
  `Papers.arxiv_1908_01027.rotated_momentumX_eq_zero_iff_normalVel_eq_zero`.

## Source correspondence

- `BC_HRS.tex`, Subsection 6.2 (`arXiv:1908.01027v1`, lines 1026–1200):
  - Fixed reactive Euler parameters (lines 1028–1031): `wangEulerGamma`, `wangEulerHeat`,
    `wangEulerActTemp`, `wangEulerRate`.
  - Example 4 (Eq. (6.9), Fig. 2, lines 1033–1048):
    `reactiveEulerWave2D_periodic_x`, `reactiveEulerWave2D_periodic_y`,
    `eulerVelY_reactiveEulerWave2D`, `eulerPressure_reactiveEulerWave2D`,
    `eulerMassFrac_reactiveEulerWave2D`, `shiftedGridLine2D`,
    `one_sub_shiftedGridLine2D_of_mesh`, `isReactiveEulerSolution2D_rotated_reactiveEulerWave2D`,
    `bijective_eulerSourcePencil_of_massFrac_zero`,
    `existsUnique_boundaryStage2DDerivXY_reactiveEulerWave2D`.
  - Example 5 (Eq. (6.10), lines 1078–1092): `eulerExample5Init`,
    `ten_le_eulerPressure_eulerExample5Init`, `eulerTemperature_eulerExample5Init_pos`,
    `eulerExample5Init_wangEuler_energy_pos`.
  - Example 6 (lines 1130–1145): `eulerExample6Init`,
    `eulerPressure_wangEuler_eulerExample6Init_of_lt`,
    `eulerPressure_wangEuler_eulerExample6Init_of_ge`,
    `eulerPressure_wangEuler_eulerExample6Init_pos`,
    `eulerTemperature_wangEuler_eulerExample6Init_pos`.
  - Example 7 (lines 1171–1175): `eulerExample7Domain`, `eulerExample7Domain_nonempty`,
    `eulerExample5Init_wangEuler_pos_on_eulerExample7Domain`,
    `normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero`.
-/

public section

namespace Papers.arxiv_1908_01027

open scoped Matrix Topology

/-! ### 1. Standard Wang–Zhang–Shu–Ning Reactive Euler Parameters -/

section WangEulerParameters

/-- Standard specific heat ratio `γ = 6 / 5` (`1.2`) for two-dimensional gaseous detonation
benchmarks. -/
noncomputable def wangEulerGamma : ℝ := 6 / 5

lemma wangEulerGamma_def : wangEulerGamma = 6 / 5 := by rfl

/-- Standard specific heat release `q = 50` for two-dimensional gaseous detonation benchmarks. -/
noncomputable def wangEulerHeat : ℝ := 50

lemma wangEulerHeat_def : wangEulerHeat = 50 := by rfl

/-- Standard Arrhenius activation temperature `T̃ = 50` for two-dimensional gaseous detonation
benchmarks. -/
noncomputable def wangEulerActTemp : ℝ := 50

lemma wangEulerActTemp_def : wangEulerActTemp = 50 := by rfl

/-- Standard Arrhenius pre-exponential reaction rate `K̃ = 25664 / 10` (`2566.4`) for
two-dimensional gaseous detonation benchmarks. -/
noncomputable def wangEulerRate : ℝ := 25664 / 10

lemma wangEulerRate_def : wangEulerRate = 25664 / 10 := by rfl

/-- The standard specific heat ratio `wangEulerGamma = 6 / 5` exceeds `1`. -/
theorem wangEulerGamma_gt_one : 1 < wangEulerGamma := by
  rw [wangEulerGamma_def]; norm_num

/-- The standard specific heat ratio `wangEulerGamma = 6 / 5` is distinct from `1`. -/
theorem wangEulerGamma_ne_one : wangEulerGamma ≠ 1 := wangEulerGamma_gt_one.ne'

/-- Strict positivity of the standard specific heat release `wangEulerHeat = 50`. -/
theorem wangEulerHeat_pos : 0 < wangEulerHeat := by
  rw [wangEulerHeat_def]; norm_num

/-- Strict positivity of the standard activation temperature `wangEulerActTemp = 50`. -/
theorem wangEulerActTemp_pos : 0 < wangEulerActTemp := by
  rw [wangEulerActTemp_def]; norm_num

/-- Strict positivity of the standard Arrhenius rate coefficient `wangEulerRate = 25664 / 10`. -/
theorem wangEulerRate_pos : 0 < wangEulerRate := by
  rw [wangEulerRate_def]; norm_num

/-- Nonnegativity of the standard Arrhenius rate coefficient `wangEulerRate = 25664 / 10`. -/
theorem wangEulerRate_nonneg : 0 ≤ wangEulerRate := wangEulerRate_pos.le

end WangEulerParameters

/-! ### 2. Smooth 2D Traveling Wave, Shifted Mesh & Intended-Domain Solvability -/

section SmoothWaveBenchmark

/-- Unit spatial periodicity of `reactiveEulerWave2D` in the `x`-coordinate, matching periodic
left/right boundary conditions on `[0, 1] × [0, 1]`. -/
theorem reactiveEulerWave2D_periodic_x {γ : ℝ} (hγ : γ ≠ 1) (q t x y : ℝ) :
    reactiveEulerWave2D γ q t ![x + 1, y] = reactiveEulerWave2D γ q t ![x, y] := by
  have hγ_ne : γ ≠ 1 := hγ
  rw [reactiveEulerWave2D_apply, reactiveEulerWave2D_apply]
  have harg : 2 * Real.pi * ((![x + 1, y] : Fin 2 → ℝ) 0 + (![x + 1, y] : Fin 2 → ℝ) 1 - t) =
      2 * Real.pi * ((![x, y] : Fin 2 → ℝ) 0 + (![x, y] : Fin 2 → ℝ) 1 - t) + 2 * Real.pi := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [harg, Real.sin_add_two_pi]

/-- Unit spatial periodicity of `reactiveEulerWave2D` in the `y`-coordinate. -/
theorem reactiveEulerWave2D_periodic_y {γ : ℝ} (hγ : γ ≠ 1) (q t x y : ℝ) :
    reactiveEulerWave2D γ q t ![x, y + 1] = reactiveEulerWave2D γ q t ![x, y] := by
  have hγ_ne : γ ≠ 1 := hγ
  rw [reactiveEulerWave2D_apply, reactiveEulerWave2D_apply]
  have harg : 2 * Real.pi * ((![x, y + 1] : Fin 2 → ℝ) 0 + (![x, y + 1] : Fin 2 → ℝ) 1 - t) =
      2 * Real.pi * ((![x, y] : Fin 2 → ℝ) 0 + (![x, y] : Fin 2 → ℝ) 1 - t) + 2 * Real.pi := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [harg, Real.sin_add_two_pi]

/-- Unit temporal periodicity of `reactiveEulerWave2D`. -/
theorem reactiveEulerWave2D_periodic_time {γ : ℝ} (hγ : γ ≠ 1) (q t : ℝ) (xy : Fin 2 → ℝ) :
    reactiveEulerWave2D γ q (t + 1) xy = reactiveEulerWave2D γ q t xy := by
  have hγ_ne : γ ≠ 1 := hγ
  rw [reactiveEulerWave2D_apply, reactiveEulerWave2D_apply]
  have harg : 2 * Real.pi * (xy 0 + xy 1 - (t + 1)) =
      2 * Real.pi * (xy 0 + xy 1 - t) - 2 * Real.pi := by ring
  rw [harg, Real.sin_sub_two_pi]

/-- Equality of `reactiveEulerWave2D` at the left (`x = 0`) and right (`x = 1`) boundaries of
`[0, 1] × [0, 1]`. -/
@[simp] theorem reactiveEulerWave2D_right_eq_left {γ : ℝ} (hγ : γ ≠ 1) (q t y : ℝ) :
    reactiveEulerWave2D γ q t ![1, y] = reactiveEulerWave2D γ q t ![0, y] := by
  simpa using reactiveEulerWave2D_periodic_x hγ q t 0 y

private lemma reactiveEulerWave2D_rho_ne_zero (t : ℝ) (xy : Fin 2 → ℝ) :
    1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - t)) ≠ 0 := by
  have hpos := eulerDensity_reactiveEulerWave2D_pos 0 0 t xy
  rw [reactiveEulerWave2D_apply, eulerConservativeState_zero] at hpos
  exact hpos.ne'

/-- Constant unit horizontal velocity `u = 1` of `reactiveEulerWave2D` everywhere. -/
theorem eulerVelX_reactiveEulerWave2D (γ q t : ℝ) (xy : Fin 2 → ℝ) :
    eulerVelX (reactiveEulerWave2D γ q t xy) = 1 := by
  rw [reactiveEulerWave2D_apply,
    eulerVelX_conservativeState γ q (reactiveEulerWave2D_rho_ne_zero t xy)]

/-- Vanishing vertical velocity `v = 0` of `reactiveEulerWave2D` everywhere (satisfying the
top and bottom slip-wall boundary conditions at `y = 0` and `y = 1`). -/
theorem eulerVelY_reactiveEulerWave2D (γ q t : ℝ) (xy : Fin 2 → ℝ) :
    eulerVelY (reactiveEulerWave2D γ q t xy) = 0 := by
  rw [reactiveEulerWave2D_apply,
    eulerVelY_conservativeState γ q (reactiveEulerWave2D_rho_ne_zero t xy)]

/-- Identically zero reactant mass fraction `Y = 0` of `reactiveEulerWave2D` everywhere. -/
theorem eulerMassFrac_reactiveEulerWave2D (γ q t : ℝ) (xy : Fin 2 → ℝ) :
    eulerMassFrac (reactiveEulerWave2D γ q t xy) = 0 := by
  rw [reactiveEulerWave2D_apply,
    eulerMassFrac_conservativeState γ q (reactiveEulerWave2D_rho_ne_zero t xy)]

/-- Constant unit pressure `p = 1` of `reactiveEulerWave2D` whenever `γ ≠ 1`. -/
@[simp] theorem eulerPressure_reactiveEulerWave2D {γ : ℝ} (hγ : γ ≠ 1) (q t : ℝ)
    (xy : Fin 2 → ℝ) :
    eulerPressure γ q (reactiveEulerWave2D γ q t xy) = 1 := by
  rw [reactiveEulerWave2D_apply,
    eulerPressure_conservativeState q 1 0 1 0 (reactiveEulerWave2D_rho_ne_zero t xy) hγ]

/-- Strict positivity of the temperature `T = p / ρ` of `reactiveEulerWave2D` whenever `γ ≠ 1`. -/
theorem eulerTemperature_reactiveEulerWave2D_pos {γ : ℝ} (hγ : γ ≠ 1) (q t : ℝ)
    (xy : Fin 2 → ℝ) :
    0 < eulerTemperature γ q (reactiveEulerWave2D γ q t xy) := by
  rw [eulerTemperature_apply, eulerPressure_reactiveEulerWave2D hγ]
  exact div_pos one_pos (eulerDensity_reactiveEulerWave2D_pos γ q t xy)

/-- Nonzero temperature `T ≠ 0` of `reactiveEulerWave2D` whenever `γ ≠ 1`. -/
theorem eulerTemperature_reactiveEulerWave2D_ne_zero {γ : ℝ} (hγ : γ ≠ 1) (q t : ℝ)
    (xy : Fin 2 → ℝ) :
    eulerTemperature γ q (reactiveEulerWave2D γ q t xy) ≠ 0 :=
  (eulerTemperature_reactiveEulerWave2D_pos hγ q t xy).ne'

/-! #### Shifted Cartesian Grid Lines (`η Δx` / `(1 - η) Δx` Boundary Offsets) -/

/-- Shifted one-dimensional grid coordinate `x_j = (j + η) Δx` with boundary offset ratio `η` and
mesh spacing `dx`. -/
noncomputable def shiftedGridLine2D (η dx : ℝ) (j : ℤ) : ℝ := ((j : ℝ) + η) * dx

lemma shiftedGridLine2D_def (η dx : ℝ) (j : ℤ) :
    shiftedGridLine2D η dx j = ((j : ℝ) + η) * dx := by rfl

@[grind =] lemma shiftedGridLine2D_apply (η dx : ℝ) (j : ℤ) :
    shiftedGridLine2D η dx j = ((j : ℝ) + η) * dx := by rfl

/-- The first interior grid line `j = 0` sits at distance `η * dx` from the lower boundary `0`. -/
@[simp, grind =] theorem shiftedGridLine2D_zero (η dx : ℝ) :
    shiftedGridLine2D η dx 0 = η * dx := by
  rw [shiftedGridLine2D_def]; simp

/-- When `(N + 1) * dx = 1`, the final interior grid line `j = N` sits at distance
`(1 - η) * dx` below the upper boundary `1`. -/
theorem one_sub_shiftedGridLine2D_of_mesh (η : ℝ) {dx : ℝ} {N : ℤ}
    (hN : ((N : ℝ) + 1) * dx = 1) :
    1 - shiftedGridLine2D η dx N = (1 - η) * dx := by
  calc
    1 - shiftedGridLine2D η dx N = ((N : ℝ) + 1) * dx - ((N : ℝ) + η) * dx := by
      rw [hN, shiftedGridLine2D_def]
    _ = (1 - η) * dx := by ring

/-- Natural-number-indexed specialization of `one_sub_shiftedGridLine2D_of_mesh`. -/
theorem one_sub_shiftedGridLine2D_nat_of_mesh (η : ℝ) {dx : ℝ} {N : ℕ}
    (hN : ((N : ℝ) + 1) * dx = 1) :
    1 - shiftedGridLine2D η dx N = (1 - η) * dx := by
  exact one_sub_shiftedGridLine2D_of_mesh η (N := (N : ℤ)) (by simpa using hN)

/-- At offset ratio `η = 1 / 2`, `shiftedGridLine2D` specializes to `halfGridNode`. -/
@[grind =] theorem shiftedGridLine2D_half (dx : ℝ) (j : ℤ) :
    shiftedGridLine2D (1 / 2) dx j = halfGridNode dx j := by
  rw [shiftedGridLine2D_def, halfGridNode_apply]

/-- Strict monotonicity of `shiftedGridLine2D η dx` when `0 < dx`. -/
theorem shiftedGridLine2D_strictMono (η : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    StrictMono (shiftedGridLine2D η dx) := by
  intro i j hij
  rw [shiftedGridLine2D_def, shiftedGridLine2D_def]
  have hij' : (i : ℝ) < (j : ℝ) := Int.cast_lt.mpr hij
  exact mul_lt_mul_of_pos_right (by linarith) hdx

/-- For any offset ratio `η ∈ (0, 1)` and mesh `(N + 1) * dx = 1` with `0 < dx`, every interior
index `0 ≤ j ≤ N` lies strictly inside `(0, 1)`. -/
theorem shiftedGridLine2D_mem_Ioo {η dx : ℝ} (hη : η ∈ Set.Ioo 0 1) (hdx : 0 < dx)
    {N : ℤ} (hN : ((N : ℝ) + 1) * dx = 1) {j : ℤ} (hj0 : 0 ≤ j) (hjN : j ≤ N) :
    shiftedGridLine2D η dx j ∈ Set.Ioo 0 1 := by
  have hj0' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have hjN' : (j : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hjN
  rw [Set.mem_Ioo, shiftedGridLine2D_def]
  refine ⟨mul_pos (by linarith [hη.1]) hdx, ?_⟩
  calc
    ((j : ℝ) + η) * dx < ((N : ℝ) + 1) * dx :=
      mul_lt_mul_of_pos_right (by linarith [hη.2]) hdx
    _ = 1 := hN

/-! #### Smoothness and Rotated-Frame PDE Satisfaction for `reactiveEulerWave2D` -/

/-- Smoothness (`C^∞`) of `reactiveEulerWave2D γ q` in time `t` at any spatial point `xy`. -/
theorem contDiff_reactiveEulerWave2D_time (γ q : ℝ) (xy : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy) := by
  have hρ : ContDiff ℝ (⊤ : ℕ∞)
      (fun τ : ℝ ↦ 1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - τ))) :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))
  rw [contDiff_pi]
  intro k; fin_cases k
  · change ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy 0)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_zero]
    exact hρ
  · change ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy 1)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_one]
    exact hρ.mul contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy 2)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_two]
    exact hρ.mul contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy 3)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_three, eulerTotalEnergy_apply]
    exact (((contDiff_const.mul hρ).mul contDiff_const).add contDiff_const).add
      ((hρ.mul contDiff_const).mul contDiff_const)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ reactiveEulerWave2D γ q τ xy 4)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_four]
    exact hρ.mul contDiff_const

/-- Smoothness (`C^∞`) of `reactiveEulerWave2D γ q t` in space `xy` at any time `t`. -/
theorem contDiff_reactiveEulerWave2D_space (γ q t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reactiveEulerWave2D γ q t) := by
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun xy : Fin 2 → ℝ ↦ xy 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun xy : Fin 2 → ℝ ↦ xy 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hρ : ContDiff ℝ (⊤ : ℕ∞)
      (fun xy : Fin 2 → ℝ ↦ 1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - t))) :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul ((hp0.add hp1).sub contDiff_const))))
  rw [contDiff_pi]
  intro k; fin_cases k
  · change ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ reactiveEulerWave2D γ q t xy 0)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_zero]
    exact hρ
  · change ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ reactiveEulerWave2D γ q t xy 1)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_one]
    exact hρ.mul contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ reactiveEulerWave2D γ q t xy 2)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_two]
    exact hρ.mul contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ reactiveEulerWave2D γ q t xy 3)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_three, eulerTotalEnergy_apply]
    exact (((contDiff_const.mul hρ).mul contDiff_const).add contDiff_const).add
      ((hρ.mul contDiff_const).mul contDiff_const)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ reactiveEulerWave2D γ q t xy 4)
    simp_rw [reactiveEulerWave2D_apply, eulerConservativeState_four]
    exact hρ.mul contDiff_const

/-- For every `γ ≠ 1`, arbitrary `(q, Ktilde, Ttilde)`, and every boundary normal angle `θ : ℝ`,
the rotated traveling-wave field `rotatedEulerField θ (reactiveEulerWave2D γ q)` satisfies the
two-dimensional reactive Euler system on all of `ℝ^2`. -/
theorem isReactiveEulerSolution2D_rotated_reactiveEulerWave2D {γ : ℝ} (hγ : γ ≠ 1)
    (q Ktilde Ttilde θ : ℝ) :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde
      (rotatedEulerField θ (reactiveEulerWave2D γ q)) Set.univ := by
  refine (isReactiveEulerSolution2D_univ_rotatedEulerField_iff γ q Ktilde Ttilde θ ?_ ?_ ?_).mp
    (isReactiveEulerSolution2D_reactiveEulerWave2D hγ q Ktilde Ttilde)
  · intro xy τ
    exact ((contDiff_reactiveEulerWave2D_time γ q xy).contDiffAt).differentiableAt (by simp)
  · intro τ xy
    exact ((contDiff_reactiveEulerWave2D_space γ q τ).contDiffAt).differentiableAt (by simp)
  · intro τ xy
    exact (eulerDensity_reactiveEulerWave2D_pos γ q τ xy).ne'

/-! #### Joint Intended-Domain Solvability of the 2D Boundary Stage-Derivative Pencil -/

private lemma eulerDensity_ne_zero_of_eulerTemperature_ne_zero {γ q : ℝ} {U : Fin 5 → ℝ}
    (hT : eulerTemperature γ q U ≠ 0) : U 0 ≠ 0 := by
  rw [eulerTemperature_apply] at hT
  exact (div_ne_zero_iff.mp hT).2

/-- At any conservative state `U : Fin 5 → ℝ` with `U 4 = 0` (`ρ Y = 0`) and nonzero temperature
`eulerTemperature γ q U ≠ 0`, the Fréchet derivative of `eulerArrheniusSource Ktilde Ttilde γ q`
maps `v : Fin 5 → ℝ` to
`![0, 0, 0, 0, -Ktilde * Real.exp (-Ttilde / eulerTemperature γ q U) * v 4]`. -/
theorem fderiv_eulerArrheniusSource_of_fourth_eq_zero (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hU4 : U 4 = 0) (hT : eulerTemperature γ q U ≠ 0) (v : Fin 5 → ℝ) :
    fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U v =
      ![0, 0, 0, 0, -Ktilde * Real.exp (-Ttilde / eulerTemperature γ q U) * v 4] := by
  have hρ : U 0 ≠ 0 := eulerDensity_ne_zero_of_eulerTemperature_ne_zero hT
  let f1 : (Fin 5 → ℝ) → ℝ := fun W ↦ -Ktilde * W 4
  let f2 : (Fin 5 → ℝ) → ℝ := fun W ↦ Real.exp (-Ttilde / eulerTemperature γ q W)
  let p4 : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) (4 : Fin 5)
  let L1 : (Fin 5 → ℝ) →L[ℝ] ℝ := (-Ktilde) • p4
  have hf1 : HasFDerivAt f1 L1 U := by
    change HasFDerivAt (fun W : Fin 5 → ℝ ↦ -Ktilde * p4 W) ((-Ktilde) • p4) U
    exact p4.hasFDerivAt.const_mul (-Ktilde)
  have htemp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (eulerTemperature γ q) U := by
    have heq : eulerTemperature γ q = fun W : Fin 5 → ℝ ↦ eulerPressure γ q W / W 0 := by
      ext W; exact eulerTemperature_apply γ q W
    rw [heq]
    exact (contDiffAt_eulerPressure γ q hρ).div
      ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 0).contDiffAt) hρ
  have hf2_diff : DifferentiableAt ℝ f2 U := by
    have hf2_cd : ContDiffAt ℝ (⊤ : ℕ∞) f2 U :=
      Real.contDiff_exp.contDiffAt.comp U (contDiffAt_const.div htemp_cd hT)
    exact hf2_cd.differentiableAt (by simp)
  have hrate : HasFDerivAt (arrheniusRate Ktilde Ttilde γ q)
      (f1 U • fderiv ℝ f2 U + f2 U • L1) U := by
    have heq : arrheniusRate Ktilde Ttilde γ q = fun W ↦ f1 W * f2 W := by
      ext W; exact arrheniusRate_apply Ktilde Ttilde γ q W
    rw [heq]
    exact hf1.mul hf2_diff.hasFDerivAt
  have hf1_zero : f1 U = 0 := by simp [f1, hU4]
  rw [hf1_zero, zero_smul, zero_add] at hrate
  have hsrc : HasFDerivAt (eulerArrheniusSource Ktilde Ttilde γ q)
      (ContinuousLinearMap.pi fun k : Fin 5 ↦
        match k with
        | 0 => 0
        | 1 => 0
        | 2 => 0
        | 3 => 0
        | 4 => f2 U • L1) U := by
    rw [hasFDerivAt_pi]
    intro k; fin_cases k
    · change HasFDerivAt (fun W ↦ eulerArrheniusSource Ktilde Ttilde γ q W 0) 0 U
      simp_rw [eulerArrheniusSource_zero]
      exact hasFDerivAt_const (0 : ℝ) U
    · change HasFDerivAt (fun W ↦ eulerArrheniusSource Ktilde Ttilde γ q W 1) 0 U
      simp_rw [eulerArrheniusSource_one]
      exact hasFDerivAt_const (0 : ℝ) U
    · change HasFDerivAt (fun W ↦ eulerArrheniusSource Ktilde Ttilde γ q W 2) 0 U
      simp_rw [eulerArrheniusSource_two]
      exact hasFDerivAt_const (0 : ℝ) U
    · change HasFDerivAt (fun W ↦ eulerArrheniusSource Ktilde Ttilde γ q W 3) 0 U
      simp_rw [eulerArrheniusSource_three]
      exact hasFDerivAt_const (0 : ℝ) U
    · change HasFDerivAt (fun W ↦ eulerArrheniusSource Ktilde Ttilde γ q W 4) (f2 U • L1) U
      simp_rw [eulerArrheniusSource_four]
      exact hrate
  rw [hsrc.fderiv]
  ext k; fin_cases k <;> simp [f2, L1, p4] ; ring

/-- Mass-fraction form of `fderiv_eulerArrheniusSource_of_fourth_eq_zero`: whenever
`eulerMassFrac U = 0` and `eulerTemperature γ q U ≠ 0`, the Fréchet derivative of
`eulerArrheniusSource Ktilde Ttilde γ q` acts diagonally on component `4`. -/
theorem fderiv_eulerArrheniusSource_of_massFrac_zero (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hY : eulerMassFrac U = 0) (hT : eulerTemperature γ q U ≠ 0) (v : Fin 5 → ℝ) :
    fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U v =
      ![0, 0, 0, 0, -Ktilde * Real.exp (-Ttilde / eulerTemperature γ q U) * v 4] := by
  have hρ : U 0 ≠ 0 := eulerDensity_ne_zero_of_eulerTemperature_ne_zero hT
  rw [eulerMassFrac_apply, div_eq_zero_iff] at hY
  exact fderiv_eulerArrheniusSource_of_fourth_eq_zero Ktilde Ttilde γ q (hY.resolve_right hρ) hT v

/-- **Bijectivity of the shifted Arrhenius Jacobian pencil at zero reactant mass fraction**:
for any conservative state `U : Fin 5 → ℝ` with `eulerMassFrac U = 0` and
`eulerTemperature γ q U ≠ 0`, and any nonnegative step parameters `0 ≤ dt`, `0 ≤ a11`,
`0 ≤ Ktilde`, the linear operator
`I - (dt * a11) • (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U).toLinearMap` is bijective.
-/
theorem bijective_eulerSourcePencil_of_massFrac_zero (Ktilde Ttilde γ q dt a11 : ℝ)
    {U : Fin 5 → ℝ} (hY : eulerMassFrac U = 0) (hT : eulerTemperature γ q U ≠ 0)
    (hdt : 0 ≤ dt) (ha11 : 0 ≤ a11) (hK : 0 ≤ Ktilde) :
    Function.Bijective
      ((LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U).toLinearMap) := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    (LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
      (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U).toLinearMap
  let μ : ℝ := 1 + dt * a11 * Ktilde * Real.exp (-Ttilde / eulerTemperature γ q U)
  have hμ_pos : 0 < μ := by
    have hnonneg : 0 ≤ dt * a11 * Ktilde * Real.exp (-Ttilde / eulerTemperature γ q U) :=
      mul_nonneg (mul_nonneg (mul_nonneg hdt ha11) hK) (Real.exp_pos _).le
    linarith
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hL_apply : ∀ v : Fin 5 → ℝ, L v = ![v 0, v 1, v 2, v 3, μ * v 4] := by
    intro v
    have hf := fderiv_eulerArrheniusSource_of_massFrac_zero Ktilde Ttilde γ q hY hT v
    ext k
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, hf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> simp [μ] ; ring
  refine ⟨fun v w hvw ↦ ?_, fun y ↦ ⟨![y 0, y 1, y 2, y 3, y 4 / μ], ?_⟩⟩
  · rw [hL_apply v, hL_apply w] at hvw
    ext k; fin_cases k
    · exact congrFun hvw 0
    · exact congrFun hvw 1
    · exact congrFun hvw 2
    · exact congrFun hvw 3
    · have h4 : μ * v 4 = μ * w 4 := congrFun hvw 4
      exact mul_left_cancel₀ hμ_ne h4
  · rw [hL_apply]
    ext k; fin_cases k <;> simp [mul_div_cancel₀ _ hμ_ne]

/-- **Unconditional unique solvability of the 2D boundary first-stage spatial derivatives on
`ars443Tableau` along `reactiveEulerWave2D`**: for every `γ ≠ 1`, arbitrary `(q, Ttilde, θ, t)`,
every `0 ≤ dt` and `0 ≤ Ktilde`, any field `U_n`, and any points `xy, xyHat : Fin 2 → ℝ`, the
coupled normal and tangential derivative equations `IsBoundaryStage2DDerivX` and
`IsBoundaryStage2DDerivY` for `ars443Tableau` admit a unique solution pair at the rotated wave
state `stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy`. -/
theorem existsUnique_boundaryStage2DDerivXY_reactiveEulerWave2D {γ : ℝ} (hγ : γ ≠ 1)
    (q Ktilde Ttilde dt θ t : ℝ) (hdt : 0 ≤ dt) (hK : 0 ≤ Ktilde)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (xy xyHat : Fin 2 → ℝ) :
    ∃! p : (Fin 5 → ℝ) × (Fin 5 → ℝ),
      IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt
        (ars443Tableau.explicit.matrix 1 0) (ars443Tableau.implicit.matrix 1 1) U_n
        (stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy) p.1 xyHat ∧
      IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt
        (ars443Tableau.explicit.matrix 1 0) (ars443Tableau.implicit.matrix 1 1) U_n
        (stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy) p.2 xyHat := by
  have hY : eulerMassFrac (stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy) = 0 := by
    rw [eulerMassFrac_stateRotMatrix, eulerMassFrac_reactiveEulerWave2D]
  have hT : eulerTemperature γ q (stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy) ≠ 0 := by
    rw [eulerTemperature_stateRotMatrix]
    exact eulerTemperature_reactiveEulerWave2D_ne_zero hγ q t xy
  have ha11 : 0 ≤ ars443Tableau.implicit.matrix 1 1 := by
    have hd := ars443Tableau_implicit_diag_succ 0
    norm_num at hd ⊢
    linarith
  exact existsUnique_isBoundaryStage2DDerivXY γ q Ktilde Ttilde dt
    (ars443Tableau.explicit.matrix 1 0) (ars443Tableau.implicit.matrix 1 1) U_n
    (stateRotMatrix θ *ᵥ reactiveEulerWave2D γ q t xy) xyHat
    (bijective_eulerSourcePencil_of_massFrac_zero Ktilde Ttilde γ q dt
      (ars443Tableau.implicit.matrix 1 1) hY hT hdt ha11 hK)

/-- Concrete specialization of `existsUnique_boundaryStage2DDerivXY_reactiveEulerWave2D` to the
fixed Wang–Zhang–Shu–Ning reactive Euler parameters `(wangEulerGamma, wangEulerHeat,
wangEulerRate, wangEulerActTemp)` for all `0 ≤ dt` and `θ : ℝ`. -/
theorem existsUnique_boundaryStage2DDerivXY_wangEuler {dt : ℝ} (hdt : 0 ≤ dt) (θ t : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (xy xyHat : Fin 2 → ℝ) :
    ∃! p : (Fin 5 → ℝ) × (Fin 5 → ℝ),
      IsBoundaryStage2DDerivX wangEulerGamma wangEulerHeat wangEulerRate wangEulerActTemp dt
        (ars443Tableau.explicit.matrix 1 0) (ars443Tableau.implicit.matrix 1 1) U_n
        (stateRotMatrix θ *ᵥ reactiveEulerWave2D wangEulerGamma wangEulerHeat t xy) p.1 xyHat ∧
      IsBoundaryStage2DDerivY wangEulerGamma wangEulerHeat wangEulerRate wangEulerActTemp dt
        (ars443Tableau.explicit.matrix 1 0) (ars443Tableau.implicit.matrix 1 1) U_n
        (stateRotMatrix θ *ᵥ reactiveEulerWave2D wangEulerGamma wangEulerHeat t xy) p.2 xyHat :=
  existsUnique_boundaryStage2DDerivXY_reactiveEulerWave2D wangEulerGamma_ne_one
    wangEulerHeat wangEulerRate wangEulerActTemp dt θ t hdt wangEulerRate_nonneg U_n xy xyHat

end SmoothWaveBenchmark

/-! ### 3. Radial Discontinuity Initial Data (Eq. (6.10)) -/

section RadialDiscontinuityBenchmark

/-- Piecewise-constant radial discontinuity initial state `(ρ, u, v, p, Y) = (1, 0, 0, 80, 1 / 5)`
inside the disk `x^2 + y^2 ≤ 36 / 100` and `(1, 0, 0, 10, 4 / 5)` outside. -/
noncomputable def eulerExample5Init (γ q : ℝ) (xy : Fin 2 → ℝ) : Fin 5 → ℝ :=
  if xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100 then
    eulerConservativeState γ q 1 0 0 80 (1 / 5)
  else
    eulerConservativeState γ q 1 0 0 10 (4 / 5)

lemma eulerExample5Init_def (γ q : ℝ) (xy : Fin 2 → ℝ) :
    eulerExample5Init γ q xy =
      if xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100 then
        eulerConservativeState γ q 1 0 0 80 (1 / 5)
      else
        eulerConservativeState γ q 1 0 0 10 (4 / 5) := by rfl

/-- Core branch of `eulerExample5Init` on `x^2 + y^2 ≤ 36 / 100`. -/
theorem eulerExample5Init_of_le (γ q : ℝ) {xy : Fin 2 → ℝ}
    (h : xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100) :
    eulerExample5Init γ q xy = eulerConservativeState γ q 1 0 0 80 (1 / 5) := by
  simp [eulerExample5Init_def, h]

/-- Exterior branch of `eulerExample5Init` on `36 / 100 < x^2 + y^2`. -/
theorem eulerExample5Init_of_gt (γ q : ℝ) {xy : Fin 2 → ℝ}
    (h : 36 / 100 < xy 0 ^ 2 + xy 1 ^ 2) :
    eulerExample5Init γ q xy = eulerConservativeState γ q 1 0 0 10 (4 / 5) := by
  simp [eulerExample5Init_def, not_le.mpr h]

/-- Unit density `ρ = 1` of `eulerExample5Init` everywhere on `ℝ^2`. -/
@[grind =] theorem eulerDensity_eulerExample5Init (γ q : ℝ) (xy : Fin 2 → ℝ) :
    eulerDensity (eulerExample5Init γ q xy) = 1 := by
  rw [eulerExample5Init_def]
  split_ifs <;> simp

/-- Strict positivity of the density of `eulerExample5Init` everywhere. -/
theorem eulerDensity_eulerExample5Init_pos (γ q : ℝ) (xy : Fin 2 → ℝ) :
    0 < eulerDensity (eulerExample5Init γ q xy) := by
  rw [eulerDensity_eulerExample5Init]; exact one_pos

/-- Vanishing horizontal velocity `u = 0` of `eulerExample5Init` everywhere (including the left
reflective boundary `x = 0`). -/
@[grind =] theorem eulerVelX_eulerExample5Init (γ q : ℝ) (xy : Fin 2 → ℝ) :
    eulerVelX (eulerExample5Init γ q xy) = 0 := by
  rw [eulerExample5Init_def]
  split_ifs <;> simp

/-- Vanishing vertical velocity `v = 0` of `eulerExample5Init` everywhere (including the bottom
reflective boundary `y = 0`). -/
@[grind =] theorem eulerVelY_eulerExample5Init (γ q : ℝ) (xy : Fin 2 → ℝ) :
    eulerVelY (eulerExample5Init γ q xy) = 0 := by
  rw [eulerExample5Init_def]
  split_ifs <;> simp

/-- Piecewise pressure recovery (`80` inside, `10` outside) for `eulerExample5Init` whenever
`γ ≠ 1`. -/
theorem eulerPressure_eulerExample5Init {γ : ℝ} (hγ : γ ≠ 1) (q : ℝ) (xy : Fin 2 → ℝ) :
    eulerPressure γ q (eulerExample5Init γ q xy) =
      if xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100 then 80 else 10 := by
  rw [eulerExample5Init_def]
  split_ifs <;> simp [eulerPressure_conservativeState _ _ _ _ _ one_ne_zero hγ]

/-- Uniform lower bound `10 ≤ p` on the pressure of `eulerExample5Init` whenever `γ ≠ 1`. -/
theorem ten_le_eulerPressure_eulerExample5Init {γ : ℝ} (hγ : γ ≠ 1) (q : ℝ) (xy : Fin 2 → ℝ) :
    10 ≤ eulerPressure γ q (eulerExample5Init γ q xy) := by
  rw [eulerPressure_eulerExample5Init hγ]
  split_ifs <;> norm_num

/-- Strict positivity of the pressure of `eulerExample5Init` whenever `γ ≠ 1`. -/
theorem eulerPressure_eulerExample5Init_pos {γ : ℝ} (hγ : γ ≠ 1) (q : ℝ) (xy : Fin 2 → ℝ) :
    0 < eulerPressure γ q (eulerExample5Init γ q xy) :=
  lt_of_lt_of_le (by norm_num) (ten_le_eulerPressure_eulerExample5Init hγ q xy)

/-- Strict positivity of the temperature `T = p / ρ` of `eulerExample5Init` whenever `γ ≠ 1`. -/
theorem eulerTemperature_eulerExample5Init_pos {γ : ℝ} (hγ : γ ≠ 1) (q : ℝ) (xy : Fin 2 → ℝ) :
    0 < eulerTemperature γ q (eulerExample5Init γ q xy) := by
  rw [eulerTemperature_apply]
  have hρ : eulerExample5Init γ q xy 0 = 1 := by
    simpa [eulerDensity_apply] using eulerDensity_eulerExample5Init γ q xy
  rw [hρ, div_one]
  exact eulerPressure_eulerExample5Init_pos hγ q xy

/-- Bounds `1 / 5 ≤ Y ≤ 4 / 5` on the reactant mass fraction of `eulerExample5Init`. -/
theorem eulerMassFrac_eulerExample5Init_mem_Icc (γ q : ℝ) (xy : Fin 2 → ℝ) :
    eulerMassFrac (eulerExample5Init γ q xy) ∈ Set.Icc (1 / 5) (4 / 5) := by
  rw [eulerExample5Init_def, Set.mem_Icc]
  split_ifs <;> simp <;> norm_num

/-- Under `(wangEulerGamma, wangEulerHeat)`, the total energy `E` of `eulerExample5Init` equals
`410` inside `x^2 + y^2 ≤ 36 / 100`. -/
theorem eulerExample5Init_wangEuler_energy_of_le {xy : Fin 2 → ℝ}
    (h : xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100) :
    eulerExample5Init wangEulerGamma wangEulerHeat xy 3 = 410 := by
  rw [eulerExample5Init_of_le _ _ h, eulerConservativeState_three, eulerTotalEnergy_apply,
    wangEulerGamma_def, wangEulerHeat_def]
  norm_num

/-- Under `(wangEulerGamma, wangEulerHeat)`, the total energy `E` of `eulerExample5Init` equals
`90` outside `x^2 + y^2 ≤ 36 / 100`. -/
theorem eulerExample5Init_wangEuler_energy_of_gt {xy : Fin 2 → ℝ}
    (h : 36 / 100 < xy 0 ^ 2 + xy 1 ^ 2) :
    eulerExample5Init wangEulerGamma wangEulerHeat xy 3 = 90 := by
  rw [eulerExample5Init_of_gt _ _ h, eulerConservativeState_three, eulerTotalEnergy_apply,
    wangEulerGamma_def, wangEulerHeat_def]
  norm_num

/-- Strict positivity of the total energy `E` of `eulerExample5Init wangEulerGamma wangEulerHeat`
everywhere on `ℝ^2`. -/
theorem eulerExample5Init_wangEuler_energy_pos (xy : Fin 2 → ℝ) :
    0 < eulerExample5Init wangEulerGamma wangEulerHeat xy 3 := by
  by_cases h : xy 0 ^ 2 + xy 1 ^ 2 ≤ 36 / 100
  · rw [eulerExample5Init_wangEuler_energy_of_le h]; norm_num
  · rw [eulerExample5Init_wangEuler_energy_of_gt (not_le.mp h)]; norm_num

end RadialDiscontinuityBenchmark

/-! ### 4. Detonation Diffraction Initial Configuration and Thermodynamic Positivity -/

section DetonationDiffractionBenchmark

/-- Conservative initial state `(ρ, ρ u, ρ v, E, ρ Y)` for the detonation diffraction benchmark on
`[0, 5] × [0, 5]`: `(ρ, u, v, E, Y) = (11, 618 / 100, 0, 970, 1)` for `x < 1 / 2` and
`(5, 0, 0, 400, 1)` for `1 / 2 ≤ x`. -/
noncomputable def eulerExample6Init (xy : Fin 2 → ℝ) : Fin 5 → ℝ :=
  if xy 0 < 1 / 2 then ![11, 11 * (618 / 100), 0, 970, 11] else ![5, 0, 0, 400, 5]

lemma eulerExample6Init_def (xy : Fin 2 → ℝ) :
    eulerExample6Init xy =
      if xy 0 < 1 / 2 then ![11, 11 * (618 / 100), 0, 970, 11] else ![5, 0, 0, 400, 5] := by rfl

/-- Post-shock left branch `x < 1 / 2` of `eulerExample6Init`. -/
theorem eulerExample6Init_of_lt {xy : Fin 2 → ℝ} (h : xy 0 < 1 / 2) :
    eulerExample6Init xy = ![11, 11 * (618 / 100), 0, 970, 11] := by
  simp only [eulerExample6Init_def, h, ↓reduceIte]

/-- Quiescent right branch `1 / 2 ≤ x` of `eulerExample6Init`. -/
theorem eulerExample6Init_of_ge {xy : Fin 2 → ℝ} (h : 1 / 2 ≤ xy 0) :
    eulerExample6Init xy = ![5, 0, 0, 400, 5] := by
  simp only [eulerExample6Init_def, not_lt.mpr h, ↓reduceIte]

/-- Compatibility of `eulerExample6Init` with the prescribed inflow state at `x = 0`. -/
@[simp] theorem eulerExample6Init_inflow_zero (y : ℝ) :
    eulerExample6Init ![0, y] = ![11, 11 * (618 / 100), 0, 970, 11] :=
  eulerExample6Init_of_lt (by simp)

/-- Uniform density lower bound `5 ≤ ρ` for `eulerExample6Init` everywhere. -/
theorem five_le_eulerDensity_eulerExample6Init (xy : Fin 2 → ℝ) :
    5 ≤ eulerDensity (eulerExample6Init xy) := by
  rw [eulerExample6Init_def]
  split_ifs <;> norm_num

/-- Strict positivity of the density of `eulerExample6Init` everywhere. -/
theorem eulerDensity_eulerExample6Init_pos (xy : Fin 2 → ℝ) :
    0 < eulerDensity (eulerExample6Init xy) :=
  lt_of_lt_of_le (by norm_num) (five_le_eulerDensity_eulerExample6Init xy)

/-- Unit unburned reactant mass fraction `Y = 1` of `eulerExample6Init` everywhere. -/
theorem eulerMassFrac_eulerExample6Init (xy : Fin 2 → ℝ) :
    eulerMassFrac (eulerExample6Init xy) = 1 := by
  rw [eulerExample6Init_def]
  split_ifs <;> simp

/-- For `x < 1 / 2`, the thermodynamic pressure of `eulerExample6Init` under
`(wangEulerGamma, wangEulerHeat)` equals `1049709 / 25000` (`41.98836`), strictly exceeding `41`. -/
theorem eulerPressure_wangEuler_eulerExample6Init_of_lt {xy : Fin 2 → ℝ} (h : xy 0 < 1 / 2) :
    41 < eulerPressure wangEulerGamma wangEulerHeat (eulerExample6Init xy) := by
  rw [eulerExample6Init_of_lt h, eulerPressure_apply, wangEulerGamma_def, wangEulerHeat_def]
  simp only [eulerVelX_apply, eulerVelY_apply, eulerMassFrac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

/-- For `1 / 2 ≤ x`, the thermodynamic pressure of `eulerExample6Init` under
`(wangEulerGamma, wangEulerHeat)` equals `30`. -/
theorem eulerPressure_wangEuler_eulerExample6Init_of_ge {xy : Fin 2 → ℝ} (h : 1 / 2 ≤ xy 0) :
    eulerPressure wangEulerGamma wangEulerHeat (eulerExample6Init xy) = 30 := by
  rw [eulerExample6Init_of_ge h, eulerPressure_apply, wangEulerGamma_def, wangEulerHeat_def]
  simp only [eulerVelX_apply, eulerVelY_apply, eulerMassFrac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

/-- Uniform lower bound `30 ≤ p` on the thermodynamic pressure of `eulerExample6Init` under
`(wangEulerGamma, wangEulerHeat)` everywhere on `ℝ^2`. -/
theorem thirty_le_eulerPressure_wangEuler_eulerExample6Init (xy : Fin 2 → ℝ) :
    30 ≤ eulerPressure wangEulerGamma wangEulerHeat (eulerExample6Init xy) := by
  by_cases h : xy 0 < 1 / 2
  · linarith [eulerPressure_wangEuler_eulerExample6Init_of_lt h]
  · rw [eulerPressure_wangEuler_eulerExample6Init_of_ge (not_lt.mp h)]

/-- Strict positivity of the thermodynamic pressure of `eulerExample6Init` under
`(wangEulerGamma, wangEulerHeat)` everywhere (confirming absence of negative or zero pressure). -/
theorem eulerPressure_wangEuler_eulerExample6Init_pos (xy : Fin 2 → ℝ) :
    0 < eulerPressure wangEulerGamma wangEulerHeat (eulerExample6Init xy) :=
  lt_of_lt_of_le (by norm_num) (thirty_le_eulerPressure_wangEuler_eulerExample6Init xy)

/-- Strict positivity of the temperature `T = p / ρ` of `eulerExample6Init` under
`(wangEulerGamma, wangEulerHeat)` everywhere. -/
theorem eulerTemperature_wangEuler_eulerExample6Init_pos (xy : Fin 2 → ℝ) :
    0 < eulerTemperature wangEulerGamma wangEulerHeat (eulerExample6Init xy) := by
  rw [eulerTemperature_apply]
  exact div_pos (eulerPressure_wangEuler_eulerExample6Init_pos xy)
    (by simpa [eulerDensity_apply] using eulerDensity_eulerExample6Init_pos xy)

end DetonationDiffractionBenchmark

/-! ### 5. Multiple-Obstacle Domain and Normal Slip-Wall Coordinate Equivalence -/

section MultipleObstacleAndSlipWall

/-- Perforated computational domain `[0, 10]^2 \ ([1, 3] × [0, 3] ∪ [5, 10] × [0, 5])` with two
rectangular obstacles. -/
def eulerExample7Domain : Set (Fin 2 → ℝ) :=
  {xy | xy 0 ∈ Set.Icc 0 10 ∧ xy 1 ∈ Set.Icc 0 10} \
    ({xy | xy 0 ∈ Set.Icc 1 3 ∧ xy 1 ∈ Set.Icc 0 3} ∪
      {xy | xy 0 ∈ Set.Icc 5 10 ∧ xy 1 ∈ Set.Icc 0 5})

lemma eulerExample7Domain_def :
    eulerExample7Domain =
      {xy | xy 0 ∈ Set.Icc 0 10 ∧ xy 1 ∈ Set.Icc 0 10} \
        ({xy | xy 0 ∈ Set.Icc 1 3 ∧ xy 1 ∈ Set.Icc 0 3} ∪
          {xy | xy 0 ∈ Set.Icc 5 10 ∧ xy 1 ∈ Set.Icc 0 5}) := by rfl

@[simp, grind =] lemma mem_eulerExample7Domain_iff {xy : Fin 2 → ℝ} :
    xy ∈ eulerExample7Domain ↔
      (xy 0 ∈ Set.Icc 0 10 ∧ xy 1 ∈ Set.Icc 0 10) ∧
        ¬ ((xy 0 ∈ Set.Icc 1 3 ∧ xy 1 ∈ Set.Icc 0 3) ∨
          (xy 0 ∈ Set.Icc 5 10 ∧ xy 1 ∈ Set.Icc 0 5)) := by rfl

/-- The origin `![0, 0]` (inside the high-pressure core `x^2 + y^2 ≤ 36 / 100`) belongs to
`eulerExample7Domain`. -/
theorem mem_eulerExample7Domain_zero_zero : (![(0 : ℝ), 0] : Fin 2 → ℝ) ∈ eulerExample7Domain := by
  rw [mem_eulerExample7Domain_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
  norm_num

/-- The point `![0, 5]` (in the exterior ambient region `36 / 100 < x^2 + y^2`) belongs to
`eulerExample7Domain`. -/
theorem mem_eulerExample7Domain_zero_five : (![(0 : ℝ), 5] : Fin 2 → ℝ) ∈ eulerExample7Domain := by
  rw [mem_eulerExample7Domain_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
  norm_num

/-- Nonemptiness of the perforated two-obstacle domain `eulerExample7Domain`. -/
theorem eulerExample7Domain_nonempty : eulerExample7Domain.Nonempty :=
  ⟨![0, 5], mem_eulerExample7Domain_zero_five⟩

/-- Interior points of the first obstacle `[1, 3] × [0, 3]` (such as `![2, 1]`) are excluded from
`eulerExample7Domain`. -/
theorem not_mem_eulerExample7Domain_obstacle_left :
    (![(2 : ℝ), 1] : Fin 2 → ℝ) ∉ eulerExample7Domain := by
  rw [mem_eulerExample7Domain_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
  norm_num

/-- Interior points of the second obstacle `[5, 10] × [0, 5]` (such as `![6, 2]`) are excluded from
`eulerExample7Domain`. -/
theorem not_mem_eulerExample7Domain_obstacle_right :
    (![(6 : ℝ), 2] : Fin 2 → ℝ) ∉ eulerExample7Domain := by
  rw [mem_eulerExample7Domain_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
  norm_num

/-- At every point `xy ∈ eulerExample7Domain`, the initial condition
`eulerExample5Init wangEulerGamma wangEulerHeat xy` has strictly positive density, pressure,
temperature, and total energy. -/
theorem eulerExample5Init_wangEuler_pos_on_eulerExample7Domain {xy : Fin 2 → ℝ}
    (hxy : xy ∈ eulerExample7Domain) :
    xy 0 ∈ Set.Icc 0 10 ∧ xy 1 ∈ Set.Icc 0 10 ∧
      0 < eulerDensity (eulerExample5Init wangEulerGamma wangEulerHeat xy) ∧
      0 < eulerPressure wangEulerGamma wangEulerHeat
        (eulerExample5Init wangEulerGamma wangEulerHeat xy) ∧
      0 < eulerTemperature wangEulerGamma wangEulerHeat
        (eulerExample5Init wangEulerGamma wangEulerHeat xy) ∧
      0 < eulerExample5Init wangEulerGamma wangEulerHeat xy 3 :=
  ⟨(mem_eulerExample7Domain_iff.mp hxy).1.1, (mem_eulerExample7Domain_iff.mp hxy).1.2,
    eulerDensity_eulerExample5Init_pos _ _ xy,
    eulerPressure_eulerExample5Init_pos wangEulerGamma_ne_one _ xy,
    eulerTemperature_eulerExample5Init_pos wangEulerGamma_ne_one _ xy,
    eulerExample5Init_wangEuler_energy_pos xy⟩

/-- **Normal slip-wall coordinate-rotation identity**: for any boundary normal angle `θ : ℝ` and
conservative state `U : Fin 5 → ℝ`, the reflective boundary condition
`cos θ * eulerVelX U + sin θ * eulerVelY U = 0` (`n · u = 0` for outward unit normal
`n = (cos θ, sin θ)`) holds if and only if `eulerVelX (stateRotMatrix θ *ᵥ U) = 0` (`û = 0` in the
local normal–tangent boundary frame). -/
theorem normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero (θ : ℝ) (U : Fin 5 → ℝ) :
    Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U = 0 ↔
      eulerVelX (stateRotMatrix θ *ᵥ U) = 0 := by
  rw [eulerVelX_stateRotMatrix]

/-- Dot-product form of `normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero` for outward unit normal
`![cos θ, sin θ]` and velocity vector `![eulerVelX U, eulerVelY U]`. -/
theorem dotProduct_normal_eulerVel_eq_zero_iff_rotated_eulerVelX_eq_zero (θ : ℝ) (U : Fin 5 → ℝ) :
    ![Real.cos θ, Real.sin θ] ⬝ᵥ ![eulerVelX U, eulerVelY U] = 0 ↔
      eulerVelX (stateRotMatrix θ *ᵥ U) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero θ U

/-- For any conservative state `U : Fin 5 → ℝ` with nonzero density `U 0 ≠ 0`, vanishing of the
rotated normal momentum `(stateRotMatrix θ *ᵥ U) 1 = 0` is equivalent to the normal slip-wall
velocity condition `cos θ * eulerVelX U + sin θ * eulerVelY U = 0`. -/
theorem rotated_momentumX_eq_zero_iff_normalVel_eq_zero (θ : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    (stateRotMatrix θ *ᵥ U) 1 = 0 ↔
      Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U = 0 := by
  rw [normalVel_eq_zero_iff_rotated_eulerVelX_eq_zero, eulerVelX_apply, stateRotMatrix_mulVec_zero,
    div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hρ⟩

/-- At the top horizontal boundary (`θ = π / 2`, outward normal `(0, 1)`), the rotated normal
velocity condition `eulerVelX (stateRotMatrix (π / 2) *ᵥ U) = 0` reduces to `eulerVelY U = 0`. -/
theorem rotated_eulerVelX_pi_div_two_eq_zero_iff (U : Fin 5 → ℝ) :
    eulerVelX (stateRotMatrix (Real.pi / 2) *ᵥ U) = 0 ↔ eulerVelY U = 0 := by
  rw [eulerVelX_stateRotMatrix, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add,
    one_mul]

/-- At the bottom horizontal boundary (`θ = -π / 2`, outward normal `(0, -1)`), the rotated normal
velocity condition `eulerVelX (stateRotMatrix (-π / 2) *ᵥ U) = 0` reduces to `eulerVelY U = 0`. -/
theorem rotated_eulerVelX_neg_pi_div_two_eq_zero_iff (U : Fin 5 → ℝ) :
    eulerVelX (stateRotMatrix (-Real.pi / 2) *ᵥ U) = 0 ↔ eulerVelY U = 0 := by
  rw [eulerVelX_stateRotMatrix, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
    Real.sin_pi_div_two, zero_mul, zero_add, neg_one_mul, neg_eq_zero]

end MultipleObstacleAndSlipWall

end Papers.arxiv_1908_01027
