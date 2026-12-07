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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_25545.InnovationDynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coplanar Actuator Authority, Reachable Sets, and Realized Command Feasibility

This module formalizes the static actuator-authority geometry, reachable force sets, realized
velocity-increment feasibility bounds, and matrix-gain Loewner trace attenuation from
`arXiv:2609.25545` under standard Lean axioms:

1. **Coplanar $120^\circ$ unit triad**: `IsCoplanarTriad120` in any real inner product space,
   zero sum $\sum_i \mathbf{d}_i = 0$, pairwise distance $\|\mathbf{d}_i - \mathbf{d}_j\| =
   \sqrt{3}$, tight-frame reconstruction and Parseval identities on `actuatorPlane`, and the
   concrete realization `stdCoplanarTriad` in `EuclideanSpace ℝ (Fin 3)`.
2. **Unipolar reachable set and baseline invariance**: `unipolarReachableSet` and invariance under
   common baseline thrust shifts $u_0$.
3. **Independent-deviation reachable hexagon $\mathcal{U}_a$**: `symmMargin`, `indepReachableSet`,
   inclusion in `unipolarReachableSet`, exact inner-product characterization, convex-hull equality
   with the six vertices $\pm 2a\mathbf{d}_i$ (and explicit image of the eight cube vertices
   $\{\pm a\}^3$), maximum norm $2a$, and exact inradius $\varrho = \sqrt{3}a = 2a\cos(\pi/6)$
   with sharpness.
4. **Constant-total-thrust reachable set $\mathcal{U}_a^0$**: `constThrustReachableSet`, exact
   inner-product characterization, maximum norm $\sqrt{3}a$, exact inradius $3a/2$ with sharpness,
   and strict separation $\mathcal{U}_a^0 \subsetneq \mathcal{U}_a$ for $a > 0$.
5. **Realized velocity command and matrix-gain attenuation**: `removedVelocityCommand`, expansion
   and link to `withinStepMixedInput` / `recoveryScaledInput`, sufficient in-plane velocity
   feasibility condition, and Loewner-order trace attenuation for matrix gains.

## Main declarations

- `Papers.arxiv_2609_25545.IsCoplanarTriad120`,
  `Papers.arxiv_2609_25545.actuatorPlane`,
  `Papers.arxiv_2609_25545.stdCoplanarTriad`,
  `Papers.arxiv_2609_25545.isCoplanarTriad120_stdCoplanarTriad`
- `Papers.arxiv_2609_25545.unipolarReachableSet`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.unipolarReachableSet_eq_shifted`
- `Papers.arxiv_2609_25545.symmMargin`,
  `Papers.arxiv_2609_25545.indepReachableSet`,
  `Papers.arxiv_2609_25545.indepInradius`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.mem_indepReachableSet_iff_inner`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.indepReachableSet_eq_convexHull`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.norm_le_of_mem_indepReachableSet`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.mem_indepReachableSet_of_norm_le`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.indepReachableSet_inradius_sharp`
- `Papers.arxiv_2609_25545.constThrustReachableSet`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.mem_constThrustReachableSet_iff_inner`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.norm_le_of_mem_constThrustReachableSet`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.mem_constThrustReachableSet_of_norm_le`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.constThrustReachableSet_inradius_sharp`,
  `Papers.arxiv_2609_25545.IsCoplanarTriad120.constThrustReachableSet_ssubset_indepReachableSet`
- `Papers.arxiv_2609_25545.removedVelocityCommand`,
  `Papers.arxiv_2609_25545.removedVelocityCommand_eq`,
  `IsCoplanarTriad120.removedVelocityCommand_sub_mem_smul_indepReachableSet`,
  `Papers.arxiv_2609_25545.trace_le_of_posSemidef_sub_matrixGain_conj`

## Source correspondence

- `\label{app:authority}`: all definitions and theorems in this module.

## Formalization Notes

None.
-/

public section

open Finset Matrix WithLp
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2609_25545

/-! ### Coplanar 120° unit triad and actuator plane -/

section CoplanarTriad

/-- A triple of coplanar unit vectors at pairwise $120^\circ$ angles in a real inner product space:
each vector has norm $1$ and distinct vectors have inner product $-1/2$. -/
def IsCoplanarTriad120 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Fin 3 → E) : Prop :=
  (∀ i, ‖d i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪d i, d j⟫_ℝ = -1 / 2

theorem isCoplanarTriad120_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    @IsCoplanarTriad120 E _ _ = fun d ↦
      (∀ i, ‖d i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪d i, d j⟫_ℝ = -1 / 2 := by rfl

theorem isCoplanarTriad120_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Fin 3 → E) :
    IsCoplanarTriad120 d ↔ (∀ i, ‖d i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪d i, d j⟫_ℝ = -1 / 2 := by rfl

/-- The actuator plane $\Pi = \mathrm{span}\{\mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3\}$ spanned by
the three thrust directions. -/
def actuatorPlane {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Fin 3 → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range d)

theorem actuatorPlane_def {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Fin 3 → E) :
    actuatorPlane d = Submodule.span ℝ (Set.range d) := by rfl

theorem mem_actuatorPlane_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Fin 3 → E) (v : E) :
    v ∈ actuatorPlane d ↔ ∃ c : Fin 3 → ℝ, v = ∑ i, c i • d i := by
  rw [actuatorPlane_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm

theorem mem_actuatorPlane_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : Fin 3 → E) (i : Fin 3) : d i ∈ actuatorPlane d := by
  rw [actuatorPlane_def]
  exact Submodule.subset_span ⟨i, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}

theorem IsCoplanarTriad120.norm_eq_one (hd : IsCoplanarTriad120 d) (i : Fin 3) : ‖d i‖ = 1 :=
  (isCoplanarTriad120_iff d).mp hd |>.1 i

theorem IsCoplanarTriad120.inner_ne (hd : IsCoplanarTriad120 d) {i j : Fin 3} (hij : i ≠ j) :
    ⟪d i, d j⟫_ℝ = -1 / 2 :=
  (isCoplanarTriad120_iff d).mp hd |>.2 i j hij

theorem IsCoplanarTriad120.inner_self (hd : IsCoplanarTriad120 d) (i : Fin 3) :
    ⟪d i, d i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hd.norm_eq_one i, one_pow]

/-- The three unit directions of a $120^\circ$ coplanar triad sum to zero. -/
theorem IsCoplanarTriad120.sum_eq_zero (hd : IsCoplanarTriad120 d) : ∑ i : Fin 3, d i = 0 := by
  have hsq : ‖∑ i : Fin 3, d i‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Fin.sum_univ_three]
    simp only [inner_add_left, inner_add_right, hd.inner_self,
      hd.inner_ne (by decide : (0 : Fin 3) ≠ 1), hd.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      hd.inner_ne (by decide : (1 : Fin 3) ≠ 0), hd.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      hd.inner_ne (by decide : (2 : Fin 3) ≠ 0), hd.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Inner products of any vector with the three triad directions sum to zero. -/
theorem IsCoplanarTriad120.sum_inner_eq_zero (hd : IsCoplanarTriad120 d) (v : E) :
    ∑ i : Fin 3, ⟪v, d i⟫_ℝ = 0 := by
  rw [← inner_sum, hd.sum_eq_zero, inner_zero_right]

/-- Any two distinct vectors in a $120^\circ$ unit triad are at distance $\sqrt{3}$. -/
theorem IsCoplanarTriad120.norm_sub_eq_sqrt_three (hd : IsCoplanarTriad120 d) {i j : Fin 3}
    (hij : i ≠ j) : ‖d i - d j‖ = √3 := by
  have hsq : ‖d i - d j‖ ^ 2 = 3 := by
    rw [norm_sub_sq_real, hd.norm_eq_one i, hd.norm_eq_one j, hd.inner_ne hij]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (d i - d j)), hsq]

/-- Adding a constant baseline to all three thrust coefficients leaves the net vector unchanged. -/
theorem IsCoplanarTriad120.sum_add_const_smul (hd : IsCoplanarTriad120 d) (u₀ : ℝ)
    (c : Fin 3 → ℝ) : ∑ i : Fin 3, (u₀ + c i) • d i = ∑ i : Fin 3, c i • d i := by
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, hd.sum_eq_zero, smul_zero, zero_add]

/-- Every vector in the actuator plane admits a zero-sum coefficient representation. -/
theorem IsCoplanarTriad120.mem_actuatorPlane_iff_exists_sum_zero (hd : IsCoplanarTriad120 d)
    (v : E) : v ∈ actuatorPlane d ↔ ∃ c : Fin 3 → ℝ, ∑ i, c i = 0 ∧ v = ∑ i, c i • d i := by
  constructor
  · intro hv
    obtain ⟨c, rfl⟩ := (mem_actuatorPlane_iff d v).mp hv
    let m : ℝ := (∑ i : Fin 3, c i) / 3
    refine ⟨fun i ↦ c i - m, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, m]; ring
    · have h : ∑ i : Fin 3, (m + (c i - m)) • d i = ∑ i : Fin 3, (c i - m) • d i :=
        hd.sum_add_const_smul m (fun i ↦ c i - m)
      simpa only [add_sub_cancel] using h
  · rintro ⟨c, -, rfl⟩
    exact (mem_actuatorPlane_iff d _).mpr ⟨c, rfl⟩

/-- Inner product of a triad combination with one triad direction. -/
theorem IsCoplanarTriad120.inner_sum_smul (hd : IsCoplanarTriad120 d) (c : Fin 3 → ℝ)
    (k : Fin 3) :
    ⟪∑ i : Fin 3, c i • d i, d k⟫_ℝ = (3 / 2 : ℝ) * c k - (1 / 2 : ℝ) * ∑ i : Fin 3, c i := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, hd.inner_self,
      hd.inner_ne (by decide : (0 : Fin 3) ≠ 1), hd.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      hd.inner_ne (by decide : (1 : Fin 3) ≠ 0), hd.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      hd.inner_ne (by decide : (2 : Fin 3) ≠ 0), hd.inner_ne (by decide : (2 : Fin 3) ≠ 1)] <;>
    ring

/-- Inner product of a triad combination with a difference of two triad directions depends only on
the corresponding coefficient difference. -/
theorem IsCoplanarTriad120.inner_sum_smul_sub (hd : IsCoplanarTriad120 d) (c : Fin 3 → ℝ)
    (i j : Fin 3) : ⟪∑ k : Fin 3, c k • d k, d i - d j⟫_ℝ = (3 / 2 : ℝ) * (c i - c j) := by
  rw [inner_sub_right, hd.inner_sum_smul c i, hd.inner_sum_smul c j]
  ring

/-- Zero-sum coefficients of an actuator-plane vector are uniquely recovered from its inner
products with the triad directions. -/
theorem IsCoplanarTriad120.coeff_eq_two_thirds_inner (hd : IsCoplanarTriad120 d) {c : Fin 3 → ℝ}
    {v : E} (hsum : ∑ i : Fin 3, c i = 0) (hv : v = ∑ i : Fin 3, c i • d i) (i : Fin 3) :
    c i = (2 / 3 : ℝ) * ⟪v, d i⟫_ℝ := by
  rw [hv, hd.inner_sum_smul c i, hsum]
  ring

/-- Tight-frame reconstruction on the actuator plane: every vector in `actuatorPlane d` is
reconstructed as $(2/3)\sum_i \langle v, \mathbf{d}_i \rangle \mathbf{d}_i$. -/
theorem IsCoplanarTriad120.eq_two_thirds_sum_inner_smul (hd : IsCoplanarTriad120 d) {v : E}
    (hv : v ∈ actuatorPlane d) : v = (2 / 3 : ℝ) • ∑ i : Fin 3, ⟪v, d i⟫_ℝ • d i := by
  obtain ⟨c, hsum, rfl⟩ := (hd.mem_actuatorPlane_iff_exists_sum_zero v).mp hv
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← hd.coeff_eq_two_thirds_inner hsum rfl i]

/-- Parseval identity for zero-sum triad combinations: $\|v\|^2 = (3/2)\sum_i c_i^2$. -/
theorem IsCoplanarTriad120.norm_sq_eq_three_halves_sum_sq (hd : IsCoplanarTriad120 d)
    {c : Fin 3 → ℝ} {v : E} (hsum : ∑ i : Fin 3, c i = 0) (hv : v = ∑ i : Fin 3, c i • d i) :
    ‖v‖ ^ 2 = (3 / 2 : ℝ) * ∑ i : Fin 3, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [hv]
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, hv, hd.inner_sum_smul c i, hsum]
  ring

/-- Dual Parseval identity on the actuator plane: $\|v\|^2 = (2/3)\sum_i \langle v, \mathbf{d}_i
\rangle^2$. -/
theorem IsCoplanarTriad120.norm_sq_eq_two_thirds_sum_inner_sq (hd : IsCoplanarTriad120 d) {v : E}
    (hv : v ∈ actuatorPlane d) : ‖v‖ ^ 2 = (2 / 3 : ℝ) * ∑ i : Fin 3, ⟪v, d i⟫_ℝ ^ 2 := by
  obtain ⟨c, hsum, rfl⟩ := (hd.mem_actuatorPlane_iff_exists_sum_zero v).mp hv
  rw [hd.norm_sq_eq_three_halves_sum_sq hsum rfl, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hd.coeff_eq_two_thirds_inner hsum rfl i]
  ring

/-- Concrete standard $120^\circ$ coplanar unit triad in $\mathbb{R}^3$:
$(1, 0, 0)$, $(-1/2, \sqrt{3}/2, 0)$, and $(-1/2, -\sqrt{3}/2, 0)$. -/
noncomputable def stdCoplanarTriad : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => toLp 2 ![1, 0, 0]
  | 1 => toLp 2 ![-1 / 2, √3 / 2, 0]
  | 2 => toLp 2 ![-1 / 2, -(√3 / 2), 0]

@[simp]
theorem stdCoplanarTriad_zero : stdCoplanarTriad 0 = toLp 2 ![1, 0, 0] := by rfl

@[simp]
theorem stdCoplanarTriad_one : stdCoplanarTriad 1 = toLp 2 ![-1 / 2, √3 / 2, 0] := by rfl

@[simp]
theorem stdCoplanarTriad_two : stdCoplanarTriad 2 = toLp 2 ![-1 / 2, -(√3 / 2), 0] := by rfl

/-- The standard triad in $\mathbb{R}^3$ satisfies `IsCoplanarTriad120`. -/
theorem isCoplanarTriad120_stdCoplanarTriad : IsCoplanarTriad120 stdCoplanarTriad := by
  rw [isCoplanarTriad120_iff]
  have hsq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hmul3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnormsq : ‖stdCoplanarTriad i‖ ^ 2 = 1 := by
      fin_cases i <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, stdCoplanarTriad] <;>
        nlinarith [hsq3]
    rw [← Real.sqrt_sq (norm_nonneg _), hnormsq, Real.sqrt_one]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]
    · exact absurd rfl hij
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]; nlinarith [hmul3]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, stdCoplanarTriad]; nlinarith [hmul3]
    · exact absurd rfl hij

end CoplanarTriad

/-! ### Unipolar reachable set and baseline invariance -/

section UnipolarReachable

/-- The unipolar reachable force set
$\{\sum_{i=1}^3 u_i \mathbf{d}_i : 0 \le u_i \le u_{\max}\}$. -/
def unipolarReachableSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (uMax : ℝ) : Set E :=
  {v : E | ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ uMax) ∧ v = ∑ i, u i • d i}

theorem unipolarReachableSet_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (uMax : ℝ) :
    unipolarReachableSet d uMax =
      {v : E | ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ uMax) ∧ v = ∑ i, u i • d i} := by rfl

theorem mem_unipolarReachableSet_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (uMax : ℝ) (v : E) :
    v ∈ unipolarReachableSet d uMax ↔
      ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ uMax) ∧ v = ∑ i, u i • d i := by rfl

/-- Shifting the actuator coordinates around any common baseline $u_0$ yields the exact same
unipolar reachable set. -/
theorem unipolarReachableSet_eq_shifted_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : Fin 3 → E) (u₀ uMax : ℝ) :
    {v : E | ∃ c : Fin 3 → ℝ, (∀ i, -u₀ ≤ c i ∧ c i ≤ uMax - u₀) ∧
        v = ∑ i, (u₀ + c i) • d i} = unipolarReachableSet d uMax := by
  ext v
  simp only [Set.mem_ofPred_eq, mem_unipolarReachableSet_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ u₀ + c i, fun i ↦ ?_, rfl⟩
    have ⟨h1, h2⟩ := hc i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ u i - u₀, fun i ↦ ?_, ?_⟩
    · have ⟨h1, h2⟩ := hu i
      exact ⟨by linarith, by linarith⟩
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_sub_cancel]

/-- Baseline invariance of the unipolar reachable set: for a $120^\circ$ coplanar triad, the
common baseline $u_0$ cancels identically, so deviations $c_i \in [-u_0, u_{\max} - u_0]$ generate
the exact unipolar reachable set independently of $u_0$. -/
theorem IsCoplanarTriad120.unipolarReachableSet_eq_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : Fin 3 → E} (hd : IsCoplanarTriad120 d) (u₀ uMax : ℝ) :
    {v : E | ∃ c : Fin 3 → ℝ, (∀ i, -u₀ ≤ c i ∧ c i ≤ uMax - u₀) ∧ v = ∑ i, c i • d i} =
      unipolarReachableSet d uMax := by
  rw [← unipolarReachableSet_eq_shifted_sum d u₀ uMax]
  ext v
  simp only [Set.mem_ofPred_eq, hd.sum_add_const_smul u₀]

end UnipolarReachable

/-! ### Independent-deviation reachable hexagon $\mathcal{U}_a$ -/

section IndepReachable

/-- Symmetric independent-deviation margin $a = \min(u_0, u_{\max} - u_0)$ about baseline $u_0$. -/
def symmMargin (u₀ uMax : ℝ) : ℝ := min u₀ (uMax - u₀)

theorem symmMargin_def : symmMargin = fun u₀ uMax ↦ min u₀ (uMax - u₀) := by rfl

@[simp, grind =]
theorem symmMargin_apply (u₀ uMax : ℝ) : symmMargin u₀ uMax = min u₀ (uMax - u₀) := by rfl

theorem symmMargin_nonneg {u₀ uMax : ℝ} (h0 : 0 ≤ u₀) (h1 : u₀ ≤ uMax) :
    0 ≤ symmMargin u₀ uMax := by
  rw [symmMargin_apply]
  exact le_min h0 (sub_nonneg.mpr h1)

/-- The independent-deviation reachable set
$\mathcal{U}_a = \{\sum_{i=1}^3 c_i \mathbf{d}_i : |c_i| \le a\}$. -/
def indepReachableSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) : Set E :=
  {v : E | ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ v = ∑ i, c i • d i}

theorem indepReachableSet_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) :
    indepReachableSet d a = {v : E | ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ v = ∑ i, c i • d i} := by
  rfl

theorem mem_indepReachableSet_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) (v : E) :
    v ∈ indepReachableSet d a ↔ ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ v = ∑ i, c i • d i := by rfl

/-- The inradius $\varrho(a) = \sqrt{3} a$ of the independent-deviation reachable hexagon
$\mathcal{U}_a$ within the actuator plane. -/
noncomputable def indepInradius (a : ℝ) : ℝ := √3 * a

theorem indepInradius_def : indepInradius = fun a ↦ √3 * a := by rfl

@[simp, grind =]
theorem indepInradius_apply (a : ℝ) : indepInradius a = √3 * a := by rfl

/-- Trigonometric form of the hexagonal inradius: $\sqrt{3}a = 2a\cos(\pi/6)$. -/
theorem indepInradius_eq_two_mul_cos (a : ℝ) :
    indepInradius a = 2 * a * Real.cos (Real.pi / 6) := by
  rw [indepInradius_apply, Real.cos_pi_div_six]
  ring

theorem indepReachableSet_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Fin 3 → E) :
    indepReachableSet d 0 = {0} := by
  ext v
  rw [mem_indepReachableSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc0 : ∀ i, c i = 0 := fun i ↦ abs_nonpos_iff.mp (hc i)
    simp [hc0]
  · rintro rfl
    exact ⟨0, fun _ ↦ by simp, by simp⟩

theorem neg_mem_indepReachableSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : Fin 3 → E} {a : ℝ} {v : E} (hv : v ∈ indepReachableSet d a) :
    -v ∈ indepReachableSet d a := by
  obtain ⟨c, hc, rfl⟩ := (mem_indepReachableSet_iff d a v).mp hv
  refine (mem_indepReachableSet_iff d a _).mpr ⟨fun i ↦ -c i, fun i ↦ ?_, ?_⟩
  · simpa only [abs_neg] using hc i
  · simp [neg_smul]

theorem neg_mem_indepReachableSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : Fin 3 → E} {a : ℝ} {v : E} :
    -v ∈ indepReachableSet d a ↔ v ∈ indepReachableSet d a :=
  ⟨fun h ↦ neg_neg v ▸ neg_mem_indepReachableSet h, neg_mem_indepReachableSet⟩

theorem convex_indepReachableSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) : Convex ℝ (indepReachableSet d a) := by
  intro x hx y hy t s ht hs hts
  obtain ⟨cx, hcx, rfl⟩ := (mem_indepReachableSet_iff d a x).mp hx
  obtain ⟨cy, hcy, rfl⟩ := (mem_indepReachableSet_iff d a y).mp hy
  refine (mem_indepReachableSet_iff d a _).mpr
    ⟨fun i ↦ t * cx i + s * cy i, fun i ↦ ?_, ?_⟩
  · calc
      |t * cx i + s * cy i| ≤ |t * cx i| + |s * cy i| := abs_add_le _ _
      _ = t * |cx i| + s * |cy i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
      _ ≤ t * a + s * a :=
        add_le_add (mul_le_mul_of_nonneg_left (hcx i) ht) (mul_le_mul_of_nonneg_left (hcy i) hs)
      _ = a := by rw [← add_mul, hts, one_mul]
  · simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, smul_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}

/-- Independent symmetric deviations of size `symmMargin u₀ uMax` stay inside the unipolar
reachable set. -/
theorem IsCoplanarTriad120.indepReachableSet_subset_unipolarReachableSet
    (hd : IsCoplanarTriad120 d) (u₀ uMax : ℝ) :
    indepReachableSet d (symmMargin u₀ uMax) ⊆ unipolarReachableSet d uMax := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := (mem_indepReachableSet_iff d _ v).mp hv
  rw [← hd.unipolarReachableSet_eq_shifted u₀ uMax]
  refine ⟨c, fun i ↦ ?_, rfl⟩
  have ⟨hl, hr⟩ := abs_le.mp (hc i)
  have hmin1 : symmMargin u₀ uMax ≤ u₀ := min_le_left _ _
  have hmin2 : symmMargin u₀ uMax ≤ uMax - u₀ := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- Exact inner-product characterization of the independent-deviation reachable set
$\mathcal{U}_a$: a vector lies in $\mathcal{U}_a$ if and only if it belongs to the actuator plane
and satisfies $|\langle v, \mathbf{d}_i - \mathbf{d}_j \rangle| \le 3a$ for all $i, j$. -/
theorem IsCoplanarTriad120.mem_indepReachableSet_iff_inner (hd : IsCoplanarTriad120 d)
    {a : ℝ} {v : E} :
    v ∈ indepReachableSet d a ↔
      v ∈ actuatorPlane d ∧ ∀ i j : Fin 3, |⟪v, d i - d j⟫_ℝ| ≤ 3 * a := by
  constructor
  · intro hv
    obtain ⟨c, hc, rfl⟩ := (mem_indepReachableSet_iff d a v).mp hv
    refine ⟨(mem_actuatorPlane_iff d _).mpr ⟨c, rfl⟩, fun i j ↦ ?_⟩
    rw [hd.inner_sum_smul_sub c i j, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hdiff : |c i - c j| ≤ 2 * a := by
      calc |c i - c j| ≤ |c i| + |c j| := abs_sub _ _
        _ ≤ a + a := add_le_add (hc i) (hc j)
        _ = 2 * a := by ring
    linarith
  · rintro ⟨hv, hinner⟩
    obtain ⟨c₀, -, rfl⟩ := (hd.mem_actuatorPlane_iff_exists_sum_zero v).mp hv
    have hdiff : ∀ i j : Fin 3, |c₀ i - c₀ j| ≤ 2 * a := fun i j ↦ by
      have h := hinner i j
      rw [hd.inner_sum_smul_sub c₀ i j, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
      linarith
    let M : ℝ := max (c₀ 0) (max (c₀ 1) (c₀ 2))
    let m : ℝ := min (c₀ 0) (min (c₀ 1) (c₀ 2))
    let s : ℝ := (M + m) / 2
    have hMle : ∀ k : Fin 3, c₀ k ≤ M := fun k ↦ by
      fin_cases k
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hmle : ∀ k : Fin 3, m ≤ c₀ k := fun k ↦ by
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hMm : M - m ≤ 2 * a := by
      have hsub : ∀ i j : Fin 3, c₀ i - c₀ j ≤ 2 * a := fun i j ↦ (le_abs_self _).trans (hdiff i j)
      have h01 := hsub 0 1; have h02 := hsub 0 2; have h10 := hsub 1 0
      have h12 := hsub 1 2; have h20 := hsub 2 0; have h21 := hsub 2 1
      have h00 := hsub 0 0; have h11 := hsub 1 1; have h22 := hsub 2 2
      simp only [M, m]
      rcases max_choice (c₀ 1) (c₀ 2) with h1 | h1 <;> rw [h1] <;>
        rcases max_choice (c₀ 0) _ with h2 | h2 <;> rw [h2] <;>
        rcases min_choice (c₀ 1) (c₀ 2) with h3 | h3 <;> rw [h3] <;>
        rcases min_choice (c₀ 0) _ with h4 | h4 <;> rw [h4] <;> linarith
    refine (mem_indepReachableSet_iff d a _).mpr ⟨fun k ↦ c₀ k - s, fun k ↦ ?_, ?_⟩
    · dsimp only [s]
      rw [abs_le]
      have hk1 := hmle k; have hk2 := hMle k
      exact ⟨by linarith, by linarith⟩
    · have hshift := hd.sum_add_const_smul s (fun k ↦ c₀ k - s)
      simpa only [add_sub_cancel] using hshift

private lemma triad_signed_vertex_sum (hd : IsCoplanarTriad120 d) (a : ℝ) (i : Fin 3) (s : Bool) :
    ∑ j : Fin 3, (if j = i then (if s then a else -a) else (if s then -a else a)) • d j =
      (if s then 2 * a else -(2 * a)) • d i := by
  have hsum : d 0 + d 1 + d 2 = 0 := by simpa [Fin.sum_univ_three] using hd.sum_eq_zero
  have hd0 : d 0 = -(d 1 + d 2) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum)
  have hd1 : d 1 = -(d 0 + d 2) := eq_neg_of_add_eq_zero_left (by
    calc d 1 + (d 0 + d 2) = d 0 + d 1 + d 2 := by abel
      _ = 0 := hsum)
  have hd2 : d 2 = -(d 0 + d 1) := eq_neg_of_add_eq_zero_right hsum
  fin_cases i <;> cases s <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, Bool.false_eq_true, ↓reduceIte, neg_smul]
  · rw [hd0]; module
  · rw [hd0]; module
  · rw [hd1]; module
  · rw [hd1]; module
  · rw [hd2]; module
  · rw [hd2]; module

/-- Each of the eight cube corners $\{\pm a\}^3$ maps under $\sum_i c_i \mathbf{d}_i$ either to
$0$ (for the two constant sign patterns) or to one of the six hexagonal vertices
$\pm 2a\mathbf{d}_i$. -/
theorem IsCoplanarTriad120.cube_corner_image (hd : IsCoplanarTriad120 d) (a : ℝ)
    (b : Fin 3 → Bool) :
    let v := ∑ i : Fin 3, (if b i then a else -a) • d i
    v = 0 ∨ ∃ (i : Fin 3) (s : Bool), v = (if s then 2 * a else -(2 * a)) • d i := by
  intro v
  have hsum : d 0 + d 1 + d 2 = 0 := by simpa [Fin.sum_univ_three] using hd.sum_eq_zero
  have hv : v = (if b 0 then a else -a) • d 0 + (if b 1 then a else -a) • d 1 +
      (if b 2 then a else -a) • d 2 := by
    simp [v, Fin.sum_univ_three]
  rw [hv]
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
  · left
    calc (-a) • d 0 + (-a) • d 1 + (-a) • d 2 = (-a) • (d 0 + d 1 + d 2) := by module
      _ = 0 := by rw [hsum, smul_zero]
  · right; refine ⟨2, true, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 2 true
  · right; refine ⟨1, true, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 1 true
  · right; refine ⟨0, false, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 0 false
  · right; refine ⟨0, true, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 0 true
  · right; refine ⟨1, false, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 1 false
  · right; refine ⟨2, false, ?_⟩
    simpa [Fin.sum_univ_three] using triad_signed_vertex_sum hd a 2 false
  · left
    calc a • d 0 + a • d 1 + a • d 2 = a • (d 0 + d 1 + d 2) := by module
      _ = 0 := by rw [hsum, smul_zero]

/-- For $a \ge 0$, the independent-deviation reachable set $\mathcal{U}_a$ equals the convex hull
of the six vertices $\pm 2a\mathbf{d}_i$. -/
theorem IsCoplanarTriad120.indepReachableSet_eq_convexHull (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) :
    indepReachableSet d a =
      convexHull ℝ {v : E | ∃ (i : Fin 3) (s : Bool),
        v = (if s then 2 * a else -(2 * a)) • d i} := by
  let V : Set E := {v : E | ∃ (i : Fin 3) (s : Bool), v = (if s then 2 * a else -(2 * a)) • d i}
  apply Set.Subset.antisymm
  · intro v hv
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [indepReachableSet_zero] at hv
      rw [Set.mem_singleton_iff.mp hv]
      exact subset_convexHull ℝ V ⟨0, true, by simp⟩
    · obtain ⟨c, hc, rfl⟩ := (mem_indepReachableSet_iff d a v).mp hv
      have h0mem : (0 : E) ∈ convexHull ℝ V := by
        have hpos : (2 * a) • d 0 ∈ convexHull ℝ V :=
          subset_convexHull ℝ V ⟨0, true, by simp⟩
        have hneg : (-(2 * a)) • d 0 ∈ convexHull ℝ V :=
          subset_convexHull ℝ V ⟨0, false, by simp⟩
        have hcomb := (convex_convexHull ℝ V) hpos hneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        convert hcomb using 1
        module
      let p : Fin 3 → ℝ := fun i ↦ (a + c i) / (2 * a)
      let q : Fin 3 → Bool → ℝ := fun i b ↦ if b then p i else 1 - p i
      let w : (Bool × Bool × Bool) → ℝ := fun b ↦ q 0 b.1 * q 1 b.2.1 * q 2 b.2.2
      let coeff : (Bool × Bool × Bool) → Fin 3 → ℝ := fun b i ↦
        match i with
        | 0 => if b.1 then a else -a
        | 1 => if b.2.1 then a else -a
        | 2 => if b.2.2 then a else -a
      let img : (Bool × Bool × Bool) → E := fun b ↦ ∑ i : Fin 3, coeff b i • d i
      have hq_nonneg : ∀ i b, 0 ≤ q i b := fun i b ↦ by
        have ⟨hl, hr⟩ := abs_le.mp (hc i)
        cases b <;> simp only [q, p, ↓reduceIte, Bool.false_eq_true]
        · rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        · exact div_nonneg (by linarith) (by linarith)
      have hw_nonneg : ∀ b ∈ (Finset.univ : Finset (Bool × Bool × Bool)), 0 ≤ w b :=
        fun b _ ↦ mul_nonneg (mul_nonneg (hq_nonneg 0 b.1) (hq_nonneg 1 b.2.1)) (hq_nonneg 2 b.2.2)
      have hw_sum : ∑ b : Bool × Bool × Bool, w b = 1 := by
        simp only [w, Fintype.sum_prod_type, Fintype.sum_bool, q, ↓reduceIte, Bool.false_eq_true]
        ring
      have hcoord : ∀ i : Fin 3, ∑ b : Bool × Bool × Bool, w b * coeff b i = c i := fun i ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w, coeff, Fintype.sum_prod_type,
            Fintype.sum_bool, q, p, ↓reduceIte, Bool.false_eq_true] <;>
          field_simp [ha_pos.ne'] <;>
          ring
      have himg_eq : ∑ b : Bool × Bool × Bool, w b • img b = ∑ i : Fin 3, c i • d i := by
        simp only [img, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul, hcoord i]
      have himg_mem : ∀ b ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
          img b ∈ convexHull ℝ V := fun b _ ↦ by
        let fb : Fin 3 → Bool
          | 0 => b.1
          | 1 => b.2.1
          | 2 => b.2.2
        have hfb : img b = ∑ i : Fin 3, (if fb i then a else -a) • d i := by
          simp [img, coeff, fb, Fin.sum_univ_three]
        rw [hfb]
        rcases hd.cube_corner_image a fb with hzero | ⟨i, s, hvert⟩
        · rw [hzero]; exact h0mem
        · rw [hvert]; exact subset_convexHull ℝ V ⟨i, s, rfl⟩
      rw [← himg_eq]
      exact (convex_convexHull ℝ V).sum_mem hw_nonneg hw_sum himg_mem
  · refine convexHull_min ?_ (convex_indepReachableSet d a)
    rintro v ⟨i, s, rfl⟩
    refine (mem_indepReachableSet_iff d a _).mpr
      ⟨fun j ↦ if j = i then (if s then a else -a) else (if s then -a else a), fun j ↦ ?_,
        (triad_signed_vertex_sum hd a i s).symm⟩
    by_cases hji : j = i <;> cases s <;> simp [hji, abs_of_nonneg ha]

/-- Each positive vertex $2a\mathbf{d}_i$ lies in $\mathcal{U}_a$ for $a \ge 0$. -/
theorem IsCoplanarTriad120.two_mul_smul_mem_indepReachableSet (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) : (2 * a) • d i ∈ indepReachableSet d a := by
  rw [hd.indepReachableSet_eq_convexHull ha]
  exact subset_convexHull ℝ _ ⟨i, true, by simp⟩

/-- Each vertex $2a\mathbf{d}_i$ achieves norm $2a$ for $a \ge 0$. -/
theorem IsCoplanarTriad120.norm_two_mul_smul (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) : ‖(2 * a) • d i‖ = 2 * a := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith), hd.norm_eq_one i, mul_one]

/-- Maximum norm on the independent-deviation reachable hexagon: every $v \in \mathcal{U}_a$
satisfies $\|v\| \le 2a$ for $a \ge 0$. -/
theorem IsCoplanarTriad120.norm_le_of_mem_indepReachableSet (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) {v : E} (hv : v ∈ indepReachableSet d a) : ‖v‖ ≤ 2 * a := by
  rw [hd.indepReachableSet_eq_convexHull ha] at hv
  have hsub : convexHull ℝ {u : E | ∃ (i : Fin 3) (s : Bool),
      u = (if s then 2 * a else -(2 * a)) • d i} ⊆ Metric.closedBall (0 : E) (2 * a) := by
    refine convexHull_min ?_ (convex_closedBall (0 : E) (2 * a))
    rintro u ⟨i, s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hd.norm_eq_one i, mul_one]
    cases s <;> simp [Real.norm_eq_abs, abs_of_nonneg ha]
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hv

/-- Inscribed disk of $\mathcal{U}_a$: every vector in `actuatorPlane d` with norm at most
$\sqrt{3}a$ lies in $\mathcal{U}_a$. -/
theorem IsCoplanarTriad120.mem_indepReachableSet_of_norm_le (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) {v : E} (hv : v ∈ actuatorPlane d) (hnorm : ‖v‖ ≤ √3 * a) :
    v ∈ indepReachableSet d a := by
  rw [hd.mem_indepReachableSet_iff_inner]
  refine ⟨hv, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, inner_zero_right, abs_zero]
    linarith
  · calc |⟪v, d i - d j⟫_ℝ| ≤ ‖v‖ * ‖d i - d j‖ := abs_real_inner_le_norm v (d i - d j)
      _ = ‖v‖ * √3 := by rw [hd.norm_sub_eq_sqrt_three hij]
      _ ≤ (√3 * a) * √3 := by gcongr
      _ = (√3 * √3) * a := by ring
      _ = 3 * a := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Sharpness of the inradius $\sqrt{3}a$ of $\mathcal{U}_a$: for every $r > \sqrt{3}a$, the
in-plane vector $(r / \sqrt{3})(\mathbf{d}_1 - \mathbf{d}_2)$ has norm $r$ and lies outside
$\mathcal{U}_a$. -/
theorem IsCoplanarTriad120.indepReachableSet_inradius_sharp (hd : IsCoplanarTriad120 d)
    {a r : ℝ} (ha : 0 ≤ a) (hr : √3 * a < r) :
    (r / √3) • (d 1 - d 2) ∈ actuatorPlane d ∧
      ‖(r / √3) • (d 1 - d 2)‖ = r ∧
      (r / √3) • (d 1 - d 2) ∉ indepReachableSet d a := by
  have hsqrt_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r := lt_of_le_of_lt (mul_nonneg hsqrt_pos.le ha) hr
  have hne : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_actuatorPlane_self d 1)
    (mem_actuatorPlane_self d 2)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hsqrt_pos.le),
      hd.norm_sub_eq_sqrt_three hne, div_mul_cancel₀ _ hsqrt_pos.ne']
  · intro hmem
    have hinner := ((hd.mem_indepReachableSet_iff_inner).mp hmem).2 1 2
    have hval : ⟪(r / √3) • (d 1 - d 2), d 1 - d 2⟫_ℝ = √3 * r := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hd.norm_sub_eq_sqrt_three hne, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      field_simp [hsqrt_pos.ne']
      nlinarith [h3]
    rw [hval, abs_of_pos (mul_pos hsqrt_pos hr_pos)] at hinner
    have hgt : 3 * a < √3 * r := by
      calc 3 * a = (√3 * √3) * a := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        _ = √3 * (√3 * a) := by ring
        _ < √3 * r := mul_lt_mul_of_pos_left hr hsqrt_pos
    linarith

end IndepReachable

/-! ### Constant-total-thrust reachable set $\mathcal{U}_a^0$ -/

section ConstThrustReachable

/-- The constant-total-thrust reachable set
$\mathcal{U}_a^0 = \{\sum_{i=1}^3 c_i \mathbf{d}_i : |c_i| \le a,\ \sum_i c_i = 0\}$. -/
def constThrustReachableSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) : Set E :=
  {v : E | ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ ∑ i, c i = 0 ∧ v = ∑ i, c i • d i}

theorem constThrustReachableSet_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) :
    constThrustReachableSet d a =
      {v : E | ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ ∑ i, c i = 0 ∧ v = ∑ i, c i • d i} := by rfl

theorem mem_constThrustReachableSet_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : Fin 3 → E) (a : ℝ) (v : E) :
    v ∈ constThrustReachableSet d a ↔
      ∃ c : Fin 3 → ℝ, (∀ i, |c i| ≤ a) ∧ ∑ i, c i = 0 ∧ v = ∑ i, c i • d i := by rfl

theorem constThrustReachableSet_subset_indepReachableSet {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (d : Fin 3 → E) (a : ℝ) :
    constThrustReachableSet d a ⊆ indepReachableSet d a := by
  rintro v ⟨c, hc, -, hv⟩
  exact ⟨c, hc, hv⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}

/-- Exact inner-product characterization of the constant-total-thrust reachable set
$\mathcal{U}_a^0$: a vector lies in $\mathcal{U}_a^0$ if and only if it belongs to the actuator
plane and satisfies $|\langle v, \mathbf{d}_i \rangle| \le (3/2)a$ for all $i$. -/
theorem IsCoplanarTriad120.mem_constThrustReachableSet_iff_inner (hd : IsCoplanarTriad120 d)
    {a : ℝ} {v : E} :
    v ∈ constThrustReachableSet d a ↔
      v ∈ actuatorPlane d ∧ ∀ i : Fin 3, |⟪v, d i⟫_ℝ| ≤ (3 / 2 : ℝ) * a := by
  constructor
  · intro hv
    obtain ⟨c, hc, hsum, rfl⟩ := (mem_constThrustReachableSet_iff d a v).mp hv
    refine ⟨(mem_actuatorPlane_iff d _).mpr ⟨c, rfl⟩, fun i ↦ ?_⟩
    rw [hd.inner_sum_smul c i, hsum, mul_zero, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith [hc i]
  · rintro ⟨hv, hinner⟩
    refine (mem_constThrustReachableSet_iff d a v).mpr
      ⟨fun i ↦ (2 / 3 : ℝ) * ⟪v, d i⟫_ℝ, fun i ↦ ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith [hinner i]
    · rw [← Finset.mul_sum, hd.sum_inner_eq_zero v, mul_zero]
    · conv_lhs => rw [hd.eq_two_thirds_sum_inner_smul hv]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]

/-- Maximum norm on the constant-total-thrust reachable set: every $v \in \mathcal{U}_a^0$
satisfies $\|v\| \le \sqrt{3}a$ for $a \ge 0$. -/
theorem IsCoplanarTriad120.norm_le_of_mem_constThrustReachableSet (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) {v : E} (hv : v ∈ constThrustReachableSet d a) : ‖v‖ ≤ √3 * a := by
  obtain ⟨c, hc, hsum, rfl⟩ := (mem_constThrustReachableSet_iff d a v).mp hv
  have hsum3 : c 0 + c 1 + c 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
  have h0 := abs_le.mp (hc 0)
  have h1 := abs_le.mp (hc 1)
  have h2 := abs_le.mp (hc 2)
  have hsq_sum : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 2 * a ^ 2 := by
    rcases le_total 0 (c 0) with hx | hx <;>
      rcases le_total 0 (c 1) with hy | hy <;>
      rcases le_total 0 (c 2) with hz | hz <;>
      nlinarith
  have hnorm_sq : ‖∑ i : Fin 3, c i • d i‖ ^ 2 ≤ (√3 * a) ^ 2 := by
    rw [hd.norm_sq_eq_three_halves_sum_sq hsum rfl, Fin.sum_univ_three, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hrhs : 0 ≤ √3 * a := mul_nonneg (Real.sqrt_nonneg 3) ha
  nlinarith [norm_nonneg (∑ i : Fin 3, c i • d i)]

/-- Vertex attainment for $\mathcal{U}_a^0$: for $i \ne j$ and $a \ge 0$, the vector
$a(\mathbf{d}_i - \mathbf{d}_j)$ lies in $\mathcal{U}_a^0$ and achieves the maximum norm
$\sqrt{3}a$. -/
theorem IsCoplanarTriad120.smul_sub_mem_constThrustReachableSet (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 ≤ a) {i j : Fin 3} (hij : i ≠ j) :
    a • (d i - d j) ∈ constThrustReachableSet d a ∧ ‖a • (d i - d j)‖ = √3 * a := by
  refine ⟨?_, ?_⟩
  · refine (mem_constThrustReachableSet_iff d a _).mpr
      ⟨fun k ↦ if k = i then a else if k = j then -a else 0, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp [abs_of_nonneg ha, ha]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        simp [Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        (simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]; module)
  · rw [norm_smul, Real.norm_of_nonneg ha, hd.norm_sub_eq_sqrt_three hij, mul_comm]

/-- Inscribed disk of $\mathcal{U}_a^0$: every vector in `actuatorPlane d` with norm at most
$(3/2)a$ lies in $\mathcal{U}_a^0$. -/
theorem IsCoplanarTriad120.mem_constThrustReachableSet_of_norm_le (hd : IsCoplanarTriad120 d)
    {a : ℝ} {v : E} (hv : v ∈ actuatorPlane d) (hnorm : ‖v‖ ≤ (3 / 2 : ℝ) * a) :
    v ∈ constThrustReachableSet d a := by
  rw [hd.mem_constThrustReachableSet_iff_inner]
  refine ⟨hv, fun i ↦ ?_⟩
  calc |⟪v, d i⟫_ℝ| ≤ ‖v‖ * ‖d i‖ := abs_real_inner_le_norm v (d i)
    _ = ‖v‖ := by rw [hd.norm_eq_one i, mul_one]
    _ ≤ (3 / 2 : ℝ) * a := hnorm

/-- Sharpness of the inradius $(3/2)a$ of $\mathcal{U}_a^0$: for every $r > (3/2)a$, the in-plane
vector $r\mathbf{d}_0$ has norm $r$ and lies outside $\mathcal{U}_a^0$. -/
theorem IsCoplanarTriad120.constThrustReachableSet_inradius_sharp (hd : IsCoplanarTriad120 d)
    {a r : ℝ} (ha : 0 ≤ a) (hr : (3 / 2 : ℝ) * a < r) :
    r • d 0 ∈ actuatorPlane d ∧ ‖r • d 0‖ = r ∧ r • d 0 ∉ constThrustReachableSet d a := by
  have hr_pos : 0 < r := by linarith
  refine ⟨Submodule.smul_mem _ _ (mem_actuatorPlane_self d 0), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hd.norm_eq_one 0, mul_one]
  · intro hmem
    have hinner := ((hd.mem_constThrustReachableSet_iff_inner).mp hmem).2 0
    rw [inner_smul_left, RCLike.conj_to_real, hd.inner_self 0, mul_one, abs_of_pos hr_pos] at hinner
    linarith

/-- Strict separation of the two reachable sets: for $a > 0$, the vertex $2a\mathbf{d}_0$ belongs
to $\mathcal{U}_a \setminus \mathcal{U}_a^0$. -/
theorem IsCoplanarTriad120.two_mul_smul_mem_indep_diff_constThrust (hd : IsCoplanarTriad120 d)
    {a : ℝ} (ha : 0 < a) :
    (2 * a) • d 0 ∈ indepReachableSet d a \ constThrustReachableSet d a :=
  ⟨hd.two_mul_smul_mem_indepReachableSet ha.le 0,
    (hd.constThrustReachableSet_inradius_sharp ha.le (by linarith : (3 / 2 : ℝ) * a < 2 * a)).2.2⟩

/-- For $a > 0$, the constant-total-thrust reachable set is a strict subset of the
independent-deviation reachable hexagon. -/
theorem IsCoplanarTriad120.constThrustReachableSet_ssubset_indepReachableSet
    (hd : IsCoplanarTriad120 d) {a : ℝ} (ha : 0 < a) :
    constThrustReachableSet d a ⊂ indepReachableSet d a :=
  Set.ssubset_iff_exists.mpr
    ⟨constThrustReachableSet_subset_indepReachableSet d a,
      ⟨(2 * a) • d 0, hd.two_mul_smul_mem_indep_diff_constThrust ha⟩⟩

end ConstThrustReachable

/-! ### Realized velocity-increment command feasibility and matrix-gain trace attenuation -/

section RealizedCommandAndMatrixGain

/-- The velocity increment removed by the two-stage linear correction law:
$\mathbf{a} = \boldsymbol{\zeta} - (1 - K)\big((1 - \lambda)\boldsymbol{\zeta} +
\lambda\boldsymbol{\nu}\big)$. -/
def removedVelocityCommand {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K lam : ℝ) (ζ ν : E) : E :=
  ζ - (1 - K) • ((1 - lam) • ζ + lam • ν)

theorem removedVelocityCommand_def {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @removedVelocityCommand E _ _ = fun K lam ζ ν ↦ ζ - (1 - K) • ((1 - lam) • ζ + lam • ν) := by
  rfl

@[simp, grind =]
theorem removedVelocityCommand_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K lam : ℝ) (ζ ν : E) :
    removedVelocityCommand K lam ζ ν = ζ - (1 - K) • ((1 - lam) • ζ + lam • ν) := by rfl

/-- Pointwise bridge between `removedVelocityCommand` and the stochastic correction stages
`withinStepMixedInput` and `recoveryScaledInput`. -/
theorem removedVelocityCommand_eq_sub_recoveryScaledInput {E Ω : Type*} [AddCommGroup E]
    [Module ℝ E] (K : Ω → ℝ) (lam : ℝ) (ζ ν : Ω → E) (ω : Ω) :
    removedVelocityCommand (K ω) lam (ζ ω) (ν ω) =
      ζ ω - recoveryScaledInput K (withinStepMixedInput lam ζ ν) ω := by
  simp [removedVelocityCommand_apply, recoveryScaledInput_apply, withinStepMixedInput_apply]

/-- Exact linear expansion of the removed velocity increment:
$\mathbf{a} = (\lambda + K(1 - \lambda))\boldsymbol{\zeta} - (1 - K)\lambda\boldsymbol{\nu}$. -/
theorem removedVelocityCommand_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K lam : ℝ) (ζ ν : E) :
    removedVelocityCommand K lam ζ ν =
      (lam + K * (1 - lam)) • ζ - ((1 - K) * lam) • ν := by
  rw [removedVelocityCommand_apply]
  module

/-- Triangle-inequality norm bound for the net realized velocity increment
$\mathbf{a} - \mathbf{b}$ when $K, \lambda \in [0, 1]$. -/
theorem norm_removedVelocityCommand_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K lam : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ζ ν b : E) :
    ‖removedVelocityCommand K lam ζ ν - b‖ ≤
      (lam + K * (1 - lam)) * ‖ζ‖ + (1 - K) * lam * ‖ν‖ + ‖b‖ := by
  have hc1 : 0 ≤ lam + K * (1 - lam) := add_nonneg hlam0 (mul_nonneg hK0 (sub_nonneg.mpr hlam1))
  have hc2 : 0 ≤ (1 - K) * lam := mul_nonneg (sub_nonneg.mpr hK1) hlam0
  rw [removedVelocityCommand_eq]
  calc ‖(lam + K * (1 - lam)) • ζ - ((1 - K) * lam) • ν - b‖
      ≤ ‖(lam + K * (1 - lam)) • ζ - ((1 - K) * lam) • ν‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ (‖(lam + K * (1 - lam)) • ζ‖ + ‖((1 - K) * lam) • ν‖) + ‖b‖ := by
      gcongr; exact norm_sub_le _ _
    _ = (lam + K * (1 - lam)) * ‖ζ‖ + (1 - K) * lam * ‖ν‖ + ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2]

/-- Sufficient feasibility condition for the realized velocity increment $\mathbf{a} - \mathbf{b}$
to lie in the scaled reachable hexagon $(\Delta t / m)\mathcal{U}_a$. -/
theorem IsCoplanarTriad120.removedVelocityCommand_sub_mem_smul_indepReachableSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}
    (hd : IsCoplanarTriad120 d) {Δt m a K lam : ℝ}
    (hΔt : 0 < Δt) (hm : 0 < m) (ha : 0 ≤ a)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {ζ ν b : E}
    (hplane : removedVelocityCommand K lam ζ ν - b ∈ actuatorPlane d)
    (hbound : (lam + K * (1 - lam)) * ‖ζ‖ + (1 - K) * lam * ‖ν‖ + ‖b‖ ≤
      (Δt / m) * (√3 * a)) :
    removedVelocityCommand K lam ζ ν - b ∈ (Δt / m) • indepReachableSet d a := by
  have hs_pos : 0 < Δt / m := div_pos hΔt hm
  let w : E := (Δt / m)⁻¹ • (removedVelocityCommand K lam ζ ν - b)
  have hw_plane : w ∈ actuatorPlane d := Submodule.smul_mem _ _ hplane
  have hw_norm : ‖w‖ ≤ √3 * a := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    have hnorm := (norm_removedVelocityCommand_sub_le hK0 hK1 hlam0 hlam1 ζ ν b).trans hbound
    calc (Δt / m)⁻¹ * ‖removedVelocityCommand K lam ζ ν - b‖
        ≤ (Δt / m)⁻¹ * ((Δt / m) * (√3 * a)) := by gcongr
      _ = √3 * a := inv_mul_cancel_left₀ hs_pos.ne' _
  have hw_mem : w ∈ indepReachableSet d a :=
    hd.mem_indepReachableSet_of_norm_le ha hw_plane hw_norm
  refine ⟨w, hw_mem, ?_⟩
  change (Δt / m) • ((Δt / m)⁻¹ • (removedVelocityCommand K lam ζ ν - b)) = _
  rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]

/-- Symmetry of the scaled independent-deviation reachable set: $\mathbf{b} - \mathbf{a} \in
(\Delta t / m)\mathcal{U}_a$ if and only if $\mathbf{a} - \mathbf{b} \in
(\Delta t / m)\mathcal{U}_a$. -/
theorem sub_mem_smul_indepReachableSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : Fin 3 → E) (s a : ℝ) (x y : E) :
    y - x ∈ s • indepReachableSet d a ↔ x - y ∈ s • indepReachableSet d a := by
  constructor <;> rintro ⟨w, hw, hEq⟩
  · refine ⟨-w, neg_mem_indepReachableSet hw, ?_⟩
    change s • (-w) = x - y
    change s • w = y - x at hEq
    rw [smul_neg, hEq, neg_sub]
  · refine ⟨-w, neg_mem_indepReachableSet hw, ?_⟩
    change s • (-w) = y - x
    change s • w = x - y at hEq
    rw [smul_neg, hEq, neg_sub]

/-- Equivalent feasibility of the net applied velocity increment $\mathbf{b} - \mathbf{a}$ inside
$(\Delta t / m)\mathcal{U}_a$, by central symmetry of $\mathcal{U}_a$. -/
theorem IsCoplanarTriad120.sub_removedVelocityCommand_mem_smul_indepReachableSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}
    (hd : IsCoplanarTriad120 d) {Δt m a K lam : ℝ}
    (hΔt : 0 < Δt) (hm : 0 < m) (ha : 0 ≤ a)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {ζ ν b : E}
    (hplane : removedVelocityCommand K lam ζ ν - b ∈ actuatorPlane d)
    (hbound : (lam + K * (1 - lam)) * ‖ζ‖ + (1 - K) * lam * ‖ν‖ + ‖b‖ ≤
      (Δt / m) * (√3 * a)) :
    b - removedVelocityCommand K lam ζ ν ∈ (Δt / m) • indepReachableSet d a :=
  (sub_mem_smul_indepReachableSet_iff d (Δt / m) a _ _).mpr
    (hd.removedVelocityCommand_sub_mem_smul_indepReachableSet hΔt hm ha hK0 hK1 hlam0 hlam1
      hplane hbound)

/-- Feasibility in the scaled unipolar reachable set $(\Delta t / m)\mathcal{U}_{\mathrm{uni}}$
via the symmetric baseline margin $a = \min(u_0, u_{\max} - u_0)$ and inradius
$\varrho(a) = \sqrt{3}a$. -/
theorem IsCoplanarTriad120.removedVelocityCommand_sub_mem_smul_unipolarReachableSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Fin 3 → E}
    (hd : IsCoplanarTriad120 d) {Δt m u₀ uMax K lam : ℝ}
    (hΔt : 0 < Δt) (hm : 0 < m) (hu0 : 0 ≤ u₀) (hu1 : u₀ ≤ uMax)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {ζ ν b : E}
    (hplane : removedVelocityCommand K lam ζ ν - b ∈ actuatorPlane d)
    (hbound : (lam + K * (1 - lam)) * ‖ζ‖ + (1 - K) * lam * ‖ν‖ + ‖b‖ ≤
      (Δt / m) * indepInradius (symmMargin u₀ uMax)) :
    removedVelocityCommand K lam ζ ν - b ∈ (Δt / m) • unipolarReachableSet d uMax := by
  have hmem := hd.removedVelocityCommand_sub_mem_smul_indepReachableSet hΔt hm
    (symmMargin_nonneg hu0 hu1) hK0 hK1 hlam0 hlam1 hplane
    (by simpa [indepInradius_apply] using hbound)
  exact Set.smul_set_mono (hd.indepReachableSet_subset_unipolarReachableSet u₀ uMax) hmem

/-- Matrix-gain Loewner trace attenuation: if $\Sigma - (I - K)\Sigma(I - K)^{\mathsf{T}}$ is
positive semidefinite, then $\mathrm{tr}\big((I - K)\Sigma(I - K)^{\mathsf{T}}\big) \le
\mathrm{tr}(\Sigma)$. -/
theorem trace_le_of_posSemidef_sub_matrixGain_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K S : Matrix ι ι ℝ} (hpsd : (S - (1 - K) * S * (1 - K)ᵀ).PosSemidef) :
    ((1 - K) * S * (1 - K)ᵀ).trace ≤ S.trace := by
  have htr : 0 ≤ (S - (1 - K) * S * (1 - K)ᵀ).trace := hpsd.trace_nonneg
  rw [Matrix.trace_sub] at htr
  linarith

/-- For a scalar gain $K = k I$ with $0 \le k \le 2$ and positive semidefinite $\Sigma$, the
Loewner attenuation condition $\Sigma - (I - K)\Sigma(I - K)^{\mathsf{T}} \succeq 0$ holds. -/
theorem posSemidef_sub_scalarGain_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    (S - (1 - k • (1 : Matrix ι ι ℝ)) * S * (1 - k • (1 : Matrix ι ι ℝ))ᵀ).PosSemidef := by
  have hEq : S - (1 - k • (1 : Matrix ι ι ℝ)) * S * (1 - k • (1 : Matrix ι ι ℝ))ᵀ =
      (k * (2 - k)) • S := by
    have h1 : (1 : Matrix ι ι ℝ) - k • (1 : Matrix ι ι ℝ) = (1 - k) • (1 : Matrix ι ι ℝ) := by
      rw [sub_smul, one_smul]
    rw [h1, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  exact hS.smul (mul_nonneg hk0 (sub_nonneg.mpr hk2))

end RealizedCommandAndMatrixGain

end Papers.arxiv_2609_25545
