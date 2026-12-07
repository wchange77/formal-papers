module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Basic.Sign.Defs
import Mathlib.Topology.Compactness.Compact

/-!
# Nonlinear Measurement Operators, Optimal Frame Bounds, and Bi-Lipschitz Stability

Foundational definitions and analytic lemmas for `arXiv:2502.09898v1` ("Optimal lower Lipschitz
bounds for ReLU layers, saturation, and phase retrieval" by Daniel Freeman and Daniel Haider):
optimal lower frame bounds of finite families and subfamilies, lower and bi-Lipschitz bounds on
metric spaces, activation functions (ReLU, $\lambda$-saturation, and $\mu$-gating), general
nonlinear measurement operators, and input-dependent active, saturated, and sign-partition index
sets.

## Main declarations

* Optimal lower frame bounds: `optLowerFrameBound`, `optLowerFrameBound_nonneg`,
  `optLowerFrameBound_spec`, `pos_optLowerFrameBound_iff_isFrame`,
  `optLowerFrameBound_eq_zero_iff_not_isFrame`, `exists_unit_vector_optLowerFrameBound`,
  `subfamily`, `subfamilyOptLowerFrameBound`, `subfamilyOptLowerFrameBound_mono`.
* Bi-Lipschitz stability and optimal lower Lipschitz bounds: `IsLowerLipschitzOn`,
  `IsLowerLipschitz`, `IsBiLipschitzOn`, `IsBiLipschitz`, `optLowerLipOn`, `optLowerLip`,
  `isLowerLipschitzOn_optLowerLipOn`, `le_optLowerLipOn`, `optLowerLipOn_le_of_pair`,
  `isBiLipschitzOn_iff_pos_optLowerLipOn`.
* Activations and nonlinear measurement operators: `relu`, `sat`, `sat_eq_sign_mul_min`,
  `gate`, `nonlinearMeasure`, `lipschitzWith_nonlinearMeasure`, `reluLayer`, `satMeasure`,
  `gateMeasure`.
* Input-dependent coordinate sets: `reluActive`, `satActive`, `satPos`, `satNeg`, `satOpp`,
  `gateActive`, `sameSignSet`, `oppSignSet`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`):
* Equation `(1)` (Section 1): `nonlinearMeasure`, `lipschitzWith_nonlinearMeasure`.
* Equation `(2)` (Section 1.A) & Section 2.2: `relu`, `reluLayer`, `reluActive`.
* Equation `(3)` (Section 1.B), Section 2.2 & Section 3.2 (including display equation `(26)`):
  `sat`, `sat_eq_sign_mul_min`, `satMeasure`, `satActive`, `satPos`, `satNeg`, `satOpp`.
* Section 2.3: `gate`, `gateMeasure`, `gateActive`.
* Equations `(15)`–`(16)` (Section 2.4): `sameSignSet`, `oppSignSet`.
* Equation `(7)` (Section 2.1): `optLowerFrameBound`, `subfamilyOptLowerFrameBound`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

/-! ### Optimal Lower Frame Bounds -/

section Subfamily

/-- Restrict a family `Φ : I → E` to a finite subset `J : Finset I`. -/
def subfamily {E I : Type*} (Φ : I → E) (J : Finset I) : J → E := fun j ↦ Φ j.1

/-- Definitional equation for `subfamily`. -/
theorem subfamily_def {E I : Type*} (Φ : I → E) (J : Finset I) :
    subfamily Φ J = fun j : J ↦ Φ j.1 := rfl

@[simp]
theorem subfamily_apply {E I : Type*} (Φ : I → E) (J : Finset I) (j : J) :
    subfamily Φ J j = Φ j.1 := rfl

end Subfamily

section FrameBounds

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- The optimal lower frame bound of a finite family `Φ : I → E` in a real inner product space,
defined as the supremum of all `A ≥ 0` satisfying `A * ‖x‖ ^ 2 ≤ ∑ i, ⟪Φ i, x⟫_ℝ ^ 2` for every
`x : E`. When `E` is nontrivial, this is strictly positive if and only if `Φ` is a frame, and
equals `0` otherwise. -/
noncomputable def optLowerFrameBound (Φ : I → E) : ℝ :=
  sSup {A : ℝ | 0 ≤ A ∧ ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2}

/-- Definitional equation for `optLowerFrameBound`. -/
theorem optLowerFrameBound_def (Φ : I → E) :
    optLowerFrameBound Φ =
      sSup {A : ℝ | 0 ≤ A ∧ ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2} := rfl

private lemma optLowerFrameBound_set_nonempty (Φ : I → E) :
    ({A : ℝ | 0 ≤ A ∧ ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2}).Nonempty :=
  ⟨0, le_rfl, fun _ ↦ by
    rw [zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

private lemma optLowerFrameBound_set_bddAbove [Nontrivial E] (Φ : I → E) :
    BddAbove {A : ℝ | 0 ≤ A ∧ ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2} := by
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  refine ⟨∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2, fun A hA ↦ ?_⟩
  have h := hA.2 u
  rwa [hu, one_pow, mul_one] at h

/-- Nonnegativity of `optLowerFrameBound`. -/
theorem optLowerFrameBound_nonneg (Φ : I → E) : 0 ≤ optLowerFrameBound Φ :=
  Real.sSup_nonneg fun _ hA ↦ hA.1

/-- Any `A` satisfying `∀ x, A * ‖x‖ ^ 2 ≤ ∑ i, ⟪Φ i, x⟫_ℝ ^ 2` is at most
`optLowerFrameBound Φ`. -/
theorem optLowerFrameBound_le_of_forall [Nontrivial E] {Φ : I → E} {A : ℝ}
    (hA : ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2) :
    A ≤ optLowerFrameBound Φ := by
  by_cases h0 : 0 ≤ A
  · exact le_csSup (optLowerFrameBound_set_bddAbove Φ) ⟨h0, hA⟩
  · exact (le_of_not_ge h0).trans (optLowerFrameBound_nonneg Φ)

/-- Quadratic lower bound achieved by `optLowerFrameBound Φ`. -/
theorem optLowerFrameBound_spec (Φ : I → E) (x : E) :
    optLowerFrameBound Φ * ‖x‖ ^ 2 ≤ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [← le_div_iff₀ hpos]
    refine csSup_le (optLowerFrameBound_set_nonempty Φ) fun A hA ↦ ?_
    exact (le_div_iff₀ hpos).mpr (hA.2 x)

/-- `optLowerFrameBound Φ` is strictly positive if and only if `Φ` is a finite frame. -/
theorem pos_optLowerFrameBound_iff_isFrame [Nontrivial E] {Φ : I → E} :
    0 < optLowerFrameBound Φ ↔ FiniteFrame.IsFrame ℝ Φ := by
  refine ⟨fun hpos ↦ ?_, fun ⟨A, B, hAB⟩ ↦ ?_⟩
  · let B := (∑ i : I, ‖Φ i‖ ^ 2) + 1
    refine ⟨optLowerFrameBound Φ, B, hpos, ?_, fun x ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
      have h1 := optLowerFrameBound_spec Φ u
      rw [hu, one_pow, mul_one] at h1
      have h2 : ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2 ≤ ∑ i : I, ‖Φ i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ⟪Φ i, u⟫_ℝ ^ 2 = ‖⟪Φ i, u⟫_ℝ‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
          _ ≤ (‖Φ i‖ * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ‖Φ i‖ ^ 2 := by rw [hu, mul_one]
      linarith
    · simpa only [Real.norm_eq_abs, sq_abs] using optLowerFrameBound_spec Φ x
    · calc ∑ i : I, ‖⟪Φ i, x⟫_ℝ‖ ^ 2
          ≤ ∑ i : I, ‖Φ i‖ ^ 2 * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc ‖⟪Φ i, x⟫_ℝ‖ ^ 2
                ≤ (‖Φ i‖ * ‖x‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
              _ = ‖Φ i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
        _ = (∑ i : I, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ B * ‖x‖ ^ 2 := by
            dsimp [B]
            nlinarith [sq_nonneg ‖x‖]
  · refine hAB.pos_lower.trans_le (optLowerFrameBound_le_of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs, sq_abs] using hAB.lower_bound x

/-- `optLowerFrameBound Φ = 0` if and only if `Φ` is not a frame. -/
theorem optLowerFrameBound_eq_zero_iff_not_isFrame [Nontrivial E] {Φ : I → E} :
    optLowerFrameBound Φ = 0 ↔ ¬ FiniteFrame.IsFrame ℝ Φ := by
  rw [← pos_optLowerFrameBound_iff_isFrame, not_lt, le_iff_eq_or_lt]
  refine ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (not_lt.mpr (optLowerFrameBound_nonneg Φ))⟩

/-- In a nontrivial finite-dimensional real inner product space, `optLowerFrameBound Φ` is
attained at some unit vector `u : E`. -/
theorem exists_unit_vector_optLowerFrameBound [Nontrivial E] [FiniteDimensional ℝ E]
    (Φ : I → E) :
    ∃ u : E, ‖u‖ = 1 ∧ ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2 = optLowerFrameBound Φ := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Continuous fun x : E ↦ ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2 := by
    fun_prop
  obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
  refine ⟨u, hu_norm, le_antisymm ?_ ?_⟩
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := ‖x‖⁻¹ • x
      have hy_mem : y ∈ Metric.sphere (0 : E) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hy_le : ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2 ≤ ∑ i : I, ⟪Φ i, y⟫_ℝ ^ 2 := hu_min hy_mem
      have hscale : ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 * ∑ i : I, ⟪Φ i, y⟫_ℝ ^ 2 := by
        simp only [y, inner_smul_right, mul_pow, ← Finset.mul_sum]
        have hsq : ‖x‖ ^ 2 * (‖x‖⁻¹) ^ 2 = 1 := by
          field_simp [hnx.ne']
        calc ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2
            = 1 * ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2 := (one_mul _).symm
          _ = (‖x‖ ^ 2 * (‖x‖⁻¹) ^ 2) * ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2 := by rw [hsq]
          _ = ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * ∑ i : I, ⟪Φ i, x⟫_ℝ ^ 2) := by ring
      rw [hscale]
      calc (∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2) * ‖x‖ ^ 2
          = ‖x‖ ^ 2 * ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2 := mul_comm _ _
        _ ≤ ‖x‖ ^ 2 * ∑ i : I, ⟪Φ i, y⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_left hy_le (sq_nonneg ‖x‖)
  · have h := optLowerFrameBound_spec Φ u
    rwa [hu_norm, one_pow, mul_one] at h

end FrameBounds

section SubfamilyBounds

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The optimal lower frame bound of the subfamily `(Φ i)_{i ∈ J}`. -/
noncomputable def subfamilyOptLowerFrameBound (Φ : I → E) (J : Finset I) : ℝ :=
  optLowerFrameBound (subfamily Φ J)

/-- Definitional equation for `subfamilyOptLowerFrameBound`. -/
theorem subfamilyOptLowerFrameBound_def (Φ : I → E) (J : Finset I) :
    subfamilyOptLowerFrameBound Φ J = optLowerFrameBound (subfamily Φ J) := rfl

/-- Nonnegativity of `subfamilyOptLowerFrameBound`. -/
theorem subfamilyOptLowerFrameBound_nonneg (Φ : I → E) (J : Finset I) :
    0 ≤ subfamilyOptLowerFrameBound Φ J :=
  optLowerFrameBound_nonneg (subfamily Φ J)

/-- Quadratic lower bound achieved by `subfamilyOptLowerFrameBound`. -/
theorem subfamilyOptLowerFrameBound_spec (Φ : I → E) (J : Finset I) (x : E) :
    subfamilyOptLowerFrameBound Φ J * ‖x‖ ^ 2 ≤ ∑ i ∈ J, ⟪Φ i, x⟫_ℝ ^ 2 := by
  have h := optLowerFrameBound_spec (subfamily Φ J) x
  simp only [subfamily_apply] at h
  rwa [Finset.sum_coe_sort J (fun i ↦ ⟪Φ i, x⟫_ℝ ^ 2)] at h

/-- Monotonicity of `subfamilyOptLowerFrameBound` with respect to subset inclusion `J₁ ⊆ J₂`. -/
theorem subfamilyOptLowerFrameBound_mono [Nontrivial E] (Φ : I → E) {J₁ J₂ : Finset I}
    (hJ : J₁ ⊆ J₂) :
    subfamilyOptLowerFrameBound Φ J₁ ≤ subfamilyOptLowerFrameBound Φ J₂ := by
  refine optLowerFrameBound_le_of_forall fun x ↦ ?_
  simp only [subfamily_apply]
  rw [Finset.sum_coe_sort J₂ (fun i ↦ ⟪Φ i, x⟫_ℝ ^ 2)]
  have h1 := subfamilyOptLowerFrameBound_spec Φ J₁ x
  have h2 : ∑ i ∈ J₁, ⟪Φ i, x⟫_ℝ ^ 2 ≤ ∑ i ∈ J₂, ⟪Φ i, x⟫_ℝ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ ↦ sq_nonneg _
  exact h1.trans h2

/-- `subfamilyOptLowerFrameBound Φ J > 0` if and only if `(Φ i)_{i ∈ J}` is a frame. -/
theorem pos_subfamilyOptLowerFrameBound_iff_isFrame [Nontrivial E] {Φ : I → E} {J : Finset I} :
    0 < subfamilyOptLowerFrameBound Φ J ↔ FiniteFrame.IsFrame ℝ (subfamily Φ J) :=
  pos_optLowerFrameBound_iff_isFrame

/-- Existence of a unit vector attaining `subfamilyOptLowerFrameBound Φ J`. -/
theorem exists_unit_vector_subfamilyOptLowerFrameBound [Nontrivial E] [FiniteDimensional ℝ E]
    (Φ : I → E) (J : Finset I) :
    ∃ u : E, ‖u‖ = 1 ∧ ∑ i ∈ J, ⟪Φ i, u⟫_ℝ ^ 2 = subfamilyOptLowerFrameBound Φ J := by
  obtain ⟨u, hu, heq⟩ := exists_unit_vector_optLowerFrameBound (subfamily Φ J)
  simp only [subfamily_apply] at heq
  rw [Finset.sum_coe_sort J (fun i ↦ ⟪Φ i, u⟫_ℝ ^ 2)] at heq
  exact ⟨u, hu, heq⟩

end SubfamilyBounds

/-! ### Bi-Lipschitz Stability and Optimal Lower Lipschitz Bounds -/

section BiLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` has lower Lipschitz bound `κ ≥ 0` on `s : Set X` if
`κ * dist x y ≤ dist (f x) (f y)` for all `x, y ∈ s`. -/
def IsLowerLipschitzOn (κ : ℝ) (f : X → Y) (s : Set X) : Prop :=
  0 ≤ κ ∧ ∀ x ∈ s, ∀ y ∈ s, κ * dist x y ≤ dist (f x) (f y)

/-- Definitional equation for `IsLowerLipschitzOn`. -/
theorem isLowerLipschitzOn_def (κ : ℝ) (f : X → Y) (s : Set X) :
    IsLowerLipschitzOn κ f s = (0 ≤ κ ∧ ∀ x ∈ s, ∀ y ∈ s, κ * dist x y ≤ dist (f x) (f y)) := rfl

/-- Global lower Lipschitz bound `κ ≥ 0` on all of `X`. -/
def IsLowerLipschitz (κ : ℝ) (f : X → Y) : Prop :=
  IsLowerLipschitzOn κ f Set.univ

/-- Definitional equation for `IsLowerLipschitz`. -/
theorem isLowerLipschitz_def (κ : ℝ) (f : X → Y) :
    IsLowerLipschitz κ f = IsLowerLipschitzOn κ f Set.univ := rfl

/-- A map `f : X → Y` is `(κL, κU)`-bi-Lipschitz on `s : Set X` if `0 < κL`, `0 < κU`, and
`κL * dist x y ≤ dist (f x) (f y) ≤ κU * dist x y` for all `x, y ∈ s`. -/
def IsBiLipschitzOn (κL κU : ℝ) (f : X → Y) (s : Set X) : Prop :=
  0 < κL ∧ 0 < κU ∧ IsLowerLipschitzOn κL f s ∧
    ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ κU * dist x y

/-- Definitional equation for `IsBiLipschitzOn`. -/
theorem isBiLipschitzOn_def (κL κU : ℝ) (f : X → Y) (s : Set X) :
    IsBiLipschitzOn κL κU f s =
      (0 < κL ∧ 0 < κU ∧ IsLowerLipschitzOn κL f s ∧
        ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ κU * dist x y) := rfl

/-- Global `(κL, κU)`-bi-Lipschitz embedding on `X`. -/
def IsBiLipschitz (κL κU : ℝ) (f : X → Y) : Prop :=
  IsBiLipschitzOn κL κU f Set.univ

/-- Definitional equation for `IsBiLipschitz`. -/
theorem isBiLipschitz_def (κL κU : ℝ) (f : X → Y) :
    IsBiLipschitz κL κU f = IsBiLipschitzOn κL κU f Set.univ := rfl

/-- The optimal lower Lipschitz bound of `f : X → Y` on `s : Set X`, defined as the supremum of
all `κ ≥ 0` such that `IsLowerLipschitzOn κ f s`. -/
noncomputable def optLowerLipOn (f : X → Y) (s : Set X) : ℝ :=
  sSup {κ : ℝ | IsLowerLipschitzOn κ f s}

/-- Definitional equation for `optLowerLipOn`. -/
theorem optLowerLipOn_def (f : X → Y) (s : Set X) :
    optLowerLipOn f s = sSup {κ : ℝ | IsLowerLipschitzOn κ f s} := rfl

/-- The global optimal lower Lipschitz bound of `f : X → Y`. -/
noncomputable def optLowerLip (f : X → Y) : ℝ :=
  optLowerLipOn f Set.univ

/-- Definitional equation for `optLowerLip`. -/
theorem optLowerLip_def (f : X → Y) :
    optLowerLip f = optLowerLipOn f Set.univ := rfl

private lemma zero_mem_isLowerLipschitzOn_set (f : X → Y) (s : Set X) :
    (0 : ℝ) ∈ {κ : ℝ | IsLowerLipschitzOn κ f s} :=
  ⟨le_rfl, fun _ _ _ _ ↦ by
    rw [zero_mul]
    exact dist_nonneg⟩

private lemma isLowerLipschitzOn_set_nonempty (f : X → Y) (s : Set X) :
    ({κ : ℝ | IsLowerLipschitzOn κ f s}).Nonempty :=
  ⟨0, zero_mem_isLowerLipschitzOn_set f s⟩

end BiLipschitz

section BiLipschitzMetric

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

private lemma isLowerLipschitzOn_set_bddAbove (f : X → Y) {s : Set X} (hs : s.Nontrivial) :
    BddAbove {κ : ℝ | IsLowerLipschitzOn κ f s} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  have hd : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨dist (f x) (f y) / dist x y, fun κ hκ ↦ ?_⟩
  exact (le_div_iff₀ hd).mpr (hκ.2 x hx y hy)

/-- Nonnegativity of `optLowerLipOn`. -/
theorem optLowerLipOn_nonneg (f : X → Y) {s : Set X} (hs : s.Nontrivial) :
    0 ≤ optLowerLipOn f s :=
  le_csSup (isLowerLipschitzOn_set_bddAbove f hs) (zero_mem_isLowerLipschitzOn_set f s)

/-- `optLowerLipOn f s` is itself a valid lower Lipschitz bound on `s`. -/
theorem isLowerLipschitzOn_optLowerLipOn (f : X → Y) {s : Set X} (hs : s.Nontrivial) :
    IsLowerLipschitzOn (optLowerLipOn f s) f s := by
  refine ⟨optLowerLipOn_nonneg f hs, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    rw [← le_div_iff₀ hd]
    refine csSup_le (isLowerLipschitzOn_set_nonempty f s) fun κ hκ ↦ ?_
    exact (le_div_iff₀ hd).mpr (hκ.2 x hx y hy)

/-- Any lower Lipschitz bound `κ` on `s` satisfies `κ ≤ optLowerLipOn f s`. -/
theorem le_optLowerLipOn {f : X → Y} {s : Set X} (hs : s.Nontrivial) {κ : ℝ}
    (hκ : IsLowerLipschitzOn κ f s) :
    κ ≤ optLowerLipOn f s :=
  le_csSup (isLowerLipschitzOn_set_bddAbove f hs) hκ

/-- Upper bound on `optLowerLipOn f s` from any pair of distinct points `x ≠ y` in `s`. -/
theorem optLowerLipOn_le_of_pair {f : X → Y} {s : Set X} {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    optLowerLipOn f s ≤ dist (f x) (f y) / dist x y := by
  have hs : s.Nontrivial := ⟨x, hx, y, hy, hxy⟩
  have hd : 0 < dist x y := dist_pos.mpr hxy
  exact (le_div_iff₀ hd).mpr ((isLowerLipschitzOn_optLowerLipOn f hs).2 x hx y hy)

/-- Given an upper Lipschitz constant `κU > 0`, `f` is bi-Lipschitz on `s` if and only if
`0 < optLowerLipOn f s`. -/
theorem isBiLipschitzOn_iff_pos_optLowerLipOn {f : X → Y} {s : Set X} (hs : s.Nontrivial)
    {κU : ℝ} (hκU : 0 < κU) (hupper : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ κU * dist x y) :
    (∃ κL, IsBiLipschitzOn κL κU f s) ↔ 0 < optLowerLipOn f s := by
  refine ⟨fun ⟨κL, hκL, _, hlow, _⟩ ↦ hκL.trans_le (le_optLowerLipOn hs hlow), fun hpos ↦ ?_⟩
  exact ⟨optLowerLipOn f s, hpos, hκU, isLowerLipschitzOn_optLowerLipOn f hs, hupper⟩

end BiLipschitzMetric

/-! ### Activation Functions and Nonlinear Measurement Operators -/

section Activations

/-- The rectified linear unit activation `ReLU(t) = max 0 t`. -/
def relu (t : ℝ) : ℝ := max 0 t

/-- Definitional equation for `relu`. -/
theorem relu_def (t : ℝ) : relu t = max 0 t := rfl

@[simp]
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t :=
  max_eq_right ht

@[simp]
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 :=
  max_eq_left ht

theorem relu_nonneg (t : ℝ) : 0 ≤ relu t :=
  le_max_left 0 t

/-- `relu` is `1`-Lipschitz. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, relu_def]
  rw [abs_le]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  · rw [max_eq_right hx, max_eq_left hy, sub_zero]
    have hxy : x ≤ |x - y| := by
      have : x ≤ x - y := by linarith
      exact this.trans (le_abs_self _)
    exact ⟨by linarith, hxy⟩
  · rw [max_eq_left hx, max_eq_right hy, zero_sub]
    have hyx : y ≤ |x - y| := by
      have : y ≤ -(x - y) := by linarith
      exact this.trans (neg_le_abs _)
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hx, max_eq_left hy, sub_self]
    exact ⟨by linarith [abs_nonneg (x - y)], abs_nonneg _⟩

/-- The `λ`-saturation (clipping) activation `σ_λ(t) = max (-λ) (min t λ)`. -/
def sat (lam t : ℝ) : ℝ := max (-lam) (min t lam)

/-- Definitional equation for `sat`. -/
theorem sat_def (lam t : ℝ) : sat lam t = max (-lam) (min t lam) := rfl

@[simp]
theorem sat_of_abs_le {lam t : ℝ} (ht : |t| ≤ lam) : sat lam t = t := by
  rw [abs_le] at ht
  rw [sat_def, min_eq_left ht.2, max_eq_right ht.1]

@[simp]
theorem sat_of_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : lam ≤ t) : sat lam t = lam := by
  rw [sat_def, min_eq_right ht, max_eq_right (by linarith)]

@[simp]
theorem sat_of_le_neg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : t ≤ -lam) : sat lam t = -lam := by
  rw [sat_def, min_eq_left (by linarith), max_eq_left ht]

/-- Equivalence with the signed formula `(SignType.sign t : ℝ) * min |t| λ` for `0 < λ`. -/
theorem sat_eq_sign_mul_min {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    sat lam t = (SignType.sign t : ℝ) * min |t| lam := by
  change sat lam t =
    ((if 0 < t then (1 : SignType) else if t < 0 then -1 else 0 : SignType) : ℝ) * min |t| lam
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [ite_eq_right (not_lt_of_gt hneg), ite_eq_left hneg, SignType.coe_neg, SignType.coe_one,
      abs_of_neg hneg]
    rcases le_total t (-lam) with hle | hge
    · rw [sat_of_le_neg hlam.le hle, min_eq_right (by linarith)]
      ring
    · rw [sat_of_abs_le (abs_le.mpr ⟨hge, by linarith⟩), min_eq_left (by linarith)]
      ring
  · have h0 : |(0 : ℝ)| ≤ lam := by simpa using hlam.le
    rw [ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0), SignType.coe_zero, zero_mul,
      sat_of_abs_le h0]
  · rw [ite_eq_left hpos, SignType.coe_one, abs_of_pos hpos, one_mul]
    rcases le_total t lam with hle | hge
    · rw [sat_of_abs_le (abs_le.mpr ⟨by linarith, hle⟩), min_eq_left hle]
    · rw [sat_of_le hlam.le hge, min_eq_right hge]

/-- `sat lam` is `1`-Lipschitz for every `lam : ℝ`. -/
theorem lipschitzWith_sat (lam : ℝ) : LipschitzWith 1 (sat lam) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sat_def]
  have h1 : ∀ a b : ℝ, |min a lam - min b lam| ≤ |a - b| := by
    intro a b
    rw [abs_le]
    rcases le_total a lam with ha | ha <;> rcases le_total b lam with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
      exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [min_eq_left ha, min_eq_right hb]
      have hba : lam - a ≤ |a - b| := by
        have : lam - a ≤ -(a - b) := by linarith
        exact this.trans (neg_le_abs _)
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right ha, min_eq_left hb]
      have hab : lam - b ≤ |a - b| := by
        have : lam - b ≤ a - b := by linarith
        exact this.trans (le_abs_self _)
      exact ⟨by linarith, hab⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self]
      exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  have h2 : ∀ u v : ℝ, |max (-lam) u - max (-lam) v| ≤ |u - v| := by
    intro u v
    rw [abs_le]
    rcases le_total (-lam) u with hu | hu <;> rcases le_total (-lam) v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
      exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_right hu, max_eq_left hv]
      have huv : u - (-lam) ≤ |u - v| := by
        have : u - (-lam) ≤ u - v := by linarith
        exact this.trans (le_abs_self _)
      exact ⟨by linarith, huv⟩
    · rw [max_eq_left hu, max_eq_right hv]
      have hvu : v - (-lam) ≤ |u - v| := by
        have : v - (-lam) ≤ -(u - v) := by linarith
        exact this.trans (neg_le_abs _)
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hu, max_eq_left hv, sub_self]
      exact ⟨by linarith [abs_nonneg (u - v)], abs_nonneg _⟩
  exact (h2 (min x lam) (min y lam)).trans (h1 x y)

/-- The `μ`-gating activation `γ_μ(t) = t` if `|t| ≥ μ` and `0` otherwise. -/
noncomputable def gate (mu t : ℝ) : ℝ :=
  by classical exact if mu ≤ |t| then t else 0

/-- Definitional equation for `gate`. -/
theorem gate_def (mu t : ℝ) :
    gate mu t = by classical exact if mu ≤ |t| then t else 0 := rfl

@[simp]
theorem gate_of_le_abs {mu t : ℝ} (ht : mu ≤ |t|) : gate mu t = t := by
  classical
  simp [gate_def, ht]

@[simp]
theorem gate_of_abs_lt {mu t : ℝ} (ht : |t| < mu) : gate mu t = 0 := by
  classical
  simp [gate_def, not_le.mpr ht]

end Activations

section NonlinearOperators

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General nonlinear measurement operator `x ↦ (ρ ⟪x, Φ i⟫_ℝ)_{i ∈ I}`. -/
noncomputable def nonlinearMeasure (Φ : I → E) (ρ : ℝ → ℝ) (x : E) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i ↦ ρ ⟪x, Φ i⟫_ℝ

/-- Definitional equation for `nonlinearMeasure`. -/
theorem nonlinearMeasure_def (Φ : I → E) (ρ : ℝ → ℝ) (x : E) :
    nonlinearMeasure Φ ρ x = WithLp.toLp 2 fun i ↦ ρ ⟪x, Φ i⟫_ℝ := rfl

@[simp]
theorem nonlinearMeasure_apply (Φ : I → E) (ρ : ℝ → ℝ) (x : E) (i : I) :
    nonlinearMeasure Φ ρ x i = ρ ⟪x, Φ i⟫_ℝ := rfl

/-- Any `1`-Lipschitz activation `ρ` composed with a frame of upper frame bound `B` yields a
`√B`-Lipschitz nonlinear measurement operator. -/
theorem lipschitzWith_nonlinearMeasure [Fintype I] {Φ : I → E} {A B : ℝ}
    (hAB : FiniteFrame.HasBounds ℝ A B Φ) {ρ : ℝ → ℝ} (hρ : LipschitzWith 1 ρ) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (nonlinearMeasure Φ ρ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg B)]
  have hsq : dist (nonlinearMeasure Φ ρ x) (nonlinearMeasure Φ ρ y) ^ 2 ≤
      (Real.sqrt B * dist x y) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hAB.pos_upper.le,
      dist_eq_norm]
    calc ∑ i : I, ‖(nonlinearMeasure Φ ρ x - nonlinearMeasure Φ ρ y) i‖ ^ 2
        = ∑ i : I, dist (ρ ⟪x, Φ i⟫_ℝ) (ρ ⟪y, Φ i⟫_ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.dist_eq]
      _ ≤ ∑ i : I, dist ⟪x, Φ i⟫_ℝ ⟪y, Φ i⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := (lipschitzWith_iff_dist_le_mul.mp hρ) ⟪x, Φ i⟫_ℝ ⟪y, Φ i⟫_ℝ
          rw [NNReal.coe_one, one_mul] at hi
          exact pow_le_pow_left₀ dist_nonneg hi 2
      _ = ∑ i : I, ‖⟪Φ i, x - y⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.dist_eq, ← inner_sub_left, real_inner_comm]
          rfl
      _ ≤ B * ‖x - y‖ ^ 2 := hAB.upper_bound (x - y)
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg B) dist_nonneg)).mp hsq

/-- ReLU neural network layer `C_α(x) = (ReLU(⟪x, Φ i⟫_ℝ - α i))_{i ∈ I}`. -/
noncomputable def reluLayer (Φ : I → E) (α : I → ℝ) (x : E) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i ↦ relu (⟪x, Φ i⟫_ℝ - α i)

/-- Definitional equation for `reluLayer`. -/
theorem reluLayer_def (Φ : I → E) (α : I → ℝ) (x : E) :
    reluLayer Φ α x = WithLp.toLp 2 fun i ↦ relu (⟪x, Φ i⟫_ℝ - α i) := rfl

@[simp]
theorem reluLayer_apply (Φ : I → E) (α : I → ℝ) (x : E) (i : I) :
    reluLayer Φ α x i = relu (⟪x, Φ i⟫_ℝ - α i) := rfl

/-- Upper Lipschitz bound `√B` for `reluLayer Φ α`. -/
theorem lipschitzWith_reluLayer [Fintype I] {Φ : I → E} {A B : ℝ}
    (hAB : FiniteFrame.HasBounds ℝ A B Φ) (α : I → ℝ) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (reluLayer Φ α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg B)]
  have hsq : dist (reluLayer Φ α x) (reluLayer Φ α y) ^ 2 ≤ (Real.sqrt B * dist x y) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hAB.pos_upper.le,
      dist_eq_norm]
    calc ∑ i : I, ‖(reluLayer Φ α x - reluLayer Φ α y) i‖ ^ 2
        ≤ ∑ i : I, ‖⟪Φ i, x - y⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [PiLp.sub_apply, reluLayer_apply, Real.norm_eq_abs, sq_abs]
          have h1 := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_relu)
            (⟪x, Φ i⟫_ℝ - α i) (⟪y, Φ i⟫_ℝ - α i)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right,
            ← inner_sub_left] at h1
          simpa only [sq_abs, real_inner_comm] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ B * ‖x - y‖ ^ 2 := hAB.upper_bound (x - y)
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg B) dist_nonneg)).mp hsq

/-- `λ`-saturated measurement operator `S_λ(x) = (σ_λ ⟪x, Φ i⟫_ℝ)_{i ∈ I}`. -/
noncomputable def satMeasure (Φ : I → E) (lam : ℝ) (x : E) : EuclideanSpace ℝ I :=
  nonlinearMeasure Φ (sat lam) x

/-- Definitional equation for `satMeasure`. -/
theorem satMeasure_def (Φ : I → E) (lam : ℝ) (x : E) :
    satMeasure Φ lam x = nonlinearMeasure Φ (sat lam) x := rfl

@[simp]
theorem satMeasure_apply (Φ : I → E) (lam : ℝ) (x : E) (i : I) :
    satMeasure Φ lam x i = sat lam ⟪x, Φ i⟫_ℝ := rfl

/-- Upper Lipschitz bound `√B` for `satMeasure Φ lam`. -/
theorem lipschitzWith_satMeasure [Fintype I] {Φ : I → E} {A B : ℝ}
    (hAB : FiniteFrame.HasBounds ℝ A B Φ) (lam : ℝ) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (satMeasure Φ lam) :=
  lipschitzWith_nonlinearMeasure hAB (lipschitzWith_sat lam)

/-- `μ`-gated measurement operator `G_μ(x) = (γ_μ ⟪x, Φ i⟫_ℝ)_{i ∈ I}`. -/
noncomputable def gateMeasure (Φ : I → E) (mu : ℝ) (x : E) : EuclideanSpace ℝ I :=
  nonlinearMeasure Φ (gate mu) x

/-- Definitional equation for `gateMeasure`. -/
theorem gateMeasure_def (Φ : I → E) (mu : ℝ) (x : E) :
    gateMeasure Φ mu x = nonlinearMeasure Φ (gate mu) x := rfl

@[simp]
theorem gateMeasure_apply (Φ : I → E) (mu : ℝ) (x : E) (i : I) :
    gateMeasure Φ mu x i = gate mu ⟪x, Φ i⟫_ℝ := rfl

end NonlinearOperators

/-! ### Input-Dependent Coordinate Sets -/

section CoordinateSets

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- Activated ReLU coordinate set `I_α(x) = {i ∈ I | α i ≤ ⟪x, Φ i⟫_ℝ}`. -/
noncomputable def reluActive (Φ : I → E) (α : I → ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ α i ≤ ⟪x, Φ i⟫_ℝ

@[simp]
theorem mem_reluActive_iff {Φ : I → E} {α : I → ℝ} {x : E} {i : I} :
    i ∈ reluActive Φ α x ↔ α i ≤ ⟪x, Φ i⟫_ℝ := by
  classical
  simp [reluActive]

/-- Unsaturated coordinate set `I_λ(x) = {i ∈ I | |⟪x, Φ i⟫_ℝ| ≤ λ}`. -/
noncomputable def satActive (Φ : I → E) (lam : ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ |⟪x, Φ i⟫_ℝ| ≤ lam

@[simp]
theorem mem_satActive_iff {Φ : I → E} {lam : ℝ} {x : E} {i : I} :
    i ∈ satActive Φ lam x ↔ |⟪x, Φ i⟫_ℝ| ≤ lam := by
  classical
  simp [satActive]

/-- Positively saturated coordinate set `I_λ⁺(x) = {i ∈ I | λ < ⟪x, Φ i⟫_ℝ}`. -/
noncomputable def satPos (Φ : I → E) (lam : ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ lam < ⟪x, Φ i⟫_ℝ

@[simp]
theorem mem_satPos_iff {Φ : I → E} {lam : ℝ} {x : E} {i : I} :
    i ∈ satPos Φ lam x ↔ lam < ⟪x, Φ i⟫_ℝ := by
  classical
  simp [satPos]

/-- Negatively saturated coordinate set `I_λ⁻(x) = {i ∈ I | ⟪x, Φ i⟫_ℝ < -λ}`. -/
noncomputable def satNeg (Φ : I → E) (lam : ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ ⟪x, Φ i⟫_ℝ < -lam

@[simp]
theorem mem_satNeg_iff {Φ : I → E} {lam : ℝ} {x : E} {i : I} :
    i ∈ satNeg Φ lam x ↔ ⟪x, Φ i⟫_ℝ < -lam := by
  classical
  simp [satNeg]

/-- Opposite-sign saturated coordinate set
`I_λ^Δ(x, y) = (I_λ⁺(x) ∩ I_λ⁻(y)) ∪ (I_λ⁻(x) ∩ I_λ⁺(y))`. -/
noncomputable def satOpp (Φ : I → E) (lam : ℝ) (x y : E) : Finset I :=
  by classical exact (satPos Φ lam x ∩ satNeg Φ lam y) ∪ (satNeg Φ lam x ∩ satPos Φ lam y)

@[simp]
theorem mem_satOpp_iff {Φ : I → E} {lam : ℝ} {x y : E} {i : I} :
    i ∈ satOpp Φ lam x y ↔
      (lam < ⟪x, Φ i⟫_ℝ ∧ ⟪y, Φ i⟫_ℝ < -lam) ∨ (⟪x, Φ i⟫_ℝ < -lam ∧ lam < ⟪y, Φ i⟫_ℝ) := by
  classical
  simp [satOpp]

/-- Gated coordinate set `I_μ(x) = {i ∈ I | μ ≤ |⟪x, Φ i⟫_ℝ|}`. -/
noncomputable def gateActive (Φ : I → E) (mu : ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ mu ≤ |⟪x, Φ i⟫_ℝ|

@[simp]
theorem mem_gateActive_iff {Φ : I → E} {mu : ℝ} {x : E} {i : I} :
    i ∈ gateActive Φ mu x ↔ mu ≤ |⟪x, Φ i⟫_ℝ| := by
  classical
  simp [gateActive]

/-- Same-sign coordinate set `I⁺(x, y) = {i ∈ I | 0 ≤ ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ}`. -/
noncomputable def sameSignSet (Φ : I → E) (x y : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ 0 ≤ ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ

@[simp]
theorem mem_sameSignSet_iff {Φ : I → E} {x y : E} {i : I} :
    i ∈ sameSignSet Φ x y ↔ 0 ≤ ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ := by
  classical
  simp [sameSignSet]

/-- Opposite-sign coordinate set `I⁻(x, y) = {i ∈ I | ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ ≤ 0}`. -/
noncomputable def oppSignSet (Φ : I → E) (x y : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ ≤ 0

@[simp]
theorem mem_oppSignSet_iff {Φ : I → E} {x y : E} {i : I} :
    i ∈ oppSignSet Φ x y ↔ ⟪x, Φ i⟫_ℝ * ⟪y, Φ i⟫_ℝ ≤ 0 := by
  classical
  simp [oppSignSet]

end CoordinateSets

end Papers.arxiv_2502_09898
