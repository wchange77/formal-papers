module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abinash Nayak, "Interpretation of
   Plug-and-Play (PnP) algorithms from a different angle", arXiv:2106.07795,
   https://arxiv.org/abs/2106.07795. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_07795.StructuredDescent

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Expanded Regularization Families, Discrepancy Bands, and Continuous Evolution Flows

Formalizes Sections 4.0 and 4.1 (lines 464–529) of Abinash Nayak,
*Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0).

## Main declarations

* **Section 4.0 — Thresholded family `ℐ₃'` and discrepancy-band families `ℐ₄`, `ℐ₅`**:
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime`,
  `Papers.arxiv_2106_07795.le_apply_of_mem_structuredFamilyI3Prime`,
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime_anti`,
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime_subset_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime_zero_eq_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime_lsDiscrepancy_zero_eq_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.biUnion_nonneg_structuredFamilyI3Prime_eq_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.IsDiscrepancyBand`,
  `Papers.arxiv_2106_07795.tendsto_apply_of_eventually_isDiscrepancyBand`,
  `Papers.arxiv_2106_07795.tendsto_of_bounded_below_of_eventually_isDiscrepancyBand`,
  `Papers.arxiv_2106_07795.IsGenDescentStep`,
  `Papers.arxiv_2106_07795.isGenDescentStep_zero_iff`,
  `Papers.arxiv_2106_07795.structuredFamilyI4`,
  `Papers.arxiv_2106_07795.le_apply_of_mem_structuredFamilyI4_zero`,
  `Papers.arxiv_2106_07795.structuredFamilyI5`,
  `Papers.arxiv_2106_07795.structuredFamilyI5_singleton`,
  `Papers.arxiv_2106_07795.structuredFamilyI4_subset_structuredFamilyI5`,
  `Papers.arxiv_2106_07795.structuredFamilyI5_mono_init`.
* **Section 4.0 — Inclusion hierarchy, Tikhonov discrepancy positivity, and discrete stability**:
  `Papers.arxiv_2106_07795.structuredFamilyI3Prime_subset_structuredFamilyI4`,
  `Papers.arxiv_2106_07795.exists_structuredFamilyI3Prime_ssubset_structuredFamilyI4`,
  `Papers.arxiv_2106_07795.erratum5a_familyI4_not_subset_familyI3Prime_eq_eps`,
  `Papers.arxiv_2106_07795.erratum5a_familyI4_zero_not_subset_familyI3Prime_eq_eps`,
  `Papers.arxiv_2106_07795.erratum5a_one_step_non_descent_mem_familyI4`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_pos_iff`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_zero_prior_pos`,
  `Papers.arxiv_2106_07795.erratum5b_tikhonov_zero_discrepancy_counterexample`,
  `Papers.arxiv_2106_07795.tikhonovFamily2_subset_structuredFamilyI4`,
  `Papers.arxiv_2106_07795.stateStepIter`,
  `Papers.arxiv_2106_07795.stateStepIter_eq_iterFromSteps`,
  `Papers.arxiv_2106_07795.norm_stateStepIter_sub_le_of_lipschitz`,
  `Papers.arxiv_2106_07795.norm_stateStepIter_sub_le_pow_mul`,
  `Papers.arxiv_2106_07795.continuous_stateStepIter`.
* **Section 4.1 — Continuous evolution regularization, integral/Grönwall stability, and `ℐ₆`**:
  `Papers.arxiv_2106_07795.IsEvolutionTrajectory`,
  `Papers.arxiv_2106_07795.antitoneOn_comp_of_steepestDescentFlow`,
  `Papers.arxiv_2106_07795.strictAntiOn_comp_of_continuousDescentFlow`,
  `Papers.arxiv_2106_07795.apply_le_of_continuousGenDescentFlow`,
  `Papers.arxiv_2106_07795.norm_evolution_sub_le_integral_eps`,
  `Papers.arxiv_2106_07795.norm_evolution_sub_le_integral_add`,
  `Papers.arxiv_2106_07795.norm_evolution_sub_le_add_one_mul`,
  `Papers.arxiv_2106_07795.norm_evolution_sub_le_mul_exp_of_lipschitz`,
  `Papers.arxiv_2106_07795.evolutionFamilyI6`,
  `Papers.arxiv_2106_07795.norm_evolution_sub_le_gronwallBound`,
  `Papers.arxiv_2106_07795.tendsto_evolution_of_uniform_drift_tendsto`,
  `Papers.arxiv_2106_07795.tendsto_of_mem_evolutionFamilyI6`,
  `Papers.arxiv_2106_07795.evolutionFamilyI6_ne_univ`,
  `Papers.arxiv_2106_07795.exists_nontrivial_evolutionFamilyI6_finTwo`.

## Source correspondence

* Section 4 preamble, Eqs. (4.1)–(4.5) (lines 464–501).
* Section 4.1, Eq. (4.6) (lines 502–529).

## Formalization Notes

Two statement discrepancies on line 494 of `arXiv:2106.07795v1` are documented with explicit
counterexamples on `EuclideanSpace ℝ (Fin 2)` and sharp repaired theorems:
1. Line 494 states that when `ε₁(δ) = ε₂(δ)`, `ℐ₄ = ℐ₃'`. While `ℐ₃' ⊆ ℐ₄` holds for `ε₁ ≤ ε₂`
   (`Papers.arxiv_2106_07795.structuredFamilyI3Prime_subset_structuredFamilyI4`), the reverse
   inclusion fails at `ε₁ = ε₂ = ε > 0`: for `k_δ ≥ 1`, steps `i < k_δ` from `D(x_i) > ε` omit
   `ε ≤ D(x_i + d_i)`
   (`Papers.arxiv_2106_07795.erratum5a_familyI4_not_subset_familyI3Prime_eq_eps`), and for
   `k_δ = 0`, steps from `D(x_i) ≤ ε` omit `IsDescentDir`
   (`Papers.arxiv_2106_07795.erratum5a_familyI4_zero_not_subset_familyI3Prime_eq_eps`,
   `Papers.arxiv_2106_07795.erratum5a_one_step_non_descent_mem_familyI4`).
2. Line 494 states that the discrepancy `D(x^δ)` of a regularized solution in `𝒯₂` is strictly
   positive for every `λ(δ) > 0` and hence `𝒯₂ ⊆ ℐ₄`. When `R` attains its minimum at an exact
   solution of `A x = b_δ`, the unique Tikhonov minimizer has zero discrepancy even for `λ > 0`
   and `b_δ ≠ 0`
   (`Papers.arxiv_2106_07795.erratum5b_tikhonov_zero_discrepancy_counterexample`). For
   quadratic Tikhonov regularization (`0 < λ`), `0 < lsDiscrepancy A b_δ x_λ ↔ A x_bar ≠ b_δ`
   (`Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_pos_iff`,
   `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_zero_prior_pos`), and `𝒯₂ ⊆ ℐ₄`
   holds whenever `b_δ ∈ Set.range A`, `0 ≤ ε₂`, and `ε₁` lower-bounds `lsDiscrepancy A b_δ` on
   `𝒯₂` (`Papers.arxiv_2106_07795.tikhonovFamily2_subset_structuredFamilyI4`).
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace NNReal Gradient

/-! ### 1. Thresholded Structured Descent Family `ℐ₃'` and Relation to `ℐ₃` -/

section FamilyI3Prime

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Discrepancy-thresholded structured iterative regularization family `ℐ₃'` (`1 ≤ k`, strict
descent steps `d i` relative to `g` with `ε ≤ D (iterFromSteps x₀ d (i + 1))`). -/
@[nolint defsWithUnderscore]
def structuredFamilyI3Prime (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁) (ε : ℝ) : Set H₁ :=
  {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
    (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i) ∧
      ε ≤ D (iterFromSteps x₀ d (i + 1))) ∧ x = iterFromSteps x₀ d k}
theorem structuredFamilyI3Prime_def (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁) (ε : ℝ) :
    structuredFamilyI3Prime D g x₀ ε =
      {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
        (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i) ∧
          ε ≤ D (iterFromSteps x₀ d (i + 1))) ∧ x = iterFromSteps x₀ d k} := by rfl
@[simp, grind =] theorem mem_structuredFamilyI3Prime_iff {D : H₁ → ℝ} {g : H₁ → H₁}
    {x₀ : H₁} {ε : ℝ} {x : H₁} :
    x ∈ structuredFamilyI3Prime D g x₀ ε ↔
      ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
        (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i) ∧
          ε ≤ D (iterFromSteps x₀ d (i + 1))) ∧ x = iterFromSteps x₀ d k := by exact Iff.rfl

/-- Every iterate in `structuredFamilyI3Prime D g x₀ ε` satisfies `ε ≤ D x`. -/
theorem le_apply_of_mem_structuredFamilyI3Prime {D : H₁ → ℝ} {g : H₁ → H₁} {x₀ x : H₁} {ε : ℝ}
    (hx : x ∈ structuredFamilyI3Prime D g x₀ ε) : ε ≤ D x := by
  rcases mem_structuredFamilyI3Prime_iff.mp hx with ⟨d, k, hk1, hd, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact (hd m (Nat.lt_succ_self m)).2

/-- Antitonicity of `structuredFamilyI3Prime` in the discrepancy floor `ε`. -/
theorem structuredFamilyI3Prime_anti (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    structuredFamilyI3Prime D g x₀ ε₂ ⊆ structuredFamilyI3Prime D g x₀ ε₁ := fun _ hx ↦ by
  rcases mem_structuredFamilyI3Prime_iff.mp hx with ⟨d, k, hk1, hd, rfl⟩
  exact mem_structuredFamilyI3Prime_iff.mpr
    ⟨d, k, hk1, fun i hi ↦ ⟨(hd i hi).1, hε.trans (hd i hi).2⟩, rfl⟩

/-- Inclusion `structuredFamilyI3Prime D g x₀ ε ⊆ structuredFamilyI3 g x₀ ⊤`. -/
theorem structuredFamilyI3Prime_subset_structuredFamilyI3 (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁)
    (ε : ℝ) : structuredFamilyI3Prime D g x₀ ε ⊆ structuredFamilyI3 g x₀ ⊤ := fun _ hx ↦ by
  rcases mem_structuredFamilyI3Prime_iff.mp hx with ⟨d, k, hk1, hd, rfl⟩
  exact mem_structuredFamilyI3_iff.mpr ⟨d, k, hk1, le_top, fun i hi ↦ (hd i hi).1, rfl⟩

/-- When `D` is everywhere nonnegative, `structuredFamilyI3Prime D g x₀ 0` equals
`structuredFamilyI3 g x₀ ⊤`. -/
theorem structuredFamilyI3Prime_zero_eq_structuredFamilyI3 {D : H₁ → ℝ} (g : H₁ → H₁) (x₀ : H₁)
    (hD : ∀ z, 0 ≤ D z) : structuredFamilyI3Prime D g x₀ 0 = structuredFamilyI3 g x₀ ⊤ := by
  refine Subset.antisymm (structuredFamilyI3Prime_subset_structuredFamilyI3 D g x₀ 0) fun x hx ↦ ?_
  rcases mem_structuredFamilyI3_iff.mp hx with ⟨d, k, hk1, _, hd, rfl⟩
  exact mem_structuredFamilyI3Prime_iff.mpr ⟨d, k, hk1, fun i hi ↦ ⟨hd i hi, hD _⟩, rfl⟩

/-- For `lsDiscrepancy A b_δ`, zero threshold `ε = 0` recovers `structuredFamilyI3 g x₀ ⊤`. -/
theorem structuredFamilyI3Prime_lsDiscrepancy_zero_eq_structuredFamilyI3 {H₂ : Type*}
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂] (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    (g : H₁ → H₁) (x₀ : H₁) :
    structuredFamilyI3Prime (lsDiscrepancy A b_δ) g x₀ 0 = structuredFamilyI3 g x₀ ⊤ :=
  structuredFamilyI3Prime_zero_eq_structuredFamilyI3 g x₀ (lsDiscrepancy_nonneg A b_δ)

/-- When `D` is everywhere nonnegative, `(⋃ ε ≥ 0, structuredFamilyI3Prime D g x₀ ε)` equals
`structuredFamilyI3 g x₀ ⊤`. -/
theorem biUnion_nonneg_structuredFamilyI3Prime_eq_structuredFamilyI3 {D : H₁ → ℝ} (g : H₁ → H₁)
    (x₀ : H₁) (hD : ∀ z, 0 ≤ D z) :
    (⋃ ε ≥ (0 : ℝ), structuredFamilyI3Prime D g x₀ ε) = structuredFamilyI3 g x₀ ⊤ := by
  refine Subset.antisymm
    (iUnion₂_subset fun ε _ ↦ structuredFamilyI3Prime_subset_structuredFamilyI3 D g x₀ ε) ?_
  rw [← structuredFamilyI3Prime_zero_eq_structuredFamilyI3 g x₀ hD]
  exact fun x hx ↦ mem_iUnion₂.mpr ⟨0, le_rfl, hx⟩

end FamilyI3Prime

/-! ### 2. Generalized Discrepancy Band and Expanded Families `ℐ₄` and `ℐ₅` -/

section DiscrepancyBandAndFamilies

/-- Two-sided discrepancy-band predicate `ε₁ ≤ D x ∧ D x ≤ ε₂`. -/
@[nolint defsWithUnderscore]
def IsDiscrepancyBand {X : Type*} (D : X → ℝ) (ε₁ ε₂ : ℝ) (x : X) : Prop :=
  ε₁ ≤ D x ∧ D x ≤ ε₂
theorem isDiscrepancyBand_def {X : Type*} (D : X → ℝ) (ε₁ ε₂ : ℝ) (x : X) :
    IsDiscrepancyBand D ε₁ ε₂ x = (ε₁ ≤ D x ∧ D x ≤ ε₂) := by rfl
@[simp, grind =] theorem isDiscrepancyBand_iff {X : Type*} {D : X → ℝ} {ε₁ ε₂ : ℝ} {x : X} :
    IsDiscrepancyBand D ε₁ ε₂ x ↔ ε₁ ≤ D x ∧ D x ≤ ε₂ := by exact Iff.rfl

/-- Residual convergence `A (x_δ δ) → b` under `b_δ δ → b`, `ε₂ δ → 0`, and eventual discrepancy
band membership. -/
theorem tendsto_apply_of_eventually_isDiscrepancyBand {α H₁ H₂ : Type*} {l : Filter α}
    [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {b : H₂} {b_δ : α → H₂} {ε₁ ε₂ : α → ℝ} {x_δ : α → H₁}
    (hb : Tendsto b_δ l (nhds b)) (hε₂ : Tendsto ε₂ l (nhds 0))
    (hband : ∀ᶠ δ in l, IsDiscrepancyBand (lsDiscrepancy A (b_δ δ)) (ε₁ δ) (ε₂ δ) (x_δ δ)) :
    Tendsto (fun δ ↦ A (x_δ δ)) l (nhds b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb0 := tendsto_iff_norm_sub_tendsto_zero.mp hb
  have hres : Tendsto (fun δ ↦ ‖A (x_δ δ) - b_δ δ‖) l (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [Real.sqrt_zero] using hε₂.sqrt)
    filter_upwards [hband] with δ hδ
    rw [← Real.sqrt_sq (norm_nonneg _), ← lsDiscrepancy_apply]
    exact Real.sqrt_le_sqrt hδ.2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun δ ↦ ?_) (by simpa only [add_zero] using hres.add hb0)
  simpa only [sub_add_sub_cancel] using norm_add_le (A (x_δ δ) - b_δ δ) (b_δ δ - b)

/-- Recovery convergence `x_δ δ → x_dag` for bounded-below operators under `ε₂ δ → 0` and
`b_δ δ → b`. -/
theorem tendsto_of_bounded_below_of_eventually_isDiscrepancyBand {α H₁ H₂ : Type*} {l : Filter α}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {b : H₂} {x_dag : H₁} {c : ℝ} {b_δ : α → H₂} {ε₁ ε₂ : α → ℝ} {x_δ : α → H₁}
    (hx_dag : A x_dag = b) (hc_pos : 0 < c) (hbelow : ∀ u, c * ‖u‖ ≤ ‖A u‖)
    (hb : Tendsto b_δ l (nhds b)) (hε₂ : Tendsto ε₂ l (nhds 0))
    (hband : ∀ᶠ δ in l, IsDiscrepancyBand (lsDiscrepancy A (b_δ δ)) (ε₁ δ) (ε₂ δ) (x_δ δ)) :
    Tendsto x_δ l (nhds x_dag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hA := tendsto_iff_norm_sub_tendsto_zero.mp
    (hx_dag ▸ tendsto_apply_of_eventually_isDiscrepancyBand A hb hε₂ hband)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun δ ↦ ?_)
    (by simpa only [mul_zero] using hA.const_mul c⁻¹)
  exact (le_inv_mul_iff₀ hc_pos).mpr (by simpa only [map_sub] using hbelow (x_δ δ - x_dag))

section HilbertExpandedFamilies

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Generalized discrepancy-band step condition at 0-indexed step `i` from `x` along displacement
`d`. -/
@[nolint defsWithUnderscore]
def IsGenDescentStep (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ i : ℕ) (x d : H₁) : Prop :=
  ((ε₂ < D x ∨ i < k_δ) → IsDescentDir g x d) ∧ ((D x ≤ ε₂ ∨ k_δ ≤ i) → ε₁ ≤ D (x + d))
theorem isGenDescentStep_def (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ i : ℕ) (x d : H₁) :
    IsGenDescentStep D g ε₁ ε₂ k_δ i x d =
      (((ε₂ < D x ∨ i < k_δ) → IsDescentDir g x d) ∧
        ((D x ≤ ε₂ ∨ k_δ ≤ i) → ε₁ ≤ D (x + d))) := by rfl
@[simp, grind =] theorem isGenDescentStep_iff {D : H₁ → ℝ} {g : H₁ → H₁} {ε₁ ε₂ : ℝ}
    {k_δ i : ℕ} {x d : H₁} :
    IsGenDescentStep D g ε₁ ε₂ k_δ i x d ↔
      ((ε₂ < D x ∨ i < k_δ) → IsDescentDir g x d) ∧
        ((D x ≤ ε₂ ∨ k_δ ≤ i) → ε₁ ≤ D (x + d)) := by exact Iff.rfl

/-- At `k_δ = 0`, `IsGenDescentStep` reduces to descent above `ε₂` plus `ε₁ ≤ D (x + d)`. -/
theorem isGenDescentStep_zero_iff {D : H₁ → ℝ} {g : H₁ → H₁} {ε₁ ε₂ : ℝ} {i : ℕ} {x d : H₁} :
    IsGenDescentStep D g ε₁ ε₂ 0 i x d ↔
      (ε₂ < D x → IsDescentDir g x d) ∧ ε₁ ≤ D (x + d) := by simp

/-- Generalized discrepancy-band iterative regularization family `ℐ₄` starting from `x₀`. -/
@[nolint defsWithUnderscore]
def structuredFamilyI4 (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ) : Set H₁ :=
  {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
    (∀ i < k, IsGenDescentStep D g ε₁ ε₂ k_δ i (iterFromSteps x₀ d i) (d i)) ∧
    x = iterFromSteps x₀ d k}
theorem structuredFamilyI4_def (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ) :
    structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ =
      {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
        (∀ i < k, IsGenDescentStep D g ε₁ ε₂ k_δ i (iterFromSteps x₀ d i) (d i)) ∧
        x = iterFromSteps x₀ d k} := by rfl
@[simp, grind =] theorem mem_structuredFamilyI4_iff {D : H₁ → ℝ} {g : H₁ → H₁} {x₀ : H₁}
    {ε₁ ε₂ : ℝ} {k_δ : ℕ} {x : H₁} :
    x ∈ structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ ↔
      ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧
        (∀ i < k, IsGenDescentStep D g ε₁ ε₂ k_δ i (iterFromSteps x₀ d i) (d i)) ∧
        x = iterFromSteps x₀ d k := by exact Iff.rfl

/-- At `k_δ = 0`, every iterate in `structuredFamilyI4 D g x₀ ε₁ ε₂ 0` satisfies `ε₁ ≤ D x`. -/
theorem le_apply_of_mem_structuredFamilyI4_zero {D : H₁ → ℝ} {g : H₁ → H₁} {x₀ x : H₁}
    {ε₁ ε₂ : ℝ} (hx : x ∈ structuredFamilyI4 D g x₀ ε₁ ε₂ 0) : ε₁ ≤ D x := by
  rcases mem_structuredFamilyI4_iff.mp hx with ⟨d, k, hk1, hd, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hm := (isGenDescentStep_zero_iff.mp (hd m (Nat.lt_succ_self m))).2
  rwa [← iterFromSteps_succ] at hm

/-- Initial-state-indexed iterative regularization family `ℐ₅`, uniting `structuredFamilyI4` across
`x₀ ∈ X₀`. -/
@[nolint defsWithUnderscore]
def structuredFamilyI5 (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ) (X₀ : Set H₁) : Set H₁ :=
  ⋃ x₀ ∈ X₀, structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ
theorem structuredFamilyI5_def (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ) (X₀ : Set H₁) :
    structuredFamilyI5 D g ε₁ ε₂ k_δ X₀ = ⋃ x₀ ∈ X₀, structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ := by rfl
@[simp, grind =] theorem mem_structuredFamilyI5_iff {D : H₁ → ℝ} {g : H₁ → H₁} {ε₁ ε₂ : ℝ}
    {k_δ : ℕ} {X₀ : Set H₁} {x : H₁} :
    x ∈ structuredFamilyI5 D g ε₁ ε₂ k_δ X₀ ↔
      ∃ x₀ ∈ X₀, x ∈ structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ := by
  rw [structuredFamilyI5_def, mem_iUnion₂]; simp only [exists_prop]

@[simp] theorem structuredFamilyI5_singleton (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ)
    (x₀ : H₁) :
    structuredFamilyI5 D g ε₁ ε₂ k_δ {x₀} = structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ := by
  rw [structuredFamilyI5_def, biUnion_singleton]

/-- Inclusion of `structuredFamilyI4` at `x₀ ∈ X₀` into `structuredFamilyI5`. -/
theorem structuredFamilyI4_subset_structuredFamilyI5 (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ)
    (k_δ : ℕ) {X₀ : Set H₁} {x₀ : H₁} (hx₀ : x₀ ∈ X₀) :
    structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ ⊆ structuredFamilyI5 D g ε₁ ε₂ k_δ X₀ :=
  fun _ hx ↦ mem_structuredFamilyI5_iff.mpr ⟨x₀, hx₀, hx⟩

/-- Monotonicity of `structuredFamilyI5` in the admissible initial-state set `X₀`. -/
theorem structuredFamilyI5_mono_init (D : H₁ → ℝ) (g : H₁ → H₁) (ε₁ ε₂ : ℝ) (k_δ : ℕ)
    {X₀ Y₀ : Set H₁} (hXY : X₀ ⊆ Y₀) :
    structuredFamilyI5 D g ε₁ ε₂ k_δ X₀ ⊆ structuredFamilyI5 D g ε₁ ε₂ k_δ Y₀ := fun _ hx ↦
  let ⟨x₀, hx₀, hmem⟩ := mem_structuredFamilyI5_iff.mp hx
  mem_structuredFamilyI5_iff.mpr ⟨x₀, hXY hx₀, hmem⟩

/-! ### 3. Inclusion Hierarchy, Tikhonov Discrepancy Positivity, and Erratum 5 Analysis -/

/-- For `ε₁ ≤ ε₂`, `structuredFamilyI3Prime D g x₀ ε₂ ⊆ structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ`. -/
theorem structuredFamilyI3Prime_subset_structuredFamilyI4 (D : H₁ → ℝ) (g : H₁ → H₁) (x₀ : H₁)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (k_δ : ℕ) :
    structuredFamilyI3Prime D g x₀ ε₂ ⊆ structuredFamilyI4 D g x₀ ε₁ ε₂ k_δ := fun _ hx ↦ by
  rcases mem_structuredFamilyI3Prime_iff.mp hx with ⟨d, k, hk1, hd, rfl⟩
  refine mem_structuredFamilyI4_iff.mpr ⟨d, k, hk1, fun i hi ↦ ?_, rfl⟩
  rw [isGenDescentStep_iff, ← iterFromSteps_succ]
  exact ⟨fun _ ↦ (hd i hi).1, fun _ ↦ hε.trans (hd i hi).2⟩

end HilbertExpandedFamilies

end DiscrepancyBandAndFamilies

section HierarchyAndErratum5

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma finTwo_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp only [Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply] at this; exact hc this

private lemma lsGrad_id_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b w : H) :
    lsGrad (ContinuousLinearMap.id ℝ H) b w = w - b := by
  rw [lsGrad_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- Strict inclusion `ℐ₃' ⊂ ℐ₄` on `EuclideanSpace ℝ (Fin 2)` for `0 ≤ ε₁ < ε₂` and all `k_δ`. -/
theorem exists_structuredFamilyI3Prime_ssubset_structuredFamilyI4 {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ < ε₂) :
    ∃ (b_δ x₀ : EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      Function.Bijective A ∧ b_δ ≠ 0 ∧
      structuredFamilyI3Prime (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε₂ ⊂
        structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε₁ ε₂ 0 ∧
      ∀ k_δ : ℕ,
        structuredFamilyI3Prime (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε₂ ⊂
          structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε₁ ε₂ k_δ := by
  have hsqrt_pos : 0 < Real.sqrt ε₂ := Real.sqrt_pos.mpr (hε₁.trans_lt hε)
  have hsqrt_lt : Real.sqrt ε₁ < Real.sqrt ε₂ := Real.sqrt_lt_sqrt hε₁ hε
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt ε₂, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt ε₂ - Real.sqrt ε₁, 0]
  have hy_disc : lsDiscrepancy A b_δ y = ε₁ := by
    rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo]
    simp only [y, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    rw [show (Real.sqrt ε₂ - Real.sqrt ε₁ - Real.sqrt ε₂) ^ 2 + (0 - 0 : ℝ) ^ 2 =
      Real.sqrt ε₁ ^ 2 by ring, Real.sq_sqrt hε₁]
  have hy_ssub : ∀ k_δ : ℕ,
      structuredFamilyI3Prime (lsDiscrepancy A b_δ) (lsGrad A b_δ) 0 ε₂ ⊂
        structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) 0 ε₁ ε₂ k_δ := fun k_δ ↦ by
    refine ssubset_iff_subset_not_subset.mpr
      ⟨structuredFamilyI3Prime_subset_structuredFamilyI4 _ _ 0 hε.le k_δ, fun hsub ↦ ?_⟩
    have hy_mem : y ∈ structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) 0 ε₁ ε₂ k_δ := by
      refine mem_structuredFamilyI4_iff.mpr ⟨fun _ ↦ y, 1, le_rfl, fun i hi ↦ ?_, by simp⟩
      interval_cases i
      rw [isGenDescentStep_iff, iterFromSteps_zero, zero_add, hy_disc]
      refine ⟨fun _ ↦ ?_, fun _ ↦ le_rfl⟩
      rw [isDescentDir_iff, lsGrad_id_apply, inner_finTwo]
      simp only [y, b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.zero_apply]
      nlinarith
    linarith [le_apply_of_mem_structuredFamilyI3Prime (hsub hy_mem)]
  exact ⟨b_δ, 0, Function.bijective_id, finTwo_ne_zero hsqrt_pos.ne', hy_ssub 0, hy_ssub⟩

/-- **Counterexample to `ℐ₄ = ℐ₃'` when `ε₁ = ε₂ = ε > 0` (`1 ≤ k_δ`).** With `A = id`,
`b_δ = !₂[2, 0]`, `x₀ = 0`, and `ε = 1`, `b_δ ∈ structuredFamilyI4 ... k_δ` whereas
`b_δ ∉ structuredFamilyI3Prime ... ε`. -/
theorem erratum5a_familyI4_not_subset_familyI3Prime_eq_eps {k_δ : ℕ} (hk_δ : 1 ≤ k_δ) :
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let ε : ℝ := 1
    Function.Bijective A ∧ b_δ ≠ 0 ∧ 0 < ε ∧
      b_δ ∈ structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε ε k_δ ∧
      b_δ ∉ structuredFamilyI3Prime (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε := by
  dsimp only
  refine ⟨Function.bijective_id, finTwo_ne_zero two_ne_zero, zero_lt_one, ?_, ?_⟩
  · refine mem_structuredFamilyI4_iff.mpr ⟨fun _ ↦ !₂[2, 0], 1, le_rfl, fun i hi ↦ ?_, by simp⟩
    interval_cases i
    rw [isGenDescentStep_iff, iterFromSteps_zero]
    refine ⟨fun _ ↦ ?_, fun hle ↦ ?_⟩
    · rw [isDescentDir_iff, lsGrad_id_apply, inner_finTwo]; norm_num
    · rcases hle with hdisc | hk0
      · rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo] at hdisc
        norm_num at hdisc
      · omega
  · intro hmem
    have hge := le_apply_of_mem_structuredFamilyI3Prime hmem
    rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, sub_self, norm_zero] at hge
    norm_num at hge

/-- **Counterexample to `ℐ₄ = ℐ₃'` when `ε₁ = ε₂ = ε > 0` at `k_δ = 0`.** From `x₀ = b_δ = !₂[2, 0]`
(`D(x₀) = 0 ≤ ε = 1`), `0 ∈ structuredFamilyI4 ... 0` while `0 ∉ structuredFamilyI3Prime ... ε`. -/
theorem erratum5a_familyI4_zero_not_subset_familyI3Prime_eq_eps :
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := b_δ
    let ε : ℝ := 1
    Function.Bijective A ∧ b_δ ≠ 0 ∧ 0 < ε ∧
      0 ∈ structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε ε 0 ∧
      0 ∉ structuredFamilyI3Prime (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε := by
  dsimp only
  refine ⟨Function.bijective_id, finTwo_ne_zero two_ne_zero, zero_lt_one, ?_, ?_⟩
  · refine mem_structuredFamilyI4_iff.mpr ⟨fun _ ↦ -!₂[2, 0], 1, le_rfl, fun i hi ↦ ?_, by simp⟩
    interval_cases i
    rw [isGenDescentStep_zero_iff, iterFromSteps_zero, add_neg_cancel]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, sub_self, norm_zero] at hlt
      norm_num at hlt
    · rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo]; norm_num
  · intro hmem
    rcases mem_structuredFamilyI3Prime_iff.mp hmem with ⟨d, k, hk1, hd, _⟩
    have hd0 := (hd 0 hk1).1
    rw [isDescentDir_iff, iterFromSteps_zero, lsGrad_id_apply, sub_self, neg_zero,
      inner_zero_right] at hd0
    exact lt_irrefl 0 hd0

/-- **One-step (`k = 1`) non-descent witness in `ℐ₄` at `ε₁ = ε₂ = ε` and `k_δ = 0`.** From `x₀ = 0`
with `b_δ = !₂[1, 0]` and `ε = 2`, `!₂[-1, 0]` is reached in `1` step of `structuredFamilyI4` with
`lsDiscrepancy = 4 ≥ 2` while `¬ IsDescentDir (lsGrad A b_δ) x₀ !₂[-1, 0]`. -/
theorem erratum5a_one_step_non_descent_mem_familyI4 :
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let ε : ℝ := 2
    Function.Bijective A ∧ b_δ ≠ 0 ∧ lsDiscrepancy A b_δ x₀ ≤ ε ∧
      lsDiscrepancy A b_δ y = 4 ∧ ε ≤ lsDiscrepancy A b_δ y ∧
      y ∈ structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε ε 0 ∧
      ¬ IsDescentDir (lsGrad A b_δ) x₀ y ∧ y ∉ structuredFamilyI3 (lsGrad A b_δ) x₀ 1 := by
  dsimp only
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hdisc0 : lsDiscrepancy A !₂[1, 0] 0 ≤ 2 := by
    rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo]; norm_num
  have hdiscy : lsDiscrepancy A !₂[1, 0] !₂[-1, 0] = 4 := by
    rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, norm_sq_finTwo]; norm_num
  have hnot_desc : ¬ IsDescentDir (lsGrad A !₂[1, 0]) 0 !₂[-1, 0] := by
    rw [isDescentDir_iff, lsGrad_id_apply, inner_finTwo]; norm_num
  refine ⟨Function.bijective_id, finTwo_ne_zero one_ne_zero, hdisc0, hdiscy, by linarith, ?_,
    hnot_desc, ?_⟩
  · refine mem_structuredFamilyI4_iff.mpr ⟨fun _ ↦ !₂[-1, 0], 1, le_rfl, fun i hi ↦ ?_, by simp⟩
    interval_cases i
    rw [isGenDescentStep_zero_iff, iterFromSteps_zero, zero_add, hdiscy]
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge hdisc0), by norm_num⟩
  · intro hmem
    rcases mem_structuredFamilyI3_iff.mp hmem with ⟨d, k, hk1, hkMax, hdesc, heq⟩
    have hk_eq : k = 1 := le_antisymm (WithTop.coe_le_one.mp hkMax) hk1; subst hk_eq
    have hd0 := hdesc 0 zero_lt_one
    rw [iterFromSteps_succ, iterFromSteps_zero, zero_add] at heq
    rw [iterFromSteps_zero, ← heq] at hd0; exact hnot_desc hd0

section TikhonovPositivityAndInclusion

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Sharp Tikhonov discrepancy positivity characterization (`0 < lam`):**
`0 < lsDiscrepancy A b_δ (A.tikhonovMinimizer hlam b_δ x_bar) ↔ A x_bar ≠ b_δ`. -/
theorem lsDiscrepancy_tikhonovMinimizer_pos_iff (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (x_bar : H₁)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < lsDiscrepancy A b_δ (A.tikhonovMinimizer hlam b_δ x_bar) ↔ A x_bar ≠ b_δ := by
  set u := A.tikhonovMinimizer hlam b_δ x_bar
  have hpos_iff : 0 < lsDiscrepancy A b_δ u ↔ A u ≠ b_δ := by
    rw [lt_iff_le_and_ne, and_iff_right (lsDiscrepancy_nonneg A b_δ u), ne_comm, Ne,
      lsDiscrepancy_eq_zero_iff]
  rw [hpos_iff]
  refine not_congr ⟨fun hAu ↦ ?_, fun hAx ↦ ?_⟩
  · have hvar := A.tikhonovMinimizer_variational hlam b_δ x_bar (u - x_bar)
    rw [show A.tikhonovMinimizer hlam b_δ x_bar = u from rfl, hAu, sub_self, inner_zero_left,
      zero_add, real_inner_self_eq_norm_sq, mul_eq_zero] at hvar
    have heq : u = x_bar :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hvar.resolve_left hlam.ne')))
    rwa [← heq]
  · have heq : x_bar = u := A.eq_tikhonovMinimizer_of_variational hlam fun v ↦ by
      rw [hAx, sub_self, sub_self, inner_zero_left, inner_zero_left, mul_zero, add_zero]
    rwa [← heq]

/-- For `x_bar = 0`, `0 < lam`, and `b_δ ≠ 0`, `0 < lsDiscrepancy A b_δ` at the minimizer. -/
theorem lsDiscrepancy_tikhonovMinimizer_zero_prior_pos (A : H₁ →L[ℝ] H₂) {b_δ : H₂} {lam : ℝ}
    (hlam : 0 < lam) (hb : b_δ ≠ 0) :
    0 < lsDiscrepancy A b_δ (A.tikhonovMinimizer hlam b_δ 0) := by
  rw [lsDiscrepancy_tikhonovMinimizer_pos_iff, map_zero]; exact hb.symm

/-- **Sharp inclusion `𝒯₂ ⊆ ℐ₄`.** When `b_δ ∈ Set.range A`, `0 ≤ ε₂`, and `ε₁` lower-bounds
`lsDiscrepancy A b_δ` on `tikhonovFamily2`, `tikhonovFamily2 ⊆ structuredFamilyI4 ... 0`. -/
theorem tikhonovFamily2_subset_structuredFamilyI4 [CompleteSpace H₂] (A : H₁ →L[ℝ] H₂)
    {b_δ : H₂} (hb : b_δ ∈ Set.range A) (R : H₁ → ℝ) (lamRule : (H₁ → ℝ) → ℝ) (S : H₁ → ℝ)
    (x₀ : H₁) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hε₁ : ∀ x ∈ tikhonovFamily2 (lsDiscrepancy A b_δ) R lamRule S, ε₁ ≤ lsDiscrepancy A b_δ x) :
    tikhonovFamily2 (lsDiscrepancy A b_δ) R lamRule S ⊆
      structuredFamilyI4 (lsDiscrepancy A b_δ) (lsGrad A b_δ) x₀ ε₁ ε₂ 0 := by
  intro x hx
  have hx_ge : ε₁ ≤ lsDiscrepancy A b_δ x := hε₁ x hx
  by_cases hdisc0 : lsDiscrepancy A b_δ x₀ ≤ ε₂
  · refine mem_structuredFamilyI4_iff.mpr ⟨fun _ ↦ x - x₀, 1, le_rfl, fun i hi ↦ ?_, by simp⟩
    interval_cases i
    rw [isGenDescentStep_zero_iff, iterFromSteps_zero, add_sub_cancel]
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge hdisc0), hx_ge⟩
  · push Not at hdisc0
    rcases hb with ⟨x_exact, hx_exact⟩
    set r₀ : H₂ := A x₀ - b_δ; set r_x : H₂ := A x - b_δ
    have hr₀_pos : 0 < ‖r₀‖ ^ 2 := hε₂.trans_lt (by simpa only [lsDiscrepancy_apply] using hdisc0)
    set s : ℝ := max (Real.sqrt (max ε₁ 0 / ‖r₀‖ ^ 2)) (|⟪r_x, r₀⟫_ℝ| / ‖r₀‖ ^ 2) + 1
    have hs_pos : 0 < s := by
      have : 0 ≤ max (Real.sqrt (max ε₁ 0 / ‖r₀‖ ^ 2)) (|⟪r_x, r₀⟫_ℝ| / ‖r₀‖ ^ 2) :=
        le_max_of_le_left (Real.sqrt_nonneg _)
      linarith
    set t : ℝ := s + 1; have ht_pos : 0 < t := by linarith
    set x₁ : H₁ := x₀ + t • (x_exact - x₀)
    have hAx₁ : A x₁ - b_δ = -(s • r₀) := by
      dsimp only [x₁, t, r₀]
      rw [map_add, map_smul, map_sub, hx_exact, add_smul, one_smul, smul_sub, smul_sub]; abel
    have hx₁_disc : ε₁ ≤ lsDiscrepancy A b_δ x₁ := by
      rw [lsDiscrepancy_apply, hAx₁, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
      have hs_ge : Real.sqrt (max ε₁ 0 / ‖r₀‖ ^ 2) ≤ s := by
        have := le_max_left (Real.sqrt (max ε₁ 0 / ‖r₀‖ ^ 2)) (|⟪r_x, r₀⟫_ℝ| / ‖r₀‖ ^ 2); linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_ge 2
      rw [Real.sq_sqrt (div_nonneg (le_max_right ε₁ 0) hr₀_pos.le)] at hsq
      exact (le_max_left ε₁ 0).trans ((div_le_iff₀ hr₀_pos).mp hsq)
    let d : ℕ → H₁ := fun i ↦ if i = 0 then t • (x_exact - x₀) else x - x₁
    have hiter1 : iterFromSteps x₀ d 1 = x₁ := by
      rw [iterFromSteps_succ, iterFromSteps_zero]; simp [d, x₁]
    have hiter2 : iterFromSteps x₀ d 2 = x := by rw [iterFromSteps_succ, hiter1]; simp [d]
    refine mem_structuredFamilyI4_iff.mpr ⟨d, 2, by norm_num, fun i hi ↦ ?_, hiter2.symm⟩
    interval_cases i
    · rw [isGenDescentStep_zero_iff, iterFromSteps_zero]; simp only [d, ↓reduceIte]
      refine ⟨fun _ ↦ ?_, hx₁_disc⟩
      rw [isDescentDir_iff, lsGrad_apply, inner_neg_right, A.adjoint_inner_right, map_smul,
        map_sub, hx_exact, real_inner_smul_left]
      change 0 < -(t * ⟪b_δ - A x₀, r₀⟫_ℝ)
      have hinner : ⟪b_δ - A x₀, r₀⟫_ℝ = -‖r₀‖ ^ 2 := by
        rw [show b_δ - A x₀ = -r₀ by dsimp only [r₀]; abel, inner_neg_left,
          real_inner_self_eq_norm_sq]
      rw [hinner]; nlinarith
    · rw [isGenDescentStep_zero_iff, hiter1]; simp only [d, one_ne_zero, ↓reduceIte, add_sub_cancel]
      refine ⟨fun _ ↦ ?_, hx_ge⟩
      rw [isDescentDir_iff, lsGrad_apply, hAx₁, map_neg, map_smul, neg_neg,
        real_inner_smul_right, A.adjoint_inner_right]
      have hAx_sub : A (x - x₁) = r_x + s • r₀ := by
        calc A (x - x₁) = (A x - b_δ) - (A x₁ - b_δ) := by rw [map_sub]; abel
          _ = r_x - -(s • r₀) := by rw [hAx₁]
          _ = r_x + s • r₀ := sub_neg_eq_add _ _
      rw [hAx_sub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hs_gt : |⟪r_x, r₀⟫_ℝ| / ‖r₀‖ ^ 2 < s := by
        have := le_max_right (Real.sqrt (max ε₁ 0 / ‖r₀‖ ^ 2)) (|⟪r_x, r₀⟫_ℝ| / ‖r₀‖ ^ 2); linarith
      have hmul : |⟪r_x, r₀⟫_ℝ| < s * ‖r₀‖ ^ 2 := (div_lt_iff₀ hr₀_pos).mp hs_gt
      exact mul_pos hs_pos (by linarith [neg_le_abs ⟪r_x, r₀⟫_ℝ])

end TikhonovPositivityAndInclusion

/-- **Counterexample to unconditional Tikhonov discrepancy positivity (`0 < lam`).** For `A = id`,
`b_δ = !₂[1, 0] ≠ 0`, `R z = ‖z - b_δ‖ ^ 2`, and `lam = 1`, `b_δ ∈ tikhonovFamily2` yet
`lsDiscrepancy A b_δ b_δ = 0`. -/
theorem erratum5b_tikhonov_zero_discrepancy_counterexample (S : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z - b_δ‖ ^ 2
    Function.Bijective A ∧ b_δ ≠ 0 ∧ (0 : ℝ) < (fun _ ↦ (1 : ℝ)) S ∧
      b_δ ∈ tikhonovFamily2 (lsDiscrepancy A b_δ) R (fun _ ↦ 1) S ∧
      lsDiscrepancy A b_δ b_δ = 0 := by
  dsimp only
  refine ⟨Function.bijective_id, finTwo_ne_zero one_ne_zero, zero_lt_one, ?_, ?_⟩
  · refine mem_tikhonovFamily2_iff.mpr ⟨zero_le_one, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
    rw [tikhonovVarObj_apply, tikhonovVarObj_apply, lsDiscrepancy_apply, lsDiscrepancy_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, sub_self, norm_zero]
    linarith [sq_nonneg ‖z - !₂[1, 0]‖]
  · rw [lsDiscrepancy_apply, ContinuousLinearMap.id_apply, sub_self, norm_zero]; norm_num

end HierarchyAndErratum5

/-! ### 4. State-Dependent Discrete Iterations and Initial-Point Stability -/

section StateDependentDiscreteStability

/-- Discrete state-dependent iteration `x_{k + 1} = x_k + f k x_k` starting from `x₀`. -/
@[nolint defsWithUnderscore]
def stateStepIter {E : Type*} [Add E] (f : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => stateStepIter f x₀ k + f k (stateStepIter f x₀ k)
theorem stateStepIter_def {E : Type*} [Add E] (f : ℕ → E → E) (x₀ : E) (k : ℕ) :
    stateStepIter f x₀ k =
      Nat.casesOn k x₀ (fun m ↦ stateStepIter f x₀ m + f m (stateStepIter f x₀ m)) := by
  cases k <;> rfl
@[simp, grind =] theorem stateStepIter_zero {E : Type*} [Add E] (f : ℕ → E → E) (x₀ : E) :
    stateStepIter f x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem stateStepIter_succ {E : Type*} [Add E] (f : ℕ → E → E) (x₀ : E) (k : ℕ) :
    stateStepIter f x₀ (k + 1) = stateStepIter f x₀ k + f k (stateStepIter f x₀ k) := by rfl

/-- Bridge expressing `stateStepIter f x₀` via `iterFromSteps` along its evaluated steps. -/
theorem stateStepIter_eq_iterFromSteps {E : Type*} [Add E] (f : ℕ → E → E) (x₀ : E) (k : ℕ) :
    stateStepIter f x₀ k = iterFromSteps x₀ (fun i ↦ f i (stateStepIter f x₀ i)) k := by
  induction k with
  | zero => rw [stateStepIter_zero, iterFromSteps_zero]
  | succ k ih => rw [stateStepIter_succ, iterFromSteps_succ, ← ih]

/-- **Quantitative Lipschitz initial-state stability:** if `f i` is `L i`-Lipschitz for `i < k`,
then `‖stateStepIter f z₀ k - stateStepIter f x₀ k‖ ≤ (∏ i < k, (1 + L i)) * ‖z₀ - x₀‖`. -/
theorem norm_stateStepIter_sub_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E → E} {L : ℕ → ℝ≥0} (z₀ x₀ : E) {k : ℕ}
    (hf : ∀ i < k, LipschitzWith (L i) (f i)) :
    ‖stateStepIter f z₀ k - stateStepIter f x₀ k‖ ≤
      (∏ i ∈ Finset.range k, (1 + (L i : ℝ))) * ‖z₀ - x₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    set u := stateStepIter f z₀ k; set v := stateStepIter f x₀ k
    have hflip : ‖f k u - f k v‖ ≤ (L k : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using (hf k (Nat.lt_succ_self k)).dist_le_mul u v
    have hstep : ‖stateStepIter f z₀ (k + 1) - stateStepIter f x₀ (k + 1)‖ ≤
        (1 + (L k : ℝ)) * ‖u - v‖ := by
      rw [stateStepIter_succ, stateStepIter_succ,
        show (u + f k u) - (v + f k v) = (u - v) + (f k u - f k v) by abel]
      exact (norm_add_le _ _).trans ((add_le_add_right hflip _).trans_eq (by ring))
    have hprev := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    exact (hstep.trans (mul_le_mul_of_nonneg_left hprev (by positivity))).trans_eq
      (by rw [Finset.prod_range_succ]; ring)

/-- **Uniform-Lipschitz initial-state stability (`C(k) = (1 + L) ^ k`).** -/
theorem norm_stateStepIter_sub_le_pow_mul {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E → E} {L : ℝ≥0} {z₀ x₀ : E} {k : ℕ} {ε : ℝ}
    (hf : ∀ i < k, LipschitzWith L (f i)) (h0 : ‖z₀ - x₀‖ ≤ ε) :
    ‖stateStepIter f z₀ k - stateStepIter f x₀ k‖ ≤ (1 + (L : ℝ)) ^ k * ε := by
  have hprod := norm_stateStepIter_sub_le_of_lipschitz (L := fun _ ↦ L) z₀ x₀ hf
  rw [Finset.prod_const, Finset.card_range] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_left h0 (by positivity))

/-- Continuity of `x₀ ↦ stateStepIter f x₀ k` when each step operator `f i` (`i < k`) is
continuous. -/
theorem continuous_stateStepIter {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f : ℕ → E → E} {k : ℕ} (hf : ∀ i < k, Continuous (f i)) :
    Continuous (fun x₀ ↦ stateStepIter f x₀ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have hprev := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    exact hprev.add ((hf k (Nat.lt_succ_self k)).comp hprev)

end StateDependentDiscreteStability

/-! ### 5. Continuous Evolution Regularization, Perturbation Bounds, and Family `ℐ₆` -/

section ContinuousEvolution

/-- Right-differentiable evolution trajectory solving `(∂/∂t) x(t) = f t (x t)` on `[t₀, T]` with
`x t₀ = x₀` (`t₀ ≤ T`). -/
@[nolint defsWithUnderscore]
def IsEvolutionTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ T : ℝ) (x : ℝ → E) : Prop :=
  t₀ ≤ T ∧ ContinuousOn x (Set.Icc t₀ T) ∧ x t₀ = x₀ ∧
    ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt x (f t (x t)) (Set.Ici t) t
theorem isEvolutionTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ T : ℝ) (x : ℝ → E) :
    IsEvolutionTrajectory f x₀ t₀ T x =
      (t₀ ≤ T ∧ ContinuousOn x (Set.Icc t₀ T) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt x (f t (x t)) (Set.Ici t) t) := by rfl
@[simp, grind =] theorem isEvolutionTrajectory_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {x₀ : E} {t₀ T : ℝ} {x : ℝ → E} :
    IsEvolutionTrajectory f x₀ t₀ T x ↔
      t₀ ≤ T ∧ ContinuousOn x (Set.Icc t₀ T) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt x (f t (x t)) (Set.Ici t) t := by exact Iff.rfl

private lemma antitoneOn_Icc_of_deriv_right_nonpos {φ φ' : ℝ → ℝ} {t₀ T : ℝ}
    (hcont : ContinuousOn φ (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt φ (φ' t) (Set.Ici t) t)
    (hnonpos : ∀ t ∈ Set.Ico t₀ T, φ' t ≤ 0) : AntitoneOn φ (Set.Icc t₀ T) := fun a ha b hb hab ↦
  image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ φ a) (B' := fun _ ↦ 0)
    (hcont.mono (Icc_subset_Icc ha.1 hb.2))
    (fun s hs ↦ hderiv s ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩)
    le_rfl continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (φ a))
    (fun s hs ↦ hnonpos s ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩) (right_mem_Icc.mpr (hab : a ≤ b))

private lemma strictAntiOn_Icc_of_deriv_right_neg {φ φ' : ℝ → ℝ} {t₀ T : ℝ}
    (hcont : ContinuousOn φ (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt φ (φ' t) (Set.Ici t) t)
    (hneg : ∀ t ∈ Set.Ico t₀ T, φ' t < 0) : StrictAntiOn φ (Set.Icc t₀ T) := by
  have hanti := antitoneOn_Icc_of_deriv_right_nonpos hcont hderiv fun t ht ↦ (hneg t ht).le
  intro a ha b hb hab
  have ha_Ico : a ∈ Set.Ico t₀ T := ⟨ha.1, hab.trans_le hb.2⟩
  have hslope : Tendsto (slope φ a) (𝓝[>] a) (nhds (φ' a)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hderiv a ha_Ico).Ioi_of_Ici
  rcases (((tendsto_order.mp hslope).2 0 (hneg a ha_Ico)).and (Ioo_mem_nhdsGT hab)).exists with
    ⟨c, hsc, hac, hcb⟩
  rw [slope_def_field] at hsc
  have hca_lt : φ c < φ a := by linarith [(div_lt_iff₀ (sub_pos.mpr hac)).mp hsc]
  exact (hanti ⟨ha.1.trans hac.le, hcb.le.trans hb.2⟩ hb hcb.le).trans_lt hca_lt

section HilbertFlows

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

private lemma hasDerivWithinAt_comp_of_hasGradientAt {D : H₁ → ℝ} {g : H₁ → H₁}
    {x : ℝ → H₁} {v : H₁} {t : ℝ} (hD : HasGradientAt D (g (x t)) (x t))
    (hx : HasDerivWithinAt x v (Set.Ici t) t) :
    HasDerivWithinAt (D ∘ x) ⟪g (x t), v⟫_ℝ (Set.Ici t) t := by
  have hf : HasFDerivAt D (innerSL ℝ (g (x t))) (x t) :=
    (hasGradientAt_iff_hasFDerivAt.mp hD).congr_fderiv
      (by ext w; simp [InnerProductSpace.toDual_apply_apply])
  rw [← innerSL_apply_apply ℝ (g (x t)) v]; exact hf.comp_hasDerivWithinAt t hx

private lemma continuous_of_forall_hasGradientAt {D : H₁ → ℝ} {g : H₁ → H₁}
    (hD : ∀ u, HasGradientAt D (g u) u) : Continuous D :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasGradientAt_iff_hasFDerivAt.mp (hD u)).continuousAt

/-- **Monotonicity of `D` along continuous steepest-descent flows** (`f t (x t) = -(τ t) • g (x t)`,
`0 ≤ τ t`). -/
theorem antitoneOn_comp_of_steepestDescentFlow {D : H₁ → ℝ} {g : H₁ → H₁} {f : ℝ → H₁ → H₁}
    {τ : ℝ → ℝ} {x₀ : H₁} {t₀ T : ℝ} {x : ℝ → H₁}
    (hx : IsEvolutionTrajectory f x₀ t₀ T x) (hD : ∀ u, HasGradientAt D (g u) u)
    (hf : ∀ t ∈ Set.Ico t₀ T, f t (x t) = -(τ t) • g (x t))
    (hτ : ∀ t ∈ Set.Ico t₀ T, 0 ≤ τ t) :
    AntitoneOn (D ∘ x) (Set.Icc t₀ T) := by
  rcases isEvolutionTrajectory_iff.mp hx with ⟨_, hx_cont, _, hx_deriv⟩
  refine antitoneOn_Icc_of_deriv_right_nonpos
    ((continuous_of_forall_hasGradientAt hD).comp_continuousOn hx_cont)
    (fun t ht ↦ hasDerivWithinAt_comp_of_hasGradientAt (hD (x t)) (hx_deriv t ht)) fun t ht ↦ ?_
  rw [hf t ht, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [mul_nonneg (hτ t ht) (sq_nonneg ‖g (x t)‖)]

/-- **Strict decrease of `D` along continuous `ℐ₃`-type descent flows** (`IsDescentDir g (x t)
(f t (x t))` on `[t₀, T)`). -/
theorem strictAntiOn_comp_of_continuousDescentFlow {D : H₁ → ℝ} {g : H₁ → H₁} {f : ℝ → H₁ → H₁}
    {x₀ : H₁} {t₀ T : ℝ} {x : ℝ → H₁}
    (hx : IsEvolutionTrajectory f x₀ t₀ T x) (hD : ∀ u, HasGradientAt D (g u) u)
    (hf : ∀ t ∈ Set.Ico t₀ T, IsDescentDir g (x t) (f t (x t))) :
    StrictAntiOn (D ∘ x) (Set.Icc t₀ T) := by
  rcases isEvolutionTrajectory_iff.mp hx with ⟨_, hx_cont, _, hx_deriv⟩
  exact strictAntiOn_Icc_of_deriv_right_neg
    ((continuous_of_forall_hasGradientAt hD).comp_continuousOn hx_cont)
    (fun t ht ↦ hasDerivWithinAt_comp_of_hasGradientAt (hD (x t)) (hx_deriv t ht))
    fun t ht ↦ inner_grad_lt_zero_of_isDescentDir (hf t ht)

/-- **Forward invariance of `{u | D u ≤ ε₂}` along continuous generalized descent flows.** -/
theorem apply_le_of_continuousGenDescentFlow {D : H₁ → ℝ} {g : H₁ → H₁} {f : ℝ → H₁ → H₁}
    {x₀ : H₁} {t₀ T ε₂ : ℝ} {x : ℝ → H₁}
    (hx : IsEvolutionTrajectory f x₀ t₀ T x) (hD : ∀ u, HasGradientAt D (g u) u)
    (hx₀ : D x₀ ≤ ε₂)
    (hf : ∀ t ∈ Set.Ico t₀ T, ε₂ < D (x t) → IsDescentDir g (x t) (f t (x t))) :
    ∀ t ∈ Set.Icc t₀ T, D (x t) ≤ ε₂ := by
  rcases isEvolutionTrajectory_iff.mp hx with ⟨_, hx_cont, hx_init, hx_deriv⟩
  intro s hs
  refine le_of_forall_pos_le_add fun r hr ↦ ?_
  exact image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ ↦ ε₂ + r) (B' := fun _ ↦ 0)
    ((continuous_of_forall_hasGradientAt hD).comp_continuousOn hx_cont)
    (fun t ht ↦ hasDerivWithinAt_comp_of_hasGradientAt (hD (x t)) (hx_deriv t ht))
    (by simp only [Function.comp_apply, hx_init]; linarith) continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (ε₂ + r))
    (fun t ht heq ↦ inner_grad_lt_zero_of_isDescentDir
      (hf t ht (by simp only [Function.comp_apply] at heq; linarith))) hs

end HilbertFlows

section PerturbationAndFamilyI6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integral perturbation bound with continuous rate envelope (`c(t) = 1`).** -/
theorem norm_evolution_sub_le_integral_eps {f : ℝ → E → E} {x₀ z₀ : E} {t : ℝ} {x z : ℝ → E}
    {ε_δ : ℝ → ℝ} (ht : 0 ≤ t)
    (hx : IsEvolutionTrajectory f x₀ 0 t x) (hz : IsEvolutionTrajectory f z₀ 0 t z)
    (hε_cont : ContinuousOn ε_δ (Set.Icc 0 t))
    (hbound : ∀ s ∈ Set.Icc 0 t, ‖f s (x s) - f s (z s)‖ ≤ ε_δ s) :
    ‖x t - z t‖ ≤ (∫ s in (0 : ℝ)..t, ε_δ s) + ‖x₀ - z₀‖ := by
  rcases isEvolutionTrajectory_iff.mp hx with ⟨_, hx_cont, hx_init, hx_deriv⟩
  rcases isEvolutionTrajectory_iff.mp hz with ⟨_, hz_cont, hz_init, hz_deriv⟩
  let B : ℝ → ℝ := fun s ↦ (∫ u in (0 : ℝ)..s, ε_δ u) + ‖x₀ - z₀‖
  have hB_Icc : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt B (ε_δ s) (Set.Icc 0 t) s := fun s hs ↦ by
    have := Fact.mk hs
    simpa only [add_zero] using
      (intervalIntegral.integral_hasDerivWithinAt_right
        ((hε_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
        (hε_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hε_cont.continuousWithinAt hs)).add_const ‖x₀ - z₀‖
  have hB_cont : ContinuousOn B (Set.Icc 0 t) := fun s hs ↦ (hB_Icc s hs).continuousWithinAt
  have hB_right : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt B (ε_δ s) (Set.Ici s) s := fun s hs ↦
    (hB_Icc s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have ha : ‖x 0 - z 0‖ ≤ B 0 := by
    simp only [B, hx_init, hz_init, intervalIntegral.integral_same, zero_add, le_rfl]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (hx_cont.sub hz_cont) (fun s hs ↦ (hx_deriv s hs).sub (hz_deriv s hs))
    ha hB_cont hB_right (fun s hs ↦ hbound s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr ht)

/-- **Integral flow-difference bound with sharp constant `c(t) = 1`.** -/
theorem norm_evolution_sub_le_integral_add {f : ℝ → E → E} {x₀ z₀ : E} {t : ℝ} {x z : ℝ → E}
    (ht : 0 ≤ t) (hx : IsEvolutionTrajectory f x₀ 0 t x) (hz : IsEvolutionTrajectory f z₀ 0 t z)
    (hcont : ContinuousOn (fun s ↦ ‖f s (x s) - f s (z s)‖) (Set.Icc 0 t)) :
    ‖x t - z t‖ ≤ (∫ s in (0 : ℝ)..t, ‖f s (x s) - f s (z s)‖) + ‖x₀ - z₀‖ :=
  norm_evolution_sub_le_integral_eps ht hx hz hcont fun _ _ ↦ le_rfl

/-- **Uniform `ε` flow-perturbation bound with explicit `C(t) = t + 1`.** -/
theorem norm_evolution_sub_le_add_one_mul {f : ℝ → E → E} {x₀ z₀ : E} {t ε : ℝ} {x z : ℝ → E}
    {ε_δ : ℝ → ℝ} (ht : 0 ≤ t)
    (hx : IsEvolutionTrajectory f x₀ 0 t x) (hz : IsEvolutionTrajectory f z₀ 0 t z)
    (hε_cont : ContinuousOn ε_δ (Set.Icc 0 t))
    (hbound : ∀ s ∈ Set.Icc 0 t, ‖f s (x s) - f s (z s)‖ ≤ ε_δ s)
    (hε_le : ∀ s ∈ Set.Icc 0 t, ε_δ s ≤ ε) (h0 : ‖x₀ - z₀‖ ≤ ε) :
    ‖x t - z t‖ ≤ (∫ s in (0 : ℝ)..t, ε_δ s) + ‖x₀ - z₀‖ ∧
      (∫ s in (0 : ℝ)..t, ε_δ s) + ‖x₀ - z₀‖ ≤ (t + 1) * ε := by
  refine ⟨norm_evolution_sub_le_integral_eps ht hx hz hε_cont hbound, ?_⟩
  have hint : (∫ s in (0 : ℝ)..t, ε_δ s) ≤ t * ε := by
    calc ∫ s in (0 : ℝ)..t, ε_δ s
        ≤ ∫ _ in (0 : ℝ)..t, ε :=
          intervalIntegral.integral_mono_on ht (hε_cont.intervalIntegrable_of_Icc ht)
            intervalIntegrable_const hε_le
      _ = t * ε := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  linarith

/-- **Lipschitz Grönwall initial-point stability** (`‖x t - z t‖ ≤ ε * exp (K * (t - t₀))`). -/
theorem norm_evolution_sub_le_mul_exp_of_lipschitz {f : ℝ → E → E} {K : ℝ≥0} {x₀ z₀ : E}
    {t₀ T ε : ℝ} {x z : ℝ → E} (hf_lip : ∀ s, LipschitzWith K (f s))
    (hx : IsEvolutionTrajectory f x₀ t₀ T x) (hz : IsEvolutionTrajectory f z₀ t₀ T z)
    (h0 : ‖x₀ - z₀‖ ≤ ε) :
    ∀ t ∈ Set.Icc t₀ T, ‖x t - z t‖ ≤ ε * Real.exp ((K : ℝ) * (t - t₀)) := by
  rcases isEvolutionTrajectory_iff.mp hx with ⟨_, hx_cont, hx_init, hx_deriv⟩
  rcases isEvolutionTrajectory_iff.mp hz with ⟨_, hz_cont, hz_init, hz_deriv⟩
  intro t ht
  simpa only [dist_eq_norm] using dist_le_of_trajectories_ODE hf_lip hx_cont hx_deriv hz_cont
    hz_deriv (by simpa only [dist_eq_norm, hx_init, hz_init] using h0) t ht

/-- Continuous evolution regularization family `ℐ₆`, consisting of noise-indexed terminal-state
maps `w : ℝ → E` arising from evolution trajectories `x_δ δ` on `[t₀, T]` (`0 < δ`) with initial
states `x₀_δ δ → x₀` and uniform trajectory drift error `η δ → 0` relative to `-(τ t) • g` as
`δ → 0⁺`. -/
@[nolint defsWithUnderscore]
def evolutionFamilyI6 (g : E → E) (τ : ℝ → ℝ) (x₀ : E) (t₀ T : ℝ) : Set (ℝ → E) :=
  {w | ∃ (f_δ : ℝ → ℝ → E → E) (x₀_δ : ℝ → E) (x_δ : ℝ → ℝ → E) (η : ℝ → ℝ),
    t₀ ≤ T ∧
    (∀ δ > 0, IsEvolutionTrajectory (f_δ δ) (x₀_δ δ) t₀ T (x_δ δ) ∧ w δ = x_δ δ T) ∧
    Tendsto x₀_δ (𝓝[>] 0) (nhds x₀) ∧
    (∀ δ > 0, ∀ t ∈ Set.Ico t₀ T, ‖f_δ δ t (x_δ δ t) - (-(τ t) • g (x_δ δ t))‖ ≤ η δ) ∧
    Tendsto η (𝓝[>] 0) (nhds 0)}

theorem evolutionFamilyI6_def (g : E → E) (τ : ℝ → ℝ) (x₀ : E) (t₀ T : ℝ) :
    evolutionFamilyI6 g τ x₀ t₀ T =
      {w | ∃ (f_δ : ℝ → ℝ → E → E) (x₀_δ : ℝ → E) (x_δ : ℝ → ℝ → E) (η : ℝ → ℝ),
        t₀ ≤ T ∧
        (∀ δ > 0, IsEvolutionTrajectory (f_δ δ) (x₀_δ δ) t₀ T (x_δ δ) ∧ w δ = x_δ δ T) ∧
        Tendsto x₀_δ (𝓝[>] 0) (nhds x₀) ∧
        (∀ δ > 0, ∀ t ∈ Set.Ico t₀ T, ‖f_δ δ t (x_δ δ t) - (-(τ t) • g (x_δ δ t))‖ ≤ η δ) ∧
        Tendsto η (𝓝[>] 0) (nhds 0)} := by rfl

@[simp, grind =] theorem mem_evolutionFamilyI6_iff {g : E → E} {τ : ℝ → ℝ} {x₀ : E} {t₀ T : ℝ}
    {w : ℝ → E} :
    w ∈ evolutionFamilyI6 g τ x₀ t₀ T ↔
      ∃ (f_δ : ℝ → ℝ → E → E) (x₀_δ : ℝ → E) (x_δ : ℝ → ℝ → E) (η : ℝ → ℝ),
        t₀ ≤ T ∧
        (∀ δ > 0, IsEvolutionTrajectory (f_δ δ) (x₀_δ δ) t₀ T (x_δ δ) ∧ w δ = x_δ δ T) ∧
        Tendsto x₀_δ (𝓝[>] 0) (nhds x₀) ∧
        (∀ δ > 0, ∀ t ∈ Set.Ico t₀ T, ‖f_δ δ t (x_δ δ t) - (-(τ t) • g (x_δ δ t))‖ ≤ η δ) ∧
        Tendsto η (𝓝[>] 0) (nhds 0) := by exact Iff.rfl

/-- Quantitative Grönwall error bound between a perturbed evolution trajectory `x_δ` and a
`K`-Lipschitz reference trajectory `x_exact` under drift error `≤ η`. -/
theorem norm_evolution_sub_le_gronwallBound {v₀ f_δ : ℝ → E → E} {K : ℝ≥0} {x₀ x₀_δ : E}
    {t₀ T η : ℝ} {x_exact x_δ : ℝ → E} (hv : ∀ t, LipschitzWith K (v₀ t))
    (hexact : IsEvolutionTrajectory v₀ x₀ t₀ T x_exact)
    (htraj : IsEvolutionTrajectory f_δ x₀_δ t₀ T x_δ)
    (hdrift : ∀ t ∈ Set.Ico t₀ T, ‖f_δ t (x_δ t) - v₀ t (x_δ t)‖ ≤ η) :
    ∀ t ∈ Set.Icc t₀ T, ‖x_δ t - x_exact t‖ ≤ gronwallBound ‖x₀_δ - x₀‖ K η (t - t₀) := by
  rcases isEvolutionTrajectory_iff.mp hexact with ⟨_, hex_cont, hex_init, hex_deriv⟩
  rcases isEvolutionTrajectory_iff.mp htraj with ⟨_, hd_cont, hd_init, hd_deriv⟩
  intro t ht
  have h := dist_le_of_approx_trajectories_ODE hv hd_cont hd_deriv
    (fun s hs ↦ by simpa only [dist_eq_norm] using hdrift s hs) hex_cont hex_deriv
    (fun _ _ ↦ by rw [dist_self]) (by rw [dist_eq_norm, hd_init, hex_init]) t ht
  simpa only [dist_eq_norm, add_zero] using h

/-- **Asymptotic convergence of perturbed evolution trajectories (`x_δ δ T → x_exact T`)** under
uniform drift error `η δ → 0` and initial-state convergence `x₀_δ δ → x₀`. -/
theorem tendsto_evolution_of_uniform_drift_tendsto {α : Type*} {l : Filter α}
    {v₀ : ℝ → E → E} {f_δ : α → ℝ → E → E} {K : ℝ≥0} {x₀ : E} {x₀_δ : α → E}
    {t₀ T : ℝ} {x_exact : ℝ → E} {x_δ : α → ℝ → E} {η : α → ℝ}
    (hv : ∀ t, LipschitzWith K (v₀ t)) (hexact : IsEvolutionTrajectory v₀ x₀ t₀ T x_exact)
    (htraj : ∀ᶠ δ in l, IsEvolutionTrajectory (f_δ δ) (x₀_δ δ) t₀ T (x_δ δ))
    (hdrift : ∀ᶠ δ in l, ∀ t ∈ Set.Ico t₀ T, ‖f_δ δ t (x_δ δ t) - v₀ t (x_δ δ t)‖ ≤ η δ)
    (hη : Tendsto η l (nhds 0)) (hx₀ : Tendsto x₀_δ l (nhds x₀)) :
    Tendsto (fun δ ↦ x_δ δ T) l (nhds (x_exact T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx₀_norm := tendsto_iff_norm_sub_tendsto_zero.mp hx₀
  have hgb_zero : Tendsto (fun δ ↦ gronwallBound ‖x₀_δ δ - x₀‖ K (η δ) (T - t₀)) l (nhds 0) := by
    by_cases hK : (K : ℝ) = 0
    · simp only [hK, gronwallBound_K0]
      simpa only [zero_mul, add_zero] using hx₀_norm.add (hη.mul_const (T - t₀))
    · simp only [gronwallBound_of_K_ne_0 hK]
      simpa only [zero_mul, zero_div, add_zero] using
        (hx₀_norm.mul_const (Real.exp ((K : ℝ) * (T - t₀)))).add
          ((hη.div_const (K : ℝ)).mul_const (Real.exp ((K : ℝ) * (T - t₀)) - 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgb_zero
  filter_upwards [htraj, hdrift] with δ htraj_δ hdrift_δ
  exact norm_evolution_sub_le_gronwallBound hv hexact htraj_δ hdrift_δ T
    (right_mem_Icc.mpr hexact.1)

/-- **Regularization convergence for `evolutionFamilyI6`:** whenever the limit steepest-descent
vector field `u ↦ -(τ t) • g u` is uniformly `K`-Lipschitz and `x_exact` solves the limit evolution
equation from `x₀` on `[t₀, T]`, every `w ∈ evolutionFamilyI6 g τ x₀ t₀ T` converges to
`x_exact T` as `δ → 0⁺`. -/
theorem tendsto_of_mem_evolutionFamilyI6 {g : E → E} {τ : ℝ → ℝ} {K : ℝ≥0} {x₀ : E} {t₀ T : ℝ}
    {x_exact w : ℝ → E} (hv : ∀ t, LipschitzWith K (fun u ↦ -(τ t) • g u))
    (hexact : IsEvolutionTrajectory (fun t u ↦ -(τ t) • g u) x₀ t₀ T x_exact)
    (hw : w ∈ evolutionFamilyI6 g τ x₀ t₀ T) :
    Tendsto w (𝓝[>] 0) (nhds (x_exact T)) := by
  rcases mem_evolutionFamilyI6_iff.mp hw with ⟨f_δ, x₀_δ, x_δ, η, _, htraj_eq, hx₀, hdrift, hη⟩
  have htraj_ev : ∀ᶠ δ in 𝓝[>] 0, IsEvolutionTrajectory (f_δ δ) (x₀_δ δ) t₀ T (x_δ δ) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun δ hδ ↦ (htraj_eq δ hδ).1
  have hdrift_ev : ∀ᶠ δ in 𝓝[>] 0,
      ∀ t ∈ Set.Ico t₀ T, ‖f_δ δ t (x_δ δ t) - (-(τ t) • g (x_δ δ t))‖ ≤ η δ :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun δ hδ ↦ hdrift δ hδ
  have hw_eq : (fun δ ↦ x_δ δ T) =ᶠ[𝓝[>] 0] w :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun δ hδ ↦ (htraj_eq δ hδ).2.symm
  exact (tendsto_evolution_of_uniform_drift_tendsto hv hexact htraj_ev hdrift_ev hη hx₀).congr'
    hw_eq

/-- **Non-degeneracy of `evolutionFamilyI6` (`evolutionFamilyI6 ≠ Set.univ`)** on any nontrivial
normed space with a uniformly Lipschitz limit flow. -/
theorem evolutionFamilyI6_ne_univ [Nontrivial E] {g : E → E} {τ : ℝ → ℝ} {K : ℝ≥0} {x₀ : E}
    {t₀ T : ℝ} {x_exact : ℝ → E} (hv : ∀ t, LipschitzWith K (fun u ↦ -(τ t) • g u))
    (hexact : IsEvolutionTrajectory (fun t u ↦ -(τ t) • g u) x₀ t₀ T x_exact) :
    evolutionFamilyI6 g τ x₀ t₀ T ≠ Set.univ := by
  intro huniv
  obtain ⟨y, hy⟩ := exists_ne (x_exact T)
  have hmem : (fun _ : ℝ ↦ y) ∈ evolutionFamilyI6 g τ x₀ t₀ T := by rw [huniv]; trivial
  have htend := tendsto_of_mem_evolutionFamilyI6 hv hexact hmem
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hy (tendsto_nhds_unique tendsto_const_nhds htend)

end PerturbationAndFamilyI6

/-- Non-degenerate exponential trajectory family on `EuclideanSpace ℝ (Fin 2)` witnessing both
genuine membership `(fun δ ↦ x_δ δ 1) ∈ evolutionFamilyI6 (lsGrad A b) (fun _ ↦ 1) 0 0 1` (with
`x_δ δ 1 ≠ x_exact 1` for every `0 < δ` and `x_δ δ 1 → x_exact 1` as `δ → 0⁺`) and genuine
non-membership `(fun _ ↦ 0) ∉ evolutionFamilyI6 (lsGrad A b) (fun _ ↦ 1) 0 0 1`. -/
theorem exists_nontrivial_evolutionFamilyI6_finTwo :
    ∃ (b : EuclideanSpace ℝ (Fin 2))
      (f_δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x_exact : ℝ → EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      Function.Bijective A ∧ b ≠ 0 ∧
      IsEvolutionTrajectory (fun _ u ↦ -(1 : ℝ) • lsGrad A b u) 0 0 1 x_exact ∧
      (∀ δ > 0, IsEvolutionTrajectory (f_δ δ) 0 0 1 (x_δ δ) ∧ x_δ δ 1 ≠ x_exact 1) ∧
      (fun δ ↦ x_δ δ 1) ∈ evolutionFamilyI6 (lsGrad A b) (fun _ ↦ 1) 0 0 1 ∧
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∉
        evolutionFamilyI6 (lsGrad A b) (fun _ ↦ 1) 0 0 1 ∧
      Tendsto (fun δ ↦ x_δ δ 1) (𝓝[>] 0) (nhds (x_exact 1)) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let b_δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ !₂[1, δ]
  let f_δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun δ _ u ↦ b_δ δ - u
  let x_δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun δ t ↦ (1 - Real.exp (-t)) • b_δ δ
  let x_exact : ℝ → EuclideanSpace ℝ (Fin 2) := x_δ 0
  have hscalar_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    fun t ↦ by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).fun_neg.exp) using 1; ring
  have htraj_all : ∀ δ : ℝ, IsEvolutionTrajectory (f_δ δ) 0 0 1 (x_δ δ) := fun δ ↦ by
    refine isEvolutionTrajectory_iff.mpr ⟨zero_le_one, ?_, by simp [x_δ], fun t _ ↦ ?_⟩
    · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn.smul
        continuousOn_const
    · have hd := ((hscalar_deriv t).smul_const (b_δ δ)).hasDerivWithinAt (s := Set.Ici t)
      have heq : Real.exp (-t) • b_δ δ = f_δ δ t (x_δ δ t) := by
        dsimp only [f_δ, x_δ]; rw [sub_smul, one_smul, sub_sub_cancel]
      rwa [heq] at hd
  have hdrift_norm : ∀ (δ t : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ‖f_δ δ t u - (-(1 : ℝ) • lsGrad A b u)‖ = |δ| := fun δ t u ↦ by
    have hsq : ‖f_δ δ t u - (-(1 : ℝ) • lsGrad A b u)‖ ^ 2 = δ ^ 2 := by
      rw [neg_one_smul, lsGrad_id_apply, norm_sq_finTwo]; dsimp only [f_δ, b_δ, b]; simp
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1
  have hexact : IsEvolutionTrajectory (fun _ u ↦ -(1 : ℝ) • lsGrad A b u) 0 0 1 x_exact := by
    have h0 := htraj_all 0
    have hf0 : f_δ 0 = fun _ u ↦ -(1 : ℝ) • lsGrad A b u := by
      ext t u i; rw [neg_one_smul, lsGrad_id_apply]
      dsimp only [f_δ, b_δ, b]; fin_cases i <;> simp [sub_eq_add_neg]
    rwa [hf0] at h0
  have hv_lip : ∀ t : ℝ,
      LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(1 : ℝ) • lsGrad A b u) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, neg_one_smul, neg_one_smul, lsGrad_id_apply,
        lsGrad_id_apply, NNReal.coe_one, one_mul,
        show -(u₁ - b) - -(u₂ - b) = -(u₁ - u₂) by abel, norm_neg]
  have habs0 : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝[>] 0) (nhds 0) :=
    (continuous_abs.tendsto' 0 0 abs_zero).mono_left inf_le_left
  have hmem : (fun δ ↦ x_δ δ 1) ∈ evolutionFamilyI6 (lsGrad A b) (fun _ ↦ 1) 0 0 1 :=
    mem_evolutionFamilyI6_iff.mpr
      ⟨f_δ, fun _ ↦ 0, x_δ, fun δ ↦ |δ|, zero_le_one,
        fun δ _ ↦ ⟨htraj_all δ, rfl⟩, tendsto_const_nhds,
        fun δ _ t _ ↦ (hdrift_norm δ t (x_δ δ t)).le, habs0⟩
  refine ⟨b, f_δ, x_δ, x_exact, Function.bijective_id, finTwo_ne_zero one_ne_zero, hexact,
    fun δ hδ ↦ ⟨htraj_all δ, ?_⟩, hmem, ?_, tendsto_of_mem_evolutionFamilyI6 hv_lip hexact hmem⟩
  · intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [x_δ, x_exact, b_δ, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, mul_zero] at hc
    linarith [mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))) hδ]
  · intro h0mem
    have htend0 := tendsto_of_mem_evolutionFamilyI6 hv_lip hexact h0mem
    have hnb : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hzero_eq : (0 : EuclideanSpace ℝ (Fin 2)) = x_exact 1 :=
      tendsto_nhds_unique tendsto_const_nhds htend0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero_eq
    simp only [x_exact, x_δ, b_δ, Fin.isValue, PiLp.zero_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] at hc
    linarith [sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))]

end ContinuousEvolution

end Papers.arxiv_2106_07795
