module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidharth S. Menon, Ameya D. Jagtap, "FEKAN:
   Feature-Enriched Kolmogorov-Arnold Networks", arXiv:2602.16530 (v1),
   https://arxiv.org/abs/2602.16530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_16530.Defs

import Mathlib.Tactic.FinCases

/-!
# Rademacher Complexity Under Feature Augmentation (Theorem 3)

Formalization of Theorem 3 (`\label{AppenB_Th3}`, `App. B.6`, `main.tex:1929`) from Menon and
Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*, `arXiv:2602.16530v1`) under
standard Lean axioms, built on `ProbabilityTheory.empiricalRademacherComplexity` and
`augmentedClass` / `baseLift` from `Papers.arxiv_2602_16530.Defs`:

1. **Base-Lift Identities**: `empiricalRademacherComplexity_baseLift` and
   `absEmpiricalRademacherComplexity_baseLift`.
2. **General Theorem 3 Bounds (`§2`, `App. B.6`)**:
   - `theorem3_monotonicity`: `𝔑_n(ℱ_d) ≤ 𝔑_n(ℱ_{d+m})` when `0 ∈ ℋ`.
   - `theorem3_additive_upper_bound`: `𝔑_n(ℱ_{d+m}) ≤ 𝔑_n(ℱ_d) + 𝔑_n(ℋ)`.
   - `empiricalRademacherComplexity_augmentedClass_eq_add`: exact equality
     `𝔑_n(ℱ_{d+m}) = 𝔑_n(ℱ_d) + 𝔑_n(ℋ)` for nonempty bounded classes (showing the additive
     upper bound of Theorem 3(2) is tight under one-sided Rademacher complexity).
   - `absTheorem3_monotonicity` and `absTheorem3_additive_upper_bound`: counterparts for
     `absEmpiricalRademacherComplexity`.
3. **Domain & Euclidean Specializations**:
   - `theorem3_rademacher_augmentation` on `X : Set (Fin d → ℝ)` and `X × (Fin m → ℝ)`.
   - `theorem3_rademacher_augmentation_euclidean` on `X : Set (EuclideanSpace ℝ (Fin d))`.
4. **Joint Non-Vacuity & Sharpness Witnesses (`d = 2, m = 1, n = 2`)**:
   - `exists_theorem3_equality_witness` (`0 < rad(ℱ_d) < rad(ℱ_{d+m}) = rad(ℱ_d) + rad(ℋ)`).
   - `exists_theorem3_zero_gain_witness` (`0 < rad(ℱ_d) = rad(ℱ_{d+m})`).
   - `exists_absTheorem3_strict_witness` (`0 < absRad(ℱ_d) < absRad(ℱ_{d+m}) <
     absRad(ℱ_d) + absRad(ℋ)`).
-/

public section

namespace Papers.arxiv_2602_16530

open ProbabilityTheory
open scoped BigOperators

/-! ### 1. Private Rademacher-Sum Helpers and Base-Lift Identities -/

section BaseLiftAndHelpers

private noncomputable abbrev radSum {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma radSum_add {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (u v : κ → ℝ) :
    radSum ε (fun i ↦ u i + v i) = radSum ε u + radSum ε v := by
  simp only [radSum, mul_add, Finset.sum_add_distrib]

private lemma abs_radSum_le_of_bdd {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) {v : κ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) : |radSum ε v| ≤ C := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [radSum, Fintype.card_eq_zero] using hC
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [radSum, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hsum : |∑ i : κ, ((ε i : ℤ) : ℝ) * v i| ≤ ∑ _i : κ, C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hunit : |((ε i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [hunit, one_mul]
    exact hv i
  calc
    (Fintype.card κ : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * v i|
      ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, C :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)
    _ = C := by simp [hp.ne']

private lemma bddAbove_radSum {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦ radSum ε (fun i ↦ f (x i))) '' ℱ) ∧
      BddAbove ((fun f : α → ℝ ↦ |radSum ε (fun i ↦ f (x i))|) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hle (f) (hf : f ∈ ℱ) : |radSum ε (fun i ↦ f (x i))| ≤ max C 0 :=
    abs_radSum_le_of_bdd ε (le_max_right C 0) fun i ↦ (hC f hf i).trans (le_max_left C 0)
  exact ⟨⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ (le_abs_self _).trans (hle f hf)⟩,
    ⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ hle f hf⟩⟩

private lemma bdd_augmentedClass {α β κ : Type*} {ℱ : Set (α → ℝ)} {ℋ : Set (β → ℝ)}
    {x : κ → α} {x' : κ → β}
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    ∃ C, ∀ f ∈ augmentedClass ℱ ℋ, ∀ i : κ, |f (x i, x' i)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hbddF
  obtain ⟨C₂, hC₂⟩ := hbddH
  refine ⟨C₁ + C₂, fun f hf i ↦ ?_⟩
  rw [mem_augmentedClass_iff] at hf
  obtain ⟨g, hg, h, hh, rfl⟩ := hf
  exact (abs_add_le _ _).trans (add_le_add (hC₁ g hg i) (hC₂ h hh i))

/-- Empirical Rademacher complexity is invariant under lifting `ℱ : Set (α → ℝ)` to
`baseLift ℱ : Set (α × β → ℝ)` on paired samples `(x i, x' i)`. -/
theorem empiricalRademacherComplexity_baseLift {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (x : κ → α) (x' : κ → β) :
    empiricalRademacherComplexity (baseLift ℱ) (fun i ↦ (x i, x' i)) =
      empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity,
    empiricalRademacherComplexity_eq_rademacherComplexity]
  congr 1
  ext v
  simp [mem_baseLift_iff]

/-- Absolute empirical Rademacher complexity is invariant under lifting `ℱ : Set (α → ℝ)` to
`baseLift ℱ : Set (α × β → ℝ)` on paired samples `(x i, x' i)`. -/
theorem absEmpiricalRademacherComplexity_baseLift {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (x : κ → α) (x' : κ → β) :
    absEmpiricalRademacherComplexity (baseLift ℱ) (fun i ↦ (x i, x' i)) =
      absEmpiricalRademacherComplexity ℱ x := by
  rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity,
    absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
  congr 1
  ext v
  simp [mem_baseLift_iff]

end BaseLiftAndHelpers

/-! ### 2. Theorem 3 (`App. B.6`): Monotonicity, Additive Upper Bound, and Exactness -/

section GeneralTheorem3

/-- **Theorem 3(1) (Monotonicity)**: if `0 ∈ ℋ`, then feature augmentation never decreases
empirical Rademacher complexity (`\hat{\mathfrak{R}}_n(\mathcal{F}_d) \le
\hat{\mathfrak{R}}_n(\mathcal{F}_{d+m})`). -/
theorem theorem3_monotonicity {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) (h0 : (0 : β → ℝ) ∈ ℋ)
    (x : κ → α) (x' : κ → β)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    empiricalRademacherComplexity ℱ x ≤
      empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) := by
  rw [← empiricalRademacherComplexity_baseLift ℱ x x']
  exact empiricalRademacherComplexity_mono (baseLift_subset_augmentedClass h0)
    (bdd_augmentedClass hbddF hbddH)

/-- **Theorem 3(2) (Additive Upper Bound)**: empirical Rademacher complexity of the
feature-augmented class `augmentedClass ℱ ℋ` is at most the sum of the complexities of `ℱ` and
`ℋ` (`\hat{\mathfrak{R}}_n(\mathcal{F}_{d+m}) \le \hat{\mathfrak{R}}_n(\mathcal{F}_d) +
\hat{\mathfrak{R}}_n(\mathcal{H})`). -/
theorem theorem3_additive_upper_bound {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) (x : κ → α) (x' : κ → β)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ≤
      empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity ℋ x' := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · have hempty : augmentedClass (∅ : Set (α → ℝ)) ℋ = ∅ := by ext; simp
    rw [hempty, empiricalRademacherComplexity_empty, empiricalRademacherComplexity_empty,
      zero_add]
    exact empiricalRademacherComplexity_nonneg hbddH
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · have hempty : augmentedClass ℱ (∅ : Set (β → ℝ)) = ∅ := by ext; simp
    rw [hempty, empiricalRademacherComplexity_empty, empiricalRademacherComplexity_empty,
      add_zero]
    exact empiricalRademacherComplexity_nonneg hbddF
  let _ := Classical.decEq κ
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def,
    empiricalRademacherComplexity_def, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  have hne : ((fun f : α × β → ℝ ↦ radSum ε (fun i ↦ f (x i, x' i))) ''
      augmentedClass ℱ ℋ).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (mem_augmentedClass_of_mem hg₀ hh₀)⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_augmentedClass_iff] at hf
  obtain ⟨g, hg, h, hh, rfl⟩ := hf
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (le_csSup (bddAbove_radSum hbddF ε).1 ⟨g, hg, rfl⟩)
    (le_csSup (bddAbove_radSum hbddH ε).1 ⟨h, hh, rfl⟩)

/-- Exact additive identity for one-sided empirical Rademacher complexity on nonempty bounded
classes: because `g ∈ ℱ` and `h ∈ ℋ` vary independently in `augmentedClass ℱ ℋ`, Theorem 3(2)
is saturated with equality whenever `ℱ` and `ℋ` are nonempty and sample-bounded. -/
theorem empiricalRademacherComplexity_augmentedClass_eq_add {α β κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {ℋ : Set (β → ℝ)} (hℱ : ℱ.Nonempty) (hℋ : ℋ.Nonempty)
    (x : κ → α) (x' : κ → β)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) =
      empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity ℋ x' := by
  refine le_antisymm (theorem3_additive_upper_bound ℱ ℋ x x' hbddF hbddH) ?_
  let _ := Classical.decEq κ
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def,
    empiricalRademacherComplexity_def, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  refine le_sub_iff_add_le.mp (csSup_le (hℱ.image _) fun a ⟨g, hg, ha⟩ ↦ ?_)
  refine le_sub_iff_add_le.mpr (add_comm a _ ▸ le_sub_iff_add_le.mp
    (csSup_le (hℋ.image _) fun b ⟨h, hh, hb⟩ ↦ le_sub_iff_add_le.mpr ?_))
  have hmem : b + a ∈ (fun f : α × β → ℝ ↦ radSum ε (fun i ↦ f (x i, x' i))) ''
      augmentedClass ℱ ℋ := by
    refine ⟨_, mem_augmentedClass_of_mem hg hh, ?_⟩
    dsimp only at ha hb ⊢
    rw [radSum_add]
    dsimp only [radSum]
    rw [ha, hb, add_comm]
  exact le_csSup (bddAbove_radSum (bdd_augmentedClass hbddF hbddH) ε).1 hmem

/-- **Absolute Theorem 3(1) (Monotonicity)** for `absEmpiricalRademacherComplexity`. -/
theorem absTheorem3_monotonicity {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) (h0 : (0 : β → ℝ) ∈ ℋ)
    (x : κ → α) (x' : κ → β)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    absEmpiricalRademacherComplexity ℱ x ≤
      absEmpiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) := by
  rw [← absEmpiricalRademacherComplexity_baseLift ℱ x x']
  exact absEmpiricalRademacherComplexity_mono (baseLift_subset_augmentedClass h0)
    (bdd_augmentedClass hbddF hbddH)

/-- **Absolute Theorem 3(2) (Additive Upper Bound)** for `absEmpiricalRademacherComplexity`. -/
theorem absTheorem3_additive_upper_bound {α β κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) (x : κ → α) (x' : κ → β)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : κ, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : κ, |h (x' i)| ≤ C) :
    absEmpiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ≤
      absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity ℋ x' := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · have hempty : augmentedClass (∅ : Set (α → ℝ)) ℋ = ∅ := by ext; simp
    rw [hempty, absEmpiricalRademacherComplexity_empty, absEmpiricalRademacherComplexity_empty,
      zero_add]
    exact absEmpiricalRademacherComplexity_nonneg ℋ x'
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · have hempty : augmentedClass ℱ (∅ : Set (β → ℝ)) = ∅ := by ext; simp
    rw [hempty, absEmpiricalRademacherComplexity_empty, absEmpiricalRademacherComplexity_empty,
      add_zero]
    exact absEmpiricalRademacherComplexity_nonneg ℱ x
  let _ := Classical.decEq κ
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def,
    absEmpiricalRademacherComplexity_def, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  have hne : ((fun f : α × β → ℝ ↦ |radSum ε (fun i ↦ f (x i, x' i))|) ''
      augmentedClass ℱ ℋ).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (mem_augmentedClass_of_mem hg₀ hh₀)⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_augmentedClass_iff] at hf
  obtain ⟨g, hg, h, hh, rfl⟩ := hf
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (le_csSup (bddAbove_radSum hbddF ε).2 ⟨g, hg, rfl⟩)
    (le_csSup (bddAbove_radSum hbddH ε).2 ⟨h, hh, rfl⟩))

end GeneralTheorem3

/-! ### 3. Coordinate-Domain and Euclidean-Space Theorem 3 (`App. B.6`) Specializations -/

section EuclideanSpecializations

/-- **Theorem 3 (`\label{AppenB_Th3}`, `App. B.6`)** specialized to `X : Set (Fin d → ℝ)`,
augmented feature space `X × (Fin m → ℝ)`, and `n`-point samples `(x, x')`. -/
theorem theorem3_rademacher_augmentation {d m n : ℕ} {X : Set (Fin d → ℝ)}
    (ℱ : Set (X → ℝ)) (ℋ : Set ((Fin m → ℝ) → ℝ)) (h0 : (0 : (Fin m → ℝ) → ℝ) ∈ ℋ)
    (x : Fin n → X) (x' : Fin n → Fin m → ℝ)
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin n, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : Fin n, |h (x' i)| ≤ C) :
    empiricalRademacherComplexity ℱ x ≤
        empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ∧
      empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ≤
        empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity ℋ x' :=
  ⟨theorem3_monotonicity ℱ ℋ h0 x x' hbddF hbddH,
    theorem3_additive_upper_bound ℱ ℋ x x' hbddF hbddH⟩

/-- **Theorem 3 (`\label{AppenB_Th3}`, `App. B.6`)** on `EuclideanSpace ℝ (Fin d)` and
`EuclideanSpace ℝ (Fin m)`. -/
theorem theorem3_rademacher_augmentation_euclidean {d m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (ℱ : Set (X → ℝ))
    (ℋ : Set (EuclideanSpace ℝ (Fin m) → ℝ)) (h0 : (0 : EuclideanSpace ℝ (Fin m) → ℝ) ∈ ℋ)
    (x : Fin n → X) (x' : Fin n → EuclideanSpace ℝ (Fin m))
    (hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin n, |g (x i)| ≤ C)
    (hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : Fin n, |h (x' i)| ≤ C) :
    empiricalRademacherComplexity ℱ x ≤
        empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ∧
      empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ≤
        empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity ℋ x' :=
  ⟨theorem3_monotonicity ℱ ℋ h0 x x' hbddF hbddH,
    theorem3_additive_upper_bound ℱ ℋ x x' hbddF hbddH⟩

end EuclideanSpecializations

/-! ### 4. Joint Non-Vacuity, Equality Saturation, and Strict Inequality Witnesses -/

section Witnesses

private lemma expect_finTwo_units (F : (Fin 2 → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin 2); 𝔼 ε : Fin 2 → ℤˣ, F ε) =
      (F ![1, 1] + F ![1, -1] + F ![-1, 1] + F ![-1, -1]) / 4 := by
  let _ := Classical.decEq (Fin 2)
  let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) := (finTwoArrowEquiv ℤˣ).symm
  rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl),
    Fintype.expect_eq_sum_div_card, ← Finset.univ_product_univ, Finset.sum_product,
    show Fintype.card (ℤˣ × ℤˣ) = 4 by decide,
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have he : ∀ a b : ℤˣ, e (a, b) = ![a, b] := fun a b ↦ by
    ext i; fin_cases i <;> rfl
  simp only [he]; norm_num; ring

private lemma expect_finTwo_units_eq_ite (a b : ℝ) :
    (let _ := Classical.decEq (Fin 2); 𝔼 ε : Fin 2 → ℤˣ, if ε 0 = ε 1 then a else b) =
      (a + b) / 2 := by
  rw [expect_finTwo_units]
  norm_num [show (![1, 1] : Fin 2 → ℤˣ) 0 = ![1, 1] 1 by decide,
    show (![1, -1] : Fin 2 → ℤˣ) 0 ≠ ![1, -1] 1 by decide,
    show (![-1, 1] : Fin 2 → ℤˣ) 0 ≠ ![-1, 1] 1 by decide,
    show (![-1, -1] : Fin 2 → ℤˣ) 0 = ![-1, -1] 1 by decide]
  ring

private lemma sSup_insert_fin (a : ℝ) {s : Set ℝ} (hs : s.Nonempty) (hf : s.Finite) :
    sSup (insert a s) = max a (sSup s) :=
  csSup_insert hf.bddAbove hs

private def unitSquareSet : Set (Fin 2 → ℝ) :=
  {z | z 0 ∈ Set.Icc 0 1 ∧ z 1 ∈ Set.Icc 0 1}

private def basisSample0 : unitSquareSet :=
  ⟨![1, 0], ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

private def basisSample1 : unitSquareSet :=
  ⟨![0, 1], ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩

private def basisSample : Fin 2 → unitSquareSet :=
  ![basisSample0, basisSample1]

private def diffFnPos (z : unitSquareSet) : ℝ := z.1 0 - z.1 1
private def diffFnNeg (z : unitSquareSet) : ℝ := z.1 1 - z.1 0
private def coord0Fn (z : unitSquareSet) : ℝ := z.1 0

private def featId (y : Fin 1 → ℝ) : ℝ := y 0
private def featNeg (y : Fin 1 → ℝ) : ℝ := -y 0
private def featShift (y : Fin 1 → ℝ) : ℝ := y 0 - 1

private lemma diffClass_rad :
    empiricalRademacherComplexity ({0, diffFnPos, diffFnNeg} : Set (unitSquareSet → ℝ))
      basisSample = 1 / 2 := by
  let _ := Classical.decEq (Fin 2)
  rw [empiricalRademacherComplexity_def]
  have hterm : ∀ ε : Fin 2 → ℤˣ,
      sSup ((fun f : unitSquareSet → ℝ ↦ radSum ε (fun i ↦ f (basisSample i))) ''
        ({0, diffFnPos, diffFnNeg} : Set (unitSquareSet → ℝ))) =
          if ε 0 = ε 1 then (0 : ℝ) else 1 := fun ε ↦ by
    simp only [Set.image_insert_eq, Set.image_singleton]
    rw [sSup_insert_fin _ (Set.insert_nonempty _ _) ((Set.finite_singleton _).insert _),
      csSup_pair]
    simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
      mul_zero, add_zero, basisSample, Matrix.cons_val_zero, Matrix.cons_val_one,
      diffFnPos, diffFnNeg, basisSample0, basisSample1]
    rcases Int.units_eq_one_or (ε 0) with hε0 | hε0 <;>
      rcases Int.units_eq_one_or (ε 1) with hε1 | hε1 <;>
      simp [hε0, hε1] <;> norm_num [max_def]
  simp_rw [hterm]
  rw [expect_finTwo_units_eq_ite]
  norm_num

private lemma featSignClass_rad :
    empiricalRademacherComplexity ({0, featId, featNeg} : Set ((Fin 1 → ℝ) → ℝ))
      ![![1], ![-1]] = 1 / 2 := by
  let _ := Classical.decEq (Fin 2)
  rw [empiricalRademacherComplexity_def]
  have hterm : ∀ ε : Fin 2 → ℤˣ,
      sSup ((fun h : (Fin 1 → ℝ) → ℝ ↦ radSum ε (fun i ↦ h (![![1], ![-1]] i))) ''
        ({0, featId, featNeg} : Set ((Fin 1 → ℝ) → ℝ))) =
          if ε 0 = ε 1 then (0 : ℝ) else 1 := fun ε ↦ by
    simp only [Set.image_insert_eq, Set.image_singleton]
    rw [sSup_insert_fin _ (Set.insert_nonempty _ _) ((Set.finite_singleton _).insert _),
      csSup_pair]
    simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
      mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, featId, featNeg]
    rcases Int.units_eq_one_or (ε 0) with hε0 | hε0 <;>
      rcases Int.units_eq_one_or (ε 1) with hε1 | hε1 <;>
      simp [hε0, hε1] <;> norm_num [max_def]
  simp_rw [hterm]
  rw [expect_finTwo_units_eq_ite]
  norm_num

/-- **Joint Non-Vacuity & Equality Saturation Witness (`d = 2, m = 1, n = 2`)**: instantiates
all Theorem 3 hypotheses on `unitSquareSet ⊆ Fin 2 → ℝ` with distinct sample points and
exhibits strict positive gain `0 < 𝔑_2(ℱ) < 𝔑_2(ℱ_{2+1}) = 𝔑_2(ℱ) + 𝔑_2(ℋ)`. -/
theorem exists_theorem3_equality_witness :
    ∃ (X : Set (Fin 2 → ℝ)) (ℱ : Set (X → ℝ)) (ℋ : Set ((Fin 1 → ℝ) → ℝ))
      (x : Fin 2 → X) (x' : Fin 2 → Fin 1 → ℝ),
      X ≠ Set.univ ∧ x 0 ≠ x 1 ∧ x' 0 ≠ x' 1 ∧
      (0 : (Fin 1 → ℝ) → ℝ) ∈ ℋ ∧
      (∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (x i)| ≤ C) ∧
      (∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C) ∧
      0 < empiricalRademacherComplexity ℱ x ∧
      0 < empiricalRademacherComplexity ℋ x' ∧
      empiricalRademacherComplexity ℱ x <
        empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ∧
      empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) =
        empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity ℋ x' := by
  let ℱ : Set (unitSquareSet → ℝ) := {0, diffFnPos, diffFnNeg}
  let ℋ : Set ((Fin 1 → ℝ) → ℝ) := {0, featId, featNeg}
  let x' : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
  have hX : unitSquareSet ≠ Set.univ := by
    intro h
    have hmem : (![2, 0] : Fin 2 → ℝ) ∈ unitSquareSet := h.symm ▸ Set.mem_univ _
    have hle : (2 : ℝ) ≤ 1 := hmem.1.2
    norm_num at hle
  have hx : basisSample 0 ≠ basisSample 1 := by
    intro h
    have h0 := congrArg (fun z : unitSquareSet ↦ z.1 0) h
    norm_num [basisSample, basisSample0, basisSample1] at h0
  have hx' : x' 0 ≠ x' 1 := by
    intro h
    have h0 := congrFun h 0
    norm_num [x'] at h0
  have hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (basisSample i)| ≤ C := by
    refine ⟨1, fun g hg i ↦ ?_⟩
    rcases hg with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [basisSample, basisSample0, basisSample1, diffFnPos, diffFnNeg]
  have hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C := by
    refine ⟨1, fun h hh i ↦ ?_⟩
    rcases hh with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [x', featId, featNeg]
  have heq := empiricalRademacherComplexity_augmentedClass_eq_add
    ⟨0, Set.mem_insert _ _⟩ ⟨0, Set.mem_insert _ _⟩ basisSample x' hbddF hbddH
  refine ⟨unitSquareSet, ℱ, ℋ, basisSample, x', hX, hx, hx', Set.mem_insert _ _, hbddF, hbddH,
    ?_, ?_, ?_, heq⟩
  · rw [diffClass_rad]; norm_num
  · rw [featSignClass_rad]; norm_num
  · rw [heq, diffClass_rad, featSignClass_rad]; norm_num

/-- **Zero-Gain Saturation Witness (`d = 2, m = 1, n = 2`)**: when `ℋ = {0}`, Theorem 3(1)
saturates with `0 < 𝔑_2(ℱ) = 𝔑_2(ℱ_{2+1})`. -/
theorem exists_theorem3_zero_gain_witness :
    ∃ (X : Set (Fin 2 → ℝ)) (ℱ : Set (X → ℝ)) (ℋ : Set ((Fin 1 → ℝ) → ℝ))
      (x : Fin 2 → X) (x' : Fin 2 → Fin 1 → ℝ),
      (0 : (Fin 1 → ℝ) → ℝ) ∈ ℋ ∧
      (∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (x i)| ≤ C) ∧
      (∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C) ∧
      0 < empiricalRademacherComplexity ℱ x ∧
      empiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) =
        empiricalRademacherComplexity ℱ x := by
  let ℱ : Set (unitSquareSet → ℝ) := {0, diffFnPos, diffFnNeg}
  let ℋ : Set ((Fin 1 → ℝ) → ℝ) := {0}
  let x' : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
  have hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (basisSample i)| ≤ C := by
    refine ⟨1, fun g hg i ↦ ?_⟩
    rcases hg with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [basisSample, basisSample0, basisSample1, diffFnPos, diffFnNeg]
  have hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C :=
    ⟨0, fun h hh _ ↦ by rw [Set.mem_singleton_iff.mp hh]; simp⟩
  have heq := empiricalRademacherComplexity_augmentedClass_eq_add
    ⟨0, Set.mem_insert _ _⟩ ⟨0, Set.mem_singleton _⟩ basisSample x' hbddF hbddH
  rw [empiricalRademacherComplexity_singleton, add_zero] at heq
  exact ⟨unitSquareSet, ℱ, ℋ, basisSample, x', Set.mem_singleton _, hbddF, hbddH,
    by rw [diffClass_rad]; norm_num, heq⟩

/-- **Double Strict Inequality Witness for Absolute Rademacher Complexity (`d = 2, m = 1, n = 2`)**:
exhibits bounded nonempty classes `ℱ_d` and `ℋ` (`0 ∈ ℋ`) with
`0 < |𝔑|_2(ℱ_d) < |𝔑|_2(ℱ_{d+m}) < |𝔑|_2(ℱ_d) + |𝔑|_2(ℋ)` (`1 / 2 < 3 / 4 < 1`). -/
theorem exists_absTheorem3_strict_witness :
    ∃ (X : Set (Fin 2 → ℝ)) (ℱ : Set (X → ℝ)) (ℋ : Set ((Fin 1 → ℝ) → ℝ))
      (x : Fin 2 → X) (x' : Fin 2 → Fin 1 → ℝ),
      (0 : (Fin 1 → ℝ) → ℝ) ∈ ℋ ∧
      (∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (x i)| ≤ C) ∧
      (∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C) ∧
      0 < absEmpiricalRademacherComplexity ℱ x ∧
      0 < absEmpiricalRademacherComplexity ℋ x' ∧
      absEmpiricalRademacherComplexity ℱ x <
        absEmpiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) ∧
      absEmpiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (x i, x' i)) <
        absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity ℋ x' := by
  let ℱ : Set (unitSquareSet → ℝ) := {0, coord0Fn}
  let ℋ : Set ((Fin 1 → ℝ) → ℝ) := {0, featShift, featId}
  let x' : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
  have hbddF : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin 2, |g (basisSample i)| ≤ C := by
    refine ⟨1, fun g hg i ↦ ?_⟩
    rcases hg with rfl | rfl <;> fin_cases i <;>
      norm_num [basisSample, basisSample0, basisSample1, coord0Fn]
  have hbddH : ∃ C, ∀ h ∈ ℋ, ∀ i : Fin 2, |h (x' i)| ≤ C := by
    refine ⟨1, fun h hh i ↦ ?_⟩
    rcases hh with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [x', featShift, featId]
  have hunit (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hradF : absEmpiricalRademacherComplexity ℱ basisSample = 1 / 2 := by
    let _ := Classical.decEq (Fin 2)
    rw [absEmpiricalRademacherComplexity_def]
    have hterm : ∀ ε : Fin 2 → ℤˣ,
        sSup ((fun g : unitSquareSet → ℝ ↦ |radSum ε (fun i ↦ g (basisSample i))|) '' ℱ) =
          1 / 2 := fun ε ↦ by
      dsimp only [ℱ]
      simp only [Set.image_insert_eq, Set.image_singleton]
      rw [csSup_pair]
      simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
        mul_zero, add_zero, abs_zero, basisSample, Matrix.cons_val_zero, Matrix.cons_val_one,
        coord0Fn, basisSample0, basisSample1, mul_one]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 0)]
      norm_num
    simp_rw [hterm]
    rw [expect_finTwo_units]; norm_num
  have hradH : absEmpiricalRademacherComplexity ℋ x' = 1 / 2 := by
    let _ := Classical.decEq (Fin 2)
    rw [absEmpiricalRademacherComplexity_def]
    have hterm : ∀ ε : Fin 2 → ℤˣ,
        sSup ((fun h : (Fin 1 → ℝ) → ℝ ↦ |radSum ε (fun i ↦ h (x' i))|) '' ℋ) =
          1 / 2 := fun ε ↦ by
      dsimp only [ℋ]
      simp only [Set.image_insert_eq, Set.image_singleton]
      rw [sSup_insert_fin _ (Set.insert_nonempty _ _) ((Set.finite_singleton _).insert _),
        csSup_pair]
      simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
        mul_zero, add_zero, abs_zero, x', Matrix.cons_val_zero, Matrix.cons_val_one,
        featShift, featId]
      have ha : |(2 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * (0 - 1) + ((ε 1 : ℤ) : ℝ) * (1 - 1))| =
          1 / 2 := by
        rw [sub_self, mul_zero, add_zero, zero_sub, mul_neg_one, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 0)]
        norm_num
      have hb : |(2 : ℝ)⁻¹ * (0 + ((ε 1 : ℤ) : ℝ) * 1)| = 1 / 2 := by
        rw [zero_add, mul_one, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 1)]
        norm_num
      rw [ha, hb]
      norm_num [max_def]
    simp_rw [hterm]
    rw [expect_finTwo_units]; norm_num
  have hradFH :
      absEmpiricalRademacherComplexity (augmentedClass ℱ ℋ) (fun i ↦ (basisSample i, x' i)) =
        3 / 4 := by
    let _ := Classical.decEq (Fin 2)
    rw [absEmpiricalRademacherComplexity_def]
    have hterm : ∀ ε : Fin 2 → ℤˣ,
        sSup ((fun f : unitSquareSet × (Fin 1 → ℝ) → ℝ ↦
            |radSum ε (fun i ↦ f (basisSample i, x' i))|) '' augmentedClass ℱ ℋ) =
          if ε 0 = ε 1 then (1 : ℝ) else 1 / 2 := fun ε ↦ by
      have h01 : |(2 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ))| =
          if ε 0 = ε 1 then (1 : ℝ) else 0 := by
        rcases Int.units_eq_one_or (ε 0) with hε0 | hε0 <;>
          rcases Int.units_eq_one_or (ε 1) with hε1 | hε1 <;>
          simp [hε0, hε1] <;> norm_num
      refine le_antisymm ?_ ?_
      · have hne : ((fun f : unitSquareSet × (Fin 1 → ℝ) → ℝ ↦
            |radSum ε (fun i ↦ f (basisSample i, x' i))|) '' augmentedClass ℱ ℋ).Nonempty :=
          ⟨_, Set.mem_image_of_mem _ (mem_augmentedClass_of_mem
            (Set.mem_insert _ _) (Set.mem_insert _ _))⟩
        refine csSup_le hne ?_
        rintro _ ⟨f, hf, rfl⟩
        rw [mem_augmentedClass_iff] at hf
        obtain ⟨g, hg, h, hh, rfl⟩ := hf
        dsimp only [ℱ, ℋ] at hg hh
        dsimp only
        rcases hg with rfl | rfl <;> rcases hh with rfl | rfl | rfl
        · simp only [radSum, Pi.zero_apply, add_zero, mul_zero, Finset.sum_const_zero, abs_zero]
          split_ifs <;> norm_num
        · have hval : |radSum ε (fun i ↦ (0 : unitSquareSet → ℝ) (basisSample i) +
              featShift (x' i))| = 1 / 2 := by
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
              zero_add, x', Matrix.cons_val_zero, Matrix.cons_val_one, featShift]
            rw [sub_self, mul_zero, add_zero, zero_sub, mul_neg_one, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 0)]
            norm_num
          rw [hval]; split_ifs <;> norm_num
        · have hval : |radSum ε (fun i ↦ (0 : unitSquareSet → ℝ) (basisSample i) +
              featId (x' i))| = 1 / 2 := by
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
              zero_add, x', Matrix.cons_val_zero, Matrix.cons_val_one, featId]
            rw [mul_zero, zero_add, mul_one, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 1)]
            norm_num
          rw [hval]; split_ifs <;> norm_num
        · have hval : |radSum ε (fun i ↦ coord0Fn (basisSample i) +
              (0 : (Fin 1 → ℝ) → ℝ) (x' i))| = 1 / 2 := by
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.zero_apply,
              add_zero, basisSample, basisSample0, basisSample1, coord0Fn, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [mul_zero, add_zero, mul_one, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 0)]
            norm_num
          rw [hval]; split_ifs <;> norm_num
        · have hval : |radSum ε (fun i ↦ coord0Fn (basisSample i) + featShift (x' i))| = 0 := by
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, basisSample,
              basisSample0, basisSample1, x', Matrix.cons_val_zero, Matrix.cons_val_one,
              coord0Fn, featShift]
            ring_nf; simp
          rw [hval]; split_ifs <;> norm_num
        · have hval : |radSum ε (fun i ↦ coord0Fn (basisSample i) + featId (x' i))| =
              if ε 0 = ε 1 then (1 : ℝ) else 0 := by
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, basisSample,
              basisSample0, basisSample1, x', Matrix.cons_val_zero, Matrix.cons_val_one,
              coord0Fn, featId, add_zero, zero_add, mul_one]
            exact h01
          rw [hval]; split_ifs <;> norm_num
      · have hBdd := (bddAbove_radSum (bdd_augmentedClass hbddF hbddH) ε).2
        split_ifs with hε
        · have hmem : (1 : ℝ) ∈ (fun f : unitSquareSet × (Fin 1 → ℝ) → ℝ ↦
              |radSum ε (fun i ↦ f (basisSample i, x' i))|) '' augmentedClass ℱ ℋ := by
            refine ⟨_, mem_augmentedClass_of_mem
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_⟩
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, basisSample,
              basisSample0, basisSample1, x', Matrix.cons_val_zero, Matrix.cons_val_one,
              coord0Fn, featId, add_zero, zero_add, mul_one]
            rw [h01, ite_eq_left_iff.mpr fun h ↦ absurd hε h]
          exact le_csSup hBdd hmem
        · have hmem : (1 / 2 : ℝ) ∈ (fun f : unitSquareSet × (Fin 1 → ℝ) → ℝ ↦
              |radSum ε (fun i ↦ f (basisSample i, x' i))|) '' augmentedClass ℱ ℋ := by
            refine ⟨_, mem_augmentedClass_of_mem
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _), ?_⟩
            simp only [radSum, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, basisSample,
              basisSample0, basisSample1, coord0Fn, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_zero, mul_one, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hunit (ε 0)]
            norm_num
          exact le_csSup hBdd hmem
    simp_rw [hterm]
    rw [expect_finTwo_units_eq_ite]
    norm_num
  refine ⟨unitSquareSet, ℱ, ℋ, basisSample, x', Set.mem_insert _ _, hbddF, hbddH, ?_, ?_, ?_, ?_⟩
  · rw [hradF]; norm_num
  · rw [hradH]; norm_num
  · rw [hradF, hradFH]; norm_num
  · rw [hradF, hradH, hradFH]; norm_num

end Witnesses

end Papers.arxiv_2602_16530
