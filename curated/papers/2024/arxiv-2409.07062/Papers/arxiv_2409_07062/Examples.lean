module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet D. Godolphin, James D. E. Grant,
   "Identifiability of Polynomial Models from First Principles and via a Gr\"obner Basis
   Approach", arXiv:2409.07062, https://arxiv.org/abs/2409.07062. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07062.SubsetConditions

/-!
# Worked Design and Model Examples

Formalization of the concrete designs, polynomial models, subset analyses, and inclusion-threshold
tables from `main.tex`:
- **Example 1**: the `5 × 3` design `𝒟1`, identifiability
  and hierarchy analysis of Models I, II, III, reduced sub-designs `𝒟1_{U1}`, `𝒟1_{U2}`, and
  `𝒟1_{\{x_2,x_3\}}`, and explicit `HIS` leaves.
- **Example 2 (`\label{example:2}`, Table `\label{tab8run}`)**: two-indeterminate `(4, 3)`-level
  design with `n = 8` runs, certifying via Theorem 4.6 that `{1, x_1, x_2, x_1^2, x_1 x_2}`
  appears in every leaf of the statistical fan.
- **Example 3 (`\label{example:3}`, Table 1 `\label{tab1}`)**: four-indeterminate
  `(2, 2, 3, 3)`-level planning problem, verifying the `G(α)` inclusion thresholds of Table 1
  and the `m = 4` comparison (`G(x_1) = 65`, `G(x_3^2) = 129`).
- **Example 4**: the `9 × 4`
  three-level Jones–Nachtsheim definitive screening design `𝒟2`, verifying level counts `n_j = 3`
  and certifying the Class 1, Class 2, and Class 3 `HIS` models.

## Source correspondence

- Example 1 (`\label{example:1}`, lines 123–141, 176–183, 201–245, 262–270, 368–378, 402–416,
  433–436, 494–499) → `designD1`, `modelD1I_isHI`, `modelD1II_not_isIdentifiable`,
  `modelD1II_erase_isHIS`, `modelD1III_not_isHierarchical`, `modelD1III_isIdentifiable`,
  `modelD1_13_isHIS`, `modelD1_23_isHIS`, `designD1_subDesignCount_U1`.
- Example 2 (`\label{example:2}`, lines 502–569) → `example2_guaranteed_five_terms`.
- Example 3 (`\label{example:3}`, Table 1 `\label{tab1}`, lines 593–632) →
  `example3_table1_values`, `example3_m4_thresholds`.
- Example 4 (`\label{example:4}`, lines 445–468,
  856–882) → `designD2`, `designD2_levelCount`, `modelD2Class1_isHIS`, `modelD2Class2_isHIS`,
  `modelD2Class3_isHIS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

/-! ### 1. Example 1: Design `𝒟1` and Models I–III -/

/-- The `5 × 3` design matrix `X_{𝒟1}` from equation `\eqref{desmat1}`. -/
def designD1Matrix : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i : Fin 5 ↦
    match i with
    | 0 => ![1, -1, 0]
    | 1 => ![-1, -1, 1]
    | 2 => ![0, 1, 1]
    | 3 => ![0, 1, -1]
    | 4 => ![1, -1, -1]

theorem designD1Matrix_injective : Function.Injective designD1Matrix := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | rfl
    | (exfalso
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       simp [designD1Matrix] at h0 h1 h2
       done)
    | (exfalso
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       simp [designD1Matrix] at h0 h1 h2
       linarith)

theorem designD1Matrix_one_lt_levels (j : Fin 3) :
    1 < (Finset.univ.image (fun i : Fin 5 ↦ designD1Matrix i j)).card := by
  have hsub : ({1, -1} : Finset ℝ) ⊆
      Finset.univ.image (fun i : Fin 5 ↦ designD1Matrix i j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · fin_cases j
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [designD1Matrix]⟩
      · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, by simp [designD1Matrix]⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp [designD1Matrix]⟩
    · fin_cases j
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp [designD1Matrix]⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [designD1Matrix]⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, by simp [designD1Matrix]⟩
  have hcard : ({1, -1} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair]
    norm_num
  have hle := Finset.card_le_card hsub
  omega

/-- Design `𝒟1` with `n = 5` points and `r = 3` indeterminates. -/
def designD1 : Design 5 3 where
  matrix := designD1Matrix
  distinct_points := designD1Matrix_injective
  one_lt_points := by decide
  one_lt_levels := designD1Matrix_one_lt_levels

/-- Multi-index `(a, b, c) : Fin 3 →₀ ℕ` representing `x_1^a x_2^b x_3^c`. -/
noncomputable def monom3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

theorem monom3_apply (a b c : ℕ) :
    monom3 a b c 0 = a ∧ monom3 a b c 1 = b ∧ monom3 a b c 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [monom3]

/-- Model I (`\{1, x_1, x_1^2\}`, line 179). -/
noncomputable def modelD1I : Finset (Fin 3 →₀ ℕ) :=
  {monom3 0 0 0, monom3 1 0 0, monom3 2 0 0}

/-- Model II (`\{1, x_1, x_2, x_3, x_2 x_3, x_3^2\}`, line 180). -/
noncomputable def modelD1II : Finset (Fin 3 →₀ ℕ) :=
  {monom3 0 0 0, monom3 1 0 0, monom3 0 1 0, monom3 0 0 1, monom3 0 1 1, monom3 0 0 2}

/-- Model III (`\{x_1, x_3, x_1 x_3, x_1^2 x_3\}`, line 181). -/
noncomputable def modelD1III : Finset (Fin 3 →₀ ℕ) :=
  {monom3 1 0 0, monom3 0 0 1, monom3 1 0 1, monom3 2 0 1}

/-- Model I is hierarchical and identifiable (`HI`) under `𝒟1` (lines 214, 263). -/
theorem modelD1I_isHI : designD1.IsHI modelD1I := by
  refine ⟨?_, ?_⟩
  · intro α β hα hβα
    simp only [modelD1I, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    have h0 : β 0 ≤ α 0 := hβα 0
    have h1 : β 1 ≤ α 1 := hβα 1
    have h2 : β 2 ≤ α 2 := hβα 2
    rcases hα with rfl | rfl | rfl <;>
      simp only [monom3_apply] at h0 h1 h2
    · left; ext j; fin_cases j <;> simp [monom3] <;> omega
    · interval_cases h0' : β 0
      · left; ext j; fin_cases j <;> simp [monom3, h0'] <;> omega
      · right; left; ext j; fin_cases j <;> simp [monom3, h0'] <;> omega
    · interval_cases h0' : β 0
      · left; ext j; fin_cases j <;> simp [monom3, h0'] <;> omega
      · right; left; ext j; fin_cases j <;> simp [monom3, h0'] <;> omega
      · right; right; ext j; fin_cases j <;> simp [monom3, h0'] <;> omega
  · rw [Design.isIdentifiable_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg ⟨α, hα⟩
    have hm0 : monom3 0 0 0 ∈ modelD1I := by simp [modelD1I]
    have hm1 : monom3 1 0 0 ∈ modelD1I := by simp [modelD1I]
    have hm2 : monom3 2 0 0 ∈ modelD1I := by simp [modelD1I]
    have hne01 : monom3 0 0 0 ≠ monom3 1 0 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have hne02 : monom3 0 0 0 ≠ monom3 2 0 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have hne12 : monom3 1 0 0 ≠ monom3 2 0 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have huniv : (Finset.univ : Finset modelD1I) =
        {⟨monom3 0 0 0, hm0⟩, ⟨monom3 1 0 0, hm1⟩, ⟨monom3 2 0 0, hm2⟩} := by
      ext ⟨β, hβ⟩
      simp only [modelD1I, Finset.mem_insert, Finset.mem_singleton] at hβ
      refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
      rcases hβ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hr0 := congrFun hg 0
    have hr1 := congrFun hg 1
    have hr2 := congrFun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, huniv] at hr0 hr1 hr2
    rw [Finset.sum_insert (by simp [Subtype.mk.injEq, hne01, hne02]),
      Finset.sum_insert (by simp [Subtype.mk.injEq, hne12]),
      Finset.sum_singleton] at hr0 hr1 hr2
    simp only [Design.monomialVec_apply, designD1, designD1Matrix, monom3,
      Fin.prod_univ_three] at hr0 hr1 hr2
    norm_num at hr0 hr1 hr2
    simp only [modelD1I, monom3, Finsupp.single_zero, add_zero,
      Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> linarith

/-- Model II has 6 terms (`p = 6 > 5`) and is therefore not identifiable under `𝒟1`
(lines 229, 265). -/
theorem modelD1II_not_isIdentifiable : ¬ designD1.IsIdentifiable modelD1II := by
  intro hid
  have hle := designD1.card_le_of_isIdentifiable hid
  have hcard : modelD1II.card = 6 := by
    have h01 : monom3 0 0 0 ≠ monom3 1 0 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have h02 : monom3 0 0 0 ≠ monom3 0 1 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    have h03 : monom3 0 0 0 ≠ monom3 0 0 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
    have h04 : monom3 0 0 0 ≠ monom3 0 1 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    have h05 : monom3 0 0 0 ≠ monom3 0 0 2 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
    have h12 : monom3 1 0 0 ≠ monom3 0 1 0 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have h13 : monom3 1 0 0 ≠ monom3 0 0 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have h14 : monom3 1 0 0 ≠ monom3 0 1 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have h15 : monom3 1 0 0 ≠ monom3 0 0 2 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
    have h23 : monom3 0 1 0 ≠ monom3 0 0 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    have h24 : monom3 0 1 0 ≠ monom3 0 1 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
    have h25 : monom3 0 1 0 ≠ monom3 0 0 2 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    have h34 : monom3 0 0 1 ≠ monom3 0 1 1 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    have h35 : monom3 0 0 1 ≠ monom3 0 0 2 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
    have h45 : monom3 0 1 1 ≠ monom3 0 0 2 := fun h ↦
      absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h) (by simp [monom3])
    rw [modelD1II,
      Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04, h05]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]),
      Finset.card_singleton]
  omega

/-- Model III omits the constant term `1` and is not hierarchical (line 269); moreover,
`x_1^2 x_3` cannot appear in any `HI` model under `𝒟1` by Theorem 2.5
(`(2+1)(0+1)(1+1) = 6 > 5`). -/
theorem modelD1III_not_isHierarchical : ¬ IsHierarchical modelD1III := by
  intro hH
  have h0 := zero_mem_of_isHierarchical hH ⟨monom3 1 0 0, by simp [modelD1III]⟩
  simp only [modelD1III, Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with h | h | h | h
  · exact absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  · exact absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
  · exact absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  · exact absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])

theorem modelD1III_x1sqx3_not_in_any_isHI {M : Finset (Fin 3 →₀ ℕ)} (hM : designD1.IsHI M) :
    monom3 2 0 1 ∉ M := by
  intro hmem
  have hle := designD1.prod_succ_le_of_mem_isHI hM hmem
  simp only [Fin.prod_univ_three, (monom3_apply 2 0 1).1, (monom3_apply 2 0 1).2.1,
    (monom3_apply 2 0 1).2.2] at hle
  omega

/-- For `U1 = {x_1, x_2}` in `𝒟1`, `n_{U1} = 3` (`\eqref{desmat1u}`, line 411). -/
theorem designD1_subDesignCount_U1 : designD1.subDesignCount {0, 1} = 3 := by
  rw [Design.subDesignCount_def, Design.subDesignRowSet_def]
  let f0 : ({0, 1} : Finset (Fin 3)) → ℝ := fun j ↦ designD1.matrix 0 j.1
  let f1 : ({0, 1} : Finset (Fin 3)) → ℝ := fun j ↦ designD1.matrix 1 j.1
  let f2 : ({0, 1} : Finset (Fin 3)) → ℝ := fun j ↦ designD1.matrix 2 j.1
  have himg : (Finset.univ.image fun i : Fin 5 ↦ fun j : ({0, 1} : Finset (Fin 3)) ↦
      designD1.matrix i j.1) = {f0, f1, f2} := by
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · right; right
        ext ⟨j, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [f2, designD1, designD1Matrix]
      · left
        ext ⟨j, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [f0, designD1, designD1Matrix]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hne01 : f0 ≠ f1 := fun h ↦ by
    have hv := congrFun h ⟨0, by simp⟩
    simp [f0, f1, designD1, designD1Matrix] at hv
    linarith
  have hne02 : f0 ≠ f2 := fun h ↦ by
    have hv := congrFun h ⟨0, by simp⟩
    simp [f0, f2, designD1, designD1Matrix] at hv
  have hne12 : f1 ≠ f2 := fun h ↦ by
    have hv := congrFun h ⟨0, by simp⟩
    simp [f1, f2, designD1, designD1Matrix] at hv
  rw [himg, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
    Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]

/-! ### 2. Example 2: `n_1 = 4, n_2 = 3` and `n = 8` run inclusion guarantee -/

/-- **Example 2 (`\label{example:2}`, lines 524–525)**: For any two-indeterminate design with
`n = 8` runs and `n_1 = 4`, `n_2 = 3`, Theorem 4.6 guarantees that all five monomials
`1, x_1, x_2, x_1^2, x_1 x_2` belong to every leaf of the statistical fan. -/
theorem example2_guaranteed_five_terms {D : Design 8 2}
    (hn0 : D.levelCount 0 = 4) (hn1 : D.levelCount 1 = 3)
    {M : Finset (Fin 2 →₀ ℕ)} (hM : D.IsHIS M) :
    (0 : Fin 2 →₀ ℕ) ∈ M ∧
      Finsupp.single 0 1 ∈ M ∧
      Finsupp.single 1 1 ∈ M ∧
      Finsupp.single 0 2 ∈ M ∧
      (Finsupp.single 0 1 + Finsupp.single 1 1) ∈ M := by
  have hG : ∀ (a b : ℕ), a < 4 → b < 3 →
      D.inclusionThreshold (Finsupp.single 0 a + Finsupp.single 1 b) =
        12 - (4 - a) * (3 - b) + 1 := by
    intro a b _ _
    rw [Design.inclusionThreshold_def, Fin.prod_univ_two, Fin.prod_univ_two, hn0, hn1]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine D.mem_of_inclusionThreshold_le_of_isHIS (fun j ↦ by fin_cases j <;> simp [hn0, hn1])
      ?_ hM
    rw [Design.inclusionThreshold_def, Fin.prod_univ_two, Fin.prod_univ_two, hn0, hn1]
    simp
  · have h := D.mem_of_inclusionThreshold_le_of_isHIS
      (α := Finsupp.single 0 1 + Finsupp.single 1 0)
      (fun j ↦ by fin_cases j <;> simp [hn0, hn1])
      (by rw [hG 1 0 (by omega) (by omega)]; omega) hM
    simpa using h
  · have h := D.mem_of_inclusionThreshold_le_of_isHIS
      (α := Finsupp.single 0 0 + Finsupp.single 1 1)
      (fun j ↦ by fin_cases j <;> simp [hn0, hn1])
      (by rw [hG 0 1 (by omega) (by omega)]; omega) hM
    simpa using h
  · have h := D.mem_of_inclusionThreshold_le_of_isHIS
      (α := Finsupp.single 0 2 + Finsupp.single 1 0)
      (fun j ↦ by fin_cases j <;> simp [hn0, hn1])
      (by rw [hG 2 0 (by omega) (by omega)]; omega) hM
    simpa using h
  · exact D.mem_of_inclusionThreshold_le_of_isHIS
      (fun j ↦ by fin_cases j <;> simp [hn0, hn1])
      (by rw [hG 1 1 (by omega) (by omega)]; omega) hM

/-! ### 3. Example 3: Table 1 `G(α)` inclusion thresholds -/

/-- Multi-index `(a, b, c, d) : Fin 4 →₀ ℕ` representing `x_1^a x_2^b x_3^c x_4^d`. -/
noncomputable def monom4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

theorem monom4_apply (a b c d : ℕ) :
    monom4 a b c d 0 = a ∧ monom4 a b c d 1 = b ∧
      monom4 a b c d 2 = c ∧ monom4 a b c d 3 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [monom4]

/-- **Example 3 (`\label{example:3}`, Table 1 `\label{tab1}`)**: Verification of representative
entries of `G(α)` across every distinct threshold level (`13, 19, 21, 25, 28, 29, 31, 33, 34, 35,
36`) for `n_1 = n_2 = 2`, `n_3 = n_4 = 3`. -/
theorem example3_table1_values {n : ℕ} {D : Design n 4}
    (hn0 : D.levelCount 0 = 2) (hn1 : D.levelCount 1 = 2)
    (hn2 : D.levelCount 2 = 3) (hn3 : D.levelCount 3 = 3) :
    D.inclusionThreshold (monom4 0 0 1 0) = 13 ∧
      D.inclusionThreshold (monom4 1 0 0 0) = 19 ∧
      D.inclusionThreshold (monom4 0 0 1 1) = 21 ∧
      D.inclusionThreshold (monom4 1 0 1 0) = 25 ∧
      D.inclusionThreshold (monom4 0 0 2 0) = 25 ∧
      D.inclusionThreshold (monom4 1 1 0 0) = 28 ∧
      D.inclusionThreshold (monom4 0 1 1 1) = 29 ∧
      D.inclusionThreshold (monom4 1 0 2 0) = 31 ∧
      D.inclusionThreshold (monom4 1 1 1 1) = 33 ∧
      D.inclusionThreshold (monom4 1 1 2 0) = 34 ∧
      D.inclusionThreshold (monom4 1 1 2 1) = 35 ∧
      D.inclusionThreshold (monom4 1 1 2 2) = 36 := by
  have hG : ∀ a b c d : ℕ, D.inclusionThreshold (monom4 a b c d) =
      36 - (2 - a) * (2 - b) * (3 - c) * (3 - d) + 1 := by
    intro a b c d
    rw [Design.inclusionThreshold_def, Fin.prod_univ_four, Fin.prod_univ_four,
      hn0, hn1, hn2, hn3, (monom4_apply a b c d).1, (monom4_apply a b c d).2.1,
      (monom4_apply a b c d).2.2.1, (monom4_apply a b c d).2.2.2]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hG]

/-- **Example 3 comparison (`m = 4`, line 631)**: If all four indeterminates have `n_i = 4`
levels instead of `(2, 2, 3, 3)`, then `G(x_1) = 65` and `G(x_3^2) = 129`. -/
theorem example3_m4_thresholds {n : ℕ} {D : Design n 4}
    (hm : ∀ j : Fin 4, D.levelCount j = 4) :
    D.inclusionThreshold (monom4 1 0 0 0) = 65 ∧
      D.inclusionThreshold (monom4 0 0 2 0) = 129 := by
  have hG : ∀ a b c d : ℕ, D.inclusionThreshold (monom4 a b c d) =
      256 - (4 - a) * (4 - b) * (4 - c) * (4 - d) + 1 := by
    intro a b c d
    rw [Design.inclusionThreshold_def, Fin.prod_univ_four, Fin.prod_univ_four,
      hm 0, hm 1, hm 2, hm 3, (monom4_apply a b c d).1, (monom4_apply a b c d).2.1,
      (monom4_apply a b c d).2.2.1, (monom4_apply a b c d).2.2.2]
    rfl
  refine ⟨?_, ?_⟩ <;> rw [hG]

/-! ### 4. Additional Example 1 and Example 3 results -/

/-- Helper certifying `D.IsHIS (Finset.univ.image f)` from injectivity, downward closure, and
column linear independence. -/
private lemma isHIS_range_of_linearIndependent {n r : ℕ} (D : Design n r)
    (f : Fin n → (Fin r →₀ ℕ)) (hinj : Function.Injective f)
    (hhier : ∀ k : Fin n, ∀ β : Fin r →₀ ℕ, β ≤ f k → ∃ k' : Fin n, f k' = β)
    (hli : ∀ g : Fin n → ℝ,
      (∀ i : Fin n, ∑ k : Fin n, g k * D.monomialVec (f k) i = 0) → ∀ k : Fin n, g k = 0) :
    D.IsHIS (Finset.univ.image f) := by
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, hcard⟩
  · intro α β hα hβα
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨k', rfl⟩ := hhier k β hβα
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k')
  · rw [Design.isIdentifiable_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg ⟨α, hα⟩
    let c : Fin n → ℝ := fun k ↦ g ⟨f k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hc : ∀ i : Fin n, ∑ k : Fin n, c k * D.monomialVec (f k) i = 0 := by
      intro i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [← hi]
      refine Finset.sum_bij (fun (k : Fin n) _ ↦
        (⟨f k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : Finset.univ.image f))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ hinj (Subtype.mk.inj h))
        (fun ⟨β, hβ⟩ _ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hβ
          exact ⟨k, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
    exact hli c hc k

private lemma fin3_le_cases {a b c : ℕ} (β : Fin 3 →₀ ℕ)
    (h0 : β 0 ≤ a) (h1 : β 1 ≤ b) (h2 : β 2 ≤ c) :
    ∃ (x y z : ℕ), x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ monom3 x y z = β := by
  refine ⟨β 0, β 1, β 2, h0, h1, h2, ?_⟩
  ext j; fin_cases j <;> simp [monom3]

private lemma fin4_le_cases {a b c d : ℕ} (β : Fin 4 →₀ ℕ)
    (h0 : β 0 ≤ a) (h1 : β 1 ≤ b) (h2 : β 2 ≤ c) (h3 : β 3 ≤ d) :
    ∃ (x y z w : ℕ), x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ w ≤ d ∧ monom4 x y z w = β := by
  refine ⟨β 0, β 1, β 2, β 3, h0, h1, h2, h3, ?_⟩
  ext j; fin_cases j <;> simp [monom4]

/-- Model III (`\{x_1, x_3, x_1 x_3, x_1^2 x_3\}`) is identifiable under `𝒟1` (line 244). -/
theorem modelD1III_isIdentifiable : designD1.IsIdentifiable modelD1III := by
  rw [Design.isIdentifiable_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg ⟨α, hα⟩
  have hm0 : monom3 1 0 0 ∈ modelD1III := by simp [modelD1III]
  have hm1 : monom3 0 0 1 ∈ modelD1III := by simp [modelD1III]
  have hm2 : monom3 1 0 1 ∈ modelD1III := by simp [modelD1III]
  have hm3 : monom3 2 0 1 ∈ modelD1III := by simp [modelD1III]
  have hne01 : monom3 1 0 0 ≠ monom3 0 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  have hne02 : monom3 1 0 0 ≠ monom3 1 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h) (by simp [monom3])
  have hne03 : monom3 1 0 0 ≠ monom3 2 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  have hne12 : monom3 0 0 1 ≠ monom3 1 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  have hne13 : monom3 0 0 1 ≠ monom3 2 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  have hne23 : monom3 1 0 1 ≠ monom3 2 0 1 := fun h ↦
    absurd (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h) (by simp [monom3])
  have huniv : (Finset.univ : Finset modelD1III) =
      {⟨monom3 1 0 0, hm0⟩, ⟨monom3 0 0 1, hm1⟩, ⟨monom3 1 0 1, hm2⟩, ⟨monom3 2 0 1, hm3⟩} := by
    ext ⟨β, hβ⟩
    simp only [modelD1III, Finset.mem_insert, Finset.mem_singleton] at hβ
    refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    rcases hβ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hr0 := congrFun hg 0
  have hr1 := congrFun hg 1
  have hr2 := congrFun hg 2
  have hr3 := congrFun hg 3
  have hr4 := congrFun hg 4
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    huniv] at hr0 hr1 hr2 hr3 hr4
  rw [Finset.sum_insert (by simp [Subtype.mk.injEq, hne01, hne02, hne03]),
    Finset.sum_insert (by simp [Subtype.mk.injEq, hne12, hne13]),
    Finset.sum_insert (by simp [Subtype.mk.injEq, hne23]),
    Finset.sum_singleton] at hr0 hr1 hr2 hr3 hr4
  simp only [Design.monomialVec_apply, designD1, designD1Matrix, monom3,
    Fin.prod_univ_three] at hr0 hr1 hr2 hr3 hr4
  norm_num at hr0 hr1 hr2 hr3 hr4
  simp only [modelD1III, monom3, Finsupp.single_zero, add_zero, zero_add,
    Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl <;> linarith

private lemma fin5_all_zero (g : Fin 5 → ℝ)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (h2 : g 2 = 0) (h3 : g 3 = 0) (h4 : g 4 = 0) :
    ∀ k : Fin 5, g k = 0 := by
  intro k
  fin_cases k <;> assumption

private lemma fin5_monom3_downward_closed (f : Fin 5 → (Fin 3 →₀ ℕ))
    (hstep : ∀ k : Fin 5, ∀ x y z : ℕ,
      x ≤ f k 0 → y ≤ f k 1 → z ≤ f k 2 →
      (x + 1 ≤ f k 0 → ∃ k', f k' = monom3 x y z) ∧
      (y + 1 ≤ f k 1 → ∃ k', f k' = monom3 x y z) ∧
      (z + 1 ≤ f k 2 → ∃ k', f k' = monom3 x y z))
    (k : Fin 5) {β : Fin 3 →₀ ℕ} (hβ : β ≤ f k) :
    ∃ k' : Fin 5, f k' = β := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := fin3_le_cases β (hβ 0) (hβ 1) (hβ 2)
  by_cases hxeq : x = f k 0
  · subst hxeq
    by_cases hyeq : y = f k 1
    · subst hyeq
      by_cases hzeq : z = f k 2
      · subst hzeq
        refine ⟨k, ?_⟩
        ext j; fin_cases j <;> simp [monom3]
      · exact (hstep k (f k 0) (f k 1) z hx hy hz).2.2 (by omega)
    · exact (hstep k (f k 0) y z hx hy hz).2.1 (by omega)
  · exact (hstep k x y z hx hy hz).1 (by omega)

private lemma designD1_fin5_isHIS (f : Fin 5 → (Fin 3 →₀ ℕ))
    (hinj : ∀ a b : Fin 5, a ≠ b → f a 0 ≠ f b 0 ∨ f a 1 ≠ f b 1 ∨ f a 2 ≠ f b 2)
    (hstep : ∀ k : Fin 5, ∀ x y z : ℕ,
      x ≤ f k 0 → y ≤ f k 1 → z ≤ f k 2 →
      (x + 1 ≤ f k 0 → ∃ k', f k' = monom3 x y z) ∧
      (y + 1 ≤ f k 1 → ∃ k', f k' = monom3 x y z) ∧
      (z + 1 ≤ f k 2 → ∃ k', f k' = monom3 x y z))
    (hsolve : ∀ g : Fin 5 → ℝ,
      (∀ i : Fin 5, ∑ k : Fin 5, g k *
        (designD1Matrix i 0 ^ f k 0 * designD1Matrix i 1 ^ f k 1 *
          designD1Matrix i 2 ^ f k 2) = 0) →
      g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0) :
    designD1.IsHIS (Finset.univ.image f) := by
  refine isHIS_range_of_linearIndependent designD1 f (fun a b h ↦ ?_)
    (fin5_monom3_downward_closed f hstep) (fun g hg ↦ ?_)
  · by_contra hne
    rcases hinj a b hne with h0 | h1 | h2
    · exact h0 (congrArg (fun m : Fin 3 →₀ ℕ ↦ m 0) h)
    · exact h1 (congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h)
    · exact h2 (congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) h)
  · have hrow : ∀ i : Fin 5, ∑ k : Fin 5, g k *
        (designD1Matrix i 0 ^ f k 0 * designD1Matrix i 1 ^ f k 1 *
          designD1Matrix i 2 ^ f k 2) = 0 := by
      intro i
      simpa only [Design.monomialVec_apply, designD1, Fin.prod_univ_three] using hg i
    obtain ⟨h0, h1, h2, h3, h4⟩ := hsolve g hrow
    exact fin5_all_zero g h0 h1 h2 h3 h4

private lemma monom3_eq_of_eq {a b c x y z : ℕ}
    (ha : a = x) (hb : b = y) (hc : c = z) :
    monom3 a b c = monom3 x y z := by
  subst ha hb hc; rfl

private noncomputable def tuple5 (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : ℕ) :
    Fin 5 → (Fin 3 →₀ ℕ)
  | 0 => monom3 a0 b0 c0
  | 1 => monom3 a1 b1 c1
  | 2 => monom3 a2 b2 c2
  | 3 => monom3 a3 b3 c3
  | 4 => monom3 a4 b4 c4

private lemma designD1_fin5_set_isHIS (f : Fin 5 → (Fin 3 →₀ ℕ))
    (hinj : ∀ a b : Fin 5, a ≠ b → f a 0 ≠ f b 0 ∨ f a 1 ≠ f b 1 ∨ f a 2 ≠ f b 2)
    (hstep : ∀ k : Fin 5, ∀ x y z : ℕ,
      x ≤ f k 0 → y ≤ f k 1 → z ≤ f k 2 →
      (x + 1 ≤ f k 0 → ∃ k', f k' = monom3 x y z) ∧
      (y + 1 ≤ f k 1 → ∃ k', f k' = monom3 x y z) ∧
      (z + 1 ≤ f k 2 → ∃ k', f k' = monom3 x y z))
    (hsolve : ∀ g : Fin 5 → ℝ,
      (∀ i : Fin 5, ∑ k : Fin 5, g k *
        (designD1Matrix i 0 ^ f k 0 * designD1Matrix i 1 ^ f k 1 *
          designD1Matrix i 2 ^ f k 2) = 0) →
      g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0) :
    designD1.IsHIS {f 0, f 1, f 2, f 3, f 4} := by
  have hset : ({f 0, f 1, f 2, f 3, f 4} : Finset (Fin 3 →₀ ℕ)) = Finset.univ.image f := by
    ext α
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  rw [hset]
  exact designD1_fin5_isHIS f hinj hstep hsolve

/-- Removing `x_2 x_3` from Model II yields an `HIS` model `\{1, x_1, x_2, x_3, x_3^2\}` under
`𝒟1` (lines 266, 376). -/
theorem modelD1II_erase_x2x3_isHIS :
    designD1.IsHIS (modelD1II.erase (monom3 0 1 1)) := by
  let f := tuple5 0 0 0 1 0 0 0 1 0 0 0 1 0 0 2
  have hset : modelD1II.erase (monom3 0 1 1) = {f 0, f 1, f 2, f 3, f 4} := by
    ext α
    simp only [modelD1II, f, tuple5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨fun h ↦ ?_, by simp⟩ <;>
        have h1 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h <;>
        have h2 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) h <;>
        simp [monom3] at h1 h2
  rw [hset]
  refine designD1_fin5_set_isHIS f
    (fun a b hne ↦ by fin_cases a <;> fin_cases b <;> simp_all [f, tuple5, monom3_apply])
    (fun k x y z hx hy hz ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases k <;> simp only [f, tuple5, monom3_apply] at hx hy hz ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
         · exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         · exact ⟨3, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    simp only [Fin.sum_univ_five, designD1Matrix, f, tuple5, monom3_apply] at hr0 hr1 hr2 hr3 hr4
    norm_num at hr0 hr1 hr2 hr3 hr4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Removing `x_3^2` from Model II yields an `HIS` model `\{1, x_1, x_2, x_3, x_2 x_3\}` under
`𝒟1` (line 266). -/
theorem modelD1II_erase_x3sq_isHIS :
    designD1.IsHIS (modelD1II.erase (monom3 0 0 2)) := by
  let f := tuple5 0 0 0 1 0 0 0 1 0 0 0 1 0 1 1
  have hset : modelD1II.erase (monom3 0 0 2) = {f 0, f 1, f 2, f 3, f 4} := by
    ext α
    simp only [modelD1II, f, tuple5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨fun h ↦ ?_, by simp⟩ <;>
        have h2 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) h <;>
        simp [monom3] at h2
  rw [hset]
  refine designD1_fin5_set_isHIS f
    (fun a b hne ↦ by fin_cases a <;> fin_cases b <;> simp_all [f, tuple5, monom3_apply])
    (fun k x y z hx hy hz ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases k <;> simp only [f, tuple5, monom3_apply] at hx hy hz ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
         rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨2, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨3, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    simp only [Fin.sum_univ_five, designD1Matrix, f, tuple5, monom3_apply] at hr0 hr1 hr2 hr3 hr4
    norm_num at hr0 hr1 hr2 hr3 hr4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The `HIS` model `\{1, x_1, x_1^2, x_3, x_1 x_3\}` in `U2 = \{x_1, x_3\}` for `𝒟1`
(lines 376, 434). -/
theorem modelD1_13_isHIS :
    designD1.IsHIS {monom3 0 0 0, monom3 1 0 0, monom3 2 0 0, monom3 0 0 1, monom3 1 0 1} := by
  refine designD1_fin5_set_isHIS (tuple5 0 0 0 1 0 0 2 0 0 0 0 1 1 0 1)
    (fun a b hne ↦ by fin_cases a <;> fin_cases b <;> simp_all [tuple5, monom3_apply])
    (fun k x y z hx hy hz ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases k <;> simp only [tuple5, monom3_apply] at hx hy hz ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
         rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨1, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨3, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    simp only [Fin.sum_univ_five, designD1Matrix, tuple5, monom3_apply] at hr0 hr1 hr2 hr3 hr4
    norm_num at hr0 hr1 hr2 hr3 hr4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The `HIS` model `\{1, x_2, x_3, x_2 x_3, x_3^2\}` in `\{x_2, x_3\}` for `𝒟1` (line 497). -/
theorem modelD1_23_isHIS :
    designD1.IsHIS {monom3 0 0 0, monom3 0 1 0, monom3 0 0 1, monom3 0 1 1, monom3 0 0 2} := by
  refine designD1_fin5_set_isHIS (tuple5 0 0 0 0 1 0 0 0 1 0 1 1 0 0 2)
    (fun a b hne ↦ by fin_cases a <;> fin_cases b <;> simp_all [tuple5, monom3_apply])
    (fun k x y z hx hy hz ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases k <;> simp only [tuple5, monom3_apply] at hx hy hz ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
         rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨1, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩
         | exact ⟨2, monom3_eq_of_eq (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    simp only [Fin.sum_univ_five, designD1Matrix, tuple5, monom3_apply] at hr0 hr1 hr2 hr3 hr4
    norm_num at hr0 hr1 hr2 hr3 hr4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Example 3 (`n ≥ 19` and `n ≥ 25`, lines 597–598)**: In a `(2, 2, 3, 3)`-level design, any
`n ≥ 19` guarantees all degree-one monomials in every `HIS` leaf, and any `n ≥ 25` guarantees all
12 monomials of threshold `≤ 25` in every `HIS` leaf. -/
theorem example3_n25_twelve_terms {n : ℕ} {D : Design n 4}
    (hn0 : D.levelCount 0 = 2) (hn1 : D.levelCount 1 = 2)
    (hn2 : D.levelCount 2 = 3) (hn3 : D.levelCount 3 = 3)
    (hn25 : 25 ≤ n) {M : Finset (Fin 4 →₀ ℕ)} (hM : D.IsHIS M) :
    monom4 0 0 0 0 ∈ M ∧ monom4 1 0 0 0 ∈ M ∧ monom4 0 1 0 0 ∈ M ∧
      monom4 0 0 1 0 ∈ M ∧ monom4 0 0 0 1 ∈ M ∧ monom4 0 0 1 1 ∈ M ∧
      monom4 1 0 1 0 ∈ M ∧ monom4 1 0 0 1 ∈ M ∧ monom4 0 1 1 0 ∈ M ∧
      monom4 0 1 0 1 ∈ M ∧ monom4 0 0 2 0 ∈ M ∧ monom4 0 0 0 2 ∈ M := by
  have hmem : ∀ a b c d : ℕ, a < 2 → b < 2 → c < 3 → d < 3 →
      36 - (2 - a) * (2 - b) * (3 - c) * (3 - d) + 1 ≤ 25 →
      monom4 a b c d ∈ M := by
    intro a b c d ha hb hc hd hG
    refine D.mem_of_inclusionThreshold_le_of_isHIS (fun j ↦ ?_) ?_ hM
    · fin_cases j <;> simp [monom4_apply, hn0, hn1, hn2, hn3, ha, hb, hc, hd]
    · rw [Design.inclusionThreshold_def, Fin.prod_univ_four, Fin.prod_univ_four,
        hn0, hn1, hn2, hn3, (monom4_apply a b c d).1, (monom4_apply a b c d).2.1,
        (monom4_apply a b c d).2.2.1, (monom4_apply a b c d).2.2.2]
      exact hG.trans hn25
  exact ⟨hmem 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 0 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 1 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 1 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 0 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    hmem 0 0 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-! ### 5. Example 4: Jones–Nachtsheim definitive screening design `𝒟2` -/

/-- The `9 × 4` design matrix `X_{𝒟2}` from equation `\eqref{desmat2}`. -/
def designD2Matrix : Matrix (Fin 9) (Fin 4) ℝ :=
  Matrix.of fun i : Fin 9 ↦
    match i with
    | 0 => ![0, 1, -1, -1]
    | 1 => ![-1, 0, -1, 1]
    | 2 => ![-1, -1, 0, -1]
    | 3 => ![-1, 1, 1, 0]
    | 4 => ![0, 0, 0, 0]
    | 5 => ![0, -1, 1, 1]
    | 6 => ![1, 0, 1, -1]
    | 7 => ![1, 1, 0, 1]
    | 8 => ![1, -1, -1, 0]

theorem designD2Matrix_injective : Function.Injective designD2Matrix := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | rfl
    | (exfalso
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       have h3 := congrFun h 3
       simp [designD2Matrix] at h0 h1 h2 h3
       done)
    | (exfalso
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       have h3 := congrFun h 3
       simp [designD2Matrix] at h0 h1 h2 h3
       linarith)

theorem designD2Matrix_levelSet (j : Fin 4) :
    (Finset.univ.image fun i : Fin 9 ↦ designD2Matrix i j) = {-1, 0, 1} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [designD2Matrix]
  · rintro (rfl | rfl | rfl)
    · fin_cases j
      · exact ⟨1, by simp [designD2Matrix]⟩
      · exact ⟨2, by simp [designD2Matrix]⟩
      · exact ⟨0, by simp [designD2Matrix]⟩
      · exact ⟨0, by simp [designD2Matrix]⟩
    · fin_cases j
      · exact ⟨0, by simp [designD2Matrix]⟩
      · exact ⟨1, by simp [designD2Matrix]⟩
      · exact ⟨2, by simp [designD2Matrix]⟩
      · exact ⟨3, by simp [designD2Matrix]⟩
    · fin_cases j
      · exact ⟨6, by simp [designD2Matrix]⟩
      · exact ⟨0, by simp [designD2Matrix]⟩
      · exact ⟨3, by simp [designD2Matrix]⟩
      · exact ⟨1, by simp [designD2Matrix]⟩

/-- Design `𝒟2`: the 9-run, 4-factor, 3-level
Jones–Nachtsheim definitive screening design. -/
def designD2 : Design 9 4 where
  matrix := designD2Matrix
  distinct_points := designD2Matrix_injective
  one_lt_points := by decide
  one_lt_levels j := by
    rw [designD2Matrix_levelSet]
    have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
    have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    omega

/-- Every indeterminate in `𝒟2` has `n_j = 3` levels (`{-1, 0, 1}`, line 447). -/
theorem designD2_levelCount (j : Fin 4) : designD2.levelCount j = 3 := by
  rw [Design.levelCount_def, Design.levelSet_def, designD2, designD2Matrix_levelSet]
  have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
  have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma fin9_all_zero (g : Fin 9 → ℝ)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (h2 : g 2 = 0) (h3 : g 3 = 0) (h4 : g 4 = 0)
    (h5 : g 5 = 0) (h6 : g 6 = 0) (h7 : g 7 = 0) (h8 : g 8 = 0) :
    ∀ k : Fin 9, g k = 0 := by
  intro k
  fin_cases k <;> assumption

private lemma fin9_monom4_downward_closed (f : Fin 9 → (Fin 4 →₀ ℕ))
    (hstep : ∀ k : Fin 9, ∀ x y z w : ℕ,
      x ≤ f k 0 → y ≤ f k 1 → z ≤ f k 2 → w ≤ f k 3 →
      (x + 1 ≤ f k 0 → ∃ k', f k' = monom4 x y z w) ∧
      (y + 1 ≤ f k 1 → ∃ k', f k' = monom4 x y z w) ∧
      (z + 1 ≤ f k 2 → ∃ k', f k' = monom4 x y z w) ∧
      (w + 1 ≤ f k 3 → ∃ k', f k' = monom4 x y z w))
    (k : Fin 9) {β : Fin 4 →₀ ℕ} (hβ : β ≤ f k) :
    ∃ k' : Fin 9, f k' = β := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ :=
    fin4_le_cases β (hβ 0) (hβ 1) (hβ 2) (hβ 3)
  by_cases hxeq : x = f k 0
  · subst hxeq
    by_cases hyeq : y = f k 1
    · subst hyeq
      by_cases hzeq : z = f k 2
      · subst hzeq
        by_cases hweq : w = f k 3
        · subst hweq
          refine ⟨k, ?_⟩
          ext j; fin_cases j <;> simp [monom4]
        · exact (hstep k (f k 0) (f k 1) (f k 2) w hx hy hz hw).2.2.2 (by omega)
      · exact (hstep k (f k 0) (f k 1) z w hx hy hz hw).2.2.1 (by omega)
    · exact (hstep k (f k 0) y z w hx hy hz hw).2.1 (by omega)
  · exact (hstep k x y z w hx hy hz hw).1 (by omega)

private lemma designD2_fin9_isHIS (f : Fin 9 → (Fin 4 →₀ ℕ))
    (hinj : ∀ a b : Fin 9, a ≠ b →
      f a 0 ≠ f b 0 ∨ f a 1 ≠ f b 1 ∨ f a 2 ≠ f b 2 ∨ f a 3 ≠ f b 3)
    (hstep : ∀ k : Fin 9, ∀ x y z w : ℕ,
      x ≤ f k 0 → y ≤ f k 1 → z ≤ f k 2 → w ≤ f k 3 →
      (x + 1 ≤ f k 0 → ∃ k', f k' = monom4 x y z w) ∧
      (y + 1 ≤ f k 1 → ∃ k', f k' = monom4 x y z w) ∧
      (z + 1 ≤ f k 2 → ∃ k', f k' = monom4 x y z w) ∧
      (w + 1 ≤ f k 3 → ∃ k', f k' = monom4 x y z w))
    (hsolve : ∀ g : Fin 9 → ℝ,
      (∀ i : Fin 9,
        g 0 * (designD2Matrix i 0 ^ f 0 0 * designD2Matrix i 1 ^ f 0 1 *
          designD2Matrix i 2 ^ f 0 2 * designD2Matrix i 3 ^ f 0 3) +
        g 1 * (designD2Matrix i 0 ^ f 1 0 * designD2Matrix i 1 ^ f 1 1 *
          designD2Matrix i 2 ^ f 1 2 * designD2Matrix i 3 ^ f 1 3) +
        g 2 * (designD2Matrix i 0 ^ f 2 0 * designD2Matrix i 1 ^ f 2 1 *
          designD2Matrix i 2 ^ f 2 2 * designD2Matrix i 3 ^ f 2 3) +
        g 3 * (designD2Matrix i 0 ^ f 3 0 * designD2Matrix i 1 ^ f 3 1 *
          designD2Matrix i 2 ^ f 3 2 * designD2Matrix i 3 ^ f 3 3) +
        g 4 * (designD2Matrix i 0 ^ f 4 0 * designD2Matrix i 1 ^ f 4 1 *
          designD2Matrix i 2 ^ f 4 2 * designD2Matrix i 3 ^ f 4 3) +
        g 5 * (designD2Matrix i 0 ^ f 5 0 * designD2Matrix i 1 ^ f 5 1 *
          designD2Matrix i 2 ^ f 5 2 * designD2Matrix i 3 ^ f 5 3) +
        g 6 * (designD2Matrix i 0 ^ f 6 0 * designD2Matrix i 1 ^ f 6 1 *
          designD2Matrix i 2 ^ f 6 2 * designD2Matrix i 3 ^ f 6 3) +
        g 7 * (designD2Matrix i 0 ^ f 7 0 * designD2Matrix i 1 ^ f 7 1 *
          designD2Matrix i 2 ^ f 7 2 * designD2Matrix i 3 ^ f 7 3) +
        g 8 * (designD2Matrix i 0 ^ f 8 0 * designD2Matrix i 1 ^ f 8 1 *
          designD2Matrix i 2 ^ f 8 2 * designD2Matrix i 3 ^ f 8 3) = 0) →
      g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0 ∧
        g 5 = 0 ∧ g 6 = 0 ∧ g 7 = 0 ∧ g 8 = 0) :
    designD2.IsHIS (Finset.univ.image f) := by
  refine isHIS_range_of_linearIndependent designD2 f (fun a b h ↦ ?_)
    (fin9_monom4_downward_closed f hstep) (fun g hg ↦ ?_)
  · by_contra hne
    rcases hinj a b hne with h0 | h1 | h2 | h3
    · exact h0 (congrArg (fun m : Fin 4 →₀ ℕ ↦ m 0) h)
    · exact h1 (congrArg (fun m : Fin 4 →₀ ℕ ↦ m 1) h)
    · exact h2 (congrArg (fun m : Fin 4 →₀ ℕ ↦ m 2) h)
    · exact h3 (congrArg (fun m : Fin 4 →₀ ℕ ↦ m 3) h)
  · have hrow : ∀ i : Fin 9,
        g 0 * (designD2Matrix i 0 ^ f 0 0 * designD2Matrix i 1 ^ f 0 1 *
          designD2Matrix i 2 ^ f 0 2 * designD2Matrix i 3 ^ f 0 3) +
        g 1 * (designD2Matrix i 0 ^ f 1 0 * designD2Matrix i 1 ^ f 1 1 *
          designD2Matrix i 2 ^ f 1 2 * designD2Matrix i 3 ^ f 1 3) +
        g 2 * (designD2Matrix i 0 ^ f 2 0 * designD2Matrix i 1 ^ f 2 1 *
          designD2Matrix i 2 ^ f 2 2 * designD2Matrix i 3 ^ f 2 3) +
        g 3 * (designD2Matrix i 0 ^ f 3 0 * designD2Matrix i 1 ^ f 3 1 *
          designD2Matrix i 2 ^ f 3 2 * designD2Matrix i 3 ^ f 3 3) +
        g 4 * (designD2Matrix i 0 ^ f 4 0 * designD2Matrix i 1 ^ f 4 1 *
          designD2Matrix i 2 ^ f 4 2 * designD2Matrix i 3 ^ f 4 3) +
        g 5 * (designD2Matrix i 0 ^ f 5 0 * designD2Matrix i 1 ^ f 5 1 *
          designD2Matrix i 2 ^ f 5 2 * designD2Matrix i 3 ^ f 5 3) +
        g 6 * (designD2Matrix i 0 ^ f 6 0 * designD2Matrix i 1 ^ f 6 1 *
          designD2Matrix i 2 ^ f 6 2 * designD2Matrix i 3 ^ f 6 3) +
        g 7 * (designD2Matrix i 0 ^ f 7 0 * designD2Matrix i 1 ^ f 7 1 *
          designD2Matrix i 2 ^ f 7 2 * designD2Matrix i 3 ^ f 7 3) +
        g 8 * (designD2Matrix i 0 ^ f 8 0 * designD2Matrix i 1 ^ f 8 1 *
          designD2Matrix i 2 ^ f 8 2 * designD2Matrix i 3 ^ f 8 3) = 0 := by
      intro i
      simpa only [sum_fin9, Design.monomialVec_apply, designD2, Fin.prod_univ_four] using hg i
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsolve g hrow
    exact fin9_all_zero g h0 h1 h2 h3 h4 h5 h6 h7 h8

private lemma monom4_eq_of_eq {a b c d x y z w : ℕ}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = w) :
    monom4 a b c d = monom4 x y z w := by
  subst ha hb hc hd; rfl

/-- Class 1 representative `{1, x_1, x_2, x_3, x_4, x_3^2, x_3 x_4, x_4^2, x_2 x_4}` for `𝒟2`
(`\label{example:4cont}`, line 863). -/
noncomputable def monomD2Class1 : Fin 9 → (Fin 4 →₀ ℕ)
  | 0 => monom4 0 0 0 0
  | 1 => monom4 1 0 0 0
  | 2 => monom4 0 1 0 0
  | 3 => monom4 0 0 1 0
  | 4 => monom4 0 0 0 1
  | 5 => monom4 0 0 2 0
  | 6 => monom4 0 0 1 1
  | 7 => monom4 0 0 0 2
  | 8 => monom4 0 1 0 1

/-- The Class 1 representative model is `HIS` under `𝒟2` (`\label{example:4cont}`, line 863). -/
theorem modelD2Class1_isHIS : designD2.IsHIS (Finset.univ.image monomD2Class1) := by
  refine designD2_fin9_isHIS monomD2Class1 (fun a b hne ↦ ?_)
    (fun k x y z w hx hy hz hw ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases a <;> fin_cases b <;> simp_all [monomD2Class1, monom4_apply]
  · fin_cases k <;> simp only [monomD2Class1, monom4_apply] at hx hy hz hw ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
         rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
         rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨2, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨3, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨4, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    have hr5 := hg 5; have hr6 := hg 6; have hr7 := hg 7; have hr8 := hg 8
    simp only [designD2Matrix, monomD2Class1, monom4_apply] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    norm_num at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Class 2 representative `{1, x_2, x_3, x_4, x_2 x_4, x_3 x_4, x_3^2, x_4^2, x_3 x_4^2}` for `𝒟2`
(`\label{example:4cont}`, line 867). -/
noncomputable def monomD2Class2 : Fin 9 → (Fin 4 →₀ ℕ)
  | 0 => monom4 0 0 0 0
  | 1 => monom4 0 1 0 0
  | 2 => monom4 0 0 1 0
  | 3 => monom4 0 0 0 1
  | 4 => monom4 0 1 0 1
  | 5 => monom4 0 0 1 1
  | 6 => monom4 0 0 2 0
  | 7 => monom4 0 0 0 2
  | 8 => monom4 0 0 1 2

/-- The Class 2 representative model is `HIS` under `𝒟2` (`\label{example:4cont}`, line 867). -/
theorem modelD2Class2_isHIS : designD2.IsHIS (Finset.univ.image monomD2Class2) := by
  refine designD2_fin9_isHIS monomD2Class2 (fun a b hne ↦ ?_)
    (fun k x y z w hx hy hz hw ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases a <;> fin_cases b <;> simp_all [monomD2Class2, monom4_apply]
  · fin_cases k <;> simp only [monomD2Class2, monom4_apply] at hx hy hz hw ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
         rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
         rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨1, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨2, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨3, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨5, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨7, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    have hr5 := hg 5; have hr6 := hg 6; have hr7 := hg 7; have hr8 := hg 8
    simp only [designD2Matrix, monomD2Class2, monom4_apply] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    norm_num at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Class 3 representative `{1, x_3, x_4, x_4^2, x_3 x_4, x_3 x_4^2, x_3^2, x_3^2 x_4, x_3^2 x_4^2}`
for `𝒟2` (`\label{example:4cont}`, line 870). -/
noncomputable def monomD2Class3 : Fin 9 → (Fin 4 →₀ ℕ)
  | 0 => monom4 0 0 0 0
  | 1 => monom4 0 0 1 0
  | 2 => monom4 0 0 0 1
  | 3 => monom4 0 0 0 2
  | 4 => monom4 0 0 1 1
  | 5 => monom4 0 0 1 2
  | 6 => monom4 0 0 2 0
  | 7 => monom4 0 0 2 1
  | 8 => monom4 0 0 2 2

/-- The Class 3 representative model is `HIS` under `𝒟2` (`\label{example:4cont}`, line 870). -/
theorem modelD2Class3_isHIS : designD2.IsHIS (Finset.univ.image monomD2Class3) := by
  refine designD2_fin9_isHIS monomD2Class3 (fun a b hne ↦ ?_)
    (fun k x y z w hx hy hz hw ↦ ?_) (fun g hg ↦ ?_)
  · fin_cases a <;> fin_cases b <;> simp_all [monomD2Class3, monom4_apply]
  · fin_cases k <;> simp only [monomD2Class3, monom4_apply] at hx hy hz hw ⊢ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first
      | omega
      | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
      | (rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with rfl | rfl | rfl <;>
         rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl <;>
         first
         | omega
         | exact ⟨0, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨1, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨2, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨3, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨4, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨5, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨6, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
         | exact ⟨7, monom4_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩)
  · have hr0 := hg 0; have hr1 := hg 1; have hr2 := hg 2; have hr3 := hg 3; have hr4 := hg 4
    have hr5 := hg 5; have hr6 := hg 6; have hr7 := hg 7; have hr8 := hg 8
    simp only [designD2Matrix, monomD2Class3, monom4_apply] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    norm_num at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2409_07062
