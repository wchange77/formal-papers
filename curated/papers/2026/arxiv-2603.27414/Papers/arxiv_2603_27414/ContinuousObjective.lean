module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Papers.arxiv_2603_27414.Defs

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuous Allocation Objective, Compactification, and Scaling Homogeneity

Continuous relaxation `contOptimalVariance`, compactified objective `contObjReal` and
extended-real objective `contObjEReal`, optimal allocation correspondences `contMinSet` and
`discreteMinSet`, and positive homogeneity of `allocMinVar` and `contOptimalVariance` for
`arXiv:2603.27414v1`.

## Main declarations

* `Papers.arxiv_2603_27414.contFeasibleSetCover`,
  `Papers.arxiv_2603_27414.contOptimalVariance`,
  `Papers.arxiv_2603_27414.contObjReal`,
  `Papers.arxiv_2603_27414.contObjEReal`,
  `Papers.arxiv_2603_27414.contMinSet`,
  `Papers.arxiv_2603_27414.discreteFeasibleSetCover`,
  `Papers.arxiv_2603_27414.discreteMinSet`.
* `Papers.arxiv_2603_27414.mem_contMinSet_iff_isMinOn_allocMinVar`,
  `Papers.arxiv_2603_27414.mem_contMinSet_iff_contOptimalVariance`,
  `Papers.arxiv_2603_27414.mem_discreteMinSet_iff_optimalVariance`,
  `Papers.arxiv_2603_27414.discreteMinSet_nonempty`.
* `Papers.arxiv_2603_27414.infoMatrix_smul`,
  `Papers.arxiv_2603_27414.hermitianPseudoInverse_smul_of_ne_zero`,
  `Papers.arxiv_2603_27414.allocMinVar_smul`,
  `Papers.arxiv_2603_27414.contOptimalVariance_smul`.

## Source correspondence

* `sections/appendix/additional_theory.tex`: `\label{sec:continuous_problem}`,
  `\label{eqn:n}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory Topology

/-! ### 1. Continuous and discrete problem definitions -/

section ContinuousDefs

variable {k m : ℕ}

/-- Feasible continuous allocations in `contFeasibleSet ℐ c B` whose positive support covers
`supp(a)`. -/
def contFeasibleSetCover (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    Set (Finset (Fin k) → ℝ) :=
  {ν ∈ contFeasibleSet ℐ c B | CoversSupportReal ℐ a ν}

theorem contFeasibleSetCover_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    contFeasibleSetCover ℐ c B a = {ν ∈ contFeasibleSet ℐ c B | CoversSupportReal ℐ a ν} := by
  rfl

@[simp, grind =]
theorem mem_contFeasibleSetCover_iff {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} :
    ν ∈ contFeasibleSetCover ℐ c B a ↔ ν ∈ contFeasibleSet ℐ c B ∧ CoversSupportReal ℐ a ν :=
  Iff.rfl

theorem contFeasibleSetCover_subset_contFeasibleSet (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    contFeasibleSetCover ℐ c B a ⊆ contFeasibleSet ℐ c B :=
  fun _ h ↦ h.1

theorem zero_mem_contFeasibleSet {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} (hB : ∀ ℓ : Fin m, 0 ≤ B ℓ) :
    (0 : Finset (Fin k) → ℝ) ∈ contFeasibleSet ℐ c B := by
  rw [mem_contFeasibleSet_iff, satisfiesContBudget_iff]
  exact ⟨⟨fun _ _ ↦ le_rfl, fun ℓ ↦ by simpa using hB ℓ⟩, fun _ _ ↦ rfl⟩

theorem nonneg_budget_of_mem_contFeasibleSet {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    {B : Fin m → ℝ} {ν : Finset (Fin k) → ℝ} (hν : ν ∈ contFeasibleSet ℐ c B)
    (ℓ : Fin m) : 0 ≤ B ℓ := by
  rw [mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  exact (Finset.sum_nonneg fun I hI ↦ mul_nonneg (hν.1.1 I hI) (hc_nonneg I hI ℓ)).trans
    (hν.1.2 ℓ)

/-- Optimal continuous allocation variance `\inf { allocMinVar ℐ S a ν | ν ∈ K, supp(a) ⊆
supp(ν) }`. -/
noncomputable def contOptimalVariance (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) : ℝ :=
  sInf (allocMinVar ℐ S a '' contFeasibleSetCover ℐ c B a)

theorem contOptimalVariance_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) :
    contOptimalVariance ℐ c B S a =
      sInf (allocMinVar ℐ S a '' contFeasibleSetCover ℐ c B a) := by
  rfl

theorem contOptimalVariance_nonneg (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (a : Fin k → ℝ) :
    0 ≤ contOptimalVariance ℐ c B S a := by
  refine Real.sInf_nonneg fun _ ⟨ν, hν, hr⟩ ↦ ?_
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  exact hr ▸ allocMinVar_nonneg ℐ hS a hν.1.1.1

theorem contOptimalVariance_le_allocMinVar {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ}
    (hν : ν ∈ contFeasibleSetCover ℐ c B a) :
    contOptimalVariance ℐ c B S a ≤ allocMinVar ℐ S a ν := by
  refine csInf_le ⟨0, fun _ ⟨ν', hν', hr⟩ ↦ ?_⟩ ⟨ν, hν, rfl⟩
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν'
  exact hr ▸ allocMinVar_nonneg ℐ hS a hν'.1.1.1

theorem le_contOptimalVariance {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    {a : Fin k → ℝ} {b : ℝ} (hne : (contFeasibleSetCover ℐ c B a).Nonempty)
    (hb : ∀ ν ∈ contFeasibleSetCover ℐ c B a, b ≤ allocMinVar ℐ S a ν) :
    b ≤ contOptimalVariance ℐ c B S a :=
  let ⟨ν₀, hν₀⟩ := hne
  le_csInf ⟨_, ⟨ν₀, hν₀, rfl⟩⟩ fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ hb ν hν

/-- Compactified continuous objective `1 - exp(-allocMinVar ℐ A a ν)` when
`CoversSupportReal ℐ a ν`, and `1` otherwise. -/
noncomputable def contObjReal (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  @ite ℝ (CoversSupportReal ℐ a ν) (Classical.propDecidable _)
    (1 - Real.exp (-allocMinVar ℐ A a ν)) 1

theorem contObjReal_def (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjReal ℐ a ν A = @ite ℝ (CoversSupportReal ℐ a ν) (Classical.propDecidable _)
      (1 - Real.exp (-allocMinVar ℐ A a ν)) 1 := by
  rfl

theorem contObjReal_of_coversSupportReal {ℐ : Finset (Finset (Fin k))} {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hcov : CoversSupportReal ℐ a ν)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjReal ℐ a ν A = 1 - Real.exp (-allocMinVar ℐ A a ν) := by
  classical
  rw [contObjReal_def, ite_eq_left_iff]; exact fun h ↦ (h hcov).elim

theorem contObjReal_of_not_coversSupportReal {ℐ : Finset (Finset (Fin k))} {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hcov : ¬ CoversSupportReal ℐ a ν)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjReal ℐ a ν A = 1 := by
  classical
  rw [contObjReal_def, ite_eq_right_iff]; exact fun h ↦ (hcov h).elim

theorem contObjReal_nonneg {ℐ : Finset (Finset (Fin k))} {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) : 0 ≤ contObjReal ℐ a ν A := by
  classical
  by_cases hcov : CoversSupportReal ℐ a ν
  · rw [contObjReal_of_coversSupportReal hcov]
    linarith [Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (allocMinVar_nonneg ℐ hA a hν))]
  · rw [contObjReal_of_not_coversSupportReal hcov]; exact zero_le_one

theorem contObjReal_le_one (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjReal ℐ a ν A ≤ 1 := by
  classical
  by_cases hcov : CoversSupportReal ℐ a ν
  · rw [contObjReal_of_coversSupportReal hcov]
    linarith [Real.exp_pos (-allocMinVar ℐ A a ν)]
  · rw [contObjReal_of_not_coversSupportReal hcov]

theorem contObjReal_lt_one_iff (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjReal ℐ a ν A < 1 ↔ CoversSupportReal ℐ a ν := by
  classical
  by_cases hcov : CoversSupportReal ℐ a ν
  · rw [contObjReal_of_coversSupportReal hcov]
    exact ⟨fun _ ↦ hcov, fun _ ↦ by linarith [Real.exp_pos (-allocMinVar ℐ A a ν)]⟩
  · rw [contObjReal_of_not_coversSupportReal hcov]
    exact ⟨fun h ↦ (lt_irrefl (1 : ℝ) h).elim, fun h ↦ (hcov h).elim⟩

/-- Extended-real continuous objective `F(ν, A)`, equal to
`allocMinVar ℐ A a ν` when `a ∈ range (infoMatrix ℐ A ν).mulVec` and `⊤` otherwise. -/
noncomputable def contObjEReal (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : EReal :=
  @ite EReal (a ∈ Set.range (infoMatrix ℐ A ν).mulVec) (Classical.propDecidable _)
    (allocMinVar ℐ A a ν : EReal) ⊤

theorem contObjEReal_def (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    contObjEReal ℐ a ν A =
      @ite EReal (a ∈ Set.range (infoMatrix ℐ A ν).mulVec) (Classical.propDecidable _)
        (allocMinVar ℐ A a ν : EReal) ⊤ := by
  rfl

theorem contObjEReal_of_coversSupportReal {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (hcov : CoversSupportReal ℐ a ν) :
    contObjEReal ℐ a ν A = (allocMinVar ℐ A a ν : EReal) := by
  classical
  rw [contObjEReal_def, ite_eq_left_iff]
  exact fun h ↦ (h ((mem_range_infoMatrix_mulVec_iff hA hν a).mpr hcov)).elim

theorem contObjEReal_of_not_coversSupportReal {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (hcov : ¬ CoversSupportReal ℐ a ν) :
    contObjEReal ℐ a ν A = ⊤ := by
  classical
  rw [contObjEReal_def, ite_eq_right_iff]
  exact fun h ↦ (hcov ((mem_range_infoMatrix_mulVec_iff hA hν a).mp h)).elim

theorem contObjReal_eq_one_sub_exp_contObjEReal {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    contObjReal ℐ a ν A = 1 - (EReal.exp (-contObjEReal ℐ a ν A)).toReal := by
  classical
  by_cases hcov : CoversSupportReal ℐ a ν
  · rw [contObjReal_of_coversSupportReal hcov, contObjEReal_of_coversSupportReal hν hA hcov,
      ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [contObjReal_of_not_coversSupportReal hcov,
      contObjEReal_of_not_coversSupportReal hν hA hcov]
    simp

/-- Set-valued optimal continuous allocation correspondence `ν*(A)`, consisting of minimizers of
`contObjReal ℐ a · A` on
`contFeasibleSet ℐ c B₀`. -/
def contMinSet (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B₀ : Fin m → ℝ) (a : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Set (Finset (Fin k) → ℝ) :=
  {ν ∈ contFeasibleSet ℐ c B₀ |
    IsMinOn (fun ν' ↦ contObjReal ℐ a ν' A) (contFeasibleSet ℐ c B₀) ν}

theorem contMinSet_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B₀ : Fin m → ℝ) (a : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    contMinSet ℐ c B₀ a A =
      {ν ∈ contFeasibleSet ℐ c B₀ |
        IsMinOn (fun ν' ↦ contObjReal ℐ a ν' A) (contFeasibleSet ℐ c B₀) ν} := by
  rfl

@[simp, grind =]
theorem mem_contMinSet_iff {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ}
    {B₀ : Fin m → ℝ} {a : Fin k → ℝ} {A : Matrix (Fin k) (Fin k) ℝ}
    {ν : Finset (Fin k) → ℝ} :
    ν ∈ contMinSet ℐ c B₀ a A ↔
      ν ∈ contFeasibleSet ℐ c B₀ ∧
        IsMinOn (fun ν' ↦ contObjReal ℐ a ν' A) (contFeasibleSet ℐ c B₀) ν :=
  Iff.rfl

theorem contMinSet_subset_contFeasibleSet (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) (a : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    contMinSet ℐ c B₀ a A ⊆ contFeasibleSet ℐ c B₀ :=
  fun _ h ↦ h.1

theorem contMinSet_subset_contFeasibleSetCover {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) :
    contMinSet ℐ c B₀ a A ⊆ contFeasibleSetCover ℐ c B₀ a := by
  intro ν hν
  obtain ⟨ν₁, hν₁⟩ := hcov
  refine ⟨hν.1, (contObjReal_lt_one_iff ℐ a ν A).mp ?_⟩
  exact (hν.2 hν₁.1).trans_lt ((contObjReal_lt_one_iff ℐ a ν₁ A).mpr hν₁.2)

theorem mem_contMinSet_iff_isMinOn_allocMinVar {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν : Finset (Fin k) → ℝ} :
    ν ∈ contMinSet ℐ c B₀ a A ↔
      ν ∈ contFeasibleSetCover ℐ c B₀ a ∧
        IsMinOn (allocMinVar ℐ A a) (contFeasibleSetCover ℐ c B₀ a) ν := by
  constructor
  · intro hν
    have hmem : ν ∈ contFeasibleSetCover ℐ c B₀ a :=
      contMinSet_subset_contFeasibleSetCover hcov hν
    refine ⟨hmem, fun ν' hν' ↦ ?_⟩
    have hle : contObjReal ℐ a ν A ≤ contObjReal ℐ a ν' A := hν.2 hν'.1
    rw [contObjReal_of_coversSupportReal hmem.2, contObjReal_of_coversSupportReal hν'.2] at hle
    have hexp : Real.exp (-allocMinVar ℐ A a ν') ≤ Real.exp (-allocMinVar ℐ A a ν) := by
      linarith
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hexp)
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem.1, fun ν' hν' ↦ ?_⟩
    classical
    by_cases hcov' : CoversSupportReal ℐ a ν'
    · change contObjReal ℐ a ν A ≤ contObjReal ℐ a ν' A
      rw [contObjReal_of_coversSupportReal hmem.2, contObjReal_of_coversSupportReal hcov']
      have hle : Real.exp (-allocMinVar ℐ A a ν') ≤ Real.exp (-allocMinVar ℐ A a ν) :=
        Real.exp_le_exp.mpr (neg_le_neg (hmin ⟨hν', hcov'⟩))
      linarith
    · change contObjReal ℐ a ν A ≤ contObjReal ℐ a ν' A
      rw [contObjReal_of_not_coversSupportReal hcov']
      exact contObjReal_le_one ℐ a ν A

theorem mem_contMinSet_iff_contOptimalVariance {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) {ν : Finset (Fin k) → ℝ} :
    ν ∈ contMinSet ℐ c B₀ a A ↔
      ν ∈ contFeasibleSetCover ℐ c B₀ a ∧
        allocMinVar ℐ A a ν = contOptimalVariance ℐ c B₀ A a := by
  rw [mem_contMinSet_iff_isMinOn_allocMinVar hcov]
  refine and_congr_right fun hν ↦ ⟨fun hmin ↦ ?_, fun heq ν' hν' ↦ ?_⟩
  · exact le_antisymm (le_contOptimalVariance hcov fun ν' hν' ↦ hmin hν')
      (contOptimalVariance_le_allocMinVar hA hν)
  · change allocMinVar ℐ A a ν ≤ allocMinVar ℐ A a ν'
    rw [heq]
    exact contOptimalVariance_le_allocMinVar hA hν'

/-- Feasible discrete allocations supported on `ℐ` (`n I = 0` for `I ∉ ℐ`) whose positive
support covers `supp(a)`. -/
def discreteFeasibleSetCover (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    Set (Finset (Fin k) → ℕ) :=
  {n | (∀ I ∉ ℐ, n I = 0) ∧ SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n}

theorem discreteFeasibleSetCover_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    discreteFeasibleSetCover ℐ c B a =
      {n | (∀ I ∉ ℐ, n I = 0) ∧ SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n} := by
  rfl

@[simp, grind =]
theorem mem_discreteFeasibleSetCover_iff {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {a : Fin k → ℝ}
    {n : Finset (Fin k) → ℕ} :
    n ∈ discreteFeasibleSetCover ℐ c B a ↔
      (∀ I ∉ ℐ, n I = 0) ∧ SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n :=
  Iff.rfl

/-- Set of optimal integer allocations `n*_t(A)` supported on `ℐ` minimizing
`allocMinVar ℐ A a` under scaled budget `t • B₀` and support coverage. -/
def discreteMinSet (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B₀ : Fin m → ℝ) (a : Fin k → ℝ) (t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Set (Finset (Fin k) → ℕ) :=
  {n ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a |
    IsMinOn (fun n' ↦ allocMinVar ℐ A a (fun I ↦ (n' I : ℝ)))
      (discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a) n}

theorem discreteMinSet_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B₀ : Fin m → ℝ) (a : Fin k → ℝ) (t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    discreteMinSet ℐ c B₀ a t A =
      {n ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a |
        IsMinOn (fun n' ↦ allocMinVar ℐ A a (fun I ↦ (n' I : ℝ)))
          (discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a) n} := by
  rfl

@[simp, grind =]
theorem mem_discreteMinSet_iff {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} {t : ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} {n : Finset (Fin k) → ℕ} :
    n ∈ discreteMinSet ℐ c B₀ a t A ↔
      n ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a ∧
        IsMinOn (fun n' ↦ allocMinVar ℐ A a (fun I ↦ (n' I : ℝ)))
          (discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a) n :=
  Iff.rfl

theorem discreteMinSet_subset_discreteFeasibleSetCover (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) (a : Fin k → ℝ) (t : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    discreteMinSet ℐ c B₀ a t A ⊆ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a :=
  fun _ h ↦ h.1

theorem mem_discreteMinSet_iff_optimalVariance {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} {t : ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {n : Finset (Fin k) → ℕ} :
    n ∈ discreteMinSet ℐ c B₀ a t A ↔
      n ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a ∧
        allocMinVar ℐ A a (fun I ↦ (n I : ℝ)) =
          optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) A a := by
  refine ⟨fun ⟨hn, hmin⟩ ↦ ⟨hn, le_antisymm ?_ ?_⟩, fun ⟨hn, heq⟩ ↦ ⟨hn, fun n' hn' ↦ ?_⟩⟩
  · refine le_optimalVariance ⟨n, hn.2⟩ fun n' hBn' hcovn' ↦ ?_
    let n₀ : Finset (Fin k) → ℕ := fun I ↦ if I ∈ ℐ then n' I else 0
    have hn₀ : n₀ ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a := by
      refine ⟨fun I hI ↦ by simp [n₀, hI], ?_, ?_⟩
      · rw [satisfiesBudget_iff] at hBn' ⊢
        intro ℓ
        exact (Finset.sum_congr rfl fun I hI ↦ by simp [n₀, hI]).le.trans (hBn' ℓ)
      · rw [coversSupport_iff] at hcovn' ⊢
        intro i hai
        obtain ⟨I, hI, hp, hiI⟩ := hcovn' i hai
        exact ⟨I, hI, by simpa [n₀, hI] using hp, hiI⟩
    have hinfo : infoMatrix ℐ A (fun I ↦ (n₀ I : ℝ)) = infoMatrix ℐ A (fun I ↦ (n' I : ℝ)) := by
      simp only [infoMatrix_def]
      exact Finset.sum_congr rfl fun I hI ↦ by simp [n₀, hI]
    have hle : allocMinVar ℐ A a (fun I ↦ (n I : ℝ)) ≤
        allocMinVar ℐ A a (fun I ↦ (n₀ I : ℝ)) := hmin hn₀
    rw [allocMinVar_def, allocMinVar_def] at hle ⊢
    rwa [hinfo] at hle
  · exact optimalVariance_le_allocMinVar hA hn.2.1 hn.2.2
  · change allocMinVar ℐ A a (fun I ↦ (n I : ℝ)) ≤ allocMinVar ℐ A a (fun I ↦ (n' I : ℝ))
    rw [heq]
    exact optimalVariance_le_allocMinVar hA hn'.2.1 hn'.2.2

theorem discreteMinSet_nonempty {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} {t : ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hne : ∃ n, SatisfiesBudget ℐ c (fun ℓ ↦ t * B₀ ℓ) n ∧ CoversSupport ℐ a n) :
    (discreteMinSet ℐ c B₀ a t A).Nonempty := by
  obtain ⟨n, hzero, hB, hcov, heq, _⟩ :=
    exists_eq_optimalVariance (ℐ := ℐ) hc_nonneg hc_pos A a hne
  exact ⟨n, (mem_discreteMinSet_iff_optimalVariance hA).mpr ⟨⟨hzero, hB, hcov⟩, heq⟩⟩

end ContinuousDefs

/-! ### 2. Positive homogeneity and scaling -/

section Scaling

variable {k m : ℕ}

theorem infoMatrix_smul (ℐ : Finset (Finset (Fin k))) (S : Matrix (Fin k) (Fin k) ℝ)
    (t : ℝ) (ν : Finset (Fin k) → ℝ) :
    infoMatrix ℐ S (t • ν) = t • infoMatrix ℐ S ν := by
  simp only [infoMatrix_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem hermitianPseudoInverse_smul_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {t : ℝ} (ht : t ≠ 0) :
    (t • M).hermitianPseudoInverse = t⁻¹ • M.hermitianPseudoInverse := by
  symm
  refine eq_hermitianPseudoInverse_of_penrose (hM.smul (by rw [IsSelfAdjoint, star_trivial]))
    ?_ ?_ ?_ ?_
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : t * (t⁻¹ * t) = t := by field_simp
    rw [hmul, mul_hermitianPseudoInverse_mul hM]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : t⁻¹ * (t * t⁻¹) = t⁻¹ := by field_simp
    rw [hmul, hermitianPseudoInverse_mul_self_mul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
    exact isHermitian_mul_hermitianPseudoInverse M
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
    exact isHermitian_hermitianPseudoInverse_mul M

/-- Positive homogeneity of `allocMinVar`: for `t ≠ 0`,
`allocMinVar ℐ S a (t • ν) = t⁻¹ * allocMinVar ℐ S a ν`. -/
theorem allocMinVar_smul (ℐ : Finset (Finset (Fin k))) (S : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) {t : ℝ} (ht : t ≠ 0) (ν : Finset (Fin k) → ℝ) :
    allocMinVar ℐ S a (t • ν) = t⁻¹ * allocMinVar ℐ S a ν := by
  rw [allocMinVar_def, infoMatrix_smul,
    hermitianPseudoInverse_smul_of_ne_zero (isHermitian_infoMatrix ℐ S ν) ht,
    smul_mulVec, dotProduct_smul, smul_eq_mul, allocMinVar_def]

theorem smul_mem_contFeasibleSet_smul_iff {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {t : ℝ} (ht : 0 < t)
    {ν : Finset (Fin k) → ℝ} :
    (t • ν) ∈ contFeasibleSet ℐ c (fun ℓ ↦ t * B₀ ℓ) ↔ ν ∈ contFeasibleSet ℐ c B₀ := by
  simp only [mem_contFeasibleSet_iff, satisfiesContBudget_iff, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨⟨hnn, hbud⟩, hzero⟩ ↦ ⟨⟨fun I hI ↦ ?_, fun ℓ ↦ ?_⟩, fun I hI ↦ ?_⟩,
      fun ⟨⟨hnn, hbud⟩, hzero⟩ ↦ ⟨⟨fun I hI ↦ mul_nonneg ht.le (hnn I hI), fun ℓ ↦ ?_⟩,
        fun I hI ↦ by simp [hzero I hI]⟩⟩
  · exact nonneg_of_mul_nonneg_right (hnn I hI) ht
  · have hsum : t * ∑ I ∈ ℐ, ν I * c I ℓ ≤ t * B₀ ℓ := by
      simpa only [Finset.mul_sum, mul_assoc] using hbud ℓ
    exact le_of_mul_le_mul_left hsum ht
  · exact (mul_eq_zero.mp (hzero I hI)).resolve_left ht.ne'
  · calc ∑ I ∈ ℐ, t * ν I * c I ℓ = t * ∑ I ∈ ℐ, ν I * c I ℓ := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ t * B₀ ℓ := mul_le_mul_of_nonneg_left (hbud ℓ) ht.le

theorem coversSupportReal_smul_iff {ℐ : Finset (Finset (Fin k))} {a : Fin k → ℝ}
    {t : ℝ} (ht : 0 < t) {ν : Finset (Fin k) → ℝ} :
    CoversSupportReal ℐ a (t • ν) ↔ CoversSupportReal ℐ a ν := by
  simp only [coversSupportReal_iff, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ht]

theorem smul_mem_contFeasibleSetCover_smul_iff {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} {t : ℝ} (ht : 0 < t)
    {ν : Finset (Fin k) → ℝ} :
    (t • ν) ∈ contFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a ↔
      ν ∈ contFeasibleSetCover ℐ c B₀ a := by
  simp only [mem_contFeasibleSetCover_iff, smul_mem_contFeasibleSet_smul_iff ht,
    coversSupportReal_smul_iff ht]

theorem contOptimalVariance_smul (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (a : Fin k → ℝ) {t : ℝ} (ht : 0 < t) :
    contOptimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a = t⁻¹ * contOptimalVariance ℐ c B₀ S a := by
  by_cases hne : (contFeasibleSetCover ℐ c B₀ a).Nonempty
  · have hne_t : (contFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a).Nonempty := by
      obtain ⟨ν, hν⟩ := hne
      exact ⟨t • ν, (smul_mem_contFeasibleSetCover_smul_iff ht).mpr hν⟩
    refine le_antisymm ?_ ?_
    · have h1 : t * contOptimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a ≤
          contOptimalVariance ℐ c B₀ S a := by
        refine le_contOptimalVariance (S := S) hne fun ν hν ↦ ?_
        have hle := contOptimalVariance_le_allocMinVar hS
          ((smul_mem_contFeasibleSetCover_smul_iff ht).mpr hν)
        rw [allocMinVar_smul ℐ S a ht.ne' ν] at hle
        exact (le_inv_mul_iff₀ ht).mp hle
      calc contOptimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a
          = t⁻¹ * (t * contOptimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ t⁻¹ * contOptimalVariance ℐ c B₀ S a :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
    · refine le_contOptimalVariance (S := S) hne_t fun ν hν ↦ ?_
      have hmem : (t⁻¹ • ν) ∈ contFeasibleSetCover ℐ c B₀ a := by
        rw [← smul_mem_contFeasibleSetCover_smul_iff ht, smul_smul, mul_inv_cancel₀ ht.ne',
          one_smul]
        exact hν
      have hle := contOptimalVariance_le_allocMinVar hS hmem
      have heq : allocMinVar ℐ S a ν = t⁻¹ * allocMinVar ℐ S a (t⁻¹ • ν) := by
        have h2 := allocMinVar_smul ℐ S a ht.ne' (t⁻¹ • ν)
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h2
        exact h2
      rw [heq]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
  · have hne_t : ¬ (contFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a).Nonempty := by
      rintro ⟨ν, hν⟩
      apply hne
      refine ⟨t⁻¹ • ν, ?_⟩
      rw [← smul_mem_contFeasibleSetCover_smul_iff ht, smul_smul, mul_inv_cancel₀ ht.ne',
        one_smul]
      exact hν
    simp [contOptimalVariance_def, Set.not_nonempty_iff_eq_empty.mp hne,
      Set.not_nonempty_iff_eq_empty.mp hne_t]

end Scaling

end Papers.arxiv_2603_27414
