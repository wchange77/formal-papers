module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongming Chen, Chen Ling, Liqun Qi, Hong
   Yan, "A regularization-patching dual quaternion optimization method for solving the hand-eye
   calibration problem", arXiv:2209.07870 (v1), https://arxiv.org/abs/2209.07870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Algebra.Quaternion.DualQuaternion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Numbers: Lexicographic Total Order and Absolute Value

This module formalizes Section 2.1 of Chen, Ling, Qi, and Yan (`arXiv:2209.07870v1`) on the
canonical `Mathlib` carrier `DualNumber ℝ` (`ℝ[ε]`):

1. **Lexicographic total order (`dualLe`, `dualLt`)**: weak inequality `p ≤ᵈ q` (`p_st < q_st`,
   or `p_st = q_st` and `p_I ≤ q_I`), strict inequality `p <ᵈ q`, reflexivity, transitivity,
   antisymmetry, totality, trichotomy, and compatibility with addition and nonnegative scalar
   multiplication.
2. **Dual-number absolute value (`dualAbs`)**: `|q| = |q_st| + (q_st q_I / |q_st|) ε` when
   `q_st ≠ 0` and `|q_I| ε` when `q_st = 0`, nonnegativity `0 ≤ᵈ dualAbs q`, zero
   characterization, evenness, and `dualAbs q ^ 2 = q ^ 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TrivSqZeroExt DualNumber

namespace Papers.arxiv_2209_07870

/-! ### 1. Section 2.1: Total Order on Dual Numbers -/

section DualOrder

/-- Lexicographic weak inequality `p ≤ᵈ q` on `ℝ[ε]`: `p.fst < q.fst`, or `p.fst = q.fst` and
`p.snd ≤ q.snd`. -/
def dualLe (p q : ℝ[ε]) : Prop :=
  p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd)

/-- Lexicographic strict inequality `p <ᵈ q` on `ℝ[ε]`: `p.fst < q.fst`, or `p.fst = q.fst` and
`p.snd < q.snd`. -/
def dualLt (p q : ℝ[ε]) : Prop :=
  p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd)

/-- Scoped notation `≤ᵈ` for `dualLe`. -/
scoped infix:50 " ≤ᵈ " => dualLe

/-- Scoped notation `<ᵈ` for `dualLt`. -/
scoped infix:50 " <ᵈ " => dualLt

/-- Unfolding lemma for `dualLe`. -/
theorem dualLe_def (p q : ℝ[ε]) :
    dualLe p q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd) :=
  Iff.rfl

/-- Unfolding lemma for `dualLt`. -/
theorem dualLt_def (p q : ℝ[ε]) :
    dualLt p q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd) :=
  Iff.rfl

/-- Characterization of `dualLe p 0`. -/
theorem dualLe_zero_iff (p : ℝ[ε]) :
    dualLe p 0 ↔ p.fst < 0 ∨ (p.fst = 0 ∧ p.snd ≤ 0) :=
  Iff.rfl

/-- Characterization of `dualLe 0 p`. -/
theorem zero_dualLe_iff (p : ℝ[ε]) :
    dualLe 0 p ↔ 0 < p.fst ∨ (p.fst = 0 ∧ 0 ≤ p.snd) := by
  simp only [dualLe_def, fst_zero, snd_zero, eq_comm]

/-- Characterization of `dualLt p 0`. -/
theorem dualLt_zero_iff (p : ℝ[ε]) :
    dualLt p 0 ↔ p.fst < 0 ∨ (p.fst = 0 ∧ p.snd < 0) :=
  Iff.rfl

/-- Characterization of `dualLt 0 p`. -/
theorem zero_dualLt_iff (p : ℝ[ε]) :
    dualLt 0 p ↔ 0 < p.fst ∨ (p.fst = 0 ∧ 0 < p.snd) := by
  simp only [dualLt_def, fst_zero, snd_zero, eq_comm]

/-- Reflexivity of `dualLe`. -/
theorem dualLe_refl (p : ℝ[ε]) : dualLe p p :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `dualLe`. -/
theorem dualLe_trans {p q r : ℝ[ε]} (hpq : dualLe p q) (hqr : dualLe q r) : dualLe p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

/-- Antisymmetry of `dualLe`. -/
theorem dualLe_antisymm {p q : ℝ[ε]} (hpq : dualLe p q) (hqp : dualLe q p) : p = q := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
  · exact False.elim (lt_asymm h1 h3)
  · exact False.elim (ne_of_lt h1 h3.symm)
  · exact False.elim (ne_of_lt h3 h1.symm)
  · exact TrivSqZeroExt.ext h1 (le_antisymm h2 h4)

/-- Totality of `dualLe`. -/
theorem dualLe_total (p q : ℝ[ε]) : dualLe p q ∨ dualLe q p := by
  rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total p.snd q.snd with hs1 | hs2
    · exact Or.inl (Or.inr ⟨heq, hs1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hs2⟩)
  · exact Or.inr (Or.inl hgt)

/-- Trichotomy of `dualLt`. -/
theorem dualLt_trichotomy (p q : ℝ[ε]) : dualLt p q ∨ p = q ∨ dualLt q p := by
  rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy p.snd q.snd with hslt | hseq | hsgt
    · exact Or.inl (Or.inr ⟨heq, hslt⟩)
    · exact Or.inr (Or.inl (TrivSqZeroExt.ext heq hseq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hsgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Strict inequality `dualLt p q` holds iff `dualLe p q` and `¬ dualLe q p`. -/
theorem dualLt_iff_dualLe_and_not_dualLe (p q : ℝ[ε]) :
    dualLt p q ↔ dualLe p q ∧ ¬ dualLe q p := by
  constructor
  · rintro (hlt | ⟨heq, hslt⟩)
    · refine ⟨Or.inl hlt, ?_⟩
      rintro (hgt | ⟨heq', _⟩)
      · exact lt_asymm hlt hgt
      · exact ne_of_lt hlt heq'.symm
    · refine ⟨Or.inr ⟨heq, le_of_lt hslt⟩, ?_⟩
      rintro (hgt | ⟨_, hsle⟩)
      · rw [heq] at hgt
        exact lt_irrefl _ hgt
      · exact not_le_of_gt hslt hsle
  · rintro ⟨hpq, hnot⟩
    rcases hpq with hlt | ⟨heq, hsle⟩
    · exact Or.inl hlt
    · rcases eq_or_lt_of_le hsle with hseq | hslt
      · exact False.elim (hnot (Or.inr ⟨heq.symm, le_of_eq hseq.symm⟩))
      · exact Or.inr ⟨heq, hslt⟩

/-- Strict inequality implies weak inequality. -/
theorem dualLe_of_dualLt {p q : ℝ[ε]} (h : dualLt p q) : dualLe p q :=
  ((dualLt_iff_dualLe_and_not_dualLe p q).mp h).1

/-- Negation of `dualLe` is `dualLt`. -/
theorem not_dualLe_iff_dualLt (p q : ℝ[ε]) : ¬ dualLe p q ↔ dualLt q p := by
  rw [dualLt_iff_dualLe_and_not_dualLe]
  exact ⟨fun h ↦ ⟨(dualLe_total p q).resolve_left h, h⟩, fun h ↦ h.2⟩

/-- Negation of `dualLt` is `dualLe`. -/
theorem not_dualLt_iff_dualLe (p q : ℝ[ε]) : ¬ dualLt p q ↔ dualLe q p := by
  rw [← not_dualLe_iff_dualLt, not_not]

/-- Irreflexivity of `dualLt`. -/
theorem dualLt_irrefl (p : ℝ[ε]) : ¬ dualLt p p := by
  rw [dualLt_iff_dualLe_and_not_dualLe]
  exact fun h ↦ h.2 h.1

/-- Transitivity of `dualLt`. -/
theorem dualLt_trans {p q r : ℝ[ε]} (hpq : dualLt p q) (hqr : dualLt q r) : dualLt p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

/-- Weak inequality `dualLe p q` when `p.fst < q.fst`. -/
theorem dualLe_of_fst_lt {p q : ℝ[ε]} (h : p.fst < q.fst) : dualLe p q :=
  Or.inl h

/-- Weak inequality `dualLe p q` when `p.fst = q.fst` and `p.snd ≤ q.snd`. -/
theorem dualLe_of_fst_eq {p q : ℝ[ε]} (hfst : p.fst = q.fst) (hsnd : p.snd ≤ q.snd) :
    dualLe p q :=
  Or.inr ⟨hfst, hsnd⟩

/-- Standard parts satisfy `p.fst ≤ q.fst` whenever `dualLe p q`. -/
theorem fst_le_of_dualLe {p q : ℝ[ε]} (h : dualLe p q) : p.fst ≤ q.fst := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Left addition preserves `dualLe`. -/
theorem dualLe_add_left {p q : ℝ[ε]} (h : dualLe p q) (r : ℝ[ε]) : dualLe (r + p) (r + q) := by
  rcases h with hlt | ⟨heq, hsle⟩
  · exact Or.inl (by simp only [fst_add]; linarith)
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [fst_add, heq]
    · simp only [snd_add]; linarith

/-- Right addition preserves `dualLe`. -/
theorem dualLe_add_right {p q : ℝ[ε]} (h : dualLe p q) (r : ℝ[ε]) : dualLe (p + r) (q + r) := by
  rw [add_comm p r, add_comm q r]
  exact dualLe_add_left h r

/-- Left addition cancellation for `dualLe`. -/
theorem dualLe_add_iff_left (p q r : ℝ[ε]) : dualLe (r + p) (r + q) ↔ dualLe p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ dualLe_add_left h r⟩
  have h' := dualLe_add_left h (-r)
  simpa only [neg_add_cancel_left] using h'

/-- Right addition cancellation for `dualLe`. -/
theorem dualLe_add_iff_right (p q r : ℝ[ε]) : dualLe (p + r) (q + r) ↔ dualLe p q := by
  rw [add_comm p r, add_comm q r]
  exact dualLe_add_iff_left p q r

/-- Addition of two weak dual inequalities. -/
theorem dualLe_add {p₁ q₁ p₂ q₂ : ℝ[ε]} (h₁ : dualLe p₁ q₁) (h₂ : dualLe p₂ q₂) :
    dualLe (p₁ + p₂) (q₁ + q₂) :=
  dualLe_trans (dualLe_add_right h₁ p₂) (dualLe_add_left h₂ q₁)

/-- Multiplication by a nonnegative real scalar preserves `dualLe`. -/
theorem dualLe_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {p q : ℝ[ε]} (h : dualLe p q) :
    dualLe (c • p) (c • q) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul]
    exact dualLe_refl 0
  · rcases h with hlt | ⟨heq, hsle⟩
    · exact Or.inl (by simp only [fst_smul, smul_eq_mul]; exact mul_lt_mul_of_pos_left hlt hcpos)
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [fst_smul, heq]
      · simp only [snd_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left hsle hc

end DualOrder

/-! ### 2. Section 2.1: Absolute Value on Dual Numbers -/

section DualAbs

/-- Absolute value `|q|` of a dual number `q = q_st + q_I ε` (Section 2.1):
`|q_st| + (q_st * q_I / |q_st|) ε` when `q_st ≠ 0`, and `|q_I| ε` when `q_st = 0`. -/
noncomputable def dualAbs (q : ℝ[ε]) : ℝ[ε] :=
  if q.fst ≠ 0 then
    inl |q.fst| + inr (q.fst * q.snd / |q.fst|)
  else
    inr |q.snd|

/-- Unfolding formula for `dualAbs`. -/
theorem dualAbs_def (q : ℝ[ε]) :
    dualAbs q = if q.fst ≠ 0 then
      inl |q.fst| + inr (q.fst * q.snd / |q.fst|)
    else
      inr |q.snd| := by
  rw [dualAbs]

/-- Evaluation of `dualAbs q` when `q.fst ≠ 0`. -/
@[simp] theorem dualAbs_of_fst_ne_zero {q : ℝ[ε]} (h : q.fst ≠ 0) :
    dualAbs q = inl |q.fst| + inr (q.fst * q.snd / |q.fst|) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

/-- Evaluation of `dualAbs q` when `q.fst = 0`. -/
@[simp] theorem dualAbs_of_fst_eq_zero {q : ℝ[ε]} (h : q.fst = 0) :
    dualAbs q = inr |q.snd| :=
  ite_eq_right_iff.mpr fun hne ↦ False.elim (hne h)

/-- Standard part of `dualAbs q` is always `|q.fst|`. -/
@[simp] theorem fst_dualAbs (q : ℝ[ε]) : (dualAbs q).fst = |q.fst| := by
  by_cases h : q.fst ≠ 0
  · simp [h]
  · push Not at h
    simp [h]

/-- `dualAbs 0 = 0`. -/
@[simp] theorem dualAbs_zero : dualAbs 0 = 0 := by
  simp [dualAbs]

/-- `dualAbs 1 = 1`. -/
@[simp] theorem dualAbs_one : dualAbs 1 = 1 := by
  simp [dualAbs]

/-- Nonnegativity `0 ≤ᵈ dualAbs q` for every dual number `q`. -/
theorem dualAbs_nonneg (q : ℝ[ε]) : 0 ≤ᵈ dualAbs q := by
  by_cases h : q.fst ≠ 0
  · rw [dualAbs_of_fst_ne_zero h]
    exact Or.inl (by simp [abs_pos.mpr h])
  · push Not at h
    rw [dualAbs_of_fst_eq_zero h]
    exact Or.inr ⟨by simp, by simp⟩

/-- `dualAbs q = 0` if and only if `q = 0`. -/
@[simp] theorem dualAbs_eq_zero_iff (q : ℝ[ε]) : dualAbs q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dualAbs_zero⟩
  by_cases hfst : q.fst ≠ 0
  · have h1 := congrArg TrivSqZeroExt.fst h
    simp [hfst] at h1
  · push Not at hfst
    rw [dualAbs_of_fst_eq_zero hfst] at h
    have hsnd : |q.snd| = 0 := by simpa using congrArg TrivSqZeroExt.snd h
    exact TrivSqZeroExt.ext hfst (abs_eq_zero.mp hsnd)

/-- Evenness `dualAbs (-q) = dualAbs q`. -/
@[simp] theorem dualAbs_neg (q : ℝ[ε]) : dualAbs (-q) = dualAbs q := by
  by_cases h : q.fst ≠ 0
  · have hn : (-q).fst ≠ 0 := by simp [h]
    rw [dualAbs_of_fst_ne_zero hn, dualAbs_of_fst_ne_zero h]
    simp
  · push Not at h
    simp [h]

/-- Square of `dualAbs q` equals `q ^ 2` for every dual number `q`. -/
theorem dualAbs_sq (q : ℝ[ε]) : dualAbs q ^ 2 = q ^ 2 := by
  by_cases h : q.fst ≠ 0
  · rw [dualAbs_of_fst_ne_zero h]
    have habs : |q.fst| ≠ 0 := abs_ne_zero.mpr h
    ext
    · simp [sq]
    · simp only [sq, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add]
      field_simp [habs]
  · push Not at h
    rw [dualAbs_of_fst_eq_zero h]
    ext <;> simp [sq, h]

end DualAbs

end Papers.arxiv_2209_07870
