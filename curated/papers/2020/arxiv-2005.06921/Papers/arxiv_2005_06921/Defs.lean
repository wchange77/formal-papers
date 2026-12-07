module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GilbertElliott
public import PaperLib.InformationTheory.Coding.StreamingCode.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Admissible Erasure Patterns, and BEP (`arXiv:2005.06921v1`)

Core definitions and Section 2.2–2.3 setup from Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani,
and P. Vijay Kumar, *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott
Channel* (`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`):

- **Window weight and span**: `erasureSupport`, `windowErasureFinset`, `windowWeight` ($w(e_i^j)$),
  `patternWeight` ($w(e_1^n)$), `windowSpan` ($\mathrm{span}(e_i^j)$), and `patternSpan`
  ($\mathrm{span}(e_1^n)$).
- **Admissible erasure patterns (AEP)**: `isAEP`, `aepFinset`, `aepSet`, and equivalence with
  `InformationTheory.IsDCSWWindowPattern` (`isAEP_iff_forall_isDCSWWindowPattern`).
- **Block-erasure probability (BEP)**: `blockErasureProb` and `escBlockErasureProb`.

## Source correspondence

In `GE_rev_v11_full.tex` (up to `\end{document}` at line 787):
- Section 1 (`Notation`, lines 195–196): `erasureSupport`, `windowErasureFinset`, `windowWeight`,
  `patternWeight`, `windowSpan`, `patternSpan`.
- Section 2.2 (`Streaming Code Construction`, lines 212–221): `isAEP`, `aepFinset`, `aepSet`,
  `isAEP_iff_forall_isDCSWWindowPattern`.
- Section 2.3 (`Problem Setup`, lines 228–235): `blockErasureProb`, `escBlockErasureProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory

/-! ### 1. Window weight and window span of binary erasure patterns -/

section WindowWeightAndSpan

/-- Set of erased coordinate indices `{i : Fin n | e i = 1}` of `e : Fin n → Fin 2`. -/
def erasureSupport {n : ℕ} (e : Fin n → Fin 2) : Set (Fin n) :=
  {i : Fin n | e i = 1}

/-- Definitional unfolding of `erasureSupport`. -/
lemma erasureSupport_def {n : ℕ} (e : Fin n → Fin 2) :
    erasureSupport e = {i : Fin n | e i = 1} := by rfl

@[simp]
theorem mem_erasureSupport_iff {n : ℕ} (e : Fin n → Fin 2) (i : Fin n) :
    i ∈ erasureSupport e ↔ e i = 1 := Iff.rfl

@[simp]
theorem erasureSupport_zero (n : ℕ) : erasureSupport (0 : Fin n → Fin 2) = ∅ := by
  ext i
  simp

/-- Finset of erased indices `i : Fin n` lying in the half-open window `[l, r)`. -/
def windowErasureFinset {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < r ∧ e i = 1

/-- Definitional unfolding of `windowErasureFinset`. -/
lemma windowErasureFinset_def {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowErasureFinset e l r =
      Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < r ∧ e i = 1 := by rfl

@[simp]
theorem mem_windowErasureFinset_iff {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) (i : Fin n) :
    i ∈ windowErasureFinset e l r ↔ l ≤ i.1 ∧ i.1 < r ∧ e i = 1 := by
  simp [windowErasureFinset_def]

/-- Window Hamming weight $w(e_l^{r-1})$: number of erasures `e i = 1` with `l ≤ i < r`. -/
def windowWeight {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) : ℕ :=
  (windowErasureFinset e l r).card

/-- Definitional unfolding of `windowWeight`. -/
lemma windowWeight_def {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r = (windowErasureFinset e l r).card := by rfl

/-- Total Hamming weight $w(e_1^n)$ of an erasure pattern `e : Fin n → Fin 2`. -/
def patternWeight {n : ℕ} (e : Fin n → Fin 2) : ℕ :=
  windowWeight e 0 n

/-- Definitional unfolding of `patternWeight`. -/
lemma patternWeight_def {n : ℕ} (e : Fin n → Fin 2) :
    patternWeight e = windowWeight e 0 n := by rfl

theorem patternWeight_eq_ncard_erasureSupport {n : ℕ} (e : Fin n → Fin 2) :
    patternWeight e = (erasureSupport e).ncard := by
  rw [patternWeight_def, windowWeight_def]
  have heq : (windowErasureFinset e 0 n : Set (Fin n)) = erasureSupport e := by
    ext i
    simp
  rw [← heq, Set.ncard_coe_finset]

/-- Window burst span $\mathrm{span}(e_l^{r-1})$: `i_max - i_min + 1` over erased indices in
`[l, r)`, or `0` when no erasure occurs in `[l, r)`. -/
def windowSpan {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) : ℕ :=
  if h : (windowErasureFinset e l r).Nonempty then
    ((windowErasureFinset e l r).max' h).1 - ((windowErasureFinset e l r).min' h).1 + 1
  else 0

/-- Definitional unfolding of `windowSpan`. -/
lemma windowSpan_def {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowSpan e l r =
      if h : (windowErasureFinset e l r).Nonempty then
        ((windowErasureFinset e l r).max' h).1 - ((windowErasureFinset e l r).min' h).1 + 1
      else 0 := by rfl

/-- Total burst span $\mathrm{span}(e_1^n)$ of an erasure pattern `e : Fin n → Fin 2`. -/
def patternSpan {n : ℕ} (e : Fin n → Fin 2) : ℕ :=
  windowSpan e 0 n

/-- Definitional unfolding of `patternSpan`. -/
lemma patternSpan_def {n : ℕ} (e : Fin n → Fin 2) :
    patternSpan e = windowSpan e 0 n := by rfl

@[simp]
theorem windowWeight_zero_of_ge {n : ℕ} (e : Fin n → Fin 2) {l r : ℕ} (h : r ≤ l) :
    windowWeight e l r = 0 := by
  rw [windowWeight_def, Finset.card_eq_zero, windowErasureFinset_def, Finset.filter_eq_empty_iff]
  intro i _ hi
  omega

@[simp]
theorem windowSpan_zero_of_ge {n : ℕ} (e : Fin n → Fin 2) {l r : ℕ} (h : r ≤ l) :
    windowSpan e l r = 0 := by
  have hem : ¬ (windowErasureFinset e l r).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, windowErasureFinset_def, Finset.filter_eq_empty_iff]
    intro i _ hi
    omega
  simp [windowSpan_def, hem]

@[simp]
theorem windowWeight_zero_pattern (n l r : ℕ) :
    windowWeight (0 : Fin n → Fin 2) l r = 0 := by
  rw [windowWeight_def, Finset.card_eq_zero, windowErasureFinset_def, Finset.filter_eq_empty_iff]
  intro i _ hi
  simp at hi

@[simp]
theorem windowSpan_zero_pattern (n l r : ℕ) :
    windowSpan (0 : Fin n → Fin 2) l r = 0 := by
  have hem : ¬ (windowErasureFinset (0 : Fin n → Fin 2) l r).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, windowErasureFinset_def, Finset.filter_eq_empty_iff]
    intro i _ hi
    simp at hi
  simp [windowSpan_def, hem]

@[simp]
theorem patternWeight_zero (n : ℕ) : patternWeight (0 : Fin n → Fin 2) = 0 :=
  windowWeight_zero_pattern n 0 n

@[simp]
theorem patternSpan_zero (n : ℕ) : patternSpan (0 : Fin n → Fin 2) = 0 :=
  windowSpan_zero_pattern n 0 n

theorem windowWeight_eq_zero_iff {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r = 0 ↔ ∀ i : Fin n, l ≤ i.1 → i.1 < r → e i ≠ 1 := by
  rw [windowWeight_def, Finset.card_eq_zero, windowErasureFinset_def, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_and]

theorem windowWeight_pos_iff {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    0 < windowWeight e l r ↔ ∃ i : Fin n, l ≤ i.1 ∧ i.1 < r ∧ e i = 1 := by
  rw [windowWeight_def, Finset.card_pos]
  simp [Finset.Nonempty]

theorem windowSpan_eq_zero_iff {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowSpan e l r = 0 ↔ windowWeight e l r = 0 := by
  rw [windowSpan_def, windowWeight_def, Finset.card_eq_zero]
  by_cases h : (windowErasureFinset e l r).Nonempty
  · have hne : windowErasureFinset e l r ≠ ∅ := Finset.nonempty_iff_ne_empty.mp h
    have hle : ((windowErasureFinset e l r).min' h).1 ≤
        ((windowErasureFinset e l r).max' h).1 :=
      Fin.le_def.mp ((windowErasureFinset e l r).min'_le _ ((windowErasureFinset e l r).max'_mem h))
    simp only [dite_eq_left_of_eq_true (eq_true h), hne, iff_false]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem windowWeight_le_card {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r ≤ n := by
  rw [windowWeight_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem windowWeight_le_sub {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r ≤ r - l := by
  rw [windowWeight_def]
  let img : Finset ℕ := (windowErasureFinset e l r).image Fin.val
  have hcard : (windowErasureFinset e l r).card = img.card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  have hsub : img ⊆ Finset.Ico l r := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [mem_windowErasureFinset_iff] at hi
    exact Finset.mem_Ico.mpr ⟨hi.1, hi.2.1⟩
  rw [hcard]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem windowWeight_mono {n : ℕ} (e : Fin n → Fin 2) {l₁ l₂ r₁ r₂ : ℕ}
    (hl : l₂ ≤ l₁) (hr : r₁ ≤ r₂) :
    windowWeight e l₁ r₁ ≤ windowWeight e l₂ r₂ := by
  rw [windowWeight_def, windowWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [mem_windowErasureFinset_iff] at hi ⊢
  exact ⟨hl.trans hi.1, hi.2.1.trans_le hr, hi.2.2⟩

theorem windowWeight_split {n : ℕ} (e : Fin n → Fin 2) {l m r : ℕ}
    (hlm : l ≤ m) (hmr : m ≤ r) :
    windowWeight e l r = windowWeight e l m + windowWeight e m r := by
  rw [windowWeight_def, windowWeight_def, windowWeight_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_windowErasureFinset_iff, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_windowErasureFinset_iff] at hi₁ hi₂
    omega

theorem windowWeight_succ_right {n : ℕ} (e : Fin n → Fin 2) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < n) :
    windowWeight e l (r + 1) = windowWeight e l r + (if e ⟨r, hr⟩ = 1 then 1 else 0) := by
  rw [windowWeight_split e hlr (Nat.le_succ r)]
  congr 1
  have hset : windowErasureFinset e r (r + 1) =
      if e ⟨r, hr⟩ = 1 then {⟨r, hr⟩} else ∅ := by
    ext i
    split_ifs with he
    · simp only [mem_windowErasureFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ Fin.ext (by change i.1 = r; omega), fun h ↦ ?_⟩
      subst h
      exact ⟨le_rfl, Nat.lt_succ_self r, he⟩
    · simp only [mem_windowErasureFinset_iff, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2 h3
      have hi : i = ⟨r, hr⟩ := Fin.ext (by change i.1 = r; omega)
      exact he (hi ▸ h3)
  rw [windowWeight_def, hset]
  split_ifs <;> simp

theorem windowWeight_le_windowSpan {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r ≤ windowSpan e l r := by
  rw [windowWeight_def, windowSpan_def]
  by_cases h : (windowErasureFinset e l r).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    let lo := ((windowErasureFinset e l r).min' h).1
    let hi := ((windowErasureFinset e l r).max' h).1
    let img : Finset ℕ := (windowErasureFinset e l r).image Fin.val
    have hcard : (windowErasureFinset e l r).card = img.card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    have hsub : img ⊆ Finset.Icc lo hi := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨Fin.le_def.mp ((windowErasureFinset e l r).min'_le i hiS),
        Fin.le_def.mp ((windowErasureFinset e l r).le_max' i hiS)⟩
    have hle : lo ≤ hi :=
      Fin.le_def.mp ((windowErasureFinset e l r).min'_le _ ((windowErasureFinset e l r).max'_mem h))
    have hcard_le : img.card ≤ hi + 1 - lo := (Finset.card_le_card hsub).trans (by simp)
    rw [hcard]
    omega
  · rw [dite_eq_right_of_eq_false (eq_false h), Finset.not_nonempty_iff_eq_empty.mp h,
      Finset.card_empty]

theorem windowSpan_le_of_subset_Ico {n : ℕ} (e : Fin n → Fin 2) {l r s₀ b : ℕ}
    (h : ∀ i : Fin n, l ≤ i.1 → i.1 < r → e i = 1 → s₀ ≤ i.1 ∧ i.1 < s₀ + b) :
    windowSpan e l r ≤ b := by
  rw [windowSpan_def]
  split_ifs with hne
  · have hmin := (windowErasureFinset e l r).min'_mem hne
    have hmax := (windowErasureFinset e l r).max'_mem hne
    rw [mem_windowErasureFinset_iff] at hmin hmax
    have h1 := h _ hmin.1 hmin.2.1 hmin.2.2
    have h2 := h _ hmax.1 hmax.2.1 hmax.2.2
    omega
  · exact Nat.zero_le b

theorem exists_Ico_of_windowSpan_le {n : ℕ} (e : Fin n → Fin 2) {l r b : ℕ}
    (hspan : windowSpan e l r ≤ b) :
    ∃ s₀ : ℕ, ∀ i : Fin n, l ≤ i.1 → i.1 < r → e i = 1 → s₀ ≤ i.1 ∧ i.1 < s₀ + b := by
  rw [windowSpan_def] at hspan
  split_ifs at hspan with hne
  · refine ⟨((windowErasureFinset e l r).min' hne).1, fun i hli hir hei ↦ ?_⟩
    have hi : i ∈ windowErasureFinset e l r :=
      (mem_windowErasureFinset_iff e l r i).mpr ⟨hli, hir, hei⟩
    have hle1 : ((windowErasureFinset e l r).min' hne).1 ≤ i.1 :=
      Fin.le_def.mp ((windowErasureFinset e l r).min'_le i hi)
    have hle2 : i.1 ≤ ((windowErasureFinset e l r).max' hne).1 :=
      Fin.le_def.mp ((windowErasureFinset e l r).le_max' i hi)
    omega
  · refine ⟨0, fun i hli hir hei ↦ ?_⟩
    exact absurd ⟨i, (mem_windowErasureFinset_iff e l r i).mpr ⟨hli, hir, hei⟩⟩ hne

theorem windowSpan_mono {n : ℕ} (e : Fin n → Fin 2) {l₁ l₂ r₁ r₂ : ℕ}
    (hl : l₂ ≤ l₁) (hr : r₁ ≤ r₂) :
    windowSpan e l₁ r₁ ≤ windowSpan e l₂ r₂ := by
  by_cases h0 : windowSpan e l₁ r₁ = 0
  · rw [h0]
    exact Nat.zero_le _
  · have hne1 : (windowErasureFinset e l₁ r₁).Nonempty := by
      rw [← Finset.card_pos, ← windowWeight_def]
      by_contra hc
      push Not at hc
      rw [Nat.le_zero, ← windowSpan_eq_zero_iff] at hc
      exact h0 hc
    have hne2 : (windowErasureFinset e l₂ r₂).Nonempty := by
      rcases hne1 with ⟨i, hi⟩
      rw [mem_windowErasureFinset_iff] at hi
      exact ⟨i, (mem_windowErasureFinset_iff e l₂ r₂ i).mpr
        ⟨hl.trans hi.1, hi.2.1.trans_le hr, hi.2.2⟩⟩
    have hmin1 := (windowErasureFinset e l₁ r₁).min'_mem hne1
    have hmax1 := (windowErasureFinset e l₁ r₁).max'_mem hne1
    rw [mem_windowErasureFinset_iff] at hmin1 hmax1
    have hmin1_in2 : (windowErasureFinset e l₁ r₁).min' hne1 ∈ windowErasureFinset e l₂ r₂ :=
      (mem_windowErasureFinset_iff e l₂ r₂ _).mpr
        ⟨hl.trans hmin1.1, hmin1.2.1.trans_le hr, hmin1.2.2⟩
    have hmax1_in2 : (windowErasureFinset e l₁ r₁).max' hne1 ∈ windowErasureFinset e l₂ r₂ :=
      (mem_windowErasureFinset_iff e l₂ r₂ _).mpr
        ⟨hl.trans hmax1.1, hmax1.2.1.trans_le hr, hmax1.2.2⟩
    have h1 := Fin.le_def.mp ((windowErasureFinset e l₂ r₂).min'_le _ hmin1_in2)
    have h2 := Fin.le_def.mp ((windowErasureFinset e l₂ r₂).le_max' _ hmax1_in2)
    rw [windowSpan_def, windowSpan_def,
      dite_eq_left_of_eq_true (eq_true hne1),
      dite_eq_left_of_eq_true (eq_true hne2)]
    omega

theorem windowWeight_eq_sum {n : ℕ} (e : Fin n → Fin 2) (l r : ℕ) :
    windowWeight e l r =
      ∑ i : Fin n, if l ≤ i.1 ∧ i.1 < r ∧ e i = 1 then 1 else 0 := by
  rw [windowWeight_def, windowErasureFinset_def, Finset.card_filter]

theorem patternWeight_eq_sum {n : ℕ} (e : Fin n → Fin 2) :
    patternWeight e = ∑ i : Fin n, if e i = 1 then 1 else 0 := by
  rw [patternWeight_def, windowWeight_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 < n := i.2
  simp [hi]

theorem patternWeight_eq_zero_iff {n : ℕ} (e : Fin n → Fin 2) :
    patternWeight e = 0 ↔ e = 0 := by
  rw [patternWeight_def, windowWeight_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hne : e i ≠ 1 := h i (Nat.zero_le _) i.2
    have hlt : (e i).1 < 2 := (e i).2
    have hne1 : (e i).1 ≠ 1 := fun hv ↦ hne (Fin.ext hv)
    change (e i).1 = 0
    omega
  · rintro rfl i _ _
    simp

theorem patternSpan_eq_zero_iff {n : ℕ} (e : Fin n → Fin 2) :
    patternSpan e = 0 ↔ e = 0 := by
  rw [patternSpan_def, windowSpan_eq_zero_iff, ← patternWeight_def, patternWeight_eq_zero_iff]

theorem windowWeight_add_compl {n : ℕ} (e : Fin n → Fin 2) {l m r : ℕ}
    (hl : l ≤ m) (hr : m ≤ r) :
    windowWeight e l m + windowWeight e m r = windowWeight e l r :=
  (windowWeight_split e hl hr).symm

end WindowWeightAndSpan

/-! ### 2. Admissible erasure patterns (AEP) of the $(a, b, \tau)$ DCSW channel -/

section AdmissibleErasurePatterns

/-- An erasure pattern `e : Fin n → Fin 2` is admissible (`isAEP a b τ e`) for the
$(a, b, \tau)$ DCSW channel if every sliding window `[s, s + τ]` (`s + τ < n`) satisfies
either `w(e_s^{s+τ}) ≤ a` or `span(e_s^{s+τ}) ≤ b`. -/
def isAEP {n : ℕ} (a b τ : ℕ) (e : Fin n → Fin 2) : Prop :=
  ∀ s : ℕ, s + τ < n → windowWeight e s (s + τ + 1) ≤ a ∨ windowSpan e s (s + τ + 1) ≤ b

/-- Definitional unfolding of `isAEP`. -/
lemma isAEP_def {n : ℕ} (a b τ : ℕ) (e : Fin n → Fin 2) :
    isAEP a b τ e =
      ∀ s : ℕ, s + τ < n → windowWeight e s (s + τ + 1) ≤ a ∨ windowSpan e s (s + τ + 1) ≤ b := by
  rfl

theorem isAEP_iff_fin {n : ℕ} (a b τ : ℕ) (e : Fin n → Fin 2) :
    isAEP a b τ e ↔
      ∀ s : Fin n, s.1 + τ < n →
        windowWeight e s.1 (s.1 + τ + 1) ≤ a ∨ windowSpan e s.1 (s.1 + τ + 1) ≤ b :=
  ⟨fun h s hs ↦ h s.1 hs, fun h s hs ↦ h ⟨s, by omega⟩ hs⟩

instance instDecidableIsAEP {n : ℕ} (a b τ : ℕ) (e : Fin n → Fin 2) :
    Decidable (isAEP a b τ e) :=
  decidable_of_iff
    (∀ s : Fin n, s.1 + τ < n →
      windowWeight e s.1 (s.1 + τ + 1) ≤ a ∨ windowSpan e s.1 (s.1 + τ + 1) ≤ b)
    (isAEP_iff_fin a b τ e).symm

/-- Finite set of all $(a, b, \tau)$-admissible erasure patterns of length `n`. -/
def aepFinset (n a b τ : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter (isAEP a b τ)

/-- Definitional unfolding of `aepFinset`. -/
lemma aepFinset_def (n a b τ : ℕ) :
    aepFinset n a b τ = Finset.univ.filter (isAEP a b τ) := by rfl

@[simp]
theorem mem_aepFinset_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ aepFinset n a b τ ↔ isAEP a b τ e := by
  simp [aepFinset_def]

/-- Set of all $(a, b, \tau)$-admissible erasure patterns of length `n`. -/
def aepSet (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  {e : Fin n → Fin 2 | isAEP a b τ e}

/-- Definitional unfolding of `aepSet`. -/
lemma aepSet_def (n a b τ : ℕ) :
    aepSet n a b τ = {e : Fin n → Fin 2 | isAEP a b τ e} := by rfl

@[simp]
theorem mem_aepSet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ aepSet n a b τ ↔ isAEP a b τ e := Iff.rfl

@[simp]
theorem coe_aepFinset (n a b τ : ℕ) :
    (aepFinset n a b τ : Set (Fin n → Fin 2)) = aepSet n a b τ := by
  ext e
  simp

/-- Bridge between `isAEP a b τ e` and `InformationTheory.IsDCSWWindowPattern` on the embedded
`ℕ`-indexed erasure set `{t : ℕ | ∃ ht : t < n, e ⟨t, ht⟩ = 1}`. -/
theorem isAEP_iff_forall_isDCSWWindowPattern {n a b τ : ℕ} (e : Fin n → Fin 2) :
    isAEP a b τ e ↔
      ∀ s : ℕ, s + τ < n →
        IsDCSWWindowPattern a b τ s {t : ℕ | ∃ ht : t < n, e ⟨t, ht⟩ = 1} := by
  let E : Set ℕ := {t : ℕ | ∃ ht : t < n, e ⟨t, ht⟩ = 1}
  refine forall₂_congr fun s _hs ↦ ?_
  have hinter : E ∩ Set.Icc s (s + τ) =
      ((windowErasureFinset e s (s + τ + 1)).image Fin.val : Set ℕ) := by
    ext t
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨ht, he⟩, hst1, hst2⟩
      exact ⟨⟨t, ht⟩, (mem_windowErasureFinset_iff e s (s + τ + 1) ⟨t, ht⟩).mpr
        ⟨hst1, Nat.lt_succ_of_le hst2, he⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [mem_windowErasureFinset_iff] at hi
      exact ⟨⟨i.2, hi.2.2⟩, hi.1, by omega⟩
  have hncard : (E ∩ Set.Icc s (s + τ)).ncard = windowWeight e s (s + τ + 1) := by
    rw [hinter, Set.ncard_coe_finset, Finset.card_image_of_injective _ Fin.val_injective,
      windowWeight_def]
  change (windowWeight e s (s + τ + 1) ≤ a ∨ windowSpan e s (s + τ + 1) ≤ b) ↔ _
  rw [or_comm, isDCSWWindowPattern_def, hncard]
  have hspan :
      windowSpan e s (s + τ + 1) ≤ b ↔
        ∃ s₀ : ℕ, E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s₀ (s₀ + b) := by
    refine ⟨fun hs ↦ ?_, fun ⟨s₀, hs₀⟩ ↦ ?_⟩
    · obtain ⟨s₀, hs₀⟩ := exists_Ico_of_windowSpan_le e hs
      refine ⟨s₀, fun t ht ↦ ?_⟩
      rw [hinter, Finset.mem_coe, Finset.mem_image] at ht
      rcases ht with ⟨i, hi, rfl⟩
      rw [mem_windowErasureFinset_iff] at hi
      exact Set.mem_Ico.mpr (hs₀ i hi.1 hi.2.1 hi.2.2)
    · refine windowSpan_le_of_subset_Ico e (s₀ := s₀) fun i hsi hit hei ↦ ?_
      have hiE : i.1 ∈ E ∩ Set.Icc s (s + τ) := by
        rw [hinter, Finset.mem_coe, Finset.mem_image]
        exact ⟨i, (mem_windowErasureFinset_iff e s (s + τ + 1) i).mpr ⟨hsi, hit, hei⟩, rfl⟩
      exact Set.mem_Ico.mp (hs₀ hiE)
  exact or_congr_left hspan

end AdmissibleErasurePatterns

/-! ### 3. Block-erasure probability (BEP) over the Gilbert–Elliott channel -/

section BlockErasureProbability

/-- Block-erasure probability $\mathrm{BEP}(\mathcal{E}) = 1 - \mathbb{P}(E_1^n \in \mathcal{E})$
for a set `ℰ` of recoverable length-`n` erasure patterns under the stationary Gilbert–Elliott
channel `ch`. -/
def blockErasureProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Set (Fin n → Fin 2)) : ℝ :=
  1 - (ch.stationaryErasureWindowMeasure hαβ n).real ℰ

/-- Definitional unfolding of `blockErasureProb`. -/
lemma blockErasureProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Set (Fin n → Fin 2)) :
    blockErasureProb ch hαβ ℰ = 1 - (ch.stationaryErasureWindowMeasure hαβ n).real ℰ := by rfl

/-- Block-erasure probability $P_{\mathrm{ESC}}(n, a, b, \tau)$ of an $(a, b, \tau)$ embedded
scalar code of block length `n` over `ch`. -/
def escBlockErasureProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : ℝ :=
  blockErasureProb ch hαβ (aepSet n a b τ)

/-- Definitional unfolding of `escBlockErasureProb`. -/
lemma escBlockErasureProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) :
    escBlockErasureProb ch hαβ n a b τ = blockErasureProb ch hαβ (aepSet n a b τ) := by rfl

theorem blockErasureProb_finset_eq (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Finset (Fin n → Fin 2)) :
    blockErasureProb ch hαβ (ℰ : Set (Fin n → Fin 2)) =
      1 - ∑ e ∈ ℰ, ch.erasurePatternProb ch.stationaryGoodProb e := by
  rw [blockErasureProb_def, GilbertElliottChannel.stationaryErasureWindowMeasure_def,
    ch.erasureWindowMeasure_real_finset]

theorem escBlockErasureProb_eq_sum (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) :
    escBlockErasureProb ch hαβ n a b τ =
      1 - ∑ e ∈ aepFinset n a b τ, ch.erasurePatternProb ch.stationaryGoodProb e := by
  rw [escBlockErasureProb_def, ← coe_aepFinset, blockErasureProb_finset_eq]

theorem blockErasureProb_compl_eq (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Set (Fin n → Fin 2)) :
    blockErasureProb ch hαβ ℰ = (ch.stationaryErasureWindowMeasure hαβ n).real ℰᶜ := by
  have huniv : (ch.stationaryErasureWindowMeasure hαβ n).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  rw [blockErasureProb_def, measureReal_compl MeasurableSet.of_discrete, huniv]

theorem blockErasureProb_anti (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} {ℰ₁ ℰ₂ : Set (Fin n → Fin 2)} (hsub : ℰ₁ ⊆ ℰ₂) :
    blockErasureProb ch hαβ ℰ₂ ≤ blockErasureProb ch hαβ ℰ₁ := by
  rw [blockErasureProb_def, blockErasureProb_def]
  exact sub_le_sub_left (measureReal_mono hsub) 1

theorem blockErasureProb_nonneg (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Set (Fin n → Fin 2)) :
    0 ≤ blockErasureProb ch hαβ ℰ := by
  rw [blockErasureProb_compl_eq]
  exact ENNReal.toReal_nonneg

theorem blockErasureProb_le_one (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n : ℕ} (ℰ : Set (Fin n → Fin 2)) :
    blockErasureProb ch hαβ ℰ ≤ 1 := by
  rw [blockErasureProb_def]
  exact sub_le_self 1 ENNReal.toReal_nonneg

end BlockErasureProbability

end Papers.arxiv_2005_06921
