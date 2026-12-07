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

public import Papers.arxiv_2005_06921.Defs
public import Papers.arxiv_2005_06921.Embedding
public import Papers.arxiv_2005_06921.WindowProbabilities
public import Papers.arxiv_2005_06921.BlockCodeBounds
public import Papers.arxiv_2005_06921.ESCUpperBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ESC Lower Bounds, Erratum Repair, and Parameter Guarantees (`arXiv:2005.06921v1`)

Formalization of Section 5 (, lines 684–759) of Myna Vajha, Vinayak
Ramkumar, Mayank Jhamtani, and P. Vijay Kumar, *On the Performance Analysis of Streaming Codes
over the Gilbert-Elliott Channel* (`arXiv:2005.06921v1`), using standard Lean axioms:

- **Tractable AEP superset $\hat{L}$ and repair $\hat{L}_{\mathrm{rep}}$**: `l0Set`, `lAISet`,
  `lBISet`, `lBISetRepaired`, `lASet`, `lBSet`, `lBSetRepaired`, `lHatSet`, `lHatSetRepaired`,
  `escLowerBoundProb`, and `escLowerBoundRepairedProb`.
- **Erratum counterexample and repaired disjointness**: `not_disjoint_lBISet_example`,
  `strict_subset_lHatSetRepaired_lHatSet_example`, mutual disjointness (`l0Set`, `lASet`,
  `lBSetRepaired`, `lAISet`, `lBISetRepaired`), `escLowerBoundRepairedProb_eq_sum`,
  `measureReal_l0Set_eq`, and `measureReal_l0Set_eq_windowMat`.
- **Improved ESC lower bound & 6-term sandwich**: `aepSet_subset_lHatSetRepaired`,
  `lHatSetRepaired_subset_lHatSet`, `aepSet_subset_lHatSet`,
  `lHatSet_subset_preimage_randOrBurstSet`, `esc_improved_lower_bound`,
  `esc_improved_lower_bound_repaired`, and `esc_bep_sandwich`.
- **Rate/BEP guarantees & witnesses**: `esc_rate_bep_guarantee_of_upperBound_le`,
  `esc_he_bep_guarantee_of_upperBound_le`, `example_esc_fig5_witness`, and
  `example_esc_oneTwoTwo_joint_witness`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 5, lines 684–759):
- `\eqref{eq:supersetburstrandom}` (lines 685–692): `l0Set`–`escLowerBoundRepairedProb`.
-  (lines 694–737): `aepSet_subset_lHatSetRepaired`–`esc_bep_sandwich`.
- Line 739 & lines 740–759 (Fig. 5 ): `measureReal_l0Set_eq`,
  `measureReal_l0Set_eq_windowMat`, `esc_rate_bep_guarantee_of_upperBound_le`,
  `esc_he_bep_guarantee_of_upperBound_le`, `example_esc_fig5_witness`,
  `example_esc_oneTwoTwo_joint_witness`.

## Formalization Notes

- **Non-disjointness of literal `L_{B,i}` (`GE_rev_v11_full.tex:690-692`)**: The source defines
  `L_{B,i}` (`lBISet`) without `e_i = 1` yet asserts `L_{B,i_1}` and `L_{B,i_2}` are disjoint for
  `i_1 ≠ i_2`. Without `e_i = 1`, `![0, 1, 1, 0, 0, 0, 0]` lies in both `lBISet 7 1 3 4 0` and
  `lBISet 7 1 3 4 1` (`not_disjoint_lBISet_example`), and `![0, 1, 1, 0, 0, 1, 0]` lies in
  `lHatSet 7 1 3 4 \ lHatSetRepaired 7 1 3 4` outside `aepSet 7 1 3 4`
  (`strict_subset_lHatSetRepaired_lHatSet_example`). Restoring `e_i = 1` gives `lBISetRepaired`
  and `lHatSetRepaired`, recovering disjointness and tightening the bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory

/-! ### Private window and matrix helpers -/

private lemma windowWeight_castLE {n τ : ℕ} (hτn : τ + 1 ≤ n) (e : Fin n → Fin 2) :
    windowWeight (fun i : Fin (τ + 1) ↦ e (Fin.castLE hτn i)) 0 (τ + 1) =
      windowWeight e 0 (τ + 1) := by
  let e' : Fin (τ + 1) → Fin 2 := fun i ↦ e (Fin.castLE hτn i)
  rw [windowWeight_def, windowWeight_def]
  refine Finset.card_bij (fun i _ ↦ Fin.castLE hτn i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hτn h) (fun j hj ↦ ?_)
  · rw [mem_windowErasureFinset_iff] at hi ⊢; exact ⟨Nat.zero_le _, hi.2.1, hi.2.2⟩
  · rw [mem_windowErasureFinset_iff] at hj
    exact ⟨⟨j.1, hj.2.1⟩, (mem_windowErasureFinset_iff e' 0 (τ + 1) _).mpr
      ⟨Nat.zero_le _, hj.2.1, hj.2.2⟩, rfl⟩

private lemma windowSpan_castLE {n τ : ℕ} (hτn : τ + 1 ≤ n) (e : Fin n → Fin 2) :
    windowSpan (fun i : Fin (τ + 1) ↦ e (Fin.castLE hτn i)) 0 (τ + 1) =
      windowSpan e 0 (τ + 1) := by
  let e' : Fin (τ + 1) → Fin 2 := fun i ↦ e (Fin.castLE hτn i)
  let S' := windowErasureFinset e' 0 (τ + 1); let S := windowErasureFinset e 0 (τ + 1)
  have hmem : ∀ i : Fin (τ + 1), i ∈ S' ↔ Fin.castLE hτn i ∈ S := fun i ↦ by
    simp [S', S, mem_windowErasureFinset_iff, e']
  change windowSpan e' 0 (τ + 1) = windowSpan e 0 (τ + 1)
  rw [windowSpan_def, windowSpan_def]; split_ifs with hne' hne hne
  · have hlo : (⟨(S.min' hne).1, ((mem_windowErasureFinset_iff e 0 (τ + 1) _).mp
        (S.min'_mem hne)).2.1⟩ : Fin (τ + 1)) ∈ S' := (hmem _).mpr <| by
      simpa [Fin.castLE] using S.min'_mem hne
    have hhi : (⟨(S.max' hne).1, ((mem_windowErasureFinset_iff e 0 (τ + 1) _).mp
        (S.max'_mem hne)).2.1⟩ : Fin (τ + 1)) ∈ S' := (hmem _).mpr <| by
      simpa [Fin.castLE] using S.max'_mem hne
    have hmin : (S'.min' hne').1 = (S.min' hne).1 := le_antisymm
      (Fin.le_def.mp (S'.min'_le _ hlo))
      (Fin.le_def.mp (S.min'_le _ ((hmem _).mp (S'.min'_mem hne'))))
    have hmax : (S'.max' hne').1 = (S.max' hne).1 := le_antisymm
      (Fin.le_def.mp (S.le_max' _ ((hmem _).mp (S'.max'_mem hne'))))
      (Fin.le_def.mp (S'.le_max' _ hhi))
    rw [hmin, hmax]
  · exact absurd (let ⟨i, hi⟩ := hne'; ⟨Fin.castLE hτn i, (hmem i).mp hi⟩) hne
  · exact absurd (let ⟨j, hj⟩ := hne;
      ⟨⟨j.1, ((mem_windowErasureFinset_iff e 0 (τ + 1) j).mp hj).2.1⟩, (hmem _).mpr <| by
        rw [show Fin.castLE hτn ⟨j.1, _⟩ = j from Fin.ext rfl]; exact hj⟩) hne'
  · rfl

private lemma windowWeight_singleton_eq_one_iff {n : ℕ} (e : Fin n → Fin 2) {i : ℕ}
    (hi : i < n) : windowWeight e i (i + 1) = 1 ↔ e ⟨i, hi⟩ = 1 := by
  rw [windowWeight_succ_right e le_rfl hi, windowWeight_zero_of_ge e le_rfl, zero_add]
  split_ifs with h <;> simp [h]

private lemma eq_of_first_erasure {n : ℕ} {e : Fin n → Fin 2} {i₁ i₂ : ℕ}
    (hw₁ : windowWeight e 0 i₁ = 0) (hi₁ : ∃ h : i₁ < n, e ⟨i₁, h⟩ = 1)
    (hw₂ : windowWeight e 0 i₂ = 0) (hi₂ : ∃ h : i₂ < n, e ⟨i₂, h⟩ = 1) : i₁ = i₂ := by
  rcases hi₁ with ⟨h1, he1⟩; rcases hi₂ with ⟨h2, he2⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd he1 ((windowWeight_eq_zero_iff e 0 i₂).mp hw₂ ⟨i₁, h1⟩ (Nat.zero_le _) hlt)
  · rfl
  · exact absurd he2 ((windowWeight_eq_zero_iff e 0 i₁).mp hw₁ ⟨i₂, h2⟩ (Nat.zero_le _) hgt)

private lemma windowSpan_gt_of_erased_pair {n s τ b i₀ : ℕ} {e : Fin n → Fin 2}
    (hi₀ : i₀ < n) (hei₀ : e ⟨i₀, hi₀⟩ = 1) (hsi : s ≤ i₀) (his : i₀ < s + τ + 1)
    {j : Fin n} (hj_mem : j ∈ windowErasureFinset e s (s + τ + 1)) (hjb : i₀ + b ≤ j.1) :
    b < windowSpan e s (s + τ + 1) := by
  let W := windowErasureFinset e s (s + τ + 1)
  have hi_W : (⟨i₀, hi₀⟩ : Fin n) ∈ W :=
    (mem_windowErasureFinset_iff e s (s + τ + 1) _).mpr ⟨hsi, his, hei₀⟩
  have hne_W : W.Nonempty := ⟨j, hj_mem⟩
  have hmin_W : (W.min' hne_W).1 ≤ i₀ := Fin.le_def.mp (W.min'_le _ hi_W)
  have hmax_W : j.1 ≤ (W.max' hne_W).1 := Fin.le_def.mp (W.le_max' _ hj_mem)
  rw [windowSpan_def, dite_eq_left_of_eq_true (eq_true hne_W)]
  change b < (W.max' hne_W).1 - (W.min' hne_W).1 + 1; omega

private lemma sum_windowErasureCountMat_Icc_zero_eq (ch : GilbertElliottChannel) (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, windowErasureCountMat ch m k) = ch.transMatrix ^ m := by
  rw [← GilbertElliottChannel.sum_stepProd_eq_transMatrix_pow]
  simp_rw [windowErasureCountMat_eq_sum_stepProd]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hw_le : patternWeight e ≤ m := by rw [patternWeight_def]; exact windowWeight_le_card e 0 m
  rw [Finset.sum_eq_single (patternWeight e)]
  · simp
  · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
  · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw_le⟩) h

private lemma ones_dotProduct_transMatrix_pow_mulVec (ch : GilbertElliottChannel) (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ![1, 1] ⬝ᵥ ((ch.transMatrix ^ m * M) *ᵥ v) = ![1, 1] ⬝ᵥ (M *ᵥ v) := by
  have hvec : (![1, 1] : Fin 2 → ℝ) ᵥ* ch.transMatrix ^ m = ![1, 1] := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, ch.ones_vecMul_transMatrix]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]

/-! ### Tractable AEP superset $\hat{L}$ (`\eqref{eq:supersetburstrandom}`) and repair -/

section SupersetLHat

/-- Zero-prefix set $L_0 = \{e_1^n \mid w(e_1^{\tau+1}) = 0\}$. -/
def l0Set (n τ : ℕ) : Set (Fin n → Fin 2) := {e | windowWeight e 0 (τ + 1) = 0}

/-- Definitional unfolding of `l0Set`. -/
lemma l0Set_def (n τ : ℕ) : l0Set n τ = {e | windowWeight e 0 (τ + 1) = 0} := by rfl

@[simp] theorem mem_l0Set_iff {n τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ l0Set n τ ↔ windowWeight e 0 (τ + 1) = 0 := Iff.rfl

/-- Block $L_{A, i_0}$ in `\eqref{eq:supersetburstrandom}` (0-indexed with $i_0 = i - 1$). -/
def lAISet (n a b τ i₀ : ℕ) : Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
    (((Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
      ((i₀ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨
        (i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n))).card : ℤ) ≤ (a : ℤ) - 1)}

/-- Definitional unfolding of `lAISet`. -/
lemma lAISet_def (n a b τ i₀ : ℕ) : lAISet n a b τ i₀ =
    {e | windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
      (((Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
        ((i₀ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨
          (i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n))).card : ℤ) ≤ (a : ℤ) - 1)} := by rfl

@[simp] theorem mem_lAISet_iff {n a b τ i₀ : ℕ} {e : Fin n → Fin 2} : e ∈ lAISet n a b τ i₀ ↔
    windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
      (((Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
        ((i₀ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨
          (i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n))).card : ℤ) ≤ (a : ℤ) - 1) := Iff.rfl

/-- Literal block $L_{B, i_0}$ in `\eqref{eq:supersetburstrandom}` (omitting $e_i = 1$). -/
def lBISet (n a b τ i₀ : ℕ) : Set (Fin n → Fin 2) :=
  {e | a < windowWeight e i₀ (i₀ + min b (τ + 1 - i₀)) ∧ windowWeight e 0 i₀ = 0 ∧
    windowWeight e (i₀ + min b (τ + 1 - i₀)) (τ + 1) = 0 ∧
    windowWeight e (i₀ + b) (min (i₀ + τ + 1) n) = 0}

/-- Definitional unfolding of `lBISet`. -/
lemma lBISet_def (n a b τ i₀ : ℕ) : lBISet n a b τ i₀ =
    {e | a < windowWeight e i₀ (i₀ + min b (τ + 1 - i₀)) ∧ windowWeight e 0 i₀ = 0 ∧
      windowWeight e (i₀ + min b (τ + 1 - i₀)) (τ + 1) = 0 ∧
      windowWeight e (i₀ + b) (min (i₀ + τ + 1) n) = 0} := by rfl

@[simp] theorem mem_lBISet_iff {n a b τ i₀ : ℕ} {e : Fin n → Fin 2} : e ∈ lBISet n a b τ i₀ ↔
    a < windowWeight e i₀ (i₀ + min b (τ + 1 - i₀)) ∧ windowWeight e 0 i₀ = 0 ∧
      windowWeight e (i₀ + min b (τ + 1 - i₀)) (τ + 1) = 0 ∧
      windowWeight e (i₀ + b) (min (i₀ + τ + 1) n) = 0 := Iff.rfl

/-- Repaired block $L_{B, i_0}^{\mathrm{rep}} = L_{B, i_0} \cap \{e \mid e_{i_0} = 1\}$. -/
def lBISetRepaired (n a b τ i₀ : ℕ) : Set (Fin n → Fin 2) :=
  lBISet n a b τ i₀ ∩ {e | ∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1}

/-- Definitional unfolding of `lBISetRepaired`. -/
lemma lBISetRepaired_def (n a b τ i₀ : ℕ) : lBISetRepaired n a b τ i₀ =
    lBISet n a b τ i₀ ∩ {e | ∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1} := by rfl

@[simp] theorem mem_lBISetRepaired_iff {n a b τ i₀ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lBISetRepaired n a b τ i₀ ↔
      e ∈ lBISet n a b τ i₀ ∧ ∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1 := Iff.rfl

/-- Union $L_A = \bigcup_{i_0 = 0}^{\tau} L_{A, i_0}$ in `\eqref{eq:supersetburstrandom}`. -/
def lASet (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  ⋃ i₀ ∈ Finset.range (τ + 1), lAISet n a b τ i₀

/-- Definitional unfolding of `lASet`. -/
lemma lASet_def (n a b τ : ℕ) : lASet n a b τ =
    ⋃ i₀ ∈ Finset.range (τ + 1), lAISet n a b τ i₀ := by rfl

@[simp] theorem mem_lASet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lASet n a b τ ↔ ∃ i₀ ∈ Finset.range (τ + 1), e ∈ lAISet n a b τ i₀ := by
  simp only [lASet_def, Set.mem_iUnion, exists_prop]

/-- Literal union $L_B = \bigcup_{i_0 = 0}^{\tau - a} L_{B, i_0}$. -/
def lBSet (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  ⋃ i₀ ∈ Finset.range (τ + 1 - a), lBISet n a b τ i₀

/-- Definitional unfolding of `lBSet`. -/
lemma lBSet_def (n a b τ : ℕ) : lBSet n a b τ =
    ⋃ i₀ ∈ Finset.range (τ + 1 - a), lBISet n a b τ i₀ := by rfl

@[simp] theorem mem_lBSet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lBSet n a b τ ↔ ∃ i₀ ∈ Finset.range (τ + 1 - a), e ∈ lBISet n a b τ i₀ := by
  simp only [lBSet_def, Set.mem_iUnion, exists_prop]

/-- Repaired union $L_B^{\mathrm{rep}} = \bigcup_{i_0 = 0}^{\tau - a} L_{B, i_0}^{\mathrm{rep}}$. -/
def lBSetRepaired (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  ⋃ i₀ ∈ Finset.range (τ + 1 - a), lBISetRepaired n a b τ i₀

/-- Definitional unfolding of `lBSetRepaired`. -/
lemma lBSetRepaired_def (n a b τ : ℕ) : lBSetRepaired n a b τ =
    ⋃ i₀ ∈ Finset.range (τ + 1 - a), lBISetRepaired n a b τ i₀ := by rfl

@[simp] theorem mem_lBSetRepaired_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lBSetRepaired n a b τ ↔
      ∃ i₀ ∈ Finset.range (τ + 1 - a), e ∈ lBISetRepaired n a b τ i₀ := by
  simp only [lBSetRepaired_def, Set.mem_iUnion, exists_prop]

/-- Literal superset $\hat{L} = L_0 \cup L_A \cup L_B$ in `\eqref{eq:supersetburstrandom}`. -/
def lHatSet (n a b τ : ℕ) : Set (Fin n → Fin 2) := l0Set n τ ∪ lASet n a b τ ∪ lBSet n a b τ

/-- Definitional unfolding of `lHatSet`. -/
lemma lHatSet_def (n a b τ : ℕ) : lHatSet n a b τ =
    l0Set n τ ∪ lASet n a b τ ∪ lBSet n a b τ := by rfl

@[simp] theorem mem_lHatSet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lHatSet n a b τ ↔ e ∈ l0Set n τ ∨ e ∈ lASet n a b τ ∨ e ∈ lBSet n a b τ := by
  simp only [lHatSet_def, Set.mem_union, or_assoc]

/-- Repaired superset $\hat{L}_{\mathrm{rep}} = L_0 \cup L_A \cup L_B^{\mathrm{rep}}$. -/
def lHatSetRepaired (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  l0Set n τ ∪ lASet n a b τ ∪ lBSetRepaired n a b τ

/-- Definitional unfolding of `lHatSetRepaired`. -/
lemma lHatSetRepaired_def (n a b τ : ℕ) : lHatSetRepaired n a b τ =
    l0Set n τ ∪ lASet n a b τ ∪ lBSetRepaired n a b τ := by rfl

@[simp] theorem mem_lHatSetRepaired_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ lHatSetRepaired n a b τ ↔
      e ∈ l0Set n τ ∨ e ∈ lASet n a b τ ∨ e ∈ lBSetRepaired n a b τ := by
  simp only [lHatSetRepaired_def, Set.mem_union, or_assoc]

/-- Literal ESC lower bound $P_{\mathrm{ESC}, \hat{L}}(n, a, b, \tau) = 1 - \mathbb{P}(\hat{L})$. -/
def escLowerBoundProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : ℝ := blockErasureProb ch hαβ (lHatSet n a b τ)

/-- Definitional unfolding of `escLowerBoundProb`. -/
lemma escLowerBoundProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : escLowerBoundProb ch hαβ n a b τ =
      blockErasureProb ch hαβ (lHatSet n a b τ) := by rfl

/-- Repaired ESC lower bound $P_{\mathrm{ESC}, \hat{L}_{\mathrm{rep}}}(n, a, b, \tau) =
1 - \mathbb{P}(\hat{L}_{\mathrm{rep}})$. -/
def escLowerBoundRepairedProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : ℝ := blockErasureProb ch hαβ (lHatSetRepaired n a b τ)

/-- Definitional unfolding of `escLowerBoundRepairedProb`. -/
lemma escLowerBoundRepairedProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : escLowerBoundRepairedProb ch hαβ n a b τ =
      blockErasureProb ch hαβ (lHatSetRepaired n a b τ) := by rfl

end SupersetLHat

/-! ### Case-1 Erratum Counterexample, Repaired Disjointness, and Probability Sum -/

section ErratumAndDisjointness

/-- **Erratum counterexample**: for `(a = 1, b = 3, τ = 4, n = 7)`, `![0, 1, 1, 0, 0, 0, 0]`
belongs to both `lBISet 7 1 3 4 0` and `lBISet 7 1 3 4 1`. -/
theorem not_disjoint_lBISet_example :
    ¬ Disjoint (lBISet 7 1 3 4 0) (lBISet 7 1 3 4 1) := by
  rw [Set.not_disjoint_iff]
  refine ⟨(![0, 1, 1, 0, 0, 0, 0] : Fin 7 → Fin 2), ?_, ?_⟩ <;>
    · simp only [mem_lBISet_iff, windowWeight_def, windowErasureFinset_def]; decide

/-- **Repaired subset inclusion**: `lHatSetRepaired n a b τ ⊆ lHatSet n a b τ`. -/
theorem lHatSetRepaired_subset_lHatSet (n a b τ : ℕ) :
    lHatSetRepaired n a b τ ⊆ lHatSet n a b τ := by
  intro e he; rw [mem_lHatSetRepaired_iff] at he; rw [mem_lHatSet_iff]
  rcases he with h0 | hA | hB
  · exact Or.inl h0
  · exact Or.inr (Or.inl hA)
  · rw [mem_lBSetRepaired_iff] at hB; rcases hB with ⟨i₀, hi₀, hB', _⟩
    exact Or.inr (Or.inr (mem_lBSet_iff.mpr ⟨i₀, hi₀, hB'⟩))

/-- **Strict tightness witness**: `![0, 1, 1, 0, 0, 1, 0]` lies in
`lHatSet 7 1 3 4 \ lHatSetRepaired 7 1 3 4` and outside `aepSet 7 1 3 4`. -/
theorem strict_subset_lHatSetRepaired_lHatSet_example :
    (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → Fin 2) ∈
        lHatSet 7 1 3 4 \ lHatSetRepaired 7 1 3 4 ∧
      (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → Fin 2) ∉ aepSet 7 1 3 4 ∧
      lHatSetRepaired 7 1 3 4 ⊂ lHatSet 7 1 3 4 := by
  let e : Fin 7 → Fin 2 := ![0, 1, 1, 0, 0, 1, 0]
  have heL : e ∈ lHatSet 7 1 3 4 := by
    refine mem_lHatSet_iff.mpr (Or.inr (Or.inr (mem_lBSet_iff.mpr ⟨0, by decide, ?_⟩)))
    simp only [mem_lBISet_iff, windowWeight_def, windowErasureFinset_def]; decide
  have heNotRep : e ∉ lHatSetRepaired 7 1 3 4 := by
    rw [mem_lHatSetRepaired_iff, mem_l0Set_iff, mem_lASet_iff, mem_lBSetRepaired_iff]
    rintro (h0 | ⟨i₀, hi₀, hA⟩ | ⟨i₀, hi₀, hB⟩)
    · revert h0; simp only [windowWeight_def, windowErasureFinset_def]; decide
    · rw [Finset.mem_range] at hi₀
      rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        · revert hA; simp only [mem_lAISet_iff, windowWeight_def, windowErasureFinset_def]; decide
    · rw [Finset.mem_range] at hi₀
      rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3) with rfl | rfl | rfl | rfl <;>
        · revert hB; simp only [mem_lBISetRepaired_iff, mem_lBISet_iff, windowWeight_def,
            windowErasureFinset_def]; decide
  have heNotAEP : e ∉ aepSet 7 1 3 4 := by
    rw [mem_aepSet_iff, isAEP_def]; intro h; have h1 := h 1 (by decide)
    revert h1; simp only [windowWeight_def, windowSpan_def, windowErasureFinset_def]; decide
  exact ⟨⟨heL, heNotRep⟩, heNotAEP, Set.ssubset_iff_subset_ne.mpr
    ⟨lHatSetRepaired_subset_lHatSet 7 1 3 4, fun heq ↦ heNotRep (heq ▸ heL)⟩⟩

/-- Distinct repaired blocks $L_{B, i_1}^{\mathrm{rep}}$ and $L_{B, i_2}^{\mathrm{rep}}$ are
disjoint for $i_1 \ne i_2$. -/
theorem disjoint_lBISetRepaired_of_ne {n a b τ i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (lBISetRepaired n a b τ i₁) (lBISetRepaired n a b τ i₂) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_lBISetRepaired_iff, mem_lBISet_iff] at h1 h2
  exact hne (eq_of_first_erasure h1.1.2.1 h1.2 h2.1.2.1 h2.2)

/-- Distinct blocks $L_{A, i_1}$ and $L_{A, i_2}$ are disjoint for $i_1 \ne i_2$. -/
theorem disjoint_lAISet_of_ne {n a b τ i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (lAISet n a b τ i₁) (lAISet n a b τ i₂) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_lAISet_iff] at h1 h2
  exact hne (eq_of_first_erasure h1.1 h1.2.1 h2.1 h2.2.1)

/-- `l0Set n τ` and `lASet n a b τ` are disjoint. -/
theorem disjoint_l0Set_lASet (n a b τ : ℕ) : Disjoint (l0Set n τ) (lASet n a b τ) := by
  rw [Set.disjoint_left]; intro e h0 hA; rw [mem_l0Set_iff] at h0; rw [mem_lASet_iff] at hA
  rcases hA with ⟨i₀, hi₀, _, ⟨hi_n, he_i⟩, _⟩; rw [Finset.mem_range] at hi₀
  exact (windowWeight_eq_zero_iff e 0 (τ + 1)).mp h0 ⟨i₀, hi_n⟩ (Nat.zero_le _) hi₀ he_i

/-- `l0Set n τ` and `lBSetRepaired n a b τ` are disjoint. -/
theorem disjoint_l0Set_lBSetRepaired (n a b τ : ℕ) :
    Disjoint (l0Set n τ) (lBSetRepaired n a b τ) := by
  rw [Set.disjoint_left]; intro e h0 hB; rw [mem_l0Set_iff] at h0
  rw [mem_lBSetRepaired_iff] at hB; rcases hB with ⟨i₀, hi₀, _, ⟨hi_n, he_i⟩⟩
  rw [Finset.mem_range] at hi₀
  exact (windowWeight_eq_zero_iff e 0 (τ + 1)).mp h0 ⟨i₀, hi_n⟩ (Nat.zero_le _)
    (Nat.lt_of_lt_of_le hi₀ (Nat.sub_le (τ + 1) a)) he_i

/-- `lASet n a b τ` and `lBSetRepaired n a b τ` are disjoint. -/
theorem disjoint_lASet_lBSetRepaired (n a b τ : ℕ) :
    Disjoint (lASet n a b τ) (lBSetRepaired n a b τ) := by
  rw [Set.disjoint_left]; intro e hA hB
  rw [mem_lASet_iff] at hA; rw [mem_lBSetRepaired_iff] at hB
  rcases hA with ⟨i₁, hi₁, hA1⟩; rcases hB with ⟨i₂, hi₂, hB2⟩; rw [Finset.mem_range] at hi₁ hi₂
  rw [mem_lAISet_iff] at hA1; rw [mem_lBISetRepaired_iff, mem_lBISet_iff] at hB2
  have hi_eq : i₁ = i₂ := eq_of_first_erasure hA1.1 hA1.2.1 hB2.1.2.1 hB2.2
  subst hi_eq; rcases hA1 with ⟨_, ⟨hi_n, he_i⟩, hcard⟩; rcases hB2 with ⟨⟨hgt_a, _⟩, _⟩
  set bₘ := min b (τ + 1 - i₁)
  have hbm_pos : 1 ≤ bₘ := by
    by_contra h0; have hb0 : bₘ = 0 := by omega
    rw [hb0, add_zero, windowWeight_zero_of_ge e le_rfl] at hgt_a; omega
  have hsplit := windowWeight_split e (by omega : i₁ ≤ i₁ + 1) (by omega : i₁ + 1 ≤ i₁ + bₘ)
  have hhead : windowWeight e i₁ (i₁ + 1) = 1 := (windowWeight_singleton_eq_one_iff e hi_n).mpr he_i
  let F : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
    ((i₁ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨ (i₁ + b ≤ j.1 ∧ j.1 < min (i₁ + τ + 1) n))
  have hsub : windowErasureFinset e (i₁ + 1) (i₁ + bₘ) ⊆ F := fun j hj ↦ by
    rw [mem_windowErasureFinset_iff] at hj; have hbm_le : bₘ ≤ τ + 1 - i₁ := min_le_right _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.2, Or.inl ⟨hj.1, by omega⟩⟩
  have hF_le : windowWeight e (i₁ + 1) (i₁ + bₘ) ≤ F.card := by
    rw [windowWeight_def]; exact Finset.card_le_card hsub
  change (F.card : ℤ) ≤ (a : ℤ) - 1 at hcard; omega

/-- Exact additive disjoint-union formula for
$P_{\mathrm{ESC}, \hat{L}_{\mathrm{rep}}}(n, a, b, \tau)$. -/
theorem escLowerBoundRepairedProb_eq_sum (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n a b τ : ℕ) :
    escLowerBoundRepairedProb ch hαβ n a b τ =
      1 - (ch.stationaryErasureWindowMeasure hαβ n).real (l0Set n τ) -
        ∑ i₀ ∈ Finset.range (τ + 1),
          (ch.stationaryErasureWindowMeasure hαβ n).real (lAISet n a b τ i₀) -
        ∑ i₀ ∈ Finset.range (τ + 1 - a),
          (ch.stationaryErasureWindowMeasure hαβ n).real (lBISetRepaired n a b τ i₀) := by
  have hdisj0A_B : Disjoint (l0Set n τ ∪ lASet n a b τ) (lBSetRepaired n a b τ) :=
    Disjoint.union_left (disjoint_l0Set_lBSetRepaired n a b τ)
      (disjoint_lASet_lBSetRepaired n a b τ)
  have hA : (ch.stationaryErasureWindowMeasure hαβ n).real (lASet n a b τ) =
      ∑ i₀ ∈ Finset.range (τ + 1),
        (ch.stationaryErasureWindowMeasure hαβ n).real (lAISet n a b τ i₀) := by
    simp only [lASet_def, Measure.real,
      measure_biUnion_finset (fun _ _ _ _ h ↦ disjoint_lAISet_of_ne h)
        (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hB : (ch.stationaryErasureWindowMeasure hαβ n).real (lBSetRepaired n a b τ) =
      ∑ i₀ ∈ Finset.range (τ + 1 - a),
        (ch.stationaryErasureWindowMeasure hαβ n).real (lBISetRepaired n a b τ i₀) := by
    simp only [lBSetRepaired_def, Measure.real,
      measure_biUnion_finset (fun _ _ _ _ h ↦ disjoint_lBISetRepaired_of_ne h)
        (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rw [escLowerBoundRepairedProb_def, blockErasureProb_def, lHatSetRepaired_def,
    measureReal_union hdisj0A_B MeasurableSet.of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_union (disjoint_l0Set_lASet n a b τ) MeasurableSet.of_discrete
      (measure_ne_top _ _) (measure_ne_top _ _), hA, hB]
  ring

/-- Zero-prefix probability $\mathbb{P}(L_0) = g(\tau + 1, 0, \pi_g) + b(\tau + 1, 0, \pi_g)$ when
`τ + 1 ≤ n`. -/
theorem measureReal_l0Set_eq (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n τ : ℕ} (hτn : τ + 1 ≤ n) :
    (ch.stationaryErasureWindowMeasure hαβ n).real (l0Set n τ) =
      goodErasureCountProb ch ch.stationaryGoodProb (τ + 1) 0 +
        badErasureCountProb ch ch.stationaryGoodProb (τ + 1) 0 := by
  let slice : (Fin n → Fin 2) → (Fin (τ + 1) → Fin 2) :=
    fun e i ↦ e ⟨0 + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 0) (by omega)⟩
  have hslice_eq : (fun e (i : Fin (τ + 1)) ↦ e (Fin.castLE hτn i)) = slice := by
    funext e i; exact congrArg e (Fin.ext (Nat.zero_add i.1).symm)
  have hl0 : l0Set n τ = slice ⁻¹' {e' : Fin (τ + 1) → Fin 2 | patternWeight e' = 0} := by
    ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_l0Set_iff]
    rw [← hslice_eq, patternWeight_def, windowWeight_castLE hτn e]
  rw [hl0, ← erasureCountProb_def ch (τ + 1) 0, erasureCountProb_eq_measureReal ch hαβ,
    ← ch.stationaryErasureWindowMeasure_map_slice hαβ (n := n) (s := 0) (m := τ + 1) (by omega),
    Measure.real, Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

/-- Window-matrix form of $\mathbb{P}(L_0)$ via `prob_forall_windowWeight_mem_eq_prod` when
`τ + 1 ≤ n`. -/
theorem measureReal_l0Set_eq_windowMat (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n τ : ℕ} (hτn : τ + 1 ≤ n) :
    (ch.stationaryErasureWindowMeasure hαβ n).real (l0Set n τ) =
      ![1, 1] ⬝ᵥ (windowErasureCountMat ch (τ + 1) 0 *ᵥ ch.stationaryVec) := by
  let p : Fin 3 → ℕ := ![0, τ + 1, n]
  let W : Fin 2 → Finset ℕ := ![{0}, Finset.Icc 0 (n - (τ + 1))]
  have hp_mono : Monotone p := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> dsimp [p] at hjk ⊢ <;> omega
  have hset : l0Set n τ =
      {e : Fin n → Fin 2 | ∀ j : Fin 2, windowWeight e (p j.castSucc) (p j.succ) ∈ W j} := by
    ext e; simp only [mem_l0Set_iff, Set.mem_ofPred_eq]; constructor
    · intro h0 j; fin_cases j
      · simpa [p, W] using h0
      · change windowWeight e (τ + 1) n ∈ Finset.Icc 0 (n - (τ + 1))
        rw [Finset.mem_Icc]; exact ⟨Nat.zero_le _, windowWeight_le_sub _ _ _⟩
    · intro h; simpa [p, W] using h 0
  have hprob := prob_forall_windowWeight_mem_eq_prod ch hαβ (n := n) p hp_mono rfl rfl W
  rw [← hset] at hprob; rw [hprob]
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ ∑ k ∈ W j, windowErasureCountMat ch (p j.succ - p j.castSucc) k
  have hfold : Fin.foldl 2 (fun acc j ↦ F j * acc) 1 =
      ch.transMatrix ^ (n - (τ + 1)) * windowErasureCountMat ch (τ + 1) 0 := by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero, mul_one]
    change (∑ k ∈ Finset.Icc 0 (n - (τ + 1)), windowErasureCountMat ch (n - (τ + 1)) k) *
      (∑ k ∈ ({0} : Finset ℕ), windowErasureCountMat ch (τ + 1 - 0) k) = _
    simp [sum_windowErasureCountMat_Icc_zero_eq]
  change ![1, 1] ⬝ᵥ (Fin.foldl 2 (fun acc j ↦ F j * acc) 1 *ᵥ ch.stationaryVec) = _
  rw [hfold, ones_dotProduct_transMatrix_pow_mulVec]

end ErratumAndDisjointness

/-! ### Improved ESC lower bound & 6-term sandwich -/

section ImprovedLowerBound

/-- Any `(a, b, τ)`-admissible pattern of length `n` with `τ + 1 ≤ n ≤ τ + b` belongs to the
repaired superset $\hat{L}_{\mathrm{rep}}(n, a, b, \tau)$. -/
theorem aepSet_subset_lHatSetRepaired {n a b τ : ℕ} (hτn : τ + 1 ≤ n) (hnτb : n ≤ τ + b) :
    aepSet n a b τ ⊆ lHatSetRepaired n a b τ := by
  have hb1 : 1 ≤ b := by omega
  intro e he; rw [mem_aepSet_iff, isAEP_def] at he; rw [mem_lHatSetRepaired_iff]
  by_cases hw0 : windowWeight e 0 (τ + 1) = 0
  · exact Or.inl (mem_l0Set_iff.mpr hw0)
  · have hpos : 0 < windowWeight e 0 (τ + 1) := Nat.pos_of_ne_zero hw0
    let S := windowErasureFinset e 0 (τ + 1)
    have hne : S.Nonempty := by rwa [← Finset.card_pos, ← windowWeight_def]
    let imin := S.min' hne
    have hmin_mem := (mem_windowErasureFinset_iff e 0 (τ + 1) _).mp (S.min'_mem hne)
    let i₀ := imin.1; have hi₀_τ : i₀ < τ + 1 := hmin_mem.2.1; have hi₀_n : i₀ < n := imin.2
    have hei₀ : e ⟨i₀, hi₀_n⟩ = 1 := by
      rw [show (⟨i₀, hi₀_n⟩ : Fin n) = imin from Fin.ext rfl]; exact hmin_mem.2.2
    have hw_left : windowWeight e 0 i₀ = 0 :=
      (windowWeight_eq_zero_iff e 0 i₀).mpr fun j _ hji hej ↦ absurd (Fin.le_def.mp
        (S.min'_le j ((mem_windowErasureFinset_iff e 0 (τ + 1) j).mpr
          ⟨Nat.zero_le _, by omega, hej⟩))) (by omega)
    let s : ℕ := min i₀ (n - τ - 1); have hs_lt : s + τ < n := by omega
    have hs_le : s ≤ i₀ := min_le_left _ _
    have his_τ : ∀ j : Fin n, j.1 < min (i₀ + τ + 1) n → j.1 < s + τ + 1 := fun j hj ↦ by
      rw [lt_min_iff] at hj
      by_cases hi_le : i₀ ≤ n - τ - 1
      · have := min_eq_left hi_le; omega
      · have := min_eq_right (le_of_not_ge hi_le); omega
    by_cases hwa : windowWeight e 0 (τ + 1) ≤ a
    · right; left; rw [mem_lASet_iff]
      refine ⟨i₀, Finset.mem_range.mpr hi₀_τ, hw_left, ⟨hi₀_n, hei₀⟩, ?_⟩
      let F : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
        ((i₀ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨ (i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n))
      change (F.card : ℤ) ≤ (a : ℤ) - 1; suffices hle : F.card + 1 ≤ a by omega
      by_contra hgt; push Not at hgt
      have hi₀_notMem : (⟨i₀, hi₀_n⟩ : Fin n) ∉ F := fun hmem ↦ by
        rcases (Finset.mem_filter.mp hmem).2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · dsimp only at h1; omega
        · dsimp only at h2; omega
      have hsub_s : insert ⟨i₀, hi₀_n⟩ F ⊆ windowErasureFinset e s (s + τ + 1) := fun j hj ↦ by
        rw [Finset.mem_insert] at hj; rcases hj with rfl | hjF
        · exact (mem_windowErasureFinset_iff e s (s + τ + 1) _).mpr
            ⟨hs_le, show i₀ < s + τ + 1 by omega, hei₀⟩
        · have hjF' := Finset.mem_filter.mp hjF
          refine (mem_windowErasureFinset_iff e s (s + τ + 1) j).mpr ⟨?_, ?_, hjF'.2.1⟩
          · rcases hjF'.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
          · rcases hjF'.2.2 with ⟨_, h1⟩ | ⟨_, h2⟩
            · omega
            · exact his_τ j h2
      have hcard_s : F.card + 1 ≤ windowWeight e s (s + τ + 1) := by
        rw [← Finset.card_insert_of_notMem hi₀_notMem, windowWeight_def]
        exact Finset.card_le_card hsub_s
      have hex_tail : ∃ j ∈ F, τ + 1 ≤ j.1 := by
        by_contra hno; push Not at hno
        have hsub0 : insert ⟨i₀, hi₀_n⟩ F ⊆ windowErasureFinset e 0 (τ + 1) := fun j hj ↦ by
          rw [Finset.mem_insert] at hj; rcases hj with rfl | hjF
          · exact (mem_windowErasureFinset_iff e 0 (τ + 1) _).mpr ⟨Nat.zero_le _, hi₀_τ, hei₀⟩
          · exact (mem_windowErasureFinset_iff e 0 (τ + 1) j).mpr
              ⟨Nat.zero_le _, hno j hjF, (Finset.mem_filter.mp hjF).2.1⟩
        have hcard0 : F.card + 1 ≤ windowWeight e 0 (τ + 1) := by
          rw [← Finset.card_insert_of_notMem hi₀_notMem, windowWeight_def]
          exact Finset.card_le_card hsub0
        omega
      rcases hex_tail with ⟨j, hjF, hj_ge⟩
      have hj_tail : i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n := by
        rcases (Finset.mem_filter.mp hjF).2.2 with ⟨_, h1⟩ | h2
        · exact absurd h1 (not_lt_of_ge hj_ge)
        · exact h2
      have hspan_s := windowSpan_gt_of_erased_pair hi₀_n hei₀ hs_le (by omega)
        (hsub_s (Finset.mem_insert_of_mem hjF)) hj_tail.1
      rcases he s hs_lt with hwt_s | hsp_s <;> omega
    · push Not at hwa
      have hspan0 : windowSpan e 0 (τ + 1) ≤ b :=
        (by simpa only [Nat.zero_add] using he 0 (by omega) :
          windowWeight e 0 (τ + 1) ≤ a ∨ windowSpan e 0 (τ + 1) ≤ b).resolve_left
          (not_le_of_gt hwa)
      set bₘ := min b (τ + 1 - i₀); have hbm_le : i₀ + bₘ ≤ τ + 1 := by omega
      have hw_mid : windowWeight e (i₀ + bₘ) (τ + 1) = 0 :=
        (windowWeight_eq_zero_iff e (i₀ + bₘ) (τ + 1)).mpr fun j hj1 hj2 hej ↦ by
          have hmax_S : j.1 ≤ (S.max' hne).1 := Fin.le_def.mp (S.le_max' j
            ((mem_windowErasureFinset_iff e 0 (τ + 1) j).mpr ⟨Nat.zero_le _, hj2, hej⟩))
          rw [windowSpan_def, dite_eq_left_of_eq_true (eq_true hne)] at hspan0
          change (S.max' hne).1 - i₀ + 1 ≤ b at hspan0; omega
      have hw_burst : a < windowWeight e i₀ (i₀ + bₘ) := by
        have hsp1 := windowWeight_split e (Nat.zero_le (i₀ + bₘ)) hbm_le
        have hsp2 := windowWeight_split e (Nat.zero_le i₀) (Nat.le_add_right i₀ bₘ); omega
      have hi₀_sub : i₀ < τ + 1 - a := by have hle := windowWeight_le_sub e i₀ (i₀ + bₘ); omega
      have hw_tail : windowWeight e (i₀ + b) (min (i₀ + τ + 1) n) = 0 :=
        (windowWeight_eq_zero_iff e (i₀ + b) (min (i₀ + τ + 1) n)).mpr fun j hj1 hj2 hej ↦ by
          have hwt_s : a < windowWeight e s (s + τ + 1) := by
            have hm := windowWeight_mono e hs_le (by omega : i₀ + bₘ ≤ s + τ + 1); omega
          have hj_W : j ∈ windowErasureFinset e s (s + τ + 1) :=
            (mem_windowErasureFinset_iff e s (s + τ + 1) j).mpr ⟨by omega, his_τ j hj2, hej⟩
          have hsp_s := windowSpan_gt_of_erased_pair hi₀_n hei₀ hs_le (by omega) hj_W hj1
          rcases he s hs_lt with h1 | h2 <;> omega
      right; right; rw [mem_lBSetRepaired_iff]
      exact ⟨i₀, Finset.mem_range.mpr hi₀_sub, ⟨hw_burst, hw_left, hw_mid, hw_tail⟩, ⟨hi₀_n, hei₀⟩⟩

/-- Every `(a, b, τ)`-admissible pattern of length `n` with `τ + 1 ≤ n ≤ τ + b` belongs to the
literal superset $\hat{L}(n, a, b, \tau)$. -/
theorem aepSet_subset_lHatSet {n a b τ : ℕ} (hτn : τ + 1 ≤ n) (hnτb : n ≤ τ + b) :
    aepSet n a b τ ⊆ lHatSet n a b τ :=
  (aepSet_subset_lHatSetRepaired hτn hnτb).trans (lHatSetRepaired_subset_lHatSet n a b τ)

/-- Restricting any pattern in $\hat{L}(n, a, b, \tau)$ (`τ + 1 ≤ n`) to its first `τ + 1`
coordinates produces a pattern in `randOrBurstSet (τ + 1) a b`. -/
theorem lHatSet_subset_preimage_randOrBurstSet {n a b τ : ℕ} (hτn : τ + 1 ≤ n) :
    lHatSet n a b τ ⊆
      (fun e (i : Fin (τ + 1)) ↦ e (Fin.castLE hτn i)) ⁻¹' randOrBurstSet (τ + 1) a b := by
  intro e he
  rw [Set.mem_preimage, mem_randOrBurstSet_iff, patternWeight_def, patternSpan_def,
    windowWeight_castLE hτn e, windowSpan_castLE hτn e]
  rw [mem_lHatSet_iff] at he; rcases he with h0 | hA | hB
  · left; rw [mem_l0Set_iff] at h0; omega
  · left; rw [mem_lASet_iff] at hA; rcases hA with ⟨i₀, hi₀, hw0, ⟨hi_n, hei₀⟩, hcard⟩
    rw [Finset.mem_range] at hi₀
    have hsplit1 := windowWeight_split e (Nat.zero_le (i₀ + 1)) (by omega : i₀ + 1 ≤ τ + 1)
    have hsplit2 := windowWeight_split e (Nat.zero_le i₀) (by omega : i₀ ≤ i₀ + 1)
    have hmid := (windowWeight_singleton_eq_one_iff e hi_n).mpr hei₀
    let F : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ e j = 1 ∧
      ((i₀ + 1 ≤ j.1 ∧ j.1 < τ + 1) ∨ (i₀ + b ≤ j.1 ∧ j.1 < min (i₀ + τ + 1) n))
    have hsub : windowErasureFinset e (i₀ + 1) (τ + 1) ⊆ F := fun j hj ↦ by
      rw [mem_windowErasureFinset_iff] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.2, Or.inl ⟨hj.1, hj.2.1⟩⟩
    have hle : windowWeight e (i₀ + 1) (τ + 1) ≤ F.card := by
      rw [windowWeight_def]; exact Finset.card_le_card hsub
    change (F.card : ℤ) ≤ (a : ℤ) - 1 at hcard; omega
  · right; rw [mem_lBSet_iff] at hB; rcases hB with ⟨i₀, hi₀, _, hw0, hw_mid, _⟩
    rw [Finset.mem_range] at hi₀
    refine windowSpan_le_of_subset_Ico e (s₀ := i₀) fun j _ hj_τ hej ↦ ⟨?_, ?_⟩
    · by_contra hlt; exact (windowWeight_eq_zero_iff e 0 i₀).mp hw0 j (Nat.zero_le _) (by omega) hej
    · by_contra hge
      have := (windowWeight_eq_zero_iff e (i₀ + min b (τ + 1 - i₀)) (τ + 1)).mp hw_mid
        j (by have := min_le_left b (τ + 1 - i₀); omega) hj_τ hej
      exact this

/-- **Improved ESC lower bound**: for `τ + 1 ≤ n ≤ τ + b`,
$P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}, \hat{L}}(n, a, b, \tau) \le
P_{\mathrm{ESC}}(n, a, b, \tau)$. -/
theorem esc_improved_lower_bound (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n a b τ : ℕ} (hτn : τ + 1 ≤ n) (hnτb : n ≤ τ + b) :
    randBurstBlockErasureProb ch hαβ (τ + 1) a b ≤ escLowerBoundProb ch hαβ n a b τ ∧
      escLowerBoundProb ch hαβ n a b τ ≤ escBlockErasureProb ch hαβ n a b τ := by
  refine ⟨?_, ?_⟩
  · rw [randBurstBlockErasureProb_def, escLowerBoundProb_def, blockErasureProb_def,
      blockErasureProb_def]
    refine sub_le_sub_left ?_ 1
    let slice : (Fin n → Fin 2) → (Fin (τ + 1) → Fin 2) :=
      fun e i ↦ e ⟨0 + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 0) (by omega)⟩
    have hslice_eq : (fun e (i : Fin (τ + 1)) ↦ e (Fin.castLE hτn i)) = slice := by
      funext e i; exact congrArg e (Fin.ext (Nat.zero_add i.1).symm)
    rw [← ch.stationaryErasureWindowMeasure_map_slice hαβ (n := n) (s := 0) (m := τ + 1)
        (by omega), Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    change _ ≤ (ch.stationaryErasureWindowMeasure hαβ n).real (slice ⁻¹' _)
    rw [← hslice_eq]; exact measureReal_mono (lHatSet_subset_preimage_randOrBurstSet hτn)
  · rw [escLowerBoundProb_def, escBlockErasureProb_def]
    exact blockErasureProb_anti ch hαβ (aepSet_subset_lHatSet hτn hnτb)

/-- **Repaired improved ESC lower bound**: for `τ + 1 ≤ n ≤ τ + b`,
$P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}, \hat{L}}(n, a, b, \tau) \le
P_{\mathrm{ESC}, \hat{L}_{\mathrm{rep}}}(n, a, b, \tau) \le P_{\mathrm{ESC}}(n, a, b, \tau)$. -/
theorem esc_improved_lower_bound_repaired (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n a b τ : ℕ} (hτn : τ + 1 ≤ n) (hnτb : n ≤ τ + b) :
    randBurstBlockErasureProb ch hαβ (τ + 1) a b ≤ escLowerBoundProb ch hαβ n a b τ ∧
      escLowerBoundProb ch hαβ n a b τ ≤ escLowerBoundRepairedProb ch hαβ n a b τ ∧
      escLowerBoundRepairedProb ch hαβ n a b τ ≤ escBlockErasureProb ch hαβ n a b τ :=
  ⟨(esc_improved_lower_bound ch hαβ hτn hnτb).1,
    by rw [escLowerBoundProb_def, escLowerBoundRepairedProb_def]
       exact blockErasureProb_anti ch hαβ (lHatSetRepaired_subset_lHatSet n a b τ),
    by rw [escLowerBoundRepairedProb_def, escBlockErasureProb_def]
       exact blockErasureProb_anti ch hαβ (aepSet_subset_lHatSetRepaired hτn hnτb)⟩

/-- **Full 6-term BEP sandwich**: for `a ≤ τ` and `τ + 1 ≤ n ≤ τ + b`,
$$P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}, \hat{L}}(n, a, b, \tau) \le
  P_{\mathrm{ESC}, \hat{L}_{\mathrm{rep}}}(n, a, b, \tau) \le P_{\mathrm{ESC}}(n, a, b, \tau) \le
  P_{\mathrm{ESC}, \hat{U}}(n, a, b, \tau) \le P_{\mathrm{rand,burst}}(n, a, b).$$ -/
theorem esc_bep_sandwich (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n a b τ : ℕ} (haτ : a ≤ τ) (hτn : τ + 1 ≤ n) (hnτb : n ≤ τ + b) :
    randBurstBlockErasureProb ch hαβ (τ + 1) a b ≤ escLowerBoundProb ch hαβ n a b τ ∧
      escLowerBoundProb ch hαβ n a b τ ≤ escLowerBoundRepairedProb ch hαβ n a b τ ∧
      escLowerBoundRepairedProb ch hαβ n a b τ ≤ escBlockErasureProb ch hαβ n a b τ ∧
      escBlockErasureProb ch hαβ n a b τ ≤ escUpperBoundProb ch hαβ n a b τ ∧
      escUpperBoundProb ch hαβ n a b τ ≤ randBurstBlockErasureProb ch hαβ n a b :=
  let ⟨h1, h2, h3⟩ := esc_improved_lower_bound_repaired ch hαβ hτn hnτb
  let ⟨h4, h5⟩ := esc_improved_upper_bound ch hαβ haτ hnτb
  ⟨h1, h2, h3, h4, h5⟩

end ImprovedLowerBound

/-! ### Parameter selection guarantees and concrete joint non-vacuity witnesses -/

section ThresholdSelectionAndWitnesses

/-- **Threshold selection guarantee for ESC and diagonal embedding**: whenever `1 ≤ a ≤ b ≤ τ`,
`n = τ + 1 + (b - a)`, `escUpperBoundProb ch hαβ n a b τ ≤ P_Th`, and `σ` is a systematic linear
scalar encoder into an `(a, b, τ)` ESC `C`, then exact ESC BEP `≤ P_Th`, `diagonalEmbed σ` is
rate-optimal, rate equals `streamingOptRate a b τ`, and DE PEP `≤ (τ + 1 - a) * P_Th`. -/
theorem esc_rate_bep_guarantee_of_upperBound_le {F : Type*} [Field F]
    (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) {a b τ n : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a))
    {P_Th : ℝ} (hle : escUpperBoundProb ch hαβ n a b τ ≤ P_Th)
    {C : TauCeti.LinearCode F (Fin n)} (hESC : IsEmbeddedScalarCode a b τ C)
    {σ : (Fin (τ + 1 - a) → F) →ₗ[F] (Fin n → F)} (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin (τ + 1 - a) → F) (i : Fin (τ + 1 - a)),
      σ m (Fin.castLE (by omega : τ + 1 - a ≤ n) i) = m i) :
    escBlockErasureProb ch hαβ n a b τ ≤ P_Th ∧
      IsRateOptimalStreamingCode a b τ (diagonalEmbed σ) ∧
      ((τ + 1 - a : ℕ) : ℚ) / (n : ℚ) = streamingOptRate a b τ ∧
      (ch.stationaryProcessLaw hαβ).real
        {ω : ℕ → Fin 2 × Fin 2 | ¬ ∀ (u₁ u₂ : ℕ → Fin (τ + 1 - a) → F),
          (∀ t ≤ (τ + 1 - a - 1) + τ, (ω t).2 ≠ 1 →
            diagonalEmbed σ u₁ t = diagonalEmbed σ u₂ t) →
          u₁ (τ + 1 - a - 1) = u₂ (τ + 1 - a - 1)} ≤
        ((τ + 1 - a : ℕ) : ℝ) * P_Th := by
  have hBEP : escBlockErasureProb ch hαβ n a b τ ≤ P_Th :=
    (esc_improved_upper_bound ch hαβ (hab.trans hbτ) (by omega)).1.trans hle
  have hSSR := (isEmbeddedScalarCode_iff_isScalarStreamingRecoverable hab hbτ hn C).mp hESC
  have hRateOpt := isRateOptimalStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable
    hab hbτ hn rfl hSSR hmem hsys
  have hPEP := (diagonalEmbed_actualPEP_le_mul_escBlockErasureProb ch hαβ
    (by omega : τ + 1 ≤ n) (by omega : τ + 1 - a ≤ n)
    hmem hsys hESC).trans (mul_le_mul_of_nonneg_left hBEP (Nat.cast_nonneg _))
  exact ⟨hBEP, hRateOpt, hRateOpt.rate_eq, hPEP⟩

/-- **Threshold selection guarantee for horizontal embedding**: under
`escUpperBoundProb ch hαβ n a b τ ≤ P_Th`, horizontal embedding of `σ` across `ℓ > 0` codewords
achieves delay-`τ` BEP `≤ P_Th` and rate `streamingOptRate a b τ`. -/
theorem esc_he_bep_guarantee_of_upperBound_le {F : Type*} [Field F]
    (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) {a b τ n ℓ : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a)) (hℓ : 0 < ℓ)
    {P_Th : ℝ} (hle : escUpperBoundProb ch hαβ n a b τ ≤ P_Th)
    {C : TauCeti.LinearCode F (Fin n)} (hESC : IsEmbeddedScalarCode a b τ C)
    {σ : (Fin (τ + 1 - a) → F) →ₗ[F] (Fin n → F)} (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin (τ + 1 - a) → F) (i : Fin (τ + 1 - a)),
      σ m (Fin.castLE (by omega : τ + 1 - a ≤ n) i) = m i) :
    blockErasureProb ch hαβ
      {e : Fin n → Fin 2 | ∀ (u : Fin (τ + 1 - a) → Fin ℓ → F) (i : Fin n),
        (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) σ u j = 0) →
        horizontalEmbedBlock (ℓ := ℓ) σ u i = 0} ≤ P_Th ∧
      ((τ + 1 - a : ℕ) : ℚ) / (n : ℚ) = streamingOptRate a b τ := by
  have hBEP : escBlockErasureProb ch hαβ n a b τ ≤ P_Th :=
    (esc_improved_upper_bound ch hαβ (hab.trans hbτ) (by omega)).1.trans hle
  have hSSR := (isEmbeddedScalarCode_iff_isScalarStreamingRecoverable hab hbτ hn C).mp hESC
  have hsys_rec := hSSR.b2.isSubsetRecoverableFromCompl_ge hab hbτ hn rfl
  let σ' : (Fin (τ + 1 - a) → F) →ₗ[F] C := LinearMap.codRestrict C σ hmem
  have hinj : Function.Injective σ' := fun m₁ m₂ hm ↦ by
    ext i; have hi := congr_fun (congr_arg Subtype.val hm) (Fin.castLE (by omega) i)
    rwa [LinearMap.codRestrict_apply, LinearMap.codRestrict_apply, hsys, hsys] at hi
  have hdim : τ + 1 - a ≤ Module.finrank F C := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hinj
  have hσ_eq := eq_systematicScalarEncoder_linearMap (by omega) hdim hsys_rec hmem hsys
  have hHE : blockErasureProb ch hαβ
      {e : Fin n → Fin 2 | ∀ (u : Fin (τ + 1 - a) → Fin ℓ → F) (i : Fin n),
        (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) σ u j = 0) →
        horizontalEmbedBlock (ℓ := ℓ) σ u i = 0} ≤ escBlockErasureProb ch hαβ n a b τ := by
    rw [hσ_eq]; exact bep_horizontalEmbedBlock_le_escBlockErasureProb ch hαβ
      (by omega : τ + 1 ≤ n) hℓ (by omega : τ + 1 - a ≤ n) hdim hsys_rec hESC
  exact ⟨hHE.trans hBEP, by rw [streamingOptRate_def, show τ + 1 - a + b = n by omega]⟩

/-- **Concrete BEP sandwich witness**: instantiation of
`esc_bep_sandwich` and optimal rate on `exampleGilbertElliottChannel` with
`(a = 3, b = 6, τ = 10, n = 14)`. -/
theorem example_esc_fig5_witness :
    let ch := exampleGilbertElliottChannel
    let hαβ := exampleGilbertElliottChannel_alpha_add_beta_pos
    (randBurstBlockErasureProb ch hαβ 11 3 6 ≤ escLowerBoundProb ch hαβ 14 3 6 10 ∧
      escLowerBoundProb ch hαβ 14 3 6 10 ≤ escLowerBoundRepairedProb ch hαβ 14 3 6 10 ∧
      escLowerBoundRepairedProb ch hαβ 14 3 6 10 ≤ escBlockErasureProb ch hαβ 14 3 6 10 ∧
      escBlockErasureProb ch hαβ 14 3 6 10 ≤ escUpperBoundProb ch hαβ 14 3 6 10 ∧
      escUpperBoundProb ch hαβ 14 3 6 10 ≤ randBurstBlockErasureProb ch hαβ 14 3 6) ∧
      ((10 + 1 - 3 : ℕ) : ℚ) / (14 : ℚ) = streamingOptRate 3 6 10 :=
  ⟨esc_bep_sandwich exampleGilbertElliottChannel
    exampleGilbertElliottChannel_alpha_add_beta_pos (by decide) (by decide) (by decide),
    by norm_num [streamingOptRate_def]⟩

/-- **Concrete joint non-vacuity witness**: instantiates both
`esc_rate_bep_guarantee_of_upperBound_le` and `esc_he_bep_guarantee_of_upperBound_le` on
`exampleGilbertElliottChannel`, `F := ZMod 2`, `(a = 1, b = 2, τ = 2, n = 4)`,
`C := (oneTwoTwoParityCheck (ZMod 2)).checkedBy`, `σ := oneTwoTwoScalarEncoder (ZMod 2)`, and
nontrivial threshold `P_Th := escUpperBoundProb ... 4 1 2 2 < 1`. -/
theorem example_esc_oneTwoTwo_joint_witness :
    let ch := exampleGilbertElliottChannel
    let hαβ := exampleGilbertElliottChannel_alpha_add_beta_pos
    let P_Th := escUpperBoundProb ch hαβ 4 1 2 2
    let σ := oneTwoTwoScalarEncoder (ZMod 2)
    P_Th < 1 ∧
      escBlockErasureProb ch hαβ 4 1 2 2 ≤ P_Th ∧
      IsRateOptimalStreamingCode 1 2 2 (diagonalEmbed σ) ∧
      ((2 + 1 - 1 : ℕ) : ℚ) / (4 : ℚ) = streamingOptRate 1 2 2 ∧
      (ch.stationaryProcessLaw hαβ).real
        {ω : ℕ → Fin 2 × Fin 2 | ¬ ∀ (u₁ u₂ : ℕ → Fin (2 + 1 - 1) → ZMod 2),
          (∀ t ≤ (2 + 1 - 1 - 1) + 2, (ω t).2 ≠ 1 →
            diagonalEmbed σ u₁ t = diagonalEmbed σ u₂ t) →
          u₁ (2 + 1 - 1 - 1) = u₂ (2 + 1 - 1 - 1)} ≤
        ((2 + 1 - 1 : ℕ) : ℝ) * P_Th ∧
      ∀ ℓ : ℕ, 0 < ℓ →
        blockErasureProb ch hαβ
          {e : Fin 4 → Fin 2 | ∀ (u : Fin (2 + 1 - 1) → Fin ℓ → ZMod 2) (i : Fin 4),
            (∀ j : Fin 4, j.1 < i.1 ∨ (j.1 ≤ i.1 + 2 ∧ e j ≠ 1) →
              horizontalEmbedBlock (ℓ := ℓ) σ u j = 0) →
            horizontalEmbedBlock (ℓ := ℓ) σ u i = 0} ≤ P_Th := by
  dsimp only
  let ch := exampleGilbertElliottChannel; let hαβ := exampleGilbertElliottChannel_alpha_add_beta_pos
  let P_Th := escUpperBoundProb ch hαβ 4 1 2 2; let σ := oneTwoTwoScalarEncoder (ZMod 2)
  have h0_mem : (0 : Fin 4 → Fin 2) ∈ uHatSet 4 1 2 2 :=
    mem_uHatSet_iff.mpr (Or.inl (mem_uASet_iff.mpr (Or.inl (by simp))))
  have hsm0 : ch.stepMatrix 0 = Matrix.of ![![27 / 40, 9 / 20], ![1 / 20, 1 / 10]] := by
    have hα : ch.alpha = 1 / 4 := rfl; have hβ : ch.beta = 1 / 2 := rfl
    have he0 : ch.eps0 = 1 / 10 := rfl; have he1 : ch.eps1 = 4 / 5 := rfl
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [GilbertElliottChannel.stepMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two,
        hα, hβ, he0, he1] <;> norm_num
  have h0_pos : 0 < ch.erasurePatternProb ch.stationaryGoodProb (0 : Fin 4 → Fin 2) := by
    have hsg : ch.stationaryGoodProb = 2 / 3 := exampleGilbertElliottChannel_stationaryGoodProb
    rw [GilbertElliottChannel.erasurePatternProb_def, GilbertElliottChannel.stepProd_def,
      Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
      Fin.foldl_zero]
    simp only [Pi.zero_apply]; rw [hsm0]
    simp only [mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsg, stateVec_def]; norm_num
  have hlt1 : P_Th < 1 := by
    have hle_u : (ch.stationaryErasureWindowMeasure hαβ 4).real {(0 : Fin 4 → Fin 2)} ≤
        (ch.stationaryErasureWindowMeasure hαβ 4).real (uHatSet 4 1 2 2) :=
      measureReal_mono (Set.singleton_subset_iff.mpr h0_mem)
    rw [prob_singleton_from_window_lemma ch hαβ (0 : Fin 4 → Fin 2)] at hle_u
    dsimp only [P_Th]; rw [escUpperBoundProb_def, blockErasureProb_def]; linarith
  have hDE := esc_rate_bep_guarantee_of_upperBound_le ch hαβ (a := 1) (b := 2) (τ := 2) (n := 4)
    (by decide) (by decide) (by decide) rfl (le_refl P_Th)
    (isEmbeddedScalarCode_oneTwoTwoParityCheck (ZMod 2))
    (oneTwoTwoScalarEncoder_mem (ZMod 2)) (oneTwoTwoScalarEncoder_apply_castLE (ZMod 2))
  refine ⟨hlt1, hDE.1, hDE.2.1, hDE.2.2.1, hDE.2.2.2, fun ℓ hℓ ↦ ?_⟩
  exact (esc_he_bep_guarantee_of_upperBound_le ch hαβ (a := 1) (b := 2) (τ := 2) (n := 4)
    (by decide) (by decide) (by decide) rfl hℓ (le_refl P_Th)
    (isEmbeddedScalarCode_oneTwoTwoParityCheck (ZMod 2))
    (oneTwoTwoScalarEncoder_mem (ZMod 2)) (oneTwoTwoScalarEncoder_apply_castLE (ZMod 2))).1

end ThresholdSelectionAndWitnesses

end Papers.arxiv_2005_06921
