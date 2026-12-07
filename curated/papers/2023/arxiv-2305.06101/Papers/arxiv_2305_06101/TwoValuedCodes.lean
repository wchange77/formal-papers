module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AmalgamatedCovering
public import Papers.arxiv_2305_06101.Combinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Covering-Code Framework for `{±1}` Linear Computation Protocols

Formalizes the binary-to-`{±1}` representation bridge, the concrete `4 × 6` amalgamated generator
matrix example, complement-free half-code identities on `Fin p → ZMod 2`, coordinate reindexing
and repetition-extension transport helpers, systematic and linearly-decodable `{±1}` protocols
from arbitrary binary covering codes, and non-systematic zero-radius protocols under standard Lean
axioms (`arXiv:2305.06101v2`, Sections II.B, III.B, and III.C).

## Main declarations

* `bitToPmOne`, `pmOneToBit`, `wordToPmOne`, `pmOneToWord`, `reconstruct_pmOne_direct`,
  `reconstruct_pmOne_complement`: `{±1}`-representation and inner-product discrepancy correction.
* `amalgFinEquiv`, `coveringRadius_amalgamatedDirectSum_fin`,
  `coveringRadius_and_card_piecewiseConstantCode_manhattan`, `exampleGenA`, `exampleGenB`,
  `exampleAmalgGen`, `amalgGeneratorMatrix_example_reindex`, `isGeneratorMatrix_example`:
  Section II.B covering theorems and explicit `4 × 6` amalgamated generator matrix.
* `isComplementClosed_iff_mem_iff_add_one`, `card_complementFreeRep_fin_eq`,
  `card_eq_two_mul_complementFreeCard_fin`, `complementFreeCard_eq_natCard_div_two_fin`,
  `isComplementClosed_linearCode_fin_iff`, `reindexCode`, `extendLastWord`,
  `reindexCode_amalgRep_eq_image_extendLastWord`: half-code identities and repetition transport.
* `coveringCodeProtocol`, `coveringCodeProtocol_isSystematic`,
  `coveringCodeProtocol_hasLinearDecoding`, `isSystematicFeasible_of_coveringRadius_le`,
  `isLinearDecFeasible_of_coveringRadius_le`, `isSystematicFeasible_of_coveringCode`,
  `isLinearDecFeasible_of_coveringCode`: systematic covering-code protocols (Theorem 2).
* `coveringRadius_univ_eq_zero`, `zeroRadiusProtocol`, `zeroRadiusProtocol_hasLinearDecoding`,
  `isLinearDecFeasible_nonSysHalfSpace`, `isFeasible_nonSysHalfSpace`,
  `witness_coveringCodeProtocol_and_zeroRadiusProtocol`: non-systematic zero-radius protocols and
  concrete protocol witnesses.

## Source correspondence

Sections II.B, III.B, and III.C of `Acess_full.tex`
(`arXiv:2305.06101v2`): Theorem 1 (lines 352–358), amalgamated matrix example (lines 360–374),
piecewise-constant Manhattan theorem (lines 378–383), `{±1}`-representation (lines 459–460,
485–494), Definition 2 & Observation 1 (lines 462–469), Theorem 2 (lines 473–497), and Section
III.C zero-radius protocols (lines 636–638).
-/

public section

namespace Papers.arxiv_2305_06101

open InformationTheory TauCeti

/-! ### 1. Binary-to-`{±1}` representation and inner-product reconstruction -/

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

/-- Maps a binary symbol `a : ZMod 2` to its `{±1}` real representation (`0 ↦ 1`, `1 ↦ -1`). -/
def bitToPmOne (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- Definitional expansion of `bitToPmOne`. -/
theorem bitToPmOne_def (a : ZMod 2) : bitToPmOne a = if a = 0 then 1 else -1 := by rfl

@[simp] theorem bitToPmOne_zero : bitToPmOne 0 = 1 := by simp [bitToPmOne]
@[simp] theorem bitToPmOne_one : bitToPmOne 1 = -1 := by
  simp [bitToPmOne, show (1 : ZMod 2) ≠ 0 from by decide]

@[simp] theorem bitToPmOne_add_one (a : ZMod 2) : bitToPmOne (a + 1) = -bitToPmOne a := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 from by decide]; simp

/-- Every binary symbol maps into `pmOneSet` under `bitToPmOne`. -/
theorem bitToPmOne_mem_pmOneSet (a : ZMod 2) : bitToPmOne a ∈ pmOneSet := by
  rcases zmod_two_cases a with rfl | rfl <;> simp

/-- `bitToPmOne` is injective on `ZMod 2`. -/
theorem bitToPmOne_injective : Function.Injective bitToPmOne := by
  intro a b h
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    [rfl; norm_num at h; norm_num at h; rfl]

/-- Inverse map sending `1 : ℝ` to `0 : ZMod 2` and every other real number to `1 : ZMod 2`. -/
noncomputable def pmOneToBit (x : ℝ) : ZMod 2 := by classical exact if x = 1 then 0 else 1

/-- Definitional expansion of `pmOneToBit`. -/
theorem pmOneToBit_def (x : ℝ) :
    pmOneToBit x = (by classical exact if x = 1 then 0 else 1) := by rfl

@[simp] theorem pmOneToBit_one : pmOneToBit 1 = 0 := by simp [pmOneToBit]
@[simp] theorem pmOneToBit_neg_one : pmOneToBit (-1) = 1 := by
  simp [pmOneToBit, show (-1 : ℝ) ≠ 1 by norm_num]
@[simp] theorem pmOneToBit_bitToPmOne (a : ZMod 2) : pmOneToBit (bitToPmOne a) = a := by
  rcases zmod_two_cases a with rfl | rfl <;> simp
@[simp] theorem bitToPmOne_pmOneToBit {x : ℝ} (hx : x ∈ pmOneSet) :
    bitToPmOne (pmOneToBit x) = x := by
  rcases mem_pmOneSet.mp hx with rfl | rfl <;> simp

/-- For `x ∈ pmOneSet`, `bitToPmOne a ≠ x` holds iff `bitToPmOne a = -x`. -/
theorem bitToPmOne_ne_iff_eq_neg {a : ZMod 2} {x : ℝ} (hx : x ∈ pmOneSet) :
    bitToPmOne a ≠ x ↔ bitToPmOne a = -x := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases mem_pmOneSet.mp hx with rfl | rfl <;>
    simp <;> norm_num

/-- Coordinatewise `{±1}`-representation of a binary word `c : ι → ZMod 2`. -/
def wordToPmOne {ι : Type*} (c : ι → ZMod 2) : ι → ℝ := fun j ↦ bitToPmOne (c j)

/-- Definitional expansion of `wordToPmOne`. -/
theorem wordToPmOne_def {ι : Type*} (c : ι → ZMod 2) :
    wordToPmOne c = fun j ↦ bitToPmOne (c j) := by rfl

@[simp] theorem wordToPmOne_apply {ι : Type*} (c : ι → ZMod 2) (j : ι) :
    wordToPmOne c j = bitToPmOne (c j) := by rfl
@[simp] theorem wordToPmOne_zero {ι : Type*} : wordToPmOne (0 : ι → ZMod 2) = 1 := by ext j; simp
@[simp] theorem wordToPmOne_one {ι : Type*} : wordToPmOne (1 : ι → ZMod 2) = -1 := by ext j; simp
@[simp] theorem wordToPmOne_add_one {ι : Type*} (c : ι → ZMod 2) :
    wordToPmOne (c + 1) = -wordToPmOne c := by ext j; simp

/-- Every binary word of length `p` maps into `coeffVectors pmOneSet p`. -/
theorem wordToPmOne_mem_coeffVectors {p : ℕ} (c : Fin p → ZMod 2) :
    wordToPmOne c ∈ coeffVectors pmOneSet p :=
  mem_coeffVectors.mpr fun j ↦ bitToPmOne_mem_pmOneSet (c j)

/-- Coordinatewise binary representation of a real vector `w : ι → ℝ`. -/
noncomputable def pmOneToWord {ι : Type*} (w : ι → ℝ) : ι → ZMod 2 := fun j ↦ pmOneToBit (w j)

/-- Definitional expansion of `pmOneToWord`. -/
theorem pmOneToWord_def {ι : Type*} (w : ι → ℝ) :
    pmOneToWord w = fun j ↦ pmOneToBit (w j) := by rfl

@[simp] theorem pmOneToWord_apply {ι : Type*} (w : ι → ℝ) (j : ι) :
    pmOneToWord w j = pmOneToBit (w j) := by rfl
@[simp] theorem pmOneToWord_wordToPmOne {ι : Type*} (c : ι → ZMod 2) :
    pmOneToWord (wordToPmOne c) = c := by ext j; simp
@[simp] theorem wordToPmOne_pmOneToWord {p : ℕ} {w : Fin p → ℝ}
    (hw : w ∈ coeffVectors pmOneSet p) : wordToPmOne (pmOneToWord w) = w := by
  ext j; exact bitToPmOne_pmOneToBit (mem_coeffVectors.mp hw j)

/-- Coordinatewise discrepancy equivalence between `{±1}` vectors and `ZMod 2` words. -/
theorem pmOneToWord_ne_iff_wordToPmOne_ne {p : ℕ} {w : Fin p → ℝ}
    (hw : w ∈ coeffVectors pmOneSet p) (c : Fin p → ZMod 2) (j : Fin p) :
    pmOneToWord w j ≠ c j ↔ wordToPmOne c j ≠ w j := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb := congrArg bitToPmOne h
    rw [pmOneToWord_apply, bitToPmOne_pmOneToBit (mem_coeffVectors.mp hw j)] at hb; exact hb.symm
  · have hb := congrArg pmOneToBit h
    rw [wordToPmOne_apply, pmOneToBit_bitToPmOne] at hb; exact hb.symm

/-- Hamming distance between `pmOneToWord w` and `c` counts the coordinates where
`wordToPmOne c` and `w` disagree. -/
theorem hammingDist_pmOneToWord_eq_card_filter {p : ℕ} {w : Fin p → ℝ}
    (hw : w ∈ coeffVectors pmOneSet p) (c : Fin p → ZMod 2) :
    hammingDist (pmOneToWord w) c =
      (Finset.univ.filter fun j : Fin p ↦ wordToPmOne c j ≠ w j).card := by
  rw [hammingDist]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact pmOneToWord_ne_iff_wordToPmOne_ne hw c j

/-- Direct `{±1}` inner-product correction identity: adding twice the discrepancy-supported sum
to `∑ j, wordToPmOne c j * x j` recovers `∑ j, w j * x j`. -/
theorem reconstruct_pmOne_direct {p : ℕ} {w : Fin p → ℝ} (hw : w ∈ coeffVectors pmOneSet p)
    (c : Fin p → ZMod 2) (x : Fin p → ℝ) :
    (∑ j : Fin p, wordToPmOne c j * x j) +
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ wordToPmOne c j ≠ w j), w j * x j) =
      ∑ j : Fin p, w j * x j := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases heq : wordToPmOne c j = w j
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd heq h, heq]; ring
  · have hneg := (bitToPmOne_ne_iff_eq_neg (mem_coeffVectors.mp hw j)).mp heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, wordToPmOne_apply, hneg]; ring

/-- Complement `{±1}` inner-product correction identity: negating `wordToPmOne (c + 1)` and
adding twice the discrepancy-supported sum recovers `∑ j, w j * x j`. -/
theorem reconstruct_pmOne_complement {p : ℕ} {w : Fin p → ℝ} (hw : w ∈ coeffVectors pmOneSet p)
    (c : Fin p → ZMod 2) (x : Fin p → ℝ) :
    -(∑ j : Fin p, wordToPmOne (c + 1) j * x j) +
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ wordToPmOne c j ≠ w j), w j * x j) =
      ∑ j : Fin p, w j * x j := by
  have hneg : -(∑ j : Fin p, wordToPmOne (c + 1) j * x j) =
      ∑ j : Fin p, wordToPmOne c j * x j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hneg]; exact reconstruct_pmOne_direct hw c x

/-! ### 2. Amalgamated coordinate equivalence and explicit `4 × 6` generator matrix -/

/-- Order-preserving coordinate equivalence identifying
`AmalgamatedCoord (Fin (p₁ + 1)) (Fin (p₂ + 1)) (Fin.last p₁) 0` with `Fin (p₁ + 1 + p₂)`. -/
def amalgFinEquiv (p₁ p₂ : ℕ) :
    AmalgamatedCoord (Fin (p₁ + 1)) (Fin (p₂ + 1)) (Fin.last p₁) 0 ≃ Fin (p₁ + 1 + p₂) where
  toFun
    | .inl x => ⟨x.1.1, by have := x.1.2; have := Fin.val_ne_of_ne x.2; omega⟩
    | .inr (.inl ()) => ⟨p₁, by omega⟩
    | .inr (.inr y) => ⟨p₁ + y.1.1, by have := y.1.2; omega⟩
  invFun j :=
    if hj1 : j.1 < p₁ then
      .inl ⟨⟨j.1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    else if _hj2 : j.1 = p₁ then .inr (.inl ())
    else .inr (.inr ⟨⟨j.1 - p₁, by omega⟩,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩)
  left_inv c := by
    rcases c with ⟨x, hx⟩ | ⟨⟨⟩ | ⟨y, hy⟩⟩
    · have hne : x.1 ≠ p₁ := Fin.val_ne_of_ne hx
      dsimp only; split_ifs with h1 <;> [rfl; omega]
    · dsimp only; split_ifs with h1 h2 <;> [omega; rfl; omega]
    · have hne : y.1 ≠ 0 := Fin.val_ne_of_ne hy
      dsimp only; split_ifs with h1 h2 <;> [omega; omega;
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Fin.ext (by dsimp; omega)))]
  right_inv j := by
    dsimp only; split_ifs with h1 h2 <;> [exact Fin.ext rfl; exact Fin.ext h2.symm;
      exact Fin.ext (by dsimp; omega)]

@[simp] theorem amalgFinEquiv_inl (p₁ p₂ : ℕ) (x : {x : Fin (p₁ + 1) // x ≠ Fin.last p₁}) :
    amalgFinEquiv p₁ p₂ (.inl x) =
      ⟨x.1.1, by have := x.1.2; have := Fin.val_ne_of_ne x.2; omega⟩ := by rfl
@[simp] theorem amalgFinEquiv_star (p₁ p₂ : ℕ) :
    amalgFinEquiv p₁ p₂ (.inr (.inl ())) = ⟨p₁, by omega⟩ := by rfl
@[simp] theorem amalgFinEquiv_inr (p₁ p₂ : ℕ) (y : {y : Fin (p₂ + 1) // y ≠ 0}) :
    amalgFinEquiv p₁ p₂ (.inr (.inr y)) = ⟨p₁ + y.1.1, by have := y.1.2; omega⟩ := by rfl

/-- The `3 × 4` binary generator matrix `G_A` in the amalgamated direct-sum example. -/
def exampleGenA : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]

/-- The `2 × 3` binary generator matrix `G_B` in the amalgamated direct-sum example. -/
def exampleGenB : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1]]

/-- The `4 × 6` binary generator matrix of `G_A.generatedBy ∔ G_B.generatedBy`. -/
def exampleAmalgGen : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1]]

/-- Reindexing `amalgGeneratorMatrix exampleGenA exampleGenB (Fin.last 3) 0` along
`amalgFinEquiv 3 2` yields the explicit `4 × 6` matrix `exampleAmalgGen`. -/
theorem amalgGeneratorMatrix_example_reindex :
    Matrix.reindex (Equiv.refl (Fin 4)) (amalgFinEquiv 3 2)
      (amalgGeneratorMatrix exampleGenA exampleGenB (Fin.last 3) 0) = exampleAmalgGen := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

/-- `amalgGeneratorMatrix exampleGenA exampleGenB (Fin.last 3) 0` generates the amalgamated
direct-sum linear code of `exampleGenA.generatedBy` and `exampleGenB.generatedBy`. -/
theorem isGeneratorMatrix_example :
    (amalgamatedDirectSumSubmodule exampleGenA.generatedBy exampleGenB.generatedBy
      (Fin.last 3) 0).IsGeneratorMatrix
      (amalgGeneratorMatrix exampleGenA exampleGenB (Fin.last 3) 0) :=
  isGeneratorMatrix_amalgGeneratorMatrix (fun r ↦ by fin_cases r <;> decide) (by decide)
    (by decide) (fun s ↦ by fin_cases s; decide)

/-- Amalgamated direct sum covering-radius bound on finite coordinate alphabets
(`arXiv:2305.06101v2`, Section II.B, Theorem 1). -/
theorem coveringRadius_amalgamatedDirectSum_fin {p₁ p₂ : ℕ}
    {A : Set (Fin (p₁ + 1) → ZMod 2)} {B : Set (Fin (p₂ + 1) → ZMod 2)}
    (hA : IsAcceptableCoord A (Fin.last p₁)) (hB : IsAcceptableCoord B 0) :
    Fintype.card (AmalgamatedCoord (Fin (p₁ + 1)) (Fin (p₂ + 1)) (Fin.last p₁) 0) =
      p₁ + p₂ + 1 ∧
    coveringRadius (amalgamatedDirectSum A B (Fin.last p₁) 0) ≤
      coveringRadius A + coveringRadius B :=
  ⟨by rw [card_amalgamatedCoord, Fintype.card_fin, Fintype.card_fin]; omega,
    coveringRadius_amalgamatedDirectSum_le hA hB⟩

/-- Piecewise-constant binary code covering radius and cardinality from a Manhattan-ball cover
of the block-weight array (`arXiv:2305.06101v2`, Section II.B). -/
theorem coveringRadius_and_card_piecewiseConstantCode_manhattan {ι κ : Type*}
    [Fintype ι] [Fintype κ] {B : κ → Finset ι}
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j)
    {W : Finset (κ → ℕ)} {r : ℕ}
    (hman : ∀ u : κ → ℕ, (∀ j : κ, u j ≤ (B j).card) →
      ∃ w ∈ W, (∀ j : κ, w j ≤ (B j).card) ∧ manhattanDist u w ≤ r) :
    coveringRadius (piecewiseConstantCode (ZMod 2) B (W : Set (κ → ℕ))) ≤ r ∧
    Nat.card (piecewiseConstantCode (ZMod 2) B (W : Set (κ → ℕ))) =
      ∑ w ∈ W, ∏ j : κ, (B j).card.choose (w j) :=
  ⟨coveringRadius_piecewiseConstantCode_le_of_manhattan hdisj hcov
      (W := (W : Set (κ → ℕ))) hman,
    card_piecewiseConstantCode_zmod_two hdisj hcov W⟩

/-! ### 3. Complement-free half-codes and reindexed repetition transport -/

/-- A binary code `C` is complement-closed iff `c ∈ C ↔ c + 1 ∈ C` for every word `c`. -/
theorem isComplementClosed_iff_mem_iff_add_one {ι : Type*} (C : Set (ι → ZMod 2)) :
    IsComplementClosed C ↔ ∀ c, c ∈ C ↔ c + 1 ∈ C := by
  rw [isComplementClosed_iff]
  refine ⟨fun h c ↦ ⟨h c, fun hc1 ↦ ?_⟩, fun h c hc ↦ (h c).mp hc⟩
  have h1 : (c + 1) + 1 = c := by
    ext j; dsimp; rcases zmod_two_cases (c j) with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
  exact h1 ▸ h (c + 1) hc1

/-- On `Fin p → ZMod 2` (`p ≠ 0`), every complement-free representative set `H` for `C` has
cardinality `complementFreeCard C`. -/
theorem card_complementFreeRep_fin_eq {p : ℕ} [NeZero p] {C H : Set (Fin p → ZMod 2)}
    (hH : IsComplementFreeRep C H) : Nat.card H = complementFreeCard C :=
  natCard_eq_complementFreeCard_of_isComplementFreeRep hH

/-- On `Fin p → ZMod 2` (`p ≠ 0`), every complement-closed code `C` satisfies
`Nat.card C = 2 * complementFreeCard C`. -/
theorem card_eq_two_mul_complementFreeCard_fin {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : IsComplementClosed C) : Nat.card C = 2 * complementFreeCard C :=
  card_eq_two_mul_complementFreeCard hC

/-- On `Fin p → ZMod 2` (`p ≠ 0`), every complement-closed code `C` satisfies
`complementFreeCard C = Nat.card C / 2`. -/
theorem complementFreeCard_eq_natCard_div_two_fin {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : IsComplementClosed C) : complementFreeCard C = Nat.card C / 2 := by
  rw [card_eq_two_mul_complementFreeCard_fin hC, Nat.mul_div_right _ (by decide)]

/-- A binary linear code `C : LinearCode (ZMod 2) (Fin p)` is complement-closed iff `1 ∈ C`. -/
theorem isComplementClosed_linearCode_fin_iff {p : ℕ} (C : LinearCode (ZMod 2) (Fin p)) :
    IsComplementClosed (C : Set (Fin p → ZMod 2)) ↔ (1 : Fin p → ZMod 2) ∈ C :=
  isComplementClosed_iff_const_one_mem C

/-- Reindex a code `C : Set (ι₁ → α)` along a coordinate equivalence `e : ι₁ ≃ ι₂`. -/
def reindexCode {ι₁ ι₂ α : Type*} (e : ι₁ ≃ ι₂) (C : Set (ι₁ → α)) : Set (ι₂ → α) :=
  Equiv.piCongrLeft' (fun _ ↦ α) e '' C

/-- Definitional expansion of `reindexCode`. -/
theorem reindexCode_def {ι₁ ι₂ α : Type*} (e : ι₁ ≃ ι₂) (C : Set (ι₁ → α)) :
    reindexCode e C = Equiv.piCongrLeft' (fun _ ↦ α) e '' C := by rfl

@[simp] theorem reindexCode_nonempty_iff {ι₁ ι₂ α : Type*} (e : ι₁ ≃ ι₂) {C : Set (ι₁ → α)} :
    (reindexCode e C).Nonempty ↔ C.Nonempty := Set.image_nonempty
/-- Coordinate reindexing preserves `Nat.card`. -/
theorem card_reindexCode {ι₁ ι₂ α : Type*} (e : ι₁ ≃ ι₂) (C : Set (ι₁ → α)) :
    Nat.card (reindexCode e C) = Nat.card C :=
  Nat.card_image_of_injective (Equiv.piCongrLeft' (fun _ ↦ α) e).injective C
@[simp] theorem coveringRadius_reindexCode {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α]
    [DecidableEq α] (e : ι₁ ≃ ι₂) (C : Set (ι₁ → α)) :
    coveringRadius (reindexCode e C) = coveringRadius C :=
  coveringRadius_image_piCongrLeft' e C

private lemma piCongrLeft_add_one {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (c : ι₁ → ZMod 2) :
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e (c + 1) =
      Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e c + 1 := by ext j; simp [Equiv.piCongrLeft']

/-- Coordinate reindexing preserves `IsComplementClosed`. -/
theorem isComplementClosed_reindexCode_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {C : Set (ι₁ → ZMod 2)} : IsComplementClosed (reindexCode e C) ↔ IsComplementClosed C := by
  let f := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e
  refine ⟨fun h c hc ↦ ?_, ?_⟩
  · obtain ⟨d, hd, hfd⟩ := h (f c) ⟨c, hc, rfl⟩
    rw [← piCongrLeft_add_one e c] at hfd; exact f.injective hfd ▸ hd
  · rintro h _ ⟨c, hc, rfl⟩; exact ⟨c + 1, h c hc, piCongrLeft_add_one e c⟩

/-- Coordinate reindexing preserves `complementFreeCard`. -/
@[simp] theorem complementFreeCard_reindexCode {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (e : ι₁ ≃ ι₂) (C : Set (ι₁ → ZMod 2)) :
    complementFreeCard (reindexCode e C) = complementFreeCard C := by
  let f := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e
  let H := complementFreeRep C (Classical.arbitrary ι₁)
  have hH : IsComplementFreeRep C H := isComplementFreeRep_complementFreeRep C _
  have hfH : IsComplementFreeRep (reindexCode e C) (f '' H) := by
    refine ⟨Set.image_mono hH.1, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (hH.2.1 c hc).imp (fun hm ↦ ⟨c, hm, rfl⟩)
        fun hm ↦ ⟨c + 1, hm, piCongrLeft_add_one e c⟩
    · rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, hfd⟩
      rw [← piCongrLeft_add_one e c] at hfd; exact hH.2.2 c hc (f.injective hfd ▸ hd)
  rw [← natCard_eq_complementFreeCard_of_isComplementFreeRep hfH,
    Nat.card_image_of_injective f.injective, complementFreeCard_def]

/-- Extends a binary word `u : Fin (p₁ + 1) → ZMod 2` to length `p₁ + 1 + 2 * i` by repeating its
last coordinate `u (Fin.last p₁)` across the trailing `2 * i` positions. -/
def extendLastWord {p₁ : ℕ} (i : ℕ) (u : Fin (p₁ + 1) → ZMod 2) :
    Fin (p₁ + 1 + 2 * i) → ZMod 2 :=
  fun j ↦ if hj : j.1 < p₁ + 1 then u ⟨j.1, hj⟩ else u (Fin.last p₁)

/-- Definitional expansion of `extendLastWord`. -/
theorem extendLastWord_def {p₁ : ℕ} (i : ℕ) (u : Fin (p₁ + 1) → ZMod 2) :
    extendLastWord i u =
      fun j ↦ if hj : j.1 < p₁ + 1 then u ⟨j.1, hj⟩ else u (Fin.last p₁) := by rfl

/-- Reindexing the amalgamated direct sum of `A` and `repetitionCode (ZMod 2) (Fin (2 * i + 1))`
along `amalgFinEquiv p₁ (2 * i)` coincides with `extendLastWord i '' A`. -/
theorem reindexCode_amalgRep_eq_image_extendLastWord {p₁ : ℕ} (A : Set (Fin (p₁ + 1) → ZMod 2))
    (i : ℕ) :
    reindexCode (amalgFinEquiv p₁ (2 * i))
      (amalgamatedDirectSum A
        (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2))
        (Fin.last p₁) 0) = extendLastWord i '' A := by
  let e := amalgFinEquiv p₁ (2 * i)
  have hmap : ∀ u : Fin (p₁ + 1) → ZMod 2, Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e
      (amalgGlue (Fin.last p₁) (0 : Fin (2 * i + 1)) u
        (Function.const _ (u (Fin.last p₁)))) = extendLastWord i u := fun u ↦ by
    ext j
    change amalgGlue (Fin.last p₁) (0 : Fin (2 * i + 1)) u
      (Function.const _ (u (Fin.last p₁))) (e.symm j) = extendLastWord i u j
    dsimp [e, amalgFinEquiv, extendLastWord]
    split_ifs with h1 h2 h3 h4 <;>
      [rfl; omega; exact congrArg u (Fin.ext h3.symm); omega; omega; rfl]
  ext w; refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun ⟨u, hu, hw⟩ ↦ ?_⟩
  · refine ⟨amalgProjLeft (Fin.last p₁) (0 : Fin (2 * i + 1)) z, hz.1, ?_⟩
    have hz_val : amalgGlue (Fin.last p₁) (0 : Fin (2 * i + 1))
        (amalgProjLeft (Fin.last p₁) (0 : Fin (2 * i + 1)) z)
        (Function.const _
          (amalgProjLeft (Fin.last p₁) (0 : Fin (2 * i + 1)) z (Fin.last p₁))) = z :=
      congrArg Subtype.val
        ((amalgamatedRepProjLeftEquiv A (Fin.last p₁) (0 : Fin (2 * i + 1))).left_inv ⟨z, hz⟩)
    rw [← hw, ← hmap]; exact congrArg (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e) hz_val
  · exact ⟨amalgGlue (Fin.last p₁) (0 : Fin (2 * i + 1)) u (Function.const _ (u (Fin.last p₁))),
      ((amalgamatedRepProjLeftEquiv A (Fin.last p₁) (0 : Fin (2 * i + 1))).symm ⟨u, hu⟩).2,
      hw ▸ hmap u⟩

/-! ### 4. Systematic `{±1}` protocols from binary covering codes -/

section CoveringProtocol

private noncomputable def halfCodeEquiv {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) :
    complementFreeRep C (0 : Fin p) ≃ Fin (complementFreeCard C) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  rw [← Nat.card_eq_fintype_card]
  exact natCard_eq_complementFreeCard_of_isComplementFreeRep
    (isComplementFreeRep_complementFreeRep C (0 : Fin p))

private noncomputable def coveringSrvEquiv {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) :
    (complementFreeRep C (0 : Fin p)) ⊕ Fin p ≃ Fin (p + complementFreeCard C) :=
  ((halfCodeEquiv C).sumCongr (Equiv.refl (Fin p))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm _ _)))

private noncomputable def coveringEncodeFun {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2))
    (x : Fin p → ℝ) (idx : Fin (p + complementFreeCard C)) : ℝ :=
  match (coveringSrvEquiv C).symm idx with
  | .inl h => ∑ j : Fin p, wordToPmOne h.1 j * x j
  | .inr j => x j

private noncomputable def coveringClosestWord {p : ℕ} {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) : Fin p → ZMod 2 :=
  Classical.choose ((coveringRadius_le_iff hC).mp le_rfl (pmOneToWord w.1))

private lemma coveringClosestWord_mem {p : ℕ} {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty)
    (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) : coveringClosestWord hC w ∈ C :=
  (Classical.choose_spec ((coveringRadius_le_iff hC).mp le_rfl (pmOneToWord w.1))).1

private lemma coveringClosestWord_dist_le {p : ℕ} {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty)
    (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) :
    hammingDist (pmOneToWord w.1) (coveringClosestWord hC w) ≤ coveringRadius C := by
  have hb := (Classical.choose_spec ((coveringRadius_le_iff hC).mp le_rfl (pmOneToWord w.1))).2
  rw [mem_hammingBall, hammingDist_comm] at hb; exact hb

private noncomputable def coveringRepChoice {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) :
    (complementFreeRep C (0 : Fin p)) × ℝ := by
  classical
  let c := coveringClosestWord hC w
  have hc : c ∈ C := coveringClosestWord_mem hC w
  have hH := isComplementFreeRep_complementFreeRep C (0 : Fin p)
  exact if hm : c ∈ complementFreeRep C (0 : Fin p) then (⟨c, hm⟩, 1)
    else (⟨c + 1, (hH.2.1 c hc).resolve_left hm⟩, -1)

private lemma coveringRepChoice_sum_eq {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) (x : Fin p → ℝ) :
    (coveringRepChoice hC w).2 *
        (∑ j : Fin p, wordToPmOne (coveringRepChoice hC w).1.1 j * x j) =
      ∑ j : Fin p, wordToPmOne (coveringClosestWord hC w) j * x j := by
  classical
  dsimp [coveringRepChoice]; split_ifs with hm
  · simp
  · simp only [wordToPmOne_add_one, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

private noncomputable def coveringDiffFinset {p : ℕ} {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty)
    (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) : Finset (Fin p) :=
  Finset.univ.filter fun j : Fin p ↦ wordToPmOne (coveringClosestWord hC w) j ≠ w.1 j

private noncomputable def coveringDecodeWeight {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p})
    (idx : Fin (p + complementFreeCard C)) : ℝ := by
  classical
  exact match (coveringSrvEquiv C).symm idx with
  | .inl h => if h = (coveringRepChoice hC w).1 then (coveringRepChoice hC w).2 else 0
  | .inr j => if j ∈ coveringDiffFinset hC w then 2 * w.1 j else 0

/-- Single-block systematic `{±1}` protocol constructed from a nonempty binary code `C` on
`Fin p`, storing `M = [B | I]` on `p + complementFreeCard C` servers and accessing at most
`coveringRadius C + 1` servers per query. -/
noncomputable def coveringCodeProtocol {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) :
    AccessProtocol pmOneSet p (p + complementFreeCard C) (coveringRadius C + 1) where
  encode :=
    { toFun := coveringEncodeFun C
      map_add' := fun x y ↦ by
        ext idx; dsimp [coveringEncodeFun]
        cases (coveringSrvEquiv C).symm idx with
        | inl h => simp [mul_add, Finset.sum_add_distrib]
        | inr j => rfl
      map_smul' := fun r x ↦ by
        ext idx; dsimp [coveringEncodeFun]
        cases (coveringSrvEquiv C).symm idx with
        | inl h => simp [Finset.mul_sum, mul_left_comm]
        | inr j => rfl }
  query w := by
    classical
    exact insert (coveringSrvEquiv C (.inl (coveringRepChoice hC w).1))
      ((coveringDiffFinset hC w).map
        ⟨fun j ↦ coveringSrvEquiv C (.inr j),
          fun _ _ h ↦ Sum.inr.inj ((coveringSrvEquiv C).injective h)⟩)
  card_query_le w := by
    classical
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map, Nat.add_le_add_iff_right]
    dsimp [coveringDiffFinset]
    rw [← hammingDist_pmOneToWord_eq_card_filter w.2 (coveringClosestWord hC w)]
    exact coveringClosestWord_dist_le hC w
  decode w v := ∑ i, coveringDecodeWeight hC w i.1 * v i
  correct w x := by
    classical
    let e := coveringSrvEquiv C
    let h₀ := (coveringRepChoice hC w).1
    let D := coveringDiffFinset hC w
    let sysEmb : Fin p ↪ Fin (p + complementFreeCard C) :=
      ⟨fun j ↦ e (.inr j), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩
    have hnotMem : e (.inl h₀) ∉ D.map sysEmb := by
      rw [Finset.mem_map]; rintro ⟨j, _, hj⟩; cases e.injective hj
    change (∑ i : (insert (e (.inl h₀)) (D.map sysEmb) : Finset _),
        coveringDecodeWeight hC w i.1 * coveringEncodeFun C x i.1) = ∑ j : Fin p, w.1 j * x j
    rw [Finset.sum_coe_sort (insert (e (.inl h₀)) (D.map sysEmb))
        (fun idx ↦ coveringDecodeWeight hC w idx * coveringEncodeFun C x idx),
      Finset.sum_insert hnotMem, Finset.sum_map]
    have hhead : coveringDecodeWeight hC w (e (.inl h₀)) * coveringEncodeFun C x (e (.inl h₀)) =
        ∑ j : Fin p, wordToPmOne (coveringClosestWord hC w) j * x j := by
      dsimp [coveringDecodeWeight, coveringEncodeFun, e, h₀]
      rw [Equiv.symm_apply_apply]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact coveringRepChoice_sum_eq hC w x
    have htail : (∑ j ∈ D, coveringDecodeWeight hC w (sysEmb j) *
        coveringEncodeFun C x (sysEmb j)) = 2 * ∑ j ∈ D, w.1 j * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      change coveringDecodeWeight hC w (e (.inr j)) * coveringEncodeFun C x (e (.inr j)) =
        2 * (w.1 j * x j)
      dsimp [coveringDecodeWeight, coveringEncodeFun, e]; rw [Equiv.symm_apply_apply]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, mul_assoc]
    rw [hhead, htail]; exact reconstruct_pmOne_direct w.2 (coveringClosestWord hC w) x

/-- `coveringCodeProtocol hC` is systematic. -/
theorem coveringCodeProtocol_isSystematic {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) : (coveringCodeProtocol hC).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff]
  let e := coveringSrvEquiv C
  refine ⟨⟨fun j ↦ e (.inr j), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩, fun x j ↦ ?_⟩
  change coveringEncodeFun C x (e (.inr j)) = x j
  dsimp [coveringEncodeFun, e]; rw [Equiv.symm_apply_apply]

/-- `coveringCodeProtocol hC` has linear decoding. -/
theorem coveringCodeProtocol_hasLinearDecoding {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) : (coveringCodeProtocol hC).HasLinearDecoding := by
  classical
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  refine ⟨coveringDecodeWeight hC w, fun idx hidx ↦ ?_, fun x ↦ ?_⟩
  · dsimp [coveringDecodeWeight]
    cases hs : (coveringSrvEquiv C).symm idx with
    | inl h =>
      dsimp only; split_ifs with hh
      · exfalso; apply hidx; dsimp [coveringCodeProtocol]
        rw [← hh, ← hs, (coveringSrvEquiv C).apply_symm_apply]; exact Finset.mem_insert_self _ _
      · rfl
    | inr j =>
      dsimp only; split_ifs with hj
      · exfalso; apply hidx; dsimp [coveringCodeProtocol]
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, ?_⟩)
        change coveringSrvEquiv C (.inr j) = idx
        rw [← hs, (coveringSrvEquiv C).apply_symm_apply]
      · rfl
  · exact Finset.sum_coe_sort ((coveringCodeProtocol hC).query w)
      (fun idx ↦ coveringDecodeWeight hC w idx * (coveringCodeProtocol hC).encode x idx)

/-- Any nonempty binary code `C ⊆ Fin p → ZMod 2` (`p ≠ 0`) with `coveringRadius C ≤ r` yields
systematic `{±1}`-feasibility of `((p + complementFreeCard C) / p, (r + 1) / p)`. -/
theorem isSystematicFeasible_of_coveringRadius_le {p r : ℕ} [NeZero p]
    {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty) (hr : coveringRadius C ≤ r) :
    IsSystematicFeasible pmOneSet (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((r + 1 : ℕ) : ℝ) / (p : ℝ)) := by
  have hsys : ((coveringCodeProtocol hC).monoBound (Nat.add_le_add_right hr 1)).IsSystematic :=
    (LinearCompProtocol.isSystematic_monoBound_iff _ _).mpr (coveringCodeProtocol_isSystematic hC)
  exact isSystematicFeasible_of_finite_protocol (NeZero.pos p) hsys

/-- Any nonempty binary code `C ⊆ Fin p → ZMod 2` (`p ≠ 0`) with `coveringRadius C ≤ r` yields
linear-decoding `{±1}`-feasibility of `((p + complementFreeCard C) / p, (r + 1) / p)`. -/
theorem isLinearDecFeasible_of_coveringRadius_le {p r : ℕ} [NeZero p]
    {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty) (hr : coveringRadius C ≤ r) :
    IsLinearDecFeasible pmOneSet (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((r + 1 : ℕ) : ℝ) / (p : ℝ)) :=
  isLinearDecFeasible_of_finite_protocol (NeZero.pos p)
    ((coveringCodeProtocol_hasLinearDecoding hC).monoBound (hl := Nat.add_le_add_right hr 1))

/-- Any nonempty binary code `C ⊆ Fin p → ZMod 2` (`p ≠ 0`) makes
`((p + complementFreeCard C) / p, (coveringRadius C + 1) / p)` systematically `{±1}`-feasible. -/
theorem isSystematicFeasible_of_coveringCode {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) :
    IsSystematicFeasible pmOneSet (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((coveringRadius C + 1 : ℕ) : ℝ) / (p : ℝ)) :=
  isSystematicFeasible_of_coveringRadius_le hC le_rfl

/-- Any nonempty binary code `C ⊆ Fin p → ZMod 2` (`p ≠ 0`) makes
`((p + complementFreeCard C) / p, (coveringRadius C + 1) / p)` linear-decoding `{±1}`-feasible. -/
theorem isLinearDecFeasible_of_coveringCode {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) :
    IsLinearDecFeasible pmOneSet (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((coveringRadius C + 1 : ℕ) : ℝ) / (p : ℝ)) :=
  isLinearDecFeasible_of_coveringRadius_le hC le_rfl

end CoveringProtocol

/-! ### 5. Non-systematic zero-radius protocols and half-space solutions -/

section ZeroRadiusProtocol

private lemma pmOneToWord_mem_of_coveringRadius_eq_zero {p : ℕ} {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (hr0 : coveringRadius C = 0)
    (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) : pmOneToWord w.1 ∈ C := by
  obtain ⟨c, hc, hb⟩ := (coveringRadius_le_iff hC).mp hr0.le (pmOneToWord w.1)
  rw [hammingBall_zero, Finset.mem_singleton] at hb; exact hb ▸ hc

private noncomputable def zeroRadiusRepChoice {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (hr0 : coveringRadius C = 0)
    (w : {w : Fin p → ℝ // w ∈ coeffVectors pmOneSet p}) :
    (complementFreeRep C (0 : Fin p)) × ℝ := by
  classical
  have hc : pmOneToWord w.1 ∈ C := pmOneToWord_mem_of_coveringRadius_eq_zero hC hr0 w
  have hH := isComplementFreeRep_complementFreeRep C (0 : Fin p)
  exact if hm : pmOneToWord w.1 ∈ complementFreeRep C (0 : Fin p) then (⟨pmOneToWord w.1, hm⟩, 1)
    else (⟨pmOneToWord w.1 + 1, (hH.2.1 _ hc).resolve_left hm⟩, -1)

/-- Non-systematic single-block `{±1}` protocol for a zero-covering-radius code `C` on `Fin p`,
storing only the `complementFreeCard C` half-code combinations and accessing `1` server per
query. -/
noncomputable def zeroRadiusProtocol {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (hr0 : coveringRadius C = 0) :
    AccessProtocol pmOneSet p (complementFreeCard C) 1 where
  encode :=
    { toFun := fun x idx ↦ ∑ j : Fin p, wordToPmOne ((halfCodeEquiv C).symm idx).1 j * x j
      map_add' := fun x y ↦ by ext idx; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext idx; simp [Finset.mul_sum, mul_left_comm] }
  query w := {halfCodeEquiv C (zeroRadiusRepChoice hC hr0 w).1}
  card_query_le _ := by simp
  decode w v :=
    (zeroRadiusRepChoice hC hr0 w).2 *
      v ⟨halfCodeEquiv C (zeroRadiusRepChoice hC hr0 w).1, Finset.mem_singleton_self _⟩
  correct w x := by
    classical
    change (zeroRadiusRepChoice hC hr0 w).2 *
        (∑ j : Fin p, wordToPmOne
          ((halfCodeEquiv C).symm (halfCodeEquiv C (zeroRadiusRepChoice hC hr0 w).1)).1 j * x j) =
      ∑ j : Fin p, w.1 j * x j
    rw [Equiv.symm_apply_apply]; dsimp [zeroRadiusRepChoice]; split_ifs with hm
    · simp only [one_mul, wordToPmOne_apply, pmOneToWord_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [bitToPmOne_pmOneToBit (mem_coeffVectors.mp w.2 j)]
    · simp only [wordToPmOne_apply, Pi.add_apply, Pi.one_apply, bitToPmOne_add_one,
        pmOneToWord_apply, neg_mul, Finset.sum_neg_distrib]
      have hsum : (∑ j : Fin p, bitToPmOne (pmOneToBit (w.1 j)) * x j) =
          ∑ j : Fin p, w.1 j * x j := Finset.sum_congr rfl fun j _ ↦ by
        rw [bitToPmOne_pmOneToBit (mem_coeffVectors.mp w.2 j)]
      rw [hsum]; ring

/-- `zeroRadiusProtocol hC hr0` has linear decoding. -/
theorem zeroRadiusProtocol_hasLinearDecoding {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (hr0 : coveringRadius C = 0) :
    (zeroRadiusProtocol hC hr0).HasLinearDecoding := by
  classical
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  let idx₀ := halfCodeEquiv C (zeroRadiusRepChoice hC hr0 w).1
  refine ⟨fun idx ↦ if idx = idx₀ then (zeroRadiusRepChoice hC hr0 w).2 else 0,
    fun idx hidx ↦ ?_, fun x ↦ ?_⟩
  · have hne : idx ≠ idx₀ := by simpa [zeroRadiusProtocol, idx₀] using hidx
    simp [hne]
  · change (zeroRadiusRepChoice hC hr0 w).2 * (zeroRadiusProtocol hC hr0).encode x idx₀ =
      ∑ idx ∈ ({idx₀} : Finset _),
        (if idx = idx₀ then (zeroRadiusRepChoice hC hr0 w).2 else 0) *
          (zeroRadiusProtocol hC hr0).encode x idx
    simp

/-- The full space `Set.univ : Set (ι → α)` has covering radius `0`. -/
theorem coveringRadius_univ_eq_zero {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] :
    coveringRadius (Set.univ : Set (ι → α)) = 0 := by
  rw [← generalizedCoveringRadius_one, generalizedCoveringRadius_univ]

/-- Non-systematic half-space linear-decoding feasibility: for every `1 ≤ i`, the pair
`(2 ^ (i - 1) / i, 1 / i)` is linear-decoding `{±1}`-feasible. -/
theorem isLinearDecFeasible_nonSysHalfSpace {i : ℕ} (hi : 1 ≤ i) :
    IsLinearDecFeasible pmOneSet (((2 : ℝ) ^ (i - 1)) / (i : ℝ)) (1 / (i : ℝ)) := by
  have : NeZero i := ⟨by omega⟩
  have hP := isLinearDecFeasible_of_finite_protocol (by omega : 0 < i)
    (zeroRadiusProtocol_hasLinearDecoding
      (Set.univ_nonempty (α := Fin i → ZMod 2)) coveringRadius_univ_eq_zero)
  simpa [complementFreeCard_univ, Fintype.card_fin] using hP

/-- Non-systematic half-space feasibility: for every `1 ≤ i`, the pair
`(2 ^ (i - 1) / i, 1 / i)` is `{±1}`-feasible. -/
theorem isFeasible_nonSysHalfSpace {i : ℕ} (hi : 1 ≤ i) :
    IsFeasible pmOneSet (((2 : ℝ) ^ (i - 1)) / (i : ℝ)) (1 / (i : ℝ)) :=
  (isLinearDecFeasible_nonSysHalfSpace hi).isFeasible

end ZeroRadiusProtocol

/-! ### 6. Concrete non-vacuity witnesses -/

/-- Concrete non-vacuity witness instantiating `coveringCodeProtocol` on `Set.univ` (length `3`)
and `repetitionCode (ZMod 2) (Fin 3)`, and `zeroRadiusProtocol` on `Set.univ` (length `2`),
verifying systematicity, linear decoding, query cardinality bounds, and exact inner-product
evaluation on concrete query and data vectors. -/
theorem witness_coveringCodeProtocol_and_zeroRadiusProtocol :
    let hU3 : (Set.univ : Set (Fin 3 → ZMod 2)).Nonempty := Set.univ_nonempty
    let hRep : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
      ⟨0, Submodule.zero_mem _⟩
    let hU2 : (Set.univ : Set (Fin 2 → ZMod 2)).Nonempty := Set.univ_nonempty
    let w3 : Fin 3 → ℝ := ![1, -1, 1]
    let x3 : Fin 3 → ℝ := ![2, 3, 5]
    let w2 : Fin 2 → ℝ := ![-1, 1]
    let x2 : Fin 2 → ℝ := ![4, 7]
    ∃ (hw3 : w3 ∈ coeffVectors pmOneSet 3) (hw2 : w2 ∈ coeffVectors pmOneSet 2),
      (coveringCodeProtocol hU3).IsSystematic ∧
      (coveringCodeProtocol hU3).HasLinearDecoding ∧
      ((coveringCodeProtocol hU3).query ⟨w3, hw3⟩).card ≤ 1 ∧
      (coveringCodeProtocol hU3).decode ⟨w3, hw3⟩
        (fun i ↦ (coveringCodeProtocol hU3).encode x3 i.1) = 4 ∧
      (coveringCodeProtocol hRep).IsSystematic ∧
      (coveringCodeProtocol hRep).HasLinearDecoding ∧
      ((coveringCodeProtocol hRep).query ⟨w3, hw3⟩).card ≤ 2 ∧
      (coveringCodeProtocol hRep).decode ⟨w3, hw3⟩
        (fun i ↦ (coveringCodeProtocol hRep).encode x3 i.1) = 4 ∧
      (zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).HasLinearDecoding ∧
      ((zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).query ⟨w2, hw2⟩).card ≤ 1 ∧
      (zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).decode ⟨w2, hw2⟩
        (fun i ↦ (zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).encode x2 i.1) = 3 := by
  intro hU3 hRep hU2 w3 x3 w2 x2
  refine ⟨mem_coeffVectors.mpr fun j ↦ by fin_cases j <;> simp [w3],
    mem_coeffVectors.mpr fun j ↦ by fin_cases j <;> simp [w2],
    coveringCodeProtocol_isSystematic hU3, coveringCodeProtocol_hasLinearDecoding hU3,
    ((coveringCodeProtocol hU3).card_query_le _).trans (by rw [coveringRadius_univ_eq_zero]), ?_,
    coveringCodeProtocol_isSystematic hRep, coveringCodeProtocol_hasLinearDecoding hRep,
    ((coveringCodeProtocol hRep).card_query_le _).trans
      (by rw [coveringRadius_repetitionCode_odd 1]), ?_,
    zeroRadiusProtocol_hasLinearDecoding hU2 coveringRadius_univ_eq_zero,
    (zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).card_query_le _, ?_⟩
  · rw [(coveringCodeProtocol hU3).correct _ x3, Fin.sum_univ_three]; norm_num [w3, x3]
  · rw [(coveringCodeProtocol hRep).correct _ x3, Fin.sum_univ_three]; norm_num [w3, x3]
  · rw [(zeroRadiusProtocol hU2 coveringRadius_univ_eq_zero).correct _ x2, Fin.sum_univ_two]
    norm_num [w2, x2]

end Papers.arxiv_2305_06101
