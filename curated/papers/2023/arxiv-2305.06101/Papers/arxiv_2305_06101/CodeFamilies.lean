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

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2305_06101.TwoValuedCodes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_06101.Protocol

/-!
# Explicit Binary Covering-Code Families and Systematic `{±1}` Feasibility

Formalizes the four explicit binary covering-code families for systematic `{±1}` linear
computations and the 17 systematic Pareto-front rate pairs of Table 1 under standard Lean axioms
(`arXiv:2305.06101v2`, Sections III.B.1–III.B.4):
1. `[7, 4]_2` Hamming code extensions `hamAmalCode` (`HamAmal_i`) and `hamExpCode` (`HamExp_i`),
   along with the coordinate equivalence identifying `hamming74Code` with
   `TauCeti.binaryHammingCode 3`.
2. Systematic full-space family `HalfSpace_i`.
3. Amalgamated 12-word nonlinear covering-code family `nonlinAmalCode` (`NonlinAmal_i`).
4. New amalgamated 8-word piecewise-constant nonlinear covering-code family `piecewiseAmalCode`
   (`PiecewiseAmal_i`) constructed from the 2D Manhattan array.

## Main declarations

* `Papers.«arxiv-2305.06101».hamming74Gen`, `Papers.«arxiv-2305.06101».hamming74Code`,
  `Papers.«arxiv-2305.06101».hamming74ColEquiv`,
  `Papers.«arxiv-2305.06101».hamming74Code_eq_reindex_binaryHammingCode`,
  `Papers.«arxiv-2305.06101».hamAmalGen`, `Papers.«arxiv-2305.06101».hamAmalGen_finrank`,
  `Papers.«arxiv-2305.06101».hamAmalCode`, `Papers.«arxiv-2305.06101».isSystematicFeasible_hamAmal`,
  `Papers.«arxiv-2305.06101».prodUnivCode_properties`, `Papers.«arxiv-2305.06101».hamExpCode`,
  `Papers.«arxiv-2305.06101».isSystematicFeasible_hamExp`: `[7, 4]_2` Hamming code, canonical
  `TauCeti.binaryHammingCode 3` identification, amalgamated repetition extensions, and Cartesian
  expansions.
* `Papers.«arxiv-2305.06101».isSystematicFeasible_halfSpace`,
  `Papers.«arxiv-2305.06101».isLinearDecFeasible_halfSpace`: systematic half-space family.
* `Papers.«arxiv-2305.06101».nonlinCode6`, `Papers.«arxiv-2305.06101».nonlinAmalCode`,
  `Papers.«arxiv-2305.06101».isSystematicFeasible_nonlinAmal`: 12-word nonlinear covering code and
  amalgamated extensions.
* `Papers.«arxiv-2305.06101».piecewiseCode5`, `Papers.«arxiv-2305.06101».piecewiseAmalCode`,
  `Papers.«arxiv-2305.06101».isSystematicFeasible_piecewiseAmal`: 8-word piecewise-constant
  covering code and amalgamated extensions.
* `Papers.«arxiv-2305.06101».table1_pareto_systematic_feasible`: systematic `{±1}` feasibility of
  all 17 Pareto-front `(n / k, l / k)` pairs in Table 1.

## Source correspondence

Sections III.B and III.B.1–III.B.4 of `Acess_full.tex`
(`arXiv:2305.06101v2`):
* Table 1 (`\label{table:Pareto}`, lines 508–530): `table1_pareto_systematic_feasible`.
* Section III.B.1 (`\label{section:Hamming}`, lines 541–577): `hamming74Gen`, `hamming74Code`,
  `hamming74ColEquiv`, `hamming74Code_eq_reindex_binaryHammingCode`, `hamAmalGen`,
  `hamAmalGen_finrank`, `hamAmalCode`, `hamAmalCode_properties`, `isSystematicFeasible_hamAmal`,
  `isLinearDecFeasible_hamAmal`, `prodUnivCode_properties`, `hamExpCode`, `card_hamExpCode`,
  `coveringRadius_hamExpCode`, `complementFreeCard_hamExpCode`, `isSystematicFeasible_hamExp`,
  `isLinearDecFeasible_hamExp`.
* Section III.B.2 (`\label{section:HalfSpace}`, lines 578–580): `isSystematicFeasible_halfSpace`,
  `isLinearDecFeasible_halfSpace`.
* Section III.B.3 (`\label{section:knownCov}`, lines 581–601): `nonlinWords6`, `nonlinCode6`,
  `nonlinAmalCode`, `nonlinAmalCode_properties`, `isSystematicFeasible_nonlinAmal`,
  `isLinearDecFeasible_nonlinAmal`.
* Section III.B.4 and Figure 2 (`\label{section:newCode}`, `\label{figure:twoDimArr}`,
  lines 602–634): `piecewiseBlocks`, `piecewiseCenters`, `piecewiseCode5`, `piecewiseWords5`,
  `piecewiseAmalCode`, `piecewiseAmalCode_properties`, `isSystematicFeasible_piecewiseAmal`,
  `isLinearDecFeasible_piecewiseAmal`.
-/

public section

namespace Papers.arxiv_2305_06101

open Function InformationTheory Matrix TauCeti

/-! ### 0. Shared radius-`1` acceptability and amalgamated-repetition helpers -/

private lemma coveringRadius_eq_one_and_acceptable_of_pair {n : ℕ}
    (C : Set (Fin (n + 1) → ZMod 2)) (i₀ : Fin (n + 1))
    (hmiss : ∃ y₀ : Fin (n + 1) → ZMod 2, y₀ ∉ C)
    (hpair : ∀ y : Fin (n + 1) → ZMod 2, ∃ c₀ ∈ C, c₀ i₀ = 0 ∧
      ∃ c₁ ∈ C, c₁ i₀ = 1 ∧ hammingDist y c₀ + hammingDist y c₁ ≤ 3) :
    coveringRadius C = 1 ∧ IsAcceptableCoord C i₀ := by
  obtain ⟨c₀₀, hc₀₀, hc₀₀0, c₁₀, hc₁₀, hc₁₀1, _⟩ := hpair 0
  have hne : C.Nonempty := ⟨c₀₀, hc₀₀⟩
  have hcov_le : coveringRadius C ≤ 1 := by
    rw [coveringRadius_le_iff hne]; intro y
    obtain ⟨c₀, hc₀, _, c₁, hc₁, _, hsum⟩ := hpair y
    by_cases hd0 : hammingDist y c₀ ≤ 1
    · exact ⟨c₀, hc₀, mem_hammingBall.mpr ((hammingDist_comm c₀ y).trans_le hd0)⟩
    · exact ⟨c₁, hc₁, mem_hammingBall.mpr ((hammingDist_comm c₁ y).trans_le (by omega))⟩
  have hcov_ne_zero : coveringRadius C ≠ 0 := fun hr0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hmiss
    obtain ⟨c, hc, hb⟩ := (coveringRadius_le_iff hne).mp hr0.le y₀
    rw [hammingBall_zero, Finset.mem_singleton] at hb; exact hy₀ (hb ▸ hc)
  have hcov_eq : coveringRadius C = 1 := by omega
  refine ⟨hcov_eq, isAcceptableCoord_iff_sum_le.mpr ⟨fun v ↦ ?_, fun y ↦ ?_⟩⟩
  · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with rfl | rfl
    · exact ⟨c₀₀, mem_coordSlice.mpr ⟨hc₀₀, hc₀₀0⟩⟩
    · exact ⟨c₁₀, mem_coordSlice.mpr ⟨hc₁₀, hc₁₀1⟩⟩
  · obtain ⟨c₀, hc₀, hc₀0, c₁, hc₁, hc₁1, hsum⟩ := hpair y
    have h0_le : hammingDistInf y (coordSlice C i₀ 0) ≤ hammingDist y c₀ :=
      hammingDistInf_le (mem_coordSlice.mpr ⟨hc₀, hc₀0⟩)
    have h1_le : hammingDistInf y (coordSlice C i₀ 1) ≤ hammingDist y c₁ :=
      hammingDistInf_le (mem_coordSlice.mpr ⟨hc₁, hc₁1⟩)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide), hcov_eq, ZMod.card]; omega

private lemma coveringRadius_eq_one_and_acceptable_of_indexed {m n : ℕ}
    (words : Fin m → Fin (n + 1) → ZMod 2) (i₀ : Fin (n + 1))
    (hmiss : ∃ y₀ : Fin (n + 1) → ZMod 2, ∀ a : Fin m, words a ≠ y₀)
    (hpair : ∀ y : Fin (n + 1) → ZMod 2, ∃ a : Fin m, words a i₀ = 0 ∧
      ∃ b : Fin m, words b i₀ = 1 ∧ hammingDist y (words a) + hammingDist y (words b) ≤ 3) :
    coveringRadius (Set.range words) = 1 ∧ IsAcceptableCoord (Set.range words) i₀ :=
  coveringRadius_eq_one_and_acceptable_of_pair (Set.range words) i₀
    (let ⟨y₀, hy₀⟩ := hmiss; ⟨y₀, fun ⟨a, ha⟩ ↦ hy₀ a ha⟩)
    fun y ↦ let ⟨a, ha, b, hb, hsum⟩ := hpair y
      ⟨words a, ⟨a, rfl⟩, ha, words b, ⟨b, rfl⟩, hb, hsum⟩

private lemma one_add_le_coveringRadius_extendLastWord {p₁ : ℕ}
    {A : Set (Fin (p₁ + 1) → ZMod 2)} (hA_ne : A.Nonempty)
    {u₀ : Fin (p₁ + 1) → ZMod 2} (hu₀_not : u₀ ∉ A) (hu₀_last : u₀ (Fin.last p₁) = 0) (i : ℕ) :
    1 + i ≤ coveringRadius (extendLastWord i '' A) := by
  let y : Fin (p₁ + 1 + 2 * i) → ZMod 2 := fun j ↦
    if hj : j.1 < p₁ + 1 then u₀ ⟨j.1, hj⟩ else if j.1 < p₁ + 1 + i then 0 else 1
  obtain ⟨c, ⟨u, hu, rfl⟩, hb⟩ := (coveringRadius_le_iff (hA_ne.image _)).mp le_rfl y
  rw [mem_hammingBall, hammingDist_comm] at hb
  refine le_trans ?_ hb
  let S := Finset.univ.filter fun j : Fin (p₁ + 1 + 2 * i) ↦ y j ≠ extendLastWord i u j
  change 1 + i ≤ S.card
  by_cases hlast : u (Fin.last p₁) = 0
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun heq : u₀ = u ↦ hu₀_not (heq ▸ hu))
    let k' : Fin (p₁ + 1 + 2 * i) := ⟨k.1, by omega⟩
    let f : Fin i → Fin (p₁ + 1 + 2 * i) := fun t ↦ ⟨p₁ + 1 + i + t.1, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [f] at hv; omega)
    have hk'_mem : k' ∈ S := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hklt : k'.1 < p₁ + 1 := k.2
      change (if hj : k'.1 < p₁ + 1 then u₀ ⟨k'.1, hj⟩ else _) ≠ extendLastWord i u k'
      rw [extendLastWord_def]; simp only [hklt, ↓reduceDIte]; exact hk
    have hf_sub : Finset.univ.image f ⊆ S := fun j hj ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : ¬ (p₁ + 1 + i + t.1) < p₁ + 1 := by omega
      have h2 : ¬ (p₁ + 1 + i + t.1) < p₁ + 1 + i := by omega
      change (if hj : (f t).1 < p₁ + 1 then u₀ ⟨(f t).1, hj⟩
        else if (f t).1 < p₁ + 1 + i then 0 else 1) ≠ extendLastWord i u (f t)
      rw [extendLastWord_def]; dsimp only [f]
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte, hlast]; decide
    have hk'_not : k' ∉ Finset.univ.image f := fun hm ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
      have hv := congrArg Fin.val ht; dsimp only [f, k'] at hv; omega
    have hcard := Finset.card_le_card (Finset.insert_subset hk'_mem hf_sub)
    rw [Finset.card_insert_of_notMem hk'_not, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · let g : Fin (1 + i) → Fin (p₁ + 1 + 2 * i) := fun t ↦ ⟨p₁ + t.1, by omega⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
    have hg_sub : Finset.univ.image g ⊆ S := fun j hj ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change (if hj : (g t).1 < p₁ + 1 then u₀ ⟨(g t).1, hj⟩
        else if (g t).1 < p₁ + 1 + i then 0 else 1) ≠ extendLastWord i u (g t)
      rw [extendLastWord_def]; dsimp only [g]
      by_cases ht0 : t.1 = 0
      · have hlt : p₁ + t.1 < p₁ + 1 := by omega
        have hfin : (⟨p₁ + t.1, hlt⟩ : Fin (p₁ + 1)) = Fin.last p₁ :=
          Fin.ext (by dsimp; omega)
        simp only [hlt, ↓reduceDIte, hfin, hu₀_last]; exact Ne.symm hlast
      · have h1 : ¬ (p₁ + t.1) < p₁ + 1 := by omega
        have h2 : p₁ + t.1 < p₁ + 1 + i := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; exact Ne.symm hlast
    have hcard := Finset.card_le_card hg_sub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard

private abbrev AmalgFamilySpec (p₁ c_hat i : ℕ)
    (C : Set (Fin (p₁ + 1 + 2 * i) → ZMod 2)) : Prop :=
  Nat.card C = 2 * c_hat ∧ IsComplementClosed C ∧ coveringRadius C = 1 + i ∧
    IsSystematicFeasible pmOneSet
      ((((p₁ + 1 + c_hat : ℕ) : ℝ) + 2 * (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ))) ∧
    IsLinearDecFeasible pmOneSet
      ((((p₁ + 1 + c_hat : ℕ) : ℝ) + 2 * (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ)))

private lemma amalgRep_family_props {p₁ c_hat : ℕ}
    {A : Set (Fin (p₁ + 1) → ZMod 2)} (hA_ne : A.Nonempty) (hA_comp : IsComplementClosed A)
    (hA_card : Nat.card A = 2 * c_hat) (hA_cov : coveringRadius A = 1)
    (hA_acc : IsAcceptableCoord A (Fin.last p₁))
    (hmiss : ∃ u₀ : Fin (p₁ + 1) → ZMod 2, u₀ ∉ A ∧ u₀ (Fin.last p₁) = 0) (i : ℕ) :
    AmalgFamilySpec p₁ c_hat i (reindexCode (amalgFinEquiv p₁ (2 * i))
      (amalgamatedDirectSum A
        (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2))
        (Fin.last p₁) 0)) := by
  have : NeZero (p₁ + 1 + 2 * i) := ⟨by omega⟩
  set raw := amalgamatedDirectSum A
    (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2)) (Fin.last p₁) 0
  set C := reindexCode (amalgFinEquiv p₁ (2 * i)) raw
  obtain ⟨u, hu⟩ := hA_ne
  have hC_ne : C.Nonempty := (reindexCode_nonempty_iff _).mpr
    ⟨_, ((amalgamatedRepProjLeftEquiv A (Fin.last p₁) (0 : Fin (2 * i + 1))).symm ⟨u, hu⟩).2⟩
  have hC_card : Nat.card C = 2 * c_hat := by
    rw [card_reindexCode, card_amalgamatedDirectSum_repetition, hA_card]
  have hC_comp : IsComplementClosed C := (isComplementClosed_reindexCode_iff _).mpr
    ((isComplementClosed_amalgamatedDirectSum_repetition_iff A _ _).mpr hA_comp)
  have hC_chat : complementFreeCard C = c_hat := by
    have h2 := card_eq_two_mul_complementFreeCard hC_comp; omega
  have hC_cov_le : coveringRadius C ≤ 1 + i := by
    rw [coveringRadius_reindexCode]
    simpa [hA_cov] using coveringRadius_amalgamatedDirectSum_repetition_le hA_acc i 0
  obtain ⟨u₀, hu₀_not, hu₀_last⟩ := hmiss
  have hC_cov_ge : 1 + i ≤ coveringRadius C := by
    dsimp only [C, raw]; rw [reindexCode_amalgRep_eq_image_extendLastWord]
    exact one_add_le_coveringRadius_extendLastWord ⟨u, hu⟩ hu₀_not hu₀_last i
  have hC_cov : coveringRadius C = 1 + i := le_antisymm hC_cov_le hC_cov_ge
  have hsys := isSystematicFeasible_of_coveringRadius_le hC_ne hC_cov_le
  have hlin := isLinearDecFeasible_of_coveringRadius_le hC_ne hC_cov_le
  rw [hC_chat] at hsys hlin
  have hα : (((p₁ + 1 + 2 * i + c_hat : ℕ) : ℝ) / ((p₁ + 1 + 2 * i : ℕ) : ℝ)) =
      (((p₁ + 1 + c_hat : ℕ) : ℝ) + 2 * (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ)) := by
    push_cast; ring
  have hβ : (((1 + i + 1 : ℕ) : ℝ) / ((p₁ + 1 + 2 * i : ℕ) : ℝ)) =
      (2 + (i : ℝ)) / (((p₁ + 1 : ℕ) : ℝ) + 2 * (i : ℝ)) := by push_cast; ring
  rw [hα, hβ] at hsys hlin
  exact ⟨hC_card, hC_comp, hC_cov, hsys, hlin⟩

/-! ### 1. `[7, 4]_2` Hamming code, `HamAmal_i`, and `HamExp_i` -/

/-- Systematic `4 × 7` generator matrix of the binary `[7, 4]_2` Hamming code. -/
def hamming74Gen : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 0],
    ![0, 1, 1, 0, 0, 1, 0], ![1, 1, 1, 0, 0, 0, 1]]

/-- Binary `[7, 4]_2` Hamming linear code generated by the rows of `hamming74Gen`. -/
noncomputable def hamming74Code : LinearCode (ZMod 2) (Fin 7) := hamming74Gen.generatedBy

/-- Definitional expansion of `hamming74Code`. -/
theorem hamming74Code_def : hamming74Code = hamming74Gen.generatedBy := by rfl

/-- The four rows of `hamming74Gen` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_hamming74Gen : LinearIndependent (ZMod 2) hamming74Gen.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc r; fin_cases r
  · simpa [Fin.sum_univ_four, hamming74Gen] using congrFun hc 3
  · simpa [Fin.sum_univ_four, hamming74Gen] using congrFun hc 4
  · simpa [Fin.sum_univ_four, hamming74Gen] using congrFun hc 5
  · simpa [Fin.sum_univ_four, hamming74Gen] using congrFun hc 6

/-- `hamming74Code` contains `16` codewords. -/
theorem card_hamming74Code : Nat.card hamming74Code = 16 := by
  have heq : (Fin 4 → ZMod 2) ≃ hamming74Code :=
    Equiv.ofBijective (fun u ↦ ⟨u ᵥ* hamming74Gen, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩)
      ⟨fun u v huv ↦ by
        have h0 : (u - v) ᵥ* hamming74Gen = 0 := by
          rw [Matrix.sub_vecMul, sub_eq_zero]; exact congrArg Subtype.val huv
        rw [Matrix.vecMul_eq_sum] at h0
        exact sub_eq_zero.mp (funext fun r ↦
          Fintype.linearIndependent_iff.mp linearIndependent_hamming74Gen (u - v) h0 r),
      fun ⟨x, hx⟩ ↦ by obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx; exact ⟨u, rfl⟩⟩
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]; norm_num

/-- Parity-check column bijection identifying `Fin 7` with the `7` nonzero vectors in
`NonzeroBitVec 3`. -/
def hamming74ColEquiv : Fin 7 ≃ NonzeroBitVec 3 where
  toFun
    | 0 => ⟨![1, 0, 0], by decide⟩
    | 1 => ⟨![0, 1, 0], by decide⟩
    | 2 => ⟨![0, 0, 1], by decide⟩
    | 3 => ⟨![1, 1, 0], by decide⟩
    | 4 => ⟨![1, 0, 1], by decide⟩
    | 5 => ⟨![0, 1, 1], by decide⟩
    | 6 => ⟨![1, 1, 1], by decide⟩
  invFun v :=
    if v.1 = ![1, 0, 0] then 0
    else if v.1 = ![0, 1, 0] then 1
    else if v.1 = ![0, 0, 1] then 2
    else if v.1 = ![1, 1, 0] then 3
    else if v.1 = ![1, 0, 1] then 4
    else if v.1 = ![0, 1, 1] then 5
    else 6
  left_inv j := by fin_cases j <;> decide
  right_inv := by decide

/-- `hamming74Code` coincides with `TauCeti.binaryHammingCode 3` reindexed along
`hamming74ColEquiv`. -/
theorem hamming74Code_eq_reindex_binaryHammingCode :
    hamming74Code = TauCeti.reindex (TauCeti.binaryHammingCode 3) hamming74ColEquiv := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [hamming74Code_def, Matrix.generatedBy_le_iff]; intro r
    rw [TauCeti.mem_reindex]
    refine ⟨(hamming74Gen.row r) ∘ hamming74ColEquiv.symm, ?_, fun j ↦ by simp⟩
    rw [TauCeti.mem_binaryHammingCode_iff, ← hamming74ColEquiv.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    fin_cases r <;> decide
  · have hdim1 : Module.finrank (ZMod 2) hamming74Code = 4 := by
      have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := hamming74Code)
      rw [card_hamming74Code, Nat.card_eq_fintype_card, ZMod.card,
        show (16 : ℕ) = 2 ^ 4 by norm_num] at hcard
      exact Nat.pow_right_injective (by norm_num) hcard.symm
    rw [hdim1, TauCeti.finrank_reindex, TauCeti.finrank_binaryHammingCode]; decide

/-- The all-ones vector belongs to `hamming74Code`. -/
theorem one_mem_hamming74Code : (1 : Fin 7 → ZMod 2) ∈ hamming74Code := by
  rw [hamming74Code_def, Matrix.mem_generatedBy_iff]
  exact ⟨1, by ext j; fin_cases j <;> decide⟩

/-- `hamming74Code` is closed under complement. -/
theorem isComplementClosed_hamming74Code :
    IsComplementClosed (hamming74Code : Set (Fin 7 → ZMod 2)) :=
  (isComplementClosed_iff_const_one_mem hamming74Code).mpr one_mem_hamming74Code

/-- Half-code cardinality of `hamming74Code` equals `8`. -/
theorem complementFreeCard_hamming74Code :
    complementFreeCard (hamming74Code : Set (Fin 7 → ZMod 2)) = 8 := by
  have h2 := card_eq_two_mul_complementFreeCard isComplementClosed_hamming74Code
  have h16 : Nat.card (hamming74Code : Set (Fin 7 → ZMod 2)) = 16 := card_hamming74Code; omega

private lemma syndrome_pair_exists (b₀ b₁ b₂ : ZMod 2) :
    ∃ u₀ u₁ : Fin 4 → ZMod 2, (u₀ ᵥ* hamming74Gen) 6 = 0 ∧ (u₁ ᵥ* hamming74Gen) 6 = 1 ∧
      hammingDist ![b₀, b₁, b₂, 0, 0, 0, 0] (u₀ ᵥ* hamming74Gen) +
        hammingDist ![b₀, b₁, b₂, 0, 0, 0, 0] (u₁ ᵥ* hamming74Gen) ≤ 3 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b₀ with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b₁ with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b₂ with rfl | rfl
  · exact ⟨![0, 0, 0, 0], ![1, 0, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![0, 0, 0, 0], ![1, 0, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![0, 0, 0, 0], ![0, 1, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![0, 0, 1, 0], ![0, 0, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![0, 0, 0, 0], ![0, 0, 1, 1], by decide, by decide, by decide⟩
  · exact ⟨![0, 1, 0, 0], ![0, 0, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![1, 0, 0, 0], ![0, 0, 0, 1], by decide, by decide, by decide⟩
  · exact ⟨![1, 0, 0, 0], ![0, 0, 0, 1], by decide, by decide, by decide⟩

private lemma hamming74_single_zero_not_mem :
    (Pi.single 0 1 : Fin 7 → ZMod 2) ∉ (hamming74Code : Set (Fin 7 → ZMod 2)) := by
  rw [SetLike.mem_coe, hamming74Code_def, Matrix.mem_generatedBy_iff]; rintro ⟨u, hu⟩
  have hu0 : u 0 = 0 :=
    by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen] using congrFun hu 3
  have hu1 : u 1 = 0 :=
    by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen] using congrFun hu 4
  have hu2 : u 2 = 0 :=
    by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen] using congrFun hu 5
  have hu3 : u 3 = 0 :=
    by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen] using congrFun hu 6
  have h00 := congrFun hu 0
  simp [Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen, hu0, hu1, hu2, hu3] at h00

private lemma hamming74_cov_and_acc :
    coveringRadius (hamming74Code : Set (Fin 7 → ZMod 2)) = 1 ∧
      IsAcceptableCoord (hamming74Code : Set (Fin 7 → ZMod 2)) 6 := by
  refine coveringRadius_eq_one_and_acceptable_of_pair (hamming74Code : Set (Fin 7 → ZMod 2)) 6
    ⟨Pi.single 0 1, hamming74_single_zero_not_mem⟩ fun y ↦ ?_
  let c_sys : Fin 7 → ZMod 2 := ![y 3, y 4, y 5, y 6] ᵥ* hamming74Gen
  have hcsys_mem : c_sys ∈ hamming74Code :=
    hamming74Code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  have hcsys_tail : c_sys 3 = y 3 ∧ c_sys 4 = y 4 ∧ c_sys 5 = y 5 ∧ c_sys 6 = y 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [c_sys, Matrix.vecMul_eq_sum, Fin.sum_univ_four, hamming74Gen]
  let e : Fin 7 → ZMod 2 := y + c_sys
  have hself : ∀ a : ZMod 2, a + a = 0 := by decide
  have hy_eq : y = e + c_sys := by
    ext j; dsimp [e]; rw [add_assoc, hself, add_zero]
  have he_eq : e = ![e 0, e 1, e 2, 0, 0, 0, 0] := by
    ext j; fin_cases j <;> [rfl; rfl; rfl;
      (change y 3 + c_sys 3 = 0; rw [hcsys_tail.1]; exact hself _);
      (change y 4 + c_sys 4 = 0; rw [hcsys_tail.2.1]; exact hself _);
      (change y 5 + c_sys 5 = 0; rw [hcsys_tail.2.2.1]; exact hself _);
      (change y 6 + c_sys 6 = 0; rw [hcsys_tail.2.2.2]; exact hself _)]
  obtain ⟨u₀, u₁, hu₀6, hu₁6, hdist⟩ := syndrome_pair_exists (e 0) (e 1) (e 2)
  rw [← he_eq] at hdist
  let w₀ := u₀ ᵥ* hamming74Gen
  let w₁ := u₁ ᵥ* hamming74Gen
  have hw₀ : w₀ ∈ hamming74Code := hamming74Code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨u₀, rfl⟩
  have hw₁ : w₁ ∈ hamming74Code := hamming74Code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨u₁, rfl⟩
  have hd0 : hammingDist y (w₀ + c_sys) = hammingDist e w₀ := by
    rw [hy_eq]; simp only [hammingDist, Pi.add_apply, add_ne_add_left]
  have hd1 : hammingDist y (w₁ + c_sys) = hammingDist e w₁ := by
    rw [hy_eq]; simp only [hammingDist, Pi.add_apply, add_ne_add_left]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (y 6) with hy6 | hy6
  · refine ⟨w₀ + c_sys, hamming74Code.add_mem hw₀ hcsys_mem, ?_,
      w₁ + c_sys, hamming74Code.add_mem hw₁ hcsys_mem, ?_, by rw [hd0, hd1]; exact hdist⟩
    · change (u₀ ᵥ* hamming74Gen) 6 + c_sys 6 = 0; rw [hu₀6, hcsys_tail.2.2.2, hy6]; rfl
    · change (u₁ ᵥ* hamming74Gen) 6 + c_sys 6 = 1; rw [hu₁6, hcsys_tail.2.2.2, hy6]; decide
  · refine ⟨w₁ + c_sys, hamming74Code.add_mem hw₁ hcsys_mem, ?_,
      w₀ + c_sys, hamming74Code.add_mem hw₀ hcsys_mem, ?_,
      by rw [hd1, hd0, add_comm]; exact hdist⟩
    · change (u₁ ᵥ* hamming74Gen) 6 + c_sys 6 = 0; rw [hu₁6, hcsys_tail.2.2.2, hy6]; decide
    · change (u₀ ᵥ* hamming74Gen) 6 + c_sys 6 = 1; rw [hu₀6, hcsys_tail.2.2.2, hy6]; decide

/-- Covering radius of `hamming74Code` equals `1`. -/
theorem coveringRadius_hamming74Code :
    coveringRadius (hamming74Code : Set (Fin 7 → ZMod 2)) = 1 := hamming74_cov_and_acc.1

/-- The last coordinate `6 : Fin 7` of `hamming74Code` is acceptable. -/
theorem isAcceptableCoord_hamming74Code :
    IsAcceptableCoord (hamming74Code : Set (Fin 7 → ZMod 2)) 6 := hamming74_cov_and_acc.2

/-- Extended `4 × (7 + 2 * i)` generator matrix obtained by appending `2 * i` zeros to the top
three rows of `hamming74Gen` and `2 * i` ones to its bottom row. -/
def hamAmalGen (i : ℕ) : Matrix (Fin 4) (Fin (7 + 2 * i)) (ZMod 2) :=
  Matrix.of fun r ↦ extendLastWord i (hamming74Gen r)

/-- Single-row all-ones `1 × (2 * i + 1)` generator matrix of the odd-length repetition code. -/
def repOddGen (i : ℕ) : Matrix (Fin 1) (Fin (2 * i + 1)) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- `repOddGen i` generates `repetitionCode (ZMod 2) (Fin (2 * i + 1))`. -/
theorem repOddGen_generatedBy (i : ℕ) :
    (repOddGen i).generatedBy = repetitionCode (ZMod 2) (Fin (2 * i + 1)) := by
  ext v; rw [Matrix.mem_generatedBy_iff, mem_repetitionCode]
  exact ⟨fun ⟨c, hc⟩ ↦
      ⟨c 0, by ext j; simpa [repOddGen, Matrix.vecMul_eq_sum] using congrFun hc j⟩,
    fun ⟨a, ha⟩ ↦
      ⟨fun _ ↦ a, by ext j; simpa [repOddGen, Matrix.vecMul_eq_sum] using congrFun ha j⟩⟩

/-- Reindexing `amalgGeneratorMatrix hamming74Gen (repOddGen i) (Fin.last 6) 0` along
`amalgFinEquiv 6 (2 * i)` produces `hamAmalGen i`. -/
theorem amalgGeneratorMatrix_hamming74_reindex (i : ℕ) :
    Matrix.reindex (Equiv.refl (Fin 4)) (amalgFinEquiv 6 (2 * i))
      (amalgGeneratorMatrix hamming74Gen (repOddGen i) (Fin.last 6) 0) = hamAmalGen i := by
  ext r j; obtain ⟨c, rfl⟩ := (amalgFinEquiv 6 (2 * i)).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, hamAmalGen, Matrix.of_apply, extendLastWord_def]
  rw [amalgGeneratorMatrix_def, Matrix.of_apply]
  rcases c with ⟨x, hx⟩ | ⟨u | ⟨y, hy⟩⟩
  · simp only [amalgFinEquiv_inl, x.2, ↓reduceDIte]; fin_cases r <;> rfl
  · cases u
    simp only [amalgFinEquiv_star, show (6 : ℕ) < 6 + 1 by omega, ↓reduceDIte]
    rw [show (⟨6, _⟩ : Fin 7) = 6 from rfl]; fin_cases r <;> decide
  · have hne : y.1 ≠ 0 := Fin.val_ne_of_ne hy
    have hnot : ¬ 6 + y.1 < 6 + 1 := by omega
    simp only [amalgFinEquiv_inr, hnot, ↓reduceDIte, repOddGen, Matrix.of_apply]
    fin_cases r <;> decide

/-- Amalgamated Hamming code `HamAmal_i` of length `7 + 2 * i`, formed by amalgamating
`hamming74Code` with `repetitionCode (ZMod 2) (Fin (2 * i + 1))` along `(6, 0)`. -/
noncomputable def hamAmalCode (i : ℕ) : Set (Fin (7 + 2 * i) → ZMod 2) :=
  reindexCode (amalgFinEquiv 6 (2 * i))
    (amalgamatedDirectSum (hamming74Code : Set (Fin 7 → ZMod 2))
      (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2)) (Fin.last 6) 0)

/-- Definitional expansion of `hamAmalCode`. -/
theorem hamAmalCode_def (i : ℕ) :
    hamAmalCode i = reindexCode (amalgFinEquiv 6 (2 * i))
      (amalgamatedDirectSum (hamming74Code : Set (Fin 7 → ZMod 2))
        (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2))
        (Fin.last 6) 0) := by rfl

/-- `hamAmalCode i` coincides with the row-span linear code `(hamAmalGen i).generatedBy`. -/
theorem hamAmalGen_generatedBy_eq_hamAmalCode (i : ℕ) :
    ((hamAmalGen i).generatedBy : Set (Fin (7 + 2 * i) → ZMod 2)) = hamAmalCode i := by
  rw [hamAmalCode_def, reindexCode_amalgRep_eq_image_extendLastWord]
  have hlin : ∀ u : Fin 4 → ZMod 2,
      u ᵥ* hamAmalGen i = extendLastWord i (u ᵥ* hamming74Gen) := fun u ↦ by
    ext j; simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hamAmalGen, Matrix.of_apply, extendLastWord_def]; split_ifs with hj <;> rfl
  ext w; simp only [SetLike.mem_coe, Matrix.mem_generatedBy_iff, Set.mem_image, hamming74Code_def]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u ᵥ* hamming74Gen, ⟨u, rfl⟩, hu ▸ (hlin u).symm⟩,
    fun ⟨_, ⟨u, rfl⟩, hw⟩ ↦ ⟨u, hw ▸ hlin u⟩⟩

private lemma hamAmal_bundle (i : ℕ) : AmalgFamilySpec 6 8 i (hamAmalCode i) :=
  amalgRep_family_props (A := (hamming74Code : Set (Fin 7 → ZMod 2))) (c_hat := 8)
    ⟨0, hamming74Code.zero_mem⟩ isComplementClosed_hamming74Code card_hamming74Code
    coveringRadius_hamming74Code isAcceptableCoord_hamming74Code
    ⟨Pi.single 0 1, hamming74_single_zero_not_mem, by decide⟩ i

/-- `hamAmalCode i` contains `16` codewords, is complement-closed, and has covering radius
`1 + i`. -/
theorem hamAmalCode_properties (i : ℕ) :
    Nat.card (hamAmalCode i) = 16 ∧ IsComplementClosed (hamAmalCode i) ∧
      coveringRadius (hamAmalCode i) = 1 + i :=
  ⟨(hamAmal_bundle i).1, (hamAmal_bundle i).2.1, (hamAmal_bundle i).2.2.1⟩

/-- For every `i : ℕ`, the linear code generated by `hamAmalGen i` has dimension `4`. -/
theorem hamAmalGen_finrank (i : ℕ) : Module.finrank (ZMod 2) (hamAmalGen i).generatedBy = 4 := by
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (hamAmalGen i).generatedBy)
  have h16 : Nat.card ((hamAmalGen i).generatedBy) = 16 := by
    change Nat.card ((hamAmalGen i).generatedBy : Set (Fin (7 + 2 * i) → ZMod 2)) = 16
    rw [hamAmalGen_generatedBy_eq_hamAmalCode]
    exact (hamAmalCode_properties i).1
  rw [h16, Nat.card_eq_fintype_card, ZMod.card, show (16 : ℕ) = 2 ^ 4 by norm_num] at hcard
  exact Nat.pow_right_injective (by norm_num) hcard.symm

/-- Systematic `{±1}`-feasibility of the `HamAmal_i` pair
`((15 + 2 * i) / (7 + 2 * i), (2 + i) / (7 + 2 * i))` for every `i : ℕ`. -/
theorem isSystematicFeasible_hamAmal (i : ℕ) :
    IsSystematicFeasible pmOneSet ((15 + 2 * (i : ℝ)) / (7 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (7 + 2 * (i : ℝ))) := by
  have h := (hamAmal_bundle i).2.2.2.1; norm_num at h; exact h

/-- Linear-decoding `{±1}`-feasibility of the `HamAmal_i` pair
`((15 + 2 * i) / (7 + 2 * i), (2 + i) / (7 + 2 * i))` for every `i : ℕ`. -/
theorem isLinearDecFeasible_hamAmal (i : ℕ) :
    IsLinearDecFeasible pmOneSet ((15 + 2 * (i : ℝ)) / (7 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (7 + 2 * (i : ℝ))) := by
  have h := (hamAmal_bundle i).2.2.2.2; norm_num at h; exact h

/-- For any nonempty binary code `C ⊆ Fin p → ZMod 2` (`p ≠ 0`) and `i : ℕ`, the reindexed
Cartesian product `C × 𝔽_2^i` on `Fin (p + i)` has length `p + i`, cardinality
`Nat.card C * 2 ^ i`, covering radius `coveringRadius C`, and half-code size
`complementFreeCard C * 2 ^ i`. -/
theorem prodUnivCode_properties {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty)
    (i : ℕ) :
    let D : Set (Fin (p + i) → ZMod 2) :=
      reindexCode finSumFinEquiv (prodCode C (Set.univ : Set (Fin i → ZMod 2)))
    Fintype.card (Fin (p + i)) = p + i ∧
      Nat.card D = Nat.card C * 2 ^ i ∧
      coveringRadius D = coveringRadius C ∧
      complementFreeCard D = complementFreeCard C * 2 ^ i := by
  have : Nonempty (Fin (p + i)) := Fin.pos_iff_nonempty.mp (by have := NeZero.pos p; omega)
  refine ⟨Fintype.card_fin (p + i), ?_, ?_, ?_⟩
  · rw [card_reindexCode, card_prodCode, Nat.card_congr (Equiv.Set.univ (Fin i → ZMod 2)),
      Nat.card_eq_fintype_card (α := Fin i → ZMod 2), Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  · rw [coveringRadius_reindexCode, coveringRadius_prodCode hC Set.univ_nonempty,
      coveringRadius_univ_eq_zero, add_zero]
  · rw [complementFreeCard_reindexCode, complementFreeCard_prodCode_univ, Fintype.card_fin]

/-- Expanded Hamming code `HamExp_i` of length `i + 7`, formed by reindexing the Cartesian
product `prodCode hamming74Code Set.univ` onto `Fin (i + 7)`. -/
noncomputable def hamExpCode (i : ℕ) : Set (Fin (i + 7) → ZMod 2) :=
  reindexCode ((Equiv.sumComm (Fin 7) (Fin i)).trans finSumFinEquiv)
    (prodCode (hamming74Code : Set (Fin 7 → ZMod 2)) (Set.univ : Set (Fin i → ZMod 2)))

/-- Definitional expansion of `hamExpCode`. -/
theorem hamExpCode_def (i : ℕ) :
    hamExpCode i = reindexCode ((Equiv.sumComm (Fin 7) (Fin i)).trans finSumFinEquiv)
      (prodCode (hamming74Code : Set (Fin 7 → ZMod 2)) (Set.univ : Set (Fin i → ZMod 2))) := by
  rfl

/-- `hamExpCode i` has cardinality `16 * 2 ^ i`. -/
theorem card_hamExpCode (i : ℕ) : Nat.card (hamExpCode i) = 16 * 2 ^ i := by
  rw [hamExpCode_def, card_reindexCode, card_prodCode,
    show Nat.card (hamming74Code : Set (Fin 7 → ZMod 2)) = 16 from card_hamming74Code,
    Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Covering radius of `hamExpCode i` equals `1`. -/
theorem coveringRadius_hamExpCode (i : ℕ) : coveringRadius (hamExpCode i) = 1 := by
  rw [hamExpCode_def, coveringRadius_reindexCode,
    coveringRadius_prodCode ⟨0, hamming74Code.zero_mem⟩ Set.univ_nonempty,
    coveringRadius_hamming74Code, coveringRadius_univ_eq_zero, add_zero]

/-- Half-code cardinality of `hamExpCode i` equals `2 ^ (i + 3)`. -/
theorem complementFreeCard_hamExpCode (i : ℕ) :
    complementFreeCard (hamExpCode i) = 2 ^ (i + 3) := by
  rw [hamExpCode_def, complementFreeCard_reindexCode, complementFreeCard_prodCode_univ,
    complementFreeCard_hamming74Code, Fintype.card_fin, show 8 = 2 ^ 3 by norm_num, ← pow_add,
    Nat.add_comm 3 i]

/-- Systematic `{±1}`-feasibility of the `HamExp_i` pair
`((2 ^ (i + 3) + i + 7) / (i + 7), 2 / (i + 7))` for every `i : ℕ`. -/
theorem isSystematicFeasible_hamExp (i : ℕ) :
    IsSystematicFeasible pmOneSet
      (((2 : ℝ) ^ (i + 3) + (i : ℝ) + 7) / ((i : ℝ) + 7)) (2 / ((i : ℝ) + 7)) := by
  have hne : (hamExpCode i).Nonempty := (reindexCode_nonempty_iff _).mpr
    (prodCode_nonempty_iff.mpr ⟨⟨0, hamming74Code.zero_mem⟩, Set.univ_nonempty⟩)
  have h := isSystematicFeasible_of_coveringCode hne
  rw [coveringRadius_hamExpCode, complementFreeCard_hamExpCode] at h
  have hα : (((i + 7 + 2 ^ (i + 3) : ℕ) : ℝ) / ((i + 7 : ℕ) : ℝ)) =
      ((2 : ℝ) ^ (i + 3) + (i : ℝ) + 7) / ((i : ℝ) + 7) := by push_cast; ring
  have hβ : (((1 + 1 : ℕ) : ℝ) / ((i + 7 : ℕ) : ℝ)) = 2 / ((i : ℝ) + 7) := by push_cast; ring
  rw [hα, hβ] at h; exact h

/-- Linear-decoding `{±1}`-feasibility of the `HamExp_i` pair
`((2 ^ (i + 3) + i + 7) / (i + 7), 2 / (i + 7))` for every `i : ℕ`. -/
theorem isLinearDecFeasible_hamExp (i : ℕ) :
    IsLinearDecFeasible pmOneSet
      (((2 : ℝ) ^ (i + 3) + (i : ℝ) + 7) / ((i : ℝ) + 7)) (2 / ((i : ℝ) + 7)) := by
  have hne : (hamExpCode i).Nonempty := (reindexCode_nonempty_iff _).mpr
    (prodCode_nonempty_iff.mpr ⟨⟨0, hamming74Code.zero_mem⟩, Set.univ_nonempty⟩)
  have h := isLinearDecFeasible_of_coveringCode hne
  rw [coveringRadius_hamExpCode, complementFreeCard_hamExpCode] at h
  have hα : (((i + 7 + 2 ^ (i + 3) : ℕ) : ℝ) / ((i + 7 : ℕ) : ℝ)) =
      ((2 : ℝ) ^ (i + 3) + (i : ℝ) + 7) / ((i : ℝ) + 7) := by push_cast; ring
  have hβ : (((1 + 1 : ℕ) : ℝ) / ((i + 7 : ℕ) : ℝ)) = 2 / ((i : ℝ) + 7) := by push_cast; ring
  rw [hα, hβ] at h; exact h

/-! ### 2. Systematic half-space family `HalfSpace_i` -/

/-- Systematic `{±1}`-feasibility of the `HalfSpace_i` pair
`((i + 2 ^ (i - 1)) / i, 1 / i)` for every `1 ≤ i`. -/
theorem isSystematicFeasible_halfSpace {i : ℕ} (hi : 1 ≤ i) :
    IsSystematicFeasible pmOneSet (((i : ℝ) + (2 : ℝ) ^ (i - 1)) / (i : ℝ)) (1 / (i : ℝ)) := by
  have : NeZero i := ⟨by omega⟩
  have h := isSystematicFeasible_of_coveringCode (Set.univ_nonempty (α := Fin i → ZMod 2))
  rw [complementFreeCard_univ, Fintype.card_fin, coveringRadius_univ_eq_zero] at h
  simpa [Nat.cast_add, Nat.cast_pow] using h

/-- Linear-decoding `{±1}`-feasibility of the `HalfSpace_i` pair
`((i + 2 ^ (i - 1)) / i, 1 / i)` for every `1 ≤ i`. -/
theorem isLinearDecFeasible_halfSpace {i : ℕ} (hi : 1 ≤ i) :
    IsLinearDecFeasible pmOneSet (((i : ℝ) + (2 : ℝ) ^ (i - 1)) / (i : ℝ)) (1 / (i : ℝ)) := by
  have : NeZero i := ⟨by omega⟩
  have h := isLinearDecFeasible_of_coveringCode (Set.univ_nonempty (α := Fin i → ZMod 2))
  rw [complementFreeCard_univ, Fintype.card_fin, coveringRadius_univ_eq_zero] at h
  simpa [Nat.cast_add, Nat.cast_pow] using h

/-! ### 3. Known `12`-word nonlinear covering code and `NonlinAmal_i` -/

/-- Enumeration of the `12` binary codewords of length `6` in the nonlinear base code. -/
def nonlinWords6 : Fin 12 → Fin 6 → ZMod 2
  | 0 => ![0, 0, 0, 1, 0, 0] | 1 => ![0, 0, 0, 0, 1, 0] | 2 => ![0, 0, 0, 0, 0, 1]
  | 3 => ![1, 0, 0, 1, 1, 1] | 4 => ![0, 1, 0, 1, 1, 1] | 5 => ![0, 0, 1, 1, 1, 1]
  | 6 => ![1, 1, 1, 0, 1, 1] | 7 => ![1, 1, 1, 1, 0, 1] | 8 => ![1, 1, 1, 1, 1, 0]
  | 9 => ![0, 1, 1, 0, 0, 0] | 10 => ![1, 0, 1, 0, 0, 0] | 11 => ![1, 1, 0, 0, 0, 0]

/-- Word `6 + j` of `nonlinWords6` is the binary complement of word `j` for every `j : Fin 6`. -/
theorem nonlinWords6_complement_pair (j : Fin 6) :
    nonlinWords6 ⟨j.1 + 6, by omega⟩ = nonlinWords6 ⟨j.1, by omega⟩ + 1 := by
  fin_cases j <;> decide

/-- The `12`-word nonlinear binary covering code of length `6` and covering radius `1`. -/
def nonlinCode6 : Set (Fin 6 → ZMod 2) := Set.range nonlinWords6

/-- Definitional expansion of `nonlinCode6`. -/
theorem nonlinCode6_def : nonlinCode6 = Set.range nonlinWords6 := by rfl

/-- `nonlinCode6` has `12` distinct codewords. -/
theorem card_nonlinCode6 : Nat.card nonlinCode6 = 12 := by
  rw [nonlinCode6_def, Nat.card_range_of_injective (by decide : Function.Injective nonlinWords6),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `nonlinCode6` is closed under complement. -/
theorem isComplementClosed_nonlinCode6 : IsComplementClosed nonlinCode6 := by
  rintro _ ⟨r, rfl⟩
  by_cases hr : r.1 < 6
  · exact ⟨⟨r.1 + 6, by omega⟩, nonlinWords6_complement_pair ⟨r.1, hr⟩⟩
  · refine ⟨⟨r.1 - 6, by omega⟩, ?_⟩
    have hpair := nonlinWords6_complement_pair ⟨r.1 - 6, by omega⟩
    rw [show (⟨r.1 - 6 + 6, by omega⟩ : Fin 12) = r from Fin.ext (by dsimp; omega)] at hpair
    rw [hpair]; ext j; simp only [Pi.add_apply, Pi.one_apply]
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]

/-- Half-code cardinality of `nonlinCode6` equals `6`. -/
theorem complementFreeCard_nonlinCode6 : complementFreeCard nonlinCode6 = 6 := by
  have h2 := card_eq_two_mul_complementFreeCard isComplementClosed_nonlinCode6
  rw [card_nonlinCode6] at h2; omega

private lemma zero_notMem_nonlinCode6 : (0 : Fin 6 → ZMod 2) ∉ nonlinCode6 := by
  rw [nonlinCode6_def]; rintro ⟨r, hr⟩
  exact (by decide : ∀ a : Fin 12, nonlinWords6 a ≠ 0) r hr

private lemma nonlinCode6_cov_and_acc :
    coveringRadius nonlinCode6 = 1 ∧ IsAcceptableCoord nonlinCode6 5 := by
  rw [nonlinCode6_def]
  exact coveringRadius_eq_one_and_acceptable_of_indexed nonlinWords6 5 ⟨0, by decide⟩ (by decide)

/-- Covering radius of `nonlinCode6` equals `1`. -/
theorem coveringRadius_nonlinCode6 : coveringRadius nonlinCode6 = 1 := nonlinCode6_cov_and_acc.1

/-- The last coordinate `5 : Fin 6` of `nonlinCode6` is acceptable. -/
theorem isAcceptableCoord_nonlinCode6 : IsAcceptableCoord nonlinCode6 5 :=
  nonlinCode6_cov_and_acc.2

/-- Amalgamated nonlinear covering code `NonlinAmal_i` of length `6 + 2 * i`. -/
def nonlinAmalCode (i : ℕ) : Set (Fin (6 + 2 * i) → ZMod 2) :=
  reindexCode (amalgFinEquiv 5 (2 * i))
    (amalgamatedDirectSum nonlinCode6
      (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2)) (Fin.last 5) 0)

/-- Definitional expansion of `nonlinAmalCode`. -/
theorem nonlinAmalCode_def (i : ℕ) :
    nonlinAmalCode i = reindexCode (amalgFinEquiv 5 (2 * i))
      (amalgamatedDirectSum nonlinCode6
        (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2))
        (Fin.last 5) 0) := by rfl

/-- `nonlinAmalCode i` equals the `12` extended words `extendLastWord i (nonlinWords6 r)`. -/
theorem nonlinAmalCode_eq_range (i : ℕ) :
    nonlinAmalCode i = Set.range (fun r : Fin 12 ↦ extendLastWord i (nonlinWords6 r)) := by
  rw [nonlinAmalCode_def, reindexCode_amalgRep_eq_image_extendLastWord, nonlinCode6_def,
    ← Set.range_comp]; rfl

private lemma nonlinAmal_bundle (i : ℕ) : AmalgFamilySpec 5 6 i (nonlinAmalCode i) :=
  amalgRep_family_props (A := nonlinCode6) (c_hat := 6) ⟨nonlinWords6 0, 0, rfl⟩
    isComplementClosed_nonlinCode6 card_nonlinCode6 coveringRadius_nonlinCode6
    isAcceptableCoord_nonlinCode6 ⟨0, zero_notMem_nonlinCode6, rfl⟩ i

/-- `nonlinAmalCode i` contains `12` codewords, is complement-closed, and has covering radius
`1 + i`. -/
theorem nonlinAmalCode_properties (i : ℕ) :
    Nat.card (nonlinAmalCode i) = 12 ∧ IsComplementClosed (nonlinAmalCode i) ∧
      coveringRadius (nonlinAmalCode i) = 1 + i :=
  ⟨(nonlinAmal_bundle i).1, (nonlinAmal_bundle i).2.1, (nonlinAmal_bundle i).2.2.1⟩

/-- Systematic `{±1}`-feasibility of the `NonlinAmal_i` pair
`((12 + 2 * i) / (6 + 2 * i), (2 + i) / (6 + 2 * i))` for every `i : ℕ`. -/
theorem isSystematicFeasible_nonlinAmal (i : ℕ) :
    IsSystematicFeasible pmOneSet ((12 + 2 * (i : ℝ)) / (6 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (6 + 2 * (i : ℝ))) := by
  have h := (nonlinAmal_bundle i).2.2.2.1; norm_num at h; exact h

/-- Linear-decoding `{±1}`-feasibility of the `NonlinAmal_i` pair
`((12 + 2 * i) / (6 + 2 * i), (2 + i) / (6 + 2 * i))` for every `i : ℕ`. -/
theorem isLinearDecFeasible_nonlinAmal (i : ℕ) :
    IsLinearDecFeasible pmOneSet ((12 + 2 * (i : ℝ)) / (6 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (6 + 2 * (i : ℝ))) := by
  have h := (nonlinAmal_bundle i).2.2.2.2; norm_num at h; exact h

/-! ### 4. New `8`-word piecewise-constant nonlinear covering code and `PiecewiseAmal_i` -/

/-- Two-block coordinate partition `5 = 2 + 3` of `Fin 5` into `{0, 1}` and `{2, 3, 4}`. -/
def piecewiseBlocks : Fin 2 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {2, 3, 4}

/-- The four Manhattan ball centers `{(0, 1), (0, 3), (2, 0), (2, 2)}` in the `3 × 4` weight grid.
-/
def piecewiseCenters : Finset (Fin 2 → ℕ) := {![0, 1], ![0, 3], ![2, 0], ![2, 2]}

/-- Piecewise-constant binary code of length `5` associated with `piecewiseBlocks` and
`piecewiseCenters`. -/
def piecewiseCode5 : Set (Fin 5 → ZMod 2) :=
  piecewiseConstantCode (ZMod 2) piecewiseBlocks (piecewiseCenters : Set (Fin 2 → ℕ))

/-- Definitional expansion of `piecewiseCode5`. -/
theorem piecewiseCode5_def :
    piecewiseCode5 =
      piecewiseConstantCode (ZMod 2) piecewiseBlocks (piecewiseCenters : Set (Fin 2 → ℕ)) := by
  rfl

private lemma pairwiseDisjoint_piecewiseBlocks : Pairwise (Disjoint on piecewiseBlocks) := by
  intro a b hab; fin_cases a <;> fin_cases b <;>
    [exact absurd rfl hab; (dsimp [Function.onFun, piecewiseBlocks]; decide);
      (dsimp [Function.onFun, piecewiseBlocks]; decide); exact absurd rfl hab]

private lemma cover_piecewiseBlocks : ∀ idx : Fin 5, ∃ j : Fin 2, idx ∈ piecewiseBlocks j := by
  intro idx; fin_cases idx <;> decide

private lemma zero_notMem_piecewiseCode5 : (0 : Fin 5 → ZMod 2) ∉ piecewiseCode5 :=
  (by decide : blockWeightVec piecewiseBlocks (0 : Fin 5 → ZMod 2) ∉ piecewiseCenters)

/-- `piecewiseCode5` has `8` codewords (`3 + 1 + 1 + 3 = 8`). -/
theorem card_piecewiseCode5 : Nat.card piecewiseCode5 = 8 := by
  rw [piecewiseCode5_def,
    card_piecewiseConstantCode_zmod_two pairwiseDisjoint_piecewiseBlocks cover_piecewiseBlocks]
  decide

/-- Covering radius of `piecewiseCode5` equals `1` by the Manhattan covering criterion. -/
theorem coveringRadius_piecewiseCode5 : coveringRadius piecewiseCode5 = 1 := by
  have hW : ∃ w ∈ (piecewiseCenters : Set (Fin 2 → ℕ)), ∀ j, w j ≤ (piecewiseBlocks j).card :=
    ⟨![0, 1], by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hle : coveringRadius piecewiseCode5 ≤ 1 := by
    rw [piecewiseCode5_def, coveringRadius_piecewiseConstantCode_le_iff_manhattan
      pairwiseDisjoint_piecewiseBlocks cover_piecewiseBlocks hW]
    intro u hu
    have hu0 : u 0 < 3 := by
      have := hu 0; rw [show (piecewiseBlocks 0).card = 2 from by decide] at this; omega
    have hu1 : u 1 < 4 := by
      have := hu 1; rw [show (piecewiseBlocks 1).card = 3 from by decide] at this; omega
    rw [show u = ![u 0, u 1] by ext j; fin_cases j <;> rfl]
    exact (by decide : ∀ (a : Fin 3) (b : Fin 4), ∃ w ∈ piecewiseCenters,
      (∀ j, w j ≤ (piecewiseBlocks j).card) ∧ manhattanDist ![a.1, b.1] w ≤ 1)
      ⟨u 0, hu0⟩ ⟨u 1, hu1⟩
  have hne : piecewiseCode5.Nonempty := ⟨![0, 0, 1, 0, 0], by
    rw [piecewiseCode5_def, mem_piecewiseConstantCode, Finset.mem_coe]; decide⟩
  have hne0 : coveringRadius piecewiseCode5 ≠ 0 := fun hr0 ↦ by
    obtain ⟨c, hc, hb⟩ := (coveringRadius_le_iff hne).mp hr0.le 0
    rw [hammingBall_zero, Finset.mem_singleton] at hb; exact zero_notMem_piecewiseCode5 (hb ▸ hc)
  omega

/-- Explicit enumeration of the `8` binary codewords of `piecewiseCode5`. -/
def piecewiseWords5 : Fin 8 → Fin 5 → ZMod 2
  | 0 => ![0, 0, 1, 0, 0] | 1 => ![0, 0, 0, 1, 0] | 2 => ![0, 0, 0, 0, 1] | 3 => ![0, 0, 1, 1, 1]
  | 4 => ![1, 1, 0, 1, 1] | 5 => ![1, 1, 1, 0, 1] | 6 => ![1, 1, 1, 1, 0] | 7 => ![1, 1, 0, 0, 0]

/-- Word `4 + j` of `piecewiseWords5` is the binary complement of word `j` for every `j : Fin 4`.
-/
theorem piecewiseWords5_complement_pair (j : Fin 4) :
    piecewiseWords5 ⟨j.1 + 4, by omega⟩ = piecewiseWords5 ⟨j.1, by omega⟩ + 1 := by
  fin_cases j <;> decide

/-- `piecewiseCode5` coincides with the explicit `8`-word set `Set.range piecewiseWords5`. -/
theorem piecewiseCode5_eq_range : piecewiseCode5 = Set.range piecewiseWords5 := by
  ext x; rw [piecewiseCode5_def, mem_piecewiseConstantCode, Finset.mem_coe, Set.mem_range]
  exact (by decide : ∀ y : Fin 5 → ZMod 2,
    blockWeightVec piecewiseBlocks y ∈ piecewiseCenters ↔ ∃ r : Fin 8, piecewiseWords5 r = y) x

/-- `piecewiseCode5` is closed under complement. -/
theorem isComplementClosed_piecewiseCode5 : IsComplementClosed piecewiseCode5 := by
  rw [piecewiseCode5_eq_range]; rintro _ ⟨r, rfl⟩
  by_cases hr : r.1 < 4
  · exact ⟨⟨r.1 + 4, by omega⟩, piecewiseWords5_complement_pair ⟨r.1, hr⟩⟩
  · refine ⟨⟨r.1 - 4, by omega⟩, ?_⟩
    have hpair := piecewiseWords5_complement_pair ⟨r.1 - 4, by omega⟩
    rw [show (⟨r.1 - 4 + 4, by omega⟩ : Fin 8) = r from Fin.ext (by dsimp; omega)] at hpair
    rw [hpair]; ext j; simp only [Pi.add_apply, Pi.one_apply]
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]

/-- Half-code cardinality of `piecewiseCode5` equals `4`. -/
theorem complementFreeCard_piecewiseCode5 : complementFreeCard piecewiseCode5 = 4 := by
  have h2 := card_eq_two_mul_complementFreeCard isComplementClosed_piecewiseCode5
  rw [card_piecewiseCode5] at h2; omega

/-- The last coordinate `4 : Fin 5` of `piecewiseCode5` is acceptable. -/
theorem isAcceptableCoord_piecewiseCode5 : IsAcceptableCoord piecewiseCode5 4 := by
  rw [piecewiseCode5_eq_range]
  exact (coveringRadius_eq_one_and_acceptable_of_indexed piecewiseWords5 4
    ⟨0, by decide⟩ (by decide)).2

/-- Amalgamated piecewise-constant nonlinear code `PiecewiseAmal_i` of length `5 + 2 * i`. -/
def piecewiseAmalCode (i : ℕ) : Set (Fin (5 + 2 * i) → ZMod 2) :=
  reindexCode (amalgFinEquiv 4 (2 * i))
    (amalgamatedDirectSum piecewiseCode5
      (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2)) (Fin.last 4) 0)

/-- Definitional expansion of `piecewiseAmalCode`. -/
theorem piecewiseAmalCode_def (i : ℕ) :
    piecewiseAmalCode i = reindexCode (amalgFinEquiv 4 (2 * i))
      (amalgamatedDirectSum piecewiseCode5
        (repetitionCode (ZMod 2) (Fin (2 * i + 1)) : Set (Fin (2 * i + 1) → ZMod 2))
        (Fin.last 4) 0) := by rfl

/-- `piecewiseAmalCode i` equals the `8` extended words `extendLastWord i (piecewiseWords5 r)`. -/
theorem piecewiseAmalCode_eq_range (i : ℕ) :
    piecewiseAmalCode i = Set.range (fun r : Fin 8 ↦ extendLastWord i (piecewiseWords5 r)) := by
  rw [piecewiseAmalCode_def, reindexCode_amalgRep_eq_image_extendLastWord,
    piecewiseCode5_eq_range, ← Set.range_comp]; rfl

private lemma piecewiseAmal_bundle (i : ℕ) : AmalgFamilySpec 4 4 i (piecewiseAmalCode i) := by
  have hne : piecewiseCode5.Nonempty := by rw [piecewiseCode5_eq_range]; exact ⟨_, 0, rfl⟩
  exact amalgRep_family_props (c_hat := 4) hne isComplementClosed_piecewiseCode5
    card_piecewiseCode5 coveringRadius_piecewiseCode5 isAcceptableCoord_piecewiseCode5
    ⟨0, zero_notMem_piecewiseCode5, rfl⟩ i

/-- `piecewiseAmalCode i` contains `8` codewords, is complement-closed, and has covering radius
`1 + i`. -/
theorem piecewiseAmalCode_properties (i : ℕ) :
    Nat.card (piecewiseAmalCode i) = 8 ∧ IsComplementClosed (piecewiseAmalCode i) ∧
      coveringRadius (piecewiseAmalCode i) = 1 + i :=
  ⟨(piecewiseAmal_bundle i).1, (piecewiseAmal_bundle i).2.1, (piecewiseAmal_bundle i).2.2.1⟩

/-- Systematic `{±1}`-feasibility of the `PiecewiseAmal_i` pair
`((9 + 2 * i) / (5 + 2 * i), (2 + i) / (5 + 2 * i))` for every `i : ℕ`. -/
theorem isSystematicFeasible_piecewiseAmal (i : ℕ) :
    IsSystematicFeasible pmOneSet ((9 + 2 * (i : ℝ)) / (5 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (5 + 2 * (i : ℝ))) := by
  have h := (piecewiseAmal_bundle i).2.2.2.1; norm_num at h; exact h

/-- Linear-decoding `{±1}`-feasibility of the `PiecewiseAmal_i` pair
`((9 + 2 * i) / (5 + 2 * i), (2 + i) / (5 + 2 * i))` for every `i : ℕ`. -/
theorem isLinearDecFeasible_piecewiseAmal (i : ℕ) :
    IsLinearDecFeasible pmOneSet ((9 + 2 * (i : ℝ)) / (5 + 2 * (i : ℝ)))
      ((2 + (i : ℝ)) / (5 + 2 * (i : ℝ))) := by
  have h := (piecewiseAmal_bundle i).2.2.2.2; norm_num at h; exact h

/-! ### 5. Table 1 Pareto-front systematic `{±1}` feasibility -/

/-- Systematic `{±1}` feasibility of all `17` exact rational `(n / k, l / k)` Pareto-front
pairs listed in Table 1 (`arXiv:2305.06101v2`, Section III.B). -/
theorem table1_pareto_systematic_feasible :
    IsSystematicFeasible pmOneSet 1 (1 / 2) ∧
      IsSystematicFeasible pmOneSet (27 / 23) (11 / 23) ∧
      IsSystematicFeasible pmOneSet (23 / 19) (9 / 19) ∧
      IsSystematicFeasible pmOneSet (5 / 4) (11 / 24) ∧
      IsSystematicFeasible pmOneSet (14 / 11) (5 / 11) ∧
      IsSystematicFeasible pmOneSet (33 / 25) (11 / 25) ∧
      IsSystematicFeasible pmOneSet (31 / 23) (10 / 23) ∧
      IsSystematicFeasible pmOneSet (27 / 19) (8 / 19) ∧
      IsSystematicFeasible pmOneSet (25 / 17) (7 / 17) ∧
      IsSystematicFeasible pmOneSet (23 / 15) (2 / 5) ∧
      IsSystematicFeasible pmOneSet (21 / 13) (5 / 13) ∧
      IsSystematicFeasible pmOneSet (19 / 11) (4 / 11) ∧
      IsSystematicFeasible pmOneSet (17 / 9) (1 / 3) ∧
      IsSystematicFeasible pmOneSet (15 / 7) (2 / 7) ∧
      IsSystematicFeasible pmOneSet 3 (1 / 4) ∧
      IsSystematicFeasible pmOneSet (21 / 5) (1 / 5) ∧
      IsSystematicFeasible pmOneSet (19 / 3) (1 / 6) :=
  ⟨isSystematicFeasible_pmOne_one_half,
    by convert isSystematicFeasible_piecewiseAmal 9 using 1 <;> norm_num,
    by convert isSystematicFeasible_piecewiseAmal 7 using 1 <;> norm_num,
    by convert isSystematicFeasible_nonlinAmal 9 using 1 <;> norm_num,
    by convert isSystematicFeasible_nonlinAmal 8 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 9 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 8 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 6 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 5 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 4 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 3 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 2 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamAmal 1 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamExp 0 using 1 <;> norm_num,
    by convert isSystematicFeasible_hamExp 1 using 1 <;> norm_num,
    by convert isSystematicFeasible_halfSpace (i := 5) (by decide) using 1; norm_num,
    by convert isSystematicFeasible_halfSpace (i := 6) (by decide) using 1; norm_num⟩

end Papers.arxiv_2305_06101
