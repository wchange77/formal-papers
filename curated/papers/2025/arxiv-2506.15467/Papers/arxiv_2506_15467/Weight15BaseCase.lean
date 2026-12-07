module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2506_15467.Weight15Subspaces

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weight-$6$ Classification and Bruhat Cell Sizes in $\mathcal{R}_2(2, 4)$

This module formalizes the base case $m = 4, r = 2$ used in the recursive $1.5\,w_{\min}$ orbit
enumeration for Section 2.2 (`\eqref{eq:formula_15w}`) of Rowshan and Drăgoi, "Towards Weight
Distribution-Aware Polar Codes" (`arXiv:2506.15467v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_15467.skewMatrix4`, `Papers.arxiv_2506_15467.linVec4`,
  `Papers.arxiv_2506_15467.pfaffian4`: quadratic skew-symmetric coefficient matrix, linear-term
  vector, and Pfaffian invariant on `Fin 4 → ZMod 2`.
* `Papers.arxiv_2506_15467.pair_four_mem_and_weight`: degree-$2$ disjoint pairs in `Fin 4`
  yield weight-$6$ codewords in $\mathcal{R}_2(2, 4)$.
* `Papers.arxiv_2506_15467.mem_reedMullerCode_two_four_hammingNorm_six_iff`: exact
  classification of all weight-$6$ codewords of $\mathcal{R}_2(2, 4)$ into the three `LTA(4, 2)`
  orbits of sizes `256`, `128`, and `64` (`448` total).
* `Papers.arxiv_2506_15467.natCard_ltaOrbit_four_pair`: exact orbit size
  `2 ^ (8 - monomialCollisionDegree p' q')` for every disjoint degree-$2$ pair `p', q'` in `Fin 4`.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 2.2, Eq. (2) (`\eqref{eq:formula_15w}`,
  `CodeDesign-ISIT2025.tex`, lines 473–484), citing Drăgoi–Rowshan–Yuan (2024), Definition 8.

## Formalization Notes

None. (This module formalizes the $m = 4, r = 2$ base case; see `Weight15Enumeration.lean`
and `README.md#formalization-notes` §1 for the Eq. (2) ordered-vs.-unordered pair sum discrepancy.)
-/

@[expose] public section

namespace Papers.arxiv_2506_15467

open Finset InformationTheory Matrix TauCeti
open scoped BigOperators

noncomputable section

private abbrev F2Vec (m : ℕ) := Fin m → ZMod 2
private abbrev F2Word (m : ℕ) := F2Vec m → ZMod 2
private lemma zmod_two_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq a with rfl | rfl <;> decide
private lemma zmod_two_add_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  rcases zmod_two_eq a with rfl | rfl <;> rcases zmod_two_eq b with rfl | rfl <;> decide
private lemma zmod_two_two : (2 : ZMod 2) = 0 := rfl
private lemma zmod_two_four : (4 : ZMod 2) = 0 := rfl
private lemma dotProduct_vecMul_eq {m n : ℕ} (x : Fin m → ZMod 2)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (x ᵥ* M) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  simp only [dotProduct, vecMul, mulVec, sum_mul, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Base case $m = 4, r = 2$: Pfaffian, Bruhat cells, and weight-$6$ classification -/

section BaseCaseFour

/-- Skew-symmetric $4 \times 4$ quadratic coefficient matrix of a binary word on `Fin 4`. -/
def skewMatrix4 (Q : (Fin 4 → ZMod 2) → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else monomialCoeff Q {i, j}

/-- Definitional formula for `skewMatrix4`. -/
theorem skewMatrix4_def (Q : (Fin 4 → ZMod 2) → ZMod 2) :
    skewMatrix4 Q = Matrix.of fun i j ↦ if i = j then 0 else monomialCoeff Q {i, j} := (rfl)

/-- Linear-term vector `(monomialCoeff Q {i})` of a binary word `Q` on `Fin 4`. -/
def linVec4 (Q : (Fin 4 → ZMod 2) → ZMod 2) : Fin 4 → ZMod 2 := fun i ↦ monomialCoeff Q {i}

/-- Definitional formula for `linVec4`. -/
theorem linVec4_def (Q : (Fin 4 → ZMod 2) → ZMod 2) :
    linVec4 Q = fun i ↦ monomialCoeff Q {i} := (rfl)

/-- Pfaffian of the quadratic part `skewMatrix4 Q` of a binary word on `Fin 4`. -/
def pfaffian4 (Q : (Fin 4 → ZMod 2) → ZMod 2) : ZMod 2 :=
  let M := skewMatrix4 Q
  M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- Definitional formula for `pfaffian4`. -/
theorem pfaffian4_def (Q : (Fin 4 → ZMod 2) → ZMod 2) :
    pfaffian4 Q =
      skewMatrix4 Q 0 1 * skewMatrix4 Q 2 3 + skewMatrix4 Q 0 2 * skewMatrix4 Q 1 3 +
        skewMatrix4 Q 0 3 * skewMatrix4 Q 1 2 := (rfl)

private def pfaffian4Mat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : ZMod 2 :=
  M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2
private def polar4 (Q : F2Word 4) (y z : F2Vec 4) : ZMod 2 := Q 0 + Q y + Q z + Q (y + z)
private abbrev wordFour0 : F2Word 4 := monomialEval {0, 1} + monomialEval {2, 3}
private abbrev wordFour1 : F2Word 4 := monomialEval {0, 2} + monomialEval {1, 3}
private abbrev wordFour2 : F2Word 4 := monomialEval {0, 3} + monomialEval {1, 2}
private def skMat4 (a01 a02 a03 a12 a13 a23 : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 1 | 1, 0 => a01 | 0, 2 | 2, 0 => a02 | 0, 3 | 3, 0 => a03
  | 1, 2 | 2, 1 => a12 | 1, 3 | 3, 1 => a13 | 2, 3 | 3, 2 => a23 | _, _ => 0
private def utMat4 (a01 a02 a03 a12 a13 a23 : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
  | 1, 2 => a12 | 1, 3 => a13 | 2, 3 => a23 | i, j => if i = j then 1 else 0
private lemma utMat4_tri (a01 a02 a03 a12 a13 a23 : ZMod 2) :
    (∀ i j : Fin 4, j < i → utMat4 a01 a02 a03 a12 a13 a23 i j = 0) ∧
      (∀ i : Fin 4, utMat4 a01 a02 a03 a12 a13 a23 i i = 1) :=
  ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp at hji <;> rfl,
   fun i ↦ by fin_cases i <;> rfl⟩
private lemma matrix4_eq_skMat4 {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) :
    M = skMat4 (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [skMat4, Matrix.of_apply] <;>
    first | exact hd _ | exact hs _ _ | rfl
private lemma skewMatrix4_diag (Q : F2Word 4) (i : Fin 4) : skewMatrix4 Q i i = 0 := by
  simp [skewMatrix4]
private lemma skewMatrix4_symm (Q : F2Word 4) (i j : Fin 4) :
    skewMatrix4 Q i j = skewMatrix4 Q j i := by
  simp only [skewMatrix4, Matrix.of_apply, eq_comm, pair_comm]
private lemma skewMatrix4_add (Q₁ Q₂ : F2Word 4) :
    skewMatrix4 (Q₁ + Q₂) = skewMatrix4 Q₁ + skewMatrix4 Q₂ := by
  ext i j; simp only [skewMatrix4, Matrix.of_apply, Matrix.add_apply, monomialCoeff_add]
  split_ifs <;> simp
private lemma skewMatrix4_smul (a : ZMod 2) (Q : F2Word 4) :
    skewMatrix4 (a • Q) = a • skewMatrix4 Q := by
  ext i j; simp only [skewMatrix4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    monomialCoeff_smul]; split_ifs <;> simp
private lemma polar4_add (Q₁ Q₂ : F2Word 4) (y z : F2Vec 4) :
    polar4 (Q₁ + Q₂) y z = polar4 Q₁ y z + polar4 Q₂ y z := by
  simp only [polar4, Pi.add_apply]; ring
private lemma polar4_smul (a : ZMod 2) (Q : F2Word 4) (y z : F2Vec 4) :
    polar4 (a • Q) y z = a * polar4 Q y z := by
  simp only [polar4, Pi.smul_apply, smul_eq_mul]; ring
private lemma skewMatrix4_monomialEval_le_one {S : Finset (Fin 4)} (hS : S.card ≤ 1) :
    skewMatrix4 (monomialEval S) = 0 := by
  ext i j; simp only [skewMatrix4, Matrix.of_apply, Matrix.zero_apply]; split_ifs with hij
  · rfl
  · rw [monomialCoeff_monomialEval, ite_eq_right]; intro heq
    have h2 : ({i, j} : Finset (Fin 4)).card = 2 := card_pair hij; rw [← heq] at h2; omega
private lemma skewMatrix4_monomialEval_pair {a b : Fin 4} (hab : a ≠ b) (i j : Fin 4) :
    skewMatrix4 (monomialEval {a, b}) i j =
      (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0) := by
  have hiff : ({a, b} : Finset (Fin 4)) = {i, j} ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
    simp only [Finset.ext_iff, mem_insert, mem_singleton]; exact ⟨fun h ↦ by
      rcases (h a).mp (Or.inl rfl) with rfl | rfl
      · exact Or.inl ⟨rfl, (((h b).mp (Or.inr rfl)).resolve_left hab.symm).symm⟩
      · exact Or.inr ⟨(((h b).mp (Or.inr rfl)).resolve_right hab.symm).symm, rfl⟩,
      by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> tauto⟩
  simp only [skewMatrix4, Matrix.of_apply, monomialCoeff_monomialEval]
  by_cases hij : i = j
  · subst hij; simp [show ¬ (i = a ∧ i = b) from fun h ↦ hab (h.1.symm.trans h.2),
      show ¬ (i = b ∧ i = a) from fun h ↦ hab (h.2.symm.trans h.1)]
  · simp only [hij, ↓reduceIte, hiff]
    by_cases h1 : i = a ∧ j = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hab, hab.symm]
    · by_cases h2 : i = b ∧ j = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hab, hab.symm]
      · simp [h1, h2]
private lemma polar4_aglFuncRep {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    (σ : affineGeneralLinearGroup 4 (ZMod 2)) (y z : F2Vec 4) :
    polar4 (aglFuncRep (ZMod 2) 4 σ Q) y z =
      (y ᵥ* (aglLinearPartHom σ).val) ⬝ᵥ (skewMatrix4 Q *ᵥ (z ᵥ* (aglLinearPartHom σ).val)) := by
  let B := (aglLinearPartHom σ).val; let y' := y ᵥ* B; let z' := z ᵥ* B
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← monomialCode_filter_card_le_eq_reedMullerCode 4 2,
    monomialCode_def] at hQ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨S, hS, rfl⟩
    rcases Nat.lt_or_eq_of_le (mem_filter.mp (mem_coe.mp hS)).2 with hlt | hc
    · rw [skewMatrix4_monomialEval_le_one (Nat.lt_succ_iff.mp hlt), zero_mulVec, dotProduct_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · rw [card_eq_zero.mp h0]
        simp only [polar4, aglFuncRep_apply, monomialEval_empty, Pi.one_apply]; decide
      · rcases card_eq_one.mp h1 with ⟨a, rfl⟩
        simp only [polar4, aglFuncRep_apply, aglActVec_def, Matrix.zero_vecMul, zero_add,
          Matrix.add_vecMul, monomialEval_apply, prod_singleton, Pi.add_apply]
        ring_nf; simp [zmod_two_two, zmod_two_four]
    · rcases card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
      have hp : polar4 (aglFuncRep (ZMod 2) 4 σ (monomialEval {a, b})) y z =
          y' a * z' b + y' b * z' a := by
        simp only [polar4, aglFuncRep_apply, aglActVec_def, Matrix.zero_vecMul, zero_add,
          Matrix.add_vecMul, monomialEval_apply, prod_pair hab, Pi.add_apply]
        ring_nf; simp [zmod_two_two, zmod_two_four]; rfl
      have hs (u v x : Fin 4) : (∑ x₁ : Fin 4, (if x = u ∧ x₁ = v then 1 else 0) * z' x₁) =
          if x = u then z' v else 0 := by
        by_cases hxu : x = u <;> [subst hxu; simp [hxu]]; simp [sum_ite_eq']
      rw [hp]; change y' a * z' b + y' b * z' a = y' ⬝ᵥ (skewMatrix4 (monomialEval {a, b}) *ᵥ z')
      rw [dotProduct]; simp_rw [mulVec, dotProduct, skewMatrix4_monomialEval_pair hab,
        add_mul, sum_add_distrib, hs a b, hs b a, mul_add, sum_add_distrib]; simp [sum_ite_eq']
  · simp [polar4, skewMatrix4, monomialCoeff_zero, Matrix.mulVec, dotProduct]
  · intro Q₁ Q₂ _ _ h1 h2
    rw [map_add, polar4_add, h1, h2, skewMatrix4_add, add_mulVec, dotProduct_add]
  · intro a Q₁ _ h1
    rw [map_smul, polar4_smul, h1, skewMatrix4_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
private lemma single_dot_single {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (i j : Fin 4) :
    Pi.single i (1 : ZMod 2) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]
private lemma skewMatrix4_aglFuncRep {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    (σ : affineGeneralLinearGroup 4 (ZMod 2)) :
    skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q) =
      (aglLinearPartHom σ).val * skewMatrix4 Q * (aglLinearPartHom σ).valᵀ := by
  let B := (aglLinearPartHom σ).val; have hQσ := aglFuncRep_mem_reedMullerCode (ZMod 2) σ hQ
  have h1 (y z : F2Vec 4) : polar4 (aglFuncRep (ZMod 2) 4 σ Q) y z =
      y ⬝ᵥ (skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q) *ᵥ z) := by
    simpa [map_one, Units.val_one, Matrix.vecMul_one] using polar4_aglFuncRep hQσ 1 y z
  have hquad (y z : F2Vec 4) : y ⬝ᵥ (skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q) *ᵥ z) =
      y ⬝ᵥ ((B * skewMatrix4 Q * Bᵀ) *ᵥ z) := by
    rw [← h1 y z, polar4_aglFuncRep hQ σ y z, dotProduct_vecMul_eq,
      show z ᵥ* B = Bᵀ *ᵥ z from funext fun _ ↦ by simp [vecMul, mulVec, dotProduct, mul_comm],
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext i j; by_cases hij : i = j
  · subst hij; rw [skewMatrix4_diag]; have hp := hquad (Pi.single i 1) (Pi.single i 1)
    have hp0 : polar4 (aglFuncRep (ZMod 2) 4 σ Q) (Pi.single i 1) (Pi.single i 1) = 0 := by
      simp only [polar4, show (Pi.single i (1 : ZMod 2) : F2Vec 4) + Pi.single i 1 = 0 from
        funext fun _ ↦ zmod_two_add_self _]; ring_nf; simp [zmod_two_two]
    rwa [← h1, hp0, single_dot_single] at hp
  · simpa [single_dot_single] using hquad (Pi.single i 1) (Pi.single j 1)
private lemma det_eq_pfaffian4Mat (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i) : M.det = pfaffian4Mat M := by
  rw [matrix4_eq_skMat4 hd hs]; exact (by decide : ∀ a b c d e f : ZMod 2,
    (skMat4 a b c d e f).det = pfaffian4Mat (skMat4 a b c d e f)) _ _ _ _ _ _
private lemma pfaffian4_aglFuncRep {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    (σ : affineGeneralLinearGroup 4 (ZMod 2)) :
    pfaffian4 (aglFuncRep (ZMod 2) 4 σ Q) = pfaffian4 Q := by
  let B := (aglLinearPartHom σ).val
  have hBdet : B.det = 1 := (zmod_two_eq B.det).resolve_left fun h0 ↦ by
    have hmul : B.det * (aglLinearPartHom σ⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        Matrix.det_one]
    simp [h0] at hmul
  change pfaffian4Mat (skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q)) = pfaffian4Mat (skewMatrix4 Q)
  rw [← det_eq_pfaffian4Mat _ (skewMatrix4_diag _) (skewMatrix4_symm _),
    ← det_eq_pfaffian4Mat _ (skewMatrix4_diag _) (skewMatrix4_symm _),
    skewMatrix4_aglFuncRep hQ σ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hBdet]; simp
private lemma linVec4_eq_eval (Q : F2Word 4) (i : Fin 4) :
    linVec4 Q i = Q 0 + Q (Pi.single i 1) := by
  classical
  have hS : (coordZeroFlat (univ \ {i}) : Set (F2Vec 4)) =
      (({0, Pi.single i 1} : Finset (F2Vec 4)) : Set (F2Vec 4)) := by
    ext x; simp only [SetLike.mem_coe, mem_coordZeroFlat_iff, mem_sdiff, mem_univ, true_and,
      mem_insert, mem_singleton]
    exact ⟨fun hx ↦ (zmod_two_eq (x i)).elim
      (fun h0 ↦ Or.inl (funext fun j ↦ if hj : j = i then hj ▸ h0 else hx j hj))
      (fun h1 ↦ Or.inr (funext fun j ↦ if hj : j = i then by simp [hj, h1]
        else by simp [Pi.single_eq_of_ne hj, hx j hj])),
      fun h j hj ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1, Pi.single_eq_of_ne hj])⟩
  change Q ⬝ᵥ flatIndicator (ZMod 2) (coordZeroFlat (univ \ {i}) : Set (F2Vec 4)) = _
  rw [hS]; simp only [dotProduct, flatIndicator_apply, Finset.mem_coe, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_pair fun h ↦ by simpa using congrFun h i
private lemma linVec4_aglFuncRep {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    (σ : affineGeneralLinearGroup 4 (ZMod 2)) :
    linVec4 (aglFuncRep (ZMod 2) 4 σ Q) =
      linVec4 (aglFuncRep (ZMod 2) 4 (glToAGLHom (aglLinearPartHom σ)) Q) +
        (aglLinearPartHom σ).val *ᵥ (skewMatrix4 Q *ᵥ aglTranslationVec σ) := by
  let B := (aglLinearPartHom σ).val; let ε := aglTranslationVec σ
  ext i; rw [Pi.add_apply, linVec4_eq_eval, linVec4_eq_eval]
  have hrow : (Pi.single i (1 : ZMod 2)) ᵥ* B = B i := funext fun _ ↦ by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have h1 := polar4_aglFuncRep hQ 1 (B i) ε
  rw [map_one, one_apply_eq_self, map_one, Units.val_one, Matrix.vecMul_one,
    Matrix.vecMul_one] at h1
  simp only [aglFuncRep_apply, aglActVec_def, aglLinearPartHom_glToAGLHom,
    aglTranslationVec_glToAGLHom, Matrix.zero_vecMul, zero_add, add_zero]
  rw [hrow, show (B *ᵥ (skewMatrix4 Q *ᵥ ε)) i = B i ⬝ᵥ (skewMatrix4 Q *ᵥ ε) from rfl, ← h1,
    polar4]; ring_nf; rw [zmod_two_two]; ring
private lemma hammingNorm_add_one_eq (Q : F2Word 4) : hammingNorm Q + hammingNorm (Q + 1) = 16 := by
  have hc : (univ.filter fun x : F2Vec 4 ↦ (Q + 1) x ≠ 0) =
      (univ.filter fun x : F2Vec 4 ↦ Q x ≠ 0)ᶜ := by
    ext x; rcases zmod_two_eq (Q x) with h | h <;> simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
  rw [hammingNorm, hammingNorm, hc]
  simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using
    card_add_card_compl (univ.filter fun x : F2Vec 4 ↦ Q x ≠ 0)
private lemma eq_of_skewMatrix4_eq_of_linVec4_eq {Q₁ Q₂ : F2Word 4}
    (hQ₁ : Q₁ ∈ reedMullerCode (ZMod 2) 2 4) (hQ₂ : Q₂ ∈ reedMullerCode (ZMod 2) 2 4)
    (hm : skewMatrix4 Q₁ = skewMatrix4 Q₂) (hl : linVec4 Q₁ = linVec4 Q₂)
    (hw₁ : hammingNorm Q₁ = 6) (hw₂ : hammingNorm Q₂ = 6) : Q₁ = Q₂ := by
  let D := Q₁ + Q₂; have hD : D ∈ reedMullerCode (ZMod 2) 2 4 := add_mem hQ₁ hQ₂
  have hzero : ∀ S : Finset (Fin 4), S ≠ ∅ → monomialCoeff D S = 0 := fun S hSne ↦ by
    by_cases hnz : monomialCoeff D S = 0; · exact hnz
    have hcard := (mem_reedMullerCode_iff_monomialCoeff (r := 2)).mp hD S hnz
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · rcases card_eq_one.mp h1 with ⟨i, rfl⟩
      rw [monomialCoeff_add, show monomialCoeff Q₁ {i} = monomialCoeff Q₂ {i} from congrFun hl i,
        zmod_two_add_self]
    · rcases card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
      have hmab := congrFun (congrFun hm a) b
      simp only [skewMatrix4, Matrix.of_apply, hab, ↓reduceIte] at hmab
      rw [monomialCoeff_add, hmab, zmod_two_add_self]
  have hconst : D = fun _ ↦ monomialCoeff D ∅ := by
    conv_lhs => rw [eq_sum_monomialCoeff_smul D]
    rw [Finset.sum_eq_single ∅ (fun S _ hS ↦ by simp [hzero S hS]) (by simp)]
    ext; simp [monomialEval_empty]
  rcases zmod_two_eq (monomialCoeff D ∅) with hc | hc
  · ext x; exact ((zmod_two_add_zero_iff _ _).mp (hc ▸ congrFun hconst x)).symm
  · have hQ2 : Q₂ = Q₁ + 1 := funext fun x ↦ (by decide : ∀ a b : ZMod 2, a + b = 1 → b = a + 1)
      (Q₁ x) (Q₂ x) (by simpa [D, hc] using congrFun hconst x)
    have hsum := hammingNorm_add_one_eq Q₁; rw [← hQ2, hw₁, hw₂] at hsum; omega
private lemma pfaffian4_eq_one_of_hammingNorm_six {Q : F2Word 4}
    (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4) (hw : hammingNorm Q = 6) : pfaffian4 Q = 1 := by
  classical by_contra hne
  have hdet : (skewMatrix4 Q).det = 0 := by
    rw [det_eq_pfaffian4Mat _ (skewMatrix4_diag Q) (skewMatrix4_symm Q)]
    exact (zmod_two_eq _).resolve_right hne
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpol : ∀ x, Q (x + v) = Q x + Q v + Q 0 := fun x ↦ by
    have h1 := polar4_aglFuncRep hQ 1 x v
    rw [map_one, one_apply_eq_self, map_one, Units.val_one, Matrix.vecMul_one,
      Matrix.vecMul_one, hv, dotProduct_zero] at h1
    rw [show Q (x + v) = Q (x + v) + polar4 Q x v by rw [h1, add_zero], polar4]
    ring_nf; rw [zmod_two_two]; ring
  by_cases hqv : Q v = Q 0
  · have hv_mem : v ∈ transStabSubmodule Q := fun x ↦ by
      rw [hpol x, hqv]; ring_nf; rw [zmod_two_two]; ring
    obtain ⟨_, _, L₁, L₂, _, hdim₁, _, hdim₂, ⟨p₀, hp₀⟩, hdimK, hQflat⟩ :=
      (mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff (r := 2) (m := 4)
        (by omega) (by omega) Q).mp ⟨hQ, by omega⟩
    have hbot : transStabSubmodule Q = ⊥ := Submodule.finrank_eq_zero.mp (by
      rw [hQflat, transStabSubmodule_flatPair (r := 2) (m := 4) (by omega) hdim₁ hdim₂ ⟨p₀, hp₀⟩
        hdimK, ← dir_inf_eq hp₀, hdimK])
    exact hv_ne (by rwa [hbot] at hv_mem)
  · have hqv1 : Q v + Q 0 = 1 := by
      rcases zmod_two_eq (Q v) with h1 | h1 <;> rcases zmod_two_eq (Q 0) with h2 | h2 <;> simp_all
    have hsh : hammingNorm (Q + 1) = hammingNorm Q := by
      rw [show Q + 1 = fun x ↦ Q (x + v) from funext fun x ↦ by simp [hpol x, add_assoc, hqv1]]
      let e : F2Vec 4 ≃ F2Vec 4 := ⟨(· + v), (· + v),
        fun _ ↦ funext fun _ ↦ by simp [add_assoc, zmod_two_add_self],
        fun _ ↦ funext fun _ ↦ by simp [add_assoc, zmod_two_add_self]⟩
      simp only [hammingNorm, card_filter]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hsum := hammingNorm_add_one_eq Q; rw [hsh, hw] at hsum; omega
/-- Sum of `monomialEval p` and `monomialEval q` for disjoint `2`-sets `p, q ⊆ Fin 4` lies in
`reedMullerCode (ZMod 2) 2 4` and has Hamming weight `6`. -/
theorem pair_four_mem_and_weight {p q : Finset (Fin 4)} (hp : p.card = 2)
    (hq : q.card = 2) (hd : Disjoint p q) :
    (monomialEval p + monomialEval q) ∈ reedMullerCode (ZMod 2) 2 4 ∧
      hammingNorm (monomialEval p + monomialEval q) = 6 :=
  have h := pair_mem_and_two_mul_wt (r := 2) (by omega) hp hq
    (by rw [disjoint_iff_inter_eq_empty.mp hd]; decide)
  ⟨h.1, by have h2 := h.2; rw [show 2 ^ (4 - 2) = 4 from rfl] at h2; omega⟩
private lemma wf0_mem : wordFour0 ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm wordFour0 = 6 :=
  pair_four_mem_and_weight (by decide) (by decide) (by decide)
private lemma wf1_mem : wordFour1 ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm wordFour1 = 6 :=
  pair_four_mem_and_weight (by decide) (by decide) (by decide)
private lemma wf2_mem : wordFour2 ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm wordFour2 = 6 :=
  pair_four_mem_and_weight (by decide) (by decide) (by decide)
private lemma skewMatrix4_wordFour_eq :
    skewMatrix4 wordFour0 = skMat4 1 0 0 0 0 1 ∧ skewMatrix4 wordFour1 = skMat4 0 1 0 0 1 0 ∧
      skewMatrix4 wordFour2 = skMat4 0 0 1 1 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> { ext i j; simp only [skewMatrix4, Matrix.of_apply, monomialCoeff_add,
    monomialCoeff_monomialEval]; fin_cases i <;> fin_cases j <;> decide }
private noncomputable def liftBruhat (Q₀ : F2Word 4) (mat : GL (Fin 4) (ZMod 2)) (v : F2Vec 4) :
    {σ : affineGeneralLinearGroup 4 (ZMod 2) // aglLinearPartHom σ = mat ∧
      aglTranslationVec σ = skewMatrix4 Q₀ *ᵥ (mat⁻¹.val *ᵥ
        (v + linVec4 (aglFuncRep (ZMod 2) 4 (glToAGLHom mat) Q₀)))} :=
  ⟨glToAGLHom mat * aglPureTranslation (skewMatrix4 Q₀ *ᵥ (mat⁻¹.val *ᵥ
    (v + linVec4 (aglFuncRep (ZMod 2) 4 (glToAGLHom mat) Q₀)))),
    by simp [map_mul], by simp [aglTranslationVec_mul]⟩
private lemma liftBruhat_spec {Q₀ : F2Word 4} (hQ₀ : Q₀ ∈ reedMullerCode (ZMod 2) 2 4)
    (hJsq : skewMatrix4 Q₀ * skewMatrix4 Q₀ = 1) (mat : GL (Fin 4) (ZMod 2))
    (hlta : glToAGLHom mat ∈ lowerTriangularAffineSubgroup 4) (v : F2Vec 4) :
    let σ := (liftBruhat Q₀ mat v).1
    σ ∈ lowerTriangularAffineSubgroup 4 ∧
      skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q₀) = mat.val * skewMatrix4 Q₀ * mat.valᵀ ∧
      linVec4 (aglFuncRep (ZMod 2) 4 σ Q₀) = v := by
  let σ := (liftBruhat Q₀ mat v).1
  refine ⟨mul_mem hlta (mem_lowerTriangularAffineSubgroup_iff.mpr
      ⟨fun i j hij ↦ by simp [Units.val_one, hij.ne'], fun _ ↦ by simp⟩),
    by rw [skewMatrix4_aglFuncRep hQ₀ σ, (liftBruhat Q₀ mat v).2.1], ?_⟩
  rw [linVec4_aglFuncRep hQ₀ σ, (liftBruhat Q₀ mat v).2.1, (liftBruhat Q₀ mat v).2.2]
  change linVec4 (aglFuncRep (ZMod 2) 4 (glToAGLHom mat) Q₀) + mat.val *ᵥ (skewMatrix4 Q₀ *ᵥ
    (skewMatrix4 Q₀ *ᵥ (mat⁻¹.val *ᵥ (v + linVec4 (aglFuncRep (ZMod 2) 4
      (glToAGLHom mat) Q₀))))) = v
  rw [mulVec_mulVec _ (skewMatrix4 Q₀) _, hJsq, one_mulVec, mulVec_mulVec _ mat.val _,
    mat.mul_inv, one_mulVec]
  ext i; simp only [Pi.add_apply]; ring_nf; rw [zmod_two_two]; ring
private lemma natCard_bruhat_aux {k : ℕ} (Q₀ : F2Word 4) (hQ₀ : Q₀ ∈ reedMullerCode (ZMod 2) 2 4)
    (hw₀ : hammingNorm Q₀ = 6) (M₀ : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM₀ : skewMatrix4 Q₀ = M₀) (hJsq : M₀ * M₀ = 1)
    (mat : (Fin k → ZMod 2) → Matrix (Fin 4) (Fin 4) (ZMod 2))
    (h0 : ∀ a i j, j < i → mat a i j = 0) (h1 : ∀ a i, mat a i i = 1)
    (extr : Matrix (Fin 4) (Fin 4) (ZMod 2) → Fin k → ZMod 2)
    (h_extr : ∀ a, extr (mat a * M₀ * (mat a)ᵀ) = a)
    (h_rec : ∀ Q ∈ ltaOrbit Q₀,
      mat (extr (skewMatrix4 Q)) * M₀ * (mat (extr (skewMatrix4 Q)))ᵀ = skewMatrix4 Q) :
    Nat.card (ltaOrbit Q₀) = 2 ^ (k + 4) := by
  classical have hJsq' : skewMatrix4 Q₀ * skewMatrix4 Q₀ = 1 := by rw [hM₀, hJsq]
  let e : (Fin k → ZMod 2) × F2Vec 4 ≃ ltaOrbit Q₀ :=
    { toFun := fun ⟨a, v⟩ ↦ let gl := upperTriangularGL (mat a) (h0 a) (h1 a)
        ⟨aglFuncRep (ZMod 2) 4 (liftBruhat Q₀ gl v).1 Q₀, mem_ltaOrbit_iff.mpr
          ⟨_, (liftBruhat_spec hQ₀ hJsq' gl (upperTriangularGL_mem_lta _ _ _) v).1, rfl⟩⟩
      invFun := fun Q ↦ (extr (skewMatrix4 Q.1), linVec4 Q.1)
      left_inv := fun ⟨a, v⟩ ↦ by
        have hs := liftBruhat_spec hQ₀ hJsq' (upperTriangularGL (mat a) (h0 a) (h1 a))
          (upperTriangularGL_mem_lta _ _ _) v
        exact Prod.ext (by dsimp only; rw [hs.2.1, upperTriangularGL_val, hM₀, h_extr a]) hs.2.2
      right_inv := fun ⟨Q, hQ⟩ ↦ Subtype.ext <| by
        let gl := upperTriangularGL (mat (extr (skewMatrix4 Q))) (h0 _) (h1 _)
        have hs := liftBruhat_spec hQ₀ hJsq' gl (upperTriangularGL_mem_lta _ _ _) (linVec4 Q)
        have hQ_m : Q ∈ reedMullerCode (ZMod 2) 2 4 := by
          rcases mem_ltaOrbit_iff.mp hQ with ⟨τ, _, rfl⟩
          exact aglFuncRep_mem_reedMullerCode _ τ hQ₀
        exact eq_of_skewMatrix4_eq_of_linVec4_eq (aglFuncRep_mem_reedMullerCode _ _ hQ₀) hQ_m
          (hs.2.1.trans (by rw [upperTriangularGL_val, hM₀]; exact h_rec Q hQ)) hs.2.2
          ((hammingNorm_eq_of_mem_ltaOrbit (mem_ltaOrbit_iff.mpr ⟨_, hs.1, rfl⟩)).trans hw₀)
          ((hammingNorm_eq_of_mem_ltaOrbit hQ).trans hw₀) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_add]
private lemma bruhat_mul_J0 {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (hpf : pfaffian4Mat M = 1) (h23 : M 2 3 = 1) :
    utMat4 0 (M 0 3) (M 0 2) (M 1 3) (M 1 2) 0 * skewMatrix4 wordFour0 *
      (utMat4 0 (M 0 3) (M 0 2) (M 1 3) (M 1 2) 0)ᵀ = M := by
  rw [skewMatrix4_wordFour_eq.1]
  conv_rhs => rw [matrix4_eq_skMat4 hd hs]
  rw [matrix4_eq_skMat4 hd hs] at hpf
  exact (by decide : ∀ a b c d e f : ZMod 2, pfaffian4Mat (skMat4 a b c d e f) = 1 → f = 1 →
    utMat4 0 c b e d 0 * skMat4 1 0 0 0 0 1 * (utMat4 0 c b e d 0)ᵀ = skMat4 a b c d e f)
    (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) hpf h23
private lemma bruhat_mul_J1 {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (hpf : pfaffian4Mat M = 1) (h23 : M 2 3 = 0) (h13 : M 1 3 = 1) :
    utMat4 (M 0 3) 0 0 (M 0 1) 0 (M 1 2) * skewMatrix4 wordFour1 *
      (utMat4 (M 0 3) 0 0 (M 0 1) 0 (M 1 2))ᵀ = M := by
  rw [skewMatrix4_wordFour_eq.2.1]
  conv_rhs => rw [matrix4_eq_skMat4 hd hs]
  rw [matrix4_eq_skMat4 hd hs] at hpf
  exact (by decide : ∀ a b c d e f : ZMod 2, pfaffian4Mat (skMat4 a b c d e f) = 1 → f = 0 → e = 1 →
    utMat4 c 0 0 a 0 d * skMat4 0 1 0 0 1 0 * (utMat4 c 0 0 a 0 d)ᵀ = skMat4 a b c d e f)
    (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) hpf h23 h13
private lemma bruhat_mul_J2 {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (hpf : pfaffian4Mat M = 1) (h23 : M 2 3 = 0) (h13 : M 1 3 = 0) :
    utMat4 0 0 0 0 (M 0 1) (M 0 2) * skewMatrix4 wordFour2 *
      (utMat4 0 0 0 0 (M 0 1) (M 0 2))ᵀ = M := by
  rw [skewMatrix4_wordFour_eq.2.2]
  conv_rhs => rw [matrix4_eq_skMat4 hd hs]
  rw [matrix4_eq_skMat4 hd hs] at hpf
  exact (by decide : ∀ a b c d e f : ZMod 2, pfaffian4Mat (skMat4 a b c d e f) = 1 → f = 0 → e = 0 →
    utMat4 0 0 0 0 a b * skMat4 0 0 1 1 0 0 * (utMat4 0 0 0 0 a b)ᵀ = skMat4 a b c d e f)
    (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) hpf h23 h13
private lemma lta_skew_23 {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    {σ : affineGeneralLinearGroup 4 (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup 4) :
    skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q) 2 3 = skewMatrix4 Q 2 3 := by
  obtain ⟨hB0, hB1⟩ := mem_lowerTriangularAffineSubgroup_iff.mp hσ; rw [skewMatrix4_aglFuncRep hQ σ]
  have h02 := hB0 2 0 (by decide); have h12 := hB0 2 1 (by decide)
  have h03 := hB0 3 0 (by decide); have h13 := hB0 3 1 (by decide)
  have h23 := hB0 3 2 (by decide)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    h02, h12, h03, h13, h23, hB1 2, hB1 3, skewMatrix4_diag, zero_mul, mul_zero, zero_add,
    add_zero, one_mul, mul_one]
private lemma lta_skew_13 {Q : F2Word 4} (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4)
    {σ : affineGeneralLinearGroup 4 (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup 4)
    (h23 : skewMatrix4 Q 2 3 = 0) :
    skewMatrix4 (aglFuncRep (ZMod 2) 4 σ Q) 1 3 = skewMatrix4 Q 1 3 := by
  obtain ⟨hB0, hB1⟩ := mem_lowerTriangularAffineSubgroup_iff.mp hσ; rw [skewMatrix4_aglFuncRep hQ σ]
  have h01 := hB0 1 0 (by decide); have h03 := hB0 3 0 (by decide)
  have h13 := hB0 3 1 (by decide); have h23' := hB0 3 2 (by decide)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    h01, h03, h13, h23', hB1 1, hB1 3, h23, skewMatrix4_diag, zero_mul, mul_zero, zero_add,
    add_zero, one_mul, mul_one]
private lemma mem_ltaOrbit_of_bruhat {Q Q₀ : F2Word 4}
    (hQ : Q ∈ reedMullerCode (ZMod 2) 2 4) (hw : hammingNorm Q = 6)
    (hQ₀ : Q₀ ∈ reedMullerCode (ZMod 2) 2 4) (hw₀ : hammingNorm Q₀ = 6)
    (hJsq : skewMatrix4 Q₀ * skewMatrix4 Q₀ = 1)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h0 : ∀ i j, j < i → M i j = 0) (h1 : ∀ i, M i i = 1)
    (hM : M * skewMatrix4 Q₀ * Mᵀ = skewMatrix4 Q) : Q ∈ ltaOrbit Q₀ := by
  have hs := liftBruhat_spec hQ₀ hJsq (upperTriangularGL M h0 h1) (upperTriangularGL_mem_lta _ _ _)
    (linVec4 Q)
  refine mem_ltaOrbit_iff.mpr ⟨_, hs.1, eq_of_skewMatrix4_eq_of_linVec4_eq
    (aglFuncRep_mem_reedMullerCode _ _ hQ₀) hQ
    (hs.2.1.trans (by simp only [upperTriangularGL_val, hM])) hs.2.2
    ((hammingNorm_eq_of_mem_ltaOrbit (mem_ltaOrbit_iff.mpr ⟨_, hs.1, rfl⟩)).trans hw₀) hw⟩

/-- Exact classification of weight-$6$ codewords in $\mathcal{R}_2(2, 4)$ into the three
`LTA(4, 2)` orbits of sizes `256`, `128`, and `64`. -/
theorem mem_reedMullerCode_two_four_hammingNorm_six_iff (Q : (Fin 4 → ZMod 2) → ZMod 2) :
    (Q ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm Q = 6) ↔
      Q ∈ ltaOrbit (monomialEval {0, 1} + monomialEval {2, 3}) ∨
      Q ∈ ltaOrbit (monomialEval {0, 2} + monomialEval {1, 3}) ∨
      Q ∈ ltaOrbit (monomialEval {0, 3} + monomialEval {1, 2}) := by
  have ofOrb (Q₀ : F2Word 4) (hQ₀ : Q₀ ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm Q₀ = 6)
      (h : Q ∈ ltaOrbit Q₀) : Q ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm Q = 6 := by
    rcases mem_ltaOrbit_iff.mp h with ⟨σ, hσ, rfl⟩
    exact ⟨aglFuncRep_mem_reedMullerCode _ σ hQ₀.1,
      (hammingNorm_eq_of_mem_ltaOrbit (mem_ltaOrbit_iff.mpr ⟨σ, hσ, rfl⟩)).trans hQ₀.2⟩
  refine ⟨fun ⟨hQ, hw⟩ ↦ ?_, fun h ↦ h.elim (ofOrb _ wf0_mem)
    fun h' ↦ h'.elim (ofOrb _ wf1_mem) (ofOrb _ wf2_mem)⟩
  have hpf := pfaffian4_eq_one_of_hammingNorm_six hQ hw
  by_cases h23 : skewMatrix4 Q 2 3 = 1
  · exact Or.inl (mem_ltaOrbit_of_bruhat hQ hw wf0_mem.1 wf0_mem.2
      (by rw [skewMatrix4_wordFour_eq.1]; decide) _ (utMat4_tri _ _ _ _ _ _).1
      (utMat4_tri _ _ _ _ _ _).2 (bruhat_mul_J0 (skewMatrix4_diag Q) (skewMatrix4_symm Q) hpf h23))
  · have h23_0 := (zmod_two_eq _).resolve_right h23
    by_cases h13 : skewMatrix4 Q 1 3 = 1
    · exact Or.inr (Or.inl (mem_ltaOrbit_of_bruhat hQ hw wf1_mem.1 wf1_mem.2
        (by rw [skewMatrix4_wordFour_eq.2.1]; decide) _ (utMat4_tri _ _ _ _ _ _).1
        (utMat4_tri _ _ _ _ _ _).2 (bruhat_mul_J1 (skewMatrix4_diag Q) (skewMatrix4_symm Q)
          hpf h23_0 h13)))
    · exact Or.inr (Or.inr (mem_ltaOrbit_of_bruhat hQ hw wf2_mem.1 wf2_mem.2
        (by rw [skewMatrix4_wordFour_eq.2.2]; decide) _ (utMat4_tri _ _ _ _ _ _).1
        (utMat4_tri _ _ _ _ _ _).2 (bruhat_mul_J2 (skewMatrix4_diag Q) (skewMatrix4_symm Q)
          hpf h23_0 ((zmod_two_eq _).resolve_right h13))))
private lemma pfaffian4Mat_lta {Q₀ Q : F2Word 4} (hQ₀ : Q₀ ∈ reedMullerCode (ZMod 2) 2 4)
    (hpf₀ : pfaffian4Mat (skewMatrix4 Q₀) = 1) (hQ : Q ∈ ltaOrbit Q₀) :
    pfaffian4Mat (skewMatrix4 Q) = 1 := by
  rcases mem_ltaOrbit_iff.mp hQ with ⟨σ, _, rfl⟩
  change pfaffian4 _ = 1; rw [pfaffian4_aglFuncRep hQ₀ σ]; exact hpf₀
private lemma natCard_wordFour0 : Nat.card (ltaOrbit wordFour0) = 256 := by
  refine natCard_bruhat_aux (k := 4) wordFour0 wf0_mem.1 wf0_mem.2 (skMat4 1 0 0 0 0 1)
    skewMatrix4_wordFour_eq.1 (by decide) (fun t ↦ utMat4 0 (t 0) (t 1) (t 2) (t 3) 0)
    (fun _ ↦ (utMat4_tri _ _ _ _ _ _).1) (fun _ ↦ (utMat4_tri _ _ _ _ _ _).2)
    (fun M i ↦ match i.1 with | 0 => M 0 3 | 1 => M 0 2 | 2 => M 1 3 | _ => M 1 2)
    (fun a ↦ by
      rw [(by decide : ∀ x y z w : ZMod 2, utMat4 0 x y z w 0 * skMat4 1 0 0 0 0 1 *
        (utMat4 0 x y z w 0)ᵀ = skMat4 (1 + y * z + x * w) y x w z 1) _ _ _ _]
      ext i; fin_cases i <;> simp [skMat4]) fun Q hQ ↦ ?_
  rcases mem_ltaOrbit_iff.mp hQ with ⟨σ, hσ, hQeq⟩
  have h23 : skewMatrix4 Q 2 3 = 1 := by
    rw [← hQeq, lta_skew_23 wf0_mem.1 hσ, skewMatrix4_wordFour_eq.1]; decide
  simpa [skewMatrix4_wordFour_eq.1] using bruhat_mul_J0 (skewMatrix4_diag Q) (skewMatrix4_symm Q)
    (pfaffian4Mat_lta wf0_mem.1 (by rw [skewMatrix4_wordFour_eq.1]; decide) hQ) h23
private lemma natCard_wordFour1 : Nat.card (ltaOrbit wordFour1) = 128 := by
  refine natCard_bruhat_aux (k := 3) wordFour1 wf1_mem.1 wf1_mem.2 (skMat4 0 1 0 0 1 0)
    skewMatrix4_wordFour_eq.2.1 (by decide) (fun t ↦ utMat4 (t 0) 0 0 (t 1) 0 (t 2))
    (fun _ ↦ (utMat4_tri _ _ _ _ _ _).1) (fun _ ↦ (utMat4_tri _ _ _ _ _ _).2)
    (fun M i ↦ match i.1 with | 0 => M 0 3 | 1 => M 0 1 | _ => M 1 2)
    (fun a ↦ by
      rw [(by decide : ∀ x y z : ZMod 2, utMat4 x 0 0 y 0 z * skMat4 0 1 0 0 1 0 *
        (utMat4 x 0 0 y 0 z)ᵀ = skMat4 y (1 + x * z) x z 1 0) _ _ _]
      ext i; fin_cases i <;> simp [skMat4])
    fun Q hQ ↦ ?_
  rcases mem_ltaOrbit_iff.mp hQ with ⟨σ, hσ, hQeq⟩
  have h23₀ : skewMatrix4 wordFour1 2 3 = 0 := by rw [skewMatrix4_wordFour_eq.2.1]; decide
  have h23 : skewMatrix4 Q 2 3 = 0 := by rw [← hQeq, lta_skew_23 wf1_mem.1 hσ, h23₀]
  have h13 : skewMatrix4 Q 1 3 = 1 := by
    rw [← hQeq, lta_skew_13 wf1_mem.1 hσ h23₀, skewMatrix4_wordFour_eq.2.1]; decide
  simpa [skewMatrix4_wordFour_eq.2.1] using bruhat_mul_J1 (skewMatrix4_diag Q) (skewMatrix4_symm Q)
    (pfaffian4Mat_lta wf1_mem.1 (by rw [skewMatrix4_wordFour_eq.2.1]; decide) hQ) h23 h13
private lemma natCard_wordFour2 : Nat.card (ltaOrbit wordFour2) = 64 := by
  refine natCard_bruhat_aux (k := 2) wordFour2 wf2_mem.1 wf2_mem.2 (skMat4 0 0 1 1 0 0)
    skewMatrix4_wordFour_eq.2.2 (by decide) (fun t ↦ utMat4 0 0 0 0 (t 0) (t 1))
    (fun _ ↦ (utMat4_tri _ _ _ _ _ _).1) (fun _ ↦ (utMat4_tri _ _ _ _ _ _).2)
    (fun M i ↦ if i.1 = 0 then M 0 1 else M 0 2)
    (fun a ↦ by
      rw [(by decide : ∀ x y : ZMod 2, utMat4 0 0 0 0 x y * skMat4 0 0 1 1 0 0 *
        (utMat4 0 0 0 0 x y)ᵀ = skMat4 x y 1 1 0 0) _ _]
      ext i; fin_cases i <;> simp [skMat4]) fun Q hQ ↦ ?_
  rcases mem_ltaOrbit_iff.mp hQ with ⟨σ, hσ, hQeq⟩
  have h23₀ : skewMatrix4 wordFour2 2 3 = 0 := by rw [skewMatrix4_wordFour_eq.2.2]; decide
  have h23 : skewMatrix4 Q 2 3 = 0 := by rw [← hQeq, lta_skew_23 wf2_mem.1 hσ, h23₀]
  have h13 : skewMatrix4 Q 1 3 = 0 := by
    rw [← hQeq, lta_skew_13 wf2_mem.1 hσ h23₀, skewMatrix4_wordFour_eq.2.2]; decide
  simpa [skewMatrix4_wordFour_eq.2.2] using bruhat_mul_J2 (skewMatrix4_diag Q) (skewMatrix4_symm Q)
    (pfaffian4Mat_lta wf2_mem.1 (by rw [skewMatrix4_wordFour_eq.2.2]; decide) hQ) h23 h13

/-- Exact cardinality of every `LTA(4, 2)` orbit of a disjoint degree-$2$ pair `p', q'` in `Fin 4`.
-/
theorem natCard_ltaOrbit_four_pair {p' q' : Finset (Fin 4)}
    (hp : p'.card = 2) (hq : q'.card = 2) (hdisj : Disjoint p' q') :
    Nat.card (ltaOrbit (monomialEval p' + monomialEval q')) =
      2 ^ (8 - monomialCollisionDegree p' q') := by
  have h0_c : Nat.card (ltaOrbit wordFour0) = 2 ^ (8 - monomialCollisionDegree ({0, 1} :
      Finset (Fin 4)) {2, 3}) := by rw [natCard_wordFour0]; decide
  have h1_c : Nat.card (ltaOrbit wordFour1) = 2 ^ (8 - monomialCollisionDegree ({0, 2} :
      Finset (Fin 4)) {1, 3}) := by rw [natCard_wordFour1]; decide
  have h2_c : Nat.card (ltaOrbit wordFour2) = 2 ^ (8 - monomialCollisionDegree ({0, 3} :
      Finset (Fin 4)) {1, 2}) := by rw [natCard_wordFour2]; decide
  have hsw (A B : Finset (Fin 4)) (hc : Nat.card (ltaOrbit (monomialEval A + monomialEval B)) =
      2 ^ (8 - monomialCollisionDegree A B)) : Nat.card (ltaOrbit (monomialEval B + monomialEval A))
        = 2 ^ (8 - monomialCollisionDegree B A) := by
    rw [add_comm (monomialEval B), monomialCollisionDegree_comm]; exact hc
  have hc : ∀ A ∈ (univ.filter fun s : Finset (Fin 4) ↦ s.card = 2),
      A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 3} ∨ A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} := by decide
  rcases hc p' (mem_filter.mpr ⟨mem_univ _, hp⟩) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc q' (mem_filter.mpr ⟨mem_univ _, hq⟩) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact absurd hdisj (by decide)
  exacts [h0_c, h1_c, h2_c, hsw _ _ h2_c, hsw _ _ h1_c, hsw _ _ h0_c]

end BaseCaseFour

end

end Papers.arxiv_2506_15467
