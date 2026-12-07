module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13320.PolarCodes

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Choose.Sum

/-!
# Split MacWilliams Identities and Iterative Enumeration for $L = 2$

This module formalizes Section IV.B of Kai Niu and Yan Li, "Polar Coded Diversity on Block Fading
Channels via Polar Spectrum" (`arXiv:2003.13320v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_13320.subcodeSplitWeight`, `Papers.arxiv_2003_13320.polarSplitWeight`:
  two-block split weight enumerators $S_N^{(i)}(j, k)$ and $A_N^{(i)}(j, k)$ at $N = 2^{n+1}$.
* `Papers.arxiv_2003_13320.binomial_splitMacWilliams_identity`,
  `Papers.arxiv_2003_13320.theorem5_splitMacWilliams_polarSubcode`,
  `Papers.arxiv_2003_13320.theorem5_splitMacWilliams_polarSubcode_dualIndex`,
  `Papers.arxiv_2003_13320.theorem5_splitMacWilliams_polarSubcode_nat`: Simonis's binomial
  split MacWilliams identity and its polar-subcode specializations.
* `Papers.arxiv_2003_13320.subcodeSplitWeight_eq_polarSplitWeight_add_succ`,
  `Papers.arxiv_2003_13320.subcodeSplitWeight_eq_ite_weightDistribution`,
  `Papers.arxiv_2003_13320.polarSplitWeight_eq_ite_polarSpectrum`: coset decomposition and
  Plotkin equipartition $d_1 = d_2 = d/2$ for upper-half indices.
* `Papers.arxiv_2003_13320.subcodeSplitWeight_swap`,
  `Papers.arxiv_2003_13320.polarSplitWeight_swap`,
  `Papers.arxiv_2003_13320.subcodeSplitWeight_compl_both`,
  `Papers.arxiv_2003_13320.polarSplitWeight_compl_both`,
  `Papers.arxiv_2003_13320.subcodeSplitWeight_compl_right`,
  `Papers.arxiv_2003_13320.subcodeSplitWeight_compl_left`,
  `Papers.arxiv_2003_13320.polarSplitWeight_compl_right`,
  `Papers.arxiv_2003_13320.polarSplitWeight_compl_left`: sharp symmetry theorems and boundary
  counterexamples.
* `Papers.arxiv_2003_13320.algo1SubcodeSplitWeight`,
  `Papers.arxiv_2003_13320.algo1PolarSplitWeight`,
  `Papers.arxiv_2003_13320.algo1SubcodeSplitWeight_eq`,
  `Papers.arxiv_2003_13320.algo1PolarSplitWeight_eq`: computable iterative enumeration,
  uniqueness of the binomial split MacWilliams linear system, and $N = 16$ table evaluations.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section III.B (Definition 2, line 236): `polarSplitWeight_sixteen_first_one_zero`.
  * Section IV.B (Theorem 3, Eq. (27)):
    `binomial_splitMacWilliams_identity`, `theorem5_splitMacWilliams_polarSubcode`,
    `theorem5_splitMacWilliams_polarSubcode_dualIndex`,
    `theorem5_splitMacWilliams_polarSubcode_nat`.
  * Section IV.B (Lemma 2): `multiBlockWeightDistribution_polarSubcode_eq_add`,
    `subcodeSplitWeight_eq_polarSplitWeight_add_succ`.
  * Section IV.B (Lemma 3): `blockSlice_polarSubcode_eq_of_two_pow_le`,
    `blockWeightVec_polarSubcode_eq_of_two_pow_le`,
    `blockSlice_polarCosetSubcode_eq_of_two_pow_le`,
    `blockWeightVec_polarCosetSubcode_eq_of_two_pow_le`,
    `subcodeSplitWeight_eq_ite_weightDistribution`, `polarSplitWeight_eq_ite_polarSpectrum`.
  * Section IV.B (Lemma 4): `subcodeSplitWeight_swap`, `polarSplitWeight_swap`,
    `subcodeSplitWeight_compl_both`, `polarSplitWeight_compl_both`,
    `subcodeSplitWeight_compl_right`, `subcodeSplitWeight_compl_left`,
    `polarSplitWeight_compl_right`, `polarSplitWeight_compl_left`, and boundary counterexamples.
  * Section IV.B (Algorithm 1, Example 2, Table I):
    `algo1SubcodeSplitWeight`, `algo1PolarSplitWeight`, `algo1SubcodeSplitWeight_eq`,
    `algo1PolarSplitWeight_eq`, `euclideanDual_polarSubcode_four_eight`,
    `table1_polarSplitWeight_lower`, `table1_polarSplitWeight_upper`.

## Formalization notes

* In Definition 2 (line 236), block weights are written $d_l \in \llbracket 1, M \rrbracket$,
  whereas nonzero coset codewords can have zero weight on individual blocks
  (`polarSplitWeight_sixteen_first_one_zero`: $A_{16}^{(1)}(1, 0) = 8$).
* In Lemma 4 (lines 414–416), swap symmetry holds for all $1 \le i \le N$, whereas simultaneous
  complementation on $A_N^{(i)}$ requires $1 \le i \le N - 1$
  (`polarSplitWeight_compl_both_counterexample`), and single-block complementation requires
  $1 \le i \le N/2$ on $S_N^{(i)}$ (`subcodeSplitWeight_compl_right_counterexample`) and
  $1 \le i \le N/2 - 1$ on $A_N^{(i)}$ (`polarSplitWeight_compl_right_mid_counterexample`,
  `polarSplitWeight_compl_right_upper_counterexample`).
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix Polynomial TauCeti

/-! ### 1. Two-block split weight enumerators ($L = 2$) -/

private abbrev leftHalfEmbedded (n : ℕ) : Finset (Fin (2 ^ (n + 1))) :=
  (leftHalfFinset (2 ^ n)).map (finCongr (by ring)).toEmbedding

private lemma card_leftHalfEmbedded (n : ℕ) : (leftHalfEmbedded n).card = 2 ^ n := by
  simp [leftHalfEmbedded]

private lemma card_leftHalfEmbedded_compl (n : ℕ) : (leftHalfEmbedded n)ᶜ.card = 2 ^ n := by
  have h := Finset.card_compl (leftHalfEmbedded n)
  rw [Fintype.card_fin, card_leftHalfEmbedded] at h
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [h, hpow, Nat.add_sub_cancel]

/-- Two-block split weight enumerator $S_N^{(i)}(j_1, j_2)$ (`k = i - 1`, 0-based) of
`polarSubcode (n + 1) k` at code length $N = 2^{n+1}$ (`M = 2^n`). -/
noncomputable def subcodeSplitWeight (n k j₁ j₂ : ℕ) : ℕ :=
  (polarSubcode (n + 1) k : Set (Fin (2 ^ (n + 1)) → ZMod 2)).splitWeightDistribution
    ((leftHalfFinset (2 ^ n)).map (finCongr (by ring)).toEmbedding) j₁ j₂

/-- Definitional formula for `subcodeSplitWeight`. -/
theorem subcodeSplitWeight_def (n k j₁ j₂ : ℕ) :
    subcodeSplitWeight n k j₁ j₂ =
      (polarSubcode (n + 1) k : Set (Fin (2 ^ (n + 1)) → ZMod 2)).splitWeightDistribution
        ((leftHalfFinset (2 ^ n)).map (finCongr (by ring)).toEmbedding) j₁ j₂ := by rfl

@[simp, grind =]
theorem subcodeSplitWeight_eq_multiBlockWeightDistribution (n k j₁ j₂ : ℕ) :
    subcodeSplitWeight n k j₁ j₂ =
      multiBlockWeightDistribution (by ring : 2 * 2 ^ n = 2 ^ (n + 1))
        (polarSubcode (n + 1) k) ![j₁, j₂] := by
  rw [multiBlockWeightDistribution_two_eq_splitWeightDistribution]; rfl

/-- Two-block split polar weight enumerator $A_N^{(i)}(j_1, j_2)$ (`r = ⟨i - 1, _⟩`, 0-based) of
`polarCosetSubcode (n + 1) r` at code length $N = 2^{n+1}$ (`M = 2^n`). -/
noncomputable def polarSplitWeight (n : ℕ) (r : Fin (2 ^ (n + 1))) (j₁ j₂ : ℕ) : ℕ :=
  splitPolarSpectrum (n + 1) 2 (2 ^ n) (by ring) r ![j₁, j₂]

/-- Definitional formula for `polarSplitWeight`. -/
theorem polarSplitWeight_def (n : ℕ) (r : Fin (2 ^ (n + 1))) (j₁ j₂ : ℕ) :
    polarSplitWeight n r j₁ j₂ =
      splitPolarSpectrum (n + 1) 2 (2 ^ n) (by ring) r ![j₁, j₂] := by rfl

@[simp, grind =]
theorem polarSplitWeight_eq_splitWeightDistribution (n : ℕ) (r : Fin (2 ^ (n + 1))) (j₁ j₂ : ℕ) :
    polarSplitWeight n r j₁ j₂ =
      (polarCosetSubcode (n + 1) r).splitWeightDistribution
        ((leftHalfFinset (2 ^ n)).map (finCongr (by ring)).toEmbedding) j₁ j₂ := by
  rw [polarSplitWeight_def, splitPolarSpectrum_def,
    multiBlockWeightDistribution_two_eq_splitWeightDistribution]; rfl

/-! ### 2. Binomial split MacWilliams identity -/

private lemma natDegree_C_add_C_mul_X_pow_le (c d : ℤ) (m : ℕ) :
    ((C c + C d * X : Polynomial ℤ) ^ m).natDegree ≤ m := by
  have h1 : (C c + C d * X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m h1).trans (Nat.mul_one m).le)

private lemma reflect_C_add_C_mul_X_pow (c d : ℤ) :
    ∀ m : ℕ, Polynomial.reflect m ((C c + C d * X : Polynomial ℤ) ^ m) = (C c * X + C d) ^ m
  | 0 => by simp
  | m + 1 => by
    have hm := natDegree_C_add_C_mul_X_pow_le c d m
    have h1 := natDegree_C_add_C_mul_X_pow_le c d 1; rw [pow_one] at h1
    rw [pow_succ, Polynomial.reflect_mul _ _ hm h1, reflect_C_add_C_mul_X_pow c d m, pow_succ]
    congr 1; rw [Polynomial.reflect_add, Polynomial.reflect_C, pow_one,
      Polynomial.reflect_C_mul, Polynomial.reflect_one_X, mul_one]

private theorem sum_choose_sub_mul_krawtchouk {M a s : ℕ} (ha : a ≤ M) (hs : s ≤ M) :
    ∑ u ∈ range (M + 1), (Nat.choose (M - u) s : ℤ) * krawtchouk 2 M u a =
      (2 : ℤ) ^ (M - s) * (Nat.choose (M - a) (M - s) : ℤ) := by
  let P : Polynomial ℤ := (C 1 + C 1 * X) ^ (M - a) * (C 1 + C (-1) * X) ^ a
  have hdeg1 := natDegree_C_add_C_mul_X_pow_le 1 1 (M - a)
  have hdeg2 := natDegree_C_add_C_mul_X_pow_le 1 (-1) a
  have hdegP : P.natDegree < M + 1 := by
    have hle : P.natDegree ≤ M := Polynomial.natDegree_mul_le.trans
      ((add_le_add hdeg1 hdeg2).trans (Nat.sub_add_cancel ha).le)
    omega
  have hrefP : Polynomial.reflect M P = (X + 1) ^ (M - a) * (X - 1) ^ a := by
    conv_lhs => rw [show M = (M - a) + a from (Nat.sub_add_cancel ha).symm]
    rw [Polynomial.reflect_mul _ _ hdeg1 hdeg2, reflect_C_add_C_mul_X_pow,
      reflect_C_add_C_mul_X_pow]; simp [sub_eq_add_neg]
  have hcomp : (Polynomial.reflect M P).comp (X + 1) = (C 2 + C 1 * X) ^ (M - a) * X ^ a := by
    rw [hrefP, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
    congr 2 <;> [ (simp; ring); simp ]
  have hP_sum : Polynomial.reflect M P = ∑ u ∈ range (M + 1), C (P.coeff u) * X ^ (M - u) := by
    have h : Polynomial.reflect M P =
        ∑ u ∈ range (M + 1), Polynomial.reflect M (C (P.coeff u) * X ^ u) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P hdegP]
      induction M + 1 with
      | zero => simp
      | succ k ih => rw [sum_range_succ, Polynomial.reflect_add, ih, sum_range_succ]
    exact h.trans (sum_congr rfl fun u hu ↦ by
      rw [Polynomial.reflect_C_mul_X_pow,
        Polynomial.revAt_le (Nat.lt_succ_iff.mp (mem_range.mp hu))])
  have hlhs : ((Polynomial.reflect M P).comp (X + 1)).coeff s =
      ∑ u ∈ range (M + 1), (Nat.choose (M - u) s : ℤ) * krawtchouk 2 M u a := by
    rw [hP_sum, Polynomial.sum_comp]
    refine (map_sum (Polynomial.lcoeff ℤ s) _ _).trans (sum_congr rfl fun u _ ↦ ?_)
    have hcoeffP : P.coeff u = krawtchouk 2 M u a := by
      rw [← TauCeti.coeff_krawtchouk_generating 2 M u a]
      refine congrArg (fun q : Polynomial ℤ ↦ q.coeff u) ?_
      dsimp only [P]; simp only [Nat.cast_ofNat, map_one, map_neg, one_mul, neg_one_mul]; ring
    rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, coeff_C_mul,
      show (X + 1 : Polynomial ℤ) = C 1 + C 1 * X by simp [add_comm],
      TauCeti.coeff_C_add_C_mul_X_pow, one_pow, one_pow, mul_one, mul_one, hcoeffP, mul_comm]
  have hrhs : ((C 2 + C 1 * X : Polynomial ℤ) ^ (M - a) * X ^ a).coeff s =
      (2 : ℤ) ^ (M - s) * (Nat.choose (M - a) (M - s) : ℤ) := by
    rw [Polynomial.coeff_mul_X_pow']
    by_cases has : a ≤ s
    · simp only [has, ↓reduceIte, TauCeti.coeff_C_add_C_mul_X_pow, one_pow, mul_one]
      have hsub : M - a - (s - a) = M - s := by omega
      rw [hsub, ← hsub, (Nat.choose_symm (by omega : s - a ≤ M - a)).symm, hsub, mul_comm]
    · simp [has, Nat.choose_eq_zero_of_lt (by omega : M - a < M - s)]
  rw [← hlhs, hcomp, hrhs]

private theorem binomial_splitMacWilliams_identity_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearCode (ZMod 2) ι) (S : Finset ι) {s t : ℕ} (hs : s ≤ S.card) (ht : t ≤ Sᶜ.card) :
    (2 ^ Module.finrank (ZMod 2) C : ℤ) * ∑ j ∈ range (S.card + 1), ∑ k ∈ range (Sᶜ.card + 1),
          (Nat.choose (S.card - j) s : ℤ) * (Nat.choose (Sᶜ.card - k) t : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℤ) =
      (2 : ℤ) ^ (S.card + Sᶜ.card - s - t) * ∑ a ∈ range (S.card + 1), ∑ b ∈ range (Sᶜ.card + 1),
          (Nat.choose (S.card - a) (S.card - s) : ℤ) *
            (Nat.choose (Sᶜ.card - b) (Sᶜ.card - t) : ℤ) *
            ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) := by
  have hlhs : (2 ^ Module.finrank (ZMod 2) C : ℤ) *
          ∑ j ∈ range (S.card + 1), ∑ k ∈ range (Sᶜ.card + 1),
            (Nat.choose (S.card - j) s : ℤ) * (Nat.choose (Sᶜ.card - k) t : ℤ) *
              ((Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℤ) =
        ∑ jk ∈ range (S.card + 1) ×ˢ range (Sᶜ.card + 1),
          ∑ ab ∈ range (S.card + 1) ×ˢ range (Sᶜ.card + 1),
            ((C : Set (ι → ZMod 2)).splitWeightDistribution S ab.1 ab.2 : ℤ) *
              ((Nat.choose (S.card - jk.1) s : ℤ) * krawtchouk 2 S.card jk.1 ab.1) *
              ((Nat.choose (Sᶜ.card - jk.2) t : ℤ) * krawtchouk 2 Sᶜ.card jk.2 ab.2) := by
    rw [← sum_product', mul_sum]; refine sum_congr rfl fun ⟨j, k⟩ _ ↦ ?_
    rw [show (2 ^ Module.finrank (ZMod 2) C : ℤ) *
          ((Nat.choose (S.card - j) s : ℤ) * (Nat.choose (Sᶜ.card - k) t : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℤ)) =
        (Nat.choose (S.card - j) s : ℤ) * (Nat.choose (Sᶜ.card - k) t : ℤ) *
          ((2 ^ Module.finrank (ZMod 2) C : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℤ))
        by ring, TauCeti.splitMacWilliams_identity C S j k, ← sum_product', mul_sum]
    exact sum_congr rfl fun ⟨a, b⟩ _ ↦ by ring
  rw [hlhs, sum_comm]; conv_rhs => rw [← sum_product', mul_sum]
  refine sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  simp only [mem_product, mem_range, Nat.lt_succ_iff] at hab
  have hprod : (∑ x ∈ range (S.card + 1) ×ˢ range (Sᶜ.card + 1),
        ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) *
          ((Nat.choose (S.card - x.1) s : ℤ) * krawtchouk 2 S.card x.1 a) *
          ((Nat.choose (Sᶜ.card - x.2) t : ℤ) * krawtchouk 2 Sᶜ.card x.2 b)) =
        ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) *
          (∑ j ∈ range (S.card + 1), (Nat.choose (S.card - j) s : ℤ) * krawtchouk 2 S.card j a) *
          (∑ k ∈ range (Sᶜ.card + 1),
            (Nat.choose (Sᶜ.card - k) t : ℤ) * krawtchouk 2 Sᶜ.card k b) := by
    symm; rw [mul_assoc, sum_mul_sum, ← sum_product', mul_sum]
    exact sum_congr rfl fun ⟨j, k⟩ _ ↦ by ring
  rw [hprod, sum_choose_sub_mul_krawtchouk hab.1 hs, sum_choose_sub_mul_krawtchouk hab.2 ht,
    show S.card + Sᶜ.card - s - t = (S.card - s) + (Sᶜ.card - t) by omega, pow_add]; ring

/-- **Simonis binomial split MacWilliams identity** over `ℚ` for any binary linear code `C` and
coordinate subset `S : Finset ι`. -/
theorem binomial_splitMacWilliams_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearCode (ZMod 2) ι) (S : Finset ι) {s t : ℕ} (hs : s ≤ S.card) (ht : t ≤ Sᶜ.card) :
    (2 ^ Module.finrank (ZMod 2) C : ℚ) * ∑ j ∈ range (S.card + 1), ∑ k ∈ range (Sᶜ.card + 1),
          (Nat.choose (S.card - j) s : ℚ) * (Nat.choose (Sᶜ.card - k) t : ℚ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℚ) =
      (2 : ℚ) ^ (S.card + Sᶜ.card - s - t) * ∑ j ∈ range (S.card + 1), ∑ k ∈ range (Sᶜ.card + 1),
          (Nat.choose (S.card - j) (S.card - s) : ℚ) *
            (Nat.choose (Sᶜ.card - k) (Sᶜ.card - t) : ℚ) *
            ((C : Set (ι → ZMod 2)).splitWeightDistribution S j k : ℚ) := by
  exact_mod_cast binomial_splitMacWilliams_identity_int C S hs ht

/-- **Binomial split MacWilliams identity for polar subcodes**: for $N = 2^{n+1}$,
$1 \le i \le N$, and $s, t \le 2^n$, the split weight enumerators of $\mathbb{C}_N^{(i)}$ and its
Euclidean dual satisfy the binomial split MacWilliams identity over `ℚ`. -/
theorem theorem5_splitMacWilliams_polarSubcode {n i s t : ℕ}
    (hi : 1 ≤ i) (hiN : i ≤ 2 ^ (n + 1)) (hs : s ≤ 2 ^ n) (ht : t ≤ 2 ^ n) :
    ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
        (Nat.choose (2 ^ n - j) s : ℚ) * (Nat.choose (2 ^ n - k) t : ℚ) *
          ((Submodule.euclideanDual (polarSubcode (n + 1) (i - 1)) :
            Set (Fin (2 ^ (n + 1)) → ZMod 2)).splitWeightDistribution
              ((leftHalfFinset (2 ^ n)).map (finCongr (by ring)).toEmbedding) j k : ℚ) =
      (2 : ℚ) ^ ((i : ℤ) - 1 - s - t) * ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
          (Nat.choose (2 ^ n - j) (2 ^ n - s) : ℚ) *
            (Nat.choose (2 ^ n - k) (2 ^ n - t) : ℚ) *
            (subcodeSplitWeight n (i - 1) j k : ℚ) := by
  let S := leftHalfEmbedded n
  have hS : S.card = 2 ^ n := card_leftHalfEmbedded n
  have hSc : Sᶜ.card = 2 ^ n := card_leftHalfEmbedded_compl n
  have hmw := binomial_splitMacWilliams_identity (polarSubcode (n + 1) (i - 1)) S
    (hS.symm ▸ hs) (hSc.symm ▸ ht)
  rw [hS, hSc, finrank_polarSubcode] at hmw
  have hpow_ne : ((2 : ℚ) ^ (2 ^ (n + 1) - (i - 1))) ≠ 0 := by positivity
  rw [show ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
        (Nat.choose (2 ^ n - j) s : ℚ) * (Nat.choose (2 ^ n - k) t : ℚ) *
          ((Submodule.euclideanDual (polarSubcode (n + 1) (i - 1)) :
            Set (Fin (2 ^ (n + 1)) → ZMod 2)).splitWeightDistribution S j k : ℚ) =
      ((2 : ℚ) ^ (2 ^ n + 2 ^ n - s - t) / (2 : ℚ) ^ (2 ^ (n + 1) - (i - 1))) *
        ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
          (Nat.choose (2 ^ n - j) (2 ^ n - s) : ℚ) *
            (Nat.choose (2 ^ n - k) (2 ^ n - t) : ℚ) *
            ((polarSubcode (n + 1) (i - 1) :
              Set (Fin (2 ^ (n + 1)) → ZMod 2)).splitWeightDistribution S j k : ℚ) by
    rw [div_mul_eq_mul_div, ← hmw, mul_div_cancel_left₀ _ hpow_ne]]
  congr 1; rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 1; have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  omega

/-- Dual-index specialization of the polar binomial split MacWilliams identity for
$2 \le i \le 2^{n+1}$, rewriting $\mathbb{C}_N^{\perp(i)}$ as $\mathbb{C}_N^{(N + 2 - i)}$. -/
theorem theorem5_splitMacWilliams_polarSubcode_dualIndex {n i s t : ℕ}
    (hi : 2 ≤ i) (hiN : i ≤ 2 ^ (n + 1)) (hs : s ≤ 2 ^ n) (ht : t ≤ 2 ^ n) :
    ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
        (Nat.choose (2 ^ n - j) s : ℚ) * (Nat.choose (2 ^ n - k) t : ℚ) *
          (subcodeSplitWeight n (2 ^ (n + 1) + 2 - i - 1) j k : ℚ) =
      (2 : ℚ) ^ ((i : ℤ) - 1 - s - t) * ∑ j ∈ range (2 ^ n + 1), ∑ k ∈ range (2 ^ n + 1),
          (Nat.choose (2 ^ n - j) (2 ^ n - s) : ℚ) *
            (Nat.choose (2 ^ n - k) (2 ^ n - t) : ℚ) *
            (subcodeSplitWeight n (i - 1) j k : ℚ) := by
  have h := theorem5_splitMacWilliams_polarSubcode (by omega : 1 ≤ i) hiN hs ht
  rwa [euclideanDual_polarSubcode_oneBased hi hiN] at h

/-- Division-free `ℕ` form of the binomial split MacWilliams identity for `polarSubcode (n + 1) k`
and all `s, t ≤ 2 ^ n`. -/
theorem theorem5_splitMacWilliams_polarSubcode_nat {n k s t : ℕ}
    (hs : s ≤ 2 ^ n) (ht : t ≤ 2 ^ n) :
    2 ^ (2 ^ (n + 1) - k) * ∑ j ∈ range (2 ^ n + 1), ∑ l ∈ range (2 ^ n + 1),
          Nat.choose (2 ^ n - j) s * Nat.choose (2 ^ n - l) t *
            subcodeSplitWeight n (2 ^ (n + 1) - k) j l =
      2 ^ (2 ^ (n + 1) - s - t) * ∑ j ∈ range (2 ^ n + 1), ∑ l ∈ range (2 ^ n + 1),
          Nat.choose (2 ^ n - j) (2 ^ n - s) * Nat.choose (2 ^ n - l) (2 ^ n - t) *
            subcodeSplitWeight n k j l := by
  let S := leftHalfEmbedded n
  have hS : S.card = 2 ^ n := card_leftHalfEmbedded n
  have hSc : Sᶜ.card = 2 ^ n := card_leftHalfEmbedded_compl n
  have hmw := binomial_splitMacWilliams_identity_int (polarSubcode (n + 1) k) S
    (hS.symm ▸ hs) (hSc.symm ▸ ht)
  rw [hS, hSc, finrank_polarSubcode, euclideanDual_polarSubcode,
    show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by ring] at hmw
  exact_mod_cast hmw

/-! ### 3. Coset decomposition and Plotkin equipartition -/

private lemma card_filter_polarSubcode_eq_add {n : ℕ} (r : Fin (2 ^ n))
    (p : (Fin (2 ^ n) → ZMod 2) → Prop) [DecidablePred p] :
    ((Set.toFinite (polarSubcode n r.1 : Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter p).card =
      ((Set.toFinite (polarCosetSubcode n r)).toFinset.filter p).card +
        ((Set.toFinite (polarSubcode n (r.1 + 1) :
          Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter p).card := by
  have hunion :
      ((Set.toFinite (polarSubcode n r.1 : Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter p) =
      ((Set.toFinite (polarCosetSubcode n r)).toFinset.filter p) ∪
        ((Set.toFinite (polarSubcode n (r.1 + 1) :
          Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter p) := by
    ext x; simp only [mem_union, mem_filter, Set.Finite.mem_toFinset]
    rw [polarSubcode_eq_coset_union_succ n r, Set.mem_union]; tauto
  have hdisj : Disjoint ((Set.toFinite (polarCosetSubcode n r)).toFinset.filter p)
      ((Set.toFinite (polarSubcode n (r.1 + 1) :
        Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter p) := by
    rw [disjoint_left]; intro x hx1 hx2; rw [mem_filter, Set.Finite.mem_toFinset] at hx1 hx2
    exact Set.disjoint_left.mp (disjoint_polarCosetSubcode_polarSubcode_succ n r) hx1.1 hx2.1
  rw [hunion, card_union_of_disjoint hdisj]

/-- General $L$-block coset decomposition of `multiBlockWeightDistribution` on
`polarSubcode n r.1`. -/
theorem multiBlockWeightDistribution_polarSubcode_eq_add {n L M : ℕ} (hN : L * M = 2 ^ n)
    (r : Fin (2 ^ n)) (d : Fin L → ℕ) :
    multiBlockWeightDistribution hN (polarSubcode n r.1) d =
      splitPolarSpectrum n L M hN r d +
        multiBlockWeightDistribution hN (polarSubcode n (r.1 + 1)) d := by
  classical
  rw [splitPolarSpectrum_def]; simp_rw [multiBlockWeightDistribution_eq_card_filter]
  exact card_filter_polarSubcode_eq_add r (fun x ↦ blockWeightVec hN x = d)

/-- **Coset decomposition of two-block split weight enumerators**:
$S_N^{(i)}(j, k) = A_N^{(i)}(j, k) + S_N^{(i+1)}(j, k)$. -/
theorem subcodeSplitWeight_eq_polarSplitWeight_add_succ (n : ℕ) (r : Fin (2 ^ (n + 1)))
    (j k : ℕ) :
    subcodeSplitWeight n r.1 j k =
      polarSplitWeight n r j k + subcodeSplitWeight n (r.1 + 1) j k := by
  simp only [subcodeSplitWeight_eq_multiBlockWeightDistribution, polarSplitWeight_def]
  exact multiBlockWeightDistribution_polarSubcode_eq_add (by ring) r ![j, k]

private lemma blockSlice_zero_eq_halfSplit_inl (n : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2) :
    blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
      fun t ↦ c (halfSplitEquiv n (.inl t)) := by
  ext t; rw [blockSlice_apply]; congr 1; apply Fin.ext
  rw [blockCoordEquiv_def, halfSplitEquiv_inl_val]; simp [finProdFinEquiv]

private lemma blockSlice_one_eq_halfSplit_inr (n : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2) :
    blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 =
      fun t ↦ c (halfSplitEquiv n (.inr t)) := by
  ext t; rw [blockSlice_apply]; congr 1; apply Fin.ext
  rw [blockCoordEquiv_def, halfSplitEquiv_inr_val]; simp [finProdFinEquiv, Nat.add_comm]

private lemma blockSlice_add {L M N : ℕ} (hN : L * M = N) (x y : Fin N → ZMod 2) (l : Fin L) :
    blockSlice hN (x + y) l = blockSlice hN x l + blockSlice hN y l := by
  ext k; simp [blockSlice_apply]

private lemma blockSlice_one {L M N : ℕ} (hN : L * M = N) (l : Fin L) :
    blockSlice hN (1 : Fin N → ZMod 2) l = 1 := by ext k; simp [blockSlice_apply]

private def plotkinPair (n : ℕ) (x₁ x₂ : Fin (2 ^ n) → ZMod 2) : Fin (2 ^ (n + 1)) → ZMod 2 :=
  fun s ↦ match (halfSplitEquiv n).symm s with | .inl t => x₁ t + x₂ t | .inr t => x₂ t

private lemma plotkinPair_halfSplit_inl (n : ℕ) (x₁ x₂ : Fin (2 ^ n) → ZMod 2) (t : Fin (2 ^ n)) :
    plotkinPair n x₁ x₂ (halfSplitEquiv n (.inl t)) = x₁ t + x₂ t := by simp [plotkinPair]

private lemma plotkinPair_halfSplit_inr (n : ℕ) (x₁ x₂ : Fin (2 ^ n) → ZMod 2) (t : Fin (2 ^ n)) :
    plotkinPair n x₁ x₂ (halfSplitEquiv n (.inr t)) = x₂ t := by simp [plotkinPair]

private lemma vecMul_polarMatrix_succ_eq_plotkinPair (n : ℕ) (u : Fin (2 ^ (n + 1)) → ZMod 2) :
    u ᵥ* polarMatrix (n + 1) =
      plotkinPair n ((fun a ↦ u (halfSplitEquiv n (.inl a))) ᵥ* polarMatrix n)
        ((fun a ↦ u (halfSplitEquiv n (.inr a))) ᵥ* polarMatrix n) := by
  ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s
  · rw [vecMul_polarMatrix_succ_inl, plotkinPair_halfSplit_inl]
  · rw [vecMul_polarMatrix_succ_inr, plotkinPair_halfSplit_inr]

private lemma vecMul_plotkinPair_halfSplit (n : ℕ) (x₁ x₂ : Fin (2 ^ n) → ZMod 2) :
    (∀ a : Fin (2 ^ n), (plotkinPair n x₁ x₂ ᵥ* polarMatrix (n + 1)) (halfSplitEquiv n (.inl a)) =
      (x₁ ᵥ* polarMatrix n) a) ∧
    (∀ a : Fin (2 ^ n), (plotkinPair n x₁ x₂ ᵥ* polarMatrix (n + 1)) (halfSplitEquiv n (.inr a)) =
      (x₂ ᵥ* polarMatrix n) a) := by
  let u : Fin (2 ^ (n + 1)) → ZMod 2 := fun s ↦ match (halfSplitEquiv n).symm s with
    | .inl b => (x₁ ᵥ* polarMatrix n) b | .inr b => (x₂ ᵥ* polarMatrix n) b
  have hu1 : (fun b ↦ u (halfSplitEquiv n (.inl b))) = x₁ ᵥ* polarMatrix n := by ext b; simp [u]
  have hu2 : (fun b ↦ u (halfSplitEquiv n (.inr b))) = x₂ ᵥ* polarMatrix n := by ext b; simp [u]
  have hplot : u ᵥ* polarMatrix (n + 1) = plotkinPair n x₁ x₂ := by
    rw [vecMul_polarMatrix_succ_eq_plotkinPair, hu1, hu2, vecMul_polarMatrix_polarMatrix,
      vecMul_polarMatrix_polarMatrix]
  constructor <;> (intro a; rw [← hplot, vecMul_polarMatrix_polarMatrix]; simp [u])

/-- **Plotkin half-equality for upper-half polar subcodes**: when $2^n \le k$, every codeword
$c \in \mathbb{C}_{2^{n+1}}^{(i)}$ has identical left and right halves (`c₁ = c₂`). -/
theorem blockSlice_polarSubcode_eq_of_two_pow_le {n k : ℕ} (hk : 2 ^ n ≤ k)
    {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ polarSubcode (n + 1) k) :
    blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
      blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 := by
  obtain ⟨u, hu, rfl⟩ := mem_polarSubcode_iff_exists_vecMul.mp hc
  rw [blockSlice_zero_eq_halfSplit_inl, blockSlice_one_eq_halfSplit_inr]
  ext t; rw [vecMul_polarMatrix_succ_inl, vecMul_polarMatrix_succ_inr]
  have hu1 : (fun a ↦ u (halfSplitEquiv n (.inl a))) = 0 := funext fun a ↦
    hu (halfSplitEquiv n (.inl a)) (by rw [halfSplitEquiv_inl_val]; exact a.2.trans_le hk)
  rw [hu1, Matrix.zero_vecMul, Pi.zero_apply, zero_add]

/-- **Equipartition of block weights for upper-half polar subcodes**: when $2^n \le k$, every
$c \in \mathbb{C}_{2^{n+1}}^{(i)}$ satisfies $d_1 = d_2$ and $2 d_1 = d$. -/
theorem blockWeightVec_polarSubcode_eq_of_two_pow_le {n k : ℕ} (hk : 2 ^ n ≤ k)
    {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ polarSubcode (n + 1) k) :
    blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
        blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 ∧
      2 * blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 = hammingNorm c := by
  have hsl := blockSlice_polarSubcode_eq_of_two_pow_le hk hc
  have hwt : blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
      blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 := by
    simp [blockWeightVec_apply, hsl]
  refine ⟨hwt, ?_⟩
  have hsum := sum_blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c
  rw [Fin.sum_univ_two, ← hwt] at hsum; linarith

/-- **Plotkin half-equality for upper-half polar coset subcodes**: when $2^n \le r.1$, every
codeword $c \in \mathbb{D}_{2^{n+1}}^{(i)}$ has identical left and right halves. -/
theorem blockSlice_polarCosetSubcode_eq_of_two_pow_le {n : ℕ} {r : Fin (2 ^ (n + 1))}
    (hr : 2 ^ n ≤ r.1) {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ polarCosetSubcode (n + 1) r) :
    blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
      blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 :=
  blockSlice_polarSubcode_eq_of_two_pow_le hr
    (mem_polarSubcode_iff.mpr (mem_polarCosetSubcode_iff.mp hc).1)

/-- **Equipartition of block weights for upper-half polar coset subcodes**: when $2^n \le r.1$,
every $c \in \mathbb{D}_{2^{n+1}}^{(i)}$ satisfies $d_1 = d_2$ and $2 d_1 = d$. -/
theorem blockWeightVec_polarCosetSubcode_eq_of_two_pow_le {n : ℕ} {r : Fin (2 ^ (n + 1))}
    (hr : 2 ^ n ≤ r.1) {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ polarCosetSubcode (n + 1) r) :
    blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
        blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 ∧
      2 * blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 = hammingNorm c :=
  blockWeightVec_polarSubcode_eq_of_two_pow_le hr
    (mem_polarSubcode_iff.mpr (mem_polarCosetSubcode_iff.mp hc).1)

private lemma mem_polarSubcode_succ_plotkinPair_zero_iff {n k : ℕ} (hk : 2 ^ n ≤ k)
    (x : Fin (2 ^ n) → ZMod 2) :
    plotkinPair n 0 x ∈ polarSubcode (n + 1) k ↔ x ∈ polarSubcode n (k - 2 ^ n) := by
  rw [mem_polarSubcode_iff, mem_polarSubcode_iff]; constructor
  · intro h a ha
    have h1 := h (halfSplitEquiv n (.inr a)) (by rw [halfSplitEquiv_inr_val]; omega)
    rwa [(vecMul_plotkinPair_halfSplit n 0 x).2] at h1
  · intro hx s hs; obtain ⟨a | a, rfl⟩ := (halfSplitEquiv n).surjective s
    · rw [(vecMul_plotkinPair_halfSplit n 0 x).1, Matrix.zero_vecMul, Pi.zero_apply]
    · rw [halfSplitEquiv_inr_val] at hs
      rw [(vecMul_plotkinPair_halfSplit n 0 x).2]; exact hx a (by omega)

private lemma mem_polarCosetSubcode_succ_plotkinPair_zero_iff {n : ℕ} {r : Fin (2 ^ (n + 1))}
    (hr : 2 ^ n ≤ r.1) (x : Fin (2 ^ n) → ZMod 2) :
    plotkinPair n 0 x ∈ polarCosetSubcode (n + 1) r ↔
      x ∈ polarCosetSubcode n ⟨r.1 - 2 ^ n,
        Nat.sub_lt_left_of_lt_add hr (by simpa [two_mul, pow_succ'] using r.2)⟩ := by
  let r₀ : Fin (2 ^ n) := ⟨r.1 - 2 ^ n,
    Nat.sub_lt_left_of_lt_add hr (by simpa [two_mul, pow_succ'] using r.2)⟩
  have hr_eq : halfSplitEquiv n (.inr r₀) = r := Fin.ext (by simp [r₀, Nat.add_sub_of_le hr])
  have h1 := mem_polarSubcode_succ_plotkinPair_zero_iff hr x
  rw [mem_polarSubcode_iff, mem_polarSubcode_iff] at h1
  rw [mem_polarCosetSubcode_iff, mem_polarCosetSubcode_iff]; refine and_congr h1 ?_
  conv_lhs => rw [← hr_eq, (vecMul_plotkinPair_halfSplit n 0 x).2]

private lemma multiBlockWeightDistribution_eq_ite_of_plotkin {n j₁ j₂ : ℕ}
    {C : Set (Fin (2 ^ (n + 1)) → ZMod 2)} {C₀ : Set (Fin (2 ^ n) → ZMod 2)}
    (hsl : ∀ c ∈ C, blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 =
      blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1)
    (hmem : ∀ x, plotkinPair n 0 x ∈ C ↔ x ∈ C₀) :
    multiBlockWeightDistribution (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) C ![j₁, j₂] =
      if j₁ = j₂ then C₀.weightDistribution j₁ else 0 := by
  classical
  rw [multiBlockWeightDistribution_eq_card_filter]; split_ifs with hj
  · subst hj; rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hrec {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ C) :
        plotkinPair n 0 (blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1) = c := by
      ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s
      · rw [plotkinPair_halfSplit_inl, Pi.zero_apply, zero_add, ← hsl c hc,
          blockSlice_zero_eq_halfSplit_inl]
      · rw [plotkinPair_halfSplit_inr, blockSlice_one_eq_halfSplit_inr]
    refine card_nbij' (fun c ↦ blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1)
      (fun x ↦ plotkinPair n 0 x) ?_ ?_ ?_ ?_
    · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hc ⊢
      have hwt := congrFun hc.2 1
      simp only [blockWeightVec_apply, Matrix.cons_val_one] at hwt
      exact ⟨(hmem _).mp ((hrec hc.1).symm ▸ hc.1), hwt⟩
    · intro x hx; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hx ⊢
      refine ⟨(hmem x).mpr hx.1, ?_⟩; ext l; fin_cases l
      · simp [blockWeightVec_apply, blockSlice_zero_eq_halfSplit_inl, plotkinPair_halfSplit_inl,
          hx.2]
      · simp [blockWeightVec_apply, blockSlice_one_eq_halfSplit_inr, plotkinPair_halfSplit_inr,
          hx.2]
    · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hc; exact hrec hc.1
    · intro x _; dsimp only; rw [blockSlice_one_eq_halfSplit_inr]
      ext t; exact plotkinPair_halfSplit_inr n 0 x t
  · rw [card_eq_zero, filter_eq_empty_iff]; intro c hc hvec; rw [Set.Finite.mem_toFinset] at hc
    have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [hsl c hc] at h0; exact hj (h0.symm.trans h1)

/-- **Plotkin isomorphism for upper-half `subcodeSplitWeight`**: for $2^n \le k$,
$S_{2^{n+1}}^{(i)}(j_1, j_2) = \delta_{j_1, j_2} S_{2^n}^{(i - 2^n)}(j_1)$. -/
theorem subcodeSplitWeight_eq_ite_weightDistribution {n k j₁ j₂ : ℕ} (hk : 2 ^ n ≤ k) :
    subcodeSplitWeight n k j₁ j₂ =
      if j₁ = j₂ then
        (polarSubcode n (k - 2 ^ n) : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution j₁
      else 0 := by
  rw [subcodeSplitWeight_eq_multiBlockWeightDistribution]
  exact multiBlockWeightDistribution_eq_ite_of_plotkin
    (fun _ hc ↦ blockSlice_polarSubcode_eq_of_two_pow_le hk hc)
    (mem_polarSubcode_succ_plotkinPair_zero_iff hk)

/-- **Plotkin isomorphism for upper-half `polarSplitWeight`**: for $2^n \le r.1$,
$A_{2^{n+1}}^{(i)}(j_1, j_2) = \delta_{j_1, j_2} A_{2^n}^{(i - 2^n)}(j_1)$. -/
theorem polarSplitWeight_eq_ite_polarSpectrum {n : ℕ} {r : Fin (2 ^ (n + 1))}
    (hr : 2 ^ n ≤ r.1) (j₁ j₂ : ℕ) :
    polarSplitWeight n r j₁ j₂ =
      if j₁ = j₂ then
        polarSpectrum n ⟨r.1 - 2 ^ n,
          Nat.sub_lt_left_of_lt_add hr (by simpa [two_mul, pow_succ'] using r.2)⟩ j₁
      else 0 := by
  rw [polarSplitWeight_def, splitPolarSpectrum_def, polarSpectrum_def]
  exact multiBlockWeightDistribution_eq_ite_of_plotkin
    (fun _ hc ↦ blockSlice_polarCosetSubcode_eq_of_two_pow_le hr hc)
    (mem_polarCosetSubcode_succ_plotkinPair_zero_iff hr)

/-! ### 4. Symmetries of split weight enumerators and domain repair -/

private def halfSwap (n : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2) : Fin (2 ^ (n + 1)) → ZMod 2 :=
  fun s ↦ match (halfSplitEquiv n).symm s with
    | .inl t => c (halfSplitEquiv n (.inr t)) | .inr t => c (halfSplitEquiv n (.inl t))

private lemma halfSwap_invol (n : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2) :
    halfSwap n (halfSwap n c) = c := by
  ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s <;> simp [halfSwap]

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma halfSwap_plotkinPair (n : ℕ) (x₁ x₂ : Fin (2 ^ n) → ZMod 2) :
    halfSwap n (plotkinPair n x₁ x₂) = plotkinPair n x₁ (x₁ + x₂) := by
  ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s
  · simp [halfSwap, plotkinPair, ← add_assoc, zmod_two_add_self]
  · simp [halfSwap, plotkinPair]

private lemma mem_polarSubcode_succ_halfSwap {n k : ℕ} {c : Fin (2 ^ (n + 1)) → ZMod 2}
    (hc : c ∈ polarSubcode (n + 1) k) : halfSwap n c ∈ polarSubcode (n + 1) k := by
  by_cases hk : k ≤ 2 ^ n
  · obtain ⟨u, hu, rfl⟩ := mem_polarSubcode_iff_exists_vecMul.mp hc
    rw [vecMul_polarMatrix_succ_eq_plotkinPair, halfSwap_plotkinPair, mem_polarSubcode_iff]
    intro r hr; have hr_lt : r.1 < 2 ^ n := lt_of_lt_of_le hr hk
    have hr_eq : halfSplitEquiv n (.inl ⟨r.1, hr_lt⟩) = r := Fin.ext (by simp)
    rw [← hr_eq, (vecMul_plotkinPair_halfSplit n _ _).1, vecMul_polarMatrix_polarMatrix]
    exact hu _ (by rwa [hr_eq])
  · have hsl := blockSlice_polarSubcode_eq_of_two_pow_le (by omega : 2 ^ n ≤ k) hc
    have heq : halfSwap n c = c := by
      ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s <;>
        simp only [halfSwap, Equiv.symm_apply_apply]
      · have ht := congrFun hsl t
        rw [blockSlice_zero_eq_halfSplit_inl, blockSlice_one_eq_halfSplit_inr] at ht
        exact ht.symm
      · have ht := congrFun hsl t
        rwa [blockSlice_zero_eq_halfSplit_inl, blockSlice_one_eq_halfSplit_inr] at ht
    rwa [heq]

private lemma blockWeightVec_halfSwap (n : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2) :
    blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) (halfSwap n c) 0 =
      blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 ∧
    blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) (halfSwap n c) 1 =
      blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 := by
  simp only [blockWeightVec_apply, blockSlice_zero_eq_halfSplit_inl,
    blockSlice_one_eq_halfSplit_inr]
  constructor <;> (congr 1; ext t; simp [halfSwap])

/-- **Swap symmetry of `subcodeSplitWeight`**: $S_N^{(i)}(j_1, j_2) = S_N^{(i)}(j_2, j_1)$ holds
for every subcode index $k$. -/
theorem subcodeSplitWeight_swap (n k j₁ j₂ : ℕ) :
    subcodeSplitWeight n k j₁ j₂ = subcodeSplitWeight n k j₂ j₁ := by
  classical
  have hmap (a b : ℕ) (c : Fin (2 ^ (n + 1)) → ZMod 2)
      (hc : c ∈ polarSubcode (n + 1) k ∧
        blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c = ![a, b]) :
      halfSwap n c ∈ polarSubcode (n + 1) k ∧
        blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) (halfSwap n c) = ![b, a] := by
    refine ⟨mem_polarSubcode_succ_halfSwap hc.1, ?_⟩; ext l; fin_cases l
    · simp only [Fin.zero_eta, (blockWeightVec_halfSwap n c).1, hc.2, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    · simp only [Fin.mk_one, (blockWeightVec_halfSwap n c).2, hc.2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  simp only [subcodeSplitWeight_eq_multiBlockWeightDistribution,
    multiBlockWeightDistribution_eq_card_filter]
  refine card_nbij' (halfSwap n) (halfSwap n) ?_ ?_
    (fun c _ ↦ halfSwap_invol n c) (fun c _ ↦ halfSwap_invol n c) <;>
  · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hc ⊢
    exact hmap _ _ c hc

/-- **Swap symmetry of `polarSplitWeight`**: $A_N^{(i)}(j_1, j_2) = A_N^{(i)}(j_2, j_1)$ holds for
every polarized channel index $r$. -/
theorem polarSplitWeight_swap (n : ℕ) (r : Fin (2 ^ (n + 1))) (j₁ j₂ : ℕ) :
    polarSplitWeight n r j₁ j₂ = polarSplitWeight n r j₂ j₁ := by
  have h1 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r j₁ j₂
  have h2 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r j₂ j₁
  rw [subcodeSplitWeight_swap n r.1 j₁ j₂, subcodeSplitWeight_swap n (r.1 + 1) j₁ j₂] at h1; omega

private lemma hammingNorm_add_ones {m : ℕ} (x : Fin m → ZMod 2) :
    hammingNorm (x + (1 : Fin m → ZMod 2)) = m - hammingNorm x := by
  have hpart := card_filter_add_card_filter_not (s := univ) (fun i : Fin m ↦ x i ≠ 0)
  rw [card_fin] at hpart
  have heq : (univ.filter fun i : Fin m ↦ (x + (1 : Fin m → ZMod 2)) i ≠ 0) =
      univ.filter fun i : Fin m ↦ ¬ (x i ≠ 0) := by
    ext i; simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply]
    generalize x i = a; revert a; decide
  change (univ.filter fun i : Fin m ↦ (x + (1 : Fin m → ZMod 2)) i ≠ 0).card = m - hammingNorm x
  rw [heq]; change (univ.filter fun i : Fin m ↦ ¬ (x i ≠ 0)).card =
    m - (univ.filter fun i : Fin m ↦ x i ≠ 0).card; omega

private lemma multiBlockWeightDistribution_translate_eq {n : ℕ}
    {C : Set (Fin (2 ^ (n + 1)) → ZMod 2)} {v : Fin (2 ^ (n + 1)) → ZMod 2}
    (hv : ∀ c, c ∈ C ↔ c + v ∈ C) (d d' : Fin 2 → ℕ)
    (hwt : ∀ c ∈ C, blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c = d →
      blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) (c + v) = d')
    (hwt' : ∀ c ∈ C, blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c = d' →
      blockWeightVec (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) (c + v) = d) :
    multiBlockWeightDistribution (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) C d =
      multiBlockWeightDistribution (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) C d' := by
  classical
  simp_rw [multiBlockWeightDistribution_eq_card_filter]
  have hinv : ∀ c : Fin (2 ^ (n + 1)) → ZMod 2, c + v + v = c := fun c ↦ by
    ext s; simp [add_assoc, zmod_two_add_self]
  refine card_nbij' (fun c ↦ c + v) (fun c ↦ c + v) ?_ ?_
    (fun c _ ↦ hinv c) (fun c _ ↦ hinv c)
  · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨(hv c).mp hc.1, hwt c hc.1 hc.2⟩
  · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨(hv c).mp hc.1, hwt' c hc.1 hc.2⟩

private lemma ones_mem_polarSubcode {m k : ℕ} (hk : k ≤ 2 ^ m - 1) :
    (1 : Fin (2 ^ m) → ZMod 2) ∈ polarSubcode m k :=
  polarSubcode_antitone m hk <| by
    rw [polarSubcode_two_pow_sub_one, TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩

private lemma leftOnes_mem_polarSubcode {n m : ℕ} (hm : m < 2 ^ n) :
    plotkinPair n 1 0 ∈ polarSubcode (n + 1) m := by
  rw [mem_polarSubcode_iff]; intro r hr; have hr_lt : r.1 < 2 ^ n := lt_trans hr hm
  have hr_eq : halfSplitEquiv n (.inl ⟨r.1, hr_lt⟩) = r := Fin.ext (by simp)
  rw [← hr_eq, (vecMul_plotkinPair_halfSplit n 1 0).1]
  exact mem_polarSubcode_iff.mp (ones_mem_polarSubcode (by omega)) ⟨r.1, hr_lt⟩ hr

private lemma add_self_right_polar {m : ℕ} (c v : Fin m → ZMod 2) : c + v + v = c := by
  ext s; simp [add_assoc, zmod_two_add_self]

/-- **Simultaneous block-complement symmetry of `subcodeSplitWeight`**: for $m \le 2^{n+1} - 1$
(1-based $1 \le i \le N$) and $j, k \le 2^n$,
$S_N^{(i)}(j, k) = S_N^{(i)}(N/2 - j, N/2 - k)$. -/
theorem subcodeSplitWeight_compl_both {n m j k : ℕ} (hm : m ≤ 2 ^ (n + 1) - 1)
    (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n) :
    subcodeSplitWeight n m j k = subcodeSplitWeight n m (2 ^ n - j) (2 ^ n - k) := by
  simp only [subcodeSplitWeight_eq_multiBlockWeightDistribution]
  have hones := ones_mem_polarSubcode (m := n + 1) hm
  refine multiBlockWeightDistribution_translate_eq (v := 1)
    (fun c ↦ ⟨fun hc ↦ (polarSubcode (n + 1) m).add_mem hc hones, fun hc ↦ by
      rw [SetLike.mem_coe] at hc ⊢
      have h := (polarSubcode (n + 1) m).add_mem hc hones; rwa [add_self_right_polar] at h⟩)
    ![j, k] ![2 ^ n - j, 2 ^ n - k] ?_ ?_
  · intro c _ hc; have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext l; fin_cases l <;>
      simp [blockWeightVec_apply, blockSlice_add, blockSlice_one, hammingNorm_add_ones, h0, h1]
  · intro c _ hc; have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext l; fin_cases l <;>
      simp [blockWeightVec_apply, blockSlice_add, blockSlice_one, hammingNorm_add_ones, h0, h1,
        Nat.sub_sub_self hj, Nat.sub_sub_self hk]

/-- **Simultaneous block-complement symmetry of `polarSplitWeight`** on the sharp domain
$r.1 + 1 < 2^{n+1}$ (1-based $1 \le i \le N - 1$): for $j, k \le 2^n$,
$A_N^{(i)}(j, k) = A_N^{(i)}(N/2 - j, N/2 - k)$. -/
theorem polarSplitWeight_compl_both {n : ℕ} {r : Fin (2 ^ (n + 1))} {j k : ℕ}
    (hr : r.1 + 1 < 2 ^ (n + 1)) (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n) :
    polarSplitWeight n r j k = polarSplitWeight n r (2 ^ n - j) (2 ^ n - k) := by
  have h1 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r j k
  have h2 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r (2 ^ n - j) (2 ^ n - k)
  rw [subcodeSplitWeight_compl_both (by omega) hj hk,
    subcodeSplitWeight_compl_both (by omega) hj hk] at h1; omega

/-- **Left-block complement symmetry of `subcodeSplitWeight`** on the sharp domain $m < 2^n$
(1-based $1 \le i \le N/2$): for $j \le 2^n$, $S_N^{(i)}(j, k) = S_N^{(i)}(N/2 - j, k)$. -/
theorem subcodeSplitWeight_compl_left {n m j k : ℕ} (hm : m < 2 ^ n) (hj : j ≤ 2 ^ n) :
    subcodeSplitWeight n m j k = subcodeSplitWeight n m (2 ^ n - j) k := by
  simp only [subcodeSplitWeight_eq_multiBlockWeightDistribution]
  let v := plotkinPair n 1 0
  have hv_mem : v ∈ polarSubcode (n + 1) m := leftOnes_mem_polarSubcode hm
  have hv0 : blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) v 0 = 1 := by
    rw [blockSlice_zero_eq_halfSplit_inl]; ext t; simp [v, plotkinPair_halfSplit_inl]
  have hv1 : blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) v 1 = 0 := by
    rw [blockSlice_one_eq_halfSplit_inr]; ext t; simp [v, plotkinPair_halfSplit_inr]
  refine multiBlockWeightDistribution_translate_eq (v := v)
    (fun c ↦ ⟨fun hc ↦ (polarSubcode (n + 1) m).add_mem hc hv_mem, fun hc ↦ by
      rw [SetLike.mem_coe] at hc ⊢
      have h := (polarSubcode (n + 1) m).add_mem hc hv_mem; rwa [add_self_right_polar] at h⟩)
    ![j, k] ![2 ^ n - j, k] ?_ ?_
  · intro c _ hc; have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext l; fin_cases l
    · simp [blockWeightVec_apply, blockSlice_add, hv0, hammingNorm_add_ones, h0]
    · simp [blockWeightVec_apply, blockSlice_add, hv1, h1]
  · intro c _ hc; have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext l; fin_cases l
    · simp [blockWeightVec_apply, blockSlice_add, hv0, hammingNorm_add_ones, h0,
        Nat.sub_sub_self hj]
    · simp [blockWeightVec_apply, blockSlice_add, hv1, h1]

/-- **Right-block complement symmetry of `subcodeSplitWeight`** on the sharp domain $m < 2^n$
(1-based $1 \le i \le N/2$): for $k \le 2^n$, $S_N^{(i)}(j, k) = S_N^{(i)}(j, N/2 - k)$. -/
theorem subcodeSplitWeight_compl_right {n m j k : ℕ} (hm : m < 2 ^ n) (hk : k ≤ 2 ^ n) :
    subcodeSplitWeight n m j k = subcodeSplitWeight n m j (2 ^ n - k) := by
  rw [subcodeSplitWeight_swap n m j k, subcodeSplitWeight_compl_left hm hk,
    subcodeSplitWeight_swap n m (2 ^ n - k) j]

/-- **Left-block complement symmetry of `polarSplitWeight`** on the sharp domain $r.1 + 1 < 2^n$
(1-based $1 \le i \le N/2 - 1$): for $j \le 2^n$, $A_N^{(i)}(j, k) = A_N^{(i)}(N/2 - j, k)$. -/
theorem polarSplitWeight_compl_left {n : ℕ} {r : Fin (2 ^ (n + 1))} {j k : ℕ}
    (hr : r.1 + 1 < 2 ^ n) (hj : j ≤ 2 ^ n) :
    polarSplitWeight n r j k = polarSplitWeight n r (2 ^ n - j) k := by
  have h1 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r j k
  have h2 := subcodeSplitWeight_eq_polarSplitWeight_add_succ n r (2 ^ n - j) k
  rw [subcodeSplitWeight_compl_left (by omega) hj, subcodeSplitWeight_compl_left hr hj] at h1
  omega

/-- **Right-block complement symmetry of `polarSplitWeight`** on the sharp domain $r.1 + 1 < 2^n$
(1-based $1 \le i \le N/2 - 1$): for $k \le 2^n$, $A_N^{(i)}(j, k) = A_N^{(i)}(j, N/2 - k)$. -/
theorem polarSplitWeight_compl_right {n : ℕ} {r : Fin (2 ^ (n + 1))} {j k : ℕ}
    (hr : r.1 + 1 < 2 ^ n) (hk : k ≤ 2 ^ n) :
    polarSplitWeight n r j k = polarSplitWeight n r j (2 ^ n - k) := by
  rw [polarSplitWeight_swap n r j k, polarSplitWeight_compl_left hr hk,
    polarSplitWeight_swap n r (2 ^ n - k) j]

/-! ### 5. Iterative enumeration algorithm and uniqueness of the MacWilliams system -/

private def invBinom1D (M : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ s ∈ range (j + 1), (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) * f s

private def fwdBinom1D (M : ℕ) (g : ℕ → ℤ) (s : ℕ) : ℤ :=
  ∑ a ∈ range (M - s + 1), (Nat.choose (M - a) s : ℤ) * g a

/-- Computable binomial-inversion solver for the split MacWilliams linear system: given `dualW`
for $\mathbb{C}_{2M}^{\perp(l)} = \mathbb{C}_{2M}^{(2M + 2 - l)}$ on blocks of size $M = 2^n$,
computes the unique solution $S_{2M}^{(l)}(j, k)$ for 0-based index `m = l - 1`. -/
def solveSplitMacWilliams (n m : ℕ) (dualW : ℕ → ℕ → ℕ) (j k : ℕ) : ℕ :=
  if j ≤ 2 ^ n ∧ k ≤ 2 ^ n then
    (invBinom1D (2 ^ n)
      (fun s ↦ (2 : ℤ) ^ s * invBinom1D (2 ^ n)
        (fun t ↦ (2 : ℤ) ^ t *
          fwdBinom1D (2 ^ n) (fun a ↦ fwdBinom1D (2 ^ n) (fun b ↦ (dualW a b : ℤ)) t) s) k)
      j).toNat / 2 ^ m
  else 0

/-- Definitional formula for `solveSplitMacWilliams`. -/
theorem solveSplitMacWilliams_def (n m : ℕ) (dualW : ℕ → ℕ → ℕ) (j k : ℕ) :
    solveSplitMacWilliams n m dualW j k =
      if j ≤ 2 ^ n ∧ k ≤ 2 ^ n then
        (∑ s ∈ range (j + 1), (-1 : ℤ) ^ (j - s) * (Nat.choose (2 ^ n - s) (2 ^ n - j) : ℤ) *
          ((2 : ℤ) ^ s * ∑ t ∈ range (k + 1),
            (-1 : ℤ) ^ (k - t) * (Nat.choose (2 ^ n - t) (2 ^ n - k) : ℤ) *
              ((2 : ℤ) ^ t * ∑ a ∈ range (2 ^ n - s + 1), (Nat.choose (2 ^ n - a) s : ℤ) *
                ∑ b ∈ range (2 ^ n - t + 1),
                  (Nat.choose (2 ^ n - b) t : ℤ) * (dualW a b : ℤ)))).toNat / 2 ^ m
      else 0 := by rfl

private def stepSubcodeSplitWeight (n : ℕ) (subW : ℕ → ℕ → ℕ) (m j k : ℕ) : ℕ :=
  if m = 0 then (2 ^ n).choose j * (2 ^ n).choose k
  else if m < 2 ^ n then
    solveSplitMacWilliams n m (fun a b ↦ if a = b then subW (2 ^ n - m) a else 0) j k
  else if j = k then subW (m - 2 ^ n) j else 0

/-- Computable 1D subcode weight enumerator $S_{2^n}^{(i)}(d)$ (`m = i - 1`, 0-based), computed by
structural recursion on $n$ by summing the two-block enumerator along $j + k = d$. -/
def computeSubcodeWeight : ℕ → ℕ → ℕ → ℕ
  | 0, m, d => if m = 0 then (if d ≤ 1 then 1 else 0) else (if d = 0 then 1 else 0)
  | n + 1, m, d =>
    ∑ jk ∈ antidiagonal d, stepSubcodeSplitWeight n (computeSubcodeWeight n) m jk.1 jk.2

/-- Computable two-block subcode split weight enumerator $S_{2^{n+1}}^{(l)}(j, k)$ (`m = l - 1`,
0-based) produced by the iterative enumeration algorithm. -/
def algo1SubcodeSplitWeight (n m j k : ℕ) : ℕ :=
  stepSubcodeSplitWeight n (computeSubcodeWeight n) m j k

/-- Definitional formula for `algo1SubcodeSplitWeight`. -/
theorem algo1SubcodeSplitWeight_def (n m j k : ℕ) :
    algo1SubcodeSplitWeight n m j k =
      if m = 0 then (2 ^ n).choose j * (2 ^ n).choose k
      else if m < 2 ^ n then
        solveSplitMacWilliams n m
          (fun a b ↦ if a = b then computeSubcodeWeight n (2 ^ n - m) a else 0) j k
      else if j = k then computeSubcodeWeight n (m - 2 ^ n) j else 0 := by rfl

/-- Computable 1D polar spectrum $A_{2^n}^{(i)}(d)$ (`r = ⟨i - 1, _⟩`, 0-based), computed via
$A_N^{(i)}(d) = S_N^{(i)}(d) - S_N^{(i+1)}(d)$. -/
def computePolarSpectrum (n : ℕ) (r : Fin (2 ^ n)) (d : ℕ) : ℕ :=
  computeSubcodeWeight n r.1 d - computeSubcodeWeight n (r.1 + 1) d

/-- Definitional formula for `computePolarSpectrum`. -/
theorem computePolarSpectrum_def (n : ℕ) (r : Fin (2 ^ n)) (d : ℕ) :
    computePolarSpectrum n r d =
      computeSubcodeWeight n r.1 d - computeSubcodeWeight n (r.1 + 1) d := by rfl

/-- Computable two-block split polar spectrum $A_{2^{n+1}}^{(l)}(j, k)$ (`r = ⟨l - 1, _⟩`,
0-based) produced by the iterative enumeration algorithm. -/
def algo1PolarSplitWeight (n : ℕ) (r : Fin (2 ^ (n + 1))) (j k : ℕ) : ℕ :=
  if r.1 < 2 ^ n then
    algo1SubcodeSplitWeight n r.1 j k - algo1SubcodeSplitWeight n (r.1 + 1) j k
  else if j = k then
    computeSubcodeWeight n (r.1 - 2 ^ n) j - computeSubcodeWeight n (r.1 - 2 ^ n + 1) j
  else 0

/-- Definitional formula for `algo1PolarSplitWeight`. -/
theorem algo1PolarSplitWeight_def (n : ℕ) (r : Fin (2 ^ (n + 1))) (j k : ℕ) :
    algo1PolarSplitWeight n r j k =
      if r.1 < 2 ^ n then
        algo1SubcodeSplitWeight n r.1 j k - algo1SubcodeSplitWeight n (r.1 + 1) j k
      else if j = k then
        computeSubcodeWeight n (r.1 - 2 ^ n) j - computeSubcodeWeight n (r.1 - 2 ^ n + 1) j
      else 0 := by rfl

private lemma invBinom1D_eq_sum_full {M j : ℕ} (hj : j ≤ M) (f : ℕ → ℤ) :
    invBinom1D M f j =
      ∑ s ∈ range (M + 1), (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) * f s := by
  dsimp only [invBinom1D]; refine sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
  · rw [mem_range] at hs ⊢; omega
  · rw [mem_range] at hs hnot; simp [Nat.choose_eq_zero_of_lt (by omega : M - s < M - j)]

private lemma fwdBinom1D_eq_sum_full {M s : ℕ} (hs : s ≤ M) (g : ℕ → ℤ) :
    fwdBinom1D M g s = ∑ a ∈ range (M + 1), (Nat.choose (M - a) s : ℤ) * g a := by
  dsimp only [fwdBinom1D]; refine sum_subset (fun a ha ↦ ?_) (fun a ha hnot ↦ ?_)
  · rw [mem_range] at ha ⊢; omega
  · rw [mem_range] at ha hnot; simp [Nat.choose_eq_zero_of_lt (by omega : M - a < s)]

private lemma invBinom1D_binomial_transform {M j : ℕ} (hj : j ≤ M) (W : ℕ → ℤ) :
    invBinom1D M (fun s ↦ ∑ a ∈ range (M + 1), (Nat.choose (M - a) (M - s) : ℤ) * W a) j =
      W j := by
  rw [invBinom1D_eq_sum_full hj]
  have hexpand : (∑ s ∈ range (M + 1), (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
        ∑ a ∈ range (M + 1), (Nat.choose (M - a) (M - s) : ℤ) * W a) =
      ∑ a ∈ range (M + 1), W a * ∑ s ∈ range (M + 1),
          (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
            (Nat.choose (M - a) (M - s) : ℤ) := by
    simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun s _ ↦ by ring
  rw [hexpand]
  have horth : ∀ a ∈ range (M + 1), (∑ s ∈ range (M + 1),
        (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
          (Nat.choose (M - a) (M - s) : ℤ)) = if a = j then 1 else 0 := by
    intro a ha; have ha' : a ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ha)
    by_cases haj : a ≤ j
    · have hIcc : (∑ s ∈ range (M + 1), (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
              (Nat.choose (M - a) (M - s) : ℤ)) =
          ∑ s ∈ Icc a j, (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
              (Nat.choose (M - a) (M - s) : ℤ) := by
        symm; refine sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
        · rw [mem_Icc] at hs; exact mem_range.mpr (by omega)
        · rw [mem_range] at hs; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · simp [Nat.choose_eq_zero_of_lt (by omega : M - a < M - s)]
          · simp [Nat.choose_eq_zero_of_lt (by omega : M - s < M - j)]
      have hsub : (∑ s ∈ Icc a j, (-1 : ℤ) ^ (j - s) * (Nat.choose (M - s) (M - j) : ℤ) *
              (Nat.choose (M - a) (M - s) : ℤ)) =
          ∑ r ∈ range (j - a + 1),
            (Nat.choose (M - a) (M - j) : ℤ) * ((-1 : ℤ) ^ r * (Nat.choose (j - a) r : ℤ)) := by
        refine sum_nbij' (fun s ↦ j - s) (fun r ↦ j - r) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Icc, mem_range] at hs ⊢; omega
        · intro r hr; simp only [mem_Icc, mem_range] at hr ⊢; omega
        · intro s hs; simp only [mem_Icc] at hs; omega
        · intro r hr; simp only [mem_range] at hr; omega
        · intro s hs; simp only [mem_Icc] at hs
          have hch : (M - s).choose (M - j) * (M - a).choose (M - s) =
              (M - a).choose (M - j) * (j - a).choose (j - s) := by
            rw [mul_comm, Nat.choose_mul (by omega : M - j ≤ M - s),
              show M - a - (M - j) = j - a by omega, show M - s - (M - j) = j - s by omega]
          have hchZ : ((M - s).choose (M - j) : ℤ) * ((M - a).choose (M - s) : ℤ) =
              ((M - a).choose (M - j) : ℤ) * ((j - a).choose (j - s) : ℤ) := by exact_mod_cast hch
          rw [mul_assoc, hchZ]; ring
      rw [hIcc, hsub, ← mul_sum, Int.alternating_sum_range_choose]
      by_cases heq : a = j
      · subst heq; simp
      · simp [show j - a ≠ 0 by omega, heq]
    · simp only [show a ≠ j by omega, ↓reduceIte]; refine sum_eq_zero fun s hs ↦ ?_
      rw [mem_range] at hs
      by_cases hsj : s ≤ j
      · simp [Nat.choose_eq_zero_of_lt (by omega : M - a < M - s)]
      · simp [Nat.choose_eq_zero_of_lt (by omega : M - s < M - j)]
  rw [sum_congr rfl fun a ha ↦ by rw [horth a ha]]; simp [hj]

private lemma invBinom1D_scale {M j : ℕ} (c : ℤ) (f : ℕ → ℤ) :
    invBinom1D M (fun s ↦ c * f s) j = c * invBinom1D M f j := by
  dsimp only [invBinom1D]; rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring

/-- **Uniqueness and explicit formula for solutions of the split MacWilliams linear system**: if
`W : ℕ → ℕ → ℕ` vanishes outside $\llbracket 0, 2^n \rrbracket^2$ and satisfies the division-free
binomial split MacWilliams equations against `dualW` at index `m ≤ 2 ^ (n + 1)`, then
`W = solveSplitMacWilliams n m dualW`. -/
theorem eq_solveSplitMacWilliams_of_splitMacWilliams {n m : ℕ} (hm : m ≤ 2 ^ (n + 1))
    (dualW W : ℕ → ℕ → ℕ) (hzero : ∀ j k, ¬ (j ≤ 2 ^ n ∧ k ≤ 2 ^ n) → W j k = 0)
    (heq : ∀ s ≤ 2 ^ n, ∀ t ≤ 2 ^ n,
      2 ^ (2 ^ (n + 1) - m) * ∑ a ∈ range (2 ^ n + 1), ∑ b ∈ range (2 ^ n + 1),
          Nat.choose (2 ^ n - a) s * Nat.choose (2 ^ n - b) t * dualW a b =
      2 ^ (2 ^ (n + 1) - s - t) * ∑ a ∈ range (2 ^ n + 1), ∑ b ∈ range (2 ^ n + 1),
          Nat.choose (2 ^ n - a) (2 ^ n - s) * Nat.choose (2 ^ n - b) (2 ^ n - t) * W a b)
    (j k : ℕ) : W j k = solveSplitMacWilliams n m dualW j k := by
  dsimp only [solveSplitMacWilliams]; split_ifs with hjk
  · rcases hjk with ⟨hj, hk⟩
    let F : ℕ → ℕ → ℤ := fun s t ↦
      fwdBinom1D (2 ^ n) (fun a ↦ fwdBinom1D (2 ^ n) (fun b ↦ (dualW a b : ℤ)) t) s
    have hsys (s t : ℕ) (hs : s ≤ 2 ^ n) (ht : t ≤ 2 ^ n) :
        (2 : ℤ) ^ s * ((2 : ℤ) ^ t * F s t) = (2 : ℤ) ^ m *
          ∑ b ∈ range (2 ^ n + 1), (Nat.choose (2 ^ n - b) (2 ^ n - t) : ℤ) *
            ∑ a ∈ range (2 ^ n + 1), (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) * (W a b : ℤ) := by
      have hF : F s t = ∑ a ∈ range (2 ^ n + 1), ∑ b ∈ range (2 ^ n + 1),
          (Nat.choose (2 ^ n - a) s : ℤ) * (Nat.choose (2 ^ n - b) t : ℤ) * (dualW a b : ℤ) := by
        dsimp only [F]; rw [fwdBinom1D_eq_sum_full hs]; refine sum_congr rfl fun a _ ↦ ?_
        rw [fwdBinom1D_eq_sum_full ht, mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
      have hZ : (2 : ℤ) ^ (2 ^ (n + 1) - m) * F s t = (2 : ℤ) ^ (2 ^ (n + 1) - s - t) *
          ∑ a ∈ range (2 ^ n + 1), ∑ b ∈ range (2 ^ n + 1),
            (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) *
              (Nat.choose (2 ^ n - b) (2 ^ n - t) : ℤ) * (W a b : ℤ) := by
        rw [hF]; exact_mod_cast heq s hs t ht
      have h2N : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      refine mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 ^ (n + 1) - m) ≠ 0) ?_
      calc (2 : ℤ) ^ (2 ^ (n + 1) - m) * ((2 : ℤ) ^ s * ((2 : ℤ) ^ t * F s t))
          = (2 : ℤ) ^ (s + t) * ((2 : ℤ) ^ (2 ^ (n + 1) - m) * F s t) := by rw [pow_add]; ring
        _ = (2 : ℤ) ^ (2 ^ (n + 1)) * ∑ a ∈ range (2 ^ n + 1), ∑ b ∈ range (2 ^ n + 1),
              (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) *
                (Nat.choose (2 ^ n - b) (2 ^ n - t) : ℤ) * (W a b : ℤ) := by
              rw [hZ, ← mul_assoc, ← pow_add,
                show s + t + (2 ^ (n + 1) - s - t) = 2 ^ (n + 1) by omega]
        _ = (2 : ℤ) ^ (2 ^ (n + 1) - m) * ((2 : ℤ) ^ m *
              ∑ b ∈ range (2 ^ n + 1), (Nat.choose (2 ^ n - b) (2 ^ n - t) : ℤ) *
                ∑ a ∈ range (2 ^ n + 1),
                  (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) * (W a b : ℤ)) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]; congr 1
              rw [sum_comm]; simp_rw [mul_sum]
              exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by ring
    have hinner (s : ℕ) (hs : s ≤ 2 ^ n) :
        (2 : ℤ) ^ s * invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ t * F s t) k =
          (2 : ℤ) ^ m * ∑ a ∈ range (2 ^ n + 1),
            (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) * (W a k : ℤ) := by
      have heq1 : (2 : ℤ) ^ s * invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ t * F s t) k =
          invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ m *
            ∑ b ∈ range (2 ^ n + 1), (Nat.choose (2 ^ n - b) (2 ^ n - t) : ℤ) *
              ∑ a ∈ range (2 ^ n + 1),
                (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) * (W a b : ℤ)) k := by
        rw [← invBinom1D_scale]; dsimp only [invBinom1D]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [hsys s t hs (by rw [mem_range] at ht; omega)]
      rw [heq1, invBinom1D_scale, invBinom1D_binomial_transform hk]
    have houter : invBinom1D (2 ^ n)
        (fun s ↦ (2 : ℤ) ^ s * invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ t * F s t) k) j =
        (2 : ℤ) ^ m * (W j k : ℤ) := by
      have heq2 : invBinom1D (2 ^ n)
          (fun s ↦ (2 : ℤ) ^ s * invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ t * F s t) k) j =
          invBinom1D (2 ^ n) (fun s ↦ (2 : ℤ) ^ m *
            ∑ a ∈ range (2 ^ n + 1),
              (Nat.choose (2 ^ n - a) (2 ^ n - s) : ℤ) * (W a k : ℤ)) j := by
        rw [invBinom1D, invBinom1D]; refine sum_congr rfl fun s hs ↦ ?_
        rw [hinner s (by rw [mem_range] at hs; omega)]
      rw [heq2, invBinom1D_scale, invBinom1D_binomial_transform hj]
    change _ = (invBinom1D (2 ^ n)
      (fun s ↦ (2 : ℤ) ^ s * invBinom1D (2 ^ n) (fun t ↦ (2 : ℤ) ^ t * F s t) k) j).toNat / 2 ^ m
    rw [houter]
    have hnat : ((2 : ℤ) ^ m * (W j k : ℤ)).toNat = 2 ^ m * W j k := by
      have : ((2 ^ m * W j k : ℕ) : ℤ) = (2 : ℤ) ^ m * (W j k : ℤ) := by push_cast; rfl
      rw [← this, Int.toNat_natCast]
    rw [hnat, Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]
  · exact hzero j k hjk

private lemma subcodeSplitWeight_zero (n j k : ℕ) :
    subcodeSplitWeight n 0 j k = (2 ^ n).choose j * (2 ^ n).choose k := by
  classical
  rw [subcodeSplitWeight_eq_multiBlockWeightDistribution, polarSubcode_zero,
    multiBlockWeightDistribution_eq_card_filter]
  have hcard : (2 ^ n).choose j * (2 ^ n).choose k =
      (((univ : Finset (Fin (2 ^ n))).powersetCard j) ×ˢ
        ((univ : Finset (Fin (2 ^ n))).powersetCard k)).card := by
    simp [card_product, card_powersetCard]
  rw [hcard]
  refine card_nbij'
    (fun c ↦
      (univ.filter fun t : Fin (2 ^ n) ↦
        blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 0 t ≠ 0,
       univ.filter fun t : Fin (2 ^ n) ↦
        blockSlice (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) c 1 t ≠ 0))
    (fun pq s ↦ match (halfSplitEquiv n).symm s with
      | .inl t => if t ∈ pq.1 then 1 else 0 | .inr t => if t ∈ pq.2 then 1 else 0) ?_ ?_ ?_ ?_
  · intro c hc; rw [mem_coe, mem_filter, Set.Finite.mem_toFinset] at hc
    have h0 := congrFun hc.2 0; have h1 := congrFun hc.2 1
    simp only [blockWeightVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [mem_coe, mem_product, mem_powersetCard_univ, mem_powersetCard_univ]; exact ⟨h0, h1⟩
  · intro pq hpq
    rw [mem_coe, mem_product, mem_powersetCard_univ, mem_powersetCard_univ] at hpq
    rw [mem_coe, mem_filter, Set.Finite.mem_toFinset]
    have hsupp (S : Finset (Fin (2 ^ n))) :
        (univ.filter fun t : Fin (2 ^ n) ↦ (if t ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
      ext t; by_cases ht : t ∈ S <;> simp [ht]
    refine ⟨trivial, ?_⟩; ext l; fin_cases l
    · simp only [Fin.zero_eta, blockWeightVec_apply, blockSlice_zero_eq_halfSplit_inl,
        Equiv.symm_apply_apply, Matrix.cons_val_zero]
      exact (congrArg card (hsupp pq.1)).trans hpq.1
    · simp only [Fin.mk_one, blockWeightVec_apply, blockSlice_one_eq_halfSplit_inr,
        Equiv.symm_apply_apply, Matrix.cons_val_one]
      exact (congrArg card (hsupp pq.2)).trans hpq.2
  · intro c _; ext s; obtain ⟨t | t, rfl⟩ := (halfSplitEquiv n).surjective s
    · simp only [Equiv.symm_apply_apply, mem_filter, mem_univ, true_and,
        blockSlice_zero_eq_halfSplit_inl]
      generalize c (halfSplitEquiv n (.inl t)) = a; revert a; decide
    · simp only [Equiv.symm_apply_apply, mem_filter, mem_univ, true_and,
        blockSlice_one_eq_halfSplit_inr]
      generalize c (halfSplitEquiv n (.inr t)) = a; revert a; decide
  · rintro ⟨S₁, S₂⟩ _; dsimp only; apply Prod.ext
    · rw [blockSlice_zero_eq_halfSplit_inl]; ext t; by_cases ht : t ∈ S₁ <;> simp [ht]
    · rw [blockSlice_one_eq_halfSplit_inr]; ext t; by_cases ht : t ∈ S₂ <;> simp [ht]

private lemma weightDistribution_polarSubcode_zero_level (m d : ℕ) :
    (polarSubcode 0 m : Set (Fin (2 ^ 0) → ZMod 2)).weightDistribution d =
      computeSubcodeWeight 0 m d := by
  classical
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), computeSubcodeWeight]
  by_cases hm : m = 0
  · subst hm; rw [polarSubcode_zero]; simp only [↓reduceIte]
    have htop : (Set.toFinite ((⊤ : Submodule (ZMod 2) (Fin (2 ^ 0) → ZMod 2)) :
        Set (Fin (2 ^ 0) → ZMod 2))).toFinset = univ := by ext x; simp
    rw [htop]
    by_cases hd : d ≤ 1
    · simp only [hd, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;> decide
    · simp only [hd, ↓reduceIte]; rw [card_eq_zero, filter_eq_empty_iff]; intro x _ hwt
      have hle := hammingNorm_le_card_fintype (x := x); rw [Fintype.card_fin] at hle; omega
  · simp only [hm, ↓reduceIte]
    have hbot : polarSubcode 0 m = ⊥ := le_bot_iff.mp
      ((polarSubcode_antitone 0 (by omega : 2 ^ 0 ≤ m)).trans (polarSubcode_two_pow 0).le)
    have hbot_fs : (Set.toFinite ((⊥ : Submodule (ZMod 2) (Fin (2 ^ 0) → ZMod 2)) :
        Set (Fin (2 ^ 0) → ZMod 2))).toFinset = {0} := by ext x; simp
    rw [hbot, hbot_fs]
    by_cases hd : d = 0
    · subst hd; decide
    · simp only [hd, ↓reduceIte]; rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hwt; rw [mem_singleton] at hx; subst hx
      rw [hammingNorm_zero] at hwt; exact hd hwt.symm

private lemma stepSubcodeSplitWeight_eq_of_ih {n : ℕ}
    (ih : ∀ m d : ℕ, computeSubcodeWeight n m d =
      (polarSubcode n m : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution d) (m j k : ℕ) :
    stepSubcodeSplitWeight n (computeSubcodeWeight n) m j k = subcodeSplitWeight n m j k := by
  dsimp only [stepSubcodeSplitWeight]
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]; exact (subcodeSplitWeight_zero n j k).symm
  · simp only [hm0, ↓reduceIte]
    by_cases hmlt : m < 2 ^ n
    · simp only [hmlt, ↓reduceIte]
      have h2N : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hdual_fn :
          (fun a b ↦ if a = b then computeSubcodeWeight n (2 ^ n - m) a else 0) =
            subcodeSplitWeight n (2 ^ (n + 1) - m) := by
        ext a b; rw [subcodeSplitWeight_eq_ite_weightDistribution (by omega), ih (2 ^ n - m) a,
          show 2 ^ (n + 1) - m - 2 ^ n = 2 ^ n - m by omega]
      rw [hdual_fn]; symm
      refine eq_solveSplitMacWilliams_of_splitMacWilliams (by omega)
        (subcodeSplitWeight n (2 ^ (n + 1) - m)) (subcodeSplitWeight n m) ?_ ?_ j k
      · intro a b hab; rw [not_and_or, not_le, not_le] at hab; rw [subcodeSplitWeight_def]
        rcases hab with ha | hb
        · exact Set.splitWeightDistribution_eq_zero_of_lt_left _
            (by rw [card_leftHalfEmbedded]; exact ha)
        · exact Set.splitWeightDistribution_eq_zero_of_lt_right _
            (by rw [card_leftHalfEmbedded_compl]; exact hb)
      · intro s hs t ht; exact theorem5_splitMacWilliams_polarSubcode_nat hs ht
    · simp only [hmlt, ↓reduceIte]
      rw [subcodeSplitWeight_eq_ite_weightDistribution (Nat.le_of_not_lt hmlt), ih (m - 2 ^ n) j]

/-- **Correctness of `computeSubcodeWeight`**: agrees with `Set.weightDistribution` on
`polarSubcode n m` for all $n, m, d$. -/
theorem computeSubcodeWeight_eq :
    ∀ n m d : ℕ, computeSubcodeWeight n m d =
      (polarSubcode n m : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution d
  | 0, m, d => (weightDistribution_polarSubcode_zero_level m d).symm
  | n + 1, m, d => by
    rw [computeSubcodeWeight, ← Set.sum_splitWeightDistribution_eq_weightDistribution
      (polarSubcode (n + 1) m : Set (Fin (2 ^ (n + 1)) → ZMod 2)) (leftHalfEmbedded n) d]
    exact sum_congr rfl fun jk _ ↦
      stepSubcodeSplitWeight_eq_of_ih (computeSubcodeWeight_eq n) m jk.1 jk.2

/-- **Correctness of `computePolarSpectrum`**: agrees with `polarSpectrum` for all $n, r, d$. -/
theorem computePolarSpectrum_eq (n : ℕ) (r : Fin (2 ^ n)) (d : ℕ) :
    computePolarSpectrum n r d = polarSpectrum n r d := by
  classical
  rw [computePolarSpectrum_def, computeSubcodeWeight_eq, computeSubcodeWeight_eq,
    polarSpectrum_def]
  simp_rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  rw [card_filter_polarSubcode_eq_add r (fun x ↦ hammingNorm x = d), Nat.add_sub_cancel_right]

/-- **Correctness of the iterative enumeration algorithm on subcodes**: `algo1SubcodeSplitWeight`
equals `subcodeSplitWeight` for all $n, m, j, k$. -/
theorem algo1SubcodeSplitWeight_eq (n m j k : ℕ) :
    algo1SubcodeSplitWeight n m j k = subcodeSplitWeight n m j k :=
  stepSubcodeSplitWeight_eq_of_ih (computeSubcodeWeight_eq n) m j k

/-- **Correctness of the iterative enumeration algorithm on polar subcodes**:
`algo1PolarSplitWeight` equals `polarSplitWeight` for all $n, r, j, k$. -/
theorem algo1PolarSplitWeight_eq (n : ℕ) (r : Fin (2 ^ (n + 1))) (j k : ℕ) :
    algo1PolarSplitWeight n r j k = polarSplitWeight n r j k := by
  rw [algo1PolarSplitWeight_def]
  by_cases hr : r.1 < 2 ^ n
  · simp only [hr, ↓reduceIte, algo1SubcodeSplitWeight_eq,
      subcodeSplitWeight_eq_polarSplitWeight_add_succ n r j k, Nat.add_sub_cancel_right]
  · have hrge : 2 ^ n ≤ r.1 := Nat.le_of_not_lt hr
    simp only [hr, ↓reduceIte, polarSplitWeight_eq_ite_polarSpectrum hrge]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      exact computePolarSpectrum_eq n
        ⟨r.1 - 2 ^ n, Nat.sub_lt_left_of_lt_add hrge (by simpa [two_mul, pow_succ'] using r.2)⟩ k
    · simp [hjk]

/-! ### 6. Boundary counterexamples, zero-block-weight witness, and $N = 16$ evaluations -/

/-- Zero-block-weight witness at $N = 16$ (`n = 3`, $i = 1$, `r = ⟨0, _⟩`):
$A_{16}^{(1)}(1, 0) = 8$, showing $d_2 = 0 \notin \llbracket 1, M \rrbracket$ occurs in
$\mathbb{D}_{16}^{(1)}$. -/
theorem polarSplitWeight_sixteen_first_one_zero :
    polarSplitWeight 3 ⟨0, by decide⟩ 1 0 = 8 := by rw [← algo1PolarSplitWeight_eq]; decide

/-- Counterexample to simultaneous block complementation of $A_N^{(i)}$ at $i = N$ (`n = 3`,
$N = 16$, $i = 16$): $A_{16}^{(16)}(8, 8) = 1$ while $A_{16}^{(16)}(0, 0) = 0$. -/
theorem polarSplitWeight_compl_both_counterexample :
    polarSplitWeight 3 ⟨15, by decide⟩ 8 8 = 1 ∧ polarSplitWeight 3 ⟨15, by decide⟩ 0 0 = 0 ∧
      polarSplitWeight 3 ⟨15, by decide⟩ 8 8 ≠
        polarSplitWeight 3 ⟨15, by decide⟩ (8 - 8) (8 - 8) := by
  simp only [← algo1PolarSplitWeight_eq]; decide

/-- Counterexample to single-block complementation of $S_N^{(i)}$ at $i = N/2 + 1$ (`n = 3`,
$N = 16$, $i = 9$): $S_{16}^{(9)}(0, 0) = 1$ while $S_{16}^{(9)}(0, 8) = 0$. -/
theorem subcodeSplitWeight_compl_right_counterexample :
    subcodeSplitWeight 3 8 0 0 = 1 ∧ subcodeSplitWeight 3 8 0 8 = 0 ∧
      subcodeSplitWeight 3 8 0 0 ≠ subcodeSplitWeight 3 8 0 (8 - 0) := by
  simp only [← algo1SubcodeSplitWeight_eq]; decide

/-- Counterexample to single-block complementation of $A_N^{(i)}$ at $i = N/2 + 1$ (`n = 3`,
$N = 16$, $i = 9$): $A_{16}^{(9)}(1, 1) = 8$ while $A_{16}^{(9)}(1, 7) = 0$. -/
theorem polarSplitWeight_compl_right_upper_counterexample :
    polarSplitWeight 3 ⟨8, by decide⟩ 1 1 = 8 ∧ polarSplitWeight 3 ⟨8, by decide⟩ 1 7 = 0 ∧
      polarSplitWeight 3 ⟨8, by decide⟩ 1 1 ≠ polarSplitWeight 3 ⟨8, by decide⟩ 1 (8 - 1) := by
  simp only [← algo1PolarSplitWeight_eq]; decide

/-- Counterexample to single-block complementation of $A_N^{(i)}$ at $i = N/2$ (`n = 3`,
$N = 16$, $i = 8$): $A_{16}^{(8)}(8, 0) = 1$ while $A_{16}^{(8)}(8, 8) = 0$. -/
theorem polarSplitWeight_compl_right_mid_counterexample :
    polarSplitWeight 3 ⟨7, by decide⟩ 8 0 = 1 ∧ polarSplitWeight 3 ⟨7, by decide⟩ 8 8 = 0 ∧
      polarSplitWeight 3 ⟨7, by decide⟩ 8 0 ≠ polarSplitWeight 3 ⟨7, by decide⟩ 8 (8 - 0) := by
  simp only [← algo1PolarSplitWeight_eq]; decide

/-- Euclidean self-duality of $\mathbb{C}_{16}^{(9)}$ (`polarSubcode 4 8`). -/
theorem euclideanDual_polarSubcode_four_eight :
    Submodule.euclideanDual (polarSubcode 4 8) = polarSubcode 4 8 := by
  rw [euclideanDual_polarSubcode]; rfl

/-- Split polar spectrum evaluations for $N = 16$ and lower-half indices $i = 1, 2, 3$, including
$A_{16}^{(2)}(2, 2) = A_{16}^{(2)}(2, 6) = A_{16}^{(2)}(6, 2) = A_{16}^{(2)}(6, 6) = 384$. -/
theorem table1_polarSplitWeight_lower :
    polarSplitWeight 3 ⟨0, by decide⟩ 1 0 = 8 ∧ polarSplitWeight 3 ⟨0, by decide⟩ 3 0 = 56 ∧
      polarSplitWeight 3 ⟨0, by decide⟩ 2 1 = 224 ∧ polarSplitWeight 3 ⟨0, by decide⟩ 4 1 = 560 ∧
      polarSplitWeight 3 ⟨0, by decide⟩ 3 2 = 1568 ∧
      polarSplitWeight 3 ⟨0, by decide⟩ 4 3 = 3920 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 2 0 = 16 ∧ polarSplitWeight 3 ⟨1, by decide⟩ 4 0 = 32 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 1 1 = 32 ∧ polarSplitWeight 3 ⟨1, by decide⟩ 3 1 = 224 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 2 2 = 384 ∧ polarSplitWeight 3 ⟨1, by decide⟩ 2 6 = 384 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 6 2 = 384 ∧ polarSplitWeight 3 ⟨1, by decide⟩ 6 6 = 384 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 4 2 = 992 ∧ polarSplitWeight 3 ⟨1, by decide⟩ 3 3 = 1568 ∧
      polarSplitWeight 3 ⟨1, by decide⟩ 4 4 = 2432 ∧ polarSplitWeight 3 ⟨2, by decide⟩ 2 0 = 8 ∧
      polarSplitWeight 3 ⟨2, by decide⟩ 4 0 = 16 ∧ polarSplitWeight 3 ⟨2, by decide⟩ 1 1 = 16 ∧
      polarSplitWeight 3 ⟨2, by decide⟩ 3 1 = 112 ∧ polarSplitWeight 3 ⟨2, by decide⟩ 2 2 = 192 ∧
      polarSplitWeight 3 ⟨2, by decide⟩ 4 2 = 496 ∧ polarSplitWeight 3 ⟨2, by decide⟩ 3 3 = 784 ∧
      polarSplitWeight 3 ⟨2, by decide⟩ 4 4 = 1216 := by
  simp only [← algo1PolarSplitWeight_eq]; decide

/-- Split polar spectrum evaluations for $N = 16$ and upper-half indices $i = 9, \dots, 16$. -/
theorem table1_polarSplitWeight_upper :
    polarSplitWeight 3 ⟨8, by decide⟩ 1 1 = 8 ∧ polarSplitWeight 3 ⟨8, by decide⟩ 7 7 = 8 ∧
      polarSplitWeight 3 ⟨8, by decide⟩ 3 3 = 56 ∧ polarSplitWeight 3 ⟨8, by decide⟩ 5 5 = 56 ∧
      polarSplitWeight 3 ⟨9, by decide⟩ 2 2 = 16 ∧ polarSplitWeight 3 ⟨9, by decide⟩ 6 6 = 16 ∧
      polarSplitWeight 3 ⟨9, by decide⟩ 4 4 = 32 ∧ polarSplitWeight 3 ⟨10, by decide⟩ 2 2 = 8 ∧
      polarSplitWeight 3 ⟨10, by decide⟩ 6 6 = 8 ∧ polarSplitWeight 3 ⟨10, by decide⟩ 4 4 = 16 ∧
      polarSplitWeight 3 ⟨11, by decide⟩ 4 4 = 16 ∧ polarSplitWeight 3 ⟨12, by decide⟩ 2 2 = 4 ∧
      polarSplitWeight 3 ⟨12, by decide⟩ 6 6 = 4 ∧ polarSplitWeight 3 ⟨13, by decide⟩ 4 4 = 4 ∧
      polarSplitWeight 3 ⟨14, by decide⟩ 4 4 = 2 ∧
      polarSplitWeight 3 ⟨15, by decide⟩ 8 8 = 1 := by
  simp only [← algo1PolarSplitWeight_eq]; decide

end Papers.arxiv_2003_13320
