module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vatsal Pramod Jha, Udaya Parampalli, Abhay
   Kumar Singh, "A Symbol-Pair Decoder for CSS Codes", arXiv:2409.10979 (v1),
   https://arxiv.org/abs/2409.10979. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.Hull

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Cyclic Shifts, Symplectic Weight, Symbol-Pair Metric, and Lemma 1

This module formalizes the cyclic shift operators, the canonical symplectic weight and symbol-pair
metric identities, Equation (1), and Lemma 1 from Sections 1 and 2.2 of
V. P. Jha, U. Parampalli, and A. K. Singh, *"A Symbol-Pair Decoder for CSS Codes"*
(`arXiv:2409.10979v1`), built on canonical `TauCeti` and `PaperLib` carriers
(`TauCeti.cyclicShiftEquiv`, `TauCeti.symplecticWeight`, `TauCeti.bSymbolWeight 2`,
`TauCeti.bSymbolDist 2`, `TauCeti.bSymbolMinDist 2`) under standard Lean axioms:

1. **Cyclic shift operators on binary words**: `rightCyclicShift` ($R(a)_i = a_{(i - 1) \bmod n}$)
   and `leftCyclicShift` ($L(c)_i = c_{(i + 1) \bmod n}$), inverse and Hamming weight invariance
   identities, Euclidean dot-product adjointness and shift invariance, and closure of binary cyclic
   codes under both shifts.
2. **Symplectic weight and symbol-pair read vectors**: transparent paper aliases `symplecticWeight`
   (`TauCeti.symplecticWeight`), `symbolPairWeight` (`TauCeti.bSymbolWeight 2`), `symbolPairDist`
   (`TauCeti.bSymbolDist 2`), and `symbolPairMinDist` (`TauCeti.bSymbolMinDist 2`), together with
   `symbolPairReadVec` ($\pi(c) = (c, L(c))$), Equation (1)
   (`symbolPairWeight_eq_symplecticWeight_leftCyclicShift`:
   $\mathrm{wt}_{\mathrm{sp}}(c) = \mathrm{wt}_{\mathrm{symp}}(c \mid L(c))$), and the exact binary
   identities $2\,\mathrm{wt}_{\mathrm{symp}}(a \mid b) = \mathrm{wt}_{\mathrm{H}}(a) +
   \mathrm{wt}_{\mathrm{H}}(b) + \mathrm{wt}_{\mathrm{H}}(a + b)$ and
   $2\,\mathrm{wt}_{\mathrm{sp}}(c) = 2\,\mathrm{wt}_{\mathrm{H}}(c) +
   \mathrm{wt}_{\mathrm{H}}(c + L(c))$.
3. **Hamming-to-symbol-pair metric bounds (Lemma 1)**:
   `hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul`,
   `hammingDist_add_one_le_symbolPairDist_and_le_two_mul`, and code minimum distance bounds
   `hammingMinDist_le_symbolPairMinDist`, `symbolPairMinDist_le_two_mul_hammingMinDist`, and
   `hammingMinDist_add_one_le_symbolPairMinDist` (holding under the sharp hypothesis
   $\mathrm{d}_{\mathrm{H}}(C) < n$, including codes containing the all-ones codeword).

## Main declarations

* `Papers.arxiv_2409_10979.rightCyclicShift`, `Papers.arxiv_2409_10979.leftCyclicShift`,
  `Papers.arxiv_2409_10979.dotProduct_leftCyclicShift_left`,
  `Papers.arxiv_2409_10979.dotProduct_rightCyclicShift_left`,
  `Papers.arxiv_2409_10979.dotProduct_rightCyclicShift`,
  `Papers.arxiv_2409_10979.dotProduct_leftCyclicShift`,
  `Papers.arxiv_2409_10979.IsCyclicCode.rightCyclicShift_mem`,
  `Papers.arxiv_2409_10979.IsCyclicCode.leftCyclicShift_mem`.
* `Papers.arxiv_2409_10979.symplecticWeight`,
  `Papers.arxiv_2409_10979.symbolPairReadVec`,
  `Papers.arxiv_2409_10979.symbolPairWeight`,
  `Papers.arxiv_2409_10979.symbolPairDist`,
  `Papers.arxiv_2409_10979.symbolPairMinDist`,
  `Papers.arxiv_2409_10979.symbolPairWeight_eq_symplecticWeight_leftCyclicShift`,
  `Papers.arxiv_2409_10979.symbolPairWeight_eq_symplecticWeight_symbolPairReadVec`,
  `Papers.arxiv_2409_10979.two_mul_symplecticWeight_eq_add_hammingNorm`,
  `Papers.arxiv_2409_10979.two_mul_symbolPairWeight_eq`.
* `Papers.arxiv_2409_10979.hammingNorm_le_symbolPairWeight`,
  `Papers.arxiv_2409_10979.symbolPairWeight_le_two_mul_hammingNorm`,
  `Papers.arxiv_2409_10979.hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul`,
  `Papers.arxiv_2409_10979.hammingDist_add_one_le_symbolPairDist_and_le_two_mul`,
  `Papers.arxiv_2409_10979.hammingMinDist_le_symbolPairMinDist`,
  `Papers.arxiv_2409_10979.symbolPairMinDist_le_two_mul_hammingMinDist`,
  `Papers.arxiv_2409_10979.hammingMinDist_add_one_le_symbolPairMinDist`.

## Source correspondence

* `introduction.tex`:
  * Section 1, Equation (1) (`\label{eq1}`, lines 3, 9, 15–18): `symplecticWeight`,
    `symbolPairWeight`, `leftCyclicShift`, `symbolPairWeight_eq_symplecticWeight_leftCyclicShift`.
  * Section 1 & Section 2.2, Lemma 1 (lines 20–22, 85–99): `symbolPairReadVec`,
    `hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul`,
    `hammingDist_add_one_le_symbolPairDist_and_le_two_mul`,
    `hammingMinDist_le_symbolPairMinDist`, `symbolPairMinDist_le_two_mul_hammingMinDist`,
    `hammingMinDist_add_one_le_symbolPairMinDist`.

## Formalization Notes

None.
-/

public section

open Finset Function Set

namespace Papers.arxiv_2409_10979

/-! ### 1. Cyclic left and right shift operators on `Fin n → ZMod 2` -/

/-- The cyclic right-shift linear equivalence $R$ on `Fin n → ZMod 2`, sending
$(a_0, a_1, \dots, a_{n-1})$ to $(a_{n-1}, a_0, \dots, a_{n-2})$. -/
abbrev rightCyclicShift (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  TauCeti.cyclicShiftEquiv (ZMod 2) n

/-- The cyclic left-shift linear equivalence $L$ on `Fin n → ZMod 2`, sending
$(c_0, c_1, \dots, c_{n-1})$ to $(c_1, c_2, \dots, c_{n-1}, c_0)$. -/
abbrev leftCyclicShift (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  (TauCeti.cyclicShiftEquiv (ZMod 2) n).symm

/-- Definitional expansion of `rightCyclicShift`. -/
theorem rightCyclicShift_def (n : ℕ) :
    rightCyclicShift n = TauCeti.cyclicShiftEquiv (ZMod 2) n := by rfl

/-- Definitional expansion of `leftCyclicShift`. -/
theorem leftCyclicShift_def (n : ℕ) :
    leftCyclicShift n = (TauCeti.cyclicShiftEquiv (ZMod 2) n).symm := by rfl

/-- Coordinate evaluation of `rightCyclicShift`. -/
theorem rightCyclicShift_apply (n : ℕ) (v : Fin n → ZMod 2) (i : Fin n) :
    rightCyclicShift n v i = v ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- Coordinate evaluation of `leftCyclicShift`. -/
theorem leftCyclicShift_apply (n : ℕ) (v : Fin n → ZMod 2) (i : Fin n) :
    leftCyclicShift n v i = v (TauCeti.cyclicShiftPerm n i) := by rfl

/-- Left cyclic shift followed by right cyclic shift is the identity. -/
theorem rightCyclicShift_leftCyclicShift (n : ℕ) (v : Fin n → ZMod 2) :
    rightCyclicShift n (leftCyclicShift n v) = v :=
  (TauCeti.cyclicShiftEquiv (ZMod 2) n).apply_symm_apply v

/-- Right cyclic shift followed by left cyclic shift is the identity. -/
theorem leftCyclicShift_rightCyclicShift (n : ℕ) (v : Fin n → ZMod 2) :
    leftCyclicShift n (rightCyclicShift n v) = v :=
  (TauCeti.cyclicShiftEquiv (ZMod 2) n).symm_apply_apply v

/-- Cyclic left shift preserves Hamming weight. -/
theorem hammingNorm_leftCyclicShift (n : ℕ) (v : Fin n → ZMod 2) :
    hammingNorm (leftCyclicShift n v) = hammingNorm v :=
  Equiv.hammingNorm_comp (TauCeti.cyclicShiftPerm n) v

/-- Cyclic right shift preserves Hamming weight. -/
theorem hammingNorm_rightCyclicShift (n : ℕ) (v : Fin n → ZMod 2) :
    hammingNorm (rightCyclicShift n v) = hammingNorm v :=
  Equiv.hammingNorm_comp (TauCeti.cyclicShiftPerm n).symm v

/-- Cyclic left shift and cyclic right shift are adjoint with respect to the Euclidean dot product
on `Fin n → ZMod 2`: $\langle L(x), y \rangle = \langle x, R(y) \rangle$. -/
theorem dotProduct_leftCyclicShift_left {n : ℕ} (x y : Fin n → ZMod 2) :
    leftCyclicShift n x ⬝ᵥ y = x ⬝ᵥ rightCyclicShift n y := by
  simp only [dotProduct, leftCyclicShift_apply, rightCyclicShift_apply]
  have h := Equiv.sum_comp (TauCeti.cyclicShiftPerm n)
    (fun i : Fin n ↦ x i * y ((TauCeti.cyclicShiftPerm n).symm i))
  simpa only [Equiv.symm_apply_apply] using h

/-- Cyclic right shift and cyclic left shift are adjoint with respect to the Euclidean dot product
on `Fin n → ZMod 2`: $\langle R(x), y \rangle = \langle x, L(y) \rangle$. -/
theorem dotProduct_rightCyclicShift_left {n : ℕ} (x y : Fin n → ZMod 2) :
    rightCyclicShift n x ⬝ᵥ y = x ⬝ᵥ leftCyclicShift n y := by
  have h := dotProduct_leftCyclicShift_left (rightCyclicShift n x) (leftCyclicShift n y)
  simpa only [leftCyclicShift_rightCyclicShift, rightCyclicShift_leftCyclicShift] using h.symm

/-- Cyclic right shift preserves the Euclidean dot product:
$\langle R(x), R(y) \rangle = \langle x, y \rangle$. -/
theorem dotProduct_rightCyclicShift {n : ℕ} (x y : Fin n → ZMod 2) :
    rightCyclicShift n x ⬝ᵥ rightCyclicShift n y = x ⬝ᵥ y := by
  rw [dotProduct_rightCyclicShift_left, leftCyclicShift_rightCyclicShift]

/-- Cyclic left shift preserves the Euclidean dot product:
$\langle L(x), L(y) \rangle = \langle x, y \rangle$. -/
theorem dotProduct_leftCyclicShift {n : ℕ} (x y : Fin n → ZMod 2) :
    leftCyclicShift n x ⬝ᵥ leftCyclicShift n y = x ⬝ᵥ y := by
  rw [dotProduct_leftCyclicShift_left, rightCyclicShift_leftCyclicShift]

/-- A binary cyclic code `C` is closed under `rightCyclicShift n`. -/
theorem IsCyclicCode.rightCyclicShift_mem {n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) {v : Fin n → ZMod 2} (hv : v ∈ C) :
    rightCyclicShift n v ∈ C :=
  hC v hv

/-- A binary cyclic code `C` is closed under `leftCyclicShift n`. -/
theorem IsCyclicCode.leftCyclicShift_mem {n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) {v : Fin n → ZMod 2} (hv : v ∈ C) :
    leftCyclicShift n v ∈ C := by
  have hmap : C.map (TauCeti.cyclicShift (ZMod 2) n) = C :=
    TauCeti.isCyclicCode_iff_map_eq.mp hC
  rw [← hmap, Submodule.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  change leftCyclicShift n (rightCyclicShift n u) ∈ C
  rwa [leftCyclicShift_rightCyclicShift]

/-! ### 2. Symplectic weight, symbol-pair weight, and Equation (1) -/

/-- The symplectic weight $\mathrm{wt}_{\mathrm{symp}}(a \mid b) =
|\{i \in \mathrm{Fin}\,n : (a_i, b_i) \ne (0, 0)\}|$ on `(Fin n → ZMod 2) × (Fin n → ZMod 2)`,
realized as the canonical `TauCeti.symplecticWeight`. -/
abbrev symplecticWeight {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  TauCeti.symplecticWeight e

/-- Definitional expansion of `symplecticWeight`. -/
theorem symplecticWeight_def {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight e = TauCeti.symplecticWeight e := by rfl

/-- Explicit filter-cardinality formula for `symplecticWeight`. -/
theorem symplecticWeight_eq_card_filter {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight e =
      (Finset.univ.filter fun i : Fin n ↦ (e.1 i, e.2 i) ≠ (0, 0)).card := by
  dsimp only [symplecticWeight]
  rw [TauCeti.symplecticWeight_def, hammingNorm]
  rfl

/-- Symplectic weight is symmetric in its two vector components:
$\mathrm{wt}_{\mathrm{symp}}(a \mid b) = \mathrm{wt}_{\mathrm{symp}}(b \mid a)$. -/
theorem symplecticWeight_comm {n : ℕ} (a b : Fin n → ZMod 2) :
    symplecticWeight (a, b) = symplecticWeight (b, a) := by
  rw [symplecticWeight_eq_card_filter, symplecticWeight_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
  tauto

/-- Negation preserves symplectic weight. -/
theorem symplecticWeight_neg {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight (-e) = symplecticWeight e := by
  rw [symplecticWeight_eq_card_filter, symplecticWeight_eq_card_filter]
  congr 1
  ext i
  simp [Prod.mk.injEq]

/-- Symplectic weight is subadditive under vector addition. -/
theorem symplecticWeight_add_le {n : ℕ} (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight (e₁ + e₂) ≤ symplecticWeight e₁ + symplecticWeight e₂ := by
  rw [symplecticWeight_eq_card_filter, symplecticWeight_eq_card_filter,
    symplecticWeight_eq_card_filter]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ((e₁ + e₂).1 i, (e₁ + e₂).2 i) ≠ (0, 0)) ⊆
      (Finset.univ.filter fun i : Fin n ↦ (e₁.1 i, e₁.2 i) ≠ (0, 0)) ∪
        (Finset.univ.filter fun i : Fin n ↦ (e₂.1 i, e₂.2 i) ≠ (0, 0)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
      Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hi ⊢
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
    exact hi ⟨by rw [h11, h21, add_zero], by rw [h12, h22, add_zero]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The symplectic weight is at most the sum of the Hamming weights of its two components. -/
theorem symplecticWeight_le_hammingNorm_add_hammingNorm {n : ℕ}
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight e ≤ hammingNorm e.1 + hammingNorm e.2 := by
  rw [symplecticWeight_eq_card_filter, hammingNorm, hammingNorm]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ (e.1 i, e.2 i) ≠ (0, 0)) ⊆
      (Finset.univ.filter fun i : Fin n ↦ e.1 i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin n ↦ e.2 i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
      Prod.mk.injEq] at hi ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The symbol-pair read vector $\pi(x) = (x \mid L(x)) \in (\mathbb{F}_2^n)^2$ of a binary word
`x : Fin n → ZMod 2`. -/
def symbolPairReadVec (n : ℕ) (x : Fin n → ZMod 2) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (x, leftCyclicShift n x)

/-- Definitional expansion of `symbolPairReadVec`. -/
theorem symbolPairReadVec_def (n : ℕ) (x : Fin n → ZMod 2) :
    symbolPairReadVec n x = (x, leftCyclicShift n x) := by rfl

/-- First component of `symbolPairReadVec n x`. -/
@[simp, grind =]
theorem symbolPairReadVec_fst (n : ℕ) (x : Fin n → ZMod 2) :
    (symbolPairReadVec n x).1 = x := by rfl

/-- Second component of `symbolPairReadVec n x`. -/
@[simp, grind =]
theorem symbolPairReadVec_snd (n : ℕ) (x : Fin n → ZMod 2) :
    (symbolPairReadVec n x).2 = leftCyclicShift n x := by rfl

/-- The symbol-pair read vector of `0` is `0`. -/
@[simp]
theorem symbolPairReadVec_zero (n : ℕ) :
    symbolPairReadVec n 0 = 0 := by
  ext <;> simp [symbolPairReadVec_def]

/-- `symbolPairReadVec` is additive. -/
@[simp]
theorem symbolPairReadVec_add (n : ℕ) (x y : Fin n → ZMod 2) :
    symbolPairReadVec n (x + y) = symbolPairReadVec n x + symbolPairReadVec n y := by
  ext <;> simp [symbolPairReadVec_def]

/-- `symbolPairReadVec` commutes with subtraction. -/
@[simp]
theorem symbolPairReadVec_sub (n : ℕ) (x y : Fin n → ZMod 2) :
    symbolPairReadVec n (x - y) = symbolPairReadVec n x - symbolPairReadVec n y := by
  ext <;> simp [symbolPairReadVec_def]

/-- The symbol-pair weight $\mathrm{wt}_{\mathrm{sp}}(x) = |\{i : (x_i, x_{i+1}) \ne (0, 0)\}|$ of
a binary word `x : Fin n → ZMod 2`, realized as the canonical `TauCeti.bSymbolWeight 2 x`. -/
abbrev symbolPairWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  TauCeti.bSymbolWeight 2 x

/-- The symbol-pair distance $\mathrm{d}_{\mathrm{sp}}(x, y)$ between two binary words
`x y : Fin n → ZMod 2`, realized as the canonical `TauCeti.bSymbolDist 2 x y`. -/
abbrev symbolPairDist {n : ℕ} (x y : Fin n → ZMod 2) : ℕ :=
  TauCeti.bSymbolDist 2 x y

/-- The minimum symbol-pair distance $\mathrm{d}_{\mathrm{sp}}(C)$ of a binary code
`C : Set (Fin n → ZMod 2)`, realized as the canonical `TauCeti.bSymbolMinDist 2 C`. -/
noncomputable abbrev symbolPairMinDist {n : ℕ} (C : Set (Fin n → ZMod 2)) : ℕ :=
  TauCeti.bSymbolMinDist 2 C

/-- Definitional expansion of `symbolPairWeight`. -/
theorem symbolPairWeight_def {n : ℕ} (x : Fin n → ZMod 2) :
    symbolPairWeight x = TauCeti.bSymbolWeight 2 x := by rfl

/-- Definitional expansion of `symbolPairDist`. -/
theorem symbolPairDist_def {n : ℕ} (x y : Fin n → ZMod 2) :
    symbolPairDist x y = TauCeti.bSymbolDist 2 x y := by rfl

/-- Definitional expansion of `symbolPairMinDist`. -/
theorem symbolPairMinDist_def {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    symbolPairMinDist C = TauCeti.bSymbolMinDist 2 C := by rfl

/-- Equation (1): the symbol-pair weight of a binary word `c` equals the symplectic
weight of `(c, L(c))`: $\mathrm{wt}_{\mathrm{sp}}(c) = \mathrm{wt}_{\mathrm{symp}}(c \mid L(c))$. -/
theorem symbolPairWeight_eq_symplecticWeight_leftCyclicShift {n : ℕ} (c : Fin n → ZMod 2) :
    symbolPairWeight c = symplecticWeight (c, leftCyclicShift n c) := by
  dsimp only [symbolPairWeight]
  rw [TauCeti.bSymbolWeight_def, hammingNorm, symplecticWeight_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
    leftCyclicShift_apply]
  refine not_congr ?_
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [TauCeti.bSymbolRead_apply, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
      Pi.zero_apply, Fin.val_one, pow_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext j
    fin_cases j
    · simpa only [TauCeti.bSymbolRead_apply, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
        Pi.zero_apply] using h0
    · simpa only [TauCeti.bSymbolRead_apply, Fin.val_one, pow_one, Pi.zero_apply] using h1

/-- The symbol-pair weight of `c` equals the symplectic weight of its symbol-pair read vector
$\pi(c) = (c \mid L(c))$. -/
theorem symbolPairWeight_eq_symplecticWeight_symbolPairReadVec {n : ℕ} (c : Fin n → ZMod 2) :
    symbolPairWeight c = symplecticWeight (symbolPairReadVec n c) :=
  symbolPairWeight_eq_symplecticWeight_leftCyclicShift c

private lemma two_mul_ite_pair_ne_zero_zmod_two (x y : ZMod 2) :
    2 * (if (x, y) ≠ (0, 0) then 1 else 0) =
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if x + y ≠ 0 then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Exact algebraic relation between symplectic weight and Hamming weight over `ZMod 2`:
$2\,\mathrm{wt}_{\mathrm{symp}}(a \mid b) = \mathrm{wt}_{\mathrm{H}}(a) +
\mathrm{wt}_{\mathrm{H}}(b) + \mathrm{wt}_{\mathrm{H}}(a + b)$. -/
theorem two_mul_symplecticWeight_eq_add_hammingNorm {n : ℕ} (a b : Fin n → ZMod 2) :
    2 * symplecticWeight (a, b) = hammingNorm a + hammingNorm b + hammingNorm (a + b) := by
  rw [symplecticWeight_eq_card_filter, hammingNorm, hammingNorm, hammingNorm,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact two_mul_ite_pair_ne_zero_zmod_two (a i) (b i)

/-- Exact algebraic relation between symbol-pair weight and Hamming weight over `ZMod 2`:
$2\,\mathrm{wt}_{\mathrm{sp}}(c) = 2\,\mathrm{wt}_{\mathrm{H}}(c) +
\mathrm{wt}_{\mathrm{H}}(c + L(c))$. -/
theorem two_mul_symbolPairWeight_eq {n : ℕ} (c : Fin n → ZMod 2) :
    2 * symbolPairWeight c = 2 * hammingNorm c + hammingNorm (c + leftCyclicShift n c) := by
  rw [symbolPairWeight_eq_symplecticWeight_leftCyclicShift,
    two_mul_symplecticWeight_eq_add_hammingNorm, hammingNorm_leftCyclicShift, two_mul]

/-! ### 3. Hamming-to-symbol-pair weight and distance bounds (Lemma 1) -/

private lemma hammingNorm_le_length {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x ≤ n := by
  simpa only [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := x))

/-- The Hamming weight of any binary word is at most its symbol-pair weight. -/
theorem hammingNorm_le_symbolPairWeight {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x ≤ symbolPairWeight x := by
  rw [symbolPairWeight_eq_symplecticWeight_leftCyclicShift]
  exact TauCeti.hammingNorm_fst_le_symplecticWeight (x, leftCyclicShift n x)

/-- The Hamming distance between any two binary words is at most their symbol-pair distance. -/
theorem hammingDist_le_symbolPairDist {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist x y ≤ symbolPairDist x y := by
  dsimp only [symbolPairDist]
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
  exact hammingNorm_le_symbolPairWeight (x - y)

/-- The symbol-pair weight of any binary word is at most twice its Hamming weight. -/
theorem symbolPairWeight_le_two_mul_hammingNorm {n : ℕ} (x : Fin n → ZMod 2) :
    symbolPairWeight x ≤ 2 * hammingNorm x :=
  TauCeti.bSymbolWeight_le_mul_hammingNorm 2 x

/-- The symbol-pair distance between any two binary words is at most twice their Hamming distance.
-/
theorem symbolPairDist_le_two_mul_hammingDist {n : ℕ} (x y : Fin n → ZMod 2) :
    symbolPairDist x y ≤ 2 * hammingDist x y := by
  dsimp only [symbolPairDist]
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
  exact symbolPairWeight_le_two_mul_hammingNorm (x - y)

/-- **Lemma 1 (weight form)**: for every binary vector $x \in \mathbb{F}_2^n$ with
$0 < \mathrm{wt}_{\mathrm{H}}(x) < n$,
$\mathrm{wt}_{\mathrm{H}}(x) + 1 \le \mathrm{wt}_{\mathrm{sp}}(x) \le
2\,\mathrm{wt}_{\mathrm{H}}(x)$. -/
theorem hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul {n : ℕ} {x : Fin n → ZMod 2}
    (hpos : 0 < hammingNorm x) (hlt : hammingNorm x < n) :
    hammingNorm x + 1 ≤ symbolPairWeight x ∧ symbolPairWeight x ≤ 2 * hammingNorm x := by
  refine ⟨?_, symbolPairWeight_le_two_mul_hammingNorm x⟩
  have hlb := TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := n) (y := x)
    (by omega) (by omega) hpos (by omega)
  dsimp only [symbolPairWeight]
  omega

/-- **Lemma 1 (distance form)**: for every pair of binary vectors $x, y \in \mathbb{F}_2^n$ with
$0 < \mathrm{d}_{\mathrm{H}}(x, y) < n$,
$\mathrm{d}_{\mathrm{H}}(x, y) + 1 \le \mathrm{d}_{\mathrm{sp}}(x, y) \le
2\,\mathrm{d}_{\mathrm{H}}(x, y)$. -/
theorem hammingDist_add_one_le_symbolPairDist_and_le_two_mul {n : ℕ} {x y : Fin n → ZMod 2}
    (hpos : 0 < hammingDist x y) (hlt : hammingDist x y < n) :
    hammingDist x y + 1 ≤ symbolPairDist x y ∧ symbolPairDist x y ≤ 2 * hammingDist x y := by
  dsimp only [symbolPairDist]
  rw [TauCeti.hammingDist_eq_hammingNorm_sub] at hpos hlt ⊢
  rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
  exact hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul hpos hlt

/-- For every binary code $C \subseteq \mathbb{F}_2^n$,
$\mathrm{d}_{\mathrm{H}}(C) \le \mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem hammingMinDist_le_symbolPairMinDist {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    C.hammingMinDist ≤ symbolPairMinDist C := by
  rcases C.subsingleton_or_nontrivial with hsub | hnt
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]
    exact Nat.zero_le _
  · dsimp only [symbolPairMinDist]
    rw [TauCeti.le_bSymbolMinDist_iff hnt]
    intro x hx y hy hxy
    exact (Set.hammingMinDist_le hx hy hxy).trans (hammingDist_le_symbolPairDist x y)

/-- For every binary code $C \subseteq \mathbb{F}_2^n$,
$\mathrm{d}_{\mathrm{sp}}(C) \le 2\,\mathrm{d}_{\mathrm{H}}(C)$. -/
theorem symbolPairMinDist_le_two_mul_hammingMinDist {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    symbolPairMinDist C ≤ 2 * C.hammingMinDist := by
  dsimp only [symbolPairMinDist]
  rcases C.subsingleton_or_nontrivial with hsub | hnt
  · rw [TauCeti.bSymbolMinDist_eq_zero_of_subsingleton hsub]
    exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    rw [← hdist]
    exact (TauCeti.bSymbolMinDist_le hx hy hxy).trans (symbolPairDist_le_two_mul_hammingDist x y)

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- A binary word of length $n$ has Hamming weight $n$ if and only if it is the all-ones word. -/
theorem eq_const_one_of_hammingNorm_eq {n : ℕ} {x : Fin n → ZMod 2}
    (hx : hammingNorm x = n) :
    x = Function.const (Fin n) 1 := by
  have hfull : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [← hx, hammingNorm])
  ext i
  have hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := by
    rw [hfull]
    exact Finset.mem_univ i
  exact zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2

/-- **Lemma 1 (sharp code minimum-distance form)**: for every nonzero binary linear code
$C \subseteq \mathbb{F}_2^n$ with $\mathrm{d}_{\mathrm{H}}(C) < n$,
$\mathrm{d}_{\mathrm{H}}(C) + 1 \le \mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem hammingMinDist_add_one_le_symbolPairMinDist {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥)
    (hlt : (C : Set (Fin n → ZMod 2)).hammingMinDist < n) :
    (C : Set (Fin n → ZMod 2)).hammingMinDist + 1 ≤
      symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hnt : (C : Set (Fin n → ZMod 2)).Nontrivial := ⟨0, C.zero_mem, c₀, hc₀, hc₀_ne.symm⟩
  dsimp only [symbolPairMinDist]
  rw [TauCeti.le_bSymbolMinDist_iff hnt]
  intro x hx y hy hxy
  have hsub_mem : x - y ∈ C := C.sub_mem hx hy
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < hammingNorm (x - y) := hammingNorm_pos_iff.mpr hsub_ne
  rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
  by_cases hnorm_lt : hammingNorm (x - y) < n
  · have hmin : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm (x - y) :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hsub_mem hsub_ne
    have hsp := (hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul hpos hnorm_lt).1
    exact (Nat.add_le_add_right hmin 1).trans hsp
  · have hnorm_ge : n ≤ hammingNorm (x - y) := Nat.not_lt.mp hnorm_lt
    have hsp : hammingNorm (x - y) ≤ TauCeti.bSymbolWeight 2 (x - y) :=
      hammingNorm_le_symbolPairWeight (x - y)
    omega

/-- Corollary of `hammingMinDist_add_one_le_symbolPairMinDist`: for every nonzero binary linear
code $C \subseteq \mathbb{F}_2^n$ not containing the all-ones codeword,
$\mathrm{d}_{\mathrm{H}}(C) + 1 \le \mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem hammingMinDist_add_one_le_symbolPairMinDist_of_const_one_not_mem {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥)
    (hnot : Function.const (Fin n) (1 : ZMod 2) ∉ C) :
    (C : Set (Fin n → ZMod 2)).hammingMinDist + 1 ≤
      symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  refine hammingMinDist_add_one_le_symbolPairMinDist hC ?_
  have hle : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm c₀ :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀ hc₀_ne
  have hlt : hammingNorm c₀ < n := by
    refine lt_of_le_of_ne (hammingNorm_le_length c₀) fun heq ↦ ?_
    exact hnot (eq_const_one_of_hammingNorm_eq heq ▸ hc₀)
  exact lt_of_le_of_lt hle hlt

end Papers.arxiv_2409_10979
