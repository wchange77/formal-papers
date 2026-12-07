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

public import Papers.arxiv_2409_10979.SymbolPairMetric
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Symbol-Pair Syndrome Decoding, Cyclic Row Operations, and the Yaakobi–Bruck–Siegel Bound

This module formalizes Sections 2.2, 2.2.1, the cyclic row-operation lemma of Section 2.3, and
Theorem 6 of V. P. Jha, U. Parampalli, and A. K. Singh, *"A Symbol-Pair Decoder for CSS Codes"*
(`arXiv:2409.10979v1`), under standard Lean axioms:

1. **Symbol-pair parity-check matrix and syndromes (Section 2.2.1)**: `leftShiftMatrix` ($L(H)$),
   `rightShiftMatrix` ($R(H)$), `symbolPairParityCheckMatrix` ($\pi(H)$), `symbolPairSyndrome`
   ($s^p$), and `neighbourSymbolSyndrome` ($s^n$), together with the shifted parity-check
   identities `mulVec_add_leftShiftMatrix_mulVec` ($H b + L(H) a = H(b + R(a))$) and
   `rightShiftMatrix_mulVec_rightCyclicShift` ($R(H) R(a) = H a$), and the consistency
   characterization `neighbourSymbolSyndrome_eq_zero_iff`.
2. **Theorem 3**: uniqueness of $(s^p(e), s^n(e))$ for all
   errors $e$ of symplectic weight at most $t_p \le \lfloor (d_p(C) - 1) / 2 \rfloor$
   (`eq_of_symbolPairSyndrome_eq_of_neighbourSymbolSyndrome_eq` and
   `symbolPair_syndrome_neighbour_syndrome_unique`).
3. **Cyclic row-operation representation (Section 2.3)**: for any binary cyclic code $C$ with
   parity-check matrix $H$, the row-shifted matrix $L(H)$ is obtained from $H$ by elementary row
   operations (`exists_rowOp_matrix_leftShiftMatrix`), and more generally from $H_2$ when
   $C_1^\perp \subseteq C_2$ (`exists_rowOp_matrix_leftShiftMatrix_two_codes`).
4. **Theorem 6 (`\label{cyclic-sp:yaakobi}`, Yaakobi–Bruck–Siegel bound) and boundary
   counterexample**: `three_mul_hammingMinDist_le_two_mul_symbolPairWeight_of_mem`,
   `three_mul_hammingMinDist_le_two_mul_symbolPairMinDist`,
   `three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_two_le_finrank`,
   `three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_euclideanDual_le`, and the length-`2`
   binary repetition code counterexample `yaakobi_bound_counterexample_repetition_fin_two`.

## Main declarations

* `Papers.arxiv_2409_10979.leftShiftMatrix`, `Papers.arxiv_2409_10979.rightShiftMatrix`,
  `Papers.arxiv_2409_10979.symbolPairParityCheckMatrix`,
  `Papers.arxiv_2409_10979.symbolPairSyndrome`,
  `Papers.arxiv_2409_10979.neighbourSymbolSyndrome`.
* `Papers.arxiv_2409_10979.leftShiftMatrix_mulVec`,
  `Papers.arxiv_2409_10979.mulVec_add_leftShiftMatrix_mulVec`,
  `Papers.arxiv_2409_10979.rightShiftMatrix_mulVec_rightCyclicShift`,
  `Papers.arxiv_2409_10979.neighbourSymbolSyndrome_eq_zero_iff`,
  `Papers.arxiv_2409_10979.symbolPairSyndrome_symbolPairReadVec_eq_zero_of_mem`.
* `Papers.arxiv_2409_10979.eq_of_symbolPairSyndrome_eq_of_neighbourSymbolSyndrome_eq`,
  `Papers.arxiv_2409_10979.symbolPair_syndrome_neighbour_syndrome_unique`.
* `Papers.arxiv_2409_10979.exists_rowOp_matrix_leftShiftMatrix`,
  `Papers.arxiv_2409_10979.exists_rowOp_matrix_leftShiftMatrix_two_codes`.
* `Papers.arxiv_2409_10979.three_mul_hammingMinDist_le_two_mul_symbolPairMinDist`,
  `three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_two_le_finrank`,
  `three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_euclideanDual_le`,
  `Papers.arxiv_2409_10979.yaakobi_bound_counterexample_repetition_fin_two`.
-/

namespace Papers.arxiv_2409_10979

open scoped Matrix

public section

/-! ### 1. Symbol-pair parity-check matrix and syndromes (Section 2.2.1) -/

/-- The row-wise left cyclic shift $L(H)$ of a binary parity-check matrix
`H : Matrix ρ (Fin n) (ZMod 2)`. -/
def leftShiftMatrix {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    Matrix ρ (Fin n) (ZMod 2) :=
  Matrix.of fun r ↦ leftCyclicShift n (H r)

/-- The row-wise right cyclic shift $R(H)$ of a binary parity-check matrix
`H : Matrix ρ (Fin n) (ZMod 2)`. -/
def rightShiftMatrix {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    Matrix ρ (Fin n) (ZMod 2) :=
  Matrix.of fun r ↦ rightCyclicShift n (H r)

/-- The symbol-pair parity-check matrix $\pi(H)$ mapping each row index `r : ρ` to the symbol-pair
read vector $\pi(H_r) = (H_r, L(H_r))$. -/
def symbolPairParityCheckMatrix {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    ρ → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  fun r ↦ symbolPairReadVec n (H r)

/-- The symbol-pair syndrome $s^p(u) = (H u_{\lhd}^T, L(H) u_{\rhd}^T)$ of a pair vector
`u = (u_lhd, u_rhd) : (Fin n → ZMod 2) × (Fin n → ZMod 2)`. -/
def symbolPairSyndrome {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (ρ → ZMod 2) × (ρ → ZMod 2) :=
  (H *ᵥ u.1, leftShiftMatrix H *ᵥ u.2)

/-- The neighbour-symbol syndrome
$s^n(u) = u_{\lhd} + R(u_{\rhd}) = (\lhd u_0 + \rhd u_{n-1}, \dots, \lhd u_{n-1} + \rhd u_{n-2})$
of a pair vector `u = (u_lhd, u_rhd) : (Fin n → ZMod 2) × (Fin n → ZMod 2)`. -/
def neighbourSymbolSyndrome (n : ℕ) (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Fin n → ZMod 2 :=
  u.1 + rightCyclicShift n u.2

/-- Definitional expansion of `leftShiftMatrix`. -/
theorem leftShiftMatrix_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    leftShiftMatrix H = Matrix.of fun r ↦ leftCyclicShift n (H r) := by rfl

/-- Entry evaluation of `leftShiftMatrix`. -/
@[simp, grind =]
theorem leftShiftMatrix_apply {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (r : ρ) (i : Fin n) :
    leftShiftMatrix H r i = H r (TauCeti.cyclicShiftPerm n i) := by rfl

/-- Definitional expansion of `rightShiftMatrix`. -/
theorem rightShiftMatrix_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    rightShiftMatrix H = Matrix.of fun r ↦ rightCyclicShift n (H r) := by rfl

/-- Entry evaluation of `rightShiftMatrix`. -/
@[simp, grind =]
theorem rightShiftMatrix_apply {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (r : ρ) (i : Fin n) :
    rightShiftMatrix H r i = H r ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- Definitional expansion of `symbolPairParityCheckMatrix`. -/
theorem symbolPairParityCheckMatrix_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    symbolPairParityCheckMatrix H = fun r ↦ symbolPairReadVec n (H r) := by rfl

/-- Row evaluation of `symbolPairParityCheckMatrix`. -/
@[simp, grind =]
theorem symbolPairParityCheckMatrix_apply {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (r : ρ) :
    symbolPairParityCheckMatrix H r = symbolPairReadVec n (H r) := by rfl

/-- Definitional expansion of `symbolPairSyndrome`. -/
theorem symbolPairSyndrome_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symbolPairSyndrome H u = (H *ᵥ u.1, leftShiftMatrix H *ᵥ u.2) := by rfl

/-- First component of `symbolPairSyndrome H u`. -/
@[simp, grind =]
theorem symbolPairSyndrome_fst {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (symbolPairSyndrome H u).1 = H *ᵥ u.1 := by rfl

/-- Second component of `symbolPairSyndrome H u`. -/
@[simp, grind =]
theorem symbolPairSyndrome_snd {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (symbolPairSyndrome H u).2 = leftShiftMatrix H *ᵥ u.2 := by rfl

/-- Componentwise inner-product characterization of `symbolPairSyndrome` against the rows of
`symbolPairParityCheckMatrix H`. -/
theorem symbolPairSyndrome_apply_row {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (r : ρ) :
    ((symbolPairSyndrome H u).1 r, (symbolPairSyndrome H u).2 r) =
      ((symbolPairParityCheckMatrix H r).1 ⬝ᵥ u.1,
       (symbolPairParityCheckMatrix H r).2 ⬝ᵥ u.2) := by
  simp [symbolPairSyndrome_def, leftShiftMatrix_def, Matrix.mulVec, dotProduct]

/-- Definitional expansion of `neighbourSymbolSyndrome`. -/
theorem neighbourSymbolSyndrome_def (n : ℕ) (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    neighbourSymbolSyndrome n u = u.1 + rightCyclicShift n u.2 := by rfl

/-- Coordinate evaluation of `neighbourSymbolSyndrome`. -/
@[simp, grind =]
theorem neighbourSymbolSyndrome_apply (n : ℕ) (u : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin n) :
    neighbourSymbolSyndrome n u i = u.1 i + u.2 ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- `symbolPairSyndrome` maps `0` to `0`. -/
@[simp]
theorem symbolPairSyndrome_zero {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2)) :
    symbolPairSyndrome H 0 = 0 := by
  ext <;> simp [symbolPairSyndrome_def]

/-- `symbolPairSyndrome` is additive. -/
@[simp]
theorem symbolPairSyndrome_add {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symbolPairSyndrome H (u + v) = symbolPairSyndrome H u + symbolPairSyndrome H v := by
  ext <;> simp [symbolPairSyndrome_def, Matrix.mulVec_add]

/-- `symbolPairSyndrome` commutes with subtraction. -/
@[simp]
theorem symbolPairSyndrome_sub {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symbolPairSyndrome H (u - v) = symbolPairSyndrome H u - symbolPairSyndrome H v := by
  ext <;> simp [symbolPairSyndrome_def, Matrix.mulVec_sub]

/-- `neighbourSymbolSyndrome` maps `0` to `0`. -/
@[simp]
theorem neighbourSymbolSyndrome_zero (n : ℕ) :
    neighbourSymbolSyndrome n 0 = 0 := by
  simp [neighbourSymbolSyndrome_def]

/-- `neighbourSymbolSyndrome` is additive. -/
@[simp]
theorem neighbourSymbolSyndrome_add (n : ℕ)
    (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    neighbourSymbolSyndrome n (u + v) =
      neighbourSymbolSyndrome n u + neighbourSymbolSyndrome n v := by
  ext i
  simp only [neighbourSymbolSyndrome_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

/-- `neighbourSymbolSyndrome` commutes with subtraction. -/
@[simp]
theorem neighbourSymbolSyndrome_sub (n : ℕ)
    (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    neighbourSymbolSyndrome n (u - v) =
      neighbourSymbolSyndrome n u - neighbourSymbolSyndrome n v := by
  ext i
  simp only [neighbourSymbolSyndrome_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

/-- Multiplying a vector `a` by the row-shifted matrix `L(H)` equals multiplying `R(a)` by `H`:
$L(H) a = H R(a)$. -/
theorem leftShiftMatrix_mulVec {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (a : Fin n → ZMod 2) :
    leftShiftMatrix H *ᵥ a = H *ᵥ rightCyclicShift n a := by
  ext r
  exact dotProduct_leftCyclicShift_left (H r) a

/-- Shifted parity-check identity:
$\begin{bmatrix} H & L(H) \end{bmatrix} (b, a)^T = H b + L(H) a = H (b + R(a))$. -/
theorem mulVec_add_leftShiftMatrix_mulVec {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (a b : Fin n → ZMod 2) :
    H *ᵥ b + leftShiftMatrix H *ᵥ a = H *ᵥ (b + rightCyclicShift n a) := by
  rw [leftShiftMatrix_mulVec, ← Matrix.mulVec_add]

/-- Right-shifted parity-check identity: $R(H) R(a) = H a$. -/
@[simp]
theorem rightShiftMatrix_mulVec_rightCyclicShift {n : ℕ} {ρ : Type*}
    (H : Matrix ρ (Fin n) (ZMod 2)) (a : Fin n → ZMod 2) :
    rightShiftMatrix H *ᵥ rightCyclicShift n a = H *ᵥ a := by
  ext r
  exact dotProduct_rightCyclicShift (H r) a

private lemma zmod_two_add_eq_zero_iff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide

/-- A pair vector `u` has zero neighbour-symbol syndrome if and only if `u` is the symbol-pair read
vector $\pi(u_{\lhd}) = (u_{\lhd}, L(u_{\lhd}))$ of its first component. -/
theorem neighbourSymbolSyndrome_eq_zero_iff {n : ℕ}
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    neighbourSymbolSyndrome n u = 0 ↔ u = symbolPairReadVec n u.1 := by
  rw [neighbourSymbolSyndrome_def, symbolPairReadVec_def]
  constructor
  · intro h
    have heq : u.1 = rightCyclicShift n u.2 := by
      ext i
      exact (zmod_two_add_eq_zero_iff _ _).mp (congrFun h i)
    refine Prod.ext rfl ?_
    rw [heq, leftCyclicShift_rightCyclicShift]
  · intro h
    have h2 : u.2 = leftCyclicShift n u.1 := congrArg Prod.snd h
    rw [h2, rightCyclicShift_leftCyclicShift]
    ext i
    exact (zmod_two_add_eq_zero_iff _ _).mpr rfl

/-- Every symbol-pair read vector $\pi(c)$ has zero neighbour-symbol syndrome. -/
@[simp]
theorem neighbourSymbolSyndrome_symbolPairReadVec_eq_zero {n : ℕ} (c : Fin n → ZMod 2) :
    neighbourSymbolSyndrome n (symbolPairReadVec n c) = 0 :=
  (neighbourSymbolSyndrome_eq_zero_iff (symbolPairReadVec n c)).mpr (by rw [symbolPairReadVec_fst])

/-- For every codeword `c ∈ C` of a linear code checked by `H`, the symbol-pair read vector
$\pi(c)$ has zero symbol-pair syndrome. -/
theorem symbolPairSyndrome_symbolPairReadVec_eq_zero_of_mem {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    symbolPairSyndrome H (symbolPairReadVec n c) = 0 := by
  have hmul : H *ᵥ c = 0 := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp hc
  rw [symbolPairSyndrome_def, symbolPairReadVec_fst, symbolPairReadVec_snd,
    leftShiftMatrix_mulVec, rightCyclicShift_leftCyclicShift, hmul]
  rfl

/-! ### 2. Theorem 3: uniqueness of `(s^p, s^n)` -/

/-- **Theorem 3 (distance threshold form)**: if `H` is a parity-check matrix for a binary linear
code `C` and $2 t + 1 \le \mathrm{d}_{\mathrm{sp}}(C)$, then the pair of syndromes
$(s^p(e), s^n(e))$ uniquely determines every error vector `e` of symplectic weight at most `t`. -/
theorem eq_of_symbolPairSyndrome_eq_of_neighbourSymbolSyndrome_eq {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {t : ℕ}
    (ht : 2 * t + 1 ≤ symbolPairMinDist (C : Set (Fin n → ZMod 2)))
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁ : symplecticWeight e₁ ≤ t) (he₂ : symplecticWeight e₂ ≤ t)
    (hsp : symbolPairSyndrome H e₁ = symbolPairSyndrome H e₂)
    (hsn : neighbourSymbolSyndrome n e₁ = neighbourSymbolSyndrome n e₂) :
    e₁ = e₂ := by
  have hsn_sub : neighbourSymbolSyndrome n (e₁ - e₂) = 0 := by
    rw [neighbourSymbolSyndrome_sub, hsn, sub_self]
  have hread : e₁ - e₂ = symbolPairReadVec n (e₁.1 - e₂.1) :=
    (neighbourSymbolSyndrome_eq_zero_iff (e₁ - e₂)).mp hsn_sub
  have hmem : e₁.1 - e₂.1 ∈ C := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, Matrix.mulVec_sub, sub_eq_zero]
    exact congrArg Prod.fst hsp
  have hwt_le : symbolPairWeight (e₁.1 - e₂.1) ≤ 2 * t := by
    rw [symbolPairWeight_eq_symplecticWeight_symbolPairReadVec, ← hread, sub_eq_add_neg]
    calc
      symplecticWeight (e₁ + -e₂) ≤ symplecticWeight e₁ + symplecticWeight (-e₂) :=
        symplecticWeight_add_le e₁ (-e₂)
      _ = symplecticWeight e₁ + symplecticWeight e₂ := by rw [symplecticWeight_neg]
      _ ≤ t + t := Nat.add_le_add he₁ he₂
      _ = 2 * t := (two_mul t).symm
  have hsub_zero : e₁.1 - e₂.1 = 0 := by
    by_contra hne
    have hmin : symbolPairMinDist (C : Set (Fin n → ZMod 2)) ≤ symbolPairWeight (e₁.1 - e₂.1) := by
      rw [symbolPairMinDist_def, symbolPairWeight_def, ← TauCeti.bSymbolDist_zero_left]
      exact TauCeti.bSymbolMinDist_le (b := 2) C.zero_mem hmem (Ne.symm hne)
    omega
  apply sub_eq_zero.mp
  rw [hread, hsub_zero, symbolPairReadVec_zero]

/-- **Theorem 3**: for any binary linear code `C` checked by `H`
and $t \le \lfloor (\mathrm{d}_{\mathrm{sp}}(C) - 1) / 2 \rfloor$, the pair of syndromes
$(s^p(e), s^n(e))$ is unique for each error vector `e` with $\mathrm{wt}_{\mathrm{symp}}(e) \le t$.
-/
theorem symbolPair_syndrome_neighbour_syndrome_unique {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {t : ℕ}
    (ht : t ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁ : symplecticWeight e₁ ≤ t) (he₂ : symplecticWeight e₂ ≤ t)
    (hsp : symbolPairSyndrome H e₁ = symbolPairSyndrome H e₂)
    (hsn : neighbourSymbolSyndrome n e₁ = neighbourSymbolSyndrome n e₂) :
    e₁ = e₂ := by
  by_cases hd0 : symbolPairMinDist (C : Set (Fin n → ZMod 2)) = 0
  · rw [hd0] at ht
    have ht0 : t = 0 := by omega
    have h1 : e₁ = 0 :=
      TauCeti.symplecticWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (ht0 ▸ he₁))
    have h2 : e₂ = 0 :=
      TauCeti.symplecticWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (ht0 ▸ he₂))
    exact h1.trans h2.symm
  · refine eq_of_symbolPairSyndrome_eq_of_neighbourSymbolSyndrome_eq hH (by omega) he₁ he₂ hsp hsn

/-! ### 3. Cyclic row-operation representation of `L(H)` (Section 2.3) -/

/-- **Two-code cyclic row-operation matrix**: if $C_1$ is a binary cyclic code with parity-check
matrix $H_1$, $C_2$ is a binary linear code with $C_1^{\perp_{\mathrm{Euc}}} \subseteq C_2$, and
$H_2$ is a parity-check matrix for $C_2^{\perp_{\mathrm{Euc}}}$ (equivalently a generator matrix
for $C_2$), then there exists a binary row-operation matrix $M$ satisfying $M H_2 = L(H_1)$. -/
theorem exists_rowOp_matrix_leftShiftMatrix_two_codes {n : ℕ} {ρ₁ ρ₂ : Type*} [Fintype ρ₂]
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁)
    (hdual : C₁.euclideanDual ≤ C₂)
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂) :
    ∃ M : Matrix ρ₁ ρ₂ (ZMod 2), M * H₂ = leftShiftMatrix H₁ := by
  have hG₂ : C₂.IsGeneratorMatrix H₂ := by
    have h := TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH₂
    rwa [Submodule.euclideanDual_euclideanDual] at h
  have hC₁_dual_cyc : TauCeti.IsCyclicCode C₁.euclideanDual :=
    TauCeti.IsCyclicCode.euclideanDual hC₁
  have hrow : ∀ r : ρ₁, ∃ m : ρ₂ → ZMod 2, m ᵥ* H₂ = leftCyclicShift n (H₁ r) := by
    intro r
    have hr_mem : H₁ r ∈ C₁.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro c hc
      have hmul : H₁ *ᵥ c = 0 := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH₁ c).mp hc
      have hr0 := congrFun hmul r
      simpa [Matrix.mulVec, dotProduct_comm] using hr0
    have hshift_mem : leftCyclicShift n (H₁ r) ∈ C₂ :=
      hdual (IsCyclicCode.leftCyclicShift_mem hC₁_dual_cyc hr_mem)
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₂
    rw [← hG₂, Matrix.mem_generatedBy_iff] at hshift_mem
    exact hshift_mem
  classical
  refine ⟨Matrix.of fun r ↦ Classical.choose (hrow r), ?_⟩
  ext r j
  have hspec := congrFun (Classical.choose_spec (hrow r)) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hspec

/-- **Single-code cyclic row-operation matrix**: for any binary cyclic code $C$ with parity-check
matrix $H$, there exists a binary matrix $M$ such that $M H = L(H)$. -/
theorem exists_rowOp_matrix_leftShiftMatrix {n : ℕ} {ρ : Type*} [Fintype ρ]
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H) :
    ∃ M : Matrix ρ ρ (ZMod 2), M * H = leftShiftMatrix H :=
  exists_rowOp_matrix_leftShiftMatrix_two_codes hC le_rfl hH
    ((Submodule.euclideanDual_euclideanDual C).symm ▸ hH)

/-- **Block elementary row-operation identity (Section 2.3)**: whenever $M H_2 = L(H_1)$, the
involutive block row-operation matrix $\begin{bmatrix} I & M \\ 0 & I \end{bmatrix}$ transforms
$\begin{bmatrix} H_1 & 0 \\ 0 & H_2 \end{bmatrix}$ into
$\begin{bmatrix} H_1 & L(H_1) \\ 0 & H_2 \end{bmatrix}$. -/
theorem fromBlocks_rowOp_mul_cssCheckMatrix {n : ℕ} {ρ₁ ρ₂ : Type*}
    [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (M : Matrix ρ₁ ρ₂ (ZMod 2)) (hM : M * H₂ = leftShiftMatrix H₁) :
    Matrix.fromBlocks (1 : Matrix ρ₁ ρ₁ (ZMod 2)) M 0 (1 : Matrix ρ₂ ρ₂ (ZMod 2)) *
        Matrix.fromBlocks (1 : Matrix ρ₁ ρ₁ (ZMod 2)) M 0 (1 : Matrix ρ₂ ρ₂ (ZMod 2)) = 1 ∧
      Matrix.fromBlocks (1 : Matrix ρ₁ ρ₁ (ZMod 2)) M 0 (1 : Matrix ρ₂ ρ₂ (ZMod 2)) *
        Matrix.fromBlocks H₁ 0 0 H₂ =
        Matrix.fromBlocks H₁ (leftShiftMatrix H₁) 0 H₂ := by
  constructor
  · rw [Matrix.fromBlocks_multiply]
    have hM2 : M + M = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero (M i j)
    simp [Matrix.fromBlocks_one, hM2]
  · rw [Matrix.fromBlocks_multiply]
    simp [hM]

/-! ### 4. Theorem 6: Yaakobi–Bruck–Siegel bound and counterexample -/

/-- For every nonzero codeword `c` of a binary cyclic code `C` with
$\mathrm{wt}_{\mathrm{H}}(c) < n$,
$3\,\mathrm{d}_{\mathrm{H}}(C) \le 2\,\mathrm{wt}_{\mathrm{sp}}(c)$. -/
theorem three_mul_hammingMinDist_le_two_mul_symbolPairWeight_of_mem {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {c : Fin n → ZMod 2} (hc : c ∈ C) (hc0 : c ≠ 0) (hlt : hammingNorm c < n) :
    3 * (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 2 * symbolPairWeight c := by
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  have hsp_lb : hammingNorm c + 1 ≤ symbolPairWeight c :=
    (hammingNorm_add_one_le_symbolPairWeight_and_le_two_mul hpos hlt).1
  have hid := two_mul_symbolPairWeight_eq c
  have hsum_pos : 0 < hammingNorm (c + leftCyclicShift n c) := by omega
  have hsum_ne : c + leftCyclicShift n c ≠ 0 := hammingNorm_pos_iff.mp hsum_pos
  have hsum_mem : c + leftCyclicShift n c ∈ C :=
    C.add_mem hc (IsCyclicCode.leftCyclicShift_mem hC hc)
  have hd_c : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm c :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0
  have hd_sum : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      hammingNorm (c + leftCyclicShift n c) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hsum_mem hsum_ne
  omega

private lemma hammingNorm_sub_add_hammingNorm_of_eq_card {n : ℕ} {c w : Fin n → ZMod 2}
    (hc : hammingNorm c = n) :
    hammingNorm (c - w) + hammingNorm w = n := by
  have hc_one : c = Function.const (Fin n) 1 := eq_const_one_of_hammingNorm_eq hc
  subst hc_one
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hones : ∀ i : Fin n,
      (if (Function.const (Fin n) (1 : ZMod 2) - w) i ≠ 0 then 1 else 0) +
        (if w i ≠ 0 then 1 else 0) = 1 := fun i ↦ by
    change (if 1 - w i ≠ 0 then 1 else 0) + (if w i ≠ 0 then 1 else 0) = 1
    generalize w i = a
    fin_cases a <;> rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hones i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- **Theorem 6 (Yaakobi–Bruck–Siegel cyclic symbol-pair distance bound, sharp form)**: for every
binary cyclic code $C \subseteq \mathbb{F}_2^n$ with $\mathrm{d}_{\mathrm{H}}(C) < n$,
$3\,\mathrm{d}_{\mathrm{H}}(C) \le 2\,\mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem three_mul_hammingMinDist_le_two_mul_symbolPairMinDist {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hd : (C : Set (Fin n → ZMod 2)).hammingMinDist < n) :
    3 * (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      2 * symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
  rcases (C : Set (Fin n → ZMod 2)).subsingleton_or_nontrivial with hsub | hnt
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]
    exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
      TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := 2) hnt
    have hc_mem : x - y ∈ C := C.sub_mem hx hy
    have hc_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsp_eq : symbolPairWeight (x - y) = symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
      rw [symbolPairWeight_def, symbolPairMinDist_def, ← TauCeti.bSymbolDist_eq_bSymbolWeight_sub,
        hdist]
    rw [← hsp_eq]
    by_cases hlt : hammingNorm (x - y) < n
    · exact three_mul_hammingMinDist_le_two_mul_symbolPairWeight_of_mem hC hc_mem hc_ne hlt
    · have hnorm_le : hammingNorm (x - y) ≤ n := by
        simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x - y)
      have hnorm_eq : hammingNorm (x - y) = n :=
        le_antisymm hnorm_le (Nat.not_lt.mp hlt)
      have hsp_le : symbolPairWeight (x - y) ≤ n := TauCeti.bSymbolWeight_le 2 (x - y)
      have hnorm_le_sp : hammingNorm (x - y) ≤ symbolPairWeight (x - y) :=
        hammingNorm_le_symbolPairWeight (x - y)
      have hsp_n : symbolPairWeight (x - y) = n := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_dist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
      have hw_mem : w₁ - w₂ ∈ C := C.sub_mem hw₁ hw₂
      have hw_norm : hammingNorm (w₁ - w₂) = (C : Set (Fin n → ZMod 2)).hammingMinDist := by
        rw [← TauCeti.hammingDist_eq_hammingNorm_sub, hw_dist]
      have hcomp_mem : (x - y) - (w₁ - w₂) ∈ C := C.sub_mem hc_mem hw_mem
      have hsum_n := hammingNorm_sub_add_hammingNorm_of_eq_card (w := w₁ - w₂) hnorm_eq
      rw [hw_norm] at hsum_n
      have hcomp_pos : 0 < hammingNorm ((x - y) - (w₁ - w₂)) := by omega
      have hcomp_ne : (x - y) - (w₁ - w₂) ≠ 0 := hammingNorm_pos_iff.mp hcomp_pos
      have hd_le_comp : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
          hammingNorm ((x - y) - (w₁ - w₂)) :=
        Set.hammingMinDist_le_hammingNorm C.zero_mem hcomp_mem hcomp_ne
      omega

/-- For every binary cyclic code $C \subseteq \mathbb{F}_2^n$ of dimension at least `2`,
$3\,\mathrm{d}_{\mathrm{H}}(C) \le 2\,\mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_two_le_finrank {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hdim : 2 ≤ Module.finrank (ZMod 2) C) :
    3 * (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      2 * symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
  refine three_mul_hammingMinDist_le_two_mul_symbolPairMinDist hC ?_
  by_contra hge
  push Not at hge
  let φ : ZMod 2 →ₗ[ZMod 2] (Fin n → ZMod 2) := LinearMap.const
  have hle_range : C ≤ LinearMap.range φ := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      exact (LinearMap.range φ).zero_mem
    · have hnorm_n : hammingNorm c = n :=
        le_antisymm (by simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := c))
          (hge.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0))
      exact ⟨1, (eq_const_one_of_hammingNorm_eq hnorm_n).symm⟩
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_range_le φ
  have hfin_le : Module.finrank (ZMod 2) C ≤ 1 :=
    (Submodule.finrank_mono hle_range).trans hfin_range
  omega

/-- For every binary cyclic code $C \subseteq \mathbb{F}_2^n$ of length $n \ge 3$ satisfying
$C^{\perp_{\mathrm{Euc}}} \subseteq C$,
$3\,\mathrm{d}_{\mathrm{H}}(C) \le 2\,\mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_euclideanDual_le {n : ℕ}
    (hn : 3 ≤ n) {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hdual : C.euclideanDual ≤ C) :
    3 * (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      2 * symbolPairMinDist (C : Set (Fin n → ZMod 2)) := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hmono := Submodule.finrank_mono hdual
  exact three_mul_hammingMinDist_le_two_mul_symbolPairMinDist_of_two_le_finrank hC (by omega)

/-- **Counterexample to the unqualified cyclic symbol-pair distance bound at $n = 2$**:
the binary repetition code $C = \{00, 11\} \subseteq \mathbb{F}_2^2$ is a nonzero binary cyclic
code satisfying the dual-containment hypothesis $C^{\perp_{\mathrm{Euc}}} \subseteq C$, with
$\mathrm{d}_{\mathrm{H}}(C) = 2$ and $\mathrm{d}_{\mathrm{sp}}(C) = 2$, violating
$3\,\mathrm{d}_{\mathrm{H}}(C) \le 2\,\mathrm{d}_{\mathrm{sp}}(C)$. -/
theorem yaakobi_bound_counterexample_repetition_fin_two :
    let C := TauCeti.repetitionCode (ZMod 2) (Fin 2)
    TauCeti.IsCyclicCode C ∧
      C.euclideanDual ≤ C ∧
      C ≠ ⊥ ∧
      (C : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 ∧
      symbolPairMinDist (C : Set (Fin 2 → ZMod 2)) = 2 ∧
      ¬ (3 * (C : Set (Fin 2 → ZMod 2)).hammingMinDist ≤
          2 * symbolPairMinDist (C : Set (Fin 2 → ZMod 2))) := by
  dsimp only
  set C := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  have hcyc : TauCeti.IsCyclicCode C := TauCeti.isCyclicCode_repetitionCode 2
  have hdual : C.euclideanDual ≤ C := by
    rw [TauCeti.euclideanDual_repetitionCode]
    intro x hx
    rw [TauCeti.mem_singleParityCheckCode, Fin.sum_univ_two] at hx
    rw [TauCeti.mem_repetitionCode]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Function.const_apply]
      exact (zmod_two_add_eq_zero_iff _ _).mp hx
  have hne_bot : C ≠ ⊥ := by
    intro hbot
    have hmem : Function.const (Fin 2) (1 : ZMod 2) ∈ C :=
      (TauCeti.mem_repetitionCode (ZMod 2) (Fin 2)).mpr ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  have hdH : (C : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hdsp : symbolPairMinDist (C : Set (Fin 2 → ZMod 2)) = 2 := by
    have h1 : symbolPairMinDist (C : Set (Fin 2 → ZMod 2)) ≤ 2 :=
      TauCeti.bSymbolMinDist_le_card 2 (C : Set (Fin 2 → ZMod 2))
    have h2 : (C : Set (Fin 2 → ZMod 2)).hammingMinDist ≤
        symbolPairMinDist (C : Set (Fin 2 → ZMod 2)) :=
      hammingMinDist_le_symbolPairMinDist (C : Set (Fin 2 → ZMod 2))
    omega
  refine ⟨hcyc, hdual, hne_bot, hdH, hdsp, ?_⟩
  rw [hdH, hdsp]
  omega

end

end Papers.arxiv_2409_10979
