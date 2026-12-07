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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_06101.Combinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Extension to Multivariate Monomial Evaluation

Formalizes distributed multivariate monomial evaluation protocols, the nonzero-input
counterexample showing that negative coordinates obstruct monomial recovery from power-encoded
servers, and the sharp domain repair on strictly positive inputs `(0, ∞)^k` establishing exact
access-redundancy tradeoff equivalence with quantized linear computation under standard Lean
axioms (`arXiv:2305.06101v2`, Section VII).

## Main declarations

* `Papers.«arxiv-2305.06101».NonzeroVec`, `Papers.«arxiv-2305.06101».intMonomialEval`,
  `Papers.«arxiv-2305.06101».intMonomialEncode`: nonzero real input vectors `(ℝ \ {0})^k` and
  classical integer-power (`zpow`) monomial evaluation and server encoding.
* `Papers.«arxiv-2305.06101».erratumLinearProtocol`,
  `Papers.«arxiv-2305.06101».erratumLinearProtocol_hasLinearDecoding`,
  `Papers.«arxiv-2305.06101».intMonomialEncode_erratum_eq`,
  `Papers.«arxiv-2305.06101».not_exists_decode_intMonomialEncode_erratum`,
  `Papers.«arxiv-2305.06101».exists_linearDec_protocol_no_nonzero_monomial_decode`,
  `Papers.«arxiv-2305.06101».neg_one_sq_rpow_half_ne`: genuine `{0, 1}` linear-decoding protocol
  whose integer-exponent monomial encoding collapses `(-1, -1)` and `(1, 1)` to `(1, 1)` while
  `x₀^1 x₁^0` takes distinct values `-1 ≠ 1`.
* `Papers.«arxiv-2305.06101».PosVec`, `Papers.«arxiv-2305.06101».posVecLogEquiv`,
  `Papers.«arxiv-2305.06101».PosMonomialProtocol`,
  `Papers.«arxiv-2305.06101».PosMonomialProtocol.IsSystematic`,
  `Papers.«arxiv-2305.06101».PosMonomialProtocol.HasPowerDecoding`,
  `Papers.«arxiv-2305.06101».IsPosMonomialFeasible`,
  `Papers.«arxiv-2305.06101».IsSystematicPosMonomialFeasible`,
  `Papers.«arxiv-2305.06101».IsPowerDecPosMonomialFeasible`: positive vectors `(0, ∞)^k`,
  `log`/`exp` bijection, positive monomial protocols, systematicity, power decoding, and
  asymptotic feasibility predicates.
* `Papers.«arxiv-2305.06101».prod_rpow_eq_prod_server_rpow`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.toPosMonomialOfLinearDec`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.toPosMonomial`,
  `Papers.«arxiv-2305.06101».PosMonomialProtocol.toAccessProtocol`,
  `Papers.«arxiv-2305.06101».isSystematicFeasible_iff_isSystematicPosMonomialFeasible`,
  `Papers.«arxiv-2305.06101».isLinearDecFeasible_iff_isPowerDecPosMonomialFeasible`,
  `Papers.«arxiv-2305.06101».isFeasible_iff_isPosMonomialFeasible`: power-product algebra,
  protocol translations, and exact asymptotic tradeoff equivalences.
* `Papers.«arxiv-2305.06101».posMonomialFourWitness_eval`,
  `Papers.«arxiv-2305.06101».erratumLinearProtocol_toPosMonomial_posVec`: non-vacuity and
  positive-domain recovery witnesses on `PosVec 4` and `PosVec 2`.

## Source correspondence

Section VII (`\label{sec:monomials}`, lines 1241–1266) of
`Acess_full.tex` (`arXiv:2305.06101v2`):
* Linear-decoding coefficient relation `∑ μ_j λ_{z_j, i} = w_i` (lines 1243–1252):
  `LinearCompProtocol.HasLinearDecoding.exists_coeff_sum_eq`.
* Monomial family `F̂_A` and power-product server protocol (lines 1254–1265):
  `PosMonomialProtocol`, `PosMonomialProtocol.IsSystematic`, `prod_rpow_eq_prod_server_rpow`,
  `LinearCompProtocol.toPosMonomialOfLinearDec`,
  `isSystematicFeasible_iff_isSystematicPosMonomialFeasible`,
  `isLinearDecFeasible_iff_isPowerDecPosMonomialFeasible`, `isFeasible_iff_isPosMonomialFeasible`.

## Domain restriction to strictly positive inputs

In Section VII (`\label{sec:monomials}`, lines 1255–1265 of `arXiv:2305.06101v2`), line 1255
restricts inputs only to nonzero real vectors `x ∈ (ℝ \ {0})^k`, and line 1263 rewrites
`x_i^{μ_j λ_{z_j, i}} = (x_i^{λ_{z_j, i}})^{μ_j}`. Over `ℝ \ {0}`, negative coordinates violate
fractional power associativity (`((-1)^2)^(1/2) = 1 ≠ -1`), and even for `{0, 1}`-exponents and
purely integer server encodings (`y₀ = x₀ + x₁`, `y₁ = x₀ - x₁`, so `ŷ₀ = x₀ x₁`, `ŷ₁ = x₀ x₁⁻¹`
under classical integer powers), `x = (-1, -1)` and `x = (1, 1)` yield identical server values
`ŷ = (1, 1)` while `x₀^1 x₁^0` evaluates to `-1` and `+1`
(`not_exists_decode_intMonomialEncode_erratum`). Restricting inputs to strictly positive real
vectors `PosVec k = (0, ∞)^k` yields the exact power-product identity and feasibility equivalence
(`isFeasible_iff_isPosMonomialFeasible`).
-/

public section

namespace Papers.arxiv_2305_06101

/-! ### 1. Nonzero real vectors and disproof of monomial recovery on `(ℝ \ {0})^k` -/

/-- Vectors in `Fin k → ℝ` with all coordinates nonzero (`(ℝ \ {0})^k`). -/
abbrev NonzeroVec (k : ℕ) : Type := {x : Fin k → ℝ // ∀ j, x j ≠ 0}

/-- Classical integer-power (`zpow`) evaluation of `∏ j, (x j) ^ (w j)` on `NonzeroVec k`. -/
noncomputable def intMonomialEval {k : ℕ} (w : Fin k → ℤ) (x : NonzeroVec k) : ℝ :=
  ∏ j : Fin k, (x.1 j) ^ (w j)

/-- Definitional expansion of `intMonomialEval`. -/
theorem intMonomialEval_def {k : ℕ} (w : Fin k → ℤ) (x : NonzeroVec k) :
    intMonomialEval w x = ∏ j : Fin k, (x.1 j) ^ (w j) := by rfl

/-- Classical integer-power (`zpow`) server encoding `ŷ_i = ∏ j, (x j) ^ (Λ_{i, j})` on
`NonzeroVec k`, free of any real-power totalization on negative bases. -/
noncomputable def intMonomialEncode {k n : ℕ} (Λ : Matrix (Fin n) (Fin k) ℤ) (x : NonzeroVec k) :
    Fin n → ℝ := fun i ↦ ∏ j : Fin k, (x.1 j) ^ (Λ i j)

/-- Definitional expansion of `intMonomialEncode`. -/
theorem intMonomialEncode_def {k n : ℕ} (Λ : Matrix (Fin n) (Fin k) ℤ) (x : NonzeroVec k) :
    intMonomialEncode Λ x = fun i ↦ ∏ j : Fin k, (x.1 j) ^ (Λ i j) := by rfl

@[simp] theorem intMonomialEncode_apply {k n : ℕ} (Λ : Matrix (Fin n) (Fin k) ℤ)
    (x : NonzeroVec k) (i : Fin n) : intMonomialEncode Λ x i = ∏ j : Fin k, (x.1 j) ^ (Λ i j) := by
  rfl

/-- Integer encoding matrix `[[1, 1], [1, -1]]` for the counterexample `{0, 1}`-protocol. -/
def erratumIntMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- Explicit linear-decoding `{0, 1}`-protocol on `Fin 2` encoding `(x₀ + x₁, x₀ - x₁)` and
recovering `w₀ x₀ + w₁ x₁` via `((w₀ + w₁)/2) y₀ + ((w₀ - w₁)/2) y₁`. -/
noncomputable def erratumLinearProtocol : AccessProtocol ({0, 1} : Set ℝ) 2 2 2 where
  encode :=
    { toFun := fun x ↦ ![x 0 + x 1, x 0 - x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  query _ := Finset.univ
  card_query_le _ := by simp
  decode w v := ((w.1 0 + w.1 1) / 2) * v ⟨0, Finset.mem_univ 0⟩ +
    ((w.1 0 - w.1 1) / 2) * v ⟨1, Finset.mem_univ 1⟩
  correct w x := by
    rw [Fin.sum_univ_two]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `erratumLinearProtocol` satisfies `HasLinearDecoding`. -/
theorem erratumLinearProtocol_hasLinearDecoding : erratumLinearProtocol.HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  refine ⟨![(w.1 0 + w.1 1) / 2, (w.1 0 - w.1 1) / 2], fun i hi ↦ (hi (Finset.mem_univ i)).elim,
    fun x ↦ ?_⟩
  change ((w.1 0 + w.1 1) / 2) * erratumLinearProtocol.encode x 0 +
      ((w.1 0 - w.1 1) / 2) * erratumLinearProtocol.encode x 1 =
    ∑ i : Fin 2, ![(w.1 0 + w.1 1) / 2, (w.1 0 - w.1 1) / 2] i * erratumLinearProtocol.encode x i
  rw [Fin.sum_univ_two]; rfl

/-- The encoding matrix of `erratumLinearProtocol` is the real cast of `erratumIntMatrix`. -/
theorem erratumLinearProtocol_encodeMatrix :
    erratumLinearProtocol.encodeMatrix = erratumIntMatrix.map Int.cast := by
  ext i j; rw [LinearCompProtocol.encodeMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [erratumLinearProtocol, erratumIntMatrix]

/-- Nonzero input vector `(-1, -1) ∈ (ℝ \ {0})^2`. -/
def nonzeroVecNegOne : NonzeroVec 2 := ⟨![-1, -1], fun j ↦ by fin_cases j <;> norm_num⟩

/-- Nonzero input vector `(1, 1) ∈ (ℝ \ {0})^2`. -/
def nonzeroVecOne : NonzeroVec 2 := ⟨![1, 1], fun j ↦ by fin_cases j <;> norm_num⟩

/-- Both `(-1, -1)` and `(1, 1)` map to `(1, 1)` under `intMonomialEncode erratumIntMatrix`,
whereas the `{0, 1}`-exponent monomial `x₀^1 x₁^0` evaluates to `-1` and `1` respectively. -/
theorem intMonomialEncode_erratum_eq :
    intMonomialEncode erratumIntMatrix nonzeroVecNegOne = ![1, 1] ∧
      intMonomialEncode erratumIntMatrix nonzeroVecOne = ![1, 1] ∧
      intMonomialEval ![1, 0] nonzeroVecNegOne = -1 ∧
      intMonomialEval ![1, 0] nonzeroVecOne = 1 :=
  ⟨by ext i; fin_cases i <;> simp [intMonomialEncode, erratumIntMatrix, nonzeroVecNegOne,
      Fin.prod_univ_two],
   by ext i; fin_cases i <;> simp [intMonomialEncode, erratumIntMatrix, nonzeroVecOne,
      Fin.prod_univ_two],
   by simp [intMonomialEval, nonzeroVecNegOne, Fin.prod_univ_two],
   by simp [intMonomialEval, nonzeroVecOne, Fin.prod_univ_two]⟩

/-- The `{0, 1}` query vector `(1, 0)` belongs to `coeffVectors ({0, 1} : Set ℝ) 2`. -/
theorem erratumTarget_mem_coeffVectors :
    (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ coeffVectors ({0, 1} : Set ℝ) 2 := by
  rw [mem_coeffVectors]; intro j; fin_cases j <;> simp

/-- **Disproof on `(ℝ \ {0})^2`**: no decoding function `dec : (Fin 2 → ℝ) → ℝ` (power-product or
arbitrary) can recover the `{0, 1}`-monomial `x₀^1 x₁^0` across all `x : NonzeroVec 2` from the
monomial server encoding `intMonomialEncode erratumIntMatrix x`. -/
theorem not_exists_decode_intMonomialEncode_erratum :
    ¬ ∃ dec : (Fin 2 → ℝ) → ℝ, ∀ x : NonzeroVec 2,
      dec (intMonomialEncode erratumIntMatrix x) = intMonomialEval ![1, 0] x := by
  rintro ⟨dec, hdec⟩
  obtain ⟨hneg_enc, hpos_enc, hneg_val, hpos_val⟩ := intMonomialEncode_erratum_eq
  have h1 := hdec nonzeroVecNegOne; have h2 := hdec nonzeroVecOne
  rw [hneg_enc, hneg_val] at h1; rw [hpos_enc, hpos_val] at h2; linarith

/-- Joint standing-hypothesis disproof on `(ℝ \ {0})^2`: there exist a linearly-decodable
`{0, 1}`-protocol `P : AccessProtocol ({0, 1} : Set ℝ) 2 2 2`, an integer encoding matrix
`Λ : Matrix (Fin 2) (Fin 2) ℤ` with `P.encodeMatrix = Λ.map Int.cast`, and a `{0, 1}`-exponent
vector `w : Fin 2 → ℤ` such that no server subset `S : Finset (Fin 2)` and decoding map
`dec : (S → ℝ) → ℝ` can recover `intMonomialEval w x` across all `x : NonzeroVec 2`. -/
theorem exists_linearDec_protocol_no_nonzero_monomial_decode :
    ∃ (P : AccessProtocol ({0, 1} : Set ℝ) 2 2 2) (Λ : Matrix (Fin 2) (Fin 2) ℤ)
      (w : Fin 2 → ℤ),
      P.HasLinearDecoding ∧
      P.encodeMatrix = Λ.map Int.cast ∧
      (fun j ↦ (w j : ℝ)) ∈ coeffVectors ({0, 1} : Set ℝ) 2 ∧
      ¬ ∃ (S : Finset (Fin 2)) (dec : (S → ℝ) → ℝ), ∀ x : NonzeroVec 2,
        dec (fun i ↦ intMonomialEncode Λ x i.1) = intMonomialEval w x :=
  ⟨erratumLinearProtocol, erratumIntMatrix, ![1, 0],
    erratumLinearProtocol_hasLinearDecoding, erratumLinearProtocol_encodeMatrix,
    (mem_coeffVectors.mpr fun j ↦ by fin_cases j <;> simp), fun ⟨_, dec, hdec⟩ ↦
      not_exists_decode_intMonomialEncode_erratum ⟨fun y ↦ dec (fun i ↦ y i.1), hdec⟩⟩

/-- Failure of `(x^λ)^μ = x^{μ λ}` for negative real base `x = -1`, `λ = 2`, `μ = 1/2`. -/
theorem neg_one_sq_rpow_half_ne : (((-1 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) ≠ (-1 : ℝ) := by norm_num

/-! ### 2. Strictly positive inputs `(0, ∞)^k` and positive monomial protocols -/

/-- Vectors in `Fin k → ℝ` with all coordinates strictly positive (`(0, ∞)^k`). -/
abbrev PosVec (k : ℕ) : Type := {x : Fin k → ℝ // ∀ j, 0 < x j}

/-- Every coordinate of `x : PosVec k` is strictly positive. -/
theorem PosVec.pos {k : ℕ} (x : PosVec k) (j : Fin k) : 0 < x.1 j := x.2 j

/-- Every coordinate of `x : PosVec k` is nonnegative. -/
theorem PosVec.nonneg {k : ℕ} (x : PosVec k) (j : Fin k) : 0 ≤ x.1 j := (x.2 j).le

/-- Every coordinate of `x : PosVec k` is nonzero. -/
theorem PosVec.ne_zero {k : ℕ} (x : PosVec k) (j : Fin k) : x.1 j ≠ 0 := (x.2 j).ne'

/-- Inclusion of `PosVec k` into `NonzeroVec k`. -/
def PosVec.toNonzeroVec {k : ℕ} (x : PosVec k) : NonzeroVec k := ⟨x.1, x.ne_zero⟩

/-- Coordinatewise logarithm/exponential bijection `PosVec k ≃ (Fin k → ℝ)`. -/
noncomputable def posVecLogEquiv (k : ℕ) : PosVec k ≃ (Fin k → ℝ) where
  toFun x j := Real.log (x.1 j)
  invFun u := ⟨fun j ↦ Real.exp (u j), fun j ↦ Real.exp_pos (u j)⟩
  left_inv x := Subtype.ext (funext fun j ↦ Real.exp_log (x.2 j))
  right_inv u := funext fun j ↦ Real.log_exp (u j)

@[simp] theorem posVecLogEquiv_apply {k : ℕ} (x : PosVec k) (j : Fin k) :
    posVecLogEquiv k x j = Real.log (x.1 j) := by rfl

@[simp] theorem posVecLogEquiv_symm_apply {k : ℕ} (u : Fin k → ℝ) (j : Fin k) :
    ((posVecLogEquiv k).symm u).1 j = Real.exp (u j) := by rfl

/-- Evaluation of the real-exponent multivariate monomial `∏ j, (x j) ^ (w j)` on `PosVec k`. -/
noncomputable def posMonomialEval {k : ℕ} (w : Fin k → ℝ) (x : PosVec k) : ℝ :=
  ∏ j : Fin k, (x.1 j) ^ (w j)

/-- Definitional expansion of `posMonomialEval`. -/
theorem posMonomialEval_def {k : ℕ} (w : Fin k → ℝ) (x : PosVec k) :
    posMonomialEval w x = ∏ j : Fin k, (x.1 j) ^ (w j) := by rfl

/-- Every monomial `posMonomialEval w x` on `PosVec k` is strictly positive. -/
theorem posMonomialEval_pos {k : ℕ} (w : Fin k → ℝ) (x : PosVec k) : 0 < posMonomialEval w x :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (x.2 j) (w j)

/-- Logarithm converts `posMonomialEval w x` into the inner product `∑ j, w j * log (x j)`. -/
theorem log_posMonomialEval {k : ℕ} (w : Fin k → ℝ) (x : PosVec k) :
    Real.log (posMonomialEval w x) = ∑ j : Fin k, w j * Real.log (x.1 j) := by
  rw [posMonomialEval_def, Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (x.2 j) (w j)).ne']
  exact Finset.sum_congr rfl fun j _ ↦ Real.log_rpow (x.2 j) (w j)

/-- Evaluating `posMonomialEval w` on `exp u` equals `exp (∑ j, w j * u j)`. -/
theorem posMonomialEval_symm_posVecLogEquiv {k : ℕ} (w : Fin k → ℝ) (u : Fin k → ℝ) :
    posMonomialEval w ((posVecLogEquiv k).symm u) = Real.exp (∑ j : Fin k, w j * u j) := by
  rw [posMonomialEval_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [posVecLogEquiv_symm_apply, ← Real.exp_mul, mul_comm]

/-- Distributed protocol for evaluating multivariate monomials `∏ j, (x j) ^ (w j)` (`w ∈ A^k`)
on strictly positive input vectors `x : PosVec k`, storing `n` monomial-encoded server values
`∏ j, (x j) ^ (exponents i j)` and accessing at most `l` servers per query. -/
structure PosMonomialProtocol (A : Set ℝ) (k n l : ℕ) where
  /-- Server exponent matrix `Λ ∈ ℝ^{n × k}`. -/
  exponents : Matrix (Fin n) (Fin k) ℝ
  /-- Queried server subset determined by `w ∈ coeffVectors A k`. -/
  query : {w : Fin k → ℝ // w ∈ coeffVectors A k} → Finset (Fin n)
  /-- Access bound `(query w).card ≤ l`. -/
  card_query_le : ∀ w, (query w).card ≤ l
  /-- Decoding map from downloaded server entries to `ℝ`. -/
  decode : (w : {w : Fin k → ℝ // w ∈ coeffVectors A k}) → (query w → ℝ) → ℝ
  /-- Decoding the queried servers recovers `∏ j, (x j) ^ (w j)` for every `x : PosVec k`. -/
  correct : ∀ (w : {w : Fin k → ℝ // w ∈ coeffVectors A k}) (x : PosVec k),
    decode w (fun i ↦ ∏ j : Fin k, (x.1 j) ^ (exponents i.1 j)) = ∏ j : Fin k, (x.1 j) ^ (w.1 j)

/-- Value `∏ j, (x j) ^ (M.exponents i j)` stored at server `i` by `M : PosMonomialProtocol`. -/
noncomputable def PosMonomialProtocol.encodeVal {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) (x : PosVec k) (i : Fin n) : ℝ :=
  ∏ j : Fin k, (x.1 j) ^ (M.exponents i j)

@[simp] theorem PosMonomialProtocol.encodeVal_apply {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) (x : PosVec k) (i : Fin n) :
    M.encodeVal x i = ∏ j : Fin k, (x.1 j) ^ (M.exponents i j) := by rfl

/-- Every server entry `M.encodeVal x i` on `x : PosVec k` is strictly positive. -/
theorem PosMonomialProtocol.encodeVal_pos {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) (x : PosVec k) (i : Fin n) : 0 < M.encodeVal x i :=
  posMonomialEval_pos (M.exponents i) x

/-- Correctness of `M` restated in terms of `M.encodeVal`. -/
theorem PosMonomialProtocol.correct_encodeVal {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) (w : {w // w ∈ coeffVectors A k}) (x : PosVec k) :
    M.decode w (fun i ↦ M.encodeVal x i.1) = ∏ j : Fin k, (x.1 j) ^ (w.1 j) :=
  M.correct w x

/-- `M` is systematic if every coordinate `x j` is stored uncoded at a distinct server. -/
def PosMonomialProtocol.IsSystematic {A : Set ℝ} {k n l : ℕ} (M : PosMonomialProtocol A k n l) :
    Prop := ∃ emb : Fin k ↪ Fin n, ∀ j : Fin k, M.exponents (emb j) = Pi.single j 1

/-- Definitional expansion of `PosMonomialProtocol.IsSystematic`. -/
theorem PosMonomialProtocol.isSystematic_def {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) : M.IsSystematic =
      (∃ emb : Fin k ↪ Fin n, ∀ j : Fin k, M.exponents (emb j) = Pi.single j 1) := by rfl

@[simp, grind =]
theorem PosMonomialProtocol.isSystematic_iff {A : Set ℝ} {k n l : ℕ}
    {M : PosMonomialProtocol A k n l} : M.IsSystematic ↔
      ∃ emb : Fin k ↪ Fin n, ∀ j : Fin k, M.exponents (emb j) = Pi.single j 1 := by rfl

/-- In a systematic positive monomial protocol, server `emb j` stores `x.1 j`. -/
theorem PosMonomialProtocol.IsSystematic.encodeVal_eq {A : Set ℝ} {k n l : ℕ}
    {M : PosMonomialProtocol A k n l} (hM : M.IsSystematic) :
    ∃ emb : Fin k ↪ Fin n, ∀ (x : PosVec k) (j : Fin k), M.encodeVal x (emb j) = x.1 j := by
  obtain ⟨emb, hemb⟩ := hM
  exact ⟨emb, fun x j ↦ by
    rw [PosMonomialProtocol.encodeVal_apply, hemb j, Finset.prod_eq_single j]
    exacts [by simp, fun m _ hm ↦ by simp [hm], fun hj ↦ (hj (Finset.mem_univ j)).elim]⟩

/-- A positive monomial protocol has power decoding if each decoded output is a power product
`∏ i ∈ M.query w, (M.encodeVal x i) ^ (μ i)` of the queried server values. -/
def PosMonomialProtocol.HasPowerDecoding {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) : Prop :=
  ∀ (w : {w // w ∈ coeffVectors A k}), ∃ μ : Fin n → ℝ, (∀ i, i ∉ M.query w → μ i = 0) ∧
    ∀ x : PosVec k,
      M.decode w (fun i ↦ M.encodeVal x i.1) = ∏ i ∈ M.query w, (M.encodeVal x i) ^ (μ i)

/-- Definitional expansion of `PosMonomialProtocol.HasPowerDecoding`. -/
theorem PosMonomialProtocol.hasPowerDecoding_def {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) :
    M.HasPowerDecoding = (∀ (w : {w // w ∈ coeffVectors A k}), ∃ μ : Fin n → ℝ,
      (∀ i, i ∉ M.query w → μ i = 0) ∧ ∀ x : PosVec k,
        M.decode w (fun i ↦ M.encodeVal x i.1) =
          ∏ i ∈ M.query w, (M.encodeVal x i) ^ (μ i)) := by rfl

@[simp, grind =]
theorem PosMonomialProtocol.hasPowerDecoding_iff {A : Set ℝ} {k n l : ℕ}
    {M : PosMonomialProtocol A k n l} :
    M.HasPowerDecoding ↔ ∀ (w : {w // w ∈ coeffVectors A k}), ∃ μ : Fin n → ℝ,
      (∀ i, i ∉ M.query w → μ i = 0) ∧ ∀ x : PosVec k,
        M.decode w (fun i ↦ M.encodeVal x i.1) =
          ∏ i ∈ M.query w, (M.encodeVal x i) ^ (μ i) := by rfl

/-- Asymptotic `(α, β)`-feasibility of positive-input multivariate monomial evaluation for `A`. -/
def IsPosMonomialFeasible (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, Nonempty (PosMonomialProtocol A (k i) (n i) (l i))) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsPosMonomialFeasible`. -/
theorem isPosMonomialFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsPosMonomialFeasible A α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, Nonempty (PosMonomialProtocol A (k i) (n i) (l i))) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isPosMonomialFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsPosMonomialFeasible A α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, Nonempty (PosMonomialProtocol A (k i) (n i) (l i))) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- Asymptotic `(α, β)`-feasibility of systematic positive monomial evaluation for `A`. -/
def IsSystematicPosMonomialFeasible (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.IsSystematic) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsSystematicPosMonomialFeasible`. -/
theorem isSystematicPosMonomialFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsSystematicPosMonomialFeasible A α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.IsSystematic) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isSystematicPosMonomialFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsSystematicPosMonomialFeasible A α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.IsSystematic) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- Asymptotic `(α, β)`-feasibility of power-decoded positive monomial evaluation for `A`. -/
def IsPowerDecPosMonomialFeasible (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.HasPowerDecoding) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsPowerDecPosMonomialFeasible`. -/
theorem isPowerDecPosMonomialFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsPowerDecPosMonomialFeasible A α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.HasPowerDecoding) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isPowerDecPosMonomialFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsPowerDecPosMonomialFeasible A α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ M : PosMonomialProtocol A (k i) (n i) (l i), M.HasPowerDecoding) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- Power-decoding monomial feasibility implies general positive-monomial feasibility. -/
theorem IsPowerDecPosMonomialFeasible.isPosMonomialFeasible {A : Set ℝ} {α β : ℝ}
    (h : IsPowerDecPosMonomialFeasible A α β) : IsPosMonomialFeasible A α β := by
  rcases h with ⟨k, n, l, hk, hM, hlim⟩
  exact ⟨k, n, l, hk, fun i ↦ ⟨(hM i).choose⟩, hlim⟩

/-! ### 3. Power-product identity, protocol translations, and exact tradeoff equivalence -/

private lemma rpow_finset_sum_of_pos {ι : Type*} {a : ℝ} (ha : 0 < a) (s : Finset ι)
    (f : ι → ℝ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Real.rpow_add ha, ih, Finset.prod_insert hi]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (z : ℝ) : (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, (f i) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Real.mul_rpow (hf i (Finset.mem_insert_self i s))
      (Finset.prod_nonneg hfs), ih hfs, Finset.prod_insert hi]

/-- **Positive-input power-product identity**: if `∑ i ∈ S, μ i * Λ i j = w j` for every `j`, then
for every `x : PosVec k`, `∏ j, (x j) ^ (w j) = ∏ i ∈ S, (∏ j, (x j) ^ (Λ i j)) ^ (μ i)`. -/
theorem prod_rpow_eq_prod_server_rpow {k n : ℕ} (Λ : Matrix (Fin n) (Fin k) ℝ)
    (S : Finset (Fin n)) (μ : Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ j : Fin k, ∑ i ∈ S, μ i * Λ i j = w j) (x : PosVec k) :
    (∏ j : Fin k, (x.1 j) ^ (w j)) = ∏ i ∈ S, (∏ j : Fin k, (x.1 j) ^ (Λ i j)) ^ (μ i) := by
  calc (∏ j : Fin k, (x.1 j) ^ (w j))
      = ∏ j : Fin k, ∏ i ∈ S, (x.1 j) ^ (μ i * Λ i j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [← hw j, rpow_finset_sum_of_pos (x.2 j) S _]
    _ = ∏ i ∈ S, ∏ j : Fin k, ((x.1 j) ^ (Λ i j)) ^ (μ i) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          rw [mul_comm (μ i) (Λ i j), Real.rpow_mul (x.nonneg j)]
    _ = ∏ i ∈ S, (∏ j : Fin k, (x.1 j) ^ (Λ i j)) ^ (μ i) :=
        Finset.prod_congr rfl fun i _ ↦ (finset_prod_rpow_of_nonneg Finset.univ _
          (fun j _ ↦ (Real.rpow_pos_of_pos (x.2 j) (Λ i j)).le) (μ i)).symm

/-- Direct power-decoding translation of a linear-decoding `AccessProtocol` into a
`PosMonomialProtocol` with the exact same parameters `(k, n, l)` and query sets. -/
noncomputable def LinearCompProtocol.toPosMonomialOfLinearDec {A : Set ℝ} {k n l : ℕ}
    (P : AccessProtocol A k n l) (hP : P.HasLinearDecoding) : PosMonomialProtocol A k n l where
  exponents := P.encodeMatrix
  query := P.query
  card_query_le := P.card_query_le
  decode w v := ∏ i ∈ (P.query w).attach, (v i) ^ ((hP.exists_coeff_sum_eq w).choose i.1)
  correct w x := by
    have hμ := (hP.exists_coeff_sum_eq w).choose_spec.2
    rw [Finset.prod_attach (P.query w)
      (fun i ↦ (∏ j : Fin k, (x.1 j) ^ (P.encodeMatrix i j)) ^
        ((hP.exists_coeff_sum_eq w).choose i))]
    exact (prod_rpow_eq_prod_server_rpow P.encodeMatrix (P.query w)
      (hP.exists_coeff_sum_eq w).choose w.1 hμ x).symm

/-- `P.toPosMonomialOfLinearDec hP` satisfies `HasPowerDecoding`. -/
theorem LinearCompProtocol.toPosMonomialOfLinearDec_hasPowerDecoding {A : Set ℝ} {k n l : ℕ}
    (P : AccessProtocol A k n l) (hP : P.HasLinearDecoding) :
    (P.toPosMonomialOfLinearDec hP).HasPowerDecoding := by
  rw [PosMonomialProtocol.hasPowerDecoding_iff]; intro w
  refine ⟨(hP.exists_coeff_sum_eq w).choose, (hP.exists_coeff_sum_eq w).choose_spec.1, fun x ↦ ?_⟩
  exact Finset.prod_attach (P.query w) (fun i ↦
    (∏ j : Fin k, (x.1 j) ^ (P.encodeMatrix i j)) ^ ((hP.exists_coeff_sum_eq w).choose i))

/-- General `exp`/`log` translation of any `AccessProtocol A k n l` (with arbitrary decoding) into
a `PosMonomialProtocol A k n l`. -/
noncomputable def LinearCompProtocol.toPosMonomial {A : Set ℝ} {k n l : ℕ}
    (P : AccessProtocol A k n l) : PosMonomialProtocol A k n l where
  exponents := P.encodeMatrix
  query := P.query
  card_query_le := P.card_query_le
  decode w v := Real.exp (P.decode w (fun i ↦ Real.log (v i)))
  correct w x := by
    have hfun : (fun i : P.query w ↦ Real.log (∏ j : Fin k, (x.1 j) ^ (P.encodeMatrix i.1 j))) =
        (fun i : P.query w ↦ P.encode (posVecLogEquiv k x) i.1) := funext fun i ↦ by
      rw [P.encode_apply_eq_sum_encodeMatrix]; exact log_posMonomialEval (P.encodeMatrix i.1) x
    rw [hfun, P.correct w (posVecLogEquiv k x)]; simp only [posVecLogEquiv_apply]
    rw [← log_posMonomialEval w.1 x, Real.exp_log (posMonomialEval_pos w.1 x),
      posMonomialEval_def]

/-- General `log`/`exp` translation of any `PosMonomialProtocol A k n l` into an
`AccessProtocol A k n l` with identical parameters `(k, n, l)`. -/
noncomputable def PosMonomialProtocol.toAccessProtocol {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) : AccessProtocol A k n l where
  encode :=
    { toFun := fun u i ↦ ∑ j : Fin k, M.exponents i j * u j
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  query := M.query
  card_query_le := M.card_query_le
  decode w v := Real.log (M.decode w (fun i ↦ Real.exp (v i)))
  correct w u := by
    let x : PosVec k := (posVecLogEquiv k).symm u
    have hfun : (fun i : M.query w ↦ Real.exp (∑ j : Fin k, M.exponents i.1 j * u j)) =
        (fun i : M.query w ↦ M.encodeVal x i.1) :=
      funext fun i ↦ (posMonomialEval_symm_posVecLogEquiv (M.exponents i.1) u).symm
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfun, M.correct_encodeVal w x, ← posMonomialEval_def,
      posMonomialEval_symm_posVecLogEquiv w.1 u, Real.log_exp]

private lemma linear_isSystematic_iff_encodeMatrix {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : P.IsSystematic ↔
      ∃ emb : Fin k ↪ Fin n, ∀ j : Fin k, P.encodeMatrix (emb j) = Pi.single j 1 := by
  rw [LinearCompProtocol.isSystematic_iff]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, fun j ↦ by
      ext m; simp [LinearCompProtocol.encodeMatrix_apply, he, Pi.single_apply, eq_comm]⟩,
    fun ⟨e, he⟩ ↦ ⟨e, fun x j ↦ by
      rw [P.encode_apply_eq_sum_encodeMatrix, he j]; simp [Pi.single_apply]⟩⟩

/-- Translating a systematic linear-decoding protocol via `toPosMonomialOfLinearDec` preserves
systematicity. -/
theorem LinearCompProtocol.IsSystematic.toPosMonomialOfLinearDec {A : Set ℝ} {k n l : ℕ}
    {P : AccessProtocol A k n l} (hSys : P.IsSystematic) (hP : P.HasLinearDecoding) :
    (P.toPosMonomialOfLinearDec hP).IsSystematic := (linear_isSystematic_iff_encodeMatrix P).mp hSys

/-- Translating a systematic `AccessProtocol` via `toPosMonomial` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.toPosMonomial {A : Set ℝ} {k n l : ℕ}
    {P : AccessProtocol A k n l} (hSys : P.IsSystematic) : P.toPosMonomial.IsSystematic :=
  (linear_isSystematic_iff_encodeMatrix P).mp hSys

/-- `M.toAccessProtocol` is systematic if and only if `M` is systematic. -/
theorem PosMonomialProtocol.isSystematic_toAccessProtocol_iff {A : Set ℝ} {k n l : ℕ}
    (M : PosMonomialProtocol A k n l) : M.toAccessProtocol.IsSystematic ↔ M.IsSystematic := by
  rw [linear_isSystematic_iff_encodeMatrix, PosMonomialProtocol.isSystematic_iff]
  have henc : M.toAccessProtocol.encodeMatrix = M.exponents := by
    ext i j; simp [LinearCompProtocol.encodeMatrix_apply, PosMonomialProtocol.toAccessProtocol,
      Pi.single_apply]
  rw [henc]

/-- `toAccessProtocol` is a left inverse to `toPosMonomial`
(`P.toPosMonomial.toAccessProtocol = P`). -/
@[simp] theorem PosMonomialProtocol.toAccessProtocol_toPosMonomial {A : Set ℝ} {k n l : ℕ}
    (P : AccessProtocol A k n l) : P.toPosMonomial.toAccessProtocol = P := by
  have henc : P.toPosMonomial.toAccessProtocol.encode = P.encode := by
    ext j i; exact (P.encode_apply_eq_sum_encodeMatrix (Pi.single j 1) i).symm
  have hdec : P.toPosMonomial.toAccessProtocol.decode = P.decode := by
    ext w v; simp [LinearCompProtocol.toPosMonomial, PosMonomialProtocol.toAccessProtocol]
  cases P
  dsimp [LinearCompProtocol.toPosMonomial, PosMonomialProtocol.toAccessProtocol] at henc hdec ⊢
  congr

/-- If `M : PosMonomialProtocol A k n l` has power decoding, then `M.toAccessProtocol` has linear
decoding. -/
theorem PosMonomialProtocol.HasPowerDecoding.toAccessProtocol {A : Set ℝ} {k n l : ℕ}
    {M : PosMonomialProtocol A k n l} (hM : M.HasPowerDecoding) :
    M.toAccessProtocol.HasLinearDecoding := by
  rw [PosMonomialProtocol.hasPowerDecoding_iff] at hM; rw [LinearCompProtocol.hasLinearDecoding_iff]
  intro w; obtain ⟨μ, hsupp, hpow⟩ := hM w; refine ⟨μ, hsupp, fun u ↦ ?_⟩
  let x : PosVec k := (posVecLogEquiv k).symm u
  have henc : ∀ i : Fin n, M.encodeVal x i = Real.exp (M.toAccessProtocol.encode u i) := fun i ↦
    posMonomialEval_symm_posVecLogEquiv (M.exponents i) u
  have hfun : (fun i : M.query w ↦ Real.exp (M.toAccessProtocol.encode u i.1)) =
      (fun i : M.query w ↦ M.encodeVal x i.1) := funext fun i ↦ (henc i.1).symm
  change Real.log (M.decode w (fun i ↦ Real.exp (M.toAccessProtocol.encode u i.1))) =
    ∑ i ∈ M.query w, μ i * M.toAccessProtocol.encode u i
  rw [hfun, hpow x, Real.log_prod fun i _ ↦
    (Real.rpow_pos_of_pos (M.encodeVal_pos x i) (μ i)).ne']
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.log_rpow (M.encodeVal_pos x i), henc i, Real.log_exp]

/-- Existence equivalence at fixed finite parameters `(k, n, l)` between `AccessProtocol` and
`PosMonomialProtocol`. -/
theorem nonempty_accessProtocol_iff_posMonomialProtocol {A : Set ℝ} {k n l : ℕ} :
    Nonempty (AccessProtocol A k n l) ↔ Nonempty (PosMonomialProtocol A k n l) :=
  ⟨fun ⟨P⟩ ↦ ⟨P.toPosMonomial⟩, fun ⟨M⟩ ↦ ⟨M.toAccessProtocol⟩⟩

/-- Existence equivalence at fixed finite parameters `(k, n, l)` between linear-decoding
`AccessProtocol`s and power-decoding `PosMonomialProtocol`s. -/
theorem exists_hasLinearDecoding_iff_exists_hasPowerDecoding {A : Set ℝ} {k n l : ℕ} :
    (∃ P : AccessProtocol A k n l, P.HasLinearDecoding) ↔
      (∃ M : PosMonomialProtocol A k n l, M.HasPowerDecoding) :=
  ⟨fun ⟨P, hP⟩ ↦ ⟨P.toPosMonomialOfLinearDec hP, P.toPosMonomialOfLinearDec_hasPowerDecoding hP⟩,
    fun ⟨M, hM⟩ ↦ ⟨M.toAccessProtocol, hM.toAccessProtocol⟩⟩

/-- **Exact asymptotic tradeoff equivalence (systematic)**: `(α, β)` is systematic `A`-feasible
if and only if it is systematic positive-monomial `A`-feasible. -/
theorem isSystematicFeasible_iff_isSystematicPosMonomialFeasible {A : Set ℝ} {α β : ℝ} :
    IsSystematicFeasible A α β ↔ IsSystematicPosMonomialFeasible A α β := by
  rw [isSystematicFeasible_iff, isSystematicPosMonomialFeasible_iff]
  exact ⟨fun ⟨k, n, l, hk, hP, hlim⟩ ↦
      ⟨k, n, l, hk, fun i ↦ let ⟨P, hS⟩ := hP i; ⟨P.toPosMonomial, hS.toPosMonomial⟩, hlim⟩,
    fun ⟨k, n, l, hk, hM, hlim⟩ ↦ ⟨k, n, l, hk, fun i ↦
      let ⟨M, hS⟩ := hM i; ⟨M.toAccessProtocol, (M.isSystematic_toAccessProtocol_iff).mpr hS⟩,
        hlim⟩⟩

/-- **Exact asymptotic tradeoff equivalence (linear/power decoding)**: `(α, β)` is linear-decoding
`A`-feasible if and only if it is power-decoding positive-monomial `A`-feasible. -/
theorem isLinearDecFeasible_iff_isPowerDecPosMonomialFeasible {A : Set ℝ} {α β : ℝ} :
    IsLinearDecFeasible A α β ↔ IsPowerDecPosMonomialFeasible A α β := by
  rw [isLinearDecFeasible_iff, isPowerDecPosMonomialFeasible_iff]
  exact ⟨fun ⟨k, n, l, hk, hP, hlim⟩ ↦
      ⟨k, n, l, hk, fun i ↦ exists_hasLinearDecoding_iff_exists_hasPowerDecoding.mp (hP i), hlim⟩,
    fun ⟨k, n, l, hk, hM, hlim⟩ ↦
      ⟨k, n, l, hk, fun i ↦ exists_hasLinearDecoding_iff_exists_hasPowerDecoding.mpr (hM i), hlim⟩⟩

/-- **Exact asymptotic tradeoff equivalence (general decoding)**: `(α, β)` is `A`-feasible for
quantized linear computation if and only if it is `A`-feasible for positive-input multivariate
monomial evaluation. -/
theorem isFeasible_iff_isPosMonomialFeasible {A : Set ℝ} {α β : ℝ} :
    IsFeasible A α β ↔ IsPosMonomialFeasible A α β := by
  rw [isFeasible_iff, isFeasibleFamily_iff, isPosMonomialFeasible_iff]
  exact ⟨fun ⟨k, n, l, hk, hP, hlim⟩ ↦
      ⟨k, n, l, hk, fun i ↦ nonempty_accessProtocol_iff_posMonomialProtocol.mp (hP i), hlim⟩,
    fun ⟨k, n, l, hk, hM, hlim⟩ ↦
      ⟨k, n, l, hk, fun i ↦ nonempty_accessProtocol_iff_posMonomialProtocol.mpr (hM i), hlim⟩⟩

/-! ### 4. Concrete non-vacuity witnesses on `PosVec 4` and `PosVec 2` -/

private noncomputable def majoritySignFour (w : Fin 4 → ℝ) : ℝ :=
  if 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ w j = 1).card then 1 else -1

private lemma card_disagree_majoritySignFour {w : Fin 4 → ℝ} (hw : w ∈ coeffVectors pmOneSet 4) :
    (Finset.univ.filter fun j : Fin 4 ↦ w j ≠ majoritySignFour w).card ≤ 2 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
    (fun j : Fin 4 ↦ w j = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  dsimp [majoritySignFour]; split_ifs with h2
  · change (Finset.univ.filter fun j : Fin 4 ↦ ¬ w j = 1).card ≤ 2; omega
  · have hle := Finset.card_le_card (α := Fin 4)
      (s := Finset.univ.filter fun j : Fin 4 ↦ ¬ w j = -1)
      (t := Finset.univ.filter fun j : Fin 4 ↦ w j = 1) fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, (mem_pmOneSet.mp ((mem_coeffVectors.mp hw) j)).resolve_left hj.2⟩
    change (Finset.univ.filter fun j : Fin 4 ↦ ¬ w j = -1).card ≤ 2; omega

private lemma pmOneFour_linear_combo (w x : Fin 4 → ℝ) :
    majoritySignFour w * (∑ j, x j) +
      ∑ j ∈ (Finset.univ.filter fun j : Fin 4 ↦ w j ≠ majoritySignFour w),
        (w j - majoritySignFour w) * x j = ∑ j, w j * x j := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with h
    · ring
    · rw [not_not] at h; simp [h]

/-- Concrete `5`-server linear-decoding `pmOneSet`-protocol on `Fin 4` accessing at most `3`
servers per query (storing `x 0, x 1, x 2, x 3` and `∑ j, x j`). -/
noncomputable def pmOneFourLinearProtocol : AccessProtocol pmOneSet 4 5 3 where
  encode := appendAllOnes LinearMap.id
  query w := ((Finset.univ.filter fun j : Fin 4 ↦ w.1 j ≠ majoritySignFour w.1).map
    Fin.castSuccEmb) ∪ {Fin.last 4}
  card_query_le w := (Finset.card_union_le _ _).trans <| by
    rw [Finset.card_map, Finset.card_singleton]
    exact Nat.add_le_add_right (card_disagree_majoritySignFour w.2) 1
  decode w v := majoritySignFour w.1 *
      v ⟨Fin.last 4, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ +
    ∑ j ∈ (Finset.univ.filter fun j : Fin 4 ↦ w.1 j ≠ majoritySignFour w.1).attach,
      (w.1 j.1 - majoritySignFour w.1) *
        v ⟨Fin.castSucc j.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
  correct w x := by
    simp only [appendAllOnes_last, appendAllOnes_castSucc, LinearMap.id_apply]
    rw [Finset.sum_attach _ (fun j ↦ (w.1 j - majoritySignFour w.1) * x j)]
    exact pmOneFour_linear_combo w.1 x

/-- `pmOneFourLinearProtocol` satisfies `HasLinearDecoding`. -/
theorem pmOneFourLinearProtocol_hasLinearDecoding :
    pmOneFourLinearProtocol.HasLinearDecoding := by
  classical
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  let D : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ w.1 j ≠ majoritySignFour w.1
  let μ : Fin 5 → ℝ := Fin.lastCases (majoritySignFour w.1)
    (fun j ↦ if j ∈ D then w.1 j - majoritySignFour w.1 else 0)
  refine ⟨μ, ?_, fun x ↦ ?_⟩
  · refine Fin.lastCases (fun hi ↦ (hi (Finset.mem_union_right _
      (Finset.mem_singleton_self _))).elim) (fun j hi ↦ ?_)
    have hjD : j ∉ D := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, h, rfl⟩))
    simp [μ, hjD]
  · have hdisj : Disjoint (D.map Fin.castSuccEmb) ({Fin.last 4} : Finset (Fin 5)) :=
      Finset.disjoint_singleton_right.mpr fun hm ↦
        let ⟨j, _, hj⟩ := Finset.mem_map.mp hm; Fin.castSucc_ne_last j hj
    rw [pmOneFourLinearProtocol.correct w x]; dsimp only [pmOneFourLinearProtocol]
    rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_map, add_comm]
    simp only [μ, Fin.lastCases_last, Fin.coe_castSuccEmb, Fin.lastCases_castSucc,
      appendAllOnes_last, appendAllOnes_castSucc, LinearMap.id_apply]
    rw [← pmOneFour_linear_combo w.1 x]; congr 1; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

/-- Strictly positive input witness `(2, 3, 5, 7) : PosVec 4`. -/
def posVecPrimesFour : PosVec 4 := ⟨![2, 3, 5, 7], fun j ↦ by fin_cases j <;> norm_num⟩

/-- Concrete non-vacuity witness: translating `pmOneFourLinearProtocol` via
`toPosMonomialOfLinearDec` yields a power-decoding `PosMonomialProtocol pmOneSet 4 5 3` that
evaluates `(2, 3, 5, 7)` at `w = (1, -1, 1, 1)` to `70 / 3` using at most `3 < 4` servers. -/
theorem posMonomialFourWitness_eval :
    let M := pmOneFourLinearProtocol.toPosMonomialOfLinearDec
      pmOneFourLinearProtocol_hasLinearDecoding
    let w : {w : Fin 4 → ℝ // w ∈ coeffVectors pmOneSet 4} :=
      ⟨![1, -1, 1, 1], by rw [mem_coeffVectors]; intro j; fin_cases j <;> simp⟩
    M.HasPowerDecoding ∧ (M.query w).card ≤ 3 ∧
      M.decode w (fun i ↦ M.encodeVal posVecPrimesFour i.1) = 70 / 3 := by
  intro M w
  exact ⟨pmOneFourLinearProtocol.toPosMonomialOfLinearDec_hasPowerDecoding _, M.card_query_le w, by
    rw [M.correct_encodeVal w posVecPrimesFour, Fin.prod_univ_four]
    change (2 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-1 : ℝ) * (5 : ℝ) ^ (1 : ℝ) * (7 : ℝ) ^ (1 : ℝ) = 70 / 3
    norm_num⟩

/-- Positive-domain contrast to `not_exists_decode_intMonomialEncode_erratum`: translating
`erratumLinearProtocol` via `toPosMonomialOfLinearDec` keeps the `erratumIntMatrix` exponents,
recovers `x₀^1 x₁^0 = x.1 0` on `PosVec 2`, and evaluates `(3, 5) : PosVec 2` to `3`. -/
theorem erratumLinearProtocol_toPosMonomial_posVec :
    let M := erratumLinearProtocol.toPosMonomialOfLinearDec
      erratumLinearProtocol_hasLinearDecoding
    let w : {w : Fin 2 → ℝ // w ∈ coeffVectors ({0, 1} : Set ℝ) 2} :=
      ⟨![1, 0], erratumTarget_mem_coeffVectors⟩
    let x₃₅ : PosVec 2 := ⟨![3, 5], fun j ↦ by fin_cases j <;> norm_num⟩
    M.exponents = erratumIntMatrix.map Int.cast ∧
      (∀ x : PosVec 2, M.decode w (fun i ↦ M.encodeVal x i.1) = posMonomialEval ![1, 0] x ∧
        posMonomialEval ![1, 0] x = x.1 0) ∧
      M.decode w (fun i ↦ M.encodeVal x₃₅ i.1) = 3 := by
  intro M w x₃₅
  have hall : ∀ x : PosVec 2, M.decode w (fun i ↦ M.encodeVal x i.1) = posMonomialEval ![1, 0] x ∧
      posMonomialEval ![1, 0] x = x.1 0 := fun x ↦ ⟨by
    rw [M.correct_encodeVal w x, ← posMonomialEval_def], by simp [posMonomialEval,
      Fin.prod_univ_two]⟩
  exact ⟨erratumLinearProtocol_encodeMatrix, hall, by rw [(hall x₃₅).1, (hall x₃₅).2]; simp [x₃₅]⟩

end Papers.arxiv_2305_06101
