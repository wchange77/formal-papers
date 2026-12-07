module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Moran Baruch, Pradip Bose,
   Alper Buyuktosunoglu, Nir Drucker, Subhankar Pal, Tomer Pelleg, Kanthi Sarpatwar, Hayim
   Shaul, Omri Soceanu, Roman Vaculin, "Efficient Pruning for Machine Learning Under Homomorphic
   Encryption", arXiv:2207.03384 (v1), https://arxiv.org/abs/2207.03384, DOI:
   https://doi.org/10.1007/978-3-031-51482-1_11. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2207_03384.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIMD Homomorphic Encryption, Rotate-and-Sum, and Sparse Zero-Flagged Tile Algebra

Formalizes Sections 3.1, 3.3, 5 (Enhancing HeLayers), and 6.4 of *Efficient Pruning for Machine
Learning Under Homomorphic Encryption* (`arXiv:2207.03384v1`, Aharoni et al., 2022):

## Main definitions

- `SimdHEScheme`, `SimdHEScheme.ExactCorrect`, `SimdHEScheme.ApproxCorrect`: SIMD homomorphic
  encryption supporting `Gen`, `Enc`, `Dec`, `Add`, `Mul`, and cyclic `Rot` (`main.tex:295-309`).
- `SimdHEScheme.evalPoly`, `SimdHEScheme.rotateAndSum`: homomorphic polynomial evaluation and the
  logarithmic-depth rotate-and-sum reduction (`main.tex:579, 719, 865-866`).
- `cyclicShiftSimdHE`, `boundedNoiseSimdHE`: non-degenerate exact and CKKS-style approximate
  instantiations of `SimdHEScheme`.
- `SparseTile`, `sparseEncode`, `sparseAdd`, `sparseHadamardMul`, `sparseMatMul`,
  `sparseBlockedTileMul`: HeLayers zero-flag sparse tile representation and algebra
  (`main.tex:621-628`).

## Main results

- `SimdHEScheme.ExactCorrect.dec_evalPoly`: homomorphic polynomial evaluation (and square
  activation) commutes with decryption.
- `SimdHEScheme.ExactCorrect.dec_rotateAndSum_pow_two`: `d` rotations and `d` additions sum all
  `2 ^ d` ciphertext slots into every slot (`main.tex:719`).
- `tileAt_mul`: exact blocked matrix multiplication identity on zero-padded tile tensors.
- `sparseToDense_sparseBlockedTileMul`: skipping zero-flagged tiles computes the exact same tile
  matrix product as dense evaluation (`main.tex:624-628`).
- `sparseMatMulOps_denseRight`: exact reduction of HE tile multiplications from `totalTiles` to
  `activeTileCount` (`main.tex:624-628, 717-724`).
-/

public section

namespace Papers.arxiv_2207_03384

open scoped Matrix

/-! ### SIMD Homomorphic Encryption (`main.tex:291-309`) -/

/-- A SIMD homomorphic encryption scheme operating on `s`-slot message vectors over a scalar ring
`R`, exposing the six primitives `Gen`, `Enc`, `Dec`, `Add`, `Mul`, `Rot` (`main.tex:295-309`). -/
structure SimdHEScheme (R : Type*) (s : ℕ) where
  /-- Key-pair type returned by `gen`. -/
  KeyPair : Type*
  /-- Ciphertext type encrypting an `s`-slot vector. -/
  Ciphertext : Type*
  /-- Key generation producing a valid key pair. -/
  gen : KeyPair
  /-- Encrypt an `s`-dimensional plaintext vector. -/
  enc : KeyPair → (Fin s → R) → Ciphertext
  /-- Decrypt a ciphertext into an `s`-dimensional plaintext vector. -/
  dec : KeyPair → Ciphertext → (Fin s → R)
  /-- Homomorphic slot-wise addition (`Add`). -/
  add : KeyPair → Ciphertext → Ciphertext → Ciphertext
  /-- Homomorphic slot-wise multiplication (`Mul`). -/
  mul : KeyPair → Ciphertext → Ciphertext → Ciphertext
  /-- Homomorphic cyclic slot rotation by `n` slots (`Rot`). -/
  rot : KeyPair → Ciphertext → ℕ → Ciphertext

namespace SimdHEScheme

/-- Exact correctness of a SIMD HE scheme (`main.tex:297, 302-307`), stated on arbitrary
ciphertexts to support multi-layer non-interactive circuit composition (`main.tex:271, 313`). -/
structure ExactCorrect {R : Type*} [CommRing R] {s : ℕ} (hs : 0 < s)
    (S : SimdHEScheme R s) : Prop where
  /-- Decryption inverts encryption exactly. -/
  dec_enc : ∀ k M, S.dec k (S.enc k M) = M
  /-- Homomorphic addition decrypts to slot-wise addition. -/
  dec_add : ∀ k c₁ c₂, S.dec k (S.add k c₁ c₂) = S.dec k c₁ + S.dec k c₂
  /-- Homomorphic multiplication decrypts to slot-wise multiplication. -/
  dec_mul : ∀ k c₁ c₂, S.dec k (S.mul k c₁ c₂) = S.dec k c₁ * S.dec k c₂
  /-- Homomorphic rotation decrypts to cyclic slot shift `(i + n) mod s`. -/
  dec_rot : ∀ k c n (i : Fin s),
    S.dec k (S.rot k c n) i = S.dec k c ⟨(i.val + n) % s, Nat.mod_lt _ hs⟩

/-- Approximate correctness of a real-valued SIMD HE scheme such as CKKS (`main.tex:297`), where
each key pair determines an error bound `ε k > 0` with `|M i - Dec(Enc(M)) i| ≤ ε k`. -/
structure ApproxCorrect {s : ℕ} (S : SimdHEScheme ℝ s) (ε : S.KeyPair → ℝ) : Prop where
  /-- The key-dependent approximation tolerance is strictly positive. -/
  eps_pos : ∀ k, 0 < ε k
  /-- Decryption of a fresh encryption agrees with the message within `ε k` in every slot. -/
  dec_enc_approx : ∀ k (M : Fin s → ℝ) (i : Fin s), |M i - S.dec k (S.enc k M) i| ≤ ε k

/-- Homomorphic fresh-ciphertext addition equation from `main.tex:303`. -/
theorem ExactCorrect.dec_add_enc {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (M M' : Fin s → R) :
    S.dec k (S.add k (S.enc k M) (S.enc k M')) = M + M' := by
  rw [hS.dec_add, hS.dec_enc, hS.dec_enc]

/-- Homomorphic fresh-ciphertext multiplication equation from `main.tex:304`. -/
theorem ExactCorrect.dec_mul_enc {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (M M' : Fin s → R) :
    S.dec k (S.mul k (S.enc k M) (S.enc k M')) = M * M' := by
  rw [hS.dec_mul, hS.dec_enc, hS.dec_enc]

/-- Homomorphic fresh-ciphertext cyclic rotation equation from `main.tex:305`. -/
theorem ExactCorrect.dec_rot_enc {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (M : Fin s → R)
    (n : ℕ) (i : Fin s) :
    S.dec k (S.rot k (S.enc k M) n) i = M ⟨(i.val + n) % s, Nat.mod_lt _ hs⟩ := by
  rw [hS.dec_rot, hS.dec_enc]

/-- Every exact real SIMD HE scheme is approximately correct for any positive tolerance `ε`. -/
theorem ExactCorrect.approxCorrect {s : ℕ} {hs : 0 < s} {S : SimdHEScheme ℝ s}
    (hS : S.ExactCorrect hs) (ε : S.KeyPair → ℝ) (hε : ∀ k, 0 < ε k) :
    S.ApproxCorrect ε where
  eps_pos := hε
  dec_enc_approx k M i := by
    rw [hS.dec_enc, sub_self, abs_zero]
    exact le_of_lt (hε k)

/-- Homomorphic square activation `c ↦ mul c c` decrypts to slot-wise `squareAct`
(`main.tex:579, 865`). -/
theorem ExactCorrect.dec_squareAct {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (c : S.Ciphertext)
    (i : Fin s) :
    S.dec k (S.mul k c c) i = squareAct (S.dec k c i) := by
  rw [hS.dec_mul, Pi.mul_apply, squareAct_apply, sq]

/-- Homomorphic ciphertext power `c ^ n` computed by repeated `Mul`. -/
def cipherPow {R : Type*} [CommRing R] {s : ℕ} (S : SimdHEScheme R s)
    (k : S.KeyPair) (c : S.Ciphertext) : ℕ → S.Ciphertext
  | 0 => S.enc k 1
  | n + 1 => S.mul k (cipherPow S k c n) c

/-- Decryption of `cipherPow` equals slot-wise exponentiation. -/
theorem ExactCorrect.dec_cipherPow {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (c : S.Ciphertext)
    (n : ℕ) (i : Fin s) :
    S.dec k (S.cipherPow k c n) i = (S.dec k c i) ^ n := by
  induction n with
  | zero =>
    simp only [cipherPow, hS.dec_enc, pow_zero, Pi.one_apply]
  | succ n ih =>
    simp only [cipherPow, hS.dec_mul, Pi.mul_apply, ih, pow_succ]

/-- Truncated homomorphic polynomial evaluation summing degrees `0, ..., n - 1`. -/
def evalPolyTrunc {R : Type*} [CommRing R] {s : ℕ} (S : SimdHEScheme R s)
    (k : S.KeyPair) (p : Polynomial R) (c : S.Ciphertext) : ℕ → S.Ciphertext
  | 0 => S.enc k 0
  | n + 1 =>
    S.add k (evalPolyTrunc S k p c n)
      (S.mul k (S.enc k (fun _ => p.coeff n)) (S.cipherPow k c n))

/-- Decryption of `evalPolyTrunc` matches the truncated power-series sum in every slot. -/
theorem ExactCorrect.dec_evalPolyTrunc {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (p : Polynomial R)
    (c : S.Ciphertext) (n : ℕ) (i : Fin s) :
    S.dec k (S.evalPolyTrunc k p c n) i =
      ∑ r ∈ Finset.range n, p.coeff r * (S.dec k c i) ^ r := by
  induction n with
  | zero =>
    change S.dec k (S.enc k 0) i = 0
    rw [hS.dec_enc]
    rfl
  | succ n ih =>
    change S.dec k (S.add k (S.evalPolyTrunc k p c n)
      (S.mul k (S.enc k (fun _ => p.coeff n)) (S.cipherPow k c n))) i = _
    rw [hS.dec_add, Pi.add_apply, ih, hS.dec_mul, Pi.mul_apply, hS.dec_enc,
      hS.dec_cipherPow, Finset.sum_range_succ]

/-- Homomorphic evaluation of any univariate polynomial activation `p : Polynomial R`
(`main.tex:579, 865-866`). -/
def evalPoly {R : Type*} [CommRing R] {s : ℕ} (S : SimdHEScheme R s)
    (k : S.KeyPair) (p : Polynomial R) (c : S.Ciphertext) : S.Ciphertext :=
  S.evalPolyTrunc k p c (p.natDegree + 1)

/-- Evaluating any polynomial `p` homomorphically on `c` decrypts to slot-wise evaluation of `p`
(`main.tex:579, 865-866`). -/
theorem ExactCorrect.dec_evalPoly {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (p : Polynomial R)
    (c : S.Ciphertext) (i : Fin s) :
    S.dec k (S.evalPoly k p c) i = p.eval (S.dec k c i) := by
  unfold evalPoly
  rw [hS.dec_evalPolyTrunc, Polynomial.eval_eq_sum_range]

/-- Logarithmic-depth rotate-and-sum reduction over `2 ^ d` consecutive cyclic slots using `d`
rotations and `d` additions (`main.tex:719`). -/
def rotateAndSum {R : Type*} {s : ℕ} (S : SimdHEScheme R s)
    (k : S.KeyPair) (c : S.Ciphertext) : ℕ → S.Ciphertext
  | 0 => c
  | d + 1 =>
    let prev := rotateAndSum S k c d
    S.add k prev (S.rot k prev (2 ^ d))

/-- After `d` steps of rotate-and-sum, slot `i` decrypts to the cyclic sum of `2 ^ d` consecutive
slots starting at `i` (`main.tex:719`). -/
theorem ExactCorrect.dec_rotateAndSum {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (c : S.Ciphertext)
    (d : ℕ) (i : Fin s) :
    S.dec k (S.rotateAndSum k c d) i =
      ∑ r ∈ Finset.range (2 ^ d), S.dec k c ⟨(i.val + r) % s, Nat.mod_lt _ hs⟩ := by
  induction d generalizing i with
  | zero =>
    change S.dec k c i = ∑ r ∈ Finset.range 1, S.dec k c ⟨(i.val + r) % s, Nat.mod_lt _ hs⟩
    simp only [Finset.sum_range_one, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | succ d ih =>
    change S.dec k (S.add k (S.rotateAndSum k c d) (S.rot k (S.rotateAndSum k c d) (2 ^ d))) i = _
    rw [hS.dec_add, Pi.add_apply, hS.dec_rot, ih, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    apply Fin.ext
    simp only [Nat.mod_add_mod, add_assoc]

/-- When the slot count is a power of two (`s = 2 ^ d`, as in CKKS with `16384 = 2 ^ 14` slots,
`main.tex:717, 719`), `d` rounds of rotate-and-sum place the full vector sum into every slot. -/
theorem ExactCorrect.dec_rotateAndSum_pow_two {R : Type*} [CommRing R] {d : ℕ}
    {S : SimdHEScheme R (2 ^ d)} (hS : S.ExactCorrect (Nat.two_pow_pos d))
    (k : S.KeyPair) (M : Fin (2 ^ d) → R) (i : Fin (2 ^ d)) :
    S.dec k (S.rotateAndSum k (S.enc k M) d) i = ∑ j : Fin (2 ^ d), M j := by
  have hs : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [hS.dec_rotateAndSum]
  simp only [hS.dec_enc]
  rw [← Fin.sum_univ_eq_sum_range (fun r => M ⟨(i.val + r) % 2 ^ d, Nat.mod_lt _ hs⟩)]
  let e : Equiv.Perm (Fin (2 ^ d)) :=
    { toFun := fun r => ⟨(i.val + r.val) % 2 ^ d, Nat.mod_lt _ hs⟩
      invFun := fun j => ⟨(j.val + (2 ^ d - i.val)) % 2 ^ d, Nat.mod_lt _ hs⟩
      left_inv := fun r => by
        apply Fin.ext
        dsimp only
        have hi : i.val < 2 ^ d := i.isLt
        have hr : r.val < 2 ^ d := r.isLt
        rw [Nat.mod_add_mod, show i.val + r.val + (2 ^ d - i.val) = r.val + 2 ^ d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hi : i.val < 2 ^ d := i.isLt
        have hj : j.val < 2 ^ d := j.isLt
        rw [Nat.add_mod_mod, show i.val + (j.val + (2 ^ d - i.val)) = j.val + 2 ^ d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  exact Equiv.sum_comp e M

/-- Skipping homomorphic addition with an encrypted zero vector leaves decryption unchanged
(`main.tex:626`). -/
theorem ExactCorrect.dec_add_enc_zero {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (c : S.Ciphertext) :
    S.dec k (S.add k (S.enc k 0) c) = S.dec k c := by
  rw [hS.dec_add, hS.dec_enc, zero_add]

/-- Skipping homomorphic multiplication with an encrypted zero vector produces zero
(`main.tex:626`). -/
theorem ExactCorrect.dec_mul_enc_zero {R : Type*} [CommRing R] {s : ℕ} {hs : 0 < s}
    {S : SimdHEScheme R s} (hS : S.ExactCorrect hs) (k : S.KeyPair) (c : S.Ciphertext) :
    S.dec k (S.mul k (S.enc k 0) c) = 0 := by
  rw [hS.dec_mul, hS.dec_enc, zero_mul]

end SimdHEScheme

/-- Concrete exact SIMD HE scheme over any commutative ring `R` and slot count `s > 0`, keyed by
a secret cyclic slot offset `k : Fin s`. -/
def cyclicShiftSimdHE (R : Type*) [CommRing R] (s : ℕ) (hs : 0 < s) : SimdHEScheme R s where
  KeyPair := Fin s
  Ciphertext := Fin s → R
  gen := ⟨1 % s, Nat.mod_lt _ hs⟩
  enc k M i := M ⟨(i.val + k.val) % s, Nat.mod_lt _ hs⟩
  dec k c i := c ⟨(i.val + (s - k.val)) % s, Nat.mod_lt _ hs⟩
  add _ c₁ c₂ := c₁ + c₂
  mul _ c₁ c₂ := c₁ * c₂
  rot _ c n i := c ⟨(i.val + n) % s, Nat.mod_lt _ hs⟩

/-- `cyclicShiftSimdHE` unconditionally satisfies `ExactCorrect`. -/
theorem cyclicShiftSimdHE_exactCorrect (R : Type*) [CommRing R] (s : ℕ) (hs : 0 < s) :
    (cyclicShiftSimdHE R s hs).ExactCorrect hs where
  dec_enc k M := by
    ext i
    change M ⟨((i.val + (s - k.val)) % s + k.val) % s, _⟩ = M i
    congr 1
    apply Fin.ext
    dsimp only
    have hk : k.val < s := k.isLt
    have hi : i.val < s := i.isLt
    rw [Nat.mod_add_mod, show i.val + (s - k.val) + k.val = i.val + s by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  dec_add _ _ _ := rfl
  dec_mul _ _ _ := rfl
  dec_rot k c n i := by
    change c ⟨((i.val + (s - k.val)) % s + n) % s, _⟩ =
      c ⟨((i.val + n) % s + (s - k.val)) % s, _⟩
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + (s - k.val) + n = i.val + n + (s - k.val)
      by omega]

/-- Concrete CKKS-style approximate SIMD HE scheme over `ℝ` with deterministic nonzero decryption
noise `δ / 2` bounded by tolerance `δ > 0` (`main.tex:297`). -/
noncomputable def boundedNoiseSimdHE (s : ℕ) (hs : 0 < s) (δ : ℝ) : SimdHEScheme ℝ s where
  KeyPair := Unit
  Ciphertext := (Fin s → ℝ) × (Fin s → ℝ)
  gen := ()
  enc _ M := (M, fun _ => δ / 2)
  dec _ c i := c.1 i + c.2 i
  add _ c₁ c₂ := (c₁.1 + c₂.1, c₁.2 + c₂.2)
  mul _ c₁ c₂ := (c₁.1 * c₂.1, c₁.1 * c₂.2 + c₂.1 * c₁.2 + c₁.2 * c₂.2)
  rot _ c n :=
    (fun i => c.1 ⟨(i.val + n) % s, Nat.mod_lt _ hs⟩,
     fun i => c.2 ⟨(i.val + n) % s, Nat.mod_lt _ hs⟩)

/-- Exact decryption error formula for `boundedNoiseSimdHE`: decrypting a fresh encryption adds
deterministic noise `δ / 2` to every slot. -/
theorem boundedNoiseSimdHE_dec_enc (s : ℕ) (hs : 0 < s) (δ : ℝ)
    (k : (boundedNoiseSimdHE s hs δ).KeyPair) (M : Fin s → ℝ) (i : Fin s) :
    (boundedNoiseSimdHE s hs δ).dec k ((boundedNoiseSimdHE s hs δ).enc k M) i = M i + δ / 2 := by
  rfl

/-- `boundedNoiseSimdHE` satisfies `ApproxCorrect` with tolerance `δ > 0` and exhibits genuinely
nonzero decryption error `δ / 2`. -/
theorem boundedNoiseSimdHE_approxCorrect (s : ℕ) (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    (boundedNoiseSimdHE s hs δ).ApproxCorrect (fun _ => δ) := by
  refine ⟨fun _ => hδ, fun _ M i => ?_⟩
  change |M i - (M i + δ / 2)| ≤ δ
  have hsub : M i - (M i + δ / 2) = -(δ / 2) := by ring
  rw [hsub, abs_neg, abs_of_pos (by linarith)]
  linarith

/-! ### Blocked Matrix Multiplication on Tile Tensors (`main.tex:271, 621-628`) -/

/-- Exact blocked matrix multiplication on zero-padded tile tensors: the `(bi, bj)` tile of
`A * B` equals the sum over inner tile indices `bk` of `tileAt A bi bk * tileAt B bk bj`,
including boundary padding when tile dimensions do not divide matrix dimensions. -/
theorem tileAt_mul {R : Type*} [Semiring R] {M K N t₁ t₂ t₃ : ℕ}
    (ht₂ : 0 < t₂)
    (A : Matrix (Fin M) (Fin K) R) (B : Matrix (Fin K) (Fin N) R)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₃)) :
    tileAt (A * B) t₁ t₃ bi bj =
      ∑ bk : Fin (ceilDiv K t₂), tileAt A t₁ t₂ bi bk * tileAt B t₂ t₃ bk bj := by
  ext r c
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  by_cases hrc : bi.val * t₁ + r.val < M ∧ bj.val * t₃ + c.val < N
  · rw [tileAt_apply_of_lt _ _ _ _ _ _ _ hrc.1 hrc.2, Matrix.mul_apply]
    rw [← Fintype.sum_prod_type']
    symm
    have hsub : ∑ p : Fin (ceilDiv K t₂) × Fin t₂,
        tileAt A t₁ t₂ bi p.1 r p.2 * tileAt B t₂ t₃ p.1 bj p.2 c =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (ceilDiv K t₂) × Fin t₂ =>
          p.1.val * t₂ + p.2.val < K),
          tileAt A t₁ t₂ bi p.1 r p.2 * tileAt B t₂ t₃ p.1 bj p.2 c := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [tileAt_apply_of_not_lt A t₁ t₂ bi p.1 r p.2 (fun h => hp h.2), zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun p hp =>
      ⟨p.1.val * t₂ + p.2.val, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have hval : p₁.1.val * t₂ + p₁.2.val = p₂.1.val * t₂ + p₂.2.val := congrArg Fin.val heq
      have hq1 : (p₁.1.val * t₂ + p₁.2.val) / t₂ = p₁.1.val := by
        rw [mul_comm, Nat.mul_add_div ht₂, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
      have hq2 : (p₂.1.val * t₂ + p₂.2.val) / t₂ = p₂.1.val := by
        rw [mul_comm, Nat.mul_add_div ht₂, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
      have hr1 : (p₁.1.val * t₂ + p₁.2.val) % t₂ = p₁.2.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt]
      have hr2 : (p₂.1.val * t₂ + p₂.2.val) % t₂ = p₂.2.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt]
      exact Prod.ext
        (Fin.ext (hq1.symm.trans ((congrArg (· / t₂) hval).trans hq2)))
        (Fin.ext (hr1.symm.trans ((congrArg (· % t₂) hval).trans hr2)))
    · intro k _
      refine ⟨(⟨k.val / t₂, div_lt_ceilDiv k.isLt ht₂⟩, ⟨k.val % t₂, Nat.mod_lt _ ht₂⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : k.val / t₂ * t₂ + k.val % t₂ = k.val := by
          rw [mul_comm]; exact Nat.div_add_mod k.val t₂
        exact hk.symm ▸ k.isLt
      · apply Fin.ext
        dsimp only
        rw [mul_comm]; exact Nat.div_add_mod k.val t₂
    · intro p hp
      have hpK : p.1.val * t₂ + p.2.val < K := (Finset.mem_filter.mp hp).2
      rw [tileAt_apply_of_lt A t₁ t₂ bi p.1 r p.2 hrc.1 hpK,
        tileAt_apply_of_lt B t₂ t₃ p.1 bj p.2 c hpK hrc.2]
  · rw [tileAt_apply_of_not_lt _ _ _ _ _ _ _ hrc]
    symm
    refine Finset.sum_eq_zero fun bk _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hr : bi.val * t₁ + r.val < M
    · have hc : ¬ bj.val * t₃ + c.val < N := fun hc => hrc ⟨hr, hc⟩
      rw [tileAt_apply_of_not_lt B t₂ t₃ bk bj q c (fun h => hc h.2), mul_zero]
    · rw [tileAt_apply_of_not_lt A t₁ t₂ bi bk r q (fun h => hr h.1), zero_mul]

/-! ### HeLayers Zero-Flag Sparse Tile Algebra (`main.tex:621-628`) -/

/-- Zero-flagged tile representation matching HeLayers (`main.tex:625-627`): `zero` represents an
unallocated `null` tile with the zero-flag set, and `dense val` represents an allocated tile. -/
inductive SparseTile (α : Type*) where
  /-- Unallocated `null` tile with zero-flag set (`main.tex:625`). -/
  | zero
  /-- Allocated non-null tile holding payload `val`. -/
  | dense (val : α)
  deriving DecidableEq

/-- Materialize a `SparseTile` to its dense value (`zero ↦ 0`, `dense T ↦ T`). -/
def sparseToDense {α : Type*} [Zero α] : SparseTile α → α
  | .zero => 0
  | .dense T => T

/-- `sparseToDense` maps `.zero` to `0`. -/
@[simp] theorem sparseToDense_zero {α : Type*} [Zero α] :
    sparseToDense (SparseTile.zero : SparseTile α) = 0 := by
  rfl

/-- `sparseToDense` maps `.dense T` to `T`. -/
@[simp] theorem sparseToDense_dense {α : Type*} [Zero α] (T : α) :
    sparseToDense (SparseTile.dense T) = T := by
  rfl

/-- HeLayers zero-aware tile encoder (`main.tex:624-625`): returns `SparseTile.zero` without
allocating a ciphertext iff all entries vanish. -/
def sparseEncode {α : Type*} [Zero α] [DecidableEq α] (T : α) : SparseTile α :=
  if T = 0 then .zero else .dense T

/-- Encoding followed by materialization is the identity (`main.tex:624-625`). -/
@[simp] theorem sparseToDense_sparseEncode {α : Type*} [Zero α] [DecidableEq α] (T : α) :
    sparseToDense (sparseEncode T) = T := by
  unfold sparseEncode
  split_ifs with h
  · exact h.symm
  · rfl

/-- `sparseEncode T = .zero` iff `T = 0`. -/
theorem sparseEncode_eq_zero_iff {α : Type*} [Zero α] [DecidableEq α] (T : α) :
    sparseEncode T = .zero ↔ T = 0 := by
  unfold sparseEncode
  split_ifs with h <;> simp [h]

/-- Zero-flag-aware addition (`main.tex:626-627`): if one operand has zero-flag set, return the
other operand without executing HE addition; if both are zero, return `zero`. -/
def sparseAdd {α : Type*} [Add α] : SparseTile α → SparseTile α → SparseTile α
  | .zero, y => y
  | x, .zero => x
  | .dense x, .dense y => .dense (x + y)

/-- Zero-flag-aware multiplication (`main.tex:626-627`): if either operand has zero-flag set,
return `zero` without executing HE multiplication. -/
def sparseMul {α : Type*} [Mul α] : SparseTile α → SparseTile α → SparseTile α
  | .zero, _ => .zero
  | _, .zero => .zero
  | .dense x, .dense y => .dense (x * y)

/-- Zero-flag-aware rectangular tile matrix multiplication (`main.tex:626-627`). -/
def sparseMatMul {R : Type*} [Mul R] [AddCommMonoid R] {t₁ t₂ t₃ : ℕ} :
    SparseTile (Matrix (Fin t₁) (Fin t₂) R) → SparseTile (Matrix (Fin t₂) (Fin t₃) R) →
      SparseTile (Matrix (Fin t₁) (Fin t₃) R)
  | .zero, _ => .zero
  | _, .zero => .zero
  | .dense A, .dense B => .dense (A * B)

/-- `sparseAdd` commutes with `sparseToDense` (`main.tex:626-627`). -/
theorem sparseToDense_sparseAdd {α : Type*} [AddZeroClass α] (x y : SparseTile α) :
    sparseToDense (sparseAdd x y) = sparseToDense x + sparseToDense y := by
  cases x <;> cases y <;> simp [sparseAdd]

/-- `sparseMul` commutes with `sparseToDense` (`main.tex:626-627`). -/
theorem sparseToDense_sparseMul {α : Type*} [MulZeroClass α] (x y : SparseTile α) :
    sparseToDense (sparseMul x y) = sparseToDense x * sparseToDense y := by
  cases x <;> cases y <;> simp [sparseMul]

/-- `sparseMatMul` commutes with `sparseToDense` (`main.tex:626-627`). -/
theorem sparseToDense_sparseMatMul {R : Type*} [Semiring R] {t₁ t₂ t₃ : ℕ}
    (x : SparseTile (Matrix (Fin t₁) (Fin t₂) R))
    (y : SparseTile (Matrix (Fin t₂) (Fin t₃) R)) :
    sparseToDense (sparseMatMul x y) = sparseToDense x * sparseToDense y := by
  cases x <;> cases y <;> simp [sparseMatMul]

/-- Encode an entire `M × N` matrix into a zero-flagged sparse tile grid (`main.tex:624-625`). -/
def sparsePack {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    Fin (ceilDiv M t₁) → Fin (ceilDiv N t₂) → SparseTile (Matrix (Fin t₁) (Fin t₂) R) :=
  fun bi bj => sparseEncode (tileAt W t₁ t₂ bi bj)

/-- Entrywise defining formula for `sparsePack`. -/
theorem sparsePack_apply {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    sparsePack W t₁ t₂ bi bj = sparseEncode (tileAt W t₁ t₂ bi bj) := by
  rfl

/-- Boolean indicator testing whether a `SparseTile` is allocated (non-null). -/
def SparseTile.isDense {α : Type*} : SparseTile α → Bool
  | .zero => false
  | .dense _ => true

/-- `SparseTile.isDense` evaluates to `false` on `SparseTile.zero`. -/
@[simp] theorem SparseTile.isDense_zero {α : Type*} :
    (SparseTile.zero : SparseTile α).isDense = false := by
  rfl

/-- `SparseTile.isDense` evaluates to `true` on `SparseTile.dense x`. -/
@[simp] theorem SparseTile.isDense_dense {α : Type*} (x : α) :
    (SparseTile.dense x).isDense = true := by
  rfl

/-- `SparseTile.isDense t = true` iff `t ≠ SparseTile.zero`. -/
theorem SparseTile.isDense_eq_true_iff {α : Type*} (t : SparseTile α) :
    t.isDense = true ↔ t ≠ SparseTile.zero := by
  cases t <;> simp [SparseTile.isDense]

/-- Number of allocated (non-zero-flagged) tiles in a sparse tile grid. -/
def allocatedTileCount {α : Type*} {B₁ B₂ : ℕ} (G : Fin B₁ → Fin B₂ → SparseTile α) : ℕ :=
  (Finset.univ.filter fun b : Fin B₁ × Fin B₂ => (G b.1 b.2).isDense = true).card

/-- Defining cardinality formula for `allocatedTileCount`. -/
theorem allocatedTileCount_eq {α : Type*} {B₁ B₂ : ℕ}
    (G : Fin B₁ → Fin B₂ → SparseTile α) :
    allocatedTileCount G =
      (Finset.univ.filter fun b : Fin B₁ × Fin B₂ => (G b.1 b.2).isDense = true).card := by
  rfl

/-- Packing a matrix with HeLayers zero-flags allocates exactly `activeTileCount` ciphertexts
(`main.tex:624-625`). -/
theorem allocatedTileCount_sparsePack {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    allocatedTileCount (sparsePack W t₁ t₂) = activeTileCount W t₁ t₂ := by
  rw [activeTileCount_eq_card_filter]
  unfold allocatedTileCount sparsePack
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SparseTile.isDense_eq_true_iff, ne_eq,
    sparseEncode_eq_zero_iff, isZeroTile_iff_tileAt_eq_zero]

/-- Fold a list of sparse tiles using `sparseAdd`. -/
def sparseSumList {α : Type*} [Add α] : List (SparseTile α) → SparseTile α
  | [] => .zero
  | x :: xs => sparseAdd x (sparseSumList xs)

/-- `sparseToDense` commutes with `sparseSumList`. -/
theorem sparseToDense_sparseSumList {α : Type*} [AddMonoid α] (l : List (SparseTile α)) :
    sparseToDense (sparseSumList l) = (l.map sparseToDense).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sparseSumList, List.map_cons, List.sum_cons, sparseToDense_sparseAdd, ih]

/-- Sparse blocked tile matrix multiplication using zero-flag skipping (`main.tex:624-628`). -/
def sparseBlockedTileMul {R : Type*} [Semiring R] {B₁ B₂ B₃ t₁ t₂ t₃ : ℕ}
    (GA : Fin B₁ → Fin B₂ → SparseTile (Matrix (Fin t₁) (Fin t₂) R))
    (GB : Fin B₂ → Fin B₃ → SparseTile (Matrix (Fin t₂) (Fin t₃) R))
    (bi : Fin B₁) (bj : Fin B₃) : SparseTile (Matrix (Fin t₁) (Fin t₃) R) :=
  sparseSumList ((List.finRange B₂).map fun bk => sparseMatMul (GA bi bk) (GB bk bj))

/-- Soundness of HeLayers sparse tile matrix multiplication: skipping every zero-flagged tile
produces the exact same tile tensor product as dense matrix multiplication (`main.tex:624-628`).
-/
theorem sparseToDense_sparseBlockedTileMul {R : Type*} [Semiring R] [DecidableEq R]
    {M K N t₁ t₂ t₃ : ℕ} (ht₂ : 0 < t₂)
    (A : Matrix (Fin M) (Fin K) R) (B : Matrix (Fin K) (Fin N) R)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₃)) :
    sparseToDense (sparseBlockedTileMul (sparsePack A t₁ t₂) (sparsePack B t₂ t₃) bi bj) =
      tileAt (A * B) t₁ t₃ bi bj := by
  unfold sparseBlockedTileMul
  rw [sparseToDense_sparseSumList, List.map_map]
  have hfn : (sparseToDense ∘ fun bk : Fin (ceilDiv K t₂) =>
      sparseMatMul (sparsePack A t₁ t₂ bi bk) (sparsePack B t₂ t₃ bk bj)) =
      fun bk => tileAt A t₁ t₂ bi bk * tileAt B t₂ t₃ bk bj := by
    funext bk
    simp only [Function.comp_apply, sparseToDense_sparseMatMul, sparsePack,
      sparseToDense_sparseEncode]
  rw [hfn, tileAt_mul ht₂ A B bi bj]
  rw [← Fin.sum_univ_def]

/-- Number of non-skipped HE tile multiplications executed when multiplying two sparse tile grids.
-/
def sparseMatMulOpCount {α β : Type*} {B₁ B₂ B₃ : ℕ}
    (GA : Fin B₁ → Fin B₂ → SparseTile α) (GB : Fin B₂ → Fin B₃ → SparseTile β) : ℕ :=
  (Finset.univ.filter fun p : (Fin B₁ × Fin B₂) × Fin B₃ =>
    (GA p.1.1 p.1.2).isDense = true ∧ (GB p.1.2 p.2).isDense = true).card

/-- Defining cardinality formula for `sparseMatMulOpCount`. -/
theorem sparseMatMulOpCount_eq {α β : Type*} {B₁ B₂ B₃ : ℕ}
    (GA : Fin B₁ → Fin B₂ → SparseTile α) (GB : Fin B₂ → Fin B₃ → SparseTile β) :
    sparseMatMulOpCount GA GB =
      (Finset.univ.filter fun p : (Fin B₁ × Fin B₂) × Fin B₃ =>
        (GA p.1.1 p.1.2).isDense = true ∧ (GB p.1.2 p.2).isDense = true).card := by
  rfl

/-- When multiplying a pruned sparse weight matrix `W` against a dense encrypted tensor of `B₃`
tile-columns, HeLayers executes exactly `activeTileCount W t₁ t₂ * B₃` tile multiplications,
eliminating `zeroTileCount W t₁ t₂ * B₃` operations (`main.tex:626-627, 717-724`). -/
theorem sparseMatMulOpCount_denseRight {R : Type*} [Zero R] [DecidableEq R]
    {M K t₁ t₂ B₃ : ℕ} {β : Type*}
    (W : Matrix (Fin M) (Fin K) R)
    (GB : Fin (ceilDiv K t₂) → Fin B₃ → SparseTile β)
    (hGB : ∀ bk bj, GB bk bj ≠ SparseTile.zero) :
    sparseMatMulOpCount (sparsePack W t₁ t₂) GB = activeTileCount W t₁ t₂ * B₃ := by
  rw [activeTileCount_eq_card_filter]
  unfold sparseMatMulOpCount sparsePack
  have hfilt : (Finset.univ.filter fun p : (Fin (ceilDiv M t₁) × Fin (ceilDiv K t₂)) × Fin B₃ =>
      (sparseEncode (tileAt W t₁ t₂ p.1.1 p.1.2)).isDense = true ∧
        (GB p.1.2 p.2).isDense = true) =
      (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv K t₂) =>
        ¬ IsZeroTile W t₁ t₂ b.1 b.2) ×ˢ (Finset.univ : Finset (Fin B₃)) := by
    ext ⟨b, bj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
      SparseTile.isDense_eq_true_iff, ne_eq, sparseEncode_eq_zero_iff,
      isZeroTile_iff_tileAt_eq_zero, hGB b.2 bj, not_false_eq_true]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Exact operation-count decomposition: executed sparse tile multiplications plus eliminated
zero-tile multiplications equal the dense baseline `totalTiles * B₃`. -/
theorem sparseMatMulOpCount_add_saved {R : Type*} [Zero R] [DecidableEq R]
    {M K t₁ t₂ B₃ : ℕ} {β : Type*}
    (W : Matrix (Fin M) (Fin K) R)
    (GB : Fin (ceilDiv K t₂) → Fin B₃ → SparseTile β)
    (hGB : ∀ bk bj, GB bk bj ≠ SparseTile.zero) :
    sparseMatMulOpCount (sparsePack W t₁ t₂) GB + zeroTileCount W t₁ t₂ * B₃ =
      totalTiles M K t₁ t₂ * B₃ := by
  rw [sparseMatMulOpCount_denseRight W GB hGB, ← add_mul, add_comm,
    zeroTileCount_add_activeTileCount]

end Papers.arxiv_2207_03384
