module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2510_16336.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Sparse Recovery and Verified 1-Sparse Recovery

Implements the linear sketching primitives used in `arXiv:2510.16336`:

1. **Vandermonde $\ell$-sparse recovery** (`main.tex:232-234`): for a prime `p ≥ m`, the linear
   sketch `vandermondeSketch p ℓ m : (Fin m → ZMod p) → (Fin (2 * ℓ) → ZMod p)` maps `x` to
   `r ↦ ∑ j, x j * j ^ r`. Its kernel contains no nonzero `2 * ℓ`-sparse vector
   (`vandermondeSketch_eq_zero_of_card_support_le`), so `sparseRecover` deterministically and
   uniquely recovers every `ℓ`-sparse vector (`sparseRecover_vandermondeSketch_eq`).
2. **Verified 1-sparse recovery** (for the Ahn–Guha–McGregor spanning-forest sketch):
   a 3-scalar linear sketch `(s0, s1, s2) ∈ (ZMod p)^3` using a random evaluation point
   `α : ZMod p`. It deterministically recovers any 1-sparse `{-1, 0, 1}` vector
   (`oneSparseDecode_exact`) and has false-positive count at most `m` over `α : ZMod p` on any
   fixed vector (`oneSparseDecode_falsePositive_card_le`).
3. **Prime selection via Bertrand's postulate**: `choosePrime n` picks a prime in `(n, 2 * n]`.
-/

public section

namespace Papers.arxiv_2510_16336

/-! ### Bertrand prime selection -/

/-- A deterministically chosen prime `p` with `n < p ≤ 2 * n` (for `1 ≤ n`), using Bertrand's
postulate. -/
noncomputable def choosePrime (n : ℕ) : ℕ :=
  if h : n ≠ 0 then Classical.choose (Nat.exists_prime_lt_and_le_two_mul n h) else 2

/-- `choosePrime n` is always prime. -/
theorem choosePrime_prime (n : ℕ) : (choosePrime n).Prime := by
  unfold choosePrime
  split_ifs with h
  · exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n h)).1
  · exact Nat.prime_two

/-- `n < choosePrime n` for every `n : ℕ`. -/
theorem lt_choosePrime (n : ℕ) : n < choosePrime n := by
  unfold choosePrime
  split_ifs with h
  · exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n h)).2.1
  · omega

/-- `choosePrime n ≤ 2 * n` for every `1 ≤ n`. -/
theorem choosePrime_le_two_mul {n : ℕ} (hn : 1 ≤ n) : choosePrime n ≤ 2 * n := by
  unfold choosePrime
  have h : n ≠ 0 := by omega
  rw [dite_eq_left h]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n h)).2.2

/-- `choosePrime n` is a `NeZero` natural number. -/
theorem choosePrime_neZero (n : ℕ) : NeZero (choosePrime n) :=
  ⟨(choosePrime_prime n).ne_zero⟩

/-! ### Support modulo `p` -/

/-- Coordinatewise reduction of an integer vector `x : Fin m → ℤ` modulo `p`. -/
def intVecMod (p : ℕ) {m : ℕ} (x : Fin m → ℤ) : Fin m → ZMod p :=
  fun j ↦ (x j : ZMod p)

/-- Evaluation of `intVecMod` at coordinate `j`. -/
theorem intVecMod_apply (p : ℕ) {m : ℕ} (x : Fin m → ℤ) (j : Fin m) :
    intVecMod p x j = (x j : ZMod p) := by
  rfl

/-- The support `{ j : Fin m | x j ≠ 0 }` of a vector over `ZMod p`. -/
def zmodSupport {p m : ℕ} (x : Fin m → ZMod p) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ x j ≠ 0

/-- Membership characterization for `zmodSupport`. -/
@[simp]
theorem mem_zmodSupport {p m : ℕ} (x : Fin m → ZMod p) (j : Fin m) :
    j ∈ zmodSupport x ↔ x j ≠ 0 := by
  simp [zmodSupport]

/-- Reducing modulo `p` preserves the zero vector. -/
theorem intVecMod_zero (p m : ℕ) : intVecMod p (0 : Fin m → ℤ) = 0 := by
  ext j; simp [intVecMod]

/-- Reducing modulo `p` is additive. -/
theorem intVecMod_add (p : ℕ) {m : ℕ} (x y : Fin m → ℤ) :
    intVecMod p (x + y) = intVecMod p x + intVecMod p y := by
  ext j; simp [intVecMod]

/-- Reducing modulo `p` commutes with finite sums. -/
theorem intVecMod_sum (p : ℕ) {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    intVecMod p (∑ i ∈ s, f i) = ∑ i ∈ s, intVecMod p (f i) := by
  ext j; simp [intVecMod]

/-- When every entry of `x : Fin m → ℤ` has `|x j| < p`, reducing modulo `p` preserves the exact
support of `x`. -/
theorem zmodSupport_intVecMod_eq {p m : ℕ} (x : Fin m → ℤ) (hx : ∀ j, |x j| < (p : ℤ)) :
    zmodSupport (intVecMod p x) = vectorSupport x := by
  ext j
  simp only [mem_zmodSupport, mem_vectorSupport, intVecMod, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hndvd h0
    exact hndvd (h0 ▸ dvd_zero _)
  · intro hne hdvd
    have hdvd_nat : p ∣ (x j).natAbs := Int.ofNat_dvd_left.mp hdvd
    have hpos : 0 < (x j).natAbs := Int.natAbs_pos.mpr hne
    have hle : p ≤ (x j).natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hlt : ((x j).natAbs : ℤ) < p := by
      simpa [Int.natCast_natAbs] using hx j
    omega

/-! ### Vandermonde $\ell$-sparse recovery (`main.tex:232-234`) -/

/-- The `(2 * ℓ) × m` transpose-Vandermonde linear sketch over `ZMod p`:
`(vandermondeSketch p ℓ m x) r = ∑ j : Fin m, x j * (j : ZMod p) ^ r` (`main.tex:232`). -/
def vandermondeSketch (p ℓ m : ℕ) (x : Fin m → ZMod p) : Fin (2 * ℓ) → ZMod p :=
  fun r ↦ ∑ j : Fin m, x j * (j.val : ZMod p) ^ r.val

/-- `vandermondeSketch` sends `0` to `0`. -/
@[simp]
theorem vandermondeSketch_zero (p ℓ m : ℕ) :
    vandermondeSketch p ℓ m 0 = 0 := by
  ext r; simp [vandermondeSketch]

/-- `vandermondeSketch` is additive (`main.tex:234`). -/
theorem vandermondeSketch_add (p ℓ m : ℕ) (x y : Fin m → ZMod p) :
    vandermondeSketch p ℓ m (x + y) =
      vandermondeSketch p ℓ m x + vandermondeSketch p ℓ m y := by
  ext r
  simp only [vandermondeSketch, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `vandermondeSketch` preserves subtraction. -/
theorem vandermondeSketch_sub (p ℓ m : ℕ) (x y : Fin m → ZMod p) :
    vandermondeSketch p ℓ m (x - y) =
      vandermondeSketch p ℓ m x - vandermondeSketch p ℓ m y := by
  ext r
  simp only [vandermondeSketch, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `vandermondeSketch` commutes with finite sums (`main.tex:234`). -/
theorem vandermondeSketch_sum (p ℓ m : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin m → ZMod p) :
    vandermondeSketch p ℓ m (∑ i ∈ s, f i) = ∑ i ∈ s, vandermondeSketch p ℓ m (f i) := by
  ext r
  simp only [vandermondeSketch, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- No nonzero `(2 * ℓ)`-sparse vector lies in the kernel of `vandermondeSketch p ℓ m` when `p`
is prime and `m ≤ p` (`main.tex:232`). -/
theorem eq_zero_of_vandermondeSketch_eq_zero {p ℓ m : ℕ} [Fact p.Prime] (hmp : m ≤ p)
    {y : Fin m → ZMod p} (hsupp : (zmodSupport y).card ≤ 2 * ℓ)
    (hker : vandermondeSketch p ℓ m y = 0) :
    y = 0 := by
  classical
  set S : Finset (Fin m) := zmodSupport y
  set s : ℕ := S.card
  let e : Fin s ≃ S := S.equivFin.symm
  let f : Fin s → ZMod p := fun j ↦ ((e j).1.val : ZMod p)
  let v : Fin s → ZMod p := fun j ↦ y (e j).1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hlt1 : (e j₁).1.val < p := lt_of_lt_of_le (e j₁).1.isLt hmp
    have hlt2 : (e j₂).1.val < p := lt_of_lt_of_le (e j₂).1.isLt hmp
    have hval : (e j₁).1.val = (e j₂).1.val := by
      have h' := congrArg ZMod.val h
      simpa only [f, ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using h'
    exact e.injective (Subtype.ext (Fin.ext hval))
  have hfv : ∀ i : Fin s, (∑ j : Fin s, v j * f j ^ (i : ℕ)) = 0 := by
    intro i
    have hi : i.val < 2 * ℓ := lt_of_lt_of_le i.isLt hsupp
    have hzero : vandermondeSketch p ℓ m y ⟨i.val, hi⟩ = 0 := by
      rw [hker]; rfl
    have hsum_eq :
        (∑ j : Fin s, v j * f j ^ (i : ℕ)) =
          ∑ x : Fin m, y x * (x.val : ZMod p) ^ i.val := by
      calc (∑ j : Fin s, v j * f j ^ (i : ℕ))
          = ∑ x ∈ S.attach, y x.1 * (x.1.val : ZMod p) ^ i.val := by
            refine Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = ∑ x ∈ S, y x * (x.val : ZMod p) ^ i.val :=
            Finset.sum_attach S (fun x ↦ y x * (x.val : ZMod p) ^ i.val)
        _ = ∑ x : Fin m, y x * (x.val : ZMod p) ^ i.val := by
            refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
            have hx0 : y x = 0 := by
              by_contra hne
              exact hxS ((mem_zmodSupport y x).mpr hne)
            simp [hx0]
    rw [hsum_eq]
    exact hzero
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hfv
  ext x
  by_cases hx : x ∈ S
  · have h := congrFun hv0 (e.symm ⟨x, hx⟩)
    simpa only [v, Equiv.apply_symm_apply, Pi.zero_apply] using h
  · by_contra hne
    exact hx ((mem_zmodSupport y x).mpr hne)

/-- `vandermondeSketch p ℓ m` is injective on `ℓ`-sparse vectors (`main.tex:232`). -/
theorem vandermondeSketch_injOn_sparse {p ℓ m : ℕ} [Fact p.Prime] (hmp : m ≤ p)
    {x y : Fin m → ZMod p} (hx : (zmodSupport x).card ≤ ℓ) (hy : (zmodSupport y).card ≤ ℓ)
    (heq : vandermondeSketch p ℓ m x = vandermondeSketch p ℓ m y) :
    x = y := by
  have hsub : (zmodSupport (x - y)).card ≤ 2 * ℓ := by
    have hinc : zmodSupport (x - y) ⊆ zmodSupport x ∪ zmodSupport y := by
      intro j hj
      rw [mem_zmodSupport, Pi.sub_apply] at hj
      rw [Finset.mem_union, mem_zmodSupport, mem_zmodSupport]
      by_contra h
      push Not at h
      exact hj (by rw [h.1, h.2, sub_self])
    calc (zmodSupport (x - y)).card
        ≤ (zmodSupport x ∪ zmodSupport y).card := Finset.card_le_card hinc
      _ ≤ (zmodSupport x).card + (zmodSupport y).card := Finset.card_union_le _ _
      _ ≤ ℓ + ℓ := Nat.add_le_add hx hy
      _ = 2 * ℓ := by omega
  have hker : vandermondeSketch p ℓ m (x - y) = 0 := by
    rw [vandermondeSketch_sub, heq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_vandermondeSketch_eq_zero hmp hsub hker)

/-- Deterministic $\ell$-sparse recovery decoder (`main.tex:232`): given a syndrome
`s : Fin (2 * ℓ) → ZMod p`, outputs the unique `ℓ`-sparse preimage if one exists, and `0`
otherwise. -/
noncomputable def sparseRecover (p ℓ m : ℕ) (s : Fin (2 * ℓ) → ZMod p) : Fin m → ZMod p := by
  classical
  exact if h : ∃ y : Fin m → ZMod p,
      (zmodSupport y).card ≤ ℓ ∧ vandermondeSketch p ℓ m y = s
    then Classical.choose h
    else 0

/-- Exact deterministic recovery of any `ℓ`-sparse vector (`main.tex:232`). -/
theorem sparseRecover_vandermondeSketch_eq {p ℓ m : ℕ} [Fact p.Prime] (hmp : m ≤ p)
    {x : Fin m → ZMod p} (hx : (zmodSupport x).card ≤ ℓ) :
    sparseRecover p ℓ m (vandermondeSketch p ℓ m x) = x := by
  classical
  have hex : ∃ y : Fin m → ZMod p,
      (zmodSupport y).card ≤ ℓ ∧ vandermondeSketch p ℓ m y = vandermondeSketch p ℓ m x :=
    ⟨x, hx, rfl⟩
  unfold sparseRecover
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  exact vandermondeSketch_injOn_sparse hmp hspec.1 hx hspec.2

/-- Cardinality of the `ℓ`-sparse Vandermonde sketch space: `p ^ (2 * ℓ)`. -/
private theorem card_vandermondeSketch_space (p ℓ : ℕ) [NeZero p] :
    Fintype.card (Fin (2 * ℓ) → ZMod p) = p ^ (2 * ℓ) := by
  simp [ZMod.card]

/-- Bit-length upper bound for the `ℓ`-sparse Vandermonde sketch space:
`p ^ (2 * ℓ) ≤ 2 ^ (2 * ℓ * Nat.clog 2 p)`. -/
theorem card_vandermondeSketch_le_two_pow (p ℓ : ℕ) [NeZero p] :
    Fintype.card (Fin (2 * ℓ) → ZMod p) ≤ 2 ^ (2 * ℓ * Nat.clog 2 p) := by
  rw [card_vandermondeSketch_space, mul_comm (2 * ℓ), pow_mul (2 : ℕ)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) (2 * ℓ)

/-! ### Verified 1-sparse recovery (for the AGM spanning-forest sketch) -/

/-- A 3-scalar linear sketch `(s0, s1, s2)` over `ZMod p` for verified 1-sparse recovery:
`s0 = ∑ x_j`, `s1 = ∑ j * x_j`, and `s2 = ∑ x_j * α^j`. -/
@[ext]
structure OneSparseSketch (p : ℕ) where
  /-- Sum of entries `∑ x_j`. -/
  s0 : ZMod p
  /-- Weighted index sum `∑ j * x_j`. -/
  s1 : ZMod p
  /-- Polynomial fingerprint `∑ x_j * α^j`. -/
  s2 : ZMod p
  deriving DecidableEq

/-- Equivalence `OneSparseSketch p ≃ ZMod p × ZMod p × ZMod p`. -/
def oneSparseSketchEquiv (p : ℕ) : OneSparseSketch p ≃ ZMod p × ZMod p × ZMod p where
  toFun sk := (sk.s0, sk.s1, sk.s2)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOneSparseSketch (p : ℕ) [NeZero p] : Fintype (OneSparseSketch p) :=
  Fintype.ofEquiv _ (oneSparseSketchEquiv p).symm

instance instZeroOneSparseSketch (p : ℕ) : Zero (OneSparseSketch p) :=
  ⟨⟨0, 0, 0⟩⟩

instance instAddOneSparseSketch (p : ℕ) : Add (OneSparseSketch p) :=
  ⟨fun a b ↦ ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2⟩⟩

instance instAddCommMonoidOneSparseSketch (p : ℕ) : AddCommMonoid (OneSparseSketch p) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul := nsmulRec

/-- Cardinality of `OneSparseSketch p` is `p ^ 3`. -/
theorem card_oneSparseSketch (p : ℕ) [NeZero p] :
    Fintype.card (OneSparseSketch p) = p ^ 3 := by
  rw [Fintype.card_congr (oneSparseSketchEquiv p)]
  simp [ZMod.card, pow_three]

/-- Encode `x : Fin m → ZMod p` into a verified 1-sparse sketch using evaluation point `α`. -/
def oneSparseEncode (p m : ℕ) (α : ZMod p) (x : Fin m → ZMod p) : OneSparseSketch p where
  s0 := ∑ j : Fin m, x j
  s1 := ∑ j : Fin m, x j * (j.val : ZMod p)
  s2 := ∑ j : Fin m, x j * α ^ j.val

/-- `oneSparseEncode` maps `0` to `0`. -/
@[simp]
theorem oneSparseEncode_zero (p m : ℕ) (α : ZMod p) :
    oneSparseEncode p m α 0 = 0 := by
  ext
  · change (∑ j : Fin m, (0 : ZMod p)) = 0; simp
  · change (∑ j : Fin m, (0 : ZMod p) * (j.val : ZMod p)) = 0; simp
  · change (∑ j : Fin m, (0 : ZMod p) * α ^ j.val) = 0; simp

/-- `oneSparseEncode` is additive. -/
theorem oneSparseEncode_add (p m : ℕ) (α : ZMod p) (x y : Fin m → ZMod p) :
    oneSparseEncode p m α (x + y) =
      oneSparseEncode p m α x + oneSparseEncode p m α y := by
  ext
  · change (∑ j : Fin m, (x j + y j)) = (∑ j : Fin m, x j) + ∑ j : Fin m, y j
    exact Finset.sum_add_distrib
  · change (∑ j : Fin m, (x j + y j) * (j.val : ZMod p)) =
      (∑ j : Fin m, x j * (j.val : ZMod p)) + ∑ j : Fin m, y j * (j.val : ZMod p)
    simp_rw [add_mul]; exact Finset.sum_add_distrib
  · change (∑ j : Fin m, (x j + y j) * α ^ j.val) =
      (∑ j : Fin m, x j * α ^ j.val) + ∑ j : Fin m, y j * α ^ j.val
    simp_rw [add_mul]; exact Finset.sum_add_distrib

/-- `oneSparseEncode` commutes with finite sums. -/
theorem oneSparseEncode_sum (p m : ℕ) (α : ZMod p) {ι : Type*} (s : Finset ι)
    (f : ι → Fin m → ZMod p) :
    oneSparseEncode p m α (∑ i ∈ s, f i) = ∑ i ∈ s, oneSparseEncode p m α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, oneSparseEncode_add, ih]

/-- Decode a `OneSparseSketch p` for a `{-1, 0, 1}`-valued vector over `Fin m`: checks `s0 = ±1`,
computes candidate index `idx = (s1 * s0⁻¹).val < m`, and verifies `s2 = s0 * α ^ idx`. -/
def oneSparseDecode (p m : ℕ) [Fact p.Prime] (α : ZMod p) (sk : OneSparseSketch p) :
    Option (Fin m) :=
  if sk.s0 = 1 ∨ sk.s0 = -1 then
    let idx := (sk.s1 * sk.s0⁻¹).val
    if h : idx < m then
      if sk.s2 = sk.s0 * α ^ idx then some ⟨idx, h⟩ else none
    else none
  else none

/-- Exact deterministic recovery of any 1-sparse `{-1, 0, 1}` vector regardless of `α`. -/
theorem oneSparseDecode_exact {p m : ℕ} [Fact p.Prime] (hmp : m ≤ p) (α : ZMod p)
    {x : Fin m → ZMod p} {e₀ : Fin m} (hsupp : zmodSupport x = {e₀})
    (hpm : x e₀ = 1 ∨ x e₀ = -1) :
    oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ := by
  have hzero : ∀ j : Fin m, j ≠ e₀ → x j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ zmodSupport x := (mem_zmodSupport x j).mpr hne
    rw [hsupp, Finset.mem_singleton] at hmem
    exact hj hmem
  have hs0 : (oneSparseEncode p m α x).s0 = x e₀ := by
    dsimp only [oneSparseEncode]
    rw [Finset.sum_eq_single e₀ (fun j _ hj ↦ hzero j hj)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have hs1 : (oneSparseEncode p m α x).s1 = x e₀ * (e₀.val : ZMod p) := by
    dsimp only [oneSparseEncode]
    rw [Finset.sum_eq_single e₀ (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have hs2 : (oneSparseEncode p m α x).s2 = x e₀ * α ^ e₀.val := by
    dsimp only [oneSparseEncode]
    rw [Finset.sum_eq_single e₀ (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have hne0 : x e₀ ≠ 0 := by
    have hmem : e₀ ∈ zmodSupport x := by rw [hsupp]; exact Finset.mem_singleton_self e₀
    exact (mem_zmodSupport x e₀).mp hmem
  have hidx_eq : ((oneSparseEncode p m α x).s1 * (x e₀)⁻¹).val = e₀.val := by
    rw [hs1, mul_comm (x e₀), mul_assoc, mul_inv_cancel₀ hne0, mul_one]
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_le e₀.isLt hmp)
  unfold oneSparseDecode
  rw [hs0, ite_eq_left hpm]
  dsimp only
  rw [hidx_eq, dite_eq_left e₀.isLt, hs2, ite_eq_left rfl]

/-- False-positive bound for `oneSparseDecode`: for any fixed vector `x : Fin m → ZMod p`, at most
`m` choices of `α : ZMod p` produce `some e₀` with `x e₀ = 0`. -/
theorem oneSparseDecode_falsePositive_card_le {p m : ℕ} [Fact p.Prime] (x : Fin m → ZMod p) :
    (Finset.univ.filter fun α : ZMod p ↦
      ∃ e₀ : Fin m, oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0).card ≤
      m := by
  classical
  set s0 : ZMod p := ∑ j : Fin m, x j
  set s1 : ZMod p := ∑ j : Fin m, x j * (j.val : ZMod p)
  by_cases hpm : s0 = 1 ∨ s0 = -1
  · set idx : ℕ := (s1 * s0⁻¹).val
    by_cases hlt : idx < m
    · by_cases hx0 : x ⟨idx, hlt⟩ = 0
      · let P : Polynomial (ZMod p) :=
          (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ j.val) -
            Polynomial.C s0 * Polynomial.X ^ idx
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff idx) hP0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
          have hsum_c :
              (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ j.val).coeff idx =
                ∑ j : Fin m, if idx = j.val then x j else 0 := by
            change Polynomial.lcoeff (ZMod p) idx
              (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ j.val) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [hsum_c] at hcoeff
          have hsum_coeff :
              (∑ j : Fin m, if idx = j.val then x j else 0) = x ⟨idx, hlt⟩ := by
            rw [Finset.sum_eq_single ⟨idx, hlt⟩]
            · simp
            · intro j _ hj
              have hne : idx ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
              simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum_coeff, hx0] at hcoeff
          simp only [↓reduceIte, zero_sub, neg_eq_zero] at hcoeff
          rcases hpm with h1 | hm1
          · exact one_ne_zero (h1.symm.trans hcoeff)
          · have : (-1 : ZMod p) = 0 := hm1.symm.trans hcoeff
            exact one_ne_zero (neg_eq_zero.mp this)
        have hdeg : P.natDegree ≤ m := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le m, fun j _ ↦ ?_⟩
            exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_X_pow_le j.val).trans (le_of_lt j.isLt))
          · exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_X_pow_le idx).trans (le_of_lt hlt))
        have hsub :
            (Finset.univ.filter fun α : ZMod p ↦
              ∃ e₀ : Fin m,
                oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0) ⊆
              P.roots.toFinset := by
          intro α hα
          obtain ⟨-, e₀, hdec, _⟩ := Finset.mem_filter.mp hα
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
          unfold oneSparseDecode at hdec
          have hs0' : (oneSparseEncode p m α x).s0 = s0 := rfl
          have hs1' : (oneSparseEncode p m α x).s1 = s1 := rfl
          rw [hs0', hs1', ite_eq_left hpm] at hdec
          dsimp only at hdec
          rw [dite_eq_left hlt] at hdec
          split_ifs at hdec with hs2
          have heval_sum :
              Polynomial.eval α (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ j.val) =
                (oneSparseEncode p m α x).s2 := by
            change Polynomial.evalRingHom α
              (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ j.val) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Polynomial.eval_C, Polynomial.eval_X]
          simp only [P, Polynomial.eval_sub, heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          exact sub_eq_zero.mpr hs2
        calc (Finset.univ.filter fun α : ZMod p ↦
              ∃ e₀ : Fin m,
                oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0).card
            ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ m := hdeg
      · have hempty :
            (Finset.univ.filter fun α : ZMod p ↦
              ∃ e₀ : Fin m,
                oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro α _ ⟨e₀, hdec, he0⟩
          unfold oneSparseDecode at hdec
          have hs0' : (oneSparseEncode p m α x).s0 = s0 := rfl
          have hs1' : (oneSparseEncode p m α x).s1 = s1 := rfl
          rw [hs0', hs1', ite_eq_left hpm] at hdec
          dsimp only at hdec
          rw [dite_eq_left hlt] at hdec
          split_ifs at hdec
          have : e₀ = ⟨idx, hlt⟩ := (Option.some.inj hdec).symm
          exact hx0 (this ▸ he0)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le m
    · have hempty :
          (Finset.univ.filter fun α : ZMod p ↦
            ∃ e₀ : Fin m,
              oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro α _ ⟨e₀, hdec, _⟩
        unfold oneSparseDecode at hdec
        have hs0' : (oneSparseEncode p m α x).s0 = s0 := rfl
        have hs1' : (oneSparseEncode p m α x).s1 = s1 := rfl
        rw [hs0', hs1', ite_eq_left hpm] at hdec
        dsimp only at hdec
        rw [dite_eq_right hlt] at hdec
        simp at hdec
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le m
  · have hempty :
        (Finset.univ.filter fun α : ZMod p ↦
          ∃ e₀ : Fin m,
            oneSparseDecode p m α (oneSparseEncode p m α x) = some e₀ ∧ x e₀ = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro α _ ⟨e₀, hdec, _⟩
      unfold oneSparseDecode at hdec
      have hs0' : (oneSparseEncode p m α x).s0 = s0 := rfl
      rw [hs0', ite_eq_right hpm] at hdec
      simp at hdec
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le m

end Papers.arxiv_2510_16336
