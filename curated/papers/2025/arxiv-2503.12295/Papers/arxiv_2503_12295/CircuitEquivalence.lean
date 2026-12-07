module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_12295.Defs
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Beneš Routing, Cyclic `BaseConv`, and Block-32 Fan-Out Routing

This module formalizes constructive Beneš permutation routing in the Kaleidoscope butterfly
hierarchy, cyclic `BaseConv` networks, and logarithmic-depth block-32 routing primitives
(permutations, segmented prefix-copy scans, and arbitrary fan-out maps) for `arXiv:2503.12295v1`,
proved under standard Lean axioms. Full arithmetic-circuit simulation
(`circuit_to_cyclicBaseConv`) and strictly causal unrolling (`cyclicBaseConv_to_baseConv`,
`circuit_to_baseConv`) are developed in `Papers.«arxiv-2503.12295».PolynomialCircuits`.

## Main declarations

* `Papers.«arxiv-2503.12295».permMatrix`,
  `Papers.«arxiv-2503.12295».permMatrix_inKaleidoscopeBBStar`,
  `Papers.«arxiv-2503.12295».permMatrix_inKaleidoscope`,
  `Papers.«arxiv-2503.12295».one_inKaleidoscope`,
  `Papers.«arxiv-2503.12295».zero_inKaleidoscope`: permutation matrices and constructive Beneš
  factorization in `BB^*` and `(BB^*)^1_2`.
* `Papers.«arxiv-2503.12295».CyclicBaseConvLayer`,
  `Papers.«arxiv-2503.12295».CyclicBaseConvNetwork`,
  `Papers.«arxiv-2503.12295».evalCyclicLayerSeq`,
  `Papers.«arxiv-2503.12295».evalCyclicLayerList`: cyclic `BaseConv` layers, sequential layer
  evaluation, and multi-layer cyclic `BaseConv` networks.
* `Papers.«arxiv-2503.12295».rowDelta`, `Papers.«arxiv-2503.12295».state32`,
  `Papers.«arxiv-2503.12295».blockPut`, `Papers.«arxiv-2503.12295».blockRowMask`,
  `Papers.«arxiv-2503.12295».blockOnes`,
  `Papers.«arxiv-2503.12295».exists_layers_for_permMatrix`,
  `Papers.«arxiv-2503.12295».exists_layers_for_segmentedScan`,
  `Papers.«arxiv-2503.12295».exists_layers_for_funRouting`: block-32 workspace, row-delta shift
  identities, and `O(r)` cyclic `BaseConv` routing for permutations, segmented scans, and
  arbitrary fan-out maps `Fin (2 ^ r) → Fin (2 ^ r)`.

## Source correspondence

* `appendix/theorems/definitions.tex`: `def:bfactor`, `def:bmatrix`, `def: kaleidoscope`,
  `weight-matrix-assumption`, `def:bc`, and the Beneš / segmented-scan routing core of
  `thm:AC-BC-equiv-zoology`.

## Mathematical notes

* Strictly causal `BaseConv` (`acyclicConv`) cannot shift activations upward within fixed `O(w)`
  rows when `D' = D = 1`; cyclic `BaseConv` (`CyclicBaseConvNetwork`) realizes the `N' = O(w)`,
  `Δ' = O(log w)` routing layer construction, and causal unrolling in `PolynomialCircuits` yields
  a strictly causal `BaseConvNetwork` with `N' = O(Δ' * (w + N D))`.
-/

public section

namespace Papers.arxiv_2503_12295

open Polynomial
open scoped Matrix

/-! ### 1. Beneš Permutation Routing in the Kaleidoscope Hierarchy -/

/-- Row-routing permutation matrix with entry `1` at `(i, σ i)` and `0` elsewhere. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

theorem permMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ = Matrix.of fun i j ↦ if j = σ i then 1 else 0 := by rfl

@[simp, grind =] theorem permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix σ i j = if j = σ i then 1 else 0 := by rfl

@[simp, grind =] theorem permMatrix_one {n : ℕ} :
    permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; simp [Matrix.one_apply, eq_comm]

/-- Product of row-routing permutation matrices reverses composition order:
`P_σ P_τ = P_{τ * σ}`. -/
theorem permMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrix σ * permMatrix τ = permMatrix (τ * σ) := by
  ext i k
  rw [Matrix.mul_apply, permMatrix_apply, Finset.sum_eq_single (σ i)]
  · simp only [permMatrix_apply, ↓reduceIte, one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : k = τ (σ i) <;> simp [h1]
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Transpose of `permMatrix σ` is `permMatrix σ⁻¹`. -/
@[simp, grind =] theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᵀ = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix_apply, Equiv.Perm.inv_def]
  by_cases h1 : i = σ j
  · subst h1; simp
  · have h2 : j ≠ Equiv.symm σ i := fun h ↦ h1 (by rw [h]; simp)
    simp [h1, h2]

/-- Action of `permMatrix σ` on a column vector: `(permMatrix σ *ᵥ v) i = v (σ i)`. -/
@[simp, grind =] theorem permMatrix_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (i : Fin n) : (permMatrix σ *ᵥ v) i = v (σ i) := by
  simp [Matrix.mulVec, dotProduct]

/-- Right-multiplication of a matrix by `permMatrix σ`: `(u * permMatrix σ) i j = u i (σ⁻¹ j)`. -/
@[simp, grind =] theorem mul_permMatrix_apply {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (u * permMatrix σ) i j = u i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp
  · intro k _ hk
    have hne : j ≠ σ k := fun h ↦ hk (by rw [h]; simp)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def pairSwapFun {r : ℕ} (s : Fin (2 ^ r) → Bool)
    (i : Fin (2 ^ (r + 1))) : Fin (2 ^ (r + 1)) :=
  if hi : i.1 < 2 ^ r then
    if s ⟨i.1, hi⟩ = true then ⟨i.1 + 2 ^ r, by have := Nat.pow_succ 2 r; omega⟩ else i
  else
    if s ⟨i.1 - 2 ^ r, by have := i.isLt; have := Nat.pow_succ 2 r; omega⟩ = true then
      ⟨i.1 - 2 ^ r, by have := i.isLt; have := Nat.pow_succ 2 r; omega⟩
    else i

@[simp] private theorem pairSwapFun_invol {r : ℕ} (s : Fin (2 ^ r) → Bool)
    (i : Fin (2 ^ (r + 1))) : pairSwapFun s (pairSwapFun s i) = i := by
  have hpow := Nat.pow_succ 2 r
  by_cases hi : i.1 < 2 ^ r
  · by_cases hs : s ⟨i.1, hi⟩ = true
    · have h1 : pairSwapFun s i = ⟨i.1 + 2 ^ r, by omega⟩ := by simp [pairSwapFun, hi, hs]
      rw [h1]
      have hnot : ¬ i.1 + 2 ^ r < 2 ^ r := by omega
      simp only [pairSwapFun, hnot, ↓reduceDIte, Nat.add_sub_cancel, hs, ↓reduceIte]
    · have h1 : pairSwapFun s i = i := by simp [pairSwapFun, hi, hs]
      rw [h1, h1]
  · have hlt : i.1 - 2 ^ r < 2 ^ r := by have := i.isLt; omega
    by_cases hs : s ⟨i.1 - 2 ^ r, hlt⟩ = true
    · have h1 : pairSwapFun s i = ⟨i.1 - 2 ^ r, by omega⟩ := by simp [pairSwapFun, hi, hs]
      rw [h1]
      simp only [pairSwapFun, hlt, ↓reduceDIte, hs, ↓reduceIte]
      ext; dsimp; omega
    · have h1 : pairSwapFun s i = i := by simp [pairSwapFun, hi, hs]
      rw [h1, h1]

private def pairSwapPerm {r : ℕ} (s : Fin (2 ^ r) → Bool) : Equiv.Perm (Fin (2 ^ (r + 1))) where
  toFun := pairSwapFun s
  invFun := pairSwapFun s
  left_inv := pairSwapFun_invol s
  right_inv := pairSwapFun_invol s

@[simp] private theorem pairSwapPerm_apply {r : ℕ} (s : Fin (2 ^ r) → Bool)
    (i : Fin (2 ^ (r + 1))) : pairSwapPerm s i = pairSwapFun s i := rfl

@[simp] private theorem pairSwapPerm_inv {r : ℕ} (s : Fin (2 ^ r) → Bool) :
    (pairSwapPerm s)⁻¹ = pairSwapPerm s := rfl

private theorem pairSwapPerm_invol {r : ℕ} (s : Fin (2 ^ r) → Bool)
    (i : Fin (2 ^ (r + 1))) : pairSwapPerm s (pairSwapPerm s i) = i :=
  pairSwapFun_invol s i

private theorem permMatrix_pairSwapPerm_isButterflyFactorMat {r : ℕ}
    (s : Fin (2 ^ r) → Bool) : IsButterflyFactorMat (r + 1) r (permMatrix (pairSwapPerm s)) := by
  rw [isButterflyFactorMat_succ_self]
  refine ⟨fun k ↦ if s k = true then 0 else 1, fun k ↦ if s k = true then 1 else 0,
    fun k ↦ if s k = true then 1 else 0, fun k ↦ if s k = true then 0 else 1, ?_⟩
  have hpow := Nat.pow_succ 2 r
  ext i j
  have hi_bd := i.isLt; have hj_bd := j.isLt
  rw [permMatrix_apply, dyadicButterflyFactor_apply, pairSwapPerm_apply]
  by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r
  · by_cases hs : s ⟨i.1, hi⟩ = true
    · simp only [pairSwapFun, hi, hj, hs, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]
      simp [show j.1 ≠ i.1 + 2 ^ r by omega]
    · by_cases heq : i.1 = j.1
      · obtain rfl : j = i := Fin.ext heq.symm; simp [pairSwapFun, hi, hs]
      · simp [pairSwapFun, hi, hj, hs, Fin.ext_iff, heq, Ne.symm heq]
  · by_cases hs : s ⟨i.1, hi⟩ = true
    · by_cases heq : i.1 + 2 ^ r = j.1
      · have hj' : j = ⟨i.1 + 2 ^ r, by omega⟩ := Fin.ext heq.symm
        rw [hj']; simp [pairSwapFun, hi, hs, show ¬ i.1 + 2 ^ r < 2 ^ r by omega]
      · simp [pairSwapFun, hi, hj, hs, Fin.ext_iff, heq, Ne.symm heq]
    · simp [pairSwapFun, hi, hj, hs, Fin.ext_iff, show j.1 ≠ i.1 by omega]
  · have hlt : i.1 - 2 ^ r < 2 ^ r := by omega
    by_cases hs : s ⟨i.1 - 2 ^ r, hlt⟩ = true
    · simp only [pairSwapFun, hi, hj, hs, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]
      by_cases heq : i.1 = j.1 + 2 ^ r
      · simp [heq, show (⟨j.1, hj⟩ : Fin (2 ^ r)) = ⟨i.1 - 2 ^ r, hlt⟩ from
          Fin.ext (by dsimp; omega), hs]
      · simp [heq, show j.1 ≠ i.1 - 2 ^ r by omega]
    · simp only [pairSwapFun, hi, hj, hs, ↓reduceDIte, Fin.ext_iff]
      by_cases heq : i.1 = j.1 + 2 ^ r
      · simp [heq, show (⟨j.1, hj⟩ : Fin (2 ^ r)) = ⟨i.1 - 2 ^ r, hlt⟩ from
          Fin.ext (by dsimp; omega), hs]
      · simp [heq, show j.1 ≠ i.1 by omega]
  · have hlt : i.1 - 2 ^ r < 2 ^ r := by omega
    by_cases hs : s ⟨i.1 - 2 ^ r, hlt⟩ = true
    · simp only [pairSwapFun, hi, hj, hs, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]
      simp [show j.1 ≠ i.1 - 2 ^ r by omega]
    · by_cases heq : i.1 = j.1
      · obtain rfl : j = i := Fin.ext heq.symm; simp [pairSwapFun, hi, hs]
      · simp [pairSwapFun, hi, hj, hs, Fin.ext_iff, heq, Ne.symm heq]

private theorem dyadicBlockDiag_transpose {r : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    (dyadicBlockDiag A₁ A₂)ᵀ = dyadicBlockDiag A₁ᵀ A₂ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, dyadicBlockDiag_apply]
  by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r <;> simp [hi, hj]

private theorem benes_alternating_pow_ne {n : ℕ} {τIn τOut : Equiv.Perm (Fin n)}
    (hIn_inv : ∀ x, τIn (τIn x) = x) (hIn_ne : ∀ x, τIn x ≠ x)
    (hOut_inv : ∀ x, τOut (τOut x) = x) (hOut_ne : ∀ x, τOut x ≠ x) :
    ∀ (k : ℕ) (x : Fin n), ((τOut * τIn) ^ k) x ≠ τIn x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro x
      match k with
      | 0 => simpa using (hIn_ne x).symm
      | 1 => simpa [Equiv.Perm.mul_apply] using hOut_ne (τIn x)
      | k + 2 =>
          intro hbad
          let ρ := τOut * τIn
          let y := ρ x
          have hinv : τIn * τOut * ρ = 1 := by
            ext z; simp [ρ, Equiv.Perm.mul_apply, hIn_inv, hOut_inv]
          have hy1 : τIn y = (τIn * τOut) (τIn x) := by
            simp [y, ρ, Equiv.Perm.mul_apply]
          have hy2 : (τIn * τOut) ((ρ ^ (k + 2)) x) = (ρ ^ (k + 1)) x := by
            have hstep : (ρ ^ (k + 2)) x = ρ ((ρ ^ (k + 1)) x) := by
              change ((τOut * τIn) ^ (k + 2)) x = (τOut * τIn) (((τOut * τIn) ^ (k + 1)) x)
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [hstep]
            change ((τIn * τOut * ρ)) ((ρ ^ (k + 1)) x) = (ρ ^ (k + 1)) x
            rw [hinv]; rfl
          have hy3 : (ρ ^ (k + 1)) x = (ρ ^ k) y := by
            change ((τOut * τIn) ^ (k + 1)) x = ((τOut * τIn) ^ k) y
            rw [pow_succ, Equiv.Perm.mul_apply]
          have hcontra : (ρ ^ k) y = τIn y := by
            rw [hy1, ← hbad, hy2, hy3]
          exact ih k (by omega) y hcontra

private theorem benes_alternating_zpow_ne {n : ℕ} {τIn τOut : Equiv.Perm (Fin n)}
    (hIn_inv : ∀ x, τIn (τIn x) = x) (hIn_ne : ∀ x, τIn x ≠ x)
    (hOut_inv : ∀ x, τOut (τOut x) = x) (hOut_ne : ∀ x, τOut x ≠ x)
    (m : ℤ) (x : Fin n) : ((τOut * τIn) ^ m) x ≠ τIn x := by
  cases m with
  | ofNat k =>
      simpa using benes_alternating_pow_ne hIn_inv hIn_ne hOut_inv hOut_ne k x
  | negSucc k =>
      intro hbad
      simp only [zpow_negSucc] at hbad
      have h1 : x = ((τOut * τIn) ^ (k + 1)) (τIn x) := by
        simpa using congrArg ((τOut * τIn) ^ (k + 1)) hbad
      have h2 : ((τOut * τIn) ^ (k + 1)) (τIn x) = τIn (τIn x) := by
        rw [← h1, hIn_inv]
      exact benes_alternating_pow_ne hIn_inv hIn_ne hOut_inv hOut_ne (k + 1) (τIn x) h2

private theorem benes_exists_switches {r : ℕ} (π : Equiv.Perm (Fin (2 ^ (r + 1)))) :
    ∃ s₁ s₂ : Fin (2 ^ r) → Bool,
      ∀ y : Fin (2 ^ (r + 1)),
        ((pairSwapPerm s₂ * π * pairSwapPerm s₁) y).1 < 2 ^ r ↔ y.1 < 2 ^ r := by
  classical
  have hpow := Nat.pow_succ 2 r
  let τIn : Equiv.Perm (Fin (2 ^ (r + 1))) := pairSwapPerm fun _ ↦ true
  let τOut : Equiv.Perm (Fin (2 ^ (r + 1))) := π⁻¹ * τIn * π
  have hIn_inv : ∀ x, τIn (τIn x) = x := pairSwapPerm_invol _
  have hIn_ne : ∀ x, τIn x ≠ x := by
    intro x hx
    have := congrArg Fin.val hx
    by_cases hlt : x.1 < 2 ^ r <;> simp [τIn, pairSwapFun, hlt] at this; omega
  have hOut_inv : ∀ x, τOut (τOut x) = x := by
    intro x; simp [τOut, Equiv.Perm.mul_apply, hIn_inv]
  have hOut_ne : ∀ x, τOut x ≠ x := by
    intro x hx
    have : τIn (π x) = π x := by
      simpa [τOut, Equiv.Perm.mul_apply] using congrArg π hx
    exact hIn_ne (π x) this
  let ρ := τOut * τIn
  let orb (x : Fin (2 ^ (r + 1))) : Finset (Fin (2 ^ (r + 1))) :=
    Finset.univ.filter fun z ↦ ∃ m : ℤ, (ρ ^ m) x = z
  have horb_ne : ∀ x, (orb x).Nonempty := fun x ↦
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩⟩
  have horb_disj : ∀ x, (orb x).min' (horb_ne x) ≠ (orb (τIn x)).min' (horb_ne (τIn x)) := by
    intro x heq
    have hm1 := (Finset.mem_filter.mp ((orb x).min'_mem (horb_ne x))).2
    have hm2 : (orb x).min' (horb_ne x) ∈ orb (τIn x) := heq ▸ (orb (τIn x)).min'_mem _
    obtain ⟨a, ha⟩ := hm1
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hm2).2
    have hab : (ρ ^ (-b + a)) x = τIn x := by
      rw [zpow_add, Equiv.Perm.mul_apply, ha, ← hb, zpow_neg]
      exact Equiv.symm_apply_apply (ρ ^ b) (τIn x)
    exact benes_alternating_zpow_ne hIn_inv hIn_ne hOut_inv hOut_ne (-b + a) x hab
  have horb_out : ∀ x, orb (τOut x) = orb (τIn x) := fun x ↦ by
    ext z; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show τOut x = ρ (τIn x) by simp [ρ, Equiv.Perm.mul_apply, hIn_inv]]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m - 1, ?_⟩⟩
    · change ((τOut * τIn) ^ (m + 1)) (τIn x) = z
      rwa [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    · have h1 : (ρ ^ (m - 1)) (ρ (τIn x)) = (ρ ^ m) (τIn x) := by
        change ((τOut * τIn) ^ (m - 1) * (τOut * τIn)) (τIn x) = ((τOut * τIn) ^ m) (τIn x)
        rw [← zpow_add_one, sub_add_cancel]
      rwa [h1]
  have horb_in_out : ∀ x, orb (τIn (τOut x)) = orb x := fun x ↦ by
    ext z; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show τIn (τOut x) = ρ⁻¹ x by
      apply ρ.injective; simp [ρ, Equiv.Perm.mul_apply, hIn_inv, hOut_inv]]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, ?_⟩⟩
    · have h1 : (ρ ^ (m - 1)) x = (ρ ^ m) (ρ⁻¹ x) := by
        change ((τOut * τIn) ^ (m - 1)) x = ((τOut * τIn) ^ m) ((τOut * τIn)⁻¹ x)
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rwa [h1]
    · have h1 : (ρ ^ (m + 1)) (ρ⁻¹ x) = (ρ ^ m) x := by
        change ((τOut * τIn) ^ (m + 1)) ((τOut * τIn)⁻¹ x) = ((τOut * τIn) ^ m) x
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]; congr 1; exact Equiv.apply_symm_apply ρ x
      rwa [h1]
  let routeTop (x : Fin (2 ^ (r + 1))) : Bool :=
    decide ((orb x).min' (horb_ne x) < (orb (τIn x)).min' (horb_ne (τIn x)))
  have hroute_in : ∀ x, routeTop (τIn x) = !routeTop x := fun x ↦ by
    have hne := horb_disj x; simp only [routeTop, hIn_inv x]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  have hroute_out : ∀ x, routeTop (τOut x) = !routeTop x := fun x ↦ by
    have hne := horb_disj x; simp only [routeTop]
    rw [show (orb (τOut x)).min' (horb_ne (τOut x)) = (orb (τIn x)).min' (horb_ne (τIn x)) by
        congr 1; exact horb_out x,
      show (orb (τIn (τOut x))).min' (horb_ne (τIn (τOut x))) = (orb x).min' (horb_ne x) by
        congr 1; exact horb_in_out x]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  let s₁ : Fin (2 ^ r) → Bool := fun k ↦ !routeTop ⟨k.1, by have := k.isLt; omega⟩
  let s₂ : Fin (2 ^ r) → Bool := fun k ↦ !routeTop (π⁻¹ ⟨k.1, by have := k.isLt; omega⟩)
  have hs₁ : ∀ x : Fin (2 ^ (r + 1)),
      (pairSwapPerm s₁ x).1 < 2 ^ r ↔ routeTop x = true := fun x ↦ by
    rw [pairSwapPerm_apply]
    by_cases hx : x.1 < 2 ^ r
    · simp only [pairSwapFun, hx, ↓reduceDIte, s₁, show (⟨x.1, by omega⟩ : Fin (2 ^ (r + 1))) = x
        from Fin.ext rfl]
      cases routeTop x <;> simp [hx]
    · have hlt : x.1 - 2 ^ r < 2 ^ r := by have := x.isLt; omega
      let x₀ : Fin (2 ^ (r + 1)) := ⟨x.1 - 2 ^ r, by omega⟩
      have hτ : τIn x₀ = x := by ext; simp [τIn, pairSwapFun, x₀, hlt]; omega
      simp only [pairSwapFun, hx, ↓reduceDIte, s₁, show routeTop x = !routeTop x₀ by
        rw [← hτ, hroute_in]]
      change (if (!routeTop x₀) = true then x₀ else x).1 < 2 ^ r ↔ (!routeTop x₀) = true
      cases routeTop x₀ <;> simp [x₀, hlt, hx]
  have hs₂ : ∀ j : Fin (2 ^ (r + 1)),
      (pairSwapPerm s₂ j).1 < 2 ^ r ↔ routeTop (π⁻¹ j) = true := fun j ↦ by
    rw [pairSwapPerm_apply]
    by_cases hj : j.1 < 2 ^ r
    · simp only [pairSwapFun, hj, ↓reduceDIte, s₂, show (⟨j.1, by omega⟩ : Fin (2 ^ (r + 1))) = j
        from Fin.ext rfl]
      cases routeTop (π⁻¹ j) <;> simp [hj]
    · have hlt : j.1 - 2 ^ r < 2 ^ r := by have := j.isLt; omega
      let j₀ : Fin (2 ^ (r + 1)) := ⟨j.1 - 2 ^ r, by omega⟩
      have hτ : τIn j₀ = j := by ext; simp [τIn, pairSwapFun, j₀, hlt]; omega
      have hout : τOut (π⁻¹ j₀) = π⁻¹ j := by simp [τOut, Equiv.Perm.mul_apply, hτ]
      simp only [pairSwapFun, hj, ↓reduceDIte, s₂, show routeTop (π⁻¹ j) = !routeTop (π⁻¹ j₀) by
        rw [← hout, hroute_out]]
      change (if (!routeTop (π⁻¹ j₀)) = true then j₀ else j).1 < 2 ^ r ↔
        (!routeTop (π⁻¹ j₀)) = true
      cases routeTop (π⁻¹ j₀) <;> simp [j₀, hlt, hj]
  refine ⟨s₁, s₂, fun y ↦ ?_⟩
  let x := pairSwapPerm s₁ y
  have hy : y = pairSwapPerm s₁ x := (pairSwapPerm_invol s₁ y).symm
  simp only [Equiv.Perm.mul_apply]
  rw [hs₂ (π x), show π⁻¹ (π x) = x from π.symm_apply_apply x, ← hs₁ x, ← hy]

/-- Constructive Beneš routing: every `2^r × 2^r` permutation matrix lies in `BB^*`. -/
theorem permMatrix_inKaleidoscopeBBStar {r : ℕ} (π : Equiv.Perm (Fin (2 ^ r))) :
    InKaleidoscopeBBStar (permMatrix π) := by
  induction r with
  | zero =>
      rw [inKaleidoscopeBBStar_iff]
      exact ⟨permMatrix π, 1, isButterflyMat_zero _, isButterflyMat_zero _, by simp⟩
  | succ r ih =>
      obtain ⟨s₁, s₂, hβ⟩ := benes_exists_switches π
      let σ₁ := pairSwapPerm s₁
      let σ₂ := pairSwapPerm s₂
      let β := σ₂ * π * σ₁
      have hpow := Nat.pow_succ 2 r
      have hβ_inv : ∀ y : Fin (2 ^ (r + 1)), (β.symm y).1 < 2 ^ r ↔ y.1 < 2 ^ r := fun y ↦ by
        have h1 := (hβ (β.symm y)).symm
        rwa [show (pairSwapPerm s₂ * π * pairSwapPerm s₁) (β.symm y) = y from
          β.apply_symm_apply y] at h1
      let πTop : Equiv.Perm (Fin (2 ^ r)) :=
        { toFun := fun k ↦ ⟨(β ⟨k.1, by have := k.isLt; omega⟩).1,
            (hβ ⟨k.1, by have := k.isLt; omega⟩).mpr k.isLt⟩
          invFun := fun k ↦ ⟨(β.symm ⟨k.1, by have := k.isLt; omega⟩).1,
            (hβ_inv ⟨k.1, by have := k.isLt; omega⟩).mpr k.isLt⟩
          left_inv := fun k ↦ by ext; simp
          right_inv := fun k ↦ by ext; simp }
      let πBot : Equiv.Perm (Fin (2 ^ r)) :=
        { toFun := fun k ↦ ⟨(β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 - 2 ^ r, by
            have h1 := (β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).isLt
            have h2 : ¬ (β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 < 2 ^ r := by
              rw [hβ]; dsimp; omega
            omega⟩
          invFun := fun k ↦ ⟨(β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 - 2 ^ r, by
            have h1 := (β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).isLt
            have h2 : ¬ (β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 < 2 ^ r := by
              rw [hβ_inv]; dsimp; omega
            omega⟩
          left_inv := fun k ↦ by
            have hnot : ¬ (β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 < 2 ^ r := by
              rw [hβ]; dsimp; omega
            ext; dsimp
            have heq : (⟨(β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 - 2 ^ r + 2 ^ r,
                by have := k.isLt; omega⟩ : Fin (2 ^ (r + 1))) =
                β ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ := by ext; dsimp; omega
            rw [heq, β.symm_apply_apply]; dsimp; omega
          right_inv := fun k ↦ by
            have hnot : ¬ (β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 < 2 ^ r := by
              rw [hβ_inv]; dsimp; omega
            ext; dsimp
            have heq : (⟨(β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩).1 - 2 ^ r + 2 ^ r,
                by have := k.isLt; omega⟩ : Fin (2 ^ (r + 1))) =
                β.symm ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ := by ext; dsimp; omega
            rw [heq, β.apply_symm_apply]; dsimp; omega }
      have hdiag : dyadicBlockDiag (permMatrix πTop) (permMatrix πBot) = permMatrix β := by
        ext i j; rw [dyadicBlockDiag_apply, permMatrix_apply]
        by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r
        · simp [hi, hj, permMatrix_apply, πTop, Fin.ext_iff]
        · have hbi : (β i).1 < 2 ^ r := (hβ i).mpr hi
          simp [hi, hj, show j ≠ β i from fun h ↦ hj (h ▸ hbi)]
        · have hbi : ¬ (β i).1 < 2 ^ r := fun h ↦ hi ((hβ i).mp h)
          simp [hi, hj, show j ≠ β i from fun h ↦ hbi (h ▸ hj)]
        · have hbi : ¬ (β i).1 < 2 ^ r := fun h ↦ hi ((hβ i).mp h)
          simp only [hi, hj, ↓reduceDIte, ↓reduceIte, permMatrix_apply, πBot, Equiv.coe_fn_mk,
            Fin.ext_iff]
          rw [show (⟨i.1 - 2 ^ r + 2 ^ r, by have := i.isLt; omega⟩ : Fin (2 ^ (r + 1))) = i from
            by ext; dsimp; omega]
          exact if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl
      obtain ⟨A₁, C₁, hA₁, hC₁, hTop⟩ := (inKaleidoscopeBBStar_iff.mp (ih πTop))
      obtain ⟨A₂, C₂, hA₂, hC₂, hBot⟩ := (inKaleidoscopeBBStar_iff.mp (ih πBot))
      rw [inKaleidoscopeBBStar_iff]
      refine ⟨permMatrix σ₁ * dyadicBlockDiag A₁ A₂, permMatrix σ₂ * dyadicBlockDiag C₁ C₂,
        (isButterflyMat_succ r _).mpr ⟨permMatrix σ₁, A₁, A₂,
          permMatrix_pairSwapPerm_isButterflyFactorMat s₁, hA₁, hA₂, rfl⟩,
        (isButterflyMat_succ r _).mpr ⟨permMatrix σ₂, C₁, C₂,
          permMatrix_pairSwapPerm_isButterflyFactorMat s₂, hC₁, hC₂, rfl⟩, ?_⟩
      calc permMatrix π
          = permMatrix (σ₂⁻¹ * β * σ₁) := by
              congr 1; apply Equiv.ext; intro x; simp [β, σ₁, σ₂, Equiv.Perm.mul_apply]
        _ = permMatrix σ₁ * permMatrix β * (permMatrix σ₂)ᵀ := by
              rw [permMatrix_transpose, permMatrix_mul, permMatrix_mul, mul_assoc]
        _ = permMatrix σ₁ * (dyadicBlockDiag A₁ A₂ * (dyadicBlockDiag C₁ C₂)ᵀ) *
              (permMatrix σ₂)ᵀ := by
              rw [← hdiag, hTop, hBot, ← dyadicBlockDiag_mul, dyadicBlockDiag_transpose]
        _ = (permMatrix σ₁ * dyadicBlockDiag A₁ A₂) *
              (permMatrix σ₂ * dyadicBlockDiag C₁ C₂)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private theorem exists_pow2_cover {n : ℕ} (hn : 1 < n) :
    ∃ r : ℕ, n ≤ 2 ^ r ∧ 2 ^ r ≤ max 1 (2 * n) := by
  refine ⟨Nat.log 2 (n - 1) + 1,
    by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1); omega, ?_⟩
  have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
  have h2 : 2 ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by ring
  omega

/-- Every `n × n` permutation matrix belongs to the Kaleidoscope class `(BB^*)^1_2`. -/
theorem permMatrix_inKaleidoscope {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    InKaleidoscope 1 2 (permMatrix σ) := by
  rw [inKaleidoscope_def]
  by_cases hn1 : n ≤ 1
  · refine ⟨0, by simpa using hn1, by simp, permMatrix 1, ?_, fun i j ↦ ?_⟩
    · rw [inKaleidoscopePow_succ]
      exact ⟨1, permMatrix 1, (inKaleidoscopePow_zero 1).mpr rfl,
        permMatrix_inKaleidoscopeBBStar 1, by simp⟩
    · have hij : j = i := by ext; have := i.isLt; have := j.isLt; omega
      have hσ : σ i = i := by ext; have := i.isLt; have := (σ i).isLt; omega
      simp [hij, hσ]
  · obtain ⟨r, hn_le, hpow_le⟩ := exists_pow2_cover (Nat.lt_of_not_ge hn1)
    let σPad : Equiv.Perm (Fin (2 ^ r)) :=
      { toFun := fun i ↦ if hi : i.1 < n then ⟨(σ ⟨i.1, hi⟩).1,
          Nat.lt_of_lt_of_le (σ ⟨i.1, hi⟩).isLt hn_le⟩ else i
        invFun := fun i ↦ if hi : i.1 < n then ⟨(σ.symm ⟨i.1, hi⟩).1,
          Nat.lt_of_lt_of_le (σ.symm ⟨i.1, hi⟩).isLt hn_le⟩ else i
        left_inv := fun i ↦ by
          by_cases hi : i.1 < n
          · simp [hi, (σ ⟨i.1, hi⟩).isLt]
          · simp [hi]
        right_inv := fun i ↦ by
          by_cases hi : i.1 < n
          · simp [hi, (σ.symm ⟨i.1, hi⟩).isLt]
          · simp [hi] }
    refine ⟨r, hn_le, hpow_le, permMatrix σPad, ?_, fun i j ↦ ?_⟩
    · rw [inKaleidoscopePow_succ]
      exact ⟨1, permMatrix σPad, (inKaleidoscopePow_zero 1).mpr rfl,
        permMatrix_inKaleidoscopeBBStar σPad, by simp⟩
    · simp [permMatrix_apply, σPad, i.isLt, Fin.ext_iff]

/-- The `n × n` identity matrix belongs to `(BB^*)^1_2`. -/
theorem one_inKaleidoscope (n : ℕ) : InKaleidoscope 1 2 (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← permMatrix_one]; exact permMatrix_inKaleidoscope 1

/-- The `n × n` zero matrix belongs to `(BB^*)^1_2`. -/
theorem zero_inKaleidoscope (n : ℕ) : InKaleidoscope 1 2 (0 : Matrix (Fin n) (Fin n) ℝ) := by
  have hzero_bf : ∀ r : ℕ, IsButterflyMat r (0 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) := by
    intro r; induction r with
    | zero => exact isButterflyMat_zero 0
    | succ r ih =>
        rw [isButterflyMat_succ]
        refine ⟨dyadicButterflyFactor 0 0 0 0, 0, 0,
          (isButterflyFactorMat_succ_self r _).mpr ⟨0, 0, 0, 0, rfl⟩, ih, ih, ?_⟩
        rw [show dyadicButterflyFactor (r := r) 0 0 0 0 = 0 from by
          ext i j; simp [dyadicButterflyFactor_apply], Matrix.zero_mul]
  have hzero_r : ∀ r : ℕ, n ≤ 2 ^ r → 2 ^ r ≤ max 1 (2 * n) →
      InKaleidoscope 1 2 (0 : Matrix (Fin n) (Fin n) ℝ) := fun r hn_le hpow_le ↦ by
    rw [inKaleidoscope_def]
    exact ⟨r, hn_le, hpow_le, 0, (inKaleidoscopePow_succ 0 _).mpr ⟨1, 0,
      (inKaleidoscopePow_zero 1).mpr rfl,
      inKaleidoscopeBBStar_iff.mpr ⟨0, 0, hzero_bf r, hzero_bf r, by simp⟩, by simp⟩,
      fun _ _ ↦ rfl⟩
  by_cases hn1 : n ≤ 1
  · exact hzero_r 0 (by simpa using hn1) (by simp)
  · obtain ⟨r, hn_le, hpow_le⟩ := exists_pow2_cover (Nat.lt_of_not_ge hn1)
    exact hzero_r r hn_le hpow_le

/-! ### 2. Cyclic `BaseConv` Layers and Networks -/

/-- Canonical single-layer cyclic `BaseConv` operator `(u W + B₁) ⊙ (H ⊛ u + B₂)` on
`N × D` matrices. -/
@[ext]
structure CyclicBaseConvLayer (N D : ℕ) where
  /-- Linear projection matrix `W ∈ ℝ^{D × D}` on the gating branch. -/
  W : Matrix (Fin D) (Fin D) ℝ
  /-- Additive bias `B₁ ∈ ℝ^{N × D}` on the gating branch. -/
  B₁ : Matrix (Fin N) (Fin D) ℝ
  /-- Columnwise cyclic convolution filter matrix `H ∈ ℝ^{N × D}`. -/
  H : Matrix (Fin N) (Fin D) ℝ
  /-- Additive bias `B₂ ∈ ℝ^{N × D}` on the convolution branch. -/
  B₂ : Matrix (Fin N) (Fin D) ℝ

/-- Evaluates a `CyclicBaseConvLayer` on an input sequence `u ∈ ℝ^{N × D}`. -/
def CyclicBaseConvLayer.eval {N D : ℕ} (L : CyclicBaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.hadamard (u * L.W + L.B₁) (cyclicConv L.H u + L.B₂)

theorem CyclicBaseConvLayer.eval_def {N D : ℕ} (L : CyclicBaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    L.eval u = Matrix.hadamard (u * L.W + L.B₁) (cyclicConv L.H u + L.B₂) := by rfl

@[simp, grind =] theorem CyclicBaseConvLayer.eval_apply {N D : ℕ} (L : CyclicBaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin D) :
    L.eval u i j = ((u * L.W) i j + L.B₁ i j) * (cyclicConv L.H u i j + L.B₂ i j) := by rfl

/-- Sequentially evaluates `ℓ` `CyclicBaseConvLayer`s from index `0` to `ℓ - 1`. -/
def evalCyclicLayerSeq {N D ℓ : ℕ} (ls : Fin ℓ → CyclicBaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Fin.foldl ℓ (fun acc i ↦ (ls i).eval acc) u

@[simp, grind =] theorem evalCyclicLayerSeq_zero {N D : ℕ}
    (ls : Fin 0 → CyclicBaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq ls u = u := by rfl

@[simp, grind =] theorem evalCyclicLayerSeq_succ {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → CyclicBaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq ls u = evalCyclicLayerSeq (fun i ↦ ls i.succ) ((ls 0).eval u) :=
  Fin.foldl_succ _ _

/-- Peels off the final layer of `evalCyclicLayerSeq` on `ℓ + 1` layers. -/
theorem evalCyclicLayerSeq_succ_last {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → CyclicBaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq ls u =
      (ls (Fin.last ℓ)).eval (evalCyclicLayerSeq (fun i ↦ ls i.castSucc) u) :=
  Fin.foldl_succ_last _ _

/-- Sequential evaluation of concatenated cyclic layer stacks composes their evaluations. -/
theorem evalCyclicLayerSeq_append {N D ℓ₁ ℓ₂ : ℕ}
    (ls₁ : Fin ℓ₁ → CyclicBaseConvLayer N D) (ls₂ : Fin ℓ₂ → CyclicBaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq (Fin.append ls₁ ls₂) u =
      evalCyclicLayerSeq ls₂ (evalCyclicLayerSeq ls₁ u) := by
  induction ℓ₂ with
  | zero =>
      rw [evalCyclicLayerSeq_zero]
      congr 1; funext i; simpa using Fin.append_left ls₁ ls₂ i
  | succ ℓ₂ ih =>
      rw [evalCyclicLayerSeq_succ_last, evalCyclicLayerSeq_succ_last, ← ih]
      dsimp only [Nat.add_eq]
      have hlast : Fin.append ls₁ ls₂ (Fin.last (ℓ₁ + ℓ₂)) = ls₂ (Fin.last ℓ₂) := by
        have : Fin.last (ℓ₁ + ℓ₂) = Fin.natAdd ℓ₁ (Fin.last ℓ₂) := by ext; simp
        rw [this, Fin.append_right]
      have hinit : (fun i : Fin (ℓ₁ + ℓ₂) ↦ Fin.append ls₁ ls₂ i.castSucc) =
          Fin.append ls₁ (fun i ↦ ls₂ i.castSucc) := by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · have : (Fin.castAdd ℓ₂ j).castSucc = Fin.castAdd (ℓ₂ + 1) j := by ext; rfl
          rw [this, Fin.append_left, Fin.append_left]
        · have : (Fin.natAdd ℓ₁ j).castSucc = Fin.natAdd ℓ₁ j.castSucc := by ext; rfl
          rw [this, Fin.append_right, Fin.append_right]
      rw [hlast, hinit]

/-- Evaluates a list of `CyclicBaseConvLayer`s from head to tail. -/
def evalCyclicLayerList {N D : ℕ} (ls : List (CyclicBaseConvLayer N D))
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  ls.foldl (fun acc L ↦ L.eval acc) u

@[simp] theorem evalCyclicLayerList_nil {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerList ([] : List (CyclicBaseConvLayer N D)) u = u := by rfl

@[simp] theorem evalCyclicLayerList_cons {N D : ℕ} (L : CyclicBaseConvLayer N D)
    (ls : List (CyclicBaseConvLayer N D)) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerList (L :: ls) u = evalCyclicLayerList ls (L.eval u) := by rfl

theorem evalCyclicLayerList_append {N D : ℕ} (ls₁ ls₂ : List (CyclicBaseConvLayer N D))
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerList (ls₁ ++ ls₂) u =
      evalCyclicLayerList ls₂ (evalCyclicLayerList ls₁ u) :=
  List.foldl_append

theorem evalCyclicLayerSeq_of_list {N D : ℕ} (ls : List (CyclicBaseConvLayer N D))
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq (fun i : Fin ls.length ↦ ls[i]) u = evalCyclicLayerList ls u := by
  induction ls generalizing u with
  | nil => rfl
  | cons L ls ih =>
      rw [evalCyclicLayerSeq]
      change Fin.foldl (ls.length + 1) (fun acc i ↦ (L :: ls)[i].eval acc) u =
        evalCyclicLayerList (L :: ls) u
      rw [Fin.foldl_succ, evalCyclicLayerList_cons]
      simpa [evalCyclicLayerSeq] using ih (L.eval u)

/-- Multi-layer `(N, ℓ, D, N', D')` cyclic `BaseConv` network operating on `N' × D'`. -/
structure CyclicBaseConvNetwork (N ℓ D N' D' : ℕ) where
  /-- Sequence length embedding bound `N ≤ N'`. -/
  hN : N ≤ N'
  /-- Hidden dimension embedding bound `D ≤ D'`. -/
  hD : D ≤ D'
  /-- Output row slice offset. -/
  rowOff : ℕ
  /-- Output column slice offset. -/
  colOff : ℕ
  /-- Row slice fits inside `N'`. -/
  hRow : rowOff + N ≤ N'
  /-- Column slice fits inside `D'`. -/
  hCol : colOff + D ≤ D'
  /-- Sequence of `ℓ` inner `CyclicBaseConvLayer N' D'` layers. -/
  layers : Fin ℓ → CyclicBaseConvLayer N' D'

/-- Evaluates a cyclic `BaseConv` network via zero-padding, `ℓ` layers, and slicing. -/
def CyclicBaseConvNetwork.eval {N ℓ D N' D' : ℕ} (M : CyclicBaseConvNetwork N ℓ D N' D')
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  sliceMat M.rowOff M.colOff N D M.hRow M.hCol (evalCyclicLayerSeq M.layers (zeroPadMat u))

theorem CyclicBaseConvNetwork.eval_def {N ℓ D N' D' : ℕ} (M : CyclicBaseConvNetwork N ℓ D N' D')
    (u : Matrix (Fin N) (Fin D) ℝ) : M.eval u =
      sliceMat M.rowOff M.colOff N D M.hRow M.hCol (evalCyclicLayerSeq M.layers (zeroPadMat u)) :=
  by rfl

@[simp, grind =] theorem CyclicBaseConvNetwork.eval_apply {N ℓ D N' D' : ℕ}
    (M : CyclicBaseConvNetwork N ℓ D N' D') (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N)
    (j : Fin D) : M.eval u i j =
      sliceMat M.rowOff M.colOff N D M.hRow M.hCol
        (evalCyclicLayerSeq M.layers (zeroPadMat u)) i j := by rfl

/-! ### 3. Block-32 Routing Gadgets and Arbitrary Fan-Out Decomposition -/

/-- Row-delta kernel with entry `1` in row `k` across all columns and `0` elsewhere. -/
def rowDelta {M D : ℕ} (k : ℕ) : Matrix (Fin M) (Fin D) ℝ :=
  Matrix.of fun r _ ↦ if r.1 = k then 1 else 0

theorem rowDelta_def {M D : ℕ} (k : ℕ) :
    (rowDelta k : Matrix (Fin M) (Fin D) ℝ) = Matrix.of fun r _ ↦ if r.1 = k then 1 else 0 :=
  by rfl

@[simp, grind =] theorem rowDelta_apply {M D : ℕ} (k : ℕ) (r : Fin M) (j : Fin D) :
    rowDelta k r j = if r.1 = k then 1 else 0 := by rfl

/-- Cyclic convolution with `rowDelta k` shifts every row down by `k` modulo `M`. -/
theorem cyclicConv_rowDelta {M D : ℕ} {k : ℕ} (hk : k < M)
    (Y : Matrix (Fin M) (Fin D) ℝ) (r : Fin M) (j : Fin D) :
    cyclicConv (rowDelta k) Y r j =
      Y ⟨(r.1 + M - k) % M, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)⟩ j := by
  rw [cyclicConv_apply, cyclicVecConv_apply,
    Finset.sum_eq_single ⟨k, hk⟩ (fun m _ hm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [rowDelta_apply]
  · have hmne : m.1 ≠ k := fun heq ↦ hm (Fin.ext heq)
    simp [rowDelta_apply, hmne]

/-- Non-wrapping specialization of `cyclicConv_rowDelta` for rows `k ≤ r.1`. -/
theorem cyclicConv_rowDelta_of_le {M D : ℕ} (k : ℕ) (hk : k < M)
    (Y : Matrix (Fin M) (Fin D) ℝ) {r : Fin M} (hr : k ≤ r.1) (j : Fin D) :
    cyclicConv (rowDelta k) Y r j = Y ⟨r.1 - k, by omega⟩ j := by
  rw [cyclicConv_rowDelta hk]
  congr 1; ext; dsimp
  have hrlt := r.isLt
  rw [show r.1 + M - k = (r.1 - k) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Wrapping specialization of `cyclicConv_rowDelta` for rows `r.1 < k`. -/
theorem cyclicConv_rowDelta_of_lt {M D : ℕ} (k : ℕ) (hk : k < M)
    (Y : Matrix (Fin M) (Fin D) ℝ) {r : Fin M} (hr : r.1 < k) (j : Fin D) :
    cyclicConv (rowDelta k) Y r j = Y ⟨r.1 + M - k, by omega⟩ j := by
  rw [cyclicConv_rowDelta hk]
  congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)

/-- Block-32 workspace packing `x` in block `0`, `sA` in block `15`, and `sB` in block `23`. -/
def state32 {P D : ℕ} (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    Matrix (Fin (32 * P)) (Fin D) ℝ :=
  Matrix.of fun r j ↦
    if hr0 : r.1 < P then x ⟨r.1, hr0⟩ j
    else if hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P then sA ⟨r.1 - 15 * P, by omega⟩ j
    else if hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P then sB ⟨r.1 - 23 * P, by omega⟩ j
    else 0

theorem state32_def {P D : ℕ} (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    state32 x sA sB = Matrix.of fun r j ↦
      if hr0 : r.1 < P then x ⟨r.1, hr0⟩ j
      else if hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P then sA ⟨r.1 - 15 * P, by omega⟩ j
      else if hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P then sB ⟨r.1 - 23 * P, by omega⟩ j
      else 0 := by rfl

@[simp, grind =] theorem state32_apply {P D : ℕ} (x sA sB : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) :
    state32 x sA sB r j =
      if hr0 : r.1 < P then x ⟨r.1, hr0⟩ j
      else if hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P then sA ⟨r.1 - 15 * P, by omega⟩ j
      else if hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P then sB ⟨r.1 - 23 * P, by omega⟩ j
      else 0 := by rfl

/-- Places a `P × D` matrix `M` into block `b` (`[b*P, (b+1)*P)`) of a `32*P × D` workspace. -/
def blockPut {P D : ℕ} (b : ℕ) (M : Matrix (Fin P) (Fin D) ℝ) :
    Matrix (Fin (32 * P)) (Fin D) ℝ :=
  Matrix.of fun r j ↦
    if hr : b * P ≤ r.1 ∧ r.1 < (b + 1) * P then
      M ⟨r.1 - b * P, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b P))⟩ j
    else 0

theorem blockPut_def {P D : ℕ} (b : ℕ) (M : Matrix (Fin P) (Fin D) ℝ) :
    blockPut b M = Matrix.of fun r j ↦ if hr : b * P ≤ r.1 ∧ r.1 < (b + 1) * P then
      M ⟨r.1 - b * P, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b P))⟩ j
    else 0 := by rfl

@[simp, grind =] theorem blockPut_apply {P D : ℕ} (b : ℕ) (M : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) :
    blockPut b M r j = if hr : b * P ≤ r.1 ∧ r.1 < (b + 1) * P then
      M ⟨r.1 - b * P, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b P))⟩ j
    else 0 := by rfl

/-- Row-wise mask in block `b` given by `v : Fin P → ℝ`, constant across columns. -/
def blockRowMask {P D : ℕ} (b : ℕ) (v : Fin P → ℝ) : Matrix (Fin (32 * P)) (Fin D) ℝ :=
  blockPut b (Matrix.of fun i _ ↦ v i)

theorem blockRowMask_def {P D : ℕ} (b : ℕ) (v : Fin P → ℝ) :
    (blockRowMask b v : Matrix (Fin (32 * P)) (Fin D) ℝ) = blockPut b (Matrix.of fun i _ ↦ v i) :=
  by rfl

@[simp, grind =] theorem blockRowMask_apply {P D : ℕ} (b : ℕ) (v : Fin P → ℝ)
    (r : Fin (32 * P)) (j : Fin D) :
    blockRowMask b v r j = if hr : b * P ≤ r.1 ∧ r.1 < (b + 1) * P then
      v ⟨r.1 - b * P, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b P))⟩
    else 0 := by rfl

/-- Indicator matrix of `1`s in block `b` (`[b*P, (b+1)*P)`) and `0` elsewhere. -/
def blockOnes {P D : ℕ} (b : ℕ) : Matrix (Fin (32 * P)) (Fin D) ℝ :=
  blockRowMask b (fun _ ↦ 1)

theorem blockOnes_def {P D : ℕ} (b : ℕ) :
    (blockOnes b : Matrix (Fin (32 * P)) (Fin D) ℝ) = blockRowMask b (fun _ ↦ 1) := by rfl

@[simp, grind =] theorem blockOnes_apply {P D : ℕ} (b : ℕ) (r : Fin (32 * P)) (j : Fin D) :
    blockOnes b r j = if b * P ≤ r.1 ∧ r.1 < (b + 1) * P then 1 else 0 := by simp [blockOnes]

theorem state32_block0 {P D : ℕ} {q : ℕ} (hq : q < 32 * P) (h0 : q < P)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) (j : Fin D) :
    state32 x sA sB ⟨q, hq⟩ j = x ⟨q, h0⟩ j := by simp [state32_apply, h0]

theorem state32_block15 {P D : ℕ} {q : ℕ} (hq : q < 32 * P) (hlo : 15 * P ≤ q)
    (hhi : q < 16 * P) (x sA sB : Matrix (Fin P) (Fin D) ℝ) (j : Fin D) :
    state32 x sA sB ⟨q, hq⟩ j = sA ⟨q - 15 * P, by omega⟩ j := by
  have h0 : ¬ q < P := by omega
  simp [state32_apply, h0, hlo, hhi]

theorem state32_block23 {P D : ℕ} {q : ℕ} (hq : q < 32 * P) (hlo : 23 * P ≤ q)
    (hhi : q < 24 * P) (x sA sB : Matrix (Fin P) (Fin D) ℝ) (j : Fin D) :
    state32 x sA sB ⟨q, hq⟩ j = sB ⟨q - 23 * P, by omega⟩ j := by
  have h0 : ¬ q < P := by omega
  have h15 : ¬ (15 * P ≤ q ∧ q < 16 * P) := by omega
  simp [state32_apply, h0, h15, hlo, hhi]

theorem state32_of_disj {P D : ℕ} {q : ℕ} (hq : q < 32 * P)
    (h0 : ¬ q < P) (h15 : ¬ (15 * P ≤ q ∧ q < 16 * P)) (h23 : ¬ (23 * P ≤ q ∧ q < 24 * P))
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) (j : Fin D) :
    state32 x sA sB ⟨q, hq⟩ j = 0 := by simp [state32_apply, h0, h15, h23]

private theorem state32_of_mid {P D : ℕ} {q : ℕ} (hq : q < 32 * P)
    (h0 : P ≤ q ∧ (q < 15 * P ∨ 16 * P ≤ q) ∧ (q < 23 * P ∨ 24 * P ≤ q))
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) (j : Fin D) :
    state32 x sA sB ⟨q, hq⟩ j = 0 :=
  state32_of_disj hq (by omega) (by omega) (by omega) x sA sB j

private def twoLayer1 {P D : ℕ} (s : ℕ) (dId dDown dUp : Fin P → ℝ) :
    CyclicBaseConvLayer (32 * P) D where
  W := 1
  B₁ := blockRowMask 4 dId + blockRowMask 5 dDown + blockRowMask 7 dUp
  H := rowDelta (4 * P) + rowDelta (5 * P + s) + rowDelta (7 * P - s)
  B₂ := blockOnes 15 + blockOnes 23

private def twoLayer2 {P D : ℕ} : CyclicBaseConvLayer (32 * P) D where
  W := 1
  B₁ := blockOnes 0
  H := rowDelta (28 * P) + rowDelta (27 * P) + rowDelta (25 * P)
  B₂ := blockOnes 15 + blockOnes 23

private def twoLayerLocalLayers {P D : ℕ} (s : ℕ) (dId dDown dUp : Fin P → ℝ) :
    List (CyclicBaseConvLayer (32 * P) D) :=
  [twoLayer1 s dId dDown dUp, twoLayer2]

private theorem twoLayerLocalLayers_inKaleidoscope {P D : ℕ} (s : ℕ) (dId dDown dUp : Fin P → ℝ)
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ twoLayerLocalLayers s dId dDown dUp) :
    InKaleidoscope 1 2 L.W := by
  simp only [twoLayerLocalLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> exact one_inKaleidoscope D

private def twoLayer1Out {P D : ℕ} (s : ℕ) (dId dDown dUp : Fin P → ℝ)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) : Matrix (Fin (32 * P)) (Fin D) ℝ :=
  Matrix.of fun r j ↦
    if hr4 : 4 * P ≤ r.1 ∧ r.1 < 5 * P then
      dId ⟨r.1 - 4 * P, by omega⟩ * x ⟨r.1 - 4 * P, by omega⟩ j
    else if hr5 : 5 * P ≤ r.1 ∧ r.1 < 6 * P then
      if s ≤ r.1 - 5 * P then
        dDown ⟨r.1 - 5 * P, by omega⟩ * x ⟨r.1 - 5 * P - s, by omega⟩ j
      else 0
    else if hr7 : 7 * P ≤ r.1 ∧ r.1 < 8 * P then
      if hs' : r.1 - 7 * P + s < P then
        dUp ⟨r.1 - 7 * P, by omega⟩ * x ⟨r.1 - 7 * P + s, hs'⟩ j
      else 0
    else if hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P then sA ⟨r.1 - 15 * P, by omega⟩ j
    else if hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P then sB ⟨r.1 - 23 * P, by omega⟩ j
    else 0

private theorem twoLayer1_eval_state32 {P D : ℕ} (hP : 1 ≤ P) {s : ℕ} (hs1 : 1 ≤ s)
    (hsP : s < P) (dId dDown dUp : Fin P → ℝ) (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    (twoLayer1 s dId dDown dUp).eval (state32 x sA sB) = twoLayer1Out s dId dDown dUp x sA sB := by
  have hk1 : 4 * P < 32 * P := by omega
  have hk2 : 5 * P + s < 32 * P := by omega
  have hk3 : 7 * P - s < 32 * P := by omega
  ext r j
  have hr_bd := r.isLt
  rw [CyclicBaseConvLayer.eval_apply]
  simp only [twoLayer1, Matrix.mul_one, Matrix.add_apply, cyclicConv_add_left,
    blockRowMask_apply, blockOnes_apply, twoLayer1Out, Matrix.of_apply]
  by_cases hr4 : 4 * P ≤ r.1 ∧ r.1 < 5 * P
  · rw [cyclicConv_rowDelta_of_le _ hk1 _ (by omega), cyclicConv_rowDelta_of_lt _ hk2 _ (by omega),
      cyclicConv_rowDelta_of_lt _ hk3 _ (by omega), state32_of_mid _ (by omega),
      state32_block0 _ (by omega), state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
    simp [hr4, show ¬ (5 * P ≤ r.1 ∧ r.1 < 6 * P) by omega,
      show ¬ (7 * P ≤ r.1 ∧ r.1 < 8 * P) by omega,
      show ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) by omega,
      show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
  · by_cases hr5 : 5 * P ≤ r.1 ∧ r.1 < 6 * P
    · rw [cyclicConv_rowDelta_of_le _ hk1 _ (by omega),
        cyclicConv_rowDelta_of_lt _ hk3 _ (by omega), state32_of_mid _ (by omega),
        state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
      have hn7 : ¬ (7 * P ≤ r.1 ∧ r.1 < 8 * P) := by omega
      have hn15 : ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) := by omega
      have hn23 : ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) := by omega
      by_cases hs : s ≤ r.1 - 5 * P
      · rw [cyclicConv_rowDelta_of_le _ hk2 _ (by omega), state32_block0 _ (by omega)]
        simp [hr4, hr5, hs, hn7, hn15, hn23, show (⟨r.1 - (5 * P + s), by omega⟩ : Fin P) =
          ⟨r.1 - 5 * P - s, by omega⟩ from Fin.ext (by dsimp; omega)]
      · rw [cyclicConv_rowDelta_of_lt _ hk2 _ (by omega), state32_of_mid _ (by omega)]
        simp [hr4, hr5, hs, hn7, hn15, hn23]
    · by_cases hr7 : 7 * P ≤ r.1 ∧ r.1 < 8 * P
      · rw [cyclicConv_rowDelta_of_le _ hk1 _ (by omega),
          cyclicConv_rowDelta_of_le _ hk2 _ (by omega),
          cyclicConv_rowDelta_of_le _ hk3 _ (by omega), state32_of_mid _ (by omega),
          state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
        have hn15 : ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) := by omega
        have hn23 : ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) := by omega
        by_cases hs' : r.1 - 7 * P + s < P
        · rw [state32_block0 _ (by omega)]
          simp [hr4, hr5, hr7, hs', hn15, hn23, show (⟨r.1 - (7 * P - s), by omega⟩ : Fin P) =
            ⟨r.1 - 7 * P + s, hs'⟩ from Fin.ext (by dsimp; omega)]
        · rw [state32_of_mid _ (by omega)]
          simp [hr4, hr5, hr7, hs', hn15, hn23]
      · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
        · rw [cyclicConv_rowDelta_of_le _ hk1 _ (by omega),
            cyclicConv_rowDelta_of_le _ hk2 _ (by omega),
            cyclicConv_rowDelta_of_le _ hk3 _ (by omega), state32_block15 _ hr15.1 hr15.2,
            state32_of_mid _ (by omega), state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
          simp [hr4, hr5, hr7, hr15, show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
        · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
          · rw [cyclicConv_rowDelta_of_le _ hk1 _ (by omega),
              cyclicConv_rowDelta_of_le _ hk2 _ (by omega),
              cyclicConv_rowDelta_of_le _ hk3 _ (by omega), state32_block23 _ hr23.1 hr23.2,
              state32_of_mid _ (by omega), state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
            simp [hr4, hr5, hr7, hr15, hr23]
          · simp only [hr4, hr5, hr7, hr15, hr23, ↓reduceDIte, ↓reduceIte, add_zero]
            by_cases hr0 : r.1 < P
            · rw [state32_block0 _ hr0, cyclicConv_rowDelta_of_lt _ hk1 _ (by omega),
                cyclicConv_rowDelta_of_lt _ hk2 _ (by omega),
                cyclicConv_rowDelta_of_lt _ hk3 _ (by omega), state32_of_mid _ (by omega),
                state32_of_mid _ (by omega), state32_of_mid _ (by omega)]
              ring
            · rw [state32_of_disj _ hr0 hr15 hr23]; ring

private theorem twoLayer1Out_eq_zero {P D : ℕ} {s : ℕ} {dId dDown dUp : Fin P → ℝ}
    {x sA sB : Matrix (Fin P) (Fin D) ℝ} {q : ℕ} (hq : q < 32 * P)
    (h : q < 4 * P ∨ (6 * P ≤ q ∧ q < 7 * P) ∨ (8 * P ≤ q ∧ q < 15 * P) ∨
      (16 * P ≤ q ∧ q < 23 * P) ∨ 24 * P ≤ q) (j : Fin D) :
    twoLayer1Out s dId dDown dUp x sA sB ⟨q, hq⟩ j = 0 := by
  simp only [twoLayer1Out, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem evalCyclicLayerList_twoLayerLocalLayers {P D : ℕ} (hP : 1 ≤ P) {s : ℕ}
    (hs1 : 1 ≤ s) (hsP : s < P) (dId dDown dUp : Fin P → ℝ)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    evalCyclicLayerList (twoLayerLocalLayers s dId dDown dUp) (state32 x sA sB) =
      state32 (Matrix.of fun i j ↦
        dId i * x i j + (if s ≤ i.1 then dDown i * x ⟨i.1 - s, by omega⟩ j else 0) +
          (if hs' : i.1 + s < P then dUp i * x ⟨i.1 + s, hs'⟩ j else 0)) sA sB := by
  have hl1 : 28 * P < 32 * P := by omega
  have hl2 : 27 * P < 32 * P := by omega
  have hl3 : 25 * P < 32 * P := by omega
  rw [twoLayerLocalLayers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_nil, twoLayer1_eval_state32 hP hs1 hsP]
  ext r j
  have hr_bd := r.isLt
  rw [CyclicBaseConvLayer.eval_apply]
  simp only [twoLayer2, Matrix.mul_one, Matrix.add_apply, cyclicConv_add_left, blockOnes_apply]
  by_cases hr0 : r.1 < P
  · rw [cyclicConv_rowDelta_of_lt _ hl1 _ (by omega),
      cyclicConv_rowDelta_of_lt _ hl2 _ (by omega),
      cyclicConv_rowDelta_of_lt _ hl3 _ (by omega),
      twoLayer1Out_eq_zero r.isLt (by omega) j]
    have h4 : twoLayer1Out s dId dDown dUp x sA sB ⟨r.1 + 32 * P - 28 * P, by omega⟩ j =
        dId ⟨r.1, hr0⟩ * x ⟨r.1, hr0⟩ j := by
      simp [twoLayer1Out, show 4 * P ≤ r.1 + 32 * P - 28 * P ∧ r.1 + 32 * P - 28 * P < 5 * P by
        omega, show (⟨r.1 + 32 * P - 28 * P - 4 * P, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ from
          Fin.ext (by dsimp; omega)]
    have h5 : twoLayer1Out s dId dDown dUp x sA sB ⟨r.1 + 32 * P - 27 * P, by omega⟩ j =
        if s ≤ r.1 then dDown ⟨r.1, hr0⟩ * x ⟨r.1 - s, by omega⟩ j else 0 := by
      simp [twoLayer1Out, show ¬ (4 * P ≤ r.1 + 32 * P - 27 * P ∧
          r.1 + 32 * P - 27 * P < 5 * P) by omega,
        show 5 * P ≤ r.1 + 32 * P - 27 * P ∧ r.1 + 32 * P - 27 * P < 6 * P by omega,
        show r.1 + 32 * P - 27 * P - 5 * P = r.1 by omega]
    have h7 : twoLayer1Out s dId dDown dUp x sA sB ⟨r.1 + 32 * P - 25 * P, by omega⟩ j =
        if hs' : r.1 + s < P then dUp ⟨r.1, hr0⟩ * x ⟨r.1 + s, hs'⟩ j else 0 := by
      simp [twoLayer1Out, show ¬ (4 * P ≤ r.1 + 32 * P - 25 * P ∧
          r.1 + 32 * P - 25 * P < 5 * P) by omega,
        show ¬ (5 * P ≤ r.1 + 32 * P - 25 * P ∧ r.1 + 32 * P - 25 * P < 6 * P) by omega,
        show 7 * P ≤ r.1 + 32 * P - 25 * P ∧ r.1 + 32 * P - 25 * P < 8 * P by omega,
        show r.1 + 32 * P - 25 * P - 7 * P + s = r.1 + s by omega,
        show (⟨r.1 + 32 * P - 25 * P - 7 * P, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ from
          Fin.ext (by dsimp; omega)]
    rw [h4, h5, h7, state32_block0 r.isLt hr0]
    simp [hr0, show ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) by omega,
      show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
  · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
    · rw [cyclicConv_rowDelta_of_lt _ hl1 _ (by omega),
        cyclicConv_rowDelta_of_lt _ hl2 _ (by omega),
        cyclicConv_rowDelta_of_lt _ hl3 _ (by omega), state32_block15 r.isLt hr15.1 hr15.2,
        twoLayer1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
        twoLayer1Out_eq_zero (q := r.1 + 32 * P - 27 * P) (by omega) (by omega),
        twoLayer1Out_eq_zero (q := r.1 + 32 * P - 25 * P) (by omega) (by omega)]
      have h15 : twoLayer1Out s dId dDown dUp x sA sB r j = sA ⟨r.1 - 15 * P, by omega⟩ j := by
        simp only [twoLayer1Out, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h15]
      simp [hr0, hr15, show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
    · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
      · rw [cyclicConv_rowDelta_of_lt _ hl1 _ (by omega),
          cyclicConv_rowDelta_of_lt _ hl2 _ (by omega),
          cyclicConv_rowDelta_of_lt _ hl3 _ (by omega), state32_block23 r.isLt hr23.1 hr23.2,
          twoLayer1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
          twoLayer1Out_eq_zero (q := r.1 + 32 * P - 27 * P) (by omega) (by omega),
          twoLayer1Out_eq_zero (q := r.1 + 32 * P - 25 * P) (by omega) (by omega)]
        have h23 : twoLayer1Out s dId dDown dUp x sA sB r j = sB ⟨r.1 - 23 * P, by omega⟩ j := by
          simp only [twoLayer1Out, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [h23]; simp [hr0, hr15, hr23]
      · rw [state32_of_disj r.isLt hr0 hr15 hr23]
        simp only [show ¬ (0 * P ≤ r.1 ∧ r.1 < 1 * P) by omega,
          show ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) by omega,
          show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega, ↓reduceIte, add_zero, zero_add]
        by_cases hnot : ¬ (4 * P ≤ r.1 ∧ r.1 < 8 * P)
        · rw [twoLayer1Out_eq_zero r.isLt (by omega) j, zero_mul]
        · rw [cyclicConv_rowDelta_of_lt _ hl1 _ (by omega),
            cyclicConv_rowDelta_of_lt _ hl2 _ (by omega),
            cyclicConv_rowDelta_of_lt _ hl3 _ (by omega),
            twoLayer1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
            twoLayer1Out_eq_zero (q := r.1 + 32 * P - 27 * P) (by omega) (by omega),
            twoLayer1Out_eq_zero (q := r.1 + 32 * P - 25 * P) (by omega) (by omega)]
          ring

private theorem isButterflyFactorMat_transpose {r j : ℕ}
    {F : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ} (hF : IsButterflyFactorMat r j F) :
    IsButterflyFactorMat r j Fᵀ := by
  induction r generalizing j with
  | zero => simp at hF
  | succ r ih =>
      by_cases hj : j = r
      · rcases hj with rfl
        rw [isButterflyFactorMat_succ_self] at hF ⊢
        rcases hF with ⟨d₁, d₂, d₃, d₄, rfl⟩
        refine ⟨d₁, d₃, d₂, d₄, ?_⟩
        ext a b
        have hpow := Nat.pow_succ 2 j
        have ha := a.isLt; have hb := b.isLt
        simp only [Matrix.transpose_apply, dyadicButterflyFactor_apply]
        split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)
      · rw [isButterflyFactorMat_succ_of_ne hj] at hF ⊢
        rcases hF with ⟨B₁, B₂, hB₁, hB₂, rfl⟩
        exact ⟨B₁ᵀ, B₂ᵀ, ih hB₁, ih hB₂, dyadicBlockDiag_transpose B₁ B₂⟩

private theorem isButterflyFactorMat_mul_eq {r j : ℕ} (hj : j < r)
    {F : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ} (hF : IsButterflyFactorMat r j F) :
    ∃ dId dDown dUp : Fin (2 ^ r) → ℝ, ∀ {D : ℕ} (x : Matrix (Fin (2 ^ r)) (Fin D) ℝ)
      (i : Fin (2 ^ r)) (c : Fin D),
      (F * x) i c = dId i * x i c +
        (if _ : 2 ^ j ≤ i.1 then dDown i * x ⟨i.1 - 2 ^ j,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ c else 0) +
        (if hs' : i.1 + 2 ^ j < 2 ^ r then dUp i * x ⟨i.1 + 2 ^ j, hs'⟩ c else 0) := by
  induction r with
  | zero => omega
  | succ r ih =>
      have hpow := Nat.pow_succ 2 r
      have hsum_split : ∀ (g : Fin (2 ^ (r + 1)) → ℝ), (∑ k : Fin (2 ^ (r + 1)), g k) =
          (∑ k : Fin (2 ^ r), g ⟨k.1, by have := k.isLt; omega⟩) +
          (∑ k : Fin (2 ^ r), g ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩) := fun g ↦ by
        let e : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
          (Fin.castOrderIso (show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by omega)).toEquiv
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ext; simp [e]
      by_cases hjr : j = r
      · subst hjr
        rw [isButterflyFactorMat_succ_self] at hF
        rcases hF with ⟨d₁, d₂, d₃, d₄, rfl⟩
        refine ⟨fun i ↦ if hi : i.1 < 2 ^ j then d₁ ⟨i.1, hi⟩ else d₄ ⟨i.1 - 2 ^ j, by omega⟩,
          fun i ↦ if hi : i.1 < 2 ^ j then 0 else d₃ ⟨i.1 - 2 ^ j, by omega⟩,
          fun i ↦ if hi : i.1 < 2 ^ j then d₂ ⟨i.1, hi⟩ else 0, fun {D} x i c ↦ ?_⟩
        rw [Matrix.mul_apply, hsum_split]
        by_cases hi : i.1 < 2 ^ j
        · rw [Finset.sum_eq_single ⟨i.1, hi⟩ (fun k _ hk ↦ by
              simp [hi, k.isLt, show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨i.1, hi⟩ (fun k _ hk ↦ by
              simp [hi, show ¬ k.1 + 2 ^ j < 2 ^ j by omega,
                show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [hi, show ¬ i.1 + 2 ^ j < 2 ^ j by omega,
            show ¬ 2 ^ j ≤ i.1 by omega, show i.1 + 2 ^ j < 2 ^ (j + 1) by omega]
        · have hlt : i.1 - 2 ^ j < 2 ^ j := by have := i.isLt; omega
          rw [Finset.sum_eq_single ⟨i.1 - 2 ^ j, hlt⟩ (fun k _ hk ↦ by
              have hkne : k.1 ≠ i.1 - 2 ^ j := fun h ↦ hk (Fin.ext h)
              simp [hi, k.isLt, show i.1 ≠ k.1 + 2 ^ j by omega])
            (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨i.1 - 2 ^ j, hlt⟩ (fun k _ hk ↦ by
              have hkne : k.1 ≠ i.1 - 2 ^ j := fun h ↦ hk (Fin.ext h)
              simp [hi, show ¬ k.1 + 2 ^ j < 2 ^ j by omega, show i.1 ≠ k.1 + 2 ^ j by omega])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [hi, hlt, show i.1 - 2 ^ j + 2 ^ j = i.1 by omega,
            show 2 ^ j ≤ i.1 by omega, show ¬ i.1 + 2 ^ j < 2 ^ (j + 1) by omega]; ring
      · have hjr' : j < r := by omega
        rw [isButterflyFactorMat_succ_of_ne hjr] at hF
        rcases hF with ⟨B₁, B₂, hB₁, hB₂, rfl⟩
        obtain ⟨id₁, dn₁, up₁, h1⟩ := ih hjr' hB₁
        obtain ⟨id₂, dn₂, up₂, h2⟩ := ih hjr' hB₂
        refine ⟨fun i ↦ if hi : i.1 < 2 ^ r then id₁ ⟨i.1, hi⟩ else id₂ ⟨i.1 - 2 ^ r, by omega⟩,
          fun i ↦ if hi : i.1 < 2 ^ r then dn₁ ⟨i.1, hi⟩
            else if 2 ^ j ≤ i.1 - 2 ^ r then dn₂ ⟨i.1 - 2 ^ r, by omega⟩ else 0,
          fun i ↦ if hi : i.1 < 2 ^ r then
            if i.1 + 2 ^ j < 2 ^ r then up₁ ⟨i.1, hi⟩ else 0
            else up₂ ⟨i.1 - 2 ^ r, by omega⟩, fun {D} x i c ↦ ?_⟩
        rw [Matrix.mul_apply, hsum_split]
        let xTop : Matrix (Fin (2 ^ r)) (Fin D) ℝ :=
          Matrix.of fun k col ↦ x ⟨k.1, by have := k.isLt; omega⟩ col
        let xBot : Matrix (Fin (2 ^ r)) (Fin D) ℝ :=
          Matrix.of fun k col ↦ x ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ col
        by_cases hi : i.1 < 2 ^ r
        · have hbot0 : (∑ k : Fin (2 ^ r), dyadicBlockDiag B₁ B₂ i
              ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ *
              x ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ c) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hi, show ¬ k.1 + 2 ^ r < 2 ^ r by omega]
          have htop : (∑ k : Fin (2 ^ r), dyadicBlockDiag B₁ B₂ i
              ⟨k.1, by have := k.isLt; omega⟩ * x ⟨k.1, by have := k.isLt; omega⟩ c) =
              (B₁ * xTop) ⟨i.1, hi⟩ c := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [hi, k.isLt, xTop]
          rw [htop, hbot0, add_zero, h1 xTop ⟨i.1, hi⟩ c]
          simp only [hi, ↓reduceDIte, xTop, Matrix.of_apply]
          by_cases hup : i.1 + 2 ^ j < 2 ^ r
          · simp [hup, show i.1 + 2 ^ j < 2 ^ (r + 1) by omega]
          · by_cases hup' : i.1 + 2 ^ j < 2 ^ (r + 1) <;> simp [hup, hup']
        · have htop0 : (∑ k : Fin (2 ^ r), dyadicBlockDiag B₁ B₂ i
              ⟨k.1, by have := k.isLt; omega⟩ * x ⟨k.1, by have := k.isLt; omega⟩ c) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hi, k.isLt]
          have hbot : (∑ k : Fin (2 ^ r), dyadicBlockDiag B₁ B₂ i
              ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ *
              x ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ c) =
              (B₂ * xBot) ⟨i.1 - 2 ^ r, by omega⟩ c := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
              simp [hi, show ¬ k.1 + 2 ^ r < 2 ^ r by omega, xBot]
          rw [htop0, zero_add, hbot, h2 xBot ⟨i.1 - 2 ^ r, by omega⟩ c]
          simp only [hi, ↓reduceDIte, xBot, Matrix.of_apply]
          rw [show (⟨i.1 - 2 ^ r + 2 ^ r, by omega⟩ : Fin (2 ^ (r + 1))) = i from
            Fin.ext (by dsimp; omega)]
          have hpow_j : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hjr'
          have hdn_i : 2 ^ j ≤ i.1 := by omega
          have hup_term :
              (if hs' : i.1 - 2 ^ r + 2 ^ j < 2 ^ r then
                up₂ ⟨i.1 - 2 ^ r, by omega⟩ *
                  x ⟨i.1 - 2 ^ r + 2 ^ j + 2 ^ r, by omega⟩ c else 0) =
              (if hs' : i.1 + 2 ^ j < 2 ^ (r + 1) then
                up₂ ⟨i.1 - 2 ^ r, by omega⟩ * x ⟨i.1 + 2 ^ j, hs'⟩ c else 0) := by
            by_cases hup : i.1 + 2 ^ j < 2 ^ (r + 1)
            · have hup1 : i.1 - 2 ^ r + 2 ^ j < 2 ^ r := by omega
              simp [hup, hup1, show (⟨i.1 - 2 ^ r + 2 ^ j + 2 ^ r, by omega⟩ :
                Fin (2 ^ (r + 1))) = ⟨i.1 + 2 ^ j, hup⟩ from Fin.ext (by dsimp; omega)]
            · simp [hup, show ¬ i.1 - 2 ^ r + 2 ^ j < 2 ^ r by omega]
          rw [hup_term]; congr 1
          by_cases hdn : 2 ^ j ≤ i.1 - 2 ^ r
          · have hi_ge : 2 ^ r ≤ i.1 := Nat.le_of_not_lt hi
            have hval : i.1 - 2 ^ r - 2 ^ j + 2 ^ r = i.1 - 2 ^ j := by
              rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.le_sub_of_add_le (by omega))]
            have heq_dn : (⟨i.1 - 2 ^ r - 2 ^ j + 2 ^ r,
                hval.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin (2 ^ (r + 1))) =
                ⟨i.1 - 2 ^ j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :=
              Fin.ext (by dsimp; exact hval)
            simp [hdn, hdn_i, heq_dn]
          · simp [hdn, hdn_i]

private theorem exists_twoLayer_for_butterflyFactor {r j D : ℕ} (hj : j < r)
    {F : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ} (hF : IsButterflyFactorMat r j F) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 2 ∧
      (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) = state32 (F * x) sA sB := by
  obtain ⟨dId, dDown, dUp, hmul⟩ := isButterflyFactorMat_mul_eq hj hF
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hs1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hsP : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
  refine ⟨twoLayerLocalLayers (2 ^ j) dId dDown dUp, rfl,
    twoLayerLocalLayers_inKaleidoscope (2 ^ j) dId dDown dUp, fun x sA sB ↦ ?_⟩
  rw [evalCyclicLayerList_twoLayerLocalLayers hpow_pos hs1 hsP]
  congr 1; ext i c; exact (hmul x i c).symm

private theorem evalCyclicLayerList_factorList {r D : ℕ} :
    ∀ (G : List (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ)),
      (∀ F ∈ G, ∃ j < r, IsButterflyFactorMat r j F) →
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 2 * G.length ∧
      (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) = state32 (G.prod * x) sA sB
  | [], _ => ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun x sA sB ↦ by simp⟩
  | F :: Gs, hG => by
      obtain ⟨j, hj, hF⟩ := hG F (List.mem_cons_self ..)
      obtain ⟨lsF, hlenF, hKF, hEvalF⟩ := exists_twoLayer_for_butterflyFactor (D := D) hj hF
      obtain ⟨lsG, hlenG, hKG, hEvalG⟩ :=
        evalCyclicLayerList_factorList Gs (fun A hA ↦ hG A (List.mem_cons_of_mem F hA))
      refine ⟨lsG ++ lsF, by simp [hlenF, hlenG]; ring,
        fun L hL ↦ (List.mem_append.mp hL).elim (hKG L) (hKF L), fun x sA sB ↦ ?_⟩
      rw [evalCyclicLayerList_append, hEvalG, hEvalF, List.prod_cons, Matrix.mul_assoc]

/-- Realizes any `2^r × 2^r` row permutation `π` on block `0` of `state32 x sA sB` using `4 * r`
cyclic `BaseConv` layers with `(BB^*)^1_2` weights. -/
theorem exists_layers_for_permMatrix {r D : ℕ} (π : Equiv.Perm (Fin (2 ^ r))) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 4 * r ∧
      (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) =
          state32 (Matrix.of fun i c ↦ x (π i) c) sA sB := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun x sA sB ↦ ?_⟩
    refine congrArg (fun M ↦ state32 M sA sB) (Matrix.ext fun a c ↦ by
      have ha : π a = a := Fin.ext (by have := a.isLt; have := (π a).isLt; omega); simp [ha])
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    obtain ⟨B₁, B₂, hB₁, hB₂, hperm⟩ :=
      inKaleidoscopeBBStar_iff.mp (permMatrix_inKaleidoscopeBBStar π)
    obtain ⟨G₁, hG₁, rfl⟩ := (isButterflyMat_iff_prod_factors hr1 B₁).mp hB₁
    obtain ⟨G₂, hG₂, rfl⟩ := (isButterflyMat_iff_prod_factors hr1 B₂).mp hB₂
    have hL1 : ∀ F ∈ List.ofFn G₁, ∃ j < r, IsButterflyFactorMat r j F := by
      intro F hF; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hF
      exact ⟨r - 1 - k.1, by omega, hG₁ k⟩
    have hL2 : ∀ F ∈ ((List.ofFn G₂).map Matrix.transpose).reverse,
        ∃ j < r, IsButterflyFactorMat r j F := by
      intro F hF; rw [List.mem_reverse, List.mem_map] at hF
      rcases hF with ⟨A, hA, rfl⟩; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hA
      exact ⟨r - 1 - k.1, by omega, isButterflyFactorMat_transpose (hG₂ k)⟩
    obtain ⟨ls1, hlen1, hK1, hEval1⟩ := evalCyclicLayerList_factorList (D := D) (List.ofFn G₁) hL1
    obtain ⟨ls2, hlen2, hK2, hEval2⟩ :=
      evalCyclicLayerList_factorList (D := D) (((List.ofFn G₂).map Matrix.transpose).reverse) hL2
    have hTprod : (List.ofFn G₂).prodᵀ = ((List.ofFn G₂).map Matrix.transpose).reverse.prod := by
      clear hG₁ hG₂ hL1 hL2 ls1 ls2 hlen1 hlen2 hK1 hK2 hEval1 hEval2 hperm
      induction (List.ofFn G₂) with
      | nil => simp
      | cons A As ih => simp [Matrix.transpose_mul, ih]
    refine ⟨ls2 ++ ls1, by simp [hlen1, hlen2]; ring,
      fun L hL ↦ (List.mem_append.mp hL).elim (hK2 L) (hK1 L), fun x sA sB ↦ ?_⟩
    rw [evalCyclicLayerList_append, hEval2, hEval1, ← Matrix.mul_assoc, ← hTprod, ← hperm]
    congr 1; ext i c
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)
      (fun k _ hk ↦ by simp [permMatrix_apply, hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [permMatrix_apply]

/-- Smallest index `j` having the same segment key `g j = g i`. -/
def segHead {P : ℕ} (g : Fin P → Fin P) (i : Fin P) : Fin P :=
  Fin.find (fun j ↦ g j = g i) ⟨i, rfl⟩

theorem segHead_def {P : ℕ} (g : Fin P → Fin P) (i : Fin P) :
    segHead g i = Fin.find (fun j ↦ g j = g i) ⟨i, rfl⟩ := by rfl

theorem segHead_spec {P : ℕ} (g : Fin P → Fin P) (i : Fin P) : g (segHead g i) = g i :=
  Fin.find_spec (p := fun j ↦ g j = g i) ⟨i, rfl⟩

theorem segHead_le {P : ℕ} (g : Fin P → Fin P) (i : Fin P) : segHead g i ≤ i :=
  Fin.find_le (p := fun j ↦ g j = g i) rfl

theorem segHead_eq_of_eq {P : ℕ} (g : Fin P → Fin P) {a b : Fin P} (h : g a = g b) :
    segHead g a = segHead g b :=
  le_antisymm (Fin.find_le_of_pos (p := fun j ↦ g j = g a) ⟨a, rfl⟩
    ((segHead_spec g b).trans h.symm))
    (Fin.find_le_of_pos (p := fun j ↦ g j = g b) ⟨b, rfl⟩ ((segHead_spec g a).trans h))

theorem segHead_injOn {P : ℕ} (g : Fin P → Fin P) :
    Set.InjOn g {i : Fin P | segHead g i = i} := fun a ha b hb hab ↦ by
  change segHead g a = a at ha; change segHead g b = b at hb
  rw [← ha, ← hb]; exact segHead_eq_of_eq g hab

/-- Realizes a monotone segmented prefix-copy (fan-out) `i ↦ segHead g i` on block `0` of
`state32 x sA sB` using `2 * r` cyclic `BaseConv` layers with `(BB^*)^1_2` weights. -/
theorem exists_layers_for_segmentedScan {r D : ℕ} (g : Fin (2 ^ r) → Fin (2 ^ r))
    (hg : Monotone g) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 2 * r ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) =
          state32 (Matrix.of fun i c ↦ x (segHead g i) c) sA sB := by
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hprefix : ∀ (m : ℕ) (hm : m ≤ r),
      ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
        ls.length = 2 * m ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
        ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
          ∃ y : Matrix (Fin (2 ^ r)) (Fin D) ℝ,
            evalCyclicLayerList ls (state32 x sA sB) = state32 y sA sB ∧
            (∀ j c, j.1 - (segHead g j).1 < 2 ^ m → y j c = x (segHead g j) c) := by
    intro m; induction m with
    | zero =>
        intro _
        refine ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun x sA sB ↦ ⟨x, rfl, ?_⟩⟩
        intro j c hj; have hle := segHead_le g j
        rw [show segHead g j = j from Fin.ext (by omega)]
    | succ m ih =>
        intro hm
        obtain ⟨ls0, hlen0, hK0, hEval0⟩ := ih (Nat.le_of_succ_le hm)
        have hm_lt : m < r := hm
        have hs1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have hsP : 2 ^ m < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hm_lt
        let dId : Fin (2 ^ r) → ℝ := fun j ↦
          if h : 2 ^ m ≤ j.1 ∧ g ⟨j.1 - 2 ^ m, by omega⟩ = g j then 0 else 1
        let dDown : Fin (2 ^ r) → ℝ := fun j ↦
          if h : 2 ^ m ≤ j.1 ∧ g ⟨j.1 - 2 ^ m, by omega⟩ = g j then 1 else 0
        let lsStep := twoLayerLocalLayers (D := D) (2 ^ m) dId dDown 0
        refine ⟨ls0 ++ lsStep, by simp [lsStep, twoLayerLocalLayers, hlen0]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hK0 L)
            (twoLayerLocalLayers_inKaleidoscope _ _ _ _ L), fun x sA sB ↦ ?_⟩
        obtain ⟨y, hyEval, hySpec⟩ := hEval0 x sA sB
        let yNext : Matrix (Fin (2 ^ r)) (Fin D) ℝ := Matrix.of fun i j ↦
          dId i * y i j + (if 2 ^ m ≤ i.1 then dDown i * y ⟨i.1 - 2 ^ m, by omega⟩ j else 0) +
            (if hs' : i.1 + 2 ^ m < 2 ^ r then (0 : Fin (2 ^ r) → ℝ) i * y ⟨i.1 + 2 ^ m, hs'⟩ j
              else 0)
        have hEq : evalCyclicLayerList (ls0 ++ lsStep) (state32 x sA sB) = state32 yNext sA sB := by
          rw [evalCyclicLayerList_append, hyEval,
            evalCyclicLayerList_twoLayerLocalLayers hpow_pos hs1 hsP]
        refine ⟨yNext, hEq, fun j c hj ↦ ?_⟩
        simp only [yNext, Matrix.of_apply, Pi.zero_apply, zero_mul]
        have hle := segHead_le g j
        by_cases hsmall : j.1 - (segHead g j).1 < 2 ^ m
        · have hnot : ¬ (2 ^ m ≤ j.1 ∧ g ⟨j.1 - 2 ^ m, by omega⟩ = g j) := by
            rintro ⟨_, hgeq⟩
            have hmin : (segHead g j).1 ≤ j.1 - 2 ^ m :=
              Fin.find_le_of_pos (p := fun k ↦ g k = g j) ⟨j, rfl⟩ hgeq
            omega
          simp [dId, dDown, hnot, hySpec j c hsmall]
        · have hmj : 2 ^ m ≤ j.1 := by omega
          have hj' : (segHead g j).1 ≤ j.1 - 2 ^ m := by omega
          have hgeq : g ⟨j.1 - 2 ^ m, by omega⟩ = g j := le_antisymm
            (hg (show (⟨j.1 - 2 ^ m, by omega⟩ : Fin (2 ^ r)) ≤ j by
              change j.1 - 2 ^ m ≤ j.1; omega))
            (by rw [← segHead_spec g j]; exact hg hj')
          have hcond : 2 ^ m ≤ j.1 ∧ g ⟨j.1 - 2 ^ m, by omega⟩ = g j := ⟨hmj, hgeq⟩
          simp [dId, dDown, hcond,
            hySpec ⟨j.1 - 2 ^ m, by omega⟩ c (by rw [segHead_eq_of_eq g hgeq]; dsimp; omega),
            segHead_eq_of_eq g hgeq]
  obtain ⟨ls, hlen, hK, hEval⟩ := hprefix r le_rfl
  refine ⟨ls, hlen, hK, fun x sA sB ↦ ?_⟩
  obtain ⟨y, hyEval, hySpec⟩ := hEval x sA sB
  rw [hyEval]; congr 1; ext i c; exact hySpec i c (by omega)

/-- Realizes an arbitrary row-routing map `f : Fin (2 ^ r) → Fin (2 ^ r)` on block `0` of
`state32 x sA sB` using `10 * r` cyclic `BaseConv` layers with `(BB^*)^1_2` weights. -/
theorem exists_layers_for_funRouting {r D : ℕ} (f : Fin (2 ^ r) → Fin (2 ^ r)) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 10 * r ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) =
          state32 (Matrix.of fun i c ↦ x (f i) c) sA sB := by
  let σ₁ : Equiv.Perm (Fin (2 ^ r)) := Tuple.sort f
  let g : Fin (2 ^ r) → Fin (2 ^ r) := f ∘ σ₁
  have hg : Monotone g := Tuple.monotone_sort f
  let S : Finset (Fin (2 ^ r)) := Finset.univ.filter fun j ↦ segHead g j = j
  have hInj : Set.InjOn g (S : Set (Fin (2 ^ r))) := fun a ha b hb hab ↦
    segHead_injOn g (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  let T : Finset (Fin (2 ^ r)) := S.image g
  let eST : {j : Fin (2 ^ r) // j ∈ S} ≃ {y : Fin (2 ^ r) // y ∈ T} :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨g j, Finset.mem_image_of_mem g hj⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨Classical.choose (Finset.mem_image.mp hy),
          (Classical.choose_spec (Finset.mem_image.mp hy)).1⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        ext
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem g hj))
        exact congrArg Fin.val (hInj hspec.1 hj hspec.2)
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext; exact congrArg Fin.val (Classical.choose_spec (Finset.mem_image.mp hy)).2 }
  have hcard : Fintype.card {j : Fin (2 ^ r) // j ∉ S} =
      Fintype.card {y : Fin (2 ^ r) // y ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe]
    congr 1; exact (Finset.card_image_of_injOn hInj).symm
  let π₂ : Equiv.Perm (Fin (2 ^ r)) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((eST.sumCongr (Fintype.equivOfCardEq hcard)).trans (Equiv.sumCompl (· ∈ T)))
  have hπ₂ : ∀ j : Fin (2 ^ r), segHead g j = j → π₂ j = g j := fun j hj ↦ by
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    simp [π₂, Equiv.sumCompl_symm_apply_of_pos hjS, eST]
  obtain ⟨ls₁, hlen₁, hK₁, hEval₁⟩ := exists_layers_for_permMatrix (D := D) π₂
  obtain ⟨ls₂, hlen₂, hK₂, hEval₂⟩ := exists_layers_for_segmentedScan (D := D) g hg
  obtain ⟨ls₃, hlen₃, hK₃, hEval₃⟩ := exists_layers_for_permMatrix (D := D) σ₁⁻¹
  refine ⟨ls₁ ++ ls₂ ++ ls₃, by simp [hlen₁, hlen₂, hlen₃]; ring,
    fun L hL ↦ (List.mem_append.mp hL).elim
      (fun h ↦ (List.mem_append.mp h).elim (hK₁ L) (hK₂ L)) (hK₃ L),
    fun x sA sB ↦ ?_⟩
  rw [evalCyclicLayerList_append, evalCyclicLayerList_append, hEval₁, hEval₂, hEval₃]
  congr 1; ext i c; simp only [Matrix.of_apply]
  rw [hπ₂ _ (segHead_eq_of_eq g (segHead_spec g (σ₁⁻¹ i))), segHead_spec g (σ₁⁻¹ i)]; simp [g, σ₁]

end Papers.arxiv_2503_12295
