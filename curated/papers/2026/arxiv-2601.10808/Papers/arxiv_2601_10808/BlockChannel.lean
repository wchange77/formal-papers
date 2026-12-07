module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2601_10808.ABSPolarCode

import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Basic.ENNReal.BigOperators
import Papers.arxiv_2601_10808.LayerVectors

/-!
# Block Transition Probabilities, DMC Bridge, and Single-Layer Step Matrix

This module formalizes the $m$-layer ABS+ block transition probabilities $W^{(m),\mathrm{ABS}+}$,
their connection to `InformationTheory.dmcExtend`, the single-layer polarization step matrix
$Q_{k+1}^{\mathrm{ABS}+}(I_{2^k} \otimes F)$, its inverse, and the recursive block factorization
from Sections 2.1, 2.4, and the Appendix of Mikhail Chernikov and Peter Trifonov, *"Efficient
LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.absBlockProb`,
  `Papers.arxiv_2601_10808.absBlockProb_eq_toReal_dmcExtend`,
  `Papers.arxiv_2601_10808.absBlockProb_one`,
  `Papers.arxiv_2601_10808.absBlockProb_succ`
* `Papers.arxiv_2601_10808.evenHalf`, `Papers.arxiv_2601_10808.oddHalf`
* `Papers.arxiv_2601_10808.absStepMatrix`, `Papers.arxiv_2601_10808.absStepMatrixInv`,
  `Papers.arxiv_2601_10808.absStepMatrix_mul_inv`,
  `Papers.arxiv_2601_10808.absStepMatrixInv_mul`

## Source correspondence

* Section 2.1 & 2.5 (`\label{eq:abs-subchannels}` integrand): `absBlockProb`,
  `absBlockProb_eq_toReal_dmcExtend`.
* Appendix (`\label{sect:appendix}`, `\label{eq:channel-prob}` and single-layer split):
  `evenHalf`, `oddHalf`, `absStepMatrix`, `absStepMatrixInv`, `absBlockProb_succ`,
  `absBlockProb_one`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Block transition probabilities and DMC bridge -/

/-- Block transition probability
$$W^{(m),\mathrm{ABS}+}(y_1^n \mid u_1^n) =
  \prod_{j=1}^{2^m} W\bigl(y_j \mid (u_1^n G_m^{\mathrm{ABS}+})_j\bigr)$$
of an $m$-layer ABS+ polar code over a binary-input channel $W : \mathbb{F}_2 \to \mathcal{Y}$. -/
def absBlockProb {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) : ℝ :=
  ∏ j : Fin (2 ^ m), W ((u ᵥ* absGeneratorMatrixAt layers m) j) (y j)

/-- Definitional unfolding of `absBlockProb`. -/
theorem absBlockProb_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    absBlockProb layers m W y u =
      ∏ j : Fin (2 ^ m), W ((u ᵥ* absGeneratorMatrixAt layers m) j) (y j) := by
  rfl

/-- Bridge from `absBlockProb` to `InformationTheory.dmcExtend` on a canonical
`InformationTheory.DiscreteChannel (ZMod 2) Y`. -/
theorem absBlockProb_eq_toReal_dmcExtend {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    absBlockProb layers m (fun x a ↦ (W x a).toReal) y u =
      (InformationTheory.dmcExtend (2 ^ m) W
        (u ᵥ* absGeneratorMatrixAt layers m) y).toReal := by
  rw [absBlockProb_def, InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

/-- Strict channel positivity implies strict positivity of `absBlockProb`. -/
theorem absBlockProb_pos {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x y, 0 < W x y)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    0 < absBlockProb layers m W y u :=
  Finset.prod_pos fun j _ ↦ hW _ (y j)

@[simp]
theorem absBlockProb_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ 0) → Y) (u : Fin (2 ^ 0) → ZMod 2) :
    absBlockProb layers 0 W y u = W (u 0) (y 0) := by
  simp [absBlockProb_def, absGeneratorMatrixAt_zero]

/-- Even-indexed entries `(x₀, x₂, ..., x_{2n-2})` of a vector of length `2 ^ (k + 1)`
(corresponding to 1-based odd positions $x_{1,o}^n$). -/
def evenHalf {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun j ↦ x ⟨2 * j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩

/-- Odd-indexed entries `(x₁, x₃, ..., x_{2n-1})` of a vector of length `2 ^ (k + 1)`
(corresponding to 1-based even positions $x_{1,e}^n$). -/
def oddHalf {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun j ↦ x ⟨2 * j.val + 1, by have := j.isLt; rw [Nat.pow_succ]; omega⟩

@[simp]
theorem evenHalf_apply {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) (j : Fin (2 ^ k)) :
    evenHalf x j = x ⟨2 * j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ := by
  rfl

theorem evenHalf_apply_mk {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) (j : Fin (2 ^ k))
    (hj : 2 * j.val < 2 ^ (k + 1)) :
    evenHalf x j = x ⟨2 * j.val, hj⟩ := by
  rfl

@[simp]
theorem oddHalf_apply {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) (j : Fin (2 ^ k)) :
    oddHalf x j = x ⟨2 * j.val + 1, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ := by
  rfl

theorem oddHalf_apply_mk {α : Type*} {k : ℕ} (x : Fin (2 ^ (k + 1)) → α) (j : Fin (2 ^ k))
    (hj : 2 * j.val + 1 < 2 ^ (k + 1)) :
    oddHalf x j = x ⟨2 * j.val + 1, hj⟩ := by
  rfl

/-! ### Single-layer step matrix and involution -/

/-- Single-layer ABS+ polarization step matrix
$Q_{k+1}^{\mathrm{ABS}+} (I_{2^k} \otimes F)$ of size $2^{k+1} \times 2^{k+1}$. -/
def absStepMatrix (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (ZMod 2) :=
  absPreTransform (layers (k + 1)) *
    kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel (Nat.pow_succ 2 k).symm

/-- Inverse single-layer ABS+ step matrix
$(I_{2^k} \otimes F) Q_{k+1}^{\mathrm{ABS}+}$ of size $2^{k+1} \times 2^{k+1}$. -/
def absStepMatrixInv (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (ZMod 2) :=
  kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
    arikanKernel (Nat.pow_succ 2 k).symm *
    absPreTransform (layers (k + 1))

/-- Definitional unfolding of `absStepMatrix`. -/
theorem absStepMatrix_def (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absStepMatrix layers k =
      absPreTransform (layers (k + 1)) *
        kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
          arikanKernel (Nat.pow_succ 2 k).symm := by
  rfl

/-- Definitional unfolding of `absStepMatrixInv`. -/
theorem absStepMatrixInv_def (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absStepMatrixInv layers k =
      kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 k).symm *
        absPreTransform (layers (k + 1)) := by
  rfl

private theorem vecMul_absPreTransform_invol {m : ℕ} (L : ABSLayerSpec m)
    (x : Fin (2 ^ m) → ZMod 2) :
    (x ᵥ* absPreTransform L) ᵥ* absPreTransform L = x := by
  ext j
  set y := x ᵥ* absPreTransform L
  have hy : ∀ r : Fin (2 ^ m), y r =
      if hs : r.val + 1 ∈ L.swapSet then
        x ⟨r.val + 1, (L.swap_mem_bounds _ hs).2⟩
      else if hs' : r.val ∈ L.swapSet then
        x ⟨r.val - 1, by have hb := L.swap_mem_bounds _ hs'; omega⟩
      else if ha : r.val + 1 ∈ L.addSet then
        x r + x ⟨r.val + 1, (L.add_mem_bounds _ ha).2⟩
      else x r := fun r ↦ vecMul_absPreTransform L x r
  rw [vecMul_absPreTransform L y j]
  by_cases hs : j.val + 1 ∈ L.swapSet
  · simp only [hs, ↓reduceDIte]
    let j1 : Fin (2 ^ m) := ⟨j.val + 1, (L.swap_mem_bounds _ hs).2⟩
    have hns : j1.val + 1 ∉ L.swapSet := by
      intro hmem
      have hsep := L.sep_four (L.mem_allSet.mpr (Or.inl hs))
        (L.mem_allSet.mpr (Or.inl hmem)) (by simp [j1])
      simp only [j1] at hsep
      omega
    have hs' : j1.val ∈ L.swapSet := by simpa [j1] using hs
    change y j1 = x j
    rw [hy j1]
    simp only [hns, hs', ↓reduceDIte]
    exact congrArg x (Fin.ext (by simp [j1]))
  · by_cases hs' : j.val ∈ L.swapSet
    · simp only [hs, hs', ↓reduceDIte]
      have hpos : 1 ≤ j.val := (L.swap_mem_bounds _ hs').1
      let jm : Fin (2 ^ m) := ⟨j.val - 1, by omega⟩
      have hsm : jm.val + 1 ∈ L.swapSet := by
        have : jm.val + 1 = j.val := by simp [jm]; omega
        rwa [this]
      change y jm = x j
      rw [hy jm]
      simp only [hsm, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp [jm]; omega))
    · by_cases ha : j.val + 1 ∈ L.addSet
      · simp only [hs, hs', ha, ↓reduceDIte]
        let j1 : Fin (2 ^ m) := ⟨j.val + 1, (L.add_mem_bounds _ ha).2⟩
        have hns1 : j1.val + 1 ∉ L.swapSet := by
          intro hmem
          have hsep := L.sep_four (L.mem_allSet.mpr (Or.inr ha))
            (L.mem_allSet.mpr (Or.inl hmem)) (by simp [j1])
          simp only [j1] at hsep
          omega
        have hns2 : j1.val ∉ L.swapSet := by
          have : j1.val = j.val + 1 := rfl
          rw [this]
          exact Finset.disjoint_right.mp L.disjoint_sets ha
        have hna : j1.val + 1 ∉ L.addSet := by
          intro hmem
          have hsep := L.sep_four (L.mem_allSet.mpr (Or.inr ha))
            (L.mem_allSet.mpr (Or.inr hmem)) (by simp [j1])
          simp only [j1] at hsep
          omega
        have hyj1 : y j1 = x j1 := by
          rw [hy j1]
          simp only [hns1, hns2, hna, ↓reduceDIte]
        change y j + y j1 = x j
        rw [hy j, hyj1]
        simp only [hs, hs', ha, ↓reduceDIte]
        have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
        exact h2 (x j) (x j1)
      · simp only [hs, hs', ha, ↓reduceDIte]
        rw [hy j]
        simp only [hs, hs', ha, ↓reduceDIte]

private theorem absPreTransform_sq {m : ℕ} (L : ABSLayerSpec m) :
    absPreTransform L * absPreTransform L = 1 := by
  ext i j
  have h := congrFun
    (vecMul_absPreTransform_invol L (fun r : Fin (2 ^ m) ↦ if r = i then (1 : ZMod 2) else 0)) j
  rw [Matrix.vecMul_vecMul] at h
  simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, eq_comm] using h

@[simp]
theorem absStepMatrix_mul_inv (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absStepMatrix layers k * absStepMatrixInv layers k = 1 := by
  have hprod : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
  rw [absStepMatrix_def, absStepMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (kroneckerRight _ arikanKernel hprod),
    kroneckerRight_mul_kroneckerRight, one_mul, arikanKernel_mul_self,
    kroneckerRight_one_one, one_mul, absPreTransform_sq]

@[simp]
theorem absStepMatrixInv_mul (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absStepMatrixInv layers k * absStepMatrix layers k = 1 := by
  have hprod : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
  rw [absStepMatrixInv_def, absStepMatrix_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (absPreTransform _), absPreTransform_sq, one_mul,
    kroneckerRight_mul_kroneckerRight, one_mul, arikanKernel_mul_self,
    kroneckerRight_one_one]

theorem vecMul_absStepMatrix_inv (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    (u ᵥ* absStepMatrix layers k) ᵥ* absStepMatrixInv layers k = u := by
  rw [Matrix.vecMul_vecMul, absStepMatrix_mul_inv, Matrix.vecMul_one]

theorem vecMul_absStepMatrixInv_step (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (w : Fin (2 ^ (k + 1)) → ZMod 2) :
    (w ᵥ* absStepMatrixInv layers k) ᵥ* absStepMatrix layers k = w := by
  rw [Matrix.vecMul_vecMul, absStepMatrixInv_mul, Matrix.vecMul_one]

private theorem vecMul_kroneckerRight_one_pair {k : ℕ}
    (G : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
    (h : 2 ^ k * 2 = 2 ^ (k + 1)) (w : Fin (2 ^ (k + 1)) → ZMod 2)
    (j : Fin (2 ^ k)) (b : Fin 2) (hjb : j.val * 2 + b.val < 2 ^ (k + 1)) :
    (w ᵥ* kroneckerRight G (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) h)
        ⟨j.val * 2 + b.val, hjb⟩ =
      if b = 0 then (evenHalf w ᵥ* G) j else (oddHalf w ᵥ* G) j := by
  rw [vecMul_kroneckerRight_one G h w j b hjb]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp only [↓reduceIte, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    exact congrArg w (Fin.ext (by simp; omega))
  · simp only [one_ne_zero, ↓reduceIte, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    exact congrArg w (Fin.ext (by simp; omega))

/-- Block transition probability at length $2^1 = 2$:
$W^{(1),\mathrm{ABS}+}(y_1, y_2 \mid u_1, u_2) = W(y_1 \mid u_1 + u_2) W(y_2 \mid u_2)$. -/
theorem absBlockProb_one {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ 1) → Y) (u : Fin (2 ^ 1) → ZMod 2) :
    absBlockProb layers 1 W y u = W (u 0 + u 1) (y 0) * W (u 1) (y 1) := by
  have hM : absGeneratorMatrixAt layers 1 =
      kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm :=
    absGeneratorMatrixAt_one layers
  have hsum2 : ∀ f : Fin (2 ^ 1) → ZMod 2, ∑ i : Fin (2 ^ 1), f i = f 0 + f 1 := by
    intro f
    rw [← (finCongr (by decide : 2 = 2 ^ 1)).sum_comp, Fin.sum_univ_two]
    rfl
  have hprod2 : ∀ g : Fin (2 ^ 1) → ℝ, ∏ j : Fin (2 ^ 1), g j = g 0 * g 1 := by
    intro g
    rw [← (finCongr (by decide : 2 = 2 ^ 1)).prod_comp, Fin.prod_univ_two]
    rfl
  have hw0 : (u ᵥ* absGeneratorMatrixAt layers 1) 0 = u 0 + u 1 := by
    rw [hM, Matrix.vecMul, dotProduct, hsum2]
    have hk0 : kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 0 = 1 := by
      simpa using kroneckerRight_apply (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 0 0 0 (by decide) (by decide)
    have hk1 : kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 1 0 = 1 := by
      simpa using kroneckerRight_apply (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 0 1 0 (by decide) (by decide)
    rw [hk0, hk1, mul_one, mul_one]
  have hw1 : (u ᵥ* absGeneratorMatrixAt layers 1) 1 = u 1 := by
    rw [hM, Matrix.vecMul, dotProduct, hsum2]
    have hk0 : kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 1 = 0 := by
      simpa using kroneckerRight_apply (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 0 0 1 (by decide) (by decide)
    have hk1 : kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 1 1 = 1 := by
      simpa using kroneckerRight_apply (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm 0 0 1 1 (by decide) (by decide)
    rw [hk0, hk1, mul_zero, mul_one, zero_add]
  rw [absBlockProb_def, hprod2, hw0, hw1]

/-- Recursive factorization of the $(k + 1)$-layer ABS+ block transition probability across
the leftmost polarization layer $Q_{k+1}^{\mathrm{ABS}+}(I_{2^k} \otimes F)$:
$$W^{(k+1),\mathrm{ABS}+}(y_1^{2n} \mid u_1^{2n}) =
  W^{(k),\mathrm{ABS}+}(y_{1,o}^{2n} \mid w_{1,o}^{2n}) \cdot
  W^{(k),\mathrm{ABS}+}(y_{1,e}^{2n} \mid w_{1,e}^{2n}),$$
where $w_1^{2n} = u_1^{2n} Q_{k+1}^{\mathrm{ABS}+}(I_{2^k} \otimes F)$. -/
theorem absBlockProb_succ {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ (k + 1)) → Y) (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    absBlockProb layers (k + 1) W y u =
      absBlockProb layers k W (evenHalf y) (evenHalf (u ᵥ* absStepMatrix layers k)) *
        absBlockProb layers k W (oddHalf y) (oddHalf (u ᵥ* absStepMatrix layers k)) := by
  have hprod : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) := finProdFinEquiv.trans (finCongr hprod)
  have he0 : ∀ j : Fin (2 ^ k),
      e (j, 0) = ⟨2 * j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ := by
    intro j; ext; simp [e, Nat.mul_comm]
  have he1 : ∀ j : Fin (2 ^ k),
      e (j, 1) = ⟨2 * j.val + 1, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ := by
    intro j; ext; simp [e, Nat.add_comm, Nat.mul_comm]
  simp only [absBlockProb_def]
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two, he0, he1]
  rw [Finset.prod_mul_distrib, absGeneratorMatrixAt_succ_eq_preTransform_mul layers k]
  change (∏ j : Fin (2 ^ k),
      W ((u ᵥ* (absStepMatrix layers k *
        kroneckerRight (absGeneratorMatrixAt layers k)
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) hprod))
        ⟨2 * j.val, _⟩) (y ⟨2 * j.val, _⟩)) *
    (∏ j : Fin (2 ^ k),
      W ((u ᵥ* (absStepMatrix layers k *
        kroneckerRight (absGeneratorMatrixAt layers k)
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) hprod))
        ⟨2 * j.val + 1, _⟩) (y ⟨2 * j.val + 1, _⟩)) = _
  rw [← Matrix.vecMul_vecMul]
  set w := u ᵥ* absStepMatrix layers k
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj0 : j.val * 2 + (0 : Fin 2).val < 2 ^ (k + 1) := by
      have := j.isLt; rw [Nat.pow_succ]; omega
    have hidx : (⟨2 * j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ :
        Fin (2 ^ (k + 1))) = ⟨j.val * 2 + (0 : Fin 2).val, hj0⟩ := by
      ext; simp; omega
    rw [hidx, vecMul_kroneckerRight_one_pair (absGeneratorMatrixAt layers k) hprod w j 0 hj0]
    simp only [evenHalf_apply, ↓reduceIte]
    exact congrArg (W _) (congrArg y (Fin.ext (by simp [Nat.mul_comm])))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : j.val * 2 + (1 : Fin 2).val < 2 ^ (k + 1) := by
      have := j.isLt; rw [Nat.pow_succ]; omega
    have hidx : (⟨2 * j.val + 1, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ :
        Fin (2 ^ (k + 1))) = ⟨j.val * 2 + (1 : Fin 2).val, hj1⟩ := by
      ext; simp; omega
    rw [hidx, vecMul_kroneckerRight_one_pair (absGeneratorMatrixAt layers k) hprod w j 1 hj1]
    simp only [oddHalf_apply, one_ne_zero, ↓reduceIte]
    exact congrArg (W _) (congrArg y (Fin.ext (by simp [Nat.mul_comm])))

end Papers.arxiv_2601_10808
