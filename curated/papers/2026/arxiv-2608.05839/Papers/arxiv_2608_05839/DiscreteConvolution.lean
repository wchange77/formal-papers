module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2608_05839.ZeroCenteredGrid

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Padding Modes, Discrete Convolution, and Convolutional Blocks

Formalization of the padding modes, discrete convolution, receptive-field localization example,
and multi-channel convolutional blocks from Section 2 ("Discrete U-Net") of Alexander Auras,
Martin Burger, Samira Kabri, Michael Moeller, and Michael Schopf-Kuester, *A neural operator view
on U-Nets for inverse imaging problems* (`arXiv:2608.05839v1`):

1. **Zero-padding and circular padding**: `zeroPadGrid` and `circPadGrid`.
2. **Discrete convolution**: `discConvZero` and `discConvCirc` over `[NonUnitalNonAssocSemiring R]`,
   including cyclic convolution bridges `toZModGrid_discConvCirc` and
   `toZModGrid_discConvCirc_self_eq_discreteConv` (`AddChar.discreteConv`).
3. **Receptive-field localization**: exact discrete-continuous sampling formulas for zero-padded
   compactly supported functions and $1$-periodic circular-padded functions, plus $O(m/n)$ decay.
4. **Multi-channel convolutional layers and blocks**: `multiChannelConvZero`,
   `multiChannelConvCirc`, `convBlockZero`, `convBlockBiasZero`, `convBlockCirc`,
   `convBlockBiasCirc`, constant-channel bias reduction (`Fin.snoc`), and `NeuralNetwork.relu`
   specializations.

## Main declarations

* `Papers.arxiv_2608_05839.zeroPadGrid`, `Papers.arxiv_2608_05839.circPadGrid`
* `Papers.arxiv_2608_05839.discConvZero`, `Papers.arxiv_2608_05839.discConvCirc`,
  `Papers.arxiv_2608_05839.toZModGrid_discConvCirc`,
  `Papers.arxiv_2608_05839.toZModGrid_discConvCirc_self_eq_discreteConv`
* `Papers.arxiv_2608_05839.discConvZero_sampleGrid_eq_of_support_subset`,
  `Papers.arxiv_2608_05839.discConvZero_sampleGrid_eq_of_continuous_support_closedOmega`,
  `Papers.arxiv_2608_05839.discConvCirc_sampleGrid_eq_of_periodic`,
  `Papers.arxiv_2608_05839.norm_gridPoint_le_of_mem_centeredBoxFinset`,
  `Papers.arxiv_2608_05839.tendsto_receptiveField_radius_zero`
* `Papers.arxiv_2608_05839.multiChannelConvZero`,
  `Papers.arxiv_2608_05839.multiChannelConvCirc`,
  `Papers.arxiv_2608_05839.convBlockZero`, `Papers.arxiv_2608_05839.convBlockBiasZero`,
  `Papers.arxiv_2608_05839.convBlockCirc`, `Papers.arxiv_2608_05839.convBlockBiasCirc`,
  `Papers.arxiv_2608_05839.convBlockBiasZero_eq_convBlockZero_snoc`,
  `Papers.arxiv_2608_05839.convBlockBiasCirc_eq_convBlockCirc_snoc`

## Source correspondence

* `main.tex` (Section 2):
  - `\eqref{aa_eq:discconvn}` and padding modes: `zeroPadGrid`, `circPadGrid`, `discConvZero`,
    `discConvCirc`.
  - `\label{aa_ex:localizingkernel}`: `discConvZero_sampleGrid_eq_of_support_subset`,
    `discConvZero_sampleGrid_eq_of_continuous_support_closedOmega`,
    `discConvCirc_sampleGrid_eq_of_periodic`, `norm_gridPoint_le_of_mem_centeredBoxFinset`,
    `tendsto_receptiveField_radius_zero`.
  - `\eqref{aa_eq:cnnconvlayer}` and bias reduction: `multiChannelConvZero`,
    `multiChannelConvCirc`, `convBlockZero`, `convBlockBiasZero`, `convBlockCirc`,
    `convBlockBiasCirc`, `convBlockBiasZero_eq_convBlockZero_snoc`,
    `convBlockBiasCirc_eq_convBlockCirc_snoc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_05839

/-! ### 1. Zero-Padding, Circular Padding, and Discrete Convolution -/

section PaddingAndConvolution

/-- Zero-padding of an integer-indexed array `u : (ℤ × ℤ) → α` outside `centeredBoxFinset n`. -/
def zeroPadGrid {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α) (j : ℤ × ℤ) : α :=
  if j ∈ centeredBoxFinset n then u j else 0
theorem zeroPadGrid_def {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α) :
    zeroPadGrid n u = fun j ↦ if j ∈ centeredBoxFinset n then u j else 0 := by rfl
@[simp, grind =] theorem zeroPadGrid_apply {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α)
    (j : ℤ × ℤ) : zeroPadGrid n u j = if j ∈ centeredBoxFinset n then u j else 0 := by rfl
theorem zeroPadGrid_of_mem {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) : zeroPadGrid n u j = u j := by
  simp only [zeroPadGrid_apply, hj, ↓reduceIte]
theorem zeroPadGrid_of_notMem {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α) {j : ℤ × ℤ}
    (hj : j ∉ centeredBoxFinset n) : zeroPadGrid n u j = 0 := by
  simp only [zeroPadGrid_apply, hj, ↓reduceIte]

@[simp] theorem zeroPadGrid_zero {α : Type*} [Zero α] (n : ℕ) :
    zeroPadGrid n (0 : (ℤ × ℤ) → α) = 0 := by ext j; simp

theorem zeroPadGrid_add {M : Type*} [AddZeroClass M] (n : ℕ) (u v : (ℤ × ℤ) → M) :
    zeroPadGrid n (u + v) = zeroPadGrid n u + zeroPadGrid n v := by
  ext j; by_cases hj : j ∈ centeredBoxFinset n <;> simp [hj]

theorem zeroPadGrid_smul {S α : Type*} [Zero α] [SMulZeroClass S α] (n : ℕ) (r : S)
    (u : (ℤ × ℤ) → α) : zeroPadGrid n (r • u) = r • zeroPadGrid n u := by
  ext j; by_cases hj : j ∈ centeredBoxFinset n <;> simp [hj]

@[simp] theorem zeroPadGrid_zeroPadGrid {α : Type*} [Zero α] (n : ℕ) (u : (ℤ × ℤ) → α) :
    zeroPadGrid n (zeroPadGrid n u) = zeroPadGrid n u := by
  ext j; by_cases hj : j ∈ centeredBoxFinset n <;> simp [hj]

theorem ofZModGrid_toZModGrid {α : Type*} [Zero α] (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) :
    ofZModGrid n (toZModGrid n u) = zeroPadGrid n u := by
  ext j; by_cases hj : j ∈ centeredBoxFinset n
  · rw [ofZModGrid_of_mem _ _ hj, toZModGrid_intCast_of_mem _ _ hj, zeroPadGrid_of_mem _ _ hj]
  · rw [ofZModGrid_of_notMem _ _ hj, zeroPadGrid_of_notMem _ _ hj]

@[simp] theorem toZModGrid_zeroPadGrid {α : Type*} [Zero α] (n : ℕ) [NeZero n]
    (u : (ℤ × ℤ) → α) : toZModGrid n (zeroPadGrid n u) = toZModGrid n u := by
  ext q; simp [centeredBoxEquivZMod_symm_mem n q]

/-- Circular (periodic) padding of `u : (ℤ × ℤ) → α` modulo `(n, n)` via `centeredEquivZMod n`.
-/
def circPadGrid {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) (j : ℤ × ℤ) : α :=
  u (((centeredEquivZMod n).symm (j.1 : ZMod n)).1, ((centeredEquivZMod n).symm (j.2 : ZMod n)).1)

theorem circPadGrid_def {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) :
    circPadGrid n u = fun j ↦
      u (((centeredEquivZMod n).symm (j.1 : ZMod n)).1,
        ((centeredEquivZMod n).symm (j.2 : ZMod n)).1) := by rfl

@[simp, grind =] theorem circPadGrid_apply {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α)
    (j : ℤ × ℤ) :
    circPadGrid n u j =
      u (((centeredEquivZMod n).symm (j.1 : ZMod n)).1,
        ((centeredEquivZMod n).symm (j.2 : ZMod n)).1) := by rfl

theorem circPadGrid_of_mem {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) : circPadGrid n u j = u j := by
  have hmem := (mem_centeredBoxFinset n j).mp hj
  rw [circPadGrid_apply, centeredEquivZMod_symm_intCast_eq_self hmem.1,
    centeredEquivZMod_symm_intCast_eq_self hmem.2]

/-- `(n, n)`-periodicity of `circPadGrid`. -/
theorem circPadGrid_periodic {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α)
    (j : ℤ × ℤ) (a b : ℤ) :
    circPadGrid n u (j.1 + a * n, j.2 + b * n) = circPadGrid n u j := by
  rw [circPadGrid_apply, circPadGrid_apply, centeredEquivZMod_symm_add_mul_period,
    centeredEquivZMod_symm_add_mul_period]

@[simp] theorem circPadGrid_zero {α : Type*} [Zero α] (n : ℕ) [NeZero n] :
    circPadGrid n (0 : (ℤ × ℤ) → α) = 0 := by rfl

theorem circPadGrid_add {M : Type*} [Add M] (n : ℕ) [NeZero n] (u v : (ℤ × ℤ) → M) :
    circPadGrid n (u + v) = circPadGrid n u + circPadGrid n v := by rfl

theorem circPadGrid_smul {S α : Type*} [SMul S α] (n : ℕ) [NeZero n] (r : S)
    (u : (ℤ × ℤ) → α) : circPadGrid n (r • u) = r • circPadGrid n u := by rfl

@[simp] theorem circPadGrid_circPadGrid {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) :
    circPadGrid n (circPadGrid n u) = circPadGrid n u := by
  ext j
  exact circPadGrid_of_mem n u ((mem_centeredBoxFinset n _).mpr
    ⟨centeredEquivZMod_symm_mem n (j.1 : ZMod n),
     centeredEquivZMod_symm_mem n (j.2 : ZMod n)⟩)

@[simp] theorem toZModGrid_circPadGrid {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) :
    toZModGrid n (circPadGrid n u) = toZModGrid n u := by
  ext q
  rw [toZModGrid_apply, circPadGrid_of_mem _ _ (centeredBoxEquivZMod_symm_mem n q),
    toZModGrid_apply]

theorem circPadGrid_eq_toZModGrid {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α)
    (j : ℤ × ℤ) :
    circPadGrid n u j = toZModGrid n u ((j.1 : ZMod n), (j.2 : ZMod n)) := by
  rw [circPadGrid_apply, toZModGrid_apply, centeredBoxEquivZMod_symm_eq]

section ConvolutionOps

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- Discrete convolution $\kappa * u$ of $\kappa$ on $[m]^2$ with $u$ on $[n]^2$ under
zero-padding (vanishing outside $[n]^2$). -/
def discConvZero (m n : ℕ) (κ u : (ℤ × ℤ) → R) (i : ℤ × ℤ) : R :=
  if i ∈ centeredBoxFinset n then ∑ j ∈ centeredBoxFinset m, κ j * zeroPadGrid n u (i - j) else 0
theorem discConvZero_def (m n : ℕ) (κ u : (ℤ × ℤ) → R) :
    discConvZero m n κ u = fun i ↦
      if i ∈ centeredBoxFinset n then
        ∑ j ∈ centeredBoxFinset m, κ j * zeroPadGrid n u (i - j)
      else 0 := by rfl
@[simp, grind =] theorem discConvZero_apply (m n : ℕ) (κ u : (ℤ × ℤ) → R) (i : ℤ × ℤ) :
    discConvZero m n κ u i =
      if i ∈ centeredBoxFinset n then
        ∑ j ∈ centeredBoxFinset m, κ j * zeroPadGrid n u (i - j)
      else 0 := by rfl
theorem discConvZero_of_mem (m n : ℕ) (κ u : (ℤ × ℤ) → R) {i : ℤ × ℤ}
    (hi : i ∈ centeredBoxFinset n) :
    discConvZero m n κ u i = ∑ j ∈ centeredBoxFinset m, κ j * zeroPadGrid n u (i - j) := by
  simp only [discConvZero_apply, hi, ↓reduceIte]
theorem discConvZero_of_notMem (m n : ℕ) (κ u : (ℤ × ℤ) → R) {i : ℤ × ℤ}
    (hi : i ∉ centeredBoxFinset n) : discConvZero m n κ u i = 0 := by
  simp only [discConvZero_apply, hi, ↓reduceIte]
@[simp] theorem zeroPadGrid_discConvZero (m n : ℕ) (κ u : (ℤ × ℤ) → R) :
    zeroPadGrid n (discConvZero m n κ u) = discConvZero m n κ u := by
  ext i; by_cases hi : i ∈ centeredBoxFinset n <;> simp [hi]
@[simp] theorem discConvZero_zero_left (m n : ℕ) (u : (ℤ × ℤ) → R) :
    discConvZero m n 0 u = 0 := by ext i; simp
@[simp] theorem discConvZero_zero_right (m n : ℕ) (κ : (ℤ × ℤ) → R) :
    discConvZero m n κ 0 = 0 := by ext i; simp
@[simp] theorem discConvZero_zero_kernel (n : ℕ) (κ u : (ℤ × ℤ) → R) :
    discConvZero 0 n κ u = 0 := by ext i; simp
@[simp] theorem discConvZero_zero_grid (m : ℕ) (κ u : (ℤ × ℤ) → R) :
    discConvZero m 0 κ u = 0 := by ext i; simp

theorem discConvZero_add_left (m n : ℕ) (κ₁ κ₂ u : (ℤ × ℤ) → R) :
    discConvZero m n (κ₁ + κ₂) u = discConvZero m n κ₁ u + discConvZero m n κ₂ u := by
  ext i; by_cases hi : i ∈ centeredBoxFinset n
  · simp only [Pi.add_apply, discConvZero_of_mem _ _ _ _ hi, add_mul, Finset.sum_add_distrib]
  · simp only [Pi.add_apply, discConvZero_of_notMem _ _ _ _ hi, add_zero]

theorem discConvZero_add_right (m n : ℕ) (κ u₁ u₂ : (ℤ × ℤ) → R) :
    discConvZero m n κ (u₁ + u₂) = discConvZero m n κ u₁ + discConvZero m n κ u₂ := by
  ext i; by_cases hi : i ∈ centeredBoxFinset n
  · simp only [Pi.add_apply, discConvZero_of_mem _ _ _ _ hi, zeroPadGrid_add, mul_add,
      Finset.sum_add_distrib]
  · simp only [Pi.add_apply, discConvZero_of_notMem _ _ _ _ hi, add_zero]

theorem discConvZero_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (m n : ℕ) (r : S) (κ u : (ℤ × ℤ) → R) :
    discConvZero m n (r • κ) u = r • discConvZero m n κ u := by
  ext i; by_cases hi : i ∈ centeredBoxFinset n
  · simp only [Pi.smul_apply, discConvZero_of_mem _ _ _ _ hi, smul_mul_assoc, Finset.smul_sum]
  · simp only [Pi.smul_apply, discConvZero_of_notMem _ _ _ _ hi, smul_zero]

theorem discConvZero_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (m n : ℕ) (r : S) (κ u : (ℤ × ℤ) → R) :
    discConvZero m n κ (r • u) = r • discConvZero m n κ u := by
  ext i; by_cases hi : i ∈ centeredBoxFinset n
  · simp only [Pi.smul_apply, discConvZero_of_mem _ _ _ _ hi, zeroPadGrid_smul, mul_smul_comm,
      Finset.smul_sum]
  · simp only [Pi.smul_apply, discConvZero_of_notMem _ _ _ _ hi, smul_zero]

/-- Discrete convolution $\kappa * u$ of $\kappa$ on $[m]^2$ with $u$ on $[n]^2$ under circular
(periodic) padding modulo $(n, n)$. -/
def discConvCirc (m n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R) (i : ℤ × ℤ) : R :=
  ∑ j ∈ centeredBoxFinset m, κ j * circPadGrid n u (i - j)
theorem discConvCirc_def (m n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R) :
    discConvCirc m n κ u =
      fun i ↦ ∑ j ∈ centeredBoxFinset m, κ j * circPadGrid n u (i - j) := by rfl
@[simp, grind =] theorem discConvCirc_apply (m n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R)
    (i : ℤ × ℤ) :
    discConvCirc m n κ u i = ∑ j ∈ centeredBoxFinset m, κ j * circPadGrid n u (i - j) := by rfl

/-- `(n, n)`-periodicity of `discConvCirc`. -/
theorem discConvCirc_periodic (m n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R) (i : ℤ × ℤ) (a b : ℤ) :
    discConvCirc m n κ u (i.1 + a * n, i.2 + b * n) = discConvCirc m n κ u i := by
  rw [discConvCirc_apply, discConvCirc_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (i.1 + a * n, i.2 + b * n) - j = ((i - j).1 + a * n, (i - j).2 + b * n) := by
    ext <;> simp <;> ring
  rw [hsub, circPadGrid_periodic]
@[simp] theorem discConvCirc_zero_left (m n : ℕ) [NeZero n] (u : (ℤ × ℤ) → R) :
    discConvCirc m n 0 u = 0 := by ext i; simp
@[simp] theorem discConvCirc_zero_right (m n : ℕ) [NeZero n] (κ : (ℤ × ℤ) → R) :
    discConvCirc m n κ 0 = 0 := by ext i; simp
@[simp] theorem discConvCirc_zero_kernel (n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R) :
    discConvCirc 0 n κ u = 0 := by ext i; simp

theorem discConvCirc_add_left (m n : ℕ) [NeZero n] (κ₁ κ₂ u : (ℤ × ℤ) → R) :
    discConvCirc m n (κ₁ + κ₂) u = discConvCirc m n κ₁ u + discConvCirc m n κ₂ u := by
  ext i; simp only [Pi.add_apply, discConvCirc_apply, add_mul, Finset.sum_add_distrib]

theorem discConvCirc_add_right (m n : ℕ) [NeZero n] (κ u₁ u₂ : (ℤ × ℤ) → R) :
    discConvCirc m n κ (u₁ + u₂) = discConvCirc m n κ u₁ + discConvCirc m n κ u₂ := by
  ext i
  simp only [Pi.add_apply, discConvCirc_apply, circPadGrid_add, mul_add, Finset.sum_add_distrib]

theorem discConvCirc_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (m n : ℕ) [NeZero n] (r : S) (κ u : (ℤ × ℤ) → R) :
    discConvCirc m n (r • κ) u = r • discConvCirc m n κ u := by
  ext i; simp only [Pi.smul_apply, discConvCirc_apply, smul_mul_assoc, Finset.smul_sum]

theorem discConvCirc_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (m n : ℕ) [NeZero n] (r : S) (κ u : (ℤ × ℤ) → R) :
    discConvCirc m n κ (r • u) = r • discConvCirc m n κ u := by
  ext i
  simp only [Pi.smul_apply, discConvCirc_apply, circPadGrid_smul, mul_smul_comm, Finset.smul_sum]

/-- When all shifted indices `i - j` (`j ∈ [m]^2`) remain inside `[n]^2`, zero-padded and
circular discrete convolutions agree at `i`. -/
theorem discConvZero_eq_discConvCirc_of_forall_sub_mem (m n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hsub : ∀ j ∈ centeredBoxFinset m, i - j ∈ centeredBoxFinset n) :
    discConvZero m n κ u i = discConvCirc m n κ u i := by
  rw [discConvZero_of_mem m n κ u hi, discConvCirc_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [zeroPadGrid_of_mem n u (hsub j hj), circPadGrid_of_mem n u (hsub j hj)]

/-- Bridge from `discConvCirc m n κ u` (`m ≤ n`) to cyclic convolution on `ZMod n × ZMod n`. -/
theorem discConvCirc_eq_sum_zmod {m n : ℕ} [NeZero n] (hmn : m ≤ n) (κ u : (ℤ × ℤ) → R)
    (i : ℤ × ℤ) :
    discConvCirc m n κ u i =
      ∑ q : ZMod n × ZMod n,
        toZModGrid n (zeroPadGrid m κ) q *
          toZModGrid n u (((i.1 : ZMod n), (i.2 : ZMod n)) - q) := by
  rw [discConvCirc_apply, sum_zmod_prod_eq_sum_centeredBoxFinset,
    ← Finset.sum_subset (centeredBoxFinset_mono hmn)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_n : j ∈ centeredBoxFinset n := centeredBoxFinset_mono hmn hj
    rw [toZModGrid_intCast_of_mem n (zeroPadGrid m κ) hj_n, zeroPadGrid_of_mem m κ hj,
      circPadGrid_eq_toZModGrid]
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; rfl
  · intro j hj_n hj_m
    rw [toZModGrid_intCast_of_mem n (zeroPadGrid m κ) hj_n, zeroPadGrid_of_notMem m κ hj_m,
      zero_mul]

/-- Same-size circular convolution `discConvCirc n n κ u` as cyclic convolution on
`ZMod n × ZMod n`. -/
theorem discConvCirc_self_eq_sum_zmod (n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R) (i : ℤ × ℤ) :
    discConvCirc n n κ u i =
      ∑ q : ZMod n × ZMod n,
        toZModGrid n κ q * toZModGrid n u (((i.1 : ZMod n), (i.2 : ZMod n)) - q) := by
  rw [discConvCirc_eq_sum_zmod (le_refl n) κ u i, toZModGrid_zeroPadGrid]

/-- Pullback of `discConvCirc m n κ u` (`m ≤ n`) along `(centeredBoxEquivZMod n).symm` equals
cyclic convolution on `ZMod n × ZMod n`. -/
theorem toZModGrid_discConvCirc {m n : ℕ} [NeZero n] (hmn : m ≤ n) (κ u : (ℤ × ℤ) → R)
    (p : ZMod n × ZMod n) :
    toZModGrid n (discConvCirc m n κ u) p =
      ∑ q : ZMod n × ZMod n, toZModGrid n (zeroPadGrid m κ) q * toZModGrid n u (p - q) := by
  rw [toZModGrid_apply, discConvCirc_eq_sum_zmod hmn κ u]
  simp only [centeredBoxEquivZMod_symm_fst, centeredBoxEquivZMod_symm_snd,
    intCast_centeredEquivZMod_symm_eq]

/-- Pullback of `discConvCirc n n κ u` along `(centeredBoxEquivZMod n).symm`. -/
theorem toZModGrid_discConvCirc_self (n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → R)
    (p : ZMod n × ZMod n) :
    toZModGrid n (discConvCirc n n κ u) p =
      ∑ q : ZMod n × ZMod n, toZModGrid n κ q * toZModGrid n u (p - q) := by
  rw [toZModGrid_discConvCirc (le_refl n), toZModGrid_zeroPadGrid]

end ConvolutionOps

/-- Bridge identifying complex circular convolution with `AddChar.discreteConv` on
`ZMod n × ZMod n`. -/
theorem toZModGrid_discConvCirc_self_eq_discreteConv (n : ℕ) [NeZero n]
    (κ u : (ℤ × ℤ) → ℂ) (p : ZMod n × ZMod n) :
    toZModGrid n (discConvCirc n n κ u) p =
      AddChar.discreteConv (toZModGrid n κ) (toZModGrid n u) p := by
  rw [toZModGrid_discConvCirc_self, AddChar.discreteConv_apply]

end PaddingAndConvolution

/-! ### 2. Example 1 (`aa_ex:localizingkernel`): Sampling and Receptive-Field Localization -/

section LocalizingKernelExample

/-- If `n > 0` and `Function.support u ⊆ omegaHalfOpenSet`, then `zeroPadGrid n (sampleGrid u n)`
agrees with `sampleGrid u n` everywhere. -/
theorem zeroPadGrid_sampleGrid_eq_of_support_subset {R : Type*} [Zero R] {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin 2) → R} (hsupp : Function.support u ⊆ omegaHalfOpenSet)
    (q : ℤ × ℤ) :
    zeroPadGrid n (sampleGrid u n) q = sampleGrid u n q := by
  by_cases hq : q ∈ centeredBoxFinset n
  · exact zeroPadGrid_of_mem n (sampleGrid u n) hq
  · rw [zeroPadGrid_of_notMem n (sampleGrid u n) hq, sampleGrid_apply]
    have hnot : gridPoint n q ∉ omegaHalfOpenSet := by rwa [gridPoint_mem_omegaHalfOpenSet_iff hn]
    by_contra hne
    exact hnot (hsupp (Function.mem_support.mpr (Ne.symm hne)))

/-- Zero-padded convolution of `sampleGrid u n` for a function supported in `[-0.5, 0.5)^2`
equals the exact continuous-point evaluation sum over `[m]^2`. -/
theorem discConvZero_sampleGrid_eq_of_support_subset {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} (hn : 0 < n) (m : ℕ) (κ : (ℤ × ℤ) → R)
    {u : EuclideanSpace ℝ (Fin 2) → R} (hsupp : Function.support u ⊆ omegaHalfOpenSet)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero m n κ (sampleGrid u n) i =
      ∑ j ∈ centeredBoxFinset m, κ j * u (gridPoint n (i - j)) := by
  rw [discConvZero_of_mem m n κ (sampleGrid u n) hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroPadGrid_sampleGrid_eq_of_support_subset hn hsupp, sampleGrid_apply]

/-- Specialization of `discConvZero_sampleGrid_eq_of_support_subset` to `Ω = (-0.5, 0.5)^2`. -/
theorem discConvZero_sampleGrid_eq_of_support_subset_omegaSet {R : Type*}
    [NonUnitalNonAssocSemiring R] {n : ℕ} (hn : 0 < n) (m : ℕ) (κ : (ℤ × ℤ) → R)
    {u : EuclideanSpace ℝ (Fin 2) → R} (hsupp : Function.support u ⊆ omegaSet)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero m n κ (sampleGrid u n) i =
      ∑ j ∈ centeredBoxFinset m, κ j * u (gridPoint n (i - j)) :=
  discConvZero_sampleGrid_eq_of_support_subset hn m κ
    (hsupp.trans omegaSet_subset_omegaHalfOpenSet) hi

/-- A continuous function supported in `[-0.5, 0.5]^2` vanishes on the boundary and hence has
support contained in `Ω = (-0.5, 0.5)^2`. -/
theorem support_subset_omegaSet_of_continuous_of_support_subset_closedOmegaSet {R : Type*} [Zero R]
    [TopologicalSpace R] [T1Space R] {u : EuclideanSpace ℝ (Fin 2) → R} (hcont : Continuous u)
    (hsupp : Function.support u ⊆ closedOmegaSet) :
    Function.support u ⊆ omegaSet := by
  have hopen : IsOpen (Function.support u) := by
    change IsOpen (u ⁻¹' ({(0 : R)}ᶜ))
    exact isClosed_singleton.isOpen_compl.preimage hcont
  rw [← interior_closedOmegaSet]
  exact interior_maximal hsupp hopen

/-- Zero-padded convolution identity for continuous functions supported in `[-0.5, 0.5]^2`
(Example 1, zero-padding case). -/
theorem discConvZero_sampleGrid_eq_of_continuous_support_closedOmega {R : Type*}
    [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [T1Space R] {n : ℕ} (hn : 0 < n)
    (m : ℕ) (κ : (ℤ × ℤ) → R) {u : EuclideanSpace ℝ (Fin 2) → R} (hcont : Continuous u)
    (hsupp : Function.support u ⊆ closedOmegaSet) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero m n κ (sampleGrid u n) i =
      ∑ j ∈ centeredBoxFinset m, κ j * u (gridPoint n (i - j)) :=
  discConvZero_sampleGrid_eq_of_support_subset_omegaSet hn m κ
    (support_subset_omegaSet_of_continuous_of_support_subset_closedOmegaSet hcont hsupp) hi

/-- For a `1`-periodic function `u` on `ℝ^2`, circular padding of `sampleGrid u n` recovers
`sampleGrid u n` at every grid index `q : ℤ × ℤ`. -/
theorem circPadGrid_sampleGrid_eq_of_periodic {α : Type*} {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin 2) → α}
    (hu : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ z : ℤ × ℤ,
      u (x + WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]) = u x)
    (q : ℤ × ℤ) :
    circPadGrid n (sampleGrid u n) q = sampleGrid u n q := by
  rw [circPadGrid_apply, sampleGrid_apply, sampleGrid_apply]
  obtain ⟨k₁, hk₁⟩ := exists_mul_period_eq_centeredEquivZMod_symm n q.1
  obtain ⟨k₂, hk₂⟩ := exists_mul_period_eq_centeredEquivZMod_symm n q.2
  rw [hk₁, hk₂, gridPoint_add_mul_period (NeZero.ne n) q (k₁, k₂)]
  exact hu (gridPoint n q) (k₁, k₂)

/-- Circular-padded convolution of `sampleGrid u n` for a `1`-periodic function equals the exact
continuous-point evaluation sum over `[m]^2` (Example 1, circular-padding case). -/
theorem discConvCirc_sampleGrid_eq_of_periodic {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    [NeZero n] (m : ℕ) (κ : (ℤ × ℤ) → R) {u : EuclideanSpace ℝ (Fin 2) → R}
    (hu : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ z : ℤ × ℤ,
      u (x + WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]) = u x)
    (i : ℤ × ℤ) :
    discConvCirc m n κ (sampleGrid u n) i =
      ∑ j ∈ centeredBoxFinset m, κ j * u (gridPoint n (i - j)) := by
  rw [discConvCirc_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circPadGrid_sampleGrid_eq_of_periodic hu, sampleGrid_apply]

/-- Every kernel offset `j ∈ centeredBoxFinset m` at resolution `n > 0` maps into
`[-m / (2 * n), m / (2 * n))^2`. -/
theorem gridPoint_mem_Ico_of_mem_centeredBoxFinset {m n : ℕ} (hn : 0 < n) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) :
    gridPoint n j 0 ∈ Set.Ico (-(m : ℝ) / (2 * n)) ((m : ℝ) / (2 * n)) ∧
      gridPoint n j 1 ∈ Set.Ico (-(m : ℝ) / (2 * n)) ((m : ℝ) / (2 * n)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hj
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmem := (mem_centeredBoxFinset m j).mp hj
    have hstep : ∀ a : ℤ, (-1 / 2 : ℝ) ≤ (a : ℝ) / m ∧ (a : ℝ) / m < 1 / 2 →
        (a : ℝ) / n ∈ Set.Ico (-(m : ℝ) / (2 * n)) ((m : ℝ) / (2 * n)) := by
      intro a ⟨hlo, hhi⟩
      have hscale : (a : ℝ) / n = ((a : ℝ) / m) * ((m : ℝ) / n) := by field_simp
      rw [hscale]
      have hpos : 0 < (m : ℝ) / n := div_pos hmR hnR
      refine ⟨?_, ?_⟩
      · calc -(m : ℝ) / (2 * n) = (-1 / 2 : ℝ) * ((m : ℝ) / n) := by ring
          _ ≤ ((a : ℝ) / m) * ((m : ℝ) / n) := mul_le_mul_of_nonneg_right hlo hpos.le
      · calc ((a : ℝ) / m) * ((m : ℝ) / n) < (1 / 2 : ℝ) * ((m : ℝ) / n) :=
            mul_lt_mul_of_pos_right hhi hpos
          _ = (m : ℝ) / (2 * n) := by ring
    simp only [gridPoint_apply_zero, gridPoint_apply_one]
    exact ⟨hstep j.1 ((mem_centeredIndexFinset_iff_div_mem_Ico hm).mp hmem.1),
      hstep j.2 ((mem_centeredIndexFinset_iff_div_mem_Ico hm).mp hmem.2)⟩

/-- Coordinatewise bound `|gridPoint n j k| ≤ m / (2 * n)` for `j ∈ centeredBoxFinset m`. -/
theorem abs_gridPoint_le_of_mem_centeredBoxFinset {m n : ℕ} {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) :
    |gridPoint n j 0| ≤ (m : ℝ) / (2 * n) ∧ |gridPoint n j 1| ≤ (m : ℝ) / (2 * n) := by
  have hmem := (mem_centeredBoxFinset m j).mp hj
  have hcoord : ∀ a : ℤ, a ∈ centeredIndexFinset m → |(a : ℝ) / n| ≤ (m : ℝ) / (2 * n) := by
    intro a ha
    by_cases hn : n = 0
    · subst hn; simp
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [abs_div, Nat.abs_cast, show (m : ℝ) / (2 * (n : ℝ)) = ((m : ℝ) / 2) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (abs_cast_le_half_of_mem_centeredIndexFinset ha) hnR.le
  simp only [gridPoint_apply_zero, gridPoint_apply_one]
  exact ⟨hcoord j.1 hmem.1, hcoord j.2 hmem.2⟩

/-- Euclidean receptive-field radius bound `‖gridPoint n j‖ ≤ √2 * (m / (2 * n))`. -/
theorem norm_gridPoint_le_of_mem_centeredBoxFinset {m n : ℕ} {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) :
    ‖gridPoint n j‖ ≤ Real.sqrt 2 * ((m : ℝ) / (2 * n)) := by
  have hcoords := abs_gridPoint_le_of_mem_centeredBoxFinset (n := n) hj
  simp only [gridPoint_apply_zero, gridPoint_apply_one] at hcoords
  have hr : 0 ≤ (m : ℝ) / (2 * n) := by positivity
  have hsq : ‖gridPoint n j‖ ^ 2 ≤ (Real.sqrt 2 * ((m : ℝ) / (2 * n))) ^ 2 := by
    rw [norm_sq_gridPoint, mul_pow, Real.sq_sqrt (by norm_num)]
    have h0 : ((j.1 : ℝ) / n) ^ 2 ≤ ((m : ℝ) / (2 * n)) ^ 2 := by
      rw [← sq_abs ((j.1 : ℝ) / n)]; exact pow_le_pow_left₀ (abs_nonneg _) hcoords.1 2
    have h1 : ((j.2 : ℝ) / n) ^ 2 ≤ ((m : ℝ) / (2 * n)) ^ 2 := by
      rw [← sq_abs ((j.2 : ℝ) / n)]; exact pow_le_pow_left₀ (abs_nonneg _) hcoords.2 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hr)

/-- Spatial distance from `gridPoint n i` to `gridPoint n (i - j)` is at most `√2 * (m / (2 * n))`.
-/
theorem dist_gridPoint_sub_le_of_mem_centeredBoxFinset {m n : ℕ} (i : ℤ × ℤ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) :
    dist (gridPoint n i) (gridPoint n (i - j)) ≤ Real.sqrt 2 * ((m : ℝ) / (2 * n)) := by
  rw [dist_eq_norm, gridPoint_sub, sub_sub_cancel]
  exact norm_gridPoint_le_of_mem_centeredBoxFinset hj

/-- The receptive field radius bound `√2 * (m / (2 * n))` tends to `0` as `n → ∞`. -/
theorem tendsto_receptiveField_radius_zero (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt 2 * ((m : ℝ) / (2 * n))) Filter.atTop (nhds 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat ((Real.sqrt 2 * (m : ℝ)) / 2)).congr fun n ↦ by ring

/-- Uniform shrinking of the receptive field as `n → ∞`. -/
theorem exists_receptiveField_norm_lt (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j ∈ centeredBoxFinset m, ‖gridPoint n j‖ < ε := by
  have ht := (tendsto_receptiveField_radius_zero m).eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at ht
  obtain ⟨N, hN⟩ := ht
  exact ⟨N, fun n hn j hj ↦
    lt_of_le_of_lt (norm_gridPoint_le_of_mem_centeredBoxFinset hj) (hN n hn)⟩

end LocalizingKernelExample

/-! ### 3. Multi-Channel Convolutional Layers and Blocks -/

section MultiChannelLayers

section SemiringLayers

variable {R : Type*} [NonUnitalNonAssocSemiring R] {cOut cIn : ℕ}

/-- Multi-channel discrete convolution layer with zero-padding:
`((κ * u)_c)_i = ∑ d : Fin cIn, discConvZero m n (κ c d) (u d) i`. -/
def multiChannelConvZero (m n : ℕ) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ ∑ d : Fin cIn, discConvZero m n (κ c d) (u d) i
theorem multiChannelConvZero_def (m n : ℕ) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvZero m n κ u =
      fun c i ↦ ∑ d : Fin cIn, discConvZero m n (κ c d) (u d) i := by rfl
@[simp, grind =] theorem multiChannelConvZero_apply (m n : ℕ)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) :
    multiChannelConvZero m n κ u c i = ∑ d : Fin cIn, discConvZero m n (κ c d) (u d) i := by rfl
theorem multiChannelConvZero_of_notMem (m n : ℕ) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) (c : Fin cOut) {i : ℤ × ℤ} (hi : i ∉ centeredBoxFinset n) :
    multiChannelConvZero m n κ u c i = 0 := by simp [hi]
theorem multiChannelConvZero_add_left (m n : ℕ) (κ₁ κ₂ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvZero m n (κ₁ + κ₂) u =
      multiChannelConvZero m n κ₁ u + multiChannelConvZero m n κ₂ u := by
  ext c i
  simp only [Pi.add_apply, multiChannelConvZero_apply, discConvZero_add_left,
    Finset.sum_add_distrib]
theorem multiChannelConvZero_add_right (m n : ℕ) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u₁ u₂ : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvZero m n κ (u₁ + u₂) =
      multiChannelConvZero m n κ u₁ + multiChannelConvZero m n κ u₂ := by
  ext c i
  simp only [Pi.add_apply, multiChannelConvZero_apply, discConvZero_add_right,
    Finset.sum_add_distrib]
theorem multiChannelConvZero_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (m n : ℕ) (r : S) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvZero m n (r • κ) u = r • multiChannelConvZero m n κ u := by
  ext c i
  simp only [Pi.smul_apply, multiChannelConvZero_apply, discConvZero_smul_left, Finset.smul_sum]
theorem multiChannelConvZero_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (m n : ℕ) (r : S) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvZero m n κ (r • u) = r • multiChannelConvZero m n κ u := by
  ext c i
  simp only [Pi.smul_apply, multiChannelConvZero_apply, discConvZero_smul_right, Finset.smul_sum]

/-- Multi-channel discrete convolution layer with circular padding:
`((κ * u)_c)_i = ∑ d : Fin cIn, discConvCirc m n (κ c d) (u d) i`. -/
def multiChannelConvCirc (m n : ℕ) [NeZero n] (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ ∑ d : Fin cIn, discConvCirc m n (κ c d) (u d) i
theorem multiChannelConvCirc_def (m n : ℕ) [NeZero n] (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvCirc m n κ u =
      fun c i ↦ ∑ d : Fin cIn, discConvCirc m n (κ c d) (u d) i := by rfl
@[simp, grind =] theorem multiChannelConvCirc_apply (m n : ℕ) [NeZero n]
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) :
    multiChannelConvCirc m n κ u c i = ∑ d : Fin cIn, discConvCirc m n (κ c d) (u d) i := by rfl
theorem multiChannelConvCirc_periodic (m n : ℕ) [NeZero n]
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) (a b : ℤ) :
    multiChannelConvCirc m n κ u c (i.1 + a * n, i.2 + b * n) =
      multiChannelConvCirc m n κ u c i := by
  simp only [multiChannelConvCirc_apply, discConvCirc_periodic]
theorem multiChannelConvCirc_add_left (m n : ℕ) [NeZero n]
    (κ₁ κ₂ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvCirc m n (κ₁ + κ₂) u =
      multiChannelConvCirc m n κ₁ u + multiChannelConvCirc m n κ₂ u := by
  ext c i
  simp only [Pi.add_apply, multiChannelConvCirc_apply, discConvCirc_add_left,
    Finset.sum_add_distrib]
theorem multiChannelConvCirc_add_right (m n : ℕ) [NeZero n]
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u₁ u₂ : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvCirc m n κ (u₁ + u₂) =
      multiChannelConvCirc m n κ u₁ + multiChannelConvCirc m n κ u₂ := by
  ext c i
  simp only [Pi.add_apply, multiChannelConvCirc_apply, discConvCirc_add_right,
    Finset.sum_add_distrib]
theorem multiChannelConvCirc_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (m n : ℕ) [NeZero n] (r : S) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvCirc m n (r • κ) u = r • multiChannelConvCirc m n κ u := by
  ext c i
  simp only [Pi.smul_apply, multiChannelConvCirc_apply, discConvCirc_smul_left, Finset.smul_sum]
theorem multiChannelConvCirc_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (m n : ℕ) [NeZero n] (r : S) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    multiChannelConvCirc m n κ (r • u) = r • multiChannelConvCirc m n κ u := by
  ext c i
  simp only [Pi.smul_apply, multiChannelConvCirc_apply, discConvCirc_smul_right, Finset.smul_sum]

/-- Simple zero-padded convolutional block $C_\kappa(u) := \sigma(\kappa * u)$ on `[n]^2`. -/
def convBlockZero (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i) else 0
theorem convBlockZero_def (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockZero m n σ κ u =
      fun c i ↦ if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i) else 0 := by
  rfl
@[simp, grind =] theorem convBlockZero_apply (m n : ℕ) (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) :
    convBlockZero m n σ κ u c i =
      if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i) else 0 := by rfl
theorem convBlockZero_of_mem (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) (c : Fin cOut) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    convBlockZero m n σ κ u c i = σ (multiChannelConvZero m n κ u c i) := by
  simp only [convBlockZero_apply, hi, ↓reduceIte]
theorem convBlockZero_of_notMem (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) (c : Fin cOut) {i : ℤ × ℤ} (hi : i ∉ centeredBoxFinset n) :
    convBlockZero m n σ κ u c i = 0 := by
  simp only [convBlockZero_apply, hi, ↓reduceIte]

/-- Zero-padded convolutional block with bias $C_{\kappa, b}(u) := \sigma(\kappa * u + b)$ on
`[n]^2`. -/
def convBlockBiasZero (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i + b c) else 0
theorem convBlockBiasZero_def (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasZero m n σ κ b u = fun c i ↦
      if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i + b c) else 0 := by rfl
@[simp, grind =] theorem convBlockBiasZero_apply (m n : ℕ) (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) :
    convBlockBiasZero m n σ κ b u c i =
      if i ∈ centeredBoxFinset n then σ (multiChannelConvZero m n κ u c i + b c) else 0 := by rfl
theorem convBlockBiasZero_of_mem (m n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) (c : Fin cOut) {i : ℤ × ℤ}
    (hi : i ∈ centeredBoxFinset n) :
    convBlockBiasZero m n σ κ b u c i = σ (multiChannelConvZero m n κ u c i + b c) := by
  simp only [convBlockBiasZero_apply, hi, ↓reduceIte]
theorem convBlockBiasZero_of_notMem (m n : ℕ) (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) {i : ℤ × ℤ} (hi : i ∉ centeredBoxFinset n) :
    convBlockBiasZero m n σ κ b u c i = 0 := by
  simp only [convBlockBiasZero_apply, hi, ↓reduceIte]
@[simp] theorem convBlockBiasZero_zero_bias (m n : ℕ) (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasZero m n σ κ 0 u = convBlockZero m n σ κ u := by ext c i; simp

/-- Simple circular-padded convolutional block $C_\kappa(u) := \sigma(\kappa * u)$. -/
def convBlockCirc (m n : ℕ) [NeZero n] (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ σ (multiChannelConvCirc m n κ u c i)
theorem convBlockCirc_def (m n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockCirc m n σ κ u = fun c i ↦ σ (multiChannelConvCirc m n κ u c i) := by rfl
@[simp, grind =] theorem convBlockCirc_apply (m n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) (c : Fin cOut)
    (i : ℤ × ℤ) :
    convBlockCirc m n σ κ u c i = σ (multiChannelConvCirc m n κ u c i) := by rfl

/-- Circular-padded convolutional block with bias $C_{\kappa, b}(u) := \sigma(\kappa * u + b)$. -/
def convBlockBiasCirc (m n : ℕ) [NeZero n] (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) : Fin cOut → (ℤ × ℤ) → R :=
  fun c i ↦ σ (multiChannelConvCirc m n κ u c i + b c)
theorem convBlockBiasCirc_def (m n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasCirc m n σ κ b u = fun c i ↦ σ (multiChannelConvCirc m n κ u c i + b c) := by rfl
@[simp, grind =] theorem convBlockBiasCirc_apply (m n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R)
    (c : Fin cOut) (i : ℤ × ℤ) :
    convBlockBiasCirc m n σ κ b u c i = σ (multiChannelConvCirc m n κ u c i + b c) := by rfl
@[simp] theorem convBlockBiasCirc_zero_bias (m n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasCirc m n σ κ 0 u = convBlockCirc m n σ κ u := by ext c i; simp

end SemiringLayers

/-- Constant-channel bias reduction for zero-padded convolutional blocks: for `0 < m`, any biased
block `convBlockBiasZero m n σ κ b u` equals `convBlockZero m n σ κ' u'` with a constant-`1`
appended input channel and `(0, 0)`-impulse bias kernel. -/
theorem convBlockBiasZero_eq_convBlockZero_snoc {R : Type*} [NonAssocSemiring R] {cOut cIn : ℕ}
    {m : ℕ} (hm : 0 < m) (n : ℕ) (σ : R → R) (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R)
    (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasZero m n σ κ b u =
      convBlockZero m n σ
        (fun c ↦ Fin.snoc (κ c) (fun j ↦ if j = (0, 0) then b c else 0))
        (Fin.snoc u (fun _ ↦ 1)) := by
  ext c i
  by_cases hi : i ∈ centeredBoxFinset n
  · rw [convBlockBiasZero_of_mem m n σ κ b u c hi, convBlockZero_of_mem m n σ _ _ c hi]
    conv_rhs => rw [multiChannelConvZero_apply, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hlast :
        discConvZero m n (fun j ↦ if j = (0, 0) then b c else 0) (fun _ ↦ (1 : R)) i = b c := by
      rw [discConvZero_of_mem _ _ _ _ hi]
      have hterm : ∀ j ∈ centeredBoxFinset m,
          (if j = (0, 0) then b c else 0) * zeroPadGrid n (fun _ ↦ (1 : R)) (i - j) =
            if j = (0, 0) then b c else 0 := by
        intro j _
        by_cases hj0 : j = (0, 0)
        · subst hj0
          rw [show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _),
            zeroPadGrid_of_mem n _ hi, mul_one]
        · simp only [hj0, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [zero_mem_centeredBoxFinset hm, ↓reduceIte]
    rw [hlast]; rfl
  · simp [hi]

/-- Constant-channel bias reduction for circular-padded convolutional blocks: for `0 < m`, any
biased block `convBlockBiasCirc m n σ κ b u` equals `convBlockCirc m n σ κ' u'` with a
constant-`1` appended input channel and `(0, 0)`-impulse bias kernel. -/
theorem convBlockBiasCirc_eq_convBlockCirc_snoc {R : Type*} [NonAssocSemiring R] {cOut cIn : ℕ}
    {m : ℕ} (hm : 0 < m) (n : ℕ) [NeZero n] (σ : R → R)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → R) (b : Fin cOut → R) (u : Fin cIn → (ℤ × ℤ) → R) :
    convBlockBiasCirc m n σ κ b u =
      convBlockCirc m n σ
        (fun c ↦ Fin.snoc (κ c) (fun j ↦ if j = (0, 0) then b c else 0))
        (Fin.snoc u (fun _ ↦ 1)) := by
  ext c i
  rw [convBlockBiasCirc_apply, convBlockCirc_apply]
  conv_rhs => rw [multiChannelConvCirc_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hlast :
      discConvCirc m n (fun j ↦ if j = (0, 0) then b c else 0) (fun _ ↦ (1 : R)) i = b c := by
    rw [discConvCirc_apply]
    have hterm : ∀ j ∈ centeredBoxFinset m,
        (if j = (0, 0) then b c else 0) * circPadGrid n (fun _ ↦ (1 : R)) (i - j) =
          if j = (0, 0) then b c else 0 := by
      intro j _
      by_cases hj0 : j = (0, 0)
      · subst hj0; simp [circPadGrid_apply]
      · simp [hj0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [zero_mem_centeredBoxFinset hm, ↓reduceIte]
  rw [hlast]; rfl

/-- Nonnegativity of `ReLU`-activated zero-padded convolutional blocks (`NeuralNetwork.relu`). -/
theorem convBlockZero_relu_nonneg {cOut cIn : ℕ} (m n : ℕ)
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → ℝ) (u : Fin cIn → (ℤ × ℤ) → ℝ)
    (c : Fin cOut) (i : ℤ × ℤ) :
    0 ≤ convBlockZero m n NeuralNetwork.relu κ u c i := by
  by_cases hi : i ∈ centeredBoxFinset n
  · rw [convBlockZero_of_mem m n NeuralNetwork.relu κ u c hi]
    exact NeuralNetwork.relu_nonneg _
  · rw [convBlockZero_of_notMem m n NeuralNetwork.relu κ u c hi]

/-- Nonnegativity of `ReLU`-activated circular-padded convolutional blocks (`NeuralNetwork.relu`).
-/
theorem convBlockCirc_relu_nonneg {cOut cIn : ℕ} (m n : ℕ) [NeZero n]
    (κ : Fin cOut → Fin cIn → (ℤ × ℤ) → ℝ) (u : Fin cIn → (ℤ × ℤ) → ℝ)
    (c : Fin cOut) (i : ℤ × ℤ) :
    0 ≤ convBlockCirc m n NeuralNetwork.relu κ u c i := by
  rw [convBlockCirc_apply]
  exact NeuralNetwork.relu_nonneg _

end MultiChannelLayers

end Papers.arxiv_2608_05839
