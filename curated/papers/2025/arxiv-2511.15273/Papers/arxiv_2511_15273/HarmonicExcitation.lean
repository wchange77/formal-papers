module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "RLS Framework with
   Segmentation of the Forgetting Profile and Low Rank Updates", arXiv:2511.15273,
   https://arxiv.org/abs/2511.15273, DOI: https://doi.org/10.5120/ijca2025925940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum

/-!
# Multi-Harmonic Regressor and Sliding-Window Persistence of Excitation

Formalization of the multi-harmonic regressor $\varphi_k = [1, \cos(q_0 k), \sin(q_0 k), \dots,
\cos(q_h k), \sin(q_h k)]^{\mathsf{T}}$ from Section `\label{reclr}` of *RLS Framework with
Segmentation of the Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`) and persistence
of excitation on finite sliding windows.

Whenever the fundamental and harmonic frequencies $q_0, \dots, q_h \in (0, \pi)$ are pairwise
distinct, the complex exponentials $\{1, e^{\pm i q_0}, \dots, e^{\pm i q_h}\}$ are pairwise
distinct. Invertibility of the $(2h + 3) \times (2h + 3)$ Vandermonde matrix forces any real
trigonometric polynomial vanishing on $2h + 3$ consecutive integer instants to vanish
identically, making every positively weighted sliding-window information matrix of size
$w \ge 2h + 3$ symmetric positive definite.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `harmonicDim`, `harmonicConstIdx`, `harmonicCosIdx`, `harmonicSinIdx`: dimension $2h + 3$ and
  coordinate indexing of the multi-harmonic regressor.
* `harmonicRegressor`, `harmonicRegressor_dotProduct`, `harmonicRegressor_dotProduct_self`:
  multi-harmonic regressor vector $\varphi_k$, inner-product expansion, and squared Euclidean
  norm $\varphi_k^{\mathsf{T}} \varphi_k = h + 2$.
* `firstHarmonicRegressor`, `firstHarmonicRegressor_dotProduct`,
  `firstHarmonicRegressor_dotProduct_self`: truncated first-harmonic regressor
  $\tilde{\varphi}_k = [1, \cos(q_0 k), \sin(q_0 k), 0, \dots, 0]^{\mathsf{T}}$, coordinate
  lemmas, inner-product expansion, and squared norm $\tilde{\varphi}_k^{\mathsf{T}}
  \tilde{\varphi}_k = 2$.
* `trig_eq_zero_on_consecutive_imp_zero`: linear independence of the harmonic basis over any
  $2h + 3$ consecutive integers for pairwise distinct frequencies in $(0, \pi)$.
* `harmonicRegressor_window_injective`, `posDef_weighted_harmonicGram`,
  `isUnit_weighted_harmonicGram`: positive definiteness and invertibility of any strictly
  positively weighted sliding-window harmonic Gram matrix for $w \ge 2h + 3$.
* `harmonicExcitation_fin_one_witness`, `harmonicExcitation_aliasing_counterexample`,
  `annualHarmonicFreqs`: concrete `Fin 5` two-frequency excitation witness ($w = 6, h = 1$),
  frequency-boundary aliasing sharpness counterexample, and 17-harmonic annual frequency model
  ($h = 16$, dimension $35$).

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`):
* Eq. `\label{yk}`, `\label{yhat}`, Eq. (line 324): `Papers.«arxiv-2511.15273».harmonicRegressor`,
  `Papers.«arxiv-2511.15273».harmonicRegressor_dotProduct`,
  `Papers.«arxiv-2511.15273».harmonicRegressor_dotProduct_self`.
* Section `\label{reclr}` (line 350–351, full-rank information matrix assumption):
  `Papers.«arxiv-2511.15273».harmonicRegressor_window_injective`,
  `Papers.«arxiv-2511.15273».posDef_weighted_harmonicGram`,
  `Papers.«arxiv-2511.15273».isUnit_weighted_harmonicGram`.
* Section `\label{int}` (line 389, annual harmonic model $h = 16$):
  `Papers.«arxiv-2511.15273».annualHarmonicFreqs`,
  `Papers.«arxiv-2511.15273».annualHarmonicFreqs_injective`,
  `Papers.«arxiv-2511.15273».annualHarmonicFreqs_mem_Ioo`.
-/

public section

namespace Papers.arxiv_2511_15273

open scoped Matrix

/-! ### Harmonic Regressor Dimension, Indexing, and Dot-Product Expansion -/

section HarmonicDefs

/-- Ambient parameter dimension $2h + 3$ of the harmonic regressor with constant bias term plus
$h + 1$ cosine/sine pairs. -/
abbrev harmonicDim (h : ℕ) : ℕ := 2 * h + 3

lemma harmonicDim_eq (h : ℕ) : harmonicDim h = 2 * h + 3 := rfl

lemma harmonicIdx_half_lt {h k : ℕ} (hk : k < harmonicDim h) :
    (k - 1) / 2 < h + 1 := by
  dsimp only [harmonicDim] at hk
  omega

/-- Index `0` corresponding to the constant bias term `1` in `harmonicRegressor`. -/
def harmonicConstIdx (h : ℕ) : Fin (harmonicDim h) := ⟨0, by rw [harmonicDim_eq]; omega⟩

/-- Index $2r + 1$ corresponding to $\cos(q_r k)$ for harmonic $r \in \mathrm{Fin}(h + 1)$. -/
def harmonicCosIdx {h : ℕ} (r : Fin (h + 1)) : Fin (harmonicDim h) :=
  ⟨2 * r.val + 1, by rw [harmonicDim_eq]; omega⟩

/-- Index $2r + 2$ corresponding to $\sin(q_r k)$ for harmonic $r \in \mathrm{Fin}(h + 1)$. -/
def harmonicSinIdx {h : ℕ} (r : Fin (h + 1)) : Fin (harmonicDim h) :=
  ⟨2 * r.val + 2, by rw [harmonicDim_eq]; omega⟩

lemma harmonicConstIdx_val (h : ℕ) : (harmonicConstIdx h).val = 0 := by
  unfold harmonicConstIdx; rfl

lemma harmonicCosIdx_val {h : ℕ} (r : Fin (h + 1)) : (harmonicCosIdx r).val = 2 * r.val + 1 := by
  unfold harmonicCosIdx; rfl

lemma harmonicSinIdx_val {h : ℕ} (r : Fin (h + 1)) : (harmonicSinIdx r).val = 2 * r.val + 2 := by
  unfold harmonicSinIdx; rfl

lemma harmonicCosIdx_injective (h : ℕ) : Function.Injective (@harmonicCosIdx h) := by
  intro r₁ r₂ heq
  have hv := congrArg Fin.val heq
  rw [harmonicCosIdx_val, harmonicCosIdx_val] at hv
  exact Fin.ext (by omega)

lemma harmonicSinIdx_injective (h : ℕ) : Function.Injective (@harmonicSinIdx h) := by
  intro r₁ r₂ heq
  have hv := congrArg Fin.val heq
  rw [harmonicSinIdx_val, harmonicSinIdx_val] at hv
  exact Fin.ext (by omega)

lemma harmonicConstIdx_ne_cosIdx {h : ℕ} (r : Fin (h + 1)) :
    harmonicConstIdx h ≠ harmonicCosIdx r := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [harmonicConstIdx_val, harmonicCosIdx_val] at hv
  omega

lemma harmonicConstIdx_ne_sinIdx {h : ℕ} (r : Fin (h + 1)) :
    harmonicConstIdx h ≠ harmonicSinIdx r := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [harmonicConstIdx_val, harmonicSinIdx_val] at hv
  omega

lemma harmonicCosIdx_ne_sinIdx {h : ℕ} (r₁ r₂ : Fin (h + 1)) :
    harmonicCosIdx r₁ ≠ harmonicSinIdx r₂ := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [harmonicCosIdx_val, harmonicSinIdx_val] at hv
  omega

private def harmonicPairEquiv (h : ℕ) : Fin (h + 1) × Fin 2 ≃ Fin (2 * (h + 1)) where
  toFun rb := ⟨2 * rb.1.val + rb.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv rb := by
    ext
    · dsimp; omega
    · dsimp; omega
  right_inv j := by
    ext
    dsimp
    omega

/-- Decomposition of a sum over `Fin (harmonicDim h)` into the constant index plus cosine/sine
pairs for each harmonic $r \in \mathrm{Fin}(h + 1)$. -/
theorem fin_harmonicDim_sum {M : Type*} [AddCommMonoid M] (h : ℕ) (f : Fin (harmonicDim h) → M) :
    ∑ i : Fin (harmonicDim h), f i =
      f (harmonicConstIdx h) +
        ∑ r : Fin (h + 1), (f (harmonicCosIdx r) + f (harmonicSinIdx r)) := by
  have hcast :
      (∑ i : Fin (harmonicDim h), f i) =
        ∑ i : Fin (2 * (h + 1) + 1), f ⟨i.val, by
          have hi := i.isLt
          rw [harmonicDim_eq]
          omega⟩ :=
    Fintype.sum_equiv (finCongr (by rw [harmonicDim_eq]; omega : harmonicDim h = 2 * (h + 1) + 1))
      _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_succ]
  congr 1
  have hpair :
      (∑ j : Fin (2 * (h + 1)),
          f ⟨j.val + 1, by have hj := j.isLt; rw [harmonicDim_eq]; omega⟩) =
        ∑ rb : Fin (h + 1) × Fin 2,
          f ⟨(harmonicPairEquiv h rb).val + 1, by
            have hrb := (harmonicPairEquiv h rb).isLt
            rw [harmonicDim_eq]
            omega⟩ :=
    (Fintype.sum_equiv (harmonicPairEquiv h)
      (fun rb ↦ f ⟨(harmonicPairEquiv h rb).val + 1, by
        have hrb := (harmonicPairEquiv h rb).isLt
        rw [harmonicDim_eq]
        omega⟩)
      (fun j ↦ f ⟨j.val + 1, by have hj := j.isLt; rw [harmonicDim_eq]; omega⟩)
      fun _ ↦ rfl).symm
  have hsucc :
      (∑ j : Fin (2 * (h + 1)),
          f ⟨j.succ.val, by have hj := j.isLt; rw [harmonicDim_eq]; omega⟩) =
        ∑ j : Fin (2 * (h + 1)),
          f ⟨j.val + 1, by have hj := j.isLt; rw [harmonicDim_eq]; omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext rfl)
  rw [hsucc, hpair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Multi-harmonic regressor vector
$\varphi_k = [1, \cos(q_0 k), \sin(q_0 k), \dots, \cos(q_h k), \sin(q_h k)]^{\mathsf{T}}$ at
discrete time $k \in \mathbb{Z}$. -/
noncomputable def harmonicRegressor {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    Fin (harmonicDim h) → ℝ :=
  fun i ↦
    if i.val = 0 then 1
    else if Odd i.val then
      Real.cos (q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩ * (k : ℝ))
    else Real.sin (q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩ * (k : ℝ))

lemma harmonicRegressor_def {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    harmonicRegressor q k = fun i ↦
      if i.val = 0 then 1
      else if Odd i.val then
        Real.cos (q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩ * (k : ℝ))
      else Real.sin (q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩ * (k : ℝ)) := by
  unfold harmonicRegressor; rfl

private lemma harmonicCosIdx_val_ne_zero {h : ℕ} (r : Fin (h + 1)) :
    (harmonicCosIdx r).val ≠ 0 := by
  rw [harmonicCosIdx_val]
  omega

private lemma harmonicCosIdx_val_odd {h : ℕ} (r : Fin (h + 1)) :
    Odd (harmonicCosIdx r).val := by
  rw [harmonicCosIdx_val]
  exact ⟨r.val, by omega⟩

private lemma harmonicCosIdx_half {h : ℕ} (r : Fin (h + 1)) :
    (⟨((harmonicCosIdx r).val - 1) / 2,
      harmonicIdx_half_lt (harmonicCosIdx r).isLt⟩ : Fin (h + 1)) = r := by
  ext
  dsimp
  rw [harmonicCosIdx_val]
  omega

private lemma harmonicSinIdx_val_ne_zero {h : ℕ} (r : Fin (h + 1)) :
    (harmonicSinIdx r).val ≠ 0 := by
  rw [harmonicSinIdx_val]
  omega

private lemma harmonicSinIdx_val_not_odd {h : ℕ} (r : Fin (h + 1)) :
    ¬ Odd (harmonicSinIdx r).val := by
  rw [harmonicSinIdx_val, Nat.not_odd_iff_even]
  exact ⟨r.val + 1, by omega⟩

private lemma harmonicSinIdx_half {h : ℕ} (r : Fin (h + 1)) :
    (⟨((harmonicSinIdx r).val - 1) / 2,
      harmonicIdx_half_lt (harmonicSinIdx r).isLt⟩ : Fin (h + 1)) = r := by
  ext
  dsimp
  rw [harmonicSinIdx_val]
  omega

@[simp, grind =]
lemma harmonicRegressor_constIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    harmonicRegressor q k (harmonicConstIdx h) = 1 := by
  dsimp only [harmonicRegressor]
  rw [ite_eq_left (harmonicConstIdx_val h)]

@[simp, grind =]
lemma harmonicRegressor_cosIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) (r : Fin (h + 1)) :
    harmonicRegressor q k (harmonicCosIdx r) = Real.cos (q r * (k : ℝ)) := by
  dsimp only [harmonicRegressor]
  rw [ite_eq_right (harmonicCosIdx_val_ne_zero r), ite_eq_left (harmonicCosIdx_val_odd r),
    harmonicCosIdx_half r]

@[simp, grind =]
lemma harmonicRegressor_sinIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) (r : Fin (h + 1)) :
    harmonicRegressor q k (harmonicSinIdx r) = Real.sin (q r * (k : ℝ)) := by
  dsimp only [harmonicRegressor]
  rw [ite_eq_right (harmonicSinIdx_val_ne_zero r), ite_eq_right (harmonicSinIdx_val_not_odd r),
    harmonicSinIdx_half r]

/-- Expansion of the linear predictor $\varphi_k^{\mathsf{T}} \theta$. -/
theorem harmonicRegressor_dotProduct {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ)
    (θ : Fin (harmonicDim h) → ℝ) :
    harmonicRegressor q k ⬝ᵥ θ =
      θ (harmonicConstIdx h) +
        ∑ r : Fin (h + 1),
          (Real.cos (q r * (k : ℝ)) * θ (harmonicCosIdx r) +
            Real.sin (q r * (k : ℝ)) * θ (harmonicSinIdx r)) := by
  rw [dotProduct, fin_harmonicDim_sum]
  simp

/-- Squared Euclidean norm $\varphi_k^{\mathsf{T}} \varphi_k = h + 2$ of the multi-harmonic
regressor vector. -/
theorem harmonicRegressor_dotProduct_self {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    harmonicRegressor q k ⬝ᵥ harmonicRegressor q k = (h + 2 : ℝ) := by
  rw [harmonicRegressor_dotProduct, harmonicRegressor_constIdx]
  have hpair : ∀ r : Fin (h + 1),
      Real.cos (q r * (k : ℝ)) * harmonicRegressor q k (harmonicCosIdx r) +
        Real.sin (q r * (k : ℝ)) * harmonicRegressor q k (harmonicSinIdx r) = 1 := by
    intro r
    rw [harmonicRegressor_cosIdx, harmonicRegressor_sinIdx, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  simp only [hpair, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Truncated first-harmonic regressor
$\tilde{\varphi}_k = [1, \cos(q_0 k), \sin(q_0 k), 0, \dots, 0]^{\mathsf{T}}$ retaining only the
constant bias and fundamental frequency $q_0$. -/
noncomputable def firstHarmonicRegressor {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    Fin (harmonicDim h) → ℝ :=
  fun i ↦ if i.val ≤ 2 then harmonicRegressor q k i else 0

lemma firstHarmonicRegressor_def {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    firstHarmonicRegressor q k = fun i ↦
      if i.val ≤ 2 then harmonicRegressor q k i else 0 := by
  unfold firstHarmonicRegressor; rfl

@[simp, grind =]
lemma firstHarmonicRegressor_constIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    firstHarmonicRegressor q k (harmonicConstIdx h) = 1 := by
  dsimp only [firstHarmonicRegressor]
  have hle : (harmonicConstIdx h).val ≤ 2 := by rw [harmonicConstIdx_val]; omega
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, harmonicRegressor_constIdx]

@[simp, grind =]
lemma firstHarmonicRegressor_cosIdx_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    firstHarmonicRegressor q k (harmonicCosIdx (0 : Fin (h + 1))) =
      Real.cos (q 0 * (k : ℝ)) := by
  dsimp only [firstHarmonicRegressor]
  have hle : (harmonicCosIdx (0 : Fin (h + 1))).val ≤ 2 := by rw [harmonicCosIdx_val]; simp
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, harmonicRegressor_cosIdx]

@[simp, grind =]
lemma firstHarmonicRegressor_sinIdx_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    firstHarmonicRegressor q k (harmonicSinIdx (0 : Fin (h + 1))) =
      Real.sin (q 0 * (k : ℝ)) := by
  dsimp only [firstHarmonicRegressor]
  have hle : (harmonicSinIdx (0 : Fin (h + 1))).val ≤ 2 := by rw [harmonicSinIdx_val]; simp
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, harmonicRegressor_sinIdx]

@[simp, grind =]
lemma firstHarmonicRegressor_cosIdx_of_ne_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ)
    {r : Fin (h + 1)} (hr : r ≠ 0) :
    firstHarmonicRegressor q k (harmonicCosIdx r) = 0 := by
  dsimp only [firstHarmonicRegressor]
  have hgt : ¬ (harmonicCosIdx r).val ≤ 2 := by
    rw [harmonicCosIdx_val]
    have hrval : r.val ≠ 0 := Fin.val_ne_of_ne hr
    omega
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt

@[simp, grind =]
lemma firstHarmonicRegressor_sinIdx_of_ne_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ)
    {r : Fin (h + 1)} (hr : r ≠ 0) :
    firstHarmonicRegressor q k (harmonicSinIdx r) = 0 := by
  dsimp only [firstHarmonicRegressor]
  have hgt : ¬ (harmonicSinIdx r).val ≤ 2 := by
    rw [harmonicSinIdx_val]
    have hrval : r.val ≠ 0 := Fin.val_ne_of_ne hr
    omega
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt

/-- Expansion of the first-harmonic linear predictor $\tilde{\varphi}_k^{\mathsf{T}} \theta$. -/
theorem firstHarmonicRegressor_dotProduct {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ)
    (θ : Fin (harmonicDim h) → ℝ) :
    firstHarmonicRegressor q k ⬝ᵥ θ =
      θ (harmonicConstIdx h) +
        Real.cos (q 0 * (k : ℝ)) * θ (harmonicCosIdx 0) +
        Real.sin (q 0 * (k : ℝ)) * θ (harmonicSinIdx 0) := by
  rw [dotProduct, fin_harmonicDim_sum, Fin.sum_univ_succ]
  simp only [firstHarmonicRegressor_constIdx, one_mul, firstHarmonicRegressor_cosIdx_zero,
    firstHarmonicRegressor_sinIdx_zero]
  have htail :
      (∑ j : Fin h,
        (firstHarmonicRegressor q k (harmonicCosIdx j.succ) * θ (harmonicCosIdx j.succ) +
          firstHarmonicRegressor q k (harmonicSinIdx j.succ) * θ (harmonicSinIdx j.succ))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [firstHarmonicRegressor_cosIdx_of_ne_zero q k (Fin.succ_ne_zero j),
      firstHarmonicRegressor_sinIdx_of_ne_zero q k (Fin.succ_ne_zero j)]
    ring
  rw [htail, add_zero, add_assoc]

/-- Squared Euclidean norm $\tilde{\varphi}_k^{\mathsf{T}} \tilde{\varphi}_k = 2$ of the
first-harmonic regressor vector. -/
theorem firstHarmonicRegressor_dotProduct_self {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℤ) :
    firstHarmonicRegressor q k ⬝ᵥ firstHarmonicRegressor q k = 2 := by
  rw [firstHarmonicRegressor_dotProduct, firstHarmonicRegressor_constIdx,
    firstHarmonicRegressor_cosIdx_zero, firstHarmonicRegressor_sinIdx_zero]
  have hcs : Real.cos (q 0 * (k : ℝ)) * Real.cos (q 0 * (k : ℝ)) +
      Real.sin (q 0 * (k : ℝ)) * Real.sin (q 0 * (k : ℝ)) = 1 := by
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  linarith

end HarmonicDefs

/-! ### Vandermonde Persistence of Excitation and Gram PosDef Theorems -/

section Excitation

private noncomputable def harmonicPhase {h : ℕ} (q : Fin (h + 1) → ℝ)
    (i : Fin (harmonicDim h)) : ℝ :=
  if i.val = 0 then 0
  else if Odd i.val then q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
  else -q ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩

private noncomputable def harmonicNode {h : ℕ} (q : Fin (h + 1) → ℝ)
    (i : Fin (harmonicDim h)) : ℂ :=
  Complex.exp (Complex.I * (harmonicPhase q i : ℂ))

private lemma harmonicPhase_constIdx {h : ℕ} (q : Fin (h + 1) → ℝ) :
    harmonicPhase q (harmonicConstIdx h) = 0 := by
  dsimp only [harmonicPhase]
  rw [ite_eq_left (harmonicConstIdx_val h)]

private lemma harmonicPhase_cosIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (r : Fin (h + 1)) :
    harmonicPhase q (harmonicCosIdx r) = q r := by
  dsimp only [harmonicPhase]
  rw [ite_eq_right (harmonicCosIdx_val_ne_zero r), ite_eq_left (harmonicCosIdx_val_odd r),
    harmonicCosIdx_half r]

private lemma harmonicPhase_sinIdx {h : ℕ} (q : Fin (h + 1) → ℝ) (r : Fin (h + 1)) :
    harmonicPhase q (harmonicSinIdx r) = -q r := by
  dsimp only [harmonicPhase]
  rw [ite_eq_right (harmonicSinIdx_val_ne_zero r), ite_eq_right (harmonicSinIdx_val_not_odd r),
    harmonicSinIdx_half r]

private lemma harmonicPhase_inj {h : ℕ} {q : Fin (h + 1) → ℝ}
    (hq_inj : Function.Injective q) (hq_pos : ∀ r, 0 < q r) :
    Function.Injective (harmonicPhase q) := by
  intro i j hij
  rw [harmonicPhase, harmonicPhase] at hij
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (hi0.trans hj0.symm)
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij
    · exact absurd hij.symm (hq_pos _).ne'
    · exact absurd hij.symm (neg_lt_zero.mpr (hq_pos _)).ne
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij
    · exact absurd hij (hq_pos _).ne'
    · exact absurd hij (neg_lt_zero.mpr (hq_pos _)).ne
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij with hiOdd hjOdd hjOdd
    · have hr := hq_inj hij
      have hrval := congrArg Fin.val hr
      exact Fin.ext (by dsimp at hrval; obtain ⟨a, ha⟩ := hiOdd; obtain ⟨b, hb⟩ := hjOdd; omega)
    · linarith [hq_pos ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩,
        hq_pos ⟨(j.val - 1) / 2, harmonicIdx_half_lt j.isLt⟩]
    · linarith [hq_pos ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩,
        hq_pos ⟨(j.val - 1) / 2, harmonicIdx_half_lt j.isLt⟩]
    · have hr := hq_inj (neg_inj.mp hij)
      have hrval := congrArg Fin.val hr
      rw [Nat.not_odd_iff_even] at hiOdd hjOdd
      obtain ⟨a, ha⟩ := hiOdd
      obtain ⟨b, hb⟩ := hjOdd
      exact Fin.ext (by dsimp at hrval; omega)

private lemma harmonicPhase_abs_lt_pi {h : ℕ} {q : Fin (h + 1) → ℝ}
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi) (i : Fin (harmonicDim h)) :
    |harmonicPhase q i| < Real.pi := by
  rw [harmonicPhase]
  split_ifs
  · simpa using Real.pi_pos
  · let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
    exact abs_lt.mpr ⟨by linarith [(hq_mem r).1, Real.pi_pos], (hq_mem r).2⟩
  · let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
    rw [abs_neg]
    exact abs_lt.mpr ⟨by linarith [(hq_mem r).1, Real.pi_pos], (hq_mem r).2⟩

private lemma harmonicNode_injective {h : ℕ} {q : Fin (h + 1) → ℝ}
    (hq_inj : Function.Injective q) (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Function.Injective (harmonicNode q) := by
  intro i j hij
  rw [harmonicNode, harmonicNode, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨k, hk⟩ := hij
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [h2pi] at hk
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at him
  have hpi := Real.pi_pos
  have habs1 := abs_lt.mp (harmonicPhase_abs_lt_pi hq_mem i)
  have habs2 := abs_lt.mp (harmonicPhase_abs_lt_pi hq_mem j)
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases Int.lt_or_gt_of_ne hk_ne with hneg | hpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      nlinarith
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact harmonicPhase_inj hq_inj (fun r ↦ (hq_mem r).1) him

/-- **Harmonic Vandermonde Excitation Theorem**: if frequencies `q : Fin (h + 1) → ℝ` are
injective with all values in `(0, π)`, and a harmonic linear combination `φ_mᵀ c` vanishes on
$2h + 3$ consecutive integer times $a, a + 1, \dots, a + (2h + 2)$, then $c = 0$. -/
theorem trig_eq_zero_on_consecutive_imp_zero {h : ℕ} {q : Fin (h + 1) → ℝ}
    (hq_inj : Function.Injective q) (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    (c : Fin (harmonicDim h) → ℝ) (a : ℤ)
    (hc : ∀ t : Fin (harmonicDim h), harmonicRegressor q (a + (t.val : ℤ)) ⬝ᵥ c = 0) :
    c = 0 := by
  let coeffs : Fin (harmonicDim h) → ℂ := fun i ↦
    if i.val = 0 then (c (harmonicConstIdx h) : ℂ)
    else if Odd i.val then
      let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
      (((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) *
        Complex.exp (Complex.I * (q r : ℂ) * (a : ℂ))
    else
      let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
      (((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) *
        Complex.exp (-Complex.I * (q r : ℂ) * (a : ℂ))
  have hcoeffs_const : coeffs (harmonicConstIdx h) = (c (harmonicConstIdx h) : ℂ) := by
    dsimp only [coeffs]
    rw [ite_eq_left (harmonicConstIdx_val h)]
  have hcoeffs_cos (r : Fin (h + 1)) : coeffs (harmonicCosIdx r) =
      (((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) *
        Complex.exp (Complex.I * (q r : ℂ) * (a : ℂ)) := by
    dsimp only [coeffs]
    rw [ite_eq_right (harmonicCosIdx_val_ne_zero r), ite_eq_left (harmonicCosIdx_val_odd r)]
    simp_rw [harmonicCosIdx_half r]
  have hcoeffs_sin (r : Fin (h + 1)) : coeffs (harmonicSinIdx r) =
      (((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) *
        Complex.exp (-Complex.I * (q r : ℂ) * (a : ℂ)) := by
    dsimp only [coeffs]
    rw [ite_eq_right (harmonicSinIdx_val_ne_zero r), ite_eq_right (harmonicSinIdx_val_not_odd r)]
    simp_rw [harmonicSinIdx_half r]
  have hmulVec : (Matrix.vandermonde (harmonicNode q))ᵀ *ᵥ coeffs = 0 := by
    ext t
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hcongr :
        (∑ i : Fin (harmonicDim h), (Matrix.vandermonde (harmonicNode q))ᵀ t i * coeffs i) =
          ((harmonicRegressor q (a + (t.val : ℤ)) ⬝ᵥ c : ℝ) : ℂ) := by
      rw [fin_harmonicDim_sum h (fun i ↦ (Matrix.vandermonde (harmonicNode q))ᵀ t i * coeffs i),
        harmonicRegressor_dotProduct, Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · simp [Matrix.vandermonde_apply, harmonicNode, harmonicPhase_constIdx, hcoeffs_const]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, harmonicNode,
          harmonicPhase_cosIdx, harmonicPhase_sinIdx, hcoeffs_cos, hcoeffs_sin,
          ← Complex.exp_nat_mul]
        have he1 :
            Complex.exp ((t.val : ℂ) * (Complex.I * (q r : ℂ))) *
                Complex.exp (Complex.I * (q r : ℂ) * (a : ℂ)) =
              Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have he2 :
            Complex.exp ((t.val : ℂ) * (Complex.I * ((-q r : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * (q r : ℂ) * (a : ℂ)) =
              Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hcos : (Real.cos (q r * ((a + (t.val : ℤ) : ℤ) : ℝ)) : ℂ) =
            (Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) +
              Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)))) / 2 := by
          rw [Complex.ofReal_cos, Complex.cos]
          congr 1
          rw [mul_comm (Complex.I) _]
          ring_nf
        have hsin : (Real.sin (q r * ((a + (t.val : ℤ) : ℤ) : ℝ)) : ℂ) =
            ((Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) -
              Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) *
              Complex.I) / 2 := by
          rw [Complex.ofReal_sin, Complex.sin]
          have hpos : ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
              Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) := mul_comm _ _
          have hneg : -((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
              -(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) := by ring
          rw [hpos, hneg]
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hcos, hsin]
        calc
          Complex.exp ((t.val : ℂ) * (Complex.I * (q r : ℂ))) *
                (((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2 *
                  Complex.exp (Complex.I * (q r : ℂ) * (a : ℂ))) +
              Complex.exp ((t.val : ℂ) * (Complex.I * ((-q r : ℝ) : ℂ))) *
                (((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2 *
                  Complex.exp (-Complex.I * (q r : ℂ) * (a : ℂ)))
              = (Complex.exp ((t.val : ℂ) * (Complex.I * (q r : ℂ))) *
                    Complex.exp (Complex.I * (q r : ℂ) * (a : ℂ))) *
                  (((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) +
                (Complex.exp ((t.val : ℂ) * (Complex.I * ((-q r : ℝ) : ℂ))) *
                    Complex.exp (-Complex.I * (q r : ℂ) * (a : ℂ))) *
                  (((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) := by
                ring
          _ = Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) *
                  (((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) +
                Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) *
                  (((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) / 2) := by
                rw [he1, he2]
          _ = (Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) +
                  Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)))) /
                  2 * (c (harmonicCosIdx r) : ℂ) +
                ((Complex.exp (-(Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) -
                  Complex.exp (Complex.I * ((q r * ((a + (t.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) *
                  Complex.I) / 2 * (c (harmonicSinIdx r) : ℂ) := by
                ring
    rw [hcongr, hc t, Complex.ofReal_zero]
  have hdet : IsUnit ((Matrix.vandermonde (harmonicNode q))ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (harmonicNode_injective hq_inj hq_mem)
  have hcoeffs0 : coeffs = 0 := by
    calc
      coeffs = 1 *ᵥ coeffs := (Matrix.one_mulVec coeffs).symm
      _ = (((Matrix.vandermonde (harmonicNode q))ᵀ)⁻¹ *
          (Matrix.vandermonde (harmonicNode q))ᵀ) *ᵥ coeffs := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = ((Matrix.vandermonde (harmonicNode q))ᵀ)⁻¹ *ᵥ
          ((Matrix.vandermonde (harmonicNode q))ᵀ *ᵥ coeffs) := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmulVec, Matrix.mulVec_zero]
  have hc0 : c (harmonicConstIdx h) = 0 := by
    have h0 := congrFun hcoeffs0 (harmonicConstIdx h)
    rw [hcoeffs_const, Pi.zero_apply] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hcr (r : Fin (h + 1)) : c (harmonicCosIdx r) = 0 ∧ c (harmonicSinIdx r) = 0 := by
    have hcos := congrFun hcoeffs0 (harmonicCosIdx r)
    have hsin := congrFun hcoeffs0 (harmonicSinIdx r)
    rw [hcoeffs_cos, Pi.zero_apply] at hcos
    rw [hcoeffs_sin, Pi.zero_apply] at hsin
    have hminus : (c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ) = 0 := by
      have hdiv := (mul_eq_zero.mp hcos).resolve_right (Complex.exp_ne_zero _)
      simpa using hdiv
    have hplus : (c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ) = 0 := by
      have hdiv := (mul_eq_zero.mp hsin).resolve_right (Complex.exp_ne_zero _)
      simpa using hdiv
    have hc_c : (c (harmonicCosIdx r) : ℂ) = 0 := by
      have hadd := congrArg₂ (· + ·) hminus hplus
      have h2 : (2 : ℂ) * (c (harmonicCosIdx r) : ℂ) = 0 := by
        calc
          (2 : ℂ) * (c (harmonicCosIdx r) : ℂ) =
              ((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) +
                ((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) := by ring
          _ = 0 := by rw [hadd, add_zero]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hs_c : (c (harmonicSinIdx r) : ℂ) = 0 := by
      have hsub := congrArg₂ (· - ·) hplus hminus
      have h2i : (2 * Complex.I) * (c (harmonicSinIdx r) : ℂ) = 0 := by
        calc
          (2 * Complex.I) * (c (harmonicSinIdx r) : ℂ) =
              ((c (harmonicCosIdx r) : ℂ) + Complex.I * (c (harmonicSinIdx r) : ℂ)) -
                ((c (harmonicCosIdx r) : ℂ) - Complex.I * (c (harmonicSinIdx r) : ℂ)) := by ring
          _ = 0 := by rw [hsub, sub_zero]
      exact (mul_eq_zero.mp h2i).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact ⟨Complex.ofReal_eq_zero.mp hc_c, Complex.ofReal_eq_zero.mp hs_c⟩
  ext i
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · have hi : i = harmonicConstIdx h := Fin.ext (hi0.trans (harmonicConstIdx_val h).symm)
    rw [hi, hc0, Pi.zero_apply]
  · by_cases hodd : Odd i.val
    · let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
      have hi : i = harmonicCosIdx r := by
        apply Fin.ext
        rw [harmonicCosIdx_val]
        obtain ⟨a, ha⟩ := hodd
        change i.val = 2 * ((i.val - 1) / 2) + 1
        omega
      rw [hi, (hcr r).1, Pi.zero_apply]
    · have heven := Nat.not_odd_iff_even.mp hodd
      let r : Fin (h + 1) := ⟨(i.val - 1) / 2, harmonicIdx_half_lt i.isLt⟩
      have hi : i = harmonicSinIdx r := by
        apply Fin.ext
        rw [harmonicSinIdx_val]
        obtain ⟨a, ha⟩ := heven
        change i.val = 2 * ((i.val - 1) / 2) + 2
        omega
      rw [hi, (hcr r).2, Pi.zero_apply]

/-- Sliding-window excitation on any window of size $w \ge 2h + 3$: if
$\varphi_{k-j}^{\mathsf{T}} c = 0$ for all $j \in \mathrm{Fin}\ w$, then $c = 0$. -/
theorem harmonicRegressor_window_injective {h w : ℕ} (hw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    (k : ℤ) (c : Fin (harmonicDim h) → ℝ)
    (hc : ∀ j : Fin w, harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ c = 0) :
    c = 0 := by
  refine trig_eq_zero_on_consecutive_imp_zero hq_inj hq_mem c (k - ((2 * h + 2 : ℕ) : ℤ))
    fun t ↦ ?_
  dsimp only [harmonicDim] at hw
  have ht_lt : t.val < 2 * h + 3 := t.isLt
  have hj_lt : 2 * h + 2 - t.val < w := by omega
  let j : Fin w := ⟨2 * h + 2 - t.val, hj_lt⟩
  have hj_val : j.val = 2 * h + 2 - t.val := rfl
  have htime : k - ((2 * h + 2 : ℕ) : ℤ) + (t.val : ℤ) = k - (j.val : ℤ) := by
    rw [hj_val]
    have ht_le : t.val ≤ 2 * h + 2 := by omega
    zify [ht_le]
    ring
  rw [htime]
  exact hc j

/-- Symmetric positive definiteness of any strictly positively weighted harmonic Gram matrix over a
sliding window of length $w \ge 2h + 3$. -/
theorem posDef_weighted_harmonicGram {h w : ℕ} (hw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {μ : Fin w → ℝ} (hμ : ∀ j : Fin w, 0 < μ j) (k : ℤ) :
    (∑ j : Fin w,
      μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
        (harmonicRegressor q (k - (j.val : ℤ)))).PosDef := by
  have hsym : (∑ j : Fin w,
      μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
        (harmonicRegressor q (k - (j.val : ℤ)))).IsSymm := by
    ext a b
    simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  have hquad :
      star v ⬝ᵥ ((∑ j : Fin w,
        μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
          (harmonicRegressor q (k - (j.val : ℤ)))) *ᵥ v) =
        ∑ j : Fin w, μ j * (harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2 := by
    rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, pow_two]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hquad]
  have hnonneg : ∀ j ∈ Finset.univ,
      0 ≤ μ j * (harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2 :=
    fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun h0 ↦ hv ?_
  rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h0
  refine harmonicRegressor_window_injective hw hq_inj hq_mem k v fun j ↦ ?_
  rcases mul_eq_zero.mp (h0 j (Finset.mem_univ j)) with hμ0 | hsq0
  · exact absurd hμ0 (hμ j).ne'
  · exact sq_eq_zero_iff.mp hsq0

/-- Invertibility of any strictly positively weighted harmonic Gram matrix over a window of size
$w \ge 2h + 3$. -/
theorem isUnit_weighted_harmonicGram {h w : ℕ} (hw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {μ : Fin w → ℝ} (hμ : ∀ j : Fin w, 0 < μ j) (k : ℤ) :
    IsUnit (∑ j : Fin w,
      μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
        (harmonicRegressor q (k - (j.val : ℤ)))) :=
  (posDef_weighted_harmonicGram hw hq_inj hq_mem hμ k).isUnit

end Excitation

/-! ### Non-Vacuity and Frequency-Boundary Sharpness Witnesses -/

section Witnesses

/-- Concrete multi-harmonic witness for $h = 1$ ($\mathrm{dim} = 5$), distinct frequencies
$q = [\pi/6, \pi/3] \subset (0, \pi)$, window length $w = 6 \ge 5$, and strictly positive weights:
the $5 \times 5$ weighted harmonic information matrix is symmetric positive definite and invertible
for every time $k \in \mathbb{Z}$. -/
theorem harmonicExcitation_fin_one_witness (k : ℤ) :
    let q : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]
    Nontrivial (Fin 2) ∧
      Function.Injective q ∧
      (∀ r : Fin 2, q r ∈ Set.Ioo (0 : ℝ) Real.pi) ∧
      (∀ μ : Fin 6 → ℝ, (∀ j, 0 < μ j) →
        (∑ j : Fin 6, μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
          (harmonicRegressor q (k - (j.val : ℤ)))).PosDef) := by
  intro q
  have hpi := Real.pi_pos
  have hinj : Function.Injective q := by
    intro r₁ r₂ heq
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · change Real.pi / 6 = Real.pi / 3 at heq
      linarith
    · change Real.pi / 3 = Real.pi / 6 at heq
      linarith
    · rfl
  have hmem : ∀ r : Fin 2, q r ∈ Set.Ioo (0 : ℝ) Real.pi := by
    intro r
    fin_cases r
    · change Real.pi / 6 ∈ Set.Ioo (0 : ℝ) Real.pi
      exact ⟨by positivity, by linarith⟩
    · change Real.pi / 3 ∈ Set.Ioo (0 : ℝ) Real.pi
      exact ⟨by positivity, by linarith⟩
  exact ⟨⟨0, 1, by decide⟩, hinj, hmem, fun μ hμ ↦
    posDef_weighted_harmonicGram (h := 1) (w := 6) (by decide) hinj hmem hμ k⟩

/-- Boundary-aliasing sharpness counterexample for $q_r \in (0, \pi)$: at the Nyquist boundary
$q_0 = \pi$ ($h = 0$), $\sin(\pi m) = 0$ for every integer $m \in \mathbb{Z}$, so the vector
$c = (0, 0, 1)^{\mathsf{T}} \ne 0$ satisfies $\varphi_m^{\mathsf{T}} c = 0$ identically and the
weighted harmonic Gram matrix fails positive definiteness for every window size $w$. -/
theorem harmonicExcitation_aliasing_counterexample (w : ℕ) (μ : Fin w → ℝ) (k : ℤ) :
    let q : Fin 1 → ℝ := ![Real.pi]
    let c : Fin (harmonicDim 0) → ℝ := ![0, 0, 1]
    c ≠ 0 ∧
      (∀ m : ℤ, harmonicRegressor q m ⬝ᵥ c = 0) ∧
      ¬ (∑ j : Fin w, μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
          (harmonicRegressor q (k - (j.val : ℤ)))).PosDef := by
  intro q c
  have hcne : c ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    simp [c] at h2
  have horth : ∀ m : ℤ, harmonicRegressor q m ⬝ᵥ c = 0 := by
    intro m
    rw [harmonicRegressor_dotProduct, Fin.sum_univ_one]
    have h0 : harmonicConstIdx 0 = (0 : Fin 3) := by decide
    have h1 : harmonicCosIdx (0 : Fin 1) = (1 : Fin 3) := by decide
    have h2 : harmonicSinIdx (0 : Fin 1) = (2 : Fin 3) := by decide
    have hq0 : q 0 * (m : ℝ) = (m : ℝ) * Real.pi := by dsimp [q]; ring
    rw [h0, h1, h2]
    simp [c, hq0, Real.sin_int_mul_pi]
  refine ⟨hcne, horth, fun hpos ↦ ?_⟩
  have hquad :
      c ⬝ᵥ ((∑ j : Fin w, μ j • Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
        (harmonicRegressor q (k - (j.val : ℤ)))) *ᵥ c) = 0 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hj_term :
        c ⬝ᵥ (Matrix.vecMulVec (harmonicRegressor q (k - (j.val : ℤ)))
            (harmonicRegressor q (k - (j.val : ℤ))) *ᵥ c) =
          (harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ c) ^ 2 := by
      simp only [dotProduct, pow_two, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hj_term, horth, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hlt := hpos.dotProduct_mulVec_pos hcne
  simp only [star_trivial] at hlt
  linarith

/-- Annual harmonic frequency vector $q_r = 2\pi(r + 1) / 365$ for $r \in \{0, \dots, 16\}$
($h = 16$, ambient dimension $2h + 3 = 35$). -/
noncomputable def annualHarmonicFreqs : Fin 17 → ℝ :=
  fun r ↦ 2 * Real.pi * ((r.val : ℝ) + 1) / 365

lemma annualHarmonicFreqs_def :
    annualHarmonicFreqs = fun r : Fin 17 ↦ 2 * Real.pi * ((r.val : ℝ) + 1) / 365 := by
  unfold annualHarmonicFreqs; rfl

/-- Pairwise distinctness of the 17 annual harmonic frequencies. -/
theorem annualHarmonicFreqs_injective : Function.Injective annualHarmonicFreqs := by
  intro r₁ r₂ heq
  dsimp only [annualHarmonicFreqs] at heq
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hval : (r₁.val : ℝ) = (r₂.val : ℝ) := by
    have hmul : 2 * Real.pi * ((r₁.val : ℝ) + 1) = 2 * Real.pi * ((r₂.val : ℝ) + 1) := by
      linarith
    have h1 : (r₁.val : ℝ) + 1 = (r₂.val : ℝ) + 1 := mul_left_cancel₀ (by positivity) hmul
    linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- Every annual harmonic frequency $2\pi(r + 1)/365$ for $r \in \mathrm{Fin}\ 17$ lies strictly
inside $(0, \pi)$, ensuring absence of Nyquist aliasing. -/
theorem annualHarmonicFreqs_mem_Ioo :
    ∀ r : Fin 17, annualHarmonicFreqs r ∈ Set.Ioo (0 : ℝ) Real.pi := by
  intro r
  dsimp only [annualHarmonicFreqs]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr_lt : (r.val : ℝ) ≤ 16 := by
    have : r.val ≤ 16 := by omega
    exact_mod_cast this
  refine ⟨by positivity, ?_⟩
  nlinarith

end Witnesses

end Papers.arxiv_2511_15273
