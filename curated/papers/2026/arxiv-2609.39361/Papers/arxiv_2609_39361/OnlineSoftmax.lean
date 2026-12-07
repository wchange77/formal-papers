module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39361.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Softmax Recurrence, Fréchet Jacobian, and Perturbation Bounds

This module formalizes the one-pass online softmax update and the exact non-asymptotic and
asymptotic perturbation theory of $\ell_1$-normalization on $(0, \infty)^n$ from Section 2 of
Budzinskiy et al., *LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated
Accelerators* (`arXiv:2609.39361v1`), under standard Lean axioms:

1. **One-pass online softmax recurrence (`OnlineSoftmaxState.ofLogits`,
   `OnlineSoftmaxState.update`, `OnlineSoftmaxState.update_ofLogits`, `onlineSoftmaxUpdate`,
   `onlineSoftmaxUpdate_eq_l1Normalize`, `onlineSoftmaxUpdate_eq_softmaxVec`)**: exact block-append
   recurrence preserving running maxima, shifted exponential normalizers, and softmax probabilities,
   together with its $\ell_1$-normalization representation.
2. **Fréchet differentiability and Jacobian of `l1Normalize` (`l1NormalizeJacobian`,
   `l1NormalizeFDeriv`, `hasFDerivAt_l1Normalize`, `fderiv_l1Normalize_apply`)**: explicit Jacobian
   matrix $J_\eta(z)_{l,i} = (\delta_{l,i} - \eta(z)_l) / \sum_k z_k$ on the open positive
   orthant $(0, \infty)^n$ and diagonal scaling identity $J_\eta(z)_{l,i} z_i =
   (\delta_{l,i} - \eta(z)_l)\eta(z)_i$.
3. **Non-asymptotic rational perturbation identity and bounds (`l1Normalize_sub_eq_of_pos`,
   `abs_l1Normalize_sub_le_of_pos`, `abs_l1Normalize_sub_first_order_le`,
   `abs_l1Normalize_sub_le_first_order_add_sq`, `isBigO_l1Normalize_sub_first_order`,
   `isBigO_l1Normalize_sub`)**: exact rational difference formula under multiplicative perturbations
   $z'_i = z_i(1 + \delta_i)$, $(1 - W)^{-1}$-amplified componentwise error bounds, explicit
   $(W / (1 - W))$ quadratic remainder bounds, and `Asymptotics.IsBigO` rates as $W \to 0^+$.

## Main declarations

- `Papers.«arxiv-2609.39361».OnlineSoftmaxState.ofLogits`,
  `Papers.«arxiv-2609.39361».OnlineSoftmaxState.ofLogits_probs_eq_softmaxVec`,
  `Papers.«arxiv-2609.39361».OnlineSoftmaxState.update`,
  `Papers.«arxiv-2609.39361».OnlineSoftmaxState.update_ofLogits`.
- `Papers.«arxiv-2609.39361».onlineSoftmaxUpdate` (`_def`, `_eq_l1Normalize`, `_eq_softmaxVec`).
- `Papers.«arxiv-2609.39361».l1NormalizeJacobian` (`_def`, `_apply`, `_mul_diag`),
  `Papers.«arxiv-2609.39361».l1NormalizeFDeriv` (`_def`, `_apply`),
  `Papers.«arxiv-2609.39361».hasFDerivAt_l1Normalize`,
  `Papers.«arxiv-2609.39361».fderiv_l1Normalize_apply`.
- `Papers.«arxiv-2609.39361».l1Normalize_sub_eq_of_pos`,
  `Papers.«arxiv-2609.39361».abs_l1Normalize_sub_le_of_pos`,
  `Papers.«arxiv-2609.39361».abs_l1Normalize_sub_first_order_le`,
  `Papers.«arxiv-2609.39361».abs_l1Normalize_sub_le_first_order_add_sq`,
  `Papers.«arxiv-2609.39361».isBigO_l1Normalize_sub_first_order`,
  `Papers.«arxiv-2609.39361».isBigO_l1Normalize_sub`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Section 2 (introductory online
  softmax recurrence and Equation `\eqref{eq:second_term_bound}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

open Filter Topology

/-! ### Online Softmax State and Exact Block-Append Recurrence -/

section OnlineSoftmaxRecurrence

namespace OnlineSoftmaxState

/-- Construct the exact `OnlineSoftmaxState n` from a nonempty logit vector `x : Fin n → ℝ`
(`hn : 0 < n`). -/
noncomputable def ofLogits {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : OnlineSoftmaxState n :=
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  let shifted : Fin n → ℝ := fun i ↦ Real.exp (x i - m)
  { maxLogit := m
    normSum := ∑ i : Fin n, shifted i
    probs := l1Normalize shifted }

/-- Running maximum projection lemma for `OnlineSoftmaxState.ofLogits`. -/
theorem ofLogits_maxLogit {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (ofLogits hn x).maxLogit = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := rfl

/-- Running normalizer projection lemma for `OnlineSoftmaxState.ofLogits`. -/
theorem ofLogits_normSum {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (ofLogits hn x).normSum =
      ∑ i : Fin n, Real.exp (x i - (ofLogits hn x).maxLogit) := rfl

/-- Pointwise probability formula for `OnlineSoftmaxState.ofLogits`. -/
theorem ofLogits_probs_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    (ofLogits hn x).probs i =
      Real.exp (x i - (ofLogits hn x).maxLogit) / (ofLogits hn x).normSum := by
  dsimp only [ofLogits]
  exact l1Normalize_eq_div_sum_of_pos (fun k ↦ Real.exp_pos _) i

/-- The probability vector stored in `OnlineSoftmaxState.ofLogits hn x` equals `softmaxVec x`. -/
theorem ofLogits_probs_eq_softmaxVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (ofLogits hn x).probs = softmaxVec x := by
  dsimp only [ofLogits]
  rw [← softmaxVec_eq_l1Normalize_exp, softmaxVec_sub_const]

/-- One-pass online softmax state update appending a nonempty logit block `y : Fin m → ℝ`
(`hm : 0 < m`) to an existing state `st : OnlineSoftmaxState n`. -/
noncomputable def update {n m : ℕ} (hm : 0 < m)
    (st : OnlineSoftmaxState n) (y : Fin m → ℝ) : OnlineSoftmaxState (n + m) :=
  let m₂ : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y
  let mNew : ℝ := max st.maxLogit m₂
  let scale₁ : ℝ := Real.exp (st.maxLogit - mNew) * st.normSum
  let scale₂ : ℝ := Real.exp (m₂ - mNew)
  let ℓ₂ : ℝ := ∑ j : Fin m, Real.exp (y j - m₂)
  { maxLogit := mNew
    normSum := scale₁ + scale₂ * ℓ₂
    probs := l1Normalize (Fin.append (fun i ↦ scale₁ * st.probs i)
      (fun j ↦ Real.exp (y j - mNew))) }

private lemma sup'_append_eq_max {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)
        (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y) =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Fin.append x y) := by
  refine le_antisymm (max_le
    (Finset.sup'_le _ _ fun i _ ↦ by
      rw [← Fin.append_left x y i]; exact Finset.le_sup' (Fin.append x y) (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun j _ ↦ by
      rw [← Fin.append_right x y j]; exact Finset.le_sup' (Fin.append x y) (Finset.mem_univ _)))
    (Finset.sup'_le _ _ fun k _ ↦ Fin.addCases
      (fun i ↦ by
        rw [Fin.append_left]; exact le_max_of_le_left (Finset.le_sup' x (Finset.mem_univ i)))
      (fun j ↦ by
        rw [Fin.append_right]; exact le_max_of_le_right (Finset.le_sup' y (Finset.mem_univ j)))
      k)

/-- Exact block-append invariance of `OnlineSoftmaxState.update`: updating `ofLogits hn x` with
`y` produces the exact same `OnlineSoftmaxState (n + m)` as constructing `ofLogits` directly on
`Fin.append x y`. -/
theorem update_ofLogits {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (ofLogits hn x).update hm y = ofLogits (by omega) (Fin.append x y) := by
  set m₁ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  set m₂ : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y
  set mNew : ℝ := max m₁ m₂
  have hm_eq : mNew = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Fin.append x y) :=
    sup'_append_eq_max hn hm x y
  set ℓ₁ : ℝ := ∑ i : Fin n, Real.exp (x i - m₁)
  set ℓ₂ : ℝ := ∑ j : Fin m, Real.exp (y j - m₂)
  have hℓ₁_pos : 0 < ℓ₁ :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_eq : Real.exp (m₁ - mNew) * ℓ₁ + Real.exp (m₂ - mNew) * ℓ₂ =
      ∑ k : Fin (n + m), Real.exp (Fin.append x y k - mNew) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ℓ₁, ℓ₂, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> (rw [← Real.exp_add]; ring_nf)
  have hvec_eq : Fin.append
      (fun i ↦ (Real.exp (m₁ - mNew) * ℓ₁) * (ofLogits hn x).probs i)
      (fun j ↦ Real.exp (y j - mNew)) = fun k ↦ Real.exp (Fin.append x y k - mNew) := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left, ofLogits_probs_apply]
      change (Real.exp (m₁ - mNew) * ℓ₁) * (Real.exp (x i - m₁) / ℓ₁) = Real.exp (x i - mNew)
      rw [mul_assoc, mul_div_cancel₀ _ hℓ₁_pos.ne', ← Real.exp_add]; ring_nf
    · rw [Fin.append_right, Fin.append_right]
  ext k
  · exact hm_eq
  · exact hsum_eq.trans (by simp only [ofLogits, ← hm_eq])
  · dsimp only [update, ofLogits]
    rw [← hm_eq]
    exact congrArg (fun f ↦ l1Normalize f k) hvec_eq

end OnlineSoftmaxState

/-- One-pass online softmax update combining a prefix logit block `x : Fin n → ℝ` (`hn : 0 < n`)
with a new logit block `y : Fin m → ℝ` (`hm : 0 < m`) via running maximum rescaling and
coordinatewise $\ell_1$-normalization. -/
noncomputable def onlineSoftmaxUpdate {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin (n + m) → ℝ :=
  let μ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  let ω : ℝ := ∑ i : Fin n, Real.exp (x i - μ)
  let s : Fin n → ℝ := softmaxVec x
  let μHat : ℝ := max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)
  let αHat : ℝ := Real.exp (μ - μHat) * ω
  let eHat : Fin m → ℝ := fun j ↦ Real.exp (y j - μHat)
  let ωHat : ℝ := αHat + ∑ j : Fin m, eHat j
  fun k ↦ Fin.append (fun i ↦ αHat * s i) eHat k / ωHat

/-- Definitional expansion of `onlineSoftmaxUpdate`. -/
theorem onlineSoftmaxUpdate_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    onlineSoftmaxUpdate hn hm x y =
      let μ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
      let ω : ℝ := ∑ i : Fin n, Real.exp (x i - μ)
      let s : Fin n → ℝ := softmaxVec x
      let μHat : ℝ := max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)
      let αHat : ℝ := Real.exp (μ - μHat) * ω
      let eHat : Fin m → ℝ := fun j ↦ Real.exp (y j - μHat)
      let ωHat : ℝ := αHat + ∑ j : Fin m, eHat j
      fun k ↦ Fin.append (fun i ↦ αHat * s i) eHat k / ωHat := rfl

/-- Representation of `onlineSoftmaxUpdate hn hm x y` as `l1Normalize` applied to the rescaled
positive vector `Fin.append (fun i ↦ αHat * s i) eHat`. -/
theorem onlineSoftmaxUpdate_eq_l1Normalize {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    let μ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
    let ω : ℝ := ∑ i : Fin n, Real.exp (x i - μ)
    let s : Fin n → ℝ := softmaxVec x
    let μHat : ℝ := max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)
    let αHat : ℝ := Real.exp (μ - μHat) * ω
    let eHat : Fin m → ℝ := fun j ↦ Real.exp (y j - μHat)
    onlineSoftmaxUpdate hn hm x y =
      l1Normalize (Fin.append (fun i ↦ αHat * s i) eHat) := by
  intro μ ω s μHat αHat eHat
  have hω_pos : 0 < ω :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hα_pos : 0 < αHat := mul_pos (Real.exp_pos _) hω_pos
  have hz_pos : ∀ k : Fin (n + m), 0 < Fin.append (fun i ↦ αHat * s i) eHat k :=
    Fin.addCases
      (fun i ↦ by rw [Fin.append_left]; exact mul_pos hα_pos (softmaxVec_pos x i))
      (fun j ↦ by rw [Fin.append_right]; exact Real.exp_pos _)
  have hsum_eq : ∑ k : Fin (n + m), Fin.append (fun i ↦ αHat * s i) eHat k =
      αHat + ∑ j : Fin m, eHat j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum]
    rw [sum_softmaxVec_eq_one hn x, mul_one]
  ext k
  rw [onlineSoftmaxUpdate_def, l1Normalize_eq_div_sum_of_pos hz_pos k, hsum_eq]

/-- Exact equivalence of the two-block online softmax update `onlineSoftmaxUpdate hn hm x y` with
full softmax `softmaxVec (Fin.append x y)`. -/
theorem onlineSoftmaxUpdate_eq_softmaxVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    onlineSoftmaxUpdate hn hm x y = softmaxVec (Fin.append x y) := by
  let st := OnlineSoftmaxState.ofLogits hn x
  have hprobs : st.probs = softmaxVec x :=
    OnlineSoftmaxState.ofLogits_probs_eq_softmaxVec hn x
  have hupd : (st.update hm y).probs = onlineSoftmaxUpdate hn hm x y := by
    rw [onlineSoftmaxUpdate_eq_l1Normalize hn hm x y, ← hprobs]
    rfl
  have hfull := congrArg OnlineSoftmaxState.probs
    (OnlineSoftmaxState.update_ofLogits hn hm x y)
  rw [hupd, OnlineSoftmaxState.ofLogits_probs_eq_softmaxVec (by omega)
    (Fin.append x y)] at hfull
  exact hfull

end OnlineSoftmaxRecurrence

/-! ### Fréchet Differentiability and Jacobian of `l1Normalize` on $(0, \infty)^n$ -/

section L1NormalizeFDeriv

/-- Entry `(l, i)` of the Jacobian matrix of `l1Normalize` at `z : Fin n → ℝ`:
$((\text{if } l = i \text{ then } 1 \text{ else } 0) - \mathrm{l1Normalize}(z)_l) / \sum_k z_k$. -/
noncomputable def l1NormalizeJacobian {n : ℕ} (z : Fin n → ℝ) (l i : Fin n) : ℝ :=
  ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) / ∑ k : Fin n, z k

/-- Definitional expansion of `l1NormalizeJacobian`. -/
theorem l1NormalizeJacobian_def {n : ℕ} (z : Fin n → ℝ) (l i : Fin n) :
    l1NormalizeJacobian z l i =
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) / ∑ k : Fin n, z k := rfl

/-- Pointwise evaluation formula for `l1NormalizeJacobian`. -/
@[simp, grind =]
theorem l1NormalizeJacobian_apply {n : ℕ} (z : Fin n → ℝ) (l i : Fin n) :
    l1NormalizeJacobian z l i =
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) / ∑ k : Fin n, z k := rfl

/-- Diagonal scaling identity on the positive orthant: multiplying `l1NormalizeJacobian z l i` by
`z i` yields $((\text{if } l = i \text{ then } 1 \text{ else } 0) - p_l) p_i$ where
$p = \mathrm{l1Normalize}(z)$. -/
theorem l1NormalizeJacobian_mul_diag {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) (l i : Fin n) :
    l1NormalizeJacobian z l i * z i =
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i := by
  rw [l1NormalizeJacobian_apply, l1Normalize_eq_div_sum_of_pos hz i, div_mul_eq_mul_div,
    mul_div_assoc]

/-- Continuous linear map `(Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` representing the Fréchet derivative of
`l1Normalize` at `z`. -/
noncomputable def l1NormalizeFDeriv {n : ℕ} (z : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun l ↦
    ∑ i : Fin n, l1NormalizeJacobian z l i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional expansion of `l1NormalizeFDeriv`. -/
theorem l1NormalizeFDeriv_def {n : ℕ} (z : Fin n → ℝ) :
    l1NormalizeFDeriv z =
      ContinuousLinearMap.pi fun l ↦
        ∑ i : Fin n, l1NormalizeJacobian z l i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

/-- Coordinatewise application formula for `l1NormalizeFDeriv`. -/
@[simp, grind =]
theorem l1NormalizeFDeriv_apply {n : ℕ} (z v : Fin n → ℝ) (l : Fin n) :
    l1NormalizeFDeriv z v l = ∑ i : Fin n, l1NormalizeJacobian z l i * v i := by
  simp [l1NormalizeFDeriv]

/-- On the open positive orthant `{z | ∀ i, 0 < z i}`, `l1Normalize` is Fréchet differentiable at
`z` with derivative `l1NormalizeFDeriv z`. -/
theorem hasFDerivAt_l1Normalize {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) :
    HasFDerivAt (l1Normalize (n := n)) (l1NormalizeFDeriv z) z := by
  by_cases hn : n = 0
  · subst hn
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, show (fun h : Fin 0 → ℝ ↦
      l1Normalize (z + h) - l1Normalize z - l1NormalizeFDeriv z h) = 0 from funext fun _ ↦
      funext fun i ↦ Fin.elim0 i]
    exact Asymptotics.isLittleO_zero _ _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hpos_nhds : ∀ᶠ w in 𝓝 z, ∀ i, 0 < w i := eventually_all.mpr
      fun i ↦ (continuous_apply i).continuousAt.eventually (isOpen_Ioi.mem_nhds (hz i))
    refine HasFDerivAt.congr_of_eventuallyEq ?_
      (hpos_nhds.mono fun w hw ↦ funext fun l ↦ l1Normalize_eq_div_sum_of_pos hw l)
    rw [l1NormalizeFDeriv_def, hasFDerivAt_pi]
    intro l
    let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun k ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
    have hS : HasFDerivAt (fun w : Fin n → ℝ ↦ ∑ k : Fin n, w k) (∑ k : Fin n, proj k) z :=
      HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_apply k z
    have hS_pos : 0 < ∑ k : Fin n, z k :=
      Finset.sum_pos (fun k _ ↦ hz k) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hInv : HasFDerivAt (fun w : Fin n → ℝ ↦ (∑ k : Fin n, w k)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((∑ k : Fin n, z k) ^ 2)⁻¹)).comp
          (∑ k : Fin n, proj k)) z := (hasFDerivAt_inv hS_pos.ne').comp z hS
    have hDiv : HasFDerivAt (fun w : Fin n → ℝ ↦ w l / ∑ k : Fin n, w k)
        (z l • ((ContinuousLinearMap.toSpanSingleton ℝ (-((∑ k : Fin n, z k) ^ 2)⁻¹)).comp
          (∑ k : Fin n, proj k)) + (∑ k : Fin n, z k)⁻¹ • proj l) z := by
      simpa only [div_eq_mul_inv] using (hasFDerivAt_apply l z).fun_mul hInv
    refine hDiv.congr_fderiv ?_
    ext v
    simp only [proj, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hnum : (∑ i : Fin n, ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * v i) =
        v l - l1Normalize z l * ∑ i : Fin n, v i := by
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrhs : (∑ i : Fin n, l1NormalizeJacobian z l i * v i) =
        (v l - l1Normalize z l * ∑ i : Fin n, v i) / ∑ k : Fin n, z k := by
      simp_rw [l1NormalizeJacobian_apply, div_mul_eq_mul_div, ← Finset.sum_div, hnum]
    rw [hrhs, l1Normalize_eq_div_sum_of_pos hz l]
    field_simp
    ring

/-- Explicit coordinatewise Fréchet derivative formula for `l1Normalize` at any positive vector
`z`: `(fderiv ℝ l1Normalize z v) l = ∑ i, l1NormalizeJacobian z l i * v i`. -/
theorem fderiv_l1Normalize_apply {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    (v : Fin n → ℝ) (l : Fin n) :
    (fderiv ℝ (l1Normalize (n := n)) z v) l = ∑ i : Fin n, l1NormalizeJacobian z l i * v i := by
  rw [(hasFDerivAt_l1Normalize hz).fderiv, l1NormalizeFDeriv_apply]

end L1NormalizeFDeriv

/-! ### Non-Asymptotic Rational Perturbation Identity and Bounds on $(0, \infty)^n$ -/

section L1NormalizePerturbation

/-- Exact non-asymptotic rational perturbation identity on $(0, \infty)^n$: if `z` and `z'` are
coordinatewise positive with $z'_i = z_i (1 + \delta_i)$, then
$\mathrm{l1Normalize}(z')_l - \mathrm{l1Normalize}(z)_l$ equals the exact rational function of
$\delta$ with first-order numerator $\sum_i (\mathbf{1}_{l=i} - p_l) p_i \delta_i$ and
denominator $1 + \sum_i p_i \delta_i$ where $p = \mathrm{l1Normalize}(z)$. -/
theorem l1Normalize_sub_eq_of_pos {n : ℕ} {z z' δ : Fin n → ℝ}
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hδ : ∀ i, z' i = z i * (1 + δ i)) (l : Fin n) :
    l1Normalize z' l - l1Normalize z l =
      (∑ i : Fin n,
        ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i * δ i) /
        (1 + ∑ i : Fin n, l1Normalize z i * δ i) := by
  let S : ℝ := ∑ i : Fin n, z i
  let S' : ℝ := ∑ i : Fin n, z' i
  have hS_ne : S ≠ 0 := (Finset.sum_pos (fun i _ ↦ hz i) ⟨l, Finset.mem_univ l⟩).ne'
  have hS'_ne : S' ≠ 0 := (Finset.sum_pos (fun i _ ↦ hz' i) ⟨l, Finset.mem_univ l⟩).ne'
  have hS'_eq : S' = S + ∑ i : Fin n, z i * δ i := by
    calc
      S' = ∑ i : Fin n, (z i + z i * δ i) := Finset.sum_congr rfl fun i _ ↦ by rw [hδ i]; ring
      _ = S + ∑ i : Fin n, z i * δ i := Finset.sum_add_distrib
  have hsum_pδ : ∑ i : Fin n, l1Normalize z i * δ i = (S' - S) / S := by
    have h1 : (∑ i : Fin n, l1Normalize z i * δ i) = (∑ i : Fin n, z i * δ i) / S := by
      simp_rw [l1Normalize_eq_div_sum_of_pos hz, div_mul_eq_mul_div, ← Finset.sum_div]; rfl
    rw [h1, eq_sub_of_add_eq' hS'_eq.symm]
  have hnum : (∑ i : Fin n,
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i * δ i) =
      (z l * δ l) / S - (z l / S) * ((S' - S) / S) := by
    have hsplit : (∑ i : Fin n,
        ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i * δ i) =
        (∑ i : Fin n, (if l = i then l1Normalize z i * δ i else 0)) -
          ∑ i : Fin n, l1Normalize z l * (l1Normalize z i * δ i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hite : (∑ i : Fin n, (if l = i then l1Normalize z i * δ i else 0)) =
        l1Normalize z l * δ l := by simp
    rw [hsplit, hite, ← Finset.mul_sum, hsum_pδ, l1Normalize_eq_div_sum_of_pos hz l,
      div_mul_eq_mul_div]
  have hdenom : 1 + (S' - S) / S = S' / S := by field_simp; ring
  rw [hnum, hsum_pδ, hdenom, l1Normalize_eq_div_sum_of_pos hz' l,
    l1Normalize_eq_div_sum_of_pos hz l, hδ l, div_sub_div _ _ hS'_ne hS_ne,
    show ((z l * δ l) / S - (z l / S) * ((S' - S) / S)) / (S' / S) =
      (z l * δ l * S - z l * (S' - S)) / (S * S') by field_simp,
    div_eq_div_iff (mul_ne_zero hS'_ne hS_ne) (mul_ne_zero hS_ne hS'_ne)]
  ring

private lemma perturbation_core_bounds {n : ℕ} {z z' w : Fin n → ℝ} {W : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, |z' i - z i| ≤ z i * w i)
    (hW : ∀ i, w i ≤ W) (hW1 : W < 1) :
    (∀ i, 0 < z' i) ∧ 0 < 1 - W ∧
      ∀ l : Fin n,
        let δ : Fin n → ℝ := fun i ↦ (z' i - z i) / z i
        let N : ℝ := ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)
        let Sδ : ℝ := ∑ i : Fin n, l1Normalize z i * δ i
        l1Normalize z' l - l1Normalize z l = N / (1 + Sδ) ∧
        1 - W ≤ 1 + Sδ ∧
        |Sδ| ≤ W ∧
        |N| ≤ ∑ i : Fin n,
          |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i := by
  have h1W : 0 < 1 - W := sub_pos.mpr hW1
  have hz' : ∀ i, 0 < z' i := fun i ↦ by
    have hlow : -(z i * w i) ≤ z' i - z i := neg_le_of_abs_le (hw i)
    have hle : z i * (1 - W) ≤ z i * (1 - w i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hW i) 1) (hz i).le
    exact lt_of_lt_of_le (mul_pos (hz i) h1W) (by linarith)
  refine ⟨hz', h1W, fun l ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) l.isLt
  let δ : Fin n → ℝ := fun i ↦ (z' i - z i) / z i
  let N : ℝ := ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)
  let Sδ : ℝ := ∑ i : Fin n, l1Normalize z i * δ i
  have hδ : ∀ i, z' i = z i * (1 + δ i) := fun i ↦ by
    have hne : z i ≠ 0 := (hz i).ne'; dsimp [δ]; field_simp; ring
  have habs_δ : ∀ i, |δ i| ≤ w i := fun i ↦ by
    dsimp [δ]; rw [abs_div, abs_of_pos (hz i)]
    exact (div_le_iff₀ (hz i)).mpr (by simpa [mul_comm] using hw i)
  have hN_eq : N = ∑ i : Fin n,
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i * δ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hsub : z' i - z i = z i * δ i := (mul_div_cancel₀ _ (hz i).ne').symm
      rw [hsub, ← mul_assoc, l1NormalizeJacobian_mul_diag hz l i]
  have hdiff : l1Normalize z' l - l1Normalize z l = N / (1 + Sδ) := by
    rw [hN_eq]; exact l1Normalize_sub_eq_of_pos hz hz' hδ l
  have hSδ_abs : |Sδ| ≤ W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : Fin n, |l1Normalize z i * δ i|
        = ∑ i : Fin n, l1Normalize z i * |δ i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (l1Normalize_nonneg_of_nonneg (fun k ↦ (hz k).le) i)]
      _ ≤ ∑ i : Fin n, l1Normalize z i * W := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((habs_δ i).trans (hW i))
            (l1Normalize_nonneg_of_nonneg (fun k ↦ (hz k).le) i)
      _ = W := by rw [← Finset.sum_mul, sum_l1Normalize_eq_one_of_pos hn_pos hz, one_mul]
  have hN_abs : |N| ≤ ∑ i : Fin n,
      |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i := by
    rw [hN_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_δ i) (abs_nonneg _)
  exact ⟨hdiff, by linarith [neg_le_of_abs_le hSδ_abs], hSδ_abs, hN_abs⟩

/-- Non-asymptotic $(1 - W)^{-1}$-amplified componentwise perturbation bound for `l1Normalize` on
$(0, \infty)^n$. -/
theorem abs_l1Normalize_sub_le_of_pos {n : ℕ} {z z' w : Fin n → ℝ} {W : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, |z' i - z i| ≤ z i * w i)
    (hW : ∀ i, w i ≤ W) (hW1 : W < 1) :
    (∀ i, 0 < z' i) ∧ 0 < 1 - W ∧
      ∀ l : Fin n,
        |l1Normalize z' l - l1Normalize z l| ≤
          (1 / (1 - W)) *
            ∑ i : Fin n,
              |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i := by
  obtain ⟨hz', h1W, hcore⟩ := perturbation_core_bounds hz hw hW hW1
  refine ⟨hz', h1W, fun l ↦ ?_⟩
  obtain ⟨hdiff, hdenom_low, _, hN_abs⟩ := hcore l
  set N : ℝ := ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)
  set Sδ : ℝ := ∑ i : Fin n, l1Normalize z i * ((z' i - z i) / z i)
  rw [hdiff, abs_div, abs_of_pos (lt_of_lt_of_le h1W hdenom_low)]
  calc
    |N| / (1 + Sδ) ≤ (1 / (1 - W)) * |N| := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (abs_nonneg N) h1W hdenom_low
    _ ≤ (1 / (1 - W)) * ∑ i : Fin n,
          |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i :=
      mul_le_mul_of_nonneg_left hN_abs (one_div_nonneg.mpr h1W.le)

/-- Second-order remainder bound for `l1Normalize` on $(0, \infty)^n$: the discrepancy between
$\mathrm{l1Normalize}(z')_l - \mathrm{l1Normalize}(z)_l$ and the Fréchet linear approximation
$\sum_i J(z)_{l,i} (z'_i - z_i)$ is bounded by $(W / (1 - W))$ times the first-order sensitivity
sum. -/
theorem abs_l1Normalize_sub_first_order_le {n : ℕ} {z z' w : Fin n → ℝ} {W : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, |z' i - z i| ≤ z i * w i)
    (hW : ∀ i, w i ≤ W) (hW1 : W < 1) (l : Fin n) :
    |l1Normalize z' l - l1Normalize z l -
      ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)| ≤
      (W / (1 - W)) *
        ∑ i : Fin n,
          |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i := by
  obtain ⟨_, h1W, hcore⟩ := perturbation_core_bounds hz hw hW hW1
  obtain ⟨hdiff, hdenom_low, hSδ_abs, hN_abs⟩ := hcore l
  set N : ℝ := ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)
  set Sδ : ℝ := ∑ i : Fin n, l1Normalize z i * ((z' i - z i) / z i)
  have hdenom_pos : 0 < 1 + Sδ := lt_of_lt_of_le h1W hdenom_low
  have hrem : l1Normalize z' l - l1Normalize z l - N = -(N * Sδ) / (1 + Sδ) := by
    have hne : 1 + Sδ ≠ 0 := hdenom_pos.ne'; rw [hdiff]; field_simp; ring
  have hW_nonneg : 0 ≤ W := le_trans (abs_nonneg Sδ) hSδ_abs
  rw [hrem, abs_div, abs_neg, abs_mul, abs_of_pos hdenom_pos]
  calc
    |N| * |Sδ| / (1 + Sδ) ≤ (W / (1 - W)) * |N| := by
      rw [div_mul_eq_mul_div, mul_comm W |N|]
      exact div_le_div₀ (mul_nonneg (abs_nonneg N) hW_nonneg)
        (mul_le_mul_of_nonneg_left hSδ_abs (abs_nonneg N)) h1W hdenom_low
    _ ≤ (W / (1 - W)) * ∑ i : Fin n,
          |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i :=
      mul_le_mul_of_nonneg_left hN_abs (div_nonneg hW_nonneg h1W.le)

/-- First-order plus quadratic remainder bound for `l1Normalize` on $(0, \infty)^n$. -/
theorem abs_l1Normalize_sub_le_first_order_add_sq {n : ℕ} {z z' w : Fin n → ℝ} {W : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, |z' i - z i| ≤ z i * w i)
    (hW : ∀ i, w i ≤ W) (hW1 : W < 1) (l : Fin n) :
    |l1Normalize z' l - l1Normalize z l| ≤
      |∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)| +
        (W / (1 - W)) *
          ∑ i : Fin n,
            |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i| * w i := by
  set N : ℝ := ∑ i : Fin n, l1NormalizeJacobian z l i * (z' i - z i)
  rw [show l1Normalize z' l - l1Normalize z l = N + (l1Normalize z' l - l1Normalize z l - N) by
    ring]
  exact (abs_add_le _ _).trans
    (add_le_add_right (abs_l1Normalize_sub_first_order_le hz hw hW hW1 l) _)

private lemma isBigO_l1Normalize_aux {n : ℕ} {z : Fin n → ℝ}
    {z' : ℝ → Fin n → ℝ} (hz' : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ i, |z' W i - z i| ≤ z i * W) :
    ∀ᶠ W : ℝ in 𝓝[>] (0 : ℝ),
      0 < W ∧ W < 1 ∧ 1 / (1 - W) ≤ 2 ∧ ∀ i, |z' W i - z i| ≤ z i * W := by
  have hhalf : ∀ᶠ W : ℝ in 𝓝[>] (0 : ℝ), W < 1 / 2 :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hz', hhalf, self_mem_nhdsWithin] with W hW_bound hW_half hW_pos
  exact ⟨hW_pos, lt_trans hW_half (by norm_num),
    by rw [div_le_iff₀ (by linarith)]; linarith, hW_bound⟩

/-- Asymptotic $O(W^2)$ remainder rate as $W \to 0^+$ for the first-order Fréchet approximation
of `l1Normalize` under relative coordinate perturbations $|z'_i(W) - z_i| \le z_i W$. -/
theorem isBigO_l1Normalize_sub_first_order {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    {z' : ℝ → Fin n → ℝ} (hz' : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ i, |z' W i - z i| ≤ z i * W)
    (l : Fin n) :
    (fun W ↦ l1Normalize (z' W) l - l1Normalize z l -
      ∑ i : Fin n, l1NormalizeJacobian z l i * (z' W i - z i)) =O[𝓝[>] (0 : ℝ)]
      (fun W ↦ W ^ 2) := by
  let S : ℝ := ∑ i : Fin n, |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i|
  refine Asymptotics.isBigO_iff.mpr ⟨2 * S, ?_⟩
  filter_upwards [isBigO_l1Normalize_aux hz'] with W ⟨_, hW1, hinv_le, hW_bound⟩
  have hrem := abs_l1Normalize_sub_first_order_le hz hW_bound (fun _ ↦ le_rfl) hW1 l
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg W)]
  calc
    |l1Normalize (z' W) l - l1Normalize z l -
        ∑ i : Fin n, l1NormalizeJacobian z l i * (z' W i - z i)|
      ≤ (W / (1 - W)) * (S * W) := by simpa only [S, ← Finset.sum_mul] using hrem
    _ = (1 / (1 - W)) * S * W ^ 2 := by ring
    _ ≤ (2 * S) * W ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hS) (sq_nonneg W)

/-- Asymptotic $O(W)$ perturbation rate as $W \to 0^+$ for `l1Normalize` under relative
coordinate perturbations $|z'_i(W) - z_i| \le z_i W$. -/
theorem isBigO_l1Normalize_sub {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    {z' : ℝ → Fin n → ℝ} (hz' : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ i, |z' W i - z i| ≤ z i * W)
    (l : Fin n) :
    (fun W ↦ l1Normalize (z' W) l - l1Normalize z l) =O[𝓝[>] (0 : ℝ)] id := by
  let S : ℝ := ∑ i : Fin n, |((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i|
  refine Asymptotics.isBigO_iff.mpr ⟨2 * S, ?_⟩
  filter_upwards [isBigO_l1Normalize_aux hz'] with W ⟨hW_pos, hW1, hinv_le, hW_bound⟩
  have hbound := (abs_l1Normalize_sub_le_of_pos hz hW_bound (fun _ ↦ le_rfl) hW1).2.2 l
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hW_pos]
  calc
    |l1Normalize (z' W) l - l1Normalize z l|
      ≤ (1 / (1 - W)) * (S * W) := by simpa only [S, ← Finset.sum_mul] using hbound
    _ = (1 / (1 - W)) * S * W := by ring
    _ ≤ (2 * S) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hS) hW_pos.le

end L1NormalizePerturbation

end Papers.arxiv_2609_39361
