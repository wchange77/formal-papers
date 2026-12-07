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

public import Papers.arxiv_2601_10808.ABSPolarCode

import Mathlib.Tactic.Ring

/-!
# Intermediate Layer Vectors and Four-Branch Recurrence

This module formalizes the intermediate component vectors $u_i^{(\lambda)}$ across polarization
layers $\lambda = m, m - 1, \dots, 0$ from Section 2.4 of Mikhail Chernikov and Peter Trifonov,
*"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`):

1. **Single-layer state transitions**: `layerStateStep`, `layerState`, and `layerVec`.
2. **Equivalence with matrix encoding**: `layerState_eq_vecMul_absGeneratorMatrix` and
   `layerVec_zero_eq_vecMul` proving $u_1^{(0)} = u G_m^{\mathrm{ABS}+}$.
3. **Four-branch recurrence**: `layerVec_succ_eq` formalizing
   `\label{eq:abs-component-vectors}`--`\label{eq:abs-component-vectors-4}` and its classical
   Arıkan specialization `\label{eq:arikan-component-vectors}` (`layerVec_succ_empty_eq`).

## Main declarations

* `Papers.arxiv_2601_10808.layerStateStep`, `Papers.arxiv_2601_10808.layerState`,
  `Papers.arxiv_2601_10808.layerVec`
* `Papers.arxiv_2601_10808.vecMul_preTransform_mul_one_kronecker_arikan`
* `Papers.arxiv_2601_10808.layerState_eq_vecMul_absGeneratorMatrix`,
  `Papers.arxiv_2601_10808.layerVec_zero_eq_vecMul`
* `Papers.arxiv_2601_10808.layerVec_succ_eq`,
  `Papers.arxiv_2601_10808.layerVec_succ_empty_eq`

## Source correspondence

* Section 2.4: `layerVec_succ_empty_eq`.
* Section 2.4 (`\label{eq:abs-component-vectors}`--`\label{eq:abs-component-vectors-4}`):
  `layerState`, `layerVec`, `layerVec_zero_eq_vecMul`, `layerVec_succ_eq`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset

private theorem mul_pow_add_lt {a b p q r : ℕ} (ha : a < p) (hb : b < q) (h : p * q = r) :
    a * q + b < r := by
  calc a * q + b
      < a * q + q := Nat.add_lt_add_left hb (a * q)
    _ = (a + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ p * q := Nat.mul_le_mul_right q ha
    _ = r := h

/-- Single backward polarization-layer step updating state vector $U^{(\lambda+1)}$ to
$U^{(\lambda)}$ at depth $d = m - \lambda - 1$. -/
def layerStateStep (layers : (lam : ℕ) → ABSLayerSpec lam) (m d : ℕ)
    (prev : Fin (2 ^ m) → ZMod 2) : Fin (2 ^ m) → ZMod 2 :=
  if h : d < m then
    let lam := m - (d + 1)
    let step :=
      absPreTransform (layers (lam + 1)) *
        kroneckerRight (1 : Matrix (Fin (2 ^ lam)) (Fin (2 ^ lam)) (ZMod 2))
          arikanKernel (Nat.pow_succ 2 lam).symm
    let fullStep :=
      kroneckerRight step (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) (ZMod 2))
        (by
          have hsub : m - (d + 1) + 1 + d = m := by omega
          rw [← pow_add, hsub])
    prev ᵥ* fullStep
  else
    prev

/-- Layer-by-layer state vector $U^{(\lambda)} \in \mathbb{F}_2^{2^m}$ defined backward from
$U^{(m)} = u$ by
$U^{(\lambda)} = U^{(\lambda+1)} Q_{\lambda+1}^{\mathrm{ABS}+} (I_{2^\lambda} \otimes F)$,
where the $i$-th block ($1 \le i \le 2^\lambda$, 0-based `i - 1`) of length $2^{m-\lambda}$ is
$u_i^{(\lambda)}$. -/
def layerState (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (u : Fin (2 ^ m) → ZMod 2)
    (d : ℕ) : Fin (2 ^ m) → ZMod 2 :=
  Nat.rec u (layerStateStep layers m) d

@[simp]
theorem layerState_zero (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) :
    layerState layers m u 0 = u := by
  rfl

theorem layerState_succ_of_lt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) (d : ℕ) (hd : d < m)
    (hpow : 2 ^ (m - (d + 1) + 1) * 2 ^ d = 2 ^ m) :
    layerState layers m u (d + 1) =
      layerState layers m u d ᵥ*
        kroneckerRight
          (absPreTransform (layers (m - (d + 1) + 1)) *
            kroneckerRight (1 : Matrix (Fin (2 ^ (m - (d + 1))))
              (Fin (2 ^ (m - (d + 1)))) (ZMod 2))
              arikanKernel (Nat.pow_succ 2 (m - (d + 1))).symm)
          (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) (ZMod 2))
          hpow := by
  simp [layerState, layerStateStep, hd]

/-- The $i$-th component vector $u_i^{(\lambda)} \in \mathbb{F}_2^{2^{m-\lambda}}$
(with 1-based phase $1 \le i \le 2^\lambda$ and depth $d = m - \lambda$) extracted from
`layerState`. -/
def layerVec (layers : (lam : ℕ) → ABSLayerSpec lam) (m d i : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) (β : Fin (2 ^ d)) : ZMod 2 :=
  if h : (i - 1) * 2 ^ d + β.val < 2 ^ m then
    layerState layers m u d ⟨(i - 1) * 2 ^ d + β.val, h⟩
  else
    0

/-- Definitional unfolding of `layerVec`. -/
theorem layerVec_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m d i : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) (β : Fin (2 ^ d)) :
    layerVec layers m d i u β =
      if h : (i - 1) * 2 ^ d + β.val < 2 ^ m then
        layerState layers m u d ⟨(i - 1) * 2 ^ d + β.val, h⟩
      else
        0 := by
  rfl

/-- Splitting a vector `x : Fin (p * 2) → ZMod 2` across `Q * (I_p ⊗ F)` into its 1-based blocks
of size 1 (equivalently, pairs `(2i-1, 2i)`). -/
theorem vecMul_preTransform_mul_one_kronecker_arikan {k : ℕ} (L : ABSLayerSpec (k + 1))
    (x : Fin (2 ^ (k + 1)) → ZMod 2) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) :
    let M :=
      absPreTransform L *
        kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
          arikanKernel (Nat.pow_succ 2 k).symm
    let p0 : Fin (2 ^ (k + 1)) := ⟨2 * (i - 1), by omega⟩
    let p1 : Fin (2 ^ (k + 1)) := ⟨2 * (i - 1) + 1, by omega⟩
    (x ᵥ* M) p0 =
      (if hs : 2 * i ∈ L.swapSet then
        x ⟨2 * (i - 1), by omega⟩ + x ⟨2 * i, (L.swap_mem_bounds (2 * i) hs).2⟩
      else if ha : 2 * i ∈ L.addSet then
        x ⟨2 * (i - 1), by omega⟩ + x ⟨2 * (i - 1) + 1, by omega⟩ +
          x ⟨2 * i, (L.add_mem_bounds (2 * i) ha).2⟩
      else if hsp : 2 * (i - 1) ∈ L.swapSet then
        x ⟨2 * (i - 1) - 1, by
          have hb := L.swap_mem_bounds (2 * (i - 1)) hsp
          omega⟩ +
          x ⟨2 * (i - 1) + 1, by omega⟩
      else
        x ⟨2 * (i - 1), by omega⟩ + x ⟨2 * (i - 1) + 1, by omega⟩) ∧
    (x ᵥ* M) p1 =
      (if hs : 2 * i ∈ L.swapSet then
        x ⟨2 * i, (L.swap_mem_bounds (2 * i) hs).2⟩
      else if ha : 2 * i ∈ L.addSet then
        x ⟨2 * (i - 1) + 1, by omega⟩ + x ⟨2 * i, (L.add_mem_bounds (2 * i) ha).2⟩
      else
        x ⟨2 * (i - 1) + 1, by omega⟩) := by
  dsimp only
  rw [← Matrix.vecMul_vecMul]
  set v := x ᵥ* absPreTransform L
  let q0 : Fin (2 ^ (k + 1)) := ⟨(i - 1) * 2 + 0, by omega⟩
  let q1 : Fin (2 ^ (k + 1)) := ⟨(i - 1) * 2 + 1, by omega⟩
  have hprod : (2 ^ k) * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) := finProdFinEquiv.trans (finCongr hprod)
  let rIdx : Fin (2 ^ k) := ⟨i - 1, by omega⟩
  have heq0 : e (rIdx, 0) = q0 := by
    ext; simp [e, rIdx, q0, Nat.mul_comm]
  have heq1 : e (rIdx, 1) = q1 := by
    ext; simp [e, rIdx, q1, Nat.add_comm, Nat.mul_comm]
  have hv_pair : ∀ (b : Fin 2) (hb : (i - 1) * 2 + b.val < 2 ^ (k + 1)),
      (v ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
        arikanKernel hprod) ⟨(i - 1) * 2 + b.val, hb⟩ =
      v q0 * arikanKernel 0 b + v q1 * arikanKernel 1 b := by
    intro b hb
    have hidx_e : (⟨(i - 1) * 2 + b.val, hb⟩ : Fin (2 ^ (k + 1))) = e (rIdx, b) := by
      ext; simp [e, rIdx, Nat.add_comm, Nat.mul_comm]
    rw [hidx_e]
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single rIdx]
    · rw [Fin.sum_univ_two, kroneckerRight_apply_equiv, kroneckerRight_apply_equiv,
        Matrix.one_apply_eq, one_mul, one_mul, heq0, heq1]
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [kroneckerRight_apply_equiv, Matrix.one_apply_ne hr, zero_mul, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hp0_eq : (⟨2 * (i - 1), by omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨(i - 1) * 2 + (0 : Fin 2).val, by omega⟩ := by ext; simp; omega
  have hp1_eq : (⟨2 * (i - 1) + 1, by omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨(i - 1) * 2 + (1 : Fin 2).val, by omega⟩ := by ext; simp; omega
  have hm0 : (v ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel hprod) ⟨2 * (i - 1), by omega⟩ = v q0 + v q1 := by
    rw [hp0_eq, hv_pair 0 (by omega), arikanKernel_zero_zero, arikanKernel_one_zero,
      mul_one, mul_one]
  have hm1 : (v ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel hprod) ⟨2 * (i - 1) + 1, by omega⟩ = v q1 := by
    rw [hp1_eq, hv_pair 1 (by omega), arikanKernel_zero_one, arikanKernel_one_one, mul_zero,
      zero_add, mul_one]
  have hq0_odd : ¬ Even (q0.val + 1) := by
    simp only [q0, Nat.not_even_iff_odd]
    exact ⟨i - 1, by omega⟩
  have hq0_not_swap : q0.val + 1 ∉ L.swapSet := fun h ↦ hq0_odd (L.swap_even _ h)
  have hq0_not_add : q0.val + 1 ∉ L.addSet := fun h ↦ hq0_odd (L.add_even _ h)
  have hq0_val : q0.val = 2 * (i - 1) := by simp [q0]; omega
  have hq1_val : q1.val + 1 = 2 * i := by simp [q1]; omega
  have hvq0 : v q0 =
      if hs : 2 * (i - 1) ∈ L.swapSet then
        x ⟨2 * (i - 1) - 1, by
          have hb := L.swap_mem_bounds (2 * (i - 1)) hs
          omega⟩
      else
        x ⟨2 * (i - 1), by omega⟩ := by
    dsimp only [v]
    rw [vecMul_absPreTransform L x q0]
    simp only [hq0_not_swap, hq0_not_add, ↓reduceDIte]
    by_cases hs : 2 * (i - 1) ∈ L.swapSet
    · have hs' : q0.val ∈ L.swapSet := by simpa [hq0_val] using hs
      simp only [hs, hs', ↓reduceDIte]
      congr 1; ext; simp [hq0_val]
    · have hs' : q0.val ∉ L.swapSet := by simpa [hq0_val] using hs
      simp only [hs, hs', ↓reduceDIte]
      congr 1; ext; simp [hq0_val]
  have hvq1 : v q1 =
      if hs : 2 * i ∈ L.swapSet then
        x ⟨2 * i, (L.swap_mem_bounds (2 * i) hs).2⟩
      else if ha : 2 * i ∈ L.addSet then
        x ⟨2 * (i - 1) + 1, by omega⟩ + x ⟨2 * i, (L.add_mem_bounds (2 * i) ha).2⟩
      else
        x ⟨2 * (i - 1) + 1, by omega⟩ := by
    dsimp only [v]
    rw [vecMul_absPreTransform L x q1]
    have hq1_not_swap' : q1.val ∉ L.swapSet := by
      have : q1.val = q0.val + 1 := rfl
      rw [this]
      exact hq0_not_swap
    simp only [hq1_not_swap', ↓reduceDIte]
    by_cases hs : 2 * i ∈ L.swapSet
    · have hs' : q1.val + 1 ∈ L.swapSet := by simpa [hq1_val] using hs
      simp only [hs, hs', ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp [q1]; omega))
    · have hs' : q1.val + 1 ∉ L.swapSet := by simpa [hq1_val] using hs
      simp only [hs, hs', ↓reduceDIte]
      by_cases ha : 2 * i ∈ L.addSet
      · have ha' : q1.val + 1 ∈ L.addSet := by simpa [hq1_val] using ha
        simp only [ha, ha', ↓reduceDIte]
        congr 1
        · exact congrArg x (Fin.ext (by simp [q1]; omega))
        · exact congrArg x (Fin.ext (by simp [q1]; omega))
      · have ha' : q1.val + 1 ∉ L.addSet := by simpa [hq1_val] using ha
        simp only [ha, ha', ↓reduceDIte]
        exact congrArg x (Fin.ext (by simp [q1]; omega))
  constructor
  · rw [hm0, hvq0, hvq1]
    by_cases hs2i : 2 * i ∈ L.swapSet
    · have hnot_prev : 2 * (i - 1) ∉ L.swapSet := by
        intro hprev
        have hsep := L.sep_four (L.mem_allSet.mpr (Or.inl hs2i))
          (L.mem_allSet.mpr (Or.inl hprev)) (by omega)
        omega
      simp only [hs2i, hnot_prev, ↓reduceDIte]
    · by_cases ha2i : 2 * i ∈ L.addSet
      · have hnot_prev : 2 * (i - 1) ∉ L.swapSet := by
          intro hprev
          have hsep := L.sep_four (L.mem_allSet.mpr (Or.inr ha2i))
            (L.mem_allSet.mpr (Or.inl hprev)) (by omega)
          omega
        simp only [hs2i, ha2i, hnot_prev, ↓reduceDIte]
        ring
      · simp only [hs2i, ha2i, ↓reduceDIte]
        by_cases hsprev : 2 * (i - 1) ∈ L.swapSet
        · simp only [hsprev, ↓reduceDIte]
        · simp only [hsprev, ↓reduceDIte]
  · rw [hm1, hvq1]

/-- Row-vector multiplication against `M ⊗ I_q` acts slicewise on residue classes mod `q`. -/
theorem vecMul_kroneckerRight_one {p q r : ℕ} (M : Matrix (Fin p) (Fin p) (ZMod 2))
    (h : p * q = r) (v : Fin r → ZMod 2) (i : Fin p) (c : Fin q)
    (hic : i.val * q + c.val < r) :
    (v ᵥ* kroneckerRight M (1 : Matrix (Fin q) (Fin q) (ZMod 2)) h) ⟨i.val * q + c.val, hic⟩ =
      ∑ i₀ : Fin p, v ⟨i₀.val * q + c.val, by
        calc i₀.val * q + c.val < i₀.val * q + q := Nat.add_lt_add_left c.isLt _
          _ = i₀.val * q + 1 * q := by rw [Nat.one_mul]
          _ = (i₀.val + 1) * q := (Nat.add_mul i₀.val 1 q).symm
          _ ≤ p * q := Nat.mul_le_mul_right q i₀.isLt
          _ = r := h⟩ * M i₀ i := by
  let e : Fin p × Fin q ≃ Fin r := finProdFinEquiv.trans (finCongr h)
  have he_eq : ∀ (x : Fin p) (y : Fin q) (hxy : x.val * q + y.val < r),
      (⟨x.val * q + y.val, hxy⟩ : Fin r) = e (x, y) := by
    intro x y hxy
    ext
    simp [e, Nat.add_comm, Nat.mul_comm]
  rw [he_eq i c hic]
  simp only [Matrix.vecMul, dotProduct]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · rw [kroneckerRight_apply_equiv, Matrix.one_apply_eq, mul_one,
      he_eq i₀ c (mul_pow_add_lt i₀.isLt c.isLt h)]
  · intro c₀ _ hc₀
    rw [kroneckerRight_apply_equiv, Matrix.one_apply_ne hc₀, mul_zero, mul_zero]
  · intro hc_mem
    exact False.elim (hc_mem (Finset.mem_univ _))

private theorem layerState_succ_apply_eq (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m d lam : ℕ) (hlam : lam = m - (d + 1)) (hd : d < m)
    (u : Fin (2 ^ m) → ZMod 2)
    (r : Fin (2 ^ (lam + 1))) (c : Fin (2 ^ d)) (hpow : 2 ^ (lam + 1) * 2 ^ d = 2 ^ m) :
    layerState layers m u (d + 1) ⟨r.val * 2 ^ d + c.val, mul_pow_add_lt r.isLt c.isLt hpow⟩ =
      ∑ r₀ : Fin (2 ^ (lam + 1)),
        layerState layers m u d ⟨r₀.val * 2 ^ d + c.val, mul_pow_add_lt r₀.isLt c.isLt hpow⟩ *
          (absPreTransform (layers (lam + 1)) *
            kroneckerRight (1 : Matrix (Fin (2 ^ lam)) (Fin (2 ^ lam)) (ZMod 2))
              arikanKernel (Nat.pow_succ 2 lam).symm) r₀ r := by
  subst hlam
  rw [layerState_succ_of_lt layers m u d hd hpow,
    vecMul_kroneckerRight_one _ hpow _ r c (mul_pow_add_lt r.isLt c.isLt hpow)]

/-- At the final depth $d = m$ ($\lambda = 0$), `layerState layers m u m` equals
$u G_m^{\mathrm{ABS}+}$. -/
theorem layerState_eq_vecMul_absGeneratorMatrix (layers : (lam : ℕ) → ABSLayerSpec lam) :
    (m : ℕ) → ∀ (u : Fin (2 ^ m) → ZMod 2),
      layerState layers m u m = u ᵥ* absGeneratorMatrixAt layers m := by
  intro m
  induction m with
  | zero =>
      intro u
      simp [absGeneratorMatrixAt_zero]
  | succ k ih =>
      intro u
      have hprod : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
      set stepK :=
        absPreTransform (layers (k + 1)) *
          kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
            arikanKernel hprod
      have hstate1 : layerState layers (k + 1) u 1 = u ᵥ* stepK := by
        have hpow1 : 2 ^ (k + 1) * 2 ^ 0 = 2 ^ (k + 1) := by rw [pow_zero, mul_one]
        ext idx
        have hidx : idx = ⟨idx.val * 2 ^ 0 + (0 : Fin (2 ^ 0)).val,
            mul_pow_add_lt idx.isLt (0 : Fin (2 ^ 0)).isLt hpow1⟩ := by ext; simp
        rw [hidx, layerState_succ_apply_eq layers (k + 1) 0 k
          (by omega) (by omega) u idx 0 hpow1]
        simp [stepK, Matrix.vecMul, dotProduct]
      set v := u ᵥ* stepK
      let vEven : Fin (2 ^ k) → ZMod 2 := fun j ↦ v ⟨j.val * 2, by omega⟩
      let vOdd : Fin (2 ^ k) → ZMod 2 := fun j ↦ v ⟨j.val * 2 + 1, by omega⟩
      have hsplit : ∀ d ≤ k, ∀ (j : Fin (2 ^ k)) (b : Fin 2)
          (hj : j.val * 2 + b.val < 2 ^ (k + 1)),
          layerState layers (k + 1) u (d + 1) ⟨j.val * 2 + b.val, hj⟩ =
            if b = 0 then layerState layers k vEven d j
            else layerState layers k vOdd d j := by
        intro d hd
        induction d with
        | zero =>
            intro j b hj
            rw [hstate1]
            rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
            · simp [vEven]
            · simp [vOdd]
        | succ d' ihd =>
            intro j b hj
            set lam' := k - (d' + 1)
            set step :=
              absPreTransform (layers (lam' + 1)) *
                kroneckerRight (1 : Matrix (Fin (2 ^ lam')) (Fin (2 ^ lam')) (ZMod 2))
                  arikanKernel (Nat.pow_succ 2 lam').symm
            have hpow_d : 2 ^ (lam' + 1) * 2 ^ d' = 2 ^ k := by
              rw [← pow_add]; congr 1; omega
            have hpow_d' : 2 ^ d' * 2 ^ (lam' + 1) = 2 ^ k := by
              rw [← pow_add]; congr 1; omega
            have hpow_d1 : 2 ^ (lam' + 1) * 2 ^ (d' + 1) = 2 ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            let r : Fin (2 ^ (lam' + 1)) := ⟨j.val / 2 ^ d',
              Nat.div_lt_of_lt_mul (by rw [hpow_d']; exact j.isLt)⟩
            let c : Fin (2 ^ d') := ⟨j.val % 2 ^ d', Nat.mod_lt _ (by positivity)⟩
            have hj_eq : j.val = r.val * 2 ^ d' + c.val := by
              simpa [r, c, Nat.mul_comm] using (Nat.div_add_mod j.val (2 ^ d')).symm
            have hc'_lt : c.val * 2 + b.val < 2 ^ (d' + 1) := by
              have hc := c.isLt; have hb := b.isLt; rw [Nat.pow_succ]; omega
            let c' : Fin (2 ^ (d' + 1)) := ⟨c.val * 2 + b.val, hc'_lt⟩
            have hidx_eq : (⟨j.val * 2 + b.val, hj⟩ : Fin (2 ^ (k + 1))) =
                ⟨r.val * 2 ^ (d' + 1) + c'.val, mul_pow_add_lt r.isLt c'.isLt hpow_d1⟩ := by
              ext; simp only [c', Nat.pow_succ, hj_eq]; ring
            have hj_eq_k : j = ⟨r.val * 2 ^ d' + c.val, mul_pow_add_lt r.isLt c.isLt hpow_d⟩ :=
              Fin.ext hj_eq
            have hstep_k1 := layerState_succ_apply_eq layers (k + 1) (d' + 1) lam'
              (by omega) (by omega) u r c' hpow_d1
            rw [hidx_eq, hstep_k1]
            have hstep_k : ∀ w : Fin (2 ^ k) → ZMod 2,
                layerState layers k w (d' + 1) j =
                ∑ r₀ : Fin (2 ^ (lam' + 1)),
                  layerState layers k w d'
                    ⟨r₀.val * 2 ^ d' + c.val, mul_pow_add_lt r₀.isLt c.isLt hpow_d⟩ *
                    step r₀ r := by
              intro w
              have hs := layerState_succ_apply_eq layers k d' lam' rfl (by omega) w r c hpow_d
              rwa [← hj_eq_k] at hs
            have hterm : ∀ r₀ : Fin (2 ^ (lam' + 1)),
                layerState layers (k + 1) u (d' + 1)
                  ⟨r₀.val * 2 ^ (d' + 1) + c'.val, mul_pow_add_lt r₀.isLt c'.isLt hpow_d1⟩ =
                if b = 0 then
                  layerState layers k vEven d'
                    ⟨r₀.val * 2 ^ d' + c.val, mul_pow_add_lt r₀.isLt c.isLt hpow_d⟩
                else
                  layerState layers k vOdd d'
                    ⟨r₀.val * 2 ^ d' + c.val, mul_pow_add_lt r₀.isLt c.isLt hpow_d⟩ := by
              intro r₀
              let j₀ : Fin (2 ^ k) :=
                ⟨r₀.val * 2 ^ d' + c.val, mul_pow_add_lt r₀.isLt c.isLt hpow_d⟩
              have hj₀_b_lt : j₀.val * 2 + b.val < 2 ^ (k + 1) := by
                have hb := b.isLt; rw [Nat.pow_succ]; omega
              have hj₀_eq : (⟨r₀.val * 2 ^ (d' + 1) + c'.val,
                  mul_pow_add_lt r₀.isLt c'.isLt hpow_d1⟩ : Fin (2 ^ (k + 1))) =
                  ⟨j₀.val * 2 + b.val, hj₀_b_lt⟩ := by
                ext; simp only [j₀, c', Nat.pow_succ]; ring
              rw [hj₀_eq]
              exact ihd (by omega) j₀ b hj₀_b_lt
            simp_rw [hterm]
            split_ifs
            · exact (hstep_k vEven).symm
            · exact (hstep_k vOdd).symm
      ext idx
      have hprod' : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_succ]
      let j : Fin (2 ^ k) := ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by rw [hprod']; exact idx.isLt)⟩
      let b : Fin 2 := ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩
      have hjb_lt : j.val * 2 + b.val < 2 ^ (k + 1) := by
        have := Nat.div_add_mod idx.val 2
        have := idx.isLt
        omega
      have hidx : idx = ⟨j.val * 2 + b.val, hjb_lt⟩ := by
        ext
        have := Nat.div_add_mod idx.val 2
        simp only [j, b]
        omega
      rw [hidx, hsplit k le_rfl j b hjb_lt]
      rw [absGeneratorMatrixAt_succ_eq_preTransform_mul layers k, ← Matrix.vecMul_vecMul]
      change (if b = 0 then layerState layers k vEven k j else layerState layers k vOdd k j) =
        (v ᵥ* kroneckerRight (absGeneratorMatrixAt layers k)
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) hprod) ⟨j.val * 2 + b.val, hjb_lt⟩
      rw [vecMul_kroneckerRight_one (absGeneratorMatrixAt layers k) hprod v j b hjb_lt]
      rw [ih vEven, ih vOdd]
      clear hidx hjb_lt
      have hb_cases : b = 0 ∨ b = 1 := Fin.exists_fin_two.mp ⟨b, rfl⟩
      rcases hb_cases with hb0 | hb1
      · rw [hb0]
        simp only [↓reduceIte, Matrix.vecMul, dotProduct, vEven, Fin.val_zero, add_zero]
      · rw [hb1]
        simp only [one_ne_zero, ↓reduceIte, Matrix.vecMul, dotProduct, vOdd, Fin.val_one]

/-- At the root ($\lambda = 0$, depth $d = m$, phase $i = 1$), the intermediate vector
`layerVec layers m m 1 u` equals the encoded codeword $u G_m^{\mathrm{ABS}+}$. -/
theorem layerVec_zero_eq_vecMul {m : ℕ} (spec : ABSCodeSpec m) (u : Fin (2 ^ m) → ZMod 2) :
    layerVec spec.layer m m 1 u = u ᵥ* absGeneratorMatrix spec := by
  ext β
  simp only [layerVec_def, Nat.sub_self, zero_mul, zero_add, β.isLt, ↓reduceDIte]
  rw [layerState_eq_vecMul_absGeneratorMatrix spec.layer m u, absGeneratorMatrix_def]

/-- Four-branch component vector recurrence
(\eqref{eq:abs-component-vectors}--\eqref{eq:abs-component-vectors-4}): expressing
`layerVec layers m (d + 1) i u` at layer $\lambda = m - (d + 1)$ in terms of
`layerVec layers m d` at layer $\lambda + 1 = m - d$. -/
theorem layerVec_succ_eq (layers : (lam : ℕ) → ABSLayerSpec lam) (m d i : ℕ)
    (hd : d < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ (m - (d + 1)))
    (u : Fin (2 ^ m) → ZMod 2) (β : Fin (2 ^ d)) :
    let lam := m - (d + 1)
    let L := layers (lam + 1)
    let β0 : Fin (2 ^ (d + 1)) := ⟨β.val, by
      have := β.isLt; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : d ≤ d + 1); omega⟩
    let β1 : Fin (2 ^ (d + 1)) := ⟨β.val + 2 ^ d, by
      have := β.isLt; rw [Nat.pow_succ]; omega⟩
    (layerVec layers m (d + 1) i u β0 =
      if 2 * i ∈ L.swapSet then
        layerVec layers m d (2 * i - 1) u β + layerVec layers m d (2 * i + 1) u β
      else if 2 * i ∈ L.addSet then
        layerVec layers m d (2 * i - 1) u β + layerVec layers m d (2 * i) u β +
          layerVec layers m d (2 * i + 1) u β
      else if 2 * (i - 1) ∈ L.swapSet then
        layerVec layers m d (2 * i - 2) u β + layerVec layers m d (2 * i) u β
      else
        layerVec layers m d (2 * i - 1) u β + layerVec layers m d (2 * i) u β) ∧
    (layerVec layers m (d + 1) i u β1 =
      if 2 * i ∈ L.swapSet then
        layerVec layers m d (2 * i + 1) u β
      else if 2 * i ∈ L.addSet then
        layerVec layers m d (2 * i) u β + layerVec layers m d (2 * i + 1) u β
      else
        layerVec layers m d (2 * i) u β) := by
  intro lam L β0 β1
  have hpow_m : 2 ^ (lam + 1) * 2 ^ d = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hpow_m1 : 2 ^ lam * 2 ^ (d + 1) = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hilam : i - 1 < 2 ^ lam := by dsimp only [lam]; omega
  have hb0_lt : (i - 1) * 2 ^ (d + 1) + β0.val < 2 ^ m :=
    mul_pow_add_lt hilam β0.isLt hpow_m1
  have hb1_lt : (i - 1) * 2 ^ (d + 1) + β1.val < 2 ^ m :=
    mul_pow_add_lt hilam β1.isLt hpow_m1
  have hlhs0 : layerVec layers m (d + 1) i u β0 =
      layerState layers m u (d + 1) ⟨(i - 1) * 2 ^ (d + 1) + β0.val, hb0_lt⟩ := by
    simp [layerVec_def, hb0_lt]
  have hlhs1 : layerVec layers m (d + 1) i u β1 =
      layerState layers m u (d + 1) ⟨(i - 1) * 2 ^ (d + 1) + β1.val, hb1_lt⟩ := by
    simp [layerVec_def, hb1_lt]
  rw [hlhs0, hlhs1]
  set prev := layerState layers m u d
  set step :=
    absPreTransform L *
      kroneckerRight (1 : Matrix (Fin (2 ^ lam)) (Fin (2 ^ lam)) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 lam).symm
  have hstate_succ : layerState layers m u (d + 1) =
      prev ᵥ* kroneckerRight step (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) (ZMod 2)) hpow_m :=
    layerState_succ_of_lt layers m u d hd hpow_m
  rw [hstate_succ]
  let x : Fin (2 ^ (lam + 1)) → ZMod 2 := fun r ↦
    prev ⟨r.val * 2 ^ d + β.val, mul_pow_add_lt r.isLt β.isLt hpow_m⟩
  have h2i0_lt : 2 * (i - 1) < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; dsimp only [lam]; omega
  have h2i1_lt : 2 * (i - 1) + 1 < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; dsimp only [lam]; omega
  have hidx0 : (⟨(i - 1) * 2 ^ (d + 1) + β0.val, hb0_lt⟩ : Fin (2 ^ m)) =
      ⟨(2 * (i - 1)) * 2 ^ d + β.val, mul_pow_add_lt h2i0_lt β.isLt hpow_m⟩ := by
    ext; simp only [β0, Nat.pow_succ]; ring
  have hidx1 : (⟨(i - 1) * 2 ^ (d + 1) + β1.val, hb1_lt⟩ : Fin (2 ^ m)) =
      ⟨(2 * (i - 1) + 1) * 2 ^ d + β.val, mul_pow_add_lt h2i1_lt β.isLt hpow_m⟩ := by
    ext; simp only [β1, Nat.pow_succ]; ring
  rw [hidx0, hidx1,
    vecMul_kroneckerRight_one step hpow_m prev ⟨2 * (i - 1), h2i0_lt⟩ β,
    vecMul_kroneckerRight_one step hpow_m prev ⟨2 * (i - 1) + 1, h2i1_lt⟩ β]
  have h0_eq : (∑ i₀ : Fin (2 ^ (lam + 1)),
      prev ⟨i₀.val * 2 ^ d + β.val, mul_pow_add_lt i₀.isLt β.isLt hpow_m⟩ *
        step i₀ ⟨2 * (i - 1), h2i0_lt⟩) =
      (x ᵥ* step) ⟨2 * (i - 1), h2i0_lt⟩ := rfl
  have h1_eq : (∑ i₀ : Fin (2 ^ (lam + 1)),
      prev ⟨i₀.val * 2 ^ d + β.val, mul_pow_add_lt i₀.isLt β.isLt hpow_m⟩ *
        step i₀ ⟨2 * (i - 1) + 1, h2i1_lt⟩) =
      (x ᵥ* step) ⟨2 * (i - 1) + 1, h2i1_lt⟩ := rfl
  rw [h0_eq, h1_eq]
  obtain ⟨hstep0, hstep1⟩ := vecMul_preTransform_mul_one_kronecker_arikan L x i hi1 hi2
  have hx_eq : ∀ (q k : ℕ) (hk : k < 2 ^ (lam + 1)),
      k = q - 1 → q ≤ 2 ^ (lam + 1) → layerVec layers m d q u β = x ⟨k, hk⟩ := by
    intro q k hk haq _
    have hqm : (q - 1) * 2 ^ d + β.val < 2 ^ m :=
      mul_pow_add_lt (by omega : q - 1 < 2 ^ (lam + 1)) β.isLt hpow_m
    simp only [layerVec_def, hqm, ↓reduceDIte]
    exact congrArg prev (Fin.ext (by simp [haq]))
  constructor
  · rw [hstep0]
    by_cases hs : 2 * i ∈ L.swapSet
    · have hb := L.swap_mem_bounds (2 * i) hs
      simp only [hs, ↓reduceDIte, ↓reduceIte]
      rw [hx_eq (2 * i - 1) (2 * (i - 1)) _ (by omega) (by omega),
        hx_eq (2 * i + 1) (2 * i) _ rfl (by omega)]
    · by_cases ha : 2 * i ∈ L.addSet
      · have hb := L.add_mem_bounds (2 * i) ha
        simp only [hs, ha, ↓reduceDIte, ↓reduceIte]
        rw [hx_eq (2 * i - 1) (2 * (i - 1)) _ (by omega) (by omega),
          hx_eq (2 * i) (2 * (i - 1) + 1) _ (by omega) (by omega),
          hx_eq (2 * i + 1) (2 * i) _ rfl (by omega)]
      · by_cases hsp : 2 * (i - 1) ∈ L.swapSet
        · have hb := L.swap_mem_bounds (2 * (i - 1)) hsp
          simp only [hs, ha, hsp, ↓reduceDIte, ↓reduceIte]
          rw [hx_eq (2 * i - 2) (2 * (i - 1) - 1) _ (by omega) (by omega),
            hx_eq (2 * i) (2 * (i - 1) + 1) _ (by omega) (by omega)]
        · simp only [hs, ha, hsp, ↓reduceDIte, ↓reduceIte]
          rw [hx_eq (2 * i - 1) (2 * (i - 1)) _ (by omega) (by omega),
            hx_eq (2 * i) (2 * (i - 1) + 1) _ (by omega) (by omega)]
  · rw [hstep1]
    by_cases hs : 2 * i ∈ L.swapSet
    · have hb := L.swap_mem_bounds (2 * i) hs
      simp only [hs, ↓reduceDIte, ↓reduceIte]
      rw [hx_eq (2 * i + 1) (2 * i) _ rfl (by omega)]
    · by_cases ha : 2 * i ∈ L.addSet
      · have hb := L.add_mem_bounds (2 * i) ha
        simp only [hs, ha, ↓reduceDIte, ↓reduceIte]
        rw [hx_eq (2 * i) (2 * (i - 1) + 1) _ (by omega) (by omega),
          hx_eq (2 * i + 1) (2 * i) _ rfl (by omega)]
      · simp only [hs, ha, ↓reduceDIte, ↓reduceIte]
        rw [hx_eq (2 * i) (2 * (i - 1) + 1) _ (by omega) (by omega)]

/-- Classical Arıkan component-vector recurrence `\label{eq:arikan-component-vectors}` obtained
by specializing `layerVec_succ_eq` to empty layer specifications. -/
theorem layerVec_succ_empty_eq (m d i : ℕ)
    (hd : d < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ (m - (d + 1)))
    (u : Fin (2 ^ m) → ZMod 2) (β : Fin (2 ^ d)) :
    let layers := fun k ↦ ABSLayerSpec.empty k
    let β0 : Fin (2 ^ (d + 1)) := ⟨β.val, by
      have := β.isLt; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : d ≤ d + 1); omega⟩
    let β1 : Fin (2 ^ (d + 1)) := ⟨β.val + 2 ^ d, by
      have := β.isLt; rw [Nat.pow_succ]; omega⟩
    layerVec layers m (d + 1) i u β0 =
      layerVec layers m d (2 * i - 1) u β + layerVec layers m d (2 * i) u β ∧
    layerVec layers m (d + 1) i u β1 = layerVec layers m d (2 * i) u β := by
  have h := layerVec_succ_eq (fun k ↦ ABSLayerSpec.empty k) m d i hd hi1 hi2 u β
  simpa using h

end Papers.arxiv_2601_10808
