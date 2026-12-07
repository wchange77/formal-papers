module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete Cosine/Sine Spectral Basis and Frequency Bounds

This module establishes the 1D and 2D discrete cosine (DCT-II) and discrete sine (DST-I)
orthogonal bases used in the spectral Poisson potential and $H^{1/2}$ trace estimates for the
mesh-uniform discrete Babuška–Aziz inequality (`lem:babuska-aziz`).

## Main declarations

* `Papers.arxiv_2604_15398.cosMode`, `Papers.arxiv_2604_15398.sinMode`,
  `Papers.arxiv_2604_15398.sinHalfFreq`: discrete Neumann cosine and Dirichlet sine modes.
* `Papers.arxiv_2604_15398.sum_cosMode_mul_cosMode`,
  `Papers.arxiv_2604_15398.sum_sinMode_mul_sinMode`: exact $L_2$ orthogonality on `Fin m` and
  `Fin (m - 1)`.
* `Papers.arxiv_2604_15398.dctCoeff2D`, `Papers.arxiv_2604_15398.dct_reconstruct_2d`,
  `Papers.arxiv_2604_15398.dct_parseval_2d`: 2D discrete cosine transform and Parseval identity.
* `Papers.arxiv_2604_15398.sum_inv_sq_add_sq_sq_le`: uniform $O(k^{-3})$ spectral sum bound.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2604_15398

/-- Discrete Neumann cosine mode $\cos(k \pi (a + 1/2) / m)$. -/
def cosMode (m k a : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi * ((a : ℝ) + 1 / 2) / m)

/-- Discrete Dirichlet sine mode $\sin(k \pi i / m)$. -/
def sinMode (m k i : ℕ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * (i : ℝ) / m)

/-- Dimensionless half-frequency eigenvalue factor $2 \sin(k \pi / (2 m))$. -/
def sinHalfFreq (m k : ℕ) : ℝ :=
  2 * Real.sin ((k : ℝ) * Real.pi / (2 * m))

@[simp]
lemma cosMode_zero_freq (m a : ℕ) : cosMode m 0 a = 1 := by
  simp [cosMode]

@[simp]
lemma sinMode_zero (m k : ℕ) : sinMode m k 0 = 0 := by
  simp [sinMode]

lemma sinMode_self {m : ℕ} (hm : m ≠ 0) (k : ℕ) : sinMode m k m = 0 := by
  simp only [sinMode]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [mul_div_cancel_right₀ _ hm_ne]
  exact Real.sin_nat_mul_pi k

lemma cosMode_succ_sub {m : ℕ} (hm : m ≠ 0) (k a : ℕ) :
    cosMode m k (a + 1) - cosMode m k a = -sinHalfFreq m k * sinMode m k (a + 1) := by
  simp only [cosMode, sinMode, sinHalfFreq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let θ : ℝ := (k : ℝ) * Real.pi / (2 * m)
  let ϕ : ℝ := (k : ℝ) * Real.pi * ((a : ℝ) + 1) / m
  have h1 : (k : ℝ) * Real.pi * (((a + 1 : ℕ) : ℝ) + 1 / 2) / m = ϕ + θ := by
    push_cast; dsimp only [θ, ϕ]; field_simp [hm_ne]
  have h0 : (k : ℝ) * Real.pi * ((a : ℝ) + 1 / 2) / m = ϕ - θ := by
    dsimp only [θ, ϕ]; field_simp [hm_ne]; ring
  have hsin : (k : ℝ) * Real.pi * ((a + 1 : ℕ) : ℝ) / m = ϕ := by
    push_cast; rfl
  rw [h1, h0, hsin, Real.cos_add, Real.cos_sub]
  ring

lemma sinMode_succ_sub {m : ℕ} (hm : m ≠ 0) (k i : ℕ) :
    sinMode m k (i + 1) - sinMode m k i = sinHalfFreq m k * cosMode m k i := by
  simp only [cosMode, sinMode, sinHalfFreq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let θ : ℝ := (k : ℝ) * Real.pi / (2 * m)
  let ϕ : ℝ := (k : ℝ) * Real.pi * ((i : ℝ) + 1 / 2) / m
  have h1 : (k : ℝ) * Real.pi * ((i + 1 : ℕ) : ℝ) / m = ϕ + θ := by
    push_cast; dsimp only [θ, ϕ]; field_simp [hm_ne]; ring
  have h0 : (k : ℝ) * Real.pi * (i : ℝ) / m = ϕ - θ := by
    dsimp only [θ, ϕ]; field_simp [hm_ne]; ring
  have hcos : (k : ℝ) * Real.pi * ((i : ℝ) + 1 / 2) / m = ϕ := by rfl
  rw [h1, h0, hcos, Real.sin_add, Real.sin_sub]
  ring

private lemma sum_cos_linear (n : ℕ) {θ ϕ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    ∑ a ∈ Finset.range n, Real.cos ((a : ℝ) * θ + ϕ) =
      (Real.sin (((n : ℝ) - 1 / 2) * θ + ϕ) - Real.sin (ϕ - θ / 2)) /
        (2 * Real.sin (θ / 2)) := by
  have hterm : ∀ a : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((a : ℝ) * θ + ϕ) =
      Real.sin (((a + 1 : ℕ) : ℝ) * θ + ϕ - θ / 2) -
        Real.sin ((a : ℝ) * θ + ϕ - θ / 2) := by
    intro a
    have hmul := Real.two_mul_sin_mul_cos (θ / 2) ((a : ℝ) * θ + ϕ)
    have ha : θ / 2 - ((a : ℝ) * θ + ϕ) = -((a : ℝ) * θ + ϕ - θ / 2) := by ring
    have hb : θ / 2 + ((a : ℝ) * θ + ϕ) = ((a + 1 : ℕ) : ℝ) * θ + ϕ - θ / 2 := by
      push_cast; ring
    rw [ha, hb, Real.sin_neg] at hmul
    linarith
  have hsum : 2 * Real.sin (θ / 2) * ∑ a ∈ Finset.range n, Real.cos ((a : ℝ) * θ + ϕ) =
      Real.sin (((n : ℝ) - 1 / 2) * θ + ϕ) - Real.sin (ϕ - θ / 2) := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun a : ℕ ↦ Real.sin ((a : ℝ) * θ + ϕ - θ / 2)) n]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 2
    ring
  rw [eq_div_iff (mul_ne_zero (by norm_num) hsin), mul_comm]
  exact hsum

private lemma sin_nat_mul_pi_div_two_mul_ne_zero {m r : ℕ} (hm : 0 < m)
    (hr0 : 0 < r) (hr2m : r < 2 * m) :
    Real.sin ((r : ℝ) * Real.pi / (2 * m)) ≠ 0 := by
  have hpos : 0 < (r : ℝ) * Real.pi / (2 * m) := by positivity
  have hlt : (r : ℝ) * Real.pi / (2 * m) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hr' : (r : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hr2m
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

private lemma sum_cos_half_integer {m r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr2m : r < 2 * m) :
    ∑ a : Fin m, Real.cos ((r : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) = 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (f := fun a : ℕ ↦ Real.cos ((r : ℝ) * Real.pi * ((a : ℝ) + 1 / 2) / m))]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  let θ : ℝ := (r : ℝ) * Real.pi / m
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    have hθ2 : θ / 2 = (r : ℝ) * Real.pi / (2 * m) := by dsimp only [θ]; ring
    rw [hθ2]
    exact sin_nat_mul_pi_div_two_mul_ne_zero hm hr0 hr2m
  have hcongr : ∑ a ∈ Finset.range m, Real.cos ((r : ℝ) * Real.pi * ((a : ℝ) + 1 / 2) / m) =
      ∑ a ∈ Finset.range m, Real.cos ((a : ℝ) * θ + θ / 2) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; dsimp only [θ]; ring
  rw [hcongr, sum_cos_linear m hsin]
  have htop : ((m : ℝ) - 1 / 2) * θ + θ / 2 = (r : ℝ) * Real.pi := by
    dsimp only [θ]; field_simp [hm_ne]; ring
  have hbot : θ / 2 - θ / 2 = 0 := sub_self _
  rw [htop, hbot, Real.sin_nat_mul_pi, Real.sin_zero, sub_self, zero_div]

private lemma sum_cos_integer_Ico {m r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr2m : r < 2 * m) :
    ∑ a ∈ Finset.Ico 1 m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) =
      if Even r then -1 else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  let θ : ℝ := (r : ℝ) * Real.pi / m
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    have hθ2 : θ / 2 = (r : ℝ) * Real.pi / (2 * m) := by dsimp only [θ]; ring
    rw [hθ2]
    exact sin_nat_mul_pi_div_two_mul_ne_zero hm hr0 hr2m
  have hrange : ∑ a ∈ Finset.range m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) =
      1 + ∑ a ∈ Finset.Ico 1 m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) := by
    rw [Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hm (fun a : ℕ ↦ Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m))]
    simp
  have hsum : ∑ a ∈ Finset.range m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) =
      if Even r then 0 else 1 := by
    have hcongr : ∑ a ∈ Finset.range m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) =
        ∑ a ∈ Finset.range m, Real.cos ((a : ℝ) * θ + 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; dsimp only [θ]; ring
    rw [hcongr, sum_cos_linear m hsin]
    have htop : ((m : ℝ) - 1 / 2) * θ + 0 = (r : ℝ) * Real.pi - θ / 2 := by
      dsimp only [θ]; field_simp [hm_ne]; ring
    rw [htop, zero_sub, Real.sin_neg, Real.sin_sub]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have heven : Even (t + t) := ⟨t, rfl⟩
      simp only [heven, ↓reduceIte]
      have hsin_pi : Real.sin (((t + t : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi _
      have hcos_pi : Real.cos (((t + t : ℕ) : ℝ) * Real.pi) = 1 := by
        rw [show ((t + t : ℕ) : ℝ) * Real.pi = (t : ℝ) * (2 * Real.pi) by push_cast; ring]
        exact Real.cos_nat_mul_two_pi t
      rw [hsin_pi, hcos_pi]
      ring
    · have hodd : ¬Even (2 * t + 1) := by
        rintro ⟨u, hu⟩
        omega
      simp only [hodd, ↓reduceIte]
      have hsin_pi : Real.sin (((2 * t + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi _
      have hcos_pi : Real.cos (((2 * t + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
        rw [show ((2 * t + 1 : ℕ) : ℝ) * Real.pi = (t : ℝ) * (2 * Real.pi) + Real.pi by
          push_cast; ring]
        rw [Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      rw [hsin_pi, hcos_pi]
      have hden : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin
      field_simp [hden]
      ring
  split_ifs at hsum ⊢ <;> linarith

theorem sum_cosMode_mul_cosMode {m : ℕ} (hm : 0 < m) (k k' : Fin m) :
    ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k'.1 a.1 =
      if k = k' then (if k.1 = 0 then (m : ℝ) else (m : ℝ) / 2) else 0 := by
  wlog hle : k.1 ≤ k'.1
  · rw [Finset.sum_congr rfl fun a _ ↦ mul_comm _ _]
    have h := this hm k' k (le_of_not_ge hle)
    by_cases heq : k = k'
    · subst heq; simpa only [↓reduceIte] using h
    · simp only [heq, Ne.symm heq, ↓reduceIte] at h ⊢; exact h
  have hprod : ∀ a : Fin m, 2 * (cosMode m k.1 a.1 * cosMode m k'.1 a.1) =
      Real.cos (((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) +
        Real.cos (((k'.1 + k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) := by
    intro a
    simp only [cosMode]
    have h := Real.two_mul_cos_mul_cos ((k.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m)
      ((k'.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m)
    have hsub : (k.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m -
        (k'.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m =
        -(((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) := by
      rw [Nat.cast_sub hle]; ring
    have hadd : (k.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m +
        (k'.1 : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m =
        ((k'.1 + k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_neg] at h
    linarith
  have hsum2 : 2 * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k'.1 a.1 =
      (∑ a : Fin m, Real.cos (((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m)) +
        (∑ a : Fin m, Real.cos (((k'.1 + k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hprod a
  by_cases heq : k = k'
  · subst heq
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum2 ⊢
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, cosMode_zero_freq, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    · simp only [hk0, ↓reduceIte] at hsum2 ⊢
      have h2k : ∑ a : Fin m,
          Real.cos (((k.1 + k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) = 0 :=
        sum_cos_half_integer hm (by omega) (by have := k.2; omega)
      rw [h2k, add_zero] at hsum2
      linarith
  · simp only [heq, ↓reduceIte]
    have hlt : k.1 < k'.1 := lt_of_le_of_ne hle fun h ↦ heq (Fin.ext h)
    have hs1 : ∑ a : Fin m,
        Real.cos (((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) = 0 :=
      sum_cos_half_integer hm (by omega) (by have := k'.2; omega)
    have hs2 : ∑ a : Fin m,
        Real.cos (((k'.1 + k.1 : ℕ) : ℝ) * Real.pi * ((a.1 : ℝ) + 1 / 2) / m) = 0 :=
      sum_cos_half_integer hm (by omega) (by have := k'.2; omega)
    rw [hs1, hs2, add_zero] at hsum2
    linarith

theorem sum_sinMode_mul_sinMode {m : ℕ} (hm : 2 ≤ m) (k k' : Fin (m - 1)) :
    ∑ a : Fin (m - 1), sinMode m (k.1 + 1) (a.1 + 1) * sinMode m (k'.1 + 1) (a.1 + 1) =
      if k = k' then (m : ℝ) / 2 else 0 := by
  wlog hle : k.1 ≤ k'.1
  · rw [Finset.sum_congr rfl fun a _ ↦ mul_comm _ _]
    have h := this hm k' k (le_of_not_ge hle)
    by_cases heq : k = k'
    · subst heq; simpa only [↓reduceIte] using h
    · simp only [heq, Ne.symm heq, ↓reduceIte] at h ⊢; exact h
  have hprod : ∀ a : Fin (m - 1),
      2 * (sinMode m (k.1 + 1) (a.1 + 1) * sinMode m (k'.1 + 1) (a.1 + 1)) =
        Real.cos (((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) -
          Real.cos (((k.1 + 1 + (k'.1 + 1) : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) := by
    intro a
    simp only [sinMode]
    have h := Real.two_mul_sin_mul_sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m)
      (((k'.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m)
    have hsub : ((k.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m -
        ((k'.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m =
        -(((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hadd : ((k.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m +
        ((k'.1 + 1 : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m =
        ((k.1 + 1 + (k'.1 + 1) : ℕ) : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_neg] at h
    linarith
  have hIco : ∀ (r : ℕ),
      ∑ a : Fin (m - 1), Real.cos ((r : ℝ) * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) =
        ∑ a ∈ Finset.Ico 1 m, Real.cos ((r : ℝ) * Real.pi * (a : ℝ) / m) := by
    intro r
    refine Finset.sum_bij (fun a _ ↦ a.1 + 1) (fun a _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun b hb ↦ by
        have hb' := Finset.mem_Ico.mp hb
        exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  have hsum2 : 2 * ∑ a : Fin (m - 1),
        sinMode m (k.1 + 1) (a.1 + 1) * sinMode m (k'.1 + 1) (a.1 + 1) =
      (∑ a ∈ Finset.Ico 1 m, Real.cos (((k'.1 - k.1 : ℕ) : ℝ) * Real.pi * (a : ℝ) / m)) -
        (∑ a ∈ Finset.Ico 1 m,
          Real.cos (((k.1 + 1 + (k'.1 + 1) : ℕ) : ℝ) * Real.pi * (a : ℝ) / m)) := by
    rw [Finset.mul_sum, ← hIco, ← hIco, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hprod a
  by_cases heq : k = k'
  · subst heq
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum2 ⊢
    have hs2 := sum_cos_integer_Ico (m := m) (r := k.1 + 1 + (k.1 + 1))
      (by omega) (by omega) (by have := k.2; omega)
    have hev : Even (k.1 + 1 + (k.1 + 1)) := ⟨k.1 + 1, by omega⟩
    simp only [hev, ↓reduceIte] at hs2
    rw [hs2, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hsum2
    linarith
  · simp only [heq, ↓reduceIte]
    have hlt : k.1 < k'.1 := lt_of_le_of_ne hle fun h ↦ heq (Fin.ext h)
    have hs1 := sum_cos_integer_Ico (m := m) (r := k'.1 - k.1)
      (by omega) (by omega) (by have := k'.2; omega)
    have hs2 := sum_cos_integer_Ico (m := m) (r := k.1 + 1 + (k'.1 + 1))
      (by omega) (by omega) (by have := k.2; have := k'.2; omega)
    have hpar : Even (k'.1 - k.1) ↔ Even (k.1 + 1 + (k'.1 + 1)) := by
      rw [Nat.even_sub hle, Nat.even_add, Nat.even_add, Nat.even_add]
      simp only [Nat.not_even_one]
      tauto
    rw [hs1, hs2] at hsum2
    by_cases hev : Even (k'.1 - k.1)
    · have hev2 := hpar.mp hev
      simp only [hev, hev2, ↓reduceIte] at hsum2
      linarith
    · have hev2 : ¬Even (k.1 + 1 + (k'.1 + 1)) := fun h ↦ hev (hpar.mpr h)
      simp only [hev, hev2, ↓reduceIte] at hsum2
      linarith

/-- Normalization weight for the 1D DCT-II cosine basis on `Fin m`: $1/m$ at $k = 0$ and $2/m$
for $k > 0$. -/
def dctWeight (m : ℕ) (k : Fin m) : ℝ :=
  if k.1 = 0 then (m : ℝ)⁻¹ else 2 * (m : ℝ)⁻¹

lemma dctWeight_pos {m : ℕ} (hm : 0 < m) (k : Fin m) : 0 < dctWeight m k := by
  dsimp only [dctWeight]
  split_ifs <;> positivity

lemma dctWeight_mul_sum_sq {m : ℕ} (hm : 0 < m) (k : Fin m) :
    dctWeight m k * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1 = 1 := by
  rw [sum_cosMode_mul_cosMode hm k k]
  simp only [↓reduceIte]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  dsimp only [dctWeight]
  split_ifs <;> field_simp [hm_ne]

/-- 2D DCT-II transform coefficients $\hat f_{k,l}$ of $f : \mathrm{Fin}\, m \times \mathrm{Fin}\, m
\to \mathbb{R}$. -/
def dctCoeff2D (m : ℕ) (f : Fin m × Fin m → ℝ) (k l : Fin m) : ℝ :=
  dctWeight m k * dctWeight m l *
    ∑ a : Fin m, ∑ b : Fin m, f (a, b) * cosMode m k.1 a.1 * cosMode m l.1 b.1

lemma dctCoeff2D_zero_zero {m : ℕ} (f : Fin m × Fin m → ℝ)
    (hsum : ∑ a : Fin m, ∑ b : Fin m, f (a, b) = 0) (hm : 0 < m) :
    dctCoeff2D m f ⟨0, hm⟩ ⟨0, hm⟩ = 0 := by
  simp [dctCoeff2D, hsum]

private def dctSynthesis1D (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun c a := ∑ k : Fin m, c k * cosMode m k.1 a.1
  map_add' c₁ c₂ := by
    ext a
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private lemma dctSynthesis1D_bijective {m : ℕ} (hm : 0 < m) :
    Function.Bijective (dctSynthesis1D m) := by
  have hinj : Function.Injective (dctSynthesis1D m) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsq : ∑ a : Fin m, (dctSynthesis1D m c a) ^ 2 = 0 := by
      simp [hc]
    have hexpand : ∀ a : Fin m, (dctSynthesis1D m c a) ^ 2 =
        ∑ k : Fin m, ∑ k' : Fin m,
          (c k * c k') * (cosMode m k.1 a.1 * cosMode m k'.1 a.1) := by
      intro a
      simp only [dctSynthesis1D, LinearMap.coe_mk, AddHom.coe_mk, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
      ring
    have horth : ∑ a : Fin m, (dctSynthesis1D m c a) ^ 2 =
        ∑ k : Fin m, c k ^ 2 * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1 := by
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      · intro k' _ hk'
        calc ∑ a : Fin m, (c k * c k') * (cosMode m k.1 a.1 * cosMode m k'.1 a.1)
            = (c k * c k') * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k'.1 a.1 :=
              (Finset.mul_sum _ _ _).symm
          _ = 0 := by
              rw [sum_cosMode_mul_cosMode hm k k']
              simp only [hk'.symm, ↓reduceIte, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hsq] at horth
    ext k
    have hnonneg : ∀ k' ∈ Finset.univ,
        0 ≤ c k' ^ 2 * ∑ a : Fin m, cosMode m k'.1 a.1 * cosMode m k'.1 a.1 := fun k' _ ↦
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp horth.symm k (Finset.mem_univ k)
    have hnorm_pos : 0 < ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1 := by
      rw [sum_cosMode_mul_cosMode hm k k]
      simp only [↓reduceIte]
      split_ifs <;> positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_right hnorm_pos.ne')
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := dctSynthesis1D m)).mp hinj⟩

private lemma dct_reconstruct_1d {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin m, (dctWeight m k * ∑ x : Fin m, g x * cosMode m k.1 x.1) * cosMode m k.1 a.1 =
      g a := by
  obtain ⟨c, hc⟩ := (dctSynthesis1D_bijective hm).2 g
  have hcoeff : ∀ k : Fin m, c k = dctWeight m k * ∑ x : Fin m, g x * cosMode m k.1 x.1 := by
    intro k
    have hsum : ∑ x : Fin m, g x * cosMode m k.1 x.1 =
        c k * ∑ x : Fin m, cosMode m k.1 x.1 * cosMode m k.1 x.1 := by
      have hg : ∀ x : Fin m, g x = dctSynthesis1D m c x := fun x ↦ (congrFun hc x).symm
      simp_rw [hg, dctSynthesis1D, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      · intro k' _ hk'
        calc ∑ x : Fin m, c k' * cosMode m k'.1 x.1 * cosMode m k.1 x.1
            = c k' * ∑ x : Fin m, cosMode m k'.1 x.1 * cosMode m k.1 x.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by
              rw [sum_cosMode_mul_cosMode hm k' k]
              simp only [hk', ↓reduceIte, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hsum, ← mul_assoc, mul_comm (dctWeight m k) (c k), mul_assoc, dctWeight_mul_sum_sq hm k,
      mul_one]
  simp_rw [← hcoeff]
  exact congrFun hc a

theorem dct_reconstruct_2d {m : ℕ} (hm : 0 < m) (f : Fin m × Fin m → ℝ) (a b : Fin m) :
    ∑ k : Fin m, ∑ l : Fin m, dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1 =
      f (a, b) := by
  have hin : ∀ k : Fin m,
      ∑ l : Fin m, dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1 =
        (dctWeight m k * ∑ x : Fin m, (∑ l : Fin m,
          (dctWeight m l * ∑ y : Fin m, f (x, y) * cosMode m l.1 y.1) * cosMode m l.1 b.1) *
            cosMode m k.1 x.1) * cosMode m k.1 a.1 := by
    intro k
    have hL : ∑ l : Fin m, dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1 =
        ∑ l : Fin m, ∑ x : Fin m, ∑ y : Fin m,
          (dctWeight m k * dctWeight m l * (f (x, y) * cosMode m k.1 x.1 * cosMode m l.1 y.1) *
            cosMode m k.1 a.1 * cosMode m l.1 b.1) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [dctCoeff2D]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hL, Finset.sum_comm]
    have hR : (dctWeight m k * ∑ x : Fin m, (∑ l : Fin m,
          (dctWeight m l * ∑ y : Fin m, f (x, y) * cosMode m l.1 y.1) * cosMode m l.1 b.1) *
            cosMode m k.1 x.1) * cosMode m k.1 a.1 =
        ∑ x : Fin m, ∑ l : Fin m, ∑ y : Fin m,
          (dctWeight m k * dctWeight m l * (f (x, y) * cosMode m k.1 x.1 * cosMode m l.1 y.1) *
            cosMode m k.1 a.1 * cosMode m l.1 b.1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hR]
  calc ∑ k : Fin m, ∑ l : Fin m, dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1
      = ∑ k : Fin m, (dctWeight m k * ∑ x : Fin m, (∑ l : Fin m,
          (dctWeight m l * ∑ y : Fin m, f (x, y) * cosMode m l.1 y.1) * cosMode m l.1 b.1) *
            cosMode m k.1 x.1) * cosMode m k.1 a.1 := Finset.sum_congr rfl fun k _ ↦ hin k
    _ = ∑ k : Fin m, (dctWeight m k * ∑ x : Fin m, f (x, b) * cosMode m k.1 x.1) *
          cosMode m k.1 a.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 2
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dct_reconstruct_1d hm (fun y ↦ f (x, y)) b]
    _ = f (a, b) := dct_reconstruct_1d hm (fun x ↦ f (x, b)) a

theorem dct_parseval_2d {m : ℕ} (hm : 0 < m) (f : Fin m × Fin m → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m, f (a, b) ^ 2 =
      ∑ k : Fin m, ∑ l : Fin m,
        dctCoeff2D m f k l ^ 2 / (dctWeight m k * dctWeight m l) := by
  have hsum_sq : ∀ c : Fin m → Fin m → ℝ,
      ∑ a : Fin m, ∑ b : Fin m,
        (∑ k : Fin m, ∑ l : Fin m, c k l * cosMode m k.1 a.1 * cosMode m l.1 b.1) ^ 2 =
      ∑ k : Fin m, ∑ l : Fin m,
        c k l ^ 2 / (dctWeight m k * dctWeight m l) := by
    intro c
    have ha_step : ∀ a : Fin m,
        (∑ b : Fin m,
          (∑ l : Fin m, (∑ k : Fin m, c k l * cosMode m k.1 a.1) * cosMode m l.1 b.1) ^ 2) =
        ∑ l : Fin m, (∑ k : Fin m, c k l * cosMode m k.1 a.1) ^ 2 / dctWeight m l := by
      intro a
      let d : Fin m → ℝ := fun l ↦ ∑ k : Fin m, c k l * cosMode m k.1 a.1
      change ∑ b : Fin m, (∑ l : Fin m, d l * cosMode m l.1 b.1) ^ 2 =
        ∑ l : Fin m, d l ^ 2 / dctWeight m l
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l]
      · have hmul : (∑ b : Fin m, (d l * cosMode m l.1 b.1) * (d l * cosMode m l.1 b.1)) =
            d l * d l * ∑ b : Fin m, cosMode m l.1 b.1 * cosMode m l.1 b.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, eq_div_iff (dctWeight_pos hm l).ne']
        calc d l * d l * (∑ b : Fin m, cosMode m l.1 b.1 * cosMode m l.1 b.1) * dctWeight m l
            = (d l * d l) *
                (dctWeight m l * ∑ b : Fin m, cosMode m l.1 b.1 * cosMode m l.1 b.1) := by ring
          _ = d l * d l := by rw [dctWeight_mul_sum_sq hm l, mul_one]
      · intro l' _ hl'
        have hmul : (∑ b : Fin m, (d l * cosMode m l.1 b.1) * (d l' * cosMode m l'.1 b.1)) =
            d l * d l' * ∑ b : Fin m, cosMode m l.1 b.1 * cosMode m l'.1 b.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, sum_cosMode_mul_cosMode hm l l']
        simp only [hl'.symm, ↓reduceIte, mul_zero]
      · intro hl; exact False.elim (hl (Finset.mem_univ l))
    have hcongr1 : ∀ a b : Fin m,
        ∑ k : Fin m, ∑ l : Fin m, c k l * cosMode m k.1 a.1 * cosMode m l.1 b.1 =
        ∑ l : Fin m, (∑ k : Fin m, c k l * cosMode m k.1 a.1) * cosMode m l.1 b.1 := by
      intro a b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
    simp_rw [hcongr1, ha_step]
    rw [Finset.sum_comm]
    calc ∑ l : Fin m, ∑ a : Fin m, (∑ k : Fin m, c k l * cosMode m k.1 a.1) ^ 2 / dctWeight m l
        = ∑ l : Fin m, (∑ k : Fin m, c k l ^ 2 / dctWeight m k) / dctWeight m l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_div]
          congr 1
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single k]
          · have hmul : (∑ a : Fin m,
                (c k l * cosMode m k.1 a.1) * (c k l * cosMode m k.1 a.1)) =
                c k l * c k l * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hmul, eq_div_iff (dctWeight_pos hm k).ne']
            calc c k l * c k l *
                  (∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1) * dctWeight m k
                = (c k l * c k l) *
                    (dctWeight m k * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1) := by ring
              _ = c k l * c k l := by rw [dctWeight_mul_sum_sq hm k, mul_one]
          · intro k' _ hk'
            have hmul : (∑ a : Fin m,
                (c k l * cosMode m k.1 a.1) * (c k' l * cosMode m k'.1 a.1)) =
                c k l * c k' l * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k'.1 a.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hmul, sum_cosMode_mul_cosMode hm k k']
            simp only [hk'.symm, ↓reduceIte, mul_zero]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
      _ = ∑ k : Fin m, ∑ l : Fin m, c k l ^ 2 / (dctWeight m k * dctWeight m l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [div_div]
  have hf_eq : ∀ a b : Fin m, f (a, b) =
      ∑ k : Fin m, ∑ l : Fin m,
        dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1 :=
    fun a b ↦ (dct_reconstruct_2d hm f a b).symm
  calc ∑ a : Fin m, ∑ b : Fin m, f (a, b) ^ 2
      = ∑ a : Fin m, ∑ b : Fin m,
          (∑ k : Fin m, ∑ l : Fin m,
            dctCoeff2D m f k l * cosMode m k.1 a.1 * cosMode m l.1 b.1) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hf_eq]
    _ = ∑ k : Fin m, ∑ l : Fin m,
          dctCoeff2D m f k l ^ 2 / (dctWeight m k * dctWeight m l) :=
        hsum_sq (dctCoeff2D m f)

theorem sum_sinMode_expansion_sq {m : ℕ} (hm : 2 ≤ m) (g : Fin (m - 1) → ℝ) :
    ∑ a : Fin (m - 1),
        (∑ k : Fin (m - 1), g k * sinMode m (k.1 + 1) (a.1 + 1)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (m - 1), g k ^ 2 := by
  have hrhs : ((m : ℝ) / 2) * ∑ k : Fin (m - 1), g k ^ 2 =
      ∑ k : Fin (m - 1), ((m : ℝ) / 2) * g k ^ 2 := Finset.mul_sum _ _ _
  rw [hrhs]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · calc (∑ a : Fin (m - 1),
          (g k * sinMode m (k.1 + 1) (a.1 + 1)) * (g k * sinMode m (k.1 + 1) (a.1 + 1)))
        = (g k * g k) * ∑ a : Fin (m - 1),
            sinMode m (k.1 + 1) (a.1 + 1) * sinMode m (k.1 + 1) (a.1 + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (m : ℝ) / 2 * (g k * g k) := by
          rw [sum_sinMode_mul_sinMode hm k k]
          simp only [↓reduceIte]
          ring
  · intro k' _ hk'
    calc (∑ a : Fin (m - 1),
          (g k * sinMode m (k.1 + 1) (a.1 + 1)) * (g k' * sinMode m (k'.1 + 1) (a.1 + 1)))
        = (g k * g k') * ∑ a : Fin (m - 1),
            sinMode m (k.1 + 1) (a.1 + 1) * sinMode m (k'.1 + 1) (a.1 + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by
          rw [sum_sinMode_mul_sinMode hm k k']
          simp only [hk'.symm, ↓reduceIte, mul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem sum_cosMode_expansion_sq {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) :
    ∑ a : Fin m, (∑ k : Fin m, g k * cosMode m k.1 a.1) ^ 2 =
      ∑ k : Fin m, g k ^ 2 / dctWeight m k := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · have hmul : (∑ a : Fin m, (g k * cosMode m k.1 a.1) * (g k * cosMode m k.1 a.1)) =
        g k * g k * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, eq_div_iff (dctWeight_pos hm k).ne']
    calc g k * g k * (∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1) * dctWeight m k
        = (g k * g k) *
            (dctWeight m k * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k.1 a.1) := by ring
      _ = g k * g k := by rw [dctWeight_mul_sum_sq hm k, mul_one]
  · intro k' _ hk'
    have hmul : (∑ a : Fin m, (g k * cosMode m k.1 a.1) * (g k' * cosMode m k'.1 a.1)) =
        g k * g k' * ∑ a : Fin m, cosMode m k.1 a.1 * cosMode m k'.1 a.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, sum_cosMode_mul_cosMode hm k k']
    simp only [hk'.symm, ↓reduceIte, mul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

lemma div_le_sin_pi_div_two_mul {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    (k : ℝ) / m ≤ Real.sin ((k : ℝ) * Real.pi / (2 * m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx0 : 0 ≤ (k : ℝ) * Real.pi / (2 * m) := by positivity
  have hx1 : (k : ℝ) * Real.pi / (2 * m) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin hx0 hx1
  calc (k : ℝ) / m = (2 / Real.pi) * ((k : ℝ) * Real.pi / (2 * m)) := by
        field_simp [Real.pi_pos.ne', hm_pos.ne']
    _ ≤ Real.sin ((k : ℝ) * Real.pi / (2 * m)) := hmul

private lemma sin_pi_div_two_mul_le {m k : ℕ} (hm : 0 < m) :
    Real.sin ((k : ℝ) * Real.pi / (2 * m)) ≤ (k : ℝ) * Real.pi / (2 * m) :=
  Real.sin_le (by positivity)

private lemma sum_telescoping_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ l ∈ Finset.Ico a b, ((l : ℝ) ^ 2)⁻¹ ≤ 1 / ((a : ℝ) - 1) := by
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  by_cases hab : a ≤ b
  · have hterm : ∀ l ∈ Finset.Ico a b,
        ((l : ℝ) ^ 2)⁻¹ ≤ ((l : ℝ) - 1)⁻¹ - (l : ℝ)⁻¹ := by
      intro l hl
      have hl2 : 2 ≤ l := le_trans ha (Finset.mem_Ico.mp hl).1
      have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
      have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        linarith
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hl1_pos.ne' hl_pos.ne',
        div_le_div_iff₀ (sq_pos_of_pos hl_pos) (mul_pos hl1_pos hl_pos)]
      nlinarith
    have hsum1 := Finset.sum_le_sum hterm
    have hcongr : ∀ t : ℕ, (((t + 1 : ℕ) : ℝ) - 1)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹ =
        (t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹ := fun t ↦ by push_cast; ring
    have hIco : Finset.Ico a b = Finset.image (fun t ↦ t + 1) (Finset.Ico (a - 1) (b - 1)) := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro hl; exact ⟨l - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩; omega
    have htele : ∑ l ∈ Finset.Ico a b, (((l : ℝ) - 1)⁻¹ - (l : ℝ)⁻¹) =
        ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
      rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      simp_rw [hcongr]
      rw [Finset.sum_Ico_eq_sum_range]
      have hcongr2 : ∑ x ∈ Finset.range (b - 1 - (a - 1)),
          (((a - 1 + x : ℕ) : ℝ)⁻¹ - ((a - 1 + x + 1 : ℕ) : ℝ)⁻¹) =
          ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
        have hneg : ∑ x ∈ Finset.range (b - 1 - (a - 1)),
            (-((a - 1 + (x + 1) : ℕ) : ℝ)⁻¹ - (-((a - 1 + x : ℕ) : ℝ)⁻¹)) =
            (-((a - 1 + (b - 1 - (a - 1)) : ℕ) : ℝ)⁻¹) - (-((a - 1 + 0 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_range_sub (fun x : ℕ ↦ -((a - 1 + x : ℕ) : ℝ)⁻¹) (b - 1 - (a - 1))
        have hstep : ∀ x : ℕ, (((a - 1 + x : ℕ) : ℝ)⁻¹ - ((a - 1 + x + 1 : ℕ) : ℝ)⁻¹) =
            (-((a - 1 + (x + 1) : ℕ) : ℝ)⁻¹ - (-((a - 1 + x : ℕ) : ℝ)⁻¹)) := fun x ↦ by
          push_cast; ring
        simp_rw [hstep]
        rw [hneg]
        have hba : a - 1 + (b - 1 - (a - 1)) = b - 1 := by omega
        rw [hba, add_zero]
        ring
      simpa [Nat.add_assoc] using hcongr2
    rw [htele] at hsum1
    have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    rw [ha1, ← one_div] at hsum1
    have hnonneg : 0 ≤ ((b - 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity

theorem sum_inv_sq_add_sq_sq_le (m k : ℕ) (hk : 1 ≤ k) :
    ∑ l : Fin m, ((k : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2 ≤ 2 / (k : ℝ) ^ 3 := by
  rw [Fin.sum_univ_eq_sum_range (f := fun l : ℕ ↦ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hmk : m ≤ k
  · calc ∑ l ∈ Finset.range m, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2
        ≤ ∑ l ∈ Finset.range m, ((k : ℝ) ^ 2)⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [sq_le_sq₀ (by positivity) (by positivity)]
          exact inv_anti₀ (sq_pos_of_pos hk_pos) (by nlinarith)
      _ = (m : ℝ) * (k : ℝ)⁻¹ ^ 4 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow]
          ring
      _ ≤ (k : ℝ) * (k : ℝ)⁻¹ ^ 4 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) (by positivity)
      _ = 1 / (k : ℝ) ^ 3 := by field_simp [hk_pos.ne']
      _ ≤ 2 / (k : ℝ) ^ 3 := by
          exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hk_pos.le 3)
  · have hkm : k < m := Nat.lt_of_not_le hmk
    have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
      ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ l ∈ Finset.range k, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2 ≤ 1 / (k : ℝ) ^ 3 := by
      calc ∑ l ∈ Finset.range k, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2
          ≤ ∑ l ∈ Finset.range k, ((k : ℝ) ^ 2)⁻¹ ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [sq_le_sq₀ (by positivity) (by positivity)]
            exact inv_anti₀ (sq_pos_of_pos hk_pos) (by nlinarith)
        _ = 1 / (k : ℝ) ^ 3 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow]
            field_simp [hk_pos.ne']
    have hhigh : ∑ l ∈ Finset.Ico k m, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2 ≤ 1 / (k : ℝ) ^ 3 := by
      by_cases hk1 : k = 1
      · subst hk1
        have hIco1 : Finset.Ico 1 m = {1} ∪ Finset.Ico 2 m := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hdisj1 : Disjoint ({1} : Finset ℕ) (Finset.Ico 2 m) := by
          rw [Finset.disjoint_left]; intro l h1 h2; simp at h1 h2; omega
        rw [hIco1, Finset.sum_union hdisj1, Finset.sum_singleton]
        have h1 : (((1 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 = 1 / 4 := by norm_num
        have h2 : ∑ l ∈ Finset.Ico 2 m, (((1 : ℕ) : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2 ≤
            (1 / 4 : ℝ) * ∑ l ∈ Finset.Ico 2 m, ((l : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl2 : 2 ≤ l := (Finset.mem_Ico.mp hl).1
          have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
          have hsq : 4 * (l : ℝ) ^ 2 ≤ (((1 : ℕ) : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ 2 := by
            push_cast; nlinarith [sq_nonneg ((l : ℝ) ^ 2 - 1)]
          rw [inv_pow, inv_eq_one_div, inv_eq_one_div, one_div_mul_one_div,
            one_div_le_one_div (by positivity) (by positivity)]
          linarith
        have ht := sum_telescoping_inv_sq_le 2 m (by omega)
        norm_num at ht
        linarith
      · have hk2 : 2 ≤ k := by omega
        have h2 : ∑ l ∈ Finset.Ico k m, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2 ≤
            (4 * (k : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Ico k m, ((l : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_ge : k ≤ l := (Finset.mem_Ico.mp hl).1
          have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
          have hsq : 4 * (k : ℝ) ^ 2 * (l : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) ^ 2 := by
            nlinarith [sq_nonneg ((k : ℝ) ^ 2 - (l : ℝ) ^ 2)]
          rw [inv_pow, inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, one_div_mul_one_div,
            one_div_le_one_div (by positivity) (by positivity)]
          exact hsq
        have ht := sum_telescoping_inv_sq_le k m hk2
        have hkm1 : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          rw [div_le_div_iff₀ hk1_pos hk_pos]
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        calc ∑ l ∈ Finset.Ico k m, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2
            ≤ (4 * (k : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Ico k m, ((l : ℝ) ^ 2)⁻¹ := h2
          _ ≤ (4 * (k : ℝ) ^ 2)⁻¹ * (2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (ht.trans hkm1) (by positivity)
          _ ≤ 1 / (k : ℝ) ^ 3 := by
              rw [inv_eq_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_pos_of_pos hk_pos]
    calc ∑ l ∈ Finset.range k, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2 +
          ∑ l ∈ Finset.Ico k m, ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)⁻¹ ^ 2
        ≤ 1 / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 := add_le_add hlow hhigh
      _ = 2 / (k : ℝ) ^ 3 := by ring

@[simp]
lemma sinHalfFreq_zero (m : ℕ) : sinHalfFreq m 0 = 0 := by
  simp [sinHalfFreq]

lemma sinHalfFreq_pos {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    0 < sinHalfFreq m k := by
  dsimp only [sinHalfFreq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hpos : 0 < (k : ℝ) * Real.pi / (2 * m) := by positivity
  have hlt : (k : ℝ) * Real.pi / (2 * m) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hkm' : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
    nlinarith [Real.pi_pos]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

lemma sinHalfFreq_le {m k : ℕ} (hm : 0 < m) :
    sinHalfFreq m k ≤ (k : ℝ) * Real.pi / m := by
  dsimp only [sinHalfFreq]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hsin := sin_pi_div_two_mul_le (m := m) (k := k) hm
  have h2 := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)
  calc 2 * Real.sin ((k : ℝ) * Real.pi / (2 * m))
      ≤ 2 * ((k : ℝ) * Real.pi / (2 * m)) := h2
    _ = (k : ℝ) * Real.pi / m := by field_simp [hm_ne]

lemma two_mul_div_le_sinHalfFreq {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    2 * ((k : ℝ) / m) ≤ sinHalfFreq m k := by
  dsimp only [sinHalfFreq]
  exact mul_le_mul_of_nonneg_left (div_le_sin_pi_div_two_mul hm hk) (by norm_num)

lemma abs_cosMode_le_one (m k a : ℕ) : |cosMode m k a| ≤ 1 :=
  Real.abs_cos_le_one _

lemma abs_sinMode_le_one (m k i : ℕ) : |sinMode m k i| ≤ 1 :=
  Real.abs_sin_le_one _

lemma dctWeight_le_two_div {m : ℕ} (k : Fin m) :
    dctWeight m k ≤ 2 / (m : ℝ) := by
  dsimp only [dctWeight]
  split_ifs
  · rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
  · rw [inv_eq_one_div, mul_one_div]

lemma dctWeight_of_ne_zero {m : ℕ} {k : Fin m} (hk : k.1 ≠ 0) :
    dctWeight m k = 2 / (m : ℝ) := by
  simp only [dctWeight, hk, ↓reduceIte, inv_eq_one_div, mul_one_div]

lemma dctCoeff2D_swap (m : ℕ) (f : Fin m × Fin m → ℝ) (k l : Fin m) :
    dctCoeff2D m (fun p ↦ f (p.2, p.1)) l k = dctCoeff2D m f k l := by
  simp only [dctCoeff2D]
  rw [mul_comm (dctWeight m l) (dctWeight m k), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end Papers.arxiv_2604_15398
