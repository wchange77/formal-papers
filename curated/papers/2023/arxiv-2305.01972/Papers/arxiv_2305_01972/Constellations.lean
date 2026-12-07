module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Marc Gauger, Felix
   Krieg, Jannis Clausius, Stephan ten Brink, "Phase-Equivariant Polar Coded Modulation",
   arXiv:2305.01972 (v1), https://arxiv.org/abs/2305.01972. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QPSK and 16-QAM Constellations and MAP LLR Demapping

This module formalizes the complex baseband AWGN channel with carrier phase offset, the
Gray-labeled QPSK and 16-QAM constellations, their bit-level and word-level equivariance
under quarter-turn ($\pi/2$) rotations, and maximum a posteriori (MAP) log-likelihood ratio
(LLR) demapping rotational equivariance under standard Lean axioms.

## Source correspondence
- Baseband AWGN channel with phase offset: Eq. (1).
- MAP bit LLR demapping rule: Eq. (2).
- QPSK and 16-QAM Gray-labeled constellations: Fig. 1 (`fig/qpsk.tex`, `fig/16qam.tex`).
- Quarter-turn ($\pi/2$) Gray bit transformations: Eqs. (10)–(11) and Remark on $\pi$-rotation.
-/

public section

namespace Papers.arxiv_2305_01972

/-! ### Complex Baseband Channel and Phase Rotations -/

/-- Complex baseband AWGN channel step `y = x * exp(j * ϕ) + n` with carrier phase offset `ϕ`
and additive noise `n`. -/
noncomputable def channelStep (x : ℂ) (ϕ : ℝ) (n : ℂ) : ℂ :=
  x * Complex.exp (Complex.I * ϕ) + n

theorem channelStep_def :
    channelStep = fun (x : ℂ) (ϕ : ℝ) (n : ℂ) ↦ x * Complex.exp (Complex.I * (ϕ : ℂ)) + n := by
  unfold channelStep
  rfl

@[simp]
theorem channelStep_apply (x : ℂ) (ϕ : ℝ) (n : ℂ) :
    channelStep x ϕ n = x * Complex.exp (Complex.I * (ϕ : ℂ)) + n := by
  unfold channelStep
  rfl

/-- Symbol-wise complex baseband AWGN channel over a block of `m` symbols. -/
noncomputable def channelStepVec {m : ℕ} (x : Fin m → ℂ) (ϕ : ℝ) (n : Fin m → ℂ) (i : Fin m) : ℂ :=
  channelStep (x i) ϕ (n i)

theorem channelStepVec_def {m : ℕ} :
    (channelStepVec : (Fin m → ℂ) → ℝ → (Fin m → ℂ) → Fin m → ℂ) =
      fun x ϕ n i ↦ channelStep (x i) ϕ (n i) := by
  unfold channelStepVec
  rfl

@[simp]
theorem channelStepVec_apply {m : ℕ} (x : Fin m → ℂ) (ϕ : ℝ) (n : Fin m → ℂ) (i : Fin m) :
    channelStepVec x ϕ n i = channelStep (x i) ϕ (n i) := by
  unfold channelStepVec
  rfl

private lemma exp_neg_I_mul_pi_div_two :
    Complex.exp (-Complex.I * (Real.pi / 2)) = -Complex.I := by
  have h : -Complex.I * ((Real.pi : ℂ) / 2) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp

private lemma exp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

/-! ### Bit-Level Arithmetic Helpers -/

private lemma zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  rcases u with ⟨n, hu⟩
  rcases n with _ | _ | n
  · left; rfl
  · right; rfl
  · simp at hu

private lemma zmod2_val_zero_real : ((0 : ZMod 2).val : ℝ) = 0 := by simp

private lemma zmod2_val_one_real : ((1 : ZMod 2).val : ℝ) = 1 := by
  have h : (1 : ZMod 2).val = 1 := rfl
  rw [h]
  norm_num

private lemma zmod2_val_flip (u : ZMod 2) :
    (2 * ((1 + u).val : ℝ) - 1) = -(2 * (u.val : ℝ) - 1) := by
  rcases zmod2_cases u with rfl | rfl
  · have h1 : (1 + (0 : ZMod 2)) = 1 := rfl
    rw [h1, zmod2_val_one_real, zmod2_val_zero_real]
    norm_num
  · have h2 : (1 + (1 : ZMod 2)) = 0 := rfl
    rw [h2, zmod2_val_zero_real, zmod2_val_one_real]
    norm_num

private lemma zmod2_val_add_one (u : ZMod 2) :
    (2 * ((u + 1).val : ℝ) - 1) = -(2 * (u.val : ℝ) - 1) := by
  rcases zmod2_cases u with rfl | rfl
  · have h1 : ((0 : ZMod 2) + 1) = 1 := rfl
    rw [h1, zmod2_val_one_real, zmod2_val_zero_real]
    norm_num
  · have h2 : ((1 : ZMod 2) + 1) = 0 := rfl
    rw [h2, zmod2_val_zero_real, zmod2_val_one_real]
    norm_num

private lemma zmod2_val_injective {u u' : ZMod 2}
    (h : (2 * (u.val : ℝ) - 1) = (2 * (u'.val : ℝ) - 1)) : u = u' := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases u' with rfl | rfl
  · rfl
  · rw [zmod2_val_zero_real, zmod2_val_one_real] at h; norm_num at h
  · rw [zmod2_val_zero_real, zmod2_val_one_real] at h; norm_num at h
  · rfl

/-! ### QPSK Constellation with Gray Labeling -/

/-- Gray-labeled QPSK constellation mapper sending `(b₀, b₁) ∈ (ZMod 2)²` to
`(2 b₁ - 1) + (2 b₀ - 1) j ∈ {±1 ± j}` (Fig. 1a). -/
def qpskSymbol (b : Fin 2 → ZMod 2) : ℂ :=
  ((2 * (b 1).val - 1 : ℝ) : ℂ) + ((2 * (b 0).val - 1 : ℝ) : ℂ) * Complex.I

theorem qpskSymbol_def :
    qpskSymbol = fun b ↦
      ((2 * (b 1).val - 1 : ℝ) : ℂ) + ((2 * (b 0).val - 1 : ℝ) : ℂ) * Complex.I := by
  unfold qpskSymbol
  rfl

@[simp]
theorem qpskSymbol_apply (b : Fin 2 → ZMod 2) :
    qpskSymbol b =
      ((2 * (b 1).val - 1 : ℝ) : ℂ) + ((2 * (b 0).val - 1 : ℝ) : ℂ) * Complex.I := by
  unfold qpskSymbol
  rfl

theorem qpskSymbol_zero_zero : qpskSymbol ![0, 0] = -1 - Complex.I := by
  simp only [qpskSymbol_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zmod2_val_zero_real]
  norm_num [sub_eq_add_neg]

theorem qpskSymbol_zero_one : qpskSymbol ![0, 1] = 1 - Complex.I := by
  simp only [qpskSymbol_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zmod2_val_zero_real, zmod2_val_one_real]
  norm_num [sub_eq_add_neg]

theorem qpskSymbol_one_zero : qpskSymbol ![1, 0] = -1 + Complex.I := by
  simp only [qpskSymbol_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zmod2_val_zero_real, zmod2_val_one_real]
  norm_num

theorem qpskSymbol_one_one : qpskSymbol ![1, 1] = 1 + Complex.I := by
  simp only [qpskSymbol_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zmod2_val_one_real]
  norm_num

/-- The 4-point QPSK constellation `{±1 ± j} ⊆ ℂ`. -/
noncomputable def qpskConstellation : Finset ℂ :=
  Finset.univ.image qpskSymbol

theorem qpskConstellation_def :
    qpskConstellation = Finset.univ.image qpskSymbol := by
  unfold qpskConstellation
  rfl

@[simp]
theorem mem_qpskConstellation_iff (z : ℂ) :
    z ∈ qpskConstellation ↔ ∃ b : Fin 2 → ZMod 2, qpskSymbol b = z := by
  simp [qpskConstellation]

theorem qpskSymbol_mem_qpskConstellation (b : Fin 2 → ZMod 2) :
    qpskSymbol b ∈ qpskConstellation :=
  Finset.mem_image_of_mem _ (Finset.mem_univ b)

/-- Injectivity of the Gray-labeled QPSK bit-to-symbol map. -/
theorem qpskSymbol_injective : Function.Injective qpskSymbol := by
  intro b b' h
  have hre : (qpskSymbol b).re = (qpskSymbol b').re := congr_arg Complex.re h
  have him : (qpskSymbol b).im = (qpskSymbol b').im := congr_arg Complex.im h
  simp only [qpskSymbol_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add] at hre him
  have h0 : b 0 = b' 0 := zmod2_val_injective him
  have h1 : b 1 = b' 1 := zmod2_val_injective hre
  ext i
  fin_cases i <;> assumption

/-- The QPSK constellation has cardinality `4`. -/
theorem qpskConstellation_card : qpskConstellation.card = 4 := by
  rw [qpskConstellation_def, Finset.card_image_of_injective _ qpskSymbol_injective,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Quarter-turn Gray bit permutation `(b₀, b₁) ↦ (1 + b₁, b₀)` for QPSK. -/
def qpskRotBits (b : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 :=
  ![1 + b 1, b 0]

theorem qpskRotBits_def : qpskRotBits = fun b ↦ ![1 + b 1, b 0] := by
  unfold qpskRotBits
  rfl

@[simp]
theorem qpskRotBits_apply (b : Fin 2 → ZMod 2) : qpskRotBits b = ![1 + b 1, b 0] := by
  unfold qpskRotBits
  rfl

/-- `qpskRotBits` as an equivalence on `Fin 2 → ZMod 2`. -/
def qpskRotEquiv : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) where
  toFun := qpskRotBits
  invFun b := ![b 1, 1 + b 0]
  left_inv b := by
    ext i
    fin_cases i
    · simp
    · simp only [qpskRotBits_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases zmod2_cases (b 1) with hb | hb <;> simp [hb] <;> rfl
  right_inv b := by
    ext i
    fin_cases i
    · simp only [qpskRotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases zmod2_cases (b 0) with hb | hb <;> simp [hb] <;> rfl
    · simp

/-- Multiplying a QPSK symbol by `exp(-j π / 2)` applies `qpskRotBits` to its Gray label. -/
theorem qpskSymbol_mul_exp_neg_pi_div_two (b : Fin 2 → ZMod 2) :
    qpskSymbol b * Complex.exp (-Complex.I * (Real.pi / 2)) = qpskSymbol (qpskRotBits b) := by
  rw [exp_neg_I_mul_pi_div_two]
  apply Complex.ext
  · simp [qpskSymbol, qpskRotBits]
  · simp only [qpskSymbol_apply, qpskRotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.neg_re, neg_zero]
    rw [zmod2_val_flip]
    ring

/-- Multiplying a QPSK symbol by `exp(j π)` complements both Gray label bits. -/
theorem qpskSymbol_mul_exp_pi (b : Fin 2 → ZMod 2) :
    qpskSymbol b * Complex.exp (Complex.I * Real.pi) = qpskSymbol (fun i ↦ b i + 1) := by
  rw [exp_I_mul_pi]
  apply Complex.ext
  · simp only [qpskSymbol_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_re, Complex.one_re,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add, Complex.neg_im, Complex.one_im,
      neg_zero]
    rw [zmod2_val_add_one]
    ring
  · simp only [qpskSymbol_apply, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im,
      Complex.one_im, neg_zero, Complex.add_im, Complex.ofReal_im, zero_add, Complex.neg_re,
      Complex.one_re]
    rw [zmod2_val_add_one]
    ring

/-- Word-level Gray-labeled QPSK mapper sending `2m` bits to `m` QPSK symbols. -/
def qpskMap {m : ℕ} (c : Fin (2 * m) → ZMod 2) (i : Fin m) : ℂ :=
  qpskSymbol (fun r : Fin 2 ↦ c ⟨2 * i.val + r.val, by omega⟩)

theorem qpskMap_def {m : ℕ} :
    (qpskMap : (Fin (2 * m) → ZMod 2) → Fin m → ℂ) =
      fun c i ↦ qpskSymbol (fun r : Fin 2 ↦ c ⟨2 * i.val + r.val, by omega⟩) := by
  unfold qpskMap
  rfl

@[simp]
theorem qpskMap_apply {m : ℕ} (c : Fin (2 * m) → ZMod 2) (i : Fin m) :
    qpskMap c i = qpskSymbol (fun r : Fin 2 ↦ c ⟨2 * i.val + r.val, by omega⟩) := by
  unfold qpskMap
  rfl

/-- Word-level quarter-turn bit transformation `(c₀, c₁, c₂, c₃, …) ↦ (1 + c₁, c₀, 1 + c₃, c₂, …)`
for QPSK-modulated codewords. -/
def qpskRotCodeword {m : ℕ} (c : Fin (2 * m) → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun k ↦
    if h : k.val % 2 = 0 then 1 + c ⟨k.val + 1, by omega⟩ else c ⟨k.val - 1, by omega⟩

theorem qpskRotCodeword_def {m : ℕ} :
    (qpskRotCodeword : (Fin (2 * m) → ZMod 2) → Fin (2 * m) → ZMod 2) =
      fun c k ↦
        if h : k.val % 2 = 0 then 1 + c ⟨k.val + 1, by omega⟩ else c ⟨k.val - 1, by omega⟩ := by
  unfold qpskRotCodeword
  rfl

@[simp]
theorem qpskRotCodeword_apply {m : ℕ} (c : Fin (2 * m) → ZMod 2) (k : Fin (2 * m)) :
    qpskRotCodeword c k =
      if h : k.val % 2 = 0 then 1 + c ⟨k.val + 1, by omega⟩ else c ⟨k.val - 1, by omega⟩ := by
  unfold qpskRotCodeword
  rfl

/-- Rotating a QPSK-mapped codeword by `exp(-j π / 2)` equals mapping `qpskRotCodeword c`. -/
theorem qpskMap_mul_exp_neg_pi_div_two {m : ℕ} (c : Fin (2 * m) → ZMod 2) (i : Fin m) :
    qpskMap c i * Complex.exp (-Complex.I * (Real.pi / 2)) = qpskMap (qpskRotCodeword c) i := by
  rw [qpskMap_apply, qpskSymbol_mul_exp_neg_pi_div_two, qpskMap_apply]
  congr 1
  ext r
  fin_cases r
  · simp only [qpskRotBits_apply, Matrix.cons_val_zero, Fin.zero_eta, Fin.val_zero, add_zero,
      qpskRotCodeword_apply, Nat.mul_mod_right, ↓reduceDIte]
    rfl
  · simp [qpskRotBits_apply, qpskRotCodeword_apply]

/-- Injectivity of the word-level QPSK mapper. -/
theorem qpskMap_injective {m : ℕ} : Function.Injective (@qpskMap m) := by
  intro c c' h
  funext k
  have hk : k.val / 2 < m := by omega
  have hsym := qpskSymbol_injective (congr_fun h ⟨k.val / 2, hk⟩)
  have hmod : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hbit := congr_fun hsym 0
    have hidx : (⟨2 * (k.val / 2) + (0 : Fin 2).val, by omega⟩ : Fin (2 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit
  · have hbit := congr_fun hsym 1
    have hidx : (⟨2 * (k.val / 2) + (1 : Fin 2).val, by omega⟩ : Fin (2 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit

/-! ### 16-QAM Constellation with Gray Labeling -/

private def pam4Level (u v : ZMod 2) : ℝ :=
  (2 * (u.val : ℝ) - 1) * (3 - 2 * (v.val : ℝ))

private lemma pam4Level_flip (u v : ZMod 2) :
    pam4Level (1 + u) v = -pam4Level u v := by
  dsimp [pam4Level]
  rw [zmod2_val_flip]
  ring

private lemma pam4Level_injective {u v u' v' : ZMod 2}
    (h : pam4Level u v = pam4Level u' v') : u = u' ∧ v = v' := by
  rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    rcases zmod2_cases u' with rfl | rfl <;>
    rcases zmod2_cases v' with rfl | rfl <;>
    dsimp [pam4Level] at h <;>
    (try rw [zmod2_val_zero_real] at h) <;>
    (try rw [zmod2_val_one_real] at h) <;>
    norm_num at h <;>
    exact ⟨rfl, rfl⟩

/-- Gray-labeled 16-QAM constellation mapper sending `(b₀, b₁, b₂, b₃) ∈ (ZMod 2)⁴` to
`(2 b₁ - 1)(3 - 2 b₃) + (2 b₀ - 1)(3 - 2 b₂) j ∈ {±1, ±3} + {±1, ±3} j` (Fig. 1b). -/
def qam16Symbol (b : Fin 4 → ZMod 2) : ℂ :=
  (((2 * (b 1).val - 1) * (3 - 2 * (b 3).val) : ℝ) : ℂ) +
    (((2 * (b 0).val - 1) * (3 - 2 * (b 2).val) : ℝ) : ℂ) * Complex.I

theorem qam16Symbol_def :
    qam16Symbol = fun b ↦
      (((2 * (b 1).val - 1) * (3 - 2 * (b 3).val) : ℝ) : ℂ) +
        (((2 * (b 0).val - 1) * (3 - 2 * (b 2).val) : ℝ) : ℂ) * Complex.I := by
  unfold qam16Symbol
  rfl

@[simp]
theorem qam16Symbol_apply (b : Fin 4 → ZMod 2) :
    qam16Symbol b =
      (((2 * (b 1).val - 1) * (3 - 2 * (b 3).val) : ℝ) : ℂ) +
        (((2 * (b 0).val - 1) * (3 - 2 * (b 2).val) : ℝ) : ℂ) * Complex.I := by
  unfold qam16Symbol
  rfl

/-- The 16-point 16-QAM constellation `{±1, ±3} + {±1, ±3} j ⊆ ℂ`. -/
noncomputable def qam16Constellation : Finset ℂ :=
  Finset.univ.image qam16Symbol

theorem qam16Constellation_def :
    qam16Constellation = Finset.univ.image qam16Symbol := by
  unfold qam16Constellation
  rfl

@[simp]
theorem mem_qam16Constellation_iff (z : ℂ) :
    z ∈ qam16Constellation ↔ ∃ b : Fin 4 → ZMod 2, qam16Symbol b = z := by
  simp [qam16Constellation]

theorem qam16Symbol_mem_qam16Constellation (b : Fin 4 → ZMod 2) :
    qam16Symbol b ∈ qam16Constellation :=
  Finset.mem_image_of_mem _ (Finset.mem_univ b)

/-- Injectivity of the Gray-labeled 16-QAM bit-to-symbol map. -/
theorem qam16Symbol_injective : Function.Injective qam16Symbol := by
  intro b b' h
  have hre : (qam16Symbol b).re = (qam16Symbol b').re := congr_arg Complex.re h
  have him : (qam16Symbol b).im = (qam16Symbol b').im := congr_arg Complex.im h
  simp only [qam16Symbol_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add] at hre him
  obtain ⟨h1, h3⟩ := pam4Level_injective hre
  obtain ⟨h0, h2⟩ := pam4Level_injective him
  ext i
  fin_cases i <;> assumption

/-- The 16-QAM constellation has cardinality `16`. -/
theorem qam16Constellation_card : qam16Constellation.card = 16 := by
  rw [qam16Constellation_def, Finset.card_image_of_injective _ qam16Symbol_injective,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Quarter-turn Gray bit transformation `(b₀, b₁, b₂, b₃) ↦ (1 + b₁, b₀, b₃, b₂)`
for 16-QAM. -/
def qam16RotBits (b : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![1 + b 1, b 0, b 3, b 2]

theorem qam16RotBits_def : qam16RotBits = fun b ↦ ![1 + b 1, b 0, b 3, b 2] := by
  unfold qam16RotBits
  rfl

@[simp]
theorem qam16RotBits_apply (b : Fin 4 → ZMod 2) :
    qam16RotBits b = ![1 + b 1, b 0, b 3, b 2] := by
  unfold qam16RotBits
  rfl

/-- `qam16RotBits` as an equivalence on `Fin 4 → ZMod 2`. -/
def qam16RotEquiv : (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2) where
  toFun := qam16RotBits
  invFun b := ![b 1, 1 + b 0, b 3, b 2]
  left_inv b := by
    ext i
    fin_cases i
    · simp
    · simp only [qam16RotBits_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases zmod2_cases (b 1) with hb | hb <;> simp [hb] <;> rfl
    · simp
    · simp
  right_inv b := by
    ext i
    fin_cases i
    · simp only [qam16RotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases zmod2_cases (b 0) with hb | hb <;> simp [hb] <;> rfl
    · simp
    · simp
    · simp

/-- Multiplying a 16-QAM symbol by `exp(-j π / 2)` applies `qam16RotBits` to its Gray label. -/
theorem qam16Symbol_mul_exp_neg_pi_div_two (b : Fin 4 → ZMod 2) :
    qam16Symbol b * Complex.exp (-Complex.I * (Real.pi / 2)) = qam16Symbol (qam16RotBits b) := by
  rw [exp_neg_I_mul_pi_div_two]
  apply Complex.ext
  · simp [qam16Symbol, qam16RotBits]
  · simp only [qam16Symbol_apply, qam16RotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Complex.mul_im, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.neg_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.neg_re,
      neg_zero]
    rw [zmod2_val_flip]
    ring

/-- Word-level Gray-labeled 16-QAM mapper sending `4m` bits to `m` 16-QAM symbols. -/
def qam16Map {m : ℕ} (c : Fin (4 * m) → ZMod 2) (i : Fin m) : ℂ :=
  qam16Symbol (fun r : Fin 4 ↦ c ⟨4 * i.val + r.val, by omega⟩)

theorem qam16Map_def {m : ℕ} :
    (qam16Map : (Fin (4 * m) → ZMod 2) → Fin m → ℂ) =
      fun c i ↦ qam16Symbol (fun r : Fin 4 ↦ c ⟨4 * i.val + r.val, by omega⟩) := by
  unfold qam16Map
  rfl

@[simp]
theorem qam16Map_apply {m : ℕ} (c : Fin (4 * m) → ZMod 2) (i : Fin m) :
    qam16Map c i = qam16Symbol (fun r : Fin 4 ↦ c ⟨4 * i.val + r.val, by omega⟩) := by
  unfold qam16Map
  rfl

/-- Word-level quarter-turn bit transformation `(c₀, c₁, c₂, c₃, …) ↦ (1 + c₁, c₀, c₃, c₂, …)`
for 16-QAM-modulated codewords. -/
def qam16RotCodeword {m : ℕ} (c : Fin (4 * m) → ZMod 2) : Fin (4 * m) → ZMod 2 :=
  fun k ↦
    if h0 : k.val % 4 = 0 then 1 + c ⟨k.val + 1, by omega⟩
    else if h1 : k.val % 4 = 1 then c ⟨k.val - 1, by omega⟩
    else if h2 : k.val % 4 = 2 then c ⟨k.val + 1, by omega⟩
    else c ⟨k.val - 1, by omega⟩

theorem qam16RotCodeword_def {m : ℕ} :
    (qam16RotCodeword : (Fin (4 * m) → ZMod 2) → Fin (4 * m) → ZMod 2) =
      fun c k ↦
        if h0 : k.val % 4 = 0 then 1 + c ⟨k.val + 1, by omega⟩
        else if h1 : k.val % 4 = 1 then c ⟨k.val - 1, by omega⟩
        else if h2 : k.val % 4 = 2 then c ⟨k.val + 1, by omega⟩
        else c ⟨k.val - 1, by omega⟩ := by
  unfold qam16RotCodeword
  rfl

@[simp]
theorem qam16RotCodeword_apply {m : ℕ} (c : Fin (4 * m) → ZMod 2) (k : Fin (4 * m)) :
    qam16RotCodeword c k =
      if h0 : k.val % 4 = 0 then 1 + c ⟨k.val + 1, by omega⟩
      else if h1 : k.val % 4 = 1 then c ⟨k.val - 1, by omega⟩
      else if h2 : k.val % 4 = 2 then c ⟨k.val + 1, by omega⟩
      else c ⟨k.val - 1, by omega⟩ := by
  unfold qam16RotCodeword
  rfl

/-- Rotating a 16-QAM-mapped codeword by `exp(-j π / 2)` equals mapping `qam16RotCodeword c`. -/
theorem qam16Map_mul_exp_neg_pi_div_two {m : ℕ} (c : Fin (4 * m) → ZMod 2) (i : Fin m) :
    qam16Map c i * Complex.exp (-Complex.I * (Real.pi / 2)) = qam16Map (qam16RotCodeword c) i := by
  rw [qam16Map_apply, qam16Symbol_mul_exp_neg_pi_div_two, qam16Map_apply]
  congr 1
  ext r
  fin_cases r
  · simp only [qam16RotBits_apply, Matrix.cons_val_zero, Fin.zero_eta, Fin.val_zero, add_zero,
      qam16RotCodeword_apply, Nat.mul_mod_right, ↓reduceDIte]
    rfl
  · simp [qam16RotBits_apply, qam16RotCodeword_apply]
  · simp [qam16RotBits_apply, qam16RotCodeword_apply]
  · simp [qam16RotBits_apply, qam16RotCodeword_apply]

/-- Injectivity of the word-level 16-QAM mapper. -/
theorem qam16Map_injective {m : ℕ} : Function.Injective (@qam16Map m) := by
  intro c c' h
  funext k
  have hk : k.val / 4 < m := by omega
  have hsym := qam16Symbol_injective (congr_fun h ⟨k.val / 4, hk⟩)
  have hmod : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hbit := congr_fun hsym 0
    have hidx : (⟨4 * (k.val / 4) + (0 : Fin 4).val, by omega⟩ : Fin (4 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit
  · have hbit := congr_fun hsym 1
    have hidx : (⟨4 * (k.val / 4) + (1 : Fin 4).val, by omega⟩ : Fin (4 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit
  · have hbit := congr_fun hsym 2
    have hidx : (⟨4 * (k.val / 4) + (2 : Fin 4).val, by omega⟩ : Fin (4 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit
  · have hbit := congr_fun hsym 3
    have hidx : (⟨4 * (k.val / 4) + (3 : Fin 4).val, by omega⟩ : Fin (4 * m)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbit
    exact hbit

/-! ### MAP LLR Demapping and Rotational Equivariance (Eq. 2) -/

/-- Subset of `M_b`-bit labels whose `k`-th coordinate equals `bit`. -/
def bitLabelSet {M_b : ℕ} (k : Fin M_b) (bit : ZMod 2) : Finset (Fin M_b → ZMod 2) :=
  Finset.univ.filter fun b ↦ b k = bit

theorem bitLabelSet_def {M_b : ℕ} (k : Fin M_b) (bit : ZMod 2) :
    bitLabelSet k bit = Finset.univ.filter fun b ↦ b k = bit := by
  unfold bitLabelSet
  rfl

@[simp]
theorem mem_bitLabelSet_iff {M_b : ℕ} (k : Fin M_b) (bit : ZMod 2) (b : Fin M_b → ZMod 2) :
    b ∈ bitLabelSet k bit ↔ b k = bit := by
  simp [bitLabelSet]

/-- Maximum a posteriori (MAP) bit log-likelihood ratio (LLR) for bit position `k` given received
symbol `y` and noise variance `σsq = σ²` under equally likely constellation symbols. -/
noncomputable def mapLLR {M_b : ℕ} (sym : (Fin M_b → ZMod 2) → ℂ)
    (σsq : ℝ) (y : ℂ) (k : Fin M_b) : ℝ :=
  Real.log
    ((∑ b ∈ bitLabelSet k 1, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq))) /
     (∑ b ∈ bitLabelSet k 0, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq))))

theorem mapLLR_def {M_b : ℕ} (sym : (Fin M_b → ZMod 2) → ℂ) (σsq : ℝ) :
    mapLLR sym σsq = fun y k ↦
      Real.log
        ((∑ b ∈ bitLabelSet k 1, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq))) /
         (∑ b ∈ bitLabelSet k 0, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq)))) := by
  unfold mapLLR
  rfl

@[simp]
theorem mapLLR_apply {M_b : ℕ} (sym : (Fin M_b → ZMod 2) → ℂ)
    (σsq : ℝ) (y : ℂ) (k : Fin M_b) :
    mapLLR sym σsq y k =
      Real.log
        ((∑ b ∈ bitLabelSet k 1, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq))) /
         (∑ b ∈ bitLabelSet k 0, Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq)))) := by
  unfold mapLLR
  rfl

private lemma sum_likelihood_rot_eq {M_b : ℕ} (sym : (Fin M_b → ZMod 2) → ℂ)
    (σsq : ℝ) (y ω : ℂ) (hω : ‖ω‖ = 1) (ρ : (Fin M_b → ZMod 2) ≃ (Fin M_b → ZMod 2))
    (hsym : ∀ b, sym (ρ b) = sym b * ω) (k j : Fin M_b) (f bit : ZMod 2)
    (hbit : ∀ b, (ρ b) k = f + b j) :
    (∑ b ∈ bitLabelSet k bit, Real.exp (-‖y * ω - sym b‖ ^ 2 / (2 * σsq))) =
      ∑ b ∈ bitLabelSet j (bit - f), Real.exp (-‖y - sym b‖ ^ 2 / (2 * σsq)) := by
  refine Finset.sum_nbij' (s := bitLabelSet k bit) (t := bitLabelSet j (bit - f))
    ρ.symm ρ ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_bitLabelSet_iff] at hb ⊢
    have h1 := hbit (ρ.symm b)
    rw [ρ.apply_symm_apply] at h1
    rw [hb] at h1
    calc
      ρ.symm b j = f + ρ.symm b j - f := by ring
      _ = bit - f := by rw [← h1]
  · intro b hb
    rw [mem_bitLabelSet_iff] at hb ⊢
    rw [hbit, hb]
    ring
  · intro b _
    exact ρ.apply_symm_apply b
  · intro b _
    exact ρ.symm_apply_apply b
  · intro b _
    have hdiff : y * ω - sym b = (y - sym (ρ.symm b)) * ω := by
      have hs := hsym (ρ.symm b)
      rw [ρ.apply_symm_apply] at hs
      rw [hs, sub_mul]
    rw [hdiff, norm_mul, hω, mul_one]

/-- General rotational equivariance of `mapLLR` under a unit-modulus multiplication `y ↦ y * ω`
induced by a bit-label equivalence `ρ` with `(ρ b) k = f + b j`. -/
theorem mapLLR_mul_of_equiv {M_b : ℕ} (sym : (Fin M_b → ZMod 2) → ℂ) (σsq : ℝ) (y : ℂ)
    (ω : ℂ) (hω : ‖ω‖ = 1) (ρ : (Fin M_b → ZMod 2) ≃ (Fin M_b → ZMod 2))
    (hsym : ∀ b, sym (ρ b) = sym b * ω) (k j : Fin M_b) (f : ZMod 2)
    (hbit : ∀ b, (ρ b) k = f + b j) :
    mapLLR sym σsq (y * ω) k = (if f = 0 then 1 else -1) * mapLLR sym σsq y j := by
  rw [mapLLR_apply, mapLLR_apply,
    sum_likelihood_rot_eq sym σsq y ω hω ρ hsym k j f 1 hbit,
    sum_likelihood_rot_eq sym σsq y ω hω ρ hsym k j f 0 hbit]
  rcases zmod2_cases f with rfl | rfl
  · simp
  · have h1 : (1 - (1 : ZMod 2)) = 0 := rfl
    have h0 : (0 - (1 : ZMod 2)) = 1 := rfl
    rw [h1, h0]
    split_ifs with hne
    · cases hne
    · simp only [neg_mul, one_mul]
      rw [← inv_div, Real.log_inv]

private lemma norm_exp_neg_I_mul_pi_div_two :
    ‖Complex.exp (-Complex.I * (Real.pi / 2))‖ = 1 := by
  rw [exp_neg_I_mul_pi_div_two, norm_neg, Complex.norm_I]

/-- Quarter-turn LLR equivariance for QPSK bit `0`: rotating `y` by `exp(-j π / 2)` negates
bit `1`'s LLR because `qpskRotBits b 0 = 1 + b 1`. -/
theorem qpsk_mapLLR_rotate_zero (σsq : ℝ) (y : ℂ) :
    mapLLR qpskSymbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 0 =
      -mapLLR qpskSymbol σsq y 1 := by
  have h := mapLLR_mul_of_equiv qpskSymbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qpskRotEquiv
    (fun b ↦ (qpskSymbol_mul_exp_neg_pi_div_two b).symm) 0 1 1
    (fun b ↦ by simp [qpskRotEquiv, qpskRotBits])
  simpa using h

/-- Quarter-turn LLR equivariance for QPSK bit `1`: rotating `y` by `exp(-j π / 2)` maps bit `0`'s
LLR directly to bit `1` because `qpskRotBits b 1 = b 0`. -/
theorem qpsk_mapLLR_rotate_one (σsq : ℝ) (y : ℂ) :
    mapLLR qpskSymbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 1 =
      mapLLR qpskSymbol σsq y 0 := by
  have h := mapLLR_mul_of_equiv qpskSymbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qpskRotEquiv
    (fun b ↦ (qpskSymbol_mul_exp_neg_pi_div_two b).symm) 1 0 0
    (fun b ↦ by simp [qpskRotEquiv, qpskRotBits])
  simpa using h

/-- Unified quarter-turn MAP LLR equivariance for QPSK across both bit positions `k ∈ Fin 2`. -/
theorem qpsk_mapLLR_rotate (σsq : ℝ) (y : ℂ) (k : Fin 2) :
    mapLLR qpskSymbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) k =
      if k = 0 then -mapLLR qpskSymbol σsq y 1 else mapLLR qpskSymbol σsq y 0 := by
  fin_cases k
  · exact qpsk_mapLLR_rotate_zero σsq y
  · exact qpsk_mapLLR_rotate_one σsq y

/-- Quarter-turn LLR equivariance for 16-QAM bit `0` (`qam16RotBits b 0 = 1 + b 1`). -/
theorem qam16_mapLLR_rotate_zero (σsq : ℝ) (y : ℂ) :
    mapLLR qam16Symbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 0 =
      -mapLLR qam16Symbol σsq y 1 := by
  have h := mapLLR_mul_of_equiv qam16Symbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qam16RotEquiv
    (fun b ↦ (qam16Symbol_mul_exp_neg_pi_div_two b).symm) 0 1 1
    (fun b ↦ by simp [qam16RotEquiv, qam16RotBits])
  simpa using h

/-- Quarter-turn LLR equivariance for 16-QAM bit `1` (`qam16RotBits b 1 = b 0`). -/
theorem qam16_mapLLR_rotate_one (σsq : ℝ) (y : ℂ) :
    mapLLR qam16Symbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 1 =
      mapLLR qam16Symbol σsq y 0 := by
  have h := mapLLR_mul_of_equiv qam16Symbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qam16RotEquiv
    (fun b ↦ (qam16Symbol_mul_exp_neg_pi_div_two b).symm) 1 0 0
    (fun b ↦ by simp [qam16RotEquiv, qam16RotBits])
  simpa using h

/-- Quarter-turn LLR equivariance for 16-QAM bit `2` (`qam16RotBits b 2 = b 3`). -/
theorem qam16_mapLLR_rotate_two (σsq : ℝ) (y : ℂ) :
    mapLLR qam16Symbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 2 =
      mapLLR qam16Symbol σsq y 3 := by
  have h := mapLLR_mul_of_equiv qam16Symbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qam16RotEquiv
    (fun b ↦ (qam16Symbol_mul_exp_neg_pi_div_two b).symm) 2 3 0
    (fun b ↦ by simp [qam16RotEquiv, qam16RotBits])
  simpa using h

/-- Quarter-turn LLR equivariance for 16-QAM bit `3` (`qam16RotBits b 3 = b 2`). -/
theorem qam16_mapLLR_rotate_three (σsq : ℝ) (y : ℂ) :
    mapLLR qam16Symbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) 3 =
      mapLLR qam16Symbol σsq y 2 := by
  have h := mapLLR_mul_of_equiv qam16Symbol σsq y (Complex.exp (-Complex.I * (Real.pi / 2)))
    norm_exp_neg_I_mul_pi_div_two qam16RotEquiv
    (fun b ↦ (qam16Symbol_mul_exp_neg_pi_div_two b).symm) 3 2 0
    (fun b ↦ by simp [qam16RotEquiv, qam16RotBits])
  simpa using h

/-- Unified quarter-turn MAP LLR equivariance for 16-QAM across all bit positions `k ∈ Fin 4`. -/
theorem qam16_mapLLR_rotate (σsq : ℝ) (y : ℂ) (k : Fin 4) :
    mapLLR qam16Symbol σsq (y * Complex.exp (-Complex.I * (Real.pi / 2))) k =
      match k with
      | 0 => -mapLLR qam16Symbol σsq y 1
      | 1 => mapLLR qam16Symbol σsq y 0
      | 2 => mapLLR qam16Symbol σsq y 3
      | 3 => mapLLR qam16Symbol σsq y 2 := by
  fin_cases k
  · exact qam16_mapLLR_rotate_zero σsq y
  · exact qam16_mapLLR_rotate_one σsq y
  · exact qam16_mapLLR_rotate_two σsq y
  · exact qam16_mapLLR_rotate_three σsq y

end Papers.arxiv_2305_01972
