module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.Stage2DesignBlocks

/-!
# Stage-2 `C` Design Matrix Tail Bounds (`etaA`–`etaC`, `etaCMax`, and Lemma 7)

This module formalizes the Stage-2 target design matrix concentration bound `etaC` (`η_C`) and its
`deltaABCase`-based parametric form from Lemma 7 in Appendix G of
Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification
of Linear Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`),
under standard Lean axioms:

1. **Parametric and instantiated tail functions**: `deltaABCase`, `etaA_of`–`etaC_of`, and
   `etaA`–`etaC`, together with the validity thresholds `deltaABMax`, `etaQuadMax`, `etaABMax`, and
   `etaCMax` ensuring every nested Stage-1 evaluation lies inside `thm2_hatAB_bounded_restate`'s
   domain.
2. **Nonnegativity, monotonicity, and antitonicity**: `etaC_of_nonneg`, `etaC_of_monotone`, and
   antitonicity on `[0, etaCMax ... (εmax / 2)]`.
3. **Lemma 7 (`C`-bound)**: `prob_prod_matrix_sub_le`, `lemma7_C_prob_le_of`,
   `lemma7_C_prob_le_deltaABCase` (uniformly valid including `Y = 0`), and `lemma7_bounded_C`.

## Main declarations

* `Papers.arxiv_2106_16078.deltaABCase`, `Papers.arxiv_2106_16078.etaA_of`,
  `Papers.arxiv_2106_16078.etaB_of`, `Papers.arxiv_2106_16078.etaAB_of`,
  `Papers.arxiv_2106_16078.etaAM_of`, `Papers.arxiv_2106_16078.etaKL_of`,
  `Papers.arxiv_2106_16078.etaC_of`.
* `Papers.arxiv_2106_16078.etaA`, `Papers.arxiv_2106_16078.etaB`,
  `Papers.arxiv_2106_16078.etaAB`, `Papers.arxiv_2106_16078.etaAM`,
  `Papers.arxiv_2106_16078.etaKL`, `Papers.arxiv_2106_16078.etaC`.
* `Papers.arxiv_2106_16078.deltaABMax`, `Papers.arxiv_2106_16078.etaQuadMax`,
  `Papers.arxiv_2106_16078.etaABMax`, `Papers.arxiv_2106_16078.etaCMax`.
* `Papers.arxiv_2106_16078.prob_prod_matrix_sub_le`,
  `Papers.arxiv_2106_16078.lemma7_C_prob_le_of`,
  `Papers.arxiv_2106_16078.lemma7_C_prob_le_deltaABCase`,
  `Papers.arxiv_2106_16078.lemma7_bounded_C`.

## Source correspondence

* Appendix G (`arxiv.tex`, lines 2856–2895, 3085–3304): Lemma 7
  (`C`-bound of `\label{lem:bounded_C_and_D}`).

## Formalization Notes

* See `Papers/arxiv_2106_16078/README.md` for Erratum 4 (`8 * √‖A‖` vs. `8 * ‖A‖`, zero-matrix
  denominators, and unrestricted `ε > 0` without `etaCMax`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Stage-1 Case-Split Tail `deltaABCase` and Parametric `etaA`–`etaC` Functions -/

section EtaFunctions

/-- Case-split Stage-1 nominal bound `δ_{AB,0}(ε, ε_max)` dropping the `Y = 0` third term. -/
def deltaABCase {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) +
    deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (ε / 3)) +
    (if Y = 0 then 0 else
      deltaZZ nr cN Z (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax) +
    deltaZZ nr cN Z (Real.sqrt (ε / 3)) εmax

theorem deltaABCase_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    deltaABCase nr cN Y Z ε εmax =
      deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) +
        deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (ε / 3)) +
        (if Y = 0 then 0 else
          deltaZZ nr cN Z (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)))
            εmax) +
        deltaZZ nr cN Z (Real.sqrt (ε / 3)) εmax := by rfl

theorem deltaABCase_eq_deltaAB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} (hY : Y ≠ 0) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : deltaABCase nr cN Y Z ε εmax = deltaAB nr cN Y Z ε εmax := by
  simp only [deltaABCase_def, deltaAB_def, hY, ↓reduceIte]

theorem deltaABCase_le_deltaAB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    deltaABCase nr cN Y Z ε εmax ≤ deltaAB nr cN Y Z ε εmax := by
  rw [deltaABCase_def, deltaAB_def]
  split_ifs with hY
  · have h0 : 0 ≤ deltaZZ nr cN Z 0 εmax := by
      rw [deltaZZ_def]; exact gramDeltaInv_nonneg Z (deltaY_nonneg n ℓ nr cN) 0 εmax
    have hsqrt : Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) = 0 := by simp [hY]
    rw [hsqrt, mul_zero, div_zero]
    linarith
  · exact le_rfl

theorem deltaABCase_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    0 ≤ deltaABCase nr cN Y Z ε εmax := by
  rw [deltaABCase_def]
  have h1 := deltaYZ_nonneg n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε)
  have h2 := deltaYZ_nonneg n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (ε / 3))
  have h4 : 0 ≤ deltaZZ nr cN Z (Real.sqrt (ε / 3)) εmax := by
    rw [deltaZZ_def]; exact gramDeltaInv_nonneg Z (deltaY_nonneg n ℓ nr cN) _ εmax
  split_ifs with hY
  · linarith
  · have h3 : 0 ≤ deltaZZ nr cN Z
        (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax := by
      rw [deltaZZ_def]; exact gramDeltaInv_nonneg Z (deltaY_nonneg n ℓ nr cN) _ εmax
    linarith

theorem antitoneOn_deltaABCase {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ deltaABCase nr cN Y Z ε εmax)
      {ε | 0 ≤ ε ∧ ε ≤ (3 / 4 : ℝ) * εmax ^ 2 ∧
        (Y ≠ 0 →
          ε ≤ (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))} := by
  rintro u ⟨hu0, hu_sq, hu_lin⟩ v ⟨hv0, hv_sq, hv_lin⟩ huv; dsimp only
  rw [deltaABCase_def, deltaABCase_def]
  have hlamMin : 0 ≤ (Z * Zᵀ).lambdaMin := (posSemidef_mul_transpose_self Z).lambdaMin_nonneg
  have hc0 : 0 ≤ (1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin := mul_nonneg (by norm_num) hlamMin
  have hs_nn : 0 ≤ ‖Y‖ + ‖Z‖ := add_nonneg (norm_nonneg Y) (norm_nonneg Z)
  have ht1 : deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * v) ≤
      deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * u) :=
    antitoneOn_deltaYZ n ℓ nr cN hs_nn (mul_nonneg hc0 hu0) (mul_nonneg hc0 hv0)
      (mul_le_mul_of_nonneg_left huv hc0)
  have ht2 : deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (v / 3)) ≤
      deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (u / 3)) :=
    antitoneOn_deltaYZ n ℓ nr cN hs_nn (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith))
  have ht3 : (if Y = 0 then 0 else
      deltaZZ nr cN Z (v / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax) ≤
      (if Y = 0 then 0 else
        deltaZZ nr cN Z
          (u / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax) := by
    split_ifs with hY
    · exact le_rfl
    · set L := Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)
      have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
      have h1 : 0 ≤ u / (3 * L) := div_nonneg hu0 (mul_nonneg (by norm_num) hL_nn)
      have h2 : v / (3 * L) ≤ εmax / 2 := by
        rcases hL_nn.eq_or_lt with hL0 | hL_pos
        · simp [← hL0]; linarith
        · rw [div_le_iff₀ (by positivity : 0 < 3 * L)]; linarith [hv_lin hY]
      have huv' : u / (3 * L) ≤ v / (3 * L) :=
        div_le_div_of_nonneg_right huv (mul_nonneg (by norm_num) hL_nn)
      exact antitoneOn_deltaZZ nr cN Z hεmax ⟨h1, huv'.trans h2⟩ ⟨h1.trans huv', h2⟩ huv'
  have ht4 : deltaZZ nr cN Z (Real.sqrt (v / 3)) εmax ≤
      deltaZZ nr cN Z (Real.sqrt (u / 3)) εmax := by
    have hv_rt : Real.sqrt (v / 3) ≤ εmax / 2 := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ εmax / 2)] using
        Real.sqrt_le_sqrt (by linarith : v / 3 ≤ (εmax / 2) ^ 2)
    have huv' : Real.sqrt (u / 3) ≤ Real.sqrt (v / 3) := Real.sqrt_le_sqrt (by linarith)
    exact antitoneOn_deltaZZ nr cN Z hεmax
      ⟨Real.sqrt_nonneg _, huv'.trans hv_rt⟩ ⟨Real.sqrt_nonneg _, hv_rt⟩ huv'
  linarith

/-- Parametric `η_A` bound for `tildeA(Ahat) - tildeA(A)` given any Stage-1 tail `δ_AB`. -/
def etaA_of {n : ℕ} (δ_AB : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : ℝ :=
  δ_AB (Real.sqrt ε / 2) + if A = 0 then 0 else δ_AB (ε / (8 * ‖A‖))

theorem etaA_of_def {n : ℕ} (δ_AB : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    etaA_of δ_AB A ε = δ_AB (Real.sqrt ε / 2) + if A = 0 then 0 else δ_AB (ε / (8 * ‖A‖)) := by
  rfl

/-- Parametric `η_B` bound for `tildeB(Bhat) - tildeB(B)` given any Stage-1 tail `δ_AB`. -/
def etaB_of {n m : ℕ} (δ_AB : ℝ → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) : ℝ :=
  δ_AB (Real.sqrt ε / 2) + if B = 0 then 0 else δ_AB (ε / (8 * ‖B‖))

theorem etaB_of_def {n m : ℕ} (δ_AB : ℝ → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) :
    etaB_of δ_AB B ε = δ_AB (Real.sqrt ε / 2) + if B = 0 then 0 else δ_AB (ε / (8 * ‖B‖)) := by
  rfl

/-- Parametric `η_{AB}` bound for `K_BA` / `K_AB` perturbations given any Stage-1 tail `δ_AB`. -/
def etaAB_of {n m : ℕ} (δ_AB : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) : ℝ :=
  2 * δ_AB (Real.sqrt (ε / 3)) +
    (if B = 0 then 0 else δ_AB (ε / (3 * ‖B‖))) +
    (if A = 0 then 0 else δ_AB (ε / (3 * ‖A‖)))

theorem etaAB_of_def {n m : ℕ} (δ_AB : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) :
    etaAB_of δ_AB A B ε = 2 * δ_AB (Real.sqrt (ε / 3)) +
      (if B = 0 then 0 else δ_AB (ε / (3 * ‖B‖))) +
      (if A = 0 then 0 else δ_AB (ε / (3 * ‖A‖))) := by rfl

/-- Parametric `η_{AM}` bound for `\tilde{A} \hat{M}_1 - \tilde{A} M_1`. -/
def etaAM_of {n ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  (if M1 = 0 then 0 else etaA_of δ_AB A (ε / (3 * ‖M1‖))) +
    (if A = 0 then 0 else etaD n ℓ nr cF (ε / (6 * ‖A‖ ^ 2))) +
    etaA_of δ_AB A (Real.sqrt (ε / 3)) + etaD n ℓ nr cF (Real.sqrt (ε / 3))

theorem etaAM_of_def {n ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (ε : ℝ) :
    etaAM_of δ_AB nr cF A M1 ε =
      (if M1 = 0 then 0 else etaA_of δ_AB A (ε / (3 * ‖M1‖))) +
        (if A = 0 then 0 else etaD n ℓ nr cF (ε / (6 * ‖A‖ ^ 2))) +
        etaA_of δ_AB A (Real.sqrt (ε / 3)) + etaD n ℓ nr cF (Real.sqrt (ε / 3)) := by rfl

/-- Parametric `η_{KL}` bound for `K_{BA} \hat{L}_1 - K_{BA} L_1`. -/
def etaKL_of {n m ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  (if L1 = 0 then 0 else etaAB_of δ_AB A B (ε / (3 * ‖L1‖))) +
    (if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW (ε / (3 * ‖A‖ * ‖B‖))) +
    etaAB_of δ_AB A B (Real.sqrt (ε / 3)) + etaL n m ℓ nr cW (Real.sqrt (ε / 3))

theorem etaKL_of_def {n m ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (ε : ℝ) :
    etaKL_of δ_AB nr cW A B L1 ε =
      (if L1 = 0 then 0 else etaAB_of δ_AB A B (ε / (3 * ‖L1‖))) +
        (if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW (ε / (3 * ‖A‖ * ‖B‖))) +
        etaAB_of δ_AB A B (Real.sqrt (ε / 3)) + etaL n m ℓ nr cW (Real.sqrt (ε / 3)) := by rfl

/-- Parametric `η_C` bound for `empDesignC - nominalDesignC`. -/
def etaC_of {n m ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (ε : ℝ) : ℝ :=
  etaD n ℓ nr cF (ε / 5) + etaAM_of δ_AB nr cF A M1 (ε / 5) +
    2 * etaKL_of δ_AB nr cW A B L1 (ε / 5) +
    if U = 0 then 0 else etaB_of δ_AB B (ε / (5 * ‖U‖))

theorem etaC_of_def {n m ℓ : ℕ} (δ_AB : ℝ → ℝ) (nr : ℕ) (cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) :
    etaC_of δ_AB nr cF cW A B M1 L1 U ε =
      etaD n ℓ nr cF (ε / 5) + etaAM_of δ_AB nr cF A M1 (ε / 5) +
        2 * etaKL_of δ_AB nr cW A B L1 (ε / 5) +
        if U = 0 then 0 else etaB_of δ_AB B (ε / (5 * ‖U‖)) := by rfl

/-- Stage-2 tail `η_A` instantiated with `deltaAB`. -/
def etaA {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  etaA_of (fun u ↦ deltaAB nr cN Y Z u εmax) A ε

/-- Stage-2 tail `η_B` instantiated with `deltaAB`. -/
def etaB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  etaB_of (fun u ↦ deltaAB nr cN Y Z u εmax) B ε

/-- Stage-2 tail `η_{AB}` instantiated with `deltaAB`. -/
def etaAB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaAB_of (fun u ↦ deltaAB nr cN Y Z u εmax) A B ε

/-- Stage-2 tail `η_{AM}` instantiated with `deltaAB`. -/
def etaAM {n m ℓ : ℕ} (nr : ℕ) (cN cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaAM_of (fun u ↦ deltaAB nr cN Y Z u εmax) nr cF A M1 ε

/-- Stage-2 tail `η_{KL}` instantiated with `deltaAB`. -/
def etaKL {n m ℓ : ℕ} (nr : ℕ) (cN cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  etaKL_of (fun u ↦ deltaAB nr cN Y Z u εmax) nr cW A B L1 ε

/-- Stage-2 tail `η_C` instantiated with `deltaAB` (`lem:bounded_C_and_D`). -/
def etaC {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  etaC_of (fun u ↦ deltaAB nr cN Y Z u εmax) nr cF cW A B M1 L1 U ε

theorem etaA_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaA nr cN A Y Z ε εmax =
      deltaAB nr cN Y Z (Real.sqrt ε / 2) εmax +
        if A = 0 then 0 else deltaAB nr cN Y Z (ε / (8 * ‖A‖)) εmax := by rfl

theorem etaB_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaB nr cN B Y Z ε εmax =
      deltaAB nr cN Y Z (Real.sqrt ε / 2) εmax +
        if B = 0 then 0 else deltaAB nr cN Y Z (ε / (8 * ‖B‖)) εmax := by rfl

theorem etaAB_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaAB nr cN A B Y Z ε εmax =
      2 * deltaAB nr cN Y Z (Real.sqrt (ε / 3)) εmax +
        (if B = 0 then 0 else deltaAB nr cN Y Z (ε / (3 * ‖B‖)) εmax) +
        (if A = 0 then 0 else deltaAB nr cN Y Z (ε / (3 * ‖A‖)) εmax) := by rfl

theorem etaAM_def {n m ℓ : ℕ} (nr : ℕ) (cN cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaAM nr cN cF A M1 Y Z ε εmax =
      (if M1 = 0 then 0 else etaA nr cN A Y Z (ε / (3 * ‖M1‖)) εmax) +
        (if A = 0 then 0 else etaD n ℓ nr cF (ε / (6 * ‖A‖ ^ 2))) +
        etaA nr cN A Y Z (Real.sqrt (ε / 3)) εmax +
        etaD n ℓ nr cF (Real.sqrt (ε / 3)) := by rfl

theorem etaKL_def {n m ℓ : ℕ} (nr : ℕ) (cN cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaKL nr cN cW A B L1 Y Z ε εmax =
      (if L1 = 0 then 0 else etaAB nr cN A B Y Z (ε / (3 * ‖L1‖)) εmax) +
        (if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW (ε / (3 * ‖A‖ * ‖B‖))) +
        etaAB nr cN A B Y Z (Real.sqrt (ε / 3)) εmax +
        etaL n m ℓ nr cW (Real.sqrt (ε / 3)) := by rfl

theorem etaC_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaC nr cN cF cW A B M1 L1 U Y Z ε εmax =
      etaD n ℓ nr cF (ε / 5) + etaAM nr cN cF A M1 Y Z (ε / 5) εmax +
        2 * etaKL nr cN cW A B L1 Y Z (ε / 5) εmax +
        if U = 0 then 0 else etaB nr cN B Y Z (ε / (5 * ‖U‖)) εmax := by rfl

/-- Stage-1 validity bound `3 ε_max min (√(λ_max(Y Yᵀ) λ_max(Z Zᵀ)), ε_max)` (with `ε_max` when
`Y = 0`). -/
def deltaABMax {n m ℓ : ℕ} (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax : ℝ) : ℝ :=
  3 * εmax *
    (if Y = 0 then εmax else min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) εmax)

theorem deltaABMax_def {n m ℓ : ℕ} (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax : ℝ) :
    deltaABMax Y Z εmax = 3 * εmax *
      (if Y = 0 then εmax
        else min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) εmax) := by
  rfl

/-- Validity threshold for `etaA` and `etaB` relative to Stage-1 radius `R`. -/
def etaQuadMax {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (R : ℝ) : ℝ :=
  if M = 0 then 4 * R ^ 2 else min (4 * R ^ 2) (8 * ‖M‖ * R)

theorem etaQuadMax_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (R : ℝ) :
    etaQuadMax M R = if M = 0 then 4 * R ^ 2 else min (4 * R ^ 2) (8 * ‖M‖ * R) := by rfl

/-- Validity threshold for `etaAB` relative to Stage-1 radius `R`. -/
def etaABMax {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : ℝ) : ℝ :=
  min (3 * R ^ 2) (min (if B = 0 then 3 * R ^ 2 else 3 * ‖B‖ * R)
    (if A = 0 then 3 * R ^ 2 else 3 * ‖A‖ * R))

theorem etaABMax_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : ℝ) :
    etaABMax A B R = min (3 * R ^ 2) (min (if B = 0 then 3 * R ^ 2 else 3 * ‖B‖ * R)
      (if A = 0 then 3 * R ^ 2 else 3 * ‖A‖ * R)) := by rfl

/-- Validity threshold `η_{C,max}` ensuring every nested Stage-1 evaluation in `etaC` lies inside
Theorem 2's validity domain. -/
def etaCMax {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax : ℝ) : ℝ :=
  let R := deltaABMax Y Z εmax
  let RA := etaQuadMax A R
  let RB := etaQuadMax B R
  let RAB := etaABMax A B R
  let RAM := min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
  let RKL := min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB)
  min (5 * RAM) (min (5 * RKL) (if U = 0 then 5 * RAM else 5 * ‖U‖ * RB))

theorem etaCMax_def {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax : ℝ) :
    etaCMax A B M1 L1 U Y Z εmax =
      let R := deltaABMax Y Z εmax
      let RA := etaQuadMax A R
      let RB := etaQuadMax B R
      let RAB := etaABMax A B R
      let RAM := min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
      let RKL := min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB)
      min (5 * RAM) (min (5 * RKL) (if U = 0 then 5 * RAM else 5 * ‖U‖ * RB)) := by rfl

theorem deltaABMax_pos {n m ℓ : ℕ} {Y : Matrix (Fin n) (Fin ℓ) ℝ}
    {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ} (hUnit : IsUnit (Z * Zᵀ))
    {εmax : ℝ} (hεmax : 0 < εmax) : 0 < deltaABMax Y Z εmax := by
  rw [deltaABMax_def]; split_ifs with hY
  · positivity
  · have hn : Nonempty (Fin n) := by
      by_contra h0; have : IsEmpty (Fin n) := not_nonempty_iff.mp h0
      exact hY (Subsingleton.elim Y 0)
    have hZne : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl (Classical.arbitrary (Fin n))⟩
    obtain ⟨_, _, hZmax⟩ := gram_posDef_and_eigen_pos hUnit
    have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
      (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
    have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hL_pos : 0 < Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) :=
      Real.sqrt_pos.mpr (by rw [hY_max]; positivity)
    positivity

private lemma etaQuadMax_pos {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) {R : ℝ} (hR : 0 < R) : 0 < etaQuadMax M R := by
  rw [etaQuadMax_def]; by_cases hM : M = 0 <;> simp only [hM, ↓reduceIte]
  · positivity
  · have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM; positivity

private lemma etaQuadMax_lt {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) :
    etaQuadMax M R₁ < etaQuadMax M R₂ := by
  rw [etaQuadMax_def, etaQuadMax_def]; by_cases hM : M = 0 <;> simp only [hM, ↓reduceIte]
  · nlinarith
  · have hM_pos : 0 < 8 * ‖M‖ := by have := norm_pos_iff.mpr hM; positivity
    exact lt_min ((min_le_left _ _).trans_lt (by nlinarith))
      ((min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left h12 hM_pos))

theorem etaCMax_pos {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    0 < etaCMax A B M1 L1 U Y Z εmax := by
  set R := deltaABMax Y Z εmax
  set RA := etaQuadMax A R
  set RB := etaQuadMax B R
  set RAB := etaABMax A B R
  have hR : 0 < R := deltaABMax_pos (Y := Y) hUnit hεmax
  have hRA : 0 < RA := etaQuadMax_pos A hR
  have hRB : 0 < RB := etaQuadMax_pos B hR
  have hRAB : 0 < RAB := by
    dsimp only [RAB]; rw [etaABMax_def]; refine lt_min (by positivity) (lt_min ?_ ?_)
    · by_cases hB : B = 0 <;> simp only [hB, ↓reduceIte]
      · positivity
      · have := norm_pos_iff.mpr hB; positivity
    · by_cases hA : A = 0 <;> simp only [hA, ↓reduceIte]
      · positivity
      · have := norm_pos_iff.mpr hA; positivity
  have hRAM : 0 < min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA) := by
    by_cases hM1 : M1 = 0 <;> simp only [hM1, ↓reduceIte]
    · positivity
    · have := norm_pos_iff.mpr hM1; positivity
  have hRKL : 0 < min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB) := by
    by_cases hL1 : L1 = 0 <;> simp only [hL1, ↓reduceIte]
    · positivity
    · have := norm_pos_iff.mpr hL1; positivity
  have hRU : 0 < if U = 0 then
        5 * min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
      else 5 * ‖U‖ * RB := by
    by_cases hU : U = 0 <;> simp only [hU, ↓reduceIte]
    · positivity
    · have := norm_pos_iff.mpr hU; positivity
  rw [etaCMax_def]; exact lt_min (by positivity) (lt_min (by positivity) hRU)

private lemma deltaABMax_lt_of_half {n m ℓ : ℕ} (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ} (hUnit : IsUnit (Z * Zᵀ))
    {εmax : ℝ} (hεmax : 0 < εmax) :
    deltaABMax Y Z (εmax / 2) < deltaABMax Y Z εmax := by
  rw [deltaABMax_def, deltaABMax_def]; by_cases hY : Y = 0 <;> simp only [hY, ↓reduceIte]
  · nlinarith
  · have hn : Nonempty (Fin n) := by
      by_contra h0; have : IsEmpty (Fin n) := not_nonempty_iff.mp h0
      exact hY (Subsingleton.elim Y 0)
    have hZne : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl (Classical.arbitrary (Fin n))⟩
    obtain ⟨_, _, hZmax⟩ := gram_posDef_and_eigen_pos hUnit
    have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
      (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
    have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hL_pos : 0 < Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) :=
      Real.sqrt_pos.mpr (by rw [hY_max]; positivity)
    have h1 : min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) (εmax / 2) ≤
        min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) εmax :=
      min_le_min le_rfl (by linarith)
    have h0 : 0 < min (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) (εmax / 2) :=
      lt_min hL_pos (half_pos hεmax)
    nlinarith

theorem etaCMax_half_lt {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    etaCMax A B M1 L1 U Y Z (εmax / 2) < etaCMax A B M1 L1 U Y Z εmax := by
  set R₁ := deltaABMax Y Z (εmax / 2)
  set R₂ := deltaABMax Y Z εmax
  have hR0 : 0 < R₁ := deltaABMax_pos hUnit (half_pos hεmax)
  have hR_lt : R₁ < R₂ := deltaABMax_lt_of_half Y hUnit hεmax
  have hRA0 : 0 < etaQuadMax A R₁ := etaQuadMax_pos A hR0
  have hRB0 : 0 < etaQuadMax B R₁ := etaQuadMax_pos B hR0
  have hRA_lt : etaQuadMax A R₁ < etaQuadMax A R₂ := etaQuadMax_lt A hR0 hR_lt
  have hRB_lt : etaQuadMax B R₁ < etaQuadMax B R₂ := etaQuadMax_lt B hR0 hR_lt
  have hRAB0 : 0 < etaABMax A B R₁ := by
    rw [etaABMax_def]; refine lt_min (by positivity) (lt_min ?_ ?_)
    · by_cases hB : B = 0 <;> simp only [hB, ↓reduceIte]
      · positivity
      · have := norm_pos_iff.mpr hB; positivity
    · by_cases hA : A = 0 <;> simp only [hA, ↓reduceIte]
      · positivity
      · have := norm_pos_iff.mpr hA; positivity
  have hRAB_lt : etaABMax A B R₁ < etaABMax A B R₂ := by
    rw [etaABMax_def, etaABMax_def]
    refine lt_min ((min_le_left _ _).trans_lt (by nlinarith))
      (lt_min ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt ?_))
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ?_)))
    · by_cases hB : B = 0 <;> simp only [hB, ↓reduceIte]
      · nlinarith
      · have hB_pos : 0 < 3 * ‖B‖ := by have := norm_pos_iff.mpr hB; positivity
        exact mul_lt_mul_of_pos_left hR_lt hB_pos
    · by_cases hA : A = 0 <;> simp only [hA, ↓reduceIte]
      · nlinarith
      · have hA_pos : 0 < 3 * ‖A‖ := by have := norm_pos_iff.mpr hA; positivity
        exact mul_lt_mul_of_pos_left hR_lt hA_pos
  have hRAM_lt : min (3 * etaQuadMax A R₁ ^ 2)
      (if M1 = 0 then 3 * etaQuadMax A R₁ ^ 2 else 3 * ‖M1‖ * etaQuadMax A R₁) <
      min (3 * etaQuadMax A R₂ ^ 2)
      (if M1 = 0 then 3 * etaQuadMax A R₂ ^ 2 else 3 * ‖M1‖ * etaQuadMax A R₂) := by
    by_cases hM1 : M1 = 0 <;> simp only [hM1, ↓reduceIte]
    · rw [min_self, min_self]; nlinarith
    · have hM1_pos : 0 < 3 * ‖M1‖ := by have := norm_pos_iff.mpr hM1; positivity
      exact lt_min ((min_le_left _ _).trans_lt (by nlinarith))
        ((min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left hRA_lt hM1_pos))
  have hRKL_lt : min (3 * etaABMax A B R₁ ^ 2)
      (if L1 = 0 then 3 * etaABMax A B R₁ ^ 2 else 3 * ‖L1‖ * etaABMax A B R₁) <
      min (3 * etaABMax A B R₂ ^ 2)
      (if L1 = 0 then 3 * etaABMax A B R₂ ^ 2 else 3 * ‖L1‖ * etaABMax A B R₂) := by
    by_cases hL1 : L1 = 0 <;> simp only [hL1, ↓reduceIte]
    · rw [min_self, min_self]; nlinarith
    · have hL1_pos : 0 < 3 * ‖L1‖ := by have := norm_pos_iff.mpr hL1; positivity
      exact lt_min ((min_le_left _ _).trans_lt (by nlinarith))
        ((min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left hRAB_lt hL1_pos))
  rw [etaCMax_def, etaCMax_def]; dsimp only
  refine lt_min ((min_le_left _ _).trans_lt (by linarith))
    (lt_min ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ?_)))
  by_cases hU : U = 0 <;> simp only [hU, ↓reduceIte]
  · linarith
  · have hU_pos : 0 < 5 * ‖U‖ := by have := norm_pos_iff.mpr hU; positivity
    exact mul_lt_mul_of_pos_left hRB_lt hU_pos

theorem etaC_of_nonneg {n m ℓ : ℕ} (nr : ℕ) (cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {δ_AB : ℝ → ℝ} (hδ : ∀ u, 0 ≤ δ_AB u) (ε : ℝ) :
    0 ≤ etaC_of δ_AB nr cF cW A B M1 L1 U ε := by
  have hA : ∀ u, 0 ≤ etaA_of δ_AB A u := fun u ↦ by
    rw [etaA_of_def]; split_ifs <;> linarith [hδ (Real.sqrt u / 2), hδ (u / (8 * ‖A‖))]
  have hB : ∀ u, 0 ≤ etaB_of δ_AB B u := fun u ↦ by
    rw [etaB_of_def]; split_ifs <;> linarith [hδ (Real.sqrt u / 2), hδ (u / (8 * ‖B‖))]
  have hAB : ∀ u, 0 ≤ etaAB_of δ_AB A B u := fun u ↦ by
    rw [etaAB_of_def]
    have h1 := hδ (Real.sqrt (u / 3))
    have h2 : 0 ≤ if B = 0 then 0 else δ_AB (u / (3 * ‖B‖)) := by
      split_ifs; · exact le_rfl
      · exact hδ _
    have h3 : 0 ≤ if A = 0 then 0 else δ_AB (u / (3 * ‖A‖)) := by
      split_ifs; · exact le_rfl
      · exact hδ _
    linarith
  have hAM : 0 ≤ etaAM_of δ_AB nr cF A M1 (ε / 5) := by
    rw [etaAM_of_def]
    have h1 : 0 ≤ if M1 = 0 then 0 else etaA_of δ_AB A ((ε / 5) / (3 * ‖M1‖)) := by
      split_ifs; · exact le_rfl
      · exact hA _
    have h2 : 0 ≤ if A = 0 then 0 else etaD n ℓ nr cF ((ε / 5) / (6 * ‖A‖ ^ 2)) := by
      split_ifs; · exact le_rfl
      · exact etaD_nonneg _ _ _ _ _
    linarith [hA (Real.sqrt ((ε / 5) / 3)), etaD_nonneg n ℓ nr cF (Real.sqrt ((ε / 5) / 3))]
  have hKL : 0 ≤ etaKL_of δ_AB nr cW A B L1 (ε / 5) := by
    rw [etaKL_of_def]
    have h1 : 0 ≤ if L1 = 0 then 0 else etaAB_of δ_AB A B ((ε / 5) / (3 * ‖L1‖)) := by
      split_ifs; · exact le_rfl
      · exact hAB _
    have h2 : 0 ≤ if A = 0 ∨ B = 0 then 0 else
        etaL n m ℓ nr cW ((ε / 5) / (3 * ‖A‖ * ‖B‖)) := by
      split_ifs; · exact le_rfl
      · exact etaL_nonneg _ _ _ _ _ _
    linarith [hAB (Real.sqrt ((ε / 5) / 3)), etaL_nonneg n m ℓ nr cW (Real.sqrt ((ε / 5) / 3))]
  have hU : 0 ≤ if U = 0 then 0 else etaB_of δ_AB B (ε / (5 * ‖U‖)) := by
    split_ifs; · exact le_rfl
    · exact hB _
  rw [etaC_of_def]; linarith [etaD_nonneg n ℓ nr cF (ε / 5)]

theorem etaC_of_monotone {n m ℓ : ℕ} (nr : ℕ) (cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) {δ₁ δ₂ : ℝ → ℝ}
    (hδ : ∀ u > 0, δ₁ u ≤ δ₂ u) {ε : ℝ} (hε : 0 < ε) :
    etaC_of δ₁ nr cF cW A B M1 L1 U ε ≤ etaC_of δ₂ nr cF cW A B M1 L1 U ε := by
  have hA : ∀ u > 0, etaA_of δ₁ A u ≤ etaA_of δ₂ A u := fun u hu ↦ by
    rw [etaA_of_def, etaA_of_def]
    refine add_le_add (hδ _ (by positivity)) ?_
    split_ifs with h0; · exact le_rfl
    · have : 0 < ‖A‖ := norm_pos_iff.mpr h0; exact hδ _ (by positivity)
  have hB : ∀ u > 0, etaB_of δ₁ B u ≤ etaB_of δ₂ B u := fun u hu ↦ by
    rw [etaB_of_def, etaB_of_def]
    refine add_le_add (hδ _ (by positivity)) ?_
    split_ifs with h0; · exact le_rfl
    · have : 0 < ‖B‖ := norm_pos_iff.mpr h0; exact hδ _ (by positivity)
  have hAB : ∀ u > 0, etaAB_of δ₁ A B u ≤ etaAB_of δ₂ A B u := fun u hu ↦ by
    rw [etaAB_of_def, etaAB_of_def]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hδ _ (by positivity)) zero_le_two)
      ?_) ?_
    · split_ifs with h0; · exact le_rfl
      · have : 0 < ‖B‖ := norm_pos_iff.mpr h0; exact hδ _ (by positivity)
    · split_ifs with h0; · exact le_rfl
      · have : 0 < ‖A‖ := norm_pos_iff.mpr h0; exact hδ _ (by positivity)
  have hAM : etaAM_of δ₁ nr cF A M1 (ε / 5) ≤ etaAM_of δ₂ nr cF A M1 (ε / 5) := by
    rw [etaAM_of_def, etaAM_of_def]
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (hA _ (by positivity))) le_rfl
    split_ifs with h0; · exact le_rfl
    · have : 0 < ‖M1‖ := norm_pos_iff.mpr h0; exact hA _ (by positivity)
  have hKL : etaKL_of δ₁ nr cW A B L1 (ε / 5) ≤ etaKL_of δ₂ nr cW A B L1 (ε / 5) := by
    rw [etaKL_of_def, etaKL_of_def]
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (hAB _ (by positivity))) le_rfl
    split_ifs with h0; · exact le_rfl
    · have : 0 < ‖L1‖ := norm_pos_iff.mpr h0; exact hAB _ (by positivity)
  have hU : (if U = 0 then 0 else etaB_of δ₁ B (ε / (5 * ‖U‖))) ≤
      (if U = 0 then 0 else etaB_of δ₂ B (ε / (5 * ‖U‖))) := by
    split_ifs with h0; · exact le_rfl
    · have : 0 < ‖U‖ := norm_pos_iff.mpr h0; exact hB _ (by positivity)
  rw [etaC_of_def, etaC_of_def]; linarith

theorem antitoneOn_etaC_of {n m ℓ : ℕ} (nr : ℕ) (cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {δ_AB : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hanti : AntitoneOn δ_AB (Set.Icc 0 R)) :
    let RA := etaQuadMax A R
    let RB := etaQuadMax B R
    let RAB := etaABMax A B R
    let RAM := min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
    let RKL := min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB)
    let RC := min (5 * RAM) (min (5 * RKL) (if U = 0 then 5 * RAM else 5 * ‖U‖ * RB))
    AntitoneOn (etaC_of δ_AB nr cF cW A B M1 L1 U) (Set.Icc 0 RC) := by
  intro RA RB RAB RAM RKL RC u ⟨hu0, _⟩ v ⟨hv0, hv_le⟩ huv
  have hA_anti : AntitoneOn (etaA_of δ_AB A) (Set.Icc 0 RA) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RA] at hy_le
    rw [etaA_of_def, etaA_of_def]
    have hx_rt : Real.sqrt x / 2 ≤ Real.sqrt y / 2 := by gcongr
    have hy_rt : Real.sqrt y / 2 ≤ R := by
      have hsq : y ≤ 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hy_le; split_ifs at hy_le
        · exact hy_le
        · exact hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsr; linarith
    have ht1 : δ_AB (Real.sqrt y / 2) ≤ δ_AB (Real.sqrt x / 2) :=
      hanti ⟨by positivity, hx_rt.trans hy_rt⟩ ⟨by positivity, hy_rt⟩ hx_rt
    have ht2 : (if A = 0 then 0 else δ_AB (y / (8 * ‖A‖))) ≤
        if A = 0 then 0 else δ_AB (x / (8 * ‖A‖)) := by
      split_ifs with hA0
      · exact le_rfl
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hy_d : y / (8 * ‖A‖) ≤ R := by
          rw [etaQuadMax_def] at hy_le; simp only [hA0, ↓reduceIte] at hy_le
          rw [div_le_iff₀ (by positivity)]; linarith [hy_le.trans (min_le_right _ _)]
        have hxy_d : x / (8 * ‖A‖) ≤ y / (8 * ‖A‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hB_anti : AntitoneOn (etaB_of δ_AB B) (Set.Icc 0 RB) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RB] at hy_le
    rw [etaB_of_def, etaB_of_def]
    have hx_rt : Real.sqrt x / 2 ≤ Real.sqrt y / 2 := by gcongr
    have hy_rt : Real.sqrt y / 2 ≤ R := by
      have hsq : y ≤ 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hy_le; split_ifs at hy_le
        · exact hy_le
        · exact hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsr; linarith
    have ht1 : δ_AB (Real.sqrt y / 2) ≤ δ_AB (Real.sqrt x / 2) :=
      hanti ⟨by positivity, hx_rt.trans hy_rt⟩ ⟨by positivity, hy_rt⟩ hx_rt
    have ht2 : (if B = 0 then 0 else δ_AB (y / (8 * ‖B‖))) ≤
        if B = 0 then 0 else δ_AB (x / (8 * ‖B‖)) := by
      split_ifs with hB0
      · exact le_rfl
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hy_d : y / (8 * ‖B‖) ≤ R := by
          rw [etaQuadMax_def] at hy_le; simp only [hB0, ↓reduceIte] at hy_le
          rw [div_le_iff₀ (by positivity)]; linarith [hy_le.trans (min_le_right _ _)]
        have hxy_d : x / (8 * ‖B‖) ≤ y / (8 * ‖B‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hAB_anti : AntitoneOn (etaAB_of δ_AB A B) (Set.Icc 0 RAB) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RAB] at hy_le
    rw [etaAB_of_def, etaAB_of_def]; rw [etaABMax_def] at hy_le
    have hx_rt : Real.sqrt (x / 3) ≤ Real.sqrt (y / 3) := Real.sqrt_le_sqrt (by linarith)
    have hy_rt : Real.sqrt (y / 3) ≤ R := by
      have hsq : y ≤ 3 * R ^ 2 := hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt (by linarith : y / 3 ≤ R ^ 2)
      rwa [Real.sqrt_sq hR] at hsr
    have ht1 : δ_AB (Real.sqrt (y / 3)) ≤ δ_AB (Real.sqrt (x / 3)) :=
      hanti ⟨Real.sqrt_nonneg _, hx_rt.trans hy_rt⟩ ⟨Real.sqrt_nonneg _, hy_rt⟩ hx_rt
    have ht2 : (if B = 0 then 0 else δ_AB (y / (3 * ‖B‖))) ≤
        if B = 0 then 0 else δ_AB (x / (3 * ‖B‖)) := by
      split_ifs with hB0
      · exact le_rfl
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hy_d : y / (3 * ‖B‖) ≤ R := by
          have h := hy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          simp only [hB0, ↓reduceIte] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖B‖) ≤ y / (3 * ‖B‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    have ht3 : (if A = 0 then 0 else δ_AB (y / (3 * ‖A‖))) ≤
        if A = 0 then 0 else δ_AB (x / (3 * ‖A‖)) := by
      split_ifs with hA0
      · exact le_rfl
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hy_d : y / (3 * ‖A‖) ≤ R := by
          have h := hy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
          simp only [hA0, ↓reduceIte] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖A‖) ≤ y / (3 * ‖A‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hRA_nn : 0 ≤ RA := by dsimp only [RA]; rw [etaQuadMax_def]; split_ifs <;> positivity
  have hRAB_nn : 0 ≤ RAB := by dsimp only [RAB]; rw [etaABMax_def]; split_ifs <;> positivity
  have hv_RAM : v / 5 ≤ RAM := by linarith [hv_le.trans (min_le_left _ _)]
  have hv_RKL : v / 5 ≤ RKL := by
    linarith [hv_le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hD_le : etaD n ℓ nr cF (v / 5) ≤ etaD n ℓ nr cF (u / 5) :=
    antitoneOn_etaD n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith)
  have hAM_le : etaAM_of δ_AB nr cF A M1 (v / 5) ≤ etaAM_of δ_AB nr cF A M1 (u / 5) := by
    rw [etaAM_of_def, etaAM_of_def]
    have ht1 : (if M1 = 0 then 0 else etaA_of δ_AB A ((v / 5) / (3 * ‖M1‖))) ≤
        if M1 = 0 then 0 else etaA_of δ_AB A ((u / 5) / (3 * ‖M1‖)) := by
      split_ifs with hM1
      · exact le_rfl
      · have hM1_pos : 0 < ‖M1‖ := norm_pos_iff.mpr hM1
        have hv_d : (v / 5) / (3 * ‖M1‖) ≤ RA := by
          have h := hv_RAM.trans (min_le_right _ _); simp only [hM1, ↓reduceIte] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have huv_d : (u / 5) / (3 * ‖M1‖) ≤ (v / 5) / (3 * ‖M1‖) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact hA_anti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
    have ht2 : (if A = 0 then 0 else etaD n ℓ nr cF ((v / 5) / (6 * ‖A‖ ^ 2))) ≤
        if A = 0 then 0 else etaD n ℓ nr cF ((u / 5) / (6 * ‖A‖ ^ 2)) := by
      split_ifs with hA0
      · exact le_rfl
      · exact antitoneOn_etaD n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity))
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have ht3 : etaA_of δ_AB A (Real.sqrt ((v / 5) / 3)) ≤
        etaA_of δ_AB A (Real.sqrt ((u / 5) / 3)) := by
      have hu_rt : Real.sqrt ((u / 5) / 3) ≤ Real.sqrt ((v / 5) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have hv_rt : Real.sqrt ((v / 5) / 3) ≤ RA := by
        have hsq := hv_RAM.trans (min_le_left _ _)
        have hsr := Real.sqrt_le_sqrt (by linarith : (v / 5) / 3 ≤ RA ^ 2)
        rwa [Real.sqrt_sq hRA_nn] at hsr
      exact hA_anti ⟨Real.sqrt_nonneg _, hu_rt.trans hv_rt⟩ ⟨Real.sqrt_nonneg _, hv_rt⟩ hu_rt
    have ht4 : etaD n ℓ nr cF (Real.sqrt ((v / 5) / 3)) ≤
        etaD n ℓ nr cF (Real.sqrt ((u / 5) / 3)) :=
      antitoneOn_etaD n ℓ nr cF (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hKL_le : etaKL_of δ_AB nr cW A B L1 (v / 5) ≤ etaKL_of δ_AB nr cW A B L1 (u / 5) := by
    rw [etaKL_of_def, etaKL_of_def]
    have ht1 : (if L1 = 0 then 0 else etaAB_of δ_AB A B ((v / 5) / (3 * ‖L1‖))) ≤
        if L1 = 0 then 0 else etaAB_of δ_AB A B ((u / 5) / (3 * ‖L1‖)) := by
      split_ifs with hL1
      · exact le_rfl
      · have hL1_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL1
        have hv_d : (v / 5) / (3 * ‖L1‖) ≤ RAB := by
          have h := hv_RKL.trans (min_le_right _ _); simp only [hL1, ↓reduceIte] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have huv_d : (u / 5) / (3 * ‖L1‖) ≤ (v / 5) / (3 * ‖L1‖) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact hAB_anti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
    have ht2 : (if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW ((v / 5) / (3 * ‖A‖ * ‖B‖))) ≤
        if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW ((u / 5) / (3 * ‖A‖ * ‖B‖)) := by
      split_ifs with hAB0
      · exact le_rfl
      · exact antitoneOn_etaL n m ℓ nr cW (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity))
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have ht3 : etaAB_of δ_AB A B (Real.sqrt ((v / 5) / 3)) ≤
        etaAB_of δ_AB A B (Real.sqrt ((u / 5) / 3)) := by
      have hu_rt : Real.sqrt ((u / 5) / 3) ≤ Real.sqrt ((v / 5) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have hv_rt : Real.sqrt ((v / 5) / 3) ≤ RAB := by
        have hsq := hv_RKL.trans (min_le_left _ _)
        have hsr := Real.sqrt_le_sqrt (by linarith : (v / 5) / 3 ≤ RAB ^ 2)
        rwa [Real.sqrt_sq hRAB_nn] at hsr
      exact hAB_anti ⟨Real.sqrt_nonneg _, hu_rt.trans hv_rt⟩ ⟨Real.sqrt_nonneg _, hv_rt⟩ hu_rt
    have ht4 : etaL n m ℓ nr cW (Real.sqrt ((v / 5) / 3)) ≤
        etaL n m ℓ nr cW (Real.sqrt ((u / 5) / 3)) :=
      antitoneOn_etaL n m ℓ nr cW (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hU_le : (if U = 0 then 0 else etaB_of δ_AB B (v / (5 * ‖U‖))) ≤
      if U = 0 then 0 else etaB_of δ_AB B (u / (5 * ‖U‖)) := by
    split_ifs with hU0
    · exact le_rfl
    · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU0
      have hv_d : v / (5 * ‖U‖) ≤ RB := by
        have h := hv_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        simp only [hU0, ↓reduceIte] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      have huv_d : u / (5 * ‖U‖) ≤ v / (5 * ‖U‖) :=
        div_le_div_of_nonneg_right huv (by positivity)
      exact hB_anti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
  rw [etaC_of_def, etaC_of_def]; linarith

end EtaFunctions

/-! ### 2. Matrix-Product Tail Helper and Lemma 7 (`C`-Bound) -/

section Lemma7C

/-- Reusable probabilistic matrix-product perturbation bound for `Xhat * Yhat - X * Y` given
individual tail bounds `δX` and `δY`. -/
theorem prob_prod_matrix_sub_le {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {Xhat : Ω → Matrix α β ℝ} {X : Matrix α β ℝ}
    {Yhat : Ω → Matrix β γ ℝ} {Y : Matrix β γ ℝ}
    {δX δY : ℝ → ℝ} {normX_ub : ℝ} (hXub : ‖X‖ ≤ normX_ub) (hX0_imp : normX_ub = 0 → X = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hProbX : ∀ u, 0 < u → u ≤ Real.sqrt (ε / 3) ∨ (Y ≠ 0 ∧ u = ε / (3 * ‖Y‖)) →
      μ.real {ω | u ≤ ‖Xhat ω - X‖} ≤ δX u)
    (hProbY : ∀ u, 0 < u → u ≤ Real.sqrt (ε / 3) ∨ (0 < normX_ub ∧ u = ε / (3 * normX_ub)) →
      μ.real {ω | u ≤ ‖Yhat ω - Y‖} ≤ δY u) :
    μ.real {ω | ε ≤ ‖Xhat ω * Yhat ω - X * Y‖} ≤
      (if Y = 0 then 0 else δX (ε / (3 * ‖Y‖))) +
        (if normX_ub = 0 then 0 else δY (ε / (3 * normX_ub))) +
        δX (Real.sqrt (ε / 3)) + δY (Real.sqrt (ε / 3)) := by
  have hdec (ω : Ω) : Xhat ω * Yhat ω - X * Y =
      (Xhat ω - X) * Y + X * (Yhat ω - Y) + (Xhat ω - X) * (Yhat ω - Y) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hsub3 : {ω | ε ≤ ‖Xhat ω * Yhat ω - X * Y‖} ⊆
      ({ω | ε / 3 ≤ ‖(Xhat ω - X) * Y‖} ∪ {ω | ε / 3 ≤ ‖X * (Yhat ω - Y)‖}) ∪
        {ω | ε / 3 ≤ ‖(Xhat ω - X) * (Yhat ω - Y)‖} := by
    intro ω hω; change ε ≤ _ at hω; rw [hdec ω] at hω
    have htri := (norm_add_le ((Xhat ω - X) * Y + X * (Yhat ω - Y))
        ((Xhat ω - X) * (Yhat ω - Y))).trans
      (add_le_add (norm_add_le ((Xhat ω - X) * Y) (X * (Yhat ω - Y))) le_rfl)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hnot.1.1, hnot.1.2, hnot.2]
  have ht1 : μ.real {ω | ε / 3 ≤ ‖(Xhat ω - X) * Y‖} ≤
      (if Y = 0 then 0 else δX (ε / (3 * ‖Y‖))) := by
    split_ifs with hY0
    · rw [show {ω | ε / 3 ≤ ‖(Xhat ω - X) * Y‖} = ∅ by
        ext ω; simp [hY0, show ¬ (ε / 3 ≤ 0) by linarith], measureReal_empty]
    · have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
      have hsub1 : {ω | ε / 3 ≤ ‖(Xhat ω - X) * Y‖} ⊆ {ω | ε / (3 * ‖Y‖) ≤ ‖Xhat ω - X‖} :=
        fun ω hω ↦ by
          change ε / 3 ≤ _ at hω
          have h1 := hω.trans (l2_opNorm_mul_le _ _)
          change ε / (3 * ‖Y‖) ≤ _; rw [div_le_iff₀ (by positivity : 0 < 3 * ‖Y‖)]; linarith
      exact (measureReal_mono hsub1 (measure_ne_top μ _)).trans
        (hProbX _ (by positivity) (Or.inr ⟨hY0, rfl⟩))
  have ht2 : μ.real {ω | ε / 3 ≤ ‖X * (Yhat ω - Y)‖} ≤
      (if normX_ub = 0 then 0 else δY (ε / (3 * normX_ub))) := by
    split_ifs with h0
    · rw [show {ω | ε / 3 ≤ ‖X * (Yhat ω - Y)‖} = ∅ by
        ext ω; simp [hX0_imp h0, show ¬ (ε / 3 ≤ 0) by linarith], measureReal_empty]
    · have hub_pos : 0 < normX_ub := lt_of_le_of_ne ((norm_nonneg X).trans hXub) (Ne.symm h0)
      have hsub2 : {ω | ε / 3 ≤ ‖X * (Yhat ω - Y)‖} ⊆
          {ω | ε / (3 * normX_ub) ≤ ‖Yhat ω - Y‖} := fun ω hω ↦ by
        change ε / 3 ≤ _ at hω
        have h1 := (hω.trans (l2_opNorm_mul_le _ _)).trans
          (mul_le_mul_of_nonneg_right hXub (norm_nonneg _))
        change ε / (3 * normX_ub) ≤ _
        rw [div_le_iff₀ (by positivity : 0 < 3 * normX_ub)]; linarith
      exact (measureReal_mono hsub2 (measure_ne_top μ _)).trans
        (hProbY _ (by positivity) (Or.inr ⟨hub_pos, rfl⟩))
  have ht3 : μ.real {ω | ε / 3 ≤ ‖(Xhat ω - X) * (Yhat ω - Y)‖} ≤
      δX (Real.sqrt (ε / 3)) + δY (Real.sqrt (ε / 3)) := by
    have hsub_mul : {ω | ε / 3 ≤ ‖(Xhat ω - X) * (Yhat ω - Y)‖} ⊆
        {ω | ε / 3 ≤ ‖Xhat ω - X‖ * ‖Yhat ω - Y‖} := fun _ hω ↦ hω.trans (l2_opNorm_mul_le _ _)
    calc μ.real {ω | ε / 3 ≤ ‖(Xhat ω - X) * (Yhat ω - Y)‖}
        ≤ μ.real {ω | Real.sqrt (ε / 3) ≤ ‖Xhat ω - X‖} +
            μ.real {ω | Real.sqrt (ε / 3) ≤ ‖Yhat ω - Y‖} :=
          (measureReal_mono hsub_mul (measure_ne_top μ _)).trans <|
            measureReal_mul_ge_le_sqrt μ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
              (by positivity)
      _ ≤ δX (Real.sqrt (ε / 3)) + δY (Real.sqrt (ε / 3)) :=
          add_le_add (hProbX _ (by positivity) (Or.inl le_rfl))
            (hProbY _ (by positivity) (Or.inl le_rfl))
  have hunion := (measureReal_mono hsub3 (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

theorem prob_tildeA_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Ahat : Ω → Matrix (Fin n) (Fin n) ℝ} {Bhat : Ω → Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {δ_AB : ℝ → ℝ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε_lt : ε < etaQuadMax A R)
    (hAB : ∀ u, 0 < u → u < R →
      μ.real {ω | u ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB u) :
    μ.real {ω | ε ≤ ‖tildeA (Ahat ω) - tildeA A‖} ≤ etaA_of δ_AB A ε := by
  have hsub : {ω | ε ≤ ‖tildeA (Ahat ω) - tildeA A‖} ⊆
      {ω | Real.sqrt ε / 2 ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ∪
        (if A = 0 then ∅ else
          {ω | ε / (8 * ‖A‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) := by
    intro ω hω; change ε ≤ _ at hω
    set d := ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖
    have hdA : ‖Ahat ω - A‖ ≤ d := l2_opNorm_sub_left_le_fromCols _ A _ B
    have hbd := hω.trans ((l2_opNorm_tildeA_sub_le_two (Ahat ω) A).trans <|
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdA 2)
        (mul_le_mul_of_nonneg_left hdA (by positivity))) zero_le_two)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 : 2 * d ^ 2 < ε / 2 := by
      have hsq := pow_lt_pow_left₀ hnot.1 (norm_nonneg _) two_ne_zero
      rw [div_pow, Real.sq_sqrt hε.le] at hsq; linarith
    have h2 : 4 * ‖A‖ * d < ε / 2 := by
      by_cases hA0 : A = 0
      · rw [hA0, norm_zero, mul_zero, zero_mul]; exact div_pos hε zero_lt_two
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        simp only [hA0, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnot
        calc 4 * ‖A‖ * d < 4 * ‖A‖ * (ε / (8 * ‖A‖)) :=
              mul_lt_mul_of_pos_left hnot.2 (by positivity)
          _ = ε / 2 := by field_simp [hA_pos.ne']; ring
    linarith
  have ht1 : μ.real {ω | Real.sqrt ε / 2 ≤
      ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB (Real.sqrt ε / 2) := by
    have hlt1 : Real.sqrt ε / 2 < R := by
      have hsq : ε < 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hε_lt; split_ifs at hε_lt
        · exact hε_lt
        · exact lt_of_lt_of_le hε_lt (min_le_left _ _)
      have := Real.sqrt_lt_sqrt hε.le hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
      linarith
    exact hAB _ (by positivity) hlt1
  have ht2 : μ.real (if A = 0 then ∅ else
      {ω | ε / (8 * ‖A‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ≤
      (if A = 0 then 0 else δ_AB (ε / (8 * ‖A‖))) := by
    split_ifs with hA0
    · simp
    · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      rw [etaQuadMax_def] at hε_lt; simp only [hA0, ↓reduceIte] at hε_lt
      have hlt2 : ε / (8 * ‖A‖) < R := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)]
      exact hAB _ (by positivity) hlt2
  exact ((measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add ht1 ht2)

theorem prob_tildeB_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Ahat : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bhat : Ω → Matrix (Fin n) (Fin m) ℝ} {δ_AB : ℝ → ℝ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε_lt : ε < etaQuadMax B R)
    (hAB : ∀ u, 0 < u → u < R →
      μ.real {ω | u ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB u) :
    μ.real {ω | ε ≤ ‖tildeB (Bhat ω) - tildeB B‖} ≤ etaB_of δ_AB B ε := by
  have hsub : {ω | ε ≤ ‖tildeB (Bhat ω) - tildeB B‖} ⊆
      {ω | Real.sqrt ε / 2 ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ∪
        (if B = 0 then ∅ else
          {ω | ε / (8 * ‖B‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) := by
    intro ω hω; change ε ≤ _ at hω
    set d := ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖
    have hdB : ‖Bhat ω - B‖ ≤ d := l2_opNorm_sub_right_le_fromCols _ A _ B
    have hbd := hω.trans ((l2_opNorm_tildeB_sub_le_two (Bhat ω) B).trans <|
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdB 2)
        (mul_le_mul_of_nonneg_left hdB (by positivity))) zero_le_two)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 : 2 * d ^ 2 < ε / 2 := by
      have hsq := pow_lt_pow_left₀ hnot.1 (norm_nonneg _) two_ne_zero
      rw [div_pow, Real.sq_sqrt hε.le] at hsq; linarith
    have h2 : 4 * ‖B‖ * d < ε / 2 := by
      by_cases hB0 : B = 0
      · rw [hB0, norm_zero, mul_zero, zero_mul]; exact div_pos hε zero_lt_two
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        simp only [hB0, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnot
        calc 4 * ‖B‖ * d < 4 * ‖B‖ * (ε / (8 * ‖B‖)) :=
              mul_lt_mul_of_pos_left hnot.2 (by positivity)
          _ = ε / 2 := by field_simp [hB_pos.ne']; ring
    linarith
  have ht1 : μ.real {ω | Real.sqrt ε / 2 ≤
      ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB (Real.sqrt ε / 2) := by
    have hlt1 : Real.sqrt ε / 2 < R := by
      have hsq : ε < 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hε_lt; split_ifs at hε_lt
        · exact hε_lt
        · exact lt_of_lt_of_le hε_lt (min_le_left _ _)
      have := Real.sqrt_lt_sqrt hε.le hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
      linarith
    exact hAB _ (by positivity) hlt1
  have ht2 : μ.real (if B = 0 then ∅ else
      {ω | ε / (8 * ‖B‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ≤
      (if B = 0 then 0 else δ_AB (ε / (8 * ‖B‖))) := by
    split_ifs with hB0
    · simp
    · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
      rw [etaQuadMax_def] at hε_lt; simp only [hB0, ↓reduceIte] at hε_lt
      have hlt2 : ε / (8 * ‖B‖) < R := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)]
      exact hAB _ (by positivity) hlt2
  exact ((measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add ht1 ht2)

theorem prob_K_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Ahat : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bhat : Ω → Matrix (Fin n) (Fin m) ℝ} {δ_AB : ℝ → ℝ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε_lt : ε < etaABMax A B R) {M : Ω → ℝ}
    (hM : ∀ ω, M ω ≤ ‖Ahat ω - A‖ * ‖Bhat ω - B‖ + ‖A‖ * ‖Bhat ω - B‖ + ‖B‖ * ‖Ahat ω - A‖)
    (hAB : ∀ u, 0 < u → u < R →
      μ.real {ω | u ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB u) :
    μ.real {ω | ε ≤ M ω} ≤ etaAB_of δ_AB A B ε := by
  set s := Real.sqrt (ε / 3)
  have hsub : {ω | ε ≤ M ω} ⊆
      ({ω | s ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ∪
        {ω | s ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ∪
      ((if B = 0 then ∅ else
          {ω | ε / (3 * ‖B‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ∪
        (if A = 0 then ∅ else
          {ω | ε / (3 * ‖A‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖})) := by
    intro ω hω; change ε ≤ M ω at hω
    set d := ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖
    have hdA : ‖Ahat ω - A‖ ≤ d := l2_opNorm_sub_left_le_fromCols _ A _ B
    have hdB : ‖Bhat ω - B‖ ≤ d := l2_opNorm_sub_right_le_fromCols _ A _ B
    have hbd := hω.trans ((hM ω).trans <|
      add_le_add (add_le_add (mul_le_mul hdA hdB (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hdB (norm_nonneg A)))
        (mul_le_mul_of_nonneg_left hdA (norm_nonneg B)))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 : d ^ 2 < ε / 3 := by
      have hsq := pow_lt_pow_left₀ hnot.1.1 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : ‖B‖ * d < ε / 3 := by
      by_cases hB0 : B = 0
      · rw [hB0, norm_zero, zero_mul]; exact div_pos hε three_pos
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hlt : d < ε / (3 * ‖B‖) := by simpa [hB0] using hnot.2.1
        calc ‖B‖ * d < ‖B‖ * (ε / (3 * ‖B‖)) := mul_lt_mul_of_pos_left hlt hB_pos
          _ = ε / 3 := by field_simp [hB_pos.ne']
    have h3 : ‖A‖ * d < ε / 3 := by
      by_cases hA0 : A = 0
      · rw [hA0, norm_zero, zero_mul]; exact div_pos hε three_pos
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hlt : d < ε / (3 * ‖A‖) := by simpa [hA0] using hnot.2.2
        calc ‖A‖ * d < ‖A‖ * (ε / (3 * ‖A‖)) := mul_lt_mul_of_pos_left hlt hA_pos
          _ = ε / 3 := by field_simp [hA_pos.ne']
    linarith
  have hs_lt : s < R := by
    rw [etaABMax_def] at hε_lt
    have hsq : ε < 3 * R ^ 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have := Real.sqrt_lt_sqrt (by positivity : 0 ≤ ε / 3) (by linarith : ε / 3 < R ^ 2)
    rwa [Real.sqrt_sq hR.le] at this
  have ht1 : μ.real {ω | s ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤
      δ_AB s := hAB s (by positivity) hs_lt
  have htB : μ.real (if B = 0 then ∅ else
      {ω | ε / (3 * ‖B‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ≤
      (if B = 0 then 0 else δ_AB (ε / (3 * ‖B‖))) := by
    split_ifs with hB0
    · simp
    · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
      have hε_B : ε < 3 * ‖B‖ * R := by
        rw [etaABMax_def] at hε_lt
        have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
        simpa [hB0] using h
      have hlt : ε / (3 * ‖B‖) < R := by rw [div_lt_iff₀ (by positivity)]; linarith
      exact hAB _ (by positivity) hlt
  have htA : μ.real (if A = 0 then ∅ else
      {ω | ε / (3 * ‖A‖) ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖}) ≤
      (if A = 0 then 0 else δ_AB (ε / (3 * ‖A‖))) := by
    split_ifs with hA0
    · simp
    · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      have hε_A : ε < 3 * ‖A‖ * R := by
        rw [etaABMax_def] at hε_lt
        have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
        simpa [hA0] using h
      have hlt : ε / (3 * ‖A‖) < R := by rw [div_lt_iff₀ (by positivity)]; linarith
      exact hAB _ (by positivity) hlt
  have hunion := (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))
  rw [etaAB_of_def]; linarith

/-- Parametric `Lemma 7` bound for `empDesignC - nominalDesignC` given any Stage-1 tail bound
`δ_AB` valid up to `deltaABMax Y Z εmax`. -/
theorem lemma7_C_prob_le_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {δ_AB : ℝ → ℝ} {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < etaCMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax)
    (hAB : ∀ v, 0 < v →
      v < deltaABMax (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax →
      μ.real {ω | v ≤ ‖malsEstAB (empDesignY (ℓ := ℓ) (fun k t ↦
          multiRolloutState A B Abar Bbar x₀ u k t ω))
          (empDesignZ (ℓ := ℓ) (fun k t ↦
          multiRolloutState A B Abar Bbar x₀ u k t ω) ν) - Matrix.fromCols A B‖} ≤ δ_AB v) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar - nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤
      etaC_of δ_AB nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ) ε := by
  intro x_emp
  set M1 := nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set L1 := nominalBlockL1 A B μ₀ ν ℓ
  set U := nominalBlockU ν Ubar ℓ
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
  set cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
  set Y := nominalDesignY A B μ₀ ν ℓ
  set Z := nominalDesignZ A B μ₀ ν ℓ
  set R := deltaABMax Y Z εmax
  have hR : 0 < R := deltaABMax_pos (Y := Y) h1.isUnit_ZZT hεmax
  set Ahat := fun ω ↦
    malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν)
  set Bhat := fun ω ↦
    malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν)
  have hAB' : ∀ v, 0 < v → v < R →
      μ.real {ω | v ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤ δ_AB v := by
    intro v hv hv_lt
    dsimp only [Ahat, Bhat]
    simp_rw [fromCols_malsEstA_malsEstB]; exact hAB v hv hv_lt
  let M2hat := fun ω ↦ Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
    empReducedSecondMoment (x_emp ω) (j.rev.1 + 1) p
  let M2 := Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
    nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (j.rev.1 + 1) p
  let M1hat := fun ω ↦ Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
    empReducedSecondMoment (x_emp ω) j.rev.1 p
  let L1hat := fun ω ↦ Matrix.of fun (q : Fin m × Fin n) (j : Fin ℓ) ↦
    empCrossW (x_emp ω) ν j.rev.1 q
  let L2hat := fun ω ↦ Matrix.of fun (q : Fin n × Fin m) (j : Fin ℓ) ↦
    empCrossW' (x_emp ω) ν j.rev.1 q
  let L2 := Matrix.of fun (q : Fin n × Fin m) (j : Fin ℓ) ↦ nominalCrossW' A B μ₀ ν j.rev.1 q
  have hCdec (ω : Ω) :
      empDesignC (ℓ := ℓ) (Ahat ω) (Bhat ω) (x_emp ω) ν Ubar -
        nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      (M2hat ω - M2) - (tildeA (Ahat ω) * M1hat ω - tildeA A * M1) -
        (K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1) -
        (K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2) -
        (tildeB (Bhat ω) - tildeB B) * U := by
    rw [empDesignC_def, nominalDesignC_def, designC_eq_matrix_sub, designC_eq_matrix_sub]
    rw [show (Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
          nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar j.rev.1 p) = M1 from
        (nominalBlockM1_def A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ).symm,
      show (Matrix.of fun (q : Fin m × Fin n) (j : Fin ℓ) ↦
          nominalCrossW A B μ₀ ν j.rev.1 q) = L1 from
        (nominalBlockL1_def A B μ₀ ν ℓ).symm,
      show (Matrix.of fun (q : LowerTriIdx m) (j : Fin ℓ) ↦
          inputReducedSecondMoment ν Ubar j.rev.1 q) = U from
        (nominalBlockU_def ν Ubar ℓ).symm]
    change (M2hat ω - tildeA (Ahat ω) * M1hat ω - K_BA (Ahat ω) (Bhat ω) * L1hat ω -
        K_AB (Ahat ω) (Bhat ω) * L2hat ω - tildeB (Bhat ω) * U) -
      (M2 - tildeA A * M1 - K_BA A B * L1 - K_AB A B * L2 - tildeB B * U) = _
    rw [Matrix.sub_mul]; abel
  have hsub5 : {ω | ε ≤ ‖empDesignC (ℓ := ℓ) (Ahat ω) (Bhat ω) (x_emp ω) ν Ubar -
      nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ⊆
      ({ω | ε / 5 ≤ ‖M2hat ω - M2‖} ∪
        {ω | ε / 5 ≤ ‖tildeA (Ahat ω) * M1hat ω - tildeA A * M1‖}) ∪
      ({ω | ε / 5 ≤ ‖K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1‖} ∪
        ({ω | ε / 5 ≤ ‖K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2‖} ∪
          {ω | ε / 5 ≤ ‖(tildeB (Bhat ω) - tildeB B) * U‖})) := by
    intro ω hω; change ε ≤ _ at hω; rw [hCdec ω] at hω
    have htri : ‖(M2hat ω - M2) - (tildeA (Ahat ω) * M1hat ω - tildeA A * M1) -
        (K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1) -
        (K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2) -
        (tildeB (Bhat ω) - tildeB B) * U‖ ≤
        ‖M2hat ω - M2‖ + ‖tildeA (Ahat ω) * M1hat ω - tildeA A * M1‖ +
          ‖K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1‖ +
          ‖K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2‖ +
          ‖(tildeB (Bhat ω) - tildeB B) * U‖ := by
      have t1 := norm_sub_le ((M2hat ω - M2) - (tildeA (Ahat ω) * M1hat ω - tildeA A * M1) -
        (K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1) -
        (K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2)) ((tildeB (Bhat ω) - tildeB B) * U)
      have t2 := norm_sub_le ((M2hat ω - M2) - (tildeA (Ahat ω) * M1hat ω - tildeA A * M1) -
        (K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1))
        (K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2)
      have t3 := norm_sub_le ((M2hat ω - M2) - (tildeA (Ahat ω) * M1hat ω - tildeA A * M1))
        (K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1)
      have t4 := norm_sub_le (M2hat ω - M2) (tildeA (Ahat ω) * M1hat ω - tildeA A * M1)
      linarith
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
  have hM1_prob : ∀ v > 0, μ.real {ω | v ≤ ‖M1hat ω - M1‖} ≤ etaD n ℓ nr cF v := by
    intro v hv
    have hD := lemma7_bounded_D hnr h1 h2 hdev hv
    have hnorm (ω : Ω) : ‖M1hat ω - M1‖ =
        ‖empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
          nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖ := by
      have hDec : empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
          nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
          Matrix.fromRows (M1hat ω - M1) (0 : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) := by
        ext (p | q) j <;> simp [empDesignD_def, nominalDesignD_def, M1hat, M1, nominalBlockM1_def]
      rw [hDec, l2_opNorm_fromRows_zero]
    simpa only [hnorm] using hD
  have hL1_prob : ∀ v > 0, μ.real {ω | v ≤ ‖L1hat ω - L1‖} ≤ etaL n m ℓ nr cW v :=
    fun v hv ↦ lemma7_bounded_L1 hnr h1 h2 hdev hv
  have hL2_eq_L1 : ‖L2‖ = ‖L1‖ := l2_opNorm_eq_of_swap_prod L1 L2 fun i k j ↦ by
    simp only [L1, L2, Matrix.of_apply, nominalBlockL1_def, nominalCrossW_def, nominalCrossW'_def,
      Matrix.vec, outerMat_apply]; ring
  have hL2_zero_iff : L2 = 0 ↔ L1 = 0 := by
    rw [← norm_eq_zero, ← norm_eq_zero (a := L1), hL2_eq_L1]
  have hL2_sub_eq (ω : Ω) : ‖L2hat ω - L2‖ = ‖L1hat ω - L1‖ :=
    l2_opNorm_eq_of_swap_prod (L1hat ω - L1) (L2hat ω - L2) fun i k j ↦ by
      simp only [L1hat, L2hat, L1, L2, Matrix.sub_apply, Matrix.of_apply, nominalBlockL1_def,
        empCrossW_eq_vect_outerMat, empCrossW'_eq_vect_outerMat, nominalCrossW_def,
        nominalCrossW'_def, Matrix.vec, outerMat_apply]; ring
  have hL2_prob : ∀ v > 0, μ.real {ω | v ≤ ‖L2hat ω - L2‖} ≤ etaL n m ℓ nr cW v := fun v hv ↦ by
    simpa only [hL2_sub_eq] using hL1_prob v hv
  rw [etaCMax_def] at hε_lt; dsimp only at hε_lt
  have hRAM : ε / 5 < min (3 * etaQuadMax A R ^ 2)
      (if M1 = 0 then 3 * etaQuadMax A R ^ 2 else 3 * ‖M1‖ * etaQuadMax A R) := by
    have := lt_of_lt_of_le hε_lt (min_le_left _ _); linarith
  have hRKL : ε / 5 < min (3 * etaABMax A B R ^ 2)
      (if L1 = 0 then 3 * etaABMax A B R ^ 2 else 3 * ‖L1‖ * etaABMax A B R) := by
    have := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have htM2 : μ.real {ω | ε / 5 ≤ ‖M2hat ω - M2‖} ≤ etaD n ℓ nr cF (ε / 5) :=
    lemma7_bounded_M2 hnr h1 h2 hdev (by positivity)
  have htAM : μ.real {ω | ε / 5 ≤ ‖tildeA (Ahat ω) * M1hat ω - tildeA A * M1‖} ≤
      etaAM_of δ_AB nr cF A M1 (ε / 5) := by
    have hA_sq_0 : 2 * ‖A‖ ^ 2 = 0 ↔ A = 0 := by simp [norm_eq_zero]
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ tildeA (Ahat ω)) (X := tildeA A)
      (Yhat := M1hat) (Y := M1) (δX := etaA_of δ_AB A) (δY := etaD n ℓ nr cF)
      (l2_opNorm_tildeA_le_two A)
      (fun h0 ↦ by rw [hA_sq_0.mp h0, tildeA_def]; simp) (ε := ε / 5) (by positivity)
      (fun u hu hcase ↦ by
        refine prob_tildeA_sub_le hR hu ?_ hAB'
        rcases hcase with hle | ⟨hM1_0, rfl⟩
        · have h1 := lt_of_lt_of_le hRAM (min_le_left _ _)
          exact lt_of_le_of_lt hle
            ((Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq
              (Real.sqrt_sq (by rw [etaQuadMax_def]; split_ifs <;> positivity)))
        · have hM1_pos : 0 < ‖M1‖ := norm_pos_iff.mpr hM1_0
          have h2 := lt_of_lt_of_le hRAM (min_le_right _ _)
          simp only [hM1_0, ↓reduceIte] at h2; rw [div_lt_iff₀ (by positivity)]; linarith)
      (fun u hu _ ↦ hM1_prob u hu)
    refine h.trans_eq ?_
    simp only [etaAM_of_def, hA_sq_0, show 3 * (2 * ‖A‖ ^ 2) = 6 * ‖A‖ ^ 2 by ring]
  have hAB_prod_zero : ‖A‖ * ‖B‖ = 0 ↔ A = 0 ∨ B = 0 := by simp [norm_eq_zero]
  have htKL1 : μ.real {ω | ε / 5 ≤ ‖K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1‖} ≤
      etaKL_of δ_AB nr cW A B L1 (ε / 5) := by
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ K_BA (Ahat ω) (Bhat ω))
      (X := K_BA A B) (Yhat := L1hat) (Y := L1) (δX := etaAB_of δ_AB A B) (δY := etaL n m ℓ nr cW)
      (l2_opNorm_K_BA_le A B)
      (fun h0 ↦ by
        rcases hAB_prod_zero.mp h0 with rfl | rfl <;> simp [K_BA_def])
      (ε := ε / 5) (by positivity)
      (fun u hu hcase ↦ by
        refine prob_K_sub_le hR hu ?_ (fun ω ↦ l2_opNorm_K_BA_sub_le (Ahat ω) A (Bhat ω) B) hAB'
        rcases hcase with hle | ⟨hL1_0, rfl⟩
        · have h1 := lt_of_lt_of_le hRKL (min_le_left _ _)
          exact lt_of_le_of_lt hle
            ((Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq
              (Real.sqrt_sq (by rw [etaABMax_def]; split_ifs <;> positivity)))
        · have hL1_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL1_0
          have h2 := lt_of_lt_of_le hRKL (min_le_right _ _)
          simp only [hL1_0, ↓reduceIte] at h2; rw [div_lt_iff₀ (by positivity)]; linarith)
      (fun u hu _ ↦ hL1_prob u hu)
    refine h.trans_eq ?_
    simp only [etaKL_of_def, hAB_prod_zero, mul_assoc]
  have htKL2 : μ.real {ω | ε / 5 ≤ ‖K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2‖} ≤
      etaKL_of δ_AB nr cW A B L1 (ε / 5) := by
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ K_AB (Ahat ω) (Bhat ω))
      (X := K_AB A B) (Yhat := L2hat) (Y := L2) (δX := etaAB_of δ_AB A B) (δY := etaL n m ℓ nr cW)
      (l2_opNorm_K_AB_le A B)
      (fun h0 ↦ by
        rcases hAB_prod_zero.mp h0 with rfl | rfl <;> simp [K_AB_def])
      (ε := ε / 5) (by positivity)
      (fun u hu hcase ↦ by
        refine prob_K_sub_le hR hu ?_ (fun ω ↦ l2_opNorm_K_AB_sub_le (Ahat ω) A (Bhat ω) B) hAB'
        rcases hcase with hle | ⟨hL2_0, rfl⟩
        · have h1 := lt_of_lt_of_le hRKL (min_le_left _ _)
          exact lt_of_le_of_lt hle
            ((Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq
              (Real.sqrt_sq (by rw [etaABMax_def]; split_ifs <;> positivity)))
        · have hL1_0 : L1 ≠ 0 := mt hL2_zero_iff.mpr hL2_0
          have hL1_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL1_0
          have h2 := lt_of_lt_of_le hRKL (min_le_right _ _)
          simp only [hL1_0, ↓reduceIte] at h2
          rw [hL2_eq_L1, div_lt_iff₀ (by positivity)]; linarith)
      (fun u hu _ ↦ hL2_prob u hu)
    refine h.trans_eq ?_
    simp only [etaKL_of_def, hAB_prod_zero, hL2_zero_iff, hL2_eq_L1, mul_assoc]
  have htU : μ.real {ω | ε / 5 ≤ ‖(tildeB (Bhat ω) - tildeB B) * U‖} ≤
      (if U = 0 then 0 else etaB_of δ_AB B (ε / (5 * ‖U‖))) := by
    split_ifs with hU0
    · rw [show {ω | ε / 5 ≤ ‖(tildeB (Bhat ω) - tildeB B) * U‖} = ∅ by
        ext ω; simp [hU0, show ¬ (ε / 5 ≤ 0) by linarith], measureReal_empty]
    · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU0
      have hsubU : {ω | ε / 5 ≤ ‖(tildeB (Bhat ω) - tildeB B) * U‖} ⊆
          {ω | ε / (5 * ‖U‖) ≤ ‖tildeB (Bhat ω) - tildeB B‖} := fun ω hω ↦ by
        change ε / 5 ≤ _ at hω
        have h1 := hω.trans (l2_opNorm_mul_le _ _)
        change ε / (5 * ‖U‖) ≤ _; rw [div_le_iff₀ (by positivity : 0 < 5 * ‖U‖)]; linarith
      have hε_U : ε / (5 * ‖U‖) < etaQuadMax B R := by
        have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
        simp only [hU0, ↓reduceIte] at h
        rw [div_lt_iff₀ (by positivity)]; linarith
      exact (measureReal_mono hsubU (measure_ne_top μ _)).trans
        (prob_tildeB_sub_le hR (by positivity) hε_U hAB')
  have hunion := (measureReal_mono hsub5 (measure_ne_top μ _)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_union_le _ _)
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [etaC_of_def]; linarith

theorem hatAB_prob_le_deltaABCase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < deltaABMax (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    μ.real {ω | ε ≤
        ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
          Matrix.fromCols A B‖} ≤
      deltaABCase nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) Y Z ε εmax := by
  intro x_emp Y Z
  by_cases hZne : Nonempty (Fin n ⊕ Fin m)
  · have : Nonempty (Fin n ⊕ Fin m) := hZne
    have hε_sq : ε < 3 * εmax ^ 2 := by
      refine hε_lt.trans_le ?_; rw [deltaABMax_def]
      split_ifs with hY
      · exact le_of_eq (by ring)
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by ring)
    have hε_L : Y ≠ 0 → ε < 3 * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) :=
      fun hY0 ↦ hε_lt.trans_le <| by
        rw [deltaABMax_def]
        simp only [show ¬ (nominalDesignY A B μ₀ ν ℓ = 0) from hY0, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    simp_rw [malsEstAB_def]
    exact leastSquares_est_sub_prob_le_of_cases
      (nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ) h1.isUnit_ZZT
      hεmax hε hε_sq hε_L (fun _ hu _ ↦ lemma5_deltaYZ hnr h1 h2 hdev hu)
      (fun _ hu hu_lt ↦ lemma6_deltaZZ hnr h1 h2 hdev hu hu_lt)
  · have hEmpty : IsEmpty (Fin n ⊕ Fin m) := not_nonempty_iff.mp hZne
    have hnull : {ω | ε ≤ ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω))
        (empDesignZ (ℓ := ℓ) (x_emp ω) ν) - Matrix.fromCols A B‖} = ∅ := by
      ext ω; simp [Subsingleton.elim (malsEstAB _ _ - Matrix.fromCols A B) 0, not_le.mpr hε]
    rw [hnull, measureReal_empty]
    exact deltaABCase_nonneg _ _ Y Z ε εmax

/-- **Lemma 7 (`\label{lem:bounded_C_and_D}`, `deltaABCase` form)**: valid uniformly including the
degenerate `Y = 0` (`A = 0, B = 0`) case. -/
theorem lemma7_C_prob_le_deltaABCase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < etaCMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar - nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤
      etaC_of (fun v ↦ deltaABCase nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
          (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) v εmax) nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ) ε :=
  lemma7_C_prob_le_of hnr h1 h2 hdev hεmax hε hε_lt
    (fun _ hv hv_lt ↦ hatAB_prob_le_deltaABCase hnr h1 h2 hdev hεmax hv hv_lt)

/-- **Lemma 7 (`\label{lem:bounded_C_and_D}`, `C`-bound)**: finite-sample tail probability bound
`etaC` for `empDesignC - nominalDesignC` on `(0, etaCMax)`. -/
theorem lemma7_bounded_C {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < etaCMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let M1 := nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let L1 := nominalBlockL1 A B μ₀ ν ℓ
    let U := nominalBlockU ν Ubar ℓ
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    let cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    let cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar - nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤
      etaC nr cN cF cW A B M1 L1 U Y Z ε εmax :=
  (lemma7_C_prob_le_deltaABCase hnr h1 h2 hdev hεmax hε hε_lt).trans <|
    etaC_of_monotone nr _ _ A B _ _ _ (fun v _ ↦ deltaABCase_le_deltaAB nr _ _ _ v εmax) hε

end Lemma7C

end Papers.arxiv_2106_16078

end

end
