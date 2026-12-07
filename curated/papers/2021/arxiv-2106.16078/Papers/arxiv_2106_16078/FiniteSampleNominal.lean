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

public import Papers.arxiv_2106_16078.Stage1TailBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Sample Concentration of Nominal System Estimates (`thm:hatAB_bounded`)

This module formalizes the Stage-1 nominal least-squares concentration theorem
(`thm:hatAB_bounded_restate`) and explicit non-asymptotic $O(\sqrt{\ell \log(\ell/\delta)/n_r})$
error rate (`thm:hatAB_bounded`)
in Section 3.3 and Appendix F of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and
Tyler Summers, *Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory
Data* (`arXiv:2106.16078v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16078.deltaAB`, `Papers.arxiv_2106_16078.deltaAB_def`,
  `Papers.arxiv_2106_16078.thm2_hatAB_bounded_restate`.
* `Papers.arxiv_2106_16078.epsY`, `Papers.arxiv_2106_16078.epsYZ`,
  `Papers.arxiv_2106_16078.eps0`, `Papers.arxiv_2106_16078.epsM`,
  `Papers.arxiv_2106_16078.epsZ1`, `Papers.arxiv_2106_16078.epsZ2`,
  `Papers.arxiv_2106_16078.epsZZ`, `Papers.arxiv_2106_16078.epsAB`,
  `Papers.arxiv_2106_16078.thm2_hatAB_bounded_explicit`,
  `Papers.arxiv_2106_16078.thm2_hatAB_bounded`.

## Source correspondence

* Section 3.3 (`arxiv.tex`, lines 826–835): Theorem 2.
* Appendix F (`arxiv.tex`, lines 2555–2793): Theorem 2 restated
  (`\label{thm:hatAB_bounded_restate}`, lines 2555–2643) and proof of Theorem 2 (lines 2645–2793).

## Formalization Notes

* The factor of $2$ repaired in `lemma4_bounded_Y_union_Z` and `deltaYZ` (`Stage1TailBounds.lean`)
  propagates into `deltaAB` (`thm2_hatAB_bounded_restate`). See `Papers/arxiv_2106_16078/README.md`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_16078

/-! ### 1. Stage-1 Tail Function `deltaAB` and Theorem 2 Restated -/

/-- Stage-1 nominal least-squares concentration bound `δ_{AB}(ε, ε_max)`. -/
def deltaAB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) +
    deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (ε / 3)) +
    deltaZZ nr cN Z (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax +
    deltaZZ nr cN Z (Real.sqrt (ε / 3)) εmax

/-- Definitional unfolding of `deltaAB`. -/
theorem deltaAB_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    deltaAB nr cN Y Z ε εmax =
      deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * ε) +
        deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (ε / 3)) +
        deltaZZ nr cN Z (ε / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax +
        deltaZZ nr cN Z (Real.sqrt (ε / 3)) εmax := by rfl

/-- **Theorem 2 restated**: finite-sample tail probability
bound for the Stage-1 MALS nominal system estimator `malsEstAB`. -/
theorem thm2_hatAB_bounded_restate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (hε_lt : ε < 3 * εmax * min
      (Real.sqrt (((nominalDesignY A B μ₀ ν ℓ) * (nominalDesignY A B μ₀ ν ℓ)ᵀ).lambdaMax *
        ((nominalDesignZ A B μ₀ ν ℓ) * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).lambdaMax)) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    μ.real {ω | ε ≤
        ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
          Matrix.fromCols A B‖} ≤
      deltaAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) Y Z ε εmax := by
  intro x_emp Y Z; simp_rw [malsEstAB_def]
  exact leastSquares_est_sub_prob_le
    (nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ) h1.isUnit_ZZT
    (fun _ hu ↦ lemma5_deltaYZ hnr h1 h2 hdev hu)
    (fun _ _ _ hu hu_lt ↦ lemma6_deltaZZ hnr h1 h2 hdev hu hu_lt) hεmax hε hε_lt

/-! ### 2. Explicit Error Radii and Theorem 2 (`thm:hatAB_bounded`) -/

/-- Inverted Matrix Bernstein error radius `ε_Y(δ)` satisfying `δ_Y(ε_Y(δ)) = δ`. -/
def epsY (n ℓ nr : ℕ) (cN δ : ℝ) : ℝ := epsBernstein n ℓ nr cN δ

/-- Definitional unfolding of `epsY`. -/
theorem epsY_def (n ℓ nr : ℕ) (cN δ : ℝ) :
    epsY n ℓ nr cN δ =
      Real.sqrt ((ℓ : ℝ) * cN ^ 2) * Real.log ((n + ℓ : ℝ) / δ) / (3 * (nr : ℝ)) +
        Real.sqrt ((ℓ : ℝ) * cN ^ 2 * Real.log ((n + ℓ : ℝ) / δ) ^ 2 / (9 * (nr : ℝ) ^ 2) +
          2 * (ℓ : ℝ) * cN ^ 2 * Real.log ((n + ℓ : ℝ) / δ) / (nr : ℝ)) := by
  rw [epsY, epsBernstein_def]

/-- Inverted cross-Gram error radius `ε_{YZ}(δ)` satisfying `δ_{YZ}(ε_{YZ}(δ)) = δ`. -/
def epsYZ (n ℓ nr : ℕ) (cN normY normZ δ : ℝ) : ℝ :=
  epsY n ℓ nr cN (δ / 2) ^ 2 + (normY + normZ) * epsY n ℓ nr cN (δ / 2)

/-- Definitional unfolding of `epsYZ`. -/
theorem epsYZ_def (n ℓ nr : ℕ) (cN normY normZ δ : ℝ) :
    epsYZ n ℓ nr cN normY normZ δ =
      epsY n ℓ nr cN (δ / 2) ^ 2 + (normY + normZ) * epsY n ℓ nr cN (δ / 2) := by rfl

/-- Inverted auto-Gram error radius `ε_0(δ)` satisfying `δ_0(ε_0(δ)) = δ`. -/
def eps0 {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) : ℝ :=
  gramEps0 Z (epsY n ℓ nr cN δ)

/-- Definitional unfolding of `eps0`. -/
theorem eps0_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) :
    eps0 nr cN Z δ =
      epsY n ℓ nr cN δ ^ 2 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax * epsY n ℓ nr cN δ := by
  rw [eps0, gramEps0_def]

/-- Inverted covering-tail error radius `ε_m(δ)` satisfying `δ_m(ε_m(δ)) = δ`. -/
def epsM {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) : ℝ :=
  eps0 nr cN Z
    (δ / (9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m)))

/-- Definitional unfolding of `epsM`. -/
theorem epsM_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (δ : ℝ) :
    epsM nr cN Z δ = eps0 nr cN Z
      (δ / (9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))) := by
  rfl

/-- First Gram-pseudoinverse error radius component `ε_{Z1}(δ)`. -/
def epsZ1 {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : ℝ :=
  gramEps1 Z εmax (eps0 nr cN Z δ)

/-- Definitional unfolding of `epsZ1`. -/
theorem epsZ1_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) :
    epsZ1 nr cN Z εmax δ = (1 / 2 : ℝ) * εmax *
      (1 - Real.sqrt (1 - 8 * eps0 nr cN Z δ / (εmax * (Z * Zᵀ).lambdaMin ^ 2))) := by
  rw [epsZ1, gramEps1_def]

/-- Second Gram-pseudoinverse error radius component `ε_{Z2}(δ)`. -/
def epsZ2 {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : ℝ :=
  gramEps2 Z εmax (epsM nr cN Z δ)

/-- Definitional unfolding of `epsZ2`. -/
theorem epsZ2_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) :
    epsZ2 nr cN Z εmax δ =
      εmax * (2 + (Z * Zᵀ).lambdaMin / (Z * Zᵀ).lambdaMax) / (Z * Zᵀ).lambdaMin *
        epsM nr cN Z δ := by
  rw [epsZ2, gramEps2_def]

/-- Combined Gram-pseudoinverse error radius `ε_{ZZ}(δ) = max(ε_{Z1}(δ/2), ε_{Z2}(δ/2))`. -/
def epsZZ {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : ℝ :=
  max (epsZ1 nr cN Z εmax (δ / 2)) (epsZ2 nr cN Z εmax (δ / 2))

/-- Definitional unfolding of `epsZZ`. -/
theorem epsZZ_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) :
    epsZZ nr cN Z εmax δ = max (epsZ1 nr cN Z εmax (δ / 2)) (epsZ2 nr cN Z εmax (δ / 2)) := by rfl

/-- Combined Stage-1 nominal estimation error radius `ε_{AB}(δ)` (`eq_append_AB_epsAB`). -/
def epsAB {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (εmax δ : ℝ) : ℝ :=
  max
    (max (3 * epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) / (Z * Zᵀ).lambdaMin)
      (3 * epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) ^ 2))
    (max (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) *
        epsZZ nr cN Z εmax (δ / 4))
      (3 * epsZZ nr cN Z εmax (δ / 4) ^ 2))

/-- Definitional unfolding of `epsAB`. -/
theorem epsAB_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (εmax δ : ℝ) :
    epsAB nr cN Y Z εmax δ = max
      (max (3 * epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) / (Z * Zᵀ).lambdaMin)
        (3 * epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) ^ 2))
      (max (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) *
          epsZZ nr cN Z εmax (δ / 4))
        (3 * epsZZ nr cN Z εmax (δ / 4) ^ 2)) := by rfl

private lemma deltaY_epsY_eq {n ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {cN δ : ℝ} (hcN : 0 < cN) (hδ0 : 0 < δ) (hδ1 : δ < n + ℓ) :
    deltaY n ℓ nr cN (epsY n ℓ nr cN δ) = δ ∧ 0 < epsY n ℓ nr cN δ := by
  rw [deltaY_def]; exact bernsteinTail_epsBernstein_eq hnr hℓ hcN hδ0 hδ1

private lemma deltaYZ_epsYZ_eq {n ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cN normY normZ δ : ℝ}
    (hcN : 0 < cN) (hY : 0 ≤ normY) (hZ : 0 ≤ normZ) (hδ0 : 0 < δ) (hδ1 : δ / 2 < n + ℓ) :
    deltaYZ n ℓ nr cN normY normZ (epsYZ n ℓ nr cN normY normZ δ) = δ ∧
      0 < epsYZ n ℓ nr cN normY normZ δ := by
  obtain ⟨hY_eq, heY_pos⟩ := deltaY_epsY_eq hnr hℓ hcN (half_pos hδ0) hδ1
  set s : ℝ := (normY + normZ) / 2
  have hs : 0 ≤ s := by positivity
  generalize heY : epsY n ℓ nr cN (δ / 2) = eY at hY_eq heY_pos
  have heYZ_pos : 0 < epsYZ n ℓ nr cN normY normZ δ := by rw [epsYZ_def, heY]; positivity
  have harg : Real.sqrt (epsYZ n ℓ nr cN normY normZ δ + s ^ 2) - s = eY := by
    rw [show epsYZ n ℓ nr cN normY normZ δ + s ^ 2 = (eY + s) ^ 2 by
      rw [epsYZ_def, heY]; simp only [s]; ring, Real.sqrt_sq (by positivity)]; ring
  exact ⟨by rw [deltaYZ_def, harg, hY_eq]; ring, heYZ_pos⟩

private lemma delta0_eps0_eq {n m ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {cN δ : ℝ} (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hcN : 0 < cN) (hδ0 : 0 < δ) (hδ1 : δ < n + ℓ) :
    delta0 nr cN Z (eps0 nr cN Z δ) = δ ∧ 0 < eps0 nr cN Z δ := by
  obtain ⟨hY_eq, heY_pos⟩ := deltaY_epsY_eq hnr hℓ hcN hδ0 hδ1
  obtain ⟨hG_eq, he0_pos⟩ := gramDelta0_gramEps0_eq Z (δG := deltaY n ℓ nr cN) heY_pos
  exact ⟨by rw [delta0_def]; exact hG_eq.trans hY_eq, he0_pos⟩

private lemma deltaM_epsM_eq {n m ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ)
    {cN δ : ℝ} (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hcN : 0 < cN) (hδ0 : 0 < δ) (hδ1 : δ < n + ℓ) :
    deltaM nr cN Z (epsM nr cN Z δ) = δ ∧ 0 < epsM nr cN Z δ := by
  set K : ℝ := 9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m)
  have hmax := (posSemidef_mul_transpose_self Z).lambdaMax_nonneg
  have hmin := (posSemidef_mul_transpose_self Z).lambdaMin_nonneg
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 9 ^ (n + m) := one_le_pow₀ (by norm_num)
    have : 0 ≤ (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m) := by positivity
    linarith
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨h0, he_pos⟩ := delta0_eps0_eq hnr hℓ Z hcN (div_pos hδ0 hK_pos)
    ((div_le_self hδ0.le hK1).trans_lt hδ1)
  exact ⟨by rw [deltaM_eq, epsM_def, h0, mul_div_cancel₀ δ hK_pos.ne'], he_pos⟩

private lemma deltaZZ_epsZZ_le {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)] (hnr : 1 ≤ nr)
    (hℓ : 1 ≤ ℓ) {cN εmax δ : ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hcN : 0 < cN) (hεmax : 0 < εmax)
    (hδ0 : 0 < δ) (hδ1 : δ / 2 < n + ℓ)
    (he0 : 8 * eps0 nr cN Z (δ / 2) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heZZ : epsZZ nr cN Z εmax δ ≤ εmax / 2) :
    deltaZZ nr cN Z (epsZZ nr cN Z εmax δ) εmax ≤ δ ∧ 0 < epsZZ nr cN Z εmax δ := by
  obtain ⟨hd0_eq, he0_pos⟩ := delta0_eps0_eq hnr hℓ Z hcN (half_pos hδ0) hδ1
  obtain ⟨hdM_eq, heM_pos⟩ := deltaM_epsM_eq hnr hℓ Z hcN (half_pos hδ0) hδ1
  rw [delta0_def] at hd0_eq; rw [deltaM_def] at hdM_eq
  have hInv : epsZZ nr cN Z εmax δ =
      gramEpsInv Z εmax (eps0 nr cN Z (δ / 2)) (epsM nr cN Z (δ / 2)) := by
    simp only [epsZZ_def, epsZ1, epsZ2, gramEpsInv_def]
  rw [deltaZZ_def, hInv]
  exact gramDeltaInv_gramEpsInv_le hUnit (antitoneOn_deltaY n ℓ nr cN) hεmax he0_pos heM_pos
    hd0_eq.le hdM_eq.le he0 (hInv ▸ heZZ)

/-- Explicit tail-sum upper bound for `deltaABCase` at the inverted radius `epsAB`. -/
theorem deltaAB_epsAB_bounds {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cN εmax δ : ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hcN : 0 < cN) (hεmax : 0 < εmax)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hnl : (1 : ℝ) ≤ n + ℓ)
    (he0 : 8 * eps0 nr cN Z (δ / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq : epsAB nr cN Y Z εmax δ ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin : Y ≠ 0 → epsAB nr cN Y Z εmax δ ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) :
    let eAB := epsAB nr cN Y Z εmax δ
    0 < eAB ∧
      deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * (Z * Zᵀ).lambdaMin * eAB) +
        deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (eAB / 3)) +
        (if Y = 0 then 0
          else deltaZZ nr cN Z (eAB / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)))
            εmax) +
        deltaZZ nr cN Z (Real.sqrt (eAB / 3)) εmax ≤ δ := by
  have hPD : (Z * Zᵀ).PosDef := posDef_mul_transpose_self_of_isUnit hUnit
  set lamMin := (Z * Zᵀ).lambdaMin
  have hlamMin_pos : 0 < lamMin := posDef_lambdaMin_pos hPD
  obtain ⟨hdYZ_eq, heYZ_pos⟩ := deltaYZ_epsYZ_eq (n := n) (δ := δ / 4) hnr hℓ hcN
    (norm_nonneg Y) (norm_nonneg Z) (by positivity) (by linarith)
  obtain ⟨_, heM_pos⟩ := deltaM_epsM_eq hnr hℓ Z hcN (by positivity : 0 < δ / 8) (by linarith)
  generalize heYZ_val : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) = eYZ at hdYZ_eq heYZ_pos
  generalize heZZ_val : epsZZ nr cN Z εmax (δ / 4) = eZZ
  generalize heAB_val : epsAB nr cN Y Z εmax δ = eAB at heAB_sq heAB_lin
  have heAB_eq : eAB = max (max (3 * eYZ / lamMin) (3 * eYZ ^ 2))
      (max (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) * eZZ) (3 * eZZ ^ 2)) := by
    rw [← heAB_val, epsAB_def, heYZ_val, heZZ_val]
  have hb1 : 3 * eYZ / lamMin ≤ eAB := by
    rw [heAB_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : 3 * eYZ ^ 2 ≤ eAB := by
    rw [heAB_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : 3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) * eZZ ≤ eAB := by
    rw [heAB_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hb4 : 3 * eZZ ^ 2 ≤ eAB := by
    rw [heAB_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have heZZ_nn : 0 ≤ eZZ := by
    have hZ2_pos : 0 < epsZ2 nr cN Z εmax (δ / 8) := by
      rw [epsZ2_def]
      have := (posSemidef_mul_transpose_self Z).lambdaMax_nonneg
      positivity
    rw [← heZZ_val, epsZZ_def, show (δ / 4) / 2 = δ / 8 by ring]
    exact hZ2_pos.le.trans (le_max_right _ _)
  have heZZ_le_half : eZZ ≤ εmax / 2 := by
    have hsq' : eZZ ^ 2 ≤ (εmax / 2) ^ 2 := by linarith
    nlinarith
  obtain ⟨hdZZ_le, heZZ_pos⟩ := deltaZZ_epsZZ_le (δ := δ / 4) hnr hℓ hUnit hcN hεmax
    (by positivity) (by linarith)
    (by simpa only [show (δ / 4) / 2 = δ / 8 by ring] using he0)
    (by rwa [heZZ_val])
  rw [heZZ_val] at hdZZ_le heZZ_pos
  have heAB_pos : 0 < eAB := (by positivity : 0 < 3 * eZZ ^ 2).trans_le hb4
  have ht1 : deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((1 / 3 : ℝ) * lamMin * eAB) ≤ δ / 4 := by
    have hge : eYZ ≤ (1 / 3 : ℝ) * lamMin * eAB := by
      have := hb1; rw [div_le_iff₀ hlamMin_pos] at this; linarith
    exact (antitoneOn_deltaYZ n ℓ nr cN (by positivity) heYZ_pos.le
      (heYZ_pos.le.trans hge) hge).trans_eq hdYZ_eq
  have ht2 : deltaYZ n ℓ nr cN ‖Y‖ ‖Z‖ (Real.sqrt (eAB / 3)) ≤ δ / 4 := by
    have hge : eYZ ≤ Real.sqrt (eAB / 3) := by
      simpa only [Real.sqrt_sq heYZ_pos.le] using
        Real.sqrt_le_sqrt (by linarith : eYZ ^ 2 ≤ eAB / 3)
    exact (antitoneOn_deltaYZ n ℓ nr cN (by positivity) heYZ_pos.le
      (heYZ_pos.le.trans hge) hge).trans_eq hdYZ_eq
  have ht3 : (if Y = 0 then 0 else
      deltaZZ nr cN Z (eAB / (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))) εmax) ≤
      δ / 4 := by
    split_ifs with hY0
    · linarith
    · set L := Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)
      have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
        (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
      have hZ_max : (Z * Zᵀ).lambdaMax = ‖Z‖ ^ 2 :=
        (posSemidef_mul_transpose_self Z).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Z)
      have hZ_pos : 0 < ‖Z‖ := by
        have := hlamMin_pos.trans_le (isSymm_mul_transpose_self Z).lambdaMin_le_lambdaMax
        nlinarith [norm_nonneg Z]
      have hL_pos : 0 < L := by
        rw [show L = ‖Y‖ * ‖Z‖ by
          simp only [L, hY_max, hZ_max, ← mul_pow]; exact Real.sqrt_sq (by positivity)]
        exact mul_pos (norm_pos_iff.mpr hY0) hZ_pos
      have hge : eZZ ≤ eAB / (3 * L) := by rw [le_div_iff₀ (by positivity)]; linarith [hb3]
      have hle_half : eAB / (3 * L) ≤ εmax / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith [heAB_lin hY0]
      exact (antitoneOn_deltaZZ nr cN Z hεmax ⟨heZZ_pos.le, heZZ_le_half⟩
        ⟨heZZ_pos.le.trans hge, hle_half⟩ hge).trans hdZZ_le
  have ht4 : deltaZZ nr cN Z (Real.sqrt (eAB / 3)) εmax ≤ δ / 4 := by
    have hge : eZZ ≤ Real.sqrt (eAB / 3) := by
      simpa only [Real.sqrt_sq heZZ_pos.le] using
        Real.sqrt_le_sqrt (by linarith : eZZ ^ 2 ≤ eAB / 3)
    have hle_half : Real.sqrt (eAB / 3) ≤ εmax / 2 := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ εmax / 2)] using
        Real.sqrt_le_sqrt (by linarith : eAB / 3 ≤ (εmax / 2) ^ 2)
    exact (antitoneOn_deltaZZ nr cN Z hεmax ⟨heZZ_pos.le, heZZ_le_half⟩
      ⟨heZZ_pos.le.trans hge, hle_half⟩ hge).trans hdZZ_le
  exact ⟨heAB_pos, by linarith⟩

/-- **Theorem 2 (`\label{thm:hatAB_bounded}`, explicit non-asymptotic form)**: when `nr ≥ 1` is
large enough that `eps0` and `epsAB` lie in the quadratic-inversion validity region for `εmax > 0`,
the Stage-1 MALS error `‖malsEstAB - [A B]‖` is at most `epsAB nr cN Y Z εmax δ` with probability
at least `1 - δ`. -/
theorem thm2_hatAB_bounded_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} [NeZero n] [NeZero m] (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' εmax δ : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    (hεmax : 0 < εmax) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (he0 : 8 * eps0 nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) (nominalDesignZ A B μ₀ ν ℓ)
        (δ / 8) ≤ εmax * ((nominalDesignZ A B μ₀ ν ℓ) * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).lambdaMin ^ 2)
    (heAB_sq : epsAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax δ ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin : nominalDesignY A B μ₀ ν ℓ ≠ 0 →
        epsAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
          (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax δ ≤
        (3 / 2 : ℝ) * εmax * Real.sqrt
          (((nominalDesignY A B μ₀ ν ℓ) * (nominalDesignY A B μ₀ ν ℓ)ᵀ).lambdaMax *
            ((nominalDesignZ A B μ₀ ν ℓ) * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).lambdaMax)) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    1 - δ ≤ μ.real {ω |
      ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
        Matrix.fromCols A B‖ ≤
      epsAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) Y Z εmax δ} := by
  intro x_emp Y Z
  have h2ℓ : 2 ≤ ℓ := horizon_two_le h1.horizon_le
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  set cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
  have hcN_nn : 0 ≤ cN := by
    by_contra hlt
    have hae : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hdev.lemma1_ae h1 h2 ⟨0, by omega⟩] with ω hω
      linarith [(hω.1 0 (Nat.zero_le ℓ)).2.1,
        eucNorm_nonneg (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω -
          nominalMeanTraj A B μ₀ ν 0)]
    have h0 : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  rcases hcN_nn.eq_or_lt with hcN0 | hcN_pos
  · have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ∀ t ≤ ℓ, x_emp ω k t = nominalMeanTraj A B μ₀ ν t := by
      rw [ae_all_iff]; intro k
      filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω t ht
      have hle0 : eucNorm (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) ≤ 0 := by
        simpa only [← hcN0, cN] using (hω.1 t ht).2.1
      have h0_norm : eucNorm (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) = 0 :=
        le_antisymm hle0 (eucNorm_nonneg _)
      have hsq0 : ∑ i : Fin n, (x_emp ω k t i - nominalMeanTraj A B μ₀ ν t i) ^ 2 = 0 := by
        change ∑ i : Fin n, ((x_emp ω k t - nominalMeanTraj A B μ₀ ν t) i) ^ 2 = 0
        rw [← eucNorm_sq, h0_norm, zero_pow two_ne_zero]
      ext i
      linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsq0 i (Finset.mem_univ i))]
    have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgood_ae : ∀ᵐ ω ∂μ,
        ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
          Matrix.fromCols A B‖ ≤ epsAB nr cN Y Z εmax δ := by
      filter_upwards [hall] with ω hω
      have hY_eq : empDesignY (ℓ := ℓ) (x_emp ω) = Y := by
        ext i j; simp only [empDesignY_def, Y, nominalDesignY_def, designY_apply, empMean_apply]
        simp_rw [hω _ _ (Nat.succ_le_of_lt j.rev.isLt)]; simp [hnr_ne]
      have hZ_eq : empDesignZ (ℓ := ℓ) (x_emp ω) ν = Z := by
        ext (i | i) j
        · simp only [empDesignZ_def, Z, nominalDesignZ_def, designZ_inl_apply, empMean_apply]
          simp_rw [hω _ _ j.rev.isLt.le]; simp [hnr_ne]
        · simp [empDesignZ_def, Z, nominalDesignZ_def]
      have hdet : IsUnit (Z * Zᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit_ZZT
      have hAB : malsEstAB Y Z = Matrix.fromCols A B := by
        dsimp only [Y, Z]
        rw [malsEstAB_def, h1.isUnit_ZZT.pinv_eq_inv,
          nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ,
          Matrix.mul_assoc (Matrix.fromCols A B), Matrix.mul_assoc (Matrix.fromCols A B),
          (nominalDesignZ A B μ₀ ν ℓ * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).mul_nonsing_inv hdet,
          Matrix.mul_one]
      rw [hY_eq, hZ_eq, hAB, sub_self, norm_zero, ← hcN0]
      simp [epsAB_def, epsZZ_def, epsZ1_def, epsZ2_def, epsM_def, eps0_def, epsYZ_def, epsY_def]
    set G := {ω | ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
        Matrix.fromCols A B‖ ≤ epsAB nr cN Y Z εmax δ}
    have hGc0 : μ Gᶜ = 0 := ae_iff.mp hgood_ae
    exact one_sub_le_measureReal_of_bad (B := Gᶜ) (by simp)
      (by rw [Measure.real, hGc0, ENNReal.toReal_zero]; exact hδ.1.le)
  · obtain ⟨heAB_pos, hsum_le⟩ := deltaAB_epsAB_bounds hnr (by omega) h1.isUnit_ZZT hcN_pos
      hεmax hδ.1 hδ.2 (by exact_mod_cast (by omega : 1 ≤ n + ℓ)) he0 heAB_sq heAB_lin
    generalize heAB_val : epsAB nr cN Y Z εmax δ = eAB at heAB_pos hsum_le heAB_sq heAB_lin ⊢
    have hprob := leastSquares_est_sub_prob_le_of_cases (μ := μ)
      (Yhat := fun ω ↦ empDesignY (ℓ := ℓ) (x_emp ω))
      (Zhat := fun ω ↦ empDesignZ (ℓ := ℓ) (x_emp ω) ν)
      (nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ) h1.isUnit_ZZT
      hεmax heAB_pos (by linarith) (fun hY0 ↦ by linarith [heAB_lin hY0])
      (fun u hu _ ↦ lemma5_deltaYZ hnr h1 h2 hdev hu)
      (fun u hu hu_lt ↦ lemma6_deltaZZ hnr h1 h2 hdev hu hu_lt)
    simp_rw [← malsEstAB_def] at hprob
    exact one_sub_le_measureReal_of_bad
      (B := {ω | eAB ≤ ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω))
        (empDesignZ (ℓ := ℓ) (x_emp ω) ν) - Matrix.fromCols A B‖})
      (fun _ _ ↦ le_total _ eAB) (hprob.trans hsum_le)

/-- Linear upper bound on `epsAB nr cN Y Z 1 δ` when `epsY` scales with `u`. -/
theorem epsAB_le_of_upper {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    {cN δ u : ℝ} {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (he1_nn : 0 ≤ epsY n ℓ nr cN (δ / 8)) (he1_le : epsY n ℓ nr cN (δ / 8) ≤ u)
    (he2_nn : 0 ≤ epsY n ℓ nr cN
      ((δ / 8) / (9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))))
    (he2_le : epsY n ℓ nr cN
      ((δ / 8) / (9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))) ≤ u)
    (hu_e0 : 8 * (1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax) * u ≤ (Z * Zᵀ).lambdaMin ^ 2)
    (hu_YZ : (1 + ‖Y‖ + ‖Z‖) * u ≤ 1)
    (hu_ZZ : max (4 * (1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax) / (Z * Zᵀ).lambdaMin ^ 2)
      ((2 + (Z * Zᵀ).lambdaMin / (Z * Zᵀ).lambdaMax) / (Z * Zᵀ).lambdaMin *
        (1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax)) * u ≤ 1) :
    let lamMin := (Z * Zᵀ).lambdaMin
    let lamMax := (Z * Zᵀ).lambdaMax
    let kYZ := 1 + ‖Y‖ + ‖Z‖
    let k0 := 1 + 2 * Real.sqrt lamMax
    let kZZ := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
    let Lprod := Real.sqrt ((Y * Yᵀ).lambdaMax * lamMax)
    8 * eps0 nr cN Z (δ / 8) ≤ 1 * lamMin ^ 2 ∧
      epsAB nr cN Y Z 1 δ ≤
        max (max (3 * kYZ / lamMin) (3 * kYZ)) (max (3 * Lprod * kZZ) (3 * kZZ)) * u := by
  obtain ⟨_, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnit
  set lamMin := (Z * Zᵀ).lambdaMin
  set lamMax := (Z * Zᵀ).lambdaMax
  set kYZ : ℝ := 1 + ‖Y‖ + ‖Z‖
  set k0 : ℝ := 1 + 2 * Real.sqrt lamMax
  set kZZ : ℝ := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
  set Lprod : ℝ := Real.sqrt ((Y * Yᵀ).lambdaMax * lamMax)
  generalize he1_v : epsY n ℓ nr cN (δ / 8) = e1 at he1_nn he1_le
  generalize he2_v : epsY n ℓ nr cN
    ((δ / 8) / (9 ^ (n + m) + (16 * lamMax / lamMin + 1) ^ (n + m))) = e2 at he2_nn he2_le
  have he1_le1 : e1 ≤ 1 := he1_le.trans hu1
  have he2_le1 : e2 ≤ 1 := he2_le.trans hu1
  have heYZ_nn : 0 ≤ epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) := by
    rw [epsYZ_def, show (δ / 4) / 2 = δ / 8 by ring, he1_v]; positivity
  have heYZ_le : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) ≤ kYZ * u := by
    rw [epsYZ_def, show (δ / 4) / 2 = δ / 8 by ring, he1_v]
    have : e1 ^ 2 ≤ e1 := by nlinarith
    calc e1 ^ 2 + (‖Y‖ + ‖Z‖) * e1 ≤ kYZ * e1 := by simp only [kYZ]; linarith
      _ ≤ kYZ * u := mul_le_mul_of_nonneg_left he1_le (by positivity)
  have he0_nn : 0 ≤ eps0 nr cN Z (δ / 8) := by rw [eps0_def, he1_v]; positivity
  have he0_le : eps0 nr cN Z (δ / 8) ≤ k0 * u := by
    rw [eps0_def, he1_v]
    have : e1 ^ 2 ≤ e1 := by nlinarith
    calc e1 ^ 2 + 2 * Real.sqrt lamMax * e1 ≤ k0 * e1 := by simp only [k0]; linarith
      _ ≤ k0 * u := mul_le_mul_of_nonneg_left he1_le (by positivity)
  have heM_nn : 0 ≤ epsM nr cN Z (δ / 8) := by rw [epsM_def, eps0_def, he2_v]; positivity
  have heM_le : epsM nr cN Z (δ / 8) ≤ k0 * u := by
    rw [epsM_def, eps0_def, he2_v]
    have : e2 ^ 2 ≤ e2 := by nlinarith
    calc e2 ^ 2 + 2 * Real.sqrt lamMax * e2 ≤ k0 * e2 := by simp only [k0]; linarith
      _ ≤ k0 * u := mul_le_mul_of_nonneg_left he2_le (by positivity)
  obtain ⟨he0_cond, heZZ_nn, heZZ_le⟩ := gramEpsInv_le_of_upper hUnit hu0 he0_nn he0_le heM_nn
    heM_le (by linarith)
  have heZZ_eq : epsZZ nr cN Z 1 (δ / 4) =
      gramEpsInv Z 1 (eps0 nr cN Z (δ / 8)) (epsM nr cN Z (δ / 8)) := by
    rw [epsZZ_def, epsZ1_def, epsZ2_def, gramEpsInv_def, gramEps1_def, gramEps2_def,
      show (δ / 4) / 2 = δ / 8 by ring]
  rw [← heZZ_eq] at heZZ_nn heZZ_le
  generalize heYZ_v : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ (δ / 4) = eYZ at heYZ_nn heYZ_le
  generalize heZZ_v : epsZZ nr cN Z 1 (δ / 4) = eZZ at heZZ_nn heZZ_le
  set K := max (max (3 * kYZ / lamMin) (3 * kYZ)) (max (3 * Lprod * kZZ) (3 * kZZ))
  refine ⟨he0_cond, ?_⟩
  rw [epsAB_def, heYZ_v, heZZ_v]
  have heYZ_le1 : eYZ ≤ 1 := heYZ_le.trans hu_YZ
  have heZZ_le1 : eZZ ≤ 1 := heZZ_le.trans hu_ZZ
  have hb1 : 3 * eYZ / lamMin ≤ K * u :=
    calc 3 * eYZ / lamMin ≤ 3 * (kYZ * u) / lamMin :=
          div_le_div_of_nonneg_right (by linarith) hlamMin_pos.le
      _ = (3 * kYZ / lamMin) * u := by ring
      _ ≤ K * u := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hu0
  have hb2 : 3 * eYZ ^ 2 ≤ K * u := by
    have : eYZ ^ 2 ≤ eYZ := by nlinarith
    exact (by linarith : 3 * eYZ ^ 2 ≤ (3 * kYZ) * u).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hu0)
  have hb3 : 3 * Lprod * eZZ ≤ K * u :=
    calc 3 * Lprod * eZZ ≤ 3 * Lprod * (kZZ * u) :=
          mul_le_mul_of_nonneg_left heZZ_le (by positivity)
      _ = (3 * Lprod * kZZ) * u := by ring
      _ ≤ K * u := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hu0
  have hb4 : 3 * eZZ ^ 2 ≤ K * u := by
    have : eZZ ^ 2 ≤ eZZ := by nlinarith
    exact (by linarith : 3 * eZZ ^ 2 ≤ (3 * kZZ) * u).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hu0)
  exact max_le (max_le hb1 hb2) (max_le hb3 hb4)

/-- **Theorem 2 (`\label{thm:hatAB_bounded}`, `arxiv.tex`, lines 826–835)**: under `Assumption1` and
`Assumption2`, there exist a system/design constant `C > 0` and sample threshold `N₀ : ℝ → ℕ`
(independent of `nr`) such that for every `δ ∈ (0, 1)` and `nr ≥ N₀ δ`, with probability at least
`1 - δ`, the Stage-1 MALS nominal system estimate satisfies
`‖[Â B̂] - [A B]‖₂ ≤ C √(ℓ log(ℓ / δ) / nr)`. -/
theorem thm2_hatAB_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ : ℕ} [NeZero n] [NeZero m]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : ℕ → Ω → Fin n → ℝ}
    {u : ℕ → ℕ → Ω → Fin m → ℝ} {Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ} {cX cU cAbar cBbar : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar) :
    ∃ C > 0, ∃ N₀ : ℝ → ℕ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ nr ≥ N₀ δ,
      1 - δ ≤ μ.real {ω |
        ‖malsEstAB
            (empDesignY (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
              multiRolloutState A B Abar Bbar x₀ u k.1 t ω))
            (empDesignZ (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
              multiRolloutState A B Abar Bbar x₀ u k.1 t ω) ν) -
          Matrix.fromCols A B‖ ≤
        C * Real.sqrt ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / (nr : ℝ))} := by
  have h2ℓ : 2 ≤ ℓ := horizon_two_le h1.horizon_le
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  set Y := nominalDesignY A B μ₀ ν ℓ
  set Z := nominalDesignZ A B μ₀ ν ℓ
  set cN := constCN A B ℓ cX cU cAbar cBbar (2 * cX) (2 * cU)
  obtain ⟨_, hlamMin_pos, hlamMax_pos⟩ := gram_posDef_and_eigen_pos h1.isUnit_ZZT
  set lamMin := (Z * Zᵀ).lambdaMin
  set lamMax := (Z * Zᵀ).lambdaMax
  set Kcov : ℝ := 9 ^ (n + m) + (16 * lamMax / lamMin + 1) ^ (n + m)
  have hKcov1 : 1 ≤ Kcov := by
    have : (1 : ℝ) ≤ 9 ^ (n + m) := one_le_pow₀ (by norm_num)
    have : 0 ≤ (16 * lamMax / lamMin + 1) ^ (n + m) := by positivity
    linarith
  set Λ : ℝ := 8 * Kcov * (n + ℓ : ℝ) / (ℓ : ℝ)
  have hΛ1 : 1 ≤ Λ := (one_le_div hℓ_pos).mpr (by nlinarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set α : ℝ := Real.log Λ / Real.log 2 + 1
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg hΛ1) hlog2.le)
    zero_lt_one
  set CY : ℝ := 3 * |cN| * Real.sqrt α
  set kYZ : ℝ := 1 + ‖Y‖ + ‖Z‖
  set k0 : ℝ := 1 + 2 * Real.sqrt lamMax
  set kZZ : ℝ := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
  set Lprod : ℝ := Real.sqrt ((Y * Yᵀ).lambdaMax * lamMax)
  set KAB : ℝ := max (max (3 * kYZ / lamMin) (3 * kYZ)) (max (3 * Lprod * kZZ) (3 * kZZ))
  set C : ℝ := max 1 (KAB * CY)
  have hCY_nn : 0 ≤ CY := by positivity
  have hkZZ_nn : 0 ≤ kZZ := le_trans (by positivity) (le_max_left _ _)
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  set u_req : ℝ := min 1 (min (lamMin ^ 2 / (8 * k0)) (min (1 / kYZ) (1 / (kZZ + 1))))
  have hu_req_pos : 0 < u_req := by positivity
  set η_lin : ℝ := if Y = 0 then 1 else (3 / 2 : ℝ) * Lprod / C
  have hη_lin_pos : 0 < η_lin := by
    dsimp only [η_lin]; split_ifs with hY0
    · exact zero_lt_one
    · have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
        (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
      have : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
      have : 0 < Lprod := Real.sqrt_pos.mpr (by rw [hY_max]; positivity)
      positivity
  set η : ℝ := min (u_req / (CY + 1)) (min ((3 / 4 : ℝ) / C) η_lin)
  have hη_pos : 0 < η := by positivity
  refine ⟨C, hC_pos, fun δ ↦ max 1 (Nat.ceil (max (α * Real.log ((ℓ : ℝ) / δ))
    ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / η ^ 2))), fun δ ⟨hδ0, hδ1⟩ nr hnr_ge ↦ ?_⟩
  have hnr1 : 1 ≤ nr := (le_max_left _ _).trans hnr_ge
  have hnr_pos : (0 : ℝ) < nr := Nat.cast_pos.mpr hnr1
  have hnr_ceil :
      max (α * Real.log ((ℓ : ℝ) / δ)) ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / η ^ 2) ≤ nr :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hnr_ge))
  set L0 : ℝ := Real.log ((ℓ : ℝ) / δ)
  have hL0_ge : Real.log 2 ≤ L0 := Real.log_le_log zero_lt_two <| by
    rw [le_div_iff₀ hδ0]; nlinarith [show (2 : ℝ) ≤ ℓ by exact_mod_cast h2ℓ]
  have hL0_pos : 0 < L0 := hlog2.trans_le hL0_ge
  set ρ : ℝ := Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ))
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_le_η : ρ ≤ η := by
    have h1 := (le_max_right _ _).trans hnr_ceil
    rw [div_le_iff₀ (sq_pos_of_pos hη_pos)] at h1
    have h2 : (ℓ : ℝ) * L0 / (nr : ℝ) ≤ η ^ 2 := (div_le_iff₀ hnr_pos).mpr (by linarith)
    simpa only [Real.sqrt_sq hη_pos.le] using Real.sqrt_le_sqrt h2
  obtain ⟨hd1_1, hd1_log⟩ := rate_log_bound (dim := n) h2ℓ (δ := δ) (Kdiv := 8 * Kcov)
    (d := δ / 8) hδ0 hδ1 (by nlinarith) (by positivity)
    (div_le_one_of_le₀ (hδ1.le.trans (by norm_num)) (by norm_num))
    (div_le_div_of_nonneg_left hδ0.le (by positivity) (by nlinarith))
  obtain ⟨hd2_1, hd2_log⟩ := rate_log_bound (dim := n) h2ℓ (δ := δ) (Kdiv := 8 * Kcov)
    (d := (δ / 8) / Kcov) hδ0 hδ1 (by nlinarith) (by positivity)
    ((div_le_self (by positivity) hKcov1).trans
      (div_le_one_of_le₀ (hδ1.le.trans (by norm_num)) (by norm_num)))
    (by rw [div_div])
  obtain ⟨he1_nn, he1_le⟩ := epsBernstein_le_rate (dim := n) hnr1 hd1_1 hα_pos hd1_log
    ((le_max_left _ _).trans hnr_ceil)
  obtain ⟨he2_nn, he2_le⟩ := epsBernstein_le_rate (dim := n) hnr1 hd2_1 hα_pos hd2_log
    ((le_max_left _ _).trans hnr_ceil)
  have hu_le_req : CY * ρ ≤ u_req := by
    calc CY * ρ ≤ CY * (u_req / (CY + 1)) :=
          mul_le_mul_of_nonneg_left (hρ_le_η.trans (min_le_left _ _)) hCY_nn
      _ = u_req * (CY / (CY + 1)) := by ring
      _ ≤ u_req * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hu_req_pos.le
      _ = u_req := mul_one u_req
  have hu1 : CY * ρ ≤ 1 := hu_le_req.trans (min_le_left _ _)
  have hu_e0 : 8 * k0 * (CY * ρ) ≤ lamMin ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (hu_le_req.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity : 0 ≤ 8 * k0)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hu_YZ : kYZ * (CY * ρ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (hu_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by positivity : 0 ≤ kYZ)
    rwa [mul_one_div, div_self (by positivity)] at h
  have hu_ZZ : kZZ * (CY * ρ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (hu_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hkZZ_nn
    exact h.trans (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
  obtain ⟨he0_cond, heAB_KAB⟩ := epsAB_le_of_upper h1.isUnit_ZZT (by positivity) hu1
    he1_nn he1_le he2_nn he2_le hu_e0 hu_YZ hu_ZZ
  have heAB_le : epsAB nr cN Y Z 1 δ ≤ C * ρ :=
    heAB_KAB.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hρ_nn)
  have heAB_sq : epsAB nr cN Y Z 1 δ ≤ (3 / 4 : ℝ) * 1 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (hρ_le_η.trans ((min_le_right _ _).trans (min_le_left _ _))) hC_pos.le
    rw [mul_div_cancel₀ _ hC_pos.ne'] at h; linarith
  have heAB_lin (hY0 : Y ≠ 0) : epsAB nr cN Y Z 1 δ ≤ (3 / 2 : ℝ) * 1 * Lprod := by
    have h := mul_le_mul_of_nonneg_left
      (hρ_le_η.trans ((min_le_right _ _).trans (min_le_right _ _))) hC_pos.le
    have hη_eq : η_lin = (3 / 2 : ℝ) * Lprod / C := by simp [η_lin, hY0]
    rw [hη_eq, mul_div_cancel₀ _ hC_pos.ne'] at h; linarith
  exact (thm2_hatAB_bounded_explicit hnr1 (h1.precomp (Fin.val_injective (n := nr)))
    (h2.precomp (f := fun k : Fin nr ↦ k.1))
    (h2.precomp (f := fun k : Fin nr ↦ k.1)).defaultDeviationBounds
    zero_lt_one ⟨hδ0, hδ1⟩ he0_cond heAB_sq heAB_lin).trans
    (measureReal_mono (fun _ hω ↦ hω.trans heAB_le) (measure_ne_top μ _))

end Papers.arxiv_2106_16078

end

end
