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

public import Papers.arxiv_2106_16078.Stage2TailBounds

/-!
# Stage-2 Covariance Gram Tail Bounds (Lemmas 8–9 and Theorem 3 Restated)

This module formalizes the Stage-2 cross-Gram tail bound `etaCD` (Lemma 8),
the Stage-2 regressor Gram-pseudoinverse tail bound `etaDD` (Lemma 9), and
the restated Stage-2 finite-sample tail theorem (`thm:hatSigmaAB_bounded_restate`) in Appendix G of
Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification
of Linear Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16078.etaCD_of`, `Papers.arxiv_2106_16078.etaCD`,
  `Papers.arxiv_2106_16078.etaCDMax`, `Papers.arxiv_2106_16078.lemma8_deltaCD_deltaABCase`,
  `Papers.arxiv_2106_16078.lemma8_deltaCD`.
* `Papers.arxiv_2106_16078.eta0`, `Papers.arxiv_2106_16078.etaM`,
  `Papers.arxiv_2106_16078.etaDD`, `Papers.arxiv_2106_16078.lemma9_deltaDD`.
* `Papers.arxiv_2106_16078.etaSigma_of`, `Papers.arxiv_2106_16078.etaSigma`,
  `Papers.arxiv_2106_16078.etaMax`,
  `Papers.arxiv_2106_16078.thm3_hatSigmaAB_bounded_restate_deltaABCase`,
  `Papers.arxiv_2106_16078.thm3_hatSigmaAB_bounded_restate`.

## Source correspondence

* Appendix G (`arxiv.tex`, lines 3409–3533): Lemma 8, Lemma 9, and Theorem 3 restated.

## Formalization Notes

* Line 3410 omits the `etaCDMax` domain guard and divides by `‖C‖₂` when `C = 0` (`SigmaA' = 0`,
  `SigmaB' = 0`), and line 3503 writes `λ_min(C Cᵀ)` instead of `λ_min(D Dᵀ)` and omits `etaMax`
  (see `Papers/arxiv_2106_16078/README.md`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Stage-2 Cross-Gram Tail `etaCD`, Domain Threshold `etaCDMax`, and Lemma 8 -/

section Lemma8CD

/-- Parametric Stage-2 cross-Gram tail bound `η_{CD}` given a Stage-2 `C`-tail `δ_C`. -/
def etaCD_of {n m ℓ : ℕ} (δ_C : ℝ → ℝ) (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  δ_C (Real.sqrt (ε / 3)) + etaD n ℓ nr cF (Real.sqrt (ε / 3)) +
    (if D = 0 then 0 else δ_C (ε / (3 * ‖D‖))) +
    (if C = 0 then 0 else etaD n ℓ nr cF (ε / (3 * ‖C‖)))

theorem etaCD_of_def {n m ℓ : ℕ} (δ_C : ℝ → ℝ) (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) :
    etaCD_of δ_C nr cF C D ε =
      δ_C (Real.sqrt (ε / 3)) + etaD n ℓ nr cF (Real.sqrt (ε / 3)) +
        (if D = 0 then 0 else δ_C (ε / (3 * ‖D‖))) +
        (if C = 0 then 0 else etaD n ℓ nr cF (ε / (3 * ‖C‖))) := by rfl

theorem etaCD_of_nonneg {n m ℓ : ℕ} {δ_C : ℝ → ℝ} (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hδ : ∀ u ≥ 0, 0 ≤ δ_C u) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ etaCD_of δ_C nr cF C D ε := by
  rw [etaCD_of_def]
  have h1 : 0 ≤ δ_C (Real.sqrt (ε / 3)) := hδ _ (Real.sqrt_nonneg _)
  have h2 : 0 ≤ etaD n ℓ nr cF (Real.sqrt (ε / 3)) := etaD_nonneg _ _ _ _ _
  have h3 : 0 ≤ if D = 0 then 0 else δ_C (ε / (3 * ‖D‖)) := by
    split_ifs; · exact le_rfl
    · exact hδ _ (by positivity)
  have h4 : 0 ≤ if C = 0 then 0 else etaD n ℓ nr cF (ε / (3 * ‖C‖)) := by
    split_ifs; · exact le_rfl
    · exact etaD_nonneg _ _ _ _ _
  linarith

theorem etaCD_of_monotone {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) {δ₁ δ₂ : ℝ → ℝ}
    (hδ : ∀ u > 0, δ₁ u ≤ δ₂ u) {ε : ℝ} (hε : 0 < ε) :
    etaCD_of δ₁ nr cF C D ε ≤ etaCD_of δ₂ nr cF C D ε := by
  rw [etaCD_of_def, etaCD_of_def]
  refine add_le_add (add_le_add (add_le_add (hδ _ (by positivity)) le_rfl) ?_) le_rfl
  split_ifs with hD0
  · exact le_rfl
  · have : 0 < ‖D‖ := norm_pos_iff.mpr hD0; exact hδ _ (by positivity)

theorem antitoneOn_etaCD_of {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    {δ_C : ℝ → ℝ} {RC : ℝ} (hRC : 0 ≤ RC) (hanti : AntitoneOn δ_C (Set.Icc 0 RC)) :
    let RD := min (3 * RC ^ 2) (if D = 0 then 3 * RC ^ 2 else 3 * ‖D‖ * RC)
    AntitoneOn (etaCD_of δ_C nr cF C D) (Set.Icc 0 RD) := by
  intro RD u ⟨hu0, _⟩ v ⟨hv0, hv_le⟩ huv
  rw [etaCD_of_def, etaCD_of_def]
  have ht1 : δ_C (Real.sqrt (v / 3)) ≤ δ_C (Real.sqrt (u / 3)) := by
    have huv_rt : Real.sqrt (u / 3) ≤ Real.sqrt (v / 3) := Real.sqrt_le_sqrt (by linarith)
    have hv_rt : Real.sqrt (v / 3) ≤ RC := by
      have hsq : v / 3 ≤ RC ^ 2 := by
        have := hv_le.trans (min_le_left _ _); linarith
      simpa only [Real.sqrt_sq hRC] using Real.sqrt_le_sqrt hsq
    exact hanti ⟨Real.sqrt_nonneg _, huv_rt.trans hv_rt⟩ ⟨Real.sqrt_nonneg _, hv_rt⟩ huv_rt
  have ht2 : etaD n ℓ nr cF (Real.sqrt (v / 3)) ≤ etaD n ℓ nr cF (Real.sqrt (u / 3)) :=
    antitoneOn_etaD n ℓ nr cF (Set.mem_Ici.mpr (Real.sqrt_nonneg _))
      (Set.mem_Ici.mpr (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt (by linarith))
  have ht3 : (if D = 0 then 0 else δ_C (v / (3 * ‖D‖))) ≤
      if D = 0 then 0 else δ_C (u / (3 * ‖D‖)) := by
    split_ifs with hD0
    · exact le_rfl
    · have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
      have hv_d : v / (3 * ‖D‖) ≤ RC := by
        have h := hv_le.trans (min_le_right _ _); simp only [hD0, ↓reduceIte] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      have huv_d : u / (3 * ‖D‖) ≤ v / (3 * ‖D‖) :=
        div_le_div_of_nonneg_right huv (by positivity)
      exact hanti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
  have ht4 : (if C = 0 then 0 else etaD n ℓ nr cF (v / (3 * ‖C‖))) ≤
      if C = 0 then 0 else etaD n ℓ nr cF (u / (3 * ‖C‖)) := by
    split_ifs with hC0
    · exact le_rfl
    · exact antitoneOn_etaD n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right huv (by positivity))
  linarith

/-- Instantiated Stage-2 cross-Gram tail bound `η_{CD}(ε, ε_max)` (`lem:deltaCD`). -/
def etaCD {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaCD_of (fun u ↦ etaC nr cN cF cW A B M1 L1 U Y Z u εmax) nr cF C D ε

theorem etaCD_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaCD nr cN cF cW A B M1 L1 U Y Z C D ε εmax =
      etaC nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (ε / 3)) εmax +
        etaD n ℓ nr cF (Real.sqrt (ε / 3)) +
        (if D = 0 then 0 else etaC nr cN cF cW A B M1 L1 U Y Z (ε / (3 * ‖D‖)) εmax) +
        (if C = 0 then 0 else etaD n ℓ nr cF (ε / (3 * ‖C‖))) := by rfl

/-- Validity threshold `η_{CD,max}` keeping every `etaC` call inside `(0, etaCMax)`. -/
def etaCDMax {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax : ℝ) : ℝ :=
  let RC := etaCMax A B M1 L1 U Y Z εmax
  min (3 * RC ^ 2) (if D = 0 then 3 * RC ^ 2 else 3 * ‖D‖ * RC)

theorem etaCDMax_def {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax : ℝ) :
    etaCDMax A B M1 L1 U Y Z D εmax =
      let RC := etaCMax A B M1 L1 U Y Z εmax
      min (3 * RC ^ 2) (if D = 0 then 3 * RC ^ 2 else 3 * ‖D‖ * RC) := by rfl

theorem etaCDMax_pos {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hUnitZ : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    0 < etaCDMax A B M1 L1 U Y Z D εmax := by
  have hRC : 0 < etaCMax A B M1 L1 U Y Z εmax := etaCMax_pos A B M1 L1 U hUnitZ hεmax
  rw [etaCDMax_def]; dsimp only
  refine lt_min (by positivity) ?_
  by_cases hD0 : D = 0 <;> simp only [hD0, ↓reduceIte]
  · positivity
  · have := norm_pos_iff.mpr hD0; positivity

theorem etaCDMax_half_lt {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hUnitZ : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    etaCDMax A B M1 L1 U Y Z D (εmax / 2) < etaCDMax A B M1 L1 U Y Z D εmax := by
  have h0 : 0 < etaCMax A B M1 L1 U Y Z (εmax / 2) :=
    etaCMax_pos A B M1 L1 U hUnitZ (half_pos hεmax)
  have hlt : etaCMax A B M1 L1 U Y Z (εmax / 2) < etaCMax A B M1 L1 U Y Z εmax :=
    etaCMax_half_lt A B M1 L1 U hUnitZ hεmax
  rw [etaCDMax_def, etaCDMax_def]; dsimp only
  refine lt_min ((min_le_left _ _).trans_lt (by nlinarith))
    ((min_le_right _ _).trans_lt ?_)
  by_cases hD0 : D = 0 <;> simp only [hD0, ↓reduceIte]
  · nlinarith
  · have hD_pos : 0 < 3 * ‖D‖ := by have := norm_pos_iff.mpr hD0; positivity
    exact mul_lt_mul_of_pos_left hlt hD_pos

/-- Parametric **Lemma 8** given any `C`-tail `δ_C` valid on `(0, RC)`. -/
theorem lemma8_deltaCD_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    {δ_C : ℝ → ℝ} {RC ε : ℝ} (hRC : 0 < RC) (hε : 0 < ε)
    (hε_lt : ε < min (3 * RC ^ 2)
      (if nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ = 0 then 3 * RC ^ 2
        else 3 * ‖nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖ * RC))
    (hC : ∀ v, 0 < v → v < RC →
      let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
      μ.real {ω | v ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar - nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤ δ_C v) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar * (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ - C * Dᵀ‖} ≤
      etaCD_of δ_C nr cF C D ε := by
  intro x_emp C D cF
  let Chat := fun ω ↦ empDesignC (ℓ := ℓ)
    (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
    (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
    (x_emp ω) ν Ubar
  let Dhat := fun ω ↦ empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar
  have hProb := prob_prod_matrix_sub_le (μ := μ)
    (Xhat := Chat) (X := C) (Yhat := fun ω ↦ (Dhat ω)ᵀ) (Y := Dᵀ)
    (δX := δ_C) (δY := etaD n ℓ nr cF) (normX_ub := ‖C‖) le_rfl
    (fun h0 ↦ norm_eq_zero.mp h0) hε
    (fun v hv hcase ↦ hC v hv (by
      rcases hcase with hle | ⟨hDT_0, rfl⟩
      · have hsq : ε / 3 < RC ^ 2 := by
          have := lt_of_lt_of_le hε_lt (min_le_left _ _); linarith
        exact hle.trans_lt ((Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hRC.le))
      · have hD0 : D ≠ 0 := fun h0 ↦ hDT_0 (by simp [h0])
        have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
        have h1 : ε < if D = 0 then 3 * RC ^ 2 else 3 * ‖D‖ * RC :=
          lt_of_lt_of_le hε_lt (min_le_right _ _)
        simp only [hD0, ↓reduceIte] at h1
        rw [l2_opNorm_transpose, div_lt_iff₀ (by positivity)]; linarith))
    (fun v hv _ ↦ by
      have hD := lemma7_bounded_D hnr h1 h2 hdev hv
      have hnorm : ∀ ω, ‖(Dhat ω)ᵀ - Dᵀ‖ = ‖Dhat ω - D‖ := fun ω ↦ by
        rw [← Matrix.transpose_sub, l2_opNorm_transpose]
      simpa only [hnorm] using hD)
  refine hProb.trans_eq ?_
  have hD_eq : Dᵀ = 0 ↔ D = 0 := ⟨fun h ↦ by simpa using congrArg Matrix.transpose h,
    fun h ↦ by simp [h]⟩
  have hC_eq : ‖C‖ = 0 ↔ C = 0 := norm_eq_zero
  simp only [etaCD_of_def, hD_eq, hC_eq, l2_opNorm_transpose]; ring

/-- **Lemma 8 (`\label{lem:deltaCD}`, `deltaABCase` form)**: uniformly valid including `Y = 0`. -/
theorem lemma8_deltaCD_deltaABCase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (hε_lt : ε < etaCDMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    let cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar * (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ - C * Dᵀ‖} ≤
      etaCD_of (fun v ↦ etaC_of (fun w ↦ deltaABCase nr cN
          (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) w εmax) nr cF cW A B
          (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
          (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ) v) nr cF C D ε :=
  lemma8_deltaCD_of hnr h1 h2 hdev
    (etaCMax_pos A B _ _ _ h1.isUnit_ZZT hεmax) hε hε_lt
    (fun _ hv hv_lt ↦ lemma7_C_prob_le_deltaABCase hnr h1 h2 hdev hεmax hv hv_lt)

private lemma etaC_of_deltaABCase_le_etaC {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (v εmax : ℝ) :
    etaC_of (fun w ↦ deltaABCase nr cN Y Z w εmax) nr cF cW A B M1 L1 U v ≤
      etaC nr cN cF cW A B M1 L1 U Y Z v εmax := by
  have hle : ∀ w, deltaABCase nr cN Y Z w εmax ≤ deltaAB nr cN Y Z w εmax :=
    fun w ↦ deltaABCase_le_deltaAB nr cN Y Z w εmax
  have hA : ∀ x, etaA_of (fun w ↦ deltaABCase nr cN Y Z w εmax) A x ≤
      etaA nr cN A Y Z x εmax := fun x ↦ by
    rw [etaA_of_def, etaA_def]
    refine add_le_add (hle _) ?_
    split_ifs <;> [exact le_rfl; exact hle _]
  have hB : ∀ x, etaB_of (fun w ↦ deltaABCase nr cN Y Z w εmax) B x ≤
      etaB nr cN B Y Z x εmax := fun x ↦ by
    rw [etaB_of_def, etaB_def]
    refine add_le_add (hle _) ?_
    split_ifs <;> [exact le_rfl; exact hle _]
  have hAB : ∀ x, etaAB_of (fun w ↦ deltaABCase nr cN Y Z w εmax) A B x ≤
      etaAB nr cN A B Y Z x εmax := fun x ↦ by
    rw [etaAB_of_def, etaAB_def]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hle _) zero_le_two) ?_) ?_
    · split_ifs <;> [exact le_rfl; exact hle _]
    · split_ifs <;> [exact le_rfl; exact hle _]
  have hAM : etaAM_of (fun w ↦ deltaABCase nr cN Y Z w εmax) nr cF A M1 (v / 5) ≤
      etaAM nr cN cF A M1 Y Z (v / 5) εmax := by
    rw [etaAM_of_def, etaAM_def]
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (hA _)) le_rfl
    split_ifs <;> [exact le_rfl; exact hA _]
  have hKL : etaKL_of (fun w ↦ deltaABCase nr cN Y Z w εmax) nr cW A B L1 (v / 5) ≤
      etaKL nr cN cW A B L1 Y Z (v / 5) εmax := by
    rw [etaKL_of_def, etaKL_def]
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (hAB _)) le_rfl
    split_ifs <;> [exact le_rfl; exact hAB _]
  have hU : (if U = 0 then 0 else
        etaB_of (fun w ↦ deltaABCase nr cN Y Z w εmax) B (v / (5 * ‖U‖))) ≤
      (if U = 0 then 0 else etaB nr cN B Y Z (v / (5 * ‖U‖)) εmax) := by
    split_ifs <;> [exact le_rfl; exact hB _]
  rw [etaC_of_def, etaC_def]; linarith

/-- **Lemma 8**: finite-sample cross-Gram concentration bound `etaCD`
valid on `(0, etaCDMax ... εmax)`. -/
theorem lemma8_deltaCD {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    (hε_lt : ε < etaCDMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    μ.real {ω | ε ≤ ‖empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar * (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ - C * Dᵀ‖} ≤
      etaCD nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D ε εmax := by
  refine (lemma8_deltaCD_deltaABCase hnr h1 h2 hdev hεmax hε hε_lt).trans ?_
  set C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  rw [etaCD]
  exact etaCD_of_monotone nr _ C D
    (fun v _ ↦ etaC_of_deltaABCase_le_etaC nr _ _ _ A B _ _ _ _ _ v εmax) hε

end Lemma8CD

/-! ### 2. Stage-2 Gram-Pseudoinverse Tail `etaDD` and Lemma 9 -/

section Lemma9DD

/-- Stage-2 auto-Gram concentration tail `η_0(ε)` (`lem:deltaDD`). -/
def eta0 {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  gramDelta0 D (etaD n ℓ nr cF) ε

theorem eta0_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) :
    eta0 nr cF D ε = gramDelta0 D (etaD n ℓ nr cF) ε := by rfl

/-- Stage-2 unit-sphere covering tail `η_m(ε)` (`lem:deltaDD`). -/
def etaM {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  gramDeltaM D (etaD n ℓ nr cF) ε

theorem etaM_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) :
    etaM nr cF D ε = gramDeltaM D (etaD n ℓ nr cF) ε := by rfl

theorem etaM_eq {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε : ℝ) :
    etaM nr cF D ε =
      (9 ^ (n * (n + 1) / 2 + m * (m + 1) / 2) +
          (16 * (D * Dᵀ).lambdaMax / (D * Dᵀ).lambdaMin + 1) ^
            (n * (n + 1) / 2 + m * (m + 1) / 2)) *
        eta0 nr cF D ε := by
  simp [etaM_def, gramDeltaM_def, gramCovFactor_def, Fintype.card_sum, card_lowerTriIdx, eta0_def]

/-- Stage-2 Gram-pseudoinverse concentration tail `η_{DD}(ε, ε_max)` (`lem:deltaDD`). -/
def etaDD {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  gramDeltaInv D (etaD n ℓ nr cF) ε εmax

theorem etaDD_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaDD nr cF D ε εmax = gramDeltaInv D (etaD n ℓ nr cF) ε εmax := by rfl

theorem antitoneOn_eta0 {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) :
    AntitoneOn (eta0 nr cF D) (Set.Ici 0) :=
  antitoneOn_gramDelta0 D (antitoneOn_etaD n ℓ nr cF)

theorem antitoneOn_etaM {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) :
    AntitoneOn (etaM nr cF D) (Set.Ici 0) :=
  antitoneOn_gramDeltaM D (antitoneOn_etaD n ℓ nr cF)

theorem antitoneOn_etaDD {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ etaDD nr cF D ε εmax) (Set.Icc 0 (εmax / 2)) :=
  antitoneOn_gramDeltaInv D (antitoneOn_etaD n ℓ nr cF) hεmax

/-- **Lemma 9**: finite-sample concentration bound for the Stage-2
regressor Gram pseudoinverse `(empDesignD * empDesignDᵀ)† - (nominalDesignD * nominalDesignDᵀ)⁻¹`.
-/
theorem lemma9_deltaDD {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    {ε εmax : ℝ} (hε : 0 < ε) (hε_lt : ε < εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    μ.real {ω | ε ≤
        ‖(empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar *
            (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ).pinv - (D * Dᵀ)⁻¹‖} ≤
      etaDD nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        D ε εmax :=
  gram_pinv_sub_inv_prob_le h1.isUnit_DDT (etaD_nonneg n ℓ nr _)
    (fun _ hv ↦ lemma7_bounded_D hnr h1 h2 hdev hv) hε hε_lt

end Lemma9DD

/-! ### 3. Stage-2 Least-Squares Tail `etaSigma`, `etaMax`, and Theorem 3 Restated -/

section Theorem3Restated

/-- Parametric Stage-2 covariance least-squares tail bound `η_Σ` given any cross-Gram tail `δ_{CD}`
(using the repaired `(1/3) λ_min(D Dᵀ) ε` in the first term). -/
def etaSigma_of {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (δ_CD : ℝ → ℝ) (ε εmax : ℝ) : ℝ :=
  δ_CD ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) + δ_CD (Real.sqrt (ε / 3)) +
    (if C = 0 then 0
      else etaDD nr cF D (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) +
    etaDD nr cF D (Real.sqrt (ε / 3)) εmax

theorem etaSigma_of_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (δ_CD : ℝ → ℝ) (ε εmax : ℝ) :
    etaSigma_of nr cF C D δ_CD ε εmax =
      δ_CD ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) + δ_CD (Real.sqrt (ε / 3)) +
        (if C = 0 then 0
          else etaDD nr cF D
            (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) +
        etaDD nr cF D (Real.sqrt (ε / 3)) εmax := by rfl

/-- Repaired Stage-2 covariance least-squares tail bound `η(ε, ε_max)`
(`thm:hatSigmaAB_bounded_restate`). -/
def etaSigma {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaSigma_of nr cF C D (fun u ↦ etaCD nr cN cF cW A B M1 L1 U Y Z C D u εmax) ε εmax

theorem etaSigma_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaSigma nr cN cF cW A B M1 L1 U Y Z C D ε εmax =
      etaCD nr cN cF cW A B M1 L1 U Y Z C D ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) εmax +
        etaCD nr cN cF cW A B M1 L1 U Y Z C D (Real.sqrt (ε / 3)) εmax +
        (if C = 0 then 0
          else etaDD nr cF D
            (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) +
        etaDD nr cF D (Real.sqrt (ε / 3)) εmax := by rfl

/-- Repaired upper validity threshold `η_max` for Theorem 3 restated, ensuring both the
Gram-inversion bounds (`εmax`) and all nested `etaCD` calls (`etaCDMax`) remain in domain. -/
def etaMax {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax : ℝ) : ℝ :=
  let RD := etaCDMax A B M1 L1 U Y Z D εmax
  min (3 * εmax ^ 2)
    (min (if C = 0 then 3 * εmax ^ 2
          else 3 * εmax * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))
      (min (3 * RD ^ 2)
        (if 0 < (D * Dᵀ).lambdaMin then 3 * RD / (D * Dᵀ).lambdaMin else 3 * RD ^ 2)))

theorem etaMax_def {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (εmax : ℝ) :
    etaMax A B M1 L1 U Y Z C D εmax =
      let RD := etaCDMax A B M1 L1 U Y Z D εmax
      min (3 * εmax ^ 2)
        (min (if C = 0 then 3 * εmax ^ 2
              else 3 * εmax * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))
          (min (3 * RD ^ 2)
            (if 0 < (D * Dᵀ).lambdaMin then 3 * RD / (D * Dᵀ).lambdaMin else 3 * RD ^ 2))) := by
  rfl

theorem etaMax_pos {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ}
    (hUnitZ : IsUnit (Z * Zᵀ)) (hUnitD : IsUnit (D * Dᵀ))
    {εmax : ℝ} (hεmax : 0 < εmax) :
    0 < etaMax A B M1 L1 U Y Z C D εmax := by
  have hRD : 0 < etaCDMax A B M1 L1 U Y Z D εmax := etaCDMax_pos A B M1 L1 U D hUnitZ hεmax
  rw [etaMax_def]; dsimp only
  refine lt_min (by positivity) (lt_min ?_ (lt_min (by positivity) ?_))
  · by_cases hC0 : C = 0 <;> simp only [hC0, ↓reduceIte]
    · positivity
    · have hLn : Nonempty (LowerTriIdx n) := by
        by_contra h0; have : IsEmpty (LowerTriIdx n) := not_nonempty_iff.mp h0
        exact hC0 (Subsingleton.elim C 0)
      have hDne : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) :=
        ⟨Sum.inl (Classical.arbitrary (LowerTriIdx n))⟩
      obtain ⟨_, _, hDmax⟩ := gram_posDef_and_eigen_pos hUnitD
      have hC_max : (C * Cᵀ).lambdaMax = ‖C‖ ^ 2 :=
        (posSemidef_mul_transpose_self C).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self C)
      have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
      have hL_pos : 0 < Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) :=
        Real.sqrt_pos.mpr (by rw [hC_max]; positivity)
      positivity
  · by_cases hmin : 0 < (D * Dᵀ).lambdaMin <;> simp only [hmin, ↓reduceIte] <;> positivity

/-- Parametric **Theorem 3 restated** given any
cross-Gram tail `δ_{CD}` valid up to `max ((1 / 3) * λ_min(D Dᵀ) * ε) (Real.sqrt (ε / 3))`. -/
theorem thm3_hatSigmaAB_bounded_restate_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    {δ_CD : ℝ → ℝ} (hCD_nn : ∀ v ≥ 0, 0 ≤ δ_CD v)
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε) (hε_sq : ε < 3 * εmax ^ 2)
    (hε_L : nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ ≠ 0 →
      ε < 3 * εmax * Real.sqrt
        ((nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
            (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMax *
          (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
            (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMax))
    (hCD : ∀ v, 0 < v →
      v ≤ max ((1 / 3 : ℝ) *
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
          (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMin * ε)
        (Real.sqrt (ε / 3)) →
      let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
      μ.real {ω | v ≤ ‖empDesignC (ℓ := ℓ)
          (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar * (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ -
        nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
          (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ‖} ≤ δ_CD v) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    μ.real {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)
      - Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ≤
      etaSigma_of nr cF C D δ_CD ε εmax := by
  intro x_emp C D cF
  by_cases hDne : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)
  · have : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) := hDne
    simp_rw [malsEstSigma_def]
    exact leastSquares_est_sub_prob_le_of_cases
      (nominalDesignC_eq_fromCols_mul_nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      h1.isUnit_DDT hεmax hε hε_sq hε_L hCD
      (fun _ hv hv_lt ↦ lemma9_deltaDD hnr h1 h2 hdev hv hv_lt)
  · have hEmpty : IsEmpty (LowerTriIdx n ⊕ LowerTriIdx m) := not_nonempty_iff.mp hDne
    have hnull : ∀ S : Matrix (LowerTriIdx n) (Fin ℓ) ℝ,
        ∀ T : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ,
        ¬ (ε ≤ ‖malsEstSigma S T -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖) :=
      fun S T ↦ by
        simp [Subsingleton.elim (malsEstSigma S T - Matrix.fromCols _ _) 0, not_le.mpr hε]
    rw [show {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
        (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω))
        (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)
        - Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} = ∅ by
      ext ω; exact iff_of_false (hnull _ _) id, measureReal_empty, etaSigma_of_def]
    have h1_nn : 0 ≤ δ_CD ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) :=
      hCD_nn _ (mul_nonneg (mul_nonneg (by positivity)
        (posSemidef_mul_transpose_self D).lambdaMin_nonneg) hε.le)
    have h2_nn : 0 ≤ δ_CD (Real.sqrt (ε / 3)) := hCD_nn _ (Real.sqrt_nonneg _)
    have h3_nn : 0 ≤ (if C = 0 then 0 else etaDD nr cF D
        (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) := by
      split_ifs
      · exact le_rfl
      · exact gramDeltaInv_nonneg D (etaD_nonneg n ℓ nr cF) _ εmax
    have h4_nn : 0 ≤ etaDD nr cF D (Real.sqrt (ε / 3)) εmax :=
      gramDeltaInv_nonneg D (etaD_nonneg n ℓ nr cF) _ εmax
    linarith

private lemma etaC_of_deltaABCase_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (v εmax : ℝ) :
    0 ≤ etaC_of (fun z ↦ deltaABCase nr cN Y Z z εmax) nr cF cW A B M1 L1 U v := by
  have hAB : ∀ x, 0 ≤ etaAB_of (fun z ↦ deltaABCase nr cN Y Z z εmax) A B x := fun x ↦ by
    rw [etaAB_of_def]
    have h1 := deltaABCase_nonneg nr cN Y Z (Real.sqrt (x / 3)) εmax
    have h2 : 0 ≤ if B = 0 then 0 else deltaABCase nr cN Y Z (x / (3 * ‖B‖)) εmax := by
      split_ifs; exacts [le_rfl, deltaABCase_nonneg nr cN Y Z _ εmax]
    have h3 : 0 ≤ if A = 0 then 0 else deltaABCase nr cN Y Z (x / (3 * ‖A‖)) εmax := by
      split_ifs; exacts [le_rfl, deltaABCase_nonneg nr cN Y Z _ εmax]
    linarith
  have hA : ∀ x, 0 ≤ etaA_of (fun z ↦ deltaABCase nr cN Y Z z εmax) A x := fun x ↦ by
    rw [etaA_of_def]; have h1 := deltaABCase_nonneg nr cN Y Z (Real.sqrt x / 2) εmax
    have h2 : 0 ≤ if A = 0 then 0 else deltaABCase nr cN Y Z (x / (8 * ‖A‖)) εmax := by
      split_ifs; exacts [le_rfl, deltaABCase_nonneg nr cN Y Z _ εmax]
    linarith
  have hB : ∀ x, 0 ≤ etaB_of (fun z ↦ deltaABCase nr cN Y Z z εmax) B x := fun x ↦ by
    rw [etaB_of_def]; have h1 := deltaABCase_nonneg nr cN Y Z (Real.sqrt x / 2) εmax
    have h2 : 0 ≤ if B = 0 then 0 else deltaABCase nr cN Y Z (x / (8 * ‖B‖)) εmax := by
      split_ifs; exacts [le_rfl, deltaABCase_nonneg nr cN Y Z _ εmax]
    linarith
  rw [etaC_of_def, etaAM_of_def, etaKL_of_def]
  have ha1 : 0 ≤ if M1 = 0 then 0 else etaA_of (fun z ↦ deltaABCase nr cN Y Z z εmax) A
      ((v / 5) / (3 * ‖M1‖)) := by split_ifs; exacts [le_rfl, hA _]
  have ha2 : 0 ≤ if A = 0 then 0 else etaD n ℓ nr cF ((v / 5) / (6 * ‖A‖ ^ 2)) := by
    split_ifs; exacts [le_rfl, etaD_nonneg _ _ _ _ _]
  have hk1 : 0 ≤ if L1 = 0 then 0 else etaAB_of (fun z ↦ deltaABCase nr cN Y Z z εmax) A B
      ((v / 5) / (3 * ‖L1‖)) := by split_ifs; exacts [le_rfl, hAB _]
  have hk2 : 0 ≤ if A = 0 ∨ B = 0 then 0 else etaL n m ℓ nr cW ((v / 5) / (3 * ‖A‖ * ‖B‖)) := by
    split_ifs; exacts [le_rfl, etaL_nonneg _ _ _ _ _ _]
  have hu : 0 ≤ if U = 0 then 0 else etaB_of (fun z ↦ deltaABCase nr cN Y Z z εmax) B
      (v / (5 * ‖U‖)) := by split_ifs; exacts [le_rfl, hB _]
  linarith [etaD_nonneg n ℓ nr cF (v / 5), hA (Real.sqrt ((v / 5) / 3)),
    etaD_nonneg n ℓ nr cF (Real.sqrt ((v / 5) / 3)), hAB (Real.sqrt ((v / 5) / 3)),
    etaL_nonneg n m ℓ nr cW (Real.sqrt ((v / 5) / 3))]

private lemma reindex_etaSigma_domain {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hUnitZ : IsUnit (Z * Zᵀ)) {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hε_lt : ε < etaMax A B M1 L1 U Y Z C D εmax) :
    ε < 3 * εmax ^ 2 ∧
      (C ≠ 0 → ε < 3 * εmax * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax)) ∧
      ∀ v, 0 < v → v ≤ max ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) (Real.sqrt (ε / 3)) →
        v < etaCDMax A B M1 L1 U Y Z D εmax := by
  have hRD_pos : 0 < etaCDMax A B M1 L1 U Y Z D εmax :=
    etaCDMax_pos A B M1 L1 U D hUnitZ hεmax
  rw [etaMax_def] at hε_lt; dsimp only at hε_lt
  refine ⟨lt_of_lt_of_le hε_lt (min_le_left _ _), fun hC0 ↦ ?_, fun v _ hv_le ↦ ?_⟩
  · have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [hC0, ↓reduceIte] using h
  · set RD := etaCDMax A B M1 L1 U Y Z D εmax
    have hRD_nn : 0 ≤ (D * Dᵀ).lambdaMin := (posSemidef_mul_transpose_self D).lambdaMin_nonneg
    have h1 : (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε < RD := by
      rcases hRD_nn.eq_or_lt with h0 | hpos
      · simpa [← h0] using hRD_pos
      · have h := lt_of_lt_of_le hε_lt
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        simp only [hpos, ↓reduceIte] at h
        rw [lt_div_iff₀ hpos] at h; linarith
    have h2 : Real.sqrt (ε / 3) < RD := by
      have hRD_sq := lt_of_lt_of_le hε_lt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      exact (Real.sqrt_lt_sqrt (by positivity) (by linarith : ε / 3 < RD ^ 2)).trans_eq
        (Real.sqrt_sq hRD_pos.le)
    exact hv_le.trans_lt (max_lt h1 h2)

/-- **Theorem 3 restated (`\label{thm:hatSigmaAB_bounded_restate}`, `deltaABCase` form)**:
uniformly valid including `Y = 0` (`A = 0`, `B = 0`) and `C = 0` (`SigmaA' = 0`, `SigmaB' = 0`).
-/
theorem thm3_hatSigmaAB_bounded_restate_deltaABCase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (hε_lt : ε < etaMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
      (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    let cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
    μ.real {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)
      - Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ≤
      etaSigma_of nr cF C D (fun u ↦ etaCD_of (fun v ↦ etaC_of (fun w ↦
        deltaABCase nr cN (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) w εmax)
          nr cF cW A B
          (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
          (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ) v) nr cF C D u) ε εmax := by
  obtain ⟨hsq, hL, hCD⟩ := reindex_etaSigma_domain A B _ _ _ _ _ h1.isUnit_ZZT hεmax hε hε_lt
  exact thm3_hatSigmaAB_bounded_restate_of hnr h1 h2 hdev
    (fun v hv ↦ etaCD_of_nonneg nr _ _ _
      (fun w _ ↦ etaC_of_deltaABCase_nonneg nr _ _ _ A B _ _ _ _ _ w εmax) hv)
    hεmax hε hsq hL (fun v hv hv_le ↦
      lemma8_deltaCD_deltaABCase hnr h1 h2 hdev hεmax hv (hCD v hv hv_le))

/-- **Theorem 3 restated**: repaired Stage-2
finite-sample concentration bound `etaSigma` for
`malsEstSigma - [\tilde{\Sigma}_A' \tilde{\Sigma}_B']` on `(0, etaMax)`. -/
theorem thm3_hatSigmaAB_bounded_restate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (hε_lt : ε < etaMax A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
      (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    μ.real {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω))
      (empDesignZ (ℓ := ℓ) (x_emp ω) ν)) (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)
      - Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ≤
      etaSigma nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D ε εmax := by
  refine (thm3_hatSigmaAB_bounded_restate_deltaABCase hnr h1 h2 hdev hεmax hε hε_lt).trans ?_
  set cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
  set cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
  set C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  have hCD_le : ∀ v, etaCD_of (fun w ↦ etaC_of (fun z ↦ deltaABCase nr cN
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) z εmax) nr cF cW A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ) w) nr cF C D v ≤
      etaCD nr cN cF cW A B (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D v εmax := fun v ↦ by
    rw [etaCD_of_def, etaCD_def]
    have hC := fun x ↦ etaC_of_deltaABCase_le_etaC nr cN cF cW A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) x εmax
    refine add_le_add (add_le_add (add_le_add (hC _) le_rfl) ?_) le_rfl
    split_ifs <;> [exact le_rfl; exact hC _]
  rw [etaSigma_of_def, etaSigma_def]
  exact add_le_add (add_le_add (add_le_add (hCD_le _) (hCD_le _)) le_rfl) le_rfl

end Theorem3Restated

end Papers.arxiv_2106_16078

end

end
