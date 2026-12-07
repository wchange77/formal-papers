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

public import Papers.arxiv_2106_16078.CovarianceErrorRadii

/-!
# Stage-2 Rate Inversions, Zero-Safe Conditional Tails, and Linear Rate Bounds

This module completes the finite-sample Stage-2 covariance concentration machinery in Appendix G of
Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification
of Linear Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`),
under standard Lean axioms:

1. **Stage-2 radius antitonicity**: antitonicity in `δ` for `epsEta0`, `epsEtaM`, `epsD1`, `epsD2`,
   `epsDD`, `epsC`, `epsCD`, and `epsSigma`, plus `etaMax_half_lt`.
2. **Zero-safe Stage-2 tails**: zero-guarded wrappers `etaDZero`, `etaLZero`, `deltaABZero`,
   `etaAMZero`, `etaKLZero`, `etaCZero`, `etaCDZero`, `etaDDZero`, and `etaSigmaZero` handling
   all eight `(cN, cF, cW) = 0 vs > 0` regimes uniformly (`etaSigmaZero_prob_le`).
3. **Exact Stage-2 tail inversion**: `etaSigmaZero_epsSigma_le` yields
   `etaSigmaZero (epsSigma δ) ≤ δ`.
4. **Linear rate upper bounds at `εmax = 1`**: `epsC_le_of_upper`, `epsCD_le_of_upper`,
   `epsDD_le_of_upper`, `epsSigma_le_of_upper`, and `thm3_hatSigmaAB_bounded_explicit`.

## Source correspondence

* Appendix G (`arxiv.tex`, lines 3538–3675): inversion of Stage-2
  tail probabilities (`etaC`, `etaCD`, `etaDD`, `etaSigma`) and Theorem 3 rate preparation.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Stage-2 Radius Antitonicity in `δ` and `etaMax_half_lt` -/

/-- Antitonicity of `epsEta0` in `δ`. -/
theorem epsEta0_le_of_delta_le {n m ℓ nr : ℕ} {cF d₁ d₂ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂)
    (hd2 : d₂ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    epsEta0 nr cF D d₂ ≤ epsEta0 nr cF D d₁ := by
  have he2 := epsD_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cF := cF) (hd1.trans_le hd12) hd2
  have hle := epsD_le_of_delta_le (n := n) (ℓ := ℓ) (nr := nr) (cF := cF) hd1 hd12 hd2
  rw [epsEta0_def, epsEta0_def, gramEps0_def, gramEps0_def]
  have := Real.sqrt_nonneg (D * Dᵀ).lambdaMax
  nlinarith

/-- Antitonicity of `epsEtaM` in `δ`. -/
theorem epsEtaM_le_of_delta_le {n m ℓ nr : ℕ} {cF d₁ d₂ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂)
    (hd2 : d₂ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    epsEtaM nr cF D d₂ ≤ epsEtaM nr cF D d₁ := by
  have hK := one_le_gramCovFactor D
  have hK_pos : 0 < gramCovFactor D := zero_lt_one.trans_le hK
  have hd2_le : d₂ / gramCovFactor D ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ :=
    (div_le_self (hd1.trans_le hd12).le hK).trans hd2
  have he2 := epsD_nonneg (n := n) (ℓ := ℓ) (nr := nr) (cF := cF)
    (div_pos (hd1.trans_le hd12) hK_pos) hd2_le
  have hle := epsD_le_of_delta_le (n := n) (ℓ := ℓ) (nr := nr) (cF := cF)
    (div_pos hd1 hK_pos) (div_le_div_of_nonneg_right hd12 hK_pos.le) hd2_le
  rw [epsEtaM_def, epsEtaM_def, gramEps0_def, gramEps0_def]
  have := Real.sqrt_nonneg (D * Dᵀ).lambdaMax
  nlinarith

/-- Antitonicity of `epsD1` in `δ`. -/
theorem epsD1_le_of_delta_le {n m ℓ nr : ℕ} {cF εmax d₁ d₂ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    epsD1 nr cF D εmax d₂ ≤ epsD1 nr cF D εmax d₁ := by
  rw [epsD1_def, epsD1_def, gramEps1_def, gramEps1_def]
  have h0 : epsEta0 nr cF D d₂ ≤ epsEta0 nr cF D d₁ := epsEta0_le_of_delta_le D hd1 hd12 hd2
  have hrt : Real.sqrt (1 - 8 * epsEta0 nr cF D d₁ / (εmax * (D * Dᵀ).lambdaMin ^ 2)) ≤
      Real.sqrt (1 - 8 * epsEta0 nr cF D d₂ / (εmax * (D * Dᵀ).lambdaMin ^ 2)) := by
    gcongr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hrt 1) (by positivity)

/-- Antitonicity of `epsD2` in `δ`. -/
theorem epsD2_le_of_delta_le {n m ℓ nr : ℕ} {cF εmax d₁ d₂ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    epsD2 nr cF D εmax d₂ ≤ epsD2 nr cF D εmax d₁ := by
  rw [epsD2_def, epsD2_def, gramEps2_def, gramEps2_def]
  have hM := epsEtaM_le_of_delta_le (nr := nr) (cF := cF) D hd1 hd12 hd2
  have := (posSemidef_mul_transpose_self D).lambdaMin_nonneg
  have := (posSemidef_mul_transpose_self D).lambdaMax_nonneg
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- Antitonicity of `epsDD` in `δ`. -/
theorem epsDD_le_of_delta_le {n m ℓ nr : ℕ} {cF εmax d₁ d₂ : ℝ}
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ / 2 ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    epsDD nr cF D εmax d₂ ≤ epsDD nr cF D εmax d₁ := by
  rw [epsDD_def, epsDD_def]
  exact max_le_max (epsD1_le_of_delta_le D hεmax (half_pos hd1) (by linarith) hd2)
    (epsD2_le_of_delta_le D hεmax (half_pos hd1) (by linarith) hd2)

/-- Antitonicity of `epsC` in `δ` for `d₁, d₂ ∈ (0, 1]` and `1 ≤ ℓ`. -/
theorem epsC_le_of_delta_le {n m ℓ nr : ℕ} {cN cF cW εmax d₁ d₂ : ℝ}
    (hℓ : 1 ≤ ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ 1) :
    epsC nr cN cF cW A B M1 L1 U Y Z εmax d₂ ≤ epsC nr cN cF cW A B M1 L1 U Y Z εmax d₁ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd2_pos : 0 < d₂ := hd1.trans_le hd12
  have hD_le : epsD n ℓ nr cF (d₂ / 17) ≤ epsD n ℓ nr cF (d₁ / 17) :=
    epsD_le_of_delta_le (by positivity) (by linarith) (by linarith)
  have hD_nn : 0 ≤ epsD n ℓ nr cF (d₂ / 17) := epsD_nonneg (by positivity) (by linarith)
  have hL_le : epsL n m ℓ nr cW (d₂ / 34) ≤ epsL n m ℓ nr cW (d₁ / 34) :=
    epsL_le_of_delta_le (by positivity) (by linarith) (by linarith)
  have hL_nn : 0 ≤ epsL n m ℓ nr cW (d₂ / 34) := epsL_nonneg (by positivity) (by linarith)
  have hAB17_le : epsAB nr cN Y Z εmax (d₂ / 17) ≤ epsAB nr cN Y Z εmax (d₁ / 17) :=
    epsAB_le_of_delta_le Y Z hεmax (by positivity) (by linarith) (by linarith)
  have hAB34_le : epsAB nr cN Y Z εmax (d₂ / 34) ≤ epsAB nr cN Y Z εmax (d₁ / 34) :=
    epsAB_le_of_delta_le Y Z hεmax (by positivity) (by linarith) (by linarith)
  have hAB68_le : epsAB nr cN Y Z εmax (d₂ / 68) ≤ epsAB nr cN Y Z εmax (d₁ / 68) :=
    epsAB_le_of_delta_le Y Z hεmax (by positivity) (by linarith) (by linarith)
  have hAB17_nn : 0 ≤ epsAB nr cN Y Z εmax (d₂ / 17) := epsAB_nonneg _ _ _ _ _ _
  have hAB34_nn : 0 ≤ epsAB nr cN Y Z εmax (d₂ / 34) := epsAB_nonneg _ _ _ _ _ _
  have hAB68_nn : 0 ≤ epsAB nr cN Y Z εmax (d₂ / 68) := epsAB_nonneg _ _ _ _ _ _
  rw [epsC_def, epsC_def]; dsimp only
  refine max_le_max (max_le_max (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
    (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_)))
    (max_le_max (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
      (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ (max_le_max ?_ ?_))))
  · gcongr
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · gcongr
  · split_ifs; exacts [le_rfl, by gcongr]
  · gcongr
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · gcongr
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]
  · gcongr
  · split_ifs; exacts [le_rfl, by gcongr]
  · split_ifs; exacts [le_rfl, by gcongr]

/-- Antitonicity of `epsCD` in `δ` for `d₁, d₂ ∈ (0, 1]` and `1 ≤ ℓ`. -/
theorem epsCD_le_of_delta_le {n m ℓ nr : ℕ} {cN cF cW εmax d₁ d₂ : ℝ}
    (hℓ : 1 ≤ ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ 1) :
    epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax d₂ ≤
      epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax d₁ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd2_pos : 0 < d₂ := hd1.trans_le hd12
  have hC_le := epsC_le_of_delta_le (nr := nr) (cN := cN) (cF := cF) (cW := cW)
    (d₁ := d₁ / 4) (d₂ := d₂ / 4) hℓ A B M1 L1 U Y Z hεmax
    (div_pos hd1 (by norm_num)) (by linarith) (by linarith)
  have hC_nn := epsC_nonneg nr cN cF cW A B M1 L1 U Y Z εmax (d₂ / 4)
  have hD_le : epsD n ℓ nr cF (d₂ / 4) ≤ epsD n ℓ nr cF (d₁ / 4) :=
    epsD_le_of_delta_le (div_pos hd1 (by norm_num)) (by linarith) (by linarith)
  have hD_nn : 0 ≤ epsD n ℓ nr cF (d₂ / 4) :=
    epsD_nonneg (div_pos hd2_pos (by norm_num)) (by linarith)
  rw [epsCD_def, epsCD_def]; dsimp only
  refine max_le_max (max_le_max (by gcongr) (by gcongr)) (max_le_max ?_ ?_) <;>
    (split_ifs; exacts [le_rfl, by gcongr])

/-- Antitonicity of `epsSigma` in `δ` for `d₁, d₂ ∈ (0, 1]` and `1 ≤ ℓ`. -/
theorem epsSigma_le_of_delta_le {n m ℓ nr : ℕ} {cN cF cW εmax d₁ d₂ : ℝ}
    (hℓ : 1 ≤ ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) (Y : Matrix (Fin n) (Fin ℓ) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (hεmax : 0 ≤ εmax)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ 1) :
    epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax d₂ ≤
      epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax d₁ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd2_pos : 0 < d₂ := hd1.trans_le hd12
  have hCD_le := epsCD_le_of_delta_le (nr := nr) (cN := cN) (cF := cF) (cW := cW)
    (d₁ := d₁ / 4) (d₂ := d₂ / 4) hℓ A B M1 L1 U Y Z C D hεmax
    (div_pos hd1 (by norm_num)) (by linarith) (by linarith)
  have hCD_nn := epsCD_nonneg nr cN cF cW A B M1 L1 U Y Z C D εmax (d₂ / 4)
  have hDD_le := epsDD_le_of_delta_le (nr := nr) (cF := cF) (d₁ := d₁ / 4) (d₂ := d₂ / 4) D hεmax
    (div_pos hd1 (by norm_num)) (by linarith) (by linarith)
  have hDD_nn := epsDD_nonneg (nr := nr) (cF := cF) (δ := d₂ / 4) D hεmax
    (div_pos hd2_pos (by norm_num)) (by linarith)
  have hlamMin : 0 ≤ (D * Dᵀ).lambdaMin := (posSemidef_mul_transpose_self D).lambdaMin_nonneg
  rw [epsSigma_def, epsSigma_def]; dsimp only
  refine max_le_max (max_le_max (by gcongr) (by gcongr)) (max_le_max ?_ (by gcongr))
  split_ifs
  · exact le_rfl
  · gcongr

/-- Strict monotonicity of `etaMax` from `εmax / 2` to `εmax`. -/
theorem etaMax_half_lt {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ}
    (hUnitZ : IsUnit (Z * Zᵀ)) (hUnitD : IsUnit (D * Dᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    etaMax A B M1 L1 U Y Z C D (εmax / 2) < etaMax A B M1 L1 U Y Z C D εmax := by
  set RD1 := etaCDMax A B M1 L1 U Y Z D (εmax / 2)
  set RD2 := etaCDMax A B M1 L1 U Y Z D εmax
  have hRD1_pos : 0 < RD1 := etaCDMax_pos A B M1 L1 U D hUnitZ (half_pos hεmax)
  have hRD_lt : RD1 < RD2 := etaCDMax_half_lt A B M1 L1 U D hUnitZ hεmax
  rw [etaMax_def, etaMax_def]; dsimp only
  refine lt_min ((min_le_left _ _).trans_lt (by nlinarith))
    (lt_min ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt ?_))
      (lt_min ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
          ((min_le_left _ _).trans_lt (by nlinarith))))
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
          ((min_le_right _ _).trans_lt ?_)))))
  · by_cases hC0 : C = 0 <;> simp only [hC0, ↓reduceIte]
    · nlinarith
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
      nlinarith
  · by_cases hmin : 0 < (D * Dᵀ).lambdaMin <;> simp only [hmin, ↓reduceIte]
    · exact div_lt_div_of_pos_right (by linarith) hmin
    · nlinarith

/-! ### 2. Zero-Safe Stage-2 Tail Functions and Unified Probabilistic Bounds -/

section ZeroSafeStage2Tails

/-- Zero-guarded Stage-2 Matrix Bernstein tail `η_{D,0}(ε)` returning `0` when `cF = 0`. -/
def etaDZero (n ℓ nr : ℕ) (cF ε : ℝ) : ℝ :=
  if cF = 0 then 0 else etaD n ℓ nr cF ε

theorem etaDZero_def (n ℓ nr : ℕ) (cF ε : ℝ) :
    etaDZero n ℓ nr cF ε = if cF = 0 then 0 else etaD n ℓ nr cF ε := by rfl

theorem etaDZero_nonneg (n ℓ nr : ℕ) (cF ε : ℝ) : 0 ≤ etaDZero n ℓ nr cF ε := by
  rw [etaDZero_def]; split_ifs; exacts [le_rfl, etaD_nonneg n ℓ nr cF ε]

theorem antitoneOn_etaDZero (n ℓ nr : ℕ) (cF : ℝ) :
    AntitoneOn (etaDZero n ℓ nr cF) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [etaDZero_def, etaDZero_def]; split_ifs
  · exact le_rfl
  · exact antitoneOn_etaD n ℓ nr cF hu hv huv

/-- Zero-guarded Stage-2 cross-moment Matrix Bernstein tail `η_{L,0}(ε)` returning `0` when
`cW = 0`. -/
def etaLZero (n m ℓ nr : ℕ) (cW ε : ℝ) : ℝ :=
  if cW = 0 then 0 else etaL n m ℓ nr cW ε

theorem etaLZero_def (n m ℓ nr : ℕ) (cW ε : ℝ) :
    etaLZero n m ℓ nr cW ε = if cW = 0 then 0 else etaL n m ℓ nr cW ε := by rfl

theorem etaLZero_nonneg (n m ℓ nr : ℕ) (cW ε : ℝ) : 0 ≤ etaLZero n m ℓ nr cW ε := by
  rw [etaLZero_def]; split_ifs; exacts [le_rfl, etaL_nonneg n m ℓ nr cW ε]

theorem antitoneOn_etaLZero (n m ℓ nr : ℕ) (cW : ℝ) :
    AntitoneOn (etaLZero n m ℓ nr cW) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [etaLZero_def, etaLZero_def]; split_ifs
  · exact le_rfl
  · exact antitoneOn_etaL n m ℓ nr cW hu hv huv

/-- Zero-guarded Stage-1 nominal tail `δ_{AB,0}(ε, ε_max)` returning `0` when `cN = 0`. -/
def deltaABZero {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  if cN = 0 then 0 else deltaABCase nr cN Y Z ε εmax

theorem deltaABZero_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    deltaABZero nr cN Y Z ε εmax =
      if cN = 0 then 0 else deltaABCase nr cN Y Z ε εmax := by rfl

theorem deltaABZero_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    0 ≤ deltaABZero nr cN Y Z ε εmax := by
  rw [deltaABZero_def]; split_ifs; exacts [le_rfl, deltaABCase_nonneg nr cN Y Z ε εmax]

theorem antitoneOn_deltaABZero {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ deltaABZero nr cN Y Z ε εmax)
      {ε | 0 ≤ ε ∧ ε ≤ (3 / 4 : ℝ) * εmax ^ 2 ∧
        (Y ≠ 0 →
          ε ≤ (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))} := by
  intro u hu v hv huv; dsimp only
  rw [deltaABZero_def, deltaABZero_def]; split_ifs
  · exact le_rfl
  · exact antitoneOn_deltaABCase nr cN Y Z hεmax hu hv huv

/-- Zero-guarded `η_{AM,0}` combining `etaDZero` and `deltaABZero`. -/
def etaAMZero {n m ℓ : ℕ} (nr : ℕ) (cN cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  let δ := fun w ↦ deltaABZero nr cN Y Z w εmax
  (if M1 = 0 then 0 else etaA_of δ A (ε / (3 * ‖M1‖))) +
    (if A = 0 then 0 else etaDZero n ℓ nr cF (ε / (6 * ‖A‖ ^ 2))) +
    etaA_of δ A (Real.sqrt (ε / 3)) + etaDZero n ℓ nr cF (Real.sqrt (ε / 3))

theorem etaAMZero_def {n m ℓ : ℕ} (nr : ℕ) (cN cF : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) :
    etaAMZero nr cN cF A M1 Y Z ε εmax =
      let δ := fun w ↦ deltaABZero nr cN Y Z w εmax
      (if M1 = 0 then 0 else etaA_of δ A (ε / (3 * ‖M1‖))) +
        (if A = 0 then 0 else etaDZero n ℓ nr cF (ε / (6 * ‖A‖ ^ 2))) +
        etaA_of δ A (Real.sqrt (ε / 3)) + etaDZero n ℓ nr cF (Real.sqrt (ε / 3)) := by rfl

/-- Zero-guarded `η_{KL,0}` combining `etaLZero` and `deltaABZero`. -/
def etaKLZero {n m ℓ : ℕ} (nr : ℕ) (cN cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  let δ := fun w ↦ deltaABZero nr cN Y Z w εmax
  (if L1 = 0 then 0 else etaAB_of δ A B (ε / (3 * ‖L1‖))) +
    (if A = 0 ∨ B = 0 then 0 else etaLZero n m ℓ nr cW (ε / (3 * ‖A‖ * ‖B‖))) +
    etaAB_of δ A B (Real.sqrt (ε / 3)) + etaLZero n m ℓ nr cW (Real.sqrt (ε / 3))

theorem etaKLZero_def {n m ℓ : ℕ} (nr : ℕ) (cN cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) :
    etaKLZero nr cN cW A B L1 Y Z ε εmax =
      let δ := fun w ↦ deltaABZero nr cN Y Z w εmax
      (if L1 = 0 then 0 else etaAB_of δ A B (ε / (3 * ‖L1‖))) +
        (if A = 0 ∨ B = 0 then 0 else etaLZero n m ℓ nr cW (ε / (3 * ‖A‖ * ‖B‖))) +
        etaAB_of δ A B (Real.sqrt (ε / 3)) + etaLZero n m ℓ nr cW (Real.sqrt (ε / 3)) := by rfl

/-- Zero-guarded Stage-2 `C`-tail `η_{C,0}(ε, ε_max)` handling all `(cN, cF, cW) = 0 vs > 0`
regimes uniformly. -/
def etaCZero {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  etaDZero n ℓ nr cF (ε / 5) + etaAMZero nr cN cF A M1 Y Z (ε / 5) εmax +
    2 * etaKLZero nr cN cW A B L1 Y Z (ε / 5) εmax +
    if U = 0 then 0 else etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B (ε / (5 * ‖U‖))

theorem etaCZero_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) :
    etaCZero nr cN cF cW A B M1 L1 U Y Z ε εmax =
      etaDZero n ℓ nr cF (ε / 5) + etaAMZero nr cN cF A M1 Y Z (ε / 5) εmax +
        2 * etaKLZero nr cN cW A B L1 Y Z (ε / 5) εmax +
        if U = 0 then 0 else etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B (ε / (5 * ‖U‖)) := by
  rfl

/-- Zero-guarded Stage-2 cross-Gram tail `η_{CD,0}(ε, ε_max)`. -/
def etaCDZero {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaCZero nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (ε / 3)) εmax +
    etaDZero n ℓ nr cF (Real.sqrt (ε / 3)) +
    (if D = 0 then 0 else etaCZero nr cN cF cW A B M1 L1 U Y Z (ε / (3 * ‖D‖)) εmax) +
    (if C = 0 then 0 else etaDZero n ℓ nr cF (ε / (3 * ‖C‖)))

theorem etaCDZero_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaCDZero nr cN cF cW A B M1 L1 U Y Z C D ε εmax =
      etaCZero nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (ε / 3)) εmax +
        etaDZero n ℓ nr cF (Real.sqrt (ε / 3)) +
        (if D = 0 then 0 else etaCZero nr cN cF cW A B M1 L1 U Y Z (ε / (3 * ‖D‖)) εmax) +
        (if C = 0 then 0 else etaDZero n ℓ nr cF (ε / (3 * ‖C‖))) := by rfl

/-- Zero-guarded Stage-2 Gram-pseudoinverse tail `η_{DD,0}(ε, ε_max)`. -/
def etaDDZero {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  gramDeltaInv D (etaDZero n ℓ nr cF) ε εmax

theorem etaDDZero_def {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaDDZero nr cF D ε εmax = gramDeltaInv D (etaDZero n ℓ nr cF) ε εmax := by rfl

/-- Zero-guarded Stage-2 least-squares tail `η_{Σ,0}(ε, ε_max)` handling all `(cN, cF, cW) = 0`
vs `> 0` regimes uniformly. -/
def etaSigmaZero {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) : ℝ :=
  etaCDZero nr cN cF cW A B M1 L1 U Y Z C D ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) εmax +
    etaCDZero nr cN cF cW A B M1 L1 U Y Z C D (Real.sqrt (ε / 3)) εmax +
    (if C = 0 then 0
      else etaDDZero nr cF D (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) +
    etaDDZero nr cF D (Real.sqrt (ε / 3)) εmax

theorem etaSigmaZero_def {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    etaSigmaZero nr cN cF cW A B M1 L1 U Y Z C D ε εmax =
      etaCDZero nr cN cF cW A B M1 L1 U Y Z C D ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) εmax +
        etaCDZero nr cN cF cW A B M1 L1 U Y Z C D (Real.sqrt (ε / 3)) εmax +
        (if C = 0 then 0
          else etaDDZero nr cF D
            (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) +
        etaDDZero nr cF D (Real.sqrt (ε / 3)) εmax := by rfl

theorem etaCZero_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    0 ≤ etaCZero nr cN cF cW A B M1 L1 U Y Z ε εmax := by
  have hd : ∀ u, 0 ≤ deltaABZero nr cN Y Z u εmax := fun u ↦ deltaABZero_nonneg nr cN Y Z u εmax
  have hA : ∀ u, 0 ≤ etaA_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A u := fun u ↦ by
    rw [etaA_of_def]; split_ifs <;> linarith [hd (Real.sqrt u / 2), hd (u / (8 * ‖A‖))]
  have hB : ∀ u, 0 ≤ etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B u := fun u ↦ by
    rw [etaB_of_def]; split_ifs <;> linarith [hd (Real.sqrt u / 2), hd (u / (8 * ‖B‖))]
  have hAB : ∀ u, 0 ≤ etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B u := fun u ↦ by
    rw [etaAB_of_def]
    have h1 := hd (Real.sqrt (u / 3))
    have h2 : 0 ≤ if B = 0 then 0 else deltaABZero nr cN Y Z (u / (3 * ‖B‖)) εmax := by
      split_ifs; exacts [le_rfl, hd _]
    have h3 : 0 ≤ if A = 0 then 0 else deltaABZero nr cN Y Z (u / (3 * ‖A‖)) εmax := by
      split_ifs; exacts [le_rfl, hd _]
    linarith
  have hAM : 0 ≤ etaAMZero nr cN cF A M1 Y Z (ε / 5) εmax := by
    rw [etaAMZero_def]; dsimp only
    have h1 : 0 ≤ if M1 = 0 then 0 else
        etaA_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A ((ε / 5) / (3 * ‖M1‖)) := by
      split_ifs; exacts [le_rfl, hA _]
    have h2 : 0 ≤ if A = 0 then 0 else etaDZero n ℓ nr cF ((ε / 5) / (6 * ‖A‖ ^ 2)) := by
      split_ifs; exacts [le_rfl, etaDZero_nonneg _ _ _ _ _]
    linarith [hA (Real.sqrt ((ε / 5) / 3)), etaDZero_nonneg n ℓ nr cF (Real.sqrt ((ε / 5) / 3))]
  have hKL : 0 ≤ etaKLZero nr cN cW A B L1 Y Z (ε / 5) εmax := by
    rw [etaKLZero_def]; dsimp only
    have h1 : 0 ≤ if L1 = 0 then 0 else
        etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B ((ε / 5) / (3 * ‖L1‖)) := by
      split_ifs; exacts [le_rfl, hAB _]
    have h2 : 0 ≤ if A = 0 ∨ B = 0 then 0 else
        etaLZero n m ℓ nr cW ((ε / 5) / (3 * ‖A‖ * ‖B‖)) := by
      split_ifs; exacts [le_rfl, etaLZero_nonneg _ _ _ _ _ _]
    linarith [hAB (Real.sqrt ((ε / 5) / 3)), etaLZero_nonneg n m ℓ nr cW (Real.sqrt ((ε / 5) / 3))]
  have hU : 0 ≤ if U = 0 then 0 else
      etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B (ε / (5 * ‖U‖)) := by
    split_ifs; exacts [le_rfl, hB _]
  rw [etaCZero_def]; linarith [etaDZero_nonneg n ℓ nr cF (ε / 5)]

theorem etaDDZero_nonneg {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    0 ≤ etaDDZero nr cF D ε εmax :=
  gramDeltaInv_nonneg D (etaDZero_nonneg n ℓ nr cF) ε εmax

theorem antitoneOn_etaDDZero {n m ℓ : ℕ} (nr : ℕ) (cF : ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ etaDDZero nr cF D ε εmax) (Set.Icc 0 (εmax / 2)) :=
  antitoneOn_gramDeltaInv D (antitoneOn_etaDZero n ℓ nr cF) hεmax

private lemma ae_empReducedSecondMoment_eq_of_cF_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    (hcF0 : constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ℓ,
      empReducedSecondMoment
        (fun (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω) t =
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t := by
  let x_emp := fun ω (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω
  let L1 : (Fin n × Fin n → ℝ) →L[ℝ] (LowerTriIdx n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ P1 n *ᵥ v, map_add' := mulVec_add (P1 n),
        map_smul' := mulVec_smul (P1 n) }
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ∀ t ≤ ℓ,
      P1 n *ᵥ vect (outerMat (x_emp ω k t) (x_emp ω k t)) =
        nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t := by
    rw [ae_all_iff]; intro k
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω t ht
    have hle0 : eucNorm (Matrix.vec (outerMat (x_emp ω k t) (x_emp ω k t) -
        ∫ ω', outerMat (x_emp ω' k t) (x_emp ω' k t) ∂μ)) ≤ 0 := by
      simpa only [hcF0] using (hω.1 t ht).2.2.2.2
    have h0 : eucNorm (P1 n *ᵥ Matrix.vec (outerMat (x_emp ω k t) (x_emp ω k t) -
        ∫ ω', outerMat (x_emp ω' k t) (x_emp ω' k t) ∂μ)) ≤ 0 :=
      (eucNorm_P1_mulVec_le _).trans hle0
    have hsq0 : ∑ p : LowerTriIdx n,
        ((P1 n *ᵥ Matrix.vec (outerMat (x_emp ω k t) (x_emp ω k t) -
          ∫ ω', outerMat (x_emp ω' k t) (x_emp ω' k t) ∂μ)) p) ^ 2 = 0 := by
      rw [← eucNorm_sq, le_antisymm h0 (eucNorm_nonneg _), zero_pow two_ne_zero]
    have hint_outer : Integrable (fun ω' ↦ vect (outerMat (x_emp ω' k t)
        (x_emp ω' k t))) μ := by
      have hxt_meas : AEMeasurable (fun ω' ↦ x_emp ω' k t) μ :=
        (h1.integrable_state k ht).aemeasurable
      have hc : Continuous fun v : Fin n → ℝ ↦ vect (outerMat v v) :=
        continuous_pi fun ⟨a, b⟩ ↦ (continuous_apply b).mul (continuous_apply a)
      refine integrable_of_ae_eucNorm_le
        (C := constCM A B ℓ cX cU cAbar cBbar ^ 2)
        (hc.measurable.comp_aemeasurable hxt_meas) ?_
      filter_upwards [hdev.lemma1_ae h1 h2 k] with ω' hω'
      rw [eucNorm_vec_outerMat, ← sq]
      exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω'.1 t ht).1 2
    have hcomm : P1 n *ᵥ ∫ ω', vect (outerMat (x_emp ω' k t) (x_emp ω' k t)) ∂μ =
        nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t := by
      change L1 (∫ ω', vect (outerMat (x_emp ω' k t) (x_emp ω' k t)) ∂μ) = _
      rw [← L1.integral_comp_comm hint_outer]; exact h1.expected_reducedSecondMoment k ht
    ext p
    have hp := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsq0 p (Finset.mem_univ p))
    rw [Matrix.vec_sub, vec_integral, mulVec_sub, Pi.sub_apply, hcomm] at hp
    exact sub_eq_zero.mp hp
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hall] with ω hω t ht
  ext p
  have havg := congrFun (empReducedSecondMoment_eq_avg (x_emp ω) t) p
  rw [havg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [fun k : Fin nr ↦ congrFun (hω k t ht) p]
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hnr_ne]

private lemma ae_empCrossW_eq_of_cW_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    (hcW0 : constCW A B ℓ cX cU cAbar cBbar cμ cν = 0) :
    ∀ᵐ ω ∂μ, ∀ t < ℓ,
      empCrossW (fun (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω) ν t =
        nominalCrossW A B μ₀ ν t ∧
      empCrossW' (fun (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω) ν t =
        nominalCrossW' A B μ₀ ν t := by
  let x_emp := fun ω (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ∀ t < ℓ,
      vect (outerMat (x_emp ω k t) (ν t)) = nominalCrossW A B μ₀ ν t := by
    rw [ae_all_iff]; intro k
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω t ht
    have hcν_nn : 0 ≤ cν := by
      obtain ⟨ω₀, hω₀⟩ := (hdev.inputDev_bdd ⟨0, by omega⟩ t ht).exists
      exact (eucNorm_nonneg _).trans hω₀
    have hν_bdd : eucNorm (ν t) ≤ cU := by
      rw [← h1.input_mean k t ht]; exact eucNorm_integral_le (h2.input_bdd k t ht)
    have hcM_nn : 0 ≤ constCM A B ℓ cX cU cAbar cBbar :=
      (eucNorm_nonneg _).trans (hω.1 t ht.le).1
    have heuc : eucNorm (vect (outerMat (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) (ν t))) ≤ 0 := by
      rw [eucNorm_vec_outerMat]
      calc eucNorm (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) * eucNorm (ν t)
          ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν * cU :=
            mul_le_mul (hω.1 t ht.le).2.1 hν_bdd (eucNorm_nonneg _)
              ((eucNorm_nonneg _).trans (hω.1 t ht.le).2.1)
        _ ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν * cU +
              constCM A B ℓ cX cU cAbar cBbar * cν :=
            le_add_of_nonneg_right (mul_nonneg hcM_nn hcν_nn)
        _ = 0 := by rw [← constCW_def, hcW0]
    have hsq0 : ∑ q : Fin m × Fin n,
        (vect (outerMat (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) (ν t)) q) ^ 2 = 0 := by
      rw [← eucNorm_sq, le_antisymm heuc (eucNorm_nonneg _), zero_pow two_ne_zero]
    ext ⟨a, b⟩
    have h0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsq0 (a, b) (Finset.mem_univ _))
    simp only [Matrix.vec, outerMat_apply, Pi.sub_apply, nominalCrossW_def] at h0 ⊢
    rw [sub_mul] at h0
    exact sub_eq_zero.mp h0
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hall] with ω hω t ht
  have hW : empCrossW (x_emp ω) ν t = nominalCrossW A B μ₀ ν t := by
    ext ⟨a, b⟩
    have havg := congrFun (empCrossW_eq_vect_outerMat (x_emp ω) ν t) (a, b)
    have hsum : ∑ k : Fin nr, x_emp ω k t b * ν t a =
        ∑ _k : Fin nr, nominalCrossW A B μ₀ ν t (a, b) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simpa only [Matrix.vec, outerMat_apply] using congrFun (hω k t ht) (a, b)
    rw [havg]
    simp only [Matrix.vec, outerMat_apply, empMean_apply]
    rw [mul_assoc, Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hnr_ne]
  refine ⟨hW, ?_⟩
  ext ⟨b, a⟩
  have h1' := congrFun hW (a, b)
  simp only [empCrossW_eq_vect_outerMat, empCrossW'_eq_vect_outerMat, nominalCrossW_def,
    nominalCrossW'_def, Matrix.vec, outerMat_apply] at h1' ⊢
  linarith [show empMean (x_emp ω) t b * ν t a = ν t a * empMean (x_emp ω) t b by ring,
    show firstMomentTrajectory A B μ₀ ν t b * ν t a =
      ν t a * firstMomentTrajectory A B μ₀ ν t b by ring]

private lemma ae_empDesignY_Z_eq_of_cN_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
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
    (hcN0 : constCN A B ℓ cX cU cAbar cBbar cμ cν = 0) :
    ∀ᵐ ω ∂μ,
      let x_emp := fun (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω
      empDesignY (ℓ := ℓ) x_emp = nominalDesignY A B μ₀ ν ℓ ∧
      empDesignZ (ℓ := ℓ) x_emp ν = nominalDesignZ A B μ₀ ν ℓ ∧
      malsEstAB (empDesignY (ℓ := ℓ) x_emp) (empDesignZ (ℓ :=
        ℓ) x_emp ν) = Matrix.fromCols A B := by
  let x_emp := fun ω (k : Fin nr) s ↦ multiRolloutState A B Abar Bbar x₀ u k s ω
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ∀ t ≤ ℓ, x_emp ω k t = nominalMeanTraj A B μ₀ ν t := by
    rw [ae_all_iff]; intro k
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω t ht
    have hle0 : eucNorm (x_emp ω k t - nominalMeanTraj A B μ₀ ν t) ≤ 0 := by
      simpa only [hcN0] using (hω.1 t ht).2.1
    have hsq0 : ∑ i : Fin n, (x_emp ω k t i - nominalMeanTraj A B μ₀ ν t i) ^ 2 = 0 := by
      change ∑ i : Fin n, ((x_emp ω k t - nominalMeanTraj A B μ₀ ν t) i) ^ 2 = 0
      rw [← eucNorm_sq, le_antisymm hle0 (eucNorm_nonneg _), zero_pow two_ne_zero]
    ext i
    linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsq0 i (Finset.mem_univ i))]
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hall] with ω hω
  have hY : empDesignY (ℓ := ℓ) (x_emp ω) = nominalDesignY A B μ₀ ν ℓ := by
    ext i j; simp only [empDesignY_def, nominalDesignY_def, designY_apply, empMean_apply]
    simp_rw [hω _ _ (Nat.succ_le_of_lt j.rev.isLt)]; simp [hnr_ne]
  have hZ : empDesignZ (ℓ := ℓ) (x_emp ω) ν = nominalDesignZ A B μ₀ ν ℓ := by
    ext (i | i) j
    · simp only [empDesignZ_def, nominalDesignZ_def, designZ_inl_apply, empMean_apply]
      simp_rw [hω _ _ j.rev.isLt.le]; simp [hnr_ne]
    · simp [empDesignZ_def, nominalDesignZ_def]
  have hdet : IsUnit (nominalDesignZ A B μ₀ ν ℓ * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit_ZZT
  have hAB : malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) =
      Matrix.fromCols A B := by
    rw [hY, hZ, malsEstAB_def, h1.isUnit_ZZT.pinv_eq_inv,
      nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ,
      Matrix.mul_assoc (Matrix.fromCols A B), Matrix.mul_assoc (Matrix.fromCols A B),
      (nominalDesignZ A B μ₀ ν ℓ * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).mul_nonsing_inv hdet,
      Matrix.mul_one]
  exact ⟨hY, hZ, hAB⟩

/-- Zero-safe Stage-2 `D`-concentration bound (`etaDZero`). -/
theorem lemma7_bounded_D_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
        nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤
      etaDZero n ℓ nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ε := by
  intro x_emp
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
  rw [etaDZero_def]; split_ifs with hcF0
  · have hae : ∀ᵐ ω ∂μ, empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar =
        nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ := by
      filter_upwards [ae_empReducedSecondMoment_eq_of_cF_zero hnr h1 h2 hdev hcF0] with ω hω
      ext (p | q) j
      · simp only [empDesignD_def, nominalDesignD_def, designD_inl_apply]
        exact congrFun (hω j.rev.1 j.rev.isLt.le) p
      · simp [empDesignD_def, nominalDesignD_def]
    have hnull : μ {ω | ε ≤ ‖empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
        nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} = 0 := by
      rw [ae_iff] at hae; refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro heq; simp [heq, not_le.mpr hε] at hω
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  · exact lemma7_bounded_D hnr h1 h2 hdev hε

/-- Zero-safe Stage-2 `M₂`-concentration bound (`etaDZero`). -/
theorem lemma7_bounded_M2_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let M2hat := fun ω ↦ Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      empReducedSecondMoment (x_emp ω) (j.rev.1 + 1) p
    let M2 := Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (j.rev.1 + 1) p
    μ.real {ω | ε ≤ ‖M2hat ω - M2‖} ≤
      etaDZero n ℓ nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ε := by
  intro x_emp M2hat M2
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
  rw [etaDZero_def]; split_ifs with hcF0
  · have hae : ∀ᵐ ω ∂μ, M2hat ω = M2 := by
      filter_upwards [ae_empReducedSecondMoment_eq_of_cF_zero hnr h1 h2 hdev hcF0] with ω hω
      ext p j
      exact congrFun (hω (j.rev.1 + 1) (Nat.succ_le_of_lt j.rev.isLt)) p
    have hnull : μ {ω | ε ≤ ‖M2hat ω - M2‖} = 0 := by
      rw [ae_iff] at hae; refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro heq; simp [heq, not_le.mpr hε] at hω
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  · exact lemma7_bounded_M2 hnr h1 h2 hdev hε

/-- Zero-safe Stage-2 `L₁`-concentration bound (`etaLZero`). -/
theorem lemma7_bounded_L1_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let L1hat := fun ω ↦ Matrix.of fun (q : Fin m × Fin n) (j : Fin ℓ) ↦
      empCrossW (x_emp ω) ν j.rev.1 q
    μ.real {ω | ε ≤ ‖L1hat ω - nominalBlockL1 A B μ₀ ν ℓ‖} ≤
      etaLZero n m ℓ nr (constCW A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro x_emp L1hat
  set cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
  rw [etaLZero_def]; split_ifs with hcW0
  · have hae : ∀ᵐ ω ∂μ, L1hat ω = nominalBlockL1 A B μ₀ ν ℓ := by
      filter_upwards [ae_empCrossW_eq_of_cW_zero hnr h1 h2 hdev hcW0] with ω hω
      ext q j
      rw [nominalBlockL1_def]
      exact congrFun (hω j.rev.1 j.rev.isLt).1 q
    have hnull : μ {ω | ε ≤ ‖L1hat ω - nominalBlockL1 A B μ₀ ν ℓ‖} = 0 := by
      rw [ae_iff] at hae; refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro heq; simp [heq, not_le.mpr hε] at hω
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  · exact lemma7_bounded_L1 hnr h1 h2 hdev hε

/-- Zero-safe Stage-1 nominal concentration bound (`deltaABZero`). -/
theorem hatAB_prob_le_deltaABZero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
      deltaABZero nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) Y Z ε εmax := by
  intro x_emp Y Z
  set cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
  rw [deltaABZero_def]; split_ifs with hcN0
  · have hae : ∀ᵐ ω ∂μ,
        malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) =
          Matrix.fromCols A B := by
      filter_upwards [ae_empDesignY_Z_eq_of_cN_zero hnr h1 h2 hdev hcN0] with ω hω
      exact hω.2.2
    have hnull : μ {ω | ε ≤
        ‖malsEstAB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν) -
          Matrix.fromCols A B‖} = 0 := by
      rw [ae_iff] at hae; refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro heq; simp [heq, not_le.mpr hε] at hω
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  · exact hatAB_prob_le_deltaABCase hnr h1 h2 hdev hεmax hε hε_lt

/-- Zero-safe Stage-2 `C`-concentration bound (`etaCZero`) handling all `(cN, cF, cW) = 0 vs > 0`
regimes uniformly. -/
theorem lemma7_C_prob_le_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
      etaCZero nr cN cF cW A B M1 L1 U Y Z ε εmax := by
  intro x_emp M1 L1 U Y Z cN cF cW
  set R := deltaABMax Y Z εmax
  have hR : 0 < R := deltaABMax_pos (Y := Y) h1.isUnit_ZZT hεmax
  set Ahat := fun ω ↦
    malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν)
  set Bhat := fun ω ↦
    malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν)
  have hAB' : ∀ v, 0 < v → v < R →
      μ.real {ω | v ≤ ‖Matrix.fromCols (Ahat ω) (Bhat ω) - Matrix.fromCols A B‖} ≤
        deltaABZero nr cN Y Z v εmax := by
    intro v hv hv_lt
    dsimp only [Ahat, Bhat]
    simp_rw [fromCols_malsEstA_malsEstB]
    exact hatAB_prob_le_deltaABZero hnr h1 h2 hdev hεmax hv hv_lt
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
  have hM1_prob : ∀ v > 0, μ.real {ω | v ≤ ‖M1hat ω - M1‖} ≤ etaDZero n ℓ nr cF v := by
    intro v hv
    have hD := lemma7_bounded_D_zero hnr h1 h2 hdev hv
    have hnorm (ω : Ω) : ‖M1hat ω - M1‖ =
        ‖empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
          nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖ := by
      have hDec : empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
          nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
          Matrix.fromRows (M1hat ω - M1) (0 : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) := by
        ext (p | q) j <;> simp [empDesignD_def, nominalDesignD_def, M1hat, M1, nominalBlockM1_def]
      rw [hDec, l2_opNorm_fromRows_zero]
    simpa only [hnorm] using hD
  have hL1_prob : ∀ v > 0, μ.real {ω | v ≤ ‖L1hat ω - L1‖} ≤ etaLZero n m ℓ nr cW v :=
    fun v hv ↦ lemma7_bounded_L1_zero hnr h1 h2 hdev hv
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
  have hL2_prob : ∀ v > 0, μ.real {ω | v ≤ ‖L2hat ω - L2‖} ≤ etaLZero n m ℓ nr cW v := fun v hv ↦ by
    simpa only [hL2_sub_eq] using hL1_prob v hv
  rw [etaCMax_def] at hε_lt; dsimp only at hε_lt
  have hRAM : ε / 5 < min (3 * etaQuadMax A R ^ 2)
      (if M1 = 0 then 3 * etaQuadMax A R ^ 2 else 3 * ‖M1‖ * etaQuadMax A R) := by
    have := lt_of_lt_of_le hε_lt (min_le_left _ _); linarith
  have hRKL : ε / 5 < min (3 * etaABMax A B R ^ 2)
      (if L1 = 0 then 3 * etaABMax A B R ^ 2 else 3 * ‖L1‖ * etaABMax A B R) := by
    have := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have htM2 : μ.real {ω | ε / 5 ≤ ‖M2hat ω - M2‖} ≤ etaDZero n ℓ nr cF (ε / 5) :=
    lemma7_bounded_M2_zero hnr h1 h2 hdev (by positivity)
  have htAM : μ.real {ω | ε / 5 ≤ ‖tildeA (Ahat ω) * M1hat ω - tildeA A * M1‖} ≤
      etaAMZero nr cN cF A M1 Y Z (ε / 5) εmax := by
    have hA_sq_0 : 2 * ‖A‖ ^ 2 = 0 ↔ A = 0 := by simp [norm_eq_zero]
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ tildeA (Ahat ω)) (X := tildeA A)
      (Yhat := M1hat) (Y := M1)
      (δX := etaA_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A) (δY := etaDZero n ℓ nr cF)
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
    simp only [etaAMZero_def, hA_sq_0, show 3 * (2 * ‖A‖ ^ 2) = 6 * ‖A‖ ^ 2 by ring]
  have hAB_prod_zero : ‖A‖ * ‖B‖ = 0 ↔ A = 0 ∨ B = 0 := by simp [norm_eq_zero]
  have htKL1 : μ.real {ω | ε / 5 ≤ ‖K_BA (Ahat ω) (Bhat ω) * L1hat ω - K_BA A B * L1‖} ≤
      etaKLZero nr cN cW A B L1 Y Z (ε / 5) εmax := by
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ K_BA (Ahat ω) (Bhat ω))
      (X := K_BA A B) (Yhat := L1hat) (Y := L1)
      (δX := etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B) (δY := etaLZero n m ℓ nr cW)
      (l2_opNorm_K_BA_le A B)
      (fun h0 ↦ by rcases hAB_prod_zero.mp h0 with rfl | rfl <;> simp [K_BA_def])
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
    simp only [etaKLZero_def, hAB_prod_zero, mul_assoc]
  have htKL2 : μ.real {ω | ε / 5 ≤ ‖K_AB (Ahat ω) (Bhat ω) * L2hat ω - K_AB A B * L2‖} ≤
      etaKLZero nr cN cW A B L1 Y Z (ε / 5) εmax := by
    have h := prob_prod_matrix_sub_le (μ := μ) (Xhat := fun ω ↦ K_AB (Ahat ω) (Bhat ω))
      (X := K_AB A B) (Yhat := L2hat) (Y := L2)
      (δX := etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B) (δY := etaLZero n m ℓ nr cW)
      (l2_opNorm_K_AB_le A B)
      (fun h0 ↦ by rcases hAB_prod_zero.mp h0 with rfl | rfl <;> simp [K_AB_def])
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
    simp only [etaKLZero_def, hAB_prod_zero, hL2_zero_iff, hL2_eq_L1, mul_assoc]
  have htU : μ.real {ω | ε / 5 ≤ ‖(tildeB (Bhat ω) - tildeB B) * U‖} ≤
      (if U = 0 then 0 else etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B (ε / (5 * ‖U‖))) := by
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
        rw [ite_eq_right (fun h0 ↦ absurd h0 hU0)] at h
        rw [div_lt_iff₀ (by positivity)]; linarith
      exact (measureReal_mono hsubU (measure_ne_top μ _)).trans
        (prob_tildeB_sub_le hR (by positivity) hε_U hAB')
  have hunion := (measureReal_mono hsub5 (measure_ne_top μ _)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_union_le _ _)
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [etaCZero_def]; linarith

/-- Zero-safe Stage-2 cross-Gram concentration bound (`etaCDZero`). -/
theorem lemma8_deltaCD_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
      etaCDZero nr cN cF cW A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D ε εmax := by
  intro x_emp C D cN cF cW
  set RC := etaCMax A B
    (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
    (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
    (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax
  have hRC : 0 < RC := etaCMax_pos A B _ _ _ h1.isUnit_ZZT hεmax
  let Chat := fun ω ↦ empDesignC (ℓ := ℓ)
    (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
    (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
    (x_emp ω) ν Ubar
  let Dhat := fun ω ↦ empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar
  rw [etaCDMax_def] at hε_lt; dsimp only at hε_lt
  have hProb := prob_prod_matrix_sub_le (μ := μ)
    (Xhat := Chat) (X := C) (Yhat := fun ω ↦ (Dhat ω)ᵀ) (Y := Dᵀ)
    (δX := fun v ↦ etaCZero nr cN cF cW A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) v εmax)
    (δY := etaDZero n ℓ nr cF) (normX_ub := ‖C‖) le_rfl
    (fun h0 ↦ norm_eq_zero.mp h0) hε
    (fun v hv hcase ↦ lemma7_C_prob_le_zero hnr h1 h2 hdev hεmax hv (by
      rcases hcase with hle | ⟨hDT_0, rfl⟩
      · have hsq : ε / 3 < RC ^ 2 := by
          have := lt_of_lt_of_le hε_lt (min_le_left _ _); linarith
        exact hle.trans_lt ((Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hRC.le))
      · have hD0 : D ≠ 0 := fun h0 ↦ hDT_0 (by simp [h0])
        have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
        have h1 : ε < if D = 0 then 3 * RC ^ 2 else 3 * ‖D‖ * RC :=
          lt_of_lt_of_le hε_lt (min_le_right _ _)
        rw [ite_eq_right (fun h0 ↦ absurd h0 hD0)] at h1
        rw [l2_opNorm_transpose, div_lt_iff₀ (by positivity)]; linarith))
    (fun v hv _ ↦ by
      have hD := lemma7_bounded_D_zero hnr h1 h2 hdev hv
      have hnorm : ∀ ω, ‖(Dhat ω)ᵀ - Dᵀ‖ = ‖Dhat ω - D‖ := fun ω ↦ by
        rw [← Matrix.transpose_sub, l2_opNorm_transpose]
      simpa only [hnorm] using hD)
  refine hProb.trans_eq ?_
  have hD_eq : Dᵀ = 0 ↔ D = 0 := ⟨fun h ↦ by simpa using congrArg Matrix.transpose h,
    fun h ↦ by simp [h]⟩
  have hC_eq : ‖C‖ = 0 ↔ C = 0 := norm_eq_zero
  simp only [etaCDZero_def, hD_eq, hC_eq, l2_opNorm_transpose]; ring

/-- Zero-safe Stage-2 Gram-pseudoinverse concentration bound (`etaDDZero`). -/
theorem etaDDZero_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    {ε εmax : ℝ} (hε : 0 < ε) (hε_lt : ε < εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    μ.real {ω | ε ≤
        ‖(empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar *
            (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ).pinv - (D * Dᵀ)⁻¹‖} ≤
      etaDDZero nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        D ε εmax :=
  gram_pinv_sub_inv_prob_le h1.isUnit_DDT (etaDZero_nonneg n ℓ nr _)
    (fun _ hv ↦ lemma7_bounded_D_zero hnr h1 h2 hdev hv) hε hε_lt

private lemma etaCDZero_nonneg {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ) (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ) (ε εmax : ℝ) :
    0 ≤ etaCDZero nr cN cF cW A B M1 L1 U Y Z C D ε εmax := by
  rw [etaCDZero_def]
  have h1 := etaCZero_nonneg nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (ε / 3)) εmax
  have h2 := etaDZero_nonneg n ℓ nr cF (Real.sqrt (ε / 3))
  have h3 : 0 ≤ if D = 0 then 0 else
      etaCZero nr cN cF cW A B M1 L1 U Y Z (ε / (3 * ‖D‖)) εmax := by
    split_ifs; exacts [le_rfl, etaCZero_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _]
  have h4 : 0 ≤ if C = 0 then 0 else etaDZero n ℓ nr cF (ε / (3 * ‖C‖)) := by
    split_ifs; exacts [le_rfl, etaDZero_nonneg _ _ _ _ _]
  linarith

private lemma reindex_etaSigmaZero_domain {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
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
  · have h1 := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [hC0, ↓reduceIte] using h1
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

private lemma etaSigmaZero_prob_le_of_cF_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} (hnr : 1 ≤ nr)
    [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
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
    (hcF0 : constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' = 0)
    {ε εmax : ℝ} (hεmax : 0 < εmax) (hε : 0 < ε)
    (hCD_lt : (1 / 3 : ℝ) *
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMin * ε <
      etaCDMax A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax) :
    μ.real {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω))
          (empDesignZ (ℓ := ℓ) (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω))
          (empDesignZ (ℓ := ℓ) (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω) ν))
        (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ≤
      etaCDZero nr
        (constCN A B ℓ cX cU cAbar cBbar cμ cν)
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
        (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        ((1 / 3 : ℝ) * (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
          (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMin * ε) εmax := by
  let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
  have hD_ae : ∀ᵐ ω ∂μ, empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar = D := by
    filter_upwards [ae_empReducedSecondMoment_eq_of_cF_zero hnr h1 h2 hdev hcF0] with ω hω
    ext (p | q) j
    · simp only [empDesignD_def, D, nominalDesignD_def, designD_inl_apply]
      exact congrFun (hω j.rev.1 j.rev.isLt.le) p
    · simp [empDesignD_def, D, nominalDesignD_def]
  obtain ⟨_, hlamMin_pos, _⟩ := gram_posDef_and_eigen_pos h1.isUnit_DDT
  have hdet : IsUnit (D * Dᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit_DDT
  have hinv_norm : ‖(D * Dᵀ)⁻¹‖ = 1 / (D * Dᵀ).lambdaMin :=
    l2_opNorm_inv_eq_one_div_lambdaMin (posDef_mul_transpose_self_of_isUnit h1.isUnit_DDT)
  have hCD_eq : C = Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') * D :=
    nominalDesignC_eq_fromCols_mul_nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  have hsub : {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ)
      (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
      (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
      (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
      Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ⊆
    {ω | (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε ≤ ‖empDesignC (ℓ := ℓ)
      (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
      (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
      (x_emp ω) ν Ubar * (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar)ᵀ - C * Dᵀ‖} ∪
    {ω | empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar ≠ D} := by
    intro ω hω
    by_cases hDω : empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar = D
    · left
      change ε ≤ _ at hω; change (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε ≤ _
      set Chat := empDesignC (ℓ := ℓ)
        (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
        (x_emp ω) ν Ubar
      have hSig_eq : malsEstSigma Chat D -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') =
          (Chat * Dᵀ - C * Dᵀ) * (D * Dᵀ)⁻¹ := by
        have hΘ : Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') *
            (D * Dᵀ) * (D * Dᵀ)⁻¹ =
            Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') := by
          rw [Matrix.mul_assoc, (D * Dᵀ).mul_nonsing_inv hdet, Matrix.mul_one]
        rw [malsEstSigma_def, h1.isUnit_DDT.pinv_eq_inv, Matrix.sub_mul]
        nth_rw 1 [← hΘ]
        rw [← Matrix.mul_assoc _ D Dᵀ, ← hCD_eq]
      have hnorm : ε ≤ ‖Chat * Dᵀ - C * Dᵀ‖ / (D * Dᵀ).lambdaMin := by
        calc ε ≤ ‖malsEstSigma Chat D -
            Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ := by
              simpa only [hDω] using hω
          _ = ‖(Chat * Dᵀ - C * Dᵀ) * (D * Dᵀ)⁻¹‖ := by rw [hSig_eq]
          _ ≤ ‖Chat * Dᵀ - C * Dᵀ‖ * ‖(D * Dᵀ)⁻¹‖ := l2_opNorm_mul_le _ _
          _ = ‖Chat * Dᵀ - C * Dᵀ‖ / (D * Dᵀ).lambdaMin := by
            rw [hinv_norm, one_div, div_eq_mul_inv]
      have hle1 : (D * Dᵀ).lambdaMin * ε ≤ ‖Chat * Dᵀ - C * Dᵀ‖ :=
        mul_comm (D * Dᵀ).lambdaMin ε ▸ (le_div_iff₀ hlamMin_pos).mp hnorm
      rw [hDω]
      nlinarith [norm_nonneg (Chat * Dᵀ - C * Dᵀ)]
    · exact Or.inr hDω
  have h8 := lemma8_deltaCD_zero hnr h1 h2 hdev hεmax
    (by positivity : 0 < (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) hCD_lt
  have hD_null : μ.real {ω | empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar ≠ D} = 0 := by
    rw [Measure.real, ae_iff.mp hD_ae, ENNReal.toReal_zero]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (by linarith [h8, hD_null]))

/-- Zero-safe Stage-2 least-squares concentration bound (`etaSigmaZero`), handling all eight
`(cN, cF, cW) = 0 vs > 0` regimes uniformly. -/
theorem etaSigmaZero_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
      etaSigmaZero nr cN cF cW A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D ε εmax := by
  intro x_emp C D cN cF cW
  have h1_nn := etaCDZero_nonneg nr cN cF cW A B
    (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
    (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
    (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D
    ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * ε) εmax
  have h2_nn := etaCDZero_nonneg nr cN cF cW A B
    (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
    (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
    (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) C D (Real.sqrt (ε / 3)) εmax
  have h3_nn : 0 ≤ if C = 0 then 0 else etaDDZero nr cF D
      (ε / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax := by
    split_ifs; exacts [le_rfl, etaDDZero_nonneg _ _ _ _ _]
  have h4_nn := etaDDZero_nonneg nr cF D (Real.sqrt (ε / 3)) εmax
  by_cases hcF0 : cF = 0
  · by_cases hDne : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)
    · have : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) := hDne
      obtain ⟨_, hlamMin_pos, _⟩ := gram_posDef_and_eigen_pos h1.isUnit_DDT
      obtain ⟨_, _, hCD⟩ := reindex_etaSigmaZero_domain A B _ _ _ _ _ h1.isUnit_ZZT hεmax hε hε_lt
      have hprob := etaSigmaZero_prob_le_of_cF_zero hnr h1 h2 hdev hcF0 hεmax hε
        (hCD _ (by positivity) (le_max_left _ _))
      rw [etaSigmaZero_def]; exact hprob.trans (by linarith [h1_nn, h2_nn, h3_nn, h4_nn])
    · have hEmpty : IsEmpty (LowerTriIdx n ⊕ LowerTriIdx m) := not_nonempty_iff.mp hDne
      have hzero : ∀ ω, malsEstSigma (empDesignC (ℓ := ℓ)
          (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') = 0 := by
        intro ω; ext p j; exact False.elim (hEmpty.false (Sum.inl p))
      have hnull : {ω | ε ≤ ‖malsEstSigma (empDesignC (ℓ := ℓ)
          (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar) (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} = ∅ := by
        ext ω; simp [hzero ω, not_le.mpr hε]
      rw [hnull, measureReal_empty, etaSigmaZero_def]; linarith
  · obtain ⟨hsq, hL, hCD⟩ :=
      reindex_etaSigmaZero_domain A B _ _ _ _ _ h1.isUnit_ZZT hεmax hε hε_lt
    have hrestate := thm3_hatSigmaAB_bounded_restate_of hnr h1 h2 hdev
      (fun v _ ↦ etaCDZero_nonneg nr cN cF cW A B _ _ _ _ _ C D v εmax)
      hεmax hε hsq hL
      (fun v hv hv_le ↦ lemma8_deltaCD_zero hnr h1 h2 hdev hεmax hv (hCD v hv hv_le))
    refine hrestate.trans_eq ?_
    have hfn : etaD n ℓ nr cF = etaDZero n ℓ nr cF := by
      ext w; rw [etaDZero_def, ite_eq_right (fun h0 ↦ absurd h0 hcF0)]
    have hDD_eq : ∀ u, etaDD nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) u εmax =
        etaDDZero nr cF D u εmax := fun u ↦ by
      change etaDD nr cF D u εmax = etaDDZero nr cF D u εmax
      rw [etaDD_def, etaDDZero_def, gramDeltaInv_def, gramDeltaInv_def, hfn]
    simp only [etaSigma_of_def, etaSigmaZero_def, hDD_eq]; rfl

end ZeroSafeStage2Tails

end Papers.arxiv_2106_16078

end

end

