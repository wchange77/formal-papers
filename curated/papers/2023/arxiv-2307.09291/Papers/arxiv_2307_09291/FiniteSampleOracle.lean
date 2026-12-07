module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_09291.AlgorithmWCS
public import Papers.arxiv_2307_09291.PruningFDR

/-!
# Tie-Inclusive WCS Algorithm 1 and Decoupled Oracle Leave-One-Out Bounds

Foundation module for Theorem 3.1 (`\label{thm:calib_ite}`, Appendix C.1
`\label{app:thm_calib_ite}`) of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms:

1. **Tie-inclusive Algorithm 1 variants**: `wcsAlgTieFirstStepSet`, `wcsAlgTieHeteSet`,
   `wcsAlgTieHomoSet`, `wcsAlgTieDtmSet`, deterministic-to-random inclusions, weight scale
   invariance, and exact coincidence with `wcsAlg{Hete,Homo,Dtm}Set` under no score ties.
2. **Decoupled oracle leave-one-out coordinate bound**: `oracleLOOCountOff`, swap invariance,
   `integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep`,
   `map_and_indepFun_of_iIndepFun`, and summed leave-one-out first-step reductions
   (`sum_ite_tieInclusive_div_le`, `sum_ite_weighted_div_le_of_ae_ne`) together with pruning
   independence adapters (`indepFun_pruning_homo`, `indepFun_pruning_hete`).

See `Papers.arxiv_2307_09291.FiniteSampleFDR` for the finite-sample FDR control theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Tie-inclusive Algorithm 1 variants and coincidence under no ties -/

section TieInclusiveAlgorithm

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-- First-step WCS selection set using tie-inclusive conformal p-values
`tieInclusiveConformalPVal`. -/
noncomputable def wcsAlgTieFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) : Finset (Fin m) :=
  wcsFirstStepSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test)

theorem wcsAlgTieFirstStepSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgTieFirstStepSet q w V Z_cal X_test c_test =
      wcsFirstStepSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) :=
  rfl

/-- Heterogeneous WCS selection set using tie-inclusive conformal p-values. -/
noncomputable def wcsAlgTieHeteSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (ξ : Fin m → ℝ) : Finset (Fin m) :=
  wcsHeteSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test) ξ

theorem wcsAlgTieHeteSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ) :
    wcsAlgTieHeteSet q w V Z_cal X_test c_test ξ =
      wcsHeteSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) ξ :=
  rfl

/-- Homogeneous WCS selection set using tie-inclusive conformal p-values. -/
noncomputable def wcsAlgTieHomoSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (ξ₀ : ℝ) : Finset (Fin m) :=
  wcsHomoSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test) ξ₀

theorem wcsAlgTieHomoSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ) :
    wcsAlgTieHomoSet q w V Z_cal X_test c_test ξ₀ =
      wcsHomoSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) ξ₀ :=
  rfl

/-- Deterministic WCS selection set using tie-inclusive conformal p-values. -/
noncomputable def wcsAlgTieDtmSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) : Finset (Fin m) :=
  wcsDtmSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test)

theorem wcsAlgTieDtmSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgTieDtmSet q w V Z_cal X_test c_test =
      wcsDtmSet q (fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) :=
  rfl

theorem wcsAlgTieDtmSet_subset_wcsAlgTieHeteSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ≤ 1) :
    wcsAlgTieDtmSet q w V Z_cal X_test c_test ⊆
      wcsAlgTieHeteSet q w V Z_cal X_test c_test ξ :=
  wcsDtmSet_subset_wcsHeteSet _ _ _ hξ

theorem wcsAlgTieDtmSet_subset_wcsAlgTieHomoSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ≤ 1) :
    wcsAlgTieDtmSet q w V Z_cal X_test c_test ⊆
      wcsAlgTieHomoSet q w V Z_cal X_test c_test ξ₀ :=
  wcsDtmSet_subset_wcsHomoSet _ _ _ hξ₀

theorem wcsAlgTieHeteSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ) :
    wcsAlgTieHeteSet q (fun x ↦ c * w x) V Z_cal X_test c_test ξ =
      wcsAlgTieHeteSet q w V Z_cal X_test c_test ξ := by
  have hp : (fun j ↦ tieInclusiveConformalPVal (fun x ↦ c * w x) V Z_cal (X_test j) (c_test j)) =
      fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j) :=
    funext fun j ↦ tieInclusiveConformalPVal_const_mul hc w V Z_cal (X_test j) (c_test j)
  have hk : wcsLOOCount q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsLOOCount q w V Z_cal X_test c_test :=
    funext fun j ↦ wcsLOOCount_const_mul hc q w V Z_cal X_test c_test j
  rw [wcsAlgTieHeteSet_def, wcsAlgTieHeteSet_def, hp, hk]

theorem wcsAlgTieHomoSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ) :
    wcsAlgTieHomoSet q (fun x ↦ c * w x) V Z_cal X_test c_test ξ₀ =
      wcsAlgTieHomoSet q w V Z_cal X_test c_test ξ₀ := by
  rw [wcsAlgTieHomoSet_def, wcsAlgTieHomoSet_def, wcsHomoSet_def, wcsHomoSet_def]
  exact wcsAlgTieHeteSet_const_mul hc q w V Z_cal X_test c_test (fun _ ↦ ξ₀)

theorem wcsAlgTieDtmSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgTieDtmSet q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsAlgTieDtmSet q w V Z_cal X_test c_test := by
  rw [wcsAlgTieDtmSet_def, wcsAlgTieDtmSet_def, wcsDtmSet_def, wcsDtmSet_def]
  exact wcsAlgTieHomoSet_const_mul hc q w V Z_cal X_test c_test 1

theorem oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴)
    (hne : ∀ i : Fin n, V (Z_cal i).1 (Z_cal i).2 ≠ V Z_test.1 Z_test.2) :
    oracleWeightedConformalPVal w V Z_cal Z_test =
      oracleTieInclusiveConformalPVal w V Z_cal Z_test := by
  rw [oracleWeightedConformalPVal_def, oracleTieInclusiveConformalPVal_def,
    weightedConformalPVal_def, tieInclusiveConformalPVal_def]
  exact weightedPValFromScores_eq_tieInclusivePValFromScores_of_ne _ _ _ _ hne

theorem wcsAlgHeteSet_eq_wcsAlgTieHeteSet_of_ne (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ)
    (hne : ∀ (i : Fin n) (j : Fin m), V (Z_cal i).1 (Z_cal i).2 ≠ V (X_test j) (c_test j)) :
    wcsAlgHeteSet q w V Z_cal X_test c_test ξ =
      wcsAlgTieHeteSet q w V Z_cal X_test c_test ξ := by
  have hp : (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j)) =
      fun j ↦ tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j) := by
    ext j
    rw [weightedConformalPVal_def, tieInclusiveConformalPVal_def]
    exact weightedPValFromScores_eq_tieInclusivePValFromScores_of_ne _ _ _ _ fun i ↦ hne i j
  rw [wcsAlgHeteSet_def, wcsAlgTieHeteSet_def, hp]

theorem wcsAlgHomoSet_eq_wcsAlgTieHomoSet_of_ne (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ)
    (hne : ∀ (i : Fin n) (j : Fin m), V (Z_cal i).1 (Z_cal i).2 ≠ V (X_test j) (c_test j)) :
    wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ =
      wcsAlgTieHomoSet q w V Z_cal X_test c_test ξ₀ := by
  rw [wcsAlgHomoSet_def, wcsAlgTieHomoSet_def, wcsHomoSet_def, wcsHomoSet_def]
  exact wcsAlgHeteSet_eq_wcsAlgTieHeteSet_of_ne q w V Z_cal X_test c_test (fun _ ↦ ξ₀) hne

theorem wcsAlgDtmSet_eq_wcsAlgTieDtmSet_of_ne (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (hne : ∀ (i : Fin n) (j : Fin m), V (Z_cal i).1 (Z_cal i).2 ≠ V (X_test j) (c_test j)) :
    wcsAlgDtmSet q w V Z_cal X_test c_test =
      wcsAlgTieDtmSet q w V Z_cal X_test c_test := by
  rw [wcsAlgDtmSet_def, wcsAlgTieDtmSet_def, wcsDtmSet_def, wcsDtmSet_def]
  exact wcsAlgHomoSet_eq_wcsAlgTieHomoSet_of_ne q w V Z_cal X_test c_test 1 hne

end TieInclusiveAlgorithm

/-! ### Section 2: Decoupled oracle leave-one-out bound via weighted exchangeability -/

section OracleBound

variable {𝒳 𝒴 Ω : Type*}

/-- Decoupled oracle leave-one-out BH calibration count `|\bar{\mathcal{R}}_{j→0}|`, written
explicitly as a function of the calibration bag `(Z_cal, Z_j)` and the off-coordinate test
covariate-threshold pairs `{ (X_{n+ℓ}, c_{n+ℓ}) }_{ℓ ≠ j}`. -/
noncomputable def oracleLOOCountOff {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (j : Fin m)
    (Ztilde_off : {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) : ℕ :=
  oracleLOOCount q w V Z_cal Z_j
    (fun l ↦ if h : l = j then Z_j.1 else (Ztilde_off ⟨l, h⟩).1)
    (fun l ↦ if h : l = j then Z_j.2 else (Ztilde_off ⟨l, h⟩).2) j

theorem oracleLOOCountOff_def {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (j : Fin m)
    (Ztilde_off : {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :
    oracleLOOCountOff q w V Z_cal Z_j j Ztilde_off =
      oracleLOOCount q w V Z_cal Z_j
        (fun l ↦ if h : l = j then Z_j.1 else (Ztilde_off ⟨l, h⟩).1)
        (fun l ↦ if h : l = j then Z_j.2 else (Ztilde_off ⟨l, h⟩).2) j :=
  rfl

theorem oracleLOOCountOff_eq_oracleLOOCount {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleLOOCountOff q w V Z_cal Z_j j (fun ℓ ↦ (X_test ℓ.1, c_test ℓ.1)) =
      oracleLOOCount q w V Z_cal Z_j X_test c_test j := by
  rw [oracleLOOCountOff_def, oracleLOOCount_def, oracleLOOCount_def,
    oracleCalibBHSet_def, oracleCalibBHSet_def]
  congr 2
  ext l
  by_cases hl : l = j <;> simp [oracleAuxWeightedPValVec_def, hl]

theorem oracleLOOCountOff_comp_swap_eq {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) (j : Fin m)
    (Ztilde_off : {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :
    oracleLOOCountOff q w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) j Ztilde_off =
      oracleLOOCountOff q w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) j Ztilde_off := by
  rw [oracleLOOCountOff_def, oracleLOOCountOff_def, oracleLOOCount_def, oracleLOOCount_def,
    oracleCalibBHSet_def, oracleCalibBHSet_def]
  congr 2
  ext l
  by_cases hl : l = j
  · simp [hl]
  · simp only [oracleAuxWeightedPValVec_def, hl, ↓reduceIte, ↓reduceDIte]
    exact oracleAuxWeightedPVal_swap_eq w V z k _ _

private theorem measurable_oracleLOOCountOff [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (j : Fin m) :
    Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
      oracleLOOCountOff q w V p.1.1 p.1.2 j p.2 := by
  have hZcal :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        p.1.1 := measurable_fst.comp measurable_fst
  have hZj :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        p.1.2 := measurable_snd.comp measurable_fst
  have hX :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        fun l : Fin m ↦ if h : l = j then p.1.2.1 else (p.2 ⟨l, h⟩).1 := by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    by_cases h : l = j
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp hZj
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp
        ((measurable_pi_apply (⟨l, h⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd)
  have hc :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        fun l : Fin m ↦ if h : l = j then p.1.2.2 else (p.2 ⟨l, h⟩).2 := by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    by_cases h : l = j
    · simp only [h, ↓reduceDIte]
      exact measurable_snd.comp hZj
    · simp only [h, ↓reduceDIte]
      exact measurable_snd.comp
        ((measurable_pi_apply (⟨l, h⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd)
  exact measurable_oracleLOOCount q hw hV hZcal hZj hX hc j

/-- Core oracle leave-one-out coordinate bound (`appendix.tex:1049-1113`): under covariate shift
`IsCovariateShift P Q w`, marginal law `(Z_cal, Z_test j) ~ Pⁿ × Q`, and independence from
`{ (X_{n+ℓ}, c_{n+ℓ}) }_{ℓ ≠ j}`, the tie-inclusive oracle expectation is bounded by `q / m`. -/
theorem integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (j : Fin m)
    (hmap : μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q)
    (hind : IndepFun (fun ω ↦ (Z_cal ω, Z_test ω j))
      (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)) μ) :
    ∫ ω, (if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ ≤
      q / (m : ℝ) := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr j.pos
  let Y₁ : Ω → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun ω ↦ (Z_cal ω, Z_test ω j)
  let Y₂ : Ω → ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :=
    fun ω ℓ ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)
  have hY₁ : Measurable Y₁ := hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test)
  have hY₂ : Measurable Y₂ := measurable_pi_iff.mpr fun ℓ ↦
    (measurable_fst.comp ((measurable_pi_apply ℓ.1).comp hZ_test)).prodMk
      ((measurable_pi_apply ℓ.1).comp hc_test)
  let ν : Measure ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) := μ.map Y₂
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY₂.aemeasurable).mpr inferInstance
  let g : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) → ℝ := fun p ↦
    if oracleTieInclusiveConformalPVal w V p.1.1 p.1.2 ≤
        bhThreshold (Fin m) q (oracleLOOCountOff q w V p.1.1 p.1.2 j p.2)
    then (oracleLOOCountOff q w V p.1.1 p.1.2 j p.2 : ℝ)⁻¹ else 0
  have hg_meas : Measurable g := by
    have hpval :
        Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
          oracleTieInclusiveConformalPVal w V p.1.1 p.1.2 :=
      measurable_oracleTieInclusiveConformalPVal h.measurable_weight hV_meas
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    have hcnt := measurable_oracleLOOCountOff (n := n) q h.measurable_weight hV_meas j
    have hthr := (Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hcnt
    have hval := (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hcnt
    exact Measurable.ite (measurableSet_le hpval hthr) hval measurable_const
  let G : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (g p)
  have hG_meas : Measurable G := hg_meas.ennreal_ofReal
  have h_eq_rew (ω : Ω) :
      (if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) =
      g (Y₁ ω, Y₂ ω) := by
    dsimp only [g, Y₁, Y₂]
    rw [oracleLOOCountOff_eq_oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
      (fun l ↦ (Z_test ω l).1) (c_test ω) j]
  simp_rw [h_eq_rew]
  have hg_nn (ω : Ω) : 0 ≤ g (Y₁ ω, Y₂ ω) := by dsimp [g]; split_ifs <;> positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn)
    (hg_meas.comp (hY₁.prodMk hY₂)).aestronglyMeasurable]
  have h_map_prod : μ.map (fun ω ↦ (Y₁ ω, Y₂ ω)) =
      ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable, hmap]
  change (∫⁻ ω, G (Y₁ ω, Y₂ ω) ∂μ).toReal ≤ q / (m : ℝ)
  have h_lint_map : ∫⁻ ω, G (Y₁ ω, Y₂ ω) ∂μ =
      ∫⁻ x, G x ∂(((Measure.pi fun _ : Fin n ↦ P).prod Q).prod ν) := by
    rw [← h_map_prod, lintegral_map hG_meas (hY₁.prodMk hY₂)]
  rw [h_lint_map, lintegral_prod_symm G hG_meas.aemeasurable]
  have h_inner (r : {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :
      ∫⁻ p, G (p, r) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) ≤
        ENNReal.ofReal (q / (m : ℝ)) := by
    let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ := fun z ↦
      G ((fun i : Fin n ↦ z (Fin.castSucc i), z (Fin.last n)), r)
    have hΦ_meas : Measurable Φ := by
      have hmap_z : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
          ((fun i : Fin n ↦ z (Fin.castSucc i), z (Fin.last n)), r) :=
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
          (measurable_pi_apply _)).prodMk measurable_const
      exact hG_meas.comp hmap_z
    have h_snoc (p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :
        G (p, r) = Φ (Fin.snoc p.1 p.2) := by
      dsimp only [Φ]
      have heq : (fun i : Fin n ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴)
          (Fin.castSucc i), (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n)) = p := by
        ext i <;> simp
      rw [heq]
    simp_rw [h_snoc]
    rw [IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap h hΦ_meas]
    have h_pt (z : Fin (n + 1) → 𝒳 × 𝒴) :
        (∑ k : Fin (n + 1),
          (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
            Φ (z ∘ Equiv.swap k (Fin.last n))) ≤ ENNReal.ofReal (q / (m : ℝ)) := by
      let K : ℕ := oracleLOOCountOff q w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) j r
      have hK_pos : 1 ≤ K :=
        one_le_oracleLOOCount hq w V (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) _ _ j
      have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hW_pos : 0 < ∑ i : Fin (n + 1), w (z i).1 :=
        Finset.sum_pos (fun i _ ↦ h.weight_pos _) Finset.univ_nonempty
      have hW_ofReal :
          ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1) =
            ENNReal.ofReal (∑ i : Fin (n + 1), w (z i).1) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h.weight_nonneg _).symm
      have h_term (k : Fin (n + 1)) :
          (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
            Φ (z ∘ Equiv.swap k (Fin.last n)) =
          ENNReal.ofReal ((K : ℝ)⁻¹ *
            ((w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
              (if oracleTieInclusiveConformalPVal w V
                  (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                  ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K
                then (1 : ℝ) else 0))) := by
        have hK_eq :
            oracleLOOCountOff q w V
                (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) j r = K :=
          oracleLOOCountOff_comp_swap_eq q w V z k j r
        rw [hW_ofReal, ← ENNReal.ofReal_div_of_pos hW_pos]
        dsimp only [Φ, G, g] at hK_eq ⊢
        rw [hK_eq, ← ENNReal.ofReal_mul (div_nonneg (h.weight_nonneg _) hW_pos.le)]
        congr 1
        split_ifs <;> ring
      simp_rw [h_term]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hK_real_pos.le)
        (mul_nonneg (div_nonneg (h.weight_nonneg _) hW_pos.le) (by split_ifs <;> norm_num))),
        ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_bag := sum_weight_oracleTieInclusiveConformalPVal_le V z (fun k ↦ h.weight_pos _)
        (bhThreshold_nonneg (Fin m) hq K)
      calc (K : ℝ)⁻¹ * ∑ k : Fin (n + 1),
            (w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
              (if oracleTieInclusiveConformalPVal w V
                  (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                  ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K
                then (1 : ℝ) else 0)
        ≤ (K : ℝ)⁻¹ * bhThreshold (Fin m) q K :=
          mul_le_mul_of_nonneg_left h_bag (inv_nonneg.mpr hK_real_pos.le)
      _ = q / (m : ℝ) := by
          rw [bhThreshold_def, Fintype.card_fin]
          field_simp [hK_real_pos.ne', hm_pos.ne']
    calc ∫⁻ p, ∑ k : Fin (n + 1),
          (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
            ∑ i : Fin (n + 1),
              ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
            Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)
      ≤ ∫⁻ _, ENNReal.ofReal (q / (m : ℝ)) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) :=
        lintegral_mono fun p ↦ h_pt (Fin.snoc p.1 p.2)
    _ = ENNReal.ofReal (q / (m : ℝ)) := by rw [lintegral_const, measure_univ, mul_one]
  have h_outer :
      ∫⁻ r, (∫⁻ p, G (p, r) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) ∂ν ≤
        ENNReal.ofReal (q / (m : ℝ)) := by
    calc ∫⁻ r, (∫⁻ p, G (p, r) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal (q / (m : ℝ)) ∂ν := lintegral_mono h_inner
    _ = ENNReal.ofReal (q / (m : ℝ)) := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_outer).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hq hm_pos.le))

/-- Bridge from mutual independence of `{Z_1, ..., Z_n, Z_{n+j}} ∪ {(X_{n+ℓ}, c_{n+ℓ})}_{ℓ ≠ j}`
to the marginal product law and coordinate independence hypotheses of
`integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep`. -/
theorem map_and_indepFun_of_iIndepFun [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (j : Fin m) :
    μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q ∧
      IndepFun (fun ω ↦ (Z_cal ω, Z_test ω j))
        (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)) μ := by
  let aug : Fin n ⊕ Fin m → Ω → 𝒳 × 𝒴 := fun k ω ↦
    Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k
  have haug_meas (k : Fin n ⊕ Fin m) : Measurable (aug k) := by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp hZ_cal
    | inr l =>
      by_cases hlj : l = j
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_pi_apply j).comp hZ_test
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)).prodMk
          ((measurable_pi_apply l).comp hc_test)
  have h_cal_pi : μ.map Z_cal = Measure.pi fun _ : Fin n ↦ P := by
    have h_inl : iIndepFun (fun i ω ↦ Z_cal ω i) μ := by
      simpa [aug] using (h_indep j).precomp Sum.inl_injective
    have h_map := h_inl.map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp hZ_cal : Measurable fun ω ↦ Z_cal ω i).aemeasurable
    exact h_map.trans (congrArg Measure.pi (funext hZ_cal_law))
  have h_cal_indep_j : IndepFun Z_cal (fun ω ↦ Z_test ω j) μ := by
    let S₁ : Finset (Fin n ⊕ Fin m) := Finset.univ.image Sum.inl
    let S₂ : Finset (Fin n ⊕ Fin m) := {Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_right]
      intro x hx₁ hx₂
      simp only [S₂, Finset.mem_singleton] at hx₁
      subst hx₁
      simp [S₁] at hx₂
    have h12 := (h_indep j).indepFun_finset S₁ S₂ hdisj haug_meas
    let φ₁ : (S₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) :=
      fun f i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → 𝒳 × 𝒴) → 𝒳 × 𝒴 := fun f ↦ f ⟨Sum.inr j, Finset.mem_singleton_self _⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := measurable_pi_apply _
    have hcomp := h12.comp hφ₁ hφ₂
    have heq₁ : (φ₁ ∘ fun a (i : S₁) ↦ aug i.1 a) = Z_cal := by ext ω i <;> simp [φ₁, aug]
    have heq₂ : (φ₂ ∘ fun a (i : S₂) ↦ aug i.1 a) = fun ω ↦ Z_test ω j := by
      ext ω <;> simp [φ₂, aug]
    rwa [heq₁, heq₂] at hcomp
  refine ⟨?_, ?_⟩
  · have hZj : Measurable fun ω ↦ Z_test ω j := (measurable_pi_apply j).comp hZ_test
    rw [h_cal_indep_j.map_prod_eq_prod_map_map hZ_cal.aemeasurable hZj.aemeasurable,
      h_cal_pi, hZ_test_law j]
  · let T₁ : Finset (Fin n ⊕ Fin m) := insert (Sum.inr j) (Finset.univ.image Sum.inl)
    let T₂ : Finset (Fin n ⊕ Fin m) :=
      Finset.univ.image fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ Sum.inr ℓ.1
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [T₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₂
      rcases hx₂ with ⟨ℓ, rfl⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inr.injEq] at hx₁
      rcases hx₁ with h | ⟨_, h⟩
      · exact ℓ.2 h
      · cases h
    have h12 := (h_indep j).indepFun_finset T₁ T₂ hdisj haug_meas
    let ψ₁ : (T₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun f ↦
      (fun i ↦ f ⟨Sum.inl i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
       f ⟨Sum.inr j, Finset.mem_insert_self _ _⟩)
    let ψ₂ : (T₂ → 𝒳 × 𝒴) → ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) := fun f ℓ ↦
      f ⟨Sum.inr ℓ.1, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
    have hψ₁ : Measurable ψ₁ :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply _
    have hcomp := h12.comp hψ₁ hψ₂
    have heq₁ : (ψ₁ ∘ fun a (i : T₁) ↦ aug i.1 a) = fun ω ↦ (Z_cal ω, Z_test ω j) := by
      ext ω <;> simp [ψ₁, aug]
    have heq₂ : (ψ₂ ∘ fun a (i : T₂) ↦ aug i.1 a) =
        fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1) := by
      ext ω ℓ
      · simp [ψ₂, aug, ℓ.2]
      · simp [ψ₂, aug, ℓ.2]
    rwa [heq₁, heq₂] at hcomp

private theorem integrable_ite_oracleDiv [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) (q : ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (pOrc : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ)
    (hpOrc : Measurable fun x : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ pOrc x.1 x.2)
    (j : Fin m) :
    Integrable (fun ω ↦
      if pOrc (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) μ := by
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have hp := hpOrc.comp (hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test))
  have hk := measurable_oracleLOOCount q hw hV_meas hZ_cal
    ((measurable_pi_apply j).comp hZ_test) hX_test hc_test j
  have hthr := (Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hk
  have hval := (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hk
  refine Integrable.of_bound
    (Measurable.ite (measurableSet_le hp hthr) hval measurable_const).aestronglyMeasurable
    1 (ae_of_all μ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases h0 : oracleLOOCount q w V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j = 0
    · simp [h0, X_test]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
  · simp

private theorem integrable_ite_obsDiv [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] [Preorder 𝒴] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) (q : ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    (j : Fin m) :
    let := Classical.propDecidable
    Integrable (fun ω ↦
      if pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω)
              (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
        else 0) μ := by
  intro
  classical
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have hp : Measurable fun ω ↦ pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) :=
    hpFun.comp (hZ_cal.prodMk
      (((measurable_pi_apply j).comp hX_test).prodMk ((measurable_pi_apply j).comp hc_test)))
  have hk := measurable_wcsLOOCount q hw hV_meas hZ_cal hX_test hc_test j
  have hkj_real : Measurable fun ω ↦
      (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hk
  have hthresh : Measurable fun ω ↦
      wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j :=
    (measurable_const.mul hkj_real).div_const _
  have hH0 : MeasurableSet {ω | (Z_test ω j).2 ≤ c_test ω j} :=
    hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
      ((measurable_pi_apply j).comp hc_test))
  have hm : Measurable fun ω ↦
      if pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ)⁻¹ else 0 :=
    Measurable.ite ((measurableSet_le hp hthresh).inter hH0)
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hk) measurable_const
  convert Integrable.of_bound hm.aestronglyMeasurable (μ := μ) 1 (ae_of_all μ fun ω ↦ ?_) using 2
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases h0 : wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j = 0
    · simp [h0]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
  · simp

theorem sum_inv_oracle_tieInclusive_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∑ j : Fin m, ∫ ω, (if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ ≤ q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hq]
  · have h_each (j : Fin m) :
        ∫ ω, (if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
              bhThreshold (Fin m) q
                (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
                  (fun l ↦ (Z_test ω l).1) (c_test ω) j)
            then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ ≤ q / (m : ℝ) := by
      obtain ⟨hmap, hind⟩ :=
        map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep j
      exact integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep h hV_meas hq
        hZ_cal hZ_test hc_test j hmap hind
    calc ∑ j : Fin m, _ ≤ ∑ _j : Fin m, q / (m : ℝ) := Finset.sum_le_sum fun j _ ↦ h_each j
    _ = q := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hm.ne')

/-- Summed leave-one-out bound for tie-inclusive conformal p-values (`\eqref{eq:orc_fdr}`). -/
theorem sum_ite_tieInclusive_div_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    let := Classical.propDecidable
    ∑ j : Fin m, ∫ ω, (if tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
          wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
        else 0) ∂μ ≤ q := by
  intro
  have hp_obs : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦
      tieInclusiveConformalPVal w V x.1 x.2.1 x.2.2 :=
    measurable_tieInclusiveConformalPVal h.measurable_weight hV_meas measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hp_orc : Measurable fun x : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      oracleTieInclusiveConformalPVal w V x.1 x.2 :=
    measurable_oracleTieInclusiveConformalPVal h.measurable_weight hV_meas measurable_fst
      measurable_snd
  have h_pt_int (j : Fin m) := integral_mono (μ := μ)
    (integrable_ite_obsDiv h.measurable_weight hV_meas q hZ_cal hZ_test hc_test hY_le _ hp_obs j)
    (integrable_ite_oracleDiv h.measurable_weight hV_meas q hZ_cal hZ_test hc_test _ hp_orc j)
    fun ω ↦ by
      convert ite_inv_wcsLOOCount_le_oracle_tieInclusive hq h.weight_nonneg hV_mono
        (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j rfl
  refine (Finset.sum_le_sum fun j _ ↦ h_pt_int j).trans ?_
  exact sum_inv_oracle_tieInclusive_le h hV_meas hq hZ_cal hZ_test hc_test
    hZ_cal_law hZ_test_law h_indep

/-- Summed leave-one-out bound for strict-inequality conformal p-values under a.s. no score ties.
-/
theorem sum_ite_weighted_div_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2) :
    let := Classical.propDecidable
    ∑ j : Fin m, ∫ ω, (if weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
          wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
        else 0) ∂μ ≤ q := by
  intro
  have hp_obs : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦
      weightedConformalPVal w V x.1 x.2.1 x.2.2 :=
    measurable_weightedConformalPVal h.measurable_weight hV_meas measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hp_orc : Measurable fun x : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      oracleWeightedConformalPVal w V x.1 x.2 :=
    measurable_oracleWeightedConformalPVal h.measurable_weight hV_meas measurable_fst
      measurable_snd
  have h_pt_int (j : Fin m) :
      (∫ ω, (if weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
          else 0) ∂μ) ≤
        ∫ ω, (if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
            bhThreshold (Fin m) q
              (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
                (fun l ↦ (Z_test ω l).1) (c_test ω) j)
          then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
            (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ := by
    have h1 := integral_mono (μ := μ)
      (integrable_ite_obsDiv h.measurable_weight hV_meas q hZ_cal hZ_test hc_test hY_le _ hp_obs j)
      (integrable_ite_oracleDiv h.measurable_weight hV_meas q hZ_cal hZ_test hc_test _ hp_orc j)
      fun ω ↦ by
        convert ite_inv_wcsLOOCount_le_oracle_weighted hq h.weight_nonneg hV_mono
          (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j rfl
    have h2 :
        (fun ω ↦ if oracleWeightedConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
            bhThreshold (Fin m) q
              (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
                (fun l ↦ (Z_test ω l).1) (c_test ω) j)
          then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
            (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) =ᵐ[μ]
        (fun ω ↦ if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
            bhThreshold (Fin m) q
              (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
                (fun l ↦ (Z_test ω l).1) (c_test ω) j)
          then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
            (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) := by
      filter_upwards [h_no_ties j] with ω hω
      rw [oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne w V
        (Z_cal ω) (Z_test ω j) hω]
    exact h1.trans_eq (integral_congr_ae h2)
  refine (Finset.sum_le_sum fun j _ ↦ h_pt_int j).trans ?_
  exact sum_inv_oracle_tieInclusive_le h hV_meas hq hZ_cal hZ_test hc_test
    hZ_cal_law hZ_test_law h_indep

private theorem indepFun_coord_of_indepFun_iIndepFun [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {ξ : Ω → Fin m → ℝ} {δ : Type*} [MeasurableSpace δ] {D : Ω → δ}
    (hξ_meas : Measurable ξ) (hD_meas : Measurable D)
    (h_ind : IndepFun ξ D μ) (h_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) (j : Fin m) :
    IndepFun (fun ω ↦ ξ ω j) (fun ω ↦ (D ω, fun l : {l : Fin m // l ≠ j} ↦ ξ ω l.1)) μ := by
  have := h_iid.isProbabilityMeasure
  let F : Option (Fin m) → Ω → Sum δ ℝ := fun x ω ↦
    match x with
    | none => Sum.inl (D ω)
    | some k => Sum.inr (ξ ω k)
  have hF_indep : iIndepFun F μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S' : Finset (Fin m) := S.preimage Option.some (fun _ _ _ _ h ↦ Option.some.inj h)
    let B : Set (Fin m → ℝ) := Set.pi (↑S') fun k ↦ Sum.inr ⁻¹' sets (some k)
    have hB_meas : MeasurableSet B :=
      MeasurableSet.pi S'.countable_toSet fun k hk ↦
        (measurableSet_preimage measurable_inr (hsets (some k) (Finset.mem_preimage.mp hk)))
    have h_inter_eq (hk : none ∈ S) :
        (⋂ x ∈ S, F x ⁻¹' sets x) =
          (D ⁻¹' (Sum.inl ⁻¹' sets none)) ∩ (ξ ⁻¹' B) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, B,
        Finset.mem_coe]
      constructor
      · intro h
        refine ⟨h none hk, fun k hk' ↦ h (some k) (Finset.mem_preimage.mp hk')⟩
      · rintro ⟨hnone, hsome⟩ x hx
        cases x with
        | none => exact hnone
        | some k => exact hsome k (Finset.mem_preimage.mpr hx)
    have h_S_none (hk : none ∉ S) :
        (⋂ x ∈ S, F x ⁻¹' sets x) = ξ ⁻¹' B := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, B, Finset.mem_coe]
      constructor
      · intro h k hk'; exact h (some k) (Finset.mem_preimage.mp hk')
      · intro hsome x hx
        cases x with
        | none => exact absurd hx hk
        | some k => exact hsome k (Finset.mem_preimage.mpr hx)
    have h_xi_prod : μ (ξ ⁻¹' B) = ∏ k ∈ S', μ (F (some k) ⁻¹' sets (some k)) := by
      have h_eq : (ξ ⁻¹' B) = ⋂ k ∈ S', F (some k) ⁻¹' sets (some k) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, B, Finset.mem_coe, Set.mem_iInter, F]
      rw [h_eq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_iid) S'
        (fun k hk ↦ measurableSet_preimage measurable_inr
          (hsets (some k) (Finset.mem_preimage.mp hk)))
    have h_prod_split :
        (∏ k ∈ S', μ (F (some k) ⁻¹' sets (some k))) =
          ∏ x ∈ S.erase none, μ (F x ⁻¹' sets x) := by
      refine Finset.prod_bij (fun k _ ↦ some k)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Option.some_ne_none _, Finset.mem_preimage.mp hk⟩)
        (fun _ _ _ _ h ↦ Option.some.inj h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      cases x with
      | none => exact absurd rfl (Finset.mem_erase.mp hx).1
      | some k => exact ⟨k, Finset.mem_preimage.mpr (Finset.mem_erase.mp hx).2, rfl⟩
    by_cases hnone : none ∈ S
    · have hD_set : MeasurableSet (Sum.inl ⁻¹' sets none) :=
        measurableSet_preimage measurable_inl (hsets none hnone)
      rw [h_inter_eq hnone, h_ind.symm.measure_inter_preimage_eq_mul _ _ hD_set hB_meas,
        h_xi_prod, h_prod_split, ← Finset.mul_prod_erase S _ hnone]
      rfl
    · rw [h_S_none hnone, h_xi_prod, h_prod_split, Finset.erase_eq_of_notMem hnone]
  have hF_meas (x : Option (Fin m)) : Measurable (F x) := by
    cases x with
    | none => exact measurable_inl.comp hD_meas
    | some k => exact measurable_inr.comp ((measurable_pi_apply k).comp hξ_meas)
  let U₁ : Finset (Option (Fin m)) := {some j}
  let U₂ : Finset (Option (Fin m)) :=
    insert none (Finset.univ.image fun l : {l : Fin m // l ≠ j} ↦ some l.1)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [U₁, Finset.mem_singleton] at hx₁
    subst hx₁
    simp only [U₂, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_univ, true_and,
      Option.some.injEq, false_or] at hx₂
    rcases hx₂ with ⟨l, hl⟩
    exact l.2 hl
  have h12 := hF_indep.indepFun_finset U₁ U₂ hdisj hF_meas
  have hΩ_ne : Nonempty Ω := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have h_univ : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h0 : μ Set.univ = 0 := by rw [h_univ, measure_empty]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  have : Nonempty δ := Nonempty.map D hΩ_ne
  let φ₁ : (U₁ → Sum δ ℝ) → ℝ := fun f ↦
    Sum.elim (fun _ ↦ (0 : ℝ)) id (f ⟨some j, Finset.mem_singleton_self _⟩)
  let φ₂ : (U₂ → Sum δ ℝ) → δ × ({l : Fin m // l ≠ j} → ℝ) := fun f ↦
    (Sum.elim id (fun _ ↦ Classical.arbitrary δ) (f ⟨none, Finset.mem_insert_self _ _⟩),
     fun l ↦ Sum.elim (fun _ ↦ (0 : ℝ)) id
       (f ⟨some l.1, Finset.mem_insert_of_mem
         (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩))
  have hφ₁ : Measurable φ₁ :=
    (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ :=
    ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.mpr fun _ ↦
        (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _))
  have hcomp := h12.comp hφ₁ hφ₂
  have heq₁ : (φ₁ ∘ fun ω (x : U₁) ↦ F x.1 ω) = fun ω ↦ ξ ω j := by ext ω; simp [φ₁, F]
  have heq₂ : (φ₂ ∘ fun ω (x : U₂) ↦ F x.1 ω) =
      fun ω ↦ (D ω, fun l : {l : Fin m // l ≠ j} ↦ ξ ω l.1) := by
    ext ω <;> simp [φ₂, F]
  rwa [heq₁, heq₂] at hcomp

private lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α] {P : α → Prop}
    [DecidablePred P] (hP : MeasurableSet {a | P a}) :
    Measurable fun a ↦ decide (P a) := by
  have heq : (fun a ↦ decide (P a)) = fun a ↦ if P a then true else false := by
    ext a; by_cases h : P a <;> simp [h]
  rw [heq]
  exact Measurable.ite hP measurable_const measurable_const

/-- Independence bridge for homogeneous second-step pruning with an arbitrary measurable conformal
p-value rule `pFun`. -/
theorem indepFun_pruning_homo [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) (q : ℝ)
    {μ : Measure Ω} {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴} (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    {ξ₀ : Ω → ℝ} (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (j : Fin m) :
    let := Classical.propDecidable
    IndepFun ξ₀ (fun ω ↦ (
      fun l ↦ pFun (Z_cal ω) (Z_test ω l).1 (c_test ω l),
      fun l ↦ wcsLOOCount q w V (Z_cal ω) (fun r ↦ (Z_test ω r).1) (c_test ω) l,
      decide ((Z_test ω j).2 ≤ c_test ω j))) μ := by
  intro
  let ψ : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) →
      (Fin m → ℝ) × (Fin m → ℕ) × Bool := fun d ↦
    (fun l ↦ pFun d.1 (d.2.1 l).1 (d.2.2 l),
     fun l ↦ wcsLOOCount q w V d.1 (fun r ↦ (d.2.1 r).1) d.2.2 l,
     decide ((d.2.1 j).2 ≤ d.2.2 j))
  have hψ : Measurable ψ := by
    have hd1 : Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦ d.1 :=
      measurable_fst
    have hd2X :
        Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
          fun r ↦ (d.2.1 r).1 :=
      measurable_pi_iff.mpr fun r ↦
        measurable_fst.comp ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    have hd2c : Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦ d.2.2 :=
      measurable_snd.comp measurable_snd
    have hp_d : Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
        fun l ↦ pFun d.1 (d.2.1 l).1 (d.2.2 l) :=
      measurable_pi_iff.mpr fun l ↦ hpFun.comp (hd1.prodMk
        (((measurable_pi_apply l).comp hd2X).prodMk ((measurable_pi_apply l).comp hd2c)))
    have hk_d : Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
        fun l ↦ wcsLOOCount q w V d.1 (fun r ↦ (d.2.1 r).1) d.2.2 l :=
      measurable_pi_iff.mpr fun l ↦ measurable_wcsLOOCount q hw hV_meas hd1 hd2X hd2c l
    have hH_d : MeasurableSet {d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) |
        (d.2.1 j).2 ≤ d.2.2 j} :=
      hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd))).prodMk ((measurable_pi_apply j).comp hd2c))
    exact hp_d.prodMk (hk_d.prodMk (measurable_decide_of_measurableSet hH_d))
  exact hξ₀_indep.comp measurable_id hψ

/-- Independence bridge for heterogeneous second-step pruning with an arbitrary measurable conformal
p-value rule `pFun`. -/
theorem indepFun_pruning_hete [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) (q : ℝ)
    {μ : Measure Ω} {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) (j : Fin m) :
    let := Classical.propDecidable
    IndepFun (fun ω ↦ ξ ω j) (fun ω ↦ (
      fun l ↦ pFun (Z_cal ω) (Z_test ω l).1 (c_test ω l),
      fun l ↦ wcsLOOCount q w V (Z_cal ω) (fun r ↦ (Z_test ω r).1) (c_test ω) l,
      decide ((Z_test ω j).2 ≤ c_test ω j),
      fun l : {l : Fin m // l ≠ j} ↦ ξ ω l.1)) μ := by
  intro
  have hD_meas : Measurable fun ω ↦ (Z_cal ω, Z_test ω, c_test ω) :=
    hZ_cal.prodMk (hZ_test.prodMk hc_test)
  have h_coord := indepFun_coord_of_indepFun_iIndepFun hξ_meas hD_meas hξ_indep_data hξ_iid j
  let ψ : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) →
      (Fin m → ℝ) × (Fin m → ℕ) × Bool × ({l : Fin m // l ≠ j} → ℝ) := fun p ↦
    (fun l ↦ pFun p.1.1 (p.1.2.1 l).1 (p.1.2.2 l),
     fun l ↦ wcsLOOCount q w V p.1.1 (fun r ↦ (p.1.2.1 r).1) p.1.2.2 l,
     decide ((p.1.2.1 j).2 ≤ p.1.2.2 j), p.2)
  have hψ : Measurable ψ := by
    have hd1 : Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) ↦ p.1.1 := measurable_fst.comp measurable_fst
    have hd2X : Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) ↦ fun r ↦ (p.1.2.1 r).1 :=
      measurable_pi_iff.mpr fun r ↦ measurable_fst.comp
        ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    have hd2c : Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) ↦ p.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hp_p : Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) ↦ fun l ↦ pFun p.1.1 (p.1.2.1 l).1 (p.1.2.2 l) :=
      measurable_pi_iff.mpr fun l ↦ hpFun.comp (hd1.prodMk
        (((measurable_pi_apply l).comp hd2X).prodMk ((measurable_pi_apply l).comp hd2c)))
    have hk_p : Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) ↦
        fun l ↦ wcsLOOCount q w V p.1.1 (fun r ↦ (p.1.2.1 r).1) p.1.2.2 l :=
      measurable_pi_iff.mpr fun l ↦ measurable_wcsLOOCount q hw hV_meas hd1 hd2X hd2c l
    have hH_p : MeasurableSet {p : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴)) ×
        ({l : Fin m // l ≠ j} → ℝ) | (p.1.2.1 j).2 ≤ p.1.2.2 j} :=
      hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
          ((measurable_pi_apply j).comp hd2c))
    exact hp_p.prodMk (hk_p.prodMk
      ((measurable_decide_of_measurableSet hH_p).prodMk measurable_snd))
  exact h_coord.comp measurable_id hψ

end OracleBound

end Papers.arxiv_2307_09291
