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

public import Papers.arxiv_2307_09291.FiniteSampleFDR

/-!
# Oracle and First-Step Leave-One-Out Bounds for Estimated Weights (Theorem 3.5 Setup)

Foundation module for Theorem 3.5 (`\label{thm:est_w}`, Appendix C.4 `\label{app:thm_est_w}`)
of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms:

1. **Relative weight distortion and FDR inflation factor**:
   `weightRatioSup w_hat w := sSup (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x))`
   and `estWeightFDRFactor q γ m := q * (γ ^ 2 / (1 + q * (γ ^ 2 - 1) / (m : ℝ)))`, with bounds
   `1 ≤ weightRatioSup w_hat w` and `0 ≤ estWeightFDRFactor q γ m ≤ max q (m : ℝ)`.
2. **Pointwise oracle comparison**: `oracleTieInclusiveConformalPVal_le_of_weightRatio` converts
   threshold events for tie-inclusive oracle p-values under `w_hat` into threshold events under
   the true covariate shift weight `w`, cleanly handling score ties.
3. **Decoupled oracle and first-step leave-one-out bounds**:
   `integral_oracleTieInclusive_estWeight_div_le_of_map_indep`,
   `sum_inv_oracle_tieInclusive_estWeight_le`, `sum_ite_tieInclusive_estWeight_div_le`, and
   `sum_ite_weighted_estWeight_div_le_of_ae_ne`.

See `Papers.arxiv_2307_09291.EstimatedWeightsFDR` for the fixed-weight and random-weight
Theorem 3.5 FDR bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section EstWeightDefs

variable {𝒳 : Type*}

/-- Relative weight distortion supremum `\hat{γ} := sup_{x ∈ 𝒳} max (w_hat x / w x) (w x / w_hat x)`
(`sec3_method.tex:289`). -/
noncomputable def weightRatioSup (w_hat w : 𝒳 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x))

/-- Definitional equality for `weightRatioSup`. -/
theorem weightRatioSup_def (w_hat w : 𝒳 → ℝ) :
    weightRatioSup w_hat w =
      sSup (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x)) :=
  rfl

/-- Theorem 3.5 FDR inflation bound `q * (γ^2 / (1 + q * (γ^2 - 1) / m))` (`sec3_method.tex:287`).
-/
noncomputable def estWeightFDRFactor (q γ : ℝ) (m : ℕ) : ℝ :=
  q * (γ ^ 2 / (1 + q * (γ ^ 2 - 1) / (m : ℝ)))

/-- Definitional equality for `estWeightFDRFactor`. -/
theorem estWeightFDRFactor_def (q γ : ℝ) (m : ℕ) :
    estWeightFDRFactor q γ m = q * (γ ^ 2 / (1 + q * (γ ^ 2 - 1) / (m : ℝ))) :=
  rfl

private lemma one_le_max_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ max (a / b) (b / a) := by
  by_cases hab : b ≤ a
  · exact le_max_of_le_left ((one_le_div hb).mpr hab)
  · exact le_max_of_le_right ((one_le_div ha).mpr (le_of_not_ge hab))

/-- When `𝒳` is nonempty, `w` and `w_hat` are positive, and the pointwise max ratio is bounded
above, `1 ≤ weightRatioSup w_hat w`. -/
theorem one_le_weightRatioSup [Nonempty 𝒳] {w_hat w : 𝒳 → ℝ}
    (hw_hat : ∀ x, 0 < w_hat x) (hw : ∀ x, 0 < w x)
    (hbdd : BddAbove (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x))) :
    1 ≤ weightRatioSup w_hat w := by
  let x₀ : 𝒳 := Classical.arbitrary 𝒳
  exact (one_le_max_div (hw_hat x₀) (hw x₀)).trans (le_csSup hbdd ⟨x₀, rfl⟩)

/-- Pointwise multiplicative bounds from `weightRatioSup w_hat w`. -/
theorem weight_ratio_le_weightRatioSup {w_hat w : 𝒳 → ℝ}
    (hw_hat : ∀ x, 0 < w_hat x) (hw : ∀ x, 0 < w x)
    (hbdd : BddAbove (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x))) (x : 𝒳) :
    w_hat x ≤ weightRatioSup w_hat w * w x ∧ w x ≤ weightRatioSup w_hat w * w_hat x := by
  have hmem := le_csSup hbdd ⟨x, rfl⟩
  refine ⟨(div_le_iff₀ (hw x)).mp ((le_max_left _ _).trans hmem),
    (div_le_iff₀ (hw_hat x)).mp ((le_max_right _ _).trans hmem)⟩

/-- `estWeightFDRFactor q γ m` is nonnegative for `0 ≤ q`, `1 ≤ γ`. -/
theorem estWeightFDRFactor_nonneg {q γ : ℝ} (hq : 0 ≤ q) (hγ : 1 ≤ γ) (m : ℕ) :
    0 ≤ estWeightFDRFactor q γ m := by
  have hγ2 : 0 ≤ γ ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hγ)
  rw [estWeightFDRFactor_def]
  positivity

/-- Uniform upper bound `estWeightFDRFactor q γ m ≤ max q (m : ℝ)` for `0 ≤ q`, `1 ≤ γ`, `0 < m`.
-/
theorem estWeightFDRFactor_le_max {q γ : ℝ} (hq : 0 ≤ q) (hγ : 1 ≤ γ) {m : ℕ} (hm : 0 < m) :
    estWeightFDRFactor q γ m ≤ max q (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hγ2 : 0 ≤ γ ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hγ)
  have hden : 0 < 1 + q * (γ ^ 2 - 1) / (m : ℝ) := by positivity
  rw [estWeightFDRFactor_def, ← mul_div_assoc, div_le_iff₀ hden]
  by_cases hqm : q ≤ (m : ℝ)
  · have h1 : q * γ ^ 2 ≤ (m : ℝ) * (1 + q * (γ ^ 2 - 1) / (m : ℝ)) := by
      have hid : (m : ℝ) * (1 + q * (γ ^ 2 - 1) / (m : ℝ)) = (m : ℝ) + q * (γ ^ 2 - 1) := by
        field_simp [hm_pos.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right q (m : ℝ)) hden.le)
  · have hmq : (m : ℝ) ≤ q := le_of_not_ge hqm
    have hdiv : 1 ≤ q / (m : ℝ) := (one_le_div hm_pos).mpr hmq
    have hmul : q * (γ ^ 2 - 1) ≤ q * ((q * (γ ^ 2 - 1)) / (m : ℝ)) := by
      have h1 : q * (γ ^ 2 - 1) * 1 ≤ q * (γ ^ 2 - 1) * (q / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hq hγ2)
      linarith [show q * (γ ^ 2 - 1) * (q / (m : ℝ)) = q * ((q * (γ ^ 2 - 1)) / (m : ℝ)) by ring]
    have h2 : q * γ ^ 2 ≤ q * (1 + q * (γ ^ 2 - 1) / (m : ℝ)) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left q (m : ℝ)) hden.le)

end EstWeightDefs

section PointwiseAlgebra

variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- Pointwise comparison between estimated-weight and true-weight tie-inclusive oracle p-values
under `w_hat / w, w / w_hat ≤ γ` (`appendix.tex:1763-1770`, corrected to partition ties
`V_i = V_{n+j}` cleanly). -/
theorem oracleTieInclusiveConformalPVal_le_of_weightRatio
    (V : 𝒳 → 𝒴 → ℝ) {w_hat w : 𝒳 → ℝ}
    (hw_hat : ∀ x, 0 < w_hat x) (hw : ∀ x, 0 < w x) {γ : ℝ} (hγ : 1 ≤ γ)
    (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) {q : ℝ} (hq : 0 ≤ q)
    {K m : ℕ} (hK : 1 ≤ K) (hm : 0 < m)
    (hp : oracleTieInclusiveConformalPVal w_hat V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K) :
    oracleTieInclusiveConformalPVal w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤
      (γ ^ 2 * q * (K : ℝ)) / ((m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1)) := by
  rw [oracleTieInclusiveConformalPVal_swap_eq] at hp ⊢
  rw [bhThreshold_def, Fintype.card_fin] at hp
  set W_le : ℝ :=
    ∑ i : Fin (n + 1), if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0
  set W_gt : ℝ :=
    ∑ i : Fin (n + 1), if V (z k).1 (z k).2 < V (z i).1 (z i).2 then w (z i).1 else 0
  set What_le : ℝ :=
    ∑ i : Fin (n + 1), if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w_hat (z i).1 else 0
  set What_gt : ℝ :=
    ∑ i : Fin (n + 1), if V (z k).1 (z k).2 < V (z i).1 (z i).2 then w_hat (z i).1 else 0
  have hW_split : W_le + W_gt = ∑ i : Fin (n + 1), w (z i).1 := by
    dsimp only [W_le, W_gt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_or_gt (V (z i).1 (z i).2) (V (z k).1 (z k).2) with hle | hgt
    · simp [hle, hle.not_gt]
    · simp [hgt, hgt.not_ge]
  have hWhat_split : What_le + What_gt = ∑ i : Fin (n + 1), w_hat (z i).1 := by
    dsimp only [What_le, What_gt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_or_gt (V (z i).1 (z i).2) (V (z k).1 (z k).2) with hle | hgt
    · simp [hle, hle.not_gt]
    · simp [hgt, hgt.not_ge]
  have hW_le_pos : 0 < W_le := by
    have hk_le : w (z k).1 ≤ W_le := by
      have := Finset.single_le_sum
        (f := fun i : Fin (n + 1) ↦ if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0)
        (fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]) (Finset.mem_univ k)
      simpa using this
    exact (hw _).trans_le hk_le
  have hWhat_le_pos : 0 < What_le := by
    have hk_le : w_hat (z k).1 ≤ What_le := by
      have := Finset.single_le_sum
        (f := fun i : Fin (n + 1) ↦
          if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w_hat (z i).1 else 0)
        (fun i _ ↦ by split_ifs; exacts [(hw_hat _).le, le_rfl]) (Finset.mem_univ k)
      simpa using this
    exact (hw_hat _).trans_le hk_le
  have hW_gt_nn : 0 ≤ W_gt :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]
  have hWhat_gt_nn : 0 ≤ What_gt :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw_hat _).le, le_rfl]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hγ2 : 0 ≤ γ ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hγ)
  have hD_pos : 0 < (m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1) := by positivity
  rw [← hW_split]
  by_cases hm_le : (m : ℝ) ≤ q * (K : ℝ)
  · have h_le1 : W_le / (W_le + W_gt) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right hW_gt_nn) (by positivity)
    have h_ge1 : 1 ≤ (γ ^ 2 * q * (K : ℝ)) / ((m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1)) :=
      (one_le_div hD_pos).mpr (by linarith)
    exact h_le1.trans h_ge1
  · have hqK_lt : q * (K : ℝ) < (m : ℝ) := lt_of_not_ge hm_le
    rw [← hWhat_split, div_le_div_iff₀ (by positivity) hm_pos] at hp
    have h_diff_what : ((m : ℝ) - q * (K : ℝ)) * What_le ≤ q * (K : ℝ) * What_gt := by linarith
    have h_Wle : W_le ≤ γ * What_le := by
      dsimp only [W_le, What_le]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact h_w2 _
      · simp
    have h_What_gt : What_gt ≤ γ * W_gt := by
      dsimp only [What_gt, W_gt]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact h_w1 _
      · simp
    have h_step1 : ((m : ℝ) - q * (K : ℝ)) * W_le ≤ ((m : ℝ) - q * (K : ℝ)) * (γ * What_le) :=
      mul_le_mul_of_nonneg_left h_Wle (by linarith)
    have h_step2 : ((m : ℝ) - q * (K : ℝ)) * (γ * What_le) ≤ q * (K : ℝ) * (γ * What_gt) := by
      have hmul := mul_le_mul_of_nonneg_left h_diff_what hγ_pos.le
      linarith [show γ * (((m : ℝ) - q * (K : ℝ)) * What_le) =
          ((m : ℝ) - q * (K : ℝ)) * (γ * What_le) by ring,
        show γ * (q * (K : ℝ) * What_gt) = q * (K : ℝ) * (γ * What_gt) by ring]
    have h_step3 : q * (K : ℝ) * (γ * What_gt) ≤ γ ^ 2 * q * (K : ℝ) * W_gt := by
      have hmul := mul_le_mul_of_nonneg_left h_What_gt (by positivity : 0 ≤ q * (K : ℝ) * γ)
      linarith [show q * (K : ℝ) * γ * What_gt = q * (K : ℝ) * (γ * What_gt) by ring,
        show q * (K : ℝ) * γ * (γ * W_gt) = γ ^ 2 * q * (K : ℝ) * W_gt by ring]
    have h_main : ((m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1)) * W_le ≤
        (γ ^ 2 * q * (K : ℝ)) * (W_le + W_gt) := by
      linarith [h_step1.trans (h_step2.trans h_step3)]
    exact (div_le_div_iff₀ (by positivity) hD_pos).mpr (by linarith)

end PointwiseAlgebra

section FixedEstimatedOracle

variable {𝒳 𝒴 Ω : Type*}

private lemma measurable_oracleLOOCountOff_est [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (j : Fin m) :
    Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
      oracleLOOCountOff q w V p.1.1 p.1.2 j p.2 := by
  have hX :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        fun l : Fin m ↦ if h : l = j then p.1.2.1 else (p.2 ⟨l, h⟩).1 := by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    by_cases h : l = j
    · simp only [h, ↓reduceDIte]; exact measurable_fst.comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp
        ((measurable_pi_apply (⟨l, h⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd)
  have hc :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        fun l : Fin m ↦ if h : l = j then p.1.2.2 else (p.2 ⟨l, h⟩).2 := by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    by_cases h : l = j
    · simp only [h, ↓reduceDIte]; exact measurable_snd.comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceDIte]
      exact measurable_snd.comp
        ((measurable_pi_apply (⟨l, h⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd)
  exact measurable_oracleLOOCount q hw hV (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) hX hc j

private lemma integrable_ite_oracleDiv_est [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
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

/-- Core oracle leave-one-out coordinate bound under fixed estimated weights `w_hat` with
multiplicative ratio bound `γ ≥ 1` (`appendix.tex:1723-1780`). -/
theorem integral_oracleTieInclusive_estWeight_div_le_of_map_indep
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (j : Fin m)
    (hmap : μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q)
    (hind : IndepFun (fun ω ↦ (Z_cal ω, Z_test ω j))
      (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)) μ) :
    ∫ ω, (if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ ≤
      estWeightFDRFactor q γ m / (m : ℝ) := by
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
    if oracleTieInclusiveConformalPVal w_hat V p.1.1 p.1.2 ≤
        bhThreshold (Fin m) q (oracleLOOCountOff q w_hat V p.1.1 p.1.2 j p.2)
    then (oracleLOOCountOff q w_hat V p.1.1 p.1.2 j p.2 : ℝ)⁻¹ else 0
  have hg_meas : Measurable g := by
    have hpval : Measurable fun p :
        ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) ↦
        oracleTieInclusiveConformalPVal w_hat V p.1.1 p.1.2 :=
      measurable_oracleTieInclusiveConformalPVal hw_hat_meas hV_meas
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    have hcnt := measurable_oracleLOOCountOff_est (n := n) q hw_hat_meas hV_meas j
    exact Measurable.ite
      (measurableSet_le hpval ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hcnt))
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hcnt) measurable_const
  let G : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (g p)
  have hG_meas : Measurable G := hg_meas.ennreal_ofReal
  have h_eq_rew (ω : Ω) :
      (if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) =
      g (Y₁ ω, Y₂ ω) := by
    dsimp only [g, Y₁, Y₂]
    rw [oracleLOOCountOff_eq_oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
      (fun l ↦ (Z_test ω l).1) (c_test ω) j]
  simp_rw [h_eq_rew]
  have hgY : Measurable fun ω ↦ g (Y₁ ω, Y₂ ω) := hg_meas.comp (hY₁.prodMk hY₂)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω ↦ by dsimp [g]; split_ifs <;> positivity) hgY.aestronglyMeasurable]
  have h_map_prod : μ.map (fun ω ↦ (Y₁ ω, Y₂ ω)) =
      ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable, hmap]
  change (∫⁻ ω, G (Y₁ ω, Y₂ ω) ∂μ).toReal ≤ estWeightFDRFactor q γ m / (m : ℝ)
  have h_lint_map : ∫⁻ ω, G (Y₁ ω, Y₂ ω) ∂μ =
      ∫⁻ x, G x ∂(((Measure.pi fun _ : Fin n ↦ P).prod Q).prod ν) := by
    rw [← h_map_prod, lintegral_map hG_meas (hY₁.prodMk hY₂)]
  rw [h_lint_map, lintegral_prod_symm G hG_meas.aemeasurable]
  have h_inner (r : {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :
      ∫⁻ p, G (p, r) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) ≤
        ENNReal.ofReal (estWeightFDRFactor q γ m / (m : ℝ)) := by
    let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ := fun z ↦
      G ((fun i : Fin n ↦ z (Fin.castSucc i), z (Fin.last n)), r)
    have hmap_z : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
        ((fun i : Fin n ↦ z (Fin.castSucc i), z (Fin.last n)), r) :=
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_apply _)).prodMk measurable_const
    have hΦ_meas : Measurable Φ := hG_meas.comp hmap_z
    have h_snoc (p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) : G (p, r) = Φ (Fin.snoc p.1 p.2) := by
      dsimp only [Φ]
      have heq : (fun i : Fin n ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.castSucc i),
          (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n)) = p := by
        ext i <;> simp
      rw [heq]
    simp_rw [h_snoc]
    rw [IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap h hΦ_meas]
    have h_pt (z : Fin (n + 1) → 𝒳 × 𝒴) :
        (∑ k : Fin (n + 1),
          (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
            Φ (z ∘ Equiv.swap k (Fin.last n))) ≤
          ENNReal.ofReal (estWeightFDRFactor q γ m / (m : ℝ)) := by
      let K : ℕ := oracleLOOCountOff q w_hat V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) j r
      have hK_pos : 1 ≤ K :=
        one_le_oracleLOOCount hq w_hat V (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n))
          _ _ j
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
              (if oracleTieInclusiveConformalPVal w_hat V
                  (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                  ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K
                then (1 : ℝ) else 0))) := by
        have hK_eq :
            oracleLOOCountOff q w_hat V
                (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) j r = K :=
          oracleLOOCountOff_comp_swap_eq q w_hat V z k j r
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
      have hγ2 : 0 ≤ γ ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hγ)
      have hD_pos : 0 < (m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1) := by positivity
      let t_adj : ℝ := (γ ^ 2 * q * (K : ℝ)) / ((m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1))
      have ht_nn : 0 ≤ t_adj := by dsimp [t_adj]; positivity
      have h_ind_le (k : Fin (n + 1)) :
          (if oracleTieInclusiveConformalPVal w_hat V
              (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K
            then (1 : ℝ) else 0) ≤
          if oracleTieInclusiveConformalPVal w V
              (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ t_adj
            then (1 : ℝ) else 0 := by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (oracleTieInclusiveConformalPVal_le_of_weightRatio V hw_hat_pos
            h.weight_pos hγ h_w1 h_w2 z k hq hK_pos j.pos h1) h2
        · exact zero_le_one
        · exact le_rfl
      have h_sum_le :
          (∑ k : Fin (n + 1),
            (w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
              (if oracleTieInclusiveConformalPVal w_hat V
                  (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
                  ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin m) q K
                then (1 : ℝ) else 0)) ≤ t_adj := by
        refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h_ind_le k)
          (div_nonneg (h.weight_nonneg _) hW_pos.le)).trans ?_
        exact sum_weight_oracleTieInclusiveConformalPVal_le V z (fun k ↦ h.weight_pos _) ht_nn
      have h_cancel : (K : ℝ)⁻¹ * t_adj ≤ estWeightFDRFactor q γ m / (m : ℝ) := by
        have h_den1 : 0 < (m : ℝ) + q * (γ ^ 2 - 1) := by positivity
        have h_den_le : (m : ℝ) + q * (γ ^ 2 - 1) ≤ (m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1) := by
          have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          have := mul_le_mul_of_nonneg_left h1K (mul_nonneg hq hγ2)
          linarith [show q * (K : ℝ) * (γ ^ 2 - 1) = q * (γ ^ 2 - 1) * (K : ℝ) by ring]
        have hid1 :
            (K : ℝ)⁻¹ * t_adj = (γ ^ 2 * q) / ((m : ℝ) + q * (K : ℝ) * (γ ^ 2 - 1)) := by
          dsimp only [t_adj]; field_simp [hK_real_pos.ne', hD_pos.ne']
        have hid2 : estWeightFDRFactor q γ m / (m : ℝ) =
            (γ ^ 2 * q) / ((m : ℝ) + q * (γ ^ 2 - 1)) := by
          rw [estWeightFDRFactor_def]; field_simp [hm_pos.ne', h_den1.ne']
        rw [hid1, hid2]
        exact div_le_div_of_nonneg_left (by positivity) h_den1 h_den_le
      exact (mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.mpr hK_real_pos.le)).trans h_cancel
    calc ∫⁻ p, _ ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)
      ≤ ∫⁻ _, ENNReal.ofReal (estWeightFDRFactor q γ m / (m : ℝ))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) :=
        lintegral_mono fun p ↦ h_pt (Fin.snoc p.1 p.2)
    _ = ENNReal.ofReal (estWeightFDRFactor q γ m / (m : ℝ)) := by
        rw [lintegral_const, measure_univ, mul_one]
  have h_outer :
      ∫⁻ r, (∫⁻ p, G (p, r) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) ∂ν ≤
        ENNReal.ofReal (estWeightFDRFactor q γ m / (m : ℝ)) :=
    (lintegral_mono h_inner).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_outer).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (estWeightFDRFactor_nonneg hq hγ m) hm_pos.le))

/-- Summed oracle leave-one-out bound under fixed estimated weights `w_hat`. -/
theorem sum_inv_oracle_tieInclusive_estWeight_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∑ j : Fin m, ∫ ω, (if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
              (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ ≤
      estWeightFDRFactor q γ m := by
  have h_each (j : Fin m) :=
    let ⟨hmap, hind⟩ :=
      map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep j
    integral_oracleTieInclusive_estWeight_div_le_of_map_indep h hw_hat_meas hw_hat_pos
      hγ h_w1 h_w2 hV_meas hq hZ_cal hZ_test hc_test j hmap hind
  calc ∑ j : Fin m, _
    ≤ ∑ _j : Fin m, estWeightFDRFactor q γ m / (m : ℝ) := Finset.sum_le_sum fun j _ ↦ h_each j
  _ = estWeightFDRFactor q γ m := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')

/-- Summed observable first-step bound for tie-inclusive p-values under fixed `w_hat`. -/
theorem sum_ite_tieInclusive_estWeight_div_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    wcsAlgFirstStepDivSum q w_hat V Z_cal Z_test c_test (tieInclusiveConformalPVal w_hat V) μ ≤
      estWeightFDRFactor q γ m := by
  classical
  rw [wcsAlgFirstStepDivSum_def]
  have hp_orc : Measurable fun x : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      oracleTieInclusiveConformalPVal w_hat V x.1 x.2 :=
    measurable_oracleTieInclusiveConformalPVal hw_hat_meas hV_meas measurable_fst measurable_snd
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have h_pt (j : Fin m) :
      (∫ ω, (if tieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ) ≤
      ∫ ω, (if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j)
        then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j : ℝ)⁻¹
        else 0) ∂μ := by
    have hpj := (measurable_tieInclusivePVal_uncurry hw_hat_meas hV_meas).comp (hZ_cal.prodMk
      ((measurable_pi_apply j).comp hX_test |>.prodMk ((measurable_pi_apply j).comp hc_test)))
    have hkj := measurable_wcsLOOCount q hw_hat_meas hV_meas hZ_cal hX_test hc_test j
    have hthr : Measurable fun ω ↦
        wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j :=
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
    have hH0 : MeasurableSet {ω | (Z_test ω j).2 ≤ c_test ω j} :=
      hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
        ((measurable_pi_apply j).comp hc_test))
    have hobs_int : Integrable (fun ω ↦
        if tieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
              wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ)⁻¹ else 0) μ := by
      refine Integrable.of_bound
        (Measurable.ite ((measurableSet_le hpj hthr).inter hH0)
          ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
          measurable_const).aestronglyMeasurable
        1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq w_hat V _ _ _ j)
      · simp
    exact integral_mono hobs_int
      (integrable_ite_oracleDiv_est hw_hat_meas hV_meas q hZ_cal hZ_test hc_test _ hp_orc j)
      fun ω ↦ by
        convert ite_inv_wcsLOOCount_le_oracle_tieInclusive hq (fun x ↦ (hw_hat_pos x).le)
          hV_mono (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j rfl
  refine (le_of_eq (by congr!)).trans ((Finset.sum_le_sum fun j _ ↦ h_pt j).trans ?_)
  exact sum_inv_oracle_tieInclusive_estWeight_le hm h hw_hat_meas hw_hat_pos
    hγ h_w1 h_w2 hV_meas hq hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep

/-- Summed observable first-step bound for strict-`<` p-values under fixed `w_hat` and a.s. no
score ties. -/
theorem sum_ite_weighted_estWeight_div_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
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
    wcsAlgFirstStepDivSum q w_hat V Z_cal Z_test c_test (weightedConformalPVal w_hat V) μ ≤
      estWeightFDRFactor q γ m := by
  classical
  rw [wcsAlgFirstStepDivSum_def]
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have h_pt (j : Fin m) :
      (∫ ω, (if weightedConformalPVal w_hat V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ)⁻¹ else 0) ∂μ) ≤
      ∫ ω, (if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j)
        then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j : ℝ)⁻¹
        else 0) ∂μ := by
    have hp_w := (measurable_weightedPVal_uncurry hw_hat_meas hV_meas).comp (hZ_cal.prodMk
      ((measurable_pi_apply j).comp hX_test |>.prodMk ((measurable_pi_apply j).comp hc_test)))
    have hp_orc : Measurable fun x : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        oracleWeightedConformalPVal w_hat V x.1 x.2 :=
      measurable_oracleWeightedConformalPVal hw_hat_meas hV_meas measurable_fst measurable_snd
    have hkj := measurable_wcsLOOCount q hw_hat_meas hV_meas hZ_cal hX_test hc_test j
    have hthr : Measurable fun ω ↦
        wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j :=
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
    have hH0 : MeasurableSet {ω | (Z_test ω j).2 ≤ c_test ω j} :=
      hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
        ((measurable_pi_apply j).comp hc_test))
    have hobs_int : Integrable (fun ω ↦
        if weightedConformalPVal w_hat V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
              wcsThreshold q (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w_hat V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ)⁻¹ else 0) μ := by
      refine Integrable.of_bound
        (Measurable.ite ((measurableSet_le hp_w hthr).inter hH0)
          ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
          measurable_const).aestronglyMeasurable
        1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq w_hat V _ _ _ j)
      · simp
    have h1 := integral_mono hobs_int
      (integrable_ite_oracleDiv_est hw_hat_meas hV_meas q hZ_cal hZ_test hc_test _ hp_orc j)
      fun ω ↦ by
        convert ite_inv_wcsLOOCount_le_oracle_weighted hq (fun x ↦ (hw_hat_pos x).le)
          hV_mono (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j rfl
    have h2 :
        (fun ω ↦ if oracleWeightedConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
            bhThreshold (Fin m) q
              (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j)
          then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j : ℝ)⁻¹
          else 0) =ᵐ[μ]
        (fun ω ↦ if oracleTieInclusiveConformalPVal w_hat V (Z_cal ω) (Z_test ω j) ≤
            bhThreshold (Fin m) q
              (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j)
          then (oracleLOOCount q w_hat V (Z_cal ω) (Z_test ω j) (X_test ω) (c_test ω) j : ℝ)⁻¹
          else 0) := by
      filter_upwards [h_no_ties j] with ω hω
      rw [oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne w_hat V
        (Z_cal ω) (Z_test ω j) hω]
    exact h1.trans_eq (integral_congr_ae h2)
  refine (le_of_eq (by congr!)).trans ((Finset.sum_le_sum fun j _ ↦ h_pt j).trans ?_)
  exact sum_inv_oracle_tieInclusive_estWeight_le hm h hw_hat_meas hw_hat_pos
    hγ h_w1 h_w2 hV_meas hq hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep

end FixedEstimatedOracle

end Papers.arxiv_2307_09291
