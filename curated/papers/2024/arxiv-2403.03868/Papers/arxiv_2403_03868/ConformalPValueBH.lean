module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03868.ConformalPValueFixed
public import PaperLib.Statistics.MultipleTesting.StepUp

/-!
# JOMI for Conformal P-Values with the Benjamini--Hochberg Threshold

Formalization of the Benjamini--Hochberg conformal p-value selection rule
(`implementation.tex:227-230`), Appendix E.3 **Lemma 4** (`\label{lem:bf_ref}`,
`appendix.tex:2610-2666`), and the specialized two-regime reference-set and prediction-set
reductions instantiated from Section 4.2 Proposition 4 / Algorithm 2 (`implementation.tex:264-336`)
in Jin and Ren, *Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage*
(`arXiv:2403.03868v3`), under standard Lean axioms:

1. **Benjamini--Hochberg conformal p-value selection and stopping-time representation**:
   - Data-driven BH selection rule `bhPValSelection` built on canonical `Statistics.bhRejectionSet`
     and its calibration-permutation invariance `isCalibPermInvariant_bhPValSelection`.
   - Stopping time `bhPValStopTime` (`T^{\mathrm{BH}}`, `appendix.tex:2616-2617`) and **Lemma 4**
     (`\label{lem:bf_ref}`, `bhPValSelection_eq_tilde`, proved for all `q : ℝ` without
     tie-breaking or distinctness assumptions).
   - Swapped stopping time `bhSwapStopTime` (`T^{\mathrm{swap}(i,j)}(y)`), dataset-swap identity
     `bhSwapStopTime_eq`, and swapped selection characterization `swapSelection_bhPValSelection_eq`.
2. **Two-regime BH reference-set reduction and tractable prediction set** (BH specialization of
   Section 4.2 Proposition 4 and Algorithm 2):
   - Candidate thresholds `bhPValThreshold` (`T_j^{\mathrm{BH}}(k, \ell)`) and closed-form reference
     sets `bhPValRefSet` (`\widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, k}`).
   - Stopping-time coincidence identities for `y \le c_{n+j}` and `c_{n+j} < y`.
   - Exact reference-set reduction `refSet_bhPValSelection_eq` and exact agreement
     `jomiPredictionSet_bhPValSelection_eq` between `bhPValPredictionSet` and `jomiPredictionSet`.

## Main declarations

- `Papers.arxiv_2403_03868.bhPValSelection`
- `Papers.arxiv_2403_03868.isCalibPermInvariant_bhPValSelection`
- `Papers.arxiv_2403_03868.bhPValStopTime`
- `Papers.arxiv_2403_03868.bhPValSelection_eq_tilde`
- `Papers.arxiv_2403_03868.bhSwapStopTime`
- `Papers.arxiv_2403_03868.bhSwapStopTime_eq`
- `Papers.arxiv_2403_03868.bhPValThreshold`
- `Papers.arxiv_2403_03868.bhPValRefSet`
- `Papers.arxiv_2403_03868.refSet_bhPValSelection_eq`
- `Papers.arxiv_2403_03868.bhPValPredictionSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet_bhPValSelection_eq`

## Source correspondence

- `implementation.tex:227-230`: `bhPValSelection`, `isCalibPermInvariant_bhPValSelection`.
- **Lemma 4** (`\label{lem:bf_ref}`, `appendix.tex:2610-2666`): `bhPValStopTime`,
  `bhPValSelection_eq_tilde`.
- BH specialization of Section 4.2 Proposition 4 and Algorithm 2 (`implementation.tex:264-336`):
  `bhSwapStopTime`, `bhSwapStopTime_eq`, `swapSelection_bhPValSelection_eq`, `bhPValThreshold`,
  `bhPValRefSet`, `refSet_bhPValSelection_eq`, `bhPValPredictionSet`,
  `jomiPredictionSet_bhPValSelection_eq`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### Benjamini--Hochberg conformal p-value selection and stopping-time equivalence -/

section BHSelection

variable {𝒳 : Type*} {n m : ℕ}

/-- Benjamini--Hochberg conformal p-value selection rule
`\widehat{\mathcal{S}}_{\mathrm{BH}} = \{j \in [m] : p_j \le k^* q / m\}`
(`implementation.tex:227-230`, `appendix.tex:2610-2619`), defined via
`Statistics.bhRejectionSet`. -/
noncomputable def bhPValSelection (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) : Finset (Fin m) :=
  Statistics.bhRejectionSet q (conformalPValue S dc dt)

theorem bhPValSelection_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    bhPValSelection S q dc dt = Statistics.bhRejectionSet q (conformalPValue S dc dt) := by rfl

@[simp, grind =]
theorem mem_bhPValSelection_iff (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    j ∈ bhPValSelection S q dc dt ↔
      0 < Statistics.bhCount q (conformalPValue S dc dt) ∧
        conformalPValue S dc dt j ≤
          Statistics.bhThreshold (Fin m) q (Statistics.bhCount q (conformalPValue S dc dt)) := by
  rw [bhPValSelection_def, Statistics.bhRejectionSet_def, Statistics.mem_stepUpSet_iff,
    ← Statistics.bhCount_def]

/-- `bhPValSelection` is invariant under permutations of the calibration dataset. -/
theorem isCalibPermInvariant_bhPValSelection (S : 𝒳 → ℝ → ℝ) (q : ℝ) :
    IsCalibPermInvariant (bhPValSelection (𝒳 := 𝒳) (n := n) (m := m) S q) := by
  intro σ dc dt
  rw [bhPValSelection_def, bhPValSelection_def]
  have hp : conformalPValue S (dc ∘ σ) dt = conformalPValue S dc dt :=
    funext fun j ↦ conformalPValue_comp_perm S σ dc dt j
  rw [hp]

/-- Extended-real BH stopping time `T^{\mathrm{BH}}` (`\label{lem:bf_ref}`,
`appendix.tex:2616-2617`). -/
noncomputable def bhPValStopTime (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    (1 + (#(@Finset.filter (Fin n)
      (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ)) /
    max (#(@Finset.filter (Fin m) (fun j ↦ t ≤ S (dt j).1 (dt j).2)
      (Classical.decPred _) Finset.univ) : ℝ) 1 *
    ((m : ℝ) / ((n : ℝ) + 1)) ≤ q)

theorem bhPValStopTime_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    bhPValStopTime S q dc dt =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        (1 + (#(@Finset.filter (Fin n)
          (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ)) /
        max (#(@Finset.filter (Fin m) (fun j ↦ t ≤ S (dt j).1 (dt j).2)
          (Classical.decPred _) Finset.univ) : ℝ) 1 *
        ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) := by rfl

private noncomputable def pvalAtThreshold (S : 𝒳 → ℝ → ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (t : ℝ) : ℝ :=
  (1 + (#(@Finset.filter (Fin n)
    (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
    (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1)

private lemma pvalAtThreshold_test_eq (S : 𝒳 → ℝ → ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    pvalAtThreshold S dc (S (dt j).1 (dt j).2) = conformalPValue S dc dt j := by
  rw [pvalAtThreshold, conformalPValue_def]

private lemma antitone_pvalAtThreshold (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ) :
    Antitone (pvalAtThreshold S dc) := by
  intro t₁ t₂ ht
  rw [pvalAtThreshold, pvalAtThreshold]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard :
      (#(@Finset.filter (Fin n)
          (fun i ↦ t₂ ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) ≤
        (#(@Finset.filter (Fin n)
          (fun i ↦ t₁ ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) := by
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨ht.trans hi.1, hi.2⟩
  linarith

private noncomputable def testAbove (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ) (t : ℝ) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ t ≤ S (dt j).1 (dt j).2) (Classical.decPred _) Finset.univ

private lemma bhStopCond_iff_le_bhThreshold (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (hm : 0 < m) {t : ℝ}
    (hJ : (testAbove S dt t).Nonempty) :
    ((1 + (#(@Finset.filter (Fin n)
        (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) : ℝ)) /
      max (#(testAbove S dt t) : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) ↔
      pvalAtThreshold S dc t ≤ Statistics.bhThreshold (Fin m) q #(testAbove S dt t) := by
  have hk₁ : (1 : ℝ) ≤ (#(testAbove S dt t) : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hJ
  have hk_pos : (0 : ℝ) < (#(testAbove S dt t) : ℝ) := lt_of_lt_of_le zero_lt_one hk₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [max_eq_left hk₁, Statistics.bhThreshold_def, Fintype.card_fin]
  have hring :
      (1 + (#(@Finset.filter (Fin n)
          (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ)) /
        (#(testAbove S dt t) : ℝ) * ((m : ℝ) / ((n : ℝ) + 1)) =
        pvalAtThreshold S dc t * (m : ℝ) / (#(testAbove S dt t) : ℝ) := by
    rw [pvalAtThreshold]
    ring
  rw [hring, div_le_iff₀ hk_pos, le_div_iff₀ hm_pos]

private lemma card_testAbove_le_bhCount (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (hm : 0 < m) {t : ℝ}
    (hJ : (testAbove S dt t).Nonempty)
    (hcond : (1 + (#(@Finset.filter (Fin n)
        (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) : ℝ)) /
      max (#(testAbove S dt t) : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) :
    #(testAbove S dt t) ≤ Statistics.bhCount q (conformalPValue S dc dt) := by
  classical
  have hg : pvalAtThreshold S dc t ≤ Statistics.bhThreshold (Fin m) q #(testAbove S dt t) :=
    (bhStopCond_iff_le_bhThreshold S q dc dt hm hJ).mp hcond
  rw [Statistics.bhCount_def]
  refine Statistics.le_stepUpCount_of_le_card_filter _ _ (Finset.one_le_card.mpr hJ)
    (Finset.card_le_univ _) ?_
  refine Finset.card_le_card fun j hj ↦ ?_
  have htj : t ≤ S (dt j).1 (dt j).2 := by
    simpa [testAbove] using hj
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ j,
    (pvalAtThreshold_test_eq S dc dt j).symm.trans_le
      ((antitone_pvalAtThreshold S dc htj).trans hg)⟩

/-- Stopping-time reformulation of Benjamini--Hochberg conformal p-value selection
(`\label{lem:bf_ref}`, `appendix.tex:2610-2666`): `\widehat{\mathcal{S}}_{\mathrm{BH}}` coincides
with `\{j \in [m] : \widehat{S}_{n+j} \ge T^{\mathrm{BH}}\}` without any tie-free assumption. -/
theorem bhPValSelection_eq_tilde (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    bhPValSelection S q dc dt =
      @Finset.filter (Fin m)
        (fun j ↦ bhPValStopTime S q dc dt ≤ (S (dt j).1 (dt j).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j
    exact Fin.elim0 j
  set kStar := Statistics.bhCount q (conformalPValue S dc dt)
  rcases Nat.eq_zero_or_pos kStar with hk0 | hk_pos
  · have hemptyL : bhPValSelection S q dc dt = ∅ := by
      rw [bhPValSelection_def, Statistics.bhRejectionSet_def, Statistics.stepUpSet_eq_empty_iff,
        ← Statistics.bhCount_def]
      exact hk0
    rw [hemptyL]
    symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bhPValStopTime_def] at hj
    obtain ⟨t₀, _, hPt₀, ht₀j, _⟩ := exists_mem_le_of_finiteThresholdInf_le_coe hj
    have hj_mem : j ∈ testAbove S dt t₀ := by simpa [testAbove] using ht₀j
    have hcard_le : #(testAbove S dt t₀) ≤ kStar :=
      card_testAbove_le_bhCount S q dc dt hm ⟨j, hj_mem⟩ hPt₀
    have hcard_pos : 1 ≤ #(testAbove S dt t₀) := Finset.one_le_card.mpr ⟨j, hj_mem⟩
    omega
  · have hq_pos : 0 < q := by
      have hle_filt := Statistics.stepUpCount_le_card_filter_of_pos
        (Statistics.bhThreshold (Fin m) q) (conformalPValue S dc dt)
        (by rwa [← Statistics.bhCount_def])
      rw [← Statistics.bhCount_def] at hle_filt
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hle_filt)
      rw [Finset.mem_filter] at hj₀
      have hp_pos : 0 < conformalPValue S dc dt j₀ := conformalPValue_pos S dc dt j₀
      have hτ_pos : 0 < Statistics.bhThreshold (Fin m) q kStar := lt_of_lt_of_le hp_pos hj₀.2
      rw [Statistics.bhThreshold_def, Fintype.card_fin,
        div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm)] at hτ_pos
      exact pos_of_mul_pos_left hτ_pos (Nat.cast_nonneg kStar)
    set B := bhPValSelection S q dc dt with hB_def
    have hcard_B : #B = kStar := by
      rw [hB_def, bhPValSelection_def, Statistics.card_bhRejectionSet hq_pos.le]
    have hB_ne : B.Nonempty := Finset.card_pos.mp (hcard_B ▸ hk_pos)
    let imgB := B.image fun j ↦ S (dt j).1 (dt j).2
    set sStar : ℝ := imgB.min' (hB_ne.image _) with hsStar_def
    obtain ⟨jStar, hjStarB, hjStarEq⟩ :
        ∃ jStar ∈ B, S (dt jStar).1 (dt jStar).2 = sStar := by
      rw [hsStar_def]
      exact Finset.mem_image.mp (Finset.min'_mem imgB (hB_ne.image _))
    have hJ_sStar : testAbove S dt sStar = B := by
      ext j
      simp only [testAbove, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        rw [hB_def, mem_bhPValSelection_iff]
        have hp_jStar : conformalPValue S dc dt jStar ≤ Statistics.bhThreshold (Fin m) q kStar :=
          ((mem_bhPValSelection_iff S q dc dt jStar).mp (hB_def ▸ hjStarB)).2
        refine ⟨hk_pos, ?_⟩
        calc conformalPValue S dc dt j
            = pvalAtThreshold S dc (S (dt j).1 (dt j).2) :=
              (pvalAtThreshold_test_eq S dc dt j).symm
          _ ≤ pvalAtThreshold S dc sStar := antitone_pvalAtThreshold S dc hle
          _ = conformalPValue S dc dt jStar := by rw [← hjStarEq, pvalAtThreshold_test_eq]
          _ ≤ Statistics.bhThreshold (Fin m) q kStar := hp_jStar
      · intro hjB
        rw [hsStar_def]
        exact Finset.min'_le imgB _ (Finset.mem_image_of_mem _ hjB)
    have hcond_sStar :
        (1 + (#(@Finset.filter (Fin n)
            (fun i ↦ sStar ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
            (Classical.decPred _) Finset.univ) : ℝ)) /
          max (#(testAbove S dt sStar) : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q := by
      rw [bhStopCond_iff_le_bhThreshold S q dc dt hm (hJ_sStar ▸ hB_ne), hJ_sStar, hcard_B,
        ← hjStarEq, pvalAtThreshold_test_eq]
      exact ((mem_bhPValSelection_iff S q dc dt jStar).mp (hB_def ▸ hjStarB)).2
    have hstop_le_sStar : bhPValStopTime S q dc dt ≤ (sStar : WithTop ℝ) := by
      rw [bhPValStopTime_def, ← hjStarEq]
      exact finiteThresholdInf_le_coe_of_mem (test_mem_pvalScorePool S dc dt jStar)
        (hjStarEq ▸ hcond_sStar)
    rw [bhPValStopTime_def] at hstop_le_sStar
    obtain ⟨t₀, _, hPt₀, ht₀_le_sStar, ht₀_eq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe hstop_le_sStar
    have hRHS :
        @Finset.filter (Fin m)
          (fun j ↦ bhPValStopTime S q dc dt ≤ (S (dt j).1 (dt j).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ = testAbove S dt t₀ := by
      ext j
      simp [bhPValStopTime_def, ← ht₀_eq, WithTop.coe_le_coe, testAbove]
    rw [hRHS]
    have hsub : B ⊆ testAbove S dt t₀ := by
      rw [← hJ_sStar]
      intro j hj
      simp only [testAbove, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ht₀_le_sStar.trans hj
    have hJ_t₀_ne : (testAbove S dt t₀).Nonempty := hB_ne.mono hsub
    have hcard_t₀ : #(testAbove S dt t₀) ≤ #B :=
      hcard_B ▸ card_testAbove_le_bhCount S q dc dt hm hJ_t₀_ne hPt₀
    exact Finset.eq_of_subset_of_card_le hsub hcard_t₀

/-- Elementwise form of `bhPValSelection_eq_tilde`: test unit `j` is selected by the BH conformal
p-value rule if and only if its selection score lies at or above `bhPValStopTime S q dc dt`. -/
theorem mem_bhPValSelection_iff_stopTime_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    j ∈ bhPValSelection S q dc dt ↔
      bhPValStopTime S q dc dt ≤ (S (dt j).1 (dt j).2 : WithTop ℝ) := by
  rw [bhPValSelection_eq_tilde]
  simp

end BHSelection

/-! ### Swapped BH stopping time, two-regime reference sets, and tractable prediction sets -/

section BHReferenceSetReduction

variable {𝒳 : Type*} {n m : ℕ}

private lemma card_filter_univ_eq_erase_add_ite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → Prop) (i : κ) :
    (#(@Finset.filter κ p (Classical.decPred _) Finset.univ) : ℝ) =
      (#(@Finset.filter κ p (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
        @ite ℝ (p i) (Classical.propDecidable _) 1 0 := by
  classical
  have hconv₁ :
      @Finset.filter κ p (Classical.decPred _) Finset.univ = Finset.univ.filter p := by congr!
  have hconv₂ :
      @Finset.filter κ p (Classical.decPred _) (Finset.univ.erase i) =
        (Finset.univ.erase i).filter p := by congr!
  have hite : @ite ℝ (p i) (Classical.propDecidable _) 1 0 = if p i then 1 else 0 := by congr!
  rw [hconv₁, hconv₂, hite]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  split_ifs with hp
  · have hni : i ∉ (Finset.univ.erase i).filter p := by simp
    rw [Finset.card_insert_of_notMem hni]
    push_cast
    ring
  · ring

/-- Swapped BH stopping time `T^{\mathrm{swap}(i,j)}(y)` (`appendix.tex:1022-1025`) after swapping
calibration unit `i` with test unit `j` at hypothesized outcome `y`. -/
noncomputable def bhSwapStopTime (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    (1 + (#(@Finset.filter (Fin n)
      (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
      (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
      @ite ℝ (t ≤ S (dt j).1 (dt j).2 ∧ y ≤ (dt j).2) (Classical.propDecidable _) 1 0) /
    max (@ite ℝ (t ≤ S (dc i).1.1 (dc i).1.2) (Classical.propDecidable _) 1 0 +
      (#(@Finset.filter (Fin m) (fun ℓ ↦ t ≤ S (dt ℓ).1 (dt ℓ).2)
        (Classical.decPred _) (Finset.univ.erase j)) : ℝ)) 1 *
    ((m : ℝ) / ((n : ℝ) + 1)) ≤ q)

theorem bhSwapStopTime_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    bhSwapStopTime S q dc dt i j y =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        (1 + (#(@Finset.filter (Fin n)
          (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
          (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
          @ite ℝ (t ≤ S (dt j).1 (dt j).2 ∧ y ≤ (dt j).2) (Classical.propDecidable _) 1 0) /
        max (@ite ℝ (t ≤ S (dc i).1.1 (dc i).1.2) (Classical.propDecidable _) 1 0 +
          (#(@Finset.filter (Fin m) (fun ℓ ↦ t ≤ S (dt ℓ).1 (dt ℓ).2)
            (Classical.decPred _) (Finset.univ.erase j)) : ℝ)) 1 *
        ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) := by rfl

/-- Evaluating `bhPValStopTime` on the swapped calibration and test datasets yields
`bhSwapStopTime` (`appendix.tex:1022-1025`). -/
theorem bhSwapStopTime_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    bhPValStopTime S q (swapCalib dc dt i j y) (swapTest dc dt i j) =
      bhSwapStopTime S q dc dt i j y := by
  rw [bhPValStopTime_def, bhSwapStopTime_def, pvalScorePool_swap]
  congr 1
  ext t
  rw [card_filter_univ_eq_erase_add_ite _ i, card_filter_univ_eq_erase_add_ite _ j, ← add_assoc]
  have herase_n :
      @Finset.filter (Fin n)
        (fun ℓ ↦ t ≤ S (swapCalib dc dt i j y ℓ).1.1 (swapCalib dc dt i j y ℓ).1.2 ∧
          (swapCalib dc dt i j y ℓ).2 ≤ (swapCalib dc dt i j y ℓ).1.2)
        (Classical.decPred _) (Finset.univ.erase i) =
      @Finset.filter (Fin n)
        (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
        (Classical.decPred _) (Finset.univ.erase i) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right fun hℓi ↦ by rw [swapCalib_of_ne dc dt j y hℓi]
  have herase_m :
      @Finset.filter (Fin m)
        (fun ℓ ↦ t ≤ S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2)
        (Classical.decPred _) (Finset.univ.erase j) =
      @Finset.filter (Fin m)
        (fun ℓ ↦ t ≤ S (dt ℓ).1 (dt ℓ).2)
        (Classical.decPred _) (Finset.univ.erase j) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right fun hℓj ↦ by rw [swapTest_of_ne dc dt i hℓj]
  rw [herase_n, herase_m, swapCalib_self, swapTest_self,
    add_comm (#(@Finset.filter (Fin m) (fun ℓ ↦ t ≤ S (dt ℓ).1 (dt ℓ).2)
      (Classical.decPred _) (Finset.univ.erase j)) : ℝ)]

/-- Stopping-time characterization of the swapped BH selection set
`\widehat{\mathcal{S}}^{\mathrm{swap}(i,j)}(y)` (`appendix.tex:1020-1025`). -/
theorem swapSelection_bhPValSelection_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    swapSelection (bhPValSelection S q) dc dt i j y =
      @Finset.filter (Fin m)
        (fun ℓ ↦ bhSwapStopTime S q dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ := by
  rw [swapSelection_def, bhPValSelection_eq_tilde, bhSwapStopTime_eq]

/-- Candidate BH stopping-time threshold `T_j^{\mathrm{BH}}(k, \ell)` (`\label{eq:bh_T}`,
`implementation.tex:281-288`). -/
noncomputable def bhPValThreshold (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    ((ℓ : ℝ) + (#(@Finset.filter (Fin n)
      (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ) +
      (k : ℝ) * @ite ℝ (t ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0) /
    (1 + (#(@Finset.filter (Fin m) (fun r ↦ t ≤ S (dt r).1 (dt r).2)
      (Classical.decPred _) (Finset.univ.erase j)) : ℝ)) *
    ((m : ℝ) / ((n : ℝ) + 1)) ≤ q)

theorem bhPValThreshold_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) :
    bhPValThreshold S q dc dt j k ℓ =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        ((ℓ : ℝ) + (#(@Finset.filter (Fin n)
          (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) +
          (k : ℝ) * @ite ℝ (t ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0) /
        (1 + (#(@Finset.filter (Fin m) (fun r ↦ t ≤ S (dt r).1 (dt r).2)
          (Classical.decPred _) (Finset.univ.erase j)) : ℝ)) *
        ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) := by rfl

/-- Closed-form two-regime BH reference set `\widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, k}`
(`\label{eq:conf_pval_ref}`, `implementation.tex:274-279`). -/
noncomputable def bhPValRefSet (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) :
    Finset (Fin n) :=
  @Finset.filter (Fin n)
      (fun i ↦ (dc i).2 ≤ (dc i).1.2 ∧
        bhPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ bhPValThreshold S q dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ ∪
    @Finset.filter (Fin n)
      (fun i ↦ (dc i).1.2 < (dc i).2 ∧
        bhPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ bhPValThreshold S q dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ

theorem bhPValRefSet_def (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) :
    bhPValRefSet S q 𝔖 dc dt j k =
      @Finset.filter (Fin n)
          (fun i ↦ (dc i).2 ≤ (dc i).1.2 ∧
            bhPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ bhPValThreshold S q dc dt j k 0 ≤
                (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ ∪
        @Finset.filter (Fin n)
          (fun i ↦ (dc i).1.2 < (dc i).2 ∧
            bhPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ bhPValThreshold S q dc dt j k 1 ≤
                (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_bhPValRefSet_iff (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) (i : Fin n) :
    i ∈ bhPValRefSet S q 𝔖 dc dt j k ↔
      ((dc i).2 ≤ (dc i).1.2 ∧
        bhPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ bhPValThreshold S q dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) ∨
      ((dc i).1.2 < (dc i).2 ∧
        bhPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ bhPValThreshold S q dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) := by
  simp [bhPValRefSet_def]

private lemma finiteThresholdInf_eq_of_min_le_coe {calT : Finset ℝ} {P Q : ℝ → Prop} {x : ℝ}
    (hPQ : ∀ t ≤ x, P t ↔ Q t)
    (hmin : min (finiteThresholdInf calT P) (finiteThresholdInf calT Q) ≤ (x : WithTop ℝ)) :
    finiteThresholdInf calT P = finiteThresholdInf calT Q := by
  rcases le_total (finiteThresholdInf calT P) (finiteThresholdInf calT Q) with hle | hle
  · obtain ⟨t₀, ht₀, hPt₀, ht₀x, heq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe (min_eq_left hle ▸ hmin)
    exact le_antisymm hle
      ((finiteThresholdInf_le_coe_of_mem ht₀ ((hPQ t₀ ht₀x).mp hPt₀)).trans_eq heq)
  · obtain ⟨t₀, ht₀, hQt₀, ht₀x, heq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe (min_eq_right hle ▸ hmin)
    exact le_antisymm
      ((finiteThresholdInf_le_coe_of_mem ht₀ ((hPQ t₀ ht₀x).mpr hQt₀)).trans_eq heq) hle

private lemma max_one_add_nat_eq (c : ℕ) : max (1 + (c : ℝ)) 1 = 1 + (c : ℝ) :=
  max_eq_left (le_add_of_nonneg_right (Nat.cast_nonneg c))

/-- First BH stopping-time identity for `y \le c_{n+j}` (`\label{lemma:bh_smally}`,
`appendix.tex:1039-1076`): when `Y_i \le c_i` and
`\min(T_j^{\mathrm{BH}}(1, 0), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, we have
`T_j^{\mathrm{BH}}(1, 0) = T^{\mathrm{swap}(i,j)}(y)`. -/
theorem bhSwapStopTime_eq_one_zero_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (bhPValThreshold S q dc dt j 1 0) (bhSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    bhPValThreshold S q dc dt j 1 0 = bhSwapStopTime S q dc dt i j y := by
  rw [bhPValThreshold_def, bhSwapStopTime_def] at hmin ⊢
  refine finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin
  rw [card_filter_univ_eq_erase_add_ite _ i]
  simp only [ht, hi, and_self, ↓reduceIte, hy, and_true, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, max_one_add_nat_eq]
  rw [add_comm _ 1]

/-- Second BH stopping-time identity for `y \le c_{n+j}` (`\label{lemma:bh_smally}`,
`appendix.tex:1080-1120`): when `c_i < Y_i` and
`\min(T_j^{\mathrm{BH}}(1, 1), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, we have
`T_j^{\mathrm{BH}}(1, 1) = T^{\mathrm{swap}(i,j)}(y)`. -/
theorem bhSwapStopTime_eq_one_one_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).1.2 < (dc i).2)
    (hmin : min (bhPValThreshold S q dc dt j 1 1) (bhSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    bhPValThreshold S q dc dt j 1 1 = bhSwapStopTime S q dc dt i j y := by
  rw [bhPValThreshold_def, bhSwapStopTime_def] at hmin ⊢
  refine finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin
  rw [card_filter_univ_eq_erase_add_ite _ i]
  simp [not_le_of_gt hi, ht, hy]

/-- First BH stopping-time identity for `c_{n+j} < y` (`\label{lemma:bh_bigy}`,
`appendix.tex:1170-1240`): when `Y_i \le c_i` and
`\min(T_j^{\mathrm{BH}}(0, 0), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, we have
`T_j^{\mathrm{BH}}(0, 0) = T^{\mathrm{swap}(i,j)}(y)`. -/
theorem bhSwapStopTime_eq_zero_zero_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (bhPValThreshold S q dc dt j 0 0) (bhSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    bhPValThreshold S q dc dt j 0 0 = bhSwapStopTime S q dc dt i j y := by
  rw [bhPValThreshold_def, bhSwapStopTime_def] at hmin ⊢
  refine finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin
  rw [card_filter_univ_eq_erase_add_ite _ i]
  have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
  simp only [ht, hi, and_self, ↓reduceIte, hny, and_false, Nat.cast_zero, zero_add,
    zero_mul, add_zero, max_one_add_nat_eq]
  rw [add_comm _ 1]

/-- Second BH stopping-time identity for `c_{n+j} < y` (`\label{lemma:bh_bigy}`,
`appendix.tex:1250-1420`): when `c_i < Y_i` and
`\min(T_j^{\mathrm{BH}}(0, 1), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, we have
`T_j^{\mathrm{BH}}(0, 1) = T^{\mathrm{swap}(i,j)}(y)`. -/
theorem bhSwapStopTime_eq_zero_one_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).1.2 < (dc i).2)
    (hmin : min (bhPValThreshold S q dc dt j 0 1) (bhSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    bhPValThreshold S q dc dt j 0 1 = bhSwapStopTime S q dc dt i j y := by
  rw [bhPValThreshold_def, bhSwapStopTime_def] at hmin ⊢
  refine finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin
  rw [card_filter_univ_eq_erase_add_ite _ i]
  simp [not_le_of_gt hi, ht, not_le_of_gt hy]

private lemma refSet_bhPValSelection_eq_of_stopTime_cases (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (y : ℝ) (k : ℕ)
    (hle : ∀ i : Fin n, (dc i).2 ≤ (dc i).1.2 →
      min (bhPValThreshold S q dc dt j k 0) (bhSwapStopTime S q dc dt i j y) ≤
        (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) →
      bhPValThreshold S q dc dt j k 0 = bhSwapStopTime S q dc dt i j y)
    (hgt : ∀ i : Fin n, (dc i).1.2 < (dc i).2 →
      min (bhPValThreshold S q dc dt j k 1) (bhSwapStopTime S q dc dt i j y) ≤
        (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) →
      bhPValThreshold S q dc dt j k 1 = bhSwapStopTime S q dc dt i j y) :
    refSet (bhPValSelection S q) 𝔖 dc dt j y = bhPValRefSet S q 𝔖 dc dt j k := by
  ext i
  rw [mem_refSet_iff, swapSelection_bhPValSelection_eq, mem_bhPValRefSet_iff]
  have hj_mem :
      j ∈ @Finset.filter (Fin m)
        (fun ℓ ↦ bhSwapStopTime S q dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ ↔
        bhSwapStopTime S q dc dt i j y ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) := by
    simp [swapTest_self]
  rw [hj_mem]
  rcases le_or_gt (dc i).2 (dc i).1.2 with hi | hi
  · have hni : ¬((dc i).1.2 < (dc i).2) := not_lt_of_ge hi
    refine ⟨fun ⟨hsw, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (hle i hi (min_le_of_right_le hsw)).symm ▸ Or.inl ⟨hi, hsw, hS⟩
    · rcases h with ⟨_, hth, hS⟩ | ⟨hlt, _⟩
      · exact hle i hi (min_le_of_left_le hth) ▸ ⟨hth, hS⟩
      · exact False.elim (hni hlt)
  · have hni : ¬((dc i).2 ≤ (dc i).1.2) := not_le_of_gt hi
    refine ⟨fun ⟨hsw, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (hgt i hi (min_le_of_right_le hsw)).symm ▸ Or.inr ⟨hi, hsw, hS⟩
    · rcases h with ⟨hle', _⟩ | ⟨_, hth, hS⟩
      · exact False.elim (hni hle')
      · exact hgt i hi (min_le_of_left_le hth) ▸ ⟨hth, hS⟩

/-- Reference-set simplification for BH conformal p-value selection when `c_{n+j} < y`
(`\label{prop:general_conf_pval}`, `implementation.tex:274`, `appendix.tex:1165-1420`):
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, 0}`. -/
theorem refSet_bhPValSelection_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ}
    (hy : (dt j).2 < y) :
    refSet (bhPValSelection S q) 𝔖 dc dt j y = bhPValRefSet S q 𝔖 dc dt j 0 :=
  refSet_bhPValSelection_eq_of_stopTime_cases S q 𝔖 dc dt j y 0
    (fun i hi hmin ↦ bhSwapStopTime_eq_zero_zero_of_le S q dc dt i j hy hi hmin)
    (fun i hi hmin ↦ bhSwapStopTime_eq_zero_one_of_gt S q dc dt i j hy hi hmin)

/-- Reference-set simplification for BH conformal p-value selection when `y \le c_{n+j}`
(`\label{prop:general_conf_pval}`, `implementation.tex:275`, `appendix.tex:1035-1160`):
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, 1}`. -/
theorem refSet_bhPValSelection_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ}
    (hy : y ≤ (dt j).2) :
    refSet (bhPValSelection S q) 𝔖 dc dt j y = bhPValRefSet S q 𝔖 dc dt j 1 :=
  refSet_bhPValSelection_eq_of_stopTime_cases S q 𝔖 dc dt j y 1
    (fun i hi hmin ↦ bhSwapStopTime_eq_one_zero_of_le S q dc dt i j hy hi hmin)
    (fun i hi hmin ↦ bhSwapStopTime_eq_one_one_of_gt S q dc dt i j hy hi hmin)

/-- Combined two-regime reference-set reduction for Benjamini--Hochberg conformal p-value
selection (`\label{prop:general_conf_pval}`, `implementation.tex:264-290`): for every
`y \in \mathbb{R}`, `\widehat{\mathcal{R}}_{n+j}(y)` equals
`\widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, 0}` when `c_{n+j} < y` and
`\widehat{\mathcal{R}}_{n+j}^{\mathrm{BH}, 1}` when `y \le c_{n+j}`. -/
theorem refSet_bhPValSelection_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (bhPValSelection S q) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (bhPValRefSet S q 𝔖 dc dt j 0) (bhPValRefSet S q 𝔖 dc dt j 1) := by
  classical
  have hite :
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (bhPValRefSet S q 𝔖 dc dt j 0) (bhPValRefSet S q 𝔖 dc dt j 1) =
      if (dt j).2 < y then bhPValRefSet S q 𝔖 dc dt j 0
      else bhPValRefSet S q 𝔖 dc dt j 1 := by congr!
  rw [hite]
  split_ifs with hy
  · exact refSet_bhPValSelection_of_gt S q 𝔖 dc dt j hy
  · exact refSet_bhPValSelection_of_le S q 𝔖 dc dt j (le_of_not_gt hy)

/-- Closed-form two-regime JOMI prediction set for Benjamini--Hochberg conformal p-value
selection (`\label{alg:pval_fix}`, `implementation.tex:312-336`). -/
def bhPValPredictionSet (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) : Set ℝ :=
  {y : ℝ | (dt j).2 < y ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 0)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} ∪
    {y : ℝ | y ≤ (dt j).2 ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 1)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)}

theorem bhPValPredictionSet_def (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) :
    bhPValPredictionSet V S q 𝔖 dc dt α j =
      {y : ℝ | (dt j).2 < y ∧
          (V (dt j).1 y : EReal) ≤
            augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 0)
              (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} ∪
        {y : ℝ | y ≤ (dt j).2 ∧
          (V (dt j).1 y : EReal) ≤
            augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 1)
              (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} := by rfl

@[simp, grind =]
theorem mem_bhPValPredictionSet_iff (V S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (α : ℝ) (j : Fin m) (y : ℝ) :
    y ∈ bhPValPredictionSet V S q 𝔖 dc dt α j ↔
      ((dt j).2 < y ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 0)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) ∨
      (y ≤ (dt j).2 ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (bhPValRefSet S q 𝔖 dc dt j 1)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) := by rfl

/-- Exact agreement between `jomiPredictionSet` (with nonconformity score `V` lifted to
`(X_k, c_k) \in \mathcal{X} \times \mathbb{R}`) and the closed-form two-regime BH prediction set
`bhPValPredictionSet` (`\label{alg:pval_fix}`, `implementation.tex:312-336`). -/
theorem jomiPredictionSet_bhPValSelection_eq (V S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (α : ℝ) (j : Fin m) :
    jomiPredictionSet (fun xc : 𝒳 × ℝ ↦ V xc.1) (bhPValSelection S q) 𝔖 dc dt α j =
      bhPValPredictionSet V S q 𝔖 dc dt α j := by
  ext y
  rw [mem_jomiPredictionSet_iff, mem_bhPValPredictionSet_iff]
  rcases lt_or_ge (dt j).2 y with hy | hy
  · rw [refSet_bhPValSelection_of_gt S q 𝔖 dc dt j hy]
    have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
    simp [hy, hny]
  · rw [refSet_bhPValSelection_of_le S q 𝔖 dc dt j hy]
    have hny : ¬((dt j).2 < y) := not_lt_of_ge hy
    simp [hy, hny]

end BHReferenceSetReduction

end Papers.arxiv_2403_03868
