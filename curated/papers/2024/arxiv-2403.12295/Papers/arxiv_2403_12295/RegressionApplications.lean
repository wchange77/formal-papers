module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.RegressionExclusion

/-!
# Length-Restricted, One-Sided, and Joint Regression Applications of `InfoSP`

Formalizes Section 4.2 (`\label{cor:length}` and unnumbered CQR remark), Appendix I
(`\label{cor:JConesided}` and `\label{subsec-yeast}`), and a continuous joint non-vacuity witness
for Gazin, Heller, Marandon, and Roquain, *Selecting informative conformal prediction sets with
false coverage rate control* (`arXiv:2403.12295v2`,
`GHRM24_Rev.tex`), re-exporting interval-exclusion and directional
FDR applications via `Papers.«arxiv-2403.12295».RegressionExclusion`:

1. **Length-restricted prediction intervals** (Section 4.2, Corollary `\label{cor:length}` and
   unnumbered CQR remark): all three guarantees under exchangeability and i.i.d. sampling for
   locally weighted and CQR scores on the downward-closed collection
   $\mathcal{I} = \{C \subseteq \mathbb{R} \mid \mathrm{vol}(C) \le 2\lambda_0\}$
   (`cor_length_infoSP`, `cor_length_infoSP_iid`, `rem_length_cqr_infoSP`), almost-sure equivalence
   and all three guarantees for the literal strictly-positive-width collection
   $\mathcal{I}_{>0} = \{[a, b] \subset \mathbb{R} \mid 0 < b - a \le 2\lambda_0\}$ in the i.i.d.
   locally weighted model (`cor_length_literal_iid_infoSP`), and disproofs showing that
   $\mathcal{I}_{>0}$ fails interval downward closure and refutes part (i) of the CQR length remark
   with probability $1/2$ on a continuous i.i.d. model
   (`rem_length_cqr_literal_iid_counterexample`).
2. **One-sided Jin–Candès selection and yeast promoter exclusion** (Appendix I, Corollary
   `\label{cor:JConesided}` and Section `\label{subsec-yeast}`): adjusted $p$-value formula and all
   four guarantees for any antitone measurable score excluding $(-\infty, y_0]$, the one-sided
   residual score $(\mu(x) - y)/\sigma(x)$, and the locally weighted exclusion formula for
   $[a, +\infty)$.
3. **Concrete continuous joint non-vacuity witness** (`regression_applications_nonvacuous`):
   independent uniform $[0, 1]$ covariates and responses ($n = 2$, $m = 2$, $\alpha = 1/2$)
   jointly realizing `cor_abexcluded_infoSP`, `cor_length_infoSP`, `cor_JConesided_infoSP`, and
   `rem_predictionInterval_dirFDR_le`.

## Main declarations

- Length-restricted intervals and statement-discrepancy analysis:
  `lengthPosInterval_not_intervalDownwardClosed`,
  `adjustedPValue_lengthPos_ne_formula_at_zero_score`,
  `infoSPSelection_length_locallyWeighted`,
  `infoSPProc_pred_length_locallyWeighted`,
  `width_pos_infoSPProc_length_locallyWeighted`,
  `adjustedPValue_lengthPos_eq_length_locallyWeighted_of_pos`,
  `cor_length_infoSP`, `cor_length_infoSP_iid`,
  `cor_length_literal_iid_infoSP`, `infoSPSelection_length_cqr`,
  `infoSPProc_pred_length_cqr`, `rem_length_cqr_infoSP`,
  `rem_length_cqr_literal_iid_counterexample`.
- One-sided Jin–Candès selection and yeast promoter exclusion:
  `informativeFDP_excludeIic`, `adjustedPValue_excludeIic_of_antitone`,
  `infoSPSelection_excludeIic_of_antitone`,
  `infoSPProc_pred_excludeIic_of_antitone`, `cor_JConesided_infoSP`,
  `cor_JConesided_infoSP_iid`, `oneSidedResidualScore`,
  `antitone_oneSidedResidualScore`,
  `adjustedPValue_excludeIci_locallyWeighted`.
- Concrete witness: `regression_applications_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex` (`arXiv:2403.12295v2`):
- Section 4.1 (`\label{cor:abexcluded}`, `\label{rem-excludingintervals-scores}`) and Appendix B
  (`\label{rem:predictioninterval}`): re-exported from `RegressionExclusion`.
- Section 4.2, Corollary `\label{cor:length}` (lines 767--778) and unnumbered CQR remark
  (lines 790--795): `infoSPSelection_length_locallyWeighted`,
  `infoSPProc_pred_length_locallyWeighted`, `width_pos_infoSPProc_length_locallyWeighted`,
  `adjustedPValue_lengthPos_eq_length_locallyWeighted_of_pos`, `cor_length_infoSP`,
  `cor_length_infoSP_iid`, `cor_length_literal_iid_infoSP`, `infoSPSelection_length_cqr`,
  `infoSPProc_pred_length_cqr`, `rem_length_cqr_infoSP`,
  `rem_length_cqr_literal_iid_counterexample`.
- Appendix I (`\label{sec:JCselect}`), Corollary `\label{cor:JConesided}` (lines 1720--1738) and
  Section `\label{subsec-yeast}` (lines 1784--1786): `informativeFDP_excludeIic`,
  `adjustedPValue_excludeIic_of_antitone`, `infoSPSelection_excludeIic_of_antitone`,
  `infoSPProc_pred_excludeIic_of_antitone`, `cor_JConesided_infoSP`,
  `cor_JConesided_infoSP_iid`, `oneSidedResidualScore`, `antitone_oneSidedResidualScore`,
  `adjustedPValue_excludeIci_locallyWeighted`.

## Formalization notes

In `GHRM24_Rev.tex` (`arXiv:2403.12295v2`) Section 4.2 (lines 765
and 769), the length criterion is written
$\mathcal{I}_{>0} = \{[a, b] \subset \mathbb{R} : 0 < b - a \le 2\lambda_0\}$ rather than
$\{I \text{ interval of } \mathbb{R} : |I| \le 2\lambda_0\}$ (Example `\label{ex:regression}` (2)
and Section `\label{sec:qicomput}`, line 1515). While Corollary `\label{cor:length}` holds $P$-a.s.
for $\mathcal{I}_{>0}$ in the i.i.d. locally weighted model (`cor_length_literal_iid_infoSP`),
$\mathcal{I}_{>0}$ fails interval downward closure (`lengthPosInterval_not_intervalDownwardClosed`),
disagrees with Example `\label{ex:regression2}` at zero calibration residuals
(`adjustedPValue_lengthPos_ne_formula_at_zero_score`), and fails part (i) of the CQR length remark
(lines 790--795) with probability $1/2$ on a continuous i.i.d. CQR model
(`rem_length_cqr_literal_iid_counterexample`). Using
$\{C \subseteq \mathbb{R} : \mathrm{vol}(C) \le 2\lambda_0\}$ (`cor_length_infoSP`,
`rem_length_cqr_infoSP`) holds unconditionally.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Local measurability helpers for length-restricted and one-sided criteria -/

section LocalHelpers

private theorem sUnion_excludeSet_local {𝒴 : Type*} (𝒴₀ : Set 𝒴) :
    ⋃₀ {C : Set 𝒴 | Disjoint 𝒴₀ C} = 𝒴₀ᶜ := by
  ext y; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact ⟨fun ⟨_, hdisj, hyC⟩ hy0 ↦ Set.disjoint_left.mp hdisj hy0 hyC,
    fun hy ↦ ⟨{y}, Set.disjoint_singleton_right.mpr hy, Set.mem_singleton y⟩⟩

private theorem measurable_rank_count_local {𝒲 : Type*} [MeasurableSpace 𝒲] {n : ℕ}
    {P : Fin n → 𝒲 → Prop} (hP : ∀ r : Fin n, MeasurableSet {w : 𝒲 | P r w}) :
    Measurable fun w : 𝒲 ↦
      ((1 + #(@Finset.filter (Fin n) (fun r ↦ P r w) (Classical.decPred _) Finset.univ) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  classical
  have h_eq : (fun w : 𝒲 ↦ ((1 + #(Finset.univ.filter fun r : Fin n ↦ P r w) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ)) =
      fun w ↦ (1 + ∑ r : Fin n, if P r w then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
    funext w; rw [Finset.card_filter]; push_cast; rfl
  rw [h_eq]
  exact (measurable_const.add (Finset.measurable_fun_sum Finset.univ fun r _ ↦
    Measurable.ite (hP r) measurable_const measurable_const)).div_const _

private theorem affineAbs_iInf_rat_local {f : ℝ → ℝ} {a₀ m₀ c₀ : ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ y, f y = a₀ * |y - m₀| + c₀) : (⨅ q : ℚ, f (q : ℝ)) = c₀ := by
  have hbdd : BddBelow (Set.range fun q : ℚ ↦ f (q : ℝ)) :=
    ⟨c₀, by rintro _ ⟨q, rfl⟩; simp only [hf]; nlinarith [abs_nonneg ((q : ℝ) - m₀)]⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_ciInf fun q ↦ by simp only [hf]; nlinarith [abs_nonneg ((q : ℝ) - m₀)])
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right m₀ (div_pos hε ha₀))
  refine (ciInf_le hbdd q).trans ?_
  simp only [hf, abs_of_pos (by linarith : (0 : ℝ) < (q : ℝ) - m₀)]
  have := (lt_div_iff₀ ha₀).mp (by linarith : (q : ℝ) - m₀ < ε / a₀)
  linarith

private theorem affineAbs_iSup_nat {f : ℝ → ℝ} {a₀ m₀ c₀ : ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ y, f y = a₀ * |y - m₀| + c₀) :
    (⨆ k : ℕ, (f ((k : ℝ) + 1) - f (k : ℝ))) = a₀ := by
  have hle : ∀ k : ℕ, f ((k : ℝ) + 1) - f (k : ℝ) ≤ a₀ := fun k ↦ by
    rw [hf, hf]
    have htri := abs_sub_abs_le_abs_sub ((k : ℝ) + 1 - m₀) ((k : ℝ) - m₀)
    rw [show ((k : ℝ) + 1 - m₀) - ((k : ℝ) - m₀) = 1 by ring, abs_one] at htri; nlinarith
  refine le_antisymm (ciSup_le hle) ?_
  let k₀ : ℕ := ⌈max m₀ 0⌉₊
  have hk₀ : m₀ ≤ (k₀ : ℝ) := (le_max_left m₀ 0).trans (Nat.le_ceil _)
  have heq : f ((k₀ : ℝ) + 1) - f (k₀ : ℝ) = a₀ := by
    rw [hf, hf, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  exact heq ▸ le_ciSup ⟨a₀, by rintro _ ⟨k, rfl⟩; exact hle k⟩ k₀

private theorem measurable_adjustedPValue_length_fullCalibPsi {n m : ℕ} {Ω 𝒳 : Type*}
    {S : ℝ → 𝒳 → ℝ} (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → ℝ)
    {lam : ℝ} {i j : Fin m} (hj : j ≠ i) (u : ℝ)
    (Afun : FullCalibCondSpace n ℝ i → ℝ) (hA_meas : Measurable Afun)
    (hform : ∀ (Xcal : Fin n → 𝒳) (Ycal : Fin n → ℝ) (x : 𝒳) (w : FullCalibCondSpace n ℝ i),
      (∀ y : ℝ, S y x = w.2 ⟨j, hj⟩ y) →
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibratedPValue S Xcal Ycal x) =
        ((1 + #(@Finset.filter (Fin n) (fun r ↦ Afun w < S (Ycal r) (Xcal r))
          (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :
    Measurable fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibPsi n i u w.1 j) := by
  classical
  let k₀ : Fin (n + 1) := descRankIdx n u
  have hv : ∀ r : Fin n, Measurable fun w : FullCalibCondSpace n ℝ i ↦ w.1 (k₀.succAbove r) :=
    fun r ↦ (measurable_pi_apply (k₀.succAbove r)).comp measurable_fst
  have h_eq : (fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibPsi n i u w.1 j)) =
      fun w ↦ ((1 + #(Finset.univ.filter fun r : Fin n ↦
        Afun w.1 < w.1.1 (k₀.succAbove r)) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    funext w
    obtain ⟨Xcal, Ycal, x, hcal, hfx, hpsi⟩ :=
      exists_fullCalibPsi_eq_fullCalibratedPValue S X Y hj u w
    rw [hpsi, hform Xcal Ycal x w.1 hfx]
    rw [show Finset.univ.filter (fun r : Fin n ↦ Afun w.1 < S (Ycal r) (Xcal r)) =
        Finset.univ.filter (fun r : Fin n ↦ Afun w.1 < w.1.1 (k₀.succAbove r)) from by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcal r, k₀]]
  rw [h_eq]
  exact (measurable_rank_count_local fun r ↦ measurableSet_lt hA_meas (hv r)).comp
    measurable_subtype_coe

end LocalHelpers

/-! ### 2. Length-restricted prediction intervals (Corollary `cor:length` & CQR remark) -/

section LengthRestricted

/-- Requiring strictly positive interval width `0 < b - a ≤ 2 * lam` violates
`IsIntervalDownwardClosed` because `∅ ⊆ [0, lam]`. -/
theorem lengthPosInterval_not_intervalDownwardClosed {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsIntervalDownwardClosed
      {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * lam ∧ C = Set.Icc a b} := by
  intro hdown
  obtain ⟨a, b, hab, _, heq⟩ := hdown Set.ordConnected_Icc Set.ordConnected_empty
    (Set.empty_subset _) ⟨0, lam, hlam, by linarith, rfl⟩
  exact Set.notMem_empty a (heq ▸ Set.left_mem_Icc.mpr hab.le)

/-- At a vanishing calibration residual (`n = 1`, `lam = 1`, `μ = 0`, `σ = 1`, `Ycal 0 = 0`),
the strictly-positive-width collection yields adjusted `p`-value `1 ≠ 1 / 2`. -/
theorem adjustedPValue_lengthPos_ne_formula_at_zero_score :
    let S := locallyWeightedScore (fun _ : Unit ↦ (0 : ℝ)) (fun _ : Unit ↦ (1 : ℝ))
    let p := fullCalibratedPValue S (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ (0 : ℝ)) ()
    let ℐ_pos : Set (Set ℝ) :=
      {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * (1 : ℝ) ∧ C = Set.Icc a b}
    adjustedPValue ℐ_pos p = 1 ∧
      adjustedPValue ℐ_pos p ≠
        ((1 + #(Finset.univ.filter fun _ : Fin 1 ↦
          (1 : ℝ) / 1 < S (0 : ℝ) ()) : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) := by
  classical
  intro S p ℐ_pos
  have hp0 : p 0 = 1 := by
    rw [show p 0 = fullCalibratedPValue S (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ (0 : ℝ)) () 0
      from rfl, fullCalibratedPValue_def]
    simp [S, locallyWeightedScore_def]
  have hp_ne : ∀ y : ℝ, y ≠ 0 → p y = 1 / 2 := fun y hy ↦ by
    rw [show p y = fullCalibratedPValue S (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ (0 : ℝ)) () y
      from rfl, fullCalibratedPValue_def]
    have hnot : ¬ S y () ≤ S (0 : ℝ) () := by
      simp only [S, locallyWeightedScore_def, sub_zero, abs_zero, div_one, not_le]
      exact abs_pos.mpr hy
    simp [hnot]
  have hno_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, conformalPredSet p t ∉ ℐ_pos := by
    intro t _ ⟨a, b, hab, _, heq⟩
    by_cases ht_half : t < 1 / 2
    · have huniv : conformalPredSet p t = Set.univ := by
        ext y; simp only [mem_conformalPredSet_iff, Set.mem_univ, iff_true]
        by_cases hy : y = 0
        · subst hy; linarith [hp0]
        · linarith [hp_ne y hy]
      rw [huniv] at heq
      have hmem : b + 1 ∈ Set.Icc a b := heq ▸ Set.mem_univ (b + 1)
      linarith [hmem.2]
    · have hge : 1 / 2 ≤ t := le_of_not_gt ht_half
      have hsub : conformalPredSet p t ⊆ {0} := fun y hy ↦ by
        rw [mem_conformalPredSet_iff] at hy; rw [Set.mem_singleton_iff]
        by_contra hy0; linarith [hp_ne y hy0]
      have ha_eq : a = 0 := Set.mem_singleton_iff.mp (hsub (heq.symm ▸ Set.left_mem_Icc.mpr hab.le))
      have hb_eq : b = 0 :=
        Set.mem_singleton_iff.mp (hsub (heq.symm ▸ Set.right_mem_Icc.mpr hab.le))
      linarith
  have hadj : adjustedPValue ℐ_pos p = 1 := by
    rw [adjustedPValue_def]
    split_ifs with hne
    · rcases hne with ⟨t, ht1, ht2⟩; exact absurd ht2 (hno_mem t ht1)
    · rfl
  refine ⟨hadj, ?_⟩
  rw [hadj, show S (0 : ℝ) () = 0 from by simp [S, locallyWeightedScore_def]]
  norm_num

/-- Deterministic selection formula for `InfoSP` with length bound
`volume C ≤ 2 * lam` (`0 < lam`) and `locallyWeightedScore μ σ`. -/
theorem infoSPSelection_length_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ) {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    let S := locallyWeightedScore μ σ
    infoSPSelection {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibP (fun _ ↦ S) X Y) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam / σ (X (testIdx i)) < S (Y (calIdx j)) (X (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ) := by
  intro S; rw [infoSPSelection_def]; congr 1; funext i
  exact adjustedPValue_length_locallyWeighted S μ σ hσ (fun _ _ ↦ rfl)
    (fun j ↦ X (calIdx j)) (fun j ↦ Y (calIdx j)) (X (testIdx i)) hlam

/-- Deterministic interval characterization: every selected
prediction set for `locallyWeightedScore μ σ` under `volume C ≤ 2 * lam` is a closed interval
`[μ x - s * σ x, μ x + s * σ x]` (`1 ≤ n_α ≤ n`) with `volume ≤ 2 * lam` and width `≤ 2 * lam`.
-/
theorem infoSPProc_pred_length_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
      (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α) :
    let S := locallyWeightedScore μ σ
    let ℐ : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
          (μ (X (testIdx i)) + s * σ (X (testIdx i))) ∧
      volume ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i) ≤ ENNReal.ofReal (2 * lam) ∧
      (μ (X (testIdx i)) + s * σ (X (testIdx i))) -
        (μ (X (testIdx i)) - s * σ (X (testIdx i))) ≤ 2 * lam := by
  intro S ℐ n_α s
  have huniv : Set.univ ∉ ℐ := by
    simp only [ℐ, Set.mem_ofPred_eq, Real.volume_univ, top_le_iff]; exact ENNReal.ofReal_ne_top
  obtain ⟨_, _, hnα1, hnαn, hinf, hpred⟩ := infoSPSelection_orderStat_bounds ℐ
    (isDownwardClosed_volumeLe _) huniv S X Y hα0 hα1 hi
  have hIcc := hpred.trans (sublevel_locallyWeighted_eq_Icc μ σ hσ (X (testIdx i)) s)
  have hvol := hinf
  rw [hIcc, Set.mem_ofPred_eq, Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    at hvol
  exact ⟨hnα1, hnαn, hIcc, hinf, hvol⟩

/-- Strict width positivity complement to `infoSPProc_pred_length_locallyWeighted`: whenever all
calibration scores are strictly positive, every selected length-restricted locally weighted
interval has strictly positive width. -/
theorem width_pos_infoSPProc_length_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    (hcal_pos : ∀ j : Fin n, 0 < locallyWeightedScore μ σ (Y (calIdx j)) (X (calIdx j)))
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
      (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α) :
    let S := locallyWeightedScore μ σ
    let ℐ : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    0 < (μ (X (testIdx i)) + s * σ (X (testIdx i))) -
      (μ (X (testIdx i)) - s * σ (X (testIdx i))) := by
  intro S ℐ n_α s
  obtain ⟨hnα1, hnαn, _, _, _⟩ := infoSPProc_pred_length_locallyWeighted hσ X Y hlam hα0 hα1 hi
  have hs_pos : 0 < s := by
    rw [show s = calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α from rfl,
      calScoreOrderStatReal_def]
    split_ifs with h
    · exact hcal_pos _
    · exact absurd ⟨hnα1, hnαn⟩ h
  have hprod : 0 < s * σ (X (testIdx i)) := mul_pos hs_pos (hσ _)
  linarith

/-- Whenever all calibration scores are strictly positive, the adjusted `p`-value for the
strictly-positive-width collection `{[a, b] | 0 < b - a ≤ 2 * lam}` coincides with that of
`{C | volume C ≤ ENNReal.ofReal (2 * lam)}`. -/
theorem adjustedPValue_lengthPos_eq_length_locallyWeighted_of_pos {n : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x) (Xcal : Fin n → 𝒳) (Ycal : Fin n → ℝ) (x : 𝒳)
    (hcal_pos : ∀ j : Fin n, 0 < locallyWeightedScore μ σ (Ycal j) (Xcal j))
    {lam : ℝ} (hlam : 0 < lam) :
    let S := locallyWeightedScore μ σ
    let p := fullCalibratedPValue S Xcal Ycal x
    adjustedPValue {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * lam ∧ C = Set.Icc a b} p =
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)} p := by
  classical
  intro S p
  let ℐ_pos : Set (Set ℝ) := {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * lam ∧ C = Set.Icc a b}
  let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
  let A_pos : Set ℝ := {t ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p t ∈ ℐ_pos}
  let A_len : Set ℝ := {t ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p t ∈ ℐ_len}
  have hemp1 : conformalPredSet p 1 = ∅ := by
    ext y
    simp only [mem_conformalPredSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
    exact fullCalibratedPValue_le_one S Xcal Ycal x y
  have h1_not_pos : (1 : ℝ) ∉ A_pos := by
    rintro ⟨_, a, b, hab, _, heq⟩
    exact Set.notMem_empty a (hemp1 ▸ heq ▸ Set.left_mem_Icc.mpr hab.le)
  have h1_len : (1 : ℝ) ∈ A_len := ⟨⟨zero_lt_one, le_rfl⟩, by simp [ℐ_len, hemp1]⟩
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      conformalPredSet p t ∈ ℐ_pos ↔ conformalPredSet p t ∈ ℐ_len := fun t ht ↦ by
    constructor
    · rintro ⟨a, b, _, hba, heq⟩
      rw [Set.mem_ofPred_eq, heq, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hba
    · intro hvol
      have hpred_er : conformalPredSet p t =
          {y : ℝ | (S y x : EReal) ≤
            calScoreOrderStat (fun j ↦ S (Ycal j) (Xcal j)) ⌈(1 - t) * ((n : ℝ) + 1)⌉₊} :=
        conformalPredSet_fullCalibratedPValue_eq_setOf_le S Xcal Ycal x ht.1.le ht.2.le
      set k : ℕ := ⌈(1 - t) * ((n : ℝ) + 1)⌉₊
      have hk1 : 1 ≤ k :=
        Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr ht.2) (by positivity))).ne'
      have hkn : k ≤ n := by
        by_contra hlt
        rw [Set.mem_ofPred_eq, hpred_er, calScoreOrderStat_of_lt _ (lt_of_not_ge hlt)] at hvol
        have huniv : {y : ℝ | (S y x : EReal) ≤ ⊤} = Set.univ := by ext y; simp
        rw [huniv, Real.volume_univ, top_le_iff] at hvol
        exact ENNReal.ofReal_ne_top hvol
      have hpred : conformalPredSet p t =
          Set.Icc (μ x - calScoreOrderStatReal (fun j ↦ S (Ycal j) (Xcal j)) k * σ x)
            (μ x + calScoreOrderStatReal (fun j ↦ S (Ycal j) (Xcal j)) k * σ x) :=
        (conformalPredSet_fullCalibratedPValue_eq_setOf_le_real S Xcal Ycal x ht.1.le ht.2.le
          hk1 hkn).trans (sublevel_locallyWeighted_eq_Icc μ σ hσ x _)
      set sk : ℝ := calScoreOrderStatReal (fun j ↦ S (Ycal j) (Xcal j)) k
      have hsk_pos : 0 < sk := by
        rw [show sk = calScoreOrderStatReal (fun j ↦ S (Ycal j) (Xcal j)) k from rfl,
          calScoreOrderStatReal_def]
        split_ifs with h
        · exact hcal_pos _
        · exact absurd ⟨hk1, hkn⟩ h
      have hprod : 0 < sk * σ x := mul_pos hsk_pos (hσ x)
      rw [Set.mem_ofPred_eq, hpred, Real.volume_Icc,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
      exact ⟨μ x - sk * σ x, μ x + sk * σ x, by linarith, hvol, hpred⟩
  have hA_eq : A_len = insert (1 : ℝ) A_pos := by
    ext t
    constructor
    · intro ht
      rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨ht.1, (hIoo t ⟨ht.1.1, hlt⟩).mpr ht.2⟩
    · rintro (rfl | ht)
      · exact h1_len
      · rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
        · exact absurd ht h1_not_pos
        · exact ⟨ht.1, (hIoo t ⟨ht.1.1, hlt⟩).mp ht.2⟩
  change adjustedPValue ℐ_pos p = adjustedPValue ℐ_len p
  rw [adjustedPValue_def, adjustedPValue_def]
  change (if A_pos.Nonempty then sInf A_pos else 1) = if A_len.Nonempty then sInf A_len else 1
  rw [hA_eq, ite_eq_left (Set.insert_nonempty 1 A_pos)]
  have hbdd : BddBelow A_pos := ⟨0, fun _ ht ↦ ht.1.1.le⟩
  by_cases hne : A_pos.Nonempty
  · rw [ite_eq_left hne, csInf_insert hbdd hne]
    obtain ⟨t₀, ht₀⟩ := hne
    exact (min_eq_right ((csInf_le hbdd ht₀).trans ht₀.1.2)).symm
  · rw [ite_eq_right hne, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem measurable_length_locallyWeighted_fullCalibPsi {n m : ℕ} {Ω 𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {i j : Fin m} (hj : j ≠ i) (u : ℝ) :
    Measurable fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ locallyWeightedScore μ σ) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibPsi n i u w.1 j) := by
  let evalY : ℝ → FullCalibCondSpace n ℝ i → ℝ := fun y w ↦ w.2 ⟨j, hj⟩ y
  have hevalY : ∀ y : ℝ, Measurable (evalY y) := fun y ↦
    (measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
  refine measurable_adjustedPValue_length_fullCalibPsi X Y hj u
    (fun w ↦ lam * (⨆ r : ℕ, (evalY ((r : ℝ) + 1) w - evalY (r : ℝ) w)))
    (measurable_const.mul (Measurable.iSup fun r : ℕ ↦ (hevalY _).sub (hevalY _)))
    fun Xcal Ycal x w hfx ↦ ?_
  rw [adjustedPValue_length_locallyWeighted _ μ σ hσ (fun _ _ ↦ rfl) Xcal Ycal x hlam]
  have hf : ∀ y : ℝ, evalY y w = (1 / σ x) * |y - μ x| + 0 := fun y ↦ by
    rw [show evalY y w = w.2 ⟨j, hj⟩ y from rfl, ← hfx y, locallyWeightedScore_def]; ring
  rw [show lam * (⨆ r : ℕ, (evalY ((r : ℝ) + 1) w - evalY (r : ℝ) w)) = lam / σ x by
    rw [affineAbs_iSup_nat (div_pos one_pos (hσ x)) hf]; ring]

section CorLength
variable {n m : ℕ} (hm : 0 < m) {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ σ : 𝒳 → ℝ} (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ : ∀ x, 0 < σ x)
  {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
  (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
include hm hμ hσ_meas hσ hXY_meas

/-- Length-restricted `InfoSP` guarantees under exchangeability: for `m > 0`, locally weighted score
`S y x = |y - μ x| / σ x` with measurable `μ, σ` (`σ > 0`), exchangeable `(X, Y)` with a.s. no
score ties, length parameter `lam > 0`, and level `α ∈ (0, 1)`, `InfoSP` with
`ℐ = {C | volume C ≤ ENNReal.ofReal (2 * lam)}` satisfies:
(i) explicit BH selection with explicit score-threshold adjusted `p`-values;
(ii) every selected prediction set is `[μ x - S_{(n_α)} σ x, μ x + S_{(n_α)} σ x]` (`1 ≤ n_α ≤ n`)
with `volume ≤ 2 * lam` and width `≤ 2 * lam`;
(iii) selective FCR control `≤ α`. -/
theorem cor_length_infoSP
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S_lw := locallyWeightedScore μ σ
    let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    (∀ ω, infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam / σ (X ω (testIdx i)) < S_lw (Y ω (calIdx j)) (X ω (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ)) ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S_lw (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α).pred i =
          Set.Icc (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i)))
            (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) ∧
        volume ((infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α).pred i) ≤
          ENNReal.ofReal (2 * lam) ∧
        (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) -
          (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i))) ≤ 2 * lam) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro S ℐ
  have hS_meas := measurable_locallyWeightedScore (n := n) (m := m) hμ hσ_meas
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) := fun j ↦ by
    have h_eq : (fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) =
        fun ω ↦ ((1 + #(@Finset.filter (Fin n)
          (fun r ↦ lam / σ (X ω (testIdx j)) < S (Y ω (calIdx r)) (X ω (calIdx r)))
          (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := funext fun ω ↦ by
      have hp : fullCalibP (fun _ ↦ S) (X ω) (Y ω) j = fullCalibratedPValue S
          (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)) := rfl
      rw [hp, adjustedPValue_length_locallyWeighted S μ σ hσ (fun _ _ ↦ rfl) _ _ _ hlam]
    rw [h_eq]
    have hA : Measurable fun ω ↦ lam / σ (X ω (testIdx j)) :=
      measurable_const.div (hσ_meas.comp
        (measurable_fst.comp ((measurable_pi_apply (testIdx j)).comp hXY_meas)))
    exact measurable_rank_count_local fun r ↦
      measurableSet_lt hA (measurable_calScore hS_meas hXY_meas r)
  exact ⟨fun ω ↦ infoSPSelection_length_locallyWeighted hσ (X ω) (Y ω) hlam α,
    fun ω i hi ↦ infoSPProc_pred_length_locallyWeighted hσ (X ω) (Y ω) hlam hα0 hα1 hi,
    infoSP_fullCalib_fcr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_volumeLe _) hα0.le hα1 hq_meas
      fun _ _ hj _ ↦ measurable_length_locallyWeighted_fullCalibPsi hσ X Y hlam hj _⟩

/-- Length-restricted `InfoSP` guarantees for `locallyWeightedScore` in the i.i.d. model. -/
theorem cor_length_infoSP_iid
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S_lw := locallyWeightedScore μ σ
    let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    (∀ ω, infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam / σ (X ω (testIdx i)) < S_lw (Y ω (calIdx j)) (X ω (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ)) ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S_lw (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α).pred i =
          Set.Icc (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i)))
            (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) ∧
        volume ((infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α).pred i) ≤
          ENNReal.ofReal (2 * lam) ∧
        (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) -
          (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i))) ≤ 2 * lam) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  cor_length_infoSP hm hμ hσ_meas hσ hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident) hinj hlam hα0 hα1

omit [IsProbabilityMeasure P] hXY_meas in
private theorem ae_calScore_pos_locallyWeighted_of_iid
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k)) :
    ∀ᵐ ω ∂P, ∀ j : Fin n, 0 < locallyWeightedScore μ σ (Y ω (calIdx j)) (X ω (calIdx j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ae_of_all P fun _ j ↦ Fin.elim0 j
  · let g : 𝒳 × ℝ → ℝ := fun p ↦ locallyWeightedScore μ σ p.2 p.1
    have hg : Measurable g := by
      have h_eq : g = fun p : 𝒳 × ℝ ↦ |p.2 - μ p.1| / σ p.1 :=
        funext fun p ↦ locallyWeightedScore_def μ σ p.2 p.1
      rw [h_eq]
      exact (continuous_abs.measurable.comp (measurable_snd.sub (hμ.comp measurable_fst))).div
        (hσ_meas.comp measurable_fst)
    let V : Fin (n + m) → Ω → ℝ := fun k ω ↦ g (X ω k, Y ω k)
    let k₀ : Fin (n + m) := calIdx ⟨0, hn⟩
    let k₁ : Fin (n + m) := testIdx ⟨0, hm⟩
    have hk_ne : k₀ ≠ k₁ := fun h ↦ by
      have hv : (0 : ℕ) = n + 0 := congrArg Fin.val h
      omega
    have hind01 : IndepFun (V k₀) (V k₁) P := (h_indep.indepFun hk_ne).comp hg hg
    have hid : ∀ k, IdentDistrib (V k) (V k₀) P P := fun k ↦ (h_ident k k₀).comp hg
    have hmul : P (V k₀ ⁻¹' {0} ∩ V k₁ ⁻¹' {0}) = P (V k₀ ⁻¹' {0}) * P (V k₁ ⁻¹' {0}) :=
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind01 {0} {0}
        (measurableSet_singleton 0) (measurableSet_singleton 0)
    have heq01 : P (V k₁ ⁻¹' {0}) = P (V k₀ ⁻¹' {0}) :=
      (hid k₁).measure_mem_eq (measurableSet_singleton 0)
    have hinter0 : P (V k₀ ⁻¹' {0} ∩ V k₁ ⁻¹' {0}) = 0 := by
      refine measure_mono_null (fun ω ⟨h0, h1⟩ ↦ ?_) (ae_iff.mp hinj)
      simp only [Set.mem_ofPred_eq]
      intro hinj_ω
      exact hk_ne (hinj_ω ((Set.mem_preimage.mp h0).trans (Set.mem_preimage.mp h1).symm))
    have h0_zero : P (V k₀ ⁻¹' {0}) = 0 := by
      rw [hinter0, heq01] at hmul
      rcases mul_eq_zero.mp hmul.symm with h | h <;> exact h
    rw [ae_all_iff]
    intro j
    have hj_zero : P (V (calIdx j) ⁻¹' {0}) = 0 := by
      rw [(hid (calIdx j)).measure_mem_eq (measurableSet_singleton 0), h0_zero]
    have h_ae_ne : ∀ᵐ ω ∂P, V (calIdx j) ω ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hj_zero
      simpa only [Set.mem_ofPred_eq, not_ne_iff, Set.mem_preimage, Set.mem_singleton_iff] using hω
    filter_upwards [h_ae_ne] with ω hne
    have hnn : 0 ≤ V (calIdx j) ω := by
      change 0 ≤ locallyWeightedScore μ σ _ _
      rw [locallyWeightedScore_def]
      exact div_nonneg (abs_nonneg _) (hσ _).le
    exact lt_of_le_of_ne hnn hne.symm

/-- Literal Corollary `cor:length` (`GHRM24_Rev.tex:767-778`): in the i.i.d. regression model with
`locallyWeightedScore μ σ` (`σ > 0`) and a.s. no score ties, calibration scores are `P`-a.s.
strictly positive, so even for the strictly-positive-width collection
`ℐ_pos = {[a, b] | 0 < b - a ≤ 2 * lam}`, `InfoSP` agrees `P`-a.s. with `ℐ_len` and satisfies:
(i) `P`-a.s. explicit BH selection with the formula of Example `ex:regression2`;
(ii) `P`-a.s. every selected prediction set is `[μ x - s * σ x, μ x + s * σ x]` (`1 ≤ n_α ≤ n`)
with strictly positive width `0 < (μ x + s * σ x) - (μ x - s * σ x) ≤ 2 * lam`;
(iii) unconditional selective FCR control `≤ α`. -/
theorem cor_length_literal_iid_infoSP
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S_lw := locallyWeightedScore μ σ
    let ℐ_pos : Set (Set ℝ) :=
      {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * lam ∧ C = Set.Icc a b}
    (∀ᵐ ω ∂P, infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam / σ (X ω (testIdx i)) < S_lw (Y ω (calIdx j)) (X ω (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ)) ∧
    (∀ᵐ ω ∂P, ∀ i ∈ infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S_lw (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α).pred i =
          Set.Icc (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i)))
            (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) ∧
        0 < (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) -
          (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i))) ∧
        (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) -
          (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i))) ≤ 2 * lam) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro S_lw ℐ_pos
  let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
  have hbase := cor_length_infoSP_iid hm hμ hσ_meas hσ hXY_meas h_indep h_ident hinj hlam hα0 hα1
  have hpos_ae := ae_calScore_pos_locallyWeighted_of_iid hm hμ hσ_meas hσ h_indep h_ident hinj
  have hagree : ∀ ω, (∀ j : Fin n, 0 < S_lw (Y ω (calIdx j)) (X ω (calIdx j))) →
      infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
        infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α ∧
      infoSPThreshold ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
        infoSPThreshold ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α ∧
      infoSPProc ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
        infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α := fun ω hpos ↦ by
    have hq : (fun i : Fin m ↦ adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω) i)) =
        fun i : Fin m ↦ adjustedPValue ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω) i) :=
      funext fun i ↦ adjustedPValue_lengthPos_eq_length_locallyWeighted_of_pos hσ
        (fun j ↦ X ω (calIdx j)) (fun j ↦ Y ω (calIdx j)) (X ω (testIdx i)) hpos hlam
    have hsel : infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
        infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α := by
      rw [infoSPSelection_def, infoSPSelection_def, hq]
    have hthr : infoSPThreshold ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α =
        infoSPThreshold ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α := by
      rw [infoSPThreshold_def, infoSPThreshold_def, hsel]
    exact ⟨hsel, hthr, SelectivePredSet.ext hsel
      (funext fun i ↦ by rw [infoSPProc_pred, infoSPProc_pred, hthr])⟩
  refine ⟨hpos_ae.mono fun ω hpos ↦ (hagree ω hpos).1.trans (hbase.1 ω),
    hpos_ae.mono fun ω hpos i hi ↦ ?_, ?_⟩
  · obtain ⟨hsel, hthr, hproc⟩ := hagree ω hpos
    have hi_len : i ∈ infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α :=
      hsel ▸ hi
    obtain ⟨hnα1, hnαn, hIcc, _, hw_le⟩ := hbase.2.1 ω i hi_len
    have hw_pos := width_pos_infoSPProc_length_locallyWeighted hσ (X ω) (Y ω) hpos hlam hα0 hα1
      hi_len
    dsimp only
    rw [hthr, hproc]
    exact ⟨hnα1, hnαn, hIcc, hw_pos, hw_le⟩
  · rw [selectiveFCR_def]
    have hcongr : (fun ω ↦ selectiveFCP
        (infoSPProc ℐ_pos (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α)
        (fun i ↦ Y ω (testIdx i))) =ᵐ[P]
        fun ω ↦ selectiveFCP
          (infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) α)
          (fun i ↦ Y ω (testIdx i)) :=
      hpos_ae.mono fun ω hpos ↦ by dsimp only; rw [(hagree ω hpos).2.2]
    rw [integral_congr_ae hcongr, ← selectiveFCR_def]
    exact hbase.2.2

end CorLength

/-- Deterministic selection formula for length-restricted `InfoSP` with CQR score
`cqrScore qlo qhi`. -/
theorem infoSPSelection_length_cqr {n m : ℕ} {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ) {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    let S := cqrScore qlo qhi
    infoSPSelection {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibP (fun _ ↦ S) X Y) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam - (qhi (X (testIdx i)) - qlo (X (testIdx i))) / 2 <
              S (Y (calIdx j)) (X (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ) := by
  intro S; rw [infoSPSelection_def]; congr 1; funext i
  exact adjustedPValue_length_cqr S qlo qhi (fun _ _ ↦ rfl)
    (fun j ↦ X (calIdx j)) (fun j ↦ Y (calIdx j)) (X (testIdx i)) hlam

/-- Deterministic interval characterization for length-restricted `InfoSP` with CQR score: every
selected prediction set has the form `[qlo x - s, qhi x + s]` (`1 ≤ n_α ≤ n`) with
`volume ≤ 2 * lam` and width `(qhi x + s) - (qlo x - s) ≤ 2 * lam`. -/
theorem infoSPProc_pred_length_cqr {n m : ℕ} {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
      (fullCalibP (fun _ ↦ cqrScore qlo qhi) X Y) α) :
    let S := cqrScore qlo qhi
    let ℐ : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        Set.Icc (qlo (X (testIdx i)) - s) (qhi (X (testIdx i)) + s) ∧
      volume ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i) ≤ ENNReal.ofReal (2 * lam) ∧
      (qhi (X (testIdx i)) + s) - (qlo (X (testIdx i)) - s) ≤ 2 * lam := by
  intro S ℐ n_α s
  have huniv : Set.univ ∉ ℐ := by
    simp only [ℐ, Set.mem_ofPred_eq, Real.volume_univ, top_le_iff]; exact ENNReal.ofReal_ne_top
  obtain ⟨_, _, hnα1, hnαn, hinf, hpred⟩ := infoSPSelection_orderStat_bounds ℐ
    (isDownwardClosed_volumeLe _) huniv S X Y hα0 hα1 hi
  have hIcc := hpred.trans (sublevel_cqr_eq_Icc qlo qhi (X (testIdx i)) s)
  have hvol := hinf
  rw [hIcc, Set.mem_ofPred_eq, Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    at hvol
  exact ⟨hnα1, hnαn, hIcc, hinf, hvol⟩

private theorem measurable_length_cqr_fullCalibPsi {n m : ℕ} {Ω 𝒳 : Type*}
    (qlo qhi : 𝒳 → ℝ) (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {i j : Fin m} (hj : j ≠ i) (u : ℝ) :
    Measurable fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ cqrScore qlo qhi) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
        (fullCalibPsi n i u w.1 j) := by
  let evalY : ℝ → FullCalibCondSpace n ℝ i → ℝ := fun y w ↦ w.2 ⟨j, hj⟩ y
  have hevalY : ∀ y : ℝ, Measurable (evalY y) := fun y ↦
    (measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
  refine measurable_adjustedPValue_length_fullCalibPsi X Y hj u
    (fun w ↦ lam + (⨅ q : ℚ, evalY (q : ℝ) w))
    (measurable_const.add (Measurable.iInf fun q : ℚ ↦ hevalY (q : ℝ)))
    fun Xcal Ycal x w hfx ↦ ?_
  rw [adjustedPValue_length_cqr _ qlo qhi (fun _ _ ↦ rfl) Xcal Ycal x hlam]
  have hf : ∀ y : ℝ, evalY y w = 1 * |y - (qlo x + qhi x) / 2| + (qlo x - qhi x) / 2 := fun y ↦ by
    rw [show evalY y w = w.2 ⟨j, hj⟩ y from rfl, ← hfx y, cqrScore_def, one_mul, abs_eq_max_neg]
    rcases le_total (qlo x - y) (y - qhi x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [show lam + (⨅ q : ℚ, evalY (q : ℝ) w) = lam - (qhi x - qlo x) / 2 by
    rw [affineAbs_iInf_rat_local one_pos hf]; ring]

/-- Length-restricted `InfoSP` guarantees under exchangeability: all three
guarantees of length-restricted `InfoSP` for the CQR score `cqrScore qlo qhi` with measurable
`qlo, qhi`, `lam > 0`, and `α ∈ (0, 1)`. -/
theorem rem_length_cqr_infoSP {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {qlo qhi : 𝒳 → ℝ} (hqlo : Measurable qlo) (hqhi : Measurable qhi)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      cqrScore qlo qhi (Y ω k) (X ω k))
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S_q := cqrScore qlo qhi
    let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)}
    (∀ ω, infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        ((1 + #(Finset.univ.filter fun j : Fin n ↦
            lam - (qhi (X ω (testIdx i)) - qlo (X ω (testIdx i))) / 2 <
              S_q (Y ω (calIdx j)) (X ω (calIdx j))) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ)) ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S_q (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α).pred i =
          Set.Icc (qlo (X ω (testIdx i)) - s) (qhi (X ω (testIdx i)) + s) ∧
        volume ((infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α).pred i) ≤
          ENNReal.ofReal (2 * lam) ∧
        (qhi (X ω (testIdx i)) + s) - (qlo (X ω (testIdx i)) - s) ≤ 2 * lam) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro S ℐ
  have hS_meas := measurable_cqrScore (n := n) (m := m) hqlo hqhi
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) := fun j ↦ by
    have h_eq : (fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) =
        fun ω ↦ ((1 + #(@Finset.filter (Fin n)
          (fun r ↦ lam - (qhi (X ω (testIdx j)) - qlo (X ω (testIdx j))) / 2 <
            S (Y ω (calIdx r)) (X ω (calIdx r)))
          (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := funext fun ω ↦ by
      have hp : fullCalibP (fun _ ↦ S) (X ω) (Y ω) j = fullCalibratedPValue S
          (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)) := rfl
      rw [hp, adjustedPValue_length_cqr S qlo qhi (fun _ _ ↦ rfl) _ _ _ hlam]
    rw [h_eq]
    have hX_j : Measurable fun ω ↦ X ω (testIdx j) :=
      measurable_fst.comp ((measurable_pi_apply (testIdx j)).comp hXY_meas)
    have hA : Measurable fun ω ↦ lam - (qhi (X ω (testIdx j)) - qlo (X ω (testIdx j))) / 2 :=
      measurable_const.sub (((hqhi.comp hX_j).sub (hqlo.comp hX_j)).div_const 2)
    exact measurable_rank_count_local fun r ↦
      measurableSet_lt hA (measurable_calScore hS_meas hXY_meas r)
  exact ⟨fun ω ↦ infoSPSelection_length_cqr qlo qhi (X ω) (Y ω) hlam α,
    fun ω i hi ↦ infoSPProc_pred_length_cqr qlo qhi (X ω) (Y ω) hlam hα0 hα1 hi,
    infoSP_fullCalib_fcr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_volumeLe _) hα0.le hα1 hq_meas
      fun _ _ hj _ ↦ measurable_length_cqr_fullCalibPsi qlo qhi X Y hlam hj _⟩

/-- Continuous i.i.d. CQR counterexample for the strictly-positive-width collection
`ℐ_pos = {[a, b] | 0 < b - a ≤ 2 * lam}` (`GHRM24_Rev.tex:790-795`): on `Ω = Fin (1 + 1) → ℝ`
with `P = unitCubeMeasure (Fin (1 + 1))`, i.i.d. `(X_k, Y_k) = (ω k, 0)`, smooth strictly ordered
quantile predictors `qlo x = -exp x < exp x = qhi x`, `lam = 1`, and `α = 3 / 4`, all standing and
local hypotheses hold (`IsProbabilityMeasure`, `iIndepFun`, `IdentDistrib`, `HasNoScoreTies`), yet
on the event `{ω | X ω (testIdx 0) < X ω (calIdx 0)}` of exact probability `1 / 2`, the CQR
adjusted `p`-value under `ℐ_pos` is `1 ≠ 1 / 2` and `InfoSP` selects `∅ ≠ {0}`. -/
theorem rem_length_cqr_literal_iid_counterexample :
    let P : Measure (Fin (1 + 1) → ℝ) := unitCubeMeasure (Fin (1 + 1))
    let X : (Fin (1 + 1) → ℝ) → Fin (1 + 1) → ℝ := fun ω k ↦ ω k
    let Y : (Fin (1 + 1) → ℝ) → Fin (1 + 1) → ℝ := fun _ _ ↦ 0
    let qlo : ℝ → ℝ := fun x ↦ -Real.exp x
    let qhi : ℝ → ℝ := fun x ↦ Real.exp x
    let S_q := cqrScore qlo qhi
    let ℐ_pos : Set (Set ℝ) :=
      {C : Set ℝ | ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * (1 : ℝ) ∧ C = Set.Icc a b}
    let q_form : (Fin (1 + 1) → ℝ) → Fin 1 → ℝ := fun ω i ↦
      ((1 + #(Finset.univ.filter fun j : Fin 1 ↦
          (1 : ℝ) - (qhi (X ω (testIdx i)) - qlo (X ω (testIdx i))) / 2 <
            S_q (Y ω (calIdx j)) (X ω (calIdx j))) : ℕ) : ℝ) /
        ((1 + 1 : ℕ) : ℝ)
    IsProbabilityMeasure P ∧
      Measurable qlo ∧ Measurable qhi ∧ (∀ x : ℝ, qlo x < qhi x) ∧
      Measurable (fun ω (k : Fin (1 + 1)) ↦ (X ω k, Y ω k)) ∧
      iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P ∧
      (∀ k l : Fin (1 + 1),
        IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P) ∧
      HasNoScoreTies S_q (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) P ∧
      P.real {ω | X ω (testIdx (0 : Fin 1)) < X ω (calIdx (0 : Fin 1))} = 1 / 2 ∧
      (∀ ω : Fin (1 + 1) → ℝ, X ω (testIdx (0 : Fin 1)) < X ω (calIdx (0 : Fin 1)) →
        adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0) = 1 ∧
        q_form ω 0 = 1 / 2 ∧
        infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) (3 / 4) = ∅ ∧
        bhRejectionSet (3 / 4) (q_form ω) = {0}) ∧
      (1 / 2 : ℝ≥0∞) ≤ P {ω |
        infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) (3 / 4) ≠
          bhRejectionSet (3 / 4) (q_form ω)} := by
  classical
  intro P X Y qlo qhi S_q ℐ_pos q_form
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_unitCubeMeasure _
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hind : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P :=
    iIndepFun_pi (μ := fun _ : Fin (1 + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
      (X := fun _ (r : ℝ) ↦ (r, (0 : ℝ)))
      (fun _ ↦ (measurable_id.prodMk measurable_const).aemeasurable)
  have hident : ∀ k l : Fin (1 + 1),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P := fun k l ↦ by
    have hid_x : IdentDistrib (fun ω : Fin (1 + 1) → ℝ ↦ ω k) (fun ω ↦ ω l) P P :=
      ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, by
        rw [show P = Measure.pi fun _ : Fin (1 + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
          (measurePreserving_eval _ k).map_eq, (measurePreserving_eval _ l).map_eq]⟩
    exact hid_x.comp (measurable_id.prodMk measurable_const)
  have hS0 : ∀ x : ℝ, S_q 0 x = -Real.exp x := fun x ↦ by
    change cqrScore qlo qhi 0 x = -Real.exp x
    rw [cqrScore_def]
    simp [qlo, qhi]
  have hinj_id : ∀ᵐ ω ∂P, Function.Injective ω :=
    ae_injective_of_map_absolutelyContinuous (ξ := id) aemeasurable_id
      (by rw [Measure.map_id]; exact unitCubeMeasure_absolutelyContinuous_volume _)
  have hnoties : HasNoScoreTies S_q (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) P := by
    rw [hasNoScoreTies_iff]
    filter_upwards [hinj_id] with ω hω k₁ k₂ heq
    apply hω
    apply Real.exp_injective
    simpa only [X, Y, hS0, neg_inj] using heq
  let E_lt : Set (Fin (1 + 1) → ℝ) := {ω | ω 1 < ω 0}
  let E_gt : Set (Fin (1 + 1) → ℝ) := {ω | ω 0 < ω 1}
  let E_eq : Set (Fin (1 + 1) → ℝ) := {ω | ω 0 = ω 1}
  have hm_lt : MeasurableSet E_lt :=
    measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hm_gt : MeasurableSet E_gt :=
    measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hm_eq : MeasurableSet E_eq :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have heq_zero : P E_eq = 0 := by
    refine measure_mono_null (fun ω (h : ω 0 = ω 1) ↦ ?_) (ae_iff.mp hinj_id)
    simp only [Set.mem_ofPred_eq]
    intro hinj_ω
    exact absurd (hinj_ω h) (by decide)
  have hswap_eq : P E_gt = P E_lt := by
    let σ : Equiv.Perm (Fin (1 + 1)) := Equiv.swap 0 1
    have hmap : Measure.map (fun ω k ↦ ω (σ k)) P = P := by
      simpa [P, Measure.map_id] using isExchangeable_id_unitCubeMeasure (Fin (1 + 1)) σ
    have hmeas_σ : Measurable fun (ω : Fin (1 + 1) → ℝ) k ↦ ω (σ k) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
    have hpre : (fun (ω : Fin (1 + 1) → ℝ) k ↦ ω (σ k)) ⁻¹' E_lt = E_gt := by
      ext ω; simp [E_lt, E_gt, σ]
    rw [← hpre, ← Measure.map_apply hmeas_σ hm_lt, hmap]
  have hPreal : P.real E_lt = 1 / 2 := by
    have huniv : E_lt ∪ E_gt ∪ E_eq = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_univ, iff_true, E_lt, E_gt, E_eq]
      rcases lt_trichotomy (ω 0) (ω 1) with h | h | h <;> tauto
    have hdisj1 : Disjoint E_lt E_gt :=
      Set.disjoint_left.mpr fun ω (h1 : ω 1 < ω 0) (h2 : ω 0 < ω 1) ↦ lt_asymm h1 h2
    have hdisj2 : Disjoint (E_lt ∪ E_gt) E_eq := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      rcases h1 with (h : ω 1 < ω 0) | (h : ω 0 < ω 1) <;> linarith [show ω 0 = ω 1 from h2]
    have h1 : P.real Set.univ = 1 := probReal_univ
    rw [← huniv, measureReal_union hdisj2 hm_eq, measureReal_union hdisj1 hm_gt,
      show P.real E_gt = P.real E_lt from congrArg ENNReal.toReal hswap_eq,
      show P.real E_eq = 0 from by simp [Measure.real, heq_zero]] at h1
    linarith
  have hpoint : ∀ ω : Fin (1 + 1) → ℝ, X ω (testIdx (0 : Fin 1)) < X ω (calIdx (0 : Fin 1)) →
      adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0) = 1 ∧
      q_form ω 0 = 1 / 2 ∧
      infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) (3 / 4) = ∅ ∧
      bhRejectionSet (3 / 4) (q_form ω) = {0} := fun ω hlt ↦ by
    have hω : ω 1 < ω 0 := hlt
    have hexp : Real.exp (ω 1) < Real.exp (ω 0) := Real.exp_lt_exp.mpr hω
    have hp_half : ∀ y : ℝ, fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0 y = 1 / 2 := fun y ↦ by
      change fullCalibratedPValue S_q (fun _ : Fin 1 ↦ ω 0) (fun _ : Fin 1 ↦ 0) (ω 1) y = 1 / 2
      rw [fullCalibratedPValue_def]
      have hge : -Real.exp (ω 1) ≤ S_q y (ω 1) := by
        change -Real.exp (ω 1) ≤ cqrScore qlo qhi y (ω 1)
        rw [cqrScore_def]
        have h1 := le_max_left (qlo (ω 1) - y) (y - qhi (ω 1))
        have h2 := le_max_right (qlo (ω 1) - y) (y - qhi (ω 1))
        simp only [qlo, qhi] at h1 h2
        linarith
      have hnot : ¬ S_q y (ω 1) ≤ S_q 0 (ω 0) := by
        rw [hS0 (ω 0)]
        linarith
      simp [hnot]
    have hadj : adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0) = 1 := by
      rw [adjustedPValue_def]
      split_ifs with hne
      · rcases hne with ⟨t, _, a, b, hab, _, heq⟩
        by_cases ht_lt : t < 1 / 2
        · have huniv : conformalPredSet (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0) t = Set.univ := by
            ext y
            simp only [mem_conformalPredSet_iff, Set.mem_univ, iff_true, hp_half y]
            linarith
          have hmem : b + 1 ∈ Set.Icc a b := heq ▸ huniv ▸ Set.mem_univ (b + 1)
          linarith [hmem.2]
        · have hemp : conformalPredSet (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) 0) t = ∅ := by
            ext y
            simp only [mem_conformalPredSet_iff, Set.mem_empty_iff_false, iff_false, hp_half y]
            linarith
          exact False.elim (Set.notMem_empty a (hemp ▸ heq.symm ▸ Set.left_mem_Icc.mpr hab.le))
      · rfl
    have hqf_all : ∀ i : Fin 1, q_form ω i = 1 / 2 := fun i ↦ by
      fin_cases i
      change ((1 + #(Finset.univ.filter fun j : Fin 1 ↦
          (1 : ℝ) - (qhi (ω 1) - qlo (ω 1)) / 2 < S_q 0 (ω (calIdx j))) : ℕ) : ℝ) / 2 = 1 / 2
      have hnot : ∀ j : Fin 1, ¬ (1 : ℝ) - (qhi (ω 1) - qlo (ω 1)) / 2 < S_q 0 (ω (calIdx j)) :=
        fun j ↦ by
          fin_cases j
          change ¬ (1 : ℝ) - (Real.exp (ω 1) - (-Real.exp (ω 1))) / 2 < S_q 0 (ω 0)
          rw [hS0 (ω 0)]
          linarith
      simp [hnot]
    have hsel_emp : infoSPSelection ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω)) (3 / 4) = ∅ := by
      rw [infoSPSelection_def, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Subsingleton.elim i 0, bhRejectionSet_def, mem_stepUpSet_iff] at hi
      have hcnt_le : stepUpCount (bhThreshold (Fin 1) (3 / 4))
          (fun l : Fin 1 ↦ adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) l)) ≤ 1 := by
        simpa using stepUpCount_le_card (bhThreshold (Fin 1) (3 / 4))
          (fun l : Fin 1 ↦ adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) l))
      have hcnt_eq : stepUpCount (bhThreshold (Fin 1) (3 / 4))
          (fun l : Fin 1 ↦ adjustedPValue ℐ_pos (fullCalibP (fun _ ↦ S_q) (X ω) (Y ω) l)) = 1 := by
        omega
      have hle := hi.2
      rw [hadj, hcnt_eq, bhThreshold_def, Fintype.card_fin] at hle
      norm_num at hle
    have hbh_one : bhRejectionSet (3 / 4) (q_form ω) = {0} := by
      have hq_eq : q_form ω = fun _ : Fin 1 ↦ (1 / 2 : ℝ) := funext hqf_all
      rw [hq_eq]
      ext i
      rw [Subsingleton.elim i 0]
      simp only [Finset.mem_singleton, bhRejectionSet_def, mem_stepUpSet_iff]
      have h1_le : 1 ≤ stepUpCount (bhThreshold (Fin 1) (3 / 4)) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) :=
        le_stepUpCount_of_le_card_filter _ _ le_rfl (by simp) (by
          rw [bhThreshold_def, Fintype.card_fin]; norm_num)
      have hle_1 : stepUpCount (bhThreshold (Fin 1) (3 / 4)) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ≤ 1 := by
        simpa using stepUpCount_le_card (bhThreshold (Fin 1) (3 / 4)) (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
      have heq1 : stepUpCount (bhThreshold (Fin 1) (3 / 4)) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = 1 := by
        omega
      rw [heq1, bhThreshold_def, Fintype.card_fin]
      norm_num
    exact ⟨hadj, hqf_all 0, hsel_emp, hbh_one⟩
  have hP_half : P E_lt = 1 / 2 := by
    rw [← ofReal_measureReal (μ := P) (s := E_lt), hPreal, one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← one_div]
  refine ⟨hprob, Real.measurable_exp.neg, Real.measurable_exp,
    fun x ↦ neg_lt_self (Real.exp_pos x),
    Measurable.of_eval fun k ↦ (measurable_pi_apply k).prodMk measurable_const,
    hind, hident, hnoties, hPreal, hpoint, ?_⟩
  rw [← hP_half]
  refine measure_mono fun ω hω ↦ ?_
  obtain ⟨_, _, h1, h2⟩ := hpoint ω hω
  simp [h1, h2]

end LengthRestricted

/-! ### 3. One-sided Jin–Candès selection (`cor:JConesided`) and yeast promoter exclusion -/

section OneSidedAndYeast

/-- Explicit FDP identity for excluding `(-∞, y₀]`:
`informativeFDP {C | Disjoint (Set.Iic y₀) C} S_sel Y_test` equals the proportion of selected
indices with `Y_test i ≤ y₀`. -/
theorem informativeFDP_excludeIic {ι : Type*} (y₀ : ℝ) (S_sel : Finset ι) (Y_test : ι → ℝ) :
    informativeFDP {C : Set ℝ | Disjoint (Set.Iic y₀) C} S_sel Y_test =
      ((#(S_sel.filter fun i ↦ Y_test i ≤ y₀) : ℕ) : ℝ) / ((max 1 #S_sel : ℕ) : ℝ) := by
  classical
  rw [informativeFDP_def, sUnion_excludeSet_local,
    show (@Finset.filter ι (fun i ↦ Y_test i ∉ (Set.Iic y₀)ᶜ) (Classical.decPred _) S_sel) =
      S_sel.filter (fun i ↦ Y_test i ≤ y₀) from by
      ext i; simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_Iic, not_not]]

/-- Adjusted `p`-value for excluding `(-∞, y₀]` with an antitone score `S`
(`y ≤ y' → S y' x ≤ S y x`): equals `fullCalibratedPValue S Xcal Ycal x y₀`. -/
theorem adjustedPValue_excludeIic_of_antitone {κ 𝒳 : Type*} [Fintype κ]
    {S : ℝ → 𝒳 → ℝ} (hS_anti : ∀ x, Antitone fun y ↦ S y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) (y₀ : ℝ) :
    adjustedPValue {C : Set ℝ | Disjoint (Set.Iic y₀) C} (fullCalibratedPValue S Xcal Ycal x) =
      fullCalibratedPValue S Xcal Ycal x y₀ :=
  adjustedPValue_excludeSet_of_isMaxOn (show y₀ ∈ Set.Iic y₀ from le_rfl)
    (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y)
    (fun _ hy ↦ fullCalibratedPValue_anti_score S Xcal Ycal (hS_anti x hy))

/-- Deterministic selection formula: `InfoSP` excluding
`(-∞, y₀]` with an antitone score `S` coincides with BH on `fullCalibP (fun _ ↦ S) X Y i y₀`. -/
theorem infoSPSelection_excludeIic_of_antitone {n m : ℕ} {𝒳 : Type*}
    {S : ℝ → 𝒳 → ℝ} (hS_anti : ∀ x, Antitone fun y ↦ S y x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ) (y₀ α : ℝ) :
    infoSPSelection {C : Set ℝ | Disjoint (Set.Iic y₀) C} (fullCalibP (fun _ ↦ S) X Y) α =
      bhRejectionSet α fun i ↦ fullCalibP (fun _ ↦ S) X Y i y₀ := by
  rw [infoSPSelection_def]; congr 1; funext i
  exact adjustedPValue_excludeIic_of_antitone hS_anti
    (fun j ↦ X (calIdx j)) (fun j ↦ Y (calIdx j)) (X (testIdx i)) y₀

/-- Deterministic prediction-set form: every selected
prediction set for an antitone score excluding `(-∞, y₀]` satisfies `1 ≤ n_α ≤ n` and equals
`{y | y₀ < y ∧ S y (X (testIdx i)) ≤ S_{(n_α)}}`. -/
theorem infoSPProc_pred_excludeIic_of_antitone {n m : ℕ} {𝒳 : Type*}
    (S : ℝ → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    (y₀ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | Disjoint (Set.Iic y₀) C}
      (fullCalibP (fun _ ↦ S) X Y) α) :
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Iic y₀) C}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        {y : ℝ | y₀ < y ∧ S y (X (testIdx i)) ≤ s} := by
  intro ℐ n_α s
  have huniv : Set.univ ∉ ℐ := fun h ↦
    Set.disjoint_left.mp h (show y₀ ∈ Set.Iic y₀ from le_rfl) (Set.mem_univ y₀)
  obtain ⟨_, _, hnα1, hnαn, hinf, hpred⟩ := infoSPSelection_orderStat_bounds ℐ
    (isDownwardClosed_excludeSet (Set.Iic y₀)) huniv S X Y hα0 hα1 hi
  refine ⟨hnα1, hnαn, ?_⟩
  ext y; rw [hpred] at hinf ⊢; simp only [Set.mem_ofPred_eq]
  exact ⟨fun hy ↦ ⟨lt_of_not_ge fun hle ↦ Set.disjoint_left.mp hinf hle hy, hy⟩, fun hy ↦ hy.2⟩

private theorem measurable_excludeIic_fullCalibPsi {n m : ℕ} {Ω 𝒳 : Type*}
    {S : ℝ → 𝒳 → ℝ} (hS_anti : ∀ x, Antitone fun y ↦ S y x)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → ℝ)
    (y₀ : ℝ) {i j : Fin m} (hj : j ≠ i) (u : ℝ) :
    Measurable fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | Disjoint (Set.Iic y₀) C} (fullCalibPsi n i u w.1 j) := by
  classical
  let k₀ : Fin (n + 1) := descRankIdx n u
  let evalY0 : FullCalibCondSpace n ℝ i → ℝ := fun w ↦ w.2 ⟨j, hj⟩ y₀
  have hevalY0 : Measurable evalY0 :=
    (measurable_pi_apply y₀).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
  have hv : ∀ r : Fin n, Measurable fun w : FullCalibCondSpace n ℝ i ↦ w.1 (k₀.succAbove r) :=
    fun r ↦ (measurable_pi_apply (k₀.succAbove r)).comp measurable_fst
  have h_eq : (fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | Disjoint (Set.Iic y₀) C} (fullCalibPsi n i u w.1 j)) =
      fun w ↦ ((1 + #(Finset.univ.filter fun r : Fin n ↦
        evalY0 w.1 ≤ w.1.1 (k₀.succAbove r)) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    funext w
    obtain ⟨Xcal, Ycal, x, hcal, hfx, hpsi⟩ :=
      exists_fullCalibPsi_eq_fullCalibratedPValue S X Y hj u w
    rw [hpsi, adjustedPValue_excludeIic_of_antitone hS_anti Xcal Ycal x y₀,
      fullCalibratedPValue_def]
    simp only [Fintype.card_fin]
    rw [show Finset.univ.filter (fun r : Fin n ↦ S y₀ x ≤ S (Ycal r) (Xcal r)) =
        Finset.univ.filter (fun r : Fin n ↦ evalY0 w.1 ≤ w.1.1 (k₀.succAbove r)) from by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalY0, hfx y₀, hcal r, k₀]]
  rw [h_eq]
  exact (measurable_rank_count_local fun r ↦ measurableSet_le hevalY0 (hv r)).comp
    measurable_subtype_coe

section CorJCOneSided
variable {n m : ℕ} (hm : 0 < m) {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℝ → 𝒳 → ℝ} (hS_meas : Measurable fun p : ℝ × 𝒳 ↦ S p.1 p.2)
  (hS_anti : ∀ x, Antitone fun y ↦ S y x)
  {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
  (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
include hm hS_meas hS_anti hXY_meas

/-- One-sided regression `InfoSP` guarantees under exchangeability: for `m > 0`, any measurable
antitone score `S : ℝ → 𝒳 → ℝ` (`∀ x, Antitone fun y ↦ S y x`), exchangeable `(X, Y)` with a.s. no
score ties, threshold `y₀ : ℝ`, and level `α ∈ (0, 1)`, `InfoSP` excluding `(-∞, y₀]` satisfies:
(i) BH selection with Jin–Candès conformal `p`-values `p_i^{(y₀)}`;
(ii) informative FDR control `≤ α` (with false discovery event `Y_{n+i} ≤ y₀`);
(iii) every selected prediction set has `1 ≤ n_α ≤ n` and equals
`{y | y₀ < y ∧ S y x ≤ S_{(n_α)}}`;
(iv) selective FCR control `≤ α`. -/
theorem cor_JConesided_infoSP
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k))
    (y₀ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ℐ_jc : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Iic y₀) C}
    (∀ ω, infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦ fullCalibP (fun _ ↦ S) (X ω) (Y ω) i y₀) ∧
    informativeFDR P ℐ_jc (fun ω ↦ infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i =
          {y : ℝ | y₀ < y ∧ S y (X ω (testIdx i)) ≤ s}) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro ℐ
  have hS_meas' : Measurable fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ S p.2.1 p.2.2 :=
    hS_meas.comp measurable_snd
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) := fun j ↦ by
    have h_eq : (fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) =
        fun ω ↦ fullCalibP (fun _ ↦ S) (X ω) (Y ω) j y₀ := funext fun ω ↦
      adjustedPValue_excludeIic_of_antitone hS_anti
        (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)) y₀
    rw [h_eq]; exact measurable_fullCalibP (fun _ ↦ S) X Y hS_meas' hXY_meas j y₀
  have hsU : MeasurableSet (⋃₀ ℐ) := by
    rw [sUnion_excludeSet_local]; exact measurableSet_Iic.compl
  exact ⟨fun ω ↦ infoSPSelection_excludeIic_of_antitone hS_anti (X ω) (Y ω) y₀ α,
    infoSP_fullCalib_fdr_le hm (isPermInvariantScore_const S) hS_meas' hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0 hα1 hsU
      (ae_of_all P fun ω j ↦ isRightContInformativeAt_fullCalibratedPValue ℐ S
        (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)))
      hq_meas (fun _ _ hj _ ↦ measurable_excludeIic_fullCalibPsi hS_anti X Y y₀ hj _),
    fun ω i hi ↦ infoSPProc_pred_excludeIic_of_antitone S (X ω) (Y ω) y₀ hα0 hα1 hi,
    infoSP_fullCalib_fcr_le hm (isPermInvariantScore_const S) hS_meas' hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0.le hα1 hq_meas
      (fun _ _ hj _ ↦ measurable_excludeIic_fullCalibPsi hS_anti X Y y₀ hj _)⟩

/-- One-sided regression `InfoSP` guarantees in the i.i.d. model. -/
theorem cor_JConesided_infoSP_iid
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k))
    (y₀ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ℐ_jc : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Iic y₀) C}
    (∀ ω, infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦ fullCalibP (fun _ ↦ S) (X ω) (Y ω) i y₀) ∧
    informativeFDR P ℐ_jc (fun ω ↦ infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i =
          {y : ℝ | y₀ < y ∧ S y (X ω (testIdx i)) ≤ s}) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ_jc (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  cor_JConesided_infoSP hm hS_meas hS_anti hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident) hinj y₀ hα0 hα1

end CorJCOneSided

/-- One-sided residual nonconformity score `(μ x - y) / σ x`. -/
noncomputable def oneSidedResidualScore {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) : ℝ :=
  (μ x - y) / σ x

/-- Definitional equality for `oneSidedResidualScore`. -/
theorem oneSidedResidualScore_def {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) :
    oneSidedResidualScore μ σ y x = (μ x - y) / σ x := rfl

/-- When `∀ x, 0 < σ x`, `y ↦ oneSidedResidualScore μ σ y x` is antitone. -/
theorem antitone_oneSidedResidualScore {𝒳 : Type*} {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (x : 𝒳) : Antitone fun y : ℝ ↦ oneSidedResidualScore μ σ y x := fun y₁ y₂ hy ↦ by
  dsimp only; rw [oneSidedResidualScore_def, oneSidedResidualScore_def]
  exact div_le_div_of_nonneg_right (by linarith) (hσ x).le

/-- Upper half-line exclusion formula: for
`ℐ = {C | Disjoint (Set.Ici a) C}` and `locallyWeightedScore μ σ` (`σ > 0`),
`adjustedPValue ℐ p = if μ x < a then p a else 1`. -/
theorem adjustedPValue_excludeIci_locallyWeighted {κ 𝒳 : Type*} [Fintype κ]
    (S : ℝ → 𝒳 → ℝ) (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (hS : ∀ y x, S y x = locallyWeightedScore μ σ y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) (a : ℝ) :
    adjustedPValue {C : Set ℝ | Disjoint (Set.Ici a) C} (fullCalibratedPValue S Xcal Ycal x) =
      if μ x < a then fullCalibratedPValue S Xcal Ycal x a else 1 := by
  split_ifs with ha
  · refine adjustedPValue_excludeSet_of_isMaxOn (show a ∈ Set.Ici a from le_rfl)
      (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y) fun y hy ↦
        fullCalibratedPValue_anti_score S Xcal Ycal ?_
    rw [hS a x, hS y x, locallyWeightedScore_def, locallyWeightedScore_def]
    refine div_le_div_of_nonneg_right ?_ (hσ x).le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Set.mem_Ici.mp hy])]
    linarith [Set.mem_Ici.mp hy]
  · have hpμ1 : fullCalibratedPValue S Xcal Ycal x (μ x) = 1 := by
      classical
      rw [fullCalibratedPValue_def]
      have hall : Finset.univ.filter (fun j : κ ↦ S (μ x) x ≤ S (Ycal j) (Xcal j)) =
          Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hS (μ x) x, hS (Ycal j) (Xcal j), locallyWeightedScore_def, locallyWeightedScore_def,
          sub_self, abs_zero, zero_div]
        exact div_nonneg (abs_nonneg _) (hσ (Xcal j)).le
      rw [hall, Finset.card_univ, show 1 + Fintype.card κ = Fintype.card κ + 1 by omega]
      exact div_self (by positivity)
    rw [← hpμ1]
    exact adjustedPValue_excludeSet_of_isMaxOn (le_of_not_gt ha)
      (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y)
      (fun y _ ↦ hpμ1.symm ▸ fullCalibratedPValue_le_one S Xcal Ycal x y)

end OneSidedAndYeast

/-! ### 4. Concrete continuous joint non-vacuity witness -/

section Witness

private abbrev RegWitSpace := Fin (2 + 2) × Bool → ℝ

private noncomputable def regWitMu : Measure RegWitSpace := unitCubeMeasure (Fin (2 + 2) × Bool)

private instance : IsProbabilityMeasure regWitMu := isProbabilityMeasure_unitCubeMeasure _

private def regWitX (ω : RegWitSpace) (k : Fin (2 + 2)) : ℝ := ω (k, false)

private def regWitY (ω : RegWitSpace) (k : Fin (2 + 2)) : ℝ := ω (k, true)

private theorem regWit_exch :
    IsExchangeable (fun ω k ↦ (regWitX ω k, regWitY ω k)) regWitMu := fun σ ↦ by
  let σ' : Equiv.Perm (Fin (2 + 2) × Bool) := σ.prodCongr (Equiv.refl Bool)
  let ψ : RegWitSpace → Fin (2 + 2) → ℝ × ℝ := fun ω k ↦ (ω (k, false), ω (k, true))
  let perm : RegWitSpace → RegWitSpace := fun ω p ↦ ω (σ' p)
  have hψ : Measurable ψ := Measurable.of_eval fun k ↦
    (measurable_pi_apply (k, false)).prodMk (measurable_pi_apply (k, true))
  have hperm : Measurable perm := Measurable.of_eval fun p ↦ measurable_pi_apply (σ' p)
  have h1 : (fun ω k ↦ (regWitX ω (σ k), regWitY ω (σ k))) = ψ ∘ perm := by
    funext ω k; simp [ψ, perm, σ', regWitX, regWitY]
  have hperm_map : Measure.map perm regWitMu = regWitMu := by
    simpa [regWitMu, perm] using isExchangeable_id_unitCubeMeasure (Fin (2 + 2) × Bool) σ'
  change Measure.map (fun ω k ↦ (regWitX ω (σ k), regWitY ω (σ k))) regWitMu =
    Measure.map ψ regWitMu
  rw [h1, ← Measure.map_map hψ hperm, hperm_map]

private theorem regWit_ae_lin_ne (sgn : ℝ) :
    ∀ᵐ ω ∂regWitMu, ∀ k₁ k₂ : Fin (2 + 2), k₁ ≠ k₂ →
      (regWitY ω k₁ - regWitX ω k₁) + sgn * (regWitY ω k₂ - regWitX ω k₂) ≠ 0 := by
  classical
  have hac : Measure.map (id : RegWitSpace → RegWitSpace) regWitMu ≪ volume := by
    rw [Measure.map_id]; exact unitCubeMeasure_absolutelyContinuous_volume (Fin (2 + 2) × Bool)
  rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
  by_cases hne : k₁ = k₂
  · exact ae_of_all _ fun _ h ↦ absurd hne h
  · let c : Fin (2 + 2) × Bool → ℝ :=
      Pi.single (k₁, true) 1 - Pi.single (k₁, false) 1 +
        Pi.single (k₂, true) sgn - Pi.single (k₂, false) sgn
    have hc : ∃ p, c p ≠ 0 := ⟨(k₁, true), by simp [c, hne]⟩
    filter_upwards [ae_sum_mul_ne_zero_of_map_absolutelyContinuous
      (c := c) aemeasurable_id hac hc] with ω hω _
    have hsum : ∑ p : Fin (2 + 2) × Bool, c p * ω p =
        (regWitY ω k₁ - regWitX ω k₁) + sgn * (regWitY ω k₂ - regWitX ω k₂) := by
      simp only [c, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, regWitX, regWitY]; ring
    exact hsum ▸ hω

/-- Concrete continuous joint non-vacuity witness: on `Fin (2 + 2) × Bool → ℝ` equipped with
independent uniform `[0, 1]` coordinates `(X_k, Y_k)`, `μ x = x`, `σ x = 1`, `n = 2`, `m = 2`,
and `α = 1 / 2`, the hypotheses and conclusions of `cor_abexcluded_infoSP`, `cor_length_infoSP`,
`cor_JConesided_infoSP`, and `rem_predictionInterval_dirFDR_le` hold simultaneously. -/
theorem regression_applications_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → Fin (2 + 2) → ℝ),
      let S_lw := locallyWeightedScore id (fun _ ↦ 1)
      let S_os := oneSidedResidualScore id (fun _ ↦ 1)
      let ℐ_ab : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc (1 / 4 : ℝ) (3 / 4)) C}
      let ℐ_len : Set (Set ℝ) := {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ))}
      let ℐ_jc : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Iic (1 / 2 : ℝ)) C}
      IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P ∧
      informativeFDR P ℐ_ab
        (fun ω ↦ infoSPSelection ℐ_ab (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 ∧
      selectiveFCR P (fun ω ↦ infoSPProc ℐ_ab (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 ∧
      selectiveFCR P (fun ω ↦ infoSPProc ℐ_len (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 ∧
      informativeFDR P ℐ_jc
        (fun ω ↦ infoSPSelection ℐ_jc (fullCalibP (fun _ ↦ S_os) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 ∧
      selectiveFCR P (fun ω ↦ infoSPProc ℐ_jc (fullCalibP (fun _ ↦ S_os) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 ∧
      regressionDirFDR P (1 / 4) (3 / 4)
        (fun ω ↦ infoSPProc ℐ_ab (fullCalibP (fun _ ↦ S_lw) (X ω) (Y ω)) (1 / 2))
        (fun ω i ↦ Y ω (testIdx i)) ≤ 1 / 2 := by
  refine ⟨RegWitSpace, inferInstance, regWitMu, inferInstance, regWitX, regWitY, ?_⟩
  intro S_lw S_os ℐ_ab ℐ_len ℐ_jc
  have hXY_meas : Measurable fun ω (k : Fin (2 + 2)) ↦ (regWitX ω k, regWitY ω k) :=
    Measurable.of_eval fun k ↦
      (measurable_pi_apply (k, false)).prodMk (measurable_pi_apply (k, true))
  have hinj_lw : ∀ᵐ ω ∂regWitMu, Function.Injective fun k : Fin (2 + 2) ↦
      S_lw (regWitY ω k) (regWitX ω k) := by
    filter_upwards [regWit_ae_lin_ne (-1), regWit_ae_lin_ne 1] with ω h1 h2 k₁ k₂ heq
    by_contra hne
    simp only [S_lw, locallyWeightedScore_def, id_eq, div_one] at heq
    rcases abs_eq_abs.mp heq with h | h
    · exact h1 k₁ k₂ hne (by linarith)
    · exact h2 k₁ k₂ hne (by linarith)
  have hinj_os : ∀ᵐ ω ∂regWitMu, Function.Injective fun k : Fin (2 + 2) ↦
      S_os (regWitY ω k) (regWitX ω k) := by
    filter_upwards [regWit_ae_lin_ne (-1)] with ω h1 k₁ k₂ heq
    by_contra hne
    simp only [S_os, oneSidedResidualScore_def, id_eq, div_one] at heq
    exact h1 k₁ k₂ hne (by linarith)
  have hS_os_meas : Measurable fun p : ℝ × ℝ ↦ S_os p.1 p.2 := by
    have h_eq : (fun p : ℝ × ℝ ↦ S_os p.1 p.2) = fun p ↦ (p.2 - p.1) / 1 :=
      funext fun p ↦ oneSidedResidualScore_def _ _ _ _
    rw [h_eq]; exact (measurable_snd.sub measurable_fst).div_const 1
  have hab := cor_abexcluded_infoSP (n := 2) (m := 2) (by omega)
    measurable_id measurable_const (fun _ ↦ zero_lt_one) hXY_meas regWit_exch hinj_lw
    (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num)
  have hlen := cor_length_infoSP (n := 2) (m := 2) (by omega)
    measurable_id measurable_const (fun _ ↦ zero_lt_one) hXY_meas regWit_exch hinj_lw
    (lam := 1 / 2) (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num)
  have hjc := cor_JConesided_infoSP (n := 2) (m := 2) (by omega)
    hS_os_meas (antitone_oneSidedResidualScore fun _ ↦ zero_lt_one) hXY_meas regWit_exch hinj_os
    (1 / 2) (α := 1 / 2) (by norm_num) (by norm_num)
  have hdir := rem_predictionInterval_dirFDR_le (n := 2) (m := 2) (by omega)
    measurable_id measurable_const (fun _ ↦ zero_lt_one) hXY_meas regWit_exch hinj_lw
    (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨regWit_exch, hab.2.1, hab.2.2.2, hlen.2.2, hjc.2.1, hjc.2.2.2, hdir⟩

end Witness

end Papers.arxiv_2403_12295
