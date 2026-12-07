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

public import Papers.arxiv_2403_03868.ReferenceSet
public import Papers.arxiv_2403_03868.SelectiveCoverage

/-!
# JOMI for Selection Based on Preliminary Conformal Prediction Sets

Formalization of Section 4.3 (`implementation.tex:532-690`) and Appendix D.6
(`appendix.tex:2122-2204`) of Jin and Ren, *Confidence on the Focal: Conformal Prediction with
Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under standard Lean axioms:

1. **First-stage preliminary conformal prediction sets and selection rules**:
   - Rank index `prelimRank` (`K := \lceil (1 - \beta)(n + 1) \rceil`, `implementation.tex:569`),
     calibration order statistics `prelimEtaMinus` (`\eta^-`), `prelimEta` (`\eta`), and
     `prelimEtaPlus` (`\eta^+`), and ordering `prelimEtaMinus ≤ prelimEta ≤ prelimEtaPlus`.
   - Preliminary prediction set `prelimPredictionSet`, selection set
     `prelimSetSelection` (`\widehat{\mathcal{S}}_{\mathrm{ps}}`, `implementation.tex:595`), and
     calibration-permutation invariance `isCalibPermInvariant_prelimSetSelection`.
2. **Single-replacement order-statistic identities (with arbitrary ties)**:
   - Exact characterization of the `K`-th smallest value of `Function.update s i u` across all
     four regimes (`u < \eta^-` vs `\eta^+ < u`, paired with `s_i \le \eta^-` / `s_i > \eta^-` and
     `s_i \le \eta` / `s_i > \eta`, `appendix.tex:2147, 2165, 2187, 2194`).
3. **Reference-set simplification, conservative envelope, and selective coverage transfer**:
   - Closed-form reference sets `prelimRefSet1` (`\widetilde{R}_{n+j}^{(1)}`) and `prelimRefSet2`
     (`\widetilde{R}_{n+j}^{(2)}`), exact reductions `refSet_prelimSetSelection_of_lt` and
     `refSet_prelimSetSelection_of_gt`, `+\infty`-augmented quantiles `prelimQuantile1` and
     `prelimQuantile2`, and tractable prediction set `prelimSelectivePredictionSet`
     (`\label{eq:conf_pred_set}`, **Algorithm 3** `\label{alg:ps}`).
   - **Proposition 5**: superset inclusion
     `jomiPredictionSet_subset_prelimSelectivePredictionSet` and excess-region bound
     `prelimSelectivePredictionSet_diff_subset`, coverage monotonicity
     `HasStrongSelectionCoverage.mono_predictionSet`, coverage transfer
     `prelimSelective_hasStrongSelectionCoverage`, and a nonempty-reference counterexample
     `exists_not_jomi_subset_unaugmented_prelimSelective` to omitting `\cup \{+\infty\}` in
     `\label{def_ps_q}`.

## Main declarations

- `Papers.arxiv_2403_03868.prelimRank`
- `Papers.arxiv_2403_03868.prelimEta`
- `Papers.arxiv_2403_03868.prelimEtaMinus`
- `Papers.arxiv_2403_03868.prelimEtaPlus`
- `Papers.arxiv_2403_03868.prelimPredictionSet`
- `Papers.arxiv_2403_03868.prelimSetSelection`
- `Papers.arxiv_2403_03868.isCalibPermInvariant_prelimSetSelection`
- `Papers.arxiv_2403_03868.prelimRefSet1`
- `Papers.arxiv_2403_03868.prelimRefSet2`
- `Papers.arxiv_2403_03868.prelimQuantile1`
- `Papers.arxiv_2403_03868.prelimQuantile2`
- `Papers.arxiv_2403_03868.prelimSelectivePredictionSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet_subset_prelimSelectivePredictionSet`
- `Papers.arxiv_2403_03868.prelimSelectivePredictionSet_diff_subset`
- `Papers.arxiv_2403_03868.prelimSelective_hasStrongSelectionCoverage`
- `Papers.arxiv_2403_03868.exists_not_jomi_subset_unaugmented_prelimSelective`

## Source correspondence

- `\label{eq:CP_prelim}` (`implementation.tex:565-596`): `prelimRank`, `prelimEta`,
  `prelimEtaMinus`, `prelimEtaPlus`, `prelimPredictionSet`, `prelimSetSelection`,
  `isCalibPermInvariant_prelimSetSelection`.
- `appendix.tex:2147, 2165, 2187, 2194`: `orderStatistic_update_eq_of_lt_of_le`,
  `orderStatistic_update_eq_minus_of_lt_of_gt`, `orderStatistic_update_eq_plus_of_gt_of_le`,
  `orderStatistic_update_eq_of_gt_of_gt`.
- `\label{eq:conf_pred_set}`, **Algorithm 3** (`\label{alg:ps}`,
  `implementation.tex:601-624, 652-682`, `appendix.tex:2142-2145, 2175, 2182-2185, 2202`):
  `prelimRefSet1`, `prelimRefSet2`, `refSet_prelimSetSelection_of_lt`,
  `refSet_prelimSetSelection_of_gt`, `prelimQuantile1`, `prelimQuantile2`,
  `prelimSelectivePredictionSet`.
- **Proposition 5** (`\label{prop:conf_pred}`, `implementation.tex:628-640`,
  `appendix.tex:2122-2204`): `jomiPredictionSet_subset_prelimSelectivePredictionSet`,
  `prelimSelectivePredictionSet_diff_subset`, `prelimSelective_hasStrongSelectionCoverage`,
  `exists_not_jomi_subset_unaugmented_prelimSelective`.

## Formalization note

In `\label{def_ps_q}` (`implementation.tex:612-624`), the displays for `q_{j,1}` and `q_{j,2}`
omit `\cup \{+\infty\}` inside `\mathrm{Quantile}(1 - \alpha; \cdot)`, whereas the proof in
`appendix.tex:2175, 2202` explicitly retains `\cup \{\infty\}` so that `q_{j,1}` and `q_{j,2}`
match the JOMI quantile `\label{eq:PI_cond}` on `\widetilde{R}_{n+j}^{(1)}` and
`\widetilde{R}_{n+j}^{(2)}`. Without `\cup \{+\infty\}`, the superset claim
`\widehat{C}_{\alpha,n+j} \subseteq \widehat{C}_{\alpha,n+j}^{\mathrm{ps}}` of Proposition 5 can
fail even when the reference set is nonempty (whenever
`(1 - \alpha)(|R| + 1) > |R|`). We define `prelimQuantile1` and `prelimQuantile2` via
`augmentedQuantile`, prove Proposition 5, and provide
`exists_not_jomi_subset_unaugmented_prelimSelective`; see `Papers/arxiv_2403_03868/README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### First-stage preliminary conformal prediction sets and selection rules -/

section PreliminarySelection

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-- First-stage order-statistic rank `K := \lceil (1 - \beta)(n + 1) \rceil`
(`implementation.tex:564`). -/
noncomputable def prelimRank (β : ℝ) (n : ℕ) : ℕ :=
  ⌈(1 - β) * ((n : ℝ) + 1)⌉₊

theorem prelimRank_def (β : ℝ) (n : ℕ) :
    prelimRank β n = ⌈(1 - β) * ((n : ℝ) + 1)⌉₊ := by rfl

/-- When `\beta < 1`, the preliminary rank `prelimRank β n` is at least `1`. -/
theorem one_le_prelimRank {β : ℝ} (hβ : β < 1) (n : ℕ) :
    1 ≤ prelimRank β n := by
  rw [prelimRank_def]
  exact Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hβ) (by positivity))

/-- When `(1 - \beta)(n + 1) \le n`, the preliminary rank `prelimRank β n` is at most `n`. -/
theorem prelimRank_le {β : ℝ} {n : ℕ} (h : (1 - β) * ((n : ℝ) + 1) ≤ n) :
    prelimRank β n ≤ n := by
  rw [prelimRank_def]
  exact Nat.ceil_le.mpr h

/-- The `K`-th smallest first-stage calibration score `\eta` among `\{S(X_i, Y_i)\}_{i=1}^n`
(`implementation.tex:564-565`). -/
noncomputable def prelimEta (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) : ℝ :=
  Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ (fun i : Fin n ↦ S (dc i).1 (dc i).2)

theorem prelimEta_def (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) :
    prelimEta S K hK₁ hK₂ dc =
      Fintype.orderStatistic ⟨K - 1, by simp; omega⟩
        (fun i : Fin n ↦ S (dc i).1 (dc i).2) := by rfl

/-- The `(K - 1)`-th smallest first-stage calibration score `\eta^-` among
`\{S(X_i, Y_i)\}_{i=1}^n` (`implementation.tex:606-607`). -/
noncomputable def prelimEtaMinus (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmin : 2 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) : ℝ :=
  Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ (fun i : Fin n ↦ S (dc i).1 (dc i).2)

theorem prelimEtaMinus_def (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmin : 2 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) :
    prelimEtaMinus S K hKmin hK₂ dc =
      Fintype.orderStatistic ⟨K - 2, by simp; omega⟩
        (fun i : Fin n ↦ S (dc i).1 (dc i).2) := by rfl

/-- The `(K + 1)`-th smallest first-stage calibration score `\eta^+` among
`\{S(X_i, Y_i)\}_{i=1}^n` (`implementation.tex:606-607`). -/
noncomputable def prelimEtaPlus (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmax : K + 1 ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) : ℝ :=
  Fintype.orderStatistic ⟨K, by simp; omega⟩ (fun i : Fin n ↦ S (dc i).1 (dc i).2)

theorem prelimEtaPlus_def (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmax : K + 1 ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) :
    prelimEtaPlus S K hKmax dc =
      Fintype.orderStatistic ⟨K, by simp; omega⟩
        (fun i : Fin n ↦ S (dc i).1 (dc i).2) := by rfl

/-- Monotonicity `\eta^- \le \eta` between the `(K - 1)`-th and `K`-th calibration order
statistics. -/
theorem prelimEtaMinus_le_prelimEta (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hKmin : 2 ≤ K)
    (hK₂ : K ≤ n) (dc : Fin n → 𝒳 × 𝒴) :
    prelimEtaMinus S K hKmin hK₂ dc ≤ prelimEta S K hK₁ hK₂ dc := by
  rw [prelimEtaMinus_def, prelimEta_def]
  exact Fintype.orderStatistic_mono _ (by simp; omega)

/-- Monotonicity `\eta \le \eta^+` between the `K`-th and `(K + 1)`-th calibration order
statistics. -/
theorem prelimEta_le_prelimEtaPlus (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (hKmax : K + 1 ≤ n) (dc : Fin n → 𝒳 × 𝒴) :
    prelimEta S K hK₁ hK₂ dc ≤ prelimEtaPlus S K hKmax dc := by
  rw [prelimEta_def, prelimEtaPlus_def]
  exact Fintype.orderStatistic_mono _ (by simp)

/-- `prelimEta` is invariant under permutations of the calibration dataset `dc`. -/
theorem prelimEta_comp_perm (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (σ : Equiv.Perm (Fin n)) (dc : Fin n → 𝒳 × 𝒴) :
    prelimEta S K hK₁ hK₂ (dc ∘ σ) = prelimEta S K hK₁ hK₂ dc := by
  rw [prelimEta_def, prelimEta_def]
  exact Fintype.orderStatistic_comp_equiv σ ⟨K - 1, by simp; omega⟩
    (fun i : Fin n ↦ S (dc i).1 (dc i).2)

/-- First-stage preliminary conformal prediction set
`\widehat{C}_{\beta,n+j}^{\mathrm{prelim}} = \{y \in \mathcal{Y} : S(X_{n+j}, y) \le \eta\}`
(`\label{eq:CP_prelim}`, `implementation.tex:560-565`). -/
def prelimPredictionSet (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | S (dt j) y ≤ prelimEta S K hK₁ hK₂ dc}

theorem prelimPredictionSet_def (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) :
    prelimPredictionSet S K hK₁ hK₂ dc dt j =
      {y : 𝒴 | S (dt j) y ≤ prelimEta S K hK₁ hK₂ dc} := by rfl

@[simp, grind =]
theorem mem_prelimPredictionSet_iff (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (y : 𝒴) :
    y ∈ prelimPredictionSet S K hK₁ hK₂ dc dt j ↔
      S (dt j) y ≤ prelimEta S K hK₁ hK₂ dc := by rfl

/-- Selection rule based on preliminary conformal prediction sets
`\widehat{\mathcal{S}}_{\mathrm{ps}} = \{j \in [m] : \mathcal{L}(X_{n+j}, \eta) = 1\}`
(`implementation.tex:589-591`). -/
noncomputable def prelimSetSelection (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ L (dt j) (prelimEta S K hK₁ hK₂ dc) = true)
    (Classical.decPred _) Finset.univ

theorem prelimSetSelection_def (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) :
    prelimSetSelection L S K hK₁ hK₂ dc dt =
      @Finset.filter (Fin m) (fun j ↦ L (dt j) (prelimEta S K hK₁ hK₂ dc) = true)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_prelimSetSelection_iff (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ prelimSetSelection L S K hK₁ hK₂ dc dt ↔
      L (dt j) (prelimEta S K hK₁ hK₂ dc) = true := by
  simp [prelimSetSelection_def]

/-- `prelimSetSelection` is invariant under permutations of the calibration dataset. -/
theorem isCalibPermInvariant_prelimSetSelection (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) :
    IsCalibPermInvariant
      (prelimSetSelection (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n) (m := m) L S K hK₁ hK₂) := by
  intro σ dc dt
  ext j
  simp [prelimEta_comp_perm]

end PreliminarySelection

/-! ### Single-replacement order-statistic identities -/

section OrderStatisticUpdate

variable {n : ℕ}

private lemma card_filter_update_add (s : Fin n → ℝ) (i : Fin n) (u : ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    #(Finset.univ.filter fun j : Fin n ↦ p (Function.update s i u j)) +
        (if p (s i) then 1 else 0) =
      #(Finset.univ.filter fun j : Fin n ↦ p (s j)) + (if p u then 1 else 0) := by
  have hsplit (f : Fin n → ℝ) :
      #(Finset.univ.filter fun j : Fin n ↦ p (f j)) =
        #((Finset.univ.erase i).filter fun j : Fin n ↦ p (f j)) +
          (if p (f i) then 1 else 0) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have herase :
      ((Finset.univ.erase i).filter fun j : Fin n ↦ p (Function.update s i u j)) =
        (Finset.univ.erase i).filter fun j : Fin n ↦ p (s j) := by
    refine Finset.filter_congr fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hsplit (Function.update s i u), hsplit s, herase, Function.update_self]
  omega

/-- Single-replacement identity (regime 1a, `appendix.tex:2147`): when `u < s_{(K-1)}` and
`s_i \le s_{(K-1)}`, replacing `s_i` by `u` preserves the `K`-th smallest value `s_{(K)}`. -/
theorem orderStatistic_update_eq_of_lt_of_le (s : Fin n → ℝ) {K : ℕ} (hKmin : 2 ≤ K)
    (hK₂ : K ≤ n) (i : Fin n) {u : ℝ}
    (hu : u < Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ s)
    (hsi : s i ≤ Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ s) :
    Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ (Function.update s i u) =
      Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ s := by
  let idxMinus : Fin (Fintype.card (Fin n)) := ⟨K - 2, by simp; omega⟩
  let idx : Fin (Fintype.card (Fin n)) := ⟨K - 1, by simp; omega⟩
  set qMinus := Fintype.orderStatistic idxMinus s
  set q0 := Fintype.orderStatistic idx s
  have hmono : qMinus ≤ q0 := Fintype.orderStatistic_mono s (by simp [idxMinus, idx]; omega)
  obtain ⟨hge0, hlt0⟩ := (Fintype.orderStatistic_eq_iff idx s q0).mp rfl
  obtain ⟨_, hltM⟩ := (Fintype.orderStatistic_eq_iff idxMinus s qMinus).mp rfl
  simp only [idx, idxMinus] at hge0 hlt0 hltM
  rw [Fintype.orderStatistic_eq_iff]
  simp only
  have hle_cnt := card_filter_update_add s i u (· ≤ q0)
  have hlt_cnt := card_filter_update_add s i u (· < q0)
  have hu_le : u ≤ q0 := (hu.trans_le hmono).le
  have hsi_le : s i ≤ q0 := hsi.trans hmono
  have hu_lt : u < q0 := hu.trans_le hmono
  simp only [hu_le, hsi_le, hu_lt, ↓reduceIte] at hle_cnt hlt_cnt
  rcases eq_or_lt_of_le hmono with heq | hlt_q
  · have hlt0' : #{j | s j < q0} ≤ K - 2 := heq ▸ hltM
    split_ifs at hlt_cnt <;> omega
  · have hsi_lt : s i < q0 := hsi.trans_lt hlt_q
    simp only [hsi_lt, ↓reduceIte] at hlt_cnt
    omega

/-- Single-replacement identity (regime 1b, `appendix.tex:2165`): when `u < s_{(K-1)}` and
`s_{(K-1)} < s_i`, replacing `s_i` by `u` shifts the `K`-th smallest value to `s_{(K-1)}`. -/
theorem orderStatistic_update_eq_minus_of_lt_of_gt (s : Fin n → ℝ) {K : ℕ} (hKmin : 2 ≤ K)
    (hK₂ : K ≤ n) (i : Fin n) {u : ℝ}
    (hu : u < Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ s)
    (hsi : Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ s < s i) :
    Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ (Function.update s i u) =
      Fintype.orderStatistic ⟨K - 2, by simp; omega⟩ s := by
  let idxMinus : Fin (Fintype.card (Fin n)) := ⟨K - 2, by simp; omega⟩
  set qMinus := Fintype.orderStatistic idxMinus s
  obtain ⟨hgeM, hltM⟩ := (Fintype.orderStatistic_eq_iff idxMinus s qMinus).mp rfl
  simp only [idxMinus] at hgeM hltM
  rw [Fintype.orderStatistic_eq_iff]
  simp only
  have hle_cnt := card_filter_update_add s i u (· ≤ qMinus)
  have hlt_cnt := card_filter_update_add s i u (· < qMinus)
  simp only [hu.le, hu, not_le_of_gt hsi, lt_asymm hsi, ↓reduceIte] at hle_cnt hlt_cnt
  omega

/-- Single-replacement identity (regime 2a, `appendix.tex:2187`): when `s_{(K+1)} < u` and
`s_i \le s_{(K)}`, replacing `s_i` by `u` shifts the `K`-th smallest value to `s_{(K+1)}`. -/
theorem orderStatistic_update_eq_plus_of_gt_of_le (s : Fin n → ℝ) {K : ℕ} (hK₁ : 1 ≤ K)
    (hKmax : K + 1 ≤ n) (i : Fin n) {u : ℝ}
    (hu : Fintype.orderStatistic ⟨K, by simp; omega⟩ s < u)
    (hsi : s i ≤ Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ s) :
    Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ (Function.update s i u) =
      Fintype.orderStatistic ⟨K, by simp; omega⟩ s := by
  let idx : Fin (Fintype.card (Fin n)) := ⟨K - 1, by simp; omega⟩
  let idxPlus : Fin (Fintype.card (Fin n)) := ⟨K, by simp; omega⟩
  set q0 := Fintype.orderStatistic idx s
  set qPlus := Fintype.orderStatistic idxPlus s
  have hmono : q0 ≤ qPlus := Fintype.orderStatistic_mono s (by simp [idx, idxPlus])
  obtain ⟨_, hlt0⟩ := (Fintype.orderStatistic_eq_iff idx s q0).mp rfl
  obtain ⟨hgeP, hltP⟩ := (Fintype.orderStatistic_eq_iff idxPlus s qPlus).mp rfl
  simp only [idx, idxPlus] at hlt0 hgeP hltP
  rw [Fintype.orderStatistic_eq_iff]
  simp only
  have hle_cnt := card_filter_update_add s i u (· ≤ qPlus)
  have hlt_cnt := card_filter_update_add s i u (· < qPlus)
  have hsi_le : s i ≤ qPlus := hsi.trans hmono
  simp only [not_le_of_gt hu, lt_asymm hu, hsi_le, ↓reduceIte] at hle_cnt hlt_cnt
  rcases eq_or_lt_of_le hmono with heq | hlt_q
  · have hltP' : #{j | s j < qPlus} ≤ K - 1 := heq ▸ hlt0
    split_ifs at hlt_cnt <;> omega
  · have hsi_lt : s i < qPlus := hsi.trans_lt hlt_q
    simp only [hsi_lt, ↓reduceIte] at hlt_cnt
    omega

/-- Single-replacement identity (regime 2b, `appendix.tex:2194`): when `s_{(K+1)} < u` and
`s_{(K)} < s_i`, replacing `s_i` by `u` preserves the `K`-th smallest value `s_{(K)}`. -/
theorem orderStatistic_update_eq_of_gt_of_gt (s : Fin n → ℝ) {K : ℕ} (hK₁ : 1 ≤ K)
    (hKmax : K + 1 ≤ n) (i : Fin n) {u : ℝ}
    (hu : Fintype.orderStatistic ⟨K, by simp; omega⟩ s < u)
    (hsi : Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ s < s i) :
    Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ (Function.update s i u) =
      Fintype.orderStatistic ⟨K - 1, by simp; omega⟩ s := by
  let idx : Fin (Fintype.card (Fin n)) := ⟨K - 1, by simp; omega⟩
  let idxPlus : Fin (Fintype.card (Fin n)) := ⟨K, by simp; omega⟩
  set q0 := Fintype.orderStatistic idx s
  set qPlus := Fintype.orderStatistic idxPlus s
  have hmono : q0 ≤ qPlus := Fintype.orderStatistic_mono s (by simp [idx, idxPlus])
  obtain ⟨hge0, hlt0⟩ := (Fintype.orderStatistic_eq_iff idx s q0).mp rfl
  simp only [idx] at hge0 hlt0
  rw [Fintype.orderStatistic_eq_iff]
  simp only
  have hle_cnt := card_filter_update_add s i u (· ≤ q0)
  have hlt_cnt := card_filter_update_add s i u (· < q0)
  have hu_gt : q0 < u := hmono.trans_lt hu
  simp only [not_le_of_gt hu_gt, lt_asymm hu_gt, not_le_of_gt hsi, lt_asymm hsi, ↓reduceIte]
    at hle_cnt hlt_cnt
  omega

end OrderStatisticUpdate

/-! ### Reference-set simplification, conservative envelope, and coverage transfer -/

section EnvelopeAndCoverage

variable {𝒳 𝒴 : Type*} {n m : ℕ}

private lemma prelimEta_swapCalib_eq_update (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) (y : 𝒴) :
    prelimEta S K hK₁ hK₂ (swapCalib dc dt i j y) =
      Fintype.orderStatistic ⟨K - 1, by simp; omega⟩
        (Function.update (fun ℓ : Fin n ↦ S (dc ℓ).1 (dc ℓ).2) i (S (dt j) y)) := by
  rw [prelimEta_def]
  congr 1
  ext ℓ
  by_cases hℓ : ℓ = i
  · subst hℓ
    simp [swapCalib_self]
  · simp [swapCalib_of_ne dc dt j y hℓ, Function.update_of_ne hℓ]

/-- Closed-form lower-tail reference set `\widetilde{R}_{n+j}^{(1)}` (`appendix.tex:2142-2145`,
`implementation.tex:610-614`) for `S(X_{n+j}, y) < \eta^-`. -/
noncomputable def prelimRefSet1 (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) : Finset (Fin n) :=
  @Finset.filter (Fin n)
      (fun i ↦ S (dc i).1 (dc i).2 ≤ prelimEtaMinus S K hKmin hK₂ dc ∧
        L (dc i).1 (prelimEta S K (by omega) hK₂ dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K (by omega) hK₂ dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ ∪
    @Finset.filter (Fin n)
      (fun i ↦ prelimEtaMinus S K hKmin hK₂ dc < S (dc i).1 (dc i).2 ∧
        L (dc i).1 (prelimEtaMinus S K hKmin hK₂ dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaMinus S K hKmin hK₂ dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ

theorem prelimRefSet1_def (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) :
    prelimRefSet1 L S K hKmin hK₂ 𝔖 dc dt j =
      @Finset.filter (Fin n)
          (fun i ↦ S (dc i).1 (dc i).2 ≤ prelimEtaMinus S K hKmin hK₂ dc ∧
            L (dc i).1 (prelimEta S K (by omega) hK₂ dc) = true ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K (by omega) hK₂ dc) = true)
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ ∪
        @Finset.filter (Fin n)
          (fun i ↦ prelimEtaMinus S K hKmin hK₂ dc < S (dc i).1 (dc i).2 ∧
            L (dc i).1 (prelimEtaMinus S K hKmin hK₂ dc) = true ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaMinus S K hKmin hK₂ dc) = true)
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_prelimRefSet1_iff (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (i : Fin n) :
    i ∈ prelimRefSet1 L S K hKmin hK₂ 𝔖 dc dt j ↔
      (S (dc i).1 (dc i).2 ≤ prelimEtaMinus S K hKmin hK₂ dc ∧
        L (dc i).1 (prelimEta S K (by omega) hK₂ dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K (by omega) hK₂ dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖) ∨
      (prelimEtaMinus S K hKmin hK₂ dc < S (dc i).1 (dc i).2 ∧
        L (dc i).1 (prelimEtaMinus S K hKmin hK₂ dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaMinus S K hKmin hK₂ dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖) := by
  simp [prelimRefSet1_def]

/-- Closed-form upper-tail reference set `\widetilde{R}_{n+j}^{(2)}` (`appendix.tex:2182-2185`,
`implementation.tex:615-620`) for `S(X_{n+j}, y) > \eta^+`. -/
noncomputable def prelimRefSet2 (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) : Finset (Fin n) :=
  @Finset.filter (Fin n)
      (fun i ↦ S (dc i).1 (dc i).2 ≤ prelimEta S K hK₁ (by omega) dc ∧
        L (dc i).1 (prelimEtaPlus S K hKmax dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaPlus S K hKmax dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ ∪
    @Finset.filter (Fin n)
      (fun i ↦ prelimEta S K hK₁ (by omega) dc < S (dc i).1 (dc i).2 ∧
        L (dc i).1 (prelimEta S K hK₁ (by omega) dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K hK₁ (by omega) dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ

theorem prelimRefSet2_def (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) :
    prelimRefSet2 L S K hK₁ hKmax 𝔖 dc dt j =
      @Finset.filter (Fin n)
          (fun i ↦ S (dc i).1 (dc i).2 ≤ prelimEta S K hK₁ (by omega) dc ∧
            L (dc i).1 (prelimEtaPlus S K hKmax dc) = true ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaPlus S K hKmax dc) = true)
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ ∪
        @Finset.filter (Fin n)
          (fun i ↦ prelimEta S K hK₁ (by omega) dc < S (dc i).1 (dc i).2 ∧
            L (dc i).1 (prelimEta S K hK₁ (by omega) dc) = true ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K hK₁ (by omega) dc) = true)
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_prelimRefSet2_iff (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (i : Fin n) :
    i ∈ prelimRefSet2 L S K hK₁ hKmax 𝔖 dc dt j ↔
      (S (dc i).1 (dc i).2 ≤ prelimEta S K hK₁ (by omega) dc ∧
        L (dc i).1 (prelimEtaPlus S K hKmax dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEtaPlus S K hKmax dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖) ∨
      (prelimEta S K hK₁ (by omega) dc < S (dc i).1 (dc i).2 ∧
        L (dc i).1 (prelimEta S K hK₁ (by omega) dc) = true ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ L (swapTest dc dt i j ℓ) (prelimEta S K hK₁ (by omega) dc) = true)
          (Classical.decPred _) Finset.univ) ∈ 𝔖) := by
  simp [prelimRefSet2_def]

/-- Exact reference-set reduction in the lower-tail regime `S(X_{n+j}, y) < \eta^-`
(`appendix.tex:2138-2176`): `\widehat{\mathcal{R}}_{n+j}(y) = \widetilde{R}_{n+j}^{(1)}`. -/
theorem refSet_prelimSetSelection_of_lt (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) {y : 𝒴}
    (hy : S (dt j) y < prelimEtaMinus S K hKmin hK₂ dc) :
    refSet (prelimSetSelection L S K hK₁ hK₂) 𝔖 dc dt j y =
      prelimRefSet1 L S K hKmin hK₂ 𝔖 dc dt j := by
  ext i
  rw [mem_refSet_iff, swapSelection_def, mem_prelimSetSelection_iff, prelimSetSelection_def,
    swapTest_self, mem_prelimRefSet1_iff]
  rcases le_or_gt (S (dc i).1 (dc i).2) (prelimEtaMinus S K hKmin hK₂ dc) with hsi | hsi
  · have hswap : prelimEta S K hK₁ hK₂ (swapCalib dc dt i j y) =
        prelimEta S K (by omega) hK₂ dc := by
      rw [prelimEta_swapCalib_eq_update, prelimEta_def]
      exact orderStatistic_update_eq_of_lt_of_le _ hKmin hK₂ i
        (by rwa [← prelimEtaMinus_def]) (by rwa [← prelimEtaMinus_def])
    rw [hswap]
    have hni : ¬(prelimEtaMinus S K hKmin hK₂ dc < S (dc i).1 (dc i).2) := not_lt_of_ge hsi
    exact ⟨fun ⟨hL, hS⟩ ↦ Or.inl ⟨hsi, hL, hS⟩,
      fun h ↦ h.elim (fun ⟨_, hL, hS⟩ ↦ ⟨hL, hS⟩) fun ⟨hlt, _⟩ ↦ False.elim (hni hlt)⟩
  · have hswap : prelimEta S K hK₁ hK₂ (swapCalib dc dt i j y) =
        prelimEtaMinus S K hKmin hK₂ dc := by
      rw [prelimEta_swapCalib_eq_update, prelimEtaMinus_def]
      exact orderStatistic_update_eq_minus_of_lt_of_gt _ hKmin hK₂ i
        (by rwa [← prelimEtaMinus_def]) (by rwa [← prelimEtaMinus_def])
    rw [hswap]
    have hni : ¬(S (dc i).1 (dc i).2 ≤ prelimEtaMinus S K hKmin hK₂ dc) := not_le_of_gt hsi
    exact ⟨fun ⟨hL, hS⟩ ↦ Or.inr ⟨hsi, hL, hS⟩,
      fun h ↦ h.elim (fun ⟨hle, _⟩ ↦ False.elim (hni hle)) fun ⟨_, hL, hS⟩ ↦ ⟨hL, hS⟩⟩

/-- Exact reference-set reduction in the upper-tail regime `\eta^+ < S(X_{n+j}, y)`
(`appendix.tex:2178-2203`): `\widehat{\mathcal{R}}_{n+j}(y) = \widetilde{R}_{n+j}^{(2)}`. -/
theorem refSet_prelimSetSelection_of_gt (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) {y : 𝒴}
    (hy : prelimEtaPlus S K hKmax dc < S (dt j) y) :
    refSet (prelimSetSelection L S K hK₁ hK₂) 𝔖 dc dt j y =
      prelimRefSet2 L S K hK₁ hKmax 𝔖 dc dt j := by
  ext i
  rw [mem_refSet_iff, swapSelection_def, mem_prelimSetSelection_iff, prelimSetSelection_def,
    swapTest_self, mem_prelimRefSet2_iff]
  have hEtaEq : prelimEta S K hK₁ (by omega) dc = prelimEta S K hK₁ hK₂ dc := rfl
  rcases le_or_gt (S (dc i).1 (dc i).2) (prelimEta S K hK₁ (by omega) dc) with hsi | hsi
  · have hswap : prelimEta S K hK₁ hK₂ (swapCalib dc dt i j y) =
        prelimEtaPlus S K hKmax dc := by
      rw [prelimEta_swapCalib_eq_update, prelimEtaPlus_def]
      exact orderStatistic_update_eq_plus_of_gt_of_le _ hK₁ hKmax i
        (by rwa [← prelimEtaPlus_def]) (by rwa [← prelimEta_def, ← hEtaEq])
    rw [hswap]
    have hni : ¬(prelimEta S K hK₁ (by omega) dc < S (dc i).1 (dc i).2) := not_lt_of_ge hsi
    exact ⟨fun ⟨hL, hS⟩ ↦ Or.inl ⟨hsi, hL, hS⟩,
      fun h ↦ h.elim (fun ⟨_, hL, hS⟩ ↦ ⟨hL, hS⟩) fun ⟨hlt, _⟩ ↦ False.elim (hni hlt)⟩
  · have hswap : prelimEta S K hK₁ hK₂ (swapCalib dc dt i j y) =
        prelimEta S K hK₁ (by omega) dc := by
      rw [prelimEta_swapCalib_eq_update, prelimEta_def]
      exact orderStatistic_update_eq_of_gt_of_gt _ hK₁ hKmax i
        (by rwa [← prelimEtaPlus_def]) (by rwa [← prelimEta_def])
    rw [hswap]
    have hni : ¬(S (dc i).1 (dc i).2 ≤ prelimEta S K hK₁ (by omega) dc) := not_le_of_gt hsi
    exact ⟨fun ⟨hL, hS⟩ ↦ Or.inr ⟨hsi, hL, hS⟩,
      fun h ↦ h.elim (fun ⟨hle, _⟩ ↦ False.elim (hni hle)) fun ⟨_, hL, hS⟩ ↦ ⟨hL, hS⟩⟩

/-- Repaired lower-tail quantile `q_{j,1}` (`\label{def_ps_q}` with `\cup \{+\infty\}` per
`appendix.tex:2175`). -/
noncomputable def prelimQuantile1 (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) : EReal :=
  augmentedQuantile (1 - α) (prelimRefSet1 L S K hKmin hK₂ 𝔖 dc dt j)
    (fun i : Fin n ↦ V (dc i).1 (dc i).2)

theorem prelimQuantile1_def (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hKmin : 2 ≤ K) (hK₂ : K ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    prelimQuantile1 V L S K hKmin hK₂ 𝔖 dc dt α j =
      augmentedQuantile (1 - α) (prelimRefSet1 L S K hKmin hK₂ 𝔖 dc dt j)
        (fun i : Fin n ↦ V (dc i).1 (dc i).2) := by rfl

/-- Repaired upper-tail quantile `q_{j,2}` (`\label{def_ps_q}` with `\cup \{+\infty\}` per
`appendix.tex:2202`). -/
noncomputable def prelimQuantile2 (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hK₁ : 1 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) : EReal :=
  augmentedQuantile (1 - α) (prelimRefSet2 L S K hK₁ hKmax 𝔖 dc dt j)
    (fun i : Fin n ↦ V (dc i).1 (dc i).2)

theorem prelimQuantile2_def (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hK₁ : 1 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    prelimQuantile2 V L S K hK₁ hKmax 𝔖 dc dt α j =
      augmentedQuantile (1 - α) (prelimRefSet2 L S K hK₁ hKmax 𝔖 dc dt j)
        (fun i : Fin n ↦ V (dc i).1 (dc i).2) := by rfl

/-- Tractable conservative JOMI selective prediction set `\widehat{C}_{\alpha,n+j}^{\mathrm{ps}}`
(`\label{eq:conf_pred_set}`, `implementation.tex:601-607, 652-682`). -/
def prelimSelectivePredictionSet (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | prelimEtaMinus S K hKmin (by omega) dc ≤ S (dt j) y ∧
      S (dt j) y ≤ prelimEtaPlus S K hKmax dc} ∪
    {y : 𝒴 | (V (dt j) y : EReal) ≤ prelimQuantile1 V L S K hKmin (by omega) 𝔖 dc dt α j ∧
      S (dt j) y < prelimEtaMinus S K hKmin (by omega) dc} ∪
    {y : 𝒴 | (V (dt j) y : EReal) ≤ prelimQuantile2 V L S K (by omega) hKmax 𝔖 dc dt α j ∧
      prelimEtaPlus S K hKmax dc < S (dt j) y}

theorem prelimSelectivePredictionSet_def (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool)
    (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) :
    prelimSelectivePredictionSet V L S K hKmin hKmax 𝔖 dc dt α j =
      {y : 𝒴 | prelimEtaMinus S K hKmin (by omega) dc ≤ S (dt j) y ∧
          S (dt j) y ≤ prelimEtaPlus S K hKmax dc} ∪
        {y : 𝒴 | (V (dt j) y : EReal) ≤ prelimQuantile1 V L S K hKmin (by omega) 𝔖 dc dt α j ∧
          S (dt j) y < prelimEtaMinus S K hKmin (by omega) dc} ∪
        {y : 𝒴 | (V (dt j) y : EReal) ≤ prelimQuantile2 V L S K (by omega) hKmax 𝔖 dc dt α j ∧
          prelimEtaPlus S K hKmax dc < S (dt j) y} := by rfl

@[simp, grind =]
theorem mem_prelimSelectivePredictionSet_iff (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool)
    (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (y : 𝒴) :
    y ∈ prelimSelectivePredictionSet V L S K hKmin hKmax 𝔖 dc dt α j ↔
      ((prelimEtaMinus S K hKmin (by omega) dc ≤ S (dt j) y ∧
          S (dt j) y ≤ prelimEtaPlus S K hKmax dc) ∨
        ((V (dt j) y : EReal) ≤ prelimQuantile1 V L S K hKmin (by omega) 𝔖 dc dt α j ∧
          S (dt j) y < prelimEtaMinus S K hKmin (by omega) dc)) ∨
      ((V (dt j) y : EReal) ≤ prelimQuantile2 V L S K (by omega) hKmax 𝔖 dc dt α j ∧
        prelimEtaPlus S K hKmax dc < S (dt j) y) := by rfl

/-- Superset guarantee of `\label{prop:conf_pred}` (`implementation.tex:631-633`,
`appendix.tex:2122-2204`): `\widehat{C}_{\alpha,n+j} \subseteq
\widehat{C}_{\alpha,n+j}^{\mathrm{ps}}`. -/
theorem jomiPredictionSet_subset_prelimSelectivePredictionSet (V : 𝒳 → 𝒴 → ℝ)
    (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    jomiPredictionSet V (prelimSetSelection L S K hK₁ hK₂) 𝔖 dc dt α j ⊆
      prelimSelectivePredictionSet V L S K hKmin hKmax 𝔖 dc dt α j := by
  intro y hy
  rw [mem_jomiPredictionSet_iff] at hy
  rw [mem_prelimSelectivePredictionSet_iff]
  rcases lt_or_ge (S (dt j) y) (prelimEtaMinus S K hKmin (by omega) dc) with hlt | hge
  · rw [refSet_prelimSetSelection_of_lt L S K hK₁ hKmin (by omega) 𝔖 dc dt j hlt] at hy
    exact Or.inl (Or.inr ⟨by rwa [prelimQuantile1_def], hlt⟩)
  · rcases lt_or_ge (prelimEtaPlus S K hKmax dc) (S (dt j) y) with hgt | hle
    · rw [refSet_prelimSetSelection_of_gt L S K (by omega) hK₂ hKmax 𝔖 dc dt j hgt] at hy
      exact Or.inr ⟨by rwa [prelimQuantile2_def], hgt⟩
    · exact Or.inl (Or.inl ⟨hge, hle⟩)

/-- Excess-region bound of `\label{prop:conf_pred}` (`implementation.tex:634-637`): every point in
`\widehat{C}_{\alpha,n+j}^{\mathrm{ps}} \setminus \widehat{C}_{\alpha,n+j}` has first-stage score
lying in `[\eta^-, \eta^+]`. -/
theorem prelimSelectivePredictionSet_diff_subset (V : 𝒳 → 𝒴 → ℝ)
    (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ) (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n)
    (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    prelimSelectivePredictionSet V L S K hKmin hKmax 𝔖 dc dt α j \
        jomiPredictionSet V (prelimSetSelection L S K hK₁ hK₂) 𝔖 dc dt α j ⊆
      {y : 𝒴 | prelimEtaMinus S K hKmin (by omega) dc ≤ S (dt j) y ∧
        S (dt j) y ≤ prelimEtaPlus S K hKmax dc} := by
  rintro y ⟨hy_ps, hy_not⟩
  rw [mem_prelimSelectivePredictionSet_iff] at hy_ps
  rw [mem_jomiPredictionSet_iff] at hy_not
  rcases hy_ps with (hmid | ⟨hq1, hlt⟩) | ⟨hq2, hgt⟩
  · exact hmid
  · rw [prelimQuantile1_def,
      ← refSet_prelimSetSelection_of_lt L S K hK₁ hKmin (by omega) 𝔖 dc dt j hlt] at hq1
    exact False.elim (hy_not hq1)
  · rw [prelimQuantile2_def,
      ← refSet_prelimSetSelection_of_gt L S K (by omega) hK₂ hKmax 𝔖 dc dt j hgt] at hq2
    exact False.elim (hy_not hq2)

/-- Enlarging a prediction set family pointwise at test index `j` preserves
`HasStrongSelectionCoverage`. -/
theorem HasStrongSelectionCoverage.mono_predictionSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Shat : Ω → Finset (Fin m)} {Y : Fin m → Ω → 𝒴}
    {Chat₁ Chat₂ : Fin m → Ω → Set 𝒴} {α : ℝ} {j : Fin m} {𝔖 : Set (Finset (Fin m))}
    (hcov : HasStrongSelectionCoverage μ Shat Y Chat₁ α j 𝔖)
    (hsub : ∀ ω, Chat₁ j ω ⊆ Chat₂ j ω) :
    HasStrongSelectionCoverage μ Shat Y Chat₂ α j 𝔖 := by
  intro hne
  exact (hcov hne).trans (measureReal_mono fun ω hω ↦ hsub ω hω)

/-- Selective coverage transfer (`\label{prop:conf_pred}`, `implementation.tex:622-633`): whenever
`jomiPredictionSet` satisfies `HasStrongSelectionCoverage` at level `\alpha` for
`prelimSetSelection`, the tractable superset `prelimSelectivePredictionSet` also satisfies
`HasStrongSelectionCoverage` at level `\alpha`. -/
theorem prelimSelective_hasStrongSelectionCoverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : 𝒳 → 𝒴 → ℝ) (L : 𝒳 → ℝ → Bool) (S : 𝒳 → 𝒴 → ℝ)
    (K : ℕ) (hK₁ : 1 ≤ K) (hK₂ : K ≤ n) (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ n)
    (𝔖 : Set (Finset (Fin m))) (Zcalib : Fin n → Ω → 𝒳 × 𝒴)
    (Ztest : Fin m → Ω → 𝒳 × 𝒴) (α : ℝ) (j : Fin m)
    (hJomi : HasStrongSelectionCoverage μ
      (fun ω ↦ prelimSetSelection L S K hK₁ hK₂ (fun i ↦ Zcalib i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1))
      (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ jomiPredictionSet V (prelimSetSelection L S K hK₁ hK₂) 𝔖
        (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ)
      α j 𝔖) :
    HasStrongSelectionCoverage μ
      (fun ω ↦ prelimSetSelection L S K hK₁ hK₂ (fun i ↦ Zcalib i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1))
      (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ prelimSelectivePredictionSet V L S K hKmin hKmax 𝔖
        (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ)
      α j 𝔖 :=
  hJomi.mono_predictionSet fun ω ↦
    jomiPredictionSet_subset_prelimSelectivePredictionSet V L S K hK₁ hK₂ hKmin hKmax 𝔖
      (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α j

/-- Nonempty-reference counterexample to omitting `\cup \{+\infty\}` in `\label{def_ps_q}`
(`implementation.tex:609-620`): for `n = 3`, `m = 1`, `\beta = 1 / 2`
(`K = \mathrm{prelimRank}(1 / 2, 3) = 2`), and `\alpha = 1 / 5`, there exist genuine score
functions `S, V`, calibration/test data, and a selected test unit `j = 0` such that
`prelimRefSet1` is nonempty (`#prelimRefSet1 = 3`), yet `jomiPredictionSet` is not contained in
the unaugmented version of `prelimSelectivePredictionSet`. -/
theorem exists_not_jomi_subset_unaugmented_prelimSelective :
    ∃ (V S : ℝ → ℝ → ℝ) (L : ℝ → ℝ → Bool) (dc : Fin 3 → ℝ × ℝ) (dt : Fin 1 → ℝ),
      let K := prelimRank (1 / 2) 3
      ∃ (hK₁ : 1 ≤ K) (hK₂ : K ≤ 3) (hKmin : 2 ≤ K) (hKmax : K + 1 ≤ 3),
        (0 : Fin 1) ∈ prelimSetSelection L S K hK₁ hK₂ dc dt ∧
        prelimSetSelection L S K hK₁ hK₂ dc dt ∈ (Set.univ : Set (Finset (Fin 1))) ∧
        (prelimRefSet1 L S K hKmin hK₂ Set.univ dc dt 0).Nonempty ∧
        ¬(jomiPredictionSet V (prelimSetSelection L S K hK₁ hK₂) Set.univ dc dt (1 / 5) 0 ⊆
          {y : ℝ | prelimEtaMinus S K hKmin hK₂ dc ≤ S (dt 0) y ∧
              S (dt 0) y ≤ prelimEtaPlus S K hKmax dc} ∪
            {y : ℝ | (V (dt 0) y : EReal) ≤
                empiricalQuantileEReal (1 - 1 / 5)
                  (fun i : prelimRefSet1 L S K hKmin hK₂ Set.univ dc dt 0 ↦
                    (V (dc i.1).1 (dc i.1).2 : EReal)) ∧
              S (dt 0) y < prelimEtaMinus S K hKmin hK₂ dc} ∪
            {y : ℝ | (V (dt 0) y : EReal) ≤
                empiricalQuantileEReal (1 - 1 / 5)
                  (fun i : prelimRefSet2 L S K hK₁ hKmax Set.univ dc dt 0 ↦
                    (V (dc i.1).1 (dc i.1).2 : EReal)) ∧
              prelimEtaPlus S K hKmax dc < S (dt 0) y}) := by
  classical
  have hK : prelimRank (1 / 2) 3 = 2 := by
    rw [prelimRank_def]
    norm_num
  let V : ℝ → ℝ → ℝ := fun _ y ↦ |y|
  let S : ℝ → ℝ → ℝ := fun _ y ↦ y
  let L : ℝ → ℝ → Bool := fun _ _ ↦ true
  let dc : Fin 3 → ℝ × ℝ := fun _ ↦ (0, 0)
  let dt : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨V, S, L, dc, dt, ?_⟩
  dsimp only
  rw [hK]
  have hEtaM : prelimEtaMinus S 2 (by decide) (by decide) dc = 0 := by
    rw [prelimEtaMinus_def, Fintype.orderStatistic_const]
  have hEtaP : prelimEtaPlus S 2 (by decide) dc = 0 := by
    rw [prelimEtaPlus_def, Fintype.orderStatistic_const]
  have hR1 : prelimRefSet1 L S 2 (by decide) (by decide) Set.univ dc dt 0 = Finset.univ := by
    ext i
    simp [L, S, hEtaM, dc]
  refine ⟨by decide, by decide, by decide, by decide, by simp [L], Set.mem_univ _,
    ⟨0, by simp [hR1]⟩, fun hsub ↦ ?_⟩
  have hjomi : (-1 : ℝ) ∈ jomiPredictionSet V (prelimSetSelection L S 2 (by decide) (by decide))
      Set.univ dc dt (1 / 5) 0 := by
    rw [mem_jomiPredictionSet_iff, coe_le_augmentedQuantile_iff (by norm_num) (by norm_num)]
    have href_univ : refSet (prelimSetSelection L S 2 (by decide) (by decide)) Set.univ dc dt
        0 (-1) = Finset.univ := by
      ext i
      simp [swapSelection_def, L]
    rw [href_univ]
    have hle : (#{i : Fin 3 | V (dc i).1 (dc i).2 < V (dt 0) (-1)} : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    have hcard_univ : (#(Finset.univ : Finset (Fin 3)) + 1 : ℕ) = 4 := by decide
    rw [hcard_univ]
    norm_num at hle ⊢
  have hmem := hsub hjomi
  let R1 := prelimRefSet1 L S 2 (by decide) (by decide) Set.univ dc dt 0
  have _ : Nonempty R1 := ⟨⟨0, by simp [R1, hR1]⟩⟩
  have hq1 : empiricalQuantileEReal (1 - (1 / 5 : ℝ))
      (fun i : R1 ↦ (V (dc i.1).1 (dc i.1).2 : EReal)) = 0 := by
    rw [empiricalQuantileEReal_eq_orderStatistic (by norm_num) (by norm_num)]
    simp [V, dc]
  simp only [Set.mem_union, Set.mem_ofPred_eq, hEtaM, hEtaP, S, dt] at hmem
  rcases hmem with (⟨h1, _⟩ | ⟨hq, _⟩) | ⟨_, hgt⟩
  · linarith
  · rw [hq1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq
    norm_num [V] at hq
  · linarith

end EnvelopeAndCoverage

end Papers.arxiv_2403_03868
