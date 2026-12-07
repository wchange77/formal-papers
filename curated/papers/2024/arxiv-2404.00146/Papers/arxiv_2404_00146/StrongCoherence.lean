module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiyuan Yu, Jia He, Maggie Cheng, "Fast
   Orthogonal Matching Pursuit through Successive Regression", arXiv:2404.00146 (v1),
   https://arxiv.org/abs/2404.00146. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00146.StrongRecovery
public import Papers.arxiv_2404_00146.WeakRecovery

/-!
# Single-Atom ($c = 1$) Ratio Equivalences, Coherence Recovery, and Non-Vacuity Witnesses

Formalization of the single-atom ($c = 1$) greedy choice ratio equivalences, cumulative-coherence
sufficiency (`lm-strong-mu`), the $n + l \le 2k - 1$ index bound (`eq:n+l`), mutual-coherence
recovery (`eq:thm-strong-mu` / `eq:ultimate` for $c = 1$), and joint non-vacuity witnesses on a
non-orthogonal unit-column dictionary under standard Lean axioms:

- Exact equality of `stepGreedyRatio`, `strongGreedyRatio`, and `weakGreedyRatio` at block size
  $c = 1$.
- Cumulative-coherence sufficiency `weakGreedyRatio_lt_one_of_cumulativeCoherence_subset` for
  both `weakGreedyRatio` and `stepGreedyRatio` at $c = 1$.
- Index-count inequality `card_union_add_min_sdiff_le_two_mul_sub_one` showing $n + l \le 2k - 1$
  along strong recovery trajectories ($\Gamma \subseteq \Lambda_{\mathrm{opt}}$).
- Exact single-atom recovery `bsr_strong_coherence_recovery_c_one` within $k = \lceil k / 1
  \rceil$ iterations under $(2k - 1)\mu < 1$.
- Joint non-vacuity witness `nonvacuity_strong_recovery_witness` on a concrete non-orthogonal
  rational unit-column dictionary in $\mathbb{R}^{4 \times 4}$ for both $c = 1$ and $c = 2$.

## Main declarations

- `Papers.arxiv_2404_00146.blockCorrNorm_singleton`
- `Papers.arxiv_2404_00146.strongGreedyRatio_one`
- `Papers.arxiv_2404_00146.stepGreedyRatio_one_eq_weakGreedyRatio`
- `Papers.arxiv_2404_00146.weakGreedyRatio_lt_one_of_cumulativeCoherence_subset`
- `Papers.arxiv_2404_00146.card_union_add_min_sdiff_le_two_mul_sub_one`
- `Papers.arxiv_2404_00146.bsr_strong_coherence_recovery_c_one`
- `Papers.arxiv_2404_00146.nonvacuity_strong_recovery_witness`

## Source correspondence

- Section 3.1.2 (`shorttheory.tex:128-142`): `eq:thm-strong-mu` and `eq:ultimate`.
- Appendix E (`appendix.tex:145-217`): `lm-strong-mu`, `eq:n+l`, and proof of `eq:thm-strong-mu`.

## Formalization Notes

For $c \ge 2$, `lm-strong-mu` and `eq:thm-strong-mu` fail on unit-column dictionaries
(counterexamples in `Errata.lean`); here we formalize the valid single-atom ($c = 1$)
specialization together with concrete $c = 1$ and $c = 2$ non-orthogonal recovery witnesses.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 1: Single-Atom ($c = 1$) Greedy Ratio Equivalences -/

/-- For a singleton block $\{j\}$, `blockCorrNorm` equals $|\langle \boldsymbol{\varphi}_j,
\boldsymbol{r} \rangle|$. -/
@[simp, grind =]
theorem blockCorrNorm_singleton {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : Fin d) (r : EuclideanSpace ℝ (Fin N)) :
    blockCorrNorm Φ {j} r = |⟪Φ.colEuclidean j, r⟫_ℝ| := by
  rw [blockCorrNorm_def, Finset.sum_singleton, Real.sqrt_sq_eq_abs]

private lemma singleton_inter_card_lt_iff {d : ℕ} {j₁ j₂ : Fin d} {S : Finset (Fin d)} :
    ({j₁} ∩ S).card < ({j₂} ∩ S).card ↔ j₁ ∉ S ∧ j₂ ∈ S := by
  classical
  by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S <;> simp [h1, h2]

/-- At block size $c = 1$, `strongGreedyRatio` coincides identically with `weakGreedyRatio`. -/
@[simp]
theorem strongGreedyRatio_one {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    strongGreedyRatio Φ Λopt 1 r = weakGreedyRatio Φ Λopt r := by
  classical
  rw [strongGreedyRatio_def, weakGreedyRatio_def]
  by_cases hA : (Finset.univ \ Λopt).Nonempty
  · by_cases hB : Λopt.Nonempty
    · obtain ⟨j₁₀, hj₁₀⟩ := hA
      obtain ⟨j₂₀, hj₂₀⟩ := hB
      have hnum : greedyNumerator Φ Λopt 1 r = maxAbsCorr Φ (Finset.univ \ Λopt) r := by
        rw [greedyNumerator_def, maxAbsCorr_def]
        congr 2; ext v
        refine ⟨fun ⟨Ω₁, Ω₂, h1, h2, hlt, hv⟩ ↦ ?_, fun ⟨j₁, hj₁, hv⟩ ↦ ?_⟩
        · obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
          have hmem := singleton_inter_card_lt_iff.mp hlt
          exact ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hmem.1⟩,
            hv.trans (blockCorrNorm_singleton Φ j₁ r)⟩
        · exact ⟨{j₁}, {j₂₀}, Finset.card_singleton j₁, Finset.card_singleton j₂₀,
            singleton_inter_card_lt_iff.mpr ⟨(Finset.mem_sdiff.mp hj₁).2, hj₂₀⟩,
            hv.trans (blockCorrNorm_singleton Φ j₁ r).symm⟩
      have hden : greedyDenominator Φ Λopt 1 r = maxAbsCorr Φ Λopt r := by
        rw [greedyDenominator_def, maxAbsCorr_def]
        congr 2; ext v
        refine ⟨fun ⟨Ω₁, Ω₂, h1, h2, hlt, hv⟩ ↦ ?_, fun ⟨j₂, hj₂, hv⟩ ↦ ?_⟩
        · obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
          exact ⟨j₂, (singleton_inter_card_lt_iff.mp hlt).2,
            hv.trans (blockCorrNorm_singleton Φ j₂ r)⟩
        · exact ⟨{j₁₀}, {j₂}, Finset.card_singleton j₁₀, Finset.card_singleton j₂,
            singleton_inter_card_lt_iff.mpr ⟨(Finset.mem_sdiff.mp hj₁₀).2, hj₂⟩,
            hv.trans (blockCorrNorm_singleton Φ j₂ r).symm⟩
      rw [hnum, hden]
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      have hden0 : greedyDenominator Φ ∅ 1 r = 0 := by
        rw [greedyDenominator_def]
        have hs : insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
            Ω₁.card = 1 ∧ Ω₂.card = 1 ∧ (Ω₁ ∩ ∅).card < (Ω₂ ∩ ∅).card ∧
              v = blockCorrNorm Φ Ω₂ r} = {0} := by
          ext v; simp
        rw [hs, csSup_singleton]
      rw [hden0, maxAbsCorr_empty, div_zero, div_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hnum0 : greedyNumerator Φ Λopt 1 r = 0 := by
      rw [greedyNumerator_def]
      have hs : insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
          Ω₁.card = 1 ∧ Ω₂.card = 1 ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
            v = blockCorrNorm Φ Ω₁ r} = {0} := by
        ext v
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          or_iff_left_iff_imp]
        rintro ⟨Ω₁, Ω₂, h1, h2, hlt, _⟩
        obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
        have hj₁_not : j₁ ∉ Λopt := (singleton_inter_card_lt_iff.mp hlt).1
        have hm : j₁ ∈ Finset.univ \ Λopt := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁_not⟩
        rw [hA] at hm
        exact False.elim (Finset.notMem_empty j₁ hm)
      rw [hs, csSup_singleton]
    rw [hnum0, hA, maxAbsCorr_empty, zero_div, zero_div]

/-- When $\Gamma \subseteq \Lambda_{\mathrm{opt}}$ and $\boldsymbol{r}$ is orthogonal to all
columns in $\Gamma$, the step-restricted single-atom ratio `stepGreedyRatio Φ Λopt Γ 1 r` equals
`weakGreedyRatio Φ Λopt r`. -/
theorem stepGreedyRatio_one_eq_weakGreedyRatio {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λopt Γ : Finset (Fin d)} {r : EuclideanSpace ℝ (Fin N)} (hΓ : Γ ⊆ Λopt)
    (horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0) :
    stepGreedyRatio Φ Λopt Γ 1 r = weakGreedyRatio Φ Λopt r := by
  classical
  rw [stepGreedyRatio_def, weakGreedyRatio_def]
  by_cases hA : (Finset.univ \ Λopt).Nonempty
  · by_cases hB : (Λopt \ Γ).Nonempty
    · obtain ⟨j₁₀, hj₁₀⟩ := hA
      obtain ⟨j₂₀, hj₂₀⟩ := hB
      have hj₁₀_not_Γ : j₁₀ ∉ Γ := fun hm ↦ (Finset.mem_sdiff.mp hj₁₀).2 (hΓ hm)
      have hj₂₀_not_Γ : j₂₀ ∉ Γ := (Finset.mem_sdiff.mp hj₂₀).2
      have hnum : stepGreedyNumerator Φ Λopt Γ 1 r = maxAbsCorr Φ (Finset.univ \ Λopt) r := by
        rw [stepGreedyNumerator_def, maxAbsCorr_def]
        congr 2; ext v
        refine ⟨fun ⟨Ω₁, Ω₂, hsub₁, _, h1, h2, hlt, hv⟩ ↦ ?_, fun ⟨j₁, hj₁, hv⟩ ↦ ?_⟩
        · obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
          have hj₁_not_Γ : j₁ ∉ Γ :=
            (Finset.mem_sdiff.mp (hsub₁ (Finset.mem_singleton_self j₁))).2
          have hj₁_not_P : j₁ ∉ Λopt \ Γ := (singleton_inter_card_lt_iff.mp hlt).1
          have hj₁_not_Λ : j₁ ∉ Λopt :=
            fun hm ↦ hj₁_not_P (Finset.mem_sdiff.mpr ⟨hm, hj₁_not_Γ⟩)
          exact ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁_not_Λ⟩,
            hv.trans (blockCorrNorm_singleton Φ j₁ r)⟩
        · have hj₁_not_Λ : j₁ ∉ Λopt := (Finset.mem_sdiff.mp hj₁).2
          have hj₁_not_Γ : j₁ ∉ Γ := fun hm ↦ hj₁_not_Λ (hΓ hm)
          exact ⟨{j₁}, {j₂₀},
            Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁_not_Γ⟩),
            Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂₀, hj₂₀_not_Γ⟩),
            Finset.card_singleton j₁, Finset.card_singleton j₂₀,
            singleton_inter_card_lt_iff.mpr
              ⟨fun hm ↦ hj₁_not_Λ (Finset.mem_sdiff.mp hm).1, hj₂₀⟩,
            hv.trans (blockCorrNorm_singleton Φ j₁ r).symm⟩
      have hden : stepGreedyDenominator Φ Λopt Γ 1 r = maxAbsCorr Φ (Λopt \ Γ) r := by
        rw [stepGreedyDenominator_def, maxAbsCorr_def]
        congr 2; ext v
        refine ⟨fun ⟨Ω₁, Ω₂, _, _, h1, h2, hlt, hv⟩ ↦ ?_, fun ⟨j₂, hj₂, hv⟩ ↦ ?_⟩
        · obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
          exact ⟨j₂, (singleton_inter_card_lt_iff.mp hlt).2,
            hv.trans (blockCorrNorm_singleton Φ j₂ r)⟩
        · exact ⟨{j₁₀}, {j₂},
            Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁₀, hj₁₀_not_Γ⟩),
            Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, (Finset.mem_sdiff.mp hj₂).2⟩),
            Finset.card_singleton j₁₀, Finset.card_singleton j₂,
            singleton_inter_card_lt_iff.mpr
              ⟨fun hm ↦ (Finset.mem_sdiff.mp hj₁₀).2 (Finset.mem_sdiff.mp hm).1, hj₂⟩,
            hv.trans (blockCorrNorm_singleton Φ j₂ r).symm⟩
      rw [hnum, hden, maxAbsCorr_sdiff_eq_of_ortho horth Λopt]
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hden0 : stepGreedyDenominator Φ Λopt Γ 1 r = 0 := by
        rw [stepGreedyDenominator_def]
        have hs : insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
            Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧ Ω₁.card = 1 ∧ Ω₂.card = 1 ∧
              (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
              v = blockCorrNorm Φ Ω₂ r} = {0} := by
          ext v; simp [hB]
        rw [hs, csSup_singleton]
      have hden_empty : maxAbsCorr Φ Λopt r = 0 := by
        rw [← maxAbsCorr_sdiff_eq_of_ortho horth Λopt, hB, maxAbsCorr_empty]
      rw [hden0, hden_empty, div_zero, div_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hnum0 : stepGreedyNumerator Φ Λopt Γ 1 r = 0 := by
      rw [stepGreedyNumerator_def]
      have hs : insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
          Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧ Ω₁.card = 1 ∧ Ω₂.card = 1 ∧
            (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
            v = blockCorrNorm Φ Ω₁ r} = {0} := by
        ext v
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          or_iff_left_iff_imp]
        rintro ⟨Ω₁, Ω₂, hsub₁, _, h1, h2, hlt, _⟩
        obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨j₂, rfl⟩ := Finset.card_eq_one.mp h2
        have hj₁_not_Γ : j₁ ∉ Γ :=
          (Finset.mem_sdiff.mp (hsub₁ (Finset.mem_singleton_self j₁))).2
        have hj₁_not_P : j₁ ∉ Λopt \ Γ := (singleton_inter_card_lt_iff.mp hlt).1
        have hj₁_not_Λ : j₁ ∉ Λopt := fun hm ↦ hj₁_not_P (Finset.mem_sdiff.mpr ⟨hm, hj₁_not_Γ⟩)
        have hm : j₁ ∈ Finset.univ \ Λopt := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁_not_Λ⟩
        rw [hA] at hm
        exact False.elim (Finset.notMem_empty j₁ hm)
      rw [hs, csSup_singleton]
    rw [hnum0, hA, maxAbsCorr_empty, zero_div, zero_div]

/-! ### Section 2: Cumulative-Coherence Sufficiency and Mutual-Coherence Recovery ($c = 1$) -/

/-- Repaired cumulative-coherence sufficiency for single-atom ($c = 1$) strong recovery: when
$\Gamma \subseteq \Lambda_{\mathrm{opt}}$, $|\Lambda_{\mathrm{opt}}| \le k$, $l =
\min(|\Lambda_{\mathrm{opt}} \setminus \Gamma|, k - 1)$, $n = |\Lambda_{\mathrm{opt}}|$, and
$\mu_1(l) + \mu_1(n) < 1$ on a unit-column dictionary $\Phi$, both `weakGreedyRatio` and
`stepGreedyRatio` at $c = 1$ are strictly less than $1$ for any nonzero residual $\boldsymbol{r}$
on $\Gamma$. -/
theorem weakGreedyRatio_lt_one_of_cumulativeCoherence_subset {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ : Finset (Fin d)}
    (hx : signalSupport x ⊆ Λopt) (hΛk : Λopt.card ≤ k) (hΓ : Γ ⊆ Λopt)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) ≠ 0)
    (hcoh : cumulativeCoherence Φ (min (Λopt \ Γ).card (k - 1)) +
      cumulativeCoherence Φ Λopt.card < 1) :
    weakGreedyRatio Φ Λopt
      (Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) < 1 ∧
    stepGreedyRatio Φ Λopt Γ 1
      (Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) < 1 := by
  set y := Φ.toEuclideanLin x
  set r := y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)
  have horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0 :=
    fun j hj ↦ inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ y hj
  have hpos : 0 < maxAbsCorr Φ Λopt r :=
    (maxAbsCorr_pos_of_residual_ne_zero rfl hx rfl hr).2.2
  have hcard : (Λopt \ Γ).card ≤ k :=
    (Finset.card_le_card (Finset.sdiff_subset (s := Λopt) (t := Γ))).trans hΛk
  have hunion : (Λopt ∪ Γ).card = Λopt.card := by
    rw [Finset.union_eq_left.mpr hΓ]
  have hw_raw : weakGreedyRatio Φ Λopt r < 1 :=
    weakGreedyRatio_lt_one_of_cumulativeCoherence hΦ rfl hx hcard rfl hr (hunion ▸ hcoh)
  have hlt_corr : maxAbsCorr Φ (Finset.univ \ Λopt) r < maxAbsCorr Φ Λopt r :=
    (weakGreedyRatio_lt_one_iff Φ Λopt r hpos).mp hw_raw
  have hw : weakGreedyRatio Φ Λopt r < 1 :=
    (weakGreedyRatio_lt_one_iff Φ Λopt r hpos).mpr hlt_corr
  exact ⟨hw, (stepGreedyRatio_one_eq_weakGreedyRatio Φ hΓ horth).trans_lt hw⟩

/-- Equation `(eq:n+l)` from Appendix E: whenever $\Gamma \subseteq \Lambda_{\mathrm{opt}}$,
$|\Lambda_{\mathrm{opt}}| \le k$, and $k \ge 1$, the active support union size
$n = |\Lambda_{\mathrm{opt}} \cup \Gamma| = |\Lambda_{\mathrm{opt}}|$ and
$l = \min(|\Lambda_{\mathrm{opt}} \setminus \Gamma|, k - 1)$ satisfy $n + l \le 2k - 1$. -/
theorem card_union_add_min_sdiff_le_two_mul_sub_one {d k : ℕ} {Λopt Γ : Finset (Fin d)}
    (hk : 1 ≤ k) (hΛ : Λopt.card ≤ k) (hΓ : Γ ⊆ Λopt) :
    (Λopt ∪ Γ).card + min (Λopt \ Γ).card (k - 1) ≤ 2 * k - 1 := by
  rw [Finset.union_eq_left.mpr hΓ]
  have hmin : min (Λopt \ Γ).card (k - 1) ≤ k - 1 := Nat.min_le_right _ _
  omega

/-- Repaired single-atom ($c = 1$) mutual-coherence exact recovery guarantee: for any unit-column
dictionary $\Phi \in \mathbb{R}^{N \times d}$ with $1 \le k \le d$ and $(2k - 1)\mu < 1$, and any
$k$-sparse signal $\boldsymbol{x}$, every $c = 1$ BSR / OMP / OMP-SR trajectory recovers
$\boldsymbol{r}^k = 0$, $\mathrm{supp}(\boldsymbol{x}) \subseteq \Gamma^k$, and
$\hat{\boldsymbol{x}} = \boldsymbol{x}$ within $k = \lceil k / 1 \rceil$ iterations. -/
theorem bsr_strong_coherence_recovery_c_one {N d k : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (hΦ : IsUnitColumnDictionary Φ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hmu : (2 * (k : ℝ) - 1) * Φ.mutualCoherence < 1)
    (x : EuclideanSpace ℝ (Fin d)) (hx : IsSparse k x)
    (Γ : ℕ → Finset (Fin d)) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k,
      (Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) = 0 ∧
        Γ (t + 1) = Γ t) ∨
      (∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = 1 ∧
        (∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = 1 →
          blockCorrNorm Φ Ω'
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) ≤
          blockCorrNorm Φ Ω
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)))) ∧
        Γ (t + 1) = Γ t ∪ Ω)) :
    let y := Φ.toEuclideanLin x
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      signalSupport x ⊆ Γ k ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
          (pinvLeastSquares Φ (Γ k) y) = x ∧
      (∀ t < k,
        Φ.toEuclideanLin x -
            (submatrixCols Φ (Γ t)).toEuclideanLin
              (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) ≠ 0 →
          stepGreedyRatio Φ (signalSupport x) (Γ t) 1
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) < 1) := by
  classical
  set y := Φ.toEuclideanLin x
  set Λopt := signalSupport x
  let res : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦
    y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
  have hΛk : Λopt.card ≤ k := by
    rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx
    exact hx
  have hinj_card : ∀ S : Finset (Fin d), S.card ≤ k →
      Function.Injective (submatrixCols Φ S).mulVec := by
    intro S hSk
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence hΦ ?_
    have h1 := cumulativeCoherence_le_nat_mul_mutualCoherence hΦ (S.card - 1)
    have hcast : ((S.card - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hsub : S.card - 1 ≤ 2 * k - 1 := by omega
      have hpos : 1 ≤ 2 * k := by omega
      exact (Nat.cast_le.mpr hsub).trans_eq (by rw [Nat.cast_sub hpos]; push_cast; ring)
    exact (h1.trans (mul_le_mul_of_nonneg_right hcast
      (Matrix.mutualCoherence_nonneg Φ))).trans_lt hmu
  have hrho_of_sub : ∀ G : Finset (Fin d), G ⊆ Λopt →
      y - (submatrixCols Φ G).toEuclideanLin (pinvLeastSquares Φ G y) ≠ 0 →
      stepGreedyRatio Φ Λopt G 1
        (y - (submatrixCols Φ G).toEuclideanLin (pinvLeastSquares Φ G y)) < 1 := by
    intro G hG hrG
    have hnl := card_union_add_min_sdiff_le_two_mul_sub_one hk hΛk hG
    rw [Finset.union_eq_left.mpr hG] at hnl
    have hcoh_sum :
        cumulativeCoherence Φ (min (Λopt \ G).card (k - 1)) +
          cumulativeCoherence Φ Λopt.card < 1 := by
      have h1 := cumulativeCoherence_le_nat_mul_mutualCoherence hΦ (min (Λopt \ G).card (k - 1))
      have h2 := cumulativeCoherence_le_nat_mul_mutualCoherence hΦ Λopt.card
      have hcast :
          ((min (Λopt \ G).card (k - 1) : ℕ) : ℝ) + (Λopt.card : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have hle_nat : min (Λopt \ G).card (k - 1) + Λopt.card ≤ 2 * k - 1 := by omega
        have hpos : 1 ≤ 2 * k := by omega
        have hc := Nat.cast_le (α := ℝ).mpr hle_nat
        rwa [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
      calc
        cumulativeCoherence Φ (min (Λopt \ G).card (k - 1)) + cumulativeCoherence Φ Λopt.card
          ≤ (((min (Λopt \ G).card (k - 1) : ℕ) : ℝ) + (Λopt.card : ℝ)) *
              Φ.mutualCoherence := by linarith
        _ ≤ (2 * (k : ℝ) - 1) * Φ.mutualCoherence :=
            mul_le_mul_of_nonneg_right hcast (Matrix.mutualCoherence_nonneg Φ)
        _ < 1 := hmu
    exact (weakGreedyRatio_lt_one_of_cumulativeCoherence_subset hΦ Finset.Subset.rfl hΛk hG hrG
      hcoh_sum).2
  have hcard_le : ∀ t ≤ k, (Γ t).card ≤ t := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      have hc_t := ih (Nat.le_of_succ_le ht)
      rcases hstep t (Nat.lt_of_succ_le ht) with ⟨_, heq⟩ | ⟨Ω, _, hΩc, _, heq⟩
      · rw [heq]; omega
      · rw [heq]; exact (Finset.card_union_le _ _).trans (by omega)
  have hinv_sub : ∀ t ≤ k, Γ t ⊆ Λopt ∨ Λopt ⊆ Γ t := by
    intro t ht
    induction t with
    | zero => left; simp [hΓ0]
    | succ t ih =>
      have ht_lt : t < k := Nat.lt_of_succ_le ht
      have hmono : Γ t ⊆ Γ (t + 1) := by
        rcases hstep t ht_lt with ⟨_, heq⟩ | ⟨Ω, _, _, _, heq⟩
        · exact heq ▸ Finset.Subset.rfl
        · exact heq ▸ Finset.subset_union_left
      rcases ih (Nat.le_of_succ_le ht) with hΓsub | hsup
      · by_cases hrt : res t = 0
        · have hinj_u : Function.Injective (submatrixCols Φ (Γ t ∪ Λopt)).mulVec := by
            rw [Finset.union_eq_right.mpr hΓsub]
            exact hinj_card Λopt hΛk
          have hsub_t :=
            (piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero rfl hrt hinj_u).2
          exact Or.inr (hsub_t.trans hmono)
        · rcases hstep t ht_lt with ⟨hr0, _⟩ | ⟨Ω, hΩsub, hΩcard, hΩmax, heq⟩
          · exact False.elim (hrt hr0)
          · have hcard_d : (Γ t).card + 1 ≤ d := by
              have := hcard_le t (Nat.le_of_lt ht_lt); omega
            obtain ⟨_, hc_le_imp, _⟩ :=
              stepGreedyRatio_lt_one_step_progress (Λopt := Λopt) Finset.Subset.rfl le_rfl hcard_d
                hrt (hrho_of_sub (Γ t) hΓsub hrt) hΩsub hΩcard hΩmax
            have hne_sdiff : (Λopt \ Γ t).Nonempty :=
              (maxAbsCorr_pos_of_residual_ne_zero rfl Finset.Subset.rfl rfl hrt).1
            have h1_le : 1 ≤ (Λopt \ Γ t).card := Finset.card_pos.mpr hne_sdiff
            left
            rw [heq]
            exact Finset.union_subset hΓsub ((hc_le_imp h1_le).1.trans Finset.sdiff_subset)
      · exact Or.inr (hsup.trans hmono)
  have hrho_all : ∀ t < k, res t ≠ 0 → stepGreedyRatio Φ Λopt (Γ t) 1 (res t) < 1 := by
    intro t ht hrt
    rcases hinv_sub t (Nat.le_of_lt ht) with hΓsub | hsup
    · exact hrho_of_sub (Γ t) hΓsub hrt
    · exact False.elim (hrt (sub_pinvLeastSquares_eq_zero_of_signalSupport_subset rfl hsup))
  have hrec := bsr_strong_exact_recovery_of_ceilDiv_mul_le Φ x hx le_rfl
    (by simpa [ceilDiv_one] using hkd) Γ hΓ0 (by simpa only [ceilDiv_one] using hstep)
    (by simpa only [ceilDiv_one] using hrho_all)
  have hrec_cast : ∀ m : ℕ, m = k →
      (y - (submatrixCols Φ (Γ m)).toEuclideanLin (pinvLeastSquares Φ (Γ m) y) = 0 ∧
        (Γ m).card ≤ m * 1 ∧
        (Function.Injective (submatrixCols Φ Λopt).mulVec → Λopt ⊆ Γ m) ∧
        (Function.Injective (submatrixCols Φ Λopt).mulVec →
          Function.Injective (submatrixCols Φ (Γ m)).mulVec →
            LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ m))
              (pinvLeastSquares Φ (Γ m) y) = x)) →
      (y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
        (Γ k).card ≤ k ∧
        (Function.Injective (submatrixCols Φ Λopt).mulVec → Λopt ⊆ Γ k) ∧
        (Function.Injective (submatrixCols Φ Λopt).mulVec →
          Function.Injective (submatrixCols Φ (Γ k)).mulVec →
            LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
              (pinvLeastSquares Φ (Γ k) y) = x)) := by
    rintro m rfl ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by simpa using h2, h3, h4⟩
  obtain ⟨hres_k, hcard_k, hsupp_k, hsig_k⟩ := hrec_cast (k ⌈/⌉ 1) (ceilDiv_one k) hrec
  exact ⟨hres_k, hsupp_k (hinj_card Λopt hΛk),
    hsig_k (hinj_card Λopt hΛk) (hinj_card (Γ k) hcard_k), hrho_all⟩

/-! ### Section 3: Joint Intended-Domain Non-Vacuity Witness ($c = 1$ and $c = 2$) -/

private noncomputable def witnessDict : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 7 / 25, 0, 0;
     0, 24 / 25, 7 / 25, 0;
     0, 0, 24 / 25, 7 / 25;
     0, 0, 0, 24 / 25]

private noncomputable def witnessSignal : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1, 0, 0]

private lemma witnessDict_isUnit : IsUnitColumnDictionary witnessDict := by
  intro j
  have hsq : ‖witnessDict.colEuclidean j‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases j <;>
      simp [witnessDict, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] <;>
      norm_num
  nlinarith [norm_nonneg (witnessDict.colEuclidean j)]

private lemma witnessDict_inner (i j : Fin 4) :
    ⟪witnessDict.colEuclidean i, witnessDict.colEuclidean j⟫_ℝ =
      ∑ p : Fin 4, witnessDict p i * witnessDict p j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Matrix.colEuclidean_apply, mul_comm]

private lemma witnessDict_mutualCoherence : witnessDict.mutualCoherence = 7 / 25 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.mutualCoherence_le_iff witnessDict (by norm_num)).mpr fun i j hij ↦ ?_
    rw [witnessDict_isUnit i, witnessDict_isUnit j, mul_one, div_one, witnessDict_inner]
    fin_cases i <;> fin_cases j <;>
      simp [witnessDict, Fin.sum_univ_four] at hij ⊢
    all_goals norm_num
  · have h := abs_inner_le_mutualCoherence witnessDict_isUnit (i := 0) (j := 1) (by decide)
    have h01 : ⟪witnessDict.colEuclidean 0, witnessDict.colEuclidean 1⟫_ℝ = 7 / 25 := by
      rw [witnessDict_inner]
      simp [witnessDict, Fin.sum_univ_four]
    rw [h01, abs_of_pos (by norm_num)] at h
    exact h

private lemma witnessSignal_support : signalSupport witnessSignal = ({0, 1} : Finset (Fin 4)) := by
  ext j
  rw [mem_signalSupport_iff]
  fin_cases j <;> simp [witnessSignal]

private lemma witnessSignal_y_inner (j : Fin 4) :
    ⟪witnessDict.colEuclidean j, witnessDict.toEuclideanLin witnessSignal⟫_ℝ =
      if j = 0 then (32 : ℝ) / 25
      else if j = 1 then (32 : ℝ) / 25
      else if j = 2 then (168 : ℝ) / 625
      else 0 := by
  rw [toEuclideanLin_eq_sum_smul_colEuclidean, inner_sum]
  simp_rw [real_inner_smul_right, witnessDict_inner]
  fin_cases j <;>
    simp [witnessDict, witnessSignal, Fin.sum_univ_four] <;>
    norm_num

private lemma witnessSignal_step1_residual :
    let y := witnessDict.toEuclideanLin witnessSignal
    let r₁ := y - (submatrixCols witnessDict ({0} : Finset (Fin 4))).toEuclideanLin
      (pinvLeastSquares witnessDict ({0} : Finset (Fin 4)) y)
    r₁ = WithLp.toLp 2 ![0, 24 / 25, 0, 0] := by
  intro y r₁
  let Γ₁ : Finset (Fin 4) := {0}
  have hinj : Function.Injective (submatrixCols witnessDict Γ₁).mulVec := by
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence witnessDict_isUnit ?_
    simp [Γ₁]
  let s₀ : EuclideanSpace ℝ Γ₁ := WithLp.toLp 2 fun _ ↦ (32 : ℝ) / 25
  have hres_s₀ : y - (submatrixCols witnessDict Γ₁).toEuclideanLin s₀ =
      WithLp.toLp 2 ![0, 24 / 25, 0, 0] := by
    ext p
    fin_cases p <;>
      simp [y, witnessDict, witnessSignal, s₀, Γ₁, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    norm_num
  have horth_s₀ :
      ∀ w : EuclideanSpace ℝ Γ₁,
        ⟪y - (submatrixCols witnessDict Γ₁).toEuclideanLin s₀,
          (submatrixCols witnessDict Γ₁).toEuclideanLin (s₀ - w)⟫_ℝ = 0 := by
    intro w
    rw [hres_s₀, toEuclideanLin_submatrixCols_eq_sum, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : j.1 = 0 := Finset.mem_singleton.mp j.2
    rw [real_inner_smul_right, hj0, PiLp.inner_apply]
    simp [witnessDict, Fin.sum_univ_four]
  have hls : IsSubspaceLeastSquares witnessDict Γ₁ y s₀ := by
    intro w
    have hsplit : y - (submatrixCols witnessDict Γ₁).toEuclideanLin w =
        (y - (submatrixCols witnessDict Γ₁).toEuclideanLin s₀) +
          (submatrixCols witnessDict Γ₁).toEuclideanLin (s₀ - w) := by
      rw [map_sub]; abel
    have hsq : ‖y - (submatrixCols witnessDict Γ₁).toEuclideanLin s₀‖ ^ 2 ≤
        ‖y - (submatrixCols witnessDict Γ₁).toEuclideanLin w‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, horth_s₀ w, mul_zero, add_zero]
      linarith [sq_nonneg ‖(submatrixCols witnessDict Γ₁).toEuclideanLin (s₀ - w)‖]
    nlinarith [norm_nonneg (y - (submatrixCols witnessDict Γ₁).toEuclideanLin s₀),
      norm_nonneg (y - (submatrixCols witnessDict Γ₁).toEuclideanLin w)]
  have hpinv : pinvLeastSquares witnessDict Γ₁ y = s₀ :=
    (pinvLeastSquares_unique_of_mulVec_injective hinj hls).symm
  dsimp only [r₁]
  rw [hpinv, hres_s₀]

private lemma witnessSignal_strongGreedyRatio_lt_one :
    strongGreedyRatio witnessDict (signalSupport witnessSignal) 2
      (witnessDict.toEuclideanLin witnessSignal) < 1 := by
  classical
  let y := witnessDict.toEuclideanLin witnessSignal
  let Λopt := signalSupport witnessSignal
  have hΛ_eq : Λopt = ({0, 1} : Finset (Fin 4)) := witnessSignal_support
  have hsq_le : ∀ j : Fin 4, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2 ≤ (32 / 25 : ℝ) ^ 2 := by
    intro j; rw [witnessSignal_y_inner j]; fin_cases j <;> norm_num
  have hsq_out : ∀ j ∉ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2 ≤ (168 / 625 : ℝ) ^ 2 := by
    intro j hj
    rw [hΛ_eq] at hj
    rw [witnessSignal_y_inner j]
    fin_cases j <;> simp at hj <;> norm_num
  have hblock_le_num : ∀ Ω : Finset (Fin 4), Ω.card = 2 → (Ω ∩ Λopt).card ≤ 1 →
      blockCorrNorm witnessDict Ω y ≤ Real.sqrt ((32 / 25 : ℝ) ^ 2 + 2 * (168 / 625 : ℝ) ^ 2) := by
    intro Ω hΩcard hΩinter
    rw [blockCorrNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hpart : ∑ j ∈ Ω, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2 =
        (∑ j ∈ Ω ∩ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2) +
          (∑ j ∈ Ω \ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2) := by
      have hsplit := Finset.sum_inter_add_sum_sdiff Ω Λopt
        (fun j ↦ ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2)
      exact hsplit.symm
    have h1 : ∑ j ∈ Ω ∩ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2 ≤ (32 / 25 : ℝ) ^ 2 := by
      calc
        ∑ j ∈ Ω ∩ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2
          ≤ ∑ _j ∈ Ω ∩ Λopt, (32 / 25 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hsq_le j
        _ = ((Ω ∩ Λopt).card : ℝ) * (32 / 25 : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (32 / 25 : ℝ) ^ 2 := by
            have hcast : ((Ω ∩ Λopt).card : ℝ) ≤ 1 := by exact_mod_cast hΩinter
            exact mul_le_mul_of_nonneg_right hcast (by norm_num)
        _ = (32 / 25 : ℝ) ^ 2 := one_mul _
    have h2 : ∑ j ∈ Ω \ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2 ≤
        2 * (168 / 625 : ℝ) ^ 2 := by
      have hcard_diff : (Ω \ Λopt).card ≤ 2 :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq hΩcard
      calc
        ∑ j ∈ Ω \ Λopt, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2
          ≤ ∑ _j ∈ Ω \ Λopt, (168 / 625 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ hsq_out j (Finset.mem_sdiff.mp hj).2
        _ = ((Ω \ Λopt).card : ℝ) * (168 / 625 : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (168 / 625 : ℝ) ^ 2 := by
            have hcast : ((Ω \ Λopt).card : ℝ) ≤ 2 := by exact_mod_cast hcard_diff
            exact mul_le_mul_of_nonneg_right hcast (by norm_num)
    linarith
  have hnum_le :
      greedyNumerator witnessDict Λopt 2 y ≤
        Real.sqrt ((32 / 25 : ℝ) ^ 2 + 2 * (168 / 625 : ℝ) ^ 2) := by
    rw [greedyNumerator_def]
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro v (rfl | ⟨Ω₁, Ω₂, h1, h2, hlt, rfl⟩)
    · exact Real.sqrt_nonneg _
    · have hcard2 : (Ω₂ ∩ Λopt).card ≤ 2 := by
        calc
          (Ω₂ ∩ Λopt).card ≤ Λopt.card := Finset.card_le_card Finset.inter_subset_right
          _ = 2 := by rw [hΛ_eq]; decide
      exact hblock_le_num Ω₁ h1 (by omega)
  have hden_ge : Real.sqrt (2 * (32 / 25 : ℝ) ^ 2) ≤ greedyDenominator witnessDict Λopt 2 y := by
    have hval : blockCorrNorm witnessDict ({0, 1} : Finset (Fin 4)) y =
        Real.sqrt (2 * (32 / 25 : ℝ) ^ 2) := by
      rw [blockCorrNorm_def]
      congr 1
      rw [Finset.sum_pair (by decide), witnessSignal_y_inner 0, witnessSignal_y_inner 1]
      norm_num
    rw [← hval, greedyDenominator_def]
    have hbdd : BddAbove (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin 4),
        Ω₁.card = 2 ∧ Ω₂.card = 2 ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
          v = blockCorrNorm witnessDict Ω₂ y}) := by
      refine ⟨∑ j : Fin 4, |⟪witnessDict.colEuclidean j, y⟫_ℝ|, ?_⟩
      rintro v (rfl | ⟨Ω₁, Ω₂, -, -, -, rfl⟩)
      · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      · have hsq : blockCorrNorm witnessDict Ω₂ y ^ 2 ≤
            (∑ j ∈ Ω₂, |⟪witnessDict.colEuclidean j, y⟫_ℝ|) ^ 2 := by
          rw [blockCorrNorm_sq]
          calc
            ∑ j ∈ Ω₂, ⟪witnessDict.colEuclidean j, y⟫_ℝ ^ 2
              = ∑ j ∈ Ω₂, |⟪witnessDict.colEuclidean j, y⟫_ℝ| ^ 2 :=
                Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
            _ ≤ (∑ j ∈ Ω₂, |⟪witnessDict.colEuclidean j, y⟫_ℝ|) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        have hle_sum : blockCorrNorm witnessDict Ω₂ y ≤
            ∑ j ∈ Ω₂, |⟪witnessDict.colEuclidean j, y⟫_ℝ| := by
          nlinarith [blockCorrNorm_nonneg witnessDict Ω₂ y,
            Finset.sum_nonneg fun j (_ : j ∈ Ω₂) ↦ abs_nonneg ⟪witnessDict.colEuclidean j, y⟫_ℝ]
        exact hle_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω₂)
          fun _ _ _ ↦ abs_nonneg _)
    refine le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨{0, 2}, {0, 1}, by decide, by decide, ?_, rfl⟩)
    rw [hΛ_eq]
    decide
  have hnum_lt_den :
      Real.sqrt ((32 / 25 : ℝ) ^ 2 + 2 * (168 / 625 : ℝ) ^ 2) <
        Real.sqrt (2 * (32 / 25 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_pos : 0 < greedyDenominator witnessDict Λopt 2 y :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hden_ge
  rw [strongGreedyRatio_def, div_lt_one hden_pos]
  exact lt_of_le_of_lt hnum_le (lt_of_lt_of_le hnum_lt_den hden_ge)

private lemma stepGreedyRatio_empty_eq_strongGreedyRatio {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyRatio Φ Λopt ∅ c r = strongGreedyRatio Φ Λopt c r := by
  rw [stepGreedyRatio_def, strongGreedyRatio_def]
  have huniv : Finset.univ \ (∅ : Finset (Fin d)) = Finset.univ := Finset.sdiff_empty
  have hsdiff : Λopt \ (∅ : Finset (Fin d)) = Λopt := Finset.sdiff_empty
  have hnum : stepGreedyNumerator Φ Λopt ∅ c r = greedyNumerator Φ Λopt c r := by
    rw [stepGreedyNumerator_def, greedyNumerator_def]
    simp only [huniv, hsdiff, Finset.subset_univ, true_and]
  have hden : stepGreedyDenominator Φ Λopt ∅ c r = greedyDenominator Φ Λopt c r := by
    rw [stepGreedyDenominator_def, greedyDenominator_def]
    simp only [huniv, hsdiff, Finset.subset_univ, true_and]
  rw [hnum, hden]

/-- Joint non-vacuity witness for strong exact recovery on a concrete non-orthogonal rational
unit-column dictionary $\Phi \in \mathbb{R}^{4 \times 4}$ with $0 < \mu = 7/25 < 1/3$ and an exact
$2$-sparse signal $\boldsymbol{x}$: all hypotheses of `bsr_strong_coherence_recovery_c_one`
($c = 1$), `bsr_strong_exact_recovery_of_dvd` ($c = 2$), and `bsr_strong_exact_recovery`
($c = 2$) hold simultaneously and recover $\boldsymbol{x}$ cleanly. -/
theorem nonvacuity_strong_recovery_witness :
    ∃ (Φ : Matrix (Fin 4) (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4))
      (Γ₁ Γ₂ : ℕ → Finset (Fin 4)),
      let y := Φ.toEuclideanLin x
      IsUnitColumnDictionary Φ ∧
      0 < Φ.mutualCoherence ∧
      (2 * (2 : ℝ) - 1) * Φ.mutualCoherence < 1 ∧
      IsExactSparse 2 x ∧
      (signalSupport x).card = 2 ∧
      (Γ₁ 0 = ∅ ∧
        (∀ t < 2,
          (y - (submatrixCols Φ (Γ₁ t)).toEuclideanLin (pinvLeastSquares Φ (Γ₁ t) y) = 0 ∧
            Γ₁ (t + 1) = Γ₁ t) ∨
          (∃ Ω ⊆ Finset.univ \ Γ₁ t, Ω.card = 1 ∧
            (∀ Ω' ⊆ Finset.univ \ Γ₁ t, Ω'.card = 1 →
              blockCorrNorm Φ Ω'
                (y - (submatrixCols Φ (Γ₁ t)).toEuclideanLin (pinvLeastSquares Φ (Γ₁ t) y)) ≤
              blockCorrNorm Φ Ω
                (y - (submatrixCols Φ (Γ₁ t)).toEuclideanLin (pinvLeastSquares Φ (Γ₁ t) y))) ∧
            Γ₁ (t + 1) = Γ₁ t ∪ Ω)) ∧
        y - (submatrixCols Φ (Γ₁ 2)).toEuclideanLin (pinvLeastSquares Φ (Γ₁ 2) y) = 0 ∧
        signalSupport x ⊆ Γ₁ 2 ∧
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₁ 2))
          (pinvLeastSquares Φ (Γ₁ 2) y) = x) ∧
      strongGreedyRatio Φ (signalSupport x) 2 y < 1 ∧
      stepGreedyRatio Φ (signalSupport x) ∅ 2 y < 1 ∧
      (Γ₂ 0 = ∅ ∧
        (∀ t < 2 ⌈/⌉ 2,
          (y - (submatrixCols Φ (Γ₂ t)).toEuclideanLin (pinvLeastSquares Φ (Γ₂ t) y) = 0 ∧
            Γ₂ (t + 1) = Γ₂ t) ∨
          ((Γ₂ t).card + 2 ≤ 4 ∧
            ∃ Ω ⊆ Finset.univ \ Γ₂ t, Ω.card = 2 ∧
              (∀ Ω' ⊆ Finset.univ \ Γ₂ t, Ω'.card = 2 →
                blockCorrNorm Φ Ω'
                  (y - (submatrixCols Φ (Γ₂ t)).toEuclideanLin
                    (pinvLeastSquares Φ (Γ₂ t) y)) ≤
                blockCorrNorm Φ Ω
                  (y - (submatrixCols Φ (Γ₂ t)).toEuclideanLin
                    (pinvLeastSquares Φ (Γ₂ t) y))) ∧
              Γ₂ (t + 1) = Γ₂ t ∪ Ω)) ∧
        y - (submatrixCols Φ (Γ₂ (2 ⌈/⌉ 2))).toEuclideanLin
          (pinvLeastSquares Φ (Γ₂ (2 ⌈/⌉ 2)) y) = 0 ∧
        Γ₂ (2 ⌈/⌉ 2) = signalSupport x ∧
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₂ (2 ⌈/⌉ 2)))
          (pinvLeastSquares Φ (Γ₂ (2 ⌈/⌉ 2)) y) = x) := by
  let Γ₁ : ℕ → Finset (Fin 4)
    | 0 => ∅
    | 1 => {0}
    | _ + 2 => {0, 1}
  let Γ₂ : ℕ → Finset (Fin 4)
    | 0 => ∅
    | _ + 1 => {0, 1}
  have hsupp_card : (signalSupport witnessSignal).card = 2 := by
    rw [witnessSignal_support]; decide
  have hexact : IsExactSparse 2 witnessSignal := by
    rw [isExactSparse_def, ← card_signalSupport_eq_l0Norm]
    exact hsupp_card
  have hmu_pos : 0 < witnessDict.mutualCoherence := by
    rw [witnessDict_mutualCoherence]; norm_num
  have hmu_lt : (2 * (2 : ℝ) - 1) * witnessDict.mutualCoherence < 1 := by
    rw [witnessDict_mutualCoherence]; norm_num
  have hstep₁ : ∀ t < 2,
      (witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₁ t)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₁ t) (witnessDict.toEuclideanLin witnessSignal)) = 0 ∧
        Γ₁ (t + 1) = Γ₁ t) ∨
      (∃ Ω ⊆ Finset.univ \ Γ₁ t, Ω.card = 1 ∧
        (∀ Ω' ⊆ Finset.univ \ Γ₁ t, Ω'.card = 1 →
          blockCorrNorm witnessDict Ω'
            (witnessDict.toEuclideanLin witnessSignal -
              (submatrixCols witnessDict (Γ₁ t)).toEuclideanLin
                (pinvLeastSquares witnessDict (Γ₁ t)
                  (witnessDict.toEuclideanLin witnessSignal))) ≤
          blockCorrNorm witnessDict Ω
            (witnessDict.toEuclideanLin witnessSignal -
              (submatrixCols witnessDict (Γ₁ t)).toEuclideanLin
                (pinvLeastSquares witnessDict (Γ₁ t)
                  (witnessDict.toEuclideanLin witnessSignal)))) ∧
        Γ₁ (t + 1) = Γ₁ t ∪ Ω) := by
    intro t ht
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · right
      refine ⟨{0}, by simp [Γ₁], Finset.card_singleton 0, fun Ω' _ hΩ' ↦ ?_, by simp [Γ₁]⟩
      obtain ⟨j', rfl⟩ := Finset.card_eq_one.mp hΩ'
      have hres0 :
          witnessDict.toEuclideanLin witnessSignal -
            (submatrixCols witnessDict (Γ₁ 0)).toEuclideanLin
              (pinvLeastSquares witnessDict (Γ₁ 0) (witnessDict.toEuclideanLin witnessSignal)) =
            witnessDict.toEuclideanLin witnessSignal := by
        have heq0 :
            (submatrixCols witnessDict (Γ₁ 0)).toEuclideanLin
              (pinvLeastSquares witnessDict (Γ₁ 0) (witnessDict.toEuclideanLin witnessSignal)) =
              0 := by
          ext p
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Γ₁]
        rw [heq0, sub_zero]
      rw [hres0, blockCorrNorm_singleton, blockCorrNorm_singleton, witnessSignal_y_inner j',
        witnessSignal_y_inner 0]
      fin_cases j' <;> norm_num
    · right
      refine ⟨{1}, by simp [Γ₁], Finset.card_singleton 1, fun Ω' hΩ'sub hΩ'card ↦ ?_,
        by simp [Γ₁]⟩
      obtain ⟨j', rfl⟩ := Finset.card_eq_one.mp hΩ'card
      have hj'_ne : j' ≠ 0 := by
        intro h0
        have hm := hΩ'sub (Finset.mem_singleton_self j')
        simp [Γ₁, h0] at hm
      have hr₁ :
          witnessDict.toEuclideanLin witnessSignal -
            (submatrixCols witnessDict (Γ₁ 1)).toEuclideanLin
              (pinvLeastSquares witnessDict (Γ₁ 1) (witnessDict.toEuclideanLin witnessSignal)) =
            WithLp.toLp 2 ![0, 24 / 25, 0, 0] :=
        witnessSignal_step1_residual
      rw [hr₁, blockCorrNorm_singleton, blockCorrNorm_singleton, PiLp.inner_apply,
        PiLp.inner_apply]
      fin_cases j'
      · exact absurd rfl hj'_ne
      · simp [witnessDict, Fin.sum_univ_four]
      · simp [witnessDict, Fin.sum_univ_four]; norm_num
      · simp [witnessDict, Fin.sum_univ_four]; norm_num
  have hrec₁ := bsr_strong_coherence_recovery_c_one witnessDict witnessDict_isUnit
    (by decide) (by decide) hmu_lt witnessSignal hexact.isSparse Γ₁ rfl hstep₁
  have hstrong_lt :
      strongGreedyRatio witnessDict (signalSupport witnessSignal) 2
        (witnessDict.toEuclideanLin witnessSignal) < 1 :=
    witnessSignal_strongGreedyRatio_lt_one
  have hstep_lt :
      stepGreedyRatio witnessDict (signalSupport witnessSignal) ∅ 2
        (witnessDict.toEuclideanLin witnessSignal) < 1 := by
    rw [stepGreedyRatio_empty_eq_strongGreedyRatio]
    exact hstrong_lt
  have hstep₂_dvd : ∀ t < 2 / 2,
      (witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ t) (witnessDict.toEuclideanLin witnessSignal)) = 0 ∧
        Γ₂ (t + 1) = Γ₂ t) ∨
      (∃ Ω ⊆ Finset.univ \ Γ₂ t, Ω.card = 2 ∧
        (∀ Ω' ⊆ Finset.univ \ Γ₂ t, Ω'.card = 2 →
          blockCorrNorm witnessDict Ω'
            (witnessDict.toEuclideanLin witnessSignal -
              (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
                (pinvLeastSquares witnessDict (Γ₂ t)
                  (witnessDict.toEuclideanLin witnessSignal))) ≤
          blockCorrNorm witnessDict Ω
            (witnessDict.toEuclideanLin witnessSignal -
              (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
                (pinvLeastSquares witnessDict (Γ₂ t)
                  (witnessDict.toEuclideanLin witnessSignal)))) ∧
        Γ₂ (t + 1) = Γ₂ t ∪ Ω) := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    right
    refine ⟨{0, 1}, by simp [Γ₂], by decide, fun Ω' _ hΩ'card ↦ ?_, by simp [Γ₂]⟩
    have hres0 :
        witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₂ 0)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ 0) (witnessDict.toEuclideanLin witnessSignal)) =
          witnessDict.toEuclideanLin witnessSignal := by
      have heq0 :
          (submatrixCols witnessDict (Γ₂ 0)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ 0) (witnessDict.toEuclideanLin witnessSignal)) =
            0 := by
        ext p
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Γ₂]
      rw [heq0, sub_zero]
    rw [hres0, blockCorrNorm_def, blockCorrNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hsq_le : ∀ j : Fin 4,
        ⟪witnessDict.colEuclidean j, witnessDict.toEuclideanLin witnessSignal⟫_ℝ ^ 2 ≤
          (32 / 25 : ℝ) ^ 2 := by
      intro j; rw [witnessSignal_y_inner j]; fin_cases j <;> norm_num
    calc
      ∑ j ∈ Ω', ⟪witnessDict.colEuclidean j, witnessDict.toEuclideanLin witnessSignal⟫_ℝ ^ 2
        ≤ ∑ _j ∈ Ω', (32 / 25 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hsq_le j
      _ = 2 * (32 / 25 : ℝ) ^ 2 := by rw [Finset.sum_const, hΩ'card, nsmul_eq_mul]; norm_num
      _ = ∑ j ∈ ({0, 1} : Finset (Fin 4)),
            ⟪witnessDict.colEuclidean j, witnessDict.toEuclideanLin witnessSignal⟫_ℝ ^ 2 := by
          rw [Finset.sum_pair (by decide), witnessSignal_y_inner 0, witnessSignal_y_inner 1]
          norm_num
  have hrec₂ := bsr_strong_exact_recovery_of_dvd witnessDict witnessSignal hexact (by decide)
    (by decide) Γ₂ rfl hstep₂_dvd fun t ht _ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0
      have hres0 :
          witnessDict.toEuclideanLin witnessSignal -
            (submatrixCols witnessDict (Γ₂ 0)).toEuclideanLin
              (pinvLeastSquares witnessDict (Γ₂ 0) (witnessDict.toEuclideanLin witnessSignal)) =
            witnessDict.toEuclideanLin witnessSignal := by
        have heq0 :
            (submatrixCols witnessDict (Γ₂ 0)).toEuclideanLin
              (pinvLeastSquares witnessDict (Γ₂ 0) (witnessDict.toEuclideanLin witnessSignal)) =
              0 := by
          ext p
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Γ₂]
        rw [heq0, sub_zero]
      rw [hres0]
      exact hstrong_lt
  have hinj_opt :
      Function.Injective (submatrixCols witnessDict (signalSupport witnessSignal)).mulVec := by
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence witnessDict_isUnit ?_
    have h1 := cumulativeCoherence_le_nat_mul_mutualCoherence witnessDict_isUnit
      ((signalSupport witnessSignal).card - 1)
    rw [hsupp_card] at h1 ⊢
    rw [witnessDict_mutualCoherence] at h1
    norm_num at h1 ⊢
    linarith
  obtain ⟨hres₂, hsupp_and_sig₂⟩ := hrec₂
  obtain ⟨hsupp₂, hsig₂⟩ := hsupp_and_sig₂ hinj_opt
  have hceil_eq : 2 / 2 = 2 ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
  have hstep₂_ceil : ∀ t < 2 ⌈/⌉ 2,
      (witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ t) (witnessDict.toEuclideanLin witnessSignal)) = 0 ∧
        Γ₂ (t + 1) = Γ₂ t) ∨
      ((Γ₂ t).card + 2 ≤ 4 ∧
        ∃ Ω ⊆ Finset.univ \ Γ₂ t, Ω.card = 2 ∧
          (∀ Ω' ⊆ Finset.univ \ Γ₂ t, Ω'.card = 2 →
            blockCorrNorm witnessDict Ω'
              (witnessDict.toEuclideanLin witnessSignal -
                (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
                  (pinvLeastSquares witnessDict (Γ₂ t)
                    (witnessDict.toEuclideanLin witnessSignal))) ≤
            blockCorrNorm witnessDict Ω
              (witnessDict.toEuclideanLin witnessSignal -
                (submatrixCols witnessDict (Γ₂ t)).toEuclideanLin
                  (pinvLeastSquares witnessDict (Γ₂ t)
                    (witnessDict.toEuclideanLin witnessSignal)))) ∧
          Γ₂ (t + 1) = Γ₂ t ∪ Ω) := by
    intro t ht
    have hlt : t < 2 / 2 := by rwa [hceil_eq]
    rcases hstep₂_dvd t hlt with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ⟨?_, h2⟩
      have ht0 : t = 0 := by omega
      subst ht0
      simp [Γ₂]
  have hcast₂ : ∀ m : ℕ, m = 2 ⌈/⌉ 2 →
      (witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₂ m)).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ m) (witnessDict.toEuclideanLin witnessSignal)) = 0 ∧
        Γ₂ m = signalSupport witnessSignal ∧
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₂ m))
          (pinvLeastSquares witnessDict (Γ₂ m) (witnessDict.toEuclideanLin witnessSignal)) =
          witnessSignal) →
      (witnessDict.toEuclideanLin witnessSignal -
          (submatrixCols witnessDict (Γ₂ (2 ⌈/⌉ 2))).toEuclideanLin
            (pinvLeastSquares witnessDict (Γ₂ (2 ⌈/⌉ 2))
              (witnessDict.toEuclideanLin witnessSignal)) = 0 ∧
        Γ₂ (2 ⌈/⌉ 2) = signalSupport witnessSignal ∧
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ
          (Function.Embedding.subtype (· ∈ Γ₂ (2 ⌈/⌉ 2)))
          (pinvLeastSquares witnessDict (Γ₂ (2 ⌈/⌉ 2))
            (witnessDict.toEuclideanLin witnessSignal)) = witnessSignal) := by
    rintro m rfl h
    exact h
  obtain ⟨hres₂', hsupp₂', hsig₂'⟩ := hcast₂ (2 / 2) hceil_eq ⟨hres₂, hsupp₂, hsig₂⟩
  exact ⟨witnessDict, witnessSignal, Γ₁, Γ₂, witnessDict_isUnit, hmu_pos, hmu_lt, hexact,
    hsupp_card, ⟨rfl, hstep₁, hrec₁.1, hrec₁.2.1, hrec₁.2.2.1⟩, hstrong_lt, hstep_lt,
    ⟨rfl, hstep₂_ceil, hres₂', hsupp₂', hsig₂'⟩⟩

end Papers.arxiv_2404_00146
