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

public import Papers.arxiv_2404_00146.Defs
public import Papers.arxiv_2404_00146.WeakRecovery

/-!
# Counterexamples for Strong Coherence, Remainder-Step Ratio, and Subblock Neumann Bounds

This module formalizes three concrete rational unit-column dictionary counterexamples under
standard Lean axioms clarifying the scope of intermediate and strong recovery statements in
Yu–He–Cheng (`arXiv:2404.00146v1`):

1. **Block coherence counterexample (`c = 2`, `lm-strong-mu` and `eq:thm-strong-mu`)**:
   On an explicit rational unit-column dictionary $\Phi \in \mathbb{R}^{4 \times 4}$ with
   $\mu = 7 / 25$, $(2k - 1)\mu = 21 / 25 < 1$, and $\mu_1(1) + \mu_1(2) = 14 / 25 < 1$, the
   exact $2$-sparse signal $\boldsymbol{x} = (10, 1, 0, 0)$ yields
   $\rho_2(\boldsymbol{y}) = \rho_2^{\mathrm{step}}(\boldsymbol{y}, \emptyset) = 1$ (violating
   $< 1$), with unique maximizing $2$-block $\{0, 2\}$ instead of $\{0, 1\}$, leaving nonzero
   residual and failing $\lceil 2 / 2 \rceil = 1$-step exact recovery. On the $3$-column
   sub-dictionary $\Phi_3 \in \mathbb{R}^{4 \times 3}$ omitting the orthogonal fourth column,
   both $\rho_2(\boldsymbol{y}_3) > 1$ and $\rho_2^{\mathrm{step}}(\boldsymbol{y}_3, \emptyset) > 1$
   hold strictly while 1-step recovery likewise fails.
2. **Remainder-step counterexample (`c ∤ k`, `k = 3`, `c = 2`, `thm:strong`)**:
   On an explicit non-orthogonal rational unit-column dictionary
   $\Phi \in \mathbb{R}^{5 \times 5}$ with $\mu = 11 / 61$ and $(2k - 1)\mu = 55 / 61 < 1$ and
   exact $3$-sparse signal $\boldsymbol{x} = (4, 3, 1, 0, 0)$, BSR uniquely selects
   $\Gamma_1 = \{0, 1\}$ at step $1$ and $\{2, 3\}$ at step $2$, recovering $\boldsymbol{x}$ in
   $\lceil 3 / 2 \rceil = 2$ steps with $\rho_2^{\mathrm{step}} < 1$ at both active steps,
   whereas on the active step-$2$ residual $\boldsymbol{r}_1 \ne 0$ the unrestricted ratio
   satisfies $\rho_2(\boldsymbol{r}_1) = 1$ (with positive denominator), failing
   $\rho_2(\boldsymbol{r}_1) < 1$.
3. **Neumann subblock norm counterexample (`appendix.tex`, Lemma `eq:lm-mu` proof)**:
   On an explicit rational unit-column dictionary $\Phi \in \mathbb{R}^{5 \times 4}$ with
   $k = 2$, $X_{\mathrm{set}} = \{0, 1, 2\}$ ($n = 3$), and $P = \{0, 1\}$ ($l = \min(2, 1) = 1$),
   we have $\mu_1(1) + \mu_1(3) = 57 / 81 < 1$ and $X^\top X$ invertible, yet
   $\|((X^\top X)^{-1})_{P,:}\|_1 = 6561 / 4300 > 81 / 62 = (1 - \mu_1(1))^{-1}$.

## Main declarations

- `Papers.arxiv_2404_00146.strongCoherenceCeDict`,
  `Papers.arxiv_2404_00146.strongCoherenceCe_greedyRatios_eq_one`,
  `Papers.arxiv_2404_00146.strongCoherenceCe_unique_max_block`,
  `Papers.arxiv_2404_00146.strongCoherenceCe_oneStep_failure`.
- `Papers.arxiv_2404_00146.strongCoherenceCeSubDict`,
  `Papers.arxiv_2404_00146.strongCoherenceCeSub_greedyRatios_gt_one`.
- `Papers.arxiv_2404_00146.remainderStepCeDict`,
  `Papers.arxiv_2404_00146.remainderStepCe_stepOne`,
  `Papers.arxiv_2404_00146.remainderStepCe_stepTwo_recovery`,
  `Papers.arxiv_2404_00146.remainderStepCe_strongGreedyRatio_fails`.
- `Papers.arxiv_2404_00146.neumannSubblockCeDict`,
  `Papers.arxiv_2404_00146.neumannSubblockCe_gram_inv`,
  `Papers.arxiv_2404_00146.neumannSubblockCe_subblock_norm_gt`.

## Source correspondence

- Section 3.2 (`shorttheory.tex:34-48, 135-142`) and Appendices D–E (`appendix.tex:114, 147-160`).

## Formalization Notes

All three counterexamples in this module correspond to genuine mathematical discrepancies in
`arXiv:2404.00146v1` under the paper's standing assumptions.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 0: Shared Coherence, Greedy-Ratio, and Least-Squares Helpers -/

private lemma blockCorrNorm_le_sum_abs {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (B : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    blockCorrNorm Φ B r ≤ ∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ| := by
  have h1 : blockCorrNorm Φ B r ≤ ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| := by
    have hsq : blockCorrNorm Φ B r ^ 2 ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 := by
      rw [blockCorrNorm_sq]
      calc
        ∑ j ∈ B, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2
          = ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
        _ ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [blockCorrNorm_nonneg Φ B r,
      Finset.sum_nonneg fun j (_ : j ∈ B) ↦ abs_nonneg ⟪Φ.colEuclidean j, r⟫_ℝ]
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    fun _ _ _ ↦ abs_nonneg _)

private lemma blockCorrNorm_le_greedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Ω₁ : Finset (Fin d)) {Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c)
    (hlt : (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card) :
    blockCorrNorm Φ Ω₂ r ≤ greedyDenominator Φ Λopt c r := by
  refine le_csSup ⟨∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ|, ?_⟩
    (Set.mem_insert_of_mem 0 ⟨Ω₁, Ω₂, h₁, h₂, hlt, rfl⟩)
  rintro v (rfl | ⟨_, B, -, -, -, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact blockCorrNorm_le_sum_abs Φ B r

private lemma blockCorrNorm_le_stepGreedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ Ω₁ : Finset (Fin d)) {Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (hsub₁ : Ω₁ ⊆ Finset.univ \ Γ) (hsub₂ : Ω₂ ⊆ Finset.univ \ Γ)
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c)
    (hlt : (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card) :
    blockCorrNorm Φ Ω₂ r ≤ stepGreedyDenominator Φ Λopt Γ c r := by
  refine le_csSup ⟨∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ|, ?_⟩
    (Set.mem_insert_of_mem 0 ⟨Ω₁, Ω₂, hsub₁, hsub₂, h₁, h₂, hlt, rfl⟩)
  rintro v (rfl | ⟨_, B, -, -, -, -, -, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact blockCorrNorm_le_sum_abs Φ B r

private lemma greedyNumerator_le_of_forall {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ Ω₁ Ω₂ : Finset (Fin d), Ω₁.card = c → Ω₂.card = c →
      (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card → blockCorrNorm Φ Ω₁ r ≤ U) :
    greedyNumerator Φ Λopt c r ≤ U := by
  rw [greedyNumerator_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro v (rfl | ⟨Ω₁, Ω₂, h₁, h₂, hlt, rfl⟩) <;> [exact hU; exact h Ω₁ Ω₂ h₁ h₂ hlt]

private lemma greedyDenominator_le_of_forall {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ Ω₁ Ω₂ : Finset (Fin d), Ω₁.card = c → Ω₂.card = c →
      (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card → blockCorrNorm Φ Ω₂ r ≤ U) :
    greedyDenominator Φ Λopt c r ≤ U := by
  rw [greedyDenominator_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro v (rfl | ⟨Ω₁, Ω₂, h₁, h₂, hlt, rfl⟩) <;> [exact hU; exact h Ω₁ Ω₂ h₁ h₂ hlt]

private lemma stepGreedyNumerator_le_of_forall {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt Γ : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ Ω₁ Ω₂ : Finset (Fin d), Ω₁ ⊆ Finset.univ \ Γ → Ω₂ ⊆ Finset.univ \ Γ →
      Ω₁.card = c → Ω₂.card = c → (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card →
      blockCorrNorm Φ Ω₁ r ≤ U) :
    stepGreedyNumerator Φ Λopt Γ c r ≤ U := by
  rw [stepGreedyNumerator_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro v (rfl | ⟨Ω₁, Ω₂, hs₁, hs₂, h₁, h₂, hlt, rfl⟩)
  · exact hU
  · exact h Ω₁ Ω₂ hs₁ hs₂ h₁ h₂ hlt

private lemma stepGreedyDenominator_le_of_forall {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt Γ : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ Ω₁ Ω₂ : Finset (Fin d), Ω₁ ⊆ Finset.univ \ Γ → Ω₂ ⊆ Finset.univ \ Γ →
      Ω₁.card = c → Ω₂.card = c → (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card →
      blockCorrNorm Φ Ω₂ r ≤ U) :
    stepGreedyDenominator Φ Λopt Γ c r ≤ U := by
  rw [stepGreedyDenominator_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro v (rfl | ⟨Ω₁, Ω₂, hs₁, hs₂, h₁, h₂, hlt, rfl⟩)
  · exact hU
  · exact h Ω₁ Ω₂ hs₁ hs₂ h₁ h₂ hlt

private lemma strongGreedyRatio_eq_one_of_attained {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (Λopt : Finset (Fin d)) (c : ℕ) {r : EuclideanSpace ℝ (Fin N)} {U : ℝ} (hU : 0 < U)
    (hle : ∀ Ω : Finset (Fin d), Ω.card = c → blockCorrNorm Φ Ω r ≤ U)
    (Ωlow Ωmid Ωhigh : Finset (Fin d)) (hlow : Ωlow.card = c) (hmid : Ωmid.card = c)
    (hhigh : Ωhigh.card = c) (hval : blockCorrNorm Φ Ωmid r = U)
    (hlt₁ : (Ωlow ∩ Λopt).card < (Ωmid ∩ Λopt).card)
    (hlt₂ : (Ωmid ∩ Λopt).card < (Ωhigh ∩ Λopt).card) :
    0 < greedyDenominator Φ Λopt c r ∧ greedyNumerator Φ Λopt c r = U ∧
      greedyDenominator Φ Λopt c r = U ∧ strongGreedyRatio Φ Λopt c r = 1 := by
  have hng : U ≤ greedyNumerator Φ Λopt c r :=
    hval ▸ blockCorrNorm_le_greedyNumerator Φ (Ω₂ := Ωhigh) r hmid hhigh hlt₂
  have hnl : greedyNumerator Φ Λopt c r ≤ U :=
    greedyNumerator_le_of_forall hU.le fun Ω₁ _ h₁ _ _ ↦ hle Ω₁ h₁
  have hdg : U ≤ greedyDenominator Φ Λopt c r :=
    hval ▸ blockCorrNorm_le_greedyDenominator Φ Λopt Ωlow r hlow hmid hlt₁
  have hdl : greedyDenominator Φ Λopt c r ≤ U :=
    greedyDenominator_le_of_forall hU.le fun _ Ω₂ _ h₂ _ ↦ hle Ω₂ h₂
  have hne : greedyNumerator Φ Λopt c r = U := le_antisymm hnl hng
  have hde : greedyDenominator Φ Λopt c r = U := le_antisymm hdl hdg
  exact ⟨hde ▸ hU, hne, hde, by rw [strongGreedyRatio_def, hne, hde, div_self hU.ne']⟩

private lemma toEuclideanLin_submatrixCols_pair {N d : ℕ}
    (Φ : Matrix (Fin N) (Fin d) ℝ) {a b : Fin d} (hab : a ≠ b)
    (s : EuclideanSpace ℝ ({a, b} : Finset (Fin d))) :
    (submatrixCols Φ {a, b}).toEuclideanLin s =
      s ⟨a, Finset.mem_insert_self a {b}⟩ • Φ.colEuclidean a +
        s ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ • Φ.colEuclidean b := by
  rw [toEuclideanLin_submatrixCols_eq_sum]
  let f : Fin d → EuclideanSpace ℝ (Fin N) := fun j ↦
    if hj : j ∈ ({a, b} : Finset (Fin d)) then s ⟨j, hj⟩ • Φ.colEuclidean j else 0
  have hsum : (∑ j : ({a, b} : Finset (Fin d)), s j • Φ.colEuclidean j.1) =
      ∑ j : ({a, b} : Finset (Fin d)), f j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; rw [dite_eq_left j.2]
  rw [hsum, Finset.sum_coe_sort ({a, b} : Finset (Fin d)) f, Finset.sum_pair hab]
  dsimp only [f]
  rw [dite_eq_left (Finset.mem_insert_self a {b}),
    dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))]

private lemma pinvLeastSquares_eq_of_ortho_residual {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ : Finset (Fin d)} {y : EuclideanSpace ℝ (Fin N)} {s : EuclideanSpace ℝ Γ}
    (hinj : Function.Injective (submatrixCols Φ Γ).mulVec)
    (horth : ∀ w : EuclideanSpace ℝ Γ,
      ⟪(submatrixCols Φ Γ).toEuclideanLin w,
        y - (submatrixCols Φ Γ).toEuclideanLin s⟫_ℝ = 0) :
    pinvLeastSquares Φ Γ y = s := by
  symm
  refine pinvLeastSquares_unique_of_mulVec_injective hinj fun w ↦ ?_
  let A := (submatrixCols Φ Γ).toEuclideanLin
  have hsplit : y - A w = (y - A s) + A (s - w) := by rw [map_sub]; abel
  have horth_sw : ⟪y - A s, A (s - w)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth (s - w)
  have hsq : ‖y - A s‖ ^ 2 ≤ ‖y - A w‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth_sw, mul_zero, add_zero]
    linarith [sq_nonneg ‖A (s - w)‖]
  nlinarith [norm_nonneg (y - A s), norm_nonneg (y - A w)]

private lemma isUnitColumnDictionary_of_inner_self {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (h : ∀ j : Fin d, ⟪Φ.colEuclidean j, Φ.colEuclidean j⟫_ℝ = 1) :
    IsUnitColumnDictionary Φ := by
  intro j
  have hsq : ‖Φ.colEuclidean j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h j]
  nlinarith [norm_nonneg (Φ.colEuclidean j)]

private lemma mutualCoherence_eq_of_unit {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hunit : IsUnitColumnDictionary Φ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hle : ∀ i j : Fin d, i ≠ j → |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ μ)
    {a b : Fin d} (hab : a ≠ b) (heq : |⟪Φ.colEuclidean a, Φ.colEuclidean b⟫_ℝ| = μ) :
    Φ.mutualCoherence = μ := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.mutualCoherence_le_iff _ hμ).mpr fun i j hij ↦ ?_
    rw [hunit i, hunit j, mul_one, div_one]
    exact hle i j hij
  · have h := Matrix.abs_inner_colEuclidean_le_mutualCoherence Φ hab
    rw [hunit a, hunit b, mul_one, mul_one, heq] at h
    exact h

private lemma cumulativeCoherence_eq_of_bounds {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ j : Fin d,
      ∑ i ∈ Finset.univ.erase j, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ C)
    {Λ : Finset (Fin d)} {j : Fin d} (hj : j ∉ Λ) (hcard : Λ.card = m)
    (heq : ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| = C) :
    cumulativeCoherence Φ m = C := by
  refine le_antisymm ?_ ?_
  · refine (cumulativeCoherence_le_iff _ m hC).mpr fun Λ' j' _ hj' ↦ ?_
    have hsub := Finset.subset_erase.mpr ⟨Finset.subset_univ Λ', hj'⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans (hle j')
  · have hsum := sum_abs_inner_le_cumulativeCoherence Φ hj
    rw [hcard, heq] at hsum
    exact hsum

private lemma sqrt_div_sq {a b : ℕ} (hb : b ≠ 0) :
    Real.sqrt ((a : ℝ) ^ 2 / (b : ℝ) ^ 2) = (a : ℝ) / (b : ℝ) := by
  rw [← div_pow, Real.sqrt_sq (by positivity)]

/-! ### Section 1: Counterexample to `lm-strong-mu` and `eq:thm-strong-mu` (`c = 2`) -/

/-- Concrete rational $4 \times 4$ unit-column dictionary with $\mu = 7 / 25$ disproving Lemma
`lm-strong-mu` (`appendix.tex:158-160`) and Theorem `eq:thm-strong-mu`
(`shorttheory.tex:135-142`, `appendix.tex:147-152`) for block size $c = 2$. -/
noncomputable def strongCoherenceCeDict : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 7 / 25, 0;
     0, 1, 0, 0;
     0, 0, 24 / 25, 0;
     0, 0, 0, 1]

/-- Definitional formula for `strongCoherenceCeDict`. -/
theorem strongCoherenceCeDict_def :
    strongCoherenceCeDict =
      !![(1 : ℝ), 0, 7 / 25, 0;
         0, 1, 0, 0;
         0, 0, 24 / 25, 0;
         0, 0, 0, 1] := by
  rfl

/-- Concrete exact $2$-sparse signal $\boldsymbol{x} = (10, 1, 0, 0)$ for the `c = 2`
strong-coherence counterexample. -/
def strongCoherenceCeSignal : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![10, 1, 0, 0]

/-- Definitional formula for `strongCoherenceCeSignal`. -/
theorem strongCoherenceCeSignal_def :
    strongCoherenceCeSignal = WithLp.toLp 2 ![10, 1, 0, 0] := by
  rfl

/-- Coordinate evaluation for `strongCoherenceCeSignal`. -/
@[simp]
theorem strongCoherenceCeSignal_apply (j : Fin 4) :
    strongCoherenceCeSignal j = (![10, 1, 0, 0] : Fin 4 → ℝ) j := by
  rfl

/-- Observation $\boldsymbol{y} = \Phi \boldsymbol{x}$ for the `c = 2` strong-coherence
counterexample. -/
noncomputable def strongCoherenceCeObs : EuclideanSpace ℝ (Fin 4) :=
  strongCoherenceCeDict.toEuclideanLin strongCoherenceCeSignal

/-- Definitional formula for `strongCoherenceCeObs`. -/
theorem strongCoherenceCeObs_def :
    strongCoherenceCeObs = strongCoherenceCeDict.toEuclideanLin strongCoherenceCeSignal := by
  rfl

/-- Coordinate evaluation for `strongCoherenceCeObs`. -/
@[simp]
theorem strongCoherenceCeObs_apply (i : Fin 4) :
    strongCoherenceCeObs i = (![10, 1, 0, 0] : Fin 4 → ℝ) i := by
  rw [strongCoherenceCeObs_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, strongCoherenceCeSignal_apply]
  fin_cases i <;> norm_num [strongCoherenceCeDict]

private lemma strongCoherenceCe_inner_cols (i j : Fin 4) :
    ⟪strongCoherenceCeDict.colEuclidean i, strongCoherenceCeDict.colEuclidean j⟫_ℝ =
      if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 7 / 25 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  fin_cases i <;> fin_cases j <;> norm_num [strongCoherenceCeDict]

/-- `strongCoherenceCeDict` has unit-norm columns. -/
theorem strongCoherenceCe_isUnitColumnDictionary :
    IsUnitColumnDictionary strongCoherenceCeDict :=
  isUnitColumnDictionary_of_inner_self fun j ↦ by rw [strongCoherenceCe_inner_cols]; simp

/-- `strongCoherenceCeDict` has mutual coherence $\mu = 7 / 25$. -/
theorem strongCoherenceCe_mutualCoherence :
    strongCoherenceCeDict.mutualCoherence = 7 / 25 := by
  refine mutualCoherence_eq_of_unit strongCoherenceCe_isUnitColumnDictionary (by norm_num)
    (fun i j hij ↦ ?_) (by decide : (0 : Fin 4) ≠ 2) ?_
  · rw [strongCoherenceCe_inner_cols, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs <;> norm_num
  · rw [strongCoherenceCe_inner_cols]; norm_num

/-- `strongCoherenceCeDict` satisfies $(2k - 1)\mu = 21 / 25 < 1$ for $k = 2$. -/
theorem strongCoherenceCe_strongMutualBound_lt_one :
    (2 * (2 : ℝ) - 1) * strongCoherenceCeDict.mutualCoherence = 21 / 25 ∧
      (2 * (2 : ℝ) - 1) * strongCoherenceCeDict.mutualCoherence < 1 := by
  rw [strongCoherenceCe_mutualCoherence]; norm_num

/-- `strongCoherenceCeDict` satisfies $\mu_1(1) = \mu_1(2) = 7 / 25$ and
$\mu_1(1) + \mu_1(2) = 14 / 25 < 1$. -/
theorem strongCoherenceCe_cumulativeCoherence :
    cumulativeCoherence strongCoherenceCeDict 1 = 7 / 25 ∧
      cumulativeCoherence strongCoherenceCeDict 2 = 7 / 25 ∧
      cumulativeCoherence strongCoherenceCeDict 1 +
        cumulativeCoherence strongCoherenceCeDict 2 = 14 / 25 ∧
      cumulativeCoherence strongCoherenceCeDict 1 +
        cumulativeCoherence strongCoherenceCeDict 2 < 1 := by
  have h1 : cumulativeCoherence strongCoherenceCeDict 1 = 7 / 25 := by
    rw [cumulativeCoherence_one strongCoherenceCe_isUnitColumnDictionary,
      strongCoherenceCe_mutualCoherence]
  have h2 : cumulativeCoherence strongCoherenceCeDict 2 = 7 / 25 := by
    refine cumulativeCoherence_eq_of_bounds (by norm_num) (fun j ↦ ?_)
      (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) (by decide) ?_
    · fin_cases j <;> simp [Fin.sum_univ_four, strongCoherenceCe_inner_cols] <;> norm_num
    · simp [strongCoherenceCe_inner_cols]; norm_num
  refine ⟨h1, h2, by linarith, by linarith⟩

/-- Support and exact $2$-sparsity of `strongCoherenceCeSignal`. -/
theorem strongCoherenceCe_signal_props :
    signalSupport strongCoherenceCeSignal = ({0, 1} : Finset (Fin 4)) ∧
      EuclideanSpace.l0Norm strongCoherenceCeSignal = 2 ∧
      IsExactSparse 2 strongCoherenceCeSignal := by
  have hsupp : signalSupport strongCoherenceCeSignal = ({0, 1} : Finset (Fin 4)) := by
    ext j; fin_cases j <;> simp [mem_signalSupport_iff]
  have hl0 : EuclideanSpace.l0Norm strongCoherenceCeSignal = 2 := by
    rw [← card_signalSupport_eq_l0Norm, hsupp]; decide
  exact ⟨hsupp, hl0, hl0⟩

private lemma strongCoherenceCe_inner_y (j : Fin 4) :
    ⟪strongCoherenceCeDict.colEuclidean j, strongCoherenceCeObs⟫_ℝ =
      (![10, 1, 14 / 5, 0] : Fin 4 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply,
    strongCoherenceCeObs_apply]
  fin_cases j <;> norm_num [strongCoherenceCeDict]

private lemma strongCoherenceCe_corr_01 :
    blockCorrNorm strongCoherenceCeDict {0, 1} strongCoherenceCeObs = Real.sqrt 101 := by
  rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  simp only [strongCoherenceCe_inner_y]; norm_num

private lemma strongCoherenceCe_corr_02 :
    blockCorrNorm strongCoherenceCeDict {0, 2} strongCoherenceCeObs = Real.sqrt (2696 / 25) := by
  rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
  simp only [strongCoherenceCe_inner_y]; norm_num

/-- At step $t = 0$, $\{0, 2\}$ is the unique $2$-block maximizing `blockCorrNorm` on
`strongCoherenceCeDict` for $\boldsymbol{y} = \Phi \boldsymbol{x}$. -/
theorem strongCoherenceCe_unique_max_block (Ω : Finset (Fin 4)) (hΩ : Ω.card = 2)
    (hne : Ω ≠ ({0, 2} : Finset (Fin 4))) :
    blockCorrNorm strongCoherenceCeDict Ω strongCoherenceCeObs <
      blockCorrNorm strongCoherenceCeDict {0, 2} strongCoherenceCeObs := by
  rw [strongCoherenceCe_corr_02, blockCorrNorm_def]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hΩ
  rw [Finset.sum_pair hab]
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact absurd rfl hab
    | exact absurd rfl hne
    | exact absurd (Finset.pair_comm 2 0) hne
    | (simp only [strongCoherenceCe_inner_y]; norm_num)

private lemma strongCoherenceCe_blockCorrNorm_le {Ω : Finset (Fin 4)} (hΩ : Ω.card = 2) :
    blockCorrNorm strongCoherenceCeDict Ω strongCoherenceCeObs ≤ Real.sqrt (2696 / 25) := by
  by_cases h : Ω = ({0, 2} : Finset (Fin 4))
  · rw [h, strongCoherenceCe_corr_02]
  · exact (strongCoherenceCe_unique_max_block Ω hΩ h).le.trans_eq strongCoherenceCe_corr_02

/-- On the $4 \times 4$ dictionary `strongCoherenceCeDict`, both `strongGreedyRatio` and
`stepGreedyRatio` at $t = 0$ equal $1$ (with strictly positive denominators), refuting `< 1` in
Lemma `lm-strong-mu` (`appendix.tex:158-160`), while the pairwise ratio comparing `{0, 2}` to
`{0, 1}` exceeds $1$. -/
theorem strongCoherenceCe_greedyRatios_eq_one :
    let Λopt := signalSupport strongCoherenceCeSignal
    0 < greedyDenominator strongCoherenceCeDict Λopt 2 strongCoherenceCeObs ∧
      strongGreedyRatio strongCoherenceCeDict Λopt 2 strongCoherenceCeObs = 1 ∧
      ¬ strongGreedyRatio strongCoherenceCeDict Λopt 2 strongCoherenceCeObs < 1 ∧
      0 < stepGreedyDenominator strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs ∧
      stepGreedyRatio strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs = 1 ∧
      ¬ stepGreedyRatio strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs < 1 ∧
      1 < blockCorrNorm strongCoherenceCeDict {0, 2} strongCoherenceCeObs /
        blockCorrNorm strongCoherenceCeDict {0, 1} strongCoherenceCeObs := by
  intro Λopt
  have hΛ : Λopt = {0, 1} := strongCoherenceCe_signal_props.1
  have hsqrt_pos : 0 < Real.sqrt (2696 / 25) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hden_pos, _, _, hratio_eq⟩ := strongGreedyRatio_eq_one_of_attained Λopt 2 hsqrt_pos
    (fun _ hΩ ↦ strongCoherenceCe_blockCorrNorm_le hΩ) {2, 3} {0, 2} {0, 1}
    (by decide) (by decide) (by decide) strongCoherenceCe_corr_02
    (by rw [hΛ]; decide) (by rw [hΛ]; decide)
  have hsnum_ge : Real.sqrt (2696 / 25) ≤
      stepGreedyNumerator strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs := by
    rw [← strongCoherenceCe_corr_02]
    exact blockCorrNorm_le_stepGreedyNumerator _ (Ω₂ := {0, 1}) _
      (Finset.subset_univ _) (Finset.subset_univ _) (by decide) (by decide)
      (by rw [hΛ]; simp only [Finset.sdiff_empty]; decide)
  have hsnum_le : stepGreedyNumerator strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs ≤
      Real.sqrt (2696 / 25) :=
    stepGreedyNumerator_le_of_forall (Real.sqrt_nonneg _) fun _ _ _ _ h₁ _ _ ↦
      strongCoherenceCe_blockCorrNorm_le h₁
  have hsden_ge : Real.sqrt (2696 / 25) ≤
      stepGreedyDenominator strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs := by
    rw [← strongCoherenceCe_corr_02]
    exact blockCorrNorm_le_stepGreedyDenominator _ Λopt ∅ {2, 3} _
      (Finset.subset_univ _) (Finset.subset_univ _) (by decide) (by decide)
      (by rw [hΛ]; simp only [Finset.sdiff_empty]; decide)
  have hsden_le : stepGreedyDenominator strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs ≤
      Real.sqrt (2696 / 25) :=
    stepGreedyDenominator_le_of_forall (Real.sqrt_nonneg _) fun _ _ _ _ _ h₂ _ ↦
      strongCoherenceCe_blockCorrNorm_le h₂
  have hsnum_eq := le_antisymm hsnum_le hsnum_ge
  have hsden_eq := le_antisymm hsden_le hsden_ge
  have hsratio_eq :
      stepGreedyRatio strongCoherenceCeDict Λopt ∅ 2 strongCoherenceCeObs = 1 := by
    rw [stepGreedyRatio_def, hsnum_eq, hsden_eq, div_self hsqrt_pos.ne']
  have hpair_gt : 1 < blockCorrNorm strongCoherenceCeDict {0, 2} strongCoherenceCeObs /
      blockCorrNorm strongCoherenceCeDict {0, 1} strongCoherenceCeObs := by
    rw [strongCoherenceCe_corr_02, strongCoherenceCe_corr_01,
      one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hden_pos, hratio_eq, by rw [hratio_eq]; exact lt_irrefl 1,
    hsden_eq ▸ hsqrt_pos, hsratio_eq, by rw [hsratio_eq]; exact lt_irrefl 1, hpair_gt⟩

/-- Any $2$-block greedy step at $t = 0$ on `strongCoherenceCeDict` selects $\Gamma_1 = \{0, 2\}$,
leaving nonzero residual $(0, 1, 0, 0)$ and failing exact recovery in $\lceil 2 / 2 \rceil = 1$
iteration. -/
theorem strongCoherenceCe_oneStep_failure :
    strongCoherenceCeObs -
        (submatrixCols strongCoherenceCeDict {0, 2}).toEuclideanLin
          (pinvLeastSquares strongCoherenceCeDict {0, 2} strongCoherenceCeObs) ≠ 0 ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ
          (Function.Embedding.subtype (· ∈ ({0, 2} : Finset (Fin 4))))
          (pinvLeastSquares strongCoherenceCeDict {0, 2} strongCoherenceCeObs) ≠
        strongCoherenceCeSignal ∧
      ∀ Γ : Finset (Fin 4), Γ.card = 2 →
        (∀ Ω : Finset (Fin 4), Ω.card = 2 →
          blockCorrNorm strongCoherenceCeDict Ω strongCoherenceCeObs ≤
            blockCorrNorm strongCoherenceCeDict Γ strongCoherenceCeObs) →
        Γ = {0, 2} ∧
          strongCoherenceCeObs -
            (submatrixCols strongCoherenceCeDict Γ).toEuclideanLin
              (pinvLeastSquares strongCoherenceCeDict Γ strongCoherenceCeObs) ≠ 0 ∧
          LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ))
              (pinvLeastSquares strongCoherenceCeDict Γ strongCoherenceCeObs) ≠
            strongCoherenceCeSignal := by
  let Γ₁ : Finset (Fin 4) := {0, 2}
  have hinj : Function.Injective (submatrixCols strongCoherenceCeDict Γ₁).mulVec := by
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence
      strongCoherenceCe_isUnitColumnDictionary ?_
    have hcard : Γ₁.card - 1 = 1 := by decide
    rw [hcard, strongCoherenceCe_cumulativeCoherence.1]; norm_num
  let s₀ : EuclideanSpace ℝ Γ₁ := WithLp.toLp 2 fun j ↦ if j.1 = 0 then 10 else 0
  have hs₀_lin : (submatrixCols strongCoherenceCeDict Γ₁).toEuclideanLin s₀ =
      WithLp.toLp 2 ![10, 0, 0, 0] := by
    change (submatrixCols strongCoherenceCeDict {0, 2}).toEuclideanLin s₀ = _
    rw [toEuclideanLin_submatrixCols_pair strongCoherenceCeDict (by decide)]
    have hs0 : s₀ ⟨0, by decide⟩ = 10 := by simp [s₀]
    have hs2 : s₀ ⟨2, by decide⟩ = 0 := by simp [s₀]
    rw [hs0, hs2]
    ext i; fin_cases i <;> simp [Matrix.colEuclidean_apply, strongCoherenceCeDict]
  have hres_s₀ : strongCoherenceCeObs -
      (submatrixCols strongCoherenceCeDict Γ₁).toEuclideanLin s₀ =
        WithLp.toLp 2 ![0, 1, 0, 0] := by
    rw [hs₀_lin]; ext i; fin_cases i <;> simp [strongCoherenceCeObs_apply]
  have horth : ∀ w : EuclideanSpace ℝ Γ₁,
      ⟪(submatrixCols strongCoherenceCeDict Γ₁).toEuclideanLin w,
        strongCoherenceCeObs -
          (submatrixCols strongCoherenceCeDict Γ₁).toEuclideanLin s₀⟫_ℝ = 0 := by
    intro w
    change ⟪(submatrixCols strongCoherenceCeDict {0, 2}).toEuclideanLin w, _⟫_ℝ = 0
    rw [toEuclideanLin_submatrixCols_pair strongCoherenceCeDict (by decide), hres_s₀,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h0 : ⟪strongCoherenceCeDict.colEuclidean 0, WithLp.toLp 2 ![0, 1, 0, 0]⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp [RCLike.inner_apply, Matrix.colEuclidean_apply, strongCoherenceCeDict]
    have h2 : ⟪strongCoherenceCeDict.colEuclidean 2, WithLp.toLp 2 ![0, 1, 0, 0]⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp [RCLike.inner_apply, Matrix.colEuclidean_apply, strongCoherenceCeDict]
    rw [h0, h2, mul_zero, mul_zero, add_zero]
  have hpinv : pinvLeastSquares strongCoherenceCeDict Γ₁ strongCoherenceCeObs = s₀ :=
    pinvLeastSquares_eq_of_ortho_residual hinj horth
  have hres_ne : strongCoherenceCeObs -
      (submatrixCols strongCoherenceCeDict Γ₁).toEuclideanLin
        (pinvLeastSquares strongCoherenceCeDict Γ₁ strongCoherenceCeObs) ≠ 0 := by
    rw [hpinv, hres_s₀]
    intro hzero
    have h1 := congr_fun (congr_arg WithLp.ofLp hzero) 1
    simp at h1
  have hrec_ne :
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₁))
          (pinvLeastSquares strongCoherenceCeDict Γ₁ strongCoherenceCeObs) ≠
        strongCoherenceCeSignal := by
    intro heq
    have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
    change LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₁))
        (pinvLeastSquares strongCoherenceCeDict Γ₁ strongCoherenceCeObs) 1 =
      strongCoherenceCeSignal 1 at h1
    have hnot : (1 : Fin 4) ∉ Set.range (Function.Embedding.subtype (· ∈ Γ₁)) := by
      rintro ⟨⟨u, hu⟩, rfl⟩
      exact (by decide : (1 : Fin 4) ∉ Γ₁) hu
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hnot, strongCoherenceCeSignal_apply] at h1
    norm_num at h1
  refine ⟨hres_ne, hrec_ne, fun Γ hΓcard hΓmax ↦ ?_⟩
  have hΓeq : Γ = Γ₁ := by
    by_contra hne
    exact absurd (hΓmax Γ₁ (by decide))
      (not_le_of_gt (strongCoherenceCe_unique_max_block Γ hΓcard hne))
  subst hΓeq
  exact ⟨rfl, hres_ne, hrec_ne⟩

/-- The $4 \times 3$ sub-dictionary omitting the unused fourth column of
`strongCoherenceCeDict`, where both $\rho_2(\boldsymbol{y}) > 1$ and
$\rho_2^{\mathrm{step}}(\boldsymbol{y}, \emptyset) > 1$ hold strictly under the same coherence
hypotheses. -/
noncomputable def strongCoherenceCeSubDict : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 0, 7 / 25;
     0, 1, 0;
     0, 0, 24 / 25;
     0, 0, 0]

/-- Definitional formula for `strongCoherenceCeSubDict`. -/
theorem strongCoherenceCeSubDict_def :
    strongCoherenceCeSubDict =
      !![(1 : ℝ), 0, 7 / 25;
         0, 1, 0;
         0, 0, 24 / 25;
         0, 0, 0] := by
  rfl

/-- Concrete exact $2$-sparse signal $\boldsymbol{x}_3 = (10, 1, 0)$ for the $4 \times 3$
sub-dictionary counterexample. -/
def strongCoherenceCeSubSignal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![10, 1, 0]

/-- Definitional formula for `strongCoherenceCeSubSignal`. -/
theorem strongCoherenceCeSubSignal_def :
    strongCoherenceCeSubSignal = WithLp.toLp 2 ![10, 1, 0] := by
  rfl

/-- Coordinate evaluation for `strongCoherenceCeSubSignal`. -/
@[simp]
theorem strongCoherenceCeSubSignal_apply (j : Fin 3) :
    strongCoherenceCeSubSignal j = (![10, 1, 0] : Fin 3 → ℝ) j := by
  rfl

/-- Observation $\boldsymbol{y}_3 = \Phi_3 \boldsymbol{x}_3$ for the $4 \times 3$
sub-dictionary counterexample. -/
noncomputable def strongCoherenceCeSubObs : EuclideanSpace ℝ (Fin 4) :=
  strongCoherenceCeSubDict.toEuclideanLin strongCoherenceCeSubSignal

/-- Definitional formula for `strongCoherenceCeSubObs`. -/
theorem strongCoherenceCeSubObs_def :
    strongCoherenceCeSubObs =
      strongCoherenceCeSubDict.toEuclideanLin strongCoherenceCeSubSignal := by
  rfl

/-- Coordinate evaluation for `strongCoherenceCeSubObs`. -/
@[simp]
theorem strongCoherenceCeSubObs_apply (i : Fin 4) :
    strongCoherenceCeSubObs i = (![10, 1, 0, 0] : Fin 4 → ℝ) i := by
  rw [strongCoherenceCeSubObs_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, strongCoherenceCeSubSignal_apply]
  fin_cases i <;> norm_num [strongCoherenceCeSubDict]

private lemma strongCoherenceCeSub_inner_cols (i j : Fin 3) :
    ⟪strongCoherenceCeSubDict.colEuclidean i, strongCoherenceCeSubDict.colEuclidean j⟫_ℝ =
      if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 7 / 25 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  fin_cases i <;> fin_cases j <;> norm_num [strongCoherenceCeSubDict]

/-- `strongCoherenceCeSubDict` has unit columns, $\mu = 7 / 25$, $(2 \cdot 2 - 1)\mu = 21 / 25
< 1$, and $\mu_1(1) + \mu_1(2) = 14 / 25 < 1$. -/
theorem strongCoherenceCeSub_coherence :
    IsUnitColumnDictionary strongCoherenceCeSubDict ∧
      strongCoherenceCeSubDict.mutualCoherence = 7 / 25 ∧
      (2 * (2 : ℝ) - 1) * strongCoherenceCeSubDict.mutualCoherence = 21 / 25 ∧
      cumulativeCoherence strongCoherenceCeSubDict 1 +
        cumulativeCoherence strongCoherenceCeSubDict 2 = 14 / 25 := by
  have hunit : IsUnitColumnDictionary strongCoherenceCeSubDict :=
    isUnitColumnDictionary_of_inner_self fun j ↦ by rw [strongCoherenceCeSub_inner_cols]; simp
  have hmu : strongCoherenceCeSubDict.mutualCoherence = 7 / 25 := by
    refine mutualCoherence_eq_of_unit hunit (by norm_num) (fun i j hij ↦ ?_)
      (by decide : (0 : Fin 3) ≠ 2) ?_
    · rw [strongCoherenceCeSub_inner_cols, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      split_ifs <;> norm_num
    · rw [strongCoherenceCeSub_inner_cols]; norm_num
  have hc1 : cumulativeCoherence strongCoherenceCeSubDict 1 = 7 / 25 := by
    rw [cumulativeCoherence_one hunit, hmu]
  have hc2 : cumulativeCoherence strongCoherenceCeSubDict 2 = 7 / 25 := by
    refine cumulativeCoherence_eq_of_bounds (by norm_num) (fun j ↦ ?_)
      (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (by decide) ?_
    · fin_cases j <;> simp [Fin.sum_univ_three, strongCoherenceCeSub_inner_cols] <;> norm_num
    · simp [strongCoherenceCeSub_inner_cols]; norm_num
  refine ⟨hunit, hmu, by rw [hmu]; norm_num, by linarith⟩

private lemma strongCoherenceCeSub_inner_y (j : Fin 3) :
    ⟪strongCoherenceCeSubDict.colEuclidean j, strongCoherenceCeSubObs⟫_ℝ =
      (![10, 1, 14 / 5] : Fin 3 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply,
    strongCoherenceCeSubObs_apply]
  fin_cases j <;> norm_num [strongCoherenceCeSubDict]

/-- On the $4 \times 3$ sub-dictionary `strongCoherenceCeSubDict`, both
$1 < \rho_2(\boldsymbol{y}_3)$ and $1 < \rho_2^{\mathrm{step}}(\boldsymbol{y}_3, \emptyset)$
hold strictly with positive denominators. -/
theorem strongCoherenceCeSub_greedyRatios_gt_one :
    let Λopt := signalSupport strongCoherenceCeSubSignal
    Λopt = {0, 1} ∧ IsExactSparse 2 strongCoherenceCeSubSignal ∧
      0 < greedyDenominator strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs ∧
      1 < strongGreedyRatio strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs ∧
      0 < stepGreedyDenominator strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs ∧
      1 < stepGreedyRatio strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs := by
  intro Λopt
  have hΛ : Λopt = {0, 1} := by
    ext j; fin_cases j <;> simp [Λopt, mem_signalSupport_iff]
  have hsp : IsExactSparse 2 strongCoherenceCeSubSignal := by
    rw [isExactSparse_def, ← card_signalSupport_eq_l0Norm]
    change Λopt.card = 2; rw [hΛ]; decide
  have h01 : blockCorrNorm strongCoherenceCeSubDict {0, 1} strongCoherenceCeSubObs =
      Real.sqrt 101 := by
    rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [strongCoherenceCeSub_inner_y]; norm_num
  have h02 : blockCorrNorm strongCoherenceCeSubDict {0, 2} strongCoherenceCeSubObs =
      Real.sqrt (2696 / 25) := by
    rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [strongCoherenceCeSub_inner_y]; norm_num
  have hle_all : ∀ Ω : Finset (Fin 3), Ω.card = 2 →
      blockCorrNorm strongCoherenceCeSubDict Ω strongCoherenceCeSubObs ≤
        Real.sqrt (2696 / 25) := by
    intro Ω hΩ
    rw [blockCorrNorm_def]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hΩ
    rw [Finset.sum_pair hab]
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (simp only [strongCoherenceCeSub_inner_y]; norm_num)
  have hΩ2_eq : ∀ Ω₁ Ω₂ : Finset (Fin 3), Ω₁.card = 2 → Ω₂.card = 2 →
      (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card → Ω₂ = {0, 1} := by
    intro Ω₁ Ω₂ h₁ h₂ hlt
    have hu := Finset.card_inter_add_card_union Ω₁ Λopt
    have hcard_u : (Ω₁ ∪ Λopt).card ≤ 3 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by decide)
    have hcard_Λ : Λopt.card = 2 := by rw [hΛ]; decide
    have hle2 : (Ω₂ ∩ Λopt).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hcard_Λ
    have hsub_eq : Ω₂ ∩ Λopt = Ω₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hΩ₂_sub : Ω₂ ⊆ Λopt := hsub_eq ▸ Finset.inter_subset_right
    rw [hΛ] at hΩ₂_sub
    exact Finset.eq_of_subset_of_card_le hΩ₂_sub (by rw [h₂]; decide)
  have hnum_ge : Real.sqrt (2696 / 25) ≤
      greedyNumerator strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs := by
    rw [← h02]
    exact blockCorrNorm_le_greedyNumerator _ (Ω₂ := {0, 1}) _
      (by decide) (by decide) (by rw [hΛ]; decide)
  have hnum_le : greedyNumerator strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs ≤
      Real.sqrt (2696 / 25) :=
    greedyNumerator_le_of_forall (Real.sqrt_nonneg _) fun Ω₁ _ h₁ _ _ ↦ hle_all Ω₁ h₁
  have hden_ge : Real.sqrt 101 ≤
      greedyDenominator strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs := by
    rw [← h01]
    exact blockCorrNorm_le_greedyDenominator _ Λopt {0, 2} _
      (by decide) (by decide) (by rw [hΛ]; decide)
  have hden_le : greedyDenominator strongCoherenceCeSubDict Λopt 2 strongCoherenceCeSubObs ≤
      Real.sqrt 101 :=
    greedyDenominator_le_of_forall (Real.sqrt_nonneg _) fun Ω₁ Ω₂ h₁ h₂ hlt ↦
      (hΩ2_eq Ω₁ Ω₂ h₁ h₂ hlt).symm ▸ h01.le
  have hsnum_ge : Real.sqrt (2696 / 25) ≤
      stepGreedyNumerator strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs := by
    rw [← h02]
    exact blockCorrNorm_le_stepGreedyNumerator _ (Ω₂ := {0, 1}) _
      (Finset.subset_univ _) (Finset.subset_univ _) (by decide) (by decide)
      (by rw [hΛ]; simp only [Finset.sdiff_empty]; decide)
  have hsnum_le : stepGreedyNumerator strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs ≤
      Real.sqrt (2696 / 25) :=
    stepGreedyNumerator_le_of_forall (Real.sqrt_nonneg _) fun Ω₁ _ _ _ h₁ _ _ ↦ hle_all Ω₁ h₁
  have hsden_ge : Real.sqrt 101 ≤
      stepGreedyDenominator strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs := by
    rw [← h01]
    exact blockCorrNorm_le_stepGreedyDenominator _ Λopt ∅ {0, 2} _
      (Finset.subset_univ _) (Finset.subset_univ _) (by decide) (by decide)
      (by rw [hΛ]; simp only [Finset.sdiff_empty]; decide)
  have hsden_le :
      stepGreedyDenominator strongCoherenceCeSubDict Λopt ∅ 2 strongCoherenceCeSubObs ≤
        Real.sqrt 101 := by
    refine stepGreedyDenominator_le_of_forall (Real.sqrt_nonneg _) fun Ω₁ Ω₂ _ _ h₁ h₂ hlt ↦ ?_
    simp only [Finset.sdiff_empty] at hlt
    rw [hΩ2_eq Ω₁ Ω₂ h₁ h₂ hlt, h01]
  have hnum_eq := le_antisymm hnum_le hnum_ge
  have hden_eq := le_antisymm hden_le hden_ge
  have hsnum_eq := le_antisymm hsnum_le hsnum_ge
  have hsden_eq := le_antisymm hsden_le hsden_ge
  have h101_pos : 0 < Real.sqrt 101 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 101 < Real.sqrt (2696 / 25) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hΛ, hsp, hden_eq ▸ h101_pos, ?_, hsden_eq ▸ h101_pos, ?_⟩
  · rw [strongGreedyRatio_def, hnum_eq, hden_eq, one_lt_div h101_pos]; exact hlt
  · rw [stepGreedyRatio_def, hsnum_eq, hsden_eq, one_lt_div h101_pos]; exact hlt

/-! ### Section 2: Remainder-Step Counterexample (`c ∤ k`, `k = 3`, `c = 2`, `thm:strong`) -/

/-- Concrete non-orthogonal rational $5 \times 5$ unit-column dictionary with $\mu = 11 / 61$
exhibiting failure of unrestricted $\rho_2(\boldsymbol{r}_1) < 1$ at the remainder step when
$c = 2 \nmid 3 = k$, while BSR recovers $\boldsymbol{x}$ in $\lceil 3 / 2 \rceil = 2$ steps with
$\rho_2^{\mathrm{step}} < 1$. -/
noncomputable def remainderStepCeDict : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 11 / 61, 0;
     0, 0, 0, 60 / 61, 0;
     0, 0, 0, 0, 1]

/-- Definitional formula for `remainderStepCeDict`. -/
theorem remainderStepCeDict_def :
    remainderStepCeDict =
      !![(1 : ℝ), 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 11 / 61, 0;
         0, 0, 0, 60 / 61, 0;
         0, 0, 0, 0, 1] := by
  rfl

/-- Concrete exact $3$-sparse signal $\boldsymbol{x} = (4, 3, 1, 0, 0)$ for the `c ∤ k`
remainder-step counterexample. -/
def remainderStepCeSignal : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![4, 3, 1, 0, 0]

/-- Definitional formula for `remainderStepCeSignal`. -/
theorem remainderStepCeSignal_def :
    remainderStepCeSignal = WithLp.toLp 2 ![4, 3, 1, 0, 0] := by
  rfl

/-- Coordinate evaluation for `remainderStepCeSignal`. -/
@[simp]
theorem remainderStepCeSignal_apply (j : Fin 5) :
    remainderStepCeSignal j = (![4, 3, 1, 0, 0] : Fin 5 → ℝ) j := by
  rfl

/-- Observation $\boldsymbol{y} = \Phi \boldsymbol{x}$ for the `c ∤ k` remainder-step
counterexample. -/
noncomputable def remainderStepCeObs : EuclideanSpace ℝ (Fin 5) :=
  remainderStepCeDict.toEuclideanLin remainderStepCeSignal

/-- Definitional formula for `remainderStepCeObs`. -/
theorem remainderStepCeObs_def :
    remainderStepCeObs = remainderStepCeDict.toEuclideanLin remainderStepCeSignal := by
  rfl

/-- Coordinate evaluation for `remainderStepCeObs`. -/
@[simp]
theorem remainderStepCeObs_apply (i : Fin 5) :
    remainderStepCeObs i = (![4, 3, 1, 0, 0] : Fin 5 → ℝ) i := by
  rw [remainderStepCeObs_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_five, remainderStepCeSignal_apply]
  fin_cases i <;> norm_num [remainderStepCeDict]

private lemma remainderStepCe_inner_cols (i j : Fin 5) :
    ⟪remainderStepCeDict.colEuclidean i, remainderStepCeDict.colEuclidean j⟫_ℝ =
      if i = j then 1 else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 11 / 61 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  fin_cases i <;> fin_cases j <;> norm_num [remainderStepCeDict]

/-- `remainderStepCeDict` has unit-norm columns. -/
theorem remainderStepCe_isUnitColumnDictionary :
    IsUnitColumnDictionary remainderStepCeDict :=
  isUnitColumnDictionary_of_inner_self fun j ↦ by rw [remainderStepCe_inner_cols]; simp

/-- `remainderStepCeDict` is non-orthogonal with mutual coherence $\mu = 11 / 61 > 0$. -/
theorem remainderStepCe_mutualCoherence :
    remainderStepCeDict.mutualCoherence = 11 / 61 ∧ 0 < remainderStepCeDict.mutualCoherence := by
  have hmu : remainderStepCeDict.mutualCoherence = 11 / 61 := by
    refine mutualCoherence_eq_of_unit remainderStepCe_isUnitColumnDictionary (by norm_num)
      (fun i j hij ↦ ?_) (by decide : (2 : Fin 5) ≠ 3) ?_
    · rw [remainderStepCe_inner_cols, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      split_ifs <;> norm_num
    · rw [remainderStepCe_inner_cols]; norm_num
  exact ⟨hmu, by rw [hmu]; norm_num⟩

/-- `remainderStepCeDict` satisfies $(2k - 1)\mu = 55 / 61 < 1$ for $k = 3$. -/
theorem remainderStepCe_strongMutualBound_lt_one :
    (2 * (3 : ℝ) - 1) * remainderStepCeDict.mutualCoherence = 55 / 61 ∧
      (2 * (3 : ℝ) - 1) * remainderStepCeDict.mutualCoherence < 1 := by
  rw [remainderStepCe_mutualCoherence.1]; norm_num

/-- Support and exact $3$-sparsity of `remainderStepCeSignal`. -/
theorem remainderStepCe_signal_props :
    signalSupport remainderStepCeSignal = ({0, 1, 2} : Finset (Fin 5)) ∧
      EuclideanSpace.l0Norm remainderStepCeSignal = 3 ∧
      IsExactSparse 3 remainderStepCeSignal := by
  have hsupp : signalSupport remainderStepCeSignal = ({0, 1, 2} : Finset (Fin 5)) := by
    ext j; fin_cases j <;> simp [mem_signalSupport_iff]
  have hl0 : EuclideanSpace.l0Norm remainderStepCeSignal = 3 := by
    rw [← card_signalSupport_eq_l0Norm, hsupp]; decide
  exact ⟨hsupp, hl0, hl0⟩

private lemma remainderStepCe_inner_y (j : Fin 5) :
    ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ =
      (![4, 3, 1, 11 / 61, 0] : Fin 5 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply,
    remainderStepCeObs_apply]
  fin_cases j <;> norm_num [remainderStepCeDict]

/-- Active step-2 residual $\boldsymbol{r}_1$ after selecting $\Gamma_1 = \{0, 1\}$ in the
`c ∤ k` counterexample. -/
noncomputable def remainderStepCeResidual1 : EuclideanSpace ℝ (Fin 5) :=
  remainderStepCeObs -
    (submatrixCols remainderStepCeDict {0, 1}).toEuclideanLin
      (pinvLeastSquares remainderStepCeDict {0, 1} remainderStepCeObs)

/-- Definitional formula for `remainderStepCeResidual1`. -/
theorem remainderStepCeResidual1_def :
    remainderStepCeResidual1 =
      remainderStepCeObs -
        (submatrixCols remainderStepCeDict {0, 1}).toEuclideanLin
          (pinvLeastSquares remainderStepCeDict {0, 1} remainderStepCeObs) := by
  rfl

private lemma remainderStepCe_lin_01 :
    (submatrixCols remainderStepCeDict {0, 1}).toEuclideanLin
      (restrictTo {0, 1} remainderStepCeSignal) = WithLp.toLp 2 ![4, 3, 0, 0, 0] := by
  rw [toEuclideanLin_submatrixCols_pair remainderStepCeDict (by decide)]
  simp only [restrictTo_apply, remainderStepCeSignal_apply]
  ext i; fin_cases i <;> simp [Matrix.colEuclidean_apply, remainderStepCeDict]

private lemma remainderStepCe_pinv_01 :
    pinvLeastSquares remainderStepCeDict {0, 1} remainderStepCeObs =
      restrictTo {0, 1} remainderStepCeSignal := by
  let Γ₁ : Finset (Fin 5) := {0, 1}
  have hinj : Function.Injective (submatrixCols remainderStepCeDict Γ₁).mulVec := by
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence
      remainderStepCe_isUnitColumnDictionary ?_
    have hcard : Γ₁.card - 1 = 1 := by decide
    rw [hcard, cumulativeCoherence_one remainderStepCe_isUnitColumnDictionary,
      remainderStepCe_mutualCoherence.1]
    norm_num
  have hres : remainderStepCeObs -
      (submatrixCols remainderStepCeDict Γ₁).toEuclideanLin
        (restrictTo Γ₁ remainderStepCeSignal) = WithLp.toLp 2 ![0, 0, 1, 0, 0] := by
    change remainderStepCeObs - (submatrixCols remainderStepCeDict {0, 1}).toEuclideanLin
      (restrictTo {0, 1} remainderStepCeSignal) = _
    rw [remainderStepCe_lin_01]
    ext i; fin_cases i <;> simp [remainderStepCeObs_apply]
  refine pinvLeastSquares_eq_of_ortho_residual hinj fun w ↦ ?_
  rw [toEuclideanLin_submatrixCols_pair remainderStepCeDict (by decide), hres,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h0 : ⟪remainderStepCeDict.colEuclidean 0, WithLp.toLp 2 ![0, 0, 1, 0, 0]⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp [RCLike.inner_apply, Matrix.colEuclidean_apply, remainderStepCeDict]
  have h1 : ⟪remainderStepCeDict.colEuclidean 1, WithLp.toLp 2 ![0, 0, 1, 0, 0]⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp [RCLike.inner_apply, Matrix.colEuclidean_apply, remainderStepCeDict]
  rw [h0, h1, mul_zero, mul_zero, add_zero]

/-- Coordinate evaluation for `remainderStepCeResidual1`. -/
@[simp]
theorem remainderStepCeResidual1_apply (i : Fin 5) :
    remainderStepCeResidual1 i = (![0, 0, 1, 0, 0] : Fin 5 → ℝ) i := by
  rw [remainderStepCeResidual1_def, remainderStepCe_pinv_01, remainderStepCe_lin_01]
  change remainderStepCeObs i - (WithLp.toLp 2 (![4, 3, 0, 0, 0] : Fin 5 → ℝ)) i = _
  rw [remainderStepCeObs_apply]
  fin_cases i <;> norm_num

private lemma remainderStepCe_inner_r1 (j : Fin 5) :
    ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ =
      (![0, 0, 1, 11 / 61, 0] : Fin 5 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply,
    remainderStepCeResidual1_apply]
  fin_cases j <;> norm_num [remainderStepCeDict]

/-- At step $t = 0$ ($\Gamma_0 = \emptyset$), `remainderStepCeDict` satisfies
$\rho_2^{\mathrm{step}}(\boldsymbol{y}, \emptyset) < 1$ with positive denominator, uniquely
selects $\Gamma_1 = \{0, 1\}$, and produces nonzero step-2 residual $\boldsymbol{r}_1 \ne 0$. -/
theorem remainderStepCe_stepOne :
    let Λopt := signalSupport remainderStepCeSignal
    0 < stepGreedyDenominator remainderStepCeDict Λopt ∅ 2 remainderStepCeObs ∧
      stepGreedyRatio remainderStepCeDict Λopt ∅ 2 remainderStepCeObs < 1 ∧
      (∀ Ω : Finset (Fin 5), Ω.card = 2 → Ω ≠ {0, 1} →
        blockCorrNorm remainderStepCeDict Ω remainderStepCeObs <
          blockCorrNorm remainderStepCeDict {0, 1} remainderStepCeObs) ∧
      remainderStepCeResidual1 ≠ 0 := by
  intro Λopt
  have hΛ : Λopt = {0, 1, 2} := remainderStepCe_signal_props.1
  have h01 : blockCorrNorm remainderStepCeDict {0, 1} remainderStepCeObs = 5 := by
    rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
    simp only [remainderStepCe_inner_y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden_ge : 5 ≤ stepGreedyDenominator remainderStepCeDict Λopt ∅ 2 remainderStepCeObs := by
    rw [← h01]
    exact blockCorrNorm_le_stepGreedyDenominator _ Λopt ∅ {2, 3} _
      (Finset.subset_univ _) (Finset.subset_univ _) (by decide) (by decide)
      (by rw [hΛ]; simp only [Finset.sdiff_empty]; decide)
  have hnum_le : stepGreedyNumerator remainderStepCeDict Λopt ∅ 2 remainderStepCeObs ≤
      Real.sqrt (16 + 121 / 3721) := by
    refine stepGreedyNumerator_le_of_forall (Real.sqrt_nonneg _) fun Ω₁ Ω₂ _ _ h₁ h₂ hlt ↦ ?_
    simp only [Finset.sdiff_empty] at hlt
    have hΩ₂_le : (Ω₂ ∩ Λopt).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans h₂.le
    have hΩ₁_le : (Ω₁ ∩ Λopt).card ≤ 1 := by omega
    rw [blockCorrNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hsplit : Ω₁ = (Ω₁ ∩ Λopt) ∪ (Ω₁ \ Λopt) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (Ω₁ ∩ Λopt) (Ω₁ \ Λopt) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hsum_eq :
        ∑ j ∈ Ω₁, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 =
          (∑ j ∈ Ω₁ ∩ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2) +
            ∑ j ∈ Ω₁ \ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 := by
      nth_rw 1 [hsplit]; exact Finset.sum_union hdisj
    have hpart1 :
        ∑ j ∈ Ω₁ ∩ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 ≤ 16 := by
      have hterm : ∀ j ∈ Ω₁ ∩ Λopt,
          ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 ≤ 16 := by
        intro j _; fin_cases j <;> simp only [remainderStepCe_inner_y] <;> norm_num
      calc
        ∑ j ∈ Ω₁ ∩ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2
          ≤ ∑ _j ∈ Ω₁ ∩ Λopt, (16 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Ω₁ ∩ Λopt).card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * 16 := mul_le_mul_of_nonneg_right (by exact_mod_cast hΩ₁_le) (by norm_num)
        _ = 16 := one_mul 16
    have hpart2 :
        ∑ j ∈ Ω₁ \ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 ≤
          121 / 3721 := by
      have hsub : Ω₁ \ Λopt ⊆ ({3, 4} : Finset (Fin 5)) := fun j hj ↦ by
        rw [Finset.mem_sdiff, hΛ] at hj
        rcases hj with ⟨_, hnot⟩
        fin_cases j
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · decide
        · decide
      calc
        ∑ j ∈ Ω₁ \ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2
          ≤ ∑ j ∈ ({3, 4} : Finset (Fin 5)),
              ⟪remainderStepCeDict.colEuclidean j, remainderStepCeObs⟫_ℝ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = 121 / 3721 := by
            rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
            simp only [remainderStepCe_inner_y]; norm_num
    linarith
  have hden_pos : 0 < stepGreedyDenominator remainderStepCeDict Λopt ∅ 2 remainderStepCeObs :=
    lt_of_lt_of_le (by norm_num) hden_ge
  have hratio_lt : stepGreedyRatio remainderStepCeDict Λopt ∅ 2 remainderStepCeObs < 1 := by
    rw [stepGreedyRatio_def, div_lt_one hden_pos]
    have hlt_sq : Real.sqrt (16 + 121 / 3721) < 5 := by
      rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have huniq : ∀ Ω : Finset (Fin 5), Ω.card = 2 → Ω ≠ {0, 1} →
      blockCorrNorm remainderStepCeDict Ω remainderStepCeObs <
        blockCorrNorm remainderStepCeDict {0, 1} remainderStepCeObs := by
    intro Ω hΩ hne
    rw [h01, blockCorrNorm_def,
      show (5 : ℝ) = Real.sqrt (5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hΩ
    rw [Finset.sum_pair hab]
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hab
      | exact absurd rfl hne
      | exact absurd (Finset.pair_comm 1 0) hne
      | (simp only [remainderStepCe_inner_y]; norm_num)
  have hr1_ne : remainderStepCeResidual1 ≠ 0 := by
    intro hzero
    have h2 := congr_fun (congr_arg WithLp.ofLp hzero) 2
    change remainderStepCeResidual1 2 = 0 at h2
    rw [remainderStepCeResidual1_apply] at h2
    norm_num at h2
  exact ⟨hden_pos, hratio_lt, huniq, hr1_ne⟩

/-- At step $t = 1$ ($\Gamma_1 = \{0, 1\}$), the active residual $\boldsymbol{r}_1$ satisfies
$\rho_2^{\mathrm{step}}(\boldsymbol{r}_1, \Gamma_1) < 1$ with positive denominator, uniquely
selects $\{2, 3\}$ from $\mathcal{J} \setminus \Gamma_1$, and yields exact signal recovery in
$\lceil 3 / 2 \rceil = 2$ steps ($\Gamma_2 = \{0, 1, 2, 3\}$). -/
theorem remainderStepCe_stepTwo_recovery :
    let Λopt := signalSupport remainderStepCeSignal
    let Γ₁ : Finset (Fin 5) := {0, 1}
    let Γ₂ : Finset (Fin 5) := {0, 1, 2, 3}
    0 < stepGreedyDenominator remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 ∧
      stepGreedyRatio remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 < 1 ∧
      (∀ Ω ⊆ Finset.univ \ Γ₁, Ω.card = 2 → Ω ≠ {2, 3} →
        blockCorrNorm remainderStepCeDict Ω remainderStepCeResidual1 <
          blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1) ∧
      Γ₂ = Γ₁ ∪ {2, 3} ∧
      remainderStepCeObs -
          (submatrixCols remainderStepCeDict Γ₂).toEuclideanLin
            (pinvLeastSquares remainderStepCeDict Γ₂ remainderStepCeObs) = 0 ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ₂))
          (pinvLeastSquares remainderStepCeDict Γ₂ remainderStepCeObs) =
        remainderStepCeSignal ∧
      Λopt ⊆ Γ₂ := by
  intro Λopt Γ₁ Γ₂
  have hΛ : Λopt = {0, 1, 2} := remainderStepCe_signal_props.1
  have h23 : blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1 =
      Real.sqrt (3842 / 3721) := by
    rw [blockCorrNorm_def, Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]
    simp only [remainderStepCe_inner_r1]; norm_num
  have hden_ge : Real.sqrt (3842 / 3721) ≤
      stepGreedyDenominator remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 := by
    rw [← h23]
    exact blockCorrNorm_le_stepGreedyDenominator _ Λopt Γ₁ {3, 4} _
      (by decide) (by decide) (by decide) (by decide) (by rw [hΛ]; decide)
  have hnum_le : stepGreedyNumerator remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 ≤
      11 / 61 := by
    refine stepGreedyNumerator_le_of_forall (by norm_num) fun Ω₁ Ω₂ hs₁ _ _ _ hlt ↦ ?_
    have hΛsdiff : Λopt \ Γ₁ = {2} := by rw [hΛ]; decide
    have hΩ₂_le : (Ω₂ ∩ (Λopt \ Γ₁)).card ≤ 1 := by
      rw [hΛsdiff]
      exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (by decide)
    have h2_not : (2 : Fin 5) ∉ Ω₁ := by
      intro h2
      have hpos : 0 < (Ω₁ ∩ (Λopt \ Γ₁)).card := Finset.card_pos.mpr
        ⟨2, Finset.mem_inter.mpr ⟨h2, by rw [hΛsdiff]; exact Finset.mem_singleton_self 2⟩⟩
      omega
    have hsub34 : Ω₁ ⊆ ({3, 4} : Finset (Fin 5)) := fun j hj ↦ by
      have hj' := (Finset.mem_sdiff.mp (hs₁ hj)).2
      fin_cases j
      · exact absurd (by decide : (0 : Fin 5) ∈ Γ₁) hj'
      · exact absurd (by decide : (1 : Fin 5) ∈ Γ₁) hj'
      · exact absurd hj h2_not
      · decide
      · decide
    rw [blockCorrNorm_def,
      show (11 / 61 : ℝ) = Real.sqrt ((11 : ℝ) ^ 2 / (61 : ℝ) ^ 2) from
        (sqrt_div_sq (by norm_num)).symm]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ j ∈ Ω₁, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2
        ≤ ∑ j ∈ ({3, 4} : Finset (Fin 5)),
            ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub34 fun _ _ _ ↦ sq_nonneg _
      _ = 11 ^ 2 / 61 ^ 2 := by
          rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
          simp only [remainderStepCe_inner_r1]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (3842 / 3721) := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos :
      0 < stepGreedyDenominator remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 :=
    lt_of_lt_of_le hsqrt_pos hden_ge
  have hratio_lt : stepGreedyRatio remainderStepCeDict Λopt Γ₁ 2 remainderStepCeResidual1 < 1 := by
    rw [stepGreedyRatio_def, div_lt_one hden_pos]
    have hlt_sq : (11 / 61 : ℝ) < Real.sqrt (3842 / 3721) := by
      rw [show (11 / 61 : ℝ) = Real.sqrt ((11 : ℝ) ^ 2 / (61 : ℝ) ^ 2) from
        (sqrt_div_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have huniq : ∀ Ω ⊆ Finset.univ \ Γ₁, Ω.card = 2 → Ω ≠ {2, 3} →
      blockCorrNorm remainderStepCeDict Ω remainderStepCeResidual1 <
        blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1 := by
    intro Ω hsub hΩ hne
    rw [h23, blockCorrNorm_def]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hΩ
    have ha : a ∉ Γ₁ := (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self a {b}))).2
    have hb : b ∉ Γ₁ :=
      (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
    rw [Finset.sum_pair hab]
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hab
      | exact absurd rfl hne
      | exact absurd (Finset.pair_comm 3 2) hne
      | exact absurd (by decide : (0 : Fin 5) ∈ Γ₁) ha
      | exact absurd (by decide : (1 : Fin 5) ∈ Γ₁) ha
      | exact absurd (by decide : (0 : Fin 5) ∈ Γ₁) hb
      | exact absurd (by decide : (1 : Fin 5) ∈ Γ₁) hb
      | (simp only [remainderStepCe_inner_r1]; norm_num)
  have hΓ₂_eq : Γ₂ = Γ₁ ∪ {2, 3} := by decide
  have hsupp_sub : signalSupport remainderStepCeSignal ⊆ Γ₂ := by
    change Λopt ⊆ Γ₂; rw [hΛ]; decide
  have hres0 :
      remainderStepCeObs -
          (submatrixCols remainderStepCeDict Γ₂).toEuclideanLin
            (pinvLeastSquares remainderStepCeDict Γ₂ remainderStepCeObs) = 0 :=
    sub_pinvLeastSquares_eq_zero_of_signalSupport_subset remainderStepCeObs_def hsupp_sub
  have hinj₂ : Function.Injective (submatrixCols remainderStepCeDict (Γ₂ ∪ Λopt)).mulVec := by
    rw [Finset.union_eq_left.mpr hsupp_sub]
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence
      remainderStepCe_isUnitColumnDictionary ?_
    have hcard_er : Γ₂.card - 1 = 3 := by decide
    rw [hcard_er]
    calc
      cumulativeCoherence remainderStepCeDict 3
        ≤ (3 : ℝ) * remainderStepCeDict.mutualCoherence :=
          cumulativeCoherence_le_nat_mul_mutualCoherence remainderStepCe_isUnitColumnDictionary 3
      _ = 33 / 61 := by rw [remainderStepCe_mutualCoherence.1]; norm_num
      _ < 1 := by norm_num
  have hrec := (piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero
    remainderStepCeObs_def hres0 hinj₂).1
  exact ⟨hden_pos, hratio_lt, huniq, hΓ₂_eq, hres0, hrec, hsupp_sub⟩

/-- On the same active step-2 residual $\boldsymbol{r}_1$ of `remainderStepCeDict`, the
unrestricted strong greedy ratio equals $1$ (with positive denominator), failing
$\rho_2(\boldsymbol{r}_1) < 1$ in Theorem `thm:strong` (`shorttheory.tex:34-48`), while every
$2$-block with $2$ optimal atoms has strictly smaller correlation norm than $\{2, 3\}$. -/
theorem remainderStepCe_strongGreedyRatio_fails :
    let Λopt := signalSupport remainderStepCeSignal
    0 < greedyDenominator remainderStepCeDict Λopt 2 remainderStepCeResidual1 ∧
      greedyNumerator remainderStepCeDict Λopt 2 remainderStepCeResidual1 =
        Real.sqrt (3842 / 3721) ∧
      greedyDenominator remainderStepCeDict Λopt 2 remainderStepCeResidual1 =
        Real.sqrt (3842 / 3721) ∧
      strongGreedyRatio remainderStepCeDict Λopt 2 remainderStepCeResidual1 = 1 ∧
      ¬ strongGreedyRatio remainderStepCeDict Λopt 2 remainderStepCeResidual1 < 1 ∧
      ∀ Ω₂ : Finset (Fin 5), Ω₂.card = 2 → 2 ≤ (Ω₂ ∩ Λopt).card →
        blockCorrNorm remainderStepCeDict Ω₂ remainderStepCeResidual1 ≤ 1 ∧
          1 < blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1 /
            max (blockCorrNorm remainderStepCeDict Ω₂ remainderStepCeResidual1) 1 := by
  intro Λopt
  have hΛ : Λopt = {0, 1, 2} := remainderStepCe_signal_props.1
  have h23 : blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1 =
      Real.sqrt (3842 / 3721) := by
    rw [blockCorrNorm_def, Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]
    simp only [remainderStepCe_inner_r1]; norm_num
  have hle_all : ∀ Ω : Finset (Fin 5), Ω.card = 2 →
      blockCorrNorm remainderStepCeDict Ω remainderStepCeResidual1 ≤ Real.sqrt (3842 / 3721) := by
    intro Ω _
    rw [blockCorrNorm_def]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ j ∈ Ω, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2
        ≤ ∑ j : Fin 5, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ ↦ sq_nonneg _
      _ = 3842 / 3721 := by
          simp only [Fin.sum_univ_five, remainderStepCe_inner_r1]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (3842 / 3721) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hden_pos, hnum_eq, hden_eq, hratio_eq⟩ := strongGreedyRatio_eq_one_of_attained Λopt 2
    hsqrt_pos (fun _ hΩ ↦ hle_all _ hΩ) {3, 4} {2, 3} {0, 1}
    (by decide) (by decide) (by decide) h23 (by rw [hΛ]; decide) (by rw [hΛ]; decide)
  refine ⟨hden_pos, hnum_eq, hden_eq, hratio_eq,
    by rw [hratio_eq]; exact lt_irrefl 1, fun Ω₂ hΩ₂ hcard_int ↦ ?_⟩
  have hΩ₂_sub : Ω₂ ⊆ Λopt := by
    have hle : Ω₂.card ≤ (Ω₂ ∩ Λopt).card := by omega
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle) ▸ Finset.inter_subset_right
  have hle_one : blockCorrNorm remainderStepCeDict Ω₂ remainderStepCeResidual1 ≤ 1 := by
    rw [blockCorrNorm_def, show (1 : ℝ) = Real.sqrt (1 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ j ∈ Ω₂, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2
        ≤ ∑ j ∈ Λopt, ⟪remainderStepCeDict.colEuclidean j, remainderStepCeResidual1⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hΩ₂_sub fun _ _ _ ↦ sq_nonneg _
      _ = 1 ^ 2 := by
          rw [hΛ, Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
            Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)]
          simp only [remainderStepCe_inner_r1]; norm_num
  have hgt : 1 < blockCorrNorm remainderStepCeDict {2, 3} remainderStepCeResidual1 /
      max (blockCorrNorm remainderStepCeDict Ω₂ remainderStepCeResidual1) 1 := by
    rw [max_eq_right hle_one, div_one, h23,
      show (1 : ℝ) = Real.sqrt (1 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hle_one, hgt⟩

/-! ### Section 3: Counterexample to Intermediate Neumann Subblock Bound (`appendix.tex:114`) -/

/-- Concrete rational $5 \times 4$ unit-column dictionary with $\mu = 19 / 81$ refuting the
intermediate Neumann-series subblock inequality
$\|((X^\top X)^{-1})_{\Pi, :}\|_1 \le (1 - \mu_1(l))^{-1}$ in `appendix.tex:114`. -/
noncomputable def neumannSubblockCeDict : Matrix (Fin 5) (Fin 4) ℝ :=
  !![8 / 9, -2 / 9, -2 / 9, 0;
     -2 / 9, 8 / 9, -2 / 9, 0;
     -2 / 9, -2 / 9, 8 / 9, 0;
     1 / 3, 1 / 3, 1 / 3, 0;
     0, 0, 0, 1]

/-- Definitional formula for `neumannSubblockCeDict`. -/
theorem neumannSubblockCeDict_def :
    neumannSubblockCeDict =
      !![(8 : ℝ) / 9, -2 / 9, -2 / 9, 0;
         -2 / 9, 8 / 9, -2 / 9, 0;
         -2 / 9, -2 / 9, 8 / 9, 0;
         1 / 3, 1 / 3, 1 / 3, 0;
         0, 0, 0, 1] := by
  rfl

/-- Column subset $X_{\mathrm{set}} = \{0, 1, 2\}$ ($n = 3$) for the Neumann subblock
counterexample. -/
def neumannSubblockCeXset : Finset (Fin 4) :=
  {0, 1, 2}

/-- Definitional formula for `neumannSubblockCeXset`. -/
theorem neumannSubblockCeXset_def : neumannSubblockCeXset = ({0, 1, 2} : Finset (Fin 4)) := by
  rfl

/-- Membership characterization for `neumannSubblockCeXset`. -/
@[simp]
theorem mem_neumannSubblockCeXset_iff (j : Fin 4) :
    j ∈ neumannSubblockCeXset ↔ j = 0 ∨ j = 1 ∨ j = 2 := by
  simp [neumannSubblockCeXset]

/-- Row subset $P = \{0, 1\}$ ($|P| = 2$, $k = 2$, $l = \min(2, 1) = 1$) for the Neumann subblock
counterexample. -/
def neumannSubblockCeP : Finset (Fin 4) :=
  {0, 1}

/-- Definitional formula for `neumannSubblockCeP`. -/
theorem neumannSubblockCeP_def : neumannSubblockCeP = ({0, 1} : Finset (Fin 4)) := by
  rfl

/-- Membership characterization for `neumannSubblockCeP`. -/
@[simp]
theorem mem_neumannSubblockCeP_iff (j : Fin 4) :
    j ∈ neumannSubblockCeP ↔ j = 0 ∨ j = 1 := by
  simp [neumannSubblockCeP]

private lemma neumannSubblockCe_inner_cols (i j : Fin 4) :
    ⟪neumannSubblockCeDict.colEuclidean i, neumannSubblockCeDict.colEuclidean j⟫_ℝ =
      if i = j then 1 else if i = 3 ∨ j = 3 then 0 else -19 / 81 := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  fin_cases i <;> fin_cases j <;> norm_num [neumannSubblockCeDict]

/-- `neumannSubblockCeDict` has unit-norm columns. -/
theorem neumannSubblockCe_isUnitColumnDictionary :
    IsUnitColumnDictionary neumannSubblockCeDict :=
  isUnitColumnDictionary_of_inner_self fun j ↦ by rw [neumannSubblockCe_inner_cols]; simp

/-- `neumannSubblockCeDict` has mutual coherence $\mu = 19 / 81$. -/
theorem neumannSubblockCe_mutualCoherence :
    neumannSubblockCeDict.mutualCoherence = 19 / 81 := by
  refine mutualCoherence_eq_of_unit neumannSubblockCe_isUnitColumnDictionary (by norm_num)
    (fun i j hij ↦ ?_) (by decide : (0 : Fin 4) ≠ 1) ?_
  · rw [neumannSubblockCe_inner_cols, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs <;> norm_num
  · rw [neumannSubblockCe_inner_cols]; norm_num

/-- `neumannSubblockCeDict` satisfies $\mu_1(1) = 19 / 81$, $\mu_1(3) = 38 / 81$, and
$\mu_1(1) + \mu_1(3) = 57 / 81 < 1$. -/
theorem neumannSubblockCe_cumulativeCoherence :
    cumulativeCoherence neumannSubblockCeDict 1 = 19 / 81 ∧
      cumulativeCoherence neumannSubblockCeDict 3 = 38 / 81 ∧
      cumulativeCoherence neumannSubblockCeDict 1 +
        cumulativeCoherence neumannSubblockCeDict 3 = 57 / 81 ∧
      cumulativeCoherence neumannSubblockCeDict 1 +
        cumulativeCoherence neumannSubblockCeDict 3 < 1 := by
  have h1 : cumulativeCoherence neumannSubblockCeDict 1 = 19 / 81 := by
    rw [cumulativeCoherence_one neumannSubblockCe_isUnitColumnDictionary,
      neumannSubblockCe_mutualCoherence]
  have h3 : cumulativeCoherence neumannSubblockCeDict 3 = 38 / 81 := by
    refine cumulativeCoherence_eq_of_bounds (by norm_num) (fun j ↦ ?_)
      (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (by decide) ?_
    · fin_cases j <;> simp [Fin.sum_univ_four, neumannSubblockCe_inner_cols] <;> norm_num
    · simp [neumannSubblockCe_inner_cols]; norm_num
  refine ⟨h1, h3, by linarith, by linarith⟩

/-- Explicit inverse and invertibility of the Gram matrix $X^\top X$ on
`neumannSubblockCeXset = {0, 1, 2}`. -/
theorem neumannSubblockCe_gram_inv :
    let X := submatrixCols neumannSubblockCeDict neumannSubblockCeXset
    let G := Xᵀ * X
    let Ginv : Matrix neumannSubblockCeXset neumannSubblockCeXset ℝ :=
      Matrix.of fun i j ↦ if i = j then 5022 / 4300 else 1539 / 4300
    G * Ginv = 1 ∧ G⁻¹ = Ginv ∧ IsUnit G.det ∧ Function.Injective X.mulVec := by
  intro X G Ginv
  have hG_entry : ∀ i j : neumannSubblockCeXset,
      G i j = if i.1 = j.1 then 1 else -19 / 81 := by
    intro i j
    have h1 : G i j =
        ⟪neumannSubblockCeDict.colEuclidean i.1, neumannSubblockCeDict.colEuclidean j.1⟫_ℝ := by
      dsimp only [G]
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [X, RCLike.inner_apply, mul_comm]
    rw [h1, neumannSubblockCe_inner_cols]
    have hi3 : i.1 ≠ 3 := by
      rcases (mem_neumannSubblockCeXset_iff i.1).mp i.2 with h | h | h <;> simp [h]
    have hj3 : j.1 ≠ 3 := by
      rcases (mem_neumannSubblockCeXset_iff j.1).mp j.2 with h | h | h <;> simp [h]
    by_cases hij : i.1 = j.1 <;> simp [hij, hi3, hj3]
  have hmul : G * Ginv = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply]
    have h1 : (∑ m : neumannSubblockCeXset, G ⟨i, hi⟩ m * Ginv m ⟨j, hj⟩) =
        ∑ m ∈ neumannSubblockCeXset, (if i = m then (1 : ℝ) else -19 / 81) *
          (if m = j then 5022 / 4300 else 1539 / 4300) := by
      trans ∑ m : neumannSubblockCeXset, (if i = m.1 then (1 : ℝ) else -19 / 81) *
          (if m.1 = j then 5022 / 4300 else 1539 / 4300)
      · refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
        rw [hG_entry ⟨i, hi⟩ ⟨m, hm⟩]
        simp only [Ginv, Matrix.of_apply, Subtype.mk.injEq]
      · exact Finset.sum_coe_sort neumannSubblockCeXset
          (fun m ↦ (if i = m then (1 : ℝ) else -19 / 81) *
            (if m = j then 5022 / 4300 else 1539 / 4300))
    rw [h1]
    simp only [Matrix.one_apply, Subtype.mk.injEq]
    rw [neumannSubblockCeXset_def,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    rcases (mem_neumannSubblockCeXset_iff i).mp hi with rfl | rfl | rfl <;>
      rcases (mem_neumannSubblockCeXset_iff j).mp hj with rfl | rfl | rfl <;> norm_num
  have hinv : G⁻¹ = Ginv := Matrix.inv_eq_right_inv hmul
  have hdet_unit : IsUnit G.det := by
    refine IsUnit.of_mul_eq_one Ginv.det ?_
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hinj : Function.Injective X.mulVec := by
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence
      neumannSubblockCe_isUnitColumnDictionary ?_
    have hcard : neumannSubblockCeXset.card - 1 = 2 := by
      rw [neumannSubblockCeXset_def]; decide
    rw [hcard]
    have hle := cumulativeCoherence_mono neumannSubblockCeDict (m₁ := 2) (m₂ := 3)
      (by decide) (by decide)
    linarith [neumannSubblockCe_cumulativeCoherence.2.1]
  exact ⟨hmul, hinv, hdet_unit, hinj⟩

/-- Counterexample to `appendix.tex:114`, item `2).`: on `neumannSubblockCeDict` with
$k = 2$, $X_{\mathrm{set}} = \{0, 1, 2\}$, $P = \{0, 1\}$, and $l = \min(|P|, k - 1) = 1$,
$\mu_1(1) + \mu_1(3) = 57 / 81 < 1$, yet
$1 / (1 - \mu_1(1)) = 81 / 62 < 6561 / 4300 = \|((X^\top X)^{-1})_{P, :}\|_1$. -/
theorem neumannSubblockCe_subblock_norm_gt :
    let hP : neumannSubblockCeP ⊆ neumannSubblockCeXset := by
      rw [neumannSubblockCeP_def, neumannSubblockCeXset_def]; decide
    let X := submatrixCols neumannSubblockCeDict neumannSubblockCeXset
    let GinvSub : Matrix neumannSubblockCeP neumannSubblockCeXset ℝ :=
      ((Xᵀ * X)⁻¹).submatrix (fun i : neumannSubblockCeP ↦ ⟨i.1, hP i.2⟩) id
    let l := min neumannSubblockCeP.card (2 - 1)
    l = 1 ∧
      1 / (1 - cumulativeCoherence neumannSubblockCeDict l) = 81 / 62 ∧
      GinvSub.l1OpNorm = 6561 / 4300 ∧
      1 / (1 - cumulativeCoherence neumannSubblockCeDict l) < GinvSub.l1OpNorm := by
  intro hP X GinvSub l
  have hl : l = 1 := by simp only [l, neumannSubblockCeP_def]; decide
  have hlhs : 1 / (1 - cumulativeCoherence neumannSubblockCeDict l) = 81 / 62 := by
    rw [hl, neumannSubblockCe_cumulativeCoherence.1]; norm_num
  have hinv_eq := neumannSubblockCe_gram_inv.2.1
  have hentry : ∀ (i : neumannSubblockCeP) (j : neumannSubblockCeXset),
      GinvSub i j = if i.1 = j.1 then 5022 / 4300 else 1539 / 4300 := by
    intro i j
    simp only [GinvSub, Matrix.submatrix_apply, id_eq]
    rw [hinv_eq]
    simp only [Matrix.of_apply, Subtype.ext_iff]
  have hcol_sum : ∀ j : neumannSubblockCeXset,
      ∑ i : neumannSubblockCeP, |GinvSub i j| =
        if j.1 ∈ neumannSubblockCeP then 6561 / 4300 else 3078 / 4300 := by
    intro ⟨j, hj⟩
    have h1 : (∑ i : neumannSubblockCeP, |GinvSub i ⟨j, hj⟩|) =
        ∑ i ∈ neumannSubblockCeP, |if i = j then (5022 : ℝ) / 4300 else 1539 / 4300| := by
      trans ∑ i : neumannSubblockCeP, |if i.1 = j then (5022 : ℝ) / 4300 else 1539 / 4300|
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hentry i ⟨j, hj⟩]
      · exact Finset.sum_coe_sort neumannSubblockCeP
          (fun i ↦ |if i = j then (5022 : ℝ) / 4300 else 1539 / 4300|)
    change (∑ i : neumannSubblockCeP, |GinvSub i ⟨j, hj⟩|) =
      if j ∈ neumannSubblockCeP then 6561 / 4300 else 3078 / 4300
    rw [h1, neumannSubblockCeP_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    rcases (mem_neumannSubblockCeXset_iff j).mp hj with rfl | rfl | rfl <;> norm_num
  have hnorm_ge : 6561 / 4300 ≤ GinvSub.l1OpNorm := by
    have h0mem : (0 : Fin 4) ∈ neumannSubblockCeXset := by simp
    have h0P : (0 : Fin 4) ∈ neumannSubblockCeP := by simp
    have hcol0 := sum_abs_le_l1OpNorm GinvSub ⟨0, h0mem⟩
    rw [hcol_sum ⟨0, h0mem⟩] at hcol0
    simpa [h0P] using hcol0
  have hnorm_le : GinvSub.l1OpNorm ≤ 6561 / 4300 := by
    refine (l1OpNorm_le_iff GinvSub (by norm_num)).mpr fun j ↦ ?_
    rw [hcol_sum j]; split_ifs <;> norm_num
  have hnorm_eq : GinvSub.l1OpNorm = 6561 / 4300 := le_antisymm hnorm_le hnorm_ge
  have hlt : 1 / (1 - cumulativeCoherence neumannSubblockCeDict l) < GinvSub.l1OpNorm := by
    rw [hlhs, hnorm_eq]; norm_num
  exact ⟨hl, hlhs, hnorm_eq, hlt⟩

end Papers.arxiv_2404_00146
