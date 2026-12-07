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

/-!
# Weak Exact Recovery Condition and Cumulative Coherence Bounds for BSR

This module formalizes the weak exact recovery theory for Blocked Successive Regression (BSR)
and Orthogonal Matching Pursuit through Successive Regression (OMP-SR) under standard Lean
axioms:

- Single-step and multi-step weak exact recovery from the weak greedy choice ratio condition
  $\rho(\boldsymbol{r}) < 1$, showing that every active greedy block selection of size $c \ge 1$
  picks at least one new optimal atom and therefore recovers any $k$-sparse signal within at most
  $k$ iterations.
- Pseudoinverse subblock $\ell_1$ sufficient condition: whenever
  $\max_{\boldsymbol{\psi} \in \Psi_{\bar{J}}} \|(X^+)_{\Pi, :} \boldsymbol{\psi}\|_1 < 1$
  for $X = [\Phi_{\mathrm{opt}} \mid \Psi_J]$ and $\Pi = \Lambda_{\mathrm{opt}} \setminus \Gamma$,
  the subspace least-squares residual $\boldsymbol{r}$ satisfies $\rho(\boldsymbol{r}) < 1$.
- Direct proof of the cumulative coherence bound
  $\max_{\boldsymbol{\psi} \in \Psi_{\bar{J}}} \|(X^+)_{\Pi, :} \boldsymbol{\psi}\|_1 < 1$
  from $\mu_1(l) + \mu_1(n) < 1$ where $n = |X|$ and $l = \min(|\Pi|, k - 1)$, established via
  normal-equation diagonal dominance and subset maximization across all cardinalities of $\Pi$.
- Combined cumulative coherence condition
  $\mu_1(l) + \mu_1(n) < 1 \implies \rho(\boldsymbol{r}) < 1$ and single-atom ($c = 1$) exact
  recovery corollaries under cumulative coherence $\mu_1(k - 1) + \mu_1(k) < 1$ and mutual
  coherence $(2k - 1)\mu < 1$.

## Main declarations

- `Papers.arxiv_2404_00146.maxAbsCorr_pos_of_residual_ne_zero`
- `Papers.arxiv_2404_00146.weakGreedyRatio_lt_one_imp_selects_optimal`
- `Papers.arxiv_2404_00146.bsr_weak_exact_recovery`
- `Papers.arxiv_2404_00146.bsr_weak_exact_recovery_of_card_mul_le`
- `Papers.arxiv_2404_00146.pinvSubblockColL1`
- `Papers.arxiv_2404_00146.pinvRowBlock`
- `Papers.arxiv_2404_00146.weakGreedyRatio_le_l1OpNorm_pinvRowBlock`
- `Papers.arxiv_2404_00146.weakGreedyRatio_lt_one_of_pinv_l1_lt_one`
- `Papers.arxiv_2404_00146.mulVec_submatrixCols_injective_of_cumulativeCoherence`
- `Papers.arxiv_2404_00146.pinvSubblockColL1_lt_one_of_cumulativeCoherence`
- `Papers.arxiv_2404_00146.l1OpNorm_pinvRowBlock_lt_one_of_cumulativeCoherence`
- `Papers.arxiv_2404_00146.weakGreedyRatio_lt_one_of_cumulativeCoherence`
- `Papers.arxiv_2404_00146.bsr_weak_coherence_recovery_c_one_of_cumulativeCoherence`
- `Papers.arxiv_2404_00146.bsr_weak_coherence_recovery_c_one_of_mutualCoherence`

## Source correspondence

- Section 3.1.1 (`shorttheory.tex`, `thm:weak`, `eq:rho-bsr`, `eq:lm-rho`, `eq:lm-mu`,
  `eq:mu1-sum`) and Appendices B–D (`appendix.tex`).

## Formalization Notes

In Appendix D (`appendix.tex`), the intermediate Neumann-series subblock inequality
$\|((X^\top X)^{-1})_{\Pi, :}\|_1 \le (1 - \mu_1(l))^{-1}$ does not hold in general; Lemma
`eq:lm-mu` itself remains valid without modification and is proved directly here via normal
equations and extremal $k$-subset partitioning.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 1: Residual Orthogonality and Correlation Helpers -/

/-- Over an empty index set, the maximum absolute correlation vanishes. -/
@[simp]
theorem maxAbsCorr_empty {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    maxAbsCorr Φ ∅ r = 0 := by
  refine le_antisymm ?_ (maxAbsCorr_nonneg Φ ∅ r)
  rw [maxAbsCorr_le_iff Φ ∅ r le_rfl]
  exact fun _ hj ↦ absurd hj (Finset.notMem_empty _)

/-- Strict upper-bound characterization for `maxAbsCorr` when the bound is positive. -/
theorem maxAbsCorr_lt_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) {C : ℝ} (hC : 0 < C) :
    maxAbsCorr Φ S r < C ↔ ∀ j ∈ S, |⟪Φ.colEuclidean j, r⟫_ℝ| < C := by
  refine ⟨fun h j hj ↦ (abs_inner_le_maxAbsCorr Φ r hj).trans_lt h, fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using hC
  · obtain ⟨j₀, hj₀, heq⟩ := exists_mem_maxAbsCorr_eq Φ hSne r
    exact heq ▸ h j₀ hj₀

/-- Removing atoms orthogonal to $\boldsymbol{r}$ leaves `maxAbsCorr` unchanged. -/
theorem maxAbsCorr_sdiff_eq_of_ortho {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ : Finset (Fin d)} {r : EuclideanSpace ℝ (Fin N)}
    (horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0) (S : Finset (Fin d)) :
    maxAbsCorr Φ (S \ Γ) r = maxAbsCorr Φ S r := by
  refine le_antisymm (maxAbsCorr_mono Φ Finset.sdiff_subset r) ?_
  rw [maxAbsCorr_le_iff Φ S r (maxAbsCorr_nonneg Φ (S \ Γ) r)]
  intro j hj
  by_cases hjΓ : j ∈ Γ
  · rw [horth j hjΓ, abs_zero]
    exact maxAbsCorr_nonneg Φ (S \ Γ) r
  · exact abs_inner_le_maxAbsCorr Φ r (Finset.mem_sdiff.mpr ⟨hj, hjΓ⟩)

/-- If the support of $\boldsymbol{x}$ is contained in $\Gamma$, the subspace least-squares
residual for $\boldsymbol{y} = \Phi \boldsymbol{x}$ on $\Gamma$ vanishes. -/
theorem sub_pinvLeastSquares_eq_zero_of_signalSupport_subset {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin N)} {Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Γ) :
    y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y) = 0 := by
  have hy_sub : (submatrixCols Φ Γ).toEuclideanLin (restrictTo Γ x) = y := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hx, hy]
  have hle := pinvLeastSquares_isSubspaceLeastSquares Φ Γ y (restrictTo Γ x)
  rw [hy_sub, sub_self, norm_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- When the least-squares residual on $\Gamma$ vanishes and $\Phi_{\Gamma \cup \mathrm{supp}(x)}$
has full column rank, the zero-extended least-squares estimate equals $\boldsymbol{x}$ and
$\mathrm{supp}(\boldsymbol{x}) \subseteq \Gamma$. -/
theorem piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin N)} {Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x)
    (hr : y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y) = 0)
    (hinj : Function.Injective (submatrixCols Φ (Γ ∪ signalSupport x)).mulVec) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ))
        (pinvLeastSquares Φ Γ y) = x ∧
      signalSupport x ⊆ Γ := by
  let S := Γ ∪ signalSupport x
  let xhat :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ))
      (pinvLeastSquares Φ Γ y)
  have hxhat_supp : signalSupport xhat ⊆ S :=
    (signalSupport_piLpExtendByZero_subset Γ _).trans Finset.subset_union_left
  have hx_supp : signalSupport x ⊆ S := Finset.subset_union_right
  have hxhat_eq_y : Φ.toEuclideanLin xhat = y := by
    rw [toEuclideanLin_piLpExtendByZero]
    exact (sub_eq_zero.mp hr).symm
  have hlin :
      (submatrixCols Φ S).toEuclideanLin (restrictTo S xhat) =
        (submatrixCols Φ S).toEuclideanLin (restrictTo S x) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hxhat_supp,
      ← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hx_supp,
      hxhat_eq_y, hy]
  have hrest_lp : (restrictTo S xhat).ofLp = (restrictTo S x).ofLp :=
    hinj (congr_arg WithLp.ofLp hlin)
  have hrest : restrictTo S xhat = restrictTo S x := by
    ext j
    exact congr_fun hrest_lp j
  have heq : xhat = x := by
    rw [← piLpExtendByZero_restrictTo_of_subset hxhat_supp,
      ← piLpExtendByZero_restrictTo_of_subset hx_supp, hrest]
  refine ⟨heq, fun j hj ↦ ?_⟩
  exact signalSupport_piLpExtendByZero_subset Γ _
    (mem_signalSupport_iff.mpr (heq.symm ▸ mem_signalSupport_iff.mp hj))

/-- Any nonzero subspace least-squares residual $\boldsymbol{r}$ for $\boldsymbol{y} =
\Phi \boldsymbol{x}$ with $\mathrm{supp}(\boldsymbol{x}) \subseteq \Lambda_{\mathrm{opt}}$ has
strictly positive correlation with $\Lambda_{\mathrm{opt}} \setminus \Gamma$ (and hence with
$\Lambda_{\mathrm{opt}}$). -/
theorem maxAbsCorr_pos_of_residual_ne_zero {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    {Λopt Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hr_eq : r = y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y))
    (hr_ne : r ≠ 0) :
    (Λopt \ Γ).Nonempty ∧ 0 < maxAbsCorr Φ (Λopt \ Γ) r ∧ 0 < maxAbsCorr Φ Λopt r := by
  have horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0 := by
    intro j hj; rw [hr_eq]
    exact inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ y hj
  have horth_sub : ⟪(submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y), r⟫_ℝ = 0 := by
    rw [hr_eq]
    exact inner_toEuclideanLin_sub_pinvLeastSquares_eq_zero Φ Γ y (pinvLeastSquares Φ Γ y)
  have hyr : ⟪y, r⟫_ℝ = ∑ j ∈ Λopt \ Γ, x j * ⟪Φ.colEuclidean j, r⟫_ℝ := by
    rw [hy, toEuclideanLin_eq_sum_smul_colEuclidean, sum_inner]
    simp_rw [real_inner_smul_left]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    by_cases hjΓ : j ∈ Γ
    · rw [horth j hjΓ, mul_zero]
    · have hjΛ : j ∉ Λopt := fun h ↦ hj (Finset.mem_sdiff.mpr ⟨h, hjΓ⟩)
      have hxj : x j = 0 := by
        by_contra hne; exact hjΛ (hx (mem_signalSupport_iff.mpr hne))
      rw [hxj, zero_mul]
  have hr_pos : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.mpr hr_ne
  have hrr : ⟪r, r⟫_ℝ = ∑ j ∈ Λopt \ Γ, x j * ⟪Φ.colEuclidean j, r⟫_ℝ := by
    nth_rw 1 [hr_eq]
    rw [inner_sub_left, horth_sub, sub_zero, hyr]
  have hex : ∃ j ∈ Λopt \ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hsum : ∑ j ∈ Λopt \ Γ, x j * ⟪Φ.colEuclidean j, r⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, mul_zero]
    linarith
  obtain ⟨j₀, hj₀, hj₀_ne⟩ := hex
  have hpos_sdiff : 0 < maxAbsCorr Φ (Λopt \ Γ) r :=
    (abs_pos.mpr hj₀_ne).trans_le (abs_inner_le_maxAbsCorr Φ r hj₀)
  refine ⟨⟨j₀, hj₀⟩, hpos_sdiff, ?_⟩
  rwa [← maxAbsCorr_sdiff_eq_of_ortho horth Λopt]

/-! ### Section 2: Single-Step and Multi-Step Weak Exact Recovery -/

/-- Single-step weak greedy selection: if $\boldsymbol{r}$ is orthogonal to $\Gamma$, has positive
correlation with $\Lambda_{\mathrm{opt}}$, and satisfies $\rho(\boldsymbol{r}) < 1$, then any
maximizing $c$-block $\Omega \subseteq \mathcal{J} \setminus \Gamma$ ($c \ge 1$) contains at least
one unselected optimal atom from $\Lambda_{\mathrm{opt}} \setminus \Gamma$. -/
theorem weakGreedyRatio_lt_one_imp_selects_optimal {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt Γ Ω : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)}
    (hc : 1 ≤ c) (horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0)
    (hpos : 0 < maxAbsCorr Φ Λopt r) (hrho : weakGreedyRatio Φ Λopt r < 1)
    (hΩsub : Ω ⊆ Finset.univ \ Γ) (hΩcard : Ω.card = c)
    (hΩmax : ∀ Ω' ⊆ Finset.univ \ Γ, Ω'.card = c →
      blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r) :
    (Ω ∩ (Λopt \ Γ)).Nonempty := by
  have hsdiff_eq : maxAbsCorr Φ (Λopt \ Γ) r = maxAbsCorr Φ Λopt r :=
    maxAbsCorr_sdiff_eq_of_ortho horth Λopt
  have hsdiff_pos : 0 < maxAbsCorr Φ (Λopt \ Γ) r := hsdiff_eq.symm ▸ hpos
  have hsdiff_ne : (Λopt \ Γ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, maxAbsCorr_empty] at hsdiff_pos
    exact lt_irrefl 0 hsdiff_pos
  obtain ⟨jstar, hjstar, hjstar_eq⟩ := exists_mem_maxAbsCorr_eq Φ hsdiff_ne r
  have hpsi_lt : maxAbsCorr Φ (Finset.univ \ Λopt) r < |⟪Φ.colEuclidean jstar, r⟫_ℝ| := by
    rw [hjstar_eq.trans hsdiff_eq]
    exact (weakGreedyRatio_lt_one_iff Φ Λopt r hpos).mp hrho
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj
  have hΩ_psi : Ω ⊆ Finset.univ \ Λopt := by
    intro q hq
    have hq_notΓ : q ∉ Γ := (Finset.mem_sdiff.mp (hΩsub hq)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, fun hqΛ ↦ ?_⟩
    have hmem : q ∈ Ω ∩ (Λopt \ Γ) :=
      Finset.mem_inter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨hqΛ, hq_notΓ⟩⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty q hmem
  have hjstar_notΩ : jstar ∉ Ω := fun hmem ↦
    (Finset.mem_sdiff.mp (hΩ_psi hmem)).2 (Finset.mem_sdiff.mp hjstar).1
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Ω.card)
  let Ω' : Finset (Fin d) := insert jstar (Ω.erase q₀)
  have hjstar_not_erase : jstar ∉ Ω.erase q₀ :=
    fun h ↦ hjstar_notΩ (Finset.erase_subset q₀ Ω h)
  have hΩ'sub : Ω' ⊆ Finset.univ \ Γ :=
    Finset.insert_subset
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ jstar, (Finset.mem_sdiff.mp hjstar).2⟩)
      ((Finset.erase_subset q₀ Ω).trans hΩsub)
  have hΩ'card : Ω'.card = c := by
    rw [Finset.card_insert_of_notMem hjstar_not_erase, Finset.card_erase_of_mem hq₀, hΩcard]
    omega
  have hq₀_lt : |⟪Φ.colEuclidean q₀, r⟫_ℝ| < |⟪Φ.colEuclidean jstar, r⟫_ℝ| :=
    (abs_inner_le_maxAbsCorr Φ r (hΩ_psi hq₀)).trans_lt hpsi_lt
  have hsq_lt : ⟪Φ.colEuclidean q₀, r⟫_ℝ ^ 2 < ⟪Φ.colEuclidean jstar, r⟫_ℝ ^ 2 := by
    rw [← sq_abs ⟪Φ.colEuclidean q₀, r⟫_ℝ, ← sq_abs ⟪Φ.colEuclidean jstar, r⟫_ℝ]
    nlinarith [abs_nonneg ⟪Φ.colEuclidean q₀, r⟫_ℝ, abs_nonneg ⟪Φ.colEuclidean jstar, r⟫_ℝ]
  have hsum_lt :
      ∑ i ∈ Ω, ⟪Φ.colEuclidean i, r⟫_ℝ ^ 2 < ∑ i ∈ Ω', ⟪Φ.colEuclidean i, r⟫_ℝ ^ 2 := by
    rw [← Finset.add_sum_erase Ω _ hq₀, Finset.sum_insert hjstar_not_erase]; linarith
  exact not_le_of_gt ((blockCorrNorm_lt_blockCorrNorm_iff Φ Ω Ω' r).mpr hsum_lt)
    (hΩmax Ω' hΩ'sub hΩ'card)

/-- Existence of a block maximizing `blockCorrNorm` over $\mathcal{J} \setminus \Gamma$ whenever
$|\Gamma| + c \le d$. -/
theorem exists_max_blockCorrNorm {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N))
    (hcard : Γ.card + c ≤ d) :
    ∃ Ω ⊆ Finset.univ \ Γ, Ω.card = c ∧
      ∀ Ω' ⊆ Finset.univ \ Γ, Ω'.card = c → blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r := by
  have hsdiff_card : c ≤ (Finset.univ \ Γ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]; omega
  obtain ⟨Ω₀, hΩ₀sub, hΩ₀card⟩ := Finset.exists_subset_card_eq hsdiff_card
  let Cands := ((Finset.univ \ Γ).powerset).filter fun S ↦ S.card = c
  obtain ⟨Ω, hΩmem, hΩmax⟩ := Cands.exists_max_image (fun S ↦ blockCorrNorm Φ S r)
    ⟨Ω₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΩ₀sub, hΩ₀card⟩⟩
  rcases Finset.mem_filter.mp hΩmem with ⟨hsub, hcardΩ⟩
  exact ⟨Ω, Finset.mem_powerset.mp hsub, hcardΩ, fun Ω' hΩ'sub hΩ'card ↦
    hΩmax Ω' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΩ'sub, hΩ'card⟩)⟩

/-- Multi-step weak exact recovery for BSR: if $\boldsymbol{x}$ is $k$-sparse,
$\boldsymbol{y} = \Phi \boldsymbol{x}$, $c \ge 1$, and $\Gamma_t$ evolves by either preserving the
support when $\boldsymbol{r}_t = 0$ or adjoining a maximizing $c$-block when
$\boldsymbol{r}_t \ne 0$, then $\rho(\boldsymbol{r}_t) < 1$ on all active iterations $t < k$
implies exact signal reconstruction $\boldsymbol{r}_k = 0$ within $k$ iterations (and exact
coefficient/support recovery when $\Phi_{\Gamma_k \cup \mathrm{supp}(x)}$ has full column
rank). -/
theorem bsr_weak_exact_recovery {N d k c : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin N)}
    {Γ : ℕ → Finset (Fin d)}
    (hx : IsSparse k x) (hy : y = Φ.toEuclideanLin x) (hc : 1 ≤ c)
    (hstep : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      (r = 0 ∧ Γ t ⊆ Γ (t + 1)) ∨
        ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = c ∧ Γ (t + 1) = Γ t ∪ Ω ∧
          ∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = c →
            blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r)
    (hrho : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      r ≠ 0 → weakGreedyRatio Φ (signalSupport x) r < 1) :
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      (Function.Injective (submatrixCols Φ (Γ k ∪ signalSupport x)).mulVec →
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
            (pinvLeastSquares Φ (Γ k) y) = x ∧
          signalSupport x ⊆ Γ k) := by
  let Λopt := signalSupport x
  let r : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
  have hmono_Γ : ∀ t < k, Γ t ⊆ Γ (t + 1) := by
    intro t ht
    rcases hstep t ht with ⟨_, hsub⟩ | ⟨Ω, _, _, heq, _⟩
    · exact hsub
    · exact heq ▸ Finset.subset_union_left
  have hzero_pres : ∀ t < k, r t = 0 → r (t + 1) = 0 := by
    intro t ht hrt
    have hant := norm_sub_pinvLeastSquares_antitone Φ (hmono_Γ t ht) y
    change ‖r (t + 1)‖ ≤ ‖r t‖ at hant
    rw [hrt, norm_zero] at hant
    exact norm_le_zero_iff.mp hant
  have hprogress : ∀ t ≤ k, r t = 0 ∨ (Λopt \ Γ t).card + t ≤ (Λopt \ Γ 0).card := by
    intro t ht
    induction t with
    | zero => exact Or.inr (by omega)
    | succ t ih =>
      have htk : t < k := Nat.lt_of_succ_le ht
      rcases ih (Nat.le_of_lt htk) with hrt0 | hcard_t
      · exact Or.inl (hzero_pres t htk hrt0)
      · by_cases hrt : r t = 0
        · exact Or.inl (hzero_pres t htk hrt)
        · rcases hstep t htk with ⟨hrt0, _⟩ | ⟨Ω, hΩsub, hΩcard, hΓeq, hΩmax⟩
          · exact absurd hrt0 hrt
          · have horth : ∀ j ∈ Γ t, ⟪Φ.colEuclidean j, r t⟫_ℝ = 0 :=
              fun j hj ↦ inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ (Γ t) y hj
            have hpos : 0 < maxAbsCorr Φ Λopt (r t) :=
              (maxAbsCorr_pos_of_residual_ne_zero hy Finset.Subset.rfl rfl hrt).2.2
            obtain ⟨j₀, hj₀⟩ := weakGreedyRatio_lt_one_imp_selects_optimal hc horth hpos
              (hrho t htk hrt) hΩsub hΩcard hΩmax
            rcases Finset.mem_inter.mp hj₀ with ⟨hj₀Ω, hj₀sdiff⟩
            have hsdiff_sub : Λopt \ Γ (t + 1) ⊆ (Λopt \ Γ t).erase j₀ := by
              intro i hi; rw [hΓeq] at hi
              rcases Finset.mem_sdiff.mp hi with ⟨hiΛ, hi_not_union⟩
              exact Finset.mem_erase.mpr
                ⟨fun heq ↦ hi_not_union (Finset.mem_union_right _ (heq ▸ hj₀Ω)),
                 Finset.mem_sdiff.mpr ⟨hiΛ, fun h ↦ hi_not_union (Finset.mem_union_left _ h)⟩⟩
            have hlt : (Λopt \ Γ (t + 1)).card < (Λopt \ Γ t).card := by
              have hle := Finset.card_le_card hsdiff_sub
              rw [Finset.card_erase_of_mem hj₀sdiff] at hle
              have hpos_card : 1 ≤ (Λopt \ Γ t).card := Finset.card_pos.mpr ⟨j₀, hj₀sdiff⟩
              omega
            exact Or.inr (by omega)
  have hrk : r k = 0 := by
    rcases hprogress k le_rfl with hrk0 | hcard_k
    · exact hrk0
    · have hle_k : (Λopt \ Γ 0).card ≤ k := by
        have hsub : (Λopt \ Γ 0).card ≤ Λopt.card := Finset.card_le_card Finset.sdiff_subset
        rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx
        exact hsub.trans hx
      have hempty : (Λopt \ Γ k).card = 0 := by omega
      exact sub_pinvLeastSquares_eq_zero_of_signalSupport_subset hy
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hempty))
  exact ⟨hrk, fun hinj ↦
    piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero hy hrk hinj⟩

/-- Under $k \cdot c \le d$ and $\Gamma_0 = \emptyset$, any BSR trajectory adding at most $c$
atoms per step automatically satisfies $|\Gamma_t| + c \le d$ for all $t < k$. -/
theorem card_add_le_of_bsr_steps {d k c : ℕ} {Γ : ℕ → Finset (Fin d)}
    (hΓ0 : Γ 0 = ∅) (hkc : k * c ≤ d)
    (hcard_step : ∀ t < k, (Γ (t + 1)).card ≤ (Γ t).card + c) :
    ∀ t < k, (Γ t).card + c ≤ d := by
  have hle : ∀ t ≤ k, (Γ t).card ≤ t * c := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      have htk : t < k := Nat.lt_of_succ_le ht
      calc
        (Γ (t + 1)).card ≤ (Γ t).card + c := hcard_step t htk
        _ ≤ t * c + c := Nat.add_le_add_right (ih (Nat.le_of_lt htk)) c
        _ = (t + 1) * c := by ring
  intro t ht
  calc
    (Γ t).card + c ≤ t * c + c := Nat.add_le_add_right (hle t (Nat.le_of_lt ht)) c
    _ = (t + 1) * c := by ring
    _ ≤ d := (Nat.mul_le_mul_right c (Nat.succ_le_of_lt ht)).trans hkc

/-- Multi-step weak exact recovery under $k \cdot c \le d$ and $\Gamma_0 = \emptyset$,
discharging the step-wise cardinality condition $|\Gamma_t| + c \le d$ automatically. -/
theorem bsr_weak_exact_recovery_of_card_mul_le {N d k c : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin N)}
    {Γ : ℕ → Finset (Fin d)}
    (hx : IsSparse k x) (hy : y = Φ.toEuclideanLin x) (hc : 1 ≤ c)
    (hΓ0 : Γ 0 = ∅) (hkc : k * c ≤ d)
    (hstep : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      (r = 0 ∧ Γ (t + 1) = Γ t) ∨
        ((Γ t).card + c ≤ d →
          ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = c ∧ Γ (t + 1) = Γ t ∪ Ω ∧
            ∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = c →
              blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r))
    (hrho : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      r ≠ 0 → weakGreedyRatio Φ (signalSupport x) r < 1) :
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      (Function.Injective (submatrixCols Φ (Γ k ∪ signalSupport x)).mulVec →
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
            (pinvLeastSquares Φ (Γ k) y) = x ∧
          signalSupport x ⊆ Γ k) := by
  have hle : ∀ t ≤ k, (Γ t).card ≤ t * c := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      have htk : t < k := Nat.lt_of_succ_le ht
      have hct : (Γ t).card ≤ t * c := ih (Nat.le_of_lt htk)
      have hcd : (Γ t).card + c ≤ d := calc
        (Γ t).card + c ≤ t * c + c := Nat.add_le_add_right hct c
        _ = (t + 1) * c := by ring
        _ ≤ d := (Nat.mul_le_mul_right c (Nat.succ_le_of_lt htk)).trans hkc
      rcases hstep t htk with ⟨_, heq⟩ | hact
      · rw [heq]; nlinarith
      · obtain ⟨Ω, _, hΩc, heq, _⟩ := hact hcd
        calc
          (Γ (t + 1)).card ≤ (Γ t).card + Ω.card := heq ▸ Finset.card_union_le (Γ t) Ω
          _ ≤ t * c + c := by rw [hΩc]; exact Nat.add_le_add_right hct c
          _ = (t + 1) * c := by ring
  refine bsr_weak_exact_recovery hx hy hc (fun t htk ↦ ?_) hrho
  rcases hstep t htk with ⟨hr0, heq⟩ | hact
  · exact Or.inl ⟨hr0, heq ▸ Finset.Subset.rfl⟩
  · refine Or.inr (hact ?_)
    calc
      (Γ t).card + c ≤ t * c + c := Nat.add_le_add_right (hle t (Nat.le_of_lt htk)) c
      _ = (t + 1) * c := by ring
      _ ≤ d := (Nat.mul_le_mul_right c (Nat.succ_le_of_lt htk)).trans hkc

/-! ### Section 3: Pseudoinverse Subblock $\ell_1$ Condition -/

/-- The $\ell_1$ norm $\|(X^+)_{\Pi, :} \boldsymbol{\varphi}_j\|_1$ of the $P$-indexed rows of
$X^+ \boldsymbol{\varphi}_j$, where $X = \Phi_{X_{\mathrm{set}}}$. -/
noncomputable def pinvSubblockColL1 {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (j : Fin d) : ℝ :=
  ∑ i : Xset, if i.1 ∈ P then |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) i| else 0

/-- Definitional formula for `pinvSubblockColL1`. -/
theorem pinvSubblockColL1_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (j : Fin d) :
    pinvSubblockColL1 Φ Xset P j =
      ∑ i : Xset, if i.1 ∈ P then |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) i| else 0 := by
  rfl

/-- Nonnegativity of `pinvSubblockColL1`. -/
theorem pinvSubblockColL1_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (j : Fin d) :
    0 ≤ pinvSubblockColL1 Φ Xset P j := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- Over an empty row block $P = \emptyset$, `pinvSubblockColL1` vanishes. -/
@[simp]
theorem pinvSubblockColL1_empty_right {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset : Finset (Fin d)) (j : Fin d) :
    pinvSubblockColL1 Φ Xset ∅ j = 0 := by
  simp [pinvSubblockColL1]

/-- Over an empty column set $X_{\mathrm{set}} = \emptyset$, `pinvSubblockColL1` vanishes. -/
@[simp]
theorem pinvSubblockColL1_empty_left {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (P : Finset (Fin d)) (j : Fin d) :
    pinvSubblockColL1 Φ ∅ P j = 0 := by
  simp [pinvSubblockColL1]

/-- Subtype sum formula for `pinvSubblockColL1` when $P \subseteq X_{\mathrm{set}}$. -/
theorem pinvSubblockColL1_eq_sum_subtype {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Xset P : Finset (Fin d)} (hP : P ⊆ Xset) (j : Fin d) :
    pinvSubblockColL1 Φ Xset P j =
      ∑ i : P, |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) ⟨i.1, hP i.2⟩| := by
  classical
  let f : P ↪ Xset := ⟨fun i ↦ ⟨i.1, hP i.2⟩, by
    intro a b hab
    exact Subtype.ext (congr_arg (Subtype.val : Xset → Fin d) hab)⟩
  rw [pinvSubblockColL1_def]
  symm
  calc
    ∑ i : P, |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) (f i)|
      = ∑ x ∈ Finset.univ.map f, |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) x| :=
        (Finset.sum_map Finset.univ f
          (fun x ↦ |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) x|)).symm
    _ = ∑ x : Xset, if x ∈ Finset.univ.map f then
          |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) x| else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext x; simp
    _ = ∑ x : Xset, if x.1 ∈ P then
          |((submatrixCols Φ Xset).pinv *ᵥ Φ.col j) x| else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hiff : x ∈ Finset.univ.map f ↔ x.1 ∈ P := by
          refine ⟨fun h ↦ ?_, fun hxP ↦ ?_⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h; exact i.2
          · exact Finset.mem_map.mpr ⟨⟨x.1, hxP⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        simp only [hiff]

/-- The row subblock $(X^+)_{P, :} \in \mathbb{R}^{P \times N}$ of the Moore–Penrose
pseudoinverse $X^+ = (\Phi_{X_{\mathrm{set}}})^+$ for $P \subseteq X_{\mathrm{set}}$. -/
noncomputable def pinvRowBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (hP : P ⊆ Xset) : Matrix P (Fin N) ℝ :=
  (submatrixCols Φ Xset).pinv.submatrix (fun i : P ↦ ⟨i.1, hP i.2⟩) id

/-- Definitional formula for `pinvRowBlock`. -/
theorem pinvRowBlock_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (hP : P ⊆ Xset) :
    pinvRowBlock Φ Xset P hP =
      (submatrixCols Φ Xset).pinv.submatrix (fun i : P ↦ ⟨i.1, hP i.2⟩) id := by
  rfl

/-- Entrywise evaluation of `pinvRowBlock`. -/
@[simp, grind =]
theorem pinvRowBlock_apply {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Xset P : Finset (Fin d)) (hP : P ⊆ Xset) (i : P) (k : Fin N) :
    pinvRowBlock Φ Xset P hP i k = (submatrixCols Φ Xset).pinv ⟨i.1, hP i.2⟩ k := by
  rfl

/-- Every column sum of $(X^+)_{P, :} \Phi_{J_{\mathrm{bar}}}$ equals `pinvSubblockColL1`. -/
theorem sum_abs_pinvRowBlock_mul_submatrixCols {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Xset P : Finset (Fin d)} (hP : P ⊆ Xset) (Jbar : Finset (Fin d)) (j : Jbar) :
    ∑ i : P, |(pinvRowBlock Φ Xset P hP * submatrixCols Φ Jbar) i j| =
      pinvSubblockColL1 Φ Xset P j.1 := by
  rw [pinvSubblockColL1_eq_sum_subtype Φ hP j.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Upper-bound characterization of $\|(X^+)_{P, :} \Phi_{J_{\mathrm{bar}}}\|_1$ in terms of
`pinvSubblockColL1`. -/
theorem l1OpNorm_pinvRowBlock_mul_le_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Xset P : Finset (Fin d)} (hP : P ⊆ Xset) (Jbar : Finset (Fin d))
    {C : ℝ} (hC : 0 ≤ C) :
    (pinvRowBlock Φ Xset P hP * submatrixCols Φ Jbar).l1OpNorm ≤ C ↔
      ∀ j ∈ Jbar, pinvSubblockColL1 Φ Xset P j ≤ C := by
  rw [l1OpNorm_le_iff _ hC]
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · rw [← sum_abs_pinvRowBlock_mul_submatrixCols Φ hP Jbar ⟨j, hj⟩]; exact h ⟨j, hj⟩
  · rw [sum_abs_pinvRowBlock_mul_submatrixCols Φ hP Jbar j]; exact h j.1 j.2

/-- Strict `< 1` characterization of $\|(X^+)_{P, :} \Phi_{J_{\mathrm{bar}}}\|_1$ in terms of
`pinvSubblockColL1`. -/
theorem l1OpNorm_pinvRowBlock_mul_lt_one_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Xset P : Finset (Fin d)} (hP : P ⊆ Xset) (Jbar : Finset (Fin d)) :
    (pinvRowBlock Φ Xset P hP * submatrixCols Φ Jbar).l1OpNorm < 1 ↔
      ∀ j ∈ Jbar, pinvSubblockColL1 Φ Xset P j < 1 := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · rw [← sum_abs_pinvRowBlock_mul_submatrixCols Φ hP Jbar ⟨j, hj⟩]
    exact (sum_abs_le_l1OpNorm _ ⟨j, hj⟩).trans_lt h
  · rcases Jbar.eq_empty_or_nonempty with rfl | hJne
    · have hle0 :
          (pinvRowBlock Φ Xset P hP * submatrixCols Φ (∅ : Finset (Fin d))).l1OpNorm ≤ 0 := by
        rw [l1OpNorm_pinvRowBlock_mul_le_iff Φ hP ∅ le_rfl]
        exact fun j hj ↦ absurd hj (Finset.notMem_empty j)
      linarith
    · obtain ⟨j₀, hj₀, hmax⟩ := Jbar.exists_max_image (fun j ↦ pinvSubblockColL1 Φ Xset P j) hJne
      have hle :
          (pinvRowBlock Φ Xset P hP * submatrixCols Φ Jbar).l1OpNorm ≤
            pinvSubblockColL1 Φ Xset P j₀ :=
        (l1OpNorm_pinvRowBlock_mul_le_iff Φ hP Jbar
          (pinvSubblockColL1_nonneg Φ Xset P j₀)).mpr hmax
      exact hle.trans_lt (h j₀ hj₀)

/-- Any residual $\boldsymbol{r} = \boldsymbol{y} - \Phi_\Gamma \boldsymbol{s}$ with
$\boldsymbol{y} = \Phi \boldsymbol{x}$ and $\mathrm{supp}(\boldsymbol{x}) \subseteq
\Lambda_{\mathrm{opt}}$ lies in $\mathrm{range}(X)$ for $X = \Phi_{\Lambda_{\mathrm{opt}} \cup
\Gamma}$, and therefore satisfies $X X^+ \boldsymbol{r} = \boldsymbol{r}$ and
$(X^+)^\top X^\top \boldsymbol{r} = \boldsymbol{r}$. -/
theorem mul_pinv_mulVec_residual_eq {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    {Λopt Γ : Finset (Fin d)} {s : EuclideanSpace ℝ Γ}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hr : r = y - (submatrixCols Φ Γ).toEuclideanLin s) :
    let X := submatrixCols Φ (Λopt ∪ Γ)
    (X * X.pinv) *ᵥ r.ofLp = r.ofLp ∧ (X.pinv)ᵀ *ᵥ (Xᵀ *ᵥ r.ofLp) = r.ofLp := by
  intro X
  let Xset := Λopt ∪ Γ
  let sExt := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ)) s
  let w : Xset → ℝ := fun j ↦ x j.1 - sExt j.1
  have hxX : signalSupport x ⊆ Xset := hx.trans Finset.subset_union_left
  have hsX : signalSupport sExt ⊆ Xset :=
    (signalSupport_piLpExtendByZero_subset Γ s).trans Finset.subset_union_right
  have hy_eq :
      Φ.toEuclideanLin x = (submatrixCols Φ Xset).toEuclideanLin (restrictTo Xset x) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hxX]
  have hs_eq :
      (submatrixCols Φ Γ).toEuclideanLin s =
        (submatrixCols Φ Xset).toEuclideanLin (restrictTo Xset sExt) := by
    rw [← toEuclideanLin_piLpExtendByZero Φ Γ s, ← toEuclideanLin_piLpExtendByZero Φ Xset _,
      piLpExtendByZero_restrictTo_of_subset hsX]
  have hr_range : X *ᵥ w = r.ofLp := by
    ext k
    have hrk : r.ofLp k = y.ofLp k - ((submatrixCols Φ Γ).toEuclideanLin s).ofLp k := by
      rw [hr]; rfl
    rw [hrk, hy, hy_eq, hs_eq]
    dsimp only [X, Xset, w]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]
  have hproj : (X * X.pinv) *ᵥ r.ofLp = r.ofLp := by
    rw [← hr_range, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hherm : (X * X.pinv)ᵀ = X * X.pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv X).eq
  refine ⟨hproj, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hherm, hproj]

/-- Full-column-rank normal-projector form $X (X^\top X)^{-1} X^\top \boldsymbol{r} =
\boldsymbol{r}$ for residuals in $\mathrm{range}(X)$. -/
theorem mul_inv_gram_mulVec_residual_eq {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    {Λopt Γ : Finset (Fin d)} {s : EuclideanSpace ℝ Γ}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hr : r = y - (submatrixCols Φ Γ).toEuclideanLin s)
    (hinj : Function.Injective (submatrixCols Φ (Λopt ∪ Γ)).mulVec) :
    let X := submatrixCols Φ (Λopt ∪ Γ)
    (X * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ r.ofLp = r.ofLp := by
  intro X
  have hproj := (mul_pinv_mulVec_residual_eq hy hx hr).1
  have hpinv : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa [X, hpinv, Matrix.mul_assoc] using hproj

/-- Quantitative bound $\rho(\boldsymbol{r}) \le \|(X^+)_{\Pi, :} \Psi_{\bar{J}}\|_1 =
\|\Psi_{\bar{J}}^\top ((X^+)^\top)_\Pi\|_\infty$ for any nonzero subspace least-squares residual
$\boldsymbol{r}$. -/
theorem weakGreedyRatio_le_l1OpNorm_pinvRowBlock {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {y r : EuclideanSpace ℝ (Fin N)} {Λopt Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hr : r = y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y))
    (hr_ne : r ≠ 0) :
    let hP : Λopt \ Γ ⊆ Λopt ∪ Γ := Finset.sdiff_subset.trans Finset.subset_union_left
    let M := pinvRowBlock Φ (Λopt ∪ Γ) (Λopt \ Γ) hP *
      submatrixCols Φ (Finset.univ \ (Λopt ∪ Γ))
    weakGreedyRatio Φ Λopt r ≤ M.l1OpNorm ∧ Mᵀ.linftyOpNorm = M.l1OpNorm := by
  intro hP M
  refine ⟨?_, Matrix.linftyOpNorm_transpose M⟩
  have horth : ∀ j ∈ Γ, ⟪Φ.colEuclidean j, r⟫_ℝ = 0 := by
    intro j hj; rw [hr]; exact inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ y hj
  have hsdiff_psi : Finset.univ \ (Λopt ∪ Γ) = (Finset.univ \ Λopt) \ Γ := by
    ext j; simp
  have hpsi_eq :
      maxAbsCorr Φ (Finset.univ \ Λopt) r = maxAbsCorr Φ (Finset.univ \ (Λopt ∪ Γ)) r := by
    rw [hsdiff_psi, maxAbsCorr_sdiff_eq_of_ortho horth]
  have hopt_eq : maxAbsCorr Φ (Λopt \ Γ) r = maxAbsCorr Φ Λopt r :=
    maxAbsCorr_sdiff_eq_of_ortho horth Λopt
  have hopt_pos : 0 < maxAbsCorr Φ Λopt r :=
    (maxAbsCorr_pos_of_residual_ne_zero hy hx hr hr_ne).2.2
  rw [weakGreedyRatio_def, div_le_iff₀ hopt_pos, hpsi_eq]
  rw [maxAbsCorr_le_iff Φ (Finset.univ \ (Λopt ∪ Γ)) r
    (mul_nonneg M.l1OpNorm_nonneg (le_of_lt hopt_pos))]
  intro j hj
  let Xset := Λopt ∪ Γ
  let P := Λopt \ Γ
  let X := submatrixCols Φ Xset
  have hrep := (mul_pinv_mulVec_residual_eq hy hx hr).2
  have hinner : ⟪Φ.colEuclidean j, r⟫_ℝ =
      ∑ i : Xset, if i.1 ∈ P then
        (X.pinv *ᵥ Φ.col j) i * ⟪Φ.colEuclidean i.1, r⟫_ℝ else 0 := by
    have h1 : ⟪Φ.colEuclidean j, r⟫_ℝ = dotProduct (Φ.col j) r.ofLp := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have h2 : dotProduct (Φ.col j) ((X.pinv)ᵀ *ᵥ (Xᵀ *ᵥ r.ofLp)) =
        dotProduct (X.pinv *ᵥ Φ.col j) (Xᵀ *ᵥ r.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, ← hrep, h2, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXtr : (Xᵀ *ᵥ r.ofLp) i = ⟪Φ.colEuclidean i.1, r⟫_ℝ := by
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [X, mul_comm]
    rw [hXtr]
    by_cases hiP : i.1 ∈ P
    · simp [hiP]
    · have hiΓ : i.1 ∈ Γ := by
        rcases Finset.mem_union.mp i.2 with hiΛ | hiΓ
        · by_contra hnotΓ
          exact hiP (Finset.mem_sdiff.mpr ⟨hiΛ, hnotΓ⟩)
        · exact hiΓ
      simp [hiP, horth i.1 hiΓ]
  calc
    |⟪Φ.colEuclidean j, r⟫_ℝ|
      ≤ ∑ i : Xset, |(if i.1 ∈ P then
          (X.pinv *ᵥ Φ.col j) i * ⟪Φ.colEuclidean i.1, r⟫_ℝ else 0)| := by
        rw [hinner]; exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ i : Xset, if i.1 ∈ P then
          |(X.pinv *ᵥ Φ.col j) i| * |⟪Φ.colEuclidean i.1, r⟫_ℝ| else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · exact abs_mul _ _
        · exact abs_zero
    _ ≤ ∑ i : Xset, if i.1 ∈ P then
          |(X.pinv *ᵥ Φ.col j) i| * maxAbsCorr Φ P r else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hiP
        · exact mul_le_mul_of_nonneg_left (abs_inner_le_maxAbsCorr Φ r hiP) (abs_nonneg _)
        · exact le_rfl
    _ = pinvSubblockColL1 Φ Xset P j * maxAbsCorr Φ Λopt r := by
        rw [← hopt_eq, pinvSubblockColL1_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ ≤ M.l1OpNorm * maxAbsCorr Φ Λopt r := by
        have hcol : pinvSubblockColL1 Φ Xset P j ≤ M.l1OpNorm := by
          rw [← sum_abs_pinvRowBlock_mul_submatrixCols Φ hP (Finset.univ \ (Λopt ∪ Γ)) ⟨j, hj⟩]
          exact sum_abs_le_l1OpNorm M ⟨j, hj⟩
        exact mul_le_mul_of_nonneg_right hcol (le_of_lt hopt_pos)

/-- Pseudoinverse $\ell_1$ sufficient condition for weak greedy selection: if every unselected
non-optimal column $\boldsymbol{\varphi}_j$ ($j \notin \Lambda_{\mathrm{opt}} \cup \Gamma$)
satisfies $\|(X^+)_{\Pi, :} \boldsymbol{\varphi}_j\|_1 < 1$, then any nonzero subspace
least-squares residual $\boldsymbol{r}$ satisfies $\rho(\boldsymbol{r}) < 1$. -/
theorem weakGreedyRatio_lt_one_of_pinv_l1_lt_one {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    {Λopt Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hr : r = y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y))
    (hr_ne : r ≠ 0)
    (hpinv : ∀ j ∈ Finset.univ \ (Λopt ∪ Γ),
      pinvSubblockColL1 Φ (Λopt ∪ Γ) (Λopt \ Γ) j < 1) :
    weakGreedyRatio Φ Λopt r < 1 := by
  let hP : Λopt \ Γ ⊆ Λopt ∪ Γ := Finset.sdiff_subset.trans Finset.subset_union_left
  have hle := (weakGreedyRatio_le_l1OpNorm_pinvRowBlock hy hx hr hr_ne).1
  have hlt : (pinvRowBlock Φ (Λopt ∪ Γ) (Λopt \ Γ) hP *
      submatrixCols Φ (Finset.univ \ (Λopt ∪ Γ))).l1OpNorm < 1 :=
    (l1OpNorm_pinvRowBlock_mul_lt_one_iff Φ hP (Finset.univ \ (Λopt ∪ Γ))).mpr hpinv
  exact hle.trans_lt hlt

/-! ### Section 4: Direct Proof of Cumulative Coherence Subblock Bound -/

private lemma sum_erase_comm {α : Type*} [DecidableEq α] (S T : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ S, ∑ j ∈ T.erase i, f i j = ∑ j ∈ T, ∑ i ∈ S.erase j, f i j := by
  have hL : ∀ i ∈ S, ∑ j ∈ T.erase i, f i j = ∑ j ∈ T, if j = i then 0 else f i j := by
    intro i _
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1; ext j; simp [Finset.mem_erase, and_comm]
  have hR : ∀ j ∈ T, ∑ i ∈ S.erase j, f i j = ∑ i ∈ S, if i = j then 0 else f i j := by
    intro j _
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1; ext i; simp [Finset.mem_erase, and_comm]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- A submatrix $\Phi_{X_{\mathrm{set}}}$ of a unit-column dictionary $\Phi$ has full column rank
whenever $\mu_1(|X_{\mathrm{set}}| - 1) < 1$. -/
theorem mulVec_submatrixCols_injective_of_cumulativeCoherence {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    {Xset : Finset (Fin d)} (hcoh : cumulativeCoherence Φ (Xset.card - 1) < 1) :
    Function.Injective (submatrixCols Φ Xset).mulVec := by
  intro u₁ u₂ hu
  let u : Xset → ℝ := u₁ - u₂
  have hXu : (submatrixCols Φ Xset) *ᵥ u = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
  suffices hu0 : u = 0 by ext r; exact sub_eq_zero.mp (congr_fun hu0 r)
  by_contra hne
  obtain ⟨r_wit, hr_wit⟩ := Function.ne_iff.mp hne
  obtain ⟨r₀, _, hmax⟩ := Finset.univ.exists_max_image (fun r : Xset ↦ |u r|)
    ⟨r_wit, Finset.mem_univ _⟩
  have hr₀_pos : 0 < |u r₀| :=
    (abs_pos.mpr hr_wit).trans_le (hmax r_wit (Finset.mem_univ _))
  have hgram0 : ((submatrixCols Φ Xset)ᵀ *ᵥ ((submatrixCols Φ Xset) *ᵥ u)) r₀ = 0 := by
    rw [hXu, Matrix.mulVec_zero, Pi.zero_apply]
  have hgram_exp :
      ((submatrixCols Φ Xset)ᵀ *ᵥ ((submatrixCols Φ Xset) *ᵥ u)) r₀ =
        u r₀ + ∑ s ∈ Finset.univ.erase r₀,
          ⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ * u s := by
    have h1 : ((submatrixCols Φ Xset)ᵀ *ᵥ ((submatrixCols Φ Xset) *ᵥ u)) r₀ =
        ∑ s : Xset, ⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ * u s := by
      rw [Matrix.mulVec, dotProduct]
      calc
        ∑ k : Fin N, Φ k r₀.1 * (∑ s : Xset, Φ k s.1 * u s)
          = ∑ k : Fin N, ∑ s : Xset, (Φ k s.1 * Φ k r₀.1) * u s := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ s : Xset, (∑ k : Fin N, Φ k s.1 * Φ k r₀.1) * u s := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ s : Xset, ⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ * u s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1; rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hdiag : ⟪Φ.colEuclidean r₀.1, Φ.colEuclidean r₀.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hΦ r₀.1, one_pow]
    rw [hdiag, one_mul]
  have hu_eq : u r₀ =
      -∑ s ∈ Finset.univ.erase r₀, ⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ * u s := by
    linarith
  have hsum_subtype :
      ∑ s ∈ Finset.univ.erase r₀, |⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ| =
        ∑ j ∈ Xset.erase r₀.1, |⟪Φ.colEuclidean j, Φ.colEuclidean r₀.1⟫_ℝ| := by
    let emb : Xset ↪ Fin d := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Finset.univ.erase r₀).map emb = Xset.erase r₀.1 := by
      ext j; simp [emb, Finset.mem_erase]
    rw [← hmap, Finset.sum_map]; rfl
  have hsum_le :
      ∑ s ∈ Finset.univ.erase r₀, |⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ| ≤
        cumulativeCoherence Φ (Xset.card - 1) := by
    rw [hsum_subtype, ← Finset.card_erase_of_mem r₀.2]
    exact sum_abs_inner_le_cumulativeCoherence Φ (Finset.notMem_erase r₀.1 Xset)
  have habs_le : |u r₀| ≤ cumulativeCoherence Φ (Xset.card - 1) * |u r₀| := by
    calc
      |u r₀|
        = |∑ s ∈ Finset.univ.erase r₀,
            ⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ * u s| := by rw [hu_eq, abs_neg]
      _ ≤ ∑ s ∈ Finset.univ.erase r₀,
            |⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ| * |u s| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ le_of_eq (abs_mul _ _))
      _ ≤ ∑ s ∈ Finset.univ.erase r₀,
            |⟪Φ.colEuclidean s.1, Φ.colEuclidean r₀.1⟫_ℝ| * |u r₀| :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hmax s (Finset.mem_univ s)) (abs_nonneg _)
      _ ≤ cumulativeCoherence Φ (Xset.card - 1) * |u r₀| := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum_le (le_of_lt hr₀_pos)
  nlinarith

/-- Cumulative coherence subblock $\ell_1$ theorem: for any unit-column dictionary $\Phi$,
subset $P \subseteq X_{\mathrm{set}}$ with $|P| \le k$, and outside column $j_0 \notin
X_{\mathrm{set}}$, if $\mu_1(\min(|P|, k - 1)) + \mu_1(|X_{\mathrm{set}}|) < 1$, then
$\Phi_{X_{\mathrm{set}}}$ has full column rank and
$\|(\Phi_{X_{\mathrm{set}}}^+)_{P, :} \boldsymbol{\varphi}_{j_0}\|_1 < 1$. -/
theorem pinvSubblockColL1_lt_one_of_cumulativeCoherence {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    {Xset P : Finset (Fin d)} (hP : P ⊆ Xset) (hPcard : P.card ≤ k)
    {j₀ : Fin d} (hj₀ : j₀ ∉ Xset)
    (hcoh : cumulativeCoherence Φ (min P.card (k - 1)) +
      cumulativeCoherence Φ Xset.card < 1) :
    Function.Injective (submatrixCols Φ Xset).mulVec ∧
      pinvSubblockColL1 Φ Xset P j₀ < 1 := by
  let n := Xset.card
  let l := min P.card (k - 1)
  have hμl_nn : 0 ≤ cumulativeCoherence Φ l := cumulativeCoherence_nonneg Φ l
  have hμn_lt : cumulativeCoherence Φ n < 1 := by linarith
  have hnd : n < d := by
    have hle := Finset.card_le_card
      (Finset.subset_erase.mpr ⟨Finset.subset_univ Xset, hj₀⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin] at hle
    have hd_pos : 1 ≤ d := Fin.pos j₀
    omega
  have hinj : Function.Injective (submatrixCols Φ Xset).mulVec :=
    mulVec_submatrixCols_injective_of_cumulativeCoherence hΦ
      ((cumulativeCoherence_mono Φ (Nat.sub_le n 1) hnd).trans_lt hμn_lt)
  refine ⟨hinj, ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp
  have hXne : Xset.Nonempty := hPne.mono hP
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hXne
  let X := submatrixCols Φ Xset
  let v : Xset → ℝ := X.pinv *ᵥ Φ.col j₀
  let vExt : Fin d → ℝ := fun i ↦ if hi : i ∈ Xset then v ⟨i, hi⟩ else 0
  let bExt : Fin d → ℝ := fun i ↦ ⟪Φ.colEuclidean i, Φ.colEuclidean j₀⟫_ℝ
  have hgoal_eq : pinvSubblockColL1 Φ Xset P j₀ = ∑ i ∈ P, |vExt i| := by
    classical
    have hsub_sum : ∑ i ∈ P, |vExt i| = ∑ i ∈ Xset, if i ∈ P then |vExt i| else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext i; simp only [Finset.mem_filter]
      exact ⟨fun hi ↦ ⟨hP hi, hi⟩, fun h ↦ h.2⟩
    rw [pinvSubblockColL1_def, hsub_sum,
      ← Finset.sum_coe_sort Xset (fun i ↦ if i ∈ P then |vExt i| else 0)]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [vExt, v, X]; simp [x.2]
  rw [hgoal_eq]
  have hnorm_eq : (Xᵀ * X) *ᵥ v = Xᵀ *ᵥ Φ.col j₀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv X (Φ.col j₀)
  have hstar : ∀ r ∈ Xset,
      |vExt r| ≤ |bExt r| +
        ∑ s ∈ Xset.erase r, |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| * |vExt s| := by
    intro r hr
    let r' : Xset := ⟨r, hr⟩
    have hrow := congr_fun hnorm_eq r'
    have hL : ((Xᵀ * X) *ᵥ v) r' =
        v r' + ∑ s ∈ Finset.univ.erase r',
          ⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ * v s := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r')]
      have hentry : ∀ s : Xset, (Xᵀ * X) r' s = ⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ := by
        intro s; rw [Matrix.mul_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [X, r']
      rw [hentry r', real_inner_self_eq_norm_sq, hΦ r, one_pow, one_mul]
      exact congr_arg (v r' + ·) (Finset.sum_congr rfl fun s _ ↦ by rw [hentry s])
    have hR : (Xᵀ *ᵥ Φ.col j₀) r' = bExt r := by
      dsimp only [bExt]
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [X, r', mul_comm]
    have hvr : v r' = bExt r -
        ∑ s ∈ Finset.univ.erase r', ⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ * v s := by
      linarith
    have hsum_map :
        ∑ s ∈ Finset.univ.erase r', |⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ| * |v s| =
          ∑ s ∈ Xset.erase r, |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| * |vExt s| := by
      let emb : Xset ↪ Fin d := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : (Finset.univ.erase r').map emb = Xset.erase r := by
        ext s; simp [emb, r', Finset.mem_erase]
      rw [← hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [emb, vExt, s.2]
    have hvExt_r : vExt r = v r' := dite_eq_left hr
    have hsum_abs :
        |(-∑ s ∈ Finset.univ.erase r', ⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ * v s)| ≤
          ∑ s ∈ Finset.univ.erase r', |⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ| * |v s| := by
      rw [abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s _ ↦ le_of_eq (abs_mul _ _))
    have htri := abs_add_le (bExt r)
      (-∑ s ∈ Finset.univ.erase r', ⟪Φ.colEuclidean s.1, Φ.colEuclidean r⟫_ℝ * v s)
    rw [hvExt_r, hvr, sub_eq_add_neg, ← hsum_map]
    linarith
  have hcol_coh : ∀ r ∈ Xset,
      |bExt r| + ∑ s ∈ Xset.erase r, |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| ≤
        cumulativeCoherence Φ n := by
    intro r hr
    let Λ : Finset (Fin d) := insert j₀ (Xset.erase r)
    have hj₀_not : j₀ ∉ Xset.erase r := fun h ↦ hj₀ (Finset.erase_subset r Xset h)
    have hr_not_Λ : r ∉ Λ := by simp [Λ, show r ≠ j₀ from fun heq ↦ hj₀ (heq ▸ hr)]
    have hΛ_card : Λ.card = n := by
      rw [Finset.card_insert_of_notMem hj₀_not, Finset.card_erase_of_mem hr]; omega
    have hb_symm : |bExt r| = |⟪Φ.colEuclidean j₀, Φ.colEuclidean r⟫_ℝ| := by
      simp only [bExt, real_inner_comm]
    have hsum_Λ : ∑ s ∈ Λ, |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| =
        |bExt r| + ∑ s ∈ Xset.erase r, |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| := by
      rw [Finset.sum_insert hj₀_not, hb_symm]
    rw [← hsum_Λ, ← hΛ_card]
    exact sum_abs_inner_le_cumulativeCoherence Φ hr_not_Λ
  have hv_lt_one : ∀ r ∈ Xset, |vExt r| < 1 := by
    obtain ⟨rmax, hrmax, hmax_le⟩ := Xset.exists_max_image (fun r ↦ |vExt r|) hXne
    have hrmax_lt : |vExt rmax| < 1 := by
      by_contra hge
      have h1 : 1 ≤ |vExt rmax| := le_of_not_gt hge
      have hstep1 := hstar rmax hrmax
      have hstep2 :
          ∑ s ∈ Xset.erase rmax, |⟪Φ.colEuclidean s, Φ.colEuclidean rmax⟫_ℝ| * |vExt s| ≤
            (∑ s ∈ Xset.erase rmax, |⟪Φ.colEuclidean s, Φ.colEuclidean rmax⟫_ℝ|) *
              |vExt rmax| := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
          (hmax_le s (Finset.erase_subset rmax Xset hs)) (abs_nonneg _)
      have hb_le : |bExt rmax| ≤ |bExt rmax| * |vExt rmax| :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      have htot : |vExt rmax| ≤ cumulativeCoherence Φ n * |vExt rmax| := by
        calc
          |vExt rmax|
            ≤ (|bExt rmax| +
                ∑ s ∈ Xset.erase rmax, |⟪Φ.colEuclidean s, Φ.colEuclidean rmax⟫_ℝ|) *
                |vExt rmax| := by linarith
          _ ≤ cumulativeCoherence Φ n * |vExt rmax| :=
              mul_le_mul_of_nonneg_right (hcol_coh rmax hrmax) (by linarith)
      nlinarith
    exact fun r hr ↦ (hmax_le r hr).trans_lt hrmax_lt
  by_cases hP_le_k1 : P.card ≤ k - 1
  · -- Case 1: 1 ≤ |P| ≤ k - 1, so l = |P| < d
    have hl_eq : l = P.card := Nat.min_eq_left hP_le_k1
    have hld : l < d := by have := Finset.card_le_card hP; omega
    have hj₀_not_P : j₀ ∉ P := fun h ↦ hj₀ (hP h)
    have hsum_X :
        (1 - cumulativeCoherence Φ n) * (∑ s ∈ Xset, |vExt s|) ≤ cumulativeCoherence Φ n := by
      have h1 : ∑ r ∈ Xset, |vExt r| ≤ ∑ r ∈ Xset, |bExt r| +
          ∑ r ∈ Xset, ∑ s ∈ Xset.erase r,
            |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| * |vExt s| := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun r hr ↦ hstar r hr
      have hbX : ∑ r ∈ Xset, |bExt r| ≤ cumulativeCoherence Φ n :=
        sum_abs_inner_le_cumulativeCoherence Φ hj₀
      have hswap :
          ∑ r ∈ Xset, ∑ s ∈ Xset.erase r,
              |⟪Φ.colEuclidean s, Φ.colEuclidean r⟫_ℝ| * |vExt s| =
            ∑ s ∈ Xset,
              (∑ r ∈ Xset.erase s, |⟪Φ.colEuclidean r, Φ.colEuclidean s⟫_ℝ|) * |vExt s| := by
        rw [sum_erase_comm Xset Xset]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm]
      have hinner_X :
          ∑ s ∈ Xset,
              (∑ r ∈ Xset.erase s, |⟪Φ.colEuclidean r, Φ.colEuclidean s⟫_ℝ|) * |vExt s| ≤
            cumulativeCoherence Φ n * (∑ s ∈ Xset, |vExt s|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
          (sum_abs_inner_le_cumulativeCoherence_of_le Φ Finset.card_erase_le hnd
            (Finset.notMem_erase s Xset)) (abs_nonneg _)
      linarith
    have hsum_P :
        ∑ i ∈ P, |vExt i| ≤
          cumulativeCoherence Φ l + cumulativeCoherence Φ l * (∑ s ∈ Xset, |vExt s|) := by
      have h1 : ∑ i ∈ P, |vExt i| ≤ ∑ i ∈ P, |bExt i| +
          ∑ i ∈ P, ∑ s ∈ Xset.erase i,
            |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i hi ↦ hstar i (hP hi)
      have hbP : ∑ i ∈ P, |bExt i| ≤ cumulativeCoherence Φ l :=
        hl_eq ▸ sum_abs_inner_le_cumulativeCoherence Φ hj₀_not_P
      have hswap :
          ∑ i ∈ P, ∑ s ∈ Xset.erase i,
              |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| =
            ∑ s ∈ Xset,
              (∑ i ∈ P.erase s, |⟪Φ.colEuclidean i, Φ.colEuclidean s⟫_ℝ|) * |vExt s| := by
        rw [sum_erase_comm P Xset]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
      have hinner_P :
          ∑ s ∈ Xset,
              (∑ i ∈ P.erase s, |⟪Φ.colEuclidean i, Φ.colEuclidean s⟫_ℝ|) * |vExt s| ≤
            cumulativeCoherence Φ l * (∑ s ∈ Xset, |vExt s|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hcs : (P.erase s).card ≤ l := by
          have := Finset.card_erase_le (s := P) (a := s); omega
        exact mul_le_mul_of_nonneg_right
          (sum_abs_inner_le_cumulativeCoherence_of_le Φ hcs hld
            (Finset.notMem_erase s P)) (abs_nonneg _)
      linarith
    have hpos_1mn : 0 < 1 - cumulativeCoherence Φ n := by linarith
    have hmul1 := mul_le_mul_of_nonneg_left hsum_P (le_of_lt hpos_1mn)
    have hmul2 := mul_le_mul_of_nonneg_left hsum_X hμl_nn
    have hcoh' : cumulativeCoherence Φ l + cumulativeCoherence Φ n < 1 := hcoh
    nlinarith
  · -- Remaining cases: |P| = k with k ≥ 1
    have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hPne
    have hk_eq : P.card = k := by omega
    by_cases hk1 : k = 1
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (hk_eq.trans hk1)
      simpa using hv_lt_one i₀ (hP (Finset.mem_singleton_self i₀))
    · -- Case 3: |P| = k and k ≥ 2
      have hk2 : 2 ≤ k := by omega
      have hl_eq : l = k - 1 := by change min P.card (k - 1) = k - 1; omega
      let kSets := Xset.powerset.filter fun S ↦ S.card = k
      have hP_mem : P ∈ kSets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hk_eq⟩
      obtain ⟨T, hTmem, hTmax⟩ :=
        kSets.exists_max_image (fun S ↦ ∑ i ∈ S, |vExt i|) ⟨P, hP_mem⟩
      rcases Finset.mem_filter.mp hTmem with ⟨hTsub_pow, hTcard⟩
      have hTsub : T ⊆ Xset := Finset.mem_powerset.mp hTsub_pow
      let Sval : ℝ := ∑ i ∈ T, |vExt i|
      suffices hS_lt : Sval < 1 from (hTmax P hP_mem).trans_lt hS_lt
      obtain ⟨imin, himin, ht_min⟩ :=
        T.exists_min_image (fun i ↦ |vExt i|) (Finset.card_pos.mp (by omega))
      let t : ℝ := |vExt imin|
      have ht_nn : 0 ≤ t := abs_nonneg _
      have hkt_le_S : (k : ℝ) * t ≤ Sval := by
        calc
          (k : ℝ) * t = ∑ _i ∈ T, t := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ T, |vExt i| := Finset.sum_le_sum fun i hi ↦ ht_min i hi
      have hout_le_t : ∀ j ∈ Xset \ T, |vExt j| ≤ t := by
        intro j hj
        rcases Finset.mem_sdiff.mp hj with ⟨hjX, hj_notT⟩
        by_contra hgt
        let T' := insert j (T.erase imin)
        have hj_not_er : j ∉ T.erase imin := fun h ↦ hj_notT (Finset.erase_subset imin T h)
        have hT'card : T'.card = k := by
          rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem himin, hTcard]
          omega
        have hT'mem : T' ∈ kSets := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hjX ((Finset.erase_subset imin T).trans hTsub)), hT'card⟩
        have hle_max := hTmax T' hT'mem
        have hsum_T' : ∑ i ∈ T', |vExt i| = |vExt j| + ∑ i ∈ T.erase imin, |vExt i| :=
          Finset.sum_insert hj_not_er
        have hsum_T : Sval = t + ∑ i ∈ T.erase imin, |vExt i| :=
          (Finset.add_sum_erase T (fun i ↦ |vExt i|) himin).symm
        linarith
      let m : Fin d → ℝ := fun i ↦ ∑ s ∈ T.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ|
      let B : ℝ := ∑ i ∈ T, |bExt i|
      have hm_le : ∀ i ∈ T, m i ≤ cumulativeCoherence Φ l := by
        intro i hi
        have hcard_er : (T.erase i).card = l := by
          rw [Finset.card_erase_of_mem hi, hTcard, hl_eq]
        exact hcard_er ▸ sum_abs_inner_le_cumulativeCoherence Φ (Finset.notMem_erase i T)
      have hpoint_T : ∀ i ∈ T,
          |vExt i| ≤ |bExt i| +
            (∑ s ∈ T.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s|) +
            (cumulativeCoherence Φ n - |bExt i| - m i) * t := by
        intro i hi
        have hpart : Xset.erase i = T.erase i ∪ (Xset \ T) := by
          ext s
          refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
          · rcases Finset.mem_erase.mp hs with ⟨hne, hsX⟩
            by_cases hsT : s ∈ T
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hsT⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsX, hsT⟩)
          · rcases Finset.mem_union.mp hs with hs1 | hs2
            · rcases Finset.mem_erase.mp hs1 with ⟨hne, hsT⟩
              exact Finset.mem_erase.mpr ⟨hne, hTsub hsT⟩
            · rcases Finset.mem_sdiff.mp hs2 with ⟨hsX, hs_notT⟩
              exact Finset.mem_erase.mpr ⟨fun heq ↦ hs_notT (heq ▸ hi), hsX⟩
        have hdisj : Disjoint (T.erase i) (Xset \ T) :=
          Finset.disjoint_left.mpr fun s hs1 hs2 ↦
            (Finset.mem_sdiff.mp hs2).2 (Finset.erase_subset i T hs1)
        have hsplit_v :
            ∑ s ∈ Xset.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| =
              (∑ s ∈ T.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s|) +
                ∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| := by
          rw [hpart, Finset.sum_union hdisj]
        have hsplit_c :
            ∑ s ∈ Xset.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| =
              m i + ∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| := by
          rw [hpart, Finset.sum_union hdisj]
        have hrem_coh :
            ∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| ≤
              cumulativeCoherence Φ n - |bExt i| - m i := by
          have hc := hcol_coh i (hTsub hi); linarith
        have hrem_v :
            ∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| ≤
              (cumulativeCoherence Φ n - |bExt i| - m i) * t := by
          calc
            ∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s|
              ≤ (∑ s ∈ Xset \ T, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ|) * t := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun s hs ↦
                  mul_le_mul_of_nonneg_left (hout_le_t s hs) (abs_nonneg _)
            _ ≤ (cumulativeCoherence Φ n - |bExt i| - m i) * t :=
                mul_le_mul_of_nonneg_right hrem_coh ht_nn
        have hs0 := hstar i (hTsub hi); linarith
      have hdouble_T :
          ∑ i ∈ T, ∑ s ∈ T.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s| =
            ∑ s ∈ T, m s * |vExt s| := by
        rw [sum_erase_comm T T]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
      have hsum_rem :
          ∑ i ∈ T, (cumulativeCoherence Φ n - |bExt i| - m i) * t =
            ((k : ℝ) * cumulativeCoherence Φ n - B - ∑ s ∈ T, m s) * t := by
        rw [← Finset.sum_mul]; congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, hTcard,
          nsmul_eq_mul]
      have hm_diff :
          ∑ s ∈ T, m s * (|vExt s| - t) ≤ cumulativeCoherence Φ l * (Sval - (k : ℝ) * t) := by
        calc
          ∑ s ∈ T, m s * (|vExt s| - t)
            ≤ ∑ s ∈ T, cumulativeCoherence Φ l * (|vExt s| - t) :=
              Finset.sum_le_sum fun s hs ↦
                mul_le_mul_of_nonneg_right (hm_le s hs) (sub_nonneg.mpr (ht_min s hs))
          _ = cumulativeCoherence Φ l * (Sval - (k : ℝ) * t) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hTcard,
                nsmul_eq_mul]
      have hmaster :
          Sval ≤ B + cumulativeCoherence Φ l * Sval +
            ((k : ℝ) * cumulativeCoherence Φ n - (k : ℝ) * cumulativeCoherence Φ l - B) * t := by
        have hsum_pt :
            Sval ≤ B + (∑ s ∈ T, m s * |vExt s|) +
              ((k : ℝ) * cumulativeCoherence Φ n - B - ∑ s ∈ T, m s) * t := by
          calc
            Sval ≤ ∑ i ∈ T, (|bExt i| +
                (∑ s ∈ T.erase i, |⟪Φ.colEuclidean s, Φ.colEuclidean i⟫_ℝ| * |vExt s|) +
                (cumulativeCoherence Φ n - |bExt i| - m i) * t) :=
              Finset.sum_le_sum fun i hi ↦ hpoint_T i hi
            _ = B + (∑ s ∈ T, m s * |vExt s|) +
                ((k : ℝ) * cumulativeCoherence Φ n - B - ∑ s ∈ T, m s) * t := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdouble_T, hsum_rem]
        have hsub_m :
            ∑ s ∈ T, m s * (|vExt s| - t) =
              (∑ s ∈ T, m s * |vExt s|) - (∑ s ∈ T, m s) * t := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        linarith
      let C : ℝ := (k : ℝ) * cumulativeCoherence Φ n - (k : ℝ) * cumulativeCoherence Φ l - B
      have hj₀_not_T : j₀ ∉ T := fun h ↦ hj₀ (hTsub h)
      have hcoh' : cumulativeCoherence Φ l + cumulativeCoherence Φ n < 1 := hcoh
      change Sval ≤ B + cumulativeCoherence Φ l * Sval + C * t at hmaster
      by_cases hC : C ≤ 0
      · have hCt : C * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC ht_nn
        have hB_le : B ≤ cumulativeCoherence Φ n :=
          sum_abs_inner_le_cumulativeCoherence_of_le Φ (Finset.card_le_card hTsub) hnd hj₀_not_T
        have h1ml_pos : 0 < 1 - cumulativeCoherence Φ l := by
          linarith [cumulativeCoherence_nonneg Φ n]
        have hS1 : (1 - cumulativeCoherence Φ l) * Sval ≤ B := by linarith
        nlinarith
      · have hC_nn : 0 ≤ C := le_of_not_ge hC
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hCt_le : C * t ≤ C * (Sval / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hk_pos).mpr (by linarith)) hC_nn
        have halg_div :
            B + cumulativeCoherence Φ l * Sval + C * (Sval / (k : ℝ)) =
              B + (cumulativeCoherence Φ n - B / (k : ℝ)) * Sval := by
          dsimp [C]; field_simp [hk_ne]; ring
        have hS_bound : (1 - cumulativeCoherence Φ n + B / (k : ℝ)) * Sval ≤ B := by linarith
        have hdouble_B : ((k : ℝ) - 1) * B ≤ (k : ℝ) * cumulativeCoherence Φ l := by
          have hsum_er : ∑ j ∈ T, ∑ i ∈ T.erase j, |bExt i| = ((k : ℝ) - 1) * B := by
            rw [sum_erase_comm T T (fun _ i ↦ |bExt i|)]
            calc
              ∑ i ∈ T, ∑ _j ∈ T.erase i, |bExt i|
                = ∑ i ∈ T, ((k : ℝ) - 1) * |bExt i| := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hTcard,
                    Nat.cast_sub (by omega), Nat.cast_one]
              _ = ((k : ℝ) - 1) * B := (Finset.mul_sum _ _ _).symm
          rw [← hsum_er]
          calc
            ∑ j ∈ T, ∑ i ∈ T.erase j, |bExt i|
              ≤ ∑ _j ∈ T, cumulativeCoherence Φ l := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hcard_er : (T.erase j).card = l := by
                  rw [Finset.card_erase_of_mem hj, hTcard, hl_eq]
                exact hcard_er ▸ sum_abs_inner_le_cumulativeCoherence Φ
                  (fun h ↦ hj₀_not_T (Finset.erase_subset j T h))
            _ = (k : ℝ) * cumulativeCoherence Φ l := by
                rw [Finset.sum_const, hTcard, nsmul_eq_mul]
        have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hB_div_lt : B - B / (k : ℝ) < 1 - cumulativeCoherence Φ n := by
          have h1 : B - B / (k : ℝ) = ((k : ℝ) - 1) * B / (k : ℝ) := by field_simp [hk_ne]
          have h2 : ((k : ℝ) - 1) * B / (k : ℝ) ≤ cumulativeCoherence Φ l :=
            (div_le_iff₀ hk_pos).mpr (by linarith)
          linarith
        nlinarith

/-- Matrix $\ell_1$ operator-norm form of the cumulative coherence bound: whenever
$\Phi$ has unit columns, $P \subseteq X_{\mathrm{set}}$ with $|P| \le k$,
$J_{\mathrm{bar}} \subseteq \mathcal{J} \setminus X_{\mathrm{set}}$, and
$\mu_1(\min(|P|, k - 1)) + \mu_1(|X_{\mathrm{set}}|) < 1$, we have
$\|(\Phi_{X_{\mathrm{set}}}^+)_{P, :} \Phi_{J_{\mathrm{bar}}}\|_1 < 1$. -/
theorem l1OpNorm_pinvRowBlock_lt_one_of_cumulativeCoherence {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    {Xset P Jbar : Finset (Fin d)} (hP : P ⊆ Xset) (hPcard : P.card ≤ k)
    (hJbar : Jbar ⊆ Finset.univ \ Xset)
    (hcoh : cumulativeCoherence Φ (min P.card (k - 1)) +
      cumulativeCoherence Φ Xset.card < 1) :
    (pinvRowBlock Φ Xset P hP * submatrixCols Φ Jbar).l1OpNorm < 1 := by
  rw [l1OpNorm_pinvRowBlock_mul_lt_one_iff Φ hP Jbar]
  intro j hj
  exact (pinvSubblockColL1_lt_one_of_cumulativeCoherence hΦ hP hPcard
    (Finset.mem_sdiff.mp (hJbar hj)).2 hcoh).2

/-! ### Section 5: Cumulative Coherence Weak Ratio Bound and Single-Atom Recovery -/

/-- Cumulative coherence sufficient condition for weak greedy selection: if $\Phi$ is a
unit-column dictionary, $\boldsymbol{y} = \Phi \boldsymbol{x}$ with
$\mathrm{supp}(\boldsymbol{x}) \subseteq \Lambda_{\mathrm{opt}}$ and
$|\Lambda_{\mathrm{opt}} \setminus \Gamma| \le k$, and $\boldsymbol{r} \ne 0$ is the subspace
least-squares residual on $\Gamma$, then
$\mu_1(\min(|\Lambda_{\mathrm{opt}} \setminus \Gamma|, k - 1)) +
\mu_1(|\Lambda_{\mathrm{opt}} \cup \Gamma|) < 1$ implies $\rho(\boldsymbol{r}) < 1$. -/
theorem weakGreedyRatio_lt_one_of_cumulativeCoherence {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    {x : EuclideanSpace ℝ (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    {Λopt Γ : Finset (Fin d)}
    (hy : y = Φ.toEuclideanLin x) (hx : signalSupport x ⊆ Λopt)
    (hcard : (Λopt \ Γ).card ≤ k)
    (hr : r = y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y))
    (hr_ne : r ≠ 0)
    (hcoh : cumulativeCoherence Φ (min (Λopt \ Γ).card (k - 1)) +
      cumulativeCoherence Φ (Λopt ∪ Γ).card < 1) :
    weakGreedyRatio Φ Λopt r < 1 := by
  refine weakGreedyRatio_lt_one_of_pinv_l1_lt_one hy hx hr hr_ne fun j hj ↦ ?_
  have hP : Λopt \ Γ ⊆ Λopt ∪ Γ := Finset.sdiff_subset.trans Finset.subset_union_left
  exact (pinvSubblockColL1_lt_one_of_cumulativeCoherence hΦ hP hcard
    (Finset.mem_sdiff.mp hj).2 hcoh).2

private lemma c_one_recovery_aux {N d k : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin N)}
    {Γ : ℕ → Finset (Fin d)}
    (hx : IsSparse k x) (hy : y = Φ.toEuclideanLin x) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      (r = 0 ∧ Γ (t + 1) = Γ t) ∨
        ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = 1 ∧ Γ (t + 1) = Γ t ∪ Ω ∧
          ∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = 1 →
            blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r)
    (hinj_le : ∀ S : Finset (Fin d), S.card ≤ k →
      Function.Injective (submatrixCols Φ S).mulVec)
    (hrho_sub : ∀ S : Finset (Fin d), S ⊆ signalSupport x →
      let r := y - (submatrixCols Φ S).toEuclideanLin (pinvLeastSquares Φ S y)
      r ≠ 0 → weakGreedyRatio Φ (signalSupport x) r < 1) :
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
          (pinvLeastSquares Φ (Γ k) y) = x ∧
      signalSupport x ⊆ Γ k := by
  let Λopt := signalSupport x
  let r : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
  have hΛcard : Λopt.card ≤ k := by
    rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx; exact hx
  have hmono_Γ : ∀ t < k, Γ t ⊆ Γ (t + 1) := by
    intro t ht
    rcases hstep t ht with ⟨_, heq⟩ | ⟨_, _, _, heq, _⟩
    · exact heq ▸ Finset.Subset.rfl
    · exact heq ▸ Finset.subset_union_left
  have hcard_le : ∀ t ≤ k, (Γ t).card ≤ t := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      have htk : t < k := Nat.lt_of_succ_le ht
      rcases hstep t htk with ⟨_, heq⟩ | ⟨Ω, _, hΩc, heq, _⟩
      · have := ih (Nat.le_of_lt htk); rw [heq]; omega
      · calc
          (Γ (t + 1)).card ≤ (Γ t).card + Ω.card := heq ▸ Finset.card_union_le (Γ t) Ω
          _ ≤ t + 1 := by rw [hΩc]; exact Nat.add_le_add_right (ih (Nat.le_of_lt htk)) 1
  have hzero_pres : ∀ t < k, r t = 0 → r (t + 1) = 0 := by
    intro t ht hrt
    have hant := norm_sub_pinvLeastSquares_antitone Φ (hmono_Γ t ht) y
    change ‖r (t + 1)‖ ≤ ‖r t‖ at hant
    rw [hrt, norm_zero] at hant
    exact norm_le_zero_iff.mp hant
  have hinv : ∀ t ≤ k, (r t = 0 ∧ Λopt ⊆ Γ t) ∨ (Γ t ⊆ Λopt ∧ (Γ t).card = t) := by
    intro t ht
    induction t with
    | zero => exact Or.inr ⟨by simp [hΓ0], by simp [hΓ0]⟩
    | succ t ih =>
      have htk : t < k := Nat.lt_of_succ_le ht
      rcases ih (Nat.le_of_lt htk) with ⟨hrt0, hΛsub⟩ | ⟨hΓsub, hΓcard⟩
      · exact Or.inl ⟨hzero_pres t htk hrt0, hΛsub.trans (hmono_Γ t htk)⟩
      · by_cases hrt : r t = 0
        · have hinj_t : Function.Injective (submatrixCols Φ (Γ t ∪ Λopt)).mulVec := by
            rw [Finset.union_eq_right.mpr hΓsub]
            exact hinj_le Λopt hΛcard
          have hΛsub := (piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero hy hrt hinj_t).2
          exact Or.inl ⟨hzero_pres t htk hrt, hΛsub.trans (hmono_Γ t htk)⟩
        · rcases hstep t htk with ⟨hrt0, _⟩ | ⟨Ω, hΩsub, hΩcard, heq, hΩmax⟩
          · exact absurd hrt0 hrt
          · have horth : ∀ j ∈ Γ t, ⟪Φ.colEuclidean j, r t⟫_ℝ = 0 :=
              fun j hj ↦ inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ (Γ t) y hj
            have hpos : 0 < maxAbsCorr Φ Λopt (r t) :=
              (maxAbsCorr_pos_of_residual_ne_zero hy Finset.Subset.rfl rfl hrt).2.2
            obtain ⟨j₀, hj₀⟩ := weakGreedyRatio_lt_one_imp_selects_optimal (le_refl 1) horth hpos
              (hrho_sub (Γ t) hΓsub hrt) hΩsub hΩcard hΩmax
            obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hΩcard
            have hqj₀ : j₀ = q := Finset.mem_singleton.mp (Finset.mem_inter.mp hj₀).1
            have hq_sdiff : q ∈ Λopt \ Γ t := hqj₀ ▸ (Finset.mem_inter.mp hj₀).2
            have hdisj : Disjoint (Γ t) {q} :=
              Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hq_sdiff).2
            refine Or.inr ⟨?_, ?_⟩
            · rw [heq]
              exact Finset.union_subset hΓsub
                (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hq_sdiff).1)
            · rw [heq, Finset.card_union_of_disjoint hdisj, hΓcard, Finset.card_singleton]
  have hrk_and_sub : r k = 0 ∧ Λopt ⊆ Γ k := by
    rcases hinv k le_rfl with h | ⟨hΓk_sub, hΓk_card⟩
    · exact h
    · have heq : Γ k = Λopt :=
        Finset.eq_of_subset_of_card_le hΓk_sub (by omega)
      exact ⟨sub_pinvLeastSquares_eq_zero_of_signalSupport_subset hy (heq ▸ Finset.Subset.rfl),
        heq ▸ Finset.Subset.rfl⟩
  have hinj_k : Function.Injective (submatrixCols Φ (Γ k ∪ Λopt)).mulVec := by
    rw [Finset.union_eq_left.mpr hrk_and_sub.2]
    exact hinj_le (Γ k) (hcard_le k le_rfl)
  obtain ⟨hx_rec, hsupp⟩ :=
    piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero hy hrk_and_sub.1 hinj_k
  exact ⟨hrk_and_sub.1, hx_rec, hsupp⟩

/-- Single-atom ($c = 1$) exact recovery under cumulative coherence
$\mu_1(k - 1) + \mu_1(k) < 1$: for any $k$-sparse signal $\boldsymbol{x}$ ($1 \le k < d$) and
any single-atom greedy trajectory starting at $\Gamma_0 = \emptyset$, the algorithm recovers
$\boldsymbol{x}$ and all support atoms within $k$ iterations. -/
theorem bsr_weak_coherence_recovery_c_one_of_cumulativeCoherence {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ)
    (hk : 1 ≤ k) (hkd : k < d)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin N)}
    {Γ : ℕ → Finset (Fin d)}
    (hx : IsSparse k x) (hy : y = Φ.toEuclideanLin x) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      (r = 0 ∧ Γ (t + 1) = Γ t) ∨
        ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = 1 ∧ Γ (t + 1) = Γ t ∪ Ω ∧
          ∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = 1 →
            blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r)
    (hcoh : cumulativeCoherence Φ (k - 1) + cumulativeCoherence Φ k < 1) :
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
          (pinvLeastSquares Φ (Γ k) y) = x ∧
      signalSupport x ⊆ Γ k := by
  have hΛcard : (signalSupport x).card ≤ k := by
    rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx; exact hx
  refine c_one_recovery_aux hx hy hΓ0 hstep (fun S hScard ↦ ?_) (fun S hSsub hr_ne ↦ ?_)
  · have hle : S.card - 1 ≤ k - 1 := Nat.sub_le_sub_right hScard 1
    have hμ : cumulativeCoherence Φ (S.card - 1) < 1 := by
      have hm := cumulativeCoherence_mono Φ hle (by omega)
      linarith [cumulativeCoherence_nonneg Φ k]
    exact mulVec_submatrixCols_injective_of_cumulativeCoherence hΦ hμ
  · have hunion : signalSupport x ∪ S = signalSupport x := Finset.union_eq_left.mpr hSsub
    have hμl : cumulativeCoherence Φ (min (signalSupport x \ S).card (k - 1)) ≤
        cumulativeCoherence Φ (k - 1) :=
      cumulativeCoherence_mono Φ (Nat.min_le_right _ _) (by omega)
    have hμn : cumulativeCoherence Φ (signalSupport x ∪ S).card ≤ cumulativeCoherence Φ k := by
      rw [hunion]
      exact cumulativeCoherence_mono Φ hΛcard hkd
    have hsdiff : (signalSupport x \ S).card ≤ k :=
      (Finset.card_le_card Finset.sdiff_subset).trans hΛcard
    exact weakGreedyRatio_lt_one_of_cumulativeCoherence hΦ hy Finset.Subset.rfl hsdiff rfl hr_ne
      (by linarith)

/-- Single-atom ($c = 1$) exact recovery under mutual coherence $(2k - 1)\mu < 1$: for any
$k$-sparse signal $\boldsymbol{x}$ ($1 \le k$) and any single-atom greedy trajectory starting at
$\Gamma_0 = \emptyset$, the algorithm recovers $\boldsymbol{x}$ and all support atoms within $k$
iterations. -/
theorem bsr_weak_coherence_recovery_c_one_of_mutualCoherence {N d k : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} (hΦ : IsUnitColumnDictionary Φ) (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin N)}
    {Γ : ℕ → Finset (Fin d)}
    (hx : IsSparse k x) (hy : y = Φ.toEuclideanLin x) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k,
      let r := y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
      (r = 0 ∧ Γ (t + 1) = Γ t) ∨
        ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = 1 ∧ Γ (t + 1) = Γ t ∪ Ω ∧
          ∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = 1 →
            blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r)
    (hcoh : (2 * (k : ℝ) - 1) * Φ.mutualCoherence < 1) :
    y - (submatrixCols Φ (Γ k)).toEuclideanLin (pinvLeastSquares Φ (Γ k) y) = 0 ∧
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ k))
          (pinvLeastSquares Φ (Γ k) y) = x ∧
      signalSupport x ⊆ Γ k := by
  have hμ_nn : 0 ≤ Φ.mutualCoherence := Matrix.mutualCoherence_nonneg Φ
  have hΛcard : (signalSupport x).card ≤ k := by
    rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx; exact hx
  refine c_one_recovery_aux hx hy hΓ0 hstep (fun S hScard ↦ ?_) (fun S hSsub hr_ne ↦ ?_)
  · have hle : ((S.card - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have h1 : S.card - 1 ≤ k - 1 := Nat.sub_le_sub_right hScard 1
      have h2 : ((S.card - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_sub hk, Nat.cast_one] at h2
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hμ : cumulativeCoherence Φ (S.card - 1) < 1 := by
      calc
        cumulativeCoherence Φ (S.card - 1)
          ≤ ((S.card - 1 : ℕ) : ℝ) * Φ.mutualCoherence :=
            cumulativeCoherence_le_nat_mul_mutualCoherence hΦ _
        _ ≤ (2 * (k : ℝ) - 1) * Φ.mutualCoherence :=
            mul_le_mul_of_nonneg_right hle hμ_nn
        _ < 1 := hcoh
    exact mulVec_submatrixCols_injective_of_cumulativeCoherence hΦ hμ
  · have hunion : signalSupport x ∪ S = signalSupport x := Finset.union_eq_left.mpr hSsub
    have hl_le : ((min (signalSupport x \ S).card (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : min (signalSupport x \ S).card (k - 1) ≤ k - 1 := Nat.min_le_right _ _
      have h2 : ((min (signalSupport x \ S).card (k - 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr h1
      rwa [Nat.cast_sub hk, Nat.cast_one] at h2
    have hn_le : ((signalSupport x ∪ S).card : ℝ) ≤ k := by
      rw [hunion]; exact_mod_cast hΛcard
    have hsum_coh :
        cumulativeCoherence Φ (min (signalSupport x \ S).card (k - 1)) +
          cumulativeCoherence Φ (signalSupport x ∪ S).card < 1 := by
      have h1 := cumulativeCoherence_le_nat_mul_mutualCoherence hΦ
        (min (signalSupport x \ S).card (k - 1))
      have h2 := cumulativeCoherence_le_nat_mul_mutualCoherence hΦ (signalSupport x ∪ S).card
      have h3 := mul_le_mul_of_nonneg_right hl_le hμ_nn
      have h4 := mul_le_mul_of_nonneg_right hn_le hμ_nn
      linarith
    have hsdiff : (signalSupport x \ S).card ≤ k :=
      (Finset.card_le_card Finset.sdiff_subset).trans hΛcard
    exact weakGreedyRatio_lt_one_of_cumulativeCoherence hΦ hy Finset.Subset.rfl hsdiff rfl hr_ne
      hsum_coh

end Papers.arxiv_2404_00146
