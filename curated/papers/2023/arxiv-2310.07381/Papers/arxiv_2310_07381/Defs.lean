module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.DifferentialPrivacy.PointwiseMaximalLeakage
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.InformationTheory.FDivergence.MutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: Core Definitions and Preliminaries

Core definitions, privacy regions, sub-convex utility functions, mutual information utility,
randomized response mechanisms, and Schur-convexity of randomized response PML for
`arXiv:2310.07381v1` ("Extremal Mechanisms for Pointwise Maximal Leakage", Leonhard Grosse, Sara
Saeidian, Tobias Oechtering, 2023; IEEE TIFS 2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.IsFullSupportOrderedPrior`: full-support, nonincreasing finite prior
  distribution `pX : Fin N → ℝ`.
- `Papers.arxiv_2310_07381.privacyThreshold`, `Papers.arxiv_2310_07381.InPrivacyRegion`:
  privacy region boundaries $\varepsilon_k(P_X)$ and $k$-th privacy region predicate.
- `Papers.arxiv_2310_07381.IsSublinear`, `Papers.arxiv_2310_07381.subconvexUtility`,
  `Papers.arxiv_2310_07381.IsColumnPermInvariant`, `Papers.arxiv_2310_07381.AreColumnEquiv`:
  sub-linear column functionals, sub-convex mechanism utilities (Definition 4), and column
  permutation equivalence (Remark 1).
- `Papers.arxiv_2310_07381.miColumnFunc`, `Papers.arxiv_2310_07381.miUtility`,
  `Papers.arxiv_2310_07381.jointDistMeasure`: mutual information as a sub-convex utility
  matching `InformationTheory.mutualInfo`.
- `Papers.arxiv_2310_07381.rrKernel`,
  `Papers.arxiv_2310_07381.pointwiseMaximalLeakage_rrKernel`,
  `Papers.arxiv_2310_07381.rrMaxPML`, `Papers.arxiv_2310_07381.rrMaxPML_isSchurConvexOn`:
  randomized response mechanism (Definition 5), its PML formula, and Schur-convexity with respect
  to the prior distribution (Proposition 1).

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/preliminaries.tex`: standing assumptions, PML
  preliminaries (`\label{eq:PMLdefRandFunc}`, `\label{eq:simplyfiedPML}` via
  `PaperLib.InformationTheory.DifferentialPrivacy.PointwiseMaximalLeakage`), and majorization
  (`TauCeti.MajorizedBy`, `TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`).
- `sections/regions.tex`: privacy thresholds $\varepsilon_k(P_X)$ and `InPrivacyRegion`.
- `sections/tradeoff_problem.tex`: `\label{def:row-sum-sub-linear}` (`IsSublinear`,
  `subconvexUtility`), `\label{remark:equivalenceclass}` (`AreColumnEquiv`,
  `subconvexUtility_eq_of_areColumnEquiv`), and `\label{eq:epsldpofepspml}` (`rrMaxPML_match`).
- `sections/rr_analysis.tex`: `\label{def:LDP-RR}` (`rrKernel`, `rrKernel_isPureDP`),
  `\label{eq:RRpml}` (`pointwiseMaximalLeakage_rrKernel`), `\label{eq:epspml}` (`rrMaxPML`),
  `\label{prop:epspmlschurconvex}` (`rrMaxPML_isSchurConvexOn`).

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2310_07381

open InformationTheory MeasureTheory ProbabilityTheory Real

section PriorsAndRegions

/-- A finite prior distribution `pX : Fin N → ℝ` has full support and nonincreasing weights:
`IsProbDist pX`, `∀ i, 0 < pX i`, and `Antitone pX`. -/
def IsFullSupportOrderedPrior {N : ℕ} (pX : Fin N → ℝ) : Prop :=
  IsProbDist pX ∧ (∀ i : Fin N, 0 < pX i) ∧ Antitone pX

/-- Unfolding formula for `IsFullSupportOrderedPrior`. -/
lemma isFullSupportOrderedPrior_def {N : ℕ} (pX : Fin N → ℝ) :
    IsFullSupportOrderedPrior pX =
      (IsProbDist pX ∧ (∀ i : Fin N, 0 < pX i) ∧ Antitone pX) := by
  rw [IsFullSupportOrderedPrior]

/-- Characterization of `IsFullSupportOrderedPrior`. -/
@[simp, grind =]
lemma isFullSupportOrderedPrior_iff {N : ℕ} {pX : Fin N → ℝ} :
    IsFullSupportOrderedPrior pX ↔ IsProbDist pX ∧ (∀ i : Fin N, 0 < pX i) ∧ Antitone pX := by
  rw [IsFullSupportOrderedPrior]

/-- Every coordinate of a full-support ordered prior is positive. -/
lemma IsFullSupportOrderedPrior.pos {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) (i : Fin N) : 0 < pX i :=
  (isFullSupportOrderedPrior_iff.mp hpX).2.1 i

/-- Every full-support ordered prior is a finite probability distribution. -/
lemma IsFullSupportOrderedPrior.isProbDist {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) : IsProbDist pX :=
  (isFullSupportOrderedPrior_iff.mp hpX).1

/-- Every full-support ordered prior is antitone (`i ≤ j → pX j ≤ pX i`). -/
lemma IsFullSupportOrderedPrior.antitone {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) : Antitone pX :=
  (isFullSupportOrderedPrior_iff.mp hpX).2.2

/-- A full-support ordered prior forces `0 < N`. -/
lemma IsFullSupportOrderedPrior.card_pos {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) : 0 < N := by
  have hne : Nonempty (Fin N) := hpX.isProbDist.nonempty
  exact Fin.pos hne.some

/-- For an antitone full-support prior on `Fin (N + 1)`, the minimum prior probability is
`pX (Fin.last N)`. -/
lemma IsFullSupportOrderedPrior.minPriorProb_eq {N : ℕ} {pX : Fin (N + 1) → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) :
    minPriorProb pX = pX (Fin.last N) := by
  refine le_antisymm (minPriorProb_le (hpX.pos (Fin.last N))) ?_
  obtain ⟨x, _, hx_eq⟩ := exists_eq_minPriorProb hpX.isProbDist
  rw [← hx_eq]
  exact hpX.antitone (Fin.le_last x)

/-- The $k$-th privacy threshold $\varepsilon_k(P_X) = -\log \sum_{i=1}^{N-k} P_X(x_i)$
(with `Fin N` indexed $0, \dots, N-1$, summing over `i.val < N - k`). -/
noncomputable def privacyThreshold {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) : ℝ :=
  -Real.log (∑ i : Fin N with i.val < N - k, pX i)

/-- Unfolding formula for `privacyThreshold`. -/
lemma privacyThreshold_def {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) :
    privacyThreshold pX k = -Real.log (∑ i : Fin N with i.val < N - k, pX i) := by
  rw [privacyThreshold]

/-- Evaluation of `privacyThreshold`. -/
@[simp, grind =]
lemma privacyThreshold_apply {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) :
    privacyThreshold pX k = -Real.log (∑ i : Fin N with i.val < N - k, pX i) := by
  rw [privacyThreshold]

/-- At `k = 0`, the privacy threshold vanishes for every probability distribution `pX`. -/
lemma privacyThreshold_zero {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX) :
    privacyThreshold pX 0 = 0 := by
  rw [privacyThreshold_apply, Nat.sub_zero]
  have hfilter : Finset.univ.filter (fun i : Fin N ↦ i.val < N) = Finset.univ := by
    ext i
    simp
  rw [hfilter, hpX.sum_eq_one, Real.log_one, neg_zero]

/-- For `k = N - 1` when `N ≥ 1`, `privacyThreshold pX (N - 1) = -log (pX 0)`. -/
lemma privacyThreshold_pred {N : ℕ} (hN : 0 < N) (pX : Fin N → ℝ) :
    privacyThreshold pX (N - 1) = -Real.log (pX ⟨0, hN⟩) := by
  rw [privacyThreshold_apply]
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub]
  have hfilter : Finset.univ.filter (fun i : Fin N ↦ i.val < 1) = {⟨0, hN⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_singleton]

/-- Positivity of the prefix sum $\sum_{i < N - k} P_X(x_i)$ for $k < N$. -/
lemma prefix_sum_pos_of_lt {N : ℕ} {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {k : ℕ} (hk : k < N) :
    0 < ∑ i : Fin N with i.val < N - k, pX i := by
  have hne : (Finset.univ.filter fun i : Fin N ↦ i.val < N - k).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Nat.sub_pos_of_lt hk
  exact Finset.sum_pos (fun i _ ↦ hpX.pos i) hne

/-- The prefix sum $\sum_{i < N - k} P_X(x_i)$ is at most $1$ for any probability distribution. -/
lemma prefix_sum_le_one {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX) (k : ℕ) :
    ∑ i : Fin N with i.val < N - k, pX i ≤ 1 :=
  hpX.sum_finset_le_one _

/-- Privacy thresholds are nonnegative for `k < N`. -/
lemma privacyThreshold_nonneg {N : ℕ} {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {k : ℕ} (hk : k < N) :
    0 ≤ privacyThreshold pX k := by
  rw [privacyThreshold_apply, neg_nonneg]
  exact Real.log_nonpos (prefix_sum_pos_of_lt hpX hk).le (prefix_sum_le_one hpX.isProbDist k)

/-- Privacy thresholds are nondecreasing in `k < N`: `k₁ ≤ k₂ < N → ε_{k₁} ≤ ε_{k₂}`. -/
lemma privacyThreshold_mono {N : ℕ} {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < N) :
    privacyThreshold pX k₁ ≤ privacyThreshold pX k₂ := by
  rw [privacyThreshold_apply, privacyThreshold_apply, neg_le_neg_iff]
  refine Real.log_le_log (prefix_sum_pos_of_lt hpX hk₂) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
    (fun i _ _ ↦ hpX.isProbDist.nonneg i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- For $k < N$, $\exp(-\varepsilon_k(P_X)) = \sum_{i < N - k} P_X(x_i)$. -/
lemma exp_neg_privacyThreshold {N : ℕ} {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {k : ℕ} (hk : k < N) :
    Real.exp (-privacyThreshold pX k) = ∑ i : Fin N with i.val < N - k, pX i := by
  rw [privacyThreshold_apply, neg_neg, Real.exp_log (prefix_sum_pos_of_lt hpX hk)]

/-- For $k < N$, $\exp(\varepsilon_k(P_X)) = (\sum_{i < N - k} P_X(x_i))⁻¹$. -/
lemma exp_privacyThreshold {N : ℕ} {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {k : ℕ} (hk : k < N) :
    Real.exp (privacyThreshold pX k) = (∑ i : Fin N with i.val < N - k, pX i)⁻¹ := by
  rw [privacyThreshold_apply, Real.exp_neg, Real.exp_log (prefix_sum_pos_of_lt hpX hk)]

/-- For any full-support ordered prior on `Fin (N + 1)` with `k ≤ N`, `ε_k(P_X) ≤ ε_max(P_X)`. -/
lemma privacyThreshold_le_maxPMLLeakage {N : ℕ} {pX : Fin (N + 1) → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {k : ℕ} (hk : k ≤ N) :
    privacyThreshold pX k ≤ maxPMLLeakage pX := by
  rw [privacyThreshold_apply, maxPMLLeakage_def, neg_le_neg_iff]
  refine Real.log_le_log (minPriorProb_pos hpX.isProbDist) ?_
  have hmem : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) ∈
      Finset.univ.filter fun i : Fin (N + 1) ↦ i.val < N + 1 - k := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  calc
    minPriorProb pX ≤ pX ⟨0, Nat.succ_pos N⟩ := minPriorProb_le (hpX.pos _)
    _ ≤ ∑ i : Fin (N + 1) with i.val < N + 1 - k, pX i :=
      Finset.single_le_sum (fun i _ ↦ (hpX.pos i).le) hmem

/-- `InPrivacyRegion pX k ε` holds when $1 \le k \le N - 1$ and
$\varepsilon \in [\varepsilon_{k-1}(P_X), \varepsilon_k(P_X))$. -/
def InPrivacyRegion {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  1 ≤ k ∧ k ≤ N - 1 ∧ privacyThreshold pX (k - 1) ≤ ε ∧ ε < privacyThreshold pX k

/-- Unfolding formula for `InPrivacyRegion`. -/
lemma inPrivacyRegion_def {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) (ε : ℝ) :
    InPrivacyRegion pX k ε =
      (1 ≤ k ∧ k ≤ N - 1 ∧ privacyThreshold pX (k - 1) ≤ ε ∧ ε < privacyThreshold pX k) := by
  rw [InPrivacyRegion]

/-- Characterization of `InPrivacyRegion`. -/
@[simp, grind =]
lemma inPrivacyRegion_iff {N : ℕ} {pX : Fin N → ℝ} {k : ℕ} {ε : ℝ} :
    InPrivacyRegion pX k ε ↔
      1 ≤ k ∧ k ≤ N - 1 ∧ privacyThreshold pX (k - 1) ≤ ε ∧ ε < privacyThreshold pX k := by
  rw [InPrivacyRegion]

/-- Every $\varepsilon \in [0, \varepsilon_{N-1}(P_X))$ belongs to a unique privacy region
`k ∈ {1, ..., N - 1}`. -/
lemma existsUnique_inPrivacyRegion {N : ℕ} (hN : 2 ≤ N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_lt : ε < privacyThreshold pX (N - 1)) :
    ∃! k : ℕ, InPrivacyRegion pX k ε := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 (N - 1)).filter fun k ↦ ε < privacyThreshold pX k
  have hmem_last : N - 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, hε_lt⟩
  let k := S.min' ⟨N - 1, hmem_last⟩
  have hk_mem : k ∈ S := S.min'_mem ⟨N - 1, hmem_last⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk_mem
  have hk_lo : privacyThreshold pX (k - 1) ≤ ε := by
    by_cases hk1 : k = 1
    · rw [hk1, Nat.sub_self, privacyThreshold_zero hpX.isProbDist]
      exact hε0
    · by_contra hlt
      push Not at hlt
      have hk1_mem : k - 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hlt⟩
      have hle := S.min'_le (k - 1) hk1_mem
      change k ≤ k - 1 at hle
      omega
  refine ⟨k, inPrivacyRegion_iff.mpr ⟨hk_mem.1.1, hk_mem.1.2, hk_lo, hk_mem.2⟩, ?_⟩
  intro m hm
  rw [inPrivacyRegion_iff] at hm
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · have hm_mem : m ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2.2⟩
    have hle := S.min'_le m hm_mem
    change k ≤ m at hle
    omega
  · rfl
  · have hk_le_pred : k ≤ m - 1 := by omega
    have hm_ltN : m - 1 < N := by omega
    have hthresh : privacyThreshold pX k ≤ privacyThreshold pX (m - 1) :=
      privacyThreshold_mono hpX hk_le_pred hm_ltN
    linarith [hk_mem.2, hthresh, hm.2.2.1]

end PriorsAndRegions

section SublinearAndSubconvex

/-- A function `μ : (X → ℝ) → ℝ` is **sub-linear** on the nonnegative cone `{x | ∀ i, 0 ≤ x i}` if
it is positively homogeneous ($\mu(\lambda x) = \lambda \mu(x)$ for $\lambda \ge 0$) and
subadditive ($\mu(x + y) \le \mu(x) + \mu(y)$ for $x, y \ge 0$). -/
def IsSublinear {X : Type*} (μ : (X → ℝ) → ℝ) : Prop :=
  (∀ (c : ℝ), 0 ≤ c → ∀ x : X → ℝ, (∀ i, 0 ≤ x i) → μ (c • x) = c * μ x) ∧
    (∀ x y : X → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → μ (x + y) ≤ μ x + μ y)

/-- Unfolding formula for `IsSublinear`. -/
lemma isSublinear_def {X : Type*} (μ : (X → ℝ) → ℝ) :
    IsSublinear μ =
      ((∀ (c : ℝ), 0 ≤ c → ∀ x : X → ℝ, (∀ i, 0 ≤ x i) → μ (c • x) = c * μ x) ∧
        (∀ x y : X → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → μ (x + y) ≤ μ x + μ y)) := by
  rw [IsSublinear]

/-- Characterization of `IsSublinear`. -/
@[simp, grind =]
lemma isSublinear_iff {X : Type*} {μ : (X → ℝ) → ℝ} :
    IsSublinear μ ↔
      (∀ (c : ℝ), 0 ≤ c → ∀ x : X → ℝ, (∀ i, 0 ≤ x i) → μ (c • x) = c * μ x) ∧
        (∀ x y : X → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → μ (x + y) ≤ μ x + μ y) := by
  rw [IsSublinear]

/-- Positive homogeneity extracted from `IsSublinear`. -/
lemma IsSublinear.smul {X : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ)
    {c : ℝ} (hc : 0 ≤ c) {x : X → ℝ} (hx : ∀ i, 0 ≤ x i) :
    μ (c • x) = c * μ x :=
  (isSublinear_iff.mp hμ).1 c hc x hx

/-- Subadditivity extracted from `IsSublinear`. -/
lemma IsSublinear.add_le {X : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ)
    {x y : X → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    μ (x + y) ≤ μ x + μ y :=
  (isSublinear_iff.mp hμ).2 x y hx hy

/-- A sub-linear function vanishes at the zero vector. -/
lemma IsSublinear.map_zero {X : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ) :
    μ 0 = 0 := by
  have h := hμ.smul le_rfl (fun _ : X ↦ le_rfl)
  simpa using h

/-- Finite sum subadditivity for `IsSublinear` over nonnegative vectors. -/
lemma IsSublinear.sum_le {X Y : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ)
    (s : Finset Y) (v : Y → X → ℝ) (hv : ∀ y ∈ s, ∀ i, 0 ≤ v y i) :
    μ (∑ y ∈ s, v y) ≤ ∑ y ∈ s, μ (v y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : ∀ i, 0 ≤ v a i := hv a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i, 0 ≤ (∑ y ∈ s, v y) i := fun i ↦ by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun y hy ↦ hv y (Finset.mem_insert_of_mem hy) i
    exact (hμ.add_le ha_nn hs_nn).trans
      (add_le_add le_rfl (ih fun y hy ↦ hv y (Finset.mem_insert_of_mem hy)))

/-- Every sub-linear function is convex on the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
lemma IsSublinear.convexOn_nonneg {X : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ) :
    ConvexOn ℝ {x : X → ℝ | ∀ i, 0 ≤ x i} μ := by
  refine ⟨fun x hx y hy a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    fun x hx y hy a b ha hb _ ↦ ?_⟩
  have hax : ∀ i, 0 ≤ (a • x) i := fun i ↦ mul_nonneg ha (hx i)
  have hby : ∀ i, 0 ≤ (b • y) i := fun i ↦ mul_nonneg hb (hy i)
  calc
    μ (a • x + b • y) ≤ μ (a • x) + μ (b • y) := hμ.add_le hax hby
    _ = a * μ x + b * μ y := by rw [hμ.smul ha hx, hμ.smul hb hy]

/-- Every finite weighted combination of nonnegative vectors satisfies
$\mu(\sum_y c_y v_y) \le \sum_y c_y \mu(v_y)$ for $c_y \ge 0$. -/
lemma IsSublinear.sum_smul_le {X Y : Type*} {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ)
    (s : Finset Y) (c : Y → ℝ) (v : Y → X → ℝ) (hc : ∀ y ∈ s, 0 ≤ c y)
    (hv : ∀ y ∈ s, ∀ i, 0 ≤ v y i) :
    μ (∑ y ∈ s, c y • v y) ≤ ∑ y ∈ s, c y * μ (v y) := by
  calc
    μ (∑ y ∈ s, c y • v y) ≤ ∑ y ∈ s, μ (c y • v y) :=
      hμ.sum_le s (fun y ↦ c y • v y) fun y hy i ↦ mul_nonneg (hc y hy) (hv y hy i)
    _ = ∑ y ∈ s, c y * μ (v y) :=
      Finset.sum_congr rfl fun y hy ↦ hμ.smul (hc y hy) (hv y hy)

/-- A **sub-convex utility function** (Definition 4) evaluated at a mechanism matrix
`P : X → Y → ℝ` is $U(\bm P) = \sum_{y \in Y} \mu(\bm P_y)$, where $\bm P_y(x) = P(x, y)$. -/
def subconvexUtility {X Y : Type*} [Fintype Y] (μ : (X → ℝ) → ℝ) (P : X → Y → ℝ) : ℝ :=
  ∑ y : Y, μ (fun x ↦ P x y)

/-- Unfolding formula for `subconvexUtility`. -/
lemma subconvexUtility_def {X Y : Type*} [Fintype Y] (μ : (X → ℝ) → ℝ) (P : X → Y → ℝ) :
    subconvexUtility μ P = ∑ y : Y, μ (fun x ↦ P x y) := by
  rw [subconvexUtility]

/-- Evaluation lemma for `subconvexUtility`. -/
@[simp, grind =]
lemma subconvexUtility_apply {X Y : Type*} [Fintype Y] (μ : (X → ℝ) → ℝ) (P : X → Y → ℝ) :
    subconvexUtility μ P = ∑ y : Y, μ (fun x ↦ P x y) := by
  rw [subconvexUtility]

/-- Sub-convex utility is convex on nonnegative mechanisms `{P | ∀ x y, 0 ≤ P x y}`. -/
lemma IsSublinear.convexOn_subconvexUtility {X Y : Type*} [Fintype Y] {μ : (X → ℝ) → ℝ}
    (hμ : IsSublinear μ) :
    ConvexOn ℝ {P : X → Y → ℝ | ∀ x y, 0 ≤ P x y} (subconvexUtility μ) := by
  refine ⟨fun P hP Q hQ a b ha hb _ x y ↦
      add_nonneg (mul_nonneg ha (hP x y)) (mul_nonneg hb (hQ x y)),
    fun P hP Q hQ a b ha hb hab ↦ ?_⟩
  simp only [subconvexUtility_apply]
  have hcol (y : Y) :
      μ (fun x ↦ (a • P + b • Q) x y) ≤ a * μ (fun x ↦ P x y) + b * μ (fun x ↦ Q x y) := by
    have hfun : (fun x ↦ (a • P + b • Q) x y) = a • (fun x ↦ P x y) + b • (fun x ↦ Q x y) := rfl
    rw [hfun]
    exact hμ.convexOn_nonneg.2 (fun x ↦ hP x y) (fun x ↦ hQ x y) ha hb hab
  calc
    ∑ y : Y, μ (fun x ↦ (a • P + b • Q) x y)
        ≤ ∑ y : Y, (a * μ (fun x ↦ P x y) + b * μ (fun x ↦ Q x y)) :=
          Finset.sum_le_sum fun y _ ↦ hcol y
    _ = a • (∑ y : Y, μ (fun x ↦ P x y)) + b • (∑ y : Y, μ (fun x ↦ Q x y)) := by
          simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Data-processing inequality for sub-convex utility functions**:
for any sub-linear `μ`, nonnegative kernel `P`, and discrete Markov kernel `W : Y → Z → ℝ`,
`subconvexUtility μ (compKernel P W) ≤ subconvexUtility μ P`. -/
theorem IsSublinear.subconvexUtility_compKernel_le {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {μ : (X → ℝ) → ℝ} (hμ : IsSublinear μ) {P : X → Y → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {W : Y → Z → ℝ} (hW : IsDiscreteMarkovKernel W) :
    subconvexUtility μ (compKernel P W) ≤ subconvexUtility μ P := by
  simp only [subconvexUtility_apply]
  have hcol (z : Z) : μ (fun x ↦ compKernel P W x z) ≤ ∑ y : Y, W y z * μ (fun x ↦ P x y) := by
    have hvec : (fun x ↦ compKernel P W x z) = ∑ y : Y, W y z • fun x ↦ P x y := by
      ext x
      simp only [compKernel_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hvec]
    exact hμ.sum_smul_le Finset.univ (fun y ↦ W y z) (fun y x ↦ P x y)
      (fun y _ ↦ hW.nonneg y z) (fun y _ x ↦ hP x y)
  calc
    ∑ z : Z, μ (fun x ↦ compKernel P W x z)
        ≤ ∑ z : Z, ∑ y : Y, W y z * μ (fun x ↦ P x y) := Finset.sum_le_sum fun z _ ↦ hcol z
    _ = ∑ y : Y, (∑ z : Z, W y z) * μ (fun x ↦ P x y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Y, μ (fun x ↦ P x y) := by
          refine Finset.sum_congr rfl fun y _ ↦ by rw [hW.sum_eq_one y, one_mul]

/-- A column functional `μ : (Fin N → ℝ) → ℝ` is **permutation-symmetric** (Remark / Theorem 4)
if it is invariant under coordinate permutations of its input vector. -/
def IsColumnPermInvariant {N : ℕ} (μ : (Fin N → ℝ) → ℝ) : Prop :=
  TauCeti.IsPermInvariant μ

/-- Unfolding formula for `IsColumnPermInvariant`. -/
lemma isColumnPermInvariant_def {N : ℕ} (μ : (Fin N → ℝ) → ℝ) :
    IsColumnPermInvariant μ = TauCeti.IsPermInvariant μ := by
  rw [IsColumnPermInvariant]

/-- Characterization of `IsColumnPermInvariant`. -/
@[simp, grind =]
lemma isColumnPermInvariant_iff {N : ℕ} {μ : (Fin N → ℝ) → ℝ} :
    IsColumnPermInvariant μ ↔ ∀ (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)), μ (v ∘ σ) = μ v := by
  rw [IsColumnPermInvariant, TauCeti.isPermInvariant_iff]

/-- Two mechanisms `P Q : X → Y → ℝ` are **column-permutation equivalent** (`P ~ Q`, Remark 1)
if there is a bijection `σ : Equiv.Perm Y` permuting columns such that `Q x y = P x (σ y)`. -/
def AreColumnEquiv {X Y : Type*} (P Q : X → Y → ℝ) : Prop :=
  ∃ σ : Equiv.Perm Y, ∀ x y, Q x y = P x (σ y)

/-- Unfolding formula for `AreColumnEquiv`. -/
lemma areColumnEquiv_def {X Y : Type*} (P Q : X → Y → ℝ) :
    AreColumnEquiv P Q = ∃ σ : Equiv.Perm Y, ∀ x y, Q x y = P x (σ y) := by
  rw [AreColumnEquiv]

/-- Characterization of `AreColumnEquiv`. -/
@[simp, grind =]
lemma areColumnEquiv_iff {X Y : Type*} {P Q : X → Y → ℝ} :
    AreColumnEquiv P Q ↔ ∃ σ : Equiv.Perm Y, ∀ x y, Q x y = P x (σ y) := by
  rw [AreColumnEquiv]

lemma AreColumnEquiv.refl {X Y : Type*} (P : X → Y → ℝ) : AreColumnEquiv P P :=
  areColumnEquiv_iff.mpr ⟨Equiv.refl Y, fun _ _ ↦ rfl⟩

lemma AreColumnEquiv.symm {X Y : Type*} {P Q : X → Y → ℝ} (h : AreColumnEquiv P Q) :
    AreColumnEquiv Q P := by
  obtain ⟨σ, hσ⟩ := areColumnEquiv_iff.mp h
  exact areColumnEquiv_iff.mpr ⟨σ.symm, fun x y ↦ by simpa using (hσ x (σ.symm y)).symm⟩

lemma AreColumnEquiv.trans {X Y : Type*} {P Q R : X → Y → ℝ} (h1 : AreColumnEquiv P Q)
    (h2 : AreColumnEquiv Q R) : AreColumnEquiv P R := by
  obtain ⟨σ₁, hσ₁⟩ := areColumnEquiv_iff.mp h1
  obtain ⟨σ₂, hσ₂⟩ := areColumnEquiv_iff.mp h2
  exact areColumnEquiv_iff.mpr ⟨σ₁ * σ₂, fun x y ↦ by rw [hσ₂ x y, hσ₁ x (σ₂ y)]; rfl⟩

/-- **Remark 1 (`remark:equivalenceclass`)**: column-permutation equivalent mechanisms achieve the
exact same utility for any sub-convex utility function. -/
theorem subconvexUtility_eq_of_areColumnEquiv {X Y : Type*} [Fintype Y] (μ : (X → ℝ) → ℝ)
    {P Q : X → Y → ℝ} (hPQ : AreColumnEquiv P Q) :
    subconvexUtility μ Q = subconvexUtility μ P := by
  obtain ⟨σ, hσ⟩ := areColumnEquiv_iff.mp hPQ
  simp only [subconvexUtility_apply]
  have hfun : (fun y ↦ μ (fun x ↦ Q x y)) = fun y ↦ μ (fun x ↦ P x (σ y)) := by
    ext y; congr 1; ext x; exact hσ x y
  rw [hfun]
  exact Equiv.sum_comp σ (fun y ↦ μ (fun x ↦ P x y))

end SublinearAndSubconvex

section MutualInformationUtility

/-- The column functional
`μ_I(v) = ∑ x, pX x * v x * Real.log (v x / ∑ x', pX x' * v x')`
inducing the Shannon mutual information $I(X; Y)$ as `subconvexUtility (miColumnFunc pX) P`. -/
noncomputable def miColumnFunc {X : Type*} [Fintype X] (pX : X → ℝ) (v : X → ℝ) : ℝ :=
  ∑ x : X, pX x * v x * Real.log (v x / (∑ x' : X, pX x' * v x'))

/-- Unfolding formula for `miColumnFunc`. -/
lemma miColumnFunc_def {X : Type*} [Fintype X] (pX : X → ℝ) (v : X → ℝ) :
    miColumnFunc pX v =
      ∑ x : X, pX x * v x * Real.log (v x / (∑ x' : X, pX x' * v x')) := by
  rw [miColumnFunc]

/-- Evaluation lemma for `miColumnFunc`. -/
@[simp, grind =]
lemma miColumnFunc_apply {X : Type*} [Fintype X] (pX : X → ℝ) (v : X → ℝ) :
    miColumnFunc pX v =
      ∑ x : X, pX x * v x * Real.log (v x / (∑ x' : X, pX x' * v x')) := by
  rw [miColumnFunc]

/-- Mutual information utility $U_I(\bm P) = \sum_{y \in Y} \mu_I(\bm P_y)$ for prior `pX` and
mechanism `P`. -/
noncomputable def miUtility {X Y : Type*} [Fintype X] [Fintype Y] (pX : X → ℝ)
    (P : X → Y → ℝ) : ℝ :=
  subconvexUtility (miColumnFunc pX) P

/-- Unfolding formula for `miUtility`. -/
lemma miUtility_def {X Y : Type*} [Fintype X] [Fintype Y] (pX : X → ℝ) (P : X → Y → ℝ) :
    miUtility pX P = subconvexUtility (miColumnFunc pX) P := by
  rw [miUtility]

/-- Evaluation lemma for `miUtility`. -/
@[simp, grind =]
lemma miUtility_apply {X Y : Type*} [Fintype X] [Fintype Y] (pX : X → ℝ) (P : X → Y → ℝ) :
    miUtility pX P = subconvexUtility (miColumnFunc pX) P := by
  rw [miUtility]

/-- Nonnegativity of `miColumnFunc pX v` whenever `pX` is a probability distribution and `v ≥ 0`. -/
lemma miColumnFunc_nonneg {X : Type*} [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX)
    {v : X → ℝ} (hv : ∀ x, 0 ≤ v x) :
    0 ≤ miColumnFunc pX v := by
  let S := ∑ x' : X, pX x' * v x'
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hpX.nonneg x') (hv x')
  by_cases hS : S = 0
  · rw [miColumnFunc_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    have hx0 : pX x * v x = 0 := by
      have hle : pX x * v x ≤ S := Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (hpX.nonneg z) (hv z)) (Finset.mem_univ x)
      exact le_antisymm (hle.trans hS.le) (mul_nonneg (hpX.nonneg x) (hv x))
    simp [hx0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS)
    have hlog_ineq : ∀ x : X, pX x * v x - pX x * S ≤ pX x * v x * Real.log (v x / S) := by
      intro x
      by_cases hvx : v x = 0
      · simp only [hvx, mul_zero, zero_div, Real.log_zero, zero_sub, neg_nonpos]
        exact mul_nonneg (hpX.nonneg x) hS_pos.le
      · have hvx_pos : 0 < v x := lt_of_le_of_ne (hv x) (Ne.symm hvx)
        have h1 : 1 - S / v x ≤ Real.log (v x / S) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hS_pos hvx_pos)
          rw [show Real.log (S / v x) = -Real.log (v x / S) from by
            rw [← Real.log_inv, inv_div]] at h
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hpX.nonneg x) hvx_pos.le)
        have hlhs : pX x * v x * (1 - S / v x) = pX x * v x - pX x * S := by
          field_simp [hvx_pos.ne']
        rwa [hlhs] at hmul
    have hsum : ∑ x : X, (pX x * v x - pX x * S) ≤ miColumnFunc pX v := by
      rw [miColumnFunc_apply]
      exact Finset.sum_le_sum fun x _ ↦ hlog_ineq x
    have hzero : ∑ x : X, (pX x * v x - pX x * S) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpX.sum_eq_one, one_mul]
      change S - S = 0
      ring
    linarith

private lemma log_sum_ineq_two {u v Su Sv : ℝ} (hu : 0 < u) (hSu : 0 < Su)
    (hv : 0 < v) (hSv : 0 < Sv) :
    (u + v) * Real.log ((u + v) / (Su + Sv)) ≤ u * Real.log (u / Su) + v * Real.log (v / Sv) := by
  have ha_le : u * (Real.log ((u + v) / (Su + Sv)) - Real.log (u / Su)) ≤
      u * (((u + v) / (Su + Sv)) / (u / Su) - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    rw [← Real.log_div (div_pos (add_pos hu hv) (add_pos hSu hSv)).ne' (div_pos hu hSu).ne']
    exact Real.log_le_sub_one_of_pos
      (div_pos (div_pos (add_pos hu hv) (add_pos hSu hSv)) (div_pos hu hSu))
  have hb_le : v * (Real.log ((u + v) / (Su + Sv)) - Real.log (v / Sv)) ≤
      v * (((u + v) / (Su + Sv)) / (v / Sv) - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    rw [← Real.log_div (div_pos (add_pos hu hv) (add_pos hSu hSv)).ne' (div_pos hv hSv).ne']
    exact Real.log_le_sub_one_of_pos
      (div_pos (div_pos (add_pos hu hv) (add_pos hSu hSv)) (div_pos hv hSv))
  have hrhs_zero :
      u * (((u + v) / (Su + Sv)) / (u / Su) - 1) +
        v * (((u + v) / (Su + Sv)) / (v / Sv) - 1) = 0 := by
    field_simp [hu.ne', hv.ne', hSu.ne', hSv.ne', (add_pos hSu hSv).ne']
    ring
  linarith

/-- For any probability distribution `pX`, the mutual information column functional
`miColumnFunc pX` is sub-linear on `{v | ∀ x, 0 ≤ v x}`. -/
lemma isSublinear_miColumnFunc {X : Type*} [Fintype X] {pX : X → ℝ} (hpX : IsProbDist pX) :
    IsSublinear (miColumnFunc pX) := by
  rw [isSublinear_iff]
  refine ⟨fun c hc v hv ↦ ?_, fun u v hu hv ↦ ?_⟩
  · by_cases hc0 : c = 0
    · subst hc0; simp [miColumnFunc_apply]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      simp only [miColumnFunc_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hden : ∑ x' : X, pX x' * (c * v x') = c * ∑ x' : X, pX x' * v x' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ by ring
      rw [hden, mul_div_mul_left _ _ hc_pos.ne']
      ring
  · simp only [miColumnFunc_apply, Pi.add_apply]
    let Su := ∑ x' : X, pX x' * u x'
    let Sv := ∑ x' : X, pX x' * v x'
    have hS_eq : ∑ x' : X, pX x' * (u x' + v x') = Su + Sv := by
      simp only [Su, Sv, mul_add, Finset.sum_add_distrib]
    simp_rw [hS_eq]
    change ∑ x : X, pX x * (u x + v x) * Real.log ((u x + v x) / (Su + Sv)) ≤
      (∑ x : X, pX x * u x * Real.log (u x / Su)) +
        ∑ x : X, pX x * v x * Real.log (v x / Sv)
    rw [← Finset.sum_add_distrib (f := fun x : X ↦ pX x * u x * Real.log (u x / Su))
      (g := fun x : X ↦ pX x * v x * Real.log (v x / Sv))]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hpx : pX x = 0
    · simp [hpx]
    · have hpx_pos : 0 < pX x := lt_of_le_of_ne (hpX.nonneg x) (Ne.symm hpx)
      have hu_le : pX x * u x ≤ Su := Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (hpX.nonneg z) (hu z)) (Finset.mem_univ x)
      have hv_le : pX x * v x ≤ Sv := Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (hpX.nonneg z) (hv z)) (Finset.mem_univ x)
      by_cases hu0 : u x = 0
      · by_cases hv0 : v x = 0
        · simp [hu0, hv0]
        · have hv_pos : 0 < v x := lt_of_le_of_ne (hv x) (Ne.symm hv0)
          have hSv_pos : 0 < Sv := lt_of_lt_of_le (mul_pos hpx_pos hv_pos) hv_le
          have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hpX.nonneg x') (hu x')
          have hdiv_le : v x / (Su + Sv) ≤ v x / Sv :=
            div_le_div_of_nonneg_left hv_pos.le hSv_pos (by linarith)
          have hlog : Real.log (v x / (Su + Sv)) ≤ Real.log (v x / Sv) :=
            Real.log_le_log (div_pos hv_pos (by linarith)) hdiv_le
          simp only [hu0, zero_add, mul_zero, zero_mul]
          exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hpx_pos.le hv_pos.le)
      · by_cases hv0 : v x = 0
        · have hu_pos : 0 < u x := lt_of_le_of_ne (hu x) (Ne.symm hu0)
          have hSu_pos : 0 < Su := lt_of_lt_of_le (mul_pos hpx_pos hu_pos) hu_le
          have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hpX.nonneg x') (hv x')
          have hdiv_le : u x / (Su + Sv) ≤ u x / Su :=
            div_le_div_of_nonneg_left hu_pos.le hSu_pos (by linarith)
          have hlog : Real.log (u x / (Su + Sv)) ≤ Real.log (u x / Su) :=
            Real.log_le_log (div_pos hu_pos (by linarith)) hdiv_le
          simp only [hv0, add_zero, mul_zero, zero_mul]
          exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hpx_pos.le hu_pos.le)
        · have hu_pos : 0 < u x := lt_of_le_of_ne (hu x) (Ne.symm hu0)
          have hv_pos : 0 < v x := lt_of_le_of_ne (hv x) (Ne.symm hv0)
          have hSu_pos : 0 < Su := lt_of_lt_of_le (mul_pos hpx_pos hu_pos) hu_le
          have hSv_pos : 0 < Sv := lt_of_lt_of_le (mul_pos hpx_pos hv_pos) hv_le
          have hls := log_sum_ineq_two hu_pos hSu_pos hv_pos hSv_pos
          have hmul := mul_le_mul_of_nonneg_left hls hpx_pos.le
          linarith

/-- For a uniform prior `pX = fun _ ↦ 1 / N`, `miColumnFunc pX` is permutation-invariant. -/
lemma miColumnFunc_isColumnPermInvariant_uniform {N : ℕ} :
    IsColumnPermInvariant (miColumnFunc (fun _ : Fin N ↦ (1 / (N : ℝ)))) := by
  rw [isColumnPermInvariant_iff]
  intro v σ
  simp only [miColumnFunc_apply, Function.comp_apply]
  have hden : ∑ x' : Fin N, (1 / (N : ℝ)) * v (σ x') = ∑ x' : Fin N, (1 / (N : ℝ)) * v x' :=
    Equiv.sum_comp σ (fun x' ↦ (1 / (N : ℝ)) * v x')
  rw [hden]
  exact Equiv.sum_comp σ
    (fun x ↦ (1 / (N : ℝ)) * v x * Real.log (v x / ∑ x', (1 / (N : ℝ)) * v x'))

/-- Joint probability distribution $P_{XY}(x, y) = P_X(x) P(x, y)$ as a `PMF (X × Y)`. -/
noncomputable def jointPMF {X Y : Type*} [Fintype X] [Fintype Y] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : IsDiscreteMarkovKernel P) : PMF (X × Y) :=
  PMF.ofFintype (fun xy ↦ ENNReal.ofReal (pX xy.1 * P xy.1 xy.2)) <| by
    have hnn : ∀ xy ∈ (Finset.univ : Finset (X × Y)), 0 ≤ pX xy.1 * P xy.1 xy.2 :=
      fun xy _ ↦ mul_nonneg (hpX.nonneg xy.1) (hP.nonneg xy.1 xy.2)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have hsum : ∑ xy : X × Y, pX xy.1 * P xy.1 xy.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hP.sum_eq_one, mul_one, hpX.sum_eq_one]
    rw [hsum, ENNReal.ofReal_one]

/-- The real-valued joint measure associated with `pX` and `P` on `X × Y`. -/
noncomputable def jointDistMeasure {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : IsDiscreteMarkovKernel P) : Measure (X × Y) :=
  (jointPMF hpX hP).toMeasure

instance {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    {pX : X → ℝ} {P : X → Y → ℝ} (hpX : IsProbDist pX) (hP : IsDiscreteMarkovKernel P) :
    IsProbabilityMeasure (jointDistMeasure hpX hP) := by
  rw [jointDistMeasure]
  infer_instance

/-- **Mutual information bridge**: `miUtility pX P` equals
`(InformationTheory.mutualInfo (jointDistMeasure hpX hP)).toReal` and agrees with
`D_KL(P_{XY} || P_X × P_Y)`. -/
theorem miUtility_eq_mutualInfo_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : IsDiscreteMarkovKernel P) :
    miUtility pX P = (InformationTheory.mutualInfo (jointDistMeasure hpX hP)).toReal := by
  classical
  let ρ := jointDistMeasure hpX hP
  have hρ_sing : ∀ x y, ρ.real {(x, y)} = pX x * P x y := by
    intro x y
    change ((jointPMF hpX hP).toMeasure).real {(x, y)} = pX x * P x y
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      jointPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hpX.nonneg x) (hP.nonneg x y))]
  have hfst : ∀ x, ρ.fst.real {x} = pX x := by
    intro x
    rw [Measure.real, Measure.fst_apply (measurableSet_singleton x),
      ← MeasureTheory.measureReal_def]
    have hpre : Prod.fst ⁻¹' ({x} : Set X) =
        ((Finset.univ.image fun y : Y ↦ (x, y) : Finset (X × Y)) : Set (X × Y)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, measureReal_finset_eq_sum_singleton, Finset.sum_image]
    · simp_rw [hρ_sing, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
    · intro y₁ _ y₂ _ heq; exact (Prod.ext_iff.mp heq).2
  have hsnd : ∀ y, ρ.snd.real {y} = outputMarginal pX P y := by
    intro y
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
      ← MeasureTheory.measureReal_def]
    have hpre : Prod.snd ⁻¹' ({y} : Set Y) =
        ((Finset.univ.image fun x : X ↦ (x, y) : Finset (X × Y)) : Set (X × Y)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, measureReal_finset_eq_sum_singleton, Finset.sum_image]
    · simp_rw [hρ_sing, outputMarginal_apply]
    · intro x₁ _ x₂ _ heq; exact (Prod.ext_iff.mp heq).1
  rw [← InformationTheory.fMutualInfo_mul_log ρ,
    InformationTheory.fMutualInfo_eq_sum_of_fintype
      Real.convexOn_mul_log (by simp) Real.continuous_mul_log.continuousWithinAt ρ]
  have hmi_eq : (∑ x : X, ∑ y : Y, (ρ.fst.real {x} * ρ.snd.real {y}) *
      ((ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})) *
        Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})))) = miUtility pX P := by
    have hrhs : miUtility pX P = ∑ x : X, ∑ y : Y,
        pX x * P x y * Real.log (P x y / ∑ x' : X, pX x' * P x' y) := by
      rw [miUtility_apply, subconvexUtility_apply]
      simp_rw [miColumnFunc_apply]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hρ_sing, hfst, hsnd, outputMarginal_apply]
    by_cases hpx : pX x = 0
    · simp [hpx]
    · by_cases hPy : ∑ x' : X, pX x' * P x' y = 0
      · have hterm0 : pX x * P x y = 0 := by
          have hle : pX x * P x y ≤ ∑ x' : X, pX x' * P x' y := Finset.single_le_sum
            (fun z _ ↦ mul_nonneg (hpX.nonneg z) (hP.nonneg z y)) (Finset.mem_univ x)
          exact le_antisymm (hle.trans hPy.le) (mul_nonneg (hpX.nonneg x) (hP.nonneg x y))
        simp [hPy, hterm0]
      · have harg : (pX x * P x y) / (pX x * ∑ x' : X, pX x' * P x' y) =
            P x y / ∑ x' : X, pX x' * P x' y := by
          field_simp [hpx]
        rw [harg]
        field_simp [hpx, hPy]
  have hsum_nn : 0 ≤ ∑ x : X, ∑ y : Y, (ρ.fst.real {x} * ρ.snd.real {y}) *
      ((ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y})) *
        Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}))) := by
    rw [hmi_eq, miUtility_apply, subconvexUtility_apply]
    exact Finset.sum_nonneg fun y _ ↦ miColumnFunc_nonneg hpX fun x ↦ hP.nonneg x y
  rw [ENNReal.toReal_ofReal hsum_nn, hmi_eq]

end MutualInformationUtility

section RandomizedResponse

/-- The randomized response mechanism `rrKernel N εr : Fin N → Fin N → ℝ` (Definition 5):
diagonal entries $e^{\varepsilon_r} / (N - 1 + e^{\varepsilon_r})$ and off-diagonal entries
$1 / (N - 1 + e^{\varepsilon_r})$. -/
noncomputable def rrKernel (N : ℕ) (εr : ℝ) (i j : Fin N) : ℝ :=
  if i = j then Real.exp εr / ((N - 1 : ℝ) + Real.exp εr)
  else 1 / ((N - 1 : ℝ) + Real.exp εr)

/-- Unfolding formula for `rrKernel`. -/
lemma rrKernel_def (N : ℕ) (εr : ℝ) :
    rrKernel N εr = fun i j ↦
      if i = j then Real.exp εr / ((N - 1 : ℝ) + Real.exp εr)
      else 1 / ((N - 1 : ℝ) + Real.exp εr) := by
  ext i j
  rw [rrKernel]

/-- Coordinatewise evaluation of `rrKernel`. -/
@[simp, grind =]
lemma rrKernel_apply (N : ℕ) (εr : ℝ) (i j : Fin N) :
    rrKernel N εr i j =
      if i = j then Real.exp εr / ((N - 1 : ℝ) + Real.exp εr)
      else 1 / ((N - 1 : ℝ) + Real.exp εr) := by
  rw [rrKernel]

private lemma rr_denom_pos {N : ℕ} (hN : 0 < N) (εr : ℝ) :
    0 < (N - 1 : ℝ) + Real.exp εr := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [Real.exp_pos εr]

/-- For `N ≥ 1`, `rrKernel N εr` is a valid discrete Markov kernel. -/
lemma rrKernel_isDiscreteMarkovKernel {N : ℕ} (hN : 0 < N) (εr : ℝ) :
    IsDiscreteMarkovKernel (rrKernel N εr) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  have hden : 0 < (N - 1 : ℝ) + Real.exp εr := rr_denom_pos hN εr
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · simp only [rrKernel_apply, eq_true hij, ↓reduceIte]
      exact (div_pos (Real.exp_pos εr) hden).le
    · simp only [rrKernel_apply, eq_false hij, ↓reduceIte]
      exact (div_pos zero_lt_one hden).le
  · calc
      ∑ j : Fin N, rrKernel N εr i j
          = rrKernel N εr i i + ∑ j ∈ Finset.univ.erase i, rrKernel N εr i j :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ rrKernel N εr i j) (Finset.mem_univ i)).symm
      _ = Real.exp εr / ((N - 1 : ℝ) + Real.exp εr) +
            ∑ j ∈ Finset.univ.erase i, 1 / ((N - 1 : ℝ) + Real.exp εr) := by
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hne]
      _ = Real.exp εr / ((N - 1 : ℝ) + Real.exp εr) +
            ((N - 1 : ℝ)) * (1 / ((N - 1 : ℝ) + Real.exp εr)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      _ = 1 := by
          field_simp [hden.ne']
          ring

/-- `rrKernel N εr` satisfies $\varepsilon_r$-pure local differential privacy
for $\varepsilon_r \ge 0$. -/
lemma rrKernel_isPureDP {N : ℕ} (hN : 0 < N) {εr : ℝ} (hε : 0 ≤ εr) :
    IsPureDP (· ≠ ·) (rrKernel N εr) εr := by
  rw [isPureDP_iff_pointwise]
  have hden : 0 < (N - 1 : ℝ) + Real.exp εr := rr_denom_pos hN εr
  have hexp1 : 1 ≤ Real.exp εr := Real.one_le_exp hε
  intro x x' hxx' y
  by_cases hxy : x = y <;> by_cases hx'y : x' = y
  · exact absurd (hxy.trans hx'y.symm) hxx'
  · simp only [rrKernel_apply, eq_true hxy, eq_false hx'y, ↓reduceIte]
    rw [mul_one_div]
  · simp only [rrKernel_apply, eq_false hxy, eq_true hx'y, ↓reduceIte]
    rw [mul_div_assoc']
    calc
      1 / ((N - 1 : ℝ) + Real.exp εr) ≤ Real.exp εr / ((N - 1 : ℝ) + Real.exp εr) :=
        div_le_div_of_nonneg_right hexp1 hden.le
      _ ≤ (Real.exp εr * Real.exp εr) / ((N - 1 : ℝ) + Real.exp εr) := by
        refine div_le_div_of_nonneg_right ?_ hden.le
        nlinarith [Real.exp_pos εr]
  · simp only [rrKernel_apply, eq_false hxy, eq_false hx'y, ↓reduceIte]
    exact le_mul_of_one_le_left (div_pos zero_lt_one hden).le hexp1

/-- The randomized response kernel is doubly stochastic (every column sums to 1). -/
lemma rrKernel_col_sum {N : ℕ} (hN : 0 < N) (εr : ℝ) (j : Fin N) :
    ∑ i : Fin N, rrKernel N εr i j = 1 := by
  have hsym : ∀ i : Fin N, rrKernel N εr i j = rrKernel N εr j i := by
    intro i; simp only [rrKernel_apply, eq_comm]
  simp_rw [hsym]
  exact (rrKernel_isDiscreteMarkovKernel hN εr).sum_eq_one j

/-- The PML of randomized response at outcome `j` (Eq. (7), `eq:RRpml`) equals
`εr - Real.log ((Real.exp εr - 1) * pX j + 1)` when `0 ≤ εr` and `0 < pX j`. -/
theorem pointwiseMaximalLeakage_rrKernel {N : ℕ} (hN : 0 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {εr : ℝ} (hε : 0 ≤ εr) (j : Fin N) :
    pointwiseMaximalLeakage pX (rrKernel N εr) j =
      εr - Real.log ((Real.exp εr - 1) * pX j + 1) := by
  have hden : 0 < (N - 1 : ℝ) + Real.exp εr := rr_denom_pos hN εr
  have hexp1 : 1 ≤ Real.exp εr := Real.one_le_exp hε
  have hm_eq : outputMarginal pX (rrKernel N εr) j =
      ((Real.exp εr - 1) * pX j + 1) / ((N - 1 : ℝ) + Real.exp εr) := by
    rw [outputMarginal_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : pX j * rrKernel N εr j j = pX j * Real.exp εr / ((N - 1 : ℝ) + Real.exp εr) := by
      simp [rrKernel_apply, mul_div_assoc']
    have hoff : ∑ i ∈ Finset.univ.erase j, pX i * rrKernel N εr i j =
        (1 - pX j) / ((N - 1 : ℝ) + Real.exp εr) := by
      have hsub : ∑ i ∈ Finset.univ.erase j, pX i = 1 - pX j := by
        have h := Finset.add_sum_erase Finset.univ pX (Finset.mem_univ j)
        linarith [hpX.isProbDist.sum_eq_one]
      calc
        ∑ i ∈ Finset.univ.erase j, pX i * rrKernel N εr i j
            = ∑ i ∈ Finset.univ.erase j, pX i * (1 / ((N - 1 : ℝ) + Real.exp εr)) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [rrKernel_apply, hne]
        _ = (∑ i ∈ Finset.univ.erase j, pX i) * (1 / ((N - 1 : ℝ) + Real.exp εr)) :=
              (Finset.sum_mul _ _ _).symm
        _ = (1 - pX j) / ((N - 1 : ℝ) + Real.exp εr) := by rw [hsub, mul_one_div]
    rw [hdiag, hoff]
    field_simp [hden.ne']
    ring
  have hm_pos : 0 < outputMarginal pX (rrKernel N εr) j := by
    rw [hm_eq]
    exact div_pos (by nlinarith [hpX.pos j]) hden
  have hsup_eq : pmlLikelihoodSup pX (rrKernel N εr) j =
      Real.exp εr / ((Real.exp εr - 1) * pX j + 1) := by
    refine le_antisymm ?_ ?_
    · rw [pmlLikelihoodSup_le_iff hpX.isProbDist hm_pos]
      intro i _
      rw [hm_eq]
      have hle : rrKernel N εr i j ≤ Real.exp εr / ((N - 1 : ℝ) + Real.exp εr) := by
        by_cases hij : i = j
        · simp [rrKernel_apply, hij]
        · simp only [rrKernel_apply, eq_false hij, ↓reduceIte]
          exact div_le_div_of_nonneg_right hexp1 hden.le
      calc
        rrKernel N εr i j / (((Real.exp εr - 1) * pX j + 1) / ((N - 1 : ℝ) + Real.exp εr))
            ≤ (Real.exp εr / ((N - 1 : ℝ) + Real.exp εr)) /
                (((Real.exp εr - 1) * pX j + 1) / ((N - 1 : ℝ) + Real.exp εr)) := by
              refine div_le_div_of_nonneg_right hle ?_
              exact (div_pos (by nlinarith [hpX.pos j]) hden).le
        _ = Real.exp εr / ((Real.exp εr - 1) * pX j + 1) := by
              field_simp [hden.ne']
    · have hdiv := div_le_pmlLikelihoodSup (P := rrKernel N εr) hm_pos (hpX.pos j)
      have hjj : rrKernel N εr j j / outputMarginal pX (rrKernel N εr) j =
          Real.exp εr / ((Real.exp εr - 1) * pX j + 1) := by
        rw [hm_eq, rrKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        field_simp [hden.ne']
      rwa [hjj] at hdiv
  rw [pointwiseMaximalLeakage_def, hsup_eq,
    Real.log_div (Real.exp_pos εr).ne' (by nlinarith [hpX.pos j]), Real.log_exp]

/-- The worst-case PML `ε(P_X)` of the randomized response mechanism (Eq. (8), `eq:epspml`):
`Real.log (Real.exp εr / ((Real.exp εr - 1) * (Finset.univ.inf' h pX) + 1))`. -/
noncomputable def rrMaxPML {N : ℕ} (εr : ℝ) (pX : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Real.log (Real.exp εr / ((Real.exp εr - 1) * (Finset.univ.inf' h pX) + 1))
  else 0

/-- Unfolding formula for `rrMaxPML` when `N > 0`. -/
lemma rrMaxPML_eq {N : ℕ} (hN : 0 < N) (εr : ℝ) (pX : Fin N → ℝ) :
    rrMaxPML εr pX =
      Real.log (Real.exp εr /
        ((Real.exp εr - 1) * (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ pX) + 1)) := by
  rw [rrMaxPML]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [eq_true hne, ↓reduceDIte]

/-- For an ordered full-support prior, `rrMaxPML εr pX` equals the leakage at the least likely
symbol and equals the maximum leakage over all symbols (Eq. (8), `eq:epspml`). -/
lemma rrMaxPML_eq_sup {N : ℕ} {pX : Fin (N + 1) → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {εr : ℝ} (hε : 0 ≤ εr) :
    rrMaxPML εr pX =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (N + 1) ↦ pointwiseMaximalLeakage pX (rrKernel (N + 1) εr) j) ∧
    rrMaxPML εr pX =
      Real.log (Real.exp εr / (pX (Fin.last N) * (Real.exp εr - 1) + 1)) := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty pX = pX (Fin.last N) := by
    refine le_antisymm (Finset.inf'_le pX (Finset.mem_univ _)) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    exact hpX.antitone (Fin.le_last i)
  have heq : rrMaxPML εr pX =
      Real.log (Real.exp εr / (pX (Fin.last N) * (Real.exp εr - 1) + 1)) := by
    rw [rrMaxPML_eq (Nat.succ_pos N), hinf, mul_comm (pX (Fin.last N))]
  refine ⟨?_, heq⟩
  rw [heq]
  refine le_antisymm ?_ ?_
  · have hlast := pointwiseMaximalLeakage_rrKernel (Nat.succ_pos N) hpX hε (Fin.last N)
    have hden_pos : 0 < (Real.exp εr - 1) * pX (Fin.last N) + 1 := by
      have hexp1 : 1 ≤ Real.exp εr := Real.one_le_exp hε
      nlinarith [hpX.pos (Fin.last N)]
    have hrewrite : Real.log (Real.exp εr / (pX (Fin.last N) * (Real.exp εr - 1) + 1)) =
        pointwiseMaximalLeakage pX (rrKernel (N + 1) εr) (Fin.last N) := by
      rw [hlast, Real.log_div (Real.exp_pos εr).ne' (by linarith), Real.log_exp, mul_comm]
    rw [hrewrite]
    exact Finset.le_sup' _ (Finset.mem_univ _)
  · rw [Finset.sup'_le_iff]
    intro j _
    rw [pointwiseMaximalLeakage_rrKernel (Nat.succ_pos N) hpX hε j,
      Real.log_div (Real.exp_pos εr).ne' (by
        have := Real.one_le_exp hε; nlinarith [hpX.pos (Fin.last N)]),
      Real.log_exp]
    refine sub_le_sub_left ?_ _
    refine Real.log_le_log (by have := Real.one_le_exp hε; nlinarith [hpX.pos (Fin.last N)]) ?_
    have hexp1 : 0 ≤ Real.exp εr - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
    have hle := hpX.antitone (Fin.le_last j)
    nlinarith

/-- Calibration formula (Eq. (9), `eq:epsldpofepspml`): choosing
$\varepsilon_r(\varepsilon) = \varepsilon + \log \frac{1 - p_{\min}}{1 - p_{\min} e^\varepsilon}$
for $\varepsilon \in [0, \varepsilon_{\max}(P_X))$ yields `rrMaxPML εr pX = ε` (when `N ≥ 2`). -/
theorem rrMaxPML_match {N : ℕ} {pX : Fin (N + 2) → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < maxPMLLeakage pX) :
    let εr := ε + Real.log ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε))
    0 ≤ εr ∧ rrMaxPML εr pX = ε := by
  have hpmin_pos : 0 < minPriorProb pX := minPriorProb_pos hpX.isProbDist
  have hpmin_eq : minPriorProb pX = pX (Fin.last (N + 1)) := hpX.minPriorProb_eq
  have hpmin_lt_one : minPriorProb pX < 1 := by
    have hle : minPriorProb pX + pX 0 ≤ ∑ i : Fin (N + 2), pX i := by
      rw [hpmin_eq]
      have hne : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      calc
        pX (Fin.last (N + 1)) + pX 0
            = ∑ i ∈ ({Fin.last (N + 1), 0} : Finset (Fin (N + 2))), pX i := by
              rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ i : Fin (N + 2), pX i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hpX.pos i).le
    have hsum1 : ∑ i : Fin (N + 2), pX i = 1 := hpX.isProbDist.sum_eq_one
    linarith [hpX.pos 0]
  have hprod_lt : minPriorProb pX * Real.exp ε < 1 := by
    have hexp_lt : Real.exp ε < (minPriorProb pX)⁻¹ := by
      rw [← exp_maxPMLLeakage hpX.isProbDist]
      exact Real.exp_strictMono hε_lt
    have := mul_lt_mul_of_pos_left hexp_lt hpmin_pos
    rwa [mul_inv_cancel₀ hpmin_pos.ne'] at this
  have hnum_pos : 0 < 1 - minPriorProb pX := sub_pos.mpr hpmin_lt_one
  have hden_pos : 0 < 1 - minPriorProb pX * Real.exp ε := sub_pos.mpr hprod_lt
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hratio_ge : 1 ≤ (1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε) := by
    rw [one_le_div hden_pos]
    nlinarith
  have hεr_nn :
      0 ≤ ε + Real.log ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε)) :=
    add_nonneg hε0 (Real.log_nonneg hratio_ge)
  refine ⟨hεr_nn, ?_⟩
  rw [(rrMaxPML_eq_sup hpX hεr_nn).2, ← hpmin_eq]
  have hexp_r :
      Real.exp (ε + Real.log ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε))) =
        Real.exp ε * ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε)) := by
    rw [Real.exp_add, Real.exp_log (div_pos hnum_pos hden_pos)]
  rw [hexp_r]
  have hid :
      (Real.exp ε * ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε))) /
        (minPriorProb pX *
          (Real.exp ε * ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε)) - 1) + 1) =
        Real.exp ε := by
    have hden_val :
        minPriorProb pX *
          (Real.exp ε * ((1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε)) - 1) + 1 =
          (1 - minPriorProb pX) / (1 - minPriorProb pX * Real.exp ε) := by
      field_simp [hden_pos.ne']
      ring
    rw [hden_val, mul_div_cancel_right₀ _ (div_pos hnum_pos hden_pos).ne']
  rw [hid, Real.log_exp]

/-- **Proposition 1 (`prop:epspmlschurconvex`)**: for $\varepsilon_r \ge 0$ and $N \ge 1$, the map
`pX ↦ rrMaxPML εr pX` is Schur-convex on the nonnegative cone `{pX | ∀ i, 0 ≤ pX i}`. -/
theorem rrMaxPML_isSchurConvexOn {N : ℕ} (hN : 0 < N) {εr : ℝ} (hε : 0 ≤ εr) :
    TauCeti.IsSchurConvexOn {p : Fin N → ℝ | ∀ i, 0 ≤ p i} (rrMaxPML εr) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let φ : (Fin N → ℝ) → ℝ := fun p ↦ Finset.univ.inf' hne p
  have hφ_concave : TauCeti.IsSchurConcaveOn {p : Fin N → ℝ | ∀ i, 0 ≤ p i} φ := by
    rw [TauCeti.isSchurConcaveOn_iff]
    intro x hx y hy hxy
    have hmin_x : φ x = TauCeti.incSort x ⟨0, hN⟩ := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le x (Finset.mem_univ (Tuple.sort x ⟨0, hN⟩))).trans_eq
          (TauCeti.incSort_def x ▸ rfl)
      · exact Finset.le_inf' hne x fun i _ ↦ TauCeti.incSort_zero_le x hN i
    have hmin_y : φ y = TauCeti.incSort y ⟨0, hN⟩ := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le y (Finset.mem_univ (Tuple.sort y ⟨0, hN⟩))).trans_eq
          (TauCeti.incSort_def y ▸ rfl)
      · exact Finset.le_inf' hne y fun i _ ↦ TauCeti.incSort_zero_le y hN i
    rw [hmin_x, hmin_y]
    have h1 := (TauCeti.weaklySupermajorizedBy_def.mp hxy.weaklySupermajorizedBy) 1
    simpa [TauCeti.prefixSum_succ hN] using h1
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.exp εr / ((Real.exp εr - 1) * t + 1))
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    intro a ha b hb hab
    dsimp only [g]
    have hexp1 : 0 ≤ Real.exp εr - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
    have hda : 0 < (Real.exp εr - 1) * a + 1 := by nlinarith [Set.mem_Ici.mp ha]
    have hdb : 0 < (Real.exp εr - 1) * b + 1 := by nlinarith [Set.mem_Ici.mp hb]
    refine Real.log_le_log (div_pos (Real.exp_pos εr) hdb) ?_
    refine div_le_div_of_nonneg_left (Real.exp_pos εr).le hda ?_
    nlinarith
  have hmaps : Set.MapsTo φ {p : Fin N → ℝ | ∀ i, 0 ≤ p i} (Set.Ici (0 : ℝ)) := by
    intro p hp
    simp only [Set.mem_Ici, φ]
    exact Finset.le_inf' hne p fun i _ ↦ hp i
  have hcomp : rrMaxPML εr = g ∘ φ := by
    ext p
    rw [Function.comp_apply, rrMaxPML_eq hN]
  rw [hcomp]
  exact hφ_concave.comp_antitoneOn hg_anti hmaps

end RandomizedResponse

end Papers.arxiv_2310_07381

end
