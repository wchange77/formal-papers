module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan Nageswaran, Prakash Narayan,
   "List Privacy Under Function Recoverability", arXiv:2307.05828,
   https://arxiv.org/abs/2307.05828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05828.Defs
public import Papers.arxiv_2307_05828.TopSubsets
public import TauCeti.Topology.PL.Map

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Topology.PL.FiniteInf

/-!
# Converse Upper Bound, Piecewise Affineness, $l = 1$ Tightness, and Residual-Slack Optimality

This module establishes the general converse upper bound on list $\rho$-privacy under function
recoverability (`arXiv:2307.05828`), its piecewise-affine regularity, standard Lean axioms tightness
at list
size $l = 1$, and non-binary tightness in the presence of residual fiber slack:

1. **Converse bound and endpoint regimes**: universal bound $1 - P_X(L_l^*)$, MAP optimality under
   `unifChannel` and exact value for $\rho \le 1 / |Z|$, MAP estimation and value at $\rho = 1$ via
   `detChannel`, the parameterized converse `listRhoPrivacy_le_listPrivacyUpperBound`, and interior
   non-uniqueness of maximizers `IsLambdaMaximizer`.
2. **Piecewise affineness, continuity, antitonicity, and endpoints**: `TauCeti.IsPiecewiseAffineOn`
   and continuity of `listPrivacyUpperBound` and `cardSliceMax`, antitonicity, and endpoint values.
3. **Tightness for $l = 1$ (`[Nages19, Theorem 2]`) (under standard Lean axioms)**: closed-form
   evaluation of
   `listPrivacyUpperBound P_X f 1 ρ` and explicit add-noise channel achieving `dataRhoPrivacy`.
4. **Worked non-binary slack example (`Fin 5 → Fin 3`)**: three-piece `listPrivacyUpperBound` for
   $l = 2$, strict residual fiber slack for $\Lambda_\rho = \emptyset$ on $[1 / 2, 1]$, and an
   add-noise channel proving $\pi^{(2)}(\rho) = \pi_u^{(2)}(\rho) = 1 - \rho$ on $[1 / 2, 1]$.

## Main declarations

* `listRhoPrivacy_eq_of_le_inv_card`, `listRhoPrivacy_one`,
  `Papers.arxiv_2307_05828.channelListPrivacy_le_one_sub_upperBoundObj`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_le_listPrivacyUpperBound`,
  `Papers.arxiv_2307_05828.detMAPEstimator`, `Papers.arxiv_2307_05828.exists_ne_isLambdaMaximizer`.
* `Papers.arxiv_2307_05828.isPiecewiseAffineOn_listPrivacyUpperBound_univ`,
  `Papers.arxiv_2307_05828.isPiecewiseAffineOn_listPrivacyUpperBound`,
  `Papers.arxiv_2307_05828.continuous_listPrivacyUpperBound`,
  `Papers.arxiv_2307_05828.isPiecewiseAffineOn_cardSliceMax`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_antitone`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_zero`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_eq_of_le_inv_card`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_one`.
* `Papers.arxiv_2307_05828.pmfSetProb_topSubset_one_eq_sup'`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_one_listSize`,
  `Papers.arxiv_2307_05828.exists_isAddNoiseChannel_achieves_dataRhoPrivacy`,
  `Papers.arxiv_2307_05828.dataRhoPrivacy_eq_listPrivacyUpperBound`,
  `Papers.arxiv_2307_05828.dataRhoPrivacy_eq_one_sub_max`.
* `Papers.arxiv_2307_05828.slackExampleMap`, `Papers.arxiv_2307_05828.unifFivePMF`,
  `Papers.arxiv_2307_05828.slackExampleChannel`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_slackExample_eq_listPrivacyUpperBound`.

## Source correspondence

* `an-pn-IT2024.tex`:
  - Theorem 1 (`\label{thm:list_priv_ub}`): `listRhoPrivacy_eq_of_le_inv_card`,
    `listRhoPrivacy_one`, `channelListPrivacy_le_one_sub_upperBoundObj`,
    `listRhoPrivacy_le_listPrivacyUpperBound`.
  - Remarks (i)–(vi) (lines 344–367): `isMAPListEstimator_const_topUnivSubset_unifChannel`,
    `detMAPEstimator`, `isMAPListEstimator_detMAPEstimator`, `exists_ne_isLambdaMaximizer`,
    `isPiecewiseAffineOn_listPrivacyUpperBound`, `exists_isAddNoiseChannel_achieves_dataRhoPrivacy`,
    `dataRhoPrivacy_eq_listPrivacyUpperBound`, `dataRhoPrivacy_eq_one_sub_max`.
  - Lemma 3(iii) (`\label{lem:list_priv_ub}`(iii), `\label{eq:list_priv_extremes}`):
    `isPiecewiseAffineOn_listPrivacyUpperBound`, `continuous_listPrivacyUpperBound`,
    `listPrivacyUpperBound_antitone`, `listPrivacyUpperBound_zero`, `listPrivacyUpperBound_one`.
  - Worked ternary slack example (lines 763–794): `listPrivacyUpperBound_slackExample_of_le_third`,
    `listPrivacyUpperBound_slackExample_of_third_le_of_le_half`,
    `listPrivacyUpperBound_slackExample_of_half_le`, `isLambdaMaximizer_slackExample_empty`,
    `card_sdiff_fiberFinset_slackExample_two_lt`,
    `listRhoPrivacy_slackExample_eq_listPrivacyUpperBound`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05828

open InformationTheory

/-! ### Converse upper bound, endpoint regimes, and maximizer non-uniqueness -/

section DetChannelMAP

variable {X Z : Type*} [Fintype X]

/-- Canonical $l$-list estimator for `detChannel f`, padding $[f^{-1}(i)]_{\min\{l, |f^{-1}(i)|\}}$
with the top $l - |f^{-1}(i)|$ elements outside $f^{-1}(i)$ when $|f^{-1}(i)| < l$. -/
noncomputable def detMAPEstimator (P_X : PMF X) (f : X → Z) (l : ℕ) (i : Z) : Finset X := by
  classical
  exact topSubset P_X (fiberFinset f i) l ∪
    topSubset P_X (Finset.univ \ fiberFinset f i) (l - (fiberFinset f i).card)

/-- Unfolding formula for `Papers.arxiv_2307_05828.detMAPEstimator` under `[DecidableEq X]`. -/
lemma detMAPEstimator_def [DecidableEq X] (P_X : PMF X) (f : X → Z) (l : ℕ) (i : Z) :
    detMAPEstimator P_X f l i = topSubset P_X (fiberFinset f i) l ∪
      topSubset P_X (Finset.univ \ fiberFinset f i) (l - (fiberFinset f i).card) := by
  unfold detMAPEstimator; convert rfl

/-- `detMAPEstimator P_X f l i` always contains `topSubset P_X (fiberFinset f i) l`. -/
theorem topSubset_subset_detMAPEstimator (P_X : PMF X) (f : X → Z) (l : ℕ) (i : Z) :
    topSubset P_X (fiberFinset f i) l ⊆ detMAPEstimator P_X f l i := by
  classical
  rw [detMAPEstimator_def]; exact Finset.subset_union_left

/-- When $l \le |X|$, `detMAPEstimator P_X f l` is a valid $l$-list estimator. -/
theorem isListEstimator_detMAPEstimator (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) : IsListEstimator l (detMAPEstimator P_X f l) := by
  classical
  rw [isListEstimator_iff]; intro i; rw [detMAPEstimator_def]
  have hdisj : Disjoint (topSubset P_X (fiberFinset f i) l)
      (topSubset P_X (Finset.univ \ fiberFinset f i) (l - (fiberFinset f i).card)) :=
    disjoint_sdiff_self_right.mono (topSubset_subset _ _ _) (topSubset_subset _ _ _)
  rw [Finset.card_union_of_disjoint hdisj, card_topSubset, card_topSubset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega

private lemma sum_detChannel_eq_pmfSetProb_inter [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (L : Finset X) (i : Z) :
    ∑ x ∈ L, (P_X x).toReal * (detChannel f x i).toReal =
      pmfSetProb P_X (L ∩ fiberFinset f i) := by
  rw [pmfSetProb_def, show L ∩ fiberFinset f i = L.filter (· ∈ fiberFinset f i) by ext; simp,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hfx : f x = i
  · simp only [← hfx, mem_fiberFinset_iff, ↓reduceIte, detChannel_apply_self, ENNReal.toReal_one,
      mul_one]
  · have hnot : x ∉ fiberFinset f i := fun hm ↦ hfx (mem_fiberFinset_iff.mp hm)
    simp only [hnot, ↓reduceIte, detChannel_apply_of_ne f x (Ne.symm hfx), ENNReal.toReal_zero,
      mul_zero]

private lemma pmfSetProb_le_topSubset_of_card_le {P_X : PMF X} {A B : Finset X} {t : ℕ}
    (hBA : B ⊆ A) (hcard : B.card ≤ t) :
    pmfSetProb P_X B ≤ pmfSetProb P_X (topSubset P_X A t) := by
  classical
  by_cases ht : A.card ≤ t
  · rw [topSubset_of_card_le ht]; exact pmfSetProb_mono hBA
  · push Not at ht
    let D := topSubset P_X (A \ B) (t - B.card)
    have hdisj : Disjoint B D := disjoint_sdiff_self_right.mono_right (topSubset_subset _ _ _)
    have hBD_card : (B ∪ D).card = t := by
      rw [Finset.card_union_of_disjoint hdisj, card_topSubset, Finset.card_sdiff_of_subset hBA]
      omega
    exact (pmfSetProb_mono Finset.subset_union_left).trans (pmfSetProb_le_topSubset
      (Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hBA ((topSubset_subset _ _ _).trans Finset.sdiff_subset), hBD_card⟩))

/-- Every $l$-list estimator $g$ containing `topSubset P_X (fiberFinset f i) l` at each $i \in Z$
is MAP-optimal for `detChannel f`. -/
theorem isMAPListEstimator_detChannel_of_subset {P_X : PMF X} {f : X → Z} {l : ℕ}
    {g : Z → Finset X} (hg : IsListEstimator l g)
    (hsub : ∀ i : Z, topSubset P_X (fiberFinset f i) l ⊆ g i) :
    IsMAPListEstimator P_X l (detChannel f) g := by
  classical
  have hg_card := isListEstimator_iff.mp hg
  rw [isMAPListEstimator_iff]; refine ⟨hg_card, fun i L hL ↦ ?_⟩
  rw [sum_detChannel_eq_pmfSetProb_inter, sum_detChannel_eq_pmfSetProb_inter]
  have hinter_eq : g i ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) l := by
    by_cases hfib : (fiberFinset f i).card ≤ l
    · rw [topSubset_of_card_le hfib, Finset.inter_eq_right]
      simpa only [topSubset_of_card_le hfib] using hsub i
    · push Not at hfib
      have hge : (g i).card ≤ (topSubset P_X (fiberFinset f i) l).card := by
        rw [hg_card i, card_topSubset_of_le hfib.le]
      rw [← Finset.eq_of_subset_of_card_le (hsub i) hge, Finset.inter_eq_left]
      exact topSubset_subset _ _ _
  rw [hinter_eq]
  exact pmfSetProb_le_topSubset_of_card_le Finset.inter_subset_right
    (hL ▸ Finset.card_le_card Finset.inter_subset_left)

/-- For $l \le |X|$, `detMAPEstimator P_X f l` is a MAP $l$-list estimator for `detChannel f`. -/
theorem isMAPListEstimator_detMAPEstimator (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) :
    IsMAPListEstimator P_X l (detChannel f) (detMAPEstimator P_X f l) :=
  isMAPListEstimator_detChannel_of_subset (isListEstimator_detMAPEstimator P_X f hl)
    (topSubset_subset_detMAPEstimator P_X f l)

/-- When every fiber has cardinality at least $l$, `fun i ↦ topSubset P_X (fiberFinset f i) l` is a
MAP $l$-list estimator for `detChannel f`. -/
theorem isMAPListEstimator_fiber_topSubset_detChannel (P_X : PMF X) {f : X → Z} {l : ℕ}
    (hfib : ∀ i : Z, l ≤ (fiberFinset f i).card) :
    IsMAPListEstimator P_X l (detChannel f) (fun i ↦ topSubset P_X (fiberFinset f i) l) :=
  isMAPListEstimator_detChannel_of_subset
    (isListEstimator_iff.mpr fun i ↦ card_topSubset_of_le (hfib i)) fun _ ↦ Finset.Subset.rfl
end DetChannelMAP

section ConverseBounds

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Universal channel upper bound: `channelListPrivacy P_X l W ≤ 1 - P_X(L_l^*)` for $l \le |X|$. -/
theorem channelListPrivacy_le_one_sub_topUnivSubset (P_X : PMF X) {l : ℕ}
    (hl : l ≤ Fintype.card X) (W : X → PMF Z) :
    channelListPrivacy P_X l W ≤ 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  have h1 := one_sub_channelListPrivacy_eq_sum_sup' P_X hl W
  have hmem : topUnivSubset P_X l ∈ listCandidates X l :=
    mem_listCandidates_iff.mpr (card_topUnivSubset_of_le hl)
  have hle : ∑ i : Z, ∑ x ∈ topUnivSubset P_X l, (P_X x).toReal * (W x i).toReal ≤
      ∑ i : Z, (listCandidates X l).sup' (listCandidates_nonempty hl)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) :=
    Finset.sum_le_sum fun i _ ↦
      Finset.le_sup' (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) hmem
  have hsum : ∑ i : Z, ∑ x ∈ topUnivSubset P_X l, (P_X x).toReal * (W x i).toReal =
      pmfSetProb P_X (topUnivSubset P_X l) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, ← pmfSetProb_def]
  linarith

/-- Universal upper bound on list $\rho$-privacy: for $l \le |X|$ and $\rho \le 1$,
`listRhoPrivacy P_X f l ρ ≤ 1 - pmfSetProb P_X (topUnivSubset P_X l)`. -/
theorem listRhoPrivacy_le_one_sub_topUnivSubset (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) :
    listRhoPrivacy P_X f l ρ ≤ 1 - pmfSetProb P_X (topUnivSubset P_X l) :=
  (listRhoPrivacy_le_iff P_X f hl hρ).mpr fun W _ ↦
    channelListPrivacy_le_one_sub_topUnivSubset P_X hl W

section UniformChannel
variable [Nonempty Z]

/-- Under `unifChannel X Z`, the constant `topUnivSubset P_X l` estimator is MAP-optimal for
$l \le |X|$. -/
theorem isMAPListEstimator_const_topUnivSubset_unifChannel (P_X : PMF X) {l : ℕ}
    (hl : l ≤ Fintype.card X) :
    IsMAPListEstimator P_X l (unifChannel X Z) (fun _ ↦ topUnivSubset P_X l) := by
  rw [isMAPListEstimator_iff]; refine ⟨fun _ ↦ card_topUnivSubset_of_le hl, fun _ L hL ↦ ?_⟩
  simp_rw [toReal_unifChannel_apply, ← Finset.sum_mul, ← pmfSetProb_def]
  exact mul_le_mul_of_nonneg_right
    (pmfSetProb_le_topUnivSubset (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L, hL⟩))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Exact $l$-list privacy of `unifChannel X Z`: $1 - P_X(L_l^*)$ for $l \le |X|$. -/
theorem channelListPrivacy_unifChannel (P_X : PMF X) {l : ℕ} (hl : l ≤ Fintype.card X) :
    channelListPrivacy P_X l (unifChannel X Z) = 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  rw [← (isMAPListEstimator_const_topUnivSubset_unifChannel (Z := Z) P_X hl
    ).listEstErrorProb_eq_channelListPrivacy, listEstErrorProb_eq_one_sub_sum]; congr 1
  simp_rw [toReal_unifChannel_apply, ← Finset.sum_mul, ← pmfSetProb_def, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

/-- For nonempty finite $Z$, $l \le |X|$, and $\rho \le 1 / |Z|$, list $\rho$-privacy equals
`1 - pmfSetProb P_X (topUnivSubset P_X l)`. -/
theorem listRhoPrivacy_eq_of_le_inv_card (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1 / (Fintype.card Z : ℝ)) :
    listRhoPrivacy P_X f l ρ = 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  have hinv : 1 / (Fintype.card Z : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (Nat.cast_nonneg _)
  have hW : IsRhoRecoverable f ρ (unifChannel X Z) := isRhoRecoverable_iff.mpr fun x ↦ by
    rw [toReal_unifChannel_apply, ← one_div]; exact hρ
  exact le_antisymm (listRhoPrivacy_le_one_sub_topUnivSubset P_X f hl (hρ.trans hinv))
    ((channelListPrivacy_unifChannel (Z := Z) P_X hl) ▸
      le_listRhoPrivacy_of_isRhoRecoverable P_X hl hW)
end UniformChannel

/-- Exact $l$-list privacy of `detChannel f` for $l \le |X|$:
$1 - \sum_{i \in Z} P_X([f^{-1}(i)]_{\min\{l, |f^{-1}(i)|\}})$. -/
theorem channelListPrivacy_detChannel (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) :
    channelListPrivacy P_X l (detChannel f) =
      1 - ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) l) := by
  classical
  rw [← (isMAPListEstimator_detMAPEstimator P_X f hl).listEstErrorProb_eq_channelListPrivacy,
    listEstErrorProb_eq_one_sub_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_detChannel_eq_pmfSetProb_inter, detMAPEstimator_def, Finset.union_inter_distrib_right]
  have hdisj : Disjoint (topSubset P_X (Finset.univ \ fiberFinset f i) (l - (fiberFinset f i).card))
      (fiberFinset f i) := disjoint_sdiff_self_left.mono_left (topSubset_subset _ _ _)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.union_empty,
    Finset.inter_eq_left.mpr (topSubset_subset _ _ _)]

/-- Full-recoverability list privacy: for $l \le |X|$, `listRhoPrivacy P_X f l 1` equals
$1 - \sum_{i \in Z} P_X([f^{-1}(i)]_l)$. -/
theorem listRhoPrivacy_one (P_X : PMF X) (f : X → Z) {l : ℕ} (hl : l ≤ Fintype.card X) :
    listRhoPrivacy P_X f l 1 =
      1 - ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) l) := by
  have hset : {W : X → PMF Z | IsRhoRecoverable f 1 W} = {detChannel f} := by
    ext W; exact isRhoRecoverable_one_iff_eq_detChannel
  rw [listRhoPrivacy_def, hset, Set.image_singleton, csSup_singleton,
    channelListPrivacy_detChannel P_X f hl]

/-- Parameterized channel converse bound: for $l \le |X|$, any $\rho$-recoverable channel $W$, and
any subset $\Lambda$ with $|\Lambda| \le l$,
`channelListPrivacy P_X l W ≤ 1 - upperBoundObj P_X f l ρ Λ`. -/
theorem channelListPrivacy_le_one_sub_upperBoundObj (P_X : PMF X) {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} {W : X → PMF Z} (hW : IsRhoRecoverable f ρ W)
    {Λ : Finset X} (hΛ : Λ.card ≤ l) :
    channelListPrivacy P_X l W ≤ 1 - upperBoundObj P_X f l ρ Λ := by
  classical
  have h1 := one_sub_channelListPrivacy_eq_sum_sup' P_X hl W
  let B : Z → Finset X := fun i ↦ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)
  have hstep : ∀ i : Z,
      ∑ x ∈ Λ, (P_X x).toReal * (W x i).toReal + ∑ x ∈ B i, (P_X x).toReal * (W x i).toReal ≤
        (listCandidates X l).sup' (listCandidates_nonempty hl)
          (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) := fun i ↦ by
    have hdisj : Disjoint Λ (B i) := disjoint_sdiff_self_right.mono_right (topSubset_subset _ _ _)
    have hcard_le : (Λ ∪ B i).card ≤ l := by
      rw [Finset.card_union_of_disjoint hdisj, card_topSubset]; omega
    obtain ⟨L, hsub, hL_card⟩ := Finset.exists_superset_card_eq hcard_le hl
    rw [← Finset.sum_union hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
      (Finset.le_sup' (fun L' ↦ ∑ x ∈ L', (P_X x).toReal * (W x i).toReal)
        (mem_listCandidates_iff.mpr hL_card))
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  rw [Finset.sum_add_distrib] at hsum_le
  have hΛ_sum : ∑ i : Z, ∑ x ∈ Λ, (P_X x).toReal * (W x i).toReal = pmfSetProb P_X Λ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, ← pmfSetProb_def]
  have hB_sum : ρ * ∑ i : Z, pmfSetProb P_X (B i) ≤
      ∑ i : Z, ∑ x ∈ B i, (P_X x).toReal * (W x i).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pmfSetProb_def, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_
    have hfx : f x = i := mem_fiberFinset_iff.mp (Finset.sdiff_subset (topSubset_subset _ _ _ hx))
    rw [mul_comm, ← hfx]
    exact mul_le_mul_of_nonneg_left (isRhoRecoverable_iff.mp hW x) ENNReal.toReal_nonneg
  have hobj : upperBoundObj P_X f l ρ Λ = pmfSetProb P_X Λ + ρ * ∑ i : Z, pmfSetProb P_X (B i) :=
    upperBoundObj_eq P_X f l ρ Λ
  linarith

/-- Every $\rho$-recoverable channel $W$ has list privacy at most `listPrivacyUpperBound P_X f l ρ`
for $l \le |X|$. -/
theorem channelListPrivacy_le_listPrivacyUpperBound (P_X : PMF X) {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} {W : X → PMF Z} (hW : IsRhoRecoverable f ρ W) :
    channelListPrivacy P_X l W ≤ listPrivacyUpperBound P_X f l ρ := by
  obtain ⟨Λ, hΛ⟩ := exists_isLambdaMaximizer P_X f l ρ; rw [hΛ.listPrivacyUpperBound_eq]
  exact channelListPrivacy_le_one_sub_upperBoundObj P_X hl hW (isLambdaMaximizer_iff.mp hΛ).1

/-- Converse upper bound on list $\rho$-privacy: for $l \le |X|$ and $\rho \le 1$,
`listRhoPrivacy P_X f l ρ ≤ listPrivacyUpperBound P_X f l ρ`. -/
theorem listRhoPrivacy_le_listPrivacyUpperBound (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) :
    listRhoPrivacy P_X f l ρ ≤ listPrivacyUpperBound P_X f l ρ :=
  (listRhoPrivacy_le_iff P_X f hl hρ).mpr fun _ hW ↦
    channelListPrivacy_le_listPrivacyUpperBound P_X hl hW

private noncomputable def unifTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
private lemma toReal_unifTwoPMF_apply (x : Fin 2) : (unifTwoPMF x).toReal = 1 / 2 := by
  change ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2; rw [ENNReal.toReal_inv]; norm_num
private lemma pmfSetProb_unifTwoPMF (A : Finset (Fin 2)) :
    pmfSetProb unifTwoPMF A = (A.card : ℝ) / 2 := by
  rw [pmfSetProb_def]; simp only [toReal_unifTwoPMF_apply, Finset.sum_const, nsmul_eq_mul]; ring

/-- Interior non-uniqueness of `IsLambdaMaximizer` on `Fin 2`: there exist a positive prior $P_X$,
a surjective map $f : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$, $1 \le l < 2$, $\rho \in (0, 1)$, and
distinct subsets $\Lambda_1 \ne \Lambda_2$ both satisfying `IsLambdaMaximizer P_X f l ρ`. -/
theorem exists_ne_isLambdaMaximizer :
    ∃ (P_X : PMF (Fin 2)) (f : Fin 2 → Fin 2) (l : ℕ) (ρ : ℝ) (Λ₁ Λ₂ : Finset (Fin 2)),
      (∀ x, 0 < (P_X x).toReal) ∧ Function.Surjective f ∧
        1 ≤ l ∧ l < Fintype.card (Fin 2) ∧ ρ ∈ Set.Ioo 0 1 ∧ Λ₁ ≠ Λ₂ ∧
        IsLambdaMaximizer P_X f l ρ Λ₁ ∧ IsLambdaMaximizer P_X f l ρ Λ₂ := by
  have hval : ∀ Λ : Finset (Fin 2), Λ.card ≤ 1 →
      upperBoundObj unifTwoPMF id 1 (1 / 2) Λ = 1 / 2 := fun Λ hΛ ↦ by
    rw [upperBoundObj_eq, Fin.sum_univ_two, pmfSetProb_unifTwoPMF, pmfSetProb_unifTwoPMF,
      pmfSetProb_unifTwoPMF, card_topSubset, card_topSubset,
      show fiberFinset (id : Fin 2 → Fin 2) 0 = {0} by ext x; fin_cases x <;> simp,
      show fiberFinset (id : Fin 2 → Fin 2) 1 = {1} by ext x; fin_cases x <;> simp]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hΛ with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp; norm_num
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; fin_cases x <;> dsimp
      · rw [show ({0} : Finset (Fin 2)) \ {0} = ∅ by decide,
          show ({1} : Finset (Fin 2)) \ {0} = {1} by decide]; simp
      · rw [show ({0} : Finset (Fin 2)) \ {1} = {0} by decide,
          show ({1} : Finset (Fin 2)) \ {1} = ∅ by decide]; simp
  refine ⟨unifTwoPMF, id, 1, 1 / 2, {0}, {1}, fun x ↦ by rw [toReal_unifTwoPMF_apply]; norm_num,
    Function.surjective_id, le_rfl, by simp, ⟨by norm_num, by norm_num⟩, by decide,
    isLambdaMaximizer_iff.mpr ⟨by decide, fun Λ' hΛ' ↦ by rw [hval Λ' hΛ', hval {0} (by decide)]⟩,
    isLambdaMaximizer_iff.mpr ⟨by decide, fun Λ' hΛ' ↦ by rw [hval Λ' hΛ', hval {1} (by decide)]⟩⟩
end ConverseBounds

/-! ### Piecewise affineness, continuity, antitonicity, and endpoint evaluations -/

section PiecewiseAffineAndEndpoints

private lemma isPiecewiseAffineOn_finset_inf'_univ {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (A : ι → (ℝ →ᴬ[ℝ] ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x : ℝ ↦ s.inf' hs (fun i ↦ A i x)) Set.univ :=
  TauCeti.isPiecewiseAffineOn_of_finite (C := s.infCell A) (A := fun i ↦ A i.1)
    (fun i ↦ s.isConvexPolyhedron_infCell A i) (s.subset_iUnion_infCell hs A) fun i _ hx ↦
      s.infAffine_eq_of_mem_infCell hs A i hx.2

private lemma isPiecewiseAffineOn_finset_sup'_univ {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (A : ι → (ℝ →ᴬ[ℝ] ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x : ℝ ↦ s.sup' hs (fun i ↦ A i x)) Set.univ := by
  have hneg := (TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (-(ContinuousAffineMap.id ℝ ℝ)) Set.univ).comp
    (isPiecewiseAffineOn_finset_inf'_univ s hs (fun i ↦ -A i)) (Set.mapsTo_univ _ _)
  refine hneg.congr fun x _ ↦ ?_
  rw [show (⇑(-ContinuousAffineMap.id ℝ ℝ) ∘ fun y ↦ s.inf' hs fun i ↦ (-A i) y) x =
    -s.inf' hs (fun i ↦ -A i x) by simp]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro i hi; linarith [s.inf'_le (fun j ↦ -A j x) hi]
  · have hle : -s.sup' hs (fun i ↦ A i x) ≤ s.inf' hs (fun i ↦ -A i x) :=
      s.le_inf' hs _ fun i hi ↦ by linarith [s.le_sup' (fun j ↦ A j x) hi]
    linarith

variable {X Z : Type*} [Fintype X] [Fintype Z]

private noncomputable def upperBoundObjAffine (P_X : PMF X) (f : X → Z) (l : ℕ)
    (Λ : Finset X) : ℝ →ᴬ[ℝ] ℝ := by
  classical
  exact ContinuousAffineMap.const ℝ ℝ (pmfSetProb P_X Λ) +
    (∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) •
      ContinuousAffineMap.id ℝ ℝ

private lemma upperBoundObjAffine_apply (P_X : PMF X) (f : X → Z) (l : ℕ) (Λ : Finset X)
    (ρ : ℝ) : upperBoundObjAffine P_X f l Λ ρ = upperBoundObj P_X f l ρ Λ := by
  classical
  rw [upperBoundObj_eq]
  change (ContinuousAffineMap.const ℝ ℝ (pmfSetProb P_X Λ) +
    (∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) •
      ContinuousAffineMap.id ℝ ℝ) ρ = _
  simp [smul_eq_mul, mul_comm]

/-- `listPrivacyUpperBound P_X f l` is piecewise affine on all of `ℝ`. -/
theorem isPiecewiseAffineOn_listPrivacyUpperBound_univ (P_X : PMF X) (f : X → Z) (l : ℕ) :
    TauCeti.IsPiecewiseAffineOn (listPrivacyUpperBound P_X f l) Set.univ := by
  let s : Finset (Finset X) := Finset.univ.filter (fun Λ : Finset X ↦ Λ.card ≤ l)
  have hs : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le l⟩⟩
  let A : Finset X → (ℝ →ᴬ[ℝ] ℝ) := fun Λ ↦
    ContinuousAffineMap.const ℝ ℝ 1 - upperBoundObjAffine P_X f l Λ
  have hA : ∀ Λ ρ, A Λ ρ = 1 - upperBoundObj P_X f l ρ Λ := fun Λ ρ ↦ by
    simp [A, upperBoundObjAffine_apply]
  refine (isPiecewiseAffineOn_finset_inf'_univ s hs A).congr fun ρ _ ↦ ?_
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isLambdaMaximizer P_X f l ρ
  obtain ⟨hΛ₀_card, hΛ₀_max⟩ := isLambdaMaximizer_iff.mp hΛ₀
  rw [hΛ₀.listPrivacyUpperBound_eq]
  refine le_antisymm (s.le_inf' hs _ fun Λ hΛ ↦ ?_) ?_
  · rw [hA]; exact sub_le_sub_left (hΛ₀_max Λ (Finset.mem_filter.mp hΛ).2) 1
  · exact (s.inf'_le (fun Λ ↦ A Λ ρ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΛ₀_card⟩)).trans_eq (hA Λ₀ ρ)

/-- `listPrivacyUpperBound P_X f l` is piecewise affine on $[0, 1]$. -/
theorem isPiecewiseAffineOn_listPrivacyUpperBound (P_X : PMF X) (f : X → Z) (l : ℕ) :
    TauCeti.IsPiecewiseAffineOn (listPrivacyUpperBound P_X f l) (Set.Icc 0 1) :=
  (isPiecewiseAffineOn_listPrivacyUpperBound_univ P_X f l).mono (Set.subset_univ _)

/-- Continuity of `listPrivacyUpperBound P_X f l` on `ℝ`. -/
theorem continuous_listPrivacyUpperBound (P_X : PMF X) (f : X → Z) (l : ℕ) :
    Continuous (listPrivacyUpperBound P_X f l) :=
  continuousOn_univ.mp (isPiecewiseAffineOn_listPrivacyUpperBound_univ P_X f l).continuousOn

/-- Continuity of `listPrivacyUpperBound P_X f l` on $[0, 1]$. -/
theorem continuousOn_listPrivacyUpperBound (P_X : PMF X) (f : X → Z) (l : ℕ) :
    ContinuousOn (listPrivacyUpperBound P_X f l) (Set.Icc 0 1) :=
  (continuous_listPrivacyUpperBound P_X f l).continuousOn

/-- For all $l' \in \mathbb{N}$, `ρ ↦ cardSliceMax P_X f l ρ l'` is piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_cardSliceMax (P_X : PMF X) (f : X → Z) (l l' : ℕ) :
    TauCeti.IsPiecewiseAffineOn (fun ρ ↦ cardSliceMax P_X f l ρ l') Set.univ := by
  by_cases hl' : l' ≤ Fintype.card X
  · let s : Finset (Finset X) := Finset.univ.powersetCard l'
    have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (Finset.card_univ (α := X) ▸ hl')
    refine (isPiecewiseAffineOn_finset_sup'_univ s hs (upperBoundObjAffine P_X f l)).congr
      fun ρ _ ↦ (cardSliceMax_eq_sup' hl').trans
        (Finset.sup'_congr hs rfl fun Λ _ ↦ (upperBoundObjAffine_apply P_X f l Λ ρ).symm)
  · have hempty : {Λ : Finset X | Λ.card = l'} = ∅ := by
      ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hcard ↦ hl' (hcard ▸ Λ.card_le_univ)
    refine (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ ℝ 0) Set.univ).congr fun _ _ ↦ ?_
    rw [cardSliceMax_def, hempty, Set.image_empty, Real.sSup_empty]; rfl

/-- Continuity of `ρ ↦ cardSliceMax P_X f l ρ l'` for all $l' \in \mathbb{N}$. -/
theorem continuous_cardSliceMax (P_X : PMF X) (f : X → Z) (l l' : ℕ) :
    Continuous (fun ρ ↦ cardSliceMax P_X f l ρ l') :=
  continuousOn_univ.mp (isPiecewiseAffineOn_cardSliceMax P_X f l l').continuousOn

/-- For each candidate subset $\Lambda$, `ρ ↦ upperBoundObj P_X f l ρ Λ` is monotone. -/
theorem upperBoundObj_monotone_rho (P_X : PMF X) (f : X → Z) (l : ℕ) (Λ : Finset X) :
    Monotone (fun ρ ↦ upperBoundObj P_X f l ρ Λ) := by
  classical
  intro ρ₁ ρ₂ hρ; dsimp only; rw [upperBoundObj_eq, upperBoundObj_eq]
  linarith [mul_le_mul_of_nonneg_right hρ (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    pmfSetProb_nonneg P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)))]

/-- Monotonicity of `ρ ↦ cardSliceMax P_X f l ρ l'` for all $l' \in \mathbb{N}$. -/
theorem cardSliceMax_monotone_rho (P_X : PMF X) (f : X → Z) (l l' : ℕ) :
    Monotone (fun ρ ↦ cardSliceMax P_X f l ρ l') := by
  by_cases hl' : l' ≤ Fintype.card X
  · intro ρ₁ ρ₂ hρ; dsimp only
    rw [cardSliceMax_eq_sup' hl', cardSliceMax_eq_sup' hl', Finset.sup'_le_iff]
    exact fun Λ hΛ ↦ (upperBoundObj_monotone_rho P_X f l Λ hρ).trans (Finset.le_sup' _ hΛ)
  · have hempty : {Λ : Finset X | Λ.card = l'} = ∅ := by
      ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hcard ↦ hl' (hcard ▸ Λ.card_le_univ)
    intro _ _ _; simp [cardSliceMax_def, hempty]

/-- `listPrivacyUpperBound P_X f l` is antitone in $\rho$. -/
theorem listPrivacyUpperBound_antitone (P_X : PMF X) (f : X → Z) (l : ℕ) :
    Antitone (listPrivacyUpperBound P_X f l) := fun ρ₁ _ hρ ↦ by
  obtain ⟨Λ, hΛ⟩ := exists_isLambdaMaximizer P_X f l ρ₁
  exact (listPrivacyUpperBound_le_one_sub_upperBoundObj (isLambdaMaximizer_iff.mp hΛ).1).trans
    ((sub_le_sub_left (upperBoundObj_monotone_rho P_X f l Λ hρ) 1).trans_eq
      hΛ.listPrivacyUpperBound_eq.symm)

/-- Universal upper bound: $\pi_u^{(l)}(\rho) \le 1 - P_X(L_l^*)$ for $l \le |X|$. -/
theorem listPrivacyUpperBound_le_one_sub_topUnivSubset (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) (ρ : ℝ) :
    listPrivacyUpperBound P_X f l ρ ≤ 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  have hcard : (topUnivSubset P_X l).card = l := card_topUnivSubset_of_le hl
  exact (listPrivacyUpperBound_le_one_sub_upperBoundObj hcard.le).trans_eq
    (by rw [upperBoundObj_of_card_eq hcard])

/-- At $\rho = 0$, `listPrivacyUpperBound P_X f l 0` equals
`1 - pmfSetProb P_X (topUnivSubset P_X l)` when $l \le |X|$. -/
theorem listPrivacyUpperBound_zero (P_X : PMF X) (f : X → Z) {l : ℕ} (hl : l ≤ Fintype.card X) :
    listPrivacyUpperBound P_X f l 0 = 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  refine le_antisymm (listPrivacyUpperBound_le_one_sub_topUnivSubset P_X f hl 0) ?_
  obtain ⟨Λ, hΛ⟩ := exists_isLambdaMaximizer P_X f l 0
  rw [hΛ.listPrivacyUpperBound_eq, upperBoundObj_zero_rho]
  obtain ⟨L, hΛL, hL_card⟩ := Finset.exists_superset_card_eq (isLambdaMaximizer_iff.mp hΛ).1 hl
  exact sub_le_sub_left ((pmfSetProb_mono hΛL).trans
    (pmfSetProb_le_topUnivSubset (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L, hL_card⟩))) 1

/-- For nonempty finite $Z$, $l \le |X|$, and $\rho \le 1 / |Z|$, `listPrivacyUpperBound P_X f l ρ`
equals `1 - pmfSetProb P_X (topUnivSubset P_X l)`. -/
theorem listPrivacyUpperBound_eq_of_le_inv_card [Nonempty Z] (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1 / (Fintype.card Z : ℝ)) :
    listPrivacyUpperBound P_X f l ρ = 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  have hinv : 1 / (Fintype.card Z : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (Nat.cast_nonneg _)
  exact le_antisymm (listPrivacyUpperBound_le_one_sub_topUnivSubset P_X f hl ρ)
    ((listRhoPrivacy_eq_of_le_inv_card P_X f hl le_rfl).symm.trans_le
      ((listRhoPrivacy_le_listPrivacyUpperBound P_X f hl hinv).trans
        (listPrivacyUpperBound_antitone P_X f l hρ)))

/-- At $\rho = 1$, `listPrivacyUpperBound P_X f l 1` equals
$1 - \sum_{i \in Z} P_X([f^{-1}(i)]_l)$ when $l \le |X|$. -/
theorem listPrivacyUpperBound_one (P_X : PMF X) (f : X → Z) {l : ℕ} (hl : l ≤ Fintype.card X) :
    listPrivacyUpperBound P_X f l 1 =
      1 - ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) l) := by
  refine le_antisymm ?_
    ((listRhoPrivacy_one P_X f hl) ▸ listRhoPrivacy_le_listPrivacyUpperBound P_X f hl le_rfl)
  classical
  exact (listPrivacyUpperBound_le_one_sub_upperBoundObj (Λ := ∅) (by simp)).trans_eq
    (by simp [upperBoundObj_eq])
end PiecewiseAffineAndEndpoints

/-! ### tightness for $l = 1$ (`[Nages19, Theorem 2]`, Remark (vi)) (under standard Lean axioms)-/

section ListSizeOneTightness
variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- For nonempty $A \subseteq X$, `pmfSetProb P_X (topSubset P_X A 1)` equals
$\max_{x \in A} P_X(x)$. -/
theorem pmfSetProb_topSubset_one_eq_sup' {P_X : PMF X} {A : Finset X} (hA : A.Nonempty) :
    pmfSetProb P_X (topSubset P_X A 1) = A.sup' hA (fun x ↦ (P_X x).toReal) := by
  refine le_antisymm ?_ (Finset.sup'_le hA _ fun x hx ↦ ?_)
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (card_topSubset_of_le (Finset.one_le_card.mpr hA))
    rw [hx₀, pmfSetProb_singleton]
    exact Finset.le_sup' (fun x ↦ (P_X x).toReal)
      (topSubset_subset P_X A 1 (hx₀ ▸ Finset.mem_singleton_self x₀))
  · exact (pmfSetProb_singleton P_X x).symm.trans_le (pmfSetProb_le_topSubset
      (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩))

/-- On nonempty finite $X$, `pmfSetProb P_X (topUnivSubset P_X 1)` equals
$\max_{x \in X} P_X(x)$. -/
theorem pmfSetProb_topUnivSubset_one_eq_sup' [Nonempty X] (P_X : PMF X) :
    pmfSetProb P_X (topUnivSubset P_X 1) =
      (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal) := by
  rw [topUnivSubset_def]; exact pmfSetProb_topSubset_one_eq_sup' Finset.univ_nonempty

/-- Closed-form evaluation of `listPrivacyUpperBound` at list size $l = 1$ on nonempty finite $X$:
$\pi_u^{(1)}(\rho) = 1 - \max\{\max_x P_X(x),\, \rho \sum_{i \in Z} P_X([f^{-1}(i)]_1)\}$. -/
theorem listPrivacyUpperBound_one_listSize [Nonempty X] (P_X : PMF X) (f : X → Z) (ρ : ℝ) :
    listPrivacyUpperBound P_X f 1 ρ =
      1 - max ((Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal))
        (ρ * ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) 1)) := by
  have hl₁ : 1 ≤ Fintype.card X := Fintype.card_pos
  have hsup := one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax (P_X := P_X) (f := f) (ρ := ρ) hl₁
  have hmax : (Finset.range 2).sup' Finset.nonempty_range_add_one (cardSliceMax P_X f 1 ρ) =
      max (cardSliceMax P_X f 1 ρ 0) (cardSliceMax P_X f 1 ρ 1) := by
    have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    simp only [hr2, Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton]
  have hslice1 : cardSliceMax P_X f 1 ρ 1 =
      (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal) := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl₁, pmfSetProb_topUnivSubset_one_eq_sup']
  have hslice0 : cardSliceMax P_X f 1 ρ 0 =
      ρ * ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) 1) := by
    classical
    have hp0 : (Finset.univ : Finset X).powersetCard 0 = {∅} := by simp
    rw [cardSliceMax_eq_sup' (Nat.zero_le _)]; simp [hp0, upperBoundObj_eq]
  rw [hmax, hslice1, hslice0, max_comm] at hsup; linarith

/-- On nonempty finite $X$ and finite $Z$ for $\rho \le 1$, there exists an add-noise
$\rho$-recoverable channel $W : X \to \mathrm{PMF}\,Z$ whose $1$-list privacy simultaneously equals
`listPrivacyUpperBound P_X f 1 ρ` and `dataRhoPrivacy P_X f ρ`. -/
theorem exists_isAddNoiseChannel_achieves_dataRhoPrivacy [Nonempty X] (P_X : PMF X) (f : X → Z)
    {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∃ W : X → PMF Z, IsRhoRecoverable f ρ W ∧ IsAddNoiseChannel f W ∧
      channelListPrivacy P_X 1 W = listPrivacyUpperBound P_X f 1 ρ ∧
      channelListPrivacy P_X 1 W = dataRhoPrivacy P_X f ρ := by
  classical
  let p_max : ℝ := (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal)
  let q : Z → ℝ := fun i ↦ pmfSetProb P_X (topSubset P_X (fiberFinset f i) 1)
  let Q : ℝ := ∑ i : Z, q i
  have hl₁ : 1 ≤ Fintype.card X := Fintype.card_pos
  have hp_pos : 0 < p_max := by
    by_contra hle; push Not at hle
    have hall : ∀ x : X, (P_X x).toReal = 0 := fun x ↦
      le_antisymm ((Finset.le_sup' (fun y ↦ (P_X y).toReal) (Finset.mem_univ x)).trans hle)
        ENNReal.toReal_nonneg
    have hsum := P_X.sum_toReal_eq_one; simp [hall] at hsum
  have hx_le_q : ∀ x : X, (P_X x).toReal ≤ q (f x) := fun x ↦
    (pmfSetProb_singleton P_X x).symm.trans_le (pmfSetProb_le_topSubset (Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr (mem_fiberFinset_iff.mpr rfl), Finset.card_singleton x⟩))
  have hq_nonneg : ∀ i : Z, 0 ≤ q i := fun _ ↦ pmfSetProb_nonneg P_X _
  have hq_le_p : ∀ i : Z, q i ≤ p_max := fun i ↦ by
    obtain ⟨L, hsub, hL⟩ := Finset.exists_superset_card_eq
      ((card_topSubset P_X (fiberFinset f i) 1).trans_le (min_le_left _ _)) hl₁
    exact (pmfSetProb_mono hsub).trans ((pmfSetProb_le_topUnivSubset
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L, hL⟩)).trans_eq
        (pmfSetProb_topUnivSubset_one_eq_sup' P_X))
  have hp_le_Q : p_max ≤ Q := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal)
    exact hx₀.trans_le ((hx_le_q x₀).trans
      (Finset.single_le_sum (fun i _ ↦ hq_nonneg i) (Finset.mem_univ (f x₀))))
  have hQ_pos : 0 < Q := hp_pos.trans_le hp_le_Q
  let r : ℝ := max (p_max / Q) ρ
  have hr_nonneg : 0 ≤ r := (div_pos hp_pos hQ_pos).le.trans (le_max_left _ _)
  have hr_le_one : r ≤ 1 := max_le (div_le_one_of_le₀ hp_le_Q hQ_pos.le) hρ
  have hρ_le_r : ρ ≤ r := le_max_right _ _
  have hrQ_eq : r * Q = max p_max (ρ * Q) := by
    rw [show r * Q = max (p_max / Q * Q) (ρ * Q) from max_mul_of_nonneg (p_max / Q) ρ hQ_pos.le,
      div_mul_cancel₀ p_max hQ_pos.ne']
  have hq_le_rQ : ∀ j : Z, q j ≤ r * Q := fun j ↦
    (hq_le_p j).trans ((le_max_left p_max (ρ * Q)).trans_eq hrQ_eq.symm)
  have hq_le_Q : ∀ j : Z, q j ≤ Q := fun j ↦ (hq_le_p j).trans hp_le_Q
  let N : Z → Z → ℝ := fun j i ↦
    if q j = Q then (if i = j then 1 else 0)
    else (if i = j then r else (1 - r) * (q i / (Q - q j)))
  have hN_kernel : IsDiscreteMarkovKernel N := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; refine ⟨fun j i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [N]; split_ifs with hqj <;> try norm_num
      · exact hr_nonneg
      · exact mul_nonneg (sub_nonneg.mpr hr_le_one)
          (div_nonneg (hq_nonneg i) (sub_pos.mpr (lt_of_le_of_ne (hq_le_Q j) hqj)).le)
    · by_cases hqj : q j = Q
      · simp [N, hqj]
      · have hsub_pos : 0 < Q - q j := sub_pos.mpr (lt_of_le_of_ne (hq_le_Q j) hqj)
        rw [← Finset.add_sum_erase Finset.univ (N j) (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, N j i =
            ∑ i ∈ Finset.univ.erase j, (1 - r) * (q i / (Q - q j)) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [N, hqj, Finset.ne_of_mem_erase hi]
        have hsum_q : ∑ i ∈ Finset.univ.erase j, q i = Q - q j := by
          linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ j),
            show ∑ i : Z, q i = Q from rfl]
        rw [show N j j = r by simp [N, hqj], herase, ← Finset.mul_sum, ← Finset.sum_div, hsum_q,
          div_self hsub_pos.ne']; ring
  let V : Z → PMF Z := (channelEquivDiscreteMarkovKernel Z Z).symm ⟨N, hN_kernel⟩
  have hV_mat : ∀ j i : Z, (V j i).toReal = N j i := fun j i ↦ by
    rw [← channelEquivDiscreteMarkovKernel_apply V j i, Equiv.apply_symm_apply]
  let W : X → PMF Z := fun x ↦ V (f x)
  have hW_add : IsAddNoiseChannel f W := isAddNoiseChannel_iff.mpr fun _ _ hf ↦ congr_arg V hf
  have hW_recov : IsRhoRecoverable f ρ W := isRhoRecoverable_iff.mpr fun x ↦ by
    change ρ ≤ (V (f x) (f x)).toReal; rw [hV_mat]
    by_cases hqj : q (f x) = Q <;> simp [N, hqj, hρ, hρ_le_r]
  have hcell_le : ∀ (x : X) (i : Z), (P_X x).toReal * (W x i).toReal ≤ r * q i := fun x i ↦ by
    change (P_X x).toReal * (V (f x) i).toReal ≤ r * q i; rw [hV_mat]; dsimp only [N]
    by_cases hqj : q (f x) = Q
    · have hr_one : r = 1 := le_antisymm hr_le_one
        ((by rw [le_antisymm hp_le_Q (hqj ▸ hq_le_p (f x)), div_self hQ_pos.ne'] : 1 ≤ p_max / Q
          ).trans (le_max_left _ _))
      simp only [hqj, ↓reduceIte, hr_one, one_mul]
      by_cases hij : i = f x
      · subst hij; simpa using hx_le_q x
      · simp only [hij, ↓reduceIte, mul_zero]; exact hq_nonneg i
    · simp only [hqj, ↓reduceIte]
      by_cases hij : i = f x
      · subst hij; simp only [↓reduceIte, mul_comm r]
        exact mul_le_mul_of_nonneg_right (hx_le_q x) hr_nonneg
      · simp only [hij, ↓reduceIte]
        have hsub_pos : 0 < Q - q (f x) := sub_pos.mpr (lt_of_le_of_ne (hq_le_Q (f x)) hqj)
        have h2 : q (f x) * (1 - r) ≤ r * (Q - q (f x)) := by linarith [hq_le_rQ (f x)]
        calc (P_X x).toReal * ((1 - r) * (q i / (Q - q (f x))))
            ≤ q (f x) * ((1 - r) * (q i / (Q - q (f x)))) :=
              mul_le_mul_of_nonneg_right (hx_le_q x)
                (mul_nonneg (sub_nonneg.mpr hr_le_one) (div_nonneg (hq_nonneg i) hsub_pos.le))
          _ = q (f x) * (1 - r) * (q i / (Q - q (f x))) := (mul_assoc _ _ _).symm
          _ ≤ r * (Q - q (f x)) * (q i / (Q - q (f x))) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg (hq_nonneg i) hsub_pos.le)
          _ = r * q i := by rw [mul_assoc, mul_div_cancel₀ _ hsub_pos.ne']
  have h1_sub : 1 - channelListPrivacy P_X 1 W ≤ r * Q := by
    rw [one_sub_channelListPrivacy_eq_sum_sup' P_X hl₁ W]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sup'_le _ _ fun L hL ↦ ?_).trans_eq
      (Finset.mul_sum Finset.univ q r).symm
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (mem_listCandidates_iff.mp hL)
    simpa using hcell_le x i
  have hub_le : listPrivacyUpperBound P_X f 1 ρ ≤ channelListPrivacy P_X 1 W := by
    have hub_eq := listPrivacyUpperBound_one_listSize P_X f ρ
    change listPrivacyUpperBound P_X f 1 ρ = 1 - max p_max (ρ * Q) at hub_eq; linarith [hrQ_eq]
  have hW_eq_ub : channelListPrivacy P_X 1 W = listPrivacyUpperBound P_X f 1 ρ :=
    le_antisymm (channelListPrivacy_le_listPrivacyUpperBound P_X hl₁ hW_recov) hub_le
  refine ⟨W, hW_recov, hW_add, hW_eq_ub, ?_⟩
  rw [dataRhoPrivacy_def]
  exact le_antisymm (le_listRhoPrivacy_of_isRhoRecoverable P_X hl₁ hW_recov)
    ((listRhoPrivacy_le_listPrivacyUpperBound P_X f hl₁ hρ).trans_eq hW_eq_ub.symm)
/-- Tightness of `listPrivacyUpperBound` at list size $l = 1$: on nonempty finite $X$ for
$\rho \le 1$, `dataRhoPrivacy P_X f ρ = listPrivacyUpperBound P_X f 1 ρ`. -/
theorem dataRhoPrivacy_eq_listPrivacyUpperBound [Nonempty X] (P_X : PMF X) (f : X → Z) {ρ : ℝ}
    (hρ : ρ ≤ 1) : dataRhoPrivacy P_X f ρ = listPrivacyUpperBound P_X f 1 ρ := by
  obtain ⟨W, _, _, h1, h2⟩ := exists_isAddNoiseChannel_achieves_dataRhoPrivacy P_X f hρ
  exact h2.symm.trans h1

/-- Closed-form expression for `dataRhoPrivacy P_X f ρ` on nonempty finite $X$ when $\rho \le 1$:
$1 - \max\{\max_x P_X(x),\, \rho \sum_{i \in Z} P_X([f^{-1}(i)]_1)\}$. -/
theorem dataRhoPrivacy_eq_one_sub_max [Nonempty X] (P_X : PMF X) (f : X → Z) {ρ : ℝ} (hρ : ρ ≤ 1) :
    dataRhoPrivacy P_X f ρ =
      1 - max ((Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x ↦ (P_X x).toReal))
        (ρ * ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i) 1)) :=
  (dataRhoPrivacy_eq_listPrivacyUpperBound P_X f hρ).trans
    (listPrivacyUpperBound_one_listSize P_X f ρ)
end ListSizeOneTightness

/-! ### Worked Example 2: non-binary tightness despite residual fiber slack (`Fin 5 → Fin 3`) -/

section SlackWorkedExample
/-- Surjective ternary map `![0, 0, 1, 1, 2] : Fin 5 → Fin 3` with fiber sizes $2, 2, 1$. -/
def slackExampleMap : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
/-- Unfolding formula for `Papers.arxiv_2307_05828.slackExampleMap`. -/
lemma slackExampleMap_def : slackExampleMap = ![0, 0, 1, 1, 2] := by rfl

/-- Uniform PMF on `Fin 5` assigning probability $1 / 5$ to every element. -/
noncomputable def unifFivePMF : PMF (Fin 5) :=
  PMF.ofFintype (fun _ : Fin 5 ↦ (5 : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (by norm_num : (5 : ℝ≥0∞) ≠ 0) (by norm_num)])
/-- Unfolding formula for `Papers.arxiv_2307_05828.unifFivePMF`. -/
lemma unifFivePMF_def :
    unifFivePMF = PMF.ofFintype (fun _ : Fin 5 ↦ (5 : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (by norm_num : (5 : ℝ≥0∞) ≠ 0) (by norm_num)]) := by rfl
/-- Point-mass evaluation of `Papers.arxiv_2307_05828.unifFivePMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma unifFivePMF_apply (x : Fin 5) : unifFivePMF x = (5 : ℝ≥0∞)⁻¹ := by rfl
/-- Real point-mass evaluation of `Papers.arxiv_2307_05828.unifFivePMF`. -/
@[grind =] lemma toReal_unifFivePMF_apply (x : Fin 5) : (unifFivePMF x).toReal = 1 / 5 := by
  rw [unifFivePMF_apply, ENNReal.toReal_inv]; norm_num
/-- Subset probability mass under `unifFivePMF`: $|A| / 5$. -/
theorem pmfSetProb_unifFivePMF (A : Finset (Fin 5)) :
    pmfSetProb unifFivePMF A = (A.card : ℝ) / 5 := by
  rw [pmfSetProb_def]; simp only [toReal_unifFivePMF_apply, Finset.sum_const, nsmul_eq_mul]; ring

private lemma fiberFinset_slackExampleMap (i : Fin 3) :
    fiberFinset slackExampleMap i = ![{0, 1}, {2, 3}, {4}] i := by
  fin_cases i <;> ext x <;> fin_cases x <;> simp [slackExampleMap]
private lemma upperBoundObj_slackExample_empty (ρ : ℝ) :
    upperBoundObj unifFivePMF slackExampleMap 2 ρ ∅ = ρ := by
  rw [upperBoundObj_eq, Fin.sum_univ_three]
  simp only [fiberFinset_slackExampleMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero, pmfSetProb_unifFivePMF,
    card_topSubset]
  rw [show ({0, 1} : Finset (Fin 5)).card = 2 by decide,
    show ({2, 3} : Finset (Fin 5)).card = 2 by decide,
    show ({4} : Finset (Fin 5)).card = 1 by decide]; norm_num
private lemma upperBoundObj_slackExample_singleton (ρ : ℝ) (x : Fin 5) :
    upperBoundObj unifFivePMF slackExampleMap 2 ρ {x} =
      if x = 4 then 1 / 5 + (2 / 5) * ρ else 1 / 5 + (3 / 5) * ρ := by
  have hmin (s : Finset (Fin 5)) : min 1 s.card = if s = ∅ then 0 else 1 := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · simp only [hs.ne_empty, ↓reduceIte]; exact Nat.min_eq_left (Finset.one_le_card.mpr hs)
  rw [upperBoundObj_eq, Fin.sum_univ_three]
  simp only [fiberFinset_slackExampleMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finset.card_singleton, show 2 - 1 = 1 by rfl, pmfSetProb_unifFivePMF,
    card_topSubset, hmin]
  fin_cases x <;> dsimp <;>
    simp only [Finset.sdiff_eq_empty_iff_subset, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_singleton, Fin.reduceEq, and_false, ↓reduceIte] <;>
    norm_num <;> ring
private lemma one_sub_listPrivacyUpperBound_slackExample_eq (ρ : ℝ) :
    1 - listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ =
      max ρ (max (max (1 / 5 + (3 / 5) * ρ) (1 / 5 + (2 / 5) * ρ)) (2 / 5)) := by
  have hl : 2 ≤ Fintype.card (Fin 5) := by simp
  have hsup := one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax
    (P_X := unifFivePMF) (f := slackExampleMap) (ρ := ρ) hl
  have hmax : (Finset.range 3).sup' Finset.nonempty_range_add_one
        (cardSliceMax unifFivePMF slackExampleMap 2 ρ) =
      max (cardSliceMax unifFivePMF slackExampleMap 2 ρ 0)
        (max (cardSliceMax unifFivePMF slackExampleMap 2 ρ 1)
          (cardSliceMax unifFivePMF slackExampleMap 2 ρ 2)) := by
    have hr3 : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
    simp only [hr3, Finset.sup'_insert (H := Finset.insert_nonempty 1 {2}),
      Finset.sup'_insert (H := Finset.singleton_nonempty 2), Finset.sup'_singleton]
  have hs0 : cardSliceMax unifFivePMF slackExampleMap 2 ρ 0 = ρ := by
    have hp0 : (Finset.univ : Finset (Fin 5)).powersetCard 0 = {∅} := by simp
    rw [cardSliceMax_eq_sup' (by simp)]; simp [hp0, upperBoundObj_slackExample_empty]
  have hs2 : cardSliceMax unifFivePMF slackExampleMap 2 ρ 2 = 2 / 5 := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl, pmfSetProb_unifFivePMF,
      card_topUnivSubset_of_le hl]; norm_num
  have hs1 : cardSliceMax unifFivePMF slackExampleMap 2 ρ 1 =
      max (1 / 5 + (3 / 5) * ρ) (1 / 5 + (2 / 5) * ρ) := by
    rw [cardSliceMax_eq_sup' (by simp)]; refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [Finset.sup'_le_iff]; intro Λ hΛ
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hΛ).2
      rw [upperBoundObj_slackExample_singleton]; split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
    · have hle := Finset.le_sup' (upperBoundObj unifFivePMF slackExampleMap 2 ρ)
        (by decide : ({0} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 1)
      rw [upperBoundObj_slackExample_singleton] at hle
      simpa only [show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte] using hle
    · have hle := Finset.le_sup' (upperBoundObj unifFivePMF slackExampleMap 2 ρ)
        (by decide : ({4} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 1)
      rw [upperBoundObj_slackExample_singleton] at hle; simpa only [↓reduceIte] using hle
  rw [hsup, hmax, hs0, hs1, hs2]
/-- For $\rho \le 1 / 3$, `listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ = 3 / 5`. -/
theorem listPrivacyUpperBound_slackExample_of_le_third {ρ : ℝ} (hρ : ρ ≤ 1 / 3) :
    listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ = 3 / 5 := by
  have h1 := one_sub_listPrivacyUpperBound_slackExample_eq ρ
  have hmax : max ρ (max (max (1 / 5 + (3 / 5) * ρ) (1 / 5 + (2 / 5) * ρ)) (2 / 5)) = 2 / 5 :=
    le_antisymm (max_le (by linarith) (max_le (max_le (by linarith) (by linarith)) le_rfl))
      ((le_max_right _ _).trans (le_max_right _ _))
  linarith

/-- For $1 / 3 \le \rho \le 1 / 2$, `listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ` equals
$4 / 5 - (3 / 5)\,\rho$. -/
theorem listPrivacyUpperBound_slackExample_of_third_le_of_le_half {ρ : ℝ}
    (hρ₁ : 1 / 3 ≤ ρ) (hρ₂ : ρ ≤ 1 / 2) :
    listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ = 4 / 5 - (3 / 5) * ρ := by
  have h1 := one_sub_listPrivacyUpperBound_slackExample_eq ρ
  have hmax : max ρ (max (max (1 / 5 + (3 / 5) * ρ) (1 / 5 + (2 / 5) * ρ)) (2 / 5)) =
      1 / 5 + (3 / 5) * ρ :=
    le_antisymm (max_le (by linarith) (max_le (max_le le_rfl (by linarith)) (by linarith)))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  linarith

/-- For $1 / 2 \le \rho$, `listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ = 1 - ρ`. -/
theorem listPrivacyUpperBound_slackExample_of_half_le {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ = 1 - ρ := by
  have h1 := one_sub_listPrivacyUpperBound_slackExample_eq ρ
  have hmax : max ρ (max (max (1 / 5 + (3 / 5) * ρ) (1 / 5 + (2 / 5) * ρ)) (2 / 5)) = ρ :=
    le_antisymm (max_le le_rfl (max_le (max_le (by linarith) (by linarith)) (by linarith)))
      (le_max_left _ _)
  linarith

/-- For $1 / 2 \le \rho$, the empty set $\emptyset$ satisfies
`IsLambdaMaximizer unifFivePMF slackExampleMap 2 ρ ∅`. -/
theorem isLambdaMaximizer_slackExample_empty {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    IsLambdaMaximizer unifFivePMF slackExampleMap 2 ρ ∅ := by
  refine isLambdaMaximizer_iff.mpr ⟨Nat.zero_le 2, fun Λ' hΛ' ↦ ?_⟩
  have hub := listPrivacyUpperBound_le_one_sub_upperBoundObj
    (P_X := unifFivePMF) (f := slackExampleMap) (ρ := ρ) hΛ'
  rw [listPrivacyUpperBound_slackExample_of_half_le hρ] at hub
  rw [upperBoundObj_slackExample_empty]; linarith

/-- Strict residual fiber slack for `slackExampleMap` at output $2 \in \mathrm{Fin}\,3$ and
$\Lambda = \emptyset$: $|f^{-1}(2) \setminus \emptyset| < 2 - |\emptyset|$. -/
theorem card_sdiff_fiberFinset_slackExample_two_lt :
    (fiberFinset slackExampleMap 2 \ (∅ : Finset (Fin 5))).card <
      2 - (∅ : Finset (Fin 5)).card := by rw [fiberFinset_slackExampleMap]; decide

/-- Explicit add-noise query-response channel $\mathrm{Fin}\,5 \to \mathrm{PMF}(\mathrm{Fin}\,3)$
associated with `slackExampleMap` for $0 \le \rho \le 1$. -/
noncomputable def slackExampleChannel (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    Fin 5 → PMF (Fin 3) :=
  (channelEquivDiscreteMarkovKernel (Fin 5) (Fin 3)).symm
    ⟨fun x i ↦ ![![ρ, 1 - ρ, 0], ![1 - ρ, ρ, 0], ![(1 - ρ) / 2, (1 - ρ) / 2, ρ]]
      (slackExampleMap x) i, by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩
      · fin_cases x <;> fin_cases i <;> simp [slackExampleMap] <;> linarith
      · fin_cases x <;> rw [Fin.sum_univ_three] <;> simp [slackExampleMap]⟩

/-- Unfolding formula for `Papers.arxiv_2307_05828.slackExampleChannel`. -/
lemma slackExampleChannel_def (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    slackExampleChannel ρ hρ₀ hρ₁ = (channelEquivDiscreteMarkovKernel (Fin 5) (Fin 3)).symm
      ⟨fun x i ↦ ![![ρ, 1 - ρ, 0], ![1 - ρ, ρ, 0], ![(1 - ρ) / 2, (1 - ρ) / 2, ρ]]
        (slackExampleMap x) i, by
        rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩
        · fin_cases x <;> fin_cases i <;> simp [slackExampleMap] <;> linarith
        · fin_cases x <;> rw [Fin.sum_univ_three] <;> simp [slackExampleMap]⟩ := by rfl

/-- Real transition probabilities of `slackExampleChannel` on `Fin 5 × Fin 3`. -/
@[simp, grind =] lemma toReal_slackExampleChannel_apply (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (x : Fin 5) (i : Fin 3) :
    (slackExampleChannel ρ hρ₀ hρ₁ x i).toReal =
      ![![ρ, 1 - ρ, 0], ![1 - ρ, ρ, 0], ![(1 - ρ) / 2, (1 - ρ) / 2, ρ]] (slackExampleMap x) i := by
  rw [slackExampleChannel_def, ← channelEquivDiscreteMarkovKernel_apply, Equiv.apply_symm_apply]

/-- `slackExampleChannel ρ hρ₀ hρ₁` is $\rho$-recoverable with respect to `slackExampleMap`. -/
theorem isRhoRecoverable_slackExampleChannel {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsRhoRecoverable slackExampleMap ρ (slackExampleChannel ρ hρ₀ hρ₁) := by
  rw [isRhoRecoverable_iff]; intro x; rw [toReal_slackExampleChannel_apply]
  fin_cases x <;> simp [slackExampleMap]

/-- `slackExampleChannel ρ hρ₀ hρ₁` is an add-noise mechanism with respect to `slackExampleMap`. -/
theorem isAddNoiseChannel_slackExampleChannel {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsAddNoiseChannel slackExampleMap (slackExampleChannel ρ hρ₀ hρ₁) := by
  rw [isAddNoiseChannel_iff]; intro x₁ x₂ hf; ext i
  rw [← ENNReal.ofReal_toReal ((slackExampleChannel ρ hρ₀ hρ₁ x₁).apply_ne_top i),
    ← ENNReal.ofReal_toReal ((slackExampleChannel ρ hρ₀ hρ₁ x₂).apply_ne_top i),
    toReal_slackExampleChannel_apply, toReal_slackExampleChannel_apply, hf]

/-- For $1 / 2 \le \rho \le 1$, `slackExampleChannel` has $2$-list privacy $1 - \rho$ under
`unifFivePMF`. -/
theorem channelListPrivacy_slackExampleChannel {ρ : ℝ} (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    channelListPrivacy unifFivePMF 2 (slackExampleChannel ρ (by linarith) hρ₁) = 1 - ρ := by
  let M : Fin 5 → Fin 3 → ℝ := fun x i ↦
    ![![ρ, 1 - ρ, 0], ![1 - ρ, ρ, 0], ![(1 - ρ) / 2, (1 - ρ) / 2, ρ]] (slackExampleMap x) i
  let g : Fin 3 → Finset (Fin 5) := ![{0, 1}, {2, 3}, {0, 4}]
  have hcol : ∀ (x : Fin 5) (i : Fin 3), i ≠ 2 → M x i ≤ ρ := fun x i hi ↦ by
    fin_cases x <;> fin_cases i <;> simp [M, slackExampleMap] at hi ⊢ <;> linarith
  have hg_map : IsMAPListEstimator unifFivePMF 2 (slackExampleChannel ρ (by linarith) hρ₁) g := by
    rw [isMAPListEstimator_iff]; refine ⟨fun i ↦ by fin_cases i <;> decide, fun i L hL ↦ ?_⟩
    simp_rw [toReal_unifFivePMF_apply, toReal_slackExampleChannel_apply, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); change ∑ x ∈ L, M x i ≤ ∑ x ∈ g i, M x i
    fin_cases i <;> dsimp
    · have hle := Finset.sum_le_sum fun x (_ : x ∈ L) ↦ hcol x 0 (by decide)
      rw [show ∑ x ∈ g 0, M x 0 = 2 * ρ by simp [g, M, slackExampleMap]; ring]
      rw [Finset.sum_const, hL, nsmul_eq_mul] at hle; push_cast at hle; linarith
    · have hle := Finset.sum_le_sum fun x (_ : x ∈ L) ↦ hcol x 1 (by decide)
      rw [show ∑ x ∈ g 1, M x 1 = 2 * ρ by simp [g, M, slackExampleMap]; ring]
      rw [Finset.sum_const, hL, nsmul_eq_mul] at hle; push_cast at hle; linarith
    · have hle : ∑ x ∈ L, M x 2 ≤ ∑ x ∈ (Finset.univ : Finset (Fin 5)), M x 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun x _ _ ↦ by
          fin_cases x <;> simp [M, slackExampleMap]; linarith
      linarith [show ∑ x ∈ (Finset.univ : Finset (Fin 5)), M x 2 = ρ by
        simp [Fin.sum_univ_five, M, slackExampleMap],
        show ∑ x ∈ g 2, M x 2 = ρ by simp [g, M, slackExampleMap]]
  rw [← hg_map.listEstErrorProb_eq_channelListPrivacy, listEstErrorProb_eq_one_sub_sum,
    Fin.sum_univ_three]
  simp_rw [toReal_unifFivePMF_apply, toReal_slackExampleChannel_apply]; simp [g, slackExampleMap]
  ring

/-- For $1 / 2 \le \rho \le 1$, `listRhoPrivacy unifFivePMF slackExampleMap 2 ρ = 1 - ρ`. -/
theorem listRhoPrivacy_slackExample_eq_one_sub {ρ : ℝ} (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFivePMF slackExampleMap 2 ρ = 1 - ρ := by
  have hl : 2 ≤ Fintype.card (Fin 5) := by simp
  exact le_antisymm ((listRhoPrivacy_le_listPrivacyUpperBound unifFivePMF slackExampleMap hl hρ₁
    ).trans_eq (listPrivacyUpperBound_slackExample_of_half_le hρ₀))
    ((channelListPrivacy_slackExampleChannel hρ₀ hρ₁) ▸ le_listRhoPrivacy_of_isRhoRecoverable
      unifFivePMF hl (isRhoRecoverable_slackExampleChannel (by linarith) hρ₁))

/-- For $1 / 2 \le \rho \le 1$, `listRhoPrivacy unifFivePMF slackExampleMap 2 ρ` equals
`listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ`. -/
theorem listRhoPrivacy_slackExample_eq_listPrivacyUpperBound {ρ : ℝ}
    (hρ₀ : 1 / 2 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFivePMF slackExampleMap 2 ρ =
      listPrivacyUpperBound unifFivePMF slackExampleMap 2 ρ :=
  (listRhoPrivacy_slackExample_eq_one_sub hρ₀ hρ₁).trans
    (listPrivacyUpperBound_slackExample_of_half_le hρ₀).symm
end SlackWorkedExample

end Papers.arxiv_2307_05828
