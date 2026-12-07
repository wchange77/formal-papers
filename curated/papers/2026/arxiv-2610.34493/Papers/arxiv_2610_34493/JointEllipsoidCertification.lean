module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.JointRegionCoverage
public import Papers.arxiv_2610_34493.FixedCheckpointStopping
public import Papers.arxiv_2610_34493.StarCovAndBoxDual

import Mathlib.Tactic.NormNum

/-!
# Enclosing Ellipsoid Certification and Concrete Appendix E Dual Lower Bound

Formalization of the second half of Proposition 3 and the concrete joint-ellipsoid instantiation
of Appendix E in Ahadi and
Paynabar, *Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Enclosing ellipsoid `E_j` and certification implication**:
   `jointChiSqRatio`, `jointMaxNormalizedSqErr`, `jointEnclosingEllipsoid`,
   `jointConfidenceSet_subset_jointEnclosingEllipsoid`, `checkpointCertifies_of_enclosingEllipsoid`,
   and `proposition_three_joint_certification`.
2. **Concrete Appendix E dual lower bound for `C_j^{joint}` (lines 1026–1053)**:
   `jointMeanLinOp`, `jointVarLinOp`, `jointVarAdjOp`, `jointObsShift`,
   `jointVarLinOp_inner_eq`, `norm_jointOp_sub_sq_eq`, and
   `jointConfidenceSet_box_dual_lower_bound`.

## Main declarations

- `Papers.arxiv_2610_34493.jointChiSqRatio`,
  `Papers.arxiv_2610_34493.jointMaxNormalizedSqErr`,
  `Papers.arxiv_2610_34493.jointEnclosingEllipsoid`,
  `Papers.arxiv_2610_34493.jointConfidenceSet_subset_jointEnclosingEllipsoid`,
  `Papers.arxiv_2610_34493.checkpointCertifies_of_enclosingEllipsoid`,
  `Papers.arxiv_2610_34493.proposition_three_joint_certification`.
- `Papers.arxiv_2610_34493.jointMeanLinOp`, `Papers.arxiv_2610_34493.jointVarLinOp`,
  `Papers.arxiv_2610_34493.jointVarAdjOp`, `Papers.arxiv_2610_34493.jointObsShift`,
  `Papers.arxiv_2610_34493.jointVarLinOp_inner_eq`,
  `Papers.arxiv_2610_34493.norm_jointOp_sub_sq_eq`,
  `Papers.arxiv_2610_34493.jointConfidenceSet_box_dual_lower_bound`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 6 (`\label{prop:joint-coverage}`, lines 504–523) and Appendix A.6 (`\label{app:proof6}`,
  lines 899–904): Section 1.
- Appendix E (lines 1026–1053): Section 2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Enclosing Ellipsoid `E_j` and Certification Implication -/

section EnclosingEllipsoid

private lemma one_sub_le_of_measureReal_compl_le'' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} {δ : ℝ} (hGc : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real G := by
  have huniv : P.real Set.univ ≤ P.real G + P.real Gᶜ := by
    have hsub : Set.univ ⊆ G ∪ Gᶜ := fun x _ ↦ em (x ∈ G)
    exact (measureReal_mono hsub).trans (measureReal_union_le G Gᶜ)
  rw [probReal_univ] at huniv
  linarith

/-- Upper-to-lower chi-square quantile ratio
`ρ_{q,j} = χ²_{ν, 1 - a} / χ²_{ν, a}`. -/
def jointChiSqRatio (ν a : ℝ) : ℝ :=
  (chiSquaredMeasure ν).quantile (1 - a) / (chiSquaredMeasure ν).quantile a

theorem jointChiSqRatio_def (ν a : ℝ) :
    jointChiSqRatio ν a =
      (chiSquaredMeasure ν).quantile (1 - a) / (chiSquaredMeasure ν).quantile a := by
  rfl

@[simp, grind =]
theorem jointChiSqRatio_apply (ν a : ℝ) :
    jointChiSqRatio ν a =
      (chiSquaredMeasure ν).quantile (1 - a) / (chiSquaredMeasure ν).quantile a := by
  rfl

theorem jointChiSqRatio_pos {ν a : ℝ} (hν : 0 < ν) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < jointChiSqRatio ν a := by
  rw [jointChiSqRatio_def]
  exact div_pos (chiSquaredMeasure_quantile_pos hν (by linarith) (by linarith))
    (chiSquaredMeasure_quantile_pos hν ha0 ha1)

/-- Worst-case scaled squared moment discrepancy `‖w_j(θ)‖₂² = ‖(D_j^{max})⁻¹ (B_S(θ) -
B_S(θ★))‖₂²`. -/
def jointMaxNormalizedSqErr {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ q : S,
    ((queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1) /
      Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2 +
  ∑ q : S,
    ((queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1) /
      (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2

theorem jointMaxNormalizedSqErr_def {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointMaxNormalizedSqErr φQ S θstar ρ v n θ =
      ∑ q : S,
        ((queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1) /
          Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2 +
      ∑ q : S,
        ((queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1) /
          (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 := by
  rfl

@[simp, grind =]
theorem jointMaxNormalizedSqErr_apply {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointMaxNormalizedSqErr φQ S θstar ρ v n θ =
      ∑ q : S,
        ((queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1) /
          Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2 +
      ∑ q : S,
        ((queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1) /
          (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 := by
  rfl

/-- Deterministic enclosing ellipsoid `E_j = {θ ∈ Θ : ‖w_j(θ)‖₂² ≤ 4 c_j}` centered at `θ★`. -/
def jointEnclosingEllipsoid {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ) (c_j : ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ ∈ Θ | jointMaxNormalizedSqErr φQ S θstar ρ v n θ ≤ 4 * c_j}

theorem jointEnclosingEllipsoid_def {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ) (c_j : ℝ) :
    jointEnclosingEllipsoid φQ S Θ θstar ρ v n c_j =
      {θ ∈ Θ | jointMaxNormalizedSqErr φQ S θstar ρ v n θ ≤ 4 * c_j} := by
  rfl

@[simp, grind =]
theorem mem_jointEnclosingEllipsoid_iff {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ρ v : S → ℝ) (n : S → ℕ) (c_j : ℝ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ jointEnclosingEllipsoid φQ S Θ θstar ρ v n c_j ↔
      θ ∈ Θ ∧ jointMaxNormalizedSqErr φQ S θstar ρ v n θ ≤ 4 * c_j := by
  rfl

private lemma sq_sub_le_two_mul_sq_add {a b y : ℝ} :
    (a - b) ^ 2 ≤ 2 * (a - y) ^ 2 + 2 * (b - y) ^ 2 := by
  have hnonneg : 0 ≤ (a + b - 2 * y) ^ 2 := sq_nonneg _
  linarith

/-- **Ellipsoid enclosure**: when
`θ★ ∈ C_j^{joint}` and `0 < U_q ≤ ρ_q v_q` for all `q ∈ S`, the triangle inequality in `D_j⁻¹`
coordinates and scale monotonicity place `C_j^{joint} ⊆ E_j`. -/
theorem jointConfidenceSet_subset_jointEnclosingEllipsoid {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ybar sSq U ρ v : S → ℝ) (n : S → ℕ) (c_j : ℝ) {eligible : Prop}
    (helig : eligible)
    (hθstar : θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible)
    (hn : ∀ q : S, 2 ≤ n q)
    (hU_pos : ∀ q : S, 0 < U q) (hU_le : ∀ q : S, U q ≤ ρ q * v q) :
    jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible ⊆
      jointEnclosingEllipsoid φQ S Θ θstar ρ v n c_j := by
  rw [mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ helig] at hθstar
  intro θ hθ
  rw [mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ helig] at hθ
  rw [mem_jointEnclosingEllipsoid_iff]
  refine ⟨hθ.1, ?_⟩
  rw [jointMaxNormalizedSqErr_def]
  have hmean_sum :
      (∑ q : S, ((queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1) /
        Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2) ≤
      2 * (∑ q : S, ((queryMean φQ θ.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2) +
      2 * (∑ q : S, ((queryMean φQ θstar.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hn_pos : (0 : ℝ) < n q := by
      have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
      linarith
    have hU := hU_pos q
    have hρv : 0 < ρ q * v q := hU.trans_le (hU_le q)
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (div_le_div_of_nonneg_right (hU_le q) hn_pos.le)).trans ?_
    exact div_le_div_of_nonneg_right sq_sub_le_two_mul_sq_add (by positivity)
  have hvar_sum :
      (∑ q : S, ((queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1) /
        (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) ≤
      2 * (∑ q : S, ((queryVar φQ θ.2 q.1 - sSq q) /
        (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) +
      2 * (∑ q : S, ((queryVar φQ θstar.2 q.1 - sSq q) /
        (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hν_pos : (0 : ℝ) < (n q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
      linarith
    have hU := hU_pos q
    have hρv : 0 < ρ q * v q := hU.trans_le (hU_le q)
    have h2ν : (0 : ℝ) ≤ 2 / ((n q : ℝ) - 1) := div_nonneg (by norm_num) hν_pos.le
    simp only [div_pow, mul_pow, Real.sq_sqrt h2ν, ← mul_div_assoc, ← add_div]
    have hU_sq : U q ^ 2 ≤ (ρ q * v q) ^ 2 := by nlinarith [hU_le q]
    have hden_le : U q ^ 2 * 2 / ((n q : ℝ) - 1) ≤ ρ q ^ 2 * v q ^ 2 * 2 / ((n q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hν_pos.le
    have hden_pos : 0 < U q ^ 2 * 2 / ((n q : ℝ) - 1) := div_pos (by positivity) hν_pos
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le).trans
      (div_le_div_of_nonneg_right sq_sub_le_two_mul_sq_add hden_pos.le)
  have hθ_err := hθ.2
  have hθs_err := hθstar.2
  rw [jointNormalizedSqErr_def] at hθ_err hθs_err
  linarith

/-- Deterministic single-checkpoint certification from enclosing ellipsoid margin: if
`θ★ ∈ H ⊆ E`, `eligible`, `lowerBound` is sound and within solver error `η` of the exact
infimum over `H`, and every competitor contrast infimum over `E` exceeds `η`, then `x★` is
certified and `checkpointCandidate H eligible lowerBound = some x★`. -/
theorem checkpointCertifies_of_enclosingEllipsoid {M K : ℕ}
    {H E : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Prop} {c η : ℝ} (hη : 0 ≤ η) {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {lowerBound : Fin K → Fin K → ℝ}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθstar : θstar ∈ H) (hsub : H ⊆ E) (helig : eligible)
    (hsound : ∀ x z : Fin K, z ≠ x →
      lowerBound x z ≤ sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H))
    (xstar : Fin K)
    (hacc : ∀ z : Fin K, z ≠ xstar →
      sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' H) - η ≤
        lowerBound xstar z)
    (hmargin : ∀ z : Fin K, z ≠ xstar →
      η < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' E)) :
    checkpointCertifies H eligible lowerBound xstar ∧
      checkpointCandidate H eligible lowerBound = some xstar := by
  have hH_ne : H.Nonempty := ⟨θstar, hθstar⟩
  have hcert : checkpointCertifies H eligible lowerBound xstar := by
    rw [checkpointCertifies_iff]
    refine ⟨helig, hH_ne, fun z hz ↦ ?_⟩
    have hinf_mono :
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' E) ≤
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' H) := by
      refine csInf_le_csInf ?_ (hH_ne.image _) (Set.image_mono hsub)
      by_contra hnb
      have hm := hmargin z hz
      rw [Real.sInf_of_not_bddBelow hnb] at hm
      linarith
    have h1 := hmargin z hz
    have h2 := hacc z hz
    linarith
  refine ⟨hcert, ?_⟩
  have hex_some : ∃ y : Fin K, checkpointCandidate H eligible lowerBound = some y := by
    by_contra hnone
    have hnone' := Option.eq_none_iff_forall_ne_some.mpr fun y hy ↦ hnone ⟨y, hy⟩
    rw [checkpointCandidate_def, List.find?_eq_none] at hnone'
    have hfalse := hnone' xstar (List.mem_finRange xstar)
    rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hcert] at hfalse
    simp at hfalse
  obtain ⟨y, hy⟩ := hex_some
  have hy_cert := checkpointCertifies_of_checkpointCandidate_eq_some hy
  rw [checkpointCertifies_iff] at hy_cert hcert
  rcases eq_or_ne y xstar with rfl | hne
  · exact hy
  · exfalso
    have hy_pos : 0 < lowerBound y xstar := hy_cert.2.2 xstar (Ne.symm hne)
    have hx_pos : 0 < lowerBound xstar y := hcert.2.2 y hne
    have hy_inf : 0 <
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX xstar) - droRisk c θ.1 θ.2 (φX y)) '' H) :=
      hy_pos.trans_le (hsound y xstar (Ne.symm hne))
    have hx_inf : 0 <
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX y) - droRisk c θ.1 θ.2 (φX xstar)) '' H) :=
      hx_pos.trans_le (hsound xstar y hne)
    have hd1 : 0 < droRisk c θstar.1 θstar.2 (φX xstar) - droRisk c θstar.1 θstar.2 (φX y) := by
      have hbdd :
          BddBelow ((fun θ ↦ droRisk c θ.1 θ.2 (φX xstar) - droRisk c θ.1 θ.2 (φX y)) '' H) := by
        by_contra hnb
        rw [Real.sInf_of_not_bddBelow hnb] at hy_inf
        exact lt_irrefl 0 hy_inf
      exact hy_inf.trans_le (csInf_le hbdd ⟨θstar, hθstar, rfl⟩)
    have hd2 : 0 < droRisk c θstar.1 θstar.2 (φX y) - droRisk c θstar.1 θstar.2 (φX xstar) := by
      have hbdd :
          BddBelow ((fun θ ↦ droRisk c θ.1 θ.2 (φX y) - droRisk c θ.1 θ.2 (φX xstar)) '' H) := by
        by_contra hnb
        rw [Real.sInf_of_not_bddBelow hnb] at hx_inf
        exact lt_irrefl 0 hx_inf
      exact hx_inf.trans_le (csInf_le hbdd ⟨θstar, hθstar, rfl⟩)
    linarith

private lemma checkpointRule_eq_some_of_candidate_eq_some {M J K : ℕ}
    {H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Prop} {lowerBound : Fin J → Fin K → Fin K → ℝ}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθstar : ∀ j : Fin J, θstar ∈ H j)
    (hsound : ∀ (j : Fin J), (H j).Nonempty → ∀ x z : Fin K, eligible j → z ≠ x →
      lowerBound j x z ≤
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j))
    (j : Fin J) (xstar : Fin K)
    (hcand : checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar) :
    checkpointRule H eligible lowerBound = some xstar := by
  have hcert_j := checkpointCertifies_of_checkpointCandidate_eq_some hcand
  have hex_some : ∃ y : Fin K, checkpointRule H eligible lowerBound = some y := by
    by_contra hnone
    have hnone' := Option.eq_none_iff_forall_ne_some.mpr fun y hy ↦ hnone ⟨y, hy⟩
    rw [checkpointRule_def, List.findSome?_eq_none_iff] at hnone'
    have hfalse := hnone' j (List.mem_finRange j)
    rw [hcand] at hfalse
    simp at hfalse
  obtain ⟨y, hy⟩ := hex_some
  obtain ⟨j₀, hj₀_cert⟩ := checkpointCertifies_of_checkpointRule_eq_some hy
  rw [checkpointCertifies_iff] at hj₀_cert hcert_j
  rcases eq_or_ne y xstar with rfl | hne
  · exact hy
  · exfalso
    have hy_pos : 0 < lowerBound j₀ y xstar := hj₀_cert.2.2 xstar (Ne.symm hne)
    have hx_pos : 0 < lowerBound j xstar y := hcert_j.2.2 y hne
    have hy_inf :
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX xstar) - droRisk c θ.1 θ.2 (φX y)) '' H j₀) :=
      hy_pos.trans_le (hsound j₀ ⟨θstar, hθstar j₀⟩ y xstar hj₀_cert.1 (Ne.symm hne))
    have hx_inf :
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX y) - droRisk c θ.1 θ.2 (φX xstar)) '' H j) :=
      hx_pos.trans_le (hsound j ⟨θstar, hθstar j⟩ xstar y hcert_j.1 hne)
    have hd1 : 0 < droRisk c θstar.1 θstar.2 (φX xstar) - droRisk c θstar.1 θstar.2 (φX y) := by
      have hbdd : BddBelow
          ((fun θ ↦ droRisk c θ.1 θ.2 (φX xstar) - droRisk c θ.1 θ.2 (φX y)) '' H j₀) := by
        by_contra hnb
        rw [Real.sInf_of_not_bddBelow hnb] at hy_inf
        exact lt_irrefl 0 hy_inf
      exact hy_inf.trans_le (csInf_le hbdd ⟨θstar, hθstar j₀, rfl⟩)
    have hd2 : 0 < droRisk c θstar.1 θstar.2 (φX y) - droRisk c θstar.1 θstar.2 (φX xstar) := by
      have hbdd : BddBelow
          ((fun θ ↦ droRisk c θ.1 θ.2 (φX y) - droRisk c θ.1 θ.2 (φX xstar)) '' H j) := by
        by_contra hnb
        rw [Real.sInf_of_not_bddBelow hnb] at hx_inf
        exact lt_irrefl 0 hx_inf
      exact hx_inf.trans_le (csInf_le hbdd ⟨θstar, hθstar j, rfl⟩)
    linarith

/-- **Proposition 3, Part 2 (Enclosing-ellipsoid stopping condition and certification)**: with
probability at least
`1 - (δ_s + δ_p + δ_c)` over calibration and data, at every eligible checkpoint `j`,
`θ★ ∈ C_j^{joint}`, `C_j^{joint} ⊆ E_j`, and whenever the exact infimum of each contrast
`R_θ(z) - R_θ(x★)` over `E_j` exceeds the solver error `η_j`, the joint-region certificate
certifies and returns `x★` by checkpoint `j` (`certifiesByCheckpoint`). -/
theorem proposition_three_joint_certification {M J K : ℕ} {Q Ω_cal Ω_data : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_data]
    {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {P_data : Measure Ω_data} [IsProbabilityMeasure P_data]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : Fin J → S → ℕ} (hn : ∀ (j : Fin J) (q : S), 2 ≤ n j q)
    {Y : ∀ (j : Fin J) (q : S), Fin (n j q) → Ω_data → ℝ}
    (hind_data : ∀ j : Fin J, iIndepFun (fun p : Σ q : S, Fin (n j q) ↦ Y j p.1 p.2) P_data)
    (hY_data : ∀ (j : Fin J) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φQ θstar.1 θstar.2 q.1) P_data)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {B : Fin J → ℕ} {T_cal : ∀ j : Fin J, Fin (B j) → Ω_cal → ℝ}
    (hind_cal : ∀ j : Fin J, iIndepFun (T_cal j) P_cal)
    (hT_cal : ∀ (j : Fin J) (b : Fin (B j)),
      HasLaw (T_cal j b) (jointPivotLaw S (fun q ↦ (n j q : ℝ) - 1)) P_cal)
    (k_j : ∀ j : Fin J, Fin (B j))
    {δ_s δ_p δ_c : ℝ} (hS : 0 < S.card) (hJ : 0 < J)
    (hδs_pos : 0 < δ_s) (hδs_lt : δ_s < 2 * (S.card : ℝ) * (J : ℝ))
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : ∀ j : Fin J, (Bin(ℝ, B j, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici (((k_j j).1 : ℝ) + 1)) ≤ δ_c / (J : ℝ))
    (eligible : Fin J → Prop)
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {η : Fin J → ℝ} (hη : ∀ j : Fin J, 0 ≤ η j)
    {lowerBound : Fin J → Ω_cal × Ω_data → Fin K → Fin K → ℝ}
    (hsound : ∀ (j : Fin J) (ω : Ω_cal × Ω_data) (x z : Fin K),
      eligible j → z ≠ x →
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
      let sSq := fun q : S ↦
        sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
      let a := δ_s / (2 * (S.card : ℝ) * (J : ℝ))
      let U := fun q : S ↦
        jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
      let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
      (jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)).Nonempty →
      lowerBound j ω x z ≤
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) ''
          jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)))
    (xstar : Fin K)
    (hacc : ∀ (j : Fin J) (ω : Ω_cal × Ω_data) (z : Fin K),
      eligible j → z ≠ xstar →
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
      let sSq := fun q : S ↦
        sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
      let a := δ_s / (2 * (S.card : ℝ) * (J : ℝ))
      let U := fun q : S ↦
        jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
      let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
      (jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)).Nonempty →
      sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
          jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)) - η j ≤
        lowerBound j ω xstar z) :
    let a := δ_s / (2 * (S.card : ℝ) * (J : ℝ))
    1 - (δ_s + δ_p + δ_c) ≤
      (P_cal.prod P_data).real {ω : Ω_cal × Ω_data |
        let C_j : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) := fun j ↦
          let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
          let sSq := fun q : S ↦
            sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
          let U := fun q : S ↦
            jointVarUpper ((n j q : ℝ) - 1) (sSq q)
              ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
          let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
          jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)
        let E_j : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) := fun j ↦
          let ρ := fun q : S ↦ jointChiSqRatio ((n j q : ℝ) - 1) a
          let v := fun q : S ↦ queryVar φQ θstar.2 q.1
          let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
          jointEnclosingEllipsoid φQ S Θ θstar ρ v (n j) c_j
        (∀ j : Fin J, θstar ∈ C_j j) ∧
        (∀ j : Fin J, eligible j → C_j j ⊆ E_j j) ∧
        (∀ j : Fin J, eligible j →
          (∀ z : Fin K, z ≠ xstar →
            η j <
              sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' E_j j)) →
          checkpointCertifies (C_j j) (eligible j) (lowerBound j ω) xstar ∧
          checkpointCandidate (C_j j) (eligible j) (lowerBound j ω) = some xstar ∧
          checkpointRule C_j eligible (fun j' ↦ lowerBound j' ω) = some xstar ∧
          certifiesByCheckpoint C_j eligible (fun j' ↦ lowerBound j' ω) j xstar)} := by
  intro a
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    exact hδs_lt
  let GoodAll : Set (Ω_cal × Ω_data) := {ω : Ω_cal × Ω_data | ∀ j : Fin J,
    let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
    let sSq := fun q : S ↦
      sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
    let ν := fun q : S ↦ (n j q : ℝ) - 1
    let U := fun q : S ↦ jointVarUpper (ν q) (sSq q) ((chiSquaredMeasure (ν q)).quantile a)
    let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
    let ρ := fun q : S ↦ jointChiSqRatio (ν q) a
    θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j) ∧
      ∀ q : S, queryVar φQ θstar.2 q.1 ≤ U q ∧ U q ≤ ρ q * queryVar φQ θstar.2 q.1}
  have hGoodAll_cov : 1 - (δ_s + δ_p + δ_c) ≤ (P_cal.prod P_data).real GoodAll := by
    refine one_sub_le_of_measureReal_compl_le'' ?_
    let BadJ : Fin J → Set (Ω_cal × Ω_data) := fun j ↦ {ω : Ω_cal × Ω_data |
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
      let sSq := fun q : S ↦
        sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
      let ν := fun q : S ↦ (n j q : ℝ) - 1
      let U := fun q : S ↦ jointVarUpper (ν q) (sSq q) ((chiSquaredMeasure (ν q)).quantile a)
      let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
      let ρ := fun q : S ↦ jointChiSqRatio (ν q) a
      ¬ (θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j) ∧
        ∀ q : S, queryVar φQ θstar.2 q.1 ≤ U q ∧ U q ≤ ρ q * queryVar φQ θstar.2 q.1)}
    have hsub_compl : GoodAllᶜ ⊆ ⋃ j : Fin J, BadJ j := by
      intro ω hω
      change ¬∀ j : Fin J, _ at hω
      push Not at hω
      obtain ⟨j, hj⟩ := hω
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    calc (P_cal.prod P_data).real GoodAllᶜ
        ≤ (P_cal.prod P_data).real (⋃ j : Fin J, BadJ j) := measureReal_mono hsub_compl
      _ ≤ ∑ j : Fin J, (P_cal.prod P_data).real (BadJ j) := measureReal_iUnion_fintype_le BadJ
      _ ≤ ∑ _j : Fin J, (2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ single_checkpoint_joint_bad_le φQ S hθstar (hn j)
              (hind_data j) (hY_data j) hv (hind_cal j) (hT_cal j) (k_j j)
              ha0 ha1 hδp_nonneg hδp_le (hbin j) (eligible j)
      _ = (J : ℝ) * (2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ_s + δ_p + δ_c := by
            dsimp [a]
            field_simp [hS_pos.ne', hJ_pos.ne']
  refine hGoodAll_cov.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [GoodAll, Set.mem_ofPred_eq] at hω
  dsimp only [Set.mem_ofPred_eq]
  have hcov_all : ∀ j : Fin J, θstar ∈
      (let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
       let sSq := fun q : S ↦
         sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
       let U := fun q : S ↦
         jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
       let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
       jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)) :=
    fun j ↦ (hω j).1
  have hsub_all : ∀ j : Fin J, eligible j →
      (let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
       let sSq := fun q : S ↦
         sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
       let U := fun q : S ↦
         jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
       let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
       jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)) ⊆
      (let ρ := fun q : S ↦ jointChiSqRatio ((n j q : ℝ) - 1) a
       let v := fun q : S ↦ queryVar φQ θstar.2 q.1
       let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
       jointEnclosingEllipsoid φQ S Θ θstar ρ v (n j) c_j) := by
    intro j helig
    exact jointConfidenceSet_subset_jointEnclosingEllipsoid φQ S Θ θstar _ _ _ _ _ (n j) _
      helig (hω j).1 (hn j) (fun q ↦ (hv q).trans_le ((hω j).2 q).1)
      (fun q ↦ ((hω j).2 q).2)
  refine ⟨hcov_all, hsub_all, fun j helig hmargin ↦ ?_⟩
  obtain ⟨hcert, hcand⟩ := checkpointCertifies_of_enclosingEllipsoid (hη j) (hcov_all j)
    (hsub_all j helig) helig
    (fun x z hz ↦ hsound j ω x z helig hz ⟨θstar, hcov_all j⟩)
    xstar
    (fun z hz ↦ hacc j ω z helig hz ⟨θstar, hcov_all j⟩)
    hmargin
  have hrule := checkpointRule_eq_some_of_candidate_eq_some hcov_all
    (fun j' hne x z helig' hz ↦ hsound j' ω x z helig' hz hne) j xstar hcand
  exact ⟨hcert, hcand, hrule, (certifiesByCheckpoint_iff _ _ _ _ _).mpr ⟨hrule, j, le_rfl, hcand⟩⟩

end EnclosingEllipsoid

/-! ### 2. Concrete Appendix E Dual Lower Bound for `C_j^{joint}` -/

section ConcreteAppendixEDual

/-- Linear operator mapping latent mean `μ` to the first `|S|` coordinates of
`EuclideanSpace ℝ (S ⊕ S)` scaled by `1 / √(U_q / n_q)` (Appendix E, line 1029). -/
def jointMeanLinOp {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (U : S → ℝ) (n : S → ℕ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (S ⊕ S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ WithLp.toLp 2
        (Sum.elim (fun q : S ↦ queryMean φQ μ q.1 / Real.sqrt (U q / (n q : ℝ)))
          (fun _ : S ↦ 0))
      map_add' := fun μ₁ μ₂ ↦ by
        ext x
        cases x with
        | inl q => simp [queryMean_apply, inner_add_right, add_div]
        | inr q => simp
      map_smul' := fun r μ ↦ by
        ext x
        cases x with
        | inl q => simp [queryMean_apply, inner_smul_right, mul_div_assoc]
        | inr q => simp }

theorem jointMeanLinOp_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) :
    jointMeanLinOp φQ S U n = LinearMap.toContinuousLinearMap
      { toFun := fun μ ↦ WithLp.toLp 2
          (Sum.elim (fun q : S ↦ queryMean φQ μ q.1 / Real.sqrt (U q / (n q : ℝ)))
            (fun _ : S ↦ 0))
        map_add' := fun μ₁ μ₂ ↦ by
          ext x
          cases x with
          | inl q => simp [queryMean_apply, inner_add_right, add_div]
          | inr q => simp
        map_smul' := fun r μ ↦ by
          ext x
          cases x with
          | inl q => simp [queryMean_apply, inner_smul_right, mul_div_assoc]
          | inr q => simp } := by
  rfl

@[simp, grind =]
theorem jointMeanLinOp_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (μ : EuclideanSpace ℝ (Fin M)) (x : S ⊕ S) :
    jointMeanLinOp φQ S U n μ x =
      Sum.elim (fun q : S ↦ queryMean φQ μ q.1 / Real.sqrt (U q / (n q : ℝ)))
        (fun _ : S ↦ 0) x := by
  rfl

/-- Linear map sending latent covariance `S_mat` to the second `|S|` coordinates of
`EuclideanSpace ℝ (S ⊕ S)` scaled by `1 / (U_q √(2 / (n_q - 1)))` (Appendix E, line 1029). -/
def jointVarLinOp {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (U : S → ℝ) (n : S → ℕ) (S_mat : Matrix (Fin M) (Fin M) ℝ) :
    EuclideanSpace ℝ (S ⊕ S) :=
  WithLp.toLp 2
    (Sum.elim (fun _ : S ↦ 0)
      (fun q : S ↦ queryVar φQ S_mat q.1 / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))))

theorem jointVarLinOp_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (S_mat : Matrix (Fin M) (Fin M) ℝ) :
    jointVarLinOp φQ S U n S_mat = WithLp.toLp 2
      (Sum.elim (fun _ : S ↦ 0)
        (fun q : S ↦ queryVar φQ S_mat q.1 / (U q * Real.sqrt (2 / ((n q : ℝ) - 1))))) := by
  rfl

@[simp, grind =]
theorem jointVarLinOp_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (S_mat : Matrix (Fin M) (Fin M) ℝ) (x : S ⊕ S) :
    jointVarLinOp φQ S U n S_mat x =
      Sum.elim (fun _ : S ↦ 0)
        (fun q : S ↦ queryVar φQ S_mat q.1 / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) x := by
  rfl

/-- Matrix-entry adjoint `A₂*` of `jointVarLinOp φQ S U n` with respect to the Frobenius pairing
on `Matrix (Fin M) (Fin M) ℝ` (Appendix E, line 1040). -/
def jointVarAdjOp {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (U : S → ℝ) (n : S → ℕ) (u : EuclideanSpace ℝ (S ⊕ S)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    ∑ q : S, (u (Sum.inr q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
      (φQ q.1 i * φQ q.1 j)

theorem jointVarAdjOp_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (u : EuclideanSpace ℝ (S ⊕ S)) :
    jointVarAdjOp φQ S U n u = Matrix.of fun i j ↦
      ∑ q : S, (u (Sum.inr q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
        (φQ q.1 i * φQ q.1 j) := by
  rfl

@[simp, grind =]
theorem jointVarAdjOp_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (u : EuclideanSpace ℝ (S ⊕ S)) (i j : Fin M) :
    jointVarAdjOp φQ S U n u i j =
      ∑ q : S, (u (Sum.inr q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
        (φQ q.1 i * φQ q.1 j) := by
  rfl

/-- Scaled sample-moment vector `b = D_j⁻¹ B̂_j` in `EuclideanSpace ℝ (S ⊕ S)`
(Appendix E, line 1029). -/
def jointObsShift {Q : Type*} {S : Finset Q} (ybar sSq U : S → ℝ) (n : S → ℕ) :
    EuclideanSpace ℝ (S ⊕ S) :=
  WithLp.toLp 2
    (Sum.elim (fun q : S ↦ ybar q / Real.sqrt (U q / (n q : ℝ)))
      (fun q : S ↦ sSq q / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))))

theorem jointObsShift_def {Q : Type*} {S : Finset Q} (ybar sSq U : S → ℝ) (n : S → ℕ) :
    jointObsShift ybar sSq U n = WithLp.toLp 2
      (Sum.elim (fun q : S ↦ ybar q / Real.sqrt (U q / (n q : ℝ)))
        (fun q : S ↦ sSq q / (U q * Real.sqrt (2 / ((n q : ℝ) - 1))))) := by
  rfl

@[simp, grind =]
theorem jointObsShift_apply {Q : Type*} {S : Finset Q} (ybar sSq U : S → ℝ) (n : S → ℕ)
    (x : S ⊕ S) :
    jointObsShift ybar sSq U n x =
      Sum.elim (fun q : S ↦ ybar q / Real.sqrt (U q / (n q : ℝ)))
        (fun q : S ↦ sSq q / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) x := by
  rfl

/-- Adjoint identity
`⟪u, jointVarLinOp φQ S U n S_mat⟫ = ∑_{i, j} (jointVarAdjOp φQ S U n u)_{ij} S_mat_{ij}`. -/
theorem jointVarLinOp_inner_eq {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (U : S → ℝ) (n : S → ℕ) (u : EuclideanSpace ℝ (S ⊕ S))
    (S_mat : Matrix (Fin M) (Fin M) ℝ) :
    ⟪u, jointVarLinOp φQ S U n S_mat⟫_ℝ =
      ∑ i : Fin M, ∑ j : Fin M, jointVarAdjOp φQ S U n u i j * S_mat i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    jointVarLinOp_apply, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr,
    jointVarAdjOp_apply, queryVar_apply, dotProduct, mulVec]
  simp_rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_div, Finset.sum_mul]
  calc ∑ q : S, ∑ i : Fin M, ∑ j : Fin M,
        (φQ q.1 i * (S_mat i j * φQ q.1 j) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
          u (Sum.inr q)
      = ∑ i : Fin M, ∑ q : S, ∑ j : Fin M,
          (φQ q.1 i * (S_mat i j * φQ q.1 j) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
            u (Sum.inr q) := Finset.sum_comm
    _ = ∑ i : Fin M, ∑ j : Fin M, ∑ q : S,
          (φQ q.1 i * (S_mat i j * φQ q.1 j) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) *
            u (Sum.inr q) := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin M, ∑ j : Fin M, ∑ q : S,
          u (Sum.inr q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1))) *
            (φQ q.1 i * φQ q.1 j) * S_mat i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun q _ ↦ ?_
        ring

/-- Squared Euclidean norm identity
`‖A₁ μ + A₂ Σ - b‖₂² = jointNormalizedSqErr φQ S ybar sSq U n (μ, Σ)`. -/
theorem norm_jointOp_sub_sq_eq {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (ybar sSq U : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    ‖jointMeanLinOp φQ S U n θ.1 + jointVarLinOp φQ S U n θ.2 -
        jointObsShift ybar sSq U n‖ ^ 2 =
      jointNormalizedSqErr φQ S ybar sSq U n θ := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, jointNormalizedSqErr_def]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, jointMeanLinOp_apply, jointVarLinOp_apply,
      jointObsShift_apply, Sum.elim_inl, add_zero, Real.norm_eq_abs, sq_abs, sub_div]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, jointMeanLinOp_apply, jointVarLinOp_apply,
      jointObsShift_apply, Sum.elim_inr, zero_add, Real.norm_eq_abs, sq_abs, sub_div]

/-- **Concrete Appendix E global lower bound for convex inner problems over `C_j^{joint}`**
(lines 1026–1053): for any nonempty joint confidence ellipsoid `C_j^{joint}` enclosed in
`jointBox μLo μHi SLo SHi` with positive-semidefinite model class `Θ ⊆ {θ | θ.2.PosSemidef}`,
any dual variables `lam ≥ 0`, `‖u‖ ≤ 1` (`u : EuclideanSpace ℝ (S ⊕ S)`), and `Y.PosSemidef`
yield an explicit closed-form global lower bound on `sInf (f '' C_j^{joint})`. -/
theorem jointConfidenceSet_box_dual_lower_bound {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ_psd : ∀ θ ∈ Θ, θ.2.PosSemidef)
    (ybar sSq U : S → ℝ) (n : S → ℕ) {c_j : ℝ}
    {eligible : Prop} (helig : eligible)
    {f : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ}
    {θ₀ g : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {μLo μHi : Fin M → ℝ} {SLo SHi : Fin M → Fin M → ℝ}
    (h_ne : (jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible).Nonempty)
    (h_box : jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible ⊆ jointBox μLo μHi SLo SHi)
    (hf : ∀ θ ∈ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible,
      f θ₀ + jointPairing g (θ - θ₀) ≤ f θ)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : EuclideanSpace ℝ (S ⊕ S)} (hu : ‖u‖ ≤ 1)
    {Y : Matrix (Fin M) (Fin M) ℝ} (hY : Y.PosSemidef) :
    let A₁ := jointMeanLinOp φQ S U n
    let A₂_adj := jointVarAdjOp φQ S U n
    let b := jointObsShift ybar sSq U n
    let d : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ :=
      (g.1 + lam • A₁.adjoint u, g.2 + lam • A₂_adj u - Y)
    f θ₀ - jointPairing g θ₀ - lam * ⟪u, b⟫_ℝ - lam * Real.sqrt c_j +
        jointBoxMin d μLo μHi SLo SHi ≤
      sInf (f '' jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible) := by
  refine joint_box_dual_sInf_lower_bound_of_subset
    (jointVarLinOp_inner_eq φQ S U n) h_ne h_box (fun θ hθ ↦ ?_) hf hlam hu hY
  rw [mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ helig] at hθ
  refine ⟨?_, hΘ_psd θ hθ.1⟩
  have hnorm_sq : ‖jointMeanLinOp φQ S U n θ.1 + jointVarLinOp φQ S U n θ.2 -
      jointObsShift ybar sSq U n‖ ^ 2 ≤ c_j := by
    rw [norm_jointOp_sub_sq_eq]
    exact hθ.2
  calc ‖jointMeanLinOp φQ S U n θ.1 + jointVarLinOp φQ S U n θ.2 -
        jointObsShift ybar sSq U n‖
      = Real.sqrt (‖jointMeanLinOp φQ S U n θ.1 + jointVarLinOp φQ S U n θ.2 -
          jointObsShift ybar sSq U n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt c_j := Real.sqrt_le_sqrt hnorm_sq

end ConcreteAppendixEDual

/-! ### 3. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `Fin 2` witness verifying joint consistency of `jointChiSqRatio`,
`jointMaxNormalizedSqErr`, `jointEnclosingEllipsoid`,
`jointConfidenceSet_subset_jointEnclosingEllipsoid`, `checkpointCertifies_of_enclosingEllipsoid`,
`jointVarLinOp_inner_eq`, `norm_jointOp_sub_sq_eq`, and `jointConfidenceSet_box_dual_lower_bound`.
-/
theorem jointEllipsoidCertification_fin_two_witness :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (2 : ℝ)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Finset (Fin 2) := Finset.univ
    let Θ : Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) := {θ | θ.2.PosSemidef}
    let ybar : S → ℝ := fun q ↦ queryMean φ μ q.1
    let sSq : S → ℝ := fun q ↦ queryVar φ S₀ q.1
    let U : S → ℝ := fun _ ↦ 2
    let ρ : S → ℝ := fun _ ↦ 4
    let v : S → ℝ := fun q ↦ queryVar φ S₀ q.1
    let n : S → ℕ := fun _ ↦ 10000
    let c_j : ℝ := 1 / 100
    let C_j := jointConfidenceSet φ S Θ ybar sSq U n c_j True
    let E_j := jointEnclosingEllipsoid φ S Θ (μ, S₀) ρ v n c_j
    let lb : Fin 2 → Fin 2 → ℝ := fun x z ↦ if x = 0 ∧ z = 1 then 1.8 else -4
    let f : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun θ ↦ queryMean φ θ.1 1 - queryMean φ θ.1 0
    let g : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
      (EuclideanSpace.single 1 (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ), 0)
    let u : EuclideanSpace ℝ (S ⊕ S) :=
      WithLp.toLp 2 (Sum.elim (fun _ : S ↦ (1 / 2 : ℝ)) (fun _ : S ↦ 0))
    let μLo : Fin 2 → ℝ := fun i ↦ μ i - 1
    let μHi : Fin 2 → ℝ := fun i ↦ μ i + 1
    let SLo : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -2
    let SHi : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    0 < jointChiSqRatio 2 (1 / 32) ∧
      C_j ⊆ E_j ∧
      (checkpointCertifies C_j True lb 0 ∧ checkpointCandidate C_j True lb = some 0) ∧
      ⟪u, jointVarLinOp φ S U n S₀⟫_ℝ =
        ∑ i : Fin 2, ∑ j : Fin 2, jointVarAdjOp φ S U n u i j * S₀ i j ∧
      ‖jointMeanLinOp φ S U n μ + jointVarLinOp φ S U n S₀ -
          jointObsShift ybar sSq U n‖ ^ 2 =
        jointNormalizedSqErr φ S ybar sSq U n (μ, S₀) ∧
      (let A₁ := jointMeanLinOp φ S U n
       let A₂_adj := jointVarAdjOp φ S U n
       let b := jointObsShift ybar sSq U n
       let d : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
         (g.1 + (1 : ℝ) • A₁.adjoint u,
           g.2 + (1 : ℝ) • A₂_adj u - (1 : Matrix (Fin 2) (Fin 2) ℝ))
       f (μ, S₀) - jointPairing g (μ, S₀) - (1 : ℝ) * ⟪u, b⟫_ℝ - (1 : ℝ) * Real.sqrt c_j +
         jointBoxMin d μLo μHi SLo SHi ≤ sInf (f '' C_j)) := by
  intro φ μ S₀ S Θ ybar sSq U ρ v n c_j C_j E_j lb f g u μLo μHi SLo SHi
  have hratio : 0 < jointChiSqRatio 2 (1 / 32) :=
    jointChiSqRatio_pos (by norm_num) (by norm_num) (by norm_num)
  have hv_one : ∀ q : S, queryVar φ S₀ q.1 = 1 := by
    rintro ⟨q, _⟩
    fin_cases q <;> simp [queryVar_apply, φ, S₀]
  have herr_zero : jointNormalizedSqErr φ S ybar sSq U n (μ, S₀) = 0 := by
    simp [ybar, sSq]
  have hmem_star : (μ, S₀) ∈ C_j := by
    refine (mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ trivial _).mpr ⟨?_, ?_⟩
    · exact Matrix.PosSemidef.one
    · rw [herr_zero]
      norm_num [c_j]
  have hsub : C_j ⊆ E_j :=
    jointConfidenceSet_subset_jointEnclosingEllipsoid φ S Θ (μ, S₀) ybar sSq U ρ v n c_j
      trivial hmem_star (fun _ ↦ by dsimp [n]; norm_num) (fun _ ↦ by dsimp [U]; norm_num)
      (fun q ↦ by
        dsimp [U, ρ, v]
        rw [hv_one q]
        norm_num)
  have hrisk_eval : ∀ θ : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ,
      droRisk 1 θ.1 θ.2 (φ 0) = θ.1 0 + Real.sqrt (θ.2 0 0) ∧
      droRisk 1 θ.1 θ.2 (φ 1) = θ.1 1 + Real.sqrt (θ.2 1 1) := by
    intro θ
    constructor
    · rw [droRisk_def, ← queryMean_def, ← queryVar_def]
      have hm : queryMean φ θ.1 0 = θ.1 0 := by
        simp only [queryMean_apply, φ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv : queryVar φ θ.2 0 = θ.2 0 0 := by simp [queryVar_apply, φ]
      rw [hm, hv, one_mul]
    · rw [droRisk_def, ← queryMean_def, ← queryVar_def]
      have hm : queryMean φ θ.1 1 = θ.1 1 := by
        simp only [queryMean_apply, φ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv : queryVar φ θ.2 1 = θ.2 1 1 := by simp [queryVar_apply, φ]
      rw [hm, hv, one_mul]
  have hE_coord : ∀ θ ∈ E_j,
      |θ.1 0 - 0| ≤ 0.004 ∧ |θ.1 1 - 2| ≤ 0.004 ∧
      |θ.2 0 0 - 1| ≤ 0.02 ∧ |θ.2 1 1 - 1| ≤ 0.02 := by
    intro θ hθ
    rw [mem_jointEnclosingEllipsoid_iff] at hθ
    have hmax := hθ.2
    rw [jointMaxNormalizedSqErr_def] at hmax
    have hq_mean : ∀ q : S,
        ((queryMean φ θ.1 q.1 - queryMean φ μ q.1) /
          Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2 ≤ 4 * c_j := fun q ↦ by
      have hterm : ((queryMean φ θ.1 q.1 - queryMean φ μ q.1) /
            Real.sqrt (ρ q * v q / (n q : ℝ))) ^ 2 ≤
          ∑ q' : S, ((queryMean φ θ.1 q'.1 - queryMean φ μ q'.1) /
            Real.sqrt (ρ q' * v q' / (n q' : ℝ))) ^ 2 :=
        Finset.single_le_sum
          (f := fun q' : S ↦ ((queryMean φ θ.1 q'.1 - queryMean φ μ q'.1) /
            Real.sqrt (ρ q' * v q' / (n q' : ℝ))) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
      have hnonneg_v : 0 ≤ ∑ q' : S,
          ((queryVar φ θ.2 q'.1 - queryVar φ S₀ q'.1) /
            (ρ q' * v q' * Real.sqrt (2 / ((n q' : ℝ) - 1)))) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hq_var : ∀ q : S,
        ((queryVar φ θ.2 q.1 - queryVar φ S₀ q.1) /
          (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 ≤ 4 * c_j := fun q ↦ by
      have hterm : ((queryVar φ θ.2 q.1 - queryVar φ S₀ q.1) /
            (ρ q * v q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 ≤
          ∑ q' : S, ((queryVar φ θ.2 q'.1 - queryVar φ S₀ q'.1) /
            (ρ q' * v q' * Real.sqrt (2 / ((n q' : ℝ) - 1)))) ^ 2 :=
        Finset.single_le_sum
          (f := fun q' : S ↦ ((queryVar φ θ.2 q'.1 - queryVar φ S₀ q'.1) /
            (ρ q' * v q' * Real.sqrt (2 / ((n q' : ℝ) - 1)))) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
      have hnonneg_m : 0 ≤ ∑ q' : S,
          ((queryMean φ θ.1 q'.1 - queryMean φ μ q'.1) /
            Real.sqrt (ρ q' * v q' / (n q' : ℝ))) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hm_bound : ∀ (q : Fin 2) (m₀ : ℝ), queryMean φ μ q = m₀ →
        |θ.1 q - m₀| ≤ 0.004 := by
      intro q m₀ hm₀
      have hqi := hq_mean ⟨q, Finset.mem_univ q⟩
      have hv1 : v ⟨q, Finset.mem_univ q⟩ = 1 := hv_one ⟨q, Finset.mem_univ q⟩
      have hm_eq : queryMean φ θ.1 q = θ.1 q := by
        simp only [queryMean_apply, φ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hden : Real.sqrt (ρ ⟨q, Finset.mem_univ q⟩ * v ⟨q, Finset.mem_univ q⟩ /
          (n ⟨q, Finset.mem_univ q⟩ : ℝ)) = 0.02 := by
        dsimp [ρ, n]
        rw [hv1]
        norm_num
        rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hm_eq, hm₀, hden, div_pow] at hqi
      have hsq : (θ.1 q - m₀) ^ 2 ≤ (0.004 : ℝ) ^ 2 := by
        have h1 : (θ.1 q - m₀) ^ 2 ≤ 4 * c_j * (0.02 : ℝ) ^ 2 :=
          (div_le_iff₀ (by norm_num)).mp hqi
        dsimp [c_j] at h1
        linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    have hv_bound : ∀ q : Fin 2, |θ.2 q q - 1| ≤ 0.02 := by
      intro q
      have hqi := hq_var ⟨q, Finset.mem_univ q⟩
      have hv1 : v ⟨q, Finset.mem_univ q⟩ = 1 := hv_one ⟨q, Finset.mem_univ q⟩
      have hv_eq : queryVar φ θ.2 q = θ.2 q q := by simp [queryVar_apply, φ]
      have hvs_eq : queryVar φ S₀ q = 1 := hv_one ⟨q, Finset.mem_univ q⟩
      have hden_sq : (ρ ⟨q, Finset.mem_univ q⟩ * v ⟨q, Finset.mem_univ q⟩ *
          Real.sqrt (2 / ((n ⟨q, Finset.mem_univ q⟩ : ℝ) - 1))) ^ 2 = 32 / 9999 := by
        dsimp [ρ, n]
        rw [hv1, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hv_eq, hvs_eq, div_pow, hden_sq] at hqi
      have hsq : (θ.2 q q - 1) ^ 2 ≤ (0.02 : ℝ) ^ 2 := by
        have h1 : (θ.2 q q - 1) ^ 2 ≤ 4 * c_j * (32 / 9999) :=
          (div_le_iff₀ (by norm_num)).mp hqi
        dsimp [c_j] at h1
        linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    have hm0 : queryMean φ μ 0 = 0 := by
      simp only [queryMean_apply, φ, μ]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hm1 : queryMean φ μ 1 = 2 := by
      simp only [queryMean_apply, φ, μ]
      rw [EuclideanSpace.inner_single_left]
      simp
    exact ⟨hm_bound 0 0 hm0, hm_bound 1 2 hm1, hv_bound 0, hv_bound 1⟩
  have hE_diff : ∀ θ ∈ E_j,
      1.9 ≤ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0) ∧
      -4 ≤ droRisk 1 θ.1 θ.2 (φ 0) - droRisk 1 θ.1 θ.2 (φ 1) := by
    intro θ hθ
    obtain ⟨hm0, hm1, hv0, hv1⟩ := hE_coord θ hθ
    obtain ⟨hm0_lo, hm0_hi⟩ := abs_le.mp hm0
    obtain ⟨hm1_lo, hm1_hi⟩ := abs_le.mp hm1
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_le.mp hv0
    obtain ⟨hv1_lo, hv1_hi⟩ := abs_le.mp hv1
    have hs0_lo : (0.98 : ℝ) ≤ Real.sqrt (θ.2 0 0) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hs0_hi : Real.sqrt (θ.2 0 0) ≤ 1.02 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hs1_lo : (0.98 : ℝ) ≤ Real.sqrt (θ.2 1 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hs1_hi : Real.sqrt (θ.2 1 1) ≤ 1.02 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    obtain ⟨hr0, hr1⟩ := hrisk_eval θ
    constructor <;> linarith
  have hcert := checkpointCertifies_of_enclosingEllipsoid (K := 2) (c := 1) (η := (0.5 : ℝ))
    (φX := φ) (by norm_num) hmem_star hsub trivial
    (fun x z hne ↦ by
      fin_cases x <;> fin_cases z <;> dsimp only [Fin.mk_one, Fin.zero_eta]
      · exact absurd rfl hne
      · have hle : (1.9 : ℝ) ≤
            sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) '' C_j) :=
          le_csInf ⟨_, (μ, S₀), hmem_star, rfl⟩ (by
            rintro _ ⟨θ, hθ, rfl⟩
            exact (hE_diff θ (hsub hθ)).1)
        change lb 0 1 ≤ _
        simp only [lb, and_self, ↓reduceIte]
        linarith
      · have hle : (-4 : ℝ) ≤
            sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 0) - droRisk 1 θ.1 θ.2 (φ 1)) '' C_j) :=
          le_csInf ⟨_, (μ, S₀), hmem_star, rfl⟩ (by
            rintro _ ⟨θ, hθ, rfl⟩
            exact (hE_diff θ (hsub hθ)).2)
        change lb 1 0 ≤ _
        simp only [lb, one_ne_zero, false_and, ↓reduceIte]
        linarith
      · exact absurd rfl hne)
    (0 : Fin 2)
    (fun z hz ↦ by
      fin_cases z <;> dsimp only [Fin.mk_one, Fin.zero_eta]
      · exact absurd rfl hz
      · have hle : sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) '' C_j) ≤
            droRisk 1 μ S₀ (φ 1) - droRisk 1 μ S₀ (φ 0) := by
          refine csInf_le ⟨1.9, by rintro _ ⟨θ, hθ, rfl⟩; exact (hE_diff θ (hsub hθ)).1⟩
            ⟨(μ, S₀), hmem_star, rfl⟩
        have hr0 : droRisk 1 μ S₀ (φ 0) = 1 := by
          rw [(hrisk_eval (μ, S₀)).1]
          simp [μ, S₀]
        have hr1 : droRisk 1 μ S₀ (φ 1) = 3 := by
          rw [(hrisk_eval (μ, S₀)).2]
          simp [μ, S₀]
          norm_num
        change _ ≤ lb 0 1
        simp only [lb, and_self, ↓reduceIte]
        rw [hr0, hr1] at hle
        linarith)
    (fun z hz ↦ by
      fin_cases z <;> dsimp only [Fin.mk_one, Fin.zero_eta]
      · exact absurd rfl hz
      · have hle : (1.9 : ℝ) ≤
            sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) '' E_j) :=
          le_csInf ⟨_, (μ, S₀), hsub hmem_star, rfl⟩ (by
            rintro _ ⟨θ, hθ, rfl⟩
            exact (hE_diff θ hθ).1)
        linarith)
  have hbox : C_j ⊆ jointBox μLo μHi SLo SHi := by
    intro θ hθ
    have hθE := hsub hθ
    obtain ⟨hm0, hm1, hv0, hv1⟩ := hE_coord θ hθE
    have hpsd : θ.2.PosSemidef := ((mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ trivial _).mp
      hθ).1
    have hsym : θ.2 1 0 = θ.2 0 1 := by
      simpa using (hpsd.isHermitian.apply 1 0).symm
    have hq_pos : 0 ≤ θ.2 0 0 + θ.2 1 1 + 2 * θ.2 0 1 := by
      have hqf := hpsd.dotProduct_mulVec_nonneg ![1, 1]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, mul_one] at hqf
      linarith
    have hq_neg : 0 ≤ θ.2 0 0 + θ.2 1 1 - 2 * θ.2 0 1 := by
      have hqf := hpsd.dotProduct_mulVec_nonneg ![1, -1]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, mul_one, mul_neg, neg_one_mul] at hqf
      linarith
    obtain ⟨hm0_lo, hm0_hi⟩ := abs_le.mp hm0
    obtain ⟨hm1_lo, hm1_hi⟩ := abs_le.mp hm1
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_le.mp hv0
    obtain ⟨hv1_lo, hv1_hi⟩ := abs_le.mp hv1
    rw [mem_jointBox_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      · dsimp [μLo, μHi, μ]; simp; constructor <;> linarith
      · dsimp [μLo, μHi, μ]; simp; constructor <;> linarith
    · fin_cases i <;> fin_cases j
      · dsimp [SLo, SHi]; constructor <;> linarith
      · dsimp [SLo, SHi]; constructor <;> linarith
      · dsimp [SLo, SHi]; rw [hsym]; constructor <;> linarith
      · dsimp [SLo, SHi]; constructor <;> linarith
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [u, S]
      norm_num
    exact le_of_sq_le_sq hsq zero_le_one
  have hf_sub : ∀ θ ∈ C_j, f (μ, S₀) + jointPairing g (θ - (μ, S₀)) ≤ f θ := by
    intro θ _
    have hid : f (μ, S₀) + jointPairing g (θ - (μ, S₀)) = f θ := by
      simp only [f, g, jointPairing_apply, queryMean_apply, φ, Prod.fst_sub, Prod.snd_sub,
        inner_sub_left, EuclideanSpace.inner_single_left]
      simp [PiLp.sub_apply]
      ring
    linarith
  have hdual := jointConfidenceSet_box_dual_lower_bound φ S (fun _ h ↦ h) ybar sSq U n
    trivial ⟨(μ, S₀), hmem_star⟩ hbox hf_sub (lam := 1) zero_le_one hu_norm
    (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ))
  exact ⟨hratio, hsub, hcert, jointVarLinOp_inner_eq φ S U n u S₀,
    norm_jointOp_sub_sq_eq φ S ybar sSq U n (μ, S₀), hdual⟩

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493
