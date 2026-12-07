module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Sign.Defs
public import Papers.arxiv_2502_09898.PhaseSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lower Lipschitz Stability of Saturated Measurement Operators

Formalizes Section 3.2 of `arXiv:2502.09898v1` ("Optimal lower Lipschitz bounds for ReLU layers,
saturation, and phase retrieval" by Daniel Freeman and Daniel Haider): input-dependent optimal
lower frame bounds for unsaturated subfamilies, pairwise lower bounds for the $\lambda$-saturated
measurement operator $S_\lambda$ on the closed unit ball, the two-sided optimal lower Lipschitz
estimate $\min\{\tfrac{1}{2}\sqrt{A_\lambda}, \lambda\} \le \kappa_L \le \sqrt{A_\lambda}$, the
improved bound for $(n + 1)$-element frames (including unit norm tight frames), and stability at
the critical saturation level.

## Main declarations

* Input-dependent saturation frame bounds: `satOptLowerBoundAt`, `satOptLowerBoundAt_def`,
  `satOptLowerBound`, `satOptLowerBound_def`, `satOppOptLowerBound`, `satOppOptLowerBound_def`,
  `exists_minimizer_satOptLowerBound`, `satOptLowerBound_le`, `satOptLowerBound_nonneg`.
* Coordinate-set inclusions and midpoint estimate: `satActive_inter_subset_midpoint`,
  `satActive_midpoint_sdiff_satOpp_subset_union`, `sat_midpoint_coord_bound`.
* Main stability bounds: `satMeasure_pair_lower_bound`, `optLowerLipOn_satMeasure_le_sqrt`,
  `optLowerLipOn_satMeasure_bounds`, `optLowerLipOn_satMeasure_succ_dim`,
  `optLowerLipOn_satMeasure_succ_dim_untf`, `satMeasure_injectiveOn_iff_biLipschitzOn`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`, Section 3.2):
* Equations (20)–(22) (lines 528–560): `satOptLowerBoundAt`, `satOptLowerBound`,
  `satOppOptLowerBound`, `exists_minimizer_satOptLowerBound`, `satOptLowerBound_le`,
  `satOptLowerBound_nonneg`.
* Theorem 3.5 (`\label{thm:sat}`,
  lines 563–627): `satActive_inter_subset_midpoint`,
  `satActive_midpoint_sdiff_satOpp_subset_union`, `sat_midpoint_coord_bound`,
  `satMeasure_pair_lower_bound`.
* Corollary 3.6 (`\label{cor:lip2}`, lines 629–651): `optLowerLipOn_satMeasure_le_sqrt`,
  `optLowerLipOn_satMeasure_bounds`.
* Proposition 3.8 (`\label{eq:satspecial}`, lines 672–705):
  `optLowerLipOn_satMeasure_succ_dim`, `optLowerLipOn_satMeasure_succ_dim_untf`.
* Corollary 3.9 (`\label{cor:critsat}`, lines 709–711): `satMeasure_injectiveOn_iff_biLipschitzOn`.

## Formalization Notes

* In display equation `(21)` (Section 3.2, line 539), $I_\lambda^-(x)$ is printed as
  $\{i \in I : \langle x, \phi_i \rangle < \lambda\}$ with a missing minus sign; `satNeg` in
  `Papers/arxiv_2502_09898/Basic.lean` implements
  $\{i \in I : \langle x, \phi_i \rangle < -\lambda\}$.
* In the prose of Section 3.2 (line 532), the upper bound on $\kappa_L$ is printed as
  $\kappa_L \le A_\lambda$ without the square root, whereas Corollary 3.6 (`\label{cor:lip2}`,
  line 632) states the intended bound $\kappa_L \le \sqrt{A_\lambda}$ proved in
  `optLowerLipOn_satMeasure_le_sqrt`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

private lemma sign_coe_of_pos {t : ℝ} (ht : 0 < t) : (SignType.sign t : ℝ) = 1 := by
  change ((if 0 < t then (1 : SignType) else if t < 0 then -1 else 0 : SignType) : ℝ) = 1
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)), SignType.coe_one]

private lemma sign_coe_of_neg {t : ℝ} (ht : t < 0) : (SignType.sign t : ℝ) = -1 := by
  change ((if 0 < t then (1 : SignType) else if t < 0 then -1 else 0 : SignType) : ℝ) = -1
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm ht h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)), SignType.coe_neg, SignType.coe_one]

/-! ### Optimal Saturation Lower Frame Bounds -/

section SatFrameBounds

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- Optimal lower frame bound `A_λ(x)` of the unsaturated subfamily `(Φ i)_{i ∈ I_λ(x)}`. -/
@[expose] noncomputable def satOptLowerBoundAt (Φ : I → E) (lam : ℝ) (x : E) : ℝ :=
  subfamilyOptLowerFrameBound Φ (satActive Φ lam x)

/-- Definitional equation for `satOptLowerBoundAt`. -/
theorem satOptLowerBoundAt_def (Φ : I → E) (lam : ℝ) (x : E) :
    satOptLowerBoundAt Φ lam x = subfamilyOptLowerFrameBound Φ (satActive Φ lam x) := rfl

/-- Minimum optimal lower frame bound `A_λ = inf_{x ∈ closedBall 0 1} A_λ(x)` of unsaturated
subfamilies over the closed unit ball. -/
@[expose] noncomputable def satOptLowerBound (Φ : I → E) (lam : ℝ) : ℝ :=
  sInf (satOptLowerBoundAt Φ lam '' Metric.closedBall (0 : E) 1)

/-- Definitional equation for `satOptLowerBound`. -/
theorem satOptLowerBound_def (Φ : I → E) (lam : ℝ) :
    satOptLowerBound Φ lam =
      sInf (satOptLowerBoundAt Φ lam '' Metric.closedBall (0 : E) 1) := rfl

/-- Optimal lower frame bound `A_λ^Δ(x, y)` of `(Φ i)_{i ∈ I_λ((x + y)/2) \ I_λ^Δ(x, y)}`. -/
@[expose] noncomputable def satOppOptLowerBound [DecidableEq I] (Φ : I → E) (lam : ℝ)
    (x y : E) : ℝ :=
  subfamilyOptLowerFrameBound Φ (satActive Φ lam ((1 / 2 : ℝ) • (x + y)) \ satOpp Φ lam x y)

/-- Definitional equation for `satOppOptLowerBound`. -/
theorem satOppOptLowerBound_def [DecidableEq I] (Φ : I → E) (lam : ℝ) (x y : E) :
    satOppOptLowerBound Φ lam x y =
      subfamilyOptLowerFrameBound Φ
        (satActive Φ lam ((1 / 2 : ℝ) • (x + y)) \ satOpp Φ lam x y) := rfl

private lemma satOptLowerBound_image_bddBelow (Φ : I → E) (lam : ℝ) :
    BddBelow (satOptLowerBoundAt Φ lam '' Metric.closedBall (0 : E) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact subfamilyOptLowerFrameBound_nonneg Φ (satActive Φ lam x)

/-- Since `satActive Φ lam x` ranges over the finite type `Finset I`, the infimum
`satOptLowerBound Φ lam` is attained at some point `xStar ∈ Metric.closedBall (0 : E) 1`. -/
theorem exists_minimizer_satOptLowerBound (Φ : I → E) (lam : ℝ) :
    ∃ xStar ∈ Metric.closedBall (0 : E) 1,
      satOptLowerBoundAt Φ lam xStar = satOptLowerBound Φ lam := by
  let S := satOptLowerBoundAt Φ lam '' Metric.closedBall (0 : E) 1
  have hSne : S.Nonempty :=
    ⟨satOptLowerBoundAt Φ lam 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hSfin : S.Finite := by
    refine (Set.finite_range fun J : Finset I ↦ subfamilyOptLowerFrameBound Φ J).subset ?_
    rintro _ ⟨x, _, rfl⟩
    exact ⟨satActive Φ lam x, rfl⟩
  obtain ⟨xStar, hxStar, heq⟩ :=
    IsClosed.csInf_mem hSfin.isClosed hSne (satOptLowerBound_image_bddBelow Φ lam)
  exact ⟨xStar, hxStar, heq⟩

/-- For every `x ∈ Metric.closedBall (0 : E) 1`,
`satOptLowerBound Φ lam ≤ satOptLowerBoundAt Φ lam x`. -/
theorem satOptLowerBound_le {Φ : I → E} {lam : ℝ} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    satOptLowerBound Φ lam ≤ satOptLowerBoundAt Φ lam x :=
  csInf_le (satOptLowerBound_image_bddBelow Φ lam) ⟨x, hx, rfl⟩

/-- Nonnegativity of `satOptLowerBound`. -/
theorem satOptLowerBound_nonneg (Φ : I → E) (lam : ℝ) :
    0 ≤ satOptLowerBound Φ lam := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact subfamilyOptLowerFrameBound_nonneg Φ (satActive Φ lam x)

end SatFrameBounds

/-! ### Coordinate-Set Inclusions and Midpoint Estimate -/

section CoordinateEstimates

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I]

/-- Inclusion `I_λ(x) ∩ I_λ(y) ⊆ I_λ((x + y)/2)`. -/
theorem satActive_inter_subset_midpoint (Φ : I → E) (lam : ℝ) (x y : E) :
    satActive Φ lam x ∩ satActive Φ lam y ⊆ satActive Φ lam ((1 / 2 : ℝ) • (x + y)) := by
  intro i hi
  rw [Finset.mem_inter, mem_satActive_iff, mem_satActive_iff] at hi
  rw [mem_satActive_iff, inner_smul_left, inner_add_left]
  simp only [RCLike.conj_to_real]
  have h1 : |(1 / 2 : ℝ) * (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ)| =
      (1 / 2 : ℝ) * |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
  rw [h1]
  have h2 : |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| ≤ |⟪x, Φ i⟫_ℝ| + |⟪y, Φ i⟫_ℝ| := abs_add_le _ _
  linarith [hi.1, hi.2]

/-- Inclusion `I_λ((x + y)/2) \ I_λ^Δ(x, y) ⊆ I_λ(x) ∪ I_λ(y)`. -/
theorem satActive_midpoint_sdiff_satOpp_subset_union (Φ : I → E) (lam : ℝ) (x y : E) :
    satActive Φ lam ((1 / 2 : ℝ) • (x + y)) \ satOpp Φ lam x y ⊆
      satActive Φ lam x ∪ satActive Φ lam y := by
  intro i hi
  rw [Finset.mem_sdiff, mem_satActive_iff, mem_satOpp_iff, inner_smul_left, inner_add_left] at hi
  simp only [RCLike.conj_to_real] at hi
  rw [Finset.mem_union, mem_satActive_iff, mem_satActive_iff]
  by_contra hnot
  push Not at hnot
  have h1 : |(1 / 2 : ℝ) * (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ)| =
      (1 / 2 : ℝ) * |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
  have hmid : |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| ≤ 2 * lam := by linarith [hi.1]
  rw [abs_le] at hmid
  rcases lt_abs.mp hnot.1 with hxa | hxa <;> rcases lt_abs.mp hnot.2 with hyb | hyb
  · linarith
  · exact hi.2 (Or.inl ⟨hxa, by linarith⟩)
  · exact hi.2 (Or.inr ⟨by linarith, hyb⟩)
  · linarith

/-- Midpoint coordinate estimate `|⟪x - y, Φ i⟫_ℝ| ≤ 2 * |⟪x, Φ i⟫_ℝ - sign(⟪y, Φ i⟫_ℝ) * λ|` for
`i ∈ (I_λ(x) \ I_λ(y)) ∩ I_λ((x + y)/2)`. -/
theorem sat_midpoint_coord_bound {Φ : I → E} {lam : ℝ} (hlam : 0 < lam)
    {x y : E} {i : I}
    (hi : i ∈ (satActive Φ lam x \ satActive Φ lam y) ∩ satActive Φ lam ((1 / 2 : ℝ) • (x + y))) :
    |⟪x - y, Φ i⟫_ℝ| ≤ 2 * |⟪x, Φ i⟫_ℝ - (SignType.sign ⟪y, Φ i⟫_ℝ : ℝ) * lam| := by
  rw [Finset.mem_inter, Finset.mem_sdiff, mem_satActive_iff, mem_satActive_iff,
    mem_satActive_iff] at hi
  obtain ⟨⟨hx, hy⟩, hmid⟩ := hi
  rw [abs_le] at hx
  rw [not_le] at hy
  rw [inner_smul_left, inner_add_left] at hmid
  simp only [RCLike.conj_to_real] at hmid
  have hmid1 : |(1 / 2 : ℝ) * (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ)| =
      (1 / 2 : ℝ) * |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
  have hmid2 : |⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ| ≤ 2 * lam := by linarith
  rw [abs_le] at hmid2
  rw [inner_sub_left]
  rcases lt_abs.mp hy with hypos | hyneg
  · have hy0 : 0 < ⟪y, Φ i⟫_ℝ := hlam.trans hypos
    rw [sign_coe_of_pos hy0, one_mul]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hy0 : ⟪y, Φ i⟫_ℝ < 0 := by linarith
    rw [sign_coe_of_neg hy0]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

end CoordinateEstimates

/-! ### Pairwise Lower Bound (Theorem 3.5) and Optimal Lower Lipschitz Bounds -/

section PairwiseAndCorollary

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

private lemma sat_sub_sat_sq_of_mem_sdiff {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (ha : |a| ≤ lam) (hb : ¬ |b| ≤ lam) :
    (sat lam a - sat lam b) ^ 2 = (a - (SignType.sign b : ℝ) * lam) ^ 2 := by
  rw [sat_of_abs_le ha]
  rw [not_le] at hb
  rcases lt_abs.mp hb with hbpos | hbneg
  · have hb0 : 0 < b := hlam.trans hbpos
    rw [sat_of_le hlam.le hbpos.le, sign_coe_of_pos hb0, one_mul]
  · have hb0 : b < 0 := by linarith
    rw [sat_of_le_neg hlam.le (by linarith), sign_coe_of_neg hb0]
    ring

private lemma sat_sub_sat_sq_of_mem_satOpp {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (h : (lam < a ∧ b < -lam) ∨ (a < -lam ∧ lam < b)) :
    (sat lam a - sat lam b) ^ 2 = 4 * lam ^ 2 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sat_of_le hlam.le ha.le, sat_of_le_neg hlam.le hb.le]
    ring
  · rw [sat_of_le_neg hlam.le ha.le, sat_of_le hlam.le hb.le]
    ring

private lemma sat_sub_sat_sq_eq_zero_of_not_mem {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (ha : ¬ |a| ≤ lam) (hb : ¬ |b| ≤ lam)
    (hopp : ¬ ((lam < a ∧ b < -lam) ∨ (a < -lam ∧ lam < b))) :
    (sat lam a - sat lam b) ^ 2 = 0 := by
  rw [not_le] at ha hb
  rcases lt_abs.mp ha with hapos | haneg <;> rcases lt_abs.mp hb with hbpos | hbneg
  · rw [sat_of_le hlam.le hapos.le, sat_of_le hlam.le hbpos.le, sub_self, sq, zero_mul]
  · exact False.elim (hopp (Or.inl ⟨hapos, by linarith⟩))
  · exact False.elim (hopp (Or.inr ⟨by linarith, hbpos⟩))
  · rw [sat_of_le_neg hlam.le (by linarith), sat_of_le_neg hlam.le (by linarith), sub_self,
      sq, zero_mul]

private lemma satMeasure_norm_sq_decomp [DecidableEq I] (Φ : I → E) {lam : ℝ} (hlam : 0 < lam)
    (x y : E) :
    ‖satMeasure Φ lam x - satMeasure Φ lam y‖ ^ 2 =
      (∑ i ∈ satActive Φ lam x \ satActive Φ lam y,
        (⟪x, Φ i⟫_ℝ - (SignType.sign ⟪y, Φ i⟫_ℝ : ℝ) * lam) ^ 2) +
      (∑ i ∈ satActive Φ lam y \ satActive Φ lam x,
        (⟪y, Φ i⟫_ℝ - (SignType.sign ⟪x, Φ i⟫_ℝ : ℝ) * lam) ^ 2) +
      (∑ i ∈ satActive Φ lam x ∩ satActive Φ lam y, ⟪x - y, Φ i⟫_ℝ ^ 2) +
      ((satOpp Φ lam x y).card : ℝ) * (4 * lam ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : I) :
      ‖(satMeasure Φ lam x - satMeasure Φ lam y) i‖ ^ 2 =
        (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 := by
    simp [Real.norm_eq_abs]
  simp_rw [hterm]
  let S1 := satActive Φ lam x \ satActive Φ lam y
  let S2 := satActive Φ lam y \ satActive Φ lam x
  let S3 := satActive Φ lam x ∩ satActive Φ lam y
  let S4 := satOpp Φ lam x y
  have hd12 : Disjoint S1 S2 := disjoint_sdiff_sdiff
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi3
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi3).2
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro i hi2 hi3
    exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi3).1
  have hd4 : ∀ i ∈ S4, i ∉ satActive Φ lam x ∧ i ∉ satActive Φ lam y := by
    intro i hi
    rw [mem_satOpp_iff] at hi
    rw [mem_satActive_iff, mem_satActive_iff]
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨not_le.mpr (lt_of_lt_of_le h1 (le_abs_self _)),
        not_le.mpr (by linarith [neg_le_abs ⟪y, Φ i⟫_ℝ])⟩
    · exact ⟨not_le.mpr (by linarith [neg_le_abs ⟪x, Φ i⟫_ℝ]),
        not_le.mpr (lt_of_lt_of_le h2 (le_abs_self _))⟩
  have hd14 : Disjoint S1 S4 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi4
    exact (hd4 i hi4).1 (Finset.mem_sdiff.mp hi1).1
  have hd24 : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]
    intro i hi2 hi4
    exact (hd4 i hi4).2 (Finset.mem_sdiff.mp hi2).1
  have hd34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    intro i hi3 hi4
    exact (hd4 i hi4).1 (Finset.mem_inter.mp hi3).1
  have hsub :
      ∑ i ∈ S1 ∪ S2 ∪ S3 ∪ S4, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        ∑ i : I, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_union, not_or] at hi
    have hnx : i ∉ satActive Φ lam x := fun hx ↦ by
      by_cases hy : i ∈ satActive Φ lam y
      · exact hi.1.2 (Finset.mem_inter.mpr ⟨hx, hy⟩)
      · exact hi.1.1.1 (Finset.mem_sdiff.mpr ⟨hx, hy⟩)
    have hny : i ∉ satActive Φ lam y := fun hy ↦
      hi.1.1.2 (Finset.mem_sdiff.mpr ⟨hy, hnx⟩)
    rw [mem_satActive_iff] at hnx hny
    have hno : ¬ ((lam < ⟪x, Φ i⟫_ℝ ∧ ⟪y, Φ i⟫_ℝ < -lam) ∨
        (⟪x, Φ i⟫_ℝ < -lam ∧ lam < ⟪y, Φ i⟫_ℝ)) := by
      rw [← mem_satOpp_iff]
      exact hi.2
    exact sat_sub_sat_sq_eq_zero_of_not_mem hlam hnx hny hno
  rw [← hsub,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.sum_union hd12]
  have hsum1 :
      ∑ i ∈ S1, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        ∑ i ∈ S1, (⟪x, Φ i⟫_ℝ - (SignType.sign ⟪y, Φ i⟫_ℝ : ℝ) * lam) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_sdiff, mem_satActive_iff, mem_satActive_iff] at hi
    exact sat_sub_sat_sq_of_mem_sdiff hlam hi.1 hi.2
  have hsum2 :
      ∑ i ∈ S2, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        ∑ i ∈ S2, (⟪y, Φ i⟫_ℝ - (SignType.sign ⟪x, Φ i⟫_ℝ : ℝ) * lam) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_sdiff, mem_satActive_iff, mem_satActive_iff] at hi
    rw [← neg_sub, neg_sq]
    exact sat_sub_sat_sq_of_mem_sdiff hlam hi.1 hi.2
  have hsum3 :
      ∑ i ∈ S3, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        ∑ i ∈ S3, ⟪x - y, Φ i⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_inter, mem_satActive_iff, mem_satActive_iff] at hi
    rw [sat_of_abs_le hi.1, sat_of_abs_le hi.2, inner_sub_left]
  have hsum4 :
      ∑ i ∈ S4, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        (S4.card : ℝ) * (4 * lam ^ 2) := by
    have hconst : ∑ i ∈ S4, (sat lam ⟪x, Φ i⟫_ℝ - sat lam ⟪y, Φ i⟫_ℝ) ^ 2 =
        ∑ _i ∈ S4, (4 * lam ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact sat_sub_sat_sq_of_mem_satOpp hlam (mem_satOpp_iff.mp hi)
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1, hsum2, hsum3, hsum4]

/-- **Theorem 3.5**: Pairwise lower bound for `satMeasure Φ lam` on the
closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem satMeasure_pair_lower_bound [DecidableEq I] (Φ : I → E) {lam : ℝ} (hlam : 0 < lam)
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) 1) (hy : y ∈ Metric.closedBall (0 : E) 1) :
    ((1 / 4 : ℝ) * satOppOptLowerBound Φ lam x y + (satOpp Φ lam x y).card * lam ^ 2) *
      ‖x - y‖ ^ 2 ≤ ‖satMeasure Φ lam x - satMeasure Φ lam y‖ ^ 2 := by
  let mid := (1 / 2 : ℝ) • (x + y)
  let S1' := (satActive Φ lam x \ satActive Φ lam y) ∩ satActive Φ lam mid
  let S2' := (satActive Φ lam y \ satActive Φ lam x) ∩ satActive Φ lam mid
  let S3 := satActive Φ lam x ∩ satActive Φ lam y
  have hle1 :
      ∑ i ∈ S1', (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
        ∑ i ∈ satActive Φ lam x \ satActive Φ lam y,
          (⟪x, Φ i⟫_ℝ - (SignType.sign ⟪y, Φ i⟫_ℝ : ℝ) * lam) ^ 2 := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _)
    have hb := sat_midpoint_coord_bound hlam hi
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    linarith
  have hle2 :
      ∑ i ∈ S2', (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
        ∑ i ∈ satActive Φ lam y \ satActive Φ lam x,
          (⟪y, Φ i⟫_ℝ - (SignType.sign ⟪x, Φ i⟫_ℝ : ℝ) * lam) ^ 2 := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _)
    have hi' : i ∈ (satActive Φ lam y \ satActive Φ lam x) ∩
        satActive Φ lam ((1 / 2 : ℝ) • (y + x)) := by
      simpa only [mid, add_comm y x] using hi
    have hb := sat_midpoint_coord_bound hlam hi'
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, sq_abs, inner_sub_left] at hsq
    rw [inner_sub_left]
    have hrev : (⟪y, Φ i⟫_ℝ - ⟪x, Φ i⟫_ℝ) ^ 2 = (⟪x, Φ i⟫_ℝ - ⟪y, Φ i⟫_ℝ) ^ 2 := by ring
    linarith
  have hle3 :
      ∑ i ∈ S3, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
        ∑ i ∈ S3, ⟪x - y, Φ i⟫_ℝ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg ⟪x - y, Φ i⟫_ℝ]
  have hd12' : Disjoint S1' S2' :=
    disjoint_sdiff_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd13' : Disjoint S1' S3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi3
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi1).1).2 (Finset.mem_inter.mp hi3).2
  have hd23' : Disjoint S2' S3 := by
    rw [Finset.disjoint_left]
    intro i hi2 hi3
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi2).1).2 (Finset.mem_inter.mp hi3).1
  have hsub_mid :
      satActive Φ lam mid \ satOpp Φ lam x y ⊆ S1' ∪ S2' ∪ S3 := by
    intro i hi
    have hunion := satActive_midpoint_sdiff_satOpp_subset_union Φ lam x y hi
    have hmid_mem := (Finset.mem_sdiff.mp hi).1
    simp only [S1', S2', S3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hunion ⊢
    by_cases hx_mem : i ∈ satActive Φ lam x <;> by_cases hy_mem : i ∈ satActive Φ lam y
    · exact Or.inr ⟨hx_mem, hy_mem⟩
    · exact Or.inl (Or.inl ⟨⟨hx_mem, hy_mem⟩, hmid_mem⟩)
    · exact Or.inl (Or.inr ⟨⟨hy_mem, hx_mem⟩, hmid_mem⟩)
    · exact False.elim (hunion.elim hx_mem hy_mem)
  have hsum_mid :
      (1 / 4 : ℝ) * satOppOptLowerBound Φ lam x y * ‖x - y‖ ^ 2 ≤
        (∑ i ∈ S1', (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2) +
        (∑ i ∈ S2', (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2) +
        (∑ i ∈ S3, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2) := by
    rw [← Finset.sum_union hd12',
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13', hd23'⟩),
      ← Finset.mul_sum]
    have hframe := subfamilyOptLowerFrameBound_spec Φ
      (satActive Φ lam mid \ satOpp Φ lam x y) (x - y)
    have hframe_comm :
        ∑ i ∈ satActive Φ lam mid \ satOpp Φ lam x y, ⟪Φ i, x - y⟫_ℝ ^ 2 =
          ∑ i ∈ satActive Φ lam mid \ satOpp Φ lam x y, ⟪x - y, Φ i⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    rw [hframe_comm] at hframe
    have hmono :
        ∑ i ∈ satActive Φ lam mid \ satOpp Φ lam x y, ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
          ∑ i ∈ S1' ∪ S2' ∪ S3, ⟪x - y, Φ i⟫_ℝ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_mid fun _ _ _ ↦ sq_nonneg _
    rw [satOppOptLowerBound_def]
    linarith
  have hnorm_diff : ‖x - y‖ ^ 2 ≤ 4 := by
    rw [mem_closedBall_zero_iff] at hx hy
    have hle : ‖x - y‖ ≤ 2 := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 + 1 := add_le_add hx hy
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (x - y)]
  have hopp_le :
      ((satOpp Φ lam x y).card : ℝ) * lam ^ 2 * ‖x - y‖ ^ 2 ≤
        ((satOpp Φ lam x y).card : ℝ) * (4 * lam ^ 2) := by
    have hnonneg : 0 ≤ ((satOpp Φ lam x y).card : ℝ) * lam ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith
  rw [satMeasure_norm_sq_decomp Φ hlam x y]
  linarith

private lemma sat_eq_of_not_mem_satActive_of_bound {Φ : I → E} {lam : ℝ} (hlam : 0 < lam)
    {xStar z : E} {i : I} (hi : i ∉ satActive Φ lam xStar)
    (hz : ‖z - xStar‖ * ‖Φ i‖ < |⟪xStar, Φ i⟫_ℝ| - lam) :
    sat lam ⟪z, Φ i⟫_ℝ = sat lam ⟪xStar, Φ i⟫_ℝ := by
  rw [mem_satActive_iff, not_le] at hi
  have hdiff : |⟪z, Φ i⟫_ℝ - ⟪xStar, Φ i⟫_ℝ| ≤ ‖z - xStar‖ * ‖Φ i‖ := by
    rw [← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  rw [abs_le] at hdiff
  rcases lt_abs.mp hi with hpos | hneg
  · have habs : |⟪xStar, Φ i⟫_ℝ| = ⟪xStar, Φ i⟫_ℝ := abs_of_pos (hlam.trans hpos)
    rw [habs] at hz
    have hzgt : lam ≤ ⟪z, Φ i⟫_ℝ := by linarith
    rw [sat_of_le hlam.le hzgt, sat_of_le hlam.le hpos.le]
  · have habs : |⟪xStar, Φ i⟫_ℝ| = -⟪xStar, Φ i⟫_ℝ := abs_of_neg (by linarith)
    rw [habs] at hz
    have hzlt : ⟪z, Φ i⟫_ℝ ≤ -lam := by linarith
    rw [sat_of_le_neg hlam.le hzlt, sat_of_le_neg hlam.le (by linarith)]

/-- Upper bound `κ_L ≤ √A_λ` on the optimal lower Lipschitz constant of `satMeasure Φ lam` on
`Metric.closedBall (0 : E) 1`. -/
theorem optLowerLipOn_satMeasure_le_sqrt [FiniteDimensional ℝ E] [Nontrivial E]
    (Φ : I → E) {lam : ℝ} (hlam : 0 < lam) :
    optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ≤
      Real.sqrt (satOptLowerBound Φ lam) := by
  classical
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := exists_minimizer_satOptLowerBound Φ lam
  have hxStar_norm : ‖xStar‖ ≤ 1 := mem_closedBall_zero_iff.mp hxStar
  obtain ⟨u, hu_norm, hu_eq⟩ :=
    exists_unit_vector_subfamilyOptLowerFrameBound Φ (satActive Φ lam xStar)
  let v : E := if ⟪xStar, u⟫_ℝ ≤ 0 then u else -u
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    split_ifs <;> simp [hu_norm]
  have hv_inner : ⟪xStar, v⟫_ℝ ≤ 0 := by
    dsimp [v]
    split_ifs with h
    · exact h
    · rw [inner_neg_right]
      linarith
  have hv_eq : ∑ i ∈ satActive Φ lam xStar, ⟪Φ i, v⟫_ℝ ^ 2 = satOptLowerBound Φ lam := by
    rw [← hxStar_eq, satOptLowerBoundAt_def, ← hu_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v]
    split_ifs
    · rfl
    · rw [inner_neg_right, neg_sq]
  let J := satActive Φ lam xStar
  let M : ℝ := (∑ i : I, ‖Φ i‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : I, ‖Φ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let eps : ℝ :=
    if hJc : Jᶜ.Nonempty then Jᶜ.inf' hJc fun i ↦ |⟪xStar, Φ i⟫_ℝ| - lam else 1
  have heps : 0 < eps := by
    dsimp [eps]
    split_ifs with hJc
    · rw [Finset.lt_inf'_iff]
      intro i hi
      rw [Finset.mem_compl, mem_satActive_iff, not_le] at hi
      linarith
    · exact zero_lt_one
  let r : ℝ := eps / M
  have hr : 0 < r := div_pos heps hM
  let t : ℝ := min (1 / 2 : ℝ) (r / 4)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_r : 2 * t < r := by
    have : t ≤ r / 4 := min_le_right _ _
    linarith
  let c : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹
  have hdenom_gt : 1 < Real.sqrt (1 + t ^ 2) := by
    have h1 : Real.sqrt 1 < Real.sqrt (1 + t ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    rwa [Real.sqrt_one] at h1
  have hc_pos : 0 < c := inv_pos.mpr (zero_lt_one.trans hdenom_gt)
  have hc_le_one : c ≤ 1 := inv_le_one_of_one_le₀ hdenom_gt.le
  let xt : E := c • xStar
  let yt : E := c • (xStar + t • v)
  have hxt_mem : xt ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
    nlinarith [norm_nonneg xStar]
  have hyt_mem : yt ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hsq : ‖xStar + t • v‖ ^ 2 ≤ 1 + t ^ 2 := by
      rw [@norm_add_sq ℝ, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, hv_norm]
      simp only [RCLike.re_to_real]
      nlinarith [norm_nonneg xStar]
    have hle : ‖xStar + t • v‖ ≤ Real.sqrt (1 + t ^ 2) := Real.le_sqrt_of_sq_le hsq
    calc c * ‖xStar + t • v‖ ≤ c * Real.sqrt (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_left hle hc_pos.le
      _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans hdenom_gt).ne'
  have hdiff_vec : yt - xt = (c * t) • v := by
    dsimp [xt, yt]
    rw [smul_add, add_sub_cancel_left, mul_smul]
  have hdist_xy : dist xt yt = c * t := by
    rw [dist_eq_norm, norm_sub_rev, hdiff_vec, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hc_pos.le ht.le), hv_norm, mul_one]
  have hxy_ne : xt ≠ yt := by
    intro h
    rw [h, dist_self] at hdist_xy
    linarith [mul_pos hc_pos ht]
  have h1_sub_c : 1 - c ≤ t := by
    have hc_sq : c ^ 2 = (1 + t ^ 2)⁻¹ := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hc_le : c ^ 2 ≤ c := by nlinarith
    have hfrac : 1 - (1 + t ^ 2)⁻¹ ≤ t ^ 2 := by
      rw [sub_le_iff_le_add]
      have hpos1 : 0 < 1 + t ^ 2 := by positivity
      rw [← mul_le_mul_iff_of_pos_left hpos1, mul_add, mul_inv_cancel₀ hpos1.ne']
      nlinarith
    nlinarith
  have hxt_close : ‖xt - xStar‖ < r := by
    have heq : xt - xStar = (c - 1) • xStar := by
      dsimp [xt]
      rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
    have : (1 - c) * ‖xStar‖ ≤ t := by nlinarith [norm_nonneg xStar]
    linarith
  have hyt_close : ‖yt - xStar‖ < r := by
    have hyt_xt : ‖yt - xt‖ ≤ t := by
      rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (mul_nonneg hc_pos.le ht.le), hv_norm, mul_one]
      nlinarith
    have hxt_le : ‖xt - xStar‖ ≤ t := by
      have heq : xt - xStar = (c - 1) • xStar := by
        dsimp [xt]
        rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
      nlinarith [norm_nonneg xStar]
    have htri := norm_sub_le_norm_sub_add_norm_sub yt xt xStar
    linarith
  have hout (i : I) (hi : i ∉ J) :
      sat lam ⟪xt, Φ i⟫_ℝ = sat lam ⟪yt, Φ i⟫_ℝ := by
    have hPhi_le : ‖Φ i‖ ≤ M := by
      have : ‖Φ i‖ ≤ ∑ j : I, ‖Φ j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      linarith
    have heps_le : eps ≤ |⟪xStar, Φ i⟫_ℝ| - lam := by
      have hJc : Jᶜ.Nonempty := ⟨i, Finset.mem_compl.mpr hi⟩
      simp only [eps, hJc, ↓reduceDIte]
      exact Finset.inf'_le _ (Finset.mem_compl.mpr hi)
    have hb1 : ‖xt - xStar‖ * ‖Φ i‖ < |⟪xStar, Φ i⟫_ℝ| - lam := by
      have : ‖xt - xStar‖ * ‖Φ i‖ < r * M := by
        nlinarith [norm_nonneg (xt - xStar), norm_nonneg (Φ i)]
      have hrM : r * M = eps := div_mul_cancel₀ eps hM.ne'
      linarith
    have hb2 : ‖yt - xStar‖ * ‖Φ i‖ < |⟪xStar, Φ i⟫_ℝ| - lam := by
      have : ‖yt - xStar‖ * ‖Φ i‖ < r * M := by
        nlinarith [norm_nonneg (yt - xStar), norm_nonneg (Φ i)]
      have hrM : r * M = eps := div_mul_cancel₀ eps hM.ne'
      linarith
    rw [sat_eq_of_not_mem_satActive_of_bound hlam hi hb1,
      sat_eq_of_not_mem_satActive_of_bound hlam hi hb2]
  have hdist_sq :
      dist (satMeasure Φ lam xt) (satMeasure Φ lam yt) ^ 2 ≤
        satOptLowerBound Φ lam * dist xt yt ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, hdist_xy]
    have hterm (i : I) :
        ‖(satMeasure Φ lam xt - satMeasure Φ lam yt) i‖ ^ 2 =
          (sat lam ⟪xt, Φ i⟫_ℝ - sat lam ⟪yt, Φ i⟫_ℝ) ^ 2 := by
      simp [Real.norm_eq_abs]
    simp_rw [hterm]
    have hsub_sum :
        ∑ i : I, (sat lam ⟪xt, Φ i⟫_ℝ - sat lam ⟪yt, Φ i⟫_ℝ) ^ 2 =
          ∑ i ∈ J, (sat lam ⟪xt, Φ i⟫_ℝ - sat lam ⟪yt, Φ i⟫_ℝ) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ ?_
      rw [hout i hi, sub_self, sq, zero_mul]
    rw [hsub_sum]
    calc ∑ i ∈ J, (sat lam ⟪xt, Φ i⟫_ℝ - sat lam ⟪yt, Φ i⟫_ℝ) ^ 2
        ≤ ∑ i ∈ J, (c * t) ^ 2 * ⟪Φ i, v⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_sat lam))
            ⟪xt, Φ i⟫_ℝ ⟪yt, Φ i⟫_ℝ
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
          have hinner_diff : ⟪xt, Φ i⟫_ℝ - ⟪yt, Φ i⟫_ℝ = -(c * t) * ⟪Φ i, v⟫_ℝ := by
            rw [← inner_sub_left, ← neg_sub yt xt, hdiff_vec, inner_neg_left, inner_smul_left,
              real_inner_comm]
            simp only [RCLike.conj_to_real]
            ring
          rw [hinner_diff] at hlip
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rw [sq_abs, sq_abs, mul_pow, neg_sq] at hsq
          exact hsq
      _ = (c * t) ^ 2 * ∑ i ∈ J, ⟪Φ i, v⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = satOptLowerBound Φ lam * (c * t) ^ 2 := by rw [hv_eq, mul_comm]
  have hdist_le :
      dist (satMeasure Φ lam xt) (satMeasure Φ lam yt) ≤
        Real.sqrt (satOptLowerBound Φ lam) * dist xt yt := by
    have hsq2 :
        dist (satMeasure Φ lam xt) (satMeasure Φ lam yt) ^ 2 ≤
          (Real.sqrt (satOptLowerBound Φ lam) * dist xt yt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (satOptLowerBound_nonneg Φ lam)]
      exact hdist_sq
    exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hsq2
  exact (optLowerLipOn_le_of_pair hxt_mem hyt_mem hxy_ne).trans
    ((div_le_iff₀ (dist_pos.mpr hxy_ne)).mpr hdist_le)

/-- **Corollary 3.6**: Two-sided bounds
`min ((1 / 2) * √A_λ) λ ≤ κ_L ≤ √A_λ` on the optimal lower Lipschitz bound of `satMeasure Φ lam`
on `Metric.closedBall (0 : E) 1`. -/
theorem optLowerLipOn_satMeasure_bounds [FiniteDimensional ℝ E] [Nontrivial E]
    (Φ : I → E) (hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam)
    (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1)) :
    min ((1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)) lam ≤
        optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ∧
      optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ≤
        Real.sqrt (satOptLowerBound Φ lam) := by
  classical
  have _ := hΦ
  have _ := hinj
  refine ⟨?_, optLowerLipOn_satMeasure_le_sqrt Φ hlam⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  have hs_nontriv : (Metric.closedBall (0 : E) 1).Nontrivial := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, u, ?_, fun h0 ↦ ?_⟩
    · simp [hu]
    · subst h0
      simp at hu
  let κ := min ((1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)) lam
  have hκ_nonneg : 0 ≤ κ :=
    le_min (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlam.le
  refine le_optLowerLipOn hs_nontriv ⟨hκ_nonneg, fun x hx y hy ↦ ?_⟩
  have hpair := satMeasure_pair_lower_bound Φ hlam hx hy
  have hκ_sq :
      κ ^ 2 ≤ (1 / 4 : ℝ) * satOppOptLowerBound Φ lam x y +
        ((satOpp Φ lam x y).card : ℝ) * lam ^ 2 := by
    by_cases hopp : satOpp Φ lam x y = ∅
    · have hmid_mem : (1 / 2 : ℝ) • (x + y) ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff] at hx hy ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := norm_add_le x y
        linarith
      have hbound_le : satOptLowerBound Φ lam ≤ satOppOptLowerBound Φ lam x y := by
        rw [satOppOptLowerBound_def, hopp, Finset.sdiff_empty]
        exact satOptLowerBound_le hmid_mem
      have h1 : κ ≤ (1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam) := min_le_left _ _
      have h2 : κ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)) ^ 2 :=
        pow_le_pow_left₀ hκ_nonneg h1 2
      rw [mul_pow, Real.sq_sqrt (satOptLowerBound_nonneg Φ lam)] at h2
      rw [hopp, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · have hcard : 1 ≤ ((satOpp Φ lam x y).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hopp)
      have h1 : κ ≤ lam := min_le_right _ _
      have h2 : κ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hκ_nonneg h1 2
      have hnonneg := subfamilyOptLowerFrameBound_nonneg Φ
        (satActive Φ lam ((1 / 2 : ℝ) • (x + y)) \ satOpp Φ lam x y)
      rw [satOppOptLowerBound_def]
      nlinarith [sq_nonneg lam]
  have hsq :
      (κ * dist x y) ^ 2 ≤ dist (satMeasure Φ lam x) (satMeasure Φ lam y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow]
    exact (mul_le_mul_of_nonneg_right hκ_sq (sq_nonneg _)).trans hpair
  exact (sq_le_sq₀ (mul_nonneg hκ_nonneg dist_nonneg) dist_nonneg).mp hsq

end PairwiseAndCorollary

/-! ### `(n + 1)`-Element Frames (Proposition 3.8) and Critical Saturation (Corollary 3.9) -/

section SpecialFramesAndCritical

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isFrame_subfamily_satActive_of_injOn [Fintype I] {Φ : I → E} {lam : ℝ}
    (hlam : 0 < lam) (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    FiniteFrame.IsFrame ℝ (subfamily Φ (satActive Φ lam x)) := by
  classical
  rw [FiniteFrame.isFrame_iff_span_range_eq_top]
  by_contra hnot
  set W := Submodule.span ℝ (Set.range (subfamily Φ (satActive Φ lam x)))
  have horth_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    exact hnot (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let w' : E := if ⟪x, w⟫_ℝ ≤ 0 then w else -w
  have hw'_ne : w' ≠ 0 := by
    dsimp [w']
    split_ifs <;> simp [hw_ne]
  have hw'_inner_x : ⟪x, w'⟫_ℝ ≤ 0 := by
    dsimp [w']
    split_ifs with h
    · exact h
    · rw [inner_neg_right]
      linarith
  have hw'_orth : ∀ i ∈ satActive Φ lam x, ⟪w', Φ i⟫_ℝ = 0 := by
    intro i hi
    have hmemW : Φ i ∈ W :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hiw : ⟪Φ i, w⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hmemW hw_mem
    dsimp [w']
    split_ifs
    · rwa [real_inner_comm]
    · rw [inner_neg_left, real_inner_comm, hiw, neg_zero]
  let J := satActive Φ lam x
  let M : ℝ := (∑ i : I, ‖Φ i‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : I, ‖Φ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let eps : ℝ :=
    if hJc : Jᶜ.Nonempty then Jᶜ.inf' hJc fun i ↦ |⟪x, Φ i⟫_ℝ| - lam else 1
  have heps : 0 < eps := by
    dsimp [eps]
    split_ifs with hJc
    · rw [Finset.lt_inf'_iff]
      intro i hi
      rw [Finset.mem_compl, mem_satActive_iff, not_le] at hi
      linarith
    · exact zero_lt_one
  let r : ℝ := eps / M
  have hr : 0 < r := div_pos heps hM
  have hwnorm : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
  let t : ℝ := min (1 / (2 * ‖w'‖)) (r / (4 * ‖w'‖))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htw_le_one : t * ‖w'‖ ≤ 1 := by
    have hle : t ≤ 1 / (2 * ‖w'‖) := min_le_left _ _
    have hmul : t * (2 * ‖w'‖) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    linarith [mul_pos ht hwnorm]
  have htw_lt_r : 2 * (t * ‖w'‖) < r := by
    have hle : t ≤ r / (4 * ‖w'‖) := min_le_right _ _
    have hmul : t * (4 * ‖w'‖) ≤ r := (le_div_iff₀ (by positivity)).mp hle
    linarith
  let c : ℝ := (Real.sqrt (1 + (t * ‖w'‖) ^ 2))⁻¹
  have hdenom_gt : 1 < Real.sqrt (1 + (t * ‖w'‖) ^ 2) := by
    have h1 : Real.sqrt 1 < Real.sqrt (1 + (t * ‖w'‖) ^ 2) :=
      Real.sqrt_lt_sqrt zero_le_one (by nlinarith [mul_pos ht hwnorm])
    rwa [Real.sqrt_one] at h1
  have hc_pos : 0 < c := inv_pos.mpr (zero_lt_one.trans hdenom_gt)
  have hc_le_one : c ≤ 1 := inv_le_one_of_one_le₀ hdenom_gt.le
  let xt : E := c • x
  let yt : E := c • (x + t • w')
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hxt_mem : xt ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
    nlinarith [norm_nonneg x]
  have hyt_mem : yt ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hsq : ‖x + t • w'‖ ^ 2 ≤ 1 + (t * ‖w'‖) ^ 2 := by
      rw [@norm_add_sq ℝ, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]
      simp only [RCLike.re_to_real]
      nlinarith [norm_nonneg x]
    have hle : ‖x + t • w'‖ ≤ Real.sqrt (1 + (t * ‖w'‖) ^ 2) := Real.le_sqrt_of_sq_le hsq
    calc c * ‖x + t • w'‖ ≤ c * Real.sqrt (1 + (t * ‖w'‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hle hc_pos.le
      _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans hdenom_gt).ne'
  have h1_sub_c : 1 - c ≤ t * ‖w'‖ := by
    have hc_sq : c ^ 2 = (1 + (t * ‖w'‖) ^ 2)⁻¹ := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hc_le : c ^ 2 ≤ c := by nlinarith
    have hfrac : 1 - (1 + (t * ‖w'‖) ^ 2)⁻¹ ≤ (t * ‖w'‖) ^ 2 := by
      rw [sub_le_iff_le_add]
      have hpos1 : 0 < 1 + (t * ‖w'‖) ^ 2 := by positivity
      rw [← mul_le_mul_iff_of_pos_left hpos1, mul_add, mul_inv_cancel₀ hpos1.ne']
      nlinarith
    nlinarith [mul_nonneg ht.le hwnorm.le]
  have hxt_le : ‖xt - x‖ ≤ t * ‖w'‖ := by
    have heq : xt - x = (c - 1) • x := by
      dsimp [xt]
      rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
    nlinarith [norm_nonneg x]
  have hxt_close : ‖xt - x‖ < r := by
    have : 0 ≤ t * ‖w'‖ := mul_nonneg ht.le hwnorm.le
    linarith
  have hyt_close : ‖yt - x‖ < r := by
    have hdiff_vec : yt - xt = (c * t) • w' := by
      dsimp [xt, yt]
      rw [smul_add, add_sub_cancel_left, mul_smul]
    have hyt_xt : ‖yt - xt‖ ≤ t * ‖w'‖ := by
      rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (mul_nonneg hc_pos.le ht.le)]
      nlinarith
    have htri := norm_sub_le_norm_sub_add_norm_sub yt xt x
    linarith
  have hmeas_eq : satMeasure Φ lam xt = satMeasure Φ lam yt := by
    ext i
    simp only [satMeasure_apply]
    by_cases hi : i ∈ J
    · have hinner_eq : ⟪xt, Φ i⟫_ℝ = ⟪yt, Φ i⟫_ℝ := by
        dsimp [xt, yt]
        rw [inner_smul_left, inner_smul_left, inner_add_left, inner_smul_left,
          hw'_orth i hi, mul_zero, add_zero]
      rw [hinner_eq]
    · have hPhi_le : ‖Φ i‖ ≤ M := by
        have : ‖Φ i‖ ≤ ∑ j : I, ‖Φ j‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        linarith
      have heps_le : eps ≤ |⟪x, Φ i⟫_ℝ| - lam := by
        have hJc : Jᶜ.Nonempty := ⟨i, Finset.mem_compl.mpr hi⟩
        simp only [eps, hJc, ↓reduceDIte]
        exact Finset.inf'_le _ (Finset.mem_compl.mpr hi)
      have hb1 : ‖xt - x‖ * ‖Φ i‖ < |⟪x, Φ i⟫_ℝ| - lam := by
        have : ‖xt - x‖ * ‖Φ i‖ < r * M := by
          nlinarith [norm_nonneg (xt - x), norm_nonneg (Φ i)]
        have hrM : r * M = eps := div_mul_cancel₀ eps hM.ne'
        linarith
      have hb2 : ‖yt - x‖ * ‖Φ i‖ < |⟪x, Φ i⟫_ℝ| - lam := by
        have : ‖yt - x‖ * ‖Φ i‖ < r * M := by
          nlinarith [norm_nonneg (yt - x), norm_nonneg (Φ i)]
        have hrM : r * M = eps := div_mul_cancel₀ eps hM.ne'
        linarith
      rw [sat_eq_of_not_mem_satActive_of_bound hlam hi hb1,
        sat_eq_of_not_mem_satActive_of_bound hlam hi hb2]
  have hxy_eq : xt = yt := hinj hxt_mem hyt_mem hmeas_eq
  have hdiff_zero : (c * t) • w' = 0 := by
    have : yt - xt = (c * t) • w' := by
      dsimp [xt, yt]
      rw [smul_add, add_sub_cancel_left, mul_smul]
    rw [hxy_eq, sub_self] at this
    exact this.symm
  rcases smul_eq_zero.mp hdiff_zero with hct | hw0
  · linarith [mul_pos hc_pos ht]
  · exact hw'_ne hw0

private lemma finrank_le_card_satActive_of_injOn [Fintype I] {Φ : I → E} {lam : ℝ}
    (hlam : 0 < lam) (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    Module.finrank ℝ E ≤ (satActive Φ lam x).card := by
  have hframe := isFrame_subfamily_satActive_of_injOn hlam hinj hx
  have hspan := FiniteFrame.isFrame_iff_span_range_eq_top.mp hframe
  calc Module.finrank ℝ E
      = Module.finrank ℝ (⊤ : Submodule ℝ E) := (_root_.finrank_top ℝ E).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (subfamily Φ (satActive Φ lam x)))) := by
        rw [hspan]
    _ ≤ Fintype.card (satActive Φ lam x) :=
        _root_.finrank_range_le_card (subfamily Φ (satActive Φ lam x))
    _ = (satActive Φ lam x).card := Fintype.card_coe _

/-- **Proposition 3.8, part 1**: For an `(n + 1)`-element frame in an
`n`-dimensional real inner product space, the lower bound improves to `(1 / 2) * √A_λ ≤ κ_L`. -/
theorem optLowerLipOn_satMeasure_succ_dim [Nontrivial E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (Φ : Fin (n + 1) → E)
    (hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam)
    (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1)) :
    (1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam) ≤
        optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ∧
      optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ≤
        Real.sqrt (satOptLowerBound Φ lam) := by
  have _ := hΦ
  refine ⟨?_, optLowerLipOn_satMeasure_le_sqrt Φ hlam⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  have hs_nontriv : (Metric.closedBall (0 : E) 1).Nontrivial := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, u, ?_, fun h0 ↦ ?_⟩
    · simp [hu]
    · subst h0
      simp at hu
  let κ : ℝ := (1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)
  have hκ_nonneg : 0 ≤ κ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hκ_sq : κ ^ 2 = (1 / 4 : ℝ) * satOptLowerBound Φ lam := by
    dsimp [κ]
    rw [mul_pow, Real.sq_sqrt (satOptLowerBound_nonneg Φ lam)]
    ring
  refine le_optLowerLipOn hs_nontriv ⟨hκ_nonneg, fun x hx y hy ↦ ?_⟩
  have hsq :
      (κ * dist x y) ^ 2 ≤ dist (satMeasure Φ lam x) (satMeasure Φ lam y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, hκ_sq]
    by_cases hopp : satOpp Φ lam x y = ∅
    · have hmid_mem : (1 / 2 : ℝ) • (x + y) ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff] at hx hy ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := norm_add_le x y
        linarith
      have hbound_le : satOptLowerBound Φ lam ≤ satOppOptLowerBound Φ lam x y := by
        rw [satOppOptLowerBound_def, hopp, Finset.sdiff_empty]
        exact satOptLowerBound_le hmid_mem
      have hpair := satMeasure_pair_lower_bound Φ hlam hx hy
      simp only [hopp, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at hpair
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbound_le (by norm_num)) (sq_nonneg _)).trans hpair
    · have hopp_sub_x : satOpp Φ lam x y ⊆ (satActive Φ lam x)ᶜ := by
        intro i hi
        rw [Finset.mem_compl, mem_satActive_iff]
        rcases mem_satOpp_iff.mp hi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact not_le.mpr (lt_of_lt_of_le h1 (le_abs_self _))
        · exact not_le.mpr (by linarith [neg_le_abs ⟪x, Φ i⟫_ℝ])
      have hopp_sub_y : satOpp Φ lam x y ⊆ (satActive Φ lam y)ᶜ := by
        intro i hi
        rw [Finset.mem_compl, mem_satActive_iff]
        rcases mem_satOpp_iff.mp hi with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact not_le.mpr (by linarith [neg_le_abs ⟪y, Φ i⟫_ℝ])
        · exact not_le.mpr (lt_of_lt_of_le h2 (le_abs_self _))
      have hcard_x : n ≤ (satActive Φ lam x).card :=
        hn ▸ finrank_le_card_satActive_of_injOn hlam hinj hx
      have hcard_y : n ≤ (satActive Φ lam y).card :=
        hn ▸ finrank_le_card_satActive_of_injOn hlam hinj hy
      have hcompl_x : (satActive Φ lam x)ᶜ.card ≤ 1 := by
        have hsum := Finset.card_add_card_compl (satActive Φ lam x)
        rw [Fintype.card_fin] at hsum
        omega
      have hcompl_y : (satActive Φ lam y)ᶜ.card ≤ 1 := by
        have hsum := Finset.card_add_card_compl (satActive Φ lam y)
        rw [Fintype.card_fin] at hsum
        omega
      have heq_cx : satOpp Φ lam x y = (satActive Φ lam x)ᶜ :=
        Finset.eq_of_subset_of_card_le hopp_sub_x
          (hcompl_x.trans (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hopp)))
      have heq_cy : satOpp Φ lam x y = (satActive Φ lam y)ᶜ :=
        Finset.eq_of_subset_of_card_le hopp_sub_y
          (hcompl_y.trans (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hopp)))
      have hact_eq : satActive Φ lam x = satActive Φ lam y := by
        rw [← compl_compl (satActive Φ lam x), ← compl_compl (satActive Φ lam y),
          ← heq_cx, ← heq_cy]
      have hsum_ge :
          satOptLowerBound Φ lam * ‖x - y‖ ^ 2 ≤
            ‖satMeasure Φ lam x - satMeasure Φ lam y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsub :
            ∑ i ∈ satActive Φ lam x, ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
              ∑ i : Fin (n + 1), ‖(satMeasure Φ lam x - satMeasure Φ lam y) i‖ ^ 2 := by
          refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _)
          have hi_y : i ∈ satActive Φ lam y := hact_eq ▸ hi
          rw [mem_satActive_iff] at hi hi_y
          simp only [PiLp.sub_apply, satMeasure_apply, Real.norm_eq_abs, sq_abs]
          rw [sat_of_abs_le hi, sat_of_abs_le hi_y, inner_sub_left]
        have hframe := subfamilyOptLowerFrameBound_spec Φ (satActive Φ lam x) (x - y)
        have hframe_comm :
            ∑ i ∈ satActive Φ lam x, ⟪Φ i, x - y⟫_ℝ ^ 2 =
              ∑ i ∈ satActive Φ lam x, ⟪x - y, Φ i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
        rw [hframe_comm] at hframe
        have hbound_x : satOptLowerBound Φ lam ≤ satOptLowerBoundAt Φ lam x :=
          satOptLowerBound_le hx
        rw [satOptLowerBoundAt_def] at hbound_x
        exact ((mul_le_mul_of_nonneg_right hbound_x (sq_nonneg _)).trans hframe).trans hsub
      nlinarith [satOptLowerBound_nonneg Φ lam, sq_nonneg ‖x - y‖]
  exact (sq_le_sq₀ (mul_nonneg hκ_nonneg dist_nonneg) dist_nonneg).mp hsq

private lemma tight_constant_succ_dim_untf {n : ℕ} [NeZero n] (hn : Module.finrank ℝ E = n)
    {Φ : Fin (n + 1) → E} (hunit : ∀ i, ‖Φ i‖ = 1) {B : ℝ} (hB : FiniteFrame.IsTight ℝ B Φ) :
    B = (n + 1 : ℝ) / n := by
  let b : OrthonormalBasis (Fin n) ℝ E := hn ▸ stdOrthonormalBasis ℝ E
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_j : ∀ j : Fin n, ∑ i : Fin (n + 1), ⟪Φ i, b j⟫_ℝ ^ 2 = B := by
    intro j
    have h := hB.sum_norm_inner_sq (b j)
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [b.orthonormal.norm_eq_one j, one_pow, mul_one] at h
    exact h
  have hdouble : (n : ℝ) * B = (n + 1 : ℝ) := by
    calc (n : ℝ) * B
        = ∑ _j : Fin n, B := by simp
      _ = ∑ j : Fin n, ∑ i : Fin (n + 1), ⟪Φ i, b j⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ (hsum_j j).symm
      _ = ∑ i : Fin (n + 1), ∑ j : Fin n, ⟪b j, Φ i⟫_ℝ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm]
      _ = ∑ i : Fin (n + 1), ‖Φ i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hp := FiniteFrame.isParseval_orthonormalBasis b (Φ i)
          simp only [Real.norm_eq_abs, sq_abs] at hp
          exact hp
      _ = ∑ _i : Fin (n + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hunit i, one_pow]
      _ = (n + 1 : ℝ) := by simp
  exact eq_div_of_mul_eq hn_cast (by linarith)

omit [FiniteDimensional ℝ E] in
private lemma subfamilyOptLowerFrameBound_compl_singleton [Nontrivial E] {n : ℕ} [NeZero n]
    {Φ : Fin (n + 1) → E} (hunit : ∀ i, ‖Φ i‖ = 1)
    (hB : FiniteFrame.IsTight ℝ ((n + 1 : ℝ) / n) Φ) (i₀ : Fin (n + 1)) :
    subfamilyOptLowerFrameBound Φ ({i₀}ᶜ : Finset (Fin (n + 1))) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hdiff : ((n + 1 : ℝ) / n) - 1 = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']
    ring
  have hsum_compl (x : E) :
      ∑ i ∈ ({i₀}ᶜ : Finset (Fin (n + 1))), ⟪Φ i, x⟫_ℝ ^ 2 =
        ((n + 1 : ℝ) / n) * ‖x‖ ^ 2 - ⟪Φ i₀, x⟫_ℝ ^ 2 := by
    have hsplit := Finset.sum_compl_add_sum {i₀} (fun i ↦ ⟪Φ i, x⟫_ℝ ^ 2)
    rw [Finset.sum_singleton] at hsplit
    have htot := hB.sum_norm_inner_sq x
    simp only [Real.norm_eq_abs, sq_abs] at htot
    linarith
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec Φ ({i₀}ᶜ : Finset (Fin (n + 1))) (Φ i₀)
    rw [hsum_compl (Φ i₀), hunit i₀, one_pow, mul_one, real_inner_self_eq_norm_sq, hunit i₀,
      one_pow, one_pow, mul_one] at hspec
    linarith
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort ({i₀}ᶜ : Finset (Fin (n + 1))) (fun i ↦ ⟪Φ i, x⟫_ℝ ^ 2),
      hsum_compl x]
    have hcs : ⟪Φ i₀, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : |⟪Φ i₀, x⟫_ℝ| ≤ ‖Φ i₀‖ * ‖x‖ := abs_real_inner_le_norm _ _
      rw [hunit i₀, one_mul] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    calc (1 / (n : ℝ)) * ‖x‖ ^ 2
        = (((n + 1 : ℝ) / n) - 1) * ‖x‖ ^ 2 := by rw [hdiff]
      _ = ((n + 1 : ℝ) / n) * ‖x‖ ^ 2 - ‖x‖ ^ 2 := by ring
      _ ≤ ((n + 1 : ℝ) / n) * ‖x‖ ^ 2 - ⟪Φ i₀, x⟫_ℝ ^ 2 := by linarith

/-- **Proposition 3.8, part 2**: For an `(n + 1)`-element unit norm
tight frame in an `n`-dimensional real inner product space with `0 < λ < 1`,
`1 / (2 * √n) ≤ κ_L ≤ 1 / √n`. -/
theorem optLowerLipOn_satMeasure_succ_dim_untf [Nontrivial E]
    {n : ℕ} [NeZero n] (hn : Module.finrank ℝ E = n) (Φ : Fin (n + 1) → E)
    (hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam)
    (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1))
    (hunit : ∀ i, ‖Φ i‖ = 1) (htight : ∃ B, FiniteFrame.IsTight ℝ B Φ)
    (hlam1 : lam < 1) :
    (1 / (2 * Real.sqrt n) : ℝ) ≤
        optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ∧
      optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ≤
        1 / Real.sqrt n := by
  obtain ⟨B, hB⟩ := htight
  have hB_eq : B = (n + 1 : ℝ) / n := tight_constant_succ_dim_untf hn hunit hB
  rw [hB_eq] at hB
  have hsat_eq : satOptLowerBound Φ lam = 1 / (n : ℝ) := by
    refine le_antisymm ?_ ?_
    · have h0_mem : Φ 0 ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, hunit 0]
      have h0_not_mem : (0 : Fin (n + 1)) ∉ satActive Φ lam (Φ 0) := by
        rw [mem_satActive_iff, real_inner_self_eq_norm_sq, hunit 0, one_pow,
          abs_of_pos zero_lt_one]
        exact not_le.mpr hlam1
      have hsub : satActive Φ lam (Φ 0) ⊆ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))) := by
        intro i hi
        rw [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl
        exact h0_not_mem hi
      calc satOptLowerBound Φ lam
          ≤ satOptLowerBoundAt Φ lam (Φ 0) := satOptLowerBound_le h0_mem
        _ ≤ subfamilyOptLowerFrameBound Φ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))) :=
            subfamilyOptLowerFrameBound_mono Φ hsub
        _ = 1 / (n : ℝ) := subfamilyOptLowerFrameBound_compl_singleton hunit hB 0
    · rw [satOptLowerBound_def]
      refine le_csInf
        ⟨satOptLowerBoundAt Φ lam 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hcard_x : n ≤ (satActive Φ lam x).card :=
        hn ▸ finrank_le_card_satActive_of_injOn hlam hinj hx
      have hcompl_x : (satActive Φ lam x)ᶜ.card ≤ 1 := by
        have hsum := Finset.card_add_card_compl (satActive Φ lam x)
        rw [Fintype.card_fin] at hsum
        omega
      by_cases hc0 : (satActive Φ lam x)ᶜ = ∅
      · have hsub : ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))) ⊆ satActive Φ lam x := by
          intro i _
          by_contra hi
          have hmem : i ∈ (satActive Φ lam x)ᶜ := Finset.mem_compl.mpr hi
          rw [hc0] at hmem
          exact Finset.notMem_empty i hmem
        calc (1 / (n : ℝ))
            = subfamilyOptLowerFrameBound Φ ({(0 : Fin (n + 1))}ᶜ : Finset (Fin (n + 1))) :=
              (subfamilyOptLowerFrameBound_compl_singleton hunit hB 0).symm
          _ ≤ subfamilyOptLowerFrameBound Φ (satActive Φ lam x) :=
              subfamilyOptLowerFrameBound_mono Φ hsub
          _ = satOptLowerBoundAt Φ lam x := rfl
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hc0
        have heq_c : (satActive Φ lam x)ᶜ = {i₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hi₀, fun j hj ↦ Finset.card_le_one_iff.mp hcompl_x hj hi₀⟩
        have heq_act : satActive Φ lam x = ({i₀}ᶜ : Finset (Fin (n + 1))) := by
          rw [← compl_compl (satActive Φ lam x), heq_c]
        rw [satOptLowerBoundAt_def, heq_act,
          subfamilyOptLowerFrameBound_compl_singleton hunit hB i₀]
  have hsqrt : Real.sqrt (satOptLowerBound Φ lam) = 1 / Real.sqrt n := by
    rw [hsat_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hbase := optLowerLipOn_satMeasure_succ_dim hn Φ hΦ hlam hinj
  rw [hsqrt] at hbase
  refine ⟨?_, hbase.2⟩
  have heq_lhs : (1 / (2 * Real.sqrt n) : ℝ) = (1 / 2 : ℝ) * (1 / Real.sqrt n) := by ring
  rw [heq_lhs]
  exact hbase.1

/-- **Corollary 3.9**: For a finite frame `Φ` and any `λ > 0`, the
saturated measurement operator `satMeasure Φ lam` is injective on `Metric.closedBall (0 : E) 1`
if and only if it is bi-Lipschitz on `Metric.closedBall (0 : E) 1`. -/
theorem satMeasure_injectiveOn_iff_biLipschitzOn [Nontrivial E] [Fintype I]
    (Φ : I → E) (hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam) :
    Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ↔
      ∃ κL κU, IsBiLipschitzOn κL κU (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) := by
  refine ⟨fun hinj ↦ ?_, fun ⟨κL, _, hκL, _, hlow, _⟩ x hx y hy hxy ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := id hΦ
    obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
    have hs_nontriv : (Metric.closedBall (0 : E) 1).Nontrivial := by
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, u, ?_, fun h0 ↦ ?_⟩
      · simp [hu]
      · subst h0
        simp at hu
    have hupper :
        ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∈ Metric.closedBall (0 : E) 1,
          dist (satMeasure Φ lam x) (satMeasure Φ lam y) ≤ Real.sqrt B * dist x y := by
      intro x _ y _
      have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_satMeasure hAB lam)) x y
      rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg B)] at hlip
    obtain ⟨xStar, hxStar, hxStar_eq⟩ := exists_minimizer_satOptLowerBound Φ lam
    have hframe_xStar := isFrame_subfamily_satActive_of_injOn hlam hinj hxStar
    have hpos_xStar : 0 < satOptLowerBound Φ lam := by
      rw [← hxStar_eq, satOptLowerBoundAt_def]
      exact pos_subfamilyOptLowerFrameBound_iff_isFrame.mpr hframe_xStar
    have hpos_min : 0 < min ((1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)) lam :=
      lt_min (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos_xStar)) hlam
    obtain ⟨κL, hκL⟩ := (isBiLipschitzOn_iff_pos_optLowerLipOn hs_nontriv
      (Real.sqrt_pos.mpr hAB.pos_upper) hupper).mpr
      (hpos_min.trans_le (optLowerLipOn_satMeasure_bounds Φ hΦ hlam hinj).1)
    exact ⟨κL, Real.sqrt B, hκL⟩
  · have hd := hlow.2 x hx y hy
    rw [hxy, dist_self] at hd
    have h0 : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hd hκL
    exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)

end SpecialFramesAndCritical

end Papers.arxiv_2502_09898
