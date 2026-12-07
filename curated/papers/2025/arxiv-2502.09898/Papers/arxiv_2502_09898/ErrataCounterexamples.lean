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

public import Papers.arxiv_2502_09898.SaturationBounds

/-!
# Counterexamples to Source Discrepancies in Section 3.2

Formalizes explicit counterexamples on `EuclideanSpace ℝ (Fin 1)` to two typographical
discrepancies in Section 3.2 of `arXiv:2502.09898v1` ("Optimal lower Lipschitz bounds for ReLU
layers, saturation, and phase retrieval" by Daniel Freeman and Daniel Haider), while verifying
that the intended formulations hold.

## Main declarations

* Counterexample to display equation `(26)` (Section 3.2, line 539): `unitFrameOneD`,
  `unitFrameOneD_def`, `unitFrameOneD_apply`, `isFrame_unitFrameOneD`,
  `injOn_satMeasure_unitFrameOneD_one`, `printedSatNeg`, `printedSatNeg_def`,
  `mem_printedSatNeg_iff`, `satMeasure_unitFrameOneD_zero_apply`,
  `not_mem_satNeg_unitFrameOneD_zero`, `satMeasure_apply_eq_neg_of_mem_satNeg`,
  `counterexample_printed_satNeg`, `counterexample_printed_satNeg_one`.
* Counterexample to the prose upper bound in Section 3.2 (line 532): `halfFrameOneD`,
  `halfFrameOneD_def`, `halfFrameOneD_apply`, `isFrame_halfFrameOneD`,
  `injOn_satMeasure_halfFrameOneD`, `halfFrameOneD_satOptLowerBound_eq`,
  `halfFrameOneD_optLowerLipOn_eq`, `counterexample_prose_sat_upper_bound`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`, Section 3.2):
* Display equation `(26)` (line 539): `printedSatNeg`, `counterexample_printed_satNeg`,
  `counterexample_printed_satNeg_one`, `satMeasure_apply_eq_neg_of_mem_satNeg`.
* Section 3.2 prose (line 532) vs. Corollary 3.6 (line 632):
  `halfFrameOneD_satOptLowerBound_eq`, `halfFrameOneD_optLowerLipOn_eq`,
  `counterexample_prose_sat_upper_bound`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

private lemma inner_single_zero_right (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ⟪x, EuclideanSpace.single 0 c⟫_ℝ = x 0 * c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma inner_single_zero_left (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪EuclideanSpace.single 0 c, x⟫_ℝ = c * x 0 := by
  rw [real_inner_comm, inner_single_zero_right, mul_comm]

private lemma norm_sq_finOne (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs]

private lemma abs_coord_le_one_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hx
  have hsq : x 0 ^ 2 ≤ 1 ^ 2 := by
    rw [← norm_sq_finOne]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)

private lemma dist_finOne (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  have hsq : dist x y ^ 2 = |x 0 - y 0| ^ 2 := by
    rw [dist_eq_norm, norm_sq_finOne, PiLp.sub_apply, sq_abs]
  exact ((sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp hsq.le).antisymm
    ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq.ge)

/-! ### Counterexample 1: Display Equation (26) (Section 3.2, Line 539) -/

section Equation21

/-- The 1-element orthonormal basis frame on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def unitFrameOneD : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- Definitional equation for `unitFrameOneD`. -/
theorem unitFrameOneD_def : unitFrameOneD = fun _ ↦ EuclideanSpace.single 0 1 := rfl

@[simp]
theorem unitFrameOneD_apply (i : Fin 1) : unitFrameOneD i = EuclideanSpace.single 0 1 := rfl

/-- `unitFrameOneD` is a Parseval frame (hence a finite frame) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isFrame_unitFrameOneD : FiniteFrame.IsFrame ℝ unitFrameOneD := by
  refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
  rw [Fin.sum_univ_one, norm_sq_finOne, one_mul]
  simp [unitFrameOneD_apply, inner_single_zero_left, Real.norm_eq_abs]

/-- For `lam = 1`, `satMeasure unitFrameOneD 1` is injective on `Metric.closedBall 0 1`. -/
theorem injOn_satMeasure_unitFrameOneD_one :
    Set.InjOn (satMeasure unitFrameOneD 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro x hx y hy hxy
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxy
  simp only [satMeasure_apply, unitFrameOneD_apply, inner_single_zero_right, mul_one] at h0
  rw [sat_of_abs_le (abs_coord_le_one_of_mem_closedBall hx),
    sat_of_abs_le (abs_coord_le_one_of_mem_closedBall hy)] at h0
  ext i
  fin_cases i
  exact h0

/-- Literal index set printed in display equation `(26)` (`main.tex:539`), with `< λ` instead of
`< -λ`. -/
@[expose] noncomputable def printedSatNeg {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] (Φ : I → E) (lam : ℝ) (x : E) : Finset I :=
  by classical exact Finset.univ.filter fun i ↦ ⟪x, Φ i⟫_ℝ < lam

/-- Definitional equation for `printedSatNeg`. -/
theorem printedSatNeg_def {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] (Φ : I → E) (lam : ℝ) (x : E) :
    printedSatNeg Φ lam x = by classical exact Finset.univ.filter fun i ↦ ⟪x, Φ i⟫_ℝ < lam := rfl

@[simp]
theorem mem_printedSatNeg_iff {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] {Φ : I → E} {lam : ℝ} {x : E} {i : I} :
    i ∈ printedSatNeg Φ lam x ↔ ⟪x, Φ i⟫_ℝ < lam := by
  classical
  simp [printedSatNeg]

/-- At `x = 0` and `lam = 1 / 2`, the `0`-th coordinate of `satMeasure unitFrameOneD (1 / 2) 0`
is `0`. -/
theorem satMeasure_unitFrameOneD_zero_apply :
    satMeasure unitFrameOneD (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
  simp [satMeasure_apply, unitFrameOneD_apply]

/-- At `x = 0` and `lam = 1 / 2`, index `0` is not in the intended negatively saturated set
`satNeg unitFrameOneD (1 / 2) 0`. -/
theorem not_mem_satNeg_unitFrameOneD_zero :
    (0 : Fin 1) ∉ satNeg unitFrameOneD (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) := by
  rw [mem_satNeg_iff]
  simp

/-- Every index in the intended negatively saturated set `satNeg Φ lam x` has saturated value
`-lam` whenever `0 < lam`. -/
theorem satMeasure_apply_eq_neg_of_mem_satNeg {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] {Φ : I → E} {lam : ℝ} (hlam : 0 < lam) {x : E} {i : I}
    (hi : i ∈ satNeg Φ lam x) :
    satMeasure Φ lam x i = -lam := by
  rw [mem_satNeg_iff] at hi
  rw [satMeasure_apply]
  exact sat_of_le_neg hlam.le hi.le

/-- Counterexample to display equation `(26)` (`main.tex:539`) at `lam = 1 / 2` and `x = 0`:
index `0` belongs to `printedSatNeg unitFrameOneD (1 / 2) 0`, yet
`satMeasure unitFrameOneD (1 / 2) 0 0 ≠ -(1 / 2)`. -/
theorem counterexample_printed_satNeg :
    (0 : Fin 1) ∈ printedSatNeg unitFrameOneD (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) ∧
      satMeasure unitFrameOneD (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) 0 ≠ -(1 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_printedSatNeg_iff]
    simp
  · rw [satMeasure_unitFrameOneD_zero_apply]
    norm_num

/-- Counterexample to display equation `(26)` (`main.tex:539`) at `lam = 1` and `x = 0`, where
`satMeasure unitFrameOneD 1` is additionally injective on `Metric.closedBall 0 1`. -/
theorem counterexample_printed_satNeg_one :
    (0 : Fin 1) ∈ printedSatNeg unitFrameOneD 1 (0 : EuclideanSpace ℝ (Fin 1)) ∧
      satMeasure unitFrameOneD 1 (0 : EuclideanSpace ℝ (Fin 1)) 0 ≠ -(1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_printedSatNeg_iff]
    simp
  · simp [satMeasure_apply, unitFrameOneD_apply]

end Equation21

/-! ### Counterexample 2: Prose Upper Bound on Section 3.2, Line 532 -/

section ProseUpperBound

/-- The 1-element frame `φ_0 = 1 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def halfFrameOneD : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ)

/-- Definitional equation for `halfFrameOneD`. -/
theorem halfFrameOneD_def : halfFrameOneD = fun _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ) := rfl

@[simp]
theorem halfFrameOneD_apply (i : Fin 1) :
    halfFrameOneD i = EuclideanSpace.single 0 (1 / 2 : ℝ) := rfl

private lemma halfFrameOneD_sum_inner_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ i : Fin 1, ⟪halfFrameOneD i, x⟫_ℝ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
  rw [Fin.sum_univ_one, halfFrameOneD_apply, inner_single_zero_left, norm_sq_finOne]
  ring

/-- `halfFrameOneD` is a `(1 / 4)`-tight frame (hence a finite frame) on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isFrame_halfFrameOneD : FiniteFrame.IsFrame ℝ halfFrameOneD := by
  refine ⟨1 / 4, 1 / 4, by norm_num, le_rfl, fun x ↦ ?_⟩
  have hsum := halfFrameOneD_sum_inner_sq x
  simp only [Real.norm_eq_abs, sq_abs]
  exact ⟨hsum.ge, hsum.le⟩

private lemma satMeasure_halfFrameOneD_apply_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    satMeasure halfFrameOneD 1 x 0 = x 0 * (1 / 2 : ℝ) := by
  have hx1 : |x 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall hx
  rw [satMeasure_apply, halfFrameOneD_apply, inner_single_zero_right]
  refine sat_of_abs_le ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- `satMeasure halfFrameOneD 1` is injective on `Metric.closedBall 0 1`. -/
theorem injOn_satMeasure_halfFrameOneD :
    Set.InjOn (satMeasure halfFrameOneD 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro x hx y hy hxy
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxy
  rw [satMeasure_halfFrameOneD_apply_of_mem_closedBall hx,
    satMeasure_halfFrameOneD_apply_of_mem_closedBall hy] at h0
  ext i
  fin_cases i
  dsimp
  linarith

private lemma subfamilyOptLowerFrameBound_halfFrameOneD_univ :
    subfamilyOptLowerFrameBound halfFrameOneD Finset.univ = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · have hspec :=
      subfamilyOptLowerFrameBound_spec halfFrameOneD Finset.univ (EuclideanSpace.single 0 1)
    rw [norm_sq_finOne, halfFrameOneD_sum_inner_sq, norm_sq_finOne] at hspec
    simpa using hspec
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort Finset.univ (fun i ↦ ⟪halfFrameOneD i, x⟫_ℝ ^ 2)]
    exact (halfFrameOneD_sum_inner_sq x).ge

private lemma satOptLowerBoundAt_halfFrameOneD_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    satOptLowerBoundAt halfFrameOneD 1 x = 1 / 4 := by
  have hx1 : |x 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall hx
  have hact : satActive halfFrameOneD 1 x = Finset.univ := by
    ext i
    fin_cases i
    simp only [mem_satActive_iff, halfFrameOneD_apply, inner_single_zero_right, Finset.mem_univ,
      iff_true]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  rw [satOptLowerBoundAt_def, hact, subfamilyOptLowerFrameBound_halfFrameOneD_univ]

/-- For `halfFrameOneD` and `lam = 1`, the minimum unsaturated lower frame bound over the
closed unit ball equals `1 / 4`. -/
theorem halfFrameOneD_satOptLowerBound_eq :
    satOptLowerBound halfFrameOneD 1 = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · calc satOptLowerBound halfFrameOneD 1
        ≤ satOptLowerBoundAt halfFrameOneD 1 (0 : EuclideanSpace ℝ (Fin 1)) :=
          satOptLowerBound_le (Metric.mem_closedBall_self zero_le_one)
      _ = 1 / 4 := satOptLowerBoundAt_halfFrameOneD_of_mem_closedBall
          (Metric.mem_closedBall_self zero_le_one)
  · refine le_csInf ?_ ?_
    · exact ⟨satOptLowerBoundAt halfFrameOneD 1 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (satOptLowerBoundAt_halfFrameOneD_of_mem_closedBall hx).ge

/-- For `halfFrameOneD` and `lam = 1`, the optimal lower Lipschitz bound of
`satMeasure halfFrameOneD 1` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` equals
`1 / 2`. -/
theorem halfFrameOneD_optLowerLipOn_eq :
    optLowerLipOn (satMeasure halfFrameOneD 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 1 / 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := Metric.mem_closedBall_self zero_le_one
  have he : e ∈ B := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖e‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_finOne]
      simp [e]
    exact (sq_le_sq₀ (norm_nonneg e) zero_le_one).mp hsq.le
  have h0e : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e := by
    intro h
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e] at hcoord
  have hB : B.Nontrivial := ⟨0, h0, e, he, h0e⟩
  refine le_antisymm ?_ ?_
  · have hpair := optLowerLipOn_le_of_pair (f := satMeasure halfFrameOneD 1) h0 he h0e
    have hdist_x : dist (0 : EuclideanSpace ℝ (Fin 1)) e = 1 := by
      rw [dist_finOne]
      simp [e]
    have hdist_f :
        dist (satMeasure halfFrameOneD 1 0) (satMeasure halfFrameOneD 1 e) = 1 / 2 := by
      rw [dist_finOne, satMeasure_halfFrameOneD_apply_of_mem_closedBall h0,
        satMeasure_halfFrameOneD_apply_of_mem_closedBall he]
      simp [e]
    rw [hdist_x, hdist_f, div_one] at hpair
    exact hpair
  · refine le_optLowerLipOn hB ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    rw [dist_finOne, dist_finOne, satMeasure_halfFrameOneD_apply_of_mem_closedBall hx,
      satMeasure_halfFrameOneD_apply_of_mem_closedBall hy]
    have hsub : x 0 * (1 / 2 : ℝ) - y 0 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (x 0 - y 0) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Counterexample to the prose upper bound `κ_L ≤ A_λ` in Section 3.2 (`main.tex:532`): for
`halfFrameOneD` with `lam = 1`, `κ_L = 1 / 2 > 1 / 4 = A_1`, while `κ_L = √A_1` holds as in
Corollary 3.6 (`main.tex:632`). -/
theorem counterexample_prose_sat_upper_bound :
    ¬ (optLowerLipOn (satMeasure halfFrameOneD 1)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ≤
        satOptLowerBound halfFrameOneD 1) ∧
      optLowerLipOn (satMeasure halfFrameOneD 1)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
        Real.sqrt (satOptLowerBound halfFrameOneD 1) := by
  rw [halfFrameOneD_optLowerLipOn_eq, halfFrameOneD_satOptLowerBound_eq]
  refine ⟨by norm_num, ?_⟩
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end ProseUpperBound

end Papers.arxiv_2502_09898
