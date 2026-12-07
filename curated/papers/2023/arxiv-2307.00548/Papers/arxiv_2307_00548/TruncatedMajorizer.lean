module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Robust Target
   Localization in 2D: A Value-at-Risk Approach", arXiv:2307.00548 (v1),
   https://arxiv.org/abs/2307.00548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00548.RangeAtomGeometry

/-!
# Truncated Majorizer, Coercivity, and RPTE Discretization

Section 3.3 (`subsection:unbounded_Phi`) and Algorithm `alg:RPTE` of Domingos and Xavier
(`arXiv:2307.00548v1`): coercivity and existence of global minimizers for `rpteObjective`,
explicit norm bound `B(x̂)` (`lemma:unbounded`), truncated hyperbolic parameter bound
`U = arcosh(Û)` (`lemma:cheap_bounds`), truncated majorizer `Φ^T`, finite discretization `Φ^T_D`
and the RPTE grid estimator (`alg:RPTE`), plus non-degenerate 2D intended-domain witnesses and sharp
boundary counterexamples.

## Main declarations

* `Papers.arxiv_2307_00548.rpteNormBound`: explicit bound `B(x̂)` (`\eqref{eqn:bound_norm}`).
* `Papers.arxiv_2307_00548.norm_le_rpteNormBound`: Lemma `lemma:unbounded` (`‖x*‖ ≤ B(x̂)`).
* `Papers.arxiv_2307_00548.exists_isMinOn_rpteObjective`: coercivity / attainment of global
  minimizers on `ℝ^D` (`rpteMinimizers L hL a y` is nonempty).
* `Papers.arxiv_2307_00548.hyperbolaTruncRatio` and `hyperbolaTruncBound`: explicit bounds
  `Û` (`\eqref{eqn:upper_bounds_hat_U}`) and `U = arcosh(Û)` (`\eqref{eqn:upper_bounds}`).
* `Papers.arxiv_2307_00548.truncatedHyperbolaPos`, `truncatedEqualAtomSet`, and
  `truncatedRangeMajorizer`: truncated sets `H^T_+(c, k_H)`, `E^T_{m₁, m₂}`, and `Φ^T`.
* `Papers.arxiv_2307_00548.rpteMinimizers_subset_truncatedRangeMajorizer`: Lemma
  `lemma:cheap_bounds` (`arg min ⊆ Φ^T`) under distinct anchors (`a m₁ ≠ a m₂` whenever
  `m₁ ≠ m₂`).
* `Papers.arxiv_2307_00548.rpteGridAngle`, `rpteGridHyperParam`, `rpteDiscreteMajorizer`,
  `rpteGridEstimator`: Algorithm `alg:RPTE` discretization `Φ^T_D` and RPTE selection over `Φ^T_D`.
* `Papers.arxiv_2307_00548.rpte_nondegenerate_2d_witness`: non-vacuity witness on a genuine 2D
  5-anchor 1-outlier localization instance (`D = 2, M = 5, L = 1`).
* `Papers.arxiv_2307_00548.negative_range_circle_param_mismatch` and
  `coincident_anchor_hyperbola_counterexample`: genuine counterexamples for
  `README.md#formalization-notes` edge cases.

## Source correspondence

* `main_new.tex` (`arXiv:2307.00548v1`):
  - Lemma `\label{lemma:unbounded}` / `\eqref{eqn:bound_norm_inequality}`–`\eqref{eqn:bound_norm}`:
    `rpteNormBound`, `norm_le_rpteNormBound`, `exists_isMinOn_rpteObjective`.
  - Equations `\eqref{eqn:truncated_half_hyperbola}`–`\eqref{eqn:majorizer_truncated}` and Lemma
    `\label{lemma:cheap_bounds}`: `hyperbolaTruncRatio`, `hyperbolaTruncBound`,
    `truncatedHyperbolaPos`, `truncatedEqualAtomSet`, `truncatedRangeMajorizer`,
    `rpteMinimizers_subset_truncatedRangeMajorizer`.
  - Algorithm `\label{alg:RPTE}`: `rpteGridAngle`, `rpteGridHyperParam`, `rpteDiscreteMajorizer`,
    `rpteDiscreteMajorizer_nonempty`, `coe_rpteDiscreteMajorizer_subset`, `rpteGridEstimator`,
    `rpteGridEstimator_mem_discreteMajorizer`, `rpteGridEstimator_isMinOn`.
-/

@[expose] public section

open Set EuclideanGeometry
open scoped Real

namespace Papers.arxiv_2307_00548

/-! ### Coercivity, Attainment, and Norm Bound `B(x̂)` (`lemma:unbounded`) -/

section NormBoundAndAttainment

/-- Explicit norm bound `B(x̂) = p_L {|y_m - ‖x̂ - a_m‖|} + max_m (‖a_m‖ + y_m)` from
`\eqref{eqn:bound_norm}`. -/
noncomputable def rpteNormBound {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (xHat : EuclideanSpace ℝ (Fin D)) : ℝ :=
  rpteObjective L hL a y xHat + Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖a m‖ + y m)

/-- Definitional unfolding of `rpteNormBound`. -/
theorem rpteNormBound_def {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (xHat : EuclideanSpace ℝ (Fin D)) :
    rpteNormBound L hL a y xHat =
      rpteObjective L hL a y xHat + Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖a m‖ + y m) :=
  rfl

private lemma rpteObjective_gt_of_rpteNormBound_lt {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (xHat x : EuclideanSpace ℝ (Fin D)) (hgt : rpteNormBound L hL a y xHat < ‖x‖) :
    rpteObjective L hL a y xHat < rpteObjective L hL a y x := by
  have hcoord : ∀ m : Fin M, rpteObjective L hL a y xHat < ‖x‖ - ‖a m‖ - y m := by
    intro m
    have hm : ‖a m‖ + y m ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖a j‖ + y j) :=
      Finset.le_sup' (fun j ↦ ‖a j‖ + y j) (Finset.mem_univ m)
    rw [rpteNormBound_def] at hgt
    linarith
  have htri : ∀ m : Fin M, ‖x‖ - ‖a m‖ - y m ≤ rangeDeviationLoss (a m) (y m) x := by
    intro m
    rw [rangeDeviationLoss_apply]
    have hsub : ‖x‖ - ‖a m‖ ≤ ‖x - a m‖ := norm_sub_norm_le x (a m)
    linarith [neg_le_abs (y m - ‖x - a m‖)]
  rcases percentile_mem_range L hL (fun m ↦ ‖x‖ - ‖a m‖ - y m) with ⟨m₀, hm₀⟩
  have hlt_perc : rpteObjective L hL a y xHat <
      percentile L hL (fun m ↦ ‖x‖ - ‖a m‖ - y m) := by
    rw [← hm₀]
    exact hcoord m₀
  exact hlt_perc.trans_le (percentile_le_percentile L hL htri)

/-- **Norm Bound Lemma** (`lemma:unbounded`): for any reference point `xHat`, every global
minimizer `x*` of `rpteObjective L hL a y` satisfies `‖x*‖ ≤ rpteNormBound L hL a y xHat`. -/
theorem norm_le_rpteNormBound {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (xHat xStar : EuclideanSpace ℝ (Fin D))
    (hxStar : IsMinOn (rpteObjective L hL a y) Set.univ xStar) :
    ‖xStar‖ ≤ rpteNormBound L hL a y xHat := by
  by_contra hlt
  rw [not_le] at hlt
  have hobj_lt := rpteObjective_gt_of_rpteNormBound_lt L hL a y xHat xStar hlt
  have hmin : rpteObjective L hL a y xStar ≤ rpteObjective L hL a y xHat :=
    hxStar (Set.mem_univ xHat)
  linarith

/-- Continuity of `rpteObjective L hL a y`. -/
theorem continuous_rpteObjective {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    Continuous (rpteObjective L hL a y) := by
  have hcont_m : ∀ m : Fin M, Continuous (fun x ↦ rangeDeviationLoss (a m) (y m) x) :=
    fun m ↦ continuous_rangeDeviationLoss (a m) (y m)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hex : ∀ m : Fin M, ∃ δ > 0, ∀ x, dist x x₀ < δ →
      |rangeDeviationLoss (a m) (y m) x - rangeDeviationLoss (a m) (y m) x₀| < ε / 2 := by
    intro m
    exact Metric.continuousAt_iff.mp (hcont_m m).continuousAt (ε / 2) (half_pos hε)
  choose δ hδ_pos hδ using hex
  have hM_ne : Nonempty (Fin M) := ⟨⟨L, hL⟩⟩
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hδ_pos m
  refine ⟨δ₀, hδ₀_pos, fun {x} hx ↦ ?_⟩
  have hbound : ∀ m : Fin M,
      rangeDeviationLoss (a m) (y m) x ≤ rangeDeviationLoss (a m) (y m) x₀ + ε / 2 ∧
      rangeDeviationLoss (a m) (y m) x₀ ≤ rangeDeviationLoss (a m) (y m) x + ε / 2 := by
    intro m
    have hle : δ₀ ≤ δ m := Finset.inf'_le δ (Finset.mem_univ m)
    have hlt := hδ m x (hx.trans_le hle)
    rw [abs_lt] at hlt
    exact ⟨by linarith [hlt.2], by linarith [hlt.1]⟩
  have hp1 : rpteObjective L hL a y x ≤ rpteObjective L hL a y x₀ + ε / 2 := by
    have hle : rpteObjective L hL a y x ≤
        percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x₀ + ε / 2) :=
      percentile_le_percentile L hL fun m ↦ (hbound m).1
    have hadd : percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x₀ + ε / 2) =
        rpteObjective L hL a y x₀ + ε / 2 := by
      rcases percentile_mem_range L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x₀ + ε / 2) with
        ⟨m₀, hm₀⟩
      dsimp only at hm₀
      rw [← hm₀]
      have heq_m₀ : rangeDeviationLoss (a m₀) (y m₀) x₀ = rpteObjective L hL a y x₀ := by
        have := (percentile_eq_iff_exists_outlierSet L hL
          (fun m ↦ rangeDeviationLoss (a m) (y m) x₀ + ε / 2) m₀).mp hm₀.symm
        rcases this with ⟨O, hOc, hmOc, hge, hle'⟩
        have hthis : percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x₀) =
            rangeDeviationLoss (a m₀) (y m₀) x₀ := by
          rw [percentile_eq_iff_exists_outlierSet]
          exact ⟨O, hOc, hmOc, fun j hj ↦ by linarith [hge j hj],
            fun j hj ↦ by linarith [hle' j hj]⟩
        rw [rpteObjective_def, hthis]
      rw [heq_m₀]
    exact hle.trans_eq hadd
  have hp2 : rpteObjective L hL a y x₀ ≤ rpteObjective L hL a y x + ε / 2 := by
    have hle : rpteObjective L hL a y x₀ ≤
        percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x + ε / 2) :=
      percentile_le_percentile L hL fun m ↦ (hbound m).2
    have hadd : percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x + ε / 2) =
        rpteObjective L hL a y x + ε / 2 := by
      rcases percentile_mem_range L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x + ε / 2) with
        ⟨m₀, hm₀⟩
      dsimp only at hm₀
      rw [← hm₀]
      have heq_m₀ : rangeDeviationLoss (a m₀) (y m₀) x = rpteObjective L hL a y x := by
        have := (percentile_eq_iff_exists_outlierSet L hL
          (fun m ↦ rangeDeviationLoss (a m) (y m) x + ε / 2) m₀).mp hm₀.symm
        rcases this with ⟨O, hOc, hmOc, hge, hle'⟩
        have hthis : percentile L hL (fun m ↦ rangeDeviationLoss (a m) (y m) x) =
            rangeDeviationLoss (a m₀) (y m₀) x := by
          rw [percentile_eq_iff_exists_outlierSet]
          exact ⟨O, hOc, hmOc, fun j hj ↦ by linarith [hge j hj],
            fun j hj ↦ by linarith [hle' j hj]⟩
        rw [rpteObjective_def, hthis]
      rw [heq_m₀]
    exact hle.trans_eq hadd
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Existence of Global Minimizers**: whenever `L < M` (so `M ≥ 1`), `rpteObjective L hL a y`
attains its global minimum on `EuclideanSpace ℝ (Fin D)`. -/
theorem exists_isMinOn_rpteObjective {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    (rpteMinimizers L hL a y).Nonempty := by
  let B : ℝ := max (rpteNormBound L hL a y 0) 0
  let K : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 B
  have hK_compact : IsCompact K := isCompact_closedBall 0 B
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩
  have hcont : ContinuousOn (rpteObjective L hL a y) K :=
    (continuous_rpteObjective L hL a y).continuousOn
  rcases hK_compact.exists_isMinOn hK_ne hcont with ⟨xStar, hxStar_K, hxStar_min⟩
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hxK : x ∈ K
  · exact hxStar_min hxK
  · have hnorm_gt : B < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
      exact hxK
    have hgt : rpteNormBound L hL a y 0 < ‖x‖ := (le_max_left _ _).trans_lt hnorm_gt
    have h0_mem : (0 : EuclideanSpace ℝ (Fin D)) ∈ K :=
      Metric.mem_closedBall_self (le_max_right _ _)
    have hxStar_le0 : rpteObjective L hL a y xStar ≤ rpteObjective L hL a y 0 :=
      hxStar_min h0_mem
    have h0_lt := rpteObjective_gt_of_rpteNormBound_lt L hL a y 0 x hgt
    exact hxStar_le0.trans h0_lt.le

/-- Unconditional non-negativity of the norm bound `rpteNormBound L hL a y xHat`, since a global
minimizer `x*` exists and satisfies `0 ≤ ‖x*‖ ≤ rpteNormBound L hL a y xHat`. -/
theorem rpteNormBound_nonneg {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (xHat : EuclideanSpace ℝ (Fin D)) :
    0 ≤ rpteNormBound L hL a y xHat := by
  rcases exists_isMinOn_rpteObjective L hL a y with ⟨xStar, hxStar⟩
  exact (norm_nonneg xStar).trans (norm_le_rpteNormBound L hL a y xHat xStar hxStar)

end NormBoundAndAttainment

/-! ### Hyperbolic Truncation `Φ^T` (`lemma:cheap_bounds`) -/

section TruncatedMajorizer

/-- Ratio `Û` inside the hyperbolic truncation bound `\eqref{eqn:upper_bounds_hat_U}`:
`√(((B(xHat) + c + ‖a₂‖)^2 + (c^2 - k_H^2 / 4)) / c^2)` where `c = pairSemiFocus a₁ a₂` and
`k_H = y₁ - y₂`. -/
noncomputable def hyperbolaTruncRatio {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (m₁ m₂ : Fin M) : ℝ :=
  let c := pairSemiFocus (a m₁) (a m₂)
  let kH := pairHyperDiff (y m₁) (y m₂)
  Real.sqrt (((rpteNormBound L hL a y xHat + c + ‖a m₂‖) ^ 2 + (c ^ 2 - kH ^ 2 / 4)) / c ^ 2)

/-- Hyperbolic truncation parameter bound `U = arcosh(Û)` (`\eqref{eqn:upper_bounds}`). -/
noncomputable def hyperbolaTruncBound {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (m₁ m₂ : Fin M) : ℝ :=
  Real.arcosh (hyperbolaTruncRatio L hL a y xHat m₁ m₂)

/-- `hyperbolaTruncBound` agrees identically with the paper's formula
`Real.log (Û + √(Û ^ 2 - 1))` from `\eqref{eqn:upper_bounds}`. -/
theorem hyperbolaTruncBound_eq_log {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (m₁ m₂ : Fin M) :
    hyperbolaTruncBound L hL a y xHat m₁ m₂ =
      Real.log (hyperbolaTruncRatio L hL a y xHat m₁ m₂ +
        Real.sqrt (hyperbolaTruncRatio L hL a y xHat m₁ m₂ ^ 2 - 1)) := by
  rfl

/-- Truncated positive half-hyperbola `\mathcal{H}^T_+(c, k_H)`
(`\eqref{eqn:truncated_half_hyperbola}`): image of `[-U, U]` under `focalHyperbolaPosParam c k_H`.
-/
noncomputable def truncatedHyperbolaPos (c kH U : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  focalHyperbolaPosParam c kH '' Set.Icc (-U) U

/-- Definitional unfolding of `truncatedHyperbolaPos`. -/
theorem truncatedHyperbolaPos_def (c kH U : ℝ) :
    truncatedHyperbolaPos c kH U = focalHyperbolaPosParam c kH '' Set.Icc (-U) U := rfl

@[simp, grind =]
theorem mem_truncatedHyperbolaPos_iff (c kH U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ truncatedHyperbolaPos c kH U ↔
      ∃ t ∈ Set.Icc (-U) U, focalHyperbolaPosParam c kH t = x := Iff.rfl

/-- Symmetrized truncated equal-atom component `E^T_{m₁, m₂}`
(`\eqref{eqn:majorizer_truncated_elements}`): uses the pair ordered with `y m_hi ≥ y m_lo` as in
Lemma `lemma:rotated_translated_set` so `k_H = y m_hi - y m_lo ≥ 0`. -/
noncomputable def truncatedEqualAtomSet {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (m₁ m₂ : Fin M) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let mHi := if y m₂ ≤ y m₁ then m₁ else m₂
  let mLo := if y m₂ ≤ y m₁ then m₂ else m₁
  let c := pairSemiFocus (a mHi) (a mLo)
  let kE := pairEllipseSum (y mHi) (y mLo)
  let kH := pairHyperDiff (y mHi) (y mLo)
  let U := hyperbolaTruncBound L hL a y xHat mHi mLo
  (pairRigidMotion (a mHi) (a mLo)) ''
    (if 2 * c < kH then focalEllipse c kE
    else if kE < 2 * c then truncatedHyperbolaPos c kH U
    else focalEllipse c kE ∪ truncatedHyperbolaPos c kH U)

/-- Truncated majorizer `\Phi^T` (`\eqref{eqn:majorizer_truncated}`) in `ℝ^2` parameterized by a
reference point `xHat`. -/
noncomputable def truncatedRangeMajorizer {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ m : Fin M, ({a m} ∪ {x | ‖x - a m‖ = y m})) ∪
    (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂),
      truncatedEqualAtomSet L hL a y xHat m₁ m₂)

/-- Definitional unfolding of `truncatedRangeMajorizer`. -/
theorem truncatedRangeMajorizer_def {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) :
    truncatedRangeMajorizer L hL a y xHat =
      (⋃ m : Fin M, ({a m} ∪ {x | ‖x - a m‖ = y m})) ∪
        (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂),
          truncatedEqualAtomSet L hL a y xHat m₁ m₂) := rfl

private lemma equalAtomSet_comm {D : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin D)) (y₁ y₂ : ℝ) :
    equalAtomSet a₁ a₂ y₁ y₂ = equalAtomSet a₂ a₁ y₂ y₁ := by
  ext x
  simp only [mem_equalAtomSet_iff, eq_comm]

private lemma mem_truncatedEqualAtomSet_of_ordered {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ)
    (xHat xStar : EuclideanSpace ℝ (Fin 2)) (mHi mLo : Fin M)
    (hnorm_le : ‖xStar‖ ≤ rpteNormBound L hL a y xHat)
    (ha_ne : a mHi ≠ a mLo)
    (hord : y mLo ≤ y mHi)
    (hx : xStar ∈ equalAtomSet (a mHi) (a mLo) (y mHi) (y mLo)) :
    let c := pairSemiFocus (a mHi) (a mLo)
    let kE := pairEllipseSum (y mHi) (y mLo)
    let kH := pairHyperDiff (y mHi) (y mLo)
    let U := hyperbolaTruncBound L hL a y xHat mHi mLo
    xStar ∈ (pairRigidMotion (a mHi) (a mLo)) ''
      (if 2 * c < kH then focalEllipse c kE
      else if kE < 2 * c then truncatedHyperbolaPos c kH U
      else focalEllipse c kE ∪ truncatedHyperbolaPos c kH U) := by
  intro c kE kH U
  have hc_pos : 0 < c := pairSemiFocus_pos_of_ne ha_ne
  have hkH_nn : 0 ≤ kH := sub_nonneg.mpr hord
  rw [equalAtomSet_eq_rigidMotion_focalConic (a mHi) (a mLo) (y mHi) (y mLo)] at hx
  rcases hx with ⟨phi, hphi_mem, rfl⟩
  refine ⟨phi, ?_, rfl⟩
  have htrunc_hyp : phi ∈ focalHyperbolaPos c kH → phi ∈ truncatedHyperbolaPos c kH U := by
    intro hH
    have h2c_ge : kH ≤ 2 * c := by
      by_contra hlt
      rw [not_le] at hlt
      rw [focalHyperbolaPos_eq_empty_of_lt hc_pos.le hlt] at hH
      exact hH
    rw [focalHyperbolaPos_eq_range hc_pos hkH_nn h2c_ge] at hH
    rcases hH with ⟨tStar, rfl⟩
    have hR : ‖focalHyperbolaPosParam c kH tStar‖ ≤
        rpteNormBound L hL a y xHat + c + ‖a mLo‖ := by
      let g := pairRigidMotion (a mHi) (a mLo)
      have htri : ‖focalHyperbolaPosParam c kH tStar‖ ≤
          ‖g (focalHyperbolaPosParam c kH tStar)‖ + ‖pairMidpoint (a mHi) (a mLo)‖ := by
        have hnorm_g : ‖focalHyperbolaPosParam c kH tStar‖ =
            ‖g (focalHyperbolaPosParam c kH tStar) - pairMidpoint (a mHi) (a mLo)‖ := by
          change ‖focalHyperbolaPosParam c kH tStar‖ =
            ‖pairRigidMotion (a mHi) (a mLo) (focalHyperbolaPosParam c kH tStar) -
              pairMidpoint (a mHi) (a mLo)‖
          rw [pairRigidMotion_apply, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
        rw [hnorm_g]
        exact norm_sub_le _ _
      have hmid_bound : ‖pairMidpoint (a mHi) (a mLo)‖ ≤ c + ‖a mLo‖ := by
        have hsub : pairMidpoint (a mHi) (a mLo) =
            a mLo - (a mLo - pairMidpoint (a mHi) (a mLo)) := (sub_sub_cancel _ _).symm
        calc
          ‖pairMidpoint (a mHi) (a mLo)‖
              = ‖a mLo - (a mLo - pairMidpoint (a mHi) (a mLo))‖ := congrArg norm hsub
          _ ≤ ‖a mLo‖ + ‖a mLo - pairMidpoint (a mHi) (a mLo)‖ := norm_sub_le _ _
          _ = c + ‖a mLo‖ := by
            rw [norm_right_sub_pairMidpoint (a mHi) (a mLo), add_comm]
      linarith
    have ht_le := abs_le_arcosh_of_norm_focalHyperbolaPosParam_le hc_pos hkH_nn h2c_ge hR
    rw [mem_truncatedHyperbolaPos_iff]
    exact ⟨tStar, abs_le.mp ht_le, rfl⟩
  split_ifs at hphi_mem ⊢ with h1 h2
  · exact hphi_mem
  · exact htrunc_hyp hphi_mem
  · rcases hphi_mem with hE | hH
    · exact Or.inl hE
    · exact Or.inr (htrunc_hyp hH)

private lemma mem_truncatedEqualAtomSet_of_mem_equalAtomSet {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) {y : Fin M → ℝ}
    (xHat xStar : EuclideanSpace ℝ (Fin 2)) {m₁ m₂ : Fin M}
    (hnorm_le : ‖xStar‖ ≤ rpteNormBound L hL a y xHat)
    (ha_ne : a m₁ ≠ a m₂)
    (hx : xStar ∈ equalAtomSet (a m₁) (a m₂) (y m₁) (y m₂)) :
    xStar ∈ truncatedEqualAtomSet L hL a y xHat m₁ m₂ := by
  dsimp only [truncatedEqualAtomSet]
  by_cases hord : y m₂ ≤ y m₁
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hord h]
    exact mem_truncatedEqualAtomSet_of_ordered L hL a y xHat xStar m₁ m₂ hnorm_le ha_ne hord hx
  · have hord' : y m₁ ≤ y m₂ := le_of_not_ge hord
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hord]
    rw [equalAtomSet_comm] at hx
    exact mem_truncatedEqualAtomSet_of_ordered L hL a y xHat xStar m₂ m₁ hnorm_le ha_ne.symm
      hord' hx

/-- **Truncated Majorization Lemma** (`lemma:cheap_bounds`):
assuming distinct anchor locations `Pairwise (fun i j ↦ a i ≠ a j)`, for any reference point
`xHat`, every global minimizer of `rpteObjective L hL a y` lies in the bounded, sample-friendly
truncated majorizer `truncatedRangeMajorizer L hL a y xHat`. -/
theorem rpteMinimizers_subset_truncatedRangeMajorizer {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    {a : Fin M → EuclideanSpace ℝ (Fin 2)} (ha : Pairwise fun i j ↦ a i ≠ a j)
    (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) :
    rpteMinimizers L hL a y ⊆ truncatedRangeMajorizer L hL a y xHat := by
  intro xStar hxStar
  have hx_range : xStar ∈ rangeMajorizer a y := rpteMinimizers_subset_rangeMajorizer L hL a y hxStar
  have hnorm_le : ‖xStar‖ ≤ rpteNormBound L hL a y xHat :=
    norm_le_rpteNormBound L hL a y xHat xStar hxStar
  rw [mem_rangeMajorizer_iff] at hx_range
  rw [truncatedRangeMajorizer_def, Set.mem_union]
  rcases hx_range with ⟨m, hm⟩ | ⟨m₁, m₂, hlt, heq⟩
  · left
    exact Set.mem_iUnion.mpr ⟨m, by simpa [Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] using hm⟩
  · right
    refine Set.mem_iUnion.mpr ⟨m₁, Set.mem_iUnion.mpr ⟨m₂, Set.mem_iUnion.mpr ⟨hlt, ?_⟩⟩⟩
    exact mem_truncatedEqualAtomSet_of_mem_equalAtomSet L hL a xHat xStar hnorm_le (ha hlt.ne) heq

end TruncatedMajorizer

/-! ### Algorithm `alg:RPTE`: Finite Grid Discretization `Φ^T_D` and RPTE Estimator -/

section AlgorithmRPTE

/-- Uniform angle grid point `θ_g = 2 * π * g / (G - 1)` on `[0, 2 * π]` in Algorithm `alg:RPTE`.
-/
noncomputable def rpteGridAngle (G : ℕ) (g : Fin G) : ℝ :=
  2 * π * (g : ℝ) / ((G : ℝ) - 1)

/-- Uniform hyperbolic parameter grid point `t_g = -U + 2 * U * g / (G - 1)` on `[-U, U]` in
Algorithm `alg:RPTE`. -/
noncomputable def rpteGridHyperParam (U : ℝ) (G : ℕ) (g : Fin G) : ℝ :=
  -U + 2 * U * (g : ℝ) / ((G : ℝ) - 1)

private lemma rpteGridAngle_mem_Icc {G : ℕ} (hG : 2 ≤ G) (g : Fin G) :
    rpteGridAngle G g ∈ Set.Icc 0 (2 * π) := by
  have hG1 : (0 : ℝ) < (G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hg_le : (g : ℝ) ≤ (G : ℝ) - 1 := by
    have hlt : (g : ℕ) + 1 ≤ G := g.isLt
    have hcast : ((g : ℕ) : ℝ) + 1 ≤ (G : ℝ) := by exact_mod_cast hlt
    linarith
  rw [rpteGridAngle, Set.mem_Icc]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) hg_nn) hG1.le
  · rw [div_le_iff₀ hG1]
    exact mul_le_mul_of_nonneg_left hg_le (by positivity)

private lemma rpteGridHyperParam_mem_Icc {U : ℝ} (hU : 0 ≤ U) {G : ℕ} (hG : 2 ≤ G) (g : Fin G) :
    rpteGridHyperParam U G g ∈ Set.Icc (-U) U := by
  have hG1 : (0 : ℝ) < (G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hg_le : (g : ℝ) ≤ (G : ℝ) - 1 := by
    have hlt : (g : ℕ) + 1 ≤ G := g.isLt
    have hcast : ((g : ℕ) : ℝ) + 1 ≤ (G : ℝ) := by exact_mod_cast hlt
    linarith
  rw [rpteGridHyperParam, Set.mem_Icc]
  constructor
  · have hterm : 0 ≤ 2 * U * (g : ℝ) / ((G : ℝ) - 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU) hg_nn) hG1.le
    linarith
  · have hdiv : (g : ℝ) / ((G : ℝ) - 1) ≤ 1 := (div_le_one hG1).mpr hg_le
    have hterm : 2 * U * (g : ℝ) / ((G : ℝ) - 1) ≤ 2 * U := by
      rw [mul_div_assoc]
      calc
        2 * U * ((g : ℝ) / ((G : ℝ) - 1)) ≤ 2 * U * 1 :=
          mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = 2 * U := mul_one _
    linarith

/-- Finite candidate list/finset `\Phi^T_D` discretizing `truncatedRangeMajorizer` on `G` grid
points per curve (Algorithm `alg:RPTE`, Steps 2–3). Includes all anchor points `a m`, discretized
circles `a m + y m (cos θ_g, sin θ_g)`, and discretized ellipses/truncated half-hyperbolas for
every ordered pair `m₁ < m₂`. -/
noncomputable def rpteDiscreteMajorizer {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (G : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let anchors := Finset.univ.image a
  let circles := Finset.univ.biUnion fun m : Fin M ↦
    Finset.univ.image fun g : Fin G ↦
      a m + WithLp.toLp 2 ![y m * Real.cos (rpteGridAngle G g),
        y m * Real.sin (rpteGridAngle G g)]
  let conics := (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2).biUnion fun p ↦
    let m₁ := p.1
    let m₂ := p.2
    let mHi := if y m₂ ≤ y m₁ then m₁ else m₂
    let mLo := if y m₂ ≤ y m₁ then m₂ else m₁
    let c := pairSemiFocus (a mHi) (a mLo)
    let kE := pairEllipseSum (y mHi) (y mLo)
    let kH := pairHyperDiff (y mHi) (y mLo)
    let U := hyperbolaTruncBound L hL a y xHat mHi mLo
    let R := pairRigidMotion (a mHi) (a mLo)
    let ell := Finset.univ.image fun g : Fin G ↦ R (focalEllipseParam c kE (rpteGridAngle G g))
    let hyp := Finset.univ.image fun g : Fin G ↦
      R (focalHyperbolaPosParam c kH (rpteGridHyperParam U G g))
    if 2 * c < kH then ell else if kE < 2 * c then hyp else ell ∪ hyp
  exact anchors ∪ circles ∪ conics

/-- `rpteDiscreteMajorizer` is always nonempty when `M ≥ 1` (`[NeZero M]`). -/
theorem rpteDiscreteMajorizer_nonempty {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (G : ℕ) :
    (rpteDiscreteMajorizer L hL a y xHat G).Nonempty := by
  classical
  let m0 : Fin M := Fin.mk 0 (NeZero.pos M)
  refine ⟨a m0, ?_⟩
  simp only [rpteDiscreteMajorizer, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact Or.inl (Or.inl ⟨m0, rfl⟩)

/-- Every grid candidate in `rpteDiscreteMajorizer` lies in the continuous truncated majorizer
`truncatedRangeMajorizer` when `G ≥ 2`, `0 ≤ y m` for all `m`, and anchors are pairwise distinct.
-/
theorem coe_rpteDiscreteMajorizer_subset {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    {a : Fin M → EuclideanSpace ℝ (Fin 2)} (ha : Pairwise fun i j ↦ a i ≠ a j)
    {y : Fin M → ℝ} (hy : ∀ m, 0 ≤ y m) (xHat : EuclideanSpace ℝ (Fin 2))
    {G : ℕ} (hG : 2 ≤ G) :
    (rpteDiscreteMajorizer L hL a y xHat G : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      truncatedRangeMajorizer L hL a y xHat := by
  classical
  intro x hx
  simp only [Finset.mem_coe, rpteDiscreteMajorizer, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter] at hx
  rw [truncatedRangeMajorizer_def, Set.mem_union]
  rcases hx with (⟨m, rfl⟩ | ⟨m, g, rfl⟩) | ⟨⟨m₁, m₂⟩, hlt, hx_conic⟩
  · left
    exact Set.mem_iUnion.mpr ⟨m, Or.inl rfl⟩
  · left
    refine Set.mem_iUnion.mpr ⟨m, Or.inr ?_⟩
    change a m + WithLp.toLp 2 ![y m * Real.cos (rpteGridAngle G g),
      y m * Real.sin (rpteGridAngle G g)] ∈ {x | ‖x - a m‖ = y m}
    rw [nonDiffSphere_eq_circleParam (a m) (hy m)]
    exact ⟨rpteGridAngle G g, rpteGridAngle_mem_Icc hG g, rfl⟩
  · right
    refine Set.mem_iUnion.mpr ⟨m₁, Set.mem_iUnion.mpr ⟨m₂, Set.mem_iUnion.mpr ⟨hlt, ?_⟩⟩⟩
    dsimp only [truncatedEqualAtomSet]
    set mHi := if y m₂ ≤ y m₁ then m₁ else m₂
    set mLo := if y m₂ ≤ y m₁ then m₂ else m₁
    set c := pairSemiFocus (a mHi) (a mLo)
    set kE := pairEllipseSum (y mHi) (y mLo)
    set kH := pairHyperDiff (y mHi) (y mLo)
    set U := hyperbolaTruncBound L hL a y xHat mHi mLo
    have hm_ne : mHi ≠ mLo := by
      by_cases hord : y m₂ ≤ y m₁
      · simp only [mHi, mLo, ite_eq_left_iff.mpr fun h ↦ absurd hord h]
        exact hlt.ne
      · simp only [mHi, mLo, ite_eq_right_iff.mpr fun h ↦ absurd h hord]
        exact hlt.ne.symm
    have hc_pos : 0 < c := pairSemiFocus_pos_of_ne (ha hm_ne)
    have hB_nn : 0 ≤ rpteNormBound L hL a y xHat := rpteNormBound_nonneg L hL a y xHat
    have hkH_nn : 0 ≤ kH := by
      change 0 ≤ pairHyperDiff (y mHi) (y mLo)
      rw [pairHyperDiff_def]
      by_cases hord : y m₂ ≤ y m₁
      · simp only [mHi, mLo, ite_eq_left_iff.mpr fun h ↦ absurd hord h]; linarith
      · simp only [mHi, mLo, ite_eq_right_iff.mpr fun h ↦ absurd h hord]
        linarith [le_of_not_ge hord]
    have hU_nn : 0 ≤ U := by
      dsimp only [U, hyperbolaTruncBound]
      have hkH_le_B : kH ≤ rpteNormBound L hL a y xHat := by
        have hobj : 0 ≤ rpteObjective L hL a y xHat := by
          rw [rpteObjective_def]
          rcases percentile_mem_range L hL
            (fun m ↦ rangeDeviationLoss (a m) (y m) xHat) with ⟨m₀, hm₀⟩
          dsimp only at hm₀
          rw [← hm₀, rangeDeviationLoss_apply]
          exact abs_nonneg _
        have hsup : ‖a mHi‖ + y mHi ≤
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖a j‖ + y j) :=
          Finset.le_sup' (fun j ↦ ‖a j‖ + y j) (Finset.mem_univ mHi)
        have hy_lo : 0 ≤ y mLo := hy mLo
        have ha_nn : 0 ≤ ‖a mHi‖ := norm_nonneg _
        have hkH_eq : kH = y mHi - y mLo := pairHyperDiff_def (y mHi) (y mLo)
        rw [hkH_eq, rpteNormBound_def]
        linarith
      have hnum : c ^ 2 ≤ (rpteNormBound L hL a y xHat + c + ‖a mLo‖) ^ 2 +
          (c ^ 2 - kH ^ 2 / 4) := by
        have hsq_le : kH ^ 2 ≤ (rpteNormBound L hL a y xHat) ^ 2 := by nlinarith
        have ha_nn : 0 ≤ ‖a mLo‖ := norm_nonneg _
        nlinarith
      have hone_le_sq : 1 ≤ ((rpteNormBound L hL a y xHat + c + ‖a mLo‖) ^ 2 +
          (c ^ 2 - kH ^ 2 / 4)) / c ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hc_pos)]
        exact hnum
      have hone_le_u : 1 ≤ hyperbolaTruncRatio L hL a y xHat mHi mLo := by
        dsimp only [hyperbolaTruncRatio]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hone_le_sq
      exact Real.arcosh_nonneg hone_le_u
    split_ifs at hx_conic ⊢ with h1 h2
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx_conic
      rcases hx_conic with ⟨g, rfl⟩
      by_cases hck : 2 * c ≤ kE
      · refine ⟨focalEllipseParam c kE (rpteGridAngle G g), ?_, rfl⟩
        exact focalEllipseParam_mem_focalEllipse hc_pos.le hck _
      · exfalso
        have hkH_le_kE : kH ≤ kE := by
          have : 0 ≤ y mLo := hy mLo
          have hkH_eq : kH = y mHi - y mLo := pairHyperDiff_def (y mHi) (y mLo)
          have hkE_eq : kE = y mHi + y mLo := pairEllipseSum_def (y mHi) (y mLo)
          linarith
        linarith
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx_conic
      rcases hx_conic with ⟨g, rfl⟩
      refine ⟨focalHyperbolaPosParam c kH (rpteGridHyperParam U G g), ?_, rfl⟩
      exact ⟨rpteGridHyperParam U G g, rpteGridHyperParam_mem_Icc hU_nn hG g, rfl⟩
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx_conic
      rcases hx_conic with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · refine ⟨focalEllipseParam c kE (rpteGridAngle G g), Or.inl ?_, rfl⟩
        exact focalEllipseParam_mem_focalEllipse hc_pos.le (le_of_not_gt h2) _
      · refine ⟨focalHyperbolaPosParam c kH (rpteGridHyperParam U G g), Or.inr ?_, rfl⟩
        exact ⟨rpteGridHyperParam U G g, rpteGridHyperParam_mem_Icc hU_nn hG g, rfl⟩

/-- **RPTE Estimator** (Algorithm `alg:RPTE`, Step 4): selects a grid point in
`rpteDiscreteMajorizer L hL a y xHat G` minimizing `rpteObjective L hL a y`. -/
noncomputable def rpteGridEstimator {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (G : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (Finset.exists_min_image (rpteDiscreteMajorizer L hL a y xHat G) (rpteObjective L hL a y)
    (rpteDiscreteMajorizer_nonempty L hL a y xHat G)).choose

/-- `rpteGridEstimator` belongs to the discrete majorizer `Φ^T_D`. -/
theorem rpteGridEstimator_mem_discreteMajorizer {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (G : ℕ) :
    rpteGridEstimator L hL a y xHat G ∈ rpteDiscreteMajorizer L hL a y xHat G :=
  (Finset.exists_min_image (rpteDiscreteMajorizer L hL a y xHat G) (rpteObjective L hL a y)
    (rpteDiscreteMajorizer_nonempty L hL a y xHat G)).choose_spec.1

/-- `rpteGridEstimator` minimizes `rpteObjective` over all candidate points in `Φ^T_D`. -/
theorem rpteGridEstimator_isMinOn {M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (y : Fin M → ℝ) (xHat : EuclideanSpace ℝ (Fin 2))
    (G : ℕ) :
    IsMinOn (rpteObjective L hL a y)
      (rpteDiscreteMajorizer L hL a y xHat G : Set (EuclideanSpace ℝ (Fin 2)))
      (rpteGridEstimator L hL a y xHat G) :=
  (Finset.exists_min_image (rpteDiscreteMajorizer L hL a y xHat G) (rpteObjective L hL a y)
    (rpteDiscreteMajorizer_nonempty L hL a y xHat G)).choose_spec.2

end AlgorithmRPTE

/-! ### Non-Degenerate Intended-Domain Witness & Boundary Edge-Case Counterexamples -/

section WitnessesAndCounterexamples

/-- Non-vacuity witness on a genuine non-degenerate 2D range localization instance (`D = 2`,
`M = 5` non-collinear anchors, `L = 1` outlier with range vector `y = ![3, 4, 5, 4, 10]` for true
target `(3, 4)`): the global minimum value of `rpteObjective` is `0`, achieved at `(3, 4)`, and
`(3, 4)` belongs to both `rangeMajorizer` and `truncatedRangeMajorizer`. -/
theorem rpte_nondegenerate_2d_witness :
    let a : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(0 : ℝ), 4],
        WithLp.toLp 2 ![3, 0],
        WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![3, 8],
        WithLp.toLp 2 ![1, 1]]
    let y : Fin 5 → ℝ := ![3, 4, 5, 4, 10]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
    Pairwise (fun i j ↦ a i ≠ a j) ∧
    (∀ m, 0 ≤ y m) ∧
    rpteObjective 1 (by decide : 1 < 5) a y xStar = 0 ∧
    xStar ∈ rpteMinimizers 1 (by decide : 1 < 5) a y ∧
    xStar ∈ truncatedRangeMajorizer 1 (by decide : 1 < 5) a y 0 := by
  intro a y xStar
  have ha : Pairwise (fun i j ↦ a i ≠ a j) := by
    intro i j hij h
    have hxy : a i 0 = a j 0 ∧ a i 1 = a j 1 :=
      ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [a] at hxy
  have hy : ∀ m, 0 ≤ y m := by
    intro m; fin_cases m <;> norm_num [y]
  have hval : ∀ m : Fin 5, rangeDeviationLoss (a m) (y m) xStar = ![0, 0, 0, 0, 10 - √13] m := by
    intro m
    fin_cases m
    · have hnorm : ‖xStar - a 0‖ = 3 := by
        have hsq : ‖xStar - a 0‖ ^ 2 = 3 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, xStar, Fin.sum_univ_two]
        nlinarith [norm_nonneg (xStar - a 0)]
      change |y 0 - ‖xStar - a 0‖| = 0
      rw [hnorm]; norm_num [y]
    · have hnorm : ‖xStar - a 1‖ = 4 := by
        have hsq : ‖xStar - a 1‖ ^ 2 = 4 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, xStar, Fin.sum_univ_two]
        nlinarith [norm_nonneg (xStar - a 1)]
      change |y 1 - ‖xStar - a 1‖| = 0
      rw [hnorm]; norm_num [y]
    · have hnorm : ‖xStar - a 2‖ = 5 := by
        have hsq : ‖xStar - a 2‖ ^ 2 = 5 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, xStar, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (xStar - a 2)]
      change |y 2 - ‖xStar - a 2‖| = 0
      rw [hnorm]; norm_num [y]
    · have hnorm : ‖xStar - a 3‖ = 4 := by
        have hsq : ‖xStar - a 3‖ ^ 2 = 4 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, xStar, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (xStar - a 3)]
      change |y 3 - ‖xStar - a 3‖| = 0
      rw [hnorm]; norm_num [y]
    · have hnorm : ‖xStar - a 4‖ = Real.sqrt 13 := by
        have hsq : ‖xStar - a 4‖ ^ 2 = 13 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, xStar, Fin.sum_univ_two]; norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      change |y 4 - ‖xStar - a 4‖| = 10 - Real.sqrt 13
      rw [hnorm]
      have hpos : 0 ≤ (10 : ℝ) - Real.sqrt 13 := by
        have : Real.sqrt 13 < 4 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have hy4 : y 4 = 10 := by norm_num [y]
      rw [hy4, abs_of_nonneg hpos]
  have hobj : rpteObjective 1 (by decide : 1 < 5) a y xStar = 0 := by
    rw [rpteObjective_def, funext hval]
    change percentile 1 (by decide : 1 < 5) ![0, 0, 0, 0, 10 - √13] =
      (![0, 0, 0, 0, 10 - √13] : Fin 5 → ℝ) 0
    rw [percentile_eq_iff_exists_outlierSet]
    refine ⟨{4}, by decide, by decide, ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_singleton] at hj; subst hj
      have : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      change 0 ≤ 10 - Real.sqrt 13
      linarith
    · intro j hj
      fin_cases j <;> simp_all
  have hmin : xStar ∈ rpteMinimizers 1 (by decide : 1 < 5) a y := by
    rw [mem_rpteMinimizers_iff, hobj]
    intro x'
    rw [rpteObjective_def]
    rcases percentile_mem_range 1 (by decide : 1 < 5) (fun m ↦ rangeDeviationLoss (a m) (y m) x')
      with ⟨m, hm⟩
    dsimp only at hm
    rw [← hm, rangeDeviationLoss_apply]
    exact abs_nonneg _
  exact ⟨ha, hy, hobj, hmin,
    rpteMinimizers_subset_truncatedRangeMajorizer 1 (by decide : 1 < 5) ha y 0 hmin⟩

/-- Counterexample showing that `\eqref{eqn:circle_parametrization}` requires `0 ≤ y`:
for `a = 0` and `y = -1`, the left-hand side `{x | ‖x - a‖ = y}` is empty while the circle
parametrization image contains `(-1, 0)`. -/
theorem negative_range_circle_param_mismatch :
    let a : EuclideanSpace ℝ (Fin 2) := 0
    let y : ℝ := -1
    {x : EuclideanSpace ℝ (Fin 2) | ‖x - a‖ = y} = ∅ ∧
    ((fun θ : ℝ ↦ a + WithLp.toLp 2 ![y * Real.cos θ, y * Real.sin θ]) ''
      Set.Icc 0 (2 * π)).Nonempty := by
  intro a y
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hnn : 0 ≤ ‖x - a‖ := norm_nonneg _
    linarith
  · exact ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩⟩

/-- Counterexample showing that `lemma:rotated_translated_set`, `lemma:trigonometric_hyperbolic`,
and `lemma:cheap_bounds` require distinct anchors `a m₁ ≠ a m₂` (`c > 0`): when `a₁ = a₂ = 0`
(`c = 0`) and `y₁ = y₂ = 1` (`k_H = 0`), `equalAtomSet a₁ a₂ y₁ y₂ = Set.univ` (unbounded),
while `focalHyperbolaPosParam 0 0 t = 0` for all `t` (`Set.range (focalHyperbolaPosParam 0 0) = {0}`
whereas `focalHyperbolaPos 0 0 = Set.univ`), and the denominator `c ^ 2` in `Û` is `0`. -/
theorem coincident_anchor_hyperbola_counterexample :
    let a₁ : EuclideanSpace ℝ (Fin 2) := 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := 0
    let y₁ : ℝ := 1
    let y₂ : ℝ := 1
    pairSemiFocus a₁ a₂ = 0 ∧
    equalAtomSet a₁ a₂ y₁ y₂ = Set.univ ∧
    focalHyperbolaPos 0 0 = Set.univ ∧
    Set.range (focalHyperbolaPosParam 0 0) = {0} := by
  intro a₁ a₂ y₁ y₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairSemiFocus_eq_half_dist]
    simp [a₁, a₂]
  · ext x
    rw [mem_equalAtomSet_iff]
    simp [a₁, a₂, y₁, y₂]
  · ext x
    rw [mem_focalHyperbolaPos_iff]
    simp only [Set.mem_univ, iff_true, sub_eq_zero]
    congr 1
    ext i; fin_cases i <;> simp
  · have h00 : ∀ t : ℝ, focalHyperbolaPosParam 0 0 t = 0 := by
      intro t
      have h0 : focalHyperbolaPosParam 0 0 t 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
        rw [focalHyperbolaPosParam_zero]; simp
      have h1 : focalHyperbolaPosParam 0 0 t 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [focalHyperbolaPosParam_one]; simp
      ext i; fin_cases i
      · exact h0
      · exact h1
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact h00 t
    · rintro rfl
      exact ⟨0, h00 0⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2307_00548

