module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14474.OrderConditions
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK
public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticPartitionedRK.StageOrder
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Linear Stability Functions and Stability Regions: Classical and Two-Stage Schemes

Formalization of the classical and two-stage RBF parts of Section 5 of
`IJCMmanuscript.tex` (`arXiv:2507.14474v2`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): classical explicit RK2, RK3 (including
arbitrary three-stage explicit order-3 tableaus), and RK4 (reusing canonical
`rk4ClassicalTableau` from
`PaperLib.NumericalAnalysis.TimeIntegration.SymplecticPartitionedRK.StageOrder`,
identified with `Dahlquist.expTaylorPoly`), together with complex `ℂ → ℂ` linear stability
functions, `Dahlquist.stabilityRegion` bounds, complex Maclaurin $\mathcal{O}(\|z\|^5)$
expansions, real-axis stability intervals, and off-axis / imaginary-axis stability counterexamples
for two-stage MQ-RK2 and IMQ-RK2 (Figures 1(a) and 1(b)).

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 5,
  lines 995–1076 and Figures 1(a)–(b)).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Section 5: Classical RK2, RK3, and RK4 Stability Polynomials & Stability Regions -/

section ClassicalStability

/-- Linear stability polynomial `R(z) = 1 + z + z ^ 2 / 2` for classical explicit RK2. -/
theorem rk2_stabilityFunction (z : ℂ) :
    heunTableau.stabilityFunction z = 1 + z + z ^ 2 / 2 := heunTableau_stabilityFunction z

/-- Identification of `heunTableau.stabilityFunction` with `Dahlquist.expTaylorPoly 2`. -/
theorem rk2_stabilityFunction_eq_expTaylorPoly :
    heunTableau.stabilityFunction = Dahlquist.expTaylorPoly 2 := by
  ext z
  rw [rk2_stabilityFunction, Dahlquist.expTaylorPoly_def]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- Every explicit, node-consistent three-stage Runge–Kutta tableau of order 3 has stability
polynomial `R(z) = 1 + z + z ^ 2 / 2 + z ^ 3 / 6` (`IJCMmanuscript.tex` line 1001). -/
theorem explicit_rk3_stabilityFunction {T : ButcherTableau 3}
    (hexp : T.IsExplicit) (hnc : T.IsNodeConsistent) (hord : T.IsOrderThree) (z : ℂ) :
    T.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have ha := ButcherTableau.isExplicit_iff.mp hexp
  have ha00 := ha 0 0 le_rfl; have ha01 := ha 0 1 (by decide); have ha02 := ha 0 2 (by decide)
  have ha11 := ha 1 1 le_rfl; have ha12 := ha 1 2 (by decide); have ha22 := ha 2 2 le_rfl
  have hc := ButcherTableau.isNodeConsistent_iff.mp hnc
  have hc0 : T.nodes 0 = 0 := by simpa [Fin.sum_univ_three, ha00, ha01, ha02] using hc 0
  have hc1 : T.nodes 1 = T.matrix 1 0 := by simpa [Fin.sum_univ_three, ha11, ha12] using hc 1
  have hc2 : T.nodes 2 = T.matrix 2 0 + T.matrix 2 1 := by
    simpa [Fin.sum_univ_three, ha22] using hc 2
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff] at hord
  rcases hord with ⟨⟨hb_sum, hbc_sum⟩, _, hbac_sum⟩
  simp only [Fin.sum_univ_three, hc0, hc1, hc2, ha01, ha02, ha11, ha12, ha22,
    mul_zero, zero_mul, add_zero, zero_add] at hb_sum hbc_sum hbac_sum
  have hb_c : (T.weights 0 : ℂ) + T.weights 1 + T.weights 2 = 1 := by exact_mod_cast hb_sum
  have hbc_c : (T.weights 1 : ℂ) * T.matrix 1 0 +
      T.weights 2 * (T.matrix 2 0 + T.matrix 2 1) = 1 / 2 := by
    simpa using congrArg Complex.ofReal hbc_sum
  have hbac_c : (T.weights 2 : ℂ) * T.matrix 2 1 * T.matrix 1 0 = 1 / 6 := by
    simpa [mul_assoc] using congrArg Complex.ofReal hbac_sum
  have hdet : (T.stabilityPencil z).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [ButcherTableau.stabilityPencil_apply, ha00, ha01, ha02, ha11, ha12, ha22]
  rw [T.stabilityFunction_eq_det_div (by rw [hdet]; exact one_ne_zero), hdet, div_one,
    Matrix.det_fin_three]
  simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply,
    ha00, ha01, ha02, ha11, ha12, ha22]
  linear_combination z * hb_c + z ^ 2 * hbc_c + z ^ 3 * hbac_c

/-- Linear stability polynomial `1 + z + z ^ 2 / 2 + z ^ 3 / 6` for classical RK3. -/
theorem rk3_stabilityFunction (z : ℂ) :
    rk3ClassicalTableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 :=
  explicit_rk3_stabilityFunction
    (by rw [rk3ClassicalTableau_def]; exact classicalRK3Tableau_isExplicit _ _ _ _ _ _ _ _)
    rk3ClassicalTableau_isOrderThree.1 rk3ClassicalTableau_isOrderThree.2 z

/-- Identification of `rk3ClassicalTableau.stabilityFunction` with `Dahlquist.expTaylorPoly 3`. -/
theorem rk3_stabilityFunction_eq_expTaylorPoly :
    rk3ClassicalTableau.stabilityFunction = Dahlquist.expTaylorPoly 3 := by
  ext z
  rw [rk3_stabilityFunction, Dahlquist.expTaylorPoly_def]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- Linear stability polynomial `1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24` for classical RK4. -/
theorem rk4_stabilityFunction (z : ℂ) :
    rk4ClassicalTableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  have hdet : (rk4ClassicalTableau.stabilityPencil z).det = 1 := by
    rw [Matrix.det_fin_four]; simp [ButcherTableau.stabilityPencil_apply]
  rw [rk4ClassicalTableau.stabilityFunction_eq_det_div (by rw [hdet]; exact one_ne_zero), hdet,
    div_one, Matrix.det_fin_four]
  simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply]; ring

/-- Identification of `rk4ClassicalTableau.stabilityFunction` with `Dahlquist.expTaylorPoly 4`. -/
theorem rk4_stabilityFunction_eq_expTaylorPoly :
    rk4ClassicalTableau.stabilityFunction = Dahlquist.expTaylorPoly 4 := by
  ext z
  rw [rk4_stabilityFunction, Dahlquist.expTaylorPoly_def]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- Boundedness and non-$A$-stability of the `Dahlquist.stabilityRegion` for classical RK2, RK3,
and RK4 via `Dahlquist.expTaylorPoly`. -/
theorem classicalRK_stabilityRegion_bounded_and_not_AStable :
    Bornology.IsBounded (Dahlquist.stabilityRegion heunTableau.stabilityFunction) ∧
    Bornology.IsBounded (Dahlquist.stabilityRegion rk3ClassicalTableau.stabilityFunction) ∧
    Bornology.IsBounded (Dahlquist.stabilityRegion rk4ClassicalTableau.stabilityFunction) ∧
    ¬ Dahlquist.IsAStableAmplification heunTableau.stabilityFunction ∧
    ¬ Dahlquist.IsAStableAmplification rk3ClassicalTableau.stabilityFunction ∧
    ¬ Dahlquist.IsAStableAmplification rk4ClassicalTableau.stabilityFunction := by
  rw [rk2_stabilityFunction_eq_expTaylorPoly, rk3_stabilityFunction_eq_expTaylorPoly,
    rk4_stabilityFunction_eq_expTaylorPoly]
  exact ⟨Dahlquist.isBounded_stabilityRegion_expTaylorPoly (by decide),
    Dahlquist.isBounded_stabilityRegion_expTaylorPoly (by decide),
    Dahlquist.isBounded_stabilityRegion_expTaylorPoly (by decide),
    Dahlquist.not_isAStableAmplification_expTaylorPoly (by decide),
    Dahlquist.not_isAStableAmplification_expTaylorPoly (by decide),
    Dahlquist.not_isAStableAmplification_expTaylorPoly (by decide)⟩

/-- Exact real stability interval of classical RK2 in `Dahlquist.stabilityRegion`. -/
theorem rk2_real_stability_interval (z : ℝ) :
    (z : ℂ) ∈ Dahlquist.stabilityRegion heunTableau.stabilityFunction ↔ -2 ≤ z ∧ z ≤ 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, rk2_stabilityFunction,
    show (1 : ℂ) + z + (z : ℂ) ^ 2 / 2 = ((1 + z + z ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  refine ⟨fun ⟨_, hhi⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ⟨by nlinarith [sq_nonneg (z + 1)], by nlinarith⟩⟩
  exact ⟨by nlinarith [show z * (z + 2) ≤ 0 by linarith],
    by nlinarith [show z * (z + 2) ≤ 0 by linarith]⟩

/-- Classical RK3 is stable across the real interval `[-5 / 2, 0]`, and unstable at `-3`. -/
theorem rk3_real_stability_subset_and_minus_three :
    (∀ z ∈ Set.Icc (-5 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion rk3ClassicalTableau.stabilityFunction) ∧
    (-3 : ℂ) ∉ Dahlquist.stabilityRegion rk3ClassicalTableau.stabilityFunction := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, rk3_stabilityFunction,
      show (1 : ℂ) + z + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 =
        ((1 + z + z ^ 2 / 2 + z ^ 3 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hlo : -1 ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
      have hid : 2 + z + z ^ 2 / 2 + z ^ 3 / 6 =
          1 / 48 + (z + 5 / 2) * ((z + 1 / 4) ^ 2 + 75 / 16) / 6 := by ring
      nlinarith [hz.1, sq_nonneg (z + 1 / 4)]
    have hhi : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ 1 := by
      have hid : 1 + z / 2 + z ^ 2 / 6 = (z + 3 / 2) ^ 2 / 6 + 5 / 8 := by ring
      nlinarith [hz.2, sq_nonneg (z + 3 / 2)]
    exact ⟨hlo, hhi⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, rk3_stabilityFunction]
    norm_num

/-- Classical RK4 is stable across the real interval `[-11 / 4, 0]`, and unstable at `-3`. -/
theorem rk4_real_stability_subset_and_minus_three :
    (∀ z ∈ Set.Icc (-11 / 4 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion rk4ClassicalTableau.stabilityFunction) ∧
    (-3 : ℂ) ∉ Dahlquist.stabilityRegion rk4ClassicalTableau.stabilityFunction := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, rk4_stabilityFunction,
      show (1 : ℂ) + z + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 + (z : ℂ) ^ 4 / 24 =
        ((1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hlo : -1 ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
      have hid : 2 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 =
          (z ^ 2 + 2 * z + 4) ^ 2 / 24 + (z + 4) / 3 := by ring
      linarith [hz.1, sq_nonneg (z ^ 2 + 2 * z + 4)]
    have hhi : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 ≤ 1 := by
      have hcubic : 0 ≤ 1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24 := by
        have hid : 1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24 =
            29 / 1536 + (z + 11 / 4) * ((z + 5 / 8) ^ 2 + 523 / 64) / 24 := by ring
        nlinarith [hz.1, sq_nonneg (z + 5 / 8)]
      nlinarith [hz.2]
    exact ⟨hlo, hhi⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, rk4_stabilityFunction]
    norm_num

end ClassicalStability

/-! ### Section 5: Complex Maclaurin Big-O Helpers (Private) -/

section ComplexMaclaurinHelpers

private lemma norm_complexSqrt_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.sqrt (1 + w)‖ ≤ 2 := by
  have hsq : ‖Complex.sqrt (1 + w)‖ ^ 2 ≤ 4 := by
    rw [← norm_pow, Complex.sq_sqrt]
    exact (norm_add_le 1 w).trans (by norm_num at *; linarith)
  nlinarith [norm_nonneg (Complex.sqrt (1 + w))]

private lemma norm_complexSqrt_one_add_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.sqrt (1 + w) - (1 + w / 2)‖ ≤ ‖w‖ ^ 2 / 3 := by
  set s := Complex.sqrt (1 + w)
  set p := 1 + w / 2
  have hprod : (s - p) * (s + p) = -(w ^ 2 / 4) := by
    have hs2 : s ^ 2 = 1 + w := Complex.sq_sqrt (1 + w)
    dsimp only [p]
    linear_combination hs2
  have hs_re : 0 ≤ s.re := Complex.sqrt_re_nonneg (1 + w)
  have hw_re : -(1 / 2 : ℝ) ≤ w.re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  have hsp_re : 3 / 4 ≤ (s + p).re := by
    rw [Complex.add_re]; dsimp only [p]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hsp_norm : 3 / 4 ≤ ‖s + p‖ :=
    hsp_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (s + p)))
  have hmul : ‖s - p‖ * (3 / 4) ≤ ‖w‖ ^ 2 / 4 := by
    calc ‖s - p‖ * (3 / 4) ≤ ‖s - p‖ * ‖s + p‖ := mul_le_mul_of_nonneg_left hsp_norm (norm_nonneg _)
      _ = ‖-(w ^ 2 / 4)‖ := by rw [← norm_mul, hprod]
      _ = ‖w‖ ^ 2 / 4 := by simp [norm_neg, norm_pow]
  linarith

private lemma norm_inv_complexSqrt_one_add_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖1 / Complex.sqrt (1 + w) - (1 - w / 2)‖ ≤ 2 * ‖w‖ ^ 2 := by
  set s := Complex.sqrt (1 + w)
  set p := 1 + w / 2
  have h1w : 1 / 2 ≤ ‖1 + w‖ := by
    have htr : ‖(1 : ℂ)‖ ≤ ‖1 + w‖ + ‖-w‖ := by
      simpa using norm_add_le (1 + w) (-w)
    rw [norm_one, norm_neg] at htr
    linarith
  have hs_norm : 1 / 2 ≤ ‖s‖ := by
    have hsq : 1 / 2 ≤ ‖s‖ ^ 2 := by
      rw [← norm_pow, Complex.sq_sqrt]; exact h1w
    nlinarith [norm_nonneg s]
  have hs_ne : s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : 1 / s - (1 - w / 2) = (w ^ 2 / 4 + (p - s) * (1 - w / 2)) / s := by
    field_simp [hs_ne]; dsimp only [p]; ring
  have hsp : ‖p - s‖ ≤ ‖w‖ ^ 2 / 3 := by
    rw [norm_sub_rev]; exact norm_complexSqrt_one_add_sub_le hw
  have h1w2 : ‖1 - w / 2‖ ≤ 5 / 4 := by
    calc ‖(1 : ℂ) - w / 2‖ ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ / 2 := by simp
      _ ≤ 5 / 4 := by linarith
  have hnum : ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖ ≤ 2 / 3 * ‖w‖ ^ 2 := by
    calc ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖
        ≤ ‖w ^ 2 / 4‖ + ‖(p - s) * (1 - w / 2)‖ := norm_add_le _ _
      _ ≤ ‖w‖ ^ 2 / 4 + ‖w‖ ^ 2 / 3 * (5 / 4) := by
          rw [norm_div, norm_pow, Complex.norm_ofNat, norm_mul]
          gcongr
      _ = 2 / 3 * ‖w‖ ^ 2 := by ring
  rw [heq, norm_div]
  calc ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖ / ‖s‖
      ≤ (2 / 3 * ‖w‖ ^ 2) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hs_norm
    _ ≤ 2 * ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]

private lemma eventually_norm_mul_sq_le_half (α : ℂ) :
    ∀ᶠ z : ℂ in nhds 0, ‖α * z ^ 2‖ ≤ 1 / 2 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos (by positivity) :
    0 < min 1 (1 / (2 * (‖α‖ + 1))))] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 := hz.le.trans (min_le_left _ _)
  have hsq : ‖z‖ ^ 2 ≤ 1 / (2 * (‖α‖ + 1)) :=
    (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 ≤ ‖z‖).trans (hz.le.trans (min_le_right _ _))
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hsq (by positivity)
    (by positivity)).trans_eq (by field_simp)

private lemma isBigO_complexSqrt_one_add_sq (α : ℂ) :
    (fun z : ℂ ↦ Complex.sqrt (1 + α * z ^ 2) - (1 + α * z ^ 2 / 2))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (‖α‖ ^ 2 / 3) ?_
  filter_upwards [eventually_norm_mul_sq_le_half α] with z hbd
  have hnorm : ‖Complex.sqrt (1 + α * z ^ 2) - (1 + α * z ^ 2 / 2)‖ ≤ ‖α * z ^ 2‖ ^ 2 / 3 :=
    norm_complexSqrt_one_add_sub_le hbd
  rw [norm_mul, norm_pow] at hnorm
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
  exact hnorm.trans_eq (by ring)

private lemma isBigO_inv_complexSqrt_one_add_sq (α : ℂ) :
    (fun z : ℂ ↦ 1 / Complex.sqrt (1 + α * z ^ 2) - (1 - α * z ^ 2 / 2))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (2 * ‖α‖ ^ 2) ?_
  filter_upwards [eventually_norm_mul_sq_le_half α] with z hbd
  have hnorm : ‖1 / Complex.sqrt (1 + α * z ^ 2) - (1 - α * z ^ 2 / 2)‖ ≤
      2 * ‖α * z ^ 2‖ ^ 2 :=
    norm_inv_complexSqrt_one_add_sub_le hbd
  rw [norm_mul, norm_pow] at hnorm
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
  exact hnorm.trans_eq (by ring)

private lemma isBigO_id_mul_of_norm4 {f : ℂ → ℂ} (hf : f =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4) :
    (fun z : ℂ ↦ z * f z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  have hz : (fun z : ℂ ↦ z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  simpa [pow_succ'] using hz.mul hf

private lemma isBigO_cont_mul_complex {g f : ℂ → ℂ} {h : ℂ → ℝ} (hg : Continuous g)
    (hf : f =O[nhds (0 : ℂ)] h) : (fun z ↦ g z * f z) =O[nhds (0 : ℂ)] h := by
  have hg1 : g =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (‖g 0‖ + 1) ?_
    filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g 0) one_pos)] with z hz
    rw [dist_eq_norm] at hz; rw [norm_one, mul_one]
    linarith [norm_add_le (g z - g 0) (g 0), show ‖(g z - g 0) + g 0‖ = ‖g z‖ by ring_nf]
  simpa using hg1.mul hf

end ComplexMaclaurinHelpers

/-! ### Section 5: Two-Stage MQ-RBF and IMQ-RBF Complex Stability Functions -/

section TwoStageRBFStability

/-- Printed fourth-order stability polynomial `1 + z + z^2/2 + z^3/6 + z^4/9` for MQ-RK2. -/
noncomputable def mqRK2StabilityPoly (z : ℂ) : ℂ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9
/-- Evaluation formula for `mqRK2StabilityPoly`. -/
@[grind =] lemma mqRK2StabilityPoly_apply (z : ℂ) :
    mqRK2StabilityPoly z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9 := by
  rw [mqRK2StabilityPoly]
/-- Real-axis value of `mqRK2StabilityPoly`. -/
lemma mqRK2StabilityPoly_ofReal (z : ℝ) :
    mqRK2StabilityPoly (z : ℂ) = ((1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9 : ℝ) : ℂ) := by
  rw [mqRK2StabilityPoly_apply]; push_cast; ring

/-- Every real point in `Dahlquist.stabilityRegion mqRK2StabilityPoly` lies in `(-2, 0]`. -/
theorem mqRK2StabilityPoly_real_stability_subset_rk2 {z : ℝ}
    (hz : (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK2StabilityPoly) : -2 < z ∧ z ≤ 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, mqRK2StabilityPoly_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_le] at hz
  have hhi := hz.2
  refine ⟨?_, ?_⟩
  · by_contra hz_le2; push Not at hz_le2
    set t : ℝ := -2 - z; have ht : 0 ≤ t := by dsimp only [t]; linarith
    have hpoly : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9 =
        13 / 9 + 23 / 9 * t + 13 / 6 * t ^ 2 + 13 / 18 * t ^ 3 + t ^ 4 / 9 := by
      dsimp only [t]; ring
    linarith [show 0 ≤ 23 / 9 * t + 13 / 6 * t ^ 2 + 13 / 18 * t ^ 3 + t ^ 4 / 9 by positivity]
  · by_contra hz_gt; push Not at hz_gt
    linarith [show 0 ≤ z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9 by positivity]

/-- Off-axis stability counterexample to `IJCMmanuscript.tex` line 1061 for the printed quartic
`mqRK2StabilityPoly`: `-1 / 5 + (13 / 10) i` lies inside `Dahlquist.stabilityRegion
mqRK2StabilityPoly` (`‖R‖ ≤ 1`) yet outside `Dahlquist.stabilityRegion
heunTableau.stabilityFunction`. -/
theorem mqRK2StabilityPoly_off_axis_stable_not_rk2 :
    (-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I ∈ Dahlquist.stabilityRegion mqRK2StabilityPoly ∧
    (-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I ∉
      Dahlquist.stabilityRegion heunTableau.stabilityFunction := by
  refine ⟨?_, ?_⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, mqRK2StabilityPoly_apply]
    have hval : 1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2 +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 3 / 6 +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 4 / 9 =
        ((37361 / 90000 : ℝ) : ℂ) + ((1781 / 2000 : ℝ) : ℂ) * Complex.I := by
      have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hi4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
      ring_nf; rw [hi4, hi3, Complex.I_sq]; push_cast; ring
    have hsq : ‖1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2 +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 3 / 6 +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 4 / 9‖ ^ 2 ≤ 1 := by
      rw [hval, Complex.sq_norm, Complex.normSq_apply]
      simp; norm_num
    nlinarith [norm_nonneg (1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
      ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2 +
      ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 3 / 6 +
      ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 4 / 9)]
  · rw [Dahlquist.mem_stabilityRegion_iff, rk2_stabilityFunction]
    have hval : 1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2 =
        ((-1 / 40 : ℝ) : ℂ) + ((26 / 25 : ℝ) : ℂ) * Complex.I := by
      ring_nf; rw [Complex.I_sq]; push_cast; ring
    have hsq : 1 < ‖1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
        ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2‖ ^ 2 := by
      rw [hval, Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg (1 + ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) +
      ((-1 / 5 : ℂ) + (13 / 10 : ℂ) * Complex.I) ^ 2 / 2)]

/-- Complex linear stability function `ℂ → ℂ` of the two-stage MQ-RBF Runge–Kutta method. -/
noncomputable def mqRK2StabilityFunction (z : ℂ) : ℂ :=
  1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Complex.sqrt (1 + 4 * z ^ 2 / 9)
/-- Evaluation formula for `mqRK2StabilityFunction`. -/
@[grind =] lemma mqRK2StabilityFunction_apply (z : ℂ) : mqRK2StabilityFunction z =
    1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Complex.sqrt (1 + 4 * z ^ 2 / 9) := by
  rw [mqRK2StabilityFunction]

/-- Real-axis value of `mqRK2StabilityFunction`. -/
lemma mqRK2StabilityFunction_ofReal (z : ℝ) :
    mqRK2StabilityFunction (z : ℂ) =
      ((1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Real.sqrt (1 + 4 * z ^ 2 / 9) : ℝ) : ℂ) := by
  rw [mqRK2StabilityFunction_apply]
  have hsqrt : Complex.sqrt (1 + 4 * (z : ℂ) ^ 2 / 9) =
      ((Real.sqrt (1 + 4 * z ^ 2 / 9) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + 4 * (z : ℂ) ^ 2 / 9 = ((1 + 4 * z ^ 2 / 9 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]
    rfl
  rw [hsqrt]; push_cast; ring

/-- Application of two-stage MQ-RK2 to the linear test ODE `u' = λ u` with `σ = λ ^ 2`. -/
theorem mqRK2Step_linear_eq (lam t h v : ℝ) :
    (mqRK2Step (fun _ u ↦ lam * u) (2 / 3) (1 / 4) (3 / 4) (2 / 3) (lam ^ 2) t h v : ℂ) =
      mqRK2StabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [mqRK2Step_apply, mqRadialFactor_def, mqRK2StabilityFunction_ofReal,
    show 1 + lam ^ 2 * (2 / 3) ^ 2 * h ^ 2 = 1 + 4 * (lam * h) ^ 2 / 9 by ring]
  push_cast; ring

/-- Complex fourth-order Maclaurin bound `O(‖z‖ ^ 5)` for `mqRK2StabilityFunction`
(`IJCMmanuscript.tex` line 1006). -/
theorem mqRK2StabilityFunction_taylor_bound :
    (fun z : ℂ ↦ mqRK2StabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  rw [show (fun z : ℂ ↦ mqRK2StabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 9)) =
      fun z ↦ z * ((3 / 4 + z / 2) *
        (Complex.sqrt (1 + (4 / 9 : ℂ) * z ^ 2) - (1 + (4 / 9 : ℂ) * z ^ 2 / 2))) by
    ext z; rw [mqRK2StabilityFunction_apply]
    have heq : 1 + 4 * z ^ 2 / 9 = 1 + (4 / 9 : ℂ) * z ^ 2 := by ring
    rw [heq]; ring]
  exact isBigO_id_mul_of_norm4
    (isBigO_cont_mul_complex (by fun_prop) (isBigO_complexSqrt_one_add_sq (4 / 9)))

/-- At `z = -2`, the MQ-RK2 stability function takes value `4 / 3`, so `-2` is unstable. -/
theorem not_mqRK2_stable_at_minus_two :
    (-2 : ℂ) ∉ Dahlquist.stabilityRegion mqRK2StabilityFunction := by
  rw [Dahlquist.mem_stabilityRegion_iff]
  have hm2 : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
  rw [← hm2, mqRK2StabilityFunction_ofReal]
  have hs : Real.sqrt (1 + 4 * (-2 : ℝ) ^ 2 / 9) = 5 / 3 := by
    rw [show (1 + 4 * (-2 : ℝ) ^ 2 / 9 : ℝ) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Every real point in `Dahlquist.stabilityRegion mqRK2StabilityFunction` lies strictly inside
`[-2, 0]`. -/
theorem mqRK2_real_stability_subset_rk2 {z : ℝ}
    (hz : (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK2StabilityFunction) : -2 < z ∧ z ≤ 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, mqRK2StabilityFunction_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_le] at hz
  refine ⟨?_, ?_⟩
  · by_contra hz_le2; push Not at hz_le2
    have hs_ge : 5 / 3 ≤ Real.sqrt (1 + 4 * z ^ 2 / 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hgt1 : 1 < 1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Real.sqrt (1 + 4 * z ^ 2 / 9) := by
      nlinarith [show 0 < 3 * z / 4 + z ^ 2 / 2 by nlinarith]
    linarith [hz.2]
  · by_contra hz_gt; push Not at hz_gt
    have hs_ge1 : 1 ≤ Real.sqrt (1 + 4 * z ^ 2 / 9) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
    have hgt1 : 1 < 1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Real.sqrt (1 + 4 * z ^ 2 / 9) := by
      nlinarith [show 0 < 3 * z / 4 + z ^ 2 / 2 by positivity]
    linarith [hz.2]

/-- MQ-RK2 is stable across the real interval `[-3 / 2, 0]`. -/
theorem mqRK2_real_stability_interval :
    ∀ z ∈ Set.Icc (-3 / 2 : ℝ) 0, (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK2StabilityFunction := by
  intro z hz
  rw [Dahlquist.mem_stabilityRegion_iff, mqRK2StabilityFunction_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have hs_lo : 1 ≤ Real.sqrt (1 + 4 * z ^ 2 / 9) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
  have hs_hi : Real.sqrt (1 + 4 * z ^ 2 / 9) ≤ 3 / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [hz.1, hz.2]⟩
  have hq : 3 * z / 4 + z ^ 2 / 2 ≤ 0 := by nlinarith [hz.1, hz.2]
  refine ⟨?_, ?_⟩
  · have hlin : 1 + 11 * z / 8 + 3 * z ^ 2 / 4 ≤
        1 + z / 4 + (3 * z / 4 + z ^ 2 / 2) * Real.sqrt (1 + 4 * z ^ 2 / 9) := by nlinarith
    nlinarith [sq_nonneg (z + 11 / 12)]
  · nlinarith

/-- Imaginary-axis Figure 1(b) counterexample to `IJCMmanuscript.tex` line 1061:
at `z = (13 / 10) i`, `mqRK2StabilityFunction` is strictly stable (`‖R‖ < 1`), whereas classical
RK2 (`heunTableau`) is unstable. -/
theorem mqRK2_imag_stable_not_rk2 :
    (13 / 10 : ℂ) * Complex.I ∈ Dahlquist.stabilityRegion mqRK2StabilityFunction ∧
    (13 / 10 : ℂ) * Complex.I ∉ Dahlquist.stabilityRegion heunTableau.stabilityFunction := by
  refine ⟨?_, ?_⟩
  · rw [Dahlquist.mem_stabilityRegion_iff]
    set z : ℂ := (13 / 10 : ℂ) * Complex.I
    set s : ℝ := Real.sqrt (56 / 225)
    have hrad : (1 : ℂ) + 4 * z ^ 2 / 9 = ((56 / 225 : ℝ) : ℂ) := by
      dsimp only [z]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hs_eq : Complex.sqrt (1 + 4 * z ^ 2 / 9) = (s : ℂ) := by
      rw [hrad, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rfl
    have hval : mqRK2StabilityFunction z =
        ((1 - 169 * s / 200 : ℝ) : ℂ) + ((13 / 40 + 39 * s / 40 : ℝ) : ℂ) * Complex.I := by
      rw [mqRK2StabilityFunction_apply, hs_eq]
      dsimp only [z]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hs_lo : 748 / 1500 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    have hs_hi : s ≤ 749 / 1500 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hnorm_sq : ‖mqRK2StabilityFunction z‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hval]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one]
      nlinarith
    nlinarith [norm_nonneg (mqRK2StabilityFunction z)]
  · rw [Dahlquist.mem_stabilityRegion_iff, rk2_stabilityFunction]
    have hval : 1 + (13 / 10 : ℂ) * Complex.I + ((13 / 10 : ℂ) * Complex.I) ^ 2 / 2 =
        ((31 / 200 : ℝ) : ℂ) + ((13 / 10 : ℝ) : ℂ) * Complex.I := by
      ring_nf; rw [Complex.I_sq]; push_cast; ring
    have hsq : 1 < ‖1 + (13 / 10 : ℂ) * Complex.I + ((13 / 10 : ℂ) * Complex.I) ^ 2 / 2‖ ^ 2 := by
      rw [hval, Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg (1 + (13 / 10 : ℂ) * Complex.I + ((13 / 10 : ℂ) * Complex.I) ^ 2 / 2)]

/-- Complex linear stability function `ℂ → ℂ` of the two-stage IMQ-RBF Runge–Kutta method. -/
noncomputable def imqRK2StabilityFunction (z : ℂ) : ℂ :=
  1 + z / 4 + (1 / 2) * z ^ 2 * Complex.sqrt (1 - 4 * z ^ 2 / 9) +
    (3 / 4) * (z / Complex.sqrt (1 - 4 * z ^ 2 / 9))
/-- Evaluation formula for `imqRK2StabilityFunction`. -/
@[grind =] lemma imqRK2StabilityFunction_apply (z : ℂ) : imqRK2StabilityFunction z =
    1 + z / 4 + (1 / 2) * z ^ 2 * Complex.sqrt (1 - 4 * z ^ 2 / 9) +
      (3 / 4) * (z / Complex.sqrt (1 - 4 * z ^ 2 / 9)) := by
  rw [imqRK2StabilityFunction]

/-- Real-axis value of `imqRK2StabilityFunction` on `0 ≤ 1 - 4 * z ^ 2 / 9`. -/
lemma imqRK2StabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - 4 * z ^ 2 / 9) :
    imqRK2StabilityFunction (z : ℂ) =
      ((1 + z / 4 + (1 / 2) * z ^ 2 * Real.sqrt (1 - 4 * z ^ 2 / 9) +
        (3 / 4) * (z / Real.sqrt (1 - 4 * z ^ 2 / 9)) : ℝ) : ℂ) := by
  rw [imqRK2StabilityFunction_apply]
  have hsqrt : Complex.sqrt (1 - 4 * (z : ℂ) ^ 2 / 9) =
      ((Real.sqrt (1 - 4 * z ^ 2 / 9) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - 4 * (z : ℂ) ^ 2 / 9 = ((1 - 4 * z ^ 2 / 9 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]
    rfl
  rw [hsqrt]; push_cast; ring

/-- Guarded application of two-stage IMQ-RK2 to the linear test ODE `u' = λ u` with `σ = -λ ^ 2`
(`0 < 1 - 4 (λ h)^2 / 9` avoids zero-radicand totalizations). -/
theorem imqRK2Step_linear_eq {lam h : ℝ} (hs : 0 < 1 - 4 * (lam * h) ^ 2 / 9) (t v : ℝ) :
    (imqRK2Step (fun _ u ↦ lam * u) (2 / 3) (1 / 4) (3 / 4) (2 / 3) (-(lam ^ 2)) t h v : ℂ) =
      imqRK2StabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [imqRK2Step_apply, mqRadialFactor_def, imqRK2StabilityFunction_ofReal hs.le,
    show 1 + -(lam ^ 2) * (2 / 3) ^ 2 * h ^ 2 = 1 - 4 * (lam * h) ^ 2 / 9 by ring]
  push_cast; ring

/-- Complex fourth-order Maclaurin expansion `1 + z + z^2/2 + z^3/6 - z^4/9 + O(‖z‖ ^ 5)` for
`imqRK2StabilityFunction`. -/
theorem imqRK2StabilityFunction_taylor_bound :
    (fun z : ℂ ↦ imqRK2StabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 - z ^ 4 / 9))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  rw [show (fun z : ℂ ↦ imqRK2StabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 - z ^ 4 / 9)) =
      fun z ↦ z * ((z / 2) * (Complex.sqrt (1 + (-(4 / 9 : ℂ)) * z ^ 2) -
          (1 + (-(4 / 9 : ℂ)) * z ^ 2 / 2)) +
        (3 / 4) * (1 / Complex.sqrt (1 + (-(4 / 9 : ℂ)) * z ^ 2) -
          (1 - (-(4 / 9 : ℂ)) * z ^ 2 / 2))) by
    ext z; rw [imqRK2StabilityFunction_apply]
    have heq : 1 - 4 * z ^ 2 / 9 = 1 + (-(4 / 9 : ℂ)) * z ^ 2 := by ring
    rw [heq]; ring]
  exact isBigO_id_mul_of_norm4
    ((isBigO_cont_mul_complex (by fun_prop) (isBigO_complexSqrt_one_add_sq (-(4 / 9)))).add
      (isBigO_cont_mul_complex continuous_const (isBigO_inv_complexSqrt_one_add_sq (-(4 / 9)))))

/-- Every real point `|z| < 3 / 2` in `Dahlquist.stabilityRegion imqRK2StabilityFunction` satisfies
`-7 / 5 < z ≤ 0`. -/
theorem imqRK2_real_stability_subset_rk2 {z : ℝ} (hz_dom : |z| < 3 / 2)
    (hz : (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK2StabilityFunction) : -7 / 5 < z ∧ z ≤ 0 := by
  have hz_abs := abs_lt.mp hz_dom
  have hrad_pos : 0 < 1 - 4 * z ^ 2 / 9 := by nlinarith [hz_abs.1]
  rw [Dahlquist.mem_stabilityRegion_iff, imqRK2StabilityFunction_ofReal hrad_pos.le,
    Complex.norm_real, Real.norm_eq_abs, abs_le] at hz
  refine ⟨?_, ?_⟩
  · by_contra hz_le75; push Not at hz_le75
    set s : ℝ := Real.sqrt (1 - 4 * z ^ 2 / 9)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
    have hs_lt : s < 9 / 25 := Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith)
    have hzs : z / s < -(35 / 9) := by rw [div_lt_iff₀ hs_pos]; nlinarith
    have hz2_lt : z ^ 2 < 9 / 4 := by nlinarith [hz_abs.1]
    nlinarith [hz.1]
  · by_contra hz_gt; push Not at hz_gt
    have hs_pos : 0 < Real.sqrt (1 - 4 * z ^ 2 / 9) := Real.sqrt_pos.mpr hrad_pos
    nlinarith [hz.2, div_pos hz_gt hs_pos, sq_nonneg z]

/-- IMQ-RK2 is stable across the real interval `[-1, 0]`. -/
theorem imqRK2_real_stability_interval :
    ∀ z ∈ Set.Icc (-1 : ℝ) 0, (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK2StabilityFunction := by
  intro z hz
  have hrad : 0 ≤ 1 - 4 * z ^ 2 / 9 := by nlinarith [hz.1, hz.2]
  rw [Dahlquist.mem_stabilityRegion_iff, imqRK2StabilityFunction_ofReal hrad, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  set s : ℝ := Real.sqrt (1 - 4 * z ^ 2 / 9)
  have hs_lo : 2 / 3 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [hz.1, hz.2])
  have hs_hi : s ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by nlinarith [sq_nonneg z]⟩
  have hinv_lo : 1 ≤ 1 / s := one_le_one_div (by linarith) hs_hi
  have hinv_hi : 1 / s ≤ 3 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [div_eq_mul_inv z s, ← one_div s]
  refine ⟨?_, ?_⟩
  · have hlin : 1 + 11 * z / 8 + z ^ 2 / 3 ≤
        1 + z / 4 + 1 / 2 * z ^ 2 * s + 3 / 4 * (z * (1 / s)) := by nlinarith [hz.1, hz.2]
    nlinarith [hz.1, sq_nonneg z]
  · nlinarith [hz.1, hz.2, sq_nonneg z]

/-- At `z = -7 / 5`, IMQ-RK2 is unstable (`(-7 / 5 : ℂ) ∉ Dahlquist.stabilityRegion
imqRK2StabilityFunction`). -/
theorem not_imqRK2_stable_at_minus_seven_fifths :
    (-7 / 5 : ℂ) ∉ Dahlquist.stabilityRegion imqRK2StabilityFunction := by
  intro hmem
  have hsub := imqRK2_real_stability_subset_rk2 (z := -7 / 5) (by norm_num)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using hmem)
  linarith

/-- On the imaginary axis at `z = i`, `imqRK2StabilityFunction` is strictly stable (`Complex.I ∈
Dahlquist.stabilityRegion imqRK2StabilityFunction`), whereas classical RK2 (`heunTableau`) is
strictly unstable (`Figure 1(a)` counterexample to `IJCMmanuscript.tex` line 1061). -/
theorem imqRK2_imag_unit_mem_stabilityRegion :
    Complex.I ∈ Dahlquist.stabilityRegion imqRK2StabilityFunction ∧
    Complex.I ∉ Dahlquist.stabilityRegion heunTableau.stabilityFunction := by
  constructor
  · rw [Dahlquist.mem_stabilityRegion_iff]
    set s : ℝ := Real.sqrt 13
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_lo : 18 / 5 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs_hi : s < 6 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt139 : Real.sqrt (1 + 4 * (1 : ℝ) ^ 2 / 9) = s / 3 := by
      rw [show (1 + 4 * (1 : ℝ) ^ 2 / 9 : ℝ) = 13 / 3 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hc_sqrt : Complex.sqrt (1 - 4 * Complex.I ^ 2 / 9) = ((s / 3 : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - 4 * Complex.I ^ 2 / 9 = ((1 + 4 * (1 : ℝ) ^ 2 / 9 : ℝ) : ℂ) by
        rw [Complex.I_sq]; push_cast; ring,
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num)), Complex.ofReal_re,
        hsqrt139]
    have himq_val : imqRK2StabilityFunction Complex.I =
        Complex.ofReal (1 - s / 6) + Complex.ofReal (1 / 4 + 9 / (4 * s)) * Complex.I := by
      rw [imqRK2StabilityFunction_apply, hc_sqrt]
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast; field_simp [hs_ne]; rw [Complex.I_sq]; ring
    have h9s : 9 / (4 * s) < 5 / 8 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hnorm_sq : ‖imqRK2StabilityFunction Complex.I‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, himq_val]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [show 0 < 1 / 4 + 9 / (4 * s) by positivity]
    nlinarith [norm_nonneg (imqRK2StabilityFunction Complex.I)]
  · rw [Dahlquist.mem_stabilityRegion_iff]
    have hrk2 : heunTableau.stabilityFunction Complex.I = (1 / 2 : ℂ) + Complex.I := by
      rw [rk2_stabilityFunction, Complex.I_sq]; ring
    have hsq : 1 < ‖heunTableau.stabilityFunction Complex.I‖ ^ 2 := by
      rw [hrk2, Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (heunTableau.stabilityFunction Complex.I)]

end TwoStageRBFStability

end Papers.arxiv_2507_14474
