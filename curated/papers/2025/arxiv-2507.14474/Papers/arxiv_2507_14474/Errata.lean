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
public import Papers.arxiv_2507_14474.ThreeStageStability

/-!
# Compiled Source-Discrepancy Counterexamples

Compiling counterexamples on genuine carriers for the mathematical discrepancies in
`IJCMmanuscript.tex` (`arXiv:2507.14474v2`) documented in
`Papers/arxiv_2507_14474/README.md#formalization-notes`.

## Main declarations

- `erratum_familyI_printed_not_nodeConsistent`: `IJCMmanuscript.tex` lines 288–290 Family I
  coefficients.
- `erratum_mqRK2_rewritten_printed_ne`: `IJCMmanuscript.tex` lines 347–349 rewritten MQ-RK2 form.
- `erratum_imqRK2_printed_missing_a21_order_loss`: `IJCMmanuscript.tex` lines 378, 386–388 missing
  `a₂₁`.
- `erratum_mqRK3_c3_and_rewritten_printed_ne`: `IJCMmanuscript.tex` lines 430, 438–447 MQ-RK3
  discrepancies.
- `erratum_ralston_c3_one_fails_order`: `IJCMmanuscript.tex` lines 538–539, 654–655 contradictory
  `c₃ = 1`.
- `erratum_gronwall_sup_unbounded`: `IJCMmanuscript.tex` lines 717–718, 794–795 divergent
  suprema.
- `erratum_imqRK2_inv_sqrt_gt_one_of_neg_sigma`: `IJCMmanuscript.tex` line 858 `1 / √(...) ≤ 1`
  failure.
- `erratum_mqRK2_stability_poly_ne`: `IJCMmanuscript.tex` line 1006 truncated quartic vs. true
  stability map.
- `erratum_mqRK3_printed_stability_polys_ne`: `IJCMmanuscript.tex` lines 1011–1021 MQ-RK3
  stability expressions.
- `erratum_imqRK3_printed_stability_polys_ne`: `IJCMmanuscript.tex` lines 1030–1059 IMQ-RK3
  stability expressions.
- `erratum_stability_region_not_contained`: `IJCMmanuscript.tex` line 1061 & Figures 1(a), 1(b),
  1(d) failure of classical RK stability regions to contain enhanced RBF-RK stability regions.

## Source correspondence

- `Papers/arxiv_2507_14474/README.md#formalization-notes` and
  `IJCMmanuscript.tex` (`arXiv:2507.14474v2`).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Source-Discrepancy Counterexamples -/

section SourceDiscrepancyCounterexamples

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 288–290)**: the printed three-stage
third-order Family I coefficients fail both row-sum consistency `a₃₁ + a₃₂ = c₃` and weight-sum
consistency `b₁ + b₂ + b₃ = 1` at `c₂ = 1 / 3`, `c₃ = 5 / 6`. -/
theorem erratum_familyI_printed_not_nodeConsistent :
    let c₂ : ℝ := 1 / 3
    let c₃ : ℝ := 5 / 6
    let a₃₁_printed := c₃ * (3 * c₃ - 3 * c₂ ^ 2 - c₃) / (c₂ * (2 - 3 * c₂))
    let a₃₂ := c₃ * (c₃ - c₂) / (c₂ * (2 - 3 * c₂))
    let b₁_printed := (-3 * c₃ + 6 * c₂ * c₃ + 2 - 3 * c₃) / (6 * c₂ * c₃)
    let b₂ := (3 * c₃ - 2) / (6 * c₂ * (c₃ - c₂))
    let b₃ := (2 - 3 * c₂) / (6 * c₃ * (c₃ - c₂))
    a₃₁_printed + a₃₂ ≠ c₃ ∧ b₁_printed + b₂ + b₃ ≠ 1 := by
  norm_num

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 347–349)**: the printed rewritten MQ-RK2
formula disagrees with `mqRK2Step` at `v = 1`, `h = 1 / 2`, `σ = 0`, `f = 0`. -/
theorem erratum_mqRK2_rewritten_printed_ne :
    let a₂₁ : ℝ := 2 / 3
    let b₁ : ℝ := 1 / 4
    let b₂ : ℝ := 3 / 4
    let c₂ : ℝ := 2 / 3
    let σ : ℝ := 0
    let t : ℝ := 0
    let h : ℝ := 1 / 2
    let v : ℝ := 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s₁ := mqRadialFactor σ a₂₁ h
    let v₁ := s₁ * (v + h * a₂₁ * f t v)
    let printed := v * (1 - b₁ / (a₂₁ * h)) + (b₁ * v₁) / s₁ + b₂ * h * f (t + c₂ * h) v₁
    printed ≠ mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v := by
  intro a₂₁ b₁ b₂ c₂ σ t h v f s₁ v₁ printed
  rw [mqRK2Step_apply]
  dsimp only [printed, v₁, s₁, mqRadialFactor_zero_shape, f, a₂₁, b₁, b₂, c₂, σ, t, h, v]
  norm_num

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 378, 386–388)**: omitting `a₂₁` from the
second stage of IMQ-RK2 destroys even second-order accuracy
(`(e^h - v_printed(h)) / h^2 → -1/4 ≠ 0`), and the printed rewritten form disagrees with
`imqRK2Step` on `u' = u`, `u(0) = 1`. -/
theorem erratum_imqRK2_printed_missing_a21_order_loss :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ u
    let imq_printed := fun h : ℝ ↦
      1 + h * ((1 / 4 : ℝ) * f 0 1 + (3 / 4 : ℝ) * f (2 / 3 * h)
        (mqRadialFactor 0 (2 / 3) h * h * f 0 1 + 1 / mqRadialFactor 0 (2 / 3) h))
    Filter.Tendsto (fun h : ℝ ↦ (Real.exp h - imq_printed h) / h ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) ∧
      (let v₁ := mqRadialFactor 0 (2 / 3) 1 * 1 * f 0 1 + 1 / mqRadialFactor 0 (2 / 3) 1
       (1 : ℝ) * (1 - (1 / 4) / (1 + 0 * (2 / 3) ^ 2 * 1 ^ 2)) +
           ((1 / 4) * v₁) / mqRadialFactor 0 (2 / 3) 1 + (3 / 4) * 1 * f (2 / 3 * 1) v₁ ≠
         imqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) 0 0 1 1) := by
  intro f imq_printed
  constructor
  · have hstep_val : ∀ h : ℝ, imq_printed h = 1 + h + 3 / 4 * h ^ 2 := fun h ↦ by
      dsimp only [imq_printed, f]; simp; ring
    have hexp_lim : Filter.Tendsto (fun h : ℝ ↦ (Real.exp h - (1 + h + h ^ 2 / 2)) / h ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (Filter.Tendsto.mono_left (continuous_id.tendsto 0) nhdsWithin_le_nhds)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      have h1 : 1 + h + h ^ 2 / 2 ≤ Real.exp h := by
        have hsum := Real.sum_le_exp_of_nonneg hh.1.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
      have h2 : Real.exp h ≤ (1 + h + h ^ 2 / 2) + h ^ 3 * 4 / (6 * 3) := by
        have hb := Real.exp_bound' hh.1.le hh.2.le (show 0 < 3 by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at hb; linarith
      have hp : 0 < h ^ 2 := sq_pos_of_pos hh.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp,
        abs_of_nonneg (by linarith)]
      dsimp only [id_eq]
      nlinarith [pow_nonneg hh.1.le 3]
    have hcongr : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (Real.exp h - imq_printed h) / h ^ 2 =
          (Real.exp h - (1 + h + h ^ 2 / 2)) / h ^ 2 + -(1 / 4 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [hstep_val h]; field_simp [ne_of_gt hh]; ring
    simpa using (hexp_lim.add tendsto_const_nhds).congr' (hcongr.mono fun _ h ↦ h.symm)
  · simp [f, imqRK2Step_apply]; norm_num

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 430, 438–447)**: replacing `c₃` by `a₂₁` in
`k₃` of MQ-RK3 violates `mqRK3ShapeCoupling` (`b₂ c₂² σ₂ + b₃ a₂₁² σ₃ ≠ 0`) for Case I
(`σ₂ = 3, σ₃ = -3/5`), and the printed rewritten MQ-RK3 formula disagrees with `mqRK3Step`. -/
theorem erratum_mqRK3_c3_and_rewritten_printed_ne :
    ¬ mqRK3ShapeCoupling (1 / 2) (2 / 5) (1 / 3) (1 / 3) 3 (-(3 / 5)) ∧
      (let a₂₁ : ℝ := 1 / 2; let a₃₁ : ℝ := -1; let a₃₂ : ℝ := 2
       let b₁ : ℝ := 1 / 6; let b₂ : ℝ := 2 / 3; let b₃ : ℝ := 1 / 6
       let c₂ : ℝ := 1 / 2; let c₃ : ℝ := 1; let h : ℝ := 1 / 2; let v : ℝ := 1
       let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
       let s₂ := mqRadialFactor 0 c₂ h; let s₃ := mqRadialFactor 0 c₃ h
       let v₁ := (v + h * f 0 v * a₂₁) * s₃
       let v₂ := v * (1 - a₃₁ / a₂₁) + ((a₃₁ * v₁) / (a₂₁ * s₂) + h * a₃₂ * f (c₂ * h) v₁) * s₃
       let printed := v * (1 - b₁ * h - b₂ / (a₃₂ * h * s₃) + a₃₁ / a₃₂) +
         v₁ * (b₁ / (a₂₁ * s₂) - b₂ * a₃₁ / (a₃₂ * s₂)) +
         v₂ / (a₃₂ * h * s₃) + b₃ * f (c₃ * h) v₂
       printed ≠ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ 0 0 0 h v) := by
  refine ⟨?_, ?_⟩
  · rw [mqRK3ShapeCoupling_def]; norm_num
  · simp [mqRK3Step_apply]; norm_num

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 538–539, 654–655)**: in MQ-RK3 Case III and
IMQ-RK3 Case IV, the source prints `a₃₂ = c₃ = 3 / 4` followed by `c₃ = 1`; choosing `c₃ = 1`
violates node consistency and the order-2/3 Butcher conditions. -/
theorem erratum_ralston_c3_one_fails_order :
    let T := classicalRK3Tableau (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) 1
    ¬ T.IsNodeConsistent ∧ ¬ T.IsOrderThree := by
  intro T; dsimp only [T]
  rw [classicalRK3Tableau_isNodeConsistent, classicalRK3Tableau_isOrderThree_iff]
  norm_num

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 717–718, 794–795)**: the printed discrete
Grönwall suprema diverge as `h → 0⁺`, so for every `M > 0`, there exists `h ∈ (0, 1]` exceeding
`M`. -/
theorem erratum_gronwall_sup_unbounded (c₂ M : ℝ) (hM : 0 < M) :
    ∃ h ∈ Set.Ioc (0 : ℝ) 1, M < Real.sqrt (1 + 0 * c₂ ^ 2 * h ^ 2) / h := by
  refine ⟨1 / (M + 1), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · simp

/-- **Source discrepancy (`IJCMmanuscript.tex` line 858)**: the convergence proof for IMQ-RK2
uses `1 / √(1 + ε_{n2}² c₂² h²) ≤ 1`, which fails whenever `ε_{n2}² < 0` (the required sign on
Example 6.1 and `u' = -u`). -/
theorem erratum_imqRK2_inv_sqrt_gt_one_of_neg_sigma :
    1 < 1 / Real.sqrt (1 + (-2 : ℝ) * (2 / 3) ^ 2 * (1 / 2) ^ 2) := by
  have hpos : 0 < 1 + (-2 : ℝ) * (2 / 3) ^ 2 * (1 / 2) ^ 2 := by norm_num
  rw [one_lt_div (Real.sqrt_pos.mpr hpos), Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt_bounds_rat {lo hi x : ℝ} (h1 : lo ^ 2 ≤ x) (h2 : x ≤ hi ^ 2)
    (hhi : 0 ≤ hi) : lo ≤ Real.sqrt x ∧ Real.sqrt x ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.mpr ⟨hhi, h2⟩⟩

private lemma inv_sqrt_bounds_rat {lo hi x : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (h1 : lo ^ 2 ≤ x) (h2 : x ≤ hi ^ 2) :
    1 / hi ≤ (Real.sqrt x)⁻¹ ∧ (Real.sqrt x)⁻¹ ≤ 1 / lo := by
  have hs := sqrt_bounds_rat h1 h2 hhi.le
  exact ⟨(one_div_le_one_div_of_le (hlo.trans_le hs.1) hs.2).trans_eq (one_div _),
    (one_div_le_one_div_of_le hlo hs.1).trans_eq' (one_div _)⟩

/-- **Source discrepancy (`IJCMmanuscript.tex` line 1006)**: the quartic `mqRK2StabilityPoly` is
only the fourth-order Maclaurin truncation of `mqRK2StabilityFunction`
(`mqRK2StabilityFunction_taylor_bound`) and strictly exceeds `mqRK2StabilityFunction` at
`z = 1`. -/
theorem erratum_mqRK2_stability_poly_ne :
    mqRK2StabilityPoly 1 ≠ mqRK2StabilityFunction 1 := by
  have hsqrt : Real.sqrt (1 + 4 * (1 : ℝ) ^ 2 / 9) < 11 / 9 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hone : ((1 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
  intro heq
  rw [← hone, mqRK2StabilityPoly_ofReal, mqRK2StabilityFunction_ofReal] at heq
  have hre := Complex.ofReal_inj.mp heq
  linarith

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 1011–1021)**: all three printed MQ-RK3
stability polynomials disagree with the true MQ-RK3 stability functions
`mqRK3CaseI..IIIStabilityFunction` at `z = 1 / 10`. -/
theorem erratum_mqRK3_printed_stability_polys_ne :
    let z : ℝ := 1 / 10
    let pI : ℝ := 1 + z / 10 + (z / 2) * Real.sqrt (1 + z ^ 2 / 3) +
      (2 / 5) * (2 * z - 5 / 12 * z ^ 2 +
        (5 * z ^ 2 / 4) * (1 + z / 3 * Real.sqrt (1 + z ^ 2 / 3)))
    let pII : ℝ := 1 + 2 * z / 9 + (z / 2) * (1 + z / 3) * Real.sqrt (1 + z ^ 2 / 3) +
      (2 / 5) * (2 * z + (3 / 4) * (z ^ 2 + z ^ 2 / 3) * Real.sqrt (1 + z ^ 2 / 3))
    let pIII : ℝ := 1 + z / 6 + (1 / 6) * (z + z ^ 2) * Real.sqrt (1 + z ^ 2 / 3) +
      4 * z / 3 + z ^ 2 / 6 + (1 / 6) * (z + z ^ 2) * Real.sqrt (1 + z ^ 2 / 3)
    (pI : ℂ) ≠ mqRK3CaseIStabilityFunction z ∧ (pII : ℂ) ≠ mqRK3CaseIIStabilityFunction z ∧
      (pIII : ℂ) ≠ mqRK3CaseIIIStabilityFunction z := by
  intro z pI pII pIII
  have ⟨hs_lo, hs_hi⟩ := sqrt_bounds_rat (lo := 1) (hi := 101 / 100) (x := 1 + (1 / 10 : ℝ) ^ 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have ⟨ht1_lo, ht1_hi⟩ := sqrt_bounds_rat (lo := 0) (hi := 1)
    (x := 1 - 5 * (1 / 10 : ℝ) ^ 2 / 12) (by norm_num) (by norm_num) zero_le_one
  have ⟨ht2_lo, ht2_hi⟩ := sqrt_bounds_rat (lo := 0) (hi := 1)
    (x := 1 - (1 / 10 : ℝ) ^ 2 / 12) (by norm_num) (by norm_num) zero_le_one
  have ⟨ht3_lo, ht3_hi⟩ := sqrt_bounds_rat (lo := 0) (hi := 1)
    (x := 1 - (1 / 10 : ℝ) ^ 2 / 4) (by norm_num) (by norm_num) zero_le_one
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h_lhs : 1 + z * (1 / 10 + 1 / 2 * (1 + z * (1 / 3)) * Real.sqrt (1 + z ^ 2 / 3) +
        2 / 5 * (1 + z * (-5 / 12 + 5 / 4 * (1 + z * (1 / 3)) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - 5 * z ^ 2 / 12)) ≤ 112 / 100 := by
      dsimp only [z]; nlinarith
    have h_rhs : 113 / 100 ≤ pI := by dsimp only [pI, z]; nlinarith
    rw [mqRK3CaseIStabilityFunction_ofReal (z := 1 / 10) (by norm_num)] at heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith
  · have h_lhs : 1 + z * (1 / 6 + 1 / 6 * (1 + z) * Real.sqrt (1 + z ^ 2 / 3) +
        2 / 3 * (1 + z * (1 / 4 + 1 / 4 * (1 + z) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - z ^ 2 / 12)) ≤ 112 / 100 := by
      dsimp only [z]; nlinarith
    have h_rhs : 113 / 100 ≤ pII := by dsimp only [pII, z]; nlinarith
    rw [mqRK3CaseIIStabilityFunction_ofReal (z := 1 / 10) (by norm_num)] at heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith
  · have h_lhs : 1 + z * (2 / 9 + 1 / 3 * (1 + z * (1 / 2)) * Real.sqrt (1 + z ^ 2 / 3) +
        4 / 9 * (1 + z * (3 / 4 * (1 + z * (1 / 2)) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - z ^ 2 / 4)) ≤ 112 / 100 := by
      dsimp only [z]; nlinarith
    have h_rhs : 115 / 100 ≤ pIII := by dsimp only [pIII, z]; nlinarith
    rw [mqRK3CaseIIIStabilityFunction_ofReal (z := 1 / 10) (by norm_num)] at heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith

/-- **Source discrepancy (`IJCMmanuscript.tex` lines 1030–1059)**: all four printed IMQ-RK3
stability polynomials disagree with `imqRK3CaseI..IVStabilityFunction` (`z = 1 / 10` for
Cases I, II, IV; `z = 0` for Case III, where the printed expression evaluates to `7 / 6 ≠ 1`). -/
theorem erratum_imqRK3_printed_stability_polys_ne :
    let z : ℝ := 1 / 10
    let qI : ℝ := 1 + z / 6 + (2 / 3) * (z ^ 2 * Real.sqrt (1 - z ^ 2 / 4) +
        z / Real.sqrt (1 - z ^ 2 / 4)) +
      (1 / 6) * (z * Real.sqrt (1 + z ^ 2) * (2 * z ^ 2 * Real.sqrt (1 - z ^ 2 / 4) - z +
        2 * z / Real.sqrt (1 - z ^ 2 / 4)) + z / Real.sqrt (1 + z ^ 2))
    let qII : ℝ := 1 + z / 10 + (1 / 2) * (z ^ 2 * Real.sqrt (1 - z ^ 2 / 9) +
        z / Real.sqrt (1 - z ^ 2 / 9)) +
      (2 / 5) * (z * Real.sqrt (1 + 5 / 36 * z ^ 2) * (-5 / 12 * z +
        (5 * z / 4) * (z * Real.sqrt (1 - z ^ 2 / 9) + 1 / Real.sqrt (1 - z ^ 2 / 9))) +
        z / Real.sqrt (1 + 5 / 36 * z ^ 2))
    let qIII0 : ℝ := 1 + (0 : ℝ) / 6 + (1 / 6) * ((0 : ℝ) ^ 2 * Real.sqrt (1 - (0 : ℝ) ^ 2) +
        1 / Real.sqrt (1 - (0 : ℝ) ^ 2)) +
      (2 / 3) * (0 * Real.sqrt (1 + (0 : ℝ) ^ 2 / 4) * (0 / 4 + 0 * Real.sqrt (1 - (0 : ℝ) ^ 2) +
        0 / Real.sqrt (1 - (0 : ℝ) ^ 2)) + 0 / Real.sqrt (1 + (0 : ℝ) ^ 2 / 4))
    let qIV : ℝ := 1 + 2 * z / 9 + (1 / 3) * (z ^ 2 * Real.sqrt (1 - z ^ 2 / 5) +
        z / Real.sqrt (1 - z ^ 2 / 5)) +
      (4 / 9) * (z * Real.sqrt (1 - 4 * z ^ 2 / 15) *
        (3 * z ^ 2 / 4 * Real.sqrt (1 - 4 * z ^ 2 / 5) + z / Real.sqrt (1 - z ^ 2 / 5)) +
        z / Real.sqrt (1 + 4 * z ^ 2 / 15))
    (qI : ℂ) ≠ imqRK3CaseIStabilityFunction z ∧ (qII : ℂ) ≠ imqRK3CaseIIStabilityFunction z ∧
      (qIII0 : ℂ) ≠ imqRK3CaseIIIStabilityFunction 0 ∧
      (qIV : ℂ) ≠ imqRK3CaseIVStabilityFunction z := by
  intro z qI qII qIII0 qIV
  have hIII : (qIII0 : ℂ) ≠ imqRK3CaseIIIStabilityFunction 0 := by
    rw [← Complex.ofReal_zero, imqRK3CaseIIIStabilityFunction_ofReal (by norm_num)]
    intro heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [qIII0] at hre
    norm_num at hre
  have hI : (qI : ℂ) ≠ imqRK3CaseIStabilityFunction z := by
    have ⟨t1_lo, t1_hi⟩ := sqrt_bounds_rat (lo := 999 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 8) (by norm_num) (by norm_num) zero_le_one
    have ⟨it1_lo, it1_hi⟩ := inv_sqrt_bounds_rat (lo := 999 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 8) (by norm_num) one_pos (by norm_num) (by norm_num)
    have ⟨t2_lo, t2_hi⟩ := sqrt_bounds_rat (lo := 1) (hi := 1003 / 1000)
      (x := 1 + (1 / 10 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num) (by norm_num)
    have ⟨it2_lo, it2_hi⟩ := inv_sqrt_bounds_rat (lo := 1) (hi := 1003 / 1000)
      (x := 1 + (1 / 10 : ℝ) ^ 2 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    have ⟨s1_lo, _⟩ := sqrt_bounds_rat (lo := 998 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 4) (by norm_num) (by norm_num) zero_le_one
    have ⟨is1_lo, _⟩ := inv_sqrt_bounds_rat (lo := 998 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 4) (by norm_num) one_pos (by norm_num) (by norm_num)
    have ⟨s2_lo, _⟩ := sqrt_bounds_rat (lo := 1) (hi := 1005 / 1000)
      (x := 1 + (1 / 10 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num)
    have ⟨is2_lo, _⟩ := inv_sqrt_bounds_rat (lo := 1) (hi := 1005 / 1000)
      (x := 1 + (1 / 10 : ℝ) ^ 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    have h_lhs : 1 + z * (1 / 6 + 2 / 3 * (Real.sqrt (1 - z ^ 2 / 8) * z * (1 / 2) +
          (Real.sqrt (1 - z ^ 2 / 8))⁻¹) +
        1 / 6 * (Real.sqrt (1 + z ^ 2 / 2) * z * (-1 + 2 * (Real.sqrt (1 - z ^ 2 / 8) * z *
          (1 / 2) + (Real.sqrt (1 - z ^ 2 / 8))⁻¹)) +
          (Real.sqrt (1 + z ^ 2 / 2))⁻¹)) ≤ 1106 / 1000 := by
      dsimp only [z]
      simp only [one_div] at it1_lo it1_hi it2_lo it2_hi ⊢
      nlinarith
    have h_rhs : 1107 / 1000 ≤ qI := by
      dsimp only [qI, z]
      simp only [div_eq_mul_inv _ (Real.sqrt (1 - (1 / 10 : ℝ) ^ 2 / 4)),
        div_eq_mul_inv _ (Real.sqrt (1 + (1 / 10 : ℝ) ^ 2))]
      nlinarith
    rw [imqRK3CaseIStabilityFunction_ofReal (z := 1 / 10) (by norm_num)]
    intro heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith
  have hII : (qII : ℂ) ≠ imqRK3CaseIIStabilityFunction z := by
    have ⟨s1_lo, s1_hi⟩ := sqrt_bounds_rat (lo := 999 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 9) (by norm_num) (by norm_num) zero_le_one
    have ⟨is1_lo, is1_hi⟩ := inv_sqrt_bounds_rat (lo := 999 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 9) (by norm_num) one_pos (by norm_num) (by norm_num)
    have ⟨s2_lo, s2_hi⟩ := sqrt_bounds_rat (lo := 1) (hi := 1001 / 1000)
      (x := 1 + 5 / 36 * (1 / 10 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num)
    have ⟨is2_lo, is2_hi⟩ := inv_sqrt_bounds_rat (lo := 1) (hi := 1001 / 1000)
      (x := 1 + 5 / 36 * (1 / 10 : ℝ) ^ 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    have h_lhs : 1 + z * (1 / 10 + 1 / 2 * (Real.sqrt (1 - z ^ 2 / 9) * z * (1 / 3) +
          (Real.sqrt (1 - z ^ 2 / 9))⁻¹) +
        2 / 5 * (Real.sqrt (1 + 5 * z ^ 2 / 36) * z * (-5 / 12 + 5 / 4 *
          (Real.sqrt (1 - z ^ 2 / 9) * z * (1 / 3) + (Real.sqrt (1 - z ^ 2 / 9))⁻¹)) +
          (Real.sqrt (1 + 5 * z ^ 2 / 36))⁻¹)) ≤ 1106 / 1000 := by
      dsimp only [z]
      rw [show 5 * (1 / 10 : ℝ) ^ 2 / 36 = 5 / 36 * (1 / 10 : ℝ) ^ 2 by ring]
      simp only [one_div] at is1_lo is1_hi is2_lo is2_hi ⊢
      nlinarith
    have h_rhs : 1107 / 1000 ≤ qII := by
      dsimp only [qII, z]
      simp only [div_eq_mul_inv _ (Real.sqrt (1 - (1 / 10 : ℝ) ^ 2 / 9)),
        div_eq_mul_inv _ (Real.sqrt (1 + 5 / 36 * (1 / 10 : ℝ) ^ 2))]
      simp only [one_div] at is1_lo is2_lo ⊢
      nlinarith
    rw [imqRK3CaseIIStabilityFunction_ofReal (z := 1 / 10) (by norm_num)]
    intro heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith
  have hIV : (qIV : ℂ) ≠ imqRK3CaseIVStabilityFunction z := by
    have ⟨s1_lo, s1_hi⟩ := sqrt_bounds_rat (lo := 998 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 5) (by norm_num) (by norm_num) zero_le_one
    have ⟨is1_lo, is1_hi⟩ := inv_sqrt_bounds_rat (lo := 998 / 1000) (hi := 1)
      (x := 1 - (1 / 10 : ℝ) ^ 2 / 5) (by norm_num) one_pos (by norm_num) (by norm_num)
    have ⟨s2_lo, _⟩ := sqrt_bounds_rat (lo := 998 / 1000) (hi := 1)
      (x := 1 - 4 * (1 / 10 : ℝ) ^ 2 / 15) (by norm_num) (by norm_num) zero_le_one
    have ⟨s3_lo, _⟩ := sqrt_bounds_rat (lo := 995 / 1000) (hi := 1)
      (x := 1 - 4 * (1 / 10 : ℝ) ^ 2 / 5) (by norm_num) (by norm_num) zero_le_one
    have ⟨is4_lo, _⟩ := inv_sqrt_bounds_rat (lo := 1) (hi := 1002 / 1000)
      (x := 1 + 4 * (1 / 10 : ℝ) ^ 2 / 15) one_pos (by norm_num) (by norm_num) (by norm_num)
    have ⟨t2_lo, t2_hi⟩ := sqrt_bounds_rat (lo := 1) (hi := 1001 / 1000)
      (x := 1 + 3 * (1 / 10 : ℝ) ^ 2 / 20) (by norm_num) (by norm_num) (by norm_num)
    have ⟨_, it2_hi⟩ := inv_sqrt_bounds_rat (lo := 1) (hi := 1001 / 1000)
      (x := 1 + 3 * (1 / 10 : ℝ) ^ 2 / 20) one_pos (by norm_num) (by norm_num) (by norm_num)
    have h_lhs : 1 + z * (2 / 9 + 1 / 3 * (Real.sqrt (1 - z ^ 2 / 5) * z * (1 / 2) +
          (Real.sqrt (1 - z ^ 2 / 5))⁻¹) +
        4 / 9 * (Real.sqrt (1 + 3 * z ^ 2 / 20) * z * (3 / 4 * (Real.sqrt (1 - z ^ 2 / 5) *
          z * (1 / 2) + (Real.sqrt (1 - z ^ 2 / 5))⁻¹)) +
          (Real.sqrt (1 + 3 * z ^ 2 / 20))⁻¹)) ≤ 1106 / 1000 := by
      dsimp only [z]
      simp only [one_div] at is1_lo is1_hi it2_hi ⊢
      nlinarith
    have h_rhs : 1107 / 1000 ≤ qIV := by
      dsimp only [qIV, z]
      simp only [div_eq_mul_inv _ (Real.sqrt (1 - (1 / 10 : ℝ) ^ 2 / 5)),
        div_eq_mul_inv _ (Real.sqrt (1 + 4 * (1 / 10 : ℝ) ^ 2 / 15))]
      nlinarith
    rw [imqRK3CaseIVStabilityFunction_ofReal (z := 1 / 10) (by norm_num)]
    intro heq
    have hre := Complex.ofReal_inj.mp heq
    dsimp only [z] at h_lhs; linarith
  exact ⟨hI, hII, hIII, hIV⟩

/-- **Source discrepancy (`IJCMmanuscript.tex` line 1061 & Figures 1(a), 1(b), 1(d))**: classical
RK stability regions do not contain all enhanced RBF-RK stability regions
(`Dahlquist.stabilityRegion`):
1. `IMQ-RK2` is stable at `i`, where `RK2` (`heunTableau`) is unstable;
2. Both exact `MQ-RK2` (at `(13 / 10) i`) and its printed quartic `mqRK2StabilityPoly`
   (at `-1 / 5 + (13 / 10) i`) are stable where `RK2` is unstable;
3. `MQ-RK3 Case II` is stable on the negative real axis at `-3`, where `RK3` is unstable. -/
theorem erratum_stability_region_not_contained :
    ¬ (Dahlquist.stabilityRegion imqRK2StabilityFunction ⊆
        Dahlquist.stabilityRegion heunTableau.stabilityFunction) ∧
    ¬ (Dahlquist.stabilityRegion mqRK2StabilityFunction ⊆
        Dahlquist.stabilityRegion heunTableau.stabilityFunction) ∧
    ¬ (Dahlquist.stabilityRegion mqRK2StabilityPoly ⊆
        Dahlquist.stabilityRegion heunTableau.stabilityFunction) ∧
    ¬ (Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction ⊆
        Dahlquist.stabilityRegion rk3ClassicalTableau.stabilityFunction) :=
  ⟨fun h ↦ imqRK2_imag_unit_mem_stabilityRegion.2 (h imqRK2_imag_unit_mem_stabilityRegion.1),
   fun h ↦ mqRK2_imag_stable_not_rk2.2 (h mqRK2_imag_stable_not_rk2.1),
   fun h ↦ mqRK2StabilityPoly_off_axis_stable_not_rk2.2
     (h mqRK2StabilityPoly_off_axis_stable_not_rk2.1),
   fun h ↦ mqRK3CaseII_stable_at_minus_three_not_rk3.2.2
     (h mqRK3CaseII_stable_at_minus_three_not_rk3.2.1)⟩

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2507_14474
