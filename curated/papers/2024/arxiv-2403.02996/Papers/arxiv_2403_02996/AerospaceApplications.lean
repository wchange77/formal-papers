module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02996.ContinuousKalmanBucyLMI
public import Papers.arxiv_2403_02996.DiscreteKalmanLMI

/-!
# Aerospace Case Studies: Clohessy–Wiltshire–Hill Spacecraft Rendezvous and F-16 Longitudinal Flight

This module formalizes Section III of Himanshu Prabhat and Raktim Bhattacharya,
*A Convex Optimization Framework for Computing Robustness Margins of Kalman Filters*
(`arXiv:2403.02996v1`):

1. **General left-inverse LMI feasibility and box precision bounds**:
   explicit feasible solutions of the discrete-time (Theorem 1 / Corollary 1) and continuous-time
   (Theorem 2 / Corollary 2) LMIs for any system $(A, B, C)$ whose measurement matrix $C$ admits
   a left inverse $L C = I$ and any target trace budget $\theta > 0$, and the box precision
   constraints $\eta_i \le \eta_{\max}$, $\zeta_j \le \zeta_{\max}$ (Section III-B, line 475) with
   convexity and budget-relaxation monotonicity.
2. **Spacecraft rendezvous maneuver via Clohessy–Wiltshire–Hill (CWH) equations (Section III-A,
   `\elab{CHWMod}`, `\elab{Jcase}`)**:
   orbital angular velocity $\omega_{\mathrm{ref}} = \sqrt{\mu / a_{\mathrm{ref}}}$ and LEO value
   $\omega_{\mathrm{ref}} = 0.00113\,\mathrm{rad/s}$, the $6 \times 6$ CWH state matrix
   `cwhStateMatrix`, $6 \times 3$ input/process-noise matrix `cwhInputMatrix`, $6 \times 6$
   full-state measurement matrix `cwhMeasMatrix = I_6`, Tustin discretization map
   `tustinStateMatrix` with sampling time $T_s = 0.01\,\mathrm{s}$, determinant and invertibility
   certifications `det_one_sub_half_smul_cwhStateMatrix` and
   `isUnit_one_sub_half_smul_cwhStateMatrix`, Case 1 and Case 2 internal weight matrices
   `cwhWeightQ` and `cwhWeightR`, trace budget $\theta = 0.1$, and joint feasibility theorems for
   both the continuous-time and discrete-time CWH LMIs at $\theta = 0.1$.
3. **F-16 linearized longitudinal flight dynamics (Section III-B,
   `\elab{F16Mod}`)**:
   equilibrium trim state `f16TrimState` and control `f16TrimControl`, dynamic pressure
   $\bar{q} = \rho_{\mathrm{atm}} V^2 / 2$, the $4 \times 4$ longitudinal state matrix
   `f16StateMatrix`, $4 \times 3$ process-noise matrix `f16NoiseMatrix`, $5 \times 4$ measurement
   matrix `f16MeasMatrix`, Case 1 and Case 2 internal weight matrices `f16WeightQ` and
   `f16WeightR`, explicit left inverse `f16MeasLeftInverse` certifying full column rank of
   `f16MeasMatrix`, joint feasibility of the F-16 continuous-time LMI at $\theta = 0.1$, and sparse
   sensor elimination of the $\alpha$ and $q$ sensors (`f16_sparse_alpha_pitchRate_gain_zero` and
   joint non-vacuity witness `f16_sparse_alpha_pitchRate_feasible`).

## Main declarations

- `Papers.arxiv_2403_02996.exists_contTraceBound_feasible_of_leftInverse`,
  `Papers.arxiv_2403_02996.exists_discTraceBound_feasible_of_leftInverse`,
  `Papers.arxiv_2403_02996.SatisfiesPrecisionBounds`,
  `Papers.arxiv_2403_02996.convex_boxConstrained_corollary1FeasibleSet`,
  `Papers.arxiv_2403_02996.convex_boxConstrained_corollary2FeasibleSet`,
  `Papers.arxiv_2403_02996.boxConstrained_corollary2FeasibleSet_mono_theta`.
- `Papers.arxiv_2403_02996.cwhAngularVelocity`,
  `Papers.arxiv_2403_02996.cwhLeoAngularVelocity`,
  `Papers.arxiv_2403_02996.cwhStateMatrix`, `Papers.arxiv_2403_02996.cwhInputMatrix`,
  `Papers.arxiv_2403_02996.cwhMeasMatrix`, `Papers.arxiv_2403_02996.cwhStateDeriv`,
  `Papers.arxiv_2403_02996.cwhMeasurement`, `Papers.arxiv_2403_02996.tustinStateMatrix`,
  `Papers.arxiv_2403_02996.det_one_sub_half_smul_cwhStateMatrix`,
  `Papers.arxiv_2403_02996.isUnit_one_sub_half_smul_cwhStateMatrix`,
  `Papers.arxiv_2403_02996.cwhSamplingTime`, `Papers.arxiv_2403_02996.cwhWeightQ`,
  `Papers.arxiv_2403_02996.cwhWeightR`, `Papers.arxiv_2403_02996.cwhTraceThreshold`,
  `Papers.arxiv_2403_02996.cwh_continuous_lmi_feasible`,
  `Papers.arxiv_2403_02996.cwh_discrete_lmi_feasible`,
  `Papers.arxiv_2403_02996.cwh_leo_tustin_discrete_lmi_feasible`.
- `Papers.arxiv_2403_02996.f16TrimState`, `Papers.arxiv_2403_02996.f16TrimControl`,
  `Papers.arxiv_2403_02996.dynamicPressure`, `Papers.arxiv_2403_02996.f16StateMatrix`,
  `Papers.arxiv_2403_02996.f16NoiseMatrix`, `Papers.arxiv_2403_02996.f16MeasMatrix`,
  `Papers.arxiv_2403_02996.f16StateDeriv`, `Papers.arxiv_2403_02996.f16Measurement`,
  `Papers.arxiv_2403_02996.f16WeightQ`, `Papers.arxiv_2403_02996.f16WeightR`,
  `Papers.arxiv_2403_02996.f16TraceThreshold`,
  `Papers.arxiv_2403_02996.f16MeasLeftInverse`,
  `Papers.arxiv_2403_02996.f16MeasLeftInverse_mul_f16MeasMatrix`,
  `Papers.arxiv_2403_02996.f16_continuous_lmi_feasible`,
  `Papers.arxiv_2403_02996.f16_sparse_alpha_pitchRate_gain_zero`,
  `Papers.arxiv_2403_02996.f16_sparse_alpha_pitchRate_feasible`.

## Source correspondence

- `root.tex`:
  - Section III-A (`\elab{CHWMod}`, `\elab{Jcase}`, lines 331–420): `cwhAngularVelocity`,
    `cwhLeoAngularVelocity`, `cwhStateMatrix`, `cwhInputMatrix`, `cwhMeasMatrix`, `cwhStateDeriv`,
    `cwhMeasurement`, `tustinStateMatrix`, `det_one_sub_half_smul_cwhStateMatrix`,
    `isUnit_one_sub_half_smul_cwhStateMatrix`, `cwhSamplingTime`, `cwhWeightQ`, `cwhWeightR`,
    `cwhTraceThreshold`, `cwh_continuous_lmi_feasible`, `cwh_discrete_lmi_feasible`,
    `cwh_leo_tustin_discrete_lmi_feasible`.
  - Section III-B (`\label{eq_point}`, `\elab{F16Mod}`, lines 421–495): `f16TrimState`,
    `f16TrimControl`, `dynamicPressure`, `f16StateMatrix`, `f16NoiseMatrix`, `f16MeasMatrix`,
    `f16StateDeriv`, `f16Measurement`, `f16WeightQ`, `f16WeightR`, `f16TraceThreshold`,
    `SatisfiesPrecisionBounds`, `convex_boxConstrained_corollary1FeasibleSet`,
    `convex_boxConstrained_corollary2FeasibleSet`,
    `boxConstrained_corollary2FeasibleSet_mono_theta`, `f16MeasLeftInverse`,
    `f16MeasLeftInverse_mul_f16MeasMatrix`, `f16_continuous_lmi_feasible`,
    `f16_sparse_alpha_pitchRate_gain_zero`, `f16_sparse_alpha_pitchRate_feasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix Set
open scoped MatrixOrder

/-! ### 1. Left-inverse LMI feasibility and box precision bounds -/

section GeneralFeasibilityAndBoxBounds

variable {n m p : Type*}

/-- Scaling `posSemidef_trace_smul_one_sub_mul_transpose` by a constant precision $c > 0$ with
$c \ge \mathrm{tr}(M M^\top)$ yields $I - M\,\mathrm{covFromPrecision}(c)\,M^\top \succeq 0$. -/
private lemma posSemidef_one_sub_mul_covFromPrecision_mul_transpose {k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (M : Matrix n k ℝ) {c : ℝ}
    (hc_pos : 0 < c) (hc_ge : (M * Mᵀ).trace ≤ c) :
    ((1 : Matrix n n ℝ) - M * covFromPrecision (fun _ : k ↦ c) * Mᵀ).PosSemidef := by
  have hcov : covFromPrecision (fun _ : k ↦ c) = c⁻¹ • (1 : Matrix k k ℝ) := by
    rw [covFromPrecision_eq_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hsplit : (1 : Matrix n n ℝ) - M * covFromPrecision (fun _ : k ↦ c) * Mᵀ =
      c⁻¹ • (c - (M * Mᵀ).trace) • (1 : Matrix n n ℝ) +
        c⁻¹ • ((M * Mᵀ).trace • (1 : Matrix n n ℝ) - M * Mᵀ) := by
    rw [hcov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, smul_sub, smul_smul,
      mul_sub, inv_mul_cancel₀ hc_pos.ne', sub_smul, one_smul, sub_add_sub_cancel]
  rw [hsplit]
  have h1 : (c⁻¹ • (c - (M * Mᵀ).trace) • (1 : Matrix n n ℝ)).PosSemidef :=
    (PosSemidef.one.smul (sub_nonneg.mpr hc_ge)).smul (inv_nonneg.mpr hc_pos.le)
  have h2 : (c⁻¹ • ((M * Mᵀ).trace • (1 : Matrix n n ℝ) - M * Mᵀ)).PosSemidef :=
    (posSemidef_trace_smul_one_sub_mul_transpose M).smul (inv_nonneg.mpr hc_pos.le)
  exact h1.add h2

private lemma trace_inv_diagonal_const {n : Type*} [Fintype n] [DecidableEq n]
    {z : ℝ} (hz : z ≠ 0) :
    (diagonal (fun _ : n ↦ z))⁻¹.trace = (Fintype.card n : ℝ) * z⁻¹ := by
  have hu : IsUnit (fun _ : n ↦ z) :=
    ⟨⟨fun _ ↦ z, fun _ ↦ z⁻¹, funext fun _ ↦ mul_inv_cancel₀ hz,
      funext fun _ ↦ inv_mul_cancel₀ hz⟩, rfl⟩
  have hinv : Ring.inverse (fun _ : n ↦ z) = fun _ : n ↦ z⁻¹ := by
    calc Ring.inverse (fun _ : n ↦ z)
        = (Ring.inverse (fun _ : n ↦ z) * fun _ : n ↦ z) * fun _ : n ↦ z⁻¹ := by
          ext i; simp [mul_assoc, mul_inv_cancel₀ hz]
      _ = fun _ : n ↦ z⁻¹ := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  rw [inv_diagonal, trace_diagonal, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **General Continuous-Time LMI Feasibility Construction**: for any continuous-time LTI system
$(A, B, C)$ whose measurement matrix $C$ admits a left inverse $L C = I$, and any positive trace
budget $\theta > 0$ on a nonempty state index type `n`, there exist strictly positive definite
$Z \succ 0$, gain variable $W$, strictly positive precision vectors $\eta > 0$, $\zeta > 0$, and
auxiliary matrix $X = Z^{-1}$ jointly satisfying all constraints (14a)–(14c) of Corollary 2 and the
LMI (11b) of Theorem 2 with $\mathrm{tr}(Z^{-1}) = \theta$. -/
theorem exists_contTraceBound_feasible_of_leftInverse
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (hLC : L * C = 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) (Z X : Matrix n n ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = θ ∧ Z⁻¹.trace = θ ∧
        (-contFixedCovLMIMatrix A B C Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
  have := Fintype.ofFinite m
  have hcard_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let z : ℝ := (Fintype.card n : ℝ) / θ
  have hz_pos : 0 < z := div_pos hcard_pos hθ
  let Z : Matrix n n ℝ := diagonal (fun _ : n ↦ z)
  have hZ : Z.PosDef := PosDef.diagonal (fun _ ↦ hz_pos)
  let W : Matrix n p ℝ := (Z * A + 1) * L
  let cη : ℝ := ((Z * B) * (Z * B)ᵀ).trace + 1
  let cζ : ℝ := (W * Wᵀ).trace + 1
  have hcη_pos : 0 < cη :=
    add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg (Z * B)) zero_lt_one
  have hcζ_pos : 0 < cζ :=
    add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg W) zero_lt_one
  let η : m → ℝ := fun _ ↦ cη
  let ζ : p → ℝ := fun _ ↦ cζ
  have hη : ∀ i, 0 < η i := fun _ ↦ hcη_pos
  have hζ : ∀ j, 0 < ζ j := fun _ ↦ hcζ_pos
  have hZAW : Z * A - W * C = -(1 : Matrix n n ℝ) := by
    dsimp only [W]; rw [Matrix.mul_assoc, hLC, Matrix.mul_one]; abel
  have hsym : symPart (Z * A - W * C) = -(1 + 1 : Matrix n n ℝ) := by
    rw [hZAW, symPart_neg, symPart_def, transpose_one]
  have hcong : -contCongruentLHS A B C (covFromPrecision η) (covFromPrecision ζ) Z W =
      ((1 : Matrix n n ℝ) - (Z * B) * covFromPrecision η * (Z * B)ᵀ) +
        ((1 : Matrix n n ℝ) - W * covFromPrecision ζ * Wᵀ) := by
    rw [contCongruentLHS_def, hsym, transpose_mul Z B]; simp only [Matrix.mul_assoc]; abel
  have hcong_psd :
      (-contCongruentLHS A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
    rw [hcong]
    exact (posSemidef_one_sub_mul_covFromPrecision_mul_transpose (Z * B) hcη_pos (by linarith)).add
      (posSemidef_one_sub_mul_covFromPrecision_mul_transpose W hcζ_pos (by linarith))
  have hLMI_cor2 : (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef :=
    (neg_posSemidef_contTraceBoundLMIMatrix_iff A B C Z W hη hζ).mpr hcong_psd
  have hLMI_thm2 : (-contFixedCovLMIMatrix A B C Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
    rw [neg_posSemidef_contFixedCovLMIMatrix_iff A B C Z⁻¹ (Z⁻¹ * W) hη hζ]
    exact (neg_posSemidef_contCongruentLHS_iff A B C _ _ W hZ).mp hcong_psd
  have hinv_lmi : (invBoundLMIMatrix Z⁻¹ Z).PosSemidef := by
    rw [posSemidef_invBoundLMIMatrix_iff Z⁻¹ hZ, sub_self]; exact PosSemidef.zero
  have htr : Z⁻¹.trace = θ := by
    rw [trace_inv_diagonal_const hz_pos.ne']; dsimp only [z]; field_simp [hcard_pos.ne', hθ.ne']
  exact ⟨W, η, ζ, Z, Z⁻¹, hZ, hη, hζ, hLMI_cor2, hinv_lmi, htr, htr, hLMI_thm2⟩

/-- **General Discrete-Time LMI Feasibility Construction**: for any discrete-time LTI system
$(A, B, C)$ whose measurement matrix $C$ admits a left inverse $L C = I$, and any positive trace
budget $\theta > 0$ on a nonempty state index type `n`, there exist strictly positive definite
$Z \succ 0$, gain variable $W$, strictly positive precision vectors $\eta > 0$, $\zeta > 0$, and
auxiliary matrix $X = Z^{-1}$ jointly satisfying all constraints (6a)–(6c) of Corollary 1 and the
LMI (2b) of Theorem 1 with $\mathrm{tr}(Z^{-1}) = \theta$. -/
theorem exists_discTraceBound_feasible_of_leftInverse
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (hLC : L * C = 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) (Z X : Matrix n n ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = θ ∧ Z⁻¹.trace = θ ∧
        (discFixedCovLMIMatrix A B C Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
  have := Fintype.ofFinite m
  have hcard_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let z : ℝ := (Fintype.card n : ℝ) / θ
  have hz_pos : 0 < z := div_pos hcard_pos hθ
  let Z : Matrix n n ℝ := diagonal (fun _ : n ↦ z)
  have hZ : Z.PosDef := PosDef.diagonal (fun _ ↦ hz_pos)
  let W : Matrix n p ℝ := Z * L
  let cη : ℝ := 1
  let cζ : ℝ := z⁻¹ * ((W * Wᵀ).trace + 1)
  have hcζ_pos : 0 < cζ :=
    mul_pos (inv_pos.mpr hz_pos)
      (add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg W) zero_lt_one)
  let η : m → ℝ := fun _ ↦ cη
  let ζ : p → ℝ := fun _ ↦ cζ
  have hη : ∀ i, 0 < η i := fun _ ↦ zero_lt_one
  have hζ : ∀ j, 0 < ζ j := fun _ ↦ hcζ_pos
  have hZWC : Z - W * C = 0 := by
    dsimp only [W]; rw [Matrix.mul_assoc, hLC, Matrix.mul_one, sub_self]
  have hZ_eq : Z = z • (1 : Matrix n n ℝ) := by
    ext i j; by_cases h : i = j <;> simp [Z, h]
  have hcovζ : covFromPrecision ζ = cζ⁻¹ • (1 : Matrix p p ℝ) := by
    rw [covFromPrecision_eq_diagonal]; ext i j; by_cases h : i = j <;> simp [ζ, h]
  have hzc : cζ⁻¹ * ((W * Wᵀ).trace + 1) = z := by
    have htr_pos : 0 < (W * Wᵀ).trace + 1 :=
      add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg W) zero_lt_one
    dsimp only [cζ]; field_simp [hz_pos.ne', htr_pos.ne']
  have hcong : discCongruentSlack A B C (covFromPrecision η) (covFromPrecision ζ) Z W =
      cζ⁻¹ • (1 : Matrix n n ℝ) +
        cζ⁻¹ • ((W * Wᵀ).trace • (1 : Matrix n n ℝ) - W * Wᵀ) := by
    rw [discCongruentSlack_def, hZWC, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero, hZ_eq, hcovζ, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, smul_sub, smul_smul, ← add_sub_assoc, ← add_smul,
      add_comm (cζ⁻¹) (cζ⁻¹ * (W * Wᵀ).trace), ← mul_add_one, hzc]
  have hcong_psd :
      (discCongruentSlack A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
    rw [hcong]
    exact (PosSemidef.one.smul (inv_nonneg.mpr hcζ_pos.le)).add
      ((posSemidef_trace_smul_one_sub_mul_transpose W).smul (inv_nonneg.mpr hcζ_pos.le))
  have hLMI_cor1 : (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef :=
    (posSemidef_discTraceBoundLMIMatrix_iff A B C W hZ hη hζ).mpr hcong_psd
  have hLMI_thm1 : (discFixedCovLMIMatrix A B C Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
    rw [posSemidef_discFixedCovLMIMatrix_iff A B C (Z⁻¹ * W) hZ.inv.posSemidef hη hζ]
    exact (posSemidef_discCongruentSlack_iff_posSemidef_discSteadyStateSlack
      A B C _ _ W hZ).mp hcong_psd
  have hinv_lmi : (invBoundLMIMatrix Z⁻¹ Z).PosSemidef := by
    rw [posSemidef_invBoundLMIMatrix_iff Z⁻¹ hZ, sub_self]; exact PosSemidef.zero
  have htr : Z⁻¹.trace = θ := by
    rw [trace_inv_diagonal_const hz_pos.ne']; dsimp only [z]; field_simp [hcard_pos.ne', hθ.ne']
  exact ⟨W, η, ζ, Z, Z⁻¹, hZ, hη, hζ, hLMI_cor1, hinv_lmi, htr, htr, hLMI_thm1⟩

/-- Upper-bound box precision constraints $\eta_i \le \eta_{\max}$ and $\zeta_j \le \zeta_{\max}$
(Section III-B, line 475), corresponding to explicit lower bounds on the process and sensor noise
variances. -/
def SatisfiesPrecisionBounds (η_max ζ_max : ℝ) (η : m → ℝ) (ζ : p → ℝ) : Prop :=
  (∀ i, η i ≤ η_max) ∧ (∀ j, ζ j ≤ ζ_max)

@[simp, grind =]
theorem satisfiesPrecisionBounds_iff (η_max ζ_max : ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    SatisfiesPrecisionBounds η_max ζ_max η ζ ↔
      (∀ i, η i ≤ η_max) ∧ (∀ j, ζ j ≤ ζ_max) :=
  Iff.rfl

/-- Convexity of the box precision constraint set $\{(\eta, \zeta) \mid \eta_i \le \eta_{\max} \land
\zeta_j \le \zeta_{\max}\}$. -/
theorem convex_setOf_satisfiesPrecisionBounds (η_max ζ_max : ℝ) :
    Convex ℝ {x : (m → ℝ) × (p → ℝ) | SatisfiesPrecisionBounds η_max ζ_max x.1 x.2} := by
  intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb : a * η_max + b * η_max = η_max := by linear_combination η_max * hab
    linarith [mul_le_mul_of_nonneg_left (hx1 i) ha, mul_le_mul_of_nonneg_left (hy1 i) hb, hcomb]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb : a * ζ_max + b * ζ_max = ζ_max := by linear_combination ζ_max * hab
    linarith [mul_le_mul_of_nonneg_left (hx2 j) ha, mul_le_mul_of_nonneg_left (hy2 j) hb, hcomb]

/-- Convexity of the Corollary 1 feasible set augmented with upper-bound box constraints
$\eta_i \le \eta_{\max}$ and $\zeta_j \le \zeta_{\max}$ (Section III-B, line 475). -/
theorem convex_boxConstrained_corollary1FeasibleSet
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ η_max ζ_max : ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (discTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧
        x.2.2.2.2.trace ≤ θ ∧
        SatisfiesPrecisionBounds η_max ζ_max x.2.1 x.2.2.1} := by
  intro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
  have hbase := convex_corollary1FeasibleSet A B C θ ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩ ha hb hab
  have hbox := convex_setOf_satisfiesPrecisionBounds η_max ζ_max
    (x := (x.2.1, x.2.2.1)) (y := (y.2.1, y.2.2.1)) hx4 hy4 ha hb hab
  exact ⟨hbase.1, hbase.2.1, hbase.2.2, hbox⟩

/-- Convexity of the Corollary 2 feasible set augmented with upper-bound box constraints
$\eta_i \le \eta_{\max}$ and $\zeta_j \le \zeta_{\max}$ (Section III-B, line 475). -/
theorem convex_boxConstrained_corollary2FeasibleSet
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ η_max ζ_max : ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧
        x.2.2.2.2.trace ≤ θ ∧
        SatisfiesPrecisionBounds η_max ζ_max x.2.1 x.2.2.1} := by
  have := Fintype.ofFinite m
  intro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
  have hbase := convex_corollary2FeasibleSet A B C θ ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩ ha hb hab
  have hbox := convex_setOf_satisfiesPrecisionBounds η_max ζ_max
    (x := (x.2.1, x.2.2.1)) (y := (y.2.1, y.2.2.1)) hx4 hy4 ha hb hab
  exact ⟨hbase.1, hbase.2.1, hbase.2.2, hbox⟩

/-- Relaxing the steady-state performance budget from $\theta_1$ to $\theta_2 \ge \theta_1$ enlarges
the box-constrained Corollary 2 feasible set (Section III-B, line 477: "Adding these constraints may
lead to infeasibility, which can be addressed by tweaking the performance constraints"). -/
theorem boxConstrained_corollary2FeasibleSet_mono_theta
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (η_max ζ_max : ℝ) :
    {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧
        x.2.2.2.2.trace ≤ θ₁ ∧
        SatisfiesPrecisionBounds η_max ζ_max x.2.1 x.2.2.1} ⊆
    {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧
        x.2.2.2.2.trace ≤ θ₂ ∧
        SatisfiesPrecisionBounds η_max ζ_max x.2.1 x.2.2.1} :=
  fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.trans hθ, h4⟩

end GeneralFeasibilityAndBoxBounds

/-! ### 2. Spacecraft rendezvous via Clohessy–Wiltshire–Hill (CWH) equations (Section III-A) -/

section CWHRendezvous

/-- Target spacecraft orbital angular velocity
$\omega_{\mathrm{ref}} = \sqrt{\mu / a_{\mathrm{ref}}}$ (Section III-A, line 366). -/
noncomputable def cwhAngularVelocity (μ aref : ℝ) : ℝ :=
  Real.sqrt (μ / aref)

theorem cwhAngularVelocity_def (μ aref : ℝ) :
    cwhAngularVelocity μ aref = Real.sqrt (μ / aref) := by rfl

/-- Nominal low-earth orbit (LEO) angular velocity $\omega_{\mathrm{ref}} = 0.00113\,\mathrm{rad/s}$
(Section III-A, line 366). -/
@[expose] def cwhLeoAngularVelocity : ℝ := 0.00113

/-- Strict positivity of `cwhLeoAngularVelocity`. -/
theorem cwhLeoAngularVelocity_pos : 0 < cwhLeoAngularVelocity := by
  norm_num [cwhLeoAngularVelocity]

/-- The $6 \times 6$ Clohessy–Wiltshire–Hill (CWH) continuous-time state matrix
$A(\omega_{\mathrm{ref}})$ on state vector $x = [x, y, z, \dot{x}, \dot{y}, \dot{z}]^\top$
(`\elab{CHWMod}`, lines 345–352). -/
def cwhStateMatrix (ωref : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    match i, j with
    | 0, 3 => 1 | 1, 4 => 1 | 2, 5 => 1 | 3, 0 => 3 * ωref ^ 2
    | 3, 4 => 2 * ωref | 4, 3 => -(2 * ωref) | 5, 2 => -(ωref ^ 2) | _, _ => 0

theorem cwhStateMatrix_def (ωref : ℝ) :
    cwhStateMatrix ωref = Matrix.of fun i j : Fin 6 ↦
      match i, j with
      | 0, 3 => 1 | 1, 4 => 1 | 2, 5 => 1 | 3, 0 => 3 * ωref ^ 2
      | 3, 4 => 2 * ωref | 4, 3 => -(2 * ωref) | 5, 2 => -(ωref ^ 2) | _, _ => 0 := by rfl

/-- The $6 \times 3$ CWH control and process-noise input matrix
$B_u = B_w = [0_{3 \times 3}, I_3]^\top$ (`\elab{CHWMod}`, lines 354–360). -/
def cwhInputMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 3, 0 => 1 | 4, 1 => 1 | 5, 2 => 1 | _, _ => 0

theorem cwhInputMatrix_def :
    cwhInputMatrix = Matrix.of fun (i : Fin 6) (j : Fin 3) ↦
      match i, j with | 3, 0 => 1 | 4, 1 => 1 | 5, 2 => 1 | _, _ => 0 := by rfl

/-- The $6 \times 6$ CWH full-state measurement matrix $C = I_6$ (`\elab{CHWMod}`, line 362). -/
@[expose] def cwhMeasMatrix : Matrix (Fin 6) (Fin 6) ℝ := 1

@[simp]
theorem cwhMeasMatrix_eq_one : cwhMeasMatrix = (1 : Matrix (Fin 6) (Fin 6) ℝ) := rfl

/-- Continuous-time CWH state dynamics (`\elab{CHWMod}`, eq. 15a):
$\dot{x}(t) = A(\omega_{\mathrm{ref}}) x(t) + B_u u(t) + B_w w(t)$. -/
def cwhStateDeriv (ωref : ℝ) (x : Fin 6 → ℝ) (u w : Fin 3 → ℝ) : Fin 6 → ℝ :=
  cwhStateMatrix ωref *ᵥ x + cwhInputMatrix *ᵥ u + cwhInputMatrix *ᵥ w

theorem cwhStateDeriv_def (ωref : ℝ) (x : Fin 6 → ℝ) (u w : Fin 3 → ℝ) :
    cwhStateDeriv ωref x u w =
      cwhStateMatrix ωref *ᵥ x + cwhInputMatrix *ᵥ u + cwhInputMatrix *ᵥ w := by rfl

@[simp, grind =]
theorem cwhStateDeriv_apply (ωref : ℝ) (x : Fin 6 → ℝ) (u w : Fin 3 → ℝ) (i : Fin 6) :
    cwhStateDeriv ωref x u w i =
      (cwhStateMatrix ωref *ᵥ x) i + (cwhInputMatrix *ᵥ u) i + (cwhInputMatrix *ᵥ w) i := by rfl

/-- CWH full-state measurement model (`\elab{CHWMod}`, eq. 15b):
$y(t) = C x(t) + n(t)$. -/
def cwhMeasurement (x n_noise : Fin 6 → ℝ) : Fin 6 → ℝ := cwhMeasMatrix *ᵥ x + n_noise

theorem cwhMeasurement_def (x n_noise : Fin 6 → ℝ) :
    cwhMeasurement x n_noise = cwhMeasMatrix *ᵥ x + n_noise := by rfl

@[simp, grind =]
theorem cwhMeasurement_apply (x n_noise : Fin 6 → ℝ) (i : Fin 6) :
    cwhMeasurement x n_noise i = x i + n_noise i := by
  simp [cwhMeasurement, cwhMeasMatrix_eq_one]

/-- Tustin (bilinear transform) state-transition discretization matrix with sampling period $T_s$:
$A_d = (I - \tfrac{T_s}{2} A)^{-1} (I + \tfrac{T_s}{2} A)$ (Section III-A, line 372). -/
noncomputable def tustinStateMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (Ts : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - (Ts / 2) • A)⁻¹ * (1 + (Ts / 2) • A)

theorem tustinStateMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (Ts : ℝ) (A : Matrix n n ℝ) :
    tustinStateMatrix Ts A = (1 - (Ts / 2) • A)⁻¹ * (1 + (Ts / 2) • A) := by rfl

/-- Exact determinant of the Tustin bilinear denominator
$I_6 - \tfrac{T_s}{2} A(\omega_{\mathrm{ref}})$ for the $6 \times 6$ CWH state matrix:
$\det(I_6 - \tfrac{T_s}{2} A(\omega_{\mathrm{ref}})) =
  (1 + (T_s / 2)^2 \omega_{\mathrm{ref}}^2)^2 \ge 1$. -/
theorem det_one_sub_half_smul_cwhStateMatrix (Ts ωref : ℝ) :
    ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (Ts / 2) • cwhStateMatrix ωref).det =
      (1 + (Ts / 2) ^ 2 * ωref ^ 2) ^ 2 := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := 1 - (Ts / 2) • cwhStateMatrix ωref
  change M.det = (1 + (Ts / 2) ^ 2 * ωref ^ 2) ^ 2
  rw [Matrix.det_succ_row_zero (n := 5), Fin.sum_univ_six]
  simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    cwhStateMatrix]
  repeat (rw [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_five])
  simp only [Matrix.submatrix_apply, Fin.succAbove]
  repeat (rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four])
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num
  ring

/-- Non-singularity of the Tustin bilinear denominator
$I_6 - \tfrac{T_s}{2} A(\omega_{\mathrm{ref}})$ for all sampling periods $T_s \in \mathbb{R}$
and orbital angular velocities $\omega_{\mathrm{ref}} \in \mathbb{R}$, guarding
`tustinStateMatrix` against matrix inversion totalization. -/
theorem isUnit_one_sub_half_smul_cwhStateMatrix (Ts ωref : ℝ) :
    IsUnit ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (Ts / 2) • cwhStateMatrix ωref) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_half_smul_cwhStateMatrix]
  exact Ne.isUnit (by positivity)

/-- CWH discretization sampling time $T_s = 0.01\,\mathrm{s}$ (Section III-A, line 372). -/
@[expose] def cwhSamplingTime : ℝ := 0.01

/-- Case 2 internal process-noise weight matrix $W_q = \mathrm{diag}(1, 100, 10)$ for the CWH
simulation study (`\elab{Jcase}`, line 383). -/
@[expose] def cwhWeightQ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 100, 10]

/-- Case 2 internal sensor-noise weight matrix $W_r = \mathrm{diag}(100, 10, 1, 100, 10, 1)$ for
the CWH simulation study (`\elab{Jcase}`, line 383). -/
@[expose] def cwhWeightR : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![100, 10, 1, 100, 10, 1]

/-- Steady-state error covariance trace budget $\theta = 0.1$ for the CWH simulation study
(Section III-A, line 383: $\mathrm{tr}(\Sigma_\infty) \le 0.1$). -/
@[expose] def cwhTraceThreshold : ℝ := 0.1

/-- Strict positivity of `cwhTraceThreshold`. -/
theorem cwhTraceThreshold_pos : 0 < cwhTraceThreshold := by
  norm_num [cwhTraceThreshold]

/-- **Joint feasibility of the continuous-time CWH robustness-margin optimization (Theorem 2 and
Corollary 2)**: for any orbital angular velocity $\omega_{\mathrm{ref}} \in \mathbb{R}$, there exist
$Z \succ 0$, gain variable $W \in \mathbb{R}^{6 \times 6}$, strictly positive process and sensor
precisions $\eta \in \mathbb{R}_{>0}^3$, $\zeta \in \mathbb{R}_{>0}^6$, and $X = Z^{-1}$ jointly
satisfying (14a)–(14c) of Corollary 2 and (11b) of Theorem 2 on the 6-state CWH model at the exact
trace threshold $\theta = 0.1$. -/
theorem cwh_continuous_lmi_feasible (ωref : ℝ) :
    ∃ (W : Matrix (Fin 6) (Fin 6) ℝ) (η : Fin 3 → ℝ) (ζ : Fin 6 → ℝ)
      (Z X : Matrix (Fin 6) (Fin 6) ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (-contTraceBoundLMIMatrix (cwhStateMatrix ωref) cwhInputMatrix cwhMeasMatrix
          Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = cwhTraceThreshold ∧ Z⁻¹.trace = cwhTraceThreshold ∧
        (-contFixedCovLMIMatrix (cwhStateMatrix ωref) cwhInputMatrix cwhMeasMatrix
          Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef :=
  exists_contTraceBound_feasible_of_leftInverse (cwhStateMatrix ωref) cwhInputMatrix
    cwhMeasMatrix 1 (Matrix.one_mul 1) cwhTraceThreshold_pos

/-- **Joint feasibility of the discrete-time CWH robustness-margin optimization (Theorem 1 and
Corollary 1)**: for any discretized $6 \times 6$ CWH transition matrix $A_d$ (such as
`tustinStateMatrix cwhSamplingTime (cwhStateMatrix cwhLeoAngularVelocity)`) and $6 \times 3$ input
matrix $B_d$, there exist $Z \succ 0$, gain variable $W \in \mathbb{R}^{6 \times 6}$, strictly
positive precisions $\eta \in \mathbb{R}_{>0}^3$, $\zeta \in \mathbb{R}_{>0}^6$, and $X = Z^{-1}$
jointly satisfying (6a)–(6c) of Corollary 1 and (2b) of Theorem 1 at $\theta = 0.1$. -/
theorem cwh_discrete_lmi_feasible (Ad : Matrix (Fin 6) (Fin 6) ℝ)
    (Bd : Matrix (Fin 6) (Fin 3) ℝ) :
    ∃ (W : Matrix (Fin 6) (Fin 6) ℝ) (η : Fin 3 → ℝ) (ζ : Fin 6 → ℝ)
      (Z X : Matrix (Fin 6) (Fin 6) ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (discTraceBoundLMIMatrix Ad Bd cwhMeasMatrix Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = cwhTraceThreshold ∧ Z⁻¹.trace = cwhTraceThreshold ∧
        (discFixedCovLMIMatrix Ad Bd cwhMeasMatrix Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef :=
  exists_discTraceBound_feasible_of_leftInverse Ad Bd cwhMeasMatrix 1
    (Matrix.one_mul 1) cwhTraceThreshold_pos

/-- **Joint feasibility of the Tustin-discretized LEO CWH robustness-margin optimization**:
instantiates `cwh_discrete_lmi_feasible` directly at the Tustin discretization
$A_d = \mathrm{tustinStateMatrix}(T_s, A(\omega_{\mathrm{ref}}))$ with $T_s = 0.01\,\mathrm{s}$
and $\omega_{\mathrm{ref}} = 0.00113\,\mathrm{rad/s}$ (Section III-A, lines 366 and 372). -/
theorem cwh_leo_tustin_discrete_lmi_feasible (Bd : Matrix (Fin 6) (Fin 3) ℝ) :
    ∃ (W : Matrix (Fin 6) (Fin 6) ℝ) (η : Fin 3 → ℝ) (ζ : Fin 6 → ℝ)
      (Z X : Matrix (Fin 6) (Fin 6) ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (discTraceBoundLMIMatrix
          (tustinStateMatrix cwhSamplingTime (cwhStateMatrix cwhLeoAngularVelocity))
          Bd cwhMeasMatrix Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = cwhTraceThreshold ∧ Z⁻¹.trace = cwhTraceThreshold ∧
        (discFixedCovLMIMatrix
          (tustinStateMatrix cwhSamplingTime (cwhStateMatrix cwhLeoAngularVelocity))
          Bd cwhMeasMatrix Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef :=
  cwh_discrete_lmi_feasible _ Bd

end CWHRendezvous

/-! ### 3. F-16 linearized longitudinal flight dynamics (Section III-B) -/

section F16LongitudinalFlight

/-- F-16 longitudinal equilibrium trim state $x_0 = [1000, -3.02 \times 10^{-3},
-3.02 \times 10^{-3}, 0]^\top$ (`\label{eq_point}`, lines 426–428). -/
@[expose] def f16TrimState : Fin 4 → ℝ := ![1000, -3.02e-3, -3.02e-3, 0]

/-- F-16 longitudinal equilibrium trim control $u_0 = [6041.2, -1.38]^\top$ (`\label{eq_point}`,
lines 430–432). -/
@[expose] def f16TrimControl : Fin 2 → ℝ := ![6041.2, -1.38]

/-- Dynamic pressure $\bar{q} := \rho_{\mathrm{atm}} V^2 / 2$ (Section III-B, line 470). -/
noncomputable def dynamicPressure (ρ_atm V : ℝ) : ℝ := ρ_atm * V ^ 2 / 2

theorem dynamicPressure_def (ρ_atm V : ℝ) :
    dynamicPressure ρ_atm V = ρ_atm * V ^ 2 / 2 := by rfl

/-- The $4 \times 4$ linearized longitudinal F-16 state matrix $A$ on state vector
$x = [V, \alpha, \theta, q]^\top$ (`\elab{F16Mod}`, lines 447–452). -/
def f16StateMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => -1.8969e-2 | 0, 1 => -0.4052 | 0, 2 => -32.17 | 0, 3 => 0.8915
    | 1, 0 => -6.4397e-5 | 1, 1 => -1.6176 | 1, 2 => 0 | 1, 3 => 0.9325
    | 2, 3 => 1 | 3, 1 => -2.3683 | 3, 3 => -1.9696 | _, _ => 0

theorem f16StateMatrix_def :
    f16StateMatrix = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => -1.8969e-2 | 0, 1 => -0.4052 | 0, 2 => -32.17 | 0, 3 => 0.8915
      | 1, 0 => -6.4397e-5 | 1, 1 => -1.6176 | 1, 2 => 0 | 1, 3 => 0.9325
      | 2, 3 => 1 | 3, 1 => -2.3683 | 3, 3 => -1.9696 | _, _ => 0 := by rfl

/-- The $4 \times 3$ F-16 process-noise input matrix $B_w$ acting on $(w_V, w_\alpha, w_q)$
(`\elab{F16Mod}`, lines 454–458). -/
def f16NoiseMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | 3, 2 => 1 | _, _ => 0

theorem f16NoiseMatrix_def :
    f16NoiseMatrix = Matrix.of fun (i : Fin 4) (j : Fin 3) ↦
      match i, j with | 0, 0 => 1 | 1, 1 => 1 | 3, 2 => 1 | _, _ => 0 := by rfl

/-- The $5 \times 4$ F-16 longitudinal measurement matrix $C_y$ mapping
$x = [V, \alpha, \theta, q]^\top$ to $y = [\dot{u}, \dot{w}, \alpha, q, \bar{q}]^\top$
(`\elab{F16Mod}`, lines 460–466). -/
def f16MeasMatrix : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -0.0191 | 0, 1 => -5.2893 | 0, 2 => -32.17 | 0, 3 => 3.7071
    | 1, 0 => -0.0643 | 1, 1 => -1.6176 | 1, 2 => 0.0971 | 1, 3 => 932.5332
    | 2, 1 => 1 | 3, 3 => 1 | 4, 0 => 1.7578 | _, _ => 0

theorem f16MeasMatrix_def :
    f16MeasMatrix = Matrix.of fun (i : Fin 5) (j : Fin 4) ↦
      match i, j with
      | 0, 0 => -0.0191 | 0, 1 => -5.2893 | 0, 2 => -32.17 | 0, 3 => 3.7071
      | 1, 0 => -0.0643 | 1, 1 => -1.6176 | 1, 2 => 0.0971 | 1, 3 => 932.5332
      | 2, 1 => 1 | 3, 3 => 1 | 4, 0 => 1.7578 | _, _ => 0 := by rfl

/-- Continuous-time F-16 linearized longitudinal state dynamics (`\elab{F16Mod}`, eq. 17a):
$\dot{x}(t) = A x(t) + B_w w(t)$. -/
def f16StateDeriv (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Fin 4 → ℝ :=
  f16StateMatrix *ᵥ x + f16NoiseMatrix *ᵥ w

theorem f16StateDeriv_def (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    f16StateDeriv x w = f16StateMatrix *ᵥ x + f16NoiseMatrix *ᵥ w := by rfl

@[simp, grind =]
theorem f16StateDeriv_apply (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) (i : Fin 4) :
    f16StateDeriv x w i = (f16StateMatrix *ᵥ x) i + (f16NoiseMatrix *ᵥ w) i := by rfl

/-- F-16 longitudinal measurement model (`\elab{F16Mod}`, eq. 17b):
$y(t) = C_y x(t) + n(t)$. -/
def f16Measurement (x : Fin 4 → ℝ) (n_noise : Fin 5 → ℝ) : Fin 5 → ℝ :=
  f16MeasMatrix *ᵥ x + n_noise

theorem f16Measurement_def (x : Fin 4 → ℝ) (n_noise : Fin 5 → ℝ) :
    f16Measurement x n_noise = f16MeasMatrix *ᵥ x + n_noise := by rfl

@[simp, grind =]
theorem f16Measurement_apply (x : Fin 4 → ℝ) (n_noise : Fin 5 → ℝ) (i : Fin 5) :
    f16Measurement x n_noise i = (f16MeasMatrix *ᵥ x) i + n_noise i := by rfl

/-- Case 2 internal process-noise weight matrix $W_q = \mathrm{diag}(1, 10, 1)$ for the F-16
simulation study (Section III-B, line 471). -/
@[expose] def f16WeightQ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 10, 1]

/-- Case 2 internal sensor-noise weight matrix $W_r = \mathrm{diag}(1, 1, 0.1, 1, 1)$ for the F-16
simulation study (Section III-B, line 471). -/
@[expose] def f16WeightR : Matrix (Fin 5) (Fin 5) ℝ := diagonal ![1, 1, 0.1, 1, 1]

/-- Steady-state error covariance trace budget $\theta = 0.1$ for the F-16 simulation study
(Section III-B, line 471: $\mathrm{tr}(\Sigma_\infty) \le 0.1$). -/
@[expose] def f16TraceThreshold : ℝ := 0.1

/-- Strict positivity of `f16TraceThreshold`. -/
theorem f16TraceThreshold_pos : 0 < f16TraceThreshold := by
  norm_num [f16TraceThreshold]

/-- Explicit $4 \times 5$ left inverse of `f16MeasMatrix` reconstructing
$[V, \alpha, \theta, q]^\top$ from sensors $(\dot{u}, \alpha, q, \bar{q})$. -/
noncomputable def f16MeasLeftInverse : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 4 => 1 / 1.7578 | 1, 2 => 1 | 2, 0 => -1 / 32.17
    | 2, 2 => -5.2893 / 32.17 | 2, 3 => 3.7071 / 32.17
    | 2, 4 => -0.0191 / (32.17 * 1.7578) | 3, 3 => 1 | _, _ => 0

theorem f16MeasLeftInverse_def :
    f16MeasLeftInverse = Matrix.of fun (i : Fin 4) (j : Fin 5) ↦
      match i, j with
      | 0, 4 => 1 / 1.7578 | 1, 2 => 1 | 2, 0 => -1 / 32.17
      | 2, 2 => -5.2893 / 32.17 | 2, 3 => 3.7071 / 32.17
      | 2, 4 => -0.0191 / (32.17 * 1.7578) | 3, 3 => 1 | _, _ => 0 := by rfl

/-- `f16MeasLeftInverse` is an exact left inverse of `f16MeasMatrix`:
`f16MeasLeftInverse * f16MeasMatrix = 1`, certifying that `f16MeasMatrix` has full column rank 4. -/
theorem f16MeasLeftInverse_mul_f16MeasMatrix :
    f16MeasLeftInverse * f16MeasMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16MeasLeftInverse, f16MeasMatrix, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.one_apply]

/-- **Joint feasibility of the F-16 longitudinal flight control robustness-margin optimization
(Theorem 2 and Corollary 2)**: there exist $Z \succ 0$, gain variable
$W \in \mathbb{R}^{4 \times 5}$, strictly positive process and sensor precisions
$\eta \in \mathbb{R}_{>0}^3$, $\zeta \in \mathbb{R}_{>0}^5$, and $X = Z^{-1}$ jointly satisfying
(14a)–(14c) of Corollary 2 and (11b) of Theorem 2 on the F-16 longitudinal flight model at the
exact trace budget $\theta = 0.1$. -/
theorem f16_continuous_lmi_feasible :
    ∃ (W : Matrix (Fin 4) (Fin 5) ℝ) (η : Fin 3 → ℝ) (ζ : Fin 5 → ℝ)
      (Z X : Matrix (Fin 4) (Fin 4) ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧ (∀ j, 0 < ζ j) ∧
        (-contTraceBoundLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
          Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = f16TraceThreshold ∧ Z⁻¹.trace = f16TraceThreshold ∧
        (-contFixedCovLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
          Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef :=
  exists_contTraceBound_feasible_of_leftInverse f16StateMatrix f16NoiseMatrix
    f16MeasMatrix f16MeasLeftInverse f16MeasLeftInverse_mul_f16MeasMatrix f16TraceThreshold_pos

/-- **F-16 Sparse Sensing Elimination of Angle-of-Attack ($\alpha$) and Pitch-Rate ($q$) Sensors**
(Section III-B, line 479: "eliminating sensor requirement for $\alpha$ and $q$"): in any feasible
F-16 LMI solution $(W, \eta, \zeta, Z)$ where the $\alpha$-sensor precision $\zeta_2 = 0$ and the
$q$-sensor precision $\zeta_3 = 0$, columns 2 and 3 of both $W$ and the recovered Kalman–Bucy gain
$K = Z^{-1} W$ vanish identically. -/
theorem f16_sparse_alpha_pitchRate_gain_zero
    {Z : Matrix (Fin 4) (Fin 4) ℝ} {W : Matrix (Fin 4) (Fin 5) ℝ}
    {η : Fin 3 → ℝ} {ζ : Fin 5 → ℝ}
    (hLMI : (-contTraceBoundLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
      Z W η ζ).PosSemidef)
    (hα : ζ 2 = 0) (hq : ζ 3 = 0) :
    (∀ i : Fin 4, W i 2 = 0 ∧ (Z⁻¹ * W) i 2 = 0) ∧
      (∀ i : Fin 4, W i 3 = 0 ∧ (Z⁻¹ * W) i 3 = 0) := by
  have h2 := col_recoveredGain_eq_zero_of_contTraceBoundLMI_of_precision_eq_zero hLMI hα
  have h3 := col_recoveredGain_eq_zero_of_contTraceBoundLMI_of_precision_eq_zero hLMI hq
  exact ⟨fun i ↦ ⟨h2.1 i, h2.2 i⟩, fun i ↦ ⟨h3.1 i, h3.2 i⟩⟩

/-- **Non-vacuity of F-16 sparse sensing elimination (`f16_sparse_alpha_pitchRate_gain_zero`)**:
exhibits an explicit joint feasible solution $(W, \eta, \zeta, Z, X)$ of both Corollary 2 and
Theorem 2 on the F-16 longitudinal flight model at trace budget $\theta = 0.1$ with strictly
positive definite $Z \succ 0$, $\eta > 0$, strictly positive precisions $\zeta_0, \zeta_1, \zeta_4
> 0$ on $(\dot{u}, \dot{w}, \bar{q})$, and zero precision $\zeta_2 = \zeta_3 = 0$ on the
eliminated $(\alpha, q)$ sensors. -/
theorem f16_sparse_alpha_pitchRate_feasible :
    ∃ (W : Matrix (Fin 4) (Fin 5) ℝ) (η : Fin 3 → ℝ) (ζ : Fin 5 → ℝ)
      (Z X : Matrix (Fin 4) (Fin 4) ℝ),
      Z.PosDef ∧ (∀ i, 0 < η i) ∧
        0 < ζ 0 ∧ 0 < ζ 1 ∧ ζ 2 = 0 ∧ ζ 3 = 0 ∧ 0 < ζ 4 ∧
        (-contTraceBoundLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
          Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧
        X.trace = f16TraceThreshold ∧ Z⁻¹.trace = f16TraceThreshold ∧
        (-contFixedCovLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
          Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
  let Z : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![20, 100, 50, 50]
  have hZ : Z.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let Zinv : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1 / 20, 1 / 100, 1 / 50, 1 / 50]
  have hZinv : Z⁻¹ = Zinv := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Z, Zinv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have htr : Z⁻¹.trace = f16TraceThreshold := by
    rw [hZinv]; norm_num [Zinv, f16TraceThreshold, Matrix.trace, Fin.sum_univ_four]
  let W : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 20 | 0, 1 => -3 / 50 | 0, 4 => 60 | 1, 1 => 1 / 10
    | 2, 0 => -1 | 2, 1 => 1 / 20 | 3, 1 => 1 / 10 | _, _ => 0
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    -symPart (Z * f16StateMatrix - W * f16MeasMatrix) - (2 : ℝ) • 1
  have hS_symm : S.IsSymm := by
    rw [IsSymm, transpose_sub, transpose_neg, symPart_transpose, transpose_smul, transpose_one]
  have hS_psd : S.PosSemidef := by
    refine posSemidef_of_diag_dominant hS_symm fun i ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_four]
    fin_cases i <;> norm_num [S, Z, W, f16StateMatrix, f16MeasMatrix, symPart_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five]
  let cη : ℝ := ((Z * f16NoiseMatrix) * (Z * f16NoiseMatrix)ᵀ).trace + 1
  let η : Fin 3 → ℝ := fun _ ↦ cη
  have hcη : 0 < cη :=
    add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg _) zero_lt_one
  let cζ : ℝ := (W * Wᵀ).trace + 1
  let ζ : Fin 5 → ℝ := ![cζ, cζ, 0, 0, cζ]
  have hcζ : 0 < cζ :=
    add_pos_of_nonneg_of_pos (trace_mul_transpose_self_nonneg _) zero_lt_one
  have hW2 : ∀ r : Fin 4, W r 2 = 0 := fun r ↦ by fin_cases r <;> rfl
  have hW3 : ∀ r : Fin 4, W r 3 = 0 := fun r ↦ by fin_cases r <;> rfl
  have hWcov : W * covFromPrecision ζ = W * covFromPrecision (fun _ : Fin 5 ↦ cζ) := by
    ext r j; fin_cases j <;> simp [ζ, covFromPrecision_def, mul_diagonal, hW2, hW3]
  have hη_psd :=
    posSemidef_one_sub_mul_covFromPrecision_mul_transpose (Z * f16NoiseMatrix) hcη (by linarith)
  have hζ_psd : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - W * covFromPrecision ζ * Wᵀ).PosSemidef := by
    rw [hWcov]; exact posSemidef_one_sub_mul_covFromPrecision_mul_transpose W hcζ (by linarith)
  have hcong_psd : (-contCongruentLHS f16StateMatrix f16NoiseMatrix f16MeasMatrix
      (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
    have hcong_eq : -contCongruentLHS f16StateMatrix f16NoiseMatrix f16MeasMatrix
        (covFromPrecision η) (covFromPrecision ζ) Z W =
        S + ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (Z * f16NoiseMatrix) * covFromPrecision η * (Z * f16NoiseMatrix)ᵀ) +
          ((1 : Matrix (Fin 4) (Fin 4) ℝ) - W * covFromPrecision ζ * Wᵀ) := by
      rw [contCongruentLHS_def, transpose_mul Z f16NoiseMatrix]
      simp only [S, two_smul, Matrix.mul_assoc]; abel
    rw [hcong_eq]; exact (hS_psd.add hη_psd).add hζ_psd
  have hLMI_cor2 : (-contTraceBoundLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
      Z W η ζ).PosSemidef := by
    refine (neg_posSemidef_contTraceBoundLMIMatrix_iff_nonneg f16StateMatrix f16NoiseMatrix
      f16MeasMatrix Z W η ζ).mpr ⟨fun _ ↦ hcη.le, ?_, fun _ hi ↦ absurd hi hcη.ne', ?_, hcong_psd⟩
    · intro j; fin_cases j <;> simp [ζ, hcζ.le]
    · intro j hj r; fin_cases j <;> simp [ζ, hcζ.ne'] at hj; exacts [hW2 r, hW3 r]
  have hLMI_thm2 : (-contFixedCovLMIMatrix f16StateMatrix f16NoiseMatrix f16MeasMatrix
      Z⁻¹ (Z⁻¹ * W) η ζ).PosSemidef := by
    refine (neg_posSemidef_contFixedCovLMIMatrix_iff_nonneg f16StateMatrix f16NoiseMatrix
      f16MeasMatrix Z⁻¹ (Z⁻¹ * W) η ζ).mpr
      ⟨fun _ ↦ hcη.le, ?_, fun _ hi ↦ absurd hi hcη.ne', ?_, ?_⟩
    · intro j; fin_cases j <;> simp [ζ, hcζ.le]
    · intro j hj r; fin_cases j <;> simp [ζ, hcζ.ne'] at hj
      · simp [Matrix.mul_apply, hW2]
      · simp [Matrix.mul_apply, hW3]
    · exact (neg_posSemidef_contCongruentLHS_iff f16StateMatrix f16NoiseMatrix
        f16MeasMatrix _ _ W hZ).mp hcong_psd
  have hinv_lmi : (invBoundLMIMatrix Z⁻¹ Z).PosSemidef := by
    rw [posSemidef_invBoundLMIMatrix_iff Z⁻¹ hZ, sub_self]; exact PosSemidef.zero
  exact ⟨W, η, ζ, Z, Z⁻¹, hZ, fun _ ↦ hcη, hcζ, hcζ, rfl, rfl, hcζ,
    hLMI_cor2, hinv_lmi, htr, htr, hLMI_thm2⟩

end F16LongitudinalFlight

end Papers.arxiv_2403_02996
