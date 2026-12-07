module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1),
   https://arxiv.org/abs/2301.05504, DOI: https://doi.org/10.1016/j.physd.2023.133741. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05504.EnsembleKalmanFilter
public import Papers.arxiv_2301_05504.HankelDMD
public import Papers.arxiv_2301_05504.SyntheticAndILIMetrics

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# DMDEnKF Algorithm, Polar Mode Encoding, and Real-State Preservation (`arXiv:2301.05504v1`)

Formalization of `DMDEnKF` and `Hankel-DMDEnKF` (Section 2.3, lines 332–474) and spectral trapping
(Sections 3.1–3.2, lines 587, 614) from Falconer, Lloyd, and Santitissadeekorn
(`arXiv:2301.05504v1`, `dave_template.tex`).

## Main declarations

- **Polar & spin-up**: `Papers.arxiv_2301_05504.polarAngle`,
  `Papers.arxiv_2301_05504.polarReconstruct`, `Papers.arxiv_2301_05504.polarAngle_mem_Ico`,
  `Papers.arxiv_2301_05504.polarReconstruct_norm_polarAngle`,
  `Papers.arxiv_2301_05504.polarAngle_polarReconstruct`,
  `Papers.arxiv_2301_05504.polarAngle_eq_zero_iff`,
  `Papers.arxiv_2301_05504.polarAngle_eq_pi_iff`,
  `Papers.arxiv_2301_05504.polarReconstruct_eq_of_real`,
  `Papers.arxiv_2301_05504.dmdSpinUpRepairedForecast_eq`.
- **Involution encoding**: `Papers.arxiv_2301_05504.dmdPaperFilterParam`,
  `Papers.arxiv_2301_05504.dmdPaperFilterParam_noninj_real_fin_two`,
  `Papers.arxiv_2301_05504.dmdPaperFilterParam_noninj_complex_pair_fin_four`,
  `Papers.arxiv_2301_05504.dmdFilterEncode`, `Papers.arxiv_2301_05504.dmdFilterDecode`,
  `Papers.arxiv_2301_05504.dmdFilterDecode_dmdFilterEncode`,
  `Papers.arxiv_2301_05504.dmdFilterEncode_dmdFilterDecode`.
- **Real-state preservation**: `Papers.arxiv_2301_05504.IsConjugatePairedModes`,
  `Papers.arxiv_2301_05504.IsConjugatePairedSpec`,
  `Papers.arxiv_2301_05504.isConjugatePairedSpec_dmdFilterDecode`,
  `Papers.arxiv_2301_05504.isConjugatePairedModes_dmdModeMatrix`,
  `Papers.arxiv_2301_05504.pinv_map_conj`,
  `Papers.arxiv_2301_05504.im_mul_diagonal_pow_mul_pinv_eq_zero`,
  `Papers.arxiv_2301_05504.map_ofReal_map_re_mul_diagonal_pow_mul_pinv`.
- **DMDEnKF & Hankel-DMDEnKF**: `Papers.arxiv_2301_05504.dmdEnkfStateSlice`,
  `Papers.arxiv_2301_05504.dmdEnkfParamSlice`, `Papers.arxiv_2301_05504.dmdEnkfSlice`,
  `Papers.arxiv_2301_05504.dmdEnkfAugment`,
  `Papers.arxiv_2301_05504.dmdEnkfSpinUpResidualCov`,
  `Papers.arxiv_2301_05504.posSemidef_dmdEnkfSpinUpResidualCov`,
  `Papers.arxiv_2301_05504.dmdEnkfInitCov`,
  `Papers.arxiv_2301_05504.posSemidef_dmdEnkfInitCov`,
  `Papers.arxiv_2301_05504.posDef_dmdEnkfInitCov`,
  `Papers.arxiv_2301_05504.dmdEnkfLambdaMat`,
  `Papers.arxiv_2301_05504.dmdEnkfLambdaMat_not_real_fin_two`,
  `Papers.arxiv_2301_05504.dmdEnkfPropRealMat`, `Papers.arxiv_2301_05504.dmdEnkfPropMap`,
  `Papers.arxiv_2301_05504.dmdEnkfProcessCov`,
  `Papers.arxiv_2301_05504.posSemidef_dmdEnkfProcessCov`,
  `Papers.arxiv_2301_05504.posDef_dmdEnkfProcessCov`,
  `Papers.arxiv_2301_05504.dmdEnkfProcessCov_param_lt_state`,
  `Papers.arxiv_2301_05504.dmdEnkfObsMatrix`,
  `Papers.arxiv_2301_05504.dmdEnkfObsMatrix_mulVec`,
  `Papers.arxiv_2301_05504.dmdEnkfStep`, `Papers.arxiv_2301_05504.dmdEnkfForecast`,
  `Papers.arxiv_2301_05504.im_dmdEnkfForecast_eq_zero`,
  `Papers.arxiv_2301_05504.dmdEnkfForecast_eq_pow_mulVec`,
  `Papers.arxiv_2301_05504.hankelDmdEnkfStep`,
  `Papers.arxiv_2301_05504.hankelDmdEnkfForecast`,
  `Papers.arxiv_2301_05504.hankelDmdEnkfForecast_eq_pow_mulVec`,
  `Papers.arxiv_2301_05504.kalmanInnovCov_dmdEnkfObsMatrix`,
  `Papers.arxiv_2301_05504.dmdEnkf_param_update_crossCov`,
  `Papers.arxiv_2301_05504.dmdEnkf_real_spectrum_trapped`,
  `Papers.arxiv_2301_05504.dmdEnkf_nondegenerate_fin_two_witness`.

## Source correspondence

- `dave_template.tex` Section 2.3 (lines 332–474), Sections 3.1–3.2
  (lines 587, 614): `\label{eqn:x=PLb2}`–`\label{eqn:x=PLzPz}`, line 473, and lines 587, 614.

## Formalization Notes

- `\label{eqn:mu=tautheta}` (lines 375–383) is non-injective both for negative real eigenvalues
  and repeated complex conjugate pairs (`dmdPaperFilterParam_noninj_real_fin_two`,
  `dmdPaperFilterParam_noninj_complex_pair_fin_four`), repaired by `σ` and `sgn`.
- Line 405 claims `\mathbf{\Lambda}_{\mathbf{z}_k} \in \mathbb{R}^{r \times r}`, whereas
  non-real modes yield complex diagonal entries (`ℂ^{r × r}`), while
  `\mathbf{\Phi}\mathbf{\Lambda}_{\mathbf{z}_k}\mathbf{\Phi}^+` remains real-valued
  (`Papers.arxiv_2301_05504.dmdEnkfLambdaMat_not_real_fin_two`).
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

/-! ### 1. Polar coordinates and spin-up link -/

section PolarAndSpinUp

/-- Polar angle in `[0, 2π)` shifting negative `Complex.arg z` values by `2π`. -/
noncomputable def polarAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
/-- Definitional expansion of `Papers.arxiv_2301_05504.polarAngle`. -/
theorem polarAngle_def (z : ℂ) :
    polarAngle z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi :=
  rfl
/-- Polar reconstruction `τ * exp (θ * I)` from modulus `τ` and angle `θ`. -/
noncomputable def polarReconstruct (τ θ : ℝ) : ℂ :=
  (τ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
/-- Definitional expansion of `Papers.arxiv_2301_05504.polarReconstruct`. -/
theorem polarReconstruct_def (τ θ : ℝ) :
    polarReconstruct τ θ = (τ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

/-- `polarAngle z` always lies in `[0, 2π)`. -/
theorem polarAngle_mem_Ico (z : ℂ) : polarAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  have harg := Complex.arg_mem_Ioc z; rw [polarAngle_def]; split_ifs with h
  · exact ⟨h, lt_of_le_of_lt harg.2 (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [harg.1, Real.pi_pos], by linarith [not_le.mp h]⟩

/-- Polar reconstruction from `‖z‖` and `polarAngle z` recovers `z`. -/
@[simp, grind =] theorem polarReconstruct_norm_polarAngle (z : ℂ) :
    polarReconstruct ‖z‖ (polarAngle z) = z := by
  rw [polarReconstruct_def, polarAngle_def]; split_ifs
  · exact Complex.norm_mul_exp_arg_mul_I z
  · have hexp : Complex.exp (((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]; exact Complex.norm_mul_exp_arg_mul_I z

/-- For `0 < τ` and `θ ∈ [0, 2π)`, `polarAngle (polarReconstruct τ θ) = θ`. -/
theorem polarAngle_polarReconstruct {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    polarAngle (polarReconstruct τ θ) = θ := by
  rw [polarAngle_def, polarReconstruct_def, Complex.arg_real_mul _ hτ]
  rcases le_or_gt θ Real.pi with hle | hgt
  · have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1, Real.pi_pos], hle⟩
    rw [harg]; split_ifs with h; exacts [rfl, absurd hθ.1 h]
  · have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (θ : ℂ) * Complex.I =
        (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ - 2 * Real.pi := by
      rw [hexp, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
    rw [harg]; split_ifs <;> linarith [hθ.2]

/-- For nonzero `z`, `polarAngle z = 0` iff `z` lies on the positive real axis. -/
theorem polarAngle_eq_zero_iff {z : ℂ} (hz : z ≠ 0) :
    polarAngle z = 0 ↔ 0 < z.re ∧ z.im = 0 := by
  rw [polarAngle_def]; have hpi := Complex.arg_mem_Ioc z; split_ifs with h
  · rw [Complex.arg_eq_zero_iff]
    exact ⟨fun ⟨hr, hi⟩ ↦ ⟨lt_of_le_of_ne hr (Ne.symm fun h0 ↦ hz (Complex.ext h0 hi)), hi⟩,
      fun ⟨hr, hi⟩ ↦ ⟨hr.le, hi⟩⟩
  · have him : z.im < 0 := Complex.arg_neg_iff.mp (not_le.mp h)
    exact iff_of_false (by linarith [hpi.1, Real.pi_pos] : 0 < Complex.arg z + 2 * Real.pi).ne'
      fun h0 ↦ him.ne h0.2

/-- For nonzero `z`, `polarAngle z = π` iff `z` lies on the negative real axis. -/
theorem polarAngle_eq_pi_iff {z : ℂ} (_hz : z ≠ 0) :
    polarAngle z = Real.pi ↔ z.re < 0 ∧ z.im = 0 := by
  rw [polarAngle_def]; have hpi := Complex.arg_mem_Ioc z; split_ifs with h
  · exact Complex.arg_eq_pi_iff
  · have him : z.im < 0 := Complex.arg_neg_iff.mp (not_le.mp h)
    exact iff_of_false (by linarith [hpi.1] : Real.pi < Complex.arg z + 2 * Real.pi).ne'
      fun h0 ↦ him.ne h0.2

/-- Polar reconstruction on the real-axis angles `0` and `π`. -/
theorem polarReconstruct_eq_of_real (τ θ : ℝ) :
    (θ = 0 → polarReconstruct τ θ = (τ : ℂ)) ∧
      (θ = Real.pi → polarReconstruct τ θ = -(τ : ℂ)) :=
  ⟨fun h ↦ by subst h; simp [polarReconstruct_def],
   fun h ↦ by subst h; rw [polarReconstruct_def, Complex.exp_pi_mul_I, mul_neg_one]⟩

/-- Conjugating `polarReconstruct τ θ` negates the angle `θ`. -/
theorem star_polarReconstruct (τ θ : ℝ) :
    star (polarReconstruct τ θ) = polarReconstruct τ (-θ) := by
  rw [polarReconstruct_def, polarReconstruct_def, star_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

open scoped ComplexOrder in
/-- **Spin-up DMD repaired trajectory link**: for compact SVD `D` of `X = dmdDataMatrix x` with
`0 < D.s i`, exact DMD modes `Phi`, and reduced eigenpair `(W, lam)`, `dmdRepairedForecast`
reproduces `(dmdExactOperator X X') ^ (k - 1)` on any `x₁` in `col Phi`. -/
theorem dmdSpinUpRepairedForecast_eq {n m r k : ℕ}
    (x : Fin m → Fin n → ℝ) {D : Matrix.CompactSVD n (m - 1) r}
    (hD : D.IsCompactSVD (dmdDataMatrix x)) (hs : ∀ i, 0 < D.s i)
    (W : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℂ)
    (hW : dmdReducedOpComplex ((dmdShiftMatrix x).map Complex.ofReal)
        (D.U.map Complex.ofReal) (fun i ↦ (D.s i : ℂ)) (D.V.map Complex.ofReal) * W =
      W * Matrix.diagonal lam)
    (x₁ : Fin n → ℝ) (hk : 1 ≤ k)
    (hRecon :
      let Phi := dmdModeMatrix ((dmdShiftMatrix x).map Complex.ofReal)
        (D.V.map Complex.ofReal) (fun i ↦ (D.s i : ℂ)) W
      Phi *ᵥ (Phi.pinv *ᵥ (fun i ↦ (x₁ i : ℂ))) = fun i ↦ (x₁ i : ℂ)) :
    let Phi := dmdModeMatrix ((dmdShiftMatrix x).map Complex.ofReal)
      (D.V.map Complex.ofReal) (fun i ↦ (D.s i : ℂ)) W
    dmdRepairedForecast Phi lam (dmdModeAmplitudes Phi (fun i ↦ (x₁ i : ℂ))) k =
      ((dmdExactOperator (dmdDataMatrix x) (dmdShiftMatrix x)).map Complex.ofReal ^ (k - 1)) *ᵥ
        (fun i ↦ (x₁ i : ℂ)) := by
  intro Phi
  have hTruncC : dmdTruncOpComplex ((dmdShiftMatrix x).map Complex.ofReal)
      (D.U.map Complex.ofReal) (fun i ↦ (D.s i : ℂ)) (D.V.map Complex.ofReal) =
      (dmdExactOperator (dmdDataMatrix x) (dmdShiftMatrix x)).map Complex.ofReal := by
    rw [← dmdTruncOpComplex_map_ofReal,
      dmdTruncOp_eq_dmdExactOperator_of_compactSVD (dmdShiftMatrix x) hD hs]
  exact dmdRepairedForecast_eq_pow_mulVec _ Phi lam (fun i ↦ (x₁ i : ℂ)) hk
    (by rw [← hTruncC]; exact dmdTruncOpComplex_mul_dmdModeMatrix _ _ _ _ W lam hW) hRecon

end PolarAndSpinUp

/-! ### 2. Literal parameter map counterexamples and repaired involution encoding -/

section ParameterEncoding
section PaperParam
variable {r : ℕ}
/-- Literal parameter encoding `μ_i` from `\label{eqn:mu=tautheta}`. -/
noncomputable def dmdPaperFilterParam (lam : Fin r → ℂ) (i : Fin r) : ℝ :=
  if polarAngle (lam i) = 0 ∨ ¬ ∃ j : Fin r, j < i ∧ star (lam j) = lam i then
    ‖lam i‖ else polarAngle (lam i)
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdPaperFilterParam`. -/
theorem dmdPaperFilterParam_def (lam : Fin r → ℂ) : dmdPaperFilterParam lam = fun i ↦
    if polarAngle (lam i) = 0 ∨ ¬ ∃ j : Fin r, j < i ∧ star (lam j) = lam i then
      ‖lam i‖ else polarAngle (lam i) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdPaperFilterParam`. -/
@[simp, grind =] theorem dmdPaperFilterParam_apply (lam : Fin r → ℂ) (i : Fin r) :
    dmdPaperFilterParam lam i =
      if polarAngle (lam i) = 0 ∨ ¬ ∃ j : Fin r, j < i ∧ star (lam j) = lam i then
        ‖lam i‖ else polarAngle (lam i) := rfl
private lemma dmdPaperFilterParam_eq_norm {lam : Fin r → ℂ} {i : Fin r}
    (h : polarAngle (lam i) = 0 ∨ ¬ ∃ j : Fin r, j < i ∧ star (lam j) = lam i) :
    dmdPaperFilterParam lam i = ‖lam i‖ := by rw [dmdPaperFilterParam_apply]; split_ifs; rfl
private lemma dmdPaperFilterParam_eq_angle {lam : Fin r → ℂ} {i : Fin r}
    (h0 : polarAngle (lam i) ≠ 0) (hex : ∃ j : Fin r, j < i ∧ star (lam j) = lam i) :
    dmdPaperFilterParam lam i = polarAngle (lam i) := by
  rw [dmdPaperFilterParam_apply]; split_ifs with h'
  · exact absurd h' (not_or.mpr ⟨h0, not_not.mpr hex⟩)
  · rfl
end PaperParam
private lemma two_lt_pi_real : (2 : ℝ) < Real.pi :=
  lt_of_le_of_ne Real.two_le_pi fun h ↦
    Real.cos_one_pos.ne' (by simpa [← h] using Real.cos_pi_div_two)

/-- **Erratum 2 counterexample (negative real spectrum on `Fin 2`)**: the two distinct real
matrices `A₁ = (-2) • 1` (`![-2, -2]`) and `A₂ = diagonal ![-2, -π]` (`![-2, -π]`) have
`lam₁ ≠ lam₂`, yet `dmdPaperFilterParam` maps both to `![2, π]`. -/
theorem dmdPaperFilterParam_noninj_real_fin_two :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -Real.pi]
    let lam₁ : Fin 2 → ℂ := ![-2, -2]
    let lam₂ : Fin 2 → ℂ := ![-2, -Real.pi]
    A₁.map Complex.ofReal * 1 = 1 * Matrix.diagonal lam₁ ∧
      A₂.map Complex.ofReal * 1 = 1 * Matrix.diagonal lam₂ ∧ lam₁ ≠ lam₂ ∧
      dmdPaperFilterParam lam₁ = ![2, Real.pi] ∧ dmdPaperFilterParam lam₂ = ![2, Real.pi] := by
  intro A₁ A₂ lam₁ lam₂
  have hF₁ : A₁.map Complex.ofReal * 1 = 1 * Matrix.diagonal lam₁ := by
    rw [Matrix.mul_one, Matrix.one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, lam₁]
  have hF₂ : A₂.map Complex.ofReal * 1 = 1 * Matrix.diagonal lam₂ := by
    rw [Matrix.mul_one, Matrix.one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, lam₂]
  have hne : lam₁ ≠ lam₂ := fun h ↦ by
    have h1 := congrFun h 1
    simp only [lam₁, lam₂, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hreal : (2 : ℝ) = Real.pi := Complex.ofReal_inj.mp (by simpa using h1)
    linarith [two_lt_pi_real]
  have hp1 : polarAngle (-2 : ℂ) = Real.pi :=
    (polarAngle_eq_pi_iff (by norm_num)).mpr ⟨by norm_num, by simp⟩
  refine ⟨hF₁, hF₂, hne, ?_, ?_⟩
  · ext i; fin_cases i
    · rw [dmdPaperFilterParam_eq_norm (Or.inr fun ⟨j, hj, _⟩ ↦ Fin.not_lt_zero j hj)]
      norm_num [lam₁]
    · rw [dmdPaperFilterParam_eq_angle (by simp [lam₁, hp1]) ⟨0, by decide, by simp [lam₁]⟩]
      simp [lam₁, hp1]
  · ext i; fin_cases i
    · rw [dmdPaperFilterParam_eq_norm (Or.inr fun ⟨j, hj, _⟩ ↦ Fin.not_lt_zero j hj)]
      norm_num [lam₂]
    · refine (dmdPaperFilterParam_eq_norm (Or.inr ?_)).trans (by simp [lam₂])
      rintro ⟨j, hj, heq⟩; fin_cases j
      · have heq' : (-2 : ℂ) = -(Real.pi : ℂ) := by simpa [lam₂] using heq
        have hreal : (2 : ℝ) = Real.pi := Complex.ofReal_inj.mp (by simpa using heq')
        linarith [two_lt_pi_real]
      · exact absurd hj (by decide)

private lemma polarAngle_I : polarAngle Complex.I = Real.pi / 2 := by
  rw [polarAngle_def, Complex.arg_I]; split_ifs <;> linarith [Real.pi_pos]

private lemma polarAngle_neg_I : polarAngle (-Complex.I) = 3 * Real.pi / 2 := by
  rw [polarAngle_def, Complex.arg_neg_I]; split_ifs <;> [linarith [Real.pi_pos]; ring]

private lemma polarAngle_pi_div_two_mul_neg_I :
    polarAngle (-(Real.pi / 2 : ℂ) * Complex.I) = 3 * Real.pi / 2 := by
  have hpos : (0 : ℝ) < Real.pi / 2 := by positivity [Real.pi_pos]
  have harg : Complex.arg (-(Real.pi / 2 : ℂ) * Complex.I) = -(Real.pi / 2) := by
    rw [show (-(Real.pi / 2 : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * (-Complex.I) by
      push_cast; ring, Complex.arg_real_mul _ hpos, Complex.arg_neg_I]
  rw [polarAngle_def, harg]; split_ifs <;> [linarith [Real.pi_pos]; ring]

private lemma rotMat2_pi_div_two_diag :
    (rotMat2 (Real.pi / 2)).map Complex.ofReal * rotModeMatrix =
      rotModeMatrix * Matrix.diagonal ![Complex.I, -Complex.I] := by
  have h := rotMat2_complex_diag (Real.pi / 2)
  have he1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have he2 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [he1, show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
    ring, he2] at h; exact h

private lemma reindex_fromBlocks_diag_mul {R : Type*} [Semiring R]
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) R) :
    let e := finSumFinEquiv (m := 2) (n := 2)
    Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂) *
      Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂) =
      Matrix.reindex e e (Matrix.fromBlocks (A₁ * B₁) 0 0 (A₂ * B₂)) := by
  intro e; ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, ← e.sum_comp, Fintype.sum_sum_type]
  rcases e.surjective i with ⟨i' | i', rfl⟩ <;> rcases e.surjective j with ⟨j' | j', rfl⟩ <;>
    simp [Matrix.mul_apply]

private lemma fromBlocks_diag_fin_four {R : Type*} [Zero R] (a b : Fin 2 → R) :
    Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b)) =
      Matrix.diagonal ![a 0, a 1, b 0, b 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]

/-- **Erratum 2 counterexample (repeated complex conjugate pairs on `Fin 4`)**: for real
`4 × 4` block-rotation matrices `A₁` (`![I, -I, I, -I]`) and `A₂`
(`![I, -I, (π / 2) * I, -(π / 2) * I]`) diagonalized by an invertible `W`, `lam₁ ≠ lam₂` yet
`dmdPaperFilterParam lam₁ = dmdPaperFilterParam lam₂`. -/
theorem dmdPaperFilterParam_noninj_complex_pair_fin_four :
    let R₁ : Matrix (Fin 2) (Fin 2) ℝ := rotMat2 (Real.pi / 2)
    let R₂ : Matrix (Fin 2) (Fin 2) ℝ := (Real.pi / 2) • rotMat2 (Real.pi / 2)
    let e := finSumFinEquiv (m := 2) (n := 2)
    let A₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex e e (Matrix.fromBlocks R₁ 0 0 R₁)
    let A₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex e e (Matrix.fromBlocks R₁ 0 0 R₂)
    let W : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.reindex e e (Matrix.fromBlocks rotModeMatrix 0 0 rotModeMatrix)
    let lam₁ : Fin 4 → ℂ := ![Complex.I, -Complex.I, Complex.I, -Complex.I]
    let lam₂ : Fin 4 → ℂ :=
      ![Complex.I, -Complex.I, (Real.pi / 2 : ℂ) * Complex.I, -(Real.pi / 2 : ℂ) * Complex.I]
    IsUnit W ∧ A₁.map Complex.ofReal * W = W * Matrix.diagonal lam₁ ∧
      A₂.map Complex.ofReal * W = W * Matrix.diagonal lam₂ ∧
      lam₁ ≠ lam₂ ∧ dmdPaperFilterParam lam₁ = dmdPaperFilterParam lam₂ := by
  intro R₁ R₂ e A₁ A₂ W lam₁ lam₂
  have hWunit : IsUnit W := by
    have hbu : IsUnit (Matrix.fromBlocks rotModeMatrix (0 : Matrix (Fin 2) (Fin 2) ℂ) 0
        rotModeMatrix) :=
      Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_rotModeMatrix, isUnit_rotModeMatrix⟩
    have hdet : (Matrix.fromBlocks rotModeMatrix (0 : Matrix (Fin 2) (Fin 2) ℂ) 0
        rotModeMatrix).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hbu)
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [W, e, Matrix.det_reindex_self] using isUnit_iff_ne_zero.mpr hdet
  have hdiag_rw : ∀ (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂)).map Complex.ofReal = Matrix.reindex e e
        (Matrix.fromBlocks (B₁.map Complex.ofReal) 0 0 (B₂.map Complex.ofReal)) :=
    fun B₁ B₂ ↦ by
      ext i j; rcases e.surjective i with ⟨i' | i', rfl⟩ <;>
        rcases e.surjective j with ⟨j' | j', rfl⟩ <;> simp [Matrix.reindex_apply]
  have hF₁ : A₁.map Complex.ofReal * W = W * Matrix.diagonal lam₁ := by
    rw [show A₁ = Matrix.reindex e e (Matrix.fromBlocks R₁ 0 0 R₁) from rfl, hdiag_rw,
      show W = Matrix.reindex e e (Matrix.fromBlocks rotModeMatrix 0 0 rotModeMatrix) from rfl,
      reindex_fromBlocks_diag_mul, rotMat2_pi_div_two_diag, ← reindex_fromBlocks_diag_mul,
      fromBlocks_diag_fin_four]; rfl
  have hF₂ : A₂.map Complex.ofReal * W = W * Matrix.diagonal lam₂ := by
    have hR₂diag : R₂.map Complex.ofReal * rotModeMatrix =
        rotModeMatrix *
          Matrix.diagonal ![(Real.pi / 2 : ℂ) * Complex.I, -(Real.pi / 2 : ℂ) * Complex.I] := by
      have hR₂C : R₂.map Complex.ofReal = ((Real.pi / 2 : ℝ) : ℂ) • R₁.map Complex.ofReal := by
        ext i j; simp only [R₂, R₁, Matrix.map_apply, Matrix.smul_apply, rotMat2_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      rw [hR₂C, Matrix.smul_mul, rotMat2_pi_div_two_diag, ← Matrix.mul_smul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show A₂ = Matrix.reindex e e (Matrix.fromBlocks R₁ 0 0 R₂) from rfl, hdiag_rw,
      show W = Matrix.reindex e e (Matrix.fromBlocks rotModeMatrix 0 0 rotModeMatrix) from rfl,
      reindex_fromBlocks_diag_mul, rotMat2_pi_div_two_diag, hR₂diag,
      ← reindex_fromBlocks_diag_mul, fromBlocks_diag_fin_four]; rfl
  have hne : lam₁ ≠ lam₂ := fun h ↦ by
    have h2 := congrArg Complex.im (congrFun h 2)
    simp [lam₁, lam₂] at h2; linarith [two_lt_pi_real]
  have hp₁ : dmdPaperFilterParam lam₁ = ![1, 3 * Real.pi / 2, Real.pi / 2, 3 * Real.pi / 2] := by
    ext i; fin_cases i
    · exact (dmdPaperFilterParam_eq_norm (Or.inr fun ⟨j, hj, _⟩ ↦ Fin.not_lt_zero j hj)).trans
        (by simp [lam₁])
    · exact (dmdPaperFilterParam_eq_angle (by simp [lam₁, polarAngle_neg_I])
        ⟨0, by decide, by simp [lam₁]⟩).trans (by simp [lam₁, polarAngle_neg_I])
    · exact (dmdPaperFilterParam_eq_angle (by simp [lam₁, polarAngle_I])
        ⟨1, by decide, by simp [lam₁]⟩).trans (by simp [lam₁, polarAngle_I])
    · exact (dmdPaperFilterParam_eq_angle (by simp [lam₁, polarAngle_neg_I])
        ⟨0, by decide, by simp [lam₁]⟩).trans (by simp [lam₁, polarAngle_neg_I])
  have hp₂ : dmdPaperFilterParam lam₂ = ![1, 3 * Real.pi / 2, Real.pi / 2, 3 * Real.pi / 2] := by
    ext i; fin_cases i <;> dsimp only
    · exact (dmdPaperFilterParam_eq_norm (Or.inr fun ⟨j, hj, _⟩ ↦ Fin.not_lt_zero j hj)).trans
        (by simp [lam₂])
    · exact (dmdPaperFilterParam_eq_angle (by simp [lam₂, polarAngle_neg_I])
        ⟨0, by decide, by simp [lam₂]⟩).trans (by simp [lam₂, polarAngle_neg_I])
    · refine (dmdPaperFilterParam_eq_norm (Or.inr ?_)).trans (by simp [lam₂])
      rintro ⟨j, hj, heq⟩; fin_cases j
      · have him := congrArg Complex.im heq; simp [lam₂] at him; linarith [two_lt_pi_real]
      · have him := congrArg Complex.im heq; simp [lam₂] at him; linarith [two_lt_pi_real]
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · have h3 : lam₂ ⟨3, by decide⟩ = -(Real.pi / 2 : ℂ) * Complex.I := by simp [lam₂]
      refine (dmdPaperFilterParam_eq_angle ?_ ⟨2, by decide, by simp [lam₂]⟩).trans ?_
      · rw [h3, polarAngle_pi_div_two_mul_neg_I]; linarith [Real.pi_pos]
      · rw [h3, polarAngle_pi_div_two_mul_neg_I]; simp
  exact ⟨hWunit, hF₁, hF₂, hne, hp₁.trans hp₂.symm⟩

section InvolutionMap
variable {r : ℕ} (σ : Equiv.Perm (Fin r))
/-- Repaired involution encoding: `polarAngle (lam (σ i))` when `σ i < i`, else `‖lam i‖`. -/
noncomputable def dmdFilterEncode (lam : Fin r → ℂ) (i : Fin r) : ℝ :=
  if σ i < i then polarAngle (lam (σ i)) else ‖lam i‖
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdFilterEncode`. -/
theorem dmdFilterEncode_def (lam : Fin r → ℂ) :
    dmdFilterEncode σ lam = fun i ↦ if σ i < i then polarAngle (lam (σ i)) else ‖lam i‖ := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdFilterEncode`. -/
@[simp, grind =] theorem dmdFilterEncode_apply (lam : Fin r → ℂ) (i : Fin r) :
    dmdFilterEncode σ lam i = if σ i < i then polarAngle (lam (σ i)) else ‖lam i‖ := rfl
/-- Repaired involution decoding reconstructing `λ_i` from `μ : Fin r → ℝ`, `σ`, and `sgn`. -/
noncomputable def dmdFilterDecode (sgn μ : Fin r → ℝ) (i : Fin r) : ℂ :=
  if i < σ i then polarReconstruct (μ i) (μ (σ i))
  else if σ i < i then star (polarReconstruct (μ (σ i)) (μ i)) else ((sgn i * μ i : ℝ) : ℂ)
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdFilterDecode`. -/
theorem dmdFilterDecode_def (sgn μ : Fin r → ℝ) :
    dmdFilterDecode σ sgn μ = fun i ↦ if i < σ i then polarReconstruct (μ i) (μ (σ i))
      else if σ i < i then star (polarReconstruct (μ (σ i)) (μ i))
      else ((sgn i * μ i : ℝ) : ℂ) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdFilterDecode`. -/
@[simp, grind =] theorem dmdFilterDecode_apply (sgn μ : Fin r → ℝ) (i : Fin r) :
    dmdFilterDecode σ sgn μ i = if i < σ i then polarReconstruct (μ i) (μ (σ i))
      else if σ i < i then star (polarReconstruct (μ (σ i)) (μ i))
      else ((sgn i * μ i : ℝ) : ℂ) := rfl
end InvolutionMap
private lemma invol_apply {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ * σ = 1) (k : Fin r) :
    σ (σ k) = k := by simpa [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe hσ) k

/-- Left-inverse roundtrip: `dmdFilterDecode σ sgn (dmdFilterEncode σ lam) = lam`. -/
theorem dmdFilterDecode_dmdFilterEncode {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ * σ = 1)
    {sgn : Fin r → ℝ} {lam : Fin r → ℂ}
    (hreal : ∀ i : Fin r, σ i = i →
      (lam i).im = 0 ∧ (sgn i = 1 ∨ sgn i = -1) ∧ 0 ≤ sgn i * (lam i).re)
    (hpair : ∀ i : Fin r, i < σ i → lam (σ i) = star (lam i)) :
    dmdFilterDecode σ sgn (dmdFilterEncode σ lam) = lam := by
  ext i; have hinv := invol_apply hσ; rw [dmdFilterDecode_apply]
  rcases lt_trichotomy i (σ i) with hlt | heq | hgt
  · simp [hlt, dmdFilterEncode_apply, not_lt.mpr hlt.le, hinv]
  · have hσi : σ i = i := heq.symm; obtain ⟨him, hsgn, hnonneg⟩ := hreal i hσi
    simp only [hσi, lt_self_iff_false, ↓reduceIte, dmdFilterEncode_apply]
    have hnorm : ‖lam i‖ = |(lam i).re| := by
      have hcm : lam i = ((lam i).re : ℂ) := Complex.ext rfl (by simp [him])
      conv_lhs => rw [hcm]; rw [Complex.norm_real, Real.norm_eq_abs]
    have hprod : sgn i * ‖lam i‖ = (lam i).re := by
      rw [hnorm]; rcases hsgn with h1 | hneg1
      · rw [h1, one_mul, abs_of_nonneg (by simpa [h1] using hnonneg)]
      · have hle : (lam i).re ≤ 0 := by have h := hnonneg; rw [hneg1] at h; linarith
        rw [hneg1, abs_of_nonpos hle]; ring
    rw [hprod]; exact Complex.ext rfl (by simp [him])
  · simp [not_lt.mpr hgt.le, hgt, dmdFilterEncode_apply, ← hpair (σ i) (by rw [hinv]; exact hgt),
      hinv]

/-- Right-inverse roundtrip: `dmdFilterEncode σ (dmdFilterDecode σ sgn μ) = μ`. -/
theorem dmdFilterEncode_dmdFilterDecode {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ * σ = 1)
    {sgn μ : Fin r → ℝ}
    (hreal : ∀ i : Fin r, σ i = i → (sgn i = 1 ∨ sgn i = -1) ∧ 0 ≤ μ i)
    (hpair : ∀ i : Fin r, i < σ i → 0 < μ i ∧ μ (σ i) ∈ Set.Ico 0 (2 * Real.pi)) :
    dmdFilterEncode σ (dmdFilterDecode σ sgn μ) = μ := by
  ext i; have hinv := invol_apply hσ; rw [dmdFilterEncode_apply]
  rcases lt_trichotomy i (σ i) with hlt | heq | hgt
  · obtain ⟨hpos, _⟩ := hpair i hlt
    simp [not_lt.mpr hlt.le, dmdFilterDecode_apply, hlt, polarReconstruct_def,
      Real.norm_of_nonneg hpos.le]
  · have hσi : σ i = i := heq.symm; obtain ⟨hsgn, hnn⟩ := hreal i hσi
    simp only [hσi, lt_self_iff_false, ↓reduceIte, dmdFilterDecode_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    rcases hsgn with h1 | h1 <;> simp [h1]
  · obtain ⟨hpos, hmem⟩ := hpair (σ i) (by rw [hinv]; exact hgt)
    simp only [hgt, ↓reduceIte, dmdFilterDecode_apply, hinv]
    exact polarAngle_polarReconstruct hpos (by simpa [hinv] using hmem)

end ParameterEncoding

/-! ### 3. Real-state preservation theorem -/

section RealStatePreservation

open scoped ComplexOrder

section Predicates
variable {n r : ℕ} (σ : Equiv.Perm (Fin r))
/-- Mode matrix `Phi` is conjugate-paired under `σ` if `star (Phi a j) = Phi a (σ j)`. -/
def IsConjugatePairedModes (Phi : Matrix (Fin n) (Fin r) ℂ) : Prop :=
  ∀ a j, star (Phi a j) = Phi a (σ j)
/-- Definitional characterization of `Papers.arxiv_2301_05504.IsConjugatePairedModes`. -/
theorem isConjugatePairedModes_def (Phi : Matrix (Fin n) (Fin r) ℂ) :
    IsConjugatePairedModes σ Phi ↔ ∀ a j, star (Phi a j) = Phi a (σ j) := Iff.rfl
/-- Characterization of `Papers.arxiv_2301_05504.IsConjugatePairedModes`. -/
@[simp, grind =] theorem isConjugatePairedModes_iff (Phi : Matrix (Fin n) (Fin r) ℂ) :
    IsConjugatePairedModes σ Phi ↔ ∀ a j, star (Phi a j) = Phi a (σ j) := Iff.rfl

/-- Spectrum `lam` is conjugate-paired under `σ` if `star (lam j) = lam (σ j)`. -/
def IsConjugatePairedSpec (lam : Fin r → ℂ) : Prop := ∀ j, star (lam j) = lam (σ j)
/-- Definitional characterization of `Papers.arxiv_2301_05504.IsConjugatePairedSpec`. -/
theorem isConjugatePairedSpec_def (lam : Fin r → ℂ) :
    IsConjugatePairedSpec σ lam ↔ ∀ j, star (lam j) = lam (σ j) := Iff.rfl
/-- Characterization of `Papers.arxiv_2301_05504.IsConjugatePairedSpec`. -/
@[simp, grind =] theorem isConjugatePairedSpec_iff (lam : Fin r → ℂ) :
    IsConjugatePairedSpec σ lam ↔ ∀ j, star (lam j) = lam (σ j) := Iff.rfl
end Predicates

/-- Unconditional conjugate-pair preservation: for `σ * σ = 1`, any `sgn` and `μ : Fin r → ℝ`,
`dmdFilterDecode σ sgn μ` satisfies `IsConjugatePairedSpec σ`. -/
theorem isConjugatePairedSpec_dmdFilterDecode {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ * σ = 1)
    (sgn μ : Fin r → ℝ) : IsConjugatePairedSpec σ (dmdFilterDecode σ sgn μ) := by
  intro j; have hinv := invol_apply hσ
  rcases lt_trichotomy j (σ j) with hlt | heq | hgt
  · simp [dmdFilterDecode_apply, hlt, not_lt.mpr hlt.le, hinv]
  · have hσj : σ j = j := heq.symm; simp [dmdFilterDecode_apply, hσj, Complex.conj_ofReal]
  · simp [dmdFilterDecode_apply, not_lt.mpr hgt.le, hgt, hinv]

/-- Conjugate-pair transfer from reduced eigenvectors `W` through real `X'`, `V_r`, and `s`. -/
theorem isConjugatePairedModes_dmdModeMatrix {n q r k : ℕ} {σ : Equiv.Perm (Fin k)}
    (X' : Matrix (Fin n) (Fin q) ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) (s : Fin r → ℝ)
    {W : Matrix (Fin r) (Fin k) ℂ} (hW : IsConjugatePairedModes σ W) :
    IsConjugatePairedModes σ (dmdModeMatrix (X'.map Complex.ofReal)
      (V_r.map Complex.ofReal) (fun i ↦ (s i : ℂ)) W) := by
  intro a j; rw [dmdModeMatrix_def]
  set M : Matrix (Fin n) (Fin r) ℝ := X' * V_r * Matrix.diagonal (fun i ↦ (s i)⁻¹)
  have hMC : (X'.map Complex.ofReal) * (V_r.map Complex.ofReal) *
      Matrix.diagonal (fun i ↦ ((s i : ℂ))⁻¹) = M.map Complex.ofReal := by
    ext x y; simp only [M, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, apply_ite Complex.ofReal,
      Complex.ofReal_zero]
  rw [hMC, Matrix.mul_apply, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [star_mul, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    hW b j, mul_comm]

private lemma map_star_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℂ)
    (N : Matrix (Fin b) (Fin c) ℂ) : (M * N).map star = M.map star * N.map star := by
  ext i j; simp [Matrix.mul_apply]

/-- Entrywise complex conjugation commutes with the Moore–Penrose pseudoinverse. -/
theorem pinv_map_conj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A.map star).pinv = A.pinv.map star := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hh : ∀ {a : ℕ} {H : Matrix (Fin a) (Fin a) ℂ},
      H.IsHermitian → (H.map star).IsHermitian := fun hH ↦ by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    simpa only [Matrix.conjTranspose_apply, star_star] using
      congrArg star (congrFun (congrFun hH.eq i) j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_star_mul, ← map_star_mul, Matrix.mul_pinv_mul_self]
  · rw [← map_star_mul, ← map_star_mul, Matrix.pinv_mul_self_mul_pinv]
  · rw [← map_star_mul]; exact hh (Matrix.isHermitian_mul_pinv A)
  · rw [← map_star_mul]; exact hh (Matrix.isHermitian_pinv_mul A)

private lemma permMatrix_mul_permMatrix_ct {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    let P : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
    P * Pᴴ = 1 := by
  intro P; ext i j; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (σ.symm j)]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hk; have hne : j ≠ σ k := fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h.symm); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pinv_mul_unitary_right {n r : ℕ} (Phi : Matrix (Fin n) (Fin r) ℂ)
    {P : Matrix (Fin r) (Fin r) ℂ} (hPP : P * Pᴴ = 1) : (Phi * P).pinv = Pᴴ * Phi.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hL : (Phi * P) * (Pᴴ * Phi.pinv) = Phi * Phi.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, Matrix.one_mul]
  have hR : (Pᴴ * Phi.pinv) * (Phi * P) = Pᴴ * (Phi.pinv * Phi) * P := by
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Phi * P) * (Pᴴ * Phi.pinv) * (Phi * P) = (Phi * Phi.pinv) * (Phi * P) := by rw [hL]
      _ = (Phi * Phi.pinv * Phi) * P := by simp only [Matrix.mul_assoc]
      _ = Phi * P := by rw [Matrix.mul_pinv_mul_self]
  · calc (Pᴴ * Phi.pinv) * (Phi * P) * (Pᴴ * Phi.pinv)
        = Pᴴ * (Phi.pinv * Phi) * (P * Pᴴ) * Phi.pinv := by simp only [Matrix.mul_assoc]
      _ = Pᴴ * (Phi.pinv * Phi * Phi.pinv) := by
          rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pᴴ * Phi.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hL]; exact Matrix.isHermitian_mul_pinv Phi
  · rw [hR]; simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.isHermitian_mul_mul_conjTranspose Pᴴ (Matrix.isHermitian_pinv_mul Phi)
/-- **Real-state preservation theorem**: if `σ * σ = 1`, `IsConjugatePairedModes σ Phi`, and
`IsConjugatePairedSpec σ lam`, every entry of `Phi * (Matrix.diagonal lam) ^ p * Phi.pinv` has
zero imaginary part. -/
theorem im_mul_diagonal_pow_mul_pinv_eq_zero {n r : ℕ} {σ : Equiv.Perm (Fin r)}
    (hσ : σ * σ = 1) {Phi : Matrix (Fin n) (Fin r) ℂ} (hPhi : IsConjugatePairedModes σ Phi)
    {lam : Fin r → ℂ} (hlam : IsConjugatePairedSpec σ lam) (p : ℕ) (a b : Fin n) :
    ((Phi * (Matrix.diagonal lam) ^ p * Phi.pinv) a b).im = 0 := by
  have hinv := invol_apply hσ
  let P : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hPhiStar : Phi.map star = Phi * P := by
    ext x j; rw [Matrix.map_apply, hPhi x j, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · simp [P]
    · intro k _ hk; simp [P, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPinvStar : Phi.pinv.map star = Pᴴ * Phi.pinv := by
    rw [← pinv_map_conj, hPhiStar, pinv_mul_unitary_right Phi (permMatrix_mul_permMatrix_ct σ)]
  have hPowStar : ((Matrix.diagonal lam) ^ p).map star =
      Matrix.diagonal fun j ↦ (lam (σ j)) ^ p := by
    rw [Matrix.diagonal_pow]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.map_apply, Matrix.diagonal_apply, ↓reduceIte, Pi.pow_apply,
        star_pow, hlam i]
    · simp [hij]
  have hDiagConj : P * (Matrix.diagonal fun j ↦ (lam (σ j)) ^ p) * Pᴴ =
      (Matrix.diagonal lam) ^ p := by
    rw [Matrix.diagonal_pow]; ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp [hinv]
      · have hne : j ≠ i := fun h ↦ hij h.symm; simp [hinv, hij, hne]
    · intro k _ hk; have hne : i ≠ σ k := fun h ↦ hk (by rw [h, hinv]); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEq : (Phi * (Matrix.diagonal lam) ^ p * Phi.pinv).map star =
      Phi * (Matrix.diagonal lam) ^ p * Phi.pinv := by
    rw [map_star_mul, map_star_mul, hPhiStar, hPowStar, hPinvStar]
    calc (Phi * P) * (Matrix.diagonal fun j ↦ (lam (σ j)) ^ p) * (Pᴴ * Phi.pinv)
        = Phi * (P * (Matrix.diagonal fun j ↦ (lam (σ j)) ^ p) * Pᴴ) * Phi.pinv := by
          simp only [Matrix.mul_assoc]
      _ = Phi * (Matrix.diagonal lam) ^ p * Phi.pinv := by rw [hDiagConj]
  have hab := congrFun (congrFun hEq a) b
  rw [Matrix.map_apply, Complex.star_def, Complex.conj_eq_iff_im] at hab; exact hab
/-- Complexification of `(Phi * (Matrix.diagonal lam) ^ p * Phi.pinv).map Complex.re` recovers
`Phi * (Matrix.diagonal lam) ^ p * Phi.pinv` identically. -/
theorem map_ofReal_map_re_mul_diagonal_pow_mul_pinv {n r : ℕ} {σ : Equiv.Perm (Fin r)}
    (hσ : σ * σ = 1) {Phi : Matrix (Fin n) (Fin r) ℂ} (hPhi : IsConjugatePairedModes σ Phi)
    {lam : Fin r → ℂ} (hlam : IsConjugatePairedSpec σ lam) (p : ℕ) :
    ((Phi * (Matrix.diagonal lam) ^ p * Phi.pinv).map Complex.re).map Complex.ofReal =
      Phi * (Matrix.diagonal lam) ^ p * Phi.pinv := by
  ext a b; rw [Matrix.map_apply, Matrix.map_apply]
  exact Complex.ext rfl (by simp [im_mul_diagonal_pow_mul_pinv_eq_zero hσ hPhi hlam p a b])
end RealStatePreservation

/-! ### 4. DMDEnKF augmented state, operators, cross-covariance update, and spectral trapping -/

section DMDEnKFAlgorithm

open scoped ComplexOrder

section SliceAndCov
variable {n r : ℕ} {R : Type*}
/-- Extracts the `n`-dimensional physical state slice `z^{1:n}` from `z : Fin (n + r) → R`. -/
def dmdEnkfStateSlice (z : Fin (n + r) → R) : Fin n → R := fun i ↦ z (finSumFinEquiv (Sum.inl i))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfStateSlice`. -/
theorem dmdEnkfStateSlice_def (z : Fin (n + r) → R) :
    dmdEnkfStateSlice z = fun i ↦ z (finSumFinEquiv (Sum.inl i)) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfStateSlice`. -/
@[simp, grind =] theorem dmdEnkfStateSlice_apply (z : Fin (n + r) → R) (i : Fin n) :
    dmdEnkfStateSlice z i = z (finSumFinEquiv (Sum.inl i)) := rfl
/-- Extracts the `r`-dimensional parameter slice `z^{n+1:n+r}` from `z : Fin (n + r) → R`. -/
def dmdEnkfParamSlice (z : Fin (n + r) → R) : Fin r → R := fun j ↦ z (finSumFinEquiv (Sum.inr j))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfParamSlice`. -/
theorem dmdEnkfParamSlice_def (z : Fin (n + r) → R) :
    dmdEnkfParamSlice z = fun j ↦ z (finSumFinEquiv (Sum.inr j)) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfParamSlice`. -/
@[simp, grind =] theorem dmdEnkfParamSlice_apply (z : Fin (n + r) → R) (j : Fin r) :
    dmdEnkfParamSlice z j = z (finSumFinEquiv (Sum.inr j)) := rfl
/-- Contiguous slice `z^{i:j}` for `i ≤ j < n + r`. -/
def dmdEnkfSlice (i j : ℕ) (_hij : i ≤ j) (hj : j < n + r) (z : Fin (n + r) → R) :
    Fin (j + 1 - i) → R := fun k ↦ z ⟨i + k.1, by omega⟩
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfSlice`. -/
theorem dmdEnkfSlice_def (i j : ℕ) (hij : i ≤ j) (hj : j < n + r) (z : Fin (n + r) → R) :
    dmdEnkfSlice i j hij hj z = fun k ↦ z ⟨i + k.1, by omega⟩ := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfSlice`. -/
@[simp, grind =] theorem dmdEnkfSlice_apply (i j : ℕ) (hij : i ≤ j) (hj : j < n + r)
    (z : Fin (n + r) → R) (k : Fin (j + 1 - i)) :
    dmdEnkfSlice i j hij hj z k = z ⟨i + k.1, by omega⟩ := rfl
/-- Augmented joint state-parameter vector `[x; μ]` on `Fin (n + r)`. -/
def dmdEnkfAugment (x : Fin n → R) (μ : Fin r → R) : Fin (n + r) → R :=
  Sum.elim x μ ∘ finSumFinEquiv.symm
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfAugment`. -/
theorem dmdEnkfAugment_def (x : Fin n → R) (μ : Fin r → R) :
    dmdEnkfAugment x μ = Sum.elim x μ ∘ finSumFinEquiv.symm := rfl
/-- State-block coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfAugment`. -/
theorem dmdEnkfAugment_apply_inl (x : Fin n → R) (μ : Fin r → R) (i : Fin n) :
    dmdEnkfAugment x μ (finSumFinEquiv (Sum.inl i)) = x i := by
  rw [dmdEnkfAugment_def, Function.comp_apply, Equiv.symm_apply_apply]; rfl
/-- Parameter-block coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfAugment`. -/
theorem dmdEnkfAugment_apply_inr (x : Fin n → R) (μ : Fin r → R) (j : Fin r) :
    dmdEnkfAugment x μ (finSumFinEquiv (Sum.inr j)) = μ j := by
  rw [dmdEnkfAugment_def, Function.comp_apply, Equiv.symm_apply_apply]; rfl
/-- State-block `Fin.castAdd` evaluation of `Papers.arxiv_2301_05504.dmdEnkfAugment`. -/
@[simp, grind =] theorem dmdEnkfAugment_apply_castAdd (x : Fin n → R) (μ : Fin r → R) (i : Fin n) :
    dmdEnkfAugment x μ (Fin.castAdd r i) = x i := by
  rw [← finSumFinEquiv_apply_left]; exact dmdEnkfAugment_apply_inl x μ i
/-- Parameter-block `Fin.natAdd` evaluation of `Papers.arxiv_2301_05504.dmdEnkfAugment`. -/
@[simp, grind =] theorem dmdEnkfAugment_apply_natAdd (x : Fin n → R) (μ : Fin r → R) (j : Fin r) :
    dmdEnkfAugment x μ (Fin.natAdd n j) = μ j := by
  rw [← finSumFinEquiv_apply_right]; exact dmdEnkfAugment_apply_inr x μ j
/-- Extracting `dmdEnkfStateSlice` from `dmdEnkfAugment x μ` recovers `x`. -/
@[simp, grind =] theorem dmdEnkfStateSlice_dmdEnkfAugment (x : Fin n → R) (μ : Fin r → R) :
    dmdEnkfStateSlice (dmdEnkfAugment x μ) = x := by
  ext i; rw [dmdEnkfStateSlice_apply, dmdEnkfAugment_apply_inl]
/-- Extracting `dmdEnkfParamSlice` from `dmdEnkfAugment x μ` recovers `μ`. -/
@[simp, grind =] theorem dmdEnkfParamSlice_dmdEnkfAugment (x : Fin n → R) (μ : Fin r → R) :
    dmdEnkfParamSlice (dmdEnkfAugment x μ) = μ := by
  ext j; rw [dmdEnkfParamSlice_apply, dmdEnkfAugment_apply_inr]
/-- Augmenting `dmdEnkfStateSlice z` and `dmdEnkfParamSlice z` recovers `z`. -/
@[simp, grind =] theorem dmdEnkfAugment_slices (z : Fin (n + r) → R) :
    dmdEnkfAugment (dmdEnkfStateSlice z) (dmdEnkfParamSlice z) = z := by
  ext k; rcases (finSumFinEquiv (m := n) (n := r)).surjective k with ⟨i | j, rfl⟩
  · rw [dmdEnkfAugment_apply_inl, dmdEnkfStateSlice_apply]
  · rw [dmdEnkfAugment_apply_inr, dmdEnkfParamSlice_apply]
/-- When `0 < n`, `dmdEnkfSlice 0 (n - 1)` agrees with `dmdEnkfStateSlice`. -/
theorem dmdEnkfSlice_state (_hn : 0 < n) (z : Fin (n + r) → R) (k : Fin (n - 1 + 1 - 0)) :
    dmdEnkfSlice 0 (n - 1) (Nat.zero_le _) (by omega) z k =
      dmdEnkfStateSlice z ⟨k.1, by omega⟩ := by
  rw [dmdEnkfSlice_apply, dmdEnkfStateSlice_apply]; congr 1; ext
  simp [finSumFinEquiv, Fin.addCases]
/-- When `0 < r`, `dmdEnkfSlice n (n + r - 1)` agrees with `dmdEnkfParamSlice`. -/
theorem dmdEnkfSlice_param (_hr : 0 < r) (z : Fin (n + r) → R) (k : Fin (n + r - 1 + 1 - n)) :
    dmdEnkfSlice n (n + r - 1) (by omega) (by omega) z k =
      dmdEnkfParamSlice z ⟨k.1, by omega⟩ := by
  rw [dmdEnkfSlice_apply, dmdEnkfParamSlice_apply]; rfl
end SliceAndCov

/-- Spin-up prediction residual covariance `m⁻¹ • ((X' - A_spin * X) * (X' - A_spin * X)ᵀ)`. -/
noncomputable def dmdEnkfSpinUpResidualCov {n q : ℕ} (m : ℕ)
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A_spin : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (m : ℝ)⁻¹ • ((X' - A_spin * X) * (X' - A_spin * X)ᵀ)
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfSpinUpResidualCov`. -/
theorem dmdEnkfSpinUpResidualCov_def {n q : ℕ} (m : ℕ) (X X' : Matrix (Fin n) (Fin q) ℝ)
    (A_spin : Matrix (Fin n) (Fin n) ℝ) : dmdEnkfSpinUpResidualCov m X X' A_spin =
      (m : ℝ)⁻¹ • ((X' - A_spin * X) * (X' - A_spin * X)ᵀ) := rfl
/-- `Papers.arxiv_2301_05504.dmdEnkfSpinUpResidualCov` is symmetric positive semidefinite. -/
theorem posSemidef_dmdEnkfSpinUpResidualCov {n q : ℕ} (m : ℕ) (X X' : Matrix (Fin n) (Fin q) ℝ)
    (A_spin : Matrix (Fin n) (Fin n) ℝ) :
    (dmdEnkfSpinUpResidualCov m X X' A_spin).PosSemidef := by
  rw [dmdEnkfSpinUpResidualCov_def]
  have hGram : ((X' - A_spin * X) * (X' - A_spin * X)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (X' - A_spin * X)
  exact hGram.smul (inv_nonneg.mpr (Nat.cast_nonneg m))

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  cases nonempty_fintype α; cases nonempty_fintype β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]) fun x ↦ ?_
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, star_trivial]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (by simpa using hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

private lemma posDef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  cases nonempty_fintype α; cases nonempty_fintype β
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]) fun x hx ↦ ?_
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, star_trivial]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun | Sum.inl a => congrFun h.1 a | Sum.inr b => congrFun h.2 b)
  rcases hne with hL | hR
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos hL)
      (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  · exact add_pos_of_nonneg_of_pos
      (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hD.dotProduct_mulVec_pos hR)

section InitAndLambda
variable {n r : ℕ}
/-- Initial joint covariance matrix `P₀ = diag(C, α₂ I_r)` on `Fin (n + r)` (lines 395–401). -/
def dmdEnkfInitCov (C : Matrix (Fin n) (Fin n) ℝ) (α₂ : ℝ) :
    Matrix (Fin (n + r)) (Fin (n + r)) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := n) (n := r)) (finSumFinEquiv (m := n) (n := r))
    (Matrix.fromBlocks C 0 0 (α₂ • (1 : Matrix (Fin r) (Fin r) ℝ)))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfInitCov`. -/
theorem dmdEnkfInitCov_def (C : Matrix (Fin n) (Fin n) ℝ) (α₂ : ℝ) :
    dmdEnkfInitCov (r := r) C α₂ = Matrix.reindex (finSumFinEquiv (m := n) (n := r))
      (finSumFinEquiv (m := n) (n := r))
      (Matrix.fromBlocks C 0 0 (α₂ • (1 : Matrix (Fin r) (Fin r) ℝ))) := rfl
/-- Positive semidefiniteness of `Papers.arxiv_2301_05504.dmdEnkfInitCov` when `C.PosSemidef`
and `0 ≤ α₂`. -/
theorem posSemidef_dmdEnkfInitCov {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {α₂ : ℝ} (hα₂ : 0 ≤ α₂) : (dmdEnkfInitCov (r := r) C α₂).PosSemidef := by
  rw [dmdEnkfInitCov_def, Matrix.reindex_apply]
  exact (posSemidef_fromBlocks_diag hC (Matrix.PosDef.one.posSemidef.smul hα₂)).submatrix _
/-- Positive definiteness of `Papers.arxiv_2301_05504.dmdEnkfInitCov` when `C.PosDef` and
`0 < α₂`. -/
theorem posDef_dmdEnkfInitCov {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {α₂ : ℝ} (hα₂ : 0 < α₂) : (dmdEnkfInitCov (r := r) C α₂).PosDef := by
  rw [dmdEnkfInitCov_def, Matrix.reindex_apply]
  exact (posDef_fromBlocks_diag hC (Matrix.PosDef.one.smul hα₂)).submatrix
    (finSumFinEquiv (m := n) (n := r)).symm.injective

/-- Temporal-mode diagonal matrix `Λ_{z_k}`. -/
noncomputable def dmdEnkfLambdaMat (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    (z : Fin (n + r) → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (dmdFilterDecode σ sgn (dmdEnkfParamSlice z))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfLambdaMat`. -/
theorem dmdEnkfLambdaMat_def (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    (z : Fin (n + r) → ℝ) :
    dmdEnkfLambdaMat σ sgn z = Matrix.diagonal (dmdFilterDecode σ sgn (dmdEnkfParamSlice z)) :=
  rfl
/-- Entrywise evaluation of `Papers.arxiv_2301_05504.dmdEnkfLambdaMat`. -/
@[simp, grind =] theorem dmdEnkfLambdaMat_apply (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    (z : Fin (n + r) → ℝ) (i j : Fin r) :
    dmdEnkfLambdaMat σ sgn z i j =
      if i = j then dmdFilterDecode σ sgn (dmdEnkfParamSlice z) i else 0 :=
  Matrix.diagonal_apply _ i j
end InitAndLambda

private lemma dmdEnkfLambdaMat_swap_fin_two (sgn : Fin 2 → ℝ) (μ : Fin 2 → ℝ) :
    dmdFilterDecode (Equiv.swap 0 1) sgn μ 0 = polarReconstruct (μ 0) (μ 1) ∧
      dmdFilterDecode (Equiv.swap 0 1) sgn μ 1 = star (polarReconstruct (μ 0) (μ 1)) :=
  ⟨by rw [dmdFilterDecode_apply]; simp, by rw [dmdFilterDecode_apply]; simp⟩

private lemma dmdEnkfLambdaMat_rot_pi64 (sgn : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    let μ : Fin 2 → ℝ := ![1, Real.pi / 64]
    dmdEnkfLambdaMat (Equiv.swap 0 1) sgn (dmdEnkfAugment x μ) =
      Matrix.diagonal ![Complex.exp (((Real.pi / 64 : ℝ) : ℂ) * Complex.I),
        Complex.exp (-((Real.pi / 64 : ℝ) : ℂ) * Complex.I)] := by
  intro μ; obtain ⟨hd0, hd1⟩ := dmdEnkfLambdaMat_swap_fin_two sgn μ
  have h0 : dmdFilterDecode (Equiv.swap 0 1) sgn μ 0 =
      Complex.exp (((Real.pi / 64 : ℝ) : ℂ) * Complex.I) := by
    rw [hd0, polarReconstruct_def]; simp [μ]
  have h1 : dmdFilterDecode (Equiv.swap 0 1) sgn μ 1 =
      Complex.exp (-((Real.pi / 64 : ℝ) : ℂ) * Complex.I) := by
    rw [hd1, star_polarReconstruct, polarReconstruct_def]
    simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_mul]
    congr 1; push_cast; ring
  ext i j; rw [dmdEnkfLambdaMat_apply, Matrix.diagonal_apply, dmdEnkfParamSlice_dmdEnkfAugment]
  fin_cases i <;> fin_cases j <;> split_ifs <;> first | rfl | exact h0 | exact h1

/-- **Erratum 3 counterexample**: for `rotMat2 (π / 64)` (`r = 2`,
`σ = Equiv.swap 0 1`, `μ = ![1, π / 64]`), `(dmdEnkfLambdaMat σ sgn z 0 0).im = sin (π / 64) ≠ 0`,
while `rotModeMatrix * dmdEnkfLambdaMat σ sgn z * rotModeMatrix.pinv` has zero imaginary part
everywhere and recovers `rotMat2 (π / 64)`. -/
theorem dmdEnkfLambdaMat_not_real_fin_two (x : Fin 2 → ℝ) (sgn : Fin 2 → ℝ) :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let μ : Fin 2 → ℝ := ![1, Real.pi / 64]
    let z : Fin (2 + 2) → ℝ := dmdEnkfAugment x μ
    (dmdEnkfLambdaMat σ sgn z 0 0).im = Real.sin (Real.pi / 64) ∧
      (dmdEnkfLambdaMat σ sgn z 0 0).im ≠ 0 ∧
      (rotModeMatrix * dmdEnkfLambdaMat σ sgn z * rotModeMatrix.pinv).map Complex.re =
        rotMat2 (Real.pi / 64) ∧
      ∀ a b : Fin 2,
        ((rotModeMatrix * dmdEnkfLambdaMat σ sgn z * rotModeMatrix.pinv) a b).im = 0 := by
  intro σ μ z; have hdiag := dmdEnkfLambdaMat_rot_pi64 sgn x
  have him_exp : (Complex.exp (((Real.pi / 64 : ℝ) : ℂ) * Complex.I)).im =
      Real.sin (Real.pi / 64) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have him : (dmdEnkfLambdaMat σ sgn z 0 0).im = Real.sin (Real.pi / 64) := by
    rw [show dmdEnkfLambdaMat σ sgn z = _ from hdiag, Matrix.diagonal_apply]
    simp only [↓reduceIte, Matrix.cons_val_zero]; exact him_exp
  have hsin_ne : Real.sin (Real.pi / 64) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
  have hprod : rotModeMatrix * dmdEnkfLambdaMat σ sgn z * rotModeMatrix.pinv =
      (rotMat2 (Real.pi / 64)).map Complex.ofReal := by
    rw [show dmdEnkfLambdaMat σ sgn z = _ from hdiag,
      Matrix.IsUnit.pinv_eq_inv isUnit_rotModeMatrix]
    exact rotModeMatrix_mul_diagonal_mul_inv (Real.pi / 64)
  refine ⟨him, him.symm ▸ hsin_ne, ?_, fun a b ↦ by rw [hprod]; simp⟩
  rw [hprod]; ext a b; simp

section CovAndProp
variable {n r : ℕ}
/-- Real block-diagonal propagation matrix `diag(Re (Φ Λ_z Φ⁺), I_r)`. -/
noncomputable def dmdEnkfPropRealMat (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) : Matrix (Fin (n + r)) (Fin (n + r)) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := n) (n := r)) (finSumFinEquiv (m := n) (n := r))
    (Matrix.fromBlocks ((Phi * dmdEnkfLambdaMat σ sgn z * Phi.pinv).map Complex.re) 0 0 1)
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfPropRealMat`. -/
theorem dmdEnkfPropRealMat_def (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) :
    dmdEnkfPropRealMat Phi σ sgn z = Matrix.reindex (finSumFinEquiv (m := n) (n := r))
      (finSumFinEquiv (m := n) (n := r))
      (Matrix.fromBlocks ((Phi * dmdEnkfLambdaMat σ sgn z * Phi.pinv).map Complex.re) 0 0 1) := rfl
/-- Nonlinear state-parameter propagation map `F(z) = dmdEnkfPropRealMat Phi σ sgn z *ᵥ z`. -/
noncomputable def dmdEnkfPropMap (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) : Fin (n + r) → ℝ := dmdEnkfPropRealMat Phi σ sgn z *ᵥ z
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfPropMap`. -/
theorem dmdEnkfPropMap_def (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) :
    dmdEnkfPropMap Phi σ sgn z = dmdEnkfPropRealMat Phi σ sgn z *ᵥ z := rfl
private lemma reindex_finSumFinEquiv_mulVec {R : Type*} [Semiring R]
    (M : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) R) (z : Fin (n + r) → R) (x : Fin n ⊕ Fin r) :
    (Matrix.reindex (finSumFinEquiv (m := n) (n := r))
        (finSumFinEquiv (m := n) (n := r)) M *ᵥ z) ((finSumFinEquiv (m := n) (n := r)) x) =
      (M *ᵥ (z ∘ finSumFinEquiv (m := n) (n := r))) x := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← (finSumFinEquiv (m := n) (n := r)).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [Matrix.reindex_apply]
/-- State slice of `dmdEnkfPropMap`: applies `Re (Phi * Λ_z * Phi.pinv)` to
`dmdEnkfStateSlice z`. -/
theorem dmdEnkfStateSlice_dmdEnkfPropMap (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) :
    dmdEnkfStateSlice (dmdEnkfPropMap Phi σ sgn z) =
      (Phi * dmdEnkfLambdaMat σ sgn z * Phi.pinv).map Complex.re *ᵥ dmdEnkfStateSlice z := by
  ext i; rw [dmdEnkfStateSlice_apply, dmdEnkfPropMap_def, dmdEnkfPropRealMat_def,
    reindex_finSumFinEquiv_mulVec, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; rfl
/-- Parameter slice of `dmdEnkfPropMap`: deterministic propagation preserves parameters. -/
@[simp, grind =] theorem dmdEnkfParamSlice_dmdEnkfPropMap (Phi : Matrix (Fin n) (Fin r) ℂ)
    (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) :
    dmdEnkfParamSlice (dmdEnkfPropMap Phi σ sgn z) = dmdEnkfParamSlice z := by
  ext j; rw [dmdEnkfParamSlice_apply, dmdEnkfPropMap_def, dmdEnkfPropRealMat_def,
    reindex_finSumFinEquiv_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]; rfl
/-- Block-diagonal process noise covariance `Q_k = diag(α₁ I_n, α₂ I_r)`. -/
def dmdEnkfProcessCov (α₁ α₂ : ℝ) : Matrix (Fin (n + r)) (Fin (n + r)) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := n) (n := r)) (finSumFinEquiv (m := n) (n := r))
    (Matrix.fromBlocks (α₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (α₂ • (1 : Matrix (Fin r) (Fin r) ℝ)))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfProcessCov`. -/
theorem dmdEnkfProcessCov_def (α₁ α₂ : ℝ) :
    dmdEnkfProcessCov (n := n) (r := r) α₁ α₂ = Matrix.reindex (finSumFinEquiv (m := n) (n := r))
      (finSumFinEquiv (m := n) (n := r)) (Matrix.fromBlocks
        (α₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (α₂ • (1 : Matrix (Fin r) (Fin r) ℝ))) := rfl
/-- Positive semidefiniteness of `Papers.arxiv_2301_05504.dmdEnkfProcessCov` when `0 ≤ α₁` and
`0 ≤ α₂`. -/
theorem posSemidef_dmdEnkfProcessCov {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) :
    (dmdEnkfProcessCov (n := n) (r := r) α₁ α₂).PosSemidef := by
  rw [dmdEnkfProcessCov_def, Matrix.reindex_apply]
  exact (posSemidef_fromBlocks_diag (Matrix.PosDef.one.posSemidef.smul h₁)
    (Matrix.PosDef.one.posSemidef.smul h₂)).submatrix _
/-- Positive definiteness of `Papers.arxiv_2301_05504.dmdEnkfProcessCov` when `0 < α₁` and
`0 < α₂`. -/
theorem posDef_dmdEnkfProcessCov {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    (dmdEnkfProcessCov (n := n) (r := r) α₁ α₂).PosDef := by
  rw [dmdEnkfProcessCov_def, Matrix.reindex_apply]
  exact (posDef_fromBlocks_diag (Matrix.PosDef.one.smul h₁)
    (Matrix.PosDef.one.smul h₂)).submatrix (finSumFinEquiv (m := n) (n := r)).symm.injective
/-- Parameter-block variances in `dmdEnkfProcessCov α₁ α₂` are smaller than state variances. -/
theorem dmdEnkfProcessCov_param_lt_state {α₁ α₂ : ℝ} (hα : α₂ < α₁) (i : Fin n) (j : Fin r) :
    dmdEnkfProcessCov (n := n) (r := r) α₁ α₂ (finSumFinEquiv (Sum.inr j))
        (finSumFinEquiv (Sum.inr j)) < dmdEnkfProcessCov (n := n) (r := r) α₁ α₂
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl i)) := by
  simpa [dmdEnkfProcessCov_def, Matrix.reindex_apply] using hα
end CovAndProp
/-- Observation operator `[I_n | 0] : Matrix (Fin n) (Fin (n + r)) ℝ`. -/
def dmdEnkfObsMatrix (n r : ℕ) : Matrix (Fin n) (Fin (n + r)) ℝ :=
  Matrix.of fun i k ↦ match (finSumFinEquiv (m := n) (n := r)).symm k with
    | Sum.inl i' => if i = i' then 1 else 0 | Sum.inr _ => 0
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfObsMatrix`. -/
theorem dmdEnkfObsMatrix_def (n r : ℕ) : dmdEnkfObsMatrix n r = Matrix.of fun i k ↦
    match (finSumFinEquiv (m := n) (n := r)).symm k with
    | Sum.inl i' => if i = i' then 1 else 0 | Sum.inr _ => 0 := rfl
/-- Evaluation of `dmdEnkfObsMatrix` on the state block. -/
theorem dmdEnkfObsMatrix_apply_inl (n r : ℕ) (i i' : Fin n) :
    dmdEnkfObsMatrix n r i (finSumFinEquiv (Sum.inl i')) = if i = i' then 1 else 0 := by
  rw [dmdEnkfObsMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]
/-- Evaluation of `dmdEnkfObsMatrix` on the parameter block. -/
theorem dmdEnkfObsMatrix_apply_inr (n r : ℕ) (i : Fin n) (j : Fin r) :
    dmdEnkfObsMatrix n r i (finSumFinEquiv (Sum.inr j)) = 0 := by
  rw [dmdEnkfObsMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]
/-- Evaluation of `dmdEnkfObsMatrix` on `Fin.castAdd`. -/
@[simp, grind =] theorem dmdEnkfObsMatrix_apply_castAdd (n r : ℕ) (i i' : Fin n) :
    dmdEnkfObsMatrix n r i (Fin.castAdd r i') = if i = i' then 1 else 0 := by
  rw [← finSumFinEquiv_apply_left]; exact dmdEnkfObsMatrix_apply_inl n r i i'
/-- Evaluation of `dmdEnkfObsMatrix` on `Fin.natAdd`. -/
@[simp, grind =] theorem dmdEnkfObsMatrix_apply_natAdd (n r : ℕ) (i : Fin n) (j : Fin r) :
    dmdEnkfObsMatrix n r i (Fin.natAdd n j) = 0 := by
  rw [← finSumFinEquiv_apply_right]; exact dmdEnkfObsMatrix_apply_inr n r i j
/-- Multiplication by `dmdEnkfObsMatrix n r` extracts `dmdEnkfStateSlice z`. -/
@[simp, grind =] theorem dmdEnkfObsMatrix_mulVec (n r : ℕ) (z : Fin (n + r) → ℝ) :
    dmdEnkfObsMatrix n r *ᵥ z = dmdEnkfStateSlice z := by
  ext i; rw [Matrix.mulVec, dotProduct, ← (finSumFinEquiv (m := n) (n := r)).sum_comp,
    Fintype.sum_sum_type, dmdEnkfStateSlice_apply]
  simp only [dmdEnkfObsMatrix_apply_inl, dmdEnkfObsMatrix_apply_inr, zero_mul,
    Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
section StepAndForecast
variable {N n r : ℕ} (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
/-- Combined one-step DMDEnKF forecast-and-analysis update built directly on `enkfOneStep`. -/
noncomputable def dmdEnkfStep (R : Matrix (Fin n) (Fin n) ℝ)
    (zPrev w : Fin N → Fin (n + r) → ℝ) (y : Fin n → ℝ) (v : Fin N → Fin n → ℝ) :
    Fin N → Fin (n + r) → ℝ :=
  enkfOneStep (dmdEnkfPropMap Phi σ sgn) (dmdEnkfObsMatrix n r) R zPrev w y v
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfStep`. -/
theorem dmdEnkfStep_def (R : Matrix (Fin n) (Fin n) ℝ) (zPrev w : Fin N → Fin (n + r) → ℝ)
    (y : Fin n → ℝ) (v : Fin N → Fin n → ℝ) : dmdEnkfStep Phi σ sgn R zPrev w y v =
    enkfOneStep (dmdEnkfPropMap Phi σ sgn) (dmdEnkfObsMatrix n r) R zPrev w y v := rfl
/-- Memberwise evaluation of `Papers.arxiv_2301_05504.dmdEnkfStep`. -/
@[simp, grind =] theorem dmdEnkfStep_apply (R : Matrix (Fin n) (Fin n) ℝ)
    (zPrev w : Fin N → Fin (n + r) → ℝ) (y : Fin n → ℝ) (v : Fin N → Fin n → ℝ) (i : Fin N) :
    dmdEnkfStep Phi σ sgn R zPrev w y v i =
      enkfOneStep (dmdEnkfPropMap Phi σ sgn) (dmdEnkfObsMatrix n r) R zPrev w y v i := rfl
/-- `p`-step DMDEnKF forecast `Φ Λ_z^p Φ⁺ z^{1:n}`. -/
noncomputable def dmdEnkfForecast (z : Fin (n + r) → ℝ) (p : ℕ) : Fin n → ℂ :=
  (Phi * (dmdEnkfLambdaMat σ sgn z) ^ p * Phi.pinv) *ᵥ
    (fun i ↦ ((dmdEnkfStateSlice z i : ℝ) : ℂ))
/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdEnkfForecast`. -/
theorem dmdEnkfForecast_def (z : Fin (n + r) → ℝ) (p : ℕ) :
    dmdEnkfForecast Phi σ sgn z p = (Phi * (dmdEnkfLambdaMat σ sgn z) ^ p * Phi.pinv) *ᵥ
      (fun i ↦ ((dmdEnkfStateSlice z i : ℝ) : ℂ)) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.dmdEnkfForecast`. -/
@[simp, grind =] theorem dmdEnkfForecast_apply (z : Fin (n + r) → ℝ) (p : ℕ) (i : Fin n) :
    dmdEnkfForecast Phi σ sgn z p i = ((Phi * (dmdEnkfLambdaMat σ sgn z) ^ p * Phi.pinv) *ᵥ
      (fun j ↦ ((dmdEnkfStateSlice z j : ℝ) : ℂ))) i := rfl
end StepAndForecast
section HankelStepAndForecast
variable {N d n r : ℕ} (PhiH : Matrix (Fin (d * n)) (Fin r) ℂ) (σ : Equiv.Perm (Fin r))
  (sgn : Fin r → ℝ)
/-- One-step Hankel-DMDEnKF ensemble update (line 473) in delay space `Fin (d * n)`. -/
noncomputable def hankelDmdEnkfStep (R : Matrix (Fin (d * n)) (Fin (d * n)) ℝ)
    (zPrev w : Fin N → Fin (d * n + r) → ℝ) (y : Fin (d * n) → ℝ)
    (v : Fin N → Fin (d * n) → ℝ) : Fin N → Fin (d * n + r) → ℝ :=
  dmdEnkfStep PhiH σ sgn R zPrev w y v
/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelDmdEnkfStep`. -/
theorem hankelDmdEnkfStep_def (R : Matrix (Fin (d * n)) (Fin (d * n)) ℝ)
    (zPrev w : Fin N → Fin (d * n + r) → ℝ) (y : Fin (d * n) → ℝ)
    (v : Fin N → Fin (d * n) → ℝ) :
    hankelDmdEnkfStep PhiH σ sgn R zPrev w y v = dmdEnkfStep PhiH σ sgn R zPrev w y v := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.hankelDmdEnkfStep`. -/
@[simp, grind =] theorem hankelDmdEnkfStep_apply (R : Matrix (Fin (d * n)) (Fin (d * n)) ℝ)
    (zPrev w : Fin N → Fin (d * n + r) → ℝ) (y : Fin (d * n) → ℝ)
    (v : Fin N → Fin (d * n) → ℝ) (i : Fin N) : hankelDmdEnkfStep PhiH σ sgn R zPrev w y v i =
    dmdEnkfStep PhiH σ sgn R zPrev w y v i := rfl
/-- `p`-step Hankel-DMDEnKF forecast projecting `dmdEnkfForecast` onto the first `n` rows. -/
noncomputable def hankelDmdEnkfForecast (hd : 0 < d) (z : Fin (d * n + r) → ℝ) (p : ℕ) :
    Fin n → ℂ := hankelHeadProj hd (dmdEnkfForecast PhiH σ sgn z p)
/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelDmdEnkfForecast`. -/
theorem hankelDmdEnkfForecast_def (hd : 0 < d) (z : Fin (d * n + r) → ℝ) (p : ℕ) :
    hankelDmdEnkfForecast PhiH σ sgn hd z p =
      hankelHeadProj hd (dmdEnkfForecast PhiH σ sgn z p) := rfl
/-- Coordinate evaluation of `Papers.arxiv_2301_05504.hankelDmdEnkfForecast`. -/
@[simp, grind =] theorem hankelDmdEnkfForecast_apply (hd : 0 < d) (z : Fin (d * n + r) → ℝ)
    (p : ℕ) (i : Fin n) : hankelDmdEnkfForecast PhiH σ sgn hd z p i =
    dmdEnkfForecast PhiH σ sgn z p (finProdFinEquiv (⟨0, hd⟩, i)) := rfl
end HankelStepAndForecast

/-- Under an involution `σ` and conjugate-paired `Phi`, `dmdEnkfForecast` has zero imaginary
part at every coordinate and horizon `p`. -/
theorem im_dmdEnkfForecast_eq_zero {n r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ * σ = 1)
    {Phi : Matrix (Fin n) (Fin r) ℂ} (hPhi : IsConjugatePairedModes σ Phi)
    (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ) (p : ℕ) (i : Fin n) :
    (dmdEnkfForecast Phi σ sgn z p i).im = 0 := by
  rw [dmdEnkfForecast_apply, Matrix.mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have him := im_mul_diagonal_pow_mul_pinv_eq_zero hσ hPhi
    (isConjugatePairedSpec_dmdFilterDecode hσ sgn (dmdEnkfParamSlice z)) p i j
  rw [dmdEnkfLambdaMat_def]; simp [him]

/-- Exact `p`-step forecast agreement: when `A.map Complex.ofReal * Phi = Phi * dmdEnkfLambdaMat`
and `dmdEnkfStateSlice z ∈ col Phi`, `dmdEnkfForecast Phi σ sgn z p` equals
`(A ^ p) *ᵥ dmdEnkfStateSlice z`. -/
theorem dmdEnkfForecast_eq_pow_mulVec {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    (z : Fin (n + r) → ℝ) (p : ℕ)
    (hEig : A.map Complex.ofReal * Phi = Phi * dmdEnkfLambdaMat σ sgn z)
    (hRecon : Phi *ᵥ (Phi.pinv *ᵥ (fun i ↦ ((dmdEnkfStateSlice z i : ℝ) : ℂ))) =
      fun i ↦ ((dmdEnkfStateSlice z i : ℝ) : ℂ)) :
    dmdEnkfForecast Phi σ sgn z p = fun i ↦ (((A ^ p) *ᵥ dmdEnkfStateSlice z) i : ℂ) := by
  have hPow : (A.map Complex.ofReal) ^ p * Phi = Phi * (dmdEnkfLambdaMat σ sgn z) ^ p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, Matrix.mul_assoc, hEig, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hmapPow : (A.map Complex.ofReal) ^ p = (A ^ p).map Complex.ofReal :=
    ((RingHom.mapMatrix Complex.ofRealHom).map_pow A p).symm
  let v : Fin n → ℂ := fun i ↦ ((dmdEnkfStateSlice z i : ℝ) : ℂ)
  have hcalc : (Phi * (dmdEnkfLambdaMat σ sgn z) ^ p * Phi.pinv) *ᵥ v =
      ((A ^ p).map Complex.ofReal) *ᵥ v := calc
    (Phi * (dmdEnkfLambdaMat σ sgn z) ^ p * Phi.pinv) *ᵥ v
        = (Phi * (dmdEnkfLambdaMat σ sgn z) ^ p) *ᵥ (Phi.pinv *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = ((A.map Complex.ofReal) ^ p * Phi) *ᵥ (Phi.pinv *ᵥ v) := by rw [hPow]
    _ = (A.map Complex.ofReal) ^ p *ᵥ (Phi *ᵥ (Phi.pinv *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
    _ = ((A ^ p).map Complex.ofReal) *ᵥ v := by rw [hRecon, hmapPow]
  rw [dmdEnkfForecast_def, hcalc]; ext i; simp [v, Matrix.mulVec, dotProduct]

/-- Exact `p`-step Hankel-DMDEnKF forecast recovery projecting via `hankelHeadProj`. -/
theorem hankelDmdEnkfForecast_eq_pow_mulVec {d n r m : ℕ} (hd1 : 1 ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : ℕ → Fin n → ℝ)
    (PhiH : Matrix (Fin (d * n)) (Fin r) ℂ) (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    (z : Fin (d * n + r) → ℝ) (j : Fin (m - d)) (p : ℕ)
    (hz : dmdEnkfStateSlice z = fun idx ↦ hankelDataMatrix m hd1 x idx j)
    (hEig : (hankelBlockDiagOp d A).map Complex.ofReal * PhiH =
      PhiH * dmdEnkfLambdaMat σ sgn z)
    (hRecon : PhiH *ᵥ (PhiH.pinv *ᵥ (fun idx ↦ ((dmdEnkfStateSlice z idx : ℝ) : ℂ))) =
      fun idx ↦ ((dmdEnkfStateSlice z idx : ℝ) : ℂ)) :
    hankelDmdEnkfForecast PhiH σ sgn (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) z p =
      fun i ↦ (((A ^ p) *ᵥ x (d - 1 + j.1)) i : ℂ) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  rw [hankelDmdEnkfForecast_def, dmdEnkfForecast_eq_pow_mulVec (hankelBlockDiagOp d A) PhiH σ sgn
    z p hEig hRecon, hz]
  have hcol : (fun idx ↦ hankelDataMatrix m hd1 x idx j) = hankelEmbed x (d - 1 + j.1) := by
    ext idx; rw [hankelDataMatrix_apply]
  rw [hcol]; ext i
  have hi := congrFun (hankelHeadProj_pow_hankelBlockDiagOp_mulVec hd0 A x (d - 1 + j.1) p) i
  rw [hankelHeadProj_apply] at hi ⊢; simp only [← hi]

private lemma dmdEnkfObsMatrix_mul_ensembleAnomalyMatrix {N n r : ℕ}
    (zHat : Fin N → Fin (n + r) → ℝ) :
    dmdEnkfObsMatrix n r * ensembleAnomalyMatrix zHat =
      ensembleAnomalyMatrix (fun l ↦ dmdEnkfStateSlice (zHat l)) := by
  ext a i; rw [Matrix.mul_apply, ensembleAnomalyMatrix_apply,
    ← (finSumFinEquiv (m := n) (n := r)).sum_comp, Fintype.sum_sum_type]
  simp only [dmdEnkfObsMatrix_apply_inl, dmdEnkfObsMatrix_apply_inr, zero_mul,
    Finset.sum_const_zero, add_zero, ensembleAnomalyMatrix_apply, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dmdEnkfStateSlice_apply, ensembleMean_apply,
    Finset.mul_sum]
/-- Exact innovation covariance identity for `dmdEnkfObsMatrix`:
`kalmanInnovCov (dmdEnkfObsMatrix n r) R (ensembleCovarianceMatrix zHat)` equals
`ensembleCovarianceMatrix (fun i ↦ dmdEnkfStateSlice (zHat i)) + R`. -/
theorem kalmanInnovCov_dmdEnkfObsMatrix {N n r : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (zHat : Fin N → Fin (n + r) → ℝ) :
    kalmanInnovCov (dmdEnkfObsMatrix n r) R (ensembleCovarianceMatrix zHat) =
      ensembleCovarianceMatrix (fun i ↦ dmdEnkfStateSlice (zHat i)) + R := by
  rw [kalmanInnovCov_def, ensembleCovarianceMatrix_def, ensembleCovarianceMatrix_def,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  calc dmdEnkfObsMatrix n r * (ensembleAnomalyMatrix zHat * (ensembleAnomalyMatrix zHat)ᵀ) *
        (dmdEnkfObsMatrix n r)ᵀ
      = (dmdEnkfObsMatrix n r * ensembleAnomalyMatrix zHat) *
          (dmdEnkfObsMatrix n r * ensembleAnomalyMatrix zHat)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [dmdEnkfObsMatrix_mul_ensembleAnomalyMatrix]
private lemma ensembleCovarianceMatrix_mul_transpose_dmdEnkfObsMatrix_param {N n r : ℕ}
    (zHat : Fin N → Fin (n + r) → ℝ) (j : Fin r) (b : Fin n) :
    (ensembleCovarianceMatrix zHat * (dmdEnkfObsMatrix n r)ᵀ) (finSumFinEquiv (Sum.inr j)) b =
      enkfEnsembleAnomalyCrossCov (fun l ↦ dmdEnkfParamSlice (zHat l))
        (fun l ↦ dmdEnkfStateSlice (zHat l)) j b := by
  rw [ensembleCovarianceMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, dmdEnkfObsMatrix_mul_ensembleAnomalyMatrix, Matrix.smul_apply,
    Matrix.mul_apply, enkfEnsembleAnomalyCrossCov_apply]
  simp only [ensembleAnomalyMatrix_apply, Matrix.transpose_apply, dmdEnkfParamSlice_apply,
    ensembleMean_apply, smul_eq_mul]
/-- **Block Kalman gain cross-covariance parameter update theorem**: for `2 ≤ N` and `R.PosDef`,
`kalmanInnovCov` equals `P_{state} + R` (positive definite) and every parameter coordinate `j` in
`dmdEnkfStep` updates strictly via `enkfEnsembleAnomalyCrossCov * (P_{state} + R)⁻¹`. -/
theorem dmdEnkf_param_update_crossCov {N n r : ℕ} (hN : 2 ≤ N)
    (Phi : Matrix (Fin n) (Fin r) ℂ) (σ : Equiv.Perm (Fin r)) (sgn : Fin r → ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (zPrev w : Fin N → Fin (n + r) → ℝ)
    (y : Fin n → ℝ) (v : Fin N → Fin n → ℝ) (i : Fin N) (j : Fin r) :
    let zProp := enkfForecastMember (dmdEnkfPropMap Phi σ sgn) zPrev w
    kalmanInnovCov (dmdEnkfObsMatrix n r) R (ensembleCovarianceMatrix zProp) =
        ensembleCovarianceMatrix (fun l ↦ dmdEnkfStateSlice (zProp l)) + R ∧
      (ensembleCovarianceMatrix (fun l ↦ dmdEnkfStateSlice (zProp l)) + R).PosDef ∧
      dmdEnkfParamSlice (dmdEnkfStep Phi σ sgn R zPrev w y v i) j =
        dmdEnkfParamSlice (zProp i) j +
          ((enkfEnsembleAnomalyCrossCov (fun l ↦ dmdEnkfParamSlice (zProp l))
              (fun l ↦ dmdEnkfStateSlice (zProp l)) *
            (ensembleCovarianceMatrix (fun l ↦ dmdEnkfStateSlice (zProp l)) + R)⁻¹) *ᵥ
            enkfInnovation (dmdEnkfObsMatrix n r) y v zProp i) j := by
  intro zProp; have hInnov := kalmanInnovCov_dmdEnkfObsMatrix R zProp
  refine ⟨hInnov, by rw [← hInnov]; exact posDef_enkfInnovCov hN _ hR zProp, ?_⟩
  rw [dmdEnkfStep_apply, enkfOneStep_apply, enkfAnalysisEnsemble_apply,
    dmdEnkfParamSlice_apply, Pi.add_apply]
  congr 1; rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hInnov, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Matrix.mul_apply, Matrix.mul_apply]; congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ensembleCovarianceMatrix_mul_transpose_dmdEnkfObsMatrix_param zProp j b]
/-- **Real-eigenvalue spectral trapping** (lines 587, 614): when `σ = 1`, every entry of
`dmdEnkfLambdaMat 1 sgn z` has zero imaginary part, while `rotMat2 θ` (`0 < θ < π`) admits no
real eigenpairs. -/
theorem dmdEnkf_real_spectrum_trapped {n r : ℕ} (sgn : Fin r → ℝ) (z : Fin (n + r) → ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (∀ i j : Fin r, (dmdEnkfLambdaMat (1 : Equiv.Perm (Fin r)) sgn z i j).im = 0) ∧
      (∀ (v : Fin 2 → ℝ) (lam : ℝ), v ≠ 0 → rotMat2 θ *ᵥ v ≠ lam • v) := by
  refine ⟨fun i j ↦ ?_, fun v lam hv heig ↦ ?_⟩
  · rw [dmdEnkfLambdaMat_apply]; split_ifs
    · rw [dmdFilterDecode_apply]; split_ifs <;> simp at *
    · simp
  · have h0 := congrFun heig 0; have h1 := congrFun heig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat2_apply, Fin.isValue,
      Pi.smul_apply, smul_eq_mul] at h0 h1; norm_num at h0 h1
    have hzero : Real.sin θ * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      have hcomb : v 1 * (Real.cos θ * v 0 + -(Real.sin θ * v 1)) -
          v 0 * (Real.sin θ * v 0 + Real.cos θ * v 1) =
          v 1 * (lam * v 0) - v 0 * (lam * v 1) := by rw [h0, h1]
      linarith
    have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1])
end DMDEnKFAlgorithm
/-! ### 5. Non-degenerate `Fin 2` (`n = 2, r = 2`, dim `4`, `N = 3`) probabilistic witness -/
section Witness
open scoped ComplexOrder
private lemma posDef_finTwo_coupled (a : ℝ) (ha : 1 ≤ a) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (2 : ℝ) else a) else 1).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℝ) else a) else 1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.conjTranspose_apply, M,
      Matrix.of_apply, star_trivial] <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ M *ᵥ x = x 0 ^ 2 + (x 0 + x 1) ^ 2 + (a - 1) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, M, Matrix.of_apply,
      Fin.isValue]; norm_num; ring
  rw [hquad]; have htail : 0 ≤ (a - 1) * x 1 ^ 2 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _)
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), htail]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), htail]
private lemma witness_isConjugatePairedModes_rotModeMatrix :
    IsConjugatePairedModes (Equiv.swap (0 : Fin 2) 1) rotModeMatrix := by
  intro a j; fin_cases a <;> fin_cases j <;>
    simp [rotModeMatrix_apply, rotEigVecPlus_apply, rotEigVecMinus_apply]
private lemma witness_secondOrder_of_iid {N : ℕ} {ny Ω : Type*} [Fintype ny] [DecidableEq ny]
    [MeasurableSpace Ω] {P : Measure Ω} {R : Matrix ny ny ℝ} (hR : R.PosSemidef)
    {v : Fin N → Ω → ny → ℝ}
    (hvLaw : ∀ i : Fin N, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P)
    (hvInd : iIndepFun v P) :
    (∀ i j, MemLp (fun ω ↦ v i ω j) 2 P) ∧ (∀ i, vecMean P (v i) = 0) ∧
      (∀ i, vecCov P (v i) = R) ∧
      (∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → IsVecUncorrelated P (v i₁) (v i₂)) := by
  have hMom : ∀ i : Fin N, (∀ j, MemLp (fun ω ↦ v i ω j) 2 P) ∧ vecMean P (v i) = 0 ∧
      vecCov P (v i) = R := fun i ↦ by
    have hXi : ∀ j : ny, HasLaw (fun ω ↦ v i ω j) (gaussianReal 0 (R j j).toNNReal) P := fun j ↦
      (measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := j)).hasLaw.comp (hvLaw i)
    refine ⟨fun j ↦ (hXi j).hasGaussianLaw.memLp_two,
      funext fun j ↦ by rw [vecMean_apply, (hXi j).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
    ext j k; rw [vecCov_apply]
    have hcov := covariance_map (μ := P)
      (X := fun z : EuclideanSpace ℝ ny ↦ z j) (Y := fun z : EuclideanSpace ℝ ny ↦ z k)
      (Z := fun ω ↦ toLp 2 (v i ω)) (by fun_prop) (by fun_prop) (hvLaw i).aemeasurable
    simpa [Function.comp_def, (hvLaw i).map_eq, covariance_eval_multivariateGaussian hR] using
      hcov.symm
  exact ⟨fun i ↦ (hMom i).1, fun i ↦ (hMom i).2.1, fun i ↦ (hMom i).2.2,
    fun i₁ i₂ hne ↦ (hvInd.indepFun hne).isVecUncorrelated (hMom i₁).1 (hMom i₂).1⟩

private lemma witness_zProp_coupled_moments :
    let sgn : Fin 2 → ℝ := fun _ ↦ 1
    let zPrev : Fin 3 → Fin (2 + 2) → ℝ := fun
      | 0 => dmdEnkfAugment ![1, 0] ![1, Real.pi / 64]
      | 1 => dmdEnkfAugment ![-1, 0] ![1, Real.pi / 64]
      | 2 => dmdEnkfAugment ![0, 0] ![1, Real.pi / 64]
    let w : Fin 3 → Fin (2 + 2) → ℝ := fun
      | 0 => dmdEnkfAugment ![1, 1] ![1, 1]
      | 1 => dmdEnkfAugment ![0, 0] ![-1, 0]
      | 2 => dmdEnkfAugment ![-1, -1] ![0, -1]
    let zProp := enkfForecastMember (dmdEnkfPropMap rotModeMatrix (Equiv.swap 0 1) sgn) zPrev w
    ensembleCovarianceMatrix (fun i ↦ dmdEnkfStateSlice (zProp i)) 0 1 ≠ 0 ∧
      enkfEnsembleAnomalyCrossCov (fun i ↦ dmdEnkfParamSlice (zProp i))
        (fun i ↦ dmdEnkfStateSlice (zProp i)) ≠ 0 := by
  intro sgn zPrev w zProp
  have hSP (i : Fin 3) : dmdEnkfStateSlice (zProp i) = match i with
      | 0 => ![Real.cos (Real.pi / 64) + 1, Real.sin (Real.pi / 64) + 1]
      | 1 => ![-Real.cos (Real.pi / 64), -Real.sin (Real.pi / 64)]
      | 2 => ![-1, -1] := by
    ext a; dsimp only [zProp]; rw [enkfForecastMember_apply]
    have hA : (rotModeMatrix * dmdEnkfLambdaMat (Equiv.swap 0 1) sgn (zPrev i) *
        rotModeMatrix.pinv).map Complex.re = rotMat2 (Real.pi / 64) := by
      fin_cases i <;> exact (dmdEnkfLambdaMat_not_real_fin_two _ sgn).2.2.1
    simp only [dmdEnkfStateSlice_apply, Pi.add_apply]
    have hs := congrFun (dmdEnkfStateSlice_dmdEnkfPropMap rotModeMatrix (Equiv.swap 0 1) sgn
      (zPrev i)) a
    rw [dmdEnkfStateSlice_apply, hA] at hs; rw [hs]
    fin_cases i <;> fin_cases a <;>
      simp [zPrev, w, dmdEnkfAugment_def, rotMat2_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hPP (i : Fin 3) : dmdEnkfParamSlice (zProp i) = match i with
      | 0 => ![2, Real.pi / 64 + 1]
      | 1 => ![0, Real.pi / 64]
      | 2 => ![1, Real.pi / 64 - 1] := by
    ext j; dsimp only [zProp]; rw [enkfForecastMember_apply]
    simp only [dmdEnkfParamSlice_apply, Pi.add_apply]
    have hp := congrFun (dmdEnkfParamSlice_dmdEnkfPropMap rotModeMatrix (Equiv.swap 0 1) sgn
      (zPrev i)) j
    rw [dmdEnkfParamSlice_apply] at hp; rw [hp]
    fin_cases i <;> fin_cases j <;> simp [zPrev, w, dmdEnkfAugment_def] <;> norm_num
    ring
  have hSMean : ensembleMean (fun i ↦ dmdEnkfStateSlice (zProp i)) = 0 := by
    ext a; rw [ensembleMean_apply, Fin.sum_univ_three]; simp only [hSP]; fin_cases a <;> simp
  have hPMean : ensembleMean (fun i ↦ dmdEnkfParamSlice (zProp i)) = ![1, Real.pi / 64] := by
    ext j; rw [ensembleMean_apply, Fin.sum_univ_three]; simp only [hPP]
    fin_cases j <;> simp <;> ring
  have hcos : 0 < Real.cos (Real.pi / 64) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / 64) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [ensembleCovarianceMatrix_apply, hSMean, Fin.sum_univ_three]
    simp only [hSP, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (show 0 < ((3 : ℝ) - 1)⁻¹ *
      ((Real.cos (Real.pi / 64) + 1) * (Real.sin (Real.pi / 64) + 1) +
        (-Real.cos (Real.pi / 64)) * (-Real.sin (Real.pi / 64)) + (-1) * (-1)) by nlinarith).ne'
  · have hval := congrFun (congrFun h0 0) 0
    rw [enkfEnsembleAnomalyCrossCov_apply, hPMean, hSMean, Fin.sum_univ_three] at hval
    simp only [hPP, hSP, Matrix.cons_val_zero, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hval
    norm_num at hval; linarith

/-- **Non-degenerate `Fin 2` (`n = 2, r = 2`, dim `4`, `N = 3`) DMDEnKF probabilistic witness**:
instantiates `A = rotMat2 (π / 64)`, `Phi = rotModeMatrix`, involution `σ = Equiv.swap 0 1`,
coupled `C`, `P₀ = dmdEnkfInitCov C α₂`, `Q = dmdEnkfProcessCov α₁ α₂` (`0 < α₂ < α₁`),
coupled `R.PosDef`, coupled `N = 3` ensemble in `ℝ⁴`, and i.i.d. `N(0, R)` perturbations
verifying `dmdEnkf_param_update_crossCov`, exact `p`-step forecast agreement
`(rotMat2 (π / 64)) ^ p *ᵥ x`, zero imaginary parts, and unbiased mean and covariance moments. -/
theorem dmdEnkf_nondegenerate_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := rotMat2 (Real.pi / 64)
    let Phi : Matrix (Fin 2) (Fin 2) ℂ := rotModeMatrix
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let sgn : Fin 2 → ℝ := fun _ ↦ 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else (if j = 0 then 0 else 1)
    let X' : Matrix (Fin 2) (Fin 2) ℝ := A * X + E
    let C : Matrix (Fin 2) (Fin 2) ℝ := dmdEnkfSpinUpResidualCov 2 X X' A
    let α₁ : ℝ := 1
    let α₂ : ℝ := 1 / 4
    let P₀ : Matrix (Fin 4) (Fin 4) ℝ := dmdEnkfInitCov (r := 2) C α₂
    let Q : Matrix (Fin 4) (Fin 4) ℝ := dmdEnkfProcessCov (n := 2) (r := 2) α₁ α₂
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let zPrev : Fin 3 → Fin 4 → ℝ := fun
      | 0 => dmdEnkfAugment ![1, 0] ![1, Real.pi / 64]
      | 1 => dmdEnkfAugment ![-1, 0] ![1, Real.pi / 64]
      | 2 => dmdEnkfAugment ![0, 0] ![1, Real.pi / 64]
    let w : Fin 3 → Fin 4 → ℝ := fun
      | 0 => dmdEnkfAugment ![1, 1] ![1, 1]
      | 1 => dmdEnkfAugment ![0, 0] ![-1, 0]
      | 2 => dmdEnkfAugment ![-1, -1] ![0, -1]
    let y : Fin 2 → ℝ := ![3, -1]
    let x₀ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let z₀ : Fin 4 → ℝ := dmdEnkfAugment x₀ ![1, Real.pi / 64]
    let zProp := enkfForecastMember (dmdEnkfPropMap Phi σ sgn) zPrev w
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (v : Fin 3 → Ω → Fin 2 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ σ * σ = 1 ∧ IsConjugatePairedModes σ Phi ∧
        C.PosDef ∧ C 0 1 ≠ 0 ∧ P₀.PosDef ∧ P₀ 0 1 ≠ 0 ∧ 0 < α₂ ∧ α₂ < α₁ ∧ Q.PosDef ∧
        (∀ (i j : Fin 2),
          Q ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inr j))
              ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inr j)) <
            Q ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inl i))
              ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inl i))) ∧
        R.PosDef ∧ R 0 1 ≠ 0 ∧
        ensembleCovarianceMatrix (fun i ↦ dmdEnkfStateSlice (zProp i)) 0 1 ≠ 0 ∧
        enkfEnsembleAnomalyCrossCov (fun i ↦ dmdEnkfParamSlice (zProp i))
          (fun i ↦ dmdEnkfStateSlice (zProp i)) ≠ 0 ∧
        (∀ i : Fin 3, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P) ∧
        iIndepFun v P ∧
        0 < (kalmanInnovCov (dmdEnkfObsMatrix 2 2) R (ensembleCovarianceMatrix zProp)).det ∧
        (∀ (ω : Ω) (i : Fin 3) (j : Fin 2),
          dmdEnkfParamSlice (dmdEnkfStep Phi σ sgn R zPrev w y (fun l ↦ v l ω) i) j =
            dmdEnkfParamSlice (zProp i) j +
              ((enkfEnsembleAnomalyCrossCov
                  (fun l ↦ dmdEnkfParamSlice (zProp l))
                  (fun l ↦ dmdEnkfStateSlice (zProp l)) *
                (ensembleCovarianceMatrix (fun l ↦ dmdEnkfStateSlice (zProp l)) + R)⁻¹) *ᵥ
                enkfInnovation (dmdEnkfObsMatrix 2 2) y (fun l ↦ v l ω) zProp i) j) ∧
        (∀ p : ℕ, dmdEnkfForecast Phi σ sgn z₀ p = fun i ↦ (((A ^ p) *ᵥ x₀) i : ℂ)) ∧
        (∀ (ω : Ω) (i : Fin 3) (p : ℕ) (a : Fin 2),
          (dmdEnkfForecast Phi σ sgn
            (dmdEnkfStep Phi σ sgn R zPrev w y (fun l ↦ v l ω) i) p a).im = 0) ∧
        vecMean P (fun ω ↦ ensembleMean (dmdEnkfStep Phi σ sgn R zPrev w y (fun l ↦ v l ω))) =
          (1 - kalmanFilterGain (dmdEnkfObsMatrix 2 2) R (ensembleCovarianceMatrix zProp) *
              dmdEnkfObsMatrix 2 2) *ᵥ ensembleMean zProp +
            kalmanFilterGain (dmdEnkfObsMatrix 2 2) R (ensembleCovarianceMatrix zProp) *ᵥ y ∧
        ∀ a b : Fin 4,
          ∫ ω, ensembleCovarianceMatrix
              (dmdEnkfStep Phi σ sgn R zPrev w y (fun l ↦ v l ω)) a b ∂P =
            kalmanMeasUpdateCov (dmdEnkfObsMatrix 2 2) R (ensembleCovarianceMatrix zProp) a b := by
  intro A Phi σ sgn X E X' C α₁ α₂ P₀ Q R zPrev w y x₀ z₀ zProp
  have hσ2 : σ * σ = 1 := Equiv.swap_mul_self 0 1
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℝ) else 1) else 1
  have hCE : C = (2 : ℝ)⁻¹ • C₀ := by
    rw [show C = dmdEnkfSpinUpResidualCov 2 X X' A from rfl, dmdEnkfSpinUpResidualCov_def,
      show X' - A * X = E by simp [X']]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, C₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hCpos : C.PosDef := by rw [hCE]; exact (posDef_finTwo_coupled 1 le_rfl).smul (by norm_num)
  have hC01 : C 0 1 ≠ 0 := by rw [hCE]; simp [C₀]
  have hRpos : R.PosDef := by
    rw [show R = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (2 : ℝ) else 2) else 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R]]
    exact posDef_finTwo_coupled 2 (by norm_num)
  have hP₀01 : P₀ 0 1 ≠ 0 := by
    rw [show (0 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) by rfl,
      show (1 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) by rfl]
    simpa [P₀, dmdEnkfInitCov_def, Matrix.reindex_apply] using hC01
  obtain ⟨hSCov01, hCross00⟩ := witness_zProp_coupled_moments
  obtain ⟨Ω, mΩ, P, Xv, _, hX_law, hX_ind, hP⟩ := exists_iid (Fin 3) (multivariateGaussian 0 R)
  let v : Fin 3 → Ω → Fin 2 → ℝ := fun i ω ↦ (Xv i ω).ofLp
  have hvLaw : ∀ i : Fin 3, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P :=
    fun i ↦ by simpa [v] using hX_law i
  have hvInd : iIndepFun v P :=
    hX_ind.comp (fun _ ↦ WithLp.ofLp) (fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable)
  obtain ⟨hvLp, hvMean, hvCov, hvUncorr⟩ :=
    witness_secondOrder_of_iid hRpos.posSemidef hvLaw hvInd
  have hNontriv : Nontrivial Ω := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero; have h00 := congr_fun (congr_fun (hvCov 0) 0) 0
    rw [show v 0 = fun _ ↦ v 0 ω₀ from funext fun ω ↦ congrArg (v 0) (Subsingleton.elim ω ω₀),
      vecCov_const] at h00; simp [R] at h00
  have hForecast : ∀ p : ℕ, dmdEnkfForecast Phi σ sgn z₀ p = fun i ↦ (((A ^ p) *ᵥ x₀) i : ℂ) :=
    fun p ↦ dmdEnkfForecast_eq_pow_mulVec A Phi σ sgn z₀ p
      (by rw [show dmdEnkfLambdaMat σ sgn z₀ = _ from dmdEnkfLambdaMat_rot_pi64 sgn x₀]
          exact rotMat2_complex_diag (Real.pi / 64))
      (by rw [Matrix.IsUnit.pinv_eq_inv isUnit_rotModeMatrix, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_rotModeMatrix),
            Matrix.one_mulVec])
  refine ⟨Ω, mΩ, P, v, hNontriv, hP, hσ2, witness_isConjugatePairedModes_rotModeMatrix, hCpos,
    hC01, posDef_dmdEnkfInitCov hCpos (by norm_num [α₂]), hP₀01, by norm_num [α₂],
    by norm_num [α₁, α₂], posDef_dmdEnkfProcessCov (by norm_num [α₁]) (by norm_num [α₂]),
    dmdEnkfProcessCov_param_lt_state (n := 2) (r := 2) (by norm_num [α₁, α₂] : α₂ < α₁), hRpos,
    by simp [R], hSCov01, hCross00, hvLaw, hvInd,
    det_enkfInnovCov_pos (by norm_num : 2 ≤ 3) (dmdEnkfObsMatrix 2 2) hRpos zProp,
    fun ω i j ↦ (dmdEnkf_param_update_crossCov (by norm_num : 2 ≤ 3) Phi σ sgn
      hRpos zPrev w y (fun l ↦ v l ω) i j).2.2,
    hForecast, fun ω i p a ↦ im_dmdEnkfForecast_eq_zero hσ2
      witness_isConjugatePairedModes_rotModeMatrix sgn _ p a, ?_, ?_⟩
  · simpa only [dmdEnkfStep_def, enkfOneStep_def] using
      vecMean_ensembleMean_enkfAnalysisEnsemble (by norm_num : 0 < 3)
        (dmdEnkfObsMatrix 2 2) R zProp y (fun i j ↦ (hvLp i j).integrable one_le_two) hvMean
  · intro a b; simpa only [dmdEnkfStep_def, enkfOneStep_def] using
      integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble (by norm_num : 2 ≤ 3)
        (dmdEnkfObsMatrix 2 2) hRpos zProp y hvLp hvMean hvCov hvUncorr a b

end Witness

end Papers.arxiv_2301_05504
