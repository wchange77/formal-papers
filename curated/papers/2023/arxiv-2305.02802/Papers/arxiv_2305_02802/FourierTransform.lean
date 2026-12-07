module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Kenwright, "Dual-Quaternion
   Fourier Transform", arXiv:2305.02802 (v1), https://arxiv.org/abs/2305.02802. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02802.DualQuaternionAlgebra
public import Papers.arxiv_2305_02802.RigidScrewKinematics

import Mathlib.Algebra.Ring.GeomSum

/-!
# Discrete Dual-Quaternion Fourier Transform, Inversion, Parseval Identity, and Non-Commutativity

This module formalizes the right-sided and left-sided Discrete Dual-Quaternion Fourier Transforms
(DQFT) and Inverse Discrete Dual-Quaternion Fourier Transforms (IDQFT) on `M`-sample dual-quaternion
signals `Fin M → DualNumber ℍ[ℝ]` from `arXiv:2305.02802v1` under standard Lean axioms.

Signals of length `M` are modeled directly on `Fin M → DualNumber ℍ[ℝ]`, with exponential kernels
formed via Mathlib's Banach-algebra exponential `NormedSpace.exp` on `DualNumber ℍ[ℝ]`. Using the
slice `ℝ`-algebra embedding `complexToDualQuat μ hμ : ℂ →ₐ[ℝ] DualNumber ℍ[ℝ]`, discrete
dual-quaternion character sums reduce to roots of unity in `ℂ`, yielding unconditional two-sided
Fourier inversion for all `M : ℕ`, `ℝ`-linear equivalences on signal space, conservation of the
`DualNumber ℍ[ℝ]`-valued dual-squared magnitude `dualSqMag` (Parseval / Plancherel identity), and
sharp separation of right-sided and left-sided transforms for `M ≥ 3` due to dual-quaternion
non-commutativity.

## Main declarations

* `Papers.«arxiv-2305.02802».dqftAngle`, `Papers.«arxiv-2305.02802».dqftKernel`: discrete Fourier
  phase `2π x t / M` and integer-indexed exponential kernel `exp ((2π k / M) • μ)` with additive,
  conjugate, unit-magnitude, and `M`-periodic laws.
* `Papers.«arxiv-2305.02802».dqftRight`, `Papers.«arxiv-2305.02802».dqftLeft`,
  `Papers.«arxiv-2305.02802».idqftRight`, `Papers.«arxiv-2305.02802».idqftLeft`: the right-sided
  and left-sided forward and inverse discrete dual-quaternion Fourier transforms, together with
  `neg_two_pi_div_smul_eq_neg_mul`, `two_pi_div_smul_eq_mul`, `idqftRight_eq_dqftRight_neg`, and
  `idqftLeft_eq_dqftLeft_neg`.
* `Papers.«arxiv-2305.02802».dqftRight_const_mul`, `Papers.«arxiv-2305.02802».idqftRight_const_mul`,
  `Papers.«arxiv-2305.02802».dqftLeft_mul_const`, `Papers.«arxiv-2305.02802».idqftLeft_mul_const`,
  `Papers.«arxiv-2305.02802».quatConj_exp`, `Papers.«arxiv-2305.02802».quatConj_dqftRight`,
  `Papers.«arxiv-2305.02802».quatConj_idqftRight`: `ℝ`-linearity, one-sided `DualNumber ℍ[ℝ]`
  module homogeneity, and primary-conjugate intertwining between right-sided and left-sided
  transforms.
* `Papers.«arxiv-2305.02802».sq_eq_neg_one_iff_isPureDualQuat_and_isUnitDualQuat`,
  `Papers.«arxiv-2305.02802».sum_exp_sub_mul_of_sq_eq_neg_one`,
  `Papers.«arxiv-2305.02802».idqftRight_dqftRight`,
  `Papers.«arxiv-2305.02802».dqftRight_idqftRight`,
  `Papers.«arxiv-2305.02802».idqftLeft_dqftLeft`,
  `Papers.«arxiv-2305.02802».dqftLeft_idqftLeft`,
  `Papers.«arxiv-2305.02802».dqftRightLinearEquiv`,
  `Papers.«arxiv-2305.02802».dqftLeftLinearEquiv`: equivalence of `μ ^ 2 = -1` with pure unit dual
  quaternions, discrete character orthogonality, unconditional two-sided Fourier inversion, and
  `ℝ`-linear equivalences on `Fin M → DualNumber ℍ[ℝ]`.
* `Papers.«arxiv-2305.02802».exists_mu_idqftRight_dqftRight_ne`,
  `Papers.«arxiv-2305.02802».exists_mu_idqftLeft_dqftLeft_ne`,
  `Papers.«arxiv-2305.02802».exists_unitDualQuat_idqftRight_dqftRight_ne`,
  `Papers.«arxiv-2305.02802».exists_pureDualQuat_idqftRight_dqftRight_ne`: explicit counterexamples
  showing failure of Fourier inversion when `μ` does not satisfy `μ ^ 2 = -1`.
* `Papers.«arxiv-2305.02802».sum_dualSqMag_dqftRight`,
  `Papers.«arxiv-2305.02802».sum_dualSqMag_dqftLeft`,
  `Papers.«arxiv-2305.02802».sum_norm_fst_sq_dqftRight`,
  `Papers.«arxiv-2305.02802».sum_norm_fst_sq_dqftLeft`,
  `Papers.«arxiv-2305.02802».screwAxis_rigidTrajectory_dqft_inversion_and_parseval`:
  dual-quaternion Parseval / Plancherel conservation of `∑ dualSqMag`, primal `L²` energy
  conservation, and joint synthesis on 3D Plücker screw axes and rigid-body motion trajectories.
* `Papers.«arxiv-2305.02802».dqftRight_canonicalDualAxis_ne_dqftLeft`,
  `Papers.«arxiv-2305.02802».exists_dqftRight_ne_dqftLeft_of_three_le`,
  `Papers.«arxiv-2305.02802».dqftRight_eq_dqftLeft_of_le_two`,
  `Papers.«arxiv-2305.02802».exists_dqftRight_canonicalDualAxis_ne_dqftLeft_iff`: separation of
  right-sided and left-sided transforms on `M = 4` and all `M ≥ 3` along
  `canonicalDualAxis = i + ε j`, together with coincidence for `M ≤ 2`.

## Source correspondence

Corresponds to `arXiv:2305.02802v1` (`paper.tex`), Section 3.4
("Discrete Dual-Quaternion Fourier Transform (DQFT)", lines 737–784):
* Non-commutativity of dual-quaternion multiplication and right vs. left DQFT (`paper.tex`,
  lines 739–740): `dqftRight_canonicalDualAxis_ne_dqftLeft`,
  `exists_dqftRight_ne_dqftLeft_of_three_le`, `dqftRight_eq_dqftLeft_of_le_two`.
* Right-sided DQFT (`\label{eq:dqftR}`, Equation (12), lines 742–747): `dqftRight`,
  `dqftRight_def`, `dqftRight_apply`, `neg_two_pi_div_smul_eq_neg_mul`.
* Left-sided DQFT (`\label{eq:dqftL}`, Equation (13), lines 750–755): `dqftLeft`,
  `dqftLeft_def`, `dqftLeft_apply`.
* Right-sided IDQFT (`\label{eq:idqftR}`, Equation (14), lines 770–775): `idqftRight`,
  `idqftRight_def`, `idqftRight_apply`, `two_pi_div_smul_eq_mul`, `idqftRight_dqftRight`,
  `dqftRight_idqftRight`, `dqftRightLinearEquiv`, `sum_dualSqMag_dqftRight`.
* Left-sided IDQFT (`\label{eq:idqftL}`, Equation (15), lines 778–783): `idqftLeft`,
  `idqftLeft_def`, `idqftLeft_apply`, `idqftLeft_dqftLeft`, `dqftLeft_idqftLeft`,
  `dqftLeftLinearEquiv`, `sum_dualSqMag_dqftLeft`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02802

open scoped Quaternion RealInnerProductSpace

/-! ### 1. Pure-Unit Characterization of `μ ^ 2 = -1` and Exponential Conjugation -/

/-- Every dual-quaternion square root of `-1` is a pure dual quaternion. -/
theorem isPureDualQuat_of_sq_eq_neg_one {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) :
    IsPureDualQuat μ := by
  rcases (sq_eq_neg_one_iff μ).mp hμ with ⟨hfst_re, hfst_norm, hanti⟩
  refine isPureDualQuat_iff μ |>.mpr ⟨hfst_re, ?_⟩
  have hfst_ne : μ.fst ≠ 0 := by
    intro h0
    simp [h0] at hfst_norm
  have hsmul : (2 * μ.snd.re) • μ.fst = 0 := by
    ext
    · simp [hfst_re]
    · have h := congrArg (fun q : ℍ[ℝ] ↦ q.imI) hanti
      have heq : (μ.fst * μ.snd + μ.snd * μ.fst).imI = ((2 * μ.snd.re) • μ.fst).imI := by
        simp [hfst_re]
        ring
      exact heq.symm.trans h
    · have h := congrArg (fun q : ℍ[ℝ] ↦ q.imJ) hanti
      have heq : (μ.fst * μ.snd + μ.snd * μ.fst).imJ = ((2 * μ.snd.re) • μ.fst).imJ := by
        simp [hfst_re]
        ring
      exact heq.symm.trans h
    · have h := congrArg (fun q : ℍ[ℝ] ↦ q.imK) hanti
      have heq : (μ.fst * μ.snd + μ.snd * μ.fst).imK = ((2 * μ.snd.re) • μ.fst).imK := by
        simp [hfst_re]
        ring
      exact heq.symm.trans h
  rcases smul_eq_zero.mp hsmul with hre | h0
  · linarith
  · exact False.elim (hfst_ne h0)

/-- Every dual-quaternion square root of `-1` is a unit dual quaternion. -/
theorem isUnitDualQuat_of_sq_eq_neg_one {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) :
    IsUnitDualQuat μ :=
  (isPureDualQuat_sq_eq_neg_one_iff (isPureDualQuat_of_sq_eq_neg_one hμ)).mp hμ

/-- A dual quaternion `μ` satisfies `μ ^ 2 = -1` if and only if it is both pure and unit. -/
theorem sq_eq_neg_one_iff_isPureDualQuat_and_isUnitDualQuat (μ : DualNumber ℍ[ℝ]) :
    μ ^ 2 = -1 ↔ IsPureDualQuat μ ∧ IsUnitDualQuat μ :=
  ⟨fun hμ ↦ ⟨isPureDualQuat_of_sq_eq_neg_one hμ, isUnitDualQuat_of_sq_eq_neg_one hμ⟩,
    fun ⟨hp, hu⟩ ↦ sq_eq_neg_one_of_pure_unit hp hu⟩

/-- Pure dual quaternions are closed under negation. -/
theorem IsPureDualQuat.neg {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ) :
    IsPureDualQuat (-μ) := by
  rcases (isPureDualQuat_iff μ).mp hp with ⟨h1, h2⟩
  exact (isPureDualQuat_iff (-μ)).mpr ⟨by simp [h1], by simp [h2]⟩

/-- Unit dual quaternions are closed under negation. -/
theorem IsUnitDualQuat.neg {μ : DualNumber ℍ[ℝ]} (hu : IsUnitDualQuat μ) :
    IsUnitDualQuat (-μ) := by
  rw [isUnitDualQuat_def] at hu ⊢
  have hneg : (-μ : DualNumber ℍ[ℝ]) = (-1 : ℝ) • μ := by simp
  rw [hneg, dualSqMag_smul, hu]
  norm_num

private lemma continuous_quatConj : Continuous quatConj := by
  have heq : quatConj = fun ζ : DualNumber ℍ[ℝ] ↦
      TrivSqZeroExt.inl (star ζ.fst) + TrivSqZeroExt.inr (star ζ.snd) := by
    funext ζ
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (quatConj ζ), fst_quatConj, snd_quatConj]
  rw [heq]
  exact (TrivSqZeroExt.continuous_inl.comp (continuous_star.comp TrivSqZeroExt.continuous_fst)).add
    (TrivSqZeroExt.continuous_inr.comp (continuous_star.comp TrivSqZeroExt.continuous_snd))

private def quatConjOpRingHom : DualNumber ℍ[ℝ] →+* (DualNumber ℍ[ℝ])ᵐᵒᵖ where
  toFun ζ := MulOpposite.op (quatConj ζ)
  map_one' := by simp
  map_mul' ζ₁ ζ₂ := by rw [quatConj_mul, MulOpposite.op_mul]
  map_zero' := by simp
  map_add' ζ₁ ζ₂ := by rw [quatConj_add, MulOpposite.op_add]

/-- Primary dual-quaternion conjugation commutes with `NormedSpace.exp` on `DualNumber ℍ[ℝ]`. -/
theorem quatConj_exp (ζ : DualNumber ℍ[ℝ]) :
    quatConj (NormedSpace.exp ζ) = NormedSpace.exp (quatConj ζ) := by
  let : NormedAlgebra ℚ (DualNumber ℍ[ℝ]) := .restrictScalars ℚ ℝ (DualNumber ℍ[ℝ])
  have hcont : Continuous quatConjOpRingHom :=
    MulOpposite.continuous_op.comp continuous_quatConj
  have hmap := NormedSpace.map_exp quatConjOpRingHom hcont ζ
  change MulOpposite.op (quatConj (NormedSpace.exp ζ)) =
    NormedSpace.exp (MulOpposite.op (quatConj ζ)) at hmap
  rw [NormedSpace.exp_op] at hmap
  exact MulOpposite.op_injective hmap

/-- For any pure dual quaternion `μ`, primary conjugation of `exp (θ • μ)` negates the phase `θ`. -/
theorem quatConj_exp_smul_of_pure {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ) (θ : ℝ) :
    quatConj (NormedSpace.exp (θ • μ)) = NormedSpace.exp ((-θ) • μ) := by
  rw [quatConj_exp, quatConj_smul, quatConj_eq_neg_iff_isPureDualQuat.mpr hp, smul_neg, neg_smul]

/-! ### 2. Discrete Fourier Phase, Kernel, and the Four DQFT / IDQFT Operators -/

/-- Discrete Fourier phase angle `2π x t / M` for sample index `x`, frequency index `t`, and signal
length `M`. -/
def dqftAngle (M x t : ℕ) : ℝ :=
  2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ)

/-- Unfolding formula for `dqftAngle`. -/
theorem dqftAngle_def (M x t : ℕ) :
    dqftAngle M x t = 2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ) := by rfl

/-- Vanishing of `dqftAngle` at sample index `x = 0`. -/
@[simp]
theorem dqftAngle_zero_left (M t : ℕ) : dqftAngle M 0 t = 0 := by
  simp [dqftAngle]

/-- Vanishing of `dqftAngle` at frequency index `t = 0`. -/
@[simp]
theorem dqftAngle_zero_right (M x : ℕ) : dqftAngle M x 0 = 0 := by
  simp [dqftAngle]

/-- Symmetry of `dqftAngle` in sample and frequency indices `x` and `t`. -/
theorem dqftAngle_comm (M x t : ℕ) : dqftAngle M x t = dqftAngle M t x := by
  simp [dqftAngle, mul_comm]

/-- Integer-indexed discrete dual-quaternion Fourier kernel `exp ((2π k / M) • μ)`. -/
def dqftKernel (M : ℕ) (μ : DualNumber ℍ[ℝ]) (k : ℤ) : DualNumber ℍ[ℝ] :=
  NormedSpace.exp (((2 * Real.pi * (k : ℝ)) / (M : ℝ)) • μ)

/-- Unfolding formula for `dqftKernel`. -/
theorem dqftKernel_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (k : ℤ) :
    dqftKernel M μ k = NormedSpace.exp (((2 * Real.pi * (k : ℝ)) / (M : ℝ)) • μ) := by rfl

/-- At integer index `k = 0`, `dqftKernel M μ 0 = 1`. -/
@[simp]
theorem dqftKernel_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) : dqftKernel M μ 0 = 1 := by
  simp [dqftKernel]

/-- Negating the axis `μ` negates the integer index `k` in `dqftKernel`. -/
theorem dqftKernel_neg_axis (M : ℕ) (μ : DualNumber ℍ[ℝ]) (k : ℤ) :
    dqftKernel M (-μ) k = dqftKernel M μ (-k) := by
  simp only [dqftKernel, Int.cast_neg, mul_neg, neg_div, smul_neg, neg_smul]

/-- Group-homomorphism law `dqftKernel M μ (j + k) = dqftKernel M μ j * dqftKernel M μ k` whenever
`μ ^ 2 = -1`. -/
theorem dqftKernel_add_of_sq_eq_neg_one {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (j k : ℤ) :
    dqftKernel M μ (j + k) = dqftKernel M μ j * dqftKernel M μ k := by
  simp only [dqftKernel, ← exp_add_smul_of_sq_eq_neg_one hμ]
  congr 2
  push_cast
  ring

/-- Periodicity `dqftKernel M μ (k + M) = dqftKernel M μ k` for `M ≠ 0` and `μ ^ 2 = -1`. -/
theorem dqftKernel_add_natCast_of_sq_eq_neg_one {M : ℕ} (hM : M ≠ 0) {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (k : ℤ) :
    dqftKernel M μ (k + (M : ℤ)) = dqftKernel M μ k := by
  rw [dqftKernel_add_of_sq_eq_neg_one hμ]
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hperiod : dqftKernel M μ (M : ℤ) = 1 := by
    rw [dqftKernel_def, Int.cast_natCast, mul_div_assoc, div_self hM_real, mul_one,
      exp_smul_of_sq_eq_neg_one hμ (2 * Real.pi), Real.cos_two_pi, Real.sin_two_pi, zero_smul,
      add_zero, map_one]
  rw [hperiod, mul_one]

/-- Primary conjugate of `dqftKernel M μ k` for a pure dual quaternion `μ`. -/
theorem quatConj_dqftKernel_of_pure {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (k : ℤ) :
    quatConj (dqftKernel M μ k) = dqftKernel M μ (-k) := by
  rw [dqftKernel_def, dqftKernel_def, quatConj_exp_smul_of_pure hp]
  congr 2
  push_cast
  ring

/-- Every kernel value `dqftKernel M μ k` is a unit dual quaternion when `μ` is pure and unit. -/
theorem isUnitDualQuat_dqftKernel_of_pure_unit {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (k : ℤ) :
    IsUnitDualQuat (dqftKernel M μ k) :=
  isUnitDualQuat_exp_smul_of_pure_unit hp hu _

/-- Right-sided Discrete Dual-Quaternion Fourier Transform (DQFT) on `Fin M → DualNumber ℍ[ℝ]`,
placing the exponential kernel `exp (-(2π x t / M) • μ)` on the right of the signal `f x`. -/
def dqftRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) •
    ∑ x : Fin M,
      f x * NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ)

/-- Left-sided Discrete Dual-Quaternion Fourier Transform (DQFT) on `Fin M → DualNumber ℍ[ℝ]`,
placing the exponential kernel `exp (-(2π x t / M) • μ)` on the left of the signal `f x`. -/
def dqftLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) •
    ∑ x : Fin M,
      NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ) * f x

/-- Right-sided Inverse Discrete Dual-Quaternion Fourier Transform (IDQFT) on
`Fin M → DualNumber ℍ[ℝ]`, placing `exp ((2π x t / M) • μ)` on the right of `F x`. -/
def idqftRight (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) •
    ∑ x : Fin M,
      F x * NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ)

/-- Left-sided Inverse Discrete Dual-Quaternion Fourier Transform (IDQFT) on
`Fin M → DualNumber ℍ[ℝ]`, placing `exp ((2π x t / M) • μ)` on the left of `F x`. -/
def idqftLeft (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    DualNumber ℍ[ℝ] :=
  (1 / Real.sqrt (M : ℝ)) •
    ∑ x : Fin M,
      NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ) * F x

/-- Function-level unfolding equation for `dqftRight`. -/
theorem dqftRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ f = fun t ↦
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          f x * NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ) := by
  rfl

/-- Pointwise evaluation formula for `dqftRight`. -/
theorem dqftRight_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftRight M μ f t =
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          f x * NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ) := by
  rfl

/-- Function-level unfolding equation for `dqftLeft`. -/
theorem dqftLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ f = fun t ↦
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ) * f x := by
  rfl

/-- Pointwise evaluation formula for `dqftLeft`. -/
theorem dqftLeft_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftLeft M μ f t =
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          NormedSpace.exp ((-(2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ))) • μ) * f x := by
  rfl

/-- Function-level unfolding equation for `idqftRight`. -/
theorem idqftRight_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ F = fun t ↦
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          F x * NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ) := by
  rfl

/-- Pointwise evaluation formula for `idqftRight`. -/
theorem idqftRight_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftRight M μ F t =
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          F x * NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ) := by
  rfl

/-- Function-level unfolding equation for `idqftLeft`. -/
theorem idqftLeft_def (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ F = fun t ↦
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ) * F x := by
  rfl

/-- Pointwise evaluation formula for `idqftLeft`. -/
theorem idqftLeft_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftLeft M μ F t =
      (1 / Real.sqrt (M : ℝ)) •
        ∑ x : Fin M,
          NormedSpace.exp ((2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ) * F x := by
  rfl

/-- Compatibility between real scalar multiplication `(-(2π x t / M)) • μ` and right-hand central
scalar multiplication `-μ * algebraMap ℝ (DualNumber ℍ[ℝ]) (2π x t / M)`. -/
theorem neg_two_pi_div_smul_eq_neg_mul (M x t : ℕ) (μ : DualNumber ℍ[ℝ]) :
    (-(2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ))) • μ =
      -μ * algebraMap ℝ (DualNumber ℍ[ℝ]) (2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ)) := by
  rw [neg_mul, ← Algebra.commutes, ← Algebra.smul_def, neg_smul]

/-- Compatibility between real scalar multiplication `(2π x t / M) • μ` and right-hand central
scalar multiplication `μ * algebraMap ℝ (DualNumber ℍ[ℝ]) (2π x t / M)`. -/
theorem two_pi_div_smul_eq_mul (M x t : ℕ) (μ : DualNumber ℍ[ℝ]) :
    (2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ)) • μ =
      μ * algebraMap ℝ (DualNumber ℍ[ℝ]) (2 * Real.pi * ((x * t : ℕ) : ℝ) / (M : ℝ)) := by
  rw [← Algebra.commutes, ← Algebra.smul_def]

/-- Representation of `dqftRight` in terms of `dqftKernel`. -/
theorem dqftRight_eq_sum_dqftKernel (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftRight M μ f t =
      (1 / Real.sqrt (M : ℝ)) • ∑ x : Fin M, f x * dqftKernel M μ (-((x.val * t.val : ℕ) : ℤ)) := by
  simp only [dqftRight_apply, dqftKernel_def, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div]

/-- Representation of `dqftLeft` in terms of `dqftKernel`. -/
theorem dqftLeft_eq_sum_dqftKernel (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftLeft M μ f t =
      (1 / Real.sqrt (M : ℝ)) • ∑ x : Fin M, dqftKernel M μ (-((x.val * t.val : ℕ) : ℤ)) * f x := by
  simp only [dqftLeft_apply, dqftKernel_def, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div]

/-- Representation of `idqftRight` in terms of `dqftKernel`. -/
theorem idqftRight_eq_sum_dqftKernel (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftRight M μ F t =
      (1 / Real.sqrt (M : ℝ)) • ∑ x : Fin M, F x * dqftKernel M μ ((x.val * t.val : ℕ) : ℤ) := by
  simp only [idqftRight_apply, dqftKernel_def, Int.cast_natCast]

/-- Representation of `idqftLeft` in terms of `dqftKernel`. -/
theorem idqftLeft_eq_sum_dqftKernel (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftLeft M μ F t =
      (1 / Real.sqrt (M : ℝ)) • ∑ x : Fin M, dqftKernel M μ ((x.val * t.val : ℕ) : ℤ) * F x := by
  simp only [idqftLeft_apply, dqftKernel_def, Int.cast_natCast]

/-- `idqftRight` with axis `μ` equals `dqftRight` with negated axis `-μ`. -/
theorem idqftRight_eq_dqftRight_neg (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ F = dqftRight M (-μ) F := by
  funext t
  simp only [idqftRight_apply, dqftRight_apply, smul_neg, neg_smul, neg_neg]

/-- `idqftLeft` with axis `μ` equals `dqftLeft` with negated axis `-μ`. -/
theorem idqftLeft_eq_dqftLeft_neg (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ F = dqftLeft M (-μ) F := by
  funext t
  simp only [idqftLeft_apply, dqftLeft_apply, smul_neg, neg_smul, neg_neg]

/-- `dqftRight` with axis `μ` equals `idqftRight` with negated axis `-μ`. -/
theorem dqftRight_eq_idqftRight_neg (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ f = idqftRight M (-μ) f := by
  rw [idqftRight_eq_dqftRight_neg, neg_neg]

/-- `dqftLeft` with axis `μ` equals `idqftLeft` with negated axis `-μ`. -/
theorem dqftLeft_eq_idqftLeft_neg (M : ℕ) (μ : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ f = idqftLeft M (-μ) f := by
  rw [idqftLeft_eq_dqftLeft_neg, neg_neg]

/-! ### 3. Linearity, One-Sided Dual-Quaternion Homogeneity, and Conjugation Intertwining -/

/-- `dqftRight` maps the zero signal to zero. -/
@[simp]
theorem dqftRight_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) : dqftRight M μ 0 = 0 := by
  funext t
  simp [dqftRight_apply]

/-- `dqftRight` preserves signal addition. -/
theorem dqftRight_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (f + g) = dqftRight M μ f + dqftRight M μ g := by
  funext t
  simp only [dqftRight_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, smul_add]

/-- `dqftRight` commutes with signal negation. -/
theorem dqftRight_neg (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (-f) = -dqftRight M μ f := by
  funext t
  simp only [dqftRight_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, smul_neg]

/-- `dqftRight` preserves signal subtraction. -/
theorem dqftRight_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (f - g) = dqftRight M μ f - dqftRight M μ g := by
  rw [sub_eq_add_neg, dqftRight_add, dqftRight_neg, sub_eq_add_neg]

/-- `dqftRight` is `ℝ`-homogeneous. -/
theorem dqftRight_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (r : ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (r • f) = r • dqftRight M μ f := by
  funext t
  simp only [Pi.smul_apply, dqftRight_apply, Algebra.smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- `dqftLeft` maps the zero signal to zero. -/
@[simp]
theorem dqftLeft_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) : dqftLeft M μ 0 = 0 := by
  funext t
  simp [dqftLeft_apply]

/-- `dqftLeft` preserves signal addition. -/
theorem dqftLeft_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (f + g) = dqftLeft M μ f + dqftLeft M μ g := by
  funext t
  simp only [dqftLeft_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]

/-- `dqftLeft` commutes with signal negation. -/
theorem dqftLeft_neg (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (-f) = -dqftLeft M μ f := by
  funext t
  simp only [dqftLeft_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, smul_neg]

/-- `dqftLeft` preserves signal subtraction. -/
theorem dqftLeft_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (f g : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (f - g) = dqftLeft M μ f - dqftLeft M μ g := by
  rw [sub_eq_add_neg, dqftLeft_add, dqftLeft_neg, sub_eq_add_neg]

/-- `dqftLeft` is `ℝ`-homogeneous. -/
theorem dqftLeft_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (r : ℝ) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (r • f) = r • dqftLeft M μ f := by
  funext t
  simp only [Pi.smul_apply, dqftLeft_apply, Algebra.mul_smul_comm, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- `idqftRight` maps the zero signal to zero. -/
@[simp]
theorem idqftRight_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) : idqftRight M μ 0 = 0 := by
  rw [idqftRight_eq_dqftRight_neg, dqftRight_zero]

/-- `idqftRight` preserves signal addition. -/
theorem idqftRight_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F G : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (F + G) = idqftRight M μ F + idqftRight M μ G := by
  simp only [idqftRight_eq_dqftRight_neg, dqftRight_add]

/-- `idqftRight` commutes with signal negation. -/
theorem idqftRight_neg (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (-F) = -idqftRight M μ F := by
  simp only [idqftRight_eq_dqftRight_neg, dqftRight_neg]

/-- `idqftRight` preserves signal subtraction. -/
theorem idqftRight_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F G : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (F - G) = idqftRight M μ F - idqftRight M μ G := by
  simp only [idqftRight_eq_dqftRight_neg, dqftRight_sub]

/-- `idqftRight` is `ℝ`-homogeneous. -/
theorem idqftRight_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (r : ℝ) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (r • F) = r • idqftRight M μ F := by
  simp only [idqftRight_eq_dqftRight_neg, dqftRight_smul]

/-- `idqftLeft` maps the zero signal to zero. -/
@[simp]
theorem idqftLeft_zero (M : ℕ) (μ : DualNumber ℍ[ℝ]) : idqftLeft M μ 0 = 0 := by
  rw [idqftLeft_eq_dqftLeft_neg, dqftLeft_zero]

/-- `idqftLeft` preserves signal addition. -/
theorem idqftLeft_add (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F G : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (F + G) = idqftLeft M μ F + idqftLeft M μ G := by
  simp only [idqftLeft_eq_dqftLeft_neg, dqftLeft_add]

/-- `idqftLeft` commutes with signal negation. -/
theorem idqftLeft_neg (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (-F) = -idqftLeft M μ F := by
  simp only [idqftLeft_eq_dqftLeft_neg, dqftLeft_neg]

/-- `idqftLeft` preserves signal subtraction. -/
theorem idqftLeft_sub (M : ℕ) (μ : DualNumber ℍ[ℝ]) (F G : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (F - G) = idqftLeft M μ F - idqftLeft M μ G := by
  simp only [idqftLeft_eq_dqftLeft_neg, dqftLeft_sub]

/-- `idqftLeft` is `ℝ`-homogeneous. -/
theorem idqftLeft_smul (M : ℕ) (μ : DualNumber ℍ[ℝ]) (r : ℝ) (F : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (r • F) = r • idqftLeft M μ F := by
  simp only [idqftLeft_eq_dqftLeft_neg, dqftLeft_smul]

/-- Left `DualNumber ℍ[ℝ]`-linearity of `dqftRight`: left-multiplying every sample by `c`
left-multiplies every Fourier coefficient by `c`. -/
theorem dqftRight_const_mul {M : ℕ} {μ : DualNumber ℍ[ℝ]} (c : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftRight M μ (fun x ↦ c * f x) t = c * dqftRight M μ f t := by
  simp only [dqftRight_apply, mul_assoc, ← Finset.mul_sum, Algebra.mul_smul_comm]

/-- Left `DualNumber ℍ[ℝ]`-linearity of `idqftRight`: left-multiplying every frequency sample by
`c` left-multiplies the reconstructed signal by `c`. -/
theorem idqftRight_const_mul {M : ℕ} {μ : DualNumber ℍ[ℝ]} (c : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftRight M μ (fun x ↦ c * F x) t = c * idqftRight M μ F t := by
  simp only [idqftRight_eq_dqftRight_neg, dqftRight_const_mul]

/-- Right `DualNumber ℍ[ℝ]`-linearity of `dqftLeft`: right-multiplying every sample by `c`
right-multiplies every Fourier coefficient by `c`. -/
theorem dqftLeft_mul_const {M : ℕ} {μ : DualNumber ℍ[ℝ]} (c : DualNumber ℍ[ℝ])
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    dqftLeft M μ (fun x ↦ f x * c) t = dqftLeft M μ f t * c := by
  simp only [dqftLeft_apply, ← mul_assoc, ← Finset.sum_mul, Algebra.smul_mul_assoc]

/-- Right `DualNumber ℍ[ℝ]`-linearity of `idqftLeft`: right-multiplying every frequency sample by
`c` right-multiplies the reconstructed signal by `c`. -/
theorem idqftLeft_mul_const {M : ℕ} {μ : DualNumber ℍ[ℝ]} (c : DualNumber ℍ[ℝ])
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    idqftLeft M μ (fun x ↦ F x * c) t = idqftLeft M μ F t * c := by
  simp only [idqftLeft_eq_dqftLeft_neg, dqftLeft_mul_const]

/-- Primary conjugation intertwines `dqftRight` with `idqftLeft` whenever `μ` is pure. -/
theorem quatConj_dqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ)
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    quatConj (dqftRight M μ f t) = idqftLeft M μ (fun x ↦ quatConj (f x)) t := by
  rw [dqftRight_apply, idqftLeft_apply, quatConj_smul, quatConj_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [quatConj_mul, quatConj_exp_smul_of_pure hp, neg_neg]

/-- Primary conjugation intertwines `idqftRight` with `dqftLeft` whenever `μ` is pure. -/
theorem quatConj_idqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ)
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    quatConj (idqftRight M μ F t) = dqftLeft M μ (fun x ↦ quatConj (F x)) t := by
  rw [idqftRight_eq_dqftRight_neg, quatConj_dqftRight hp.neg, idqftLeft_eq_dqftLeft_neg, neg_neg]

/-- Primary conjugation intertwines `dqftLeft` with `idqftRight` whenever `μ` is pure. -/
theorem quatConj_dqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ)
    (f : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    quatConj (dqftLeft M μ f t) = idqftRight M μ (fun x ↦ quatConj (f x)) t := by
  rw [dqftLeft_apply, idqftRight_apply, quatConj_smul, quatConj_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [quatConj_mul, quatConj_exp_smul_of_pure hp, neg_neg]

/-- Primary conjugation intertwines `idqftLeft` with `dqftRight` whenever `μ` is pure. -/
theorem quatConj_idqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ)
    (F : Fin M → DualNumber ℍ[ℝ]) (t : Fin M) :
    quatConj (idqftLeft M μ F t) = dqftRight M μ (fun x ↦ quatConj (F x)) t := by
  rw [idqftLeft_eq_dqftLeft_neg, quatConj_dqftLeft hp.neg, idqftRight_eq_dqftRight_neg, neg_neg]

/-! ### 4. Discrete Character Orthogonality and Unconditional Two-Sided Fourier Inversion -/

private lemma complex_sum_exp_sub_mul {M : ℕ} (x t : Fin M) (hxt : x ≠ t) :
    (∑ u ∈ Finset.range M,
      Complex.exp ((2 * Real.pi * ((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ) : ℝ) * Complex.I) ^ u) =
        0 := by
  let θ : ℝ := 2 * Real.pi * ((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hM_pos : 0 < M := x.pos
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hM_complex : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hζ_pow : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    refine Complex.exp_eq_one_iff.mpr ⟨(t.val : ℤ) - (x.val : ℤ), ?_⟩
    simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_natCast, Int.cast_sub, Int.cast_natCast]
    field_simp [hM_complex]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv_c : (((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ h2piI
      calc
        (((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (θ : ℂ) * Complex.I := by
          dsimp only [θ]
          push_cast
          ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
    have hdiv_r : ((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ) = (n : ℝ) := by
      exact_mod_cast hdiv_c
    have hmul_r : (t.val : ℝ) - (x.val : ℝ) = (n : ℝ) * (M : ℝ) :=
      (div_eq_iff hM_real).mp hdiv_r
    have hmul_z : (t.val : ℤ) - (x.val : ℤ) = n * (M : ℤ) := by
      exact_mod_cast hmul_r
    have hlower : -(M : ℤ) < (t.val : ℤ) - (x.val : ℤ) := by omega
    have hupper : (t.val : ℤ) - (x.val : ℤ) < (M : ℤ) := by omega
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have hle : n * (M : ℤ) ≤ (-1) * (M : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · simp only [zero_mul] at hmul_z
      exact hxt (Fin.ext (by omega))
    · have hge : 1 * (M : ℤ) ≤ n * (M : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hgeom := geom_sum_mul ζ M
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne_one)

/-- Discrete dual-quaternion character orthogonality: for any `μ` satisfying `μ ^ 2 = -1` and
indices `x, t : Fin M`, summing `exp (((2π (t - x) u) / M) • μ)` over `u : Fin M` yields `M` when
`x = t` and `0` otherwise. -/
theorem sum_exp_sub_mul_of_sq_eq_neg_one {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (x t : Fin M) :
    (∑ u : Fin M,
      NormedSpace.exp
        (((2 * Real.pi * (((t.val : ℝ) - (x.val : ℝ)) * (u.val : ℝ))) / (M : ℝ)) • μ)) =
      if x = t then (M : DualNumber ℍ[ℝ]) else 0 := by
  split_ifs with hxt
  · subst hxt
    simp
  · let φ := complexToDualQuat μ hμ
    let θ : ℝ := 2 * Real.pi * ((t.val : ℝ) - (x.val : ℝ)) / (M : ℝ)
    have hterm : ∀ u : Fin M,
        NormedSpace.exp
          (((2 * Real.pi * (((t.val : ℝ) - (x.val : ℝ)) * (u.val : ℝ))) / (M : ℝ)) • μ) =
          φ (Complex.exp ((θ : ℂ) * Complex.I) ^ u.val) := by
      intro u
      have harg :
          ((2 * Real.pi * (((t.val : ℝ) - (x.val : ℝ)) * (u.val : ℝ))) / (M : ℝ)) • μ =
            φ ((u.val : ℂ) * ((θ : ℂ) * Complex.I)) := by
        have hreal :
            (2 * Real.pi * (((t.val : ℝ) - (x.val : ℝ)) * (u.val : ℝ))) / (M : ℝ) =
              (u.val : ℝ) * θ := by
          simp only [θ]
          ring
        rw [hreal]
        have hcast :
            (u.val : ℂ) * ((θ : ℂ) * Complex.I) =
              (((u.val : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hcast]
        simp [φ, Algebra.smul_def]
      rw [harg, map_exp_complexToDualQuat, Complex.exp_nat_mul]
    simp_rw [hterm, ← map_sum,
      Fin.sum_univ_eq_sum_range (fun u ↦ Complex.exp ((θ : ℂ) * Complex.I) ^ u) M]
    dsimp only [θ]
    rw [complex_sum_exp_sub_mul x t hxt, map_zero]

private lemma mul_natCast_dualQuat (ζ : DualNumber ℍ[ℝ]) (M : ℕ) :
    ζ * (M : DualNumber ℍ[ℝ]) = (M : ℝ) • ζ := by
  have hcast : (M : DualNumber ℍ[ℝ]) = (M : ℝ) • (1 : DualNumber ℍ[ℝ]) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [hcast, Algebra.mul_smul_comm, mul_one]

/-- Exact left-inverse Fourier reconstruction `idqftRight M μ (dqftRight M μ f) = f` for all
`M : ℕ` whenever `μ ^ 2 = -1`. -/
theorem idqftRight_dqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (dqftRight M μ f) = f := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact funext fun t ↦ Fin.elim0 t
  · funext t
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hsqrt_mul : (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) = (M : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hM_nonneg, one_div]
    rw [idqftRight_apply]
    simp only [dqftRight_apply, Algebra.smul_mul_assoc, ← Finset.smul_sum, smul_smul, hsqrt_mul]
    have hdouble :
        (∑ u : Fin M,
          (∑ x : Fin M,
            f x * NormedSpace.exp ((-(2 * Real.pi * ((x.val * u.val : ℕ) : ℝ) / (M : ℝ))) • μ)) *
          NormedSpace.exp ((2 * Real.pi * ((u.val * t.val : ℕ) : ℝ) / (M : ℝ)) • μ)) =
        ∑ x : Fin M,
          f x *
            ∑ u : Fin M,
              NormedSpace.exp
                (((2 * Real.pi * (((t.val : ℝ) - (x.val : ℝ)) * (u.val : ℝ))) / (M : ℝ)) • μ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, ← exp_add_smul_of_sq_eq_neg_one hμ]
      congr 3
      push_cast
      ring
    rw [hdouble]
    simp_rw [sum_exp_sub_mul_of_sq_eq_neg_one hμ _ t, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ t]
    simp only [Finset.mem_univ, ↓reduceIte, mul_natCast_dualQuat, smul_smul,
      inv_mul_cancel₀ hM_ne, one_smul]

/-- Exact right-inverse Fourier reconstruction `dqftRight M μ (idqftRight M μ F) = F` for all
`M : ℕ` whenever `μ ^ 2 = -1`. -/
theorem dqftRight_idqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (F : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (idqftRight M μ F) = F := by
  have hμ_neg : (-μ) ^ 2 = -1 := by rw [neg_sq, hμ]
  rw [idqftRight_eq_dqftRight_neg, dqftRight_eq_idqftRight_neg M μ]
  exact idqftRight_dqftRight hμ_neg F

/-- Exact left-inverse Fourier reconstruction `idqftLeft M μ (dqftLeft M μ f) = f` for all
`M : ℕ` whenever `μ ^ 2 = -1`. -/
theorem idqftLeft_dqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (dqftLeft M μ f) = f := by
  have hp : IsPureDualQuat μ := isPureDualQuat_of_sq_eq_neg_one hμ
  funext t
  rw [← quatConj_quatConj (idqftLeft M μ (dqftLeft M μ f) t), quatConj_idqftLeft hp]
  have hinner : (fun x ↦ quatConj (dqftLeft M μ f x)) = idqftRight M μ (fun x ↦ quatConj (f x)) :=
    funext (quatConj_dqftLeft hp f)
  rw [hinner, dqftRight_idqftRight hμ, quatConj_quatConj]

/-- Exact right-inverse Fourier reconstruction `dqftLeft M μ (idqftLeft M μ F) = F` for all
`M : ℕ` whenever `μ ^ 2 = -1`. -/
theorem dqftLeft_idqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1)
    (F : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (idqftLeft M μ F) = F := by
  have hμ_neg : (-μ) ^ 2 = -1 := by rw [neg_sq, hμ]
  rw [idqftLeft_eq_dqftLeft_neg, dqftLeft_eq_idqftLeft_neg M μ]
  exact idqftLeft_dqftLeft hμ_neg F

/-- Bundled `ℝ`-linear equivalence `(Fin M → DualNumber ℍ[ℝ]) ≃ₗ[ℝ] (Fin M → DualNumber ℍ[ℝ])`
given by `dqftRight` with inverse `idqftRight` whenever `μ ^ 2 = -1`. -/
def dqftRightLinearEquiv (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) :
    (Fin M → DualNumber ℍ[ℝ]) ≃ₗ[ℝ] (Fin M → DualNumber ℍ[ℝ]) where
  toFun := dqftRight M μ
  map_add' := dqftRight_add M μ
  map_smul' := dqftRight_smul M μ
  invFun := idqftRight M μ
  left_inv := idqftRight_dqftRight hμ
  right_inv := dqftRight_idqftRight hμ

/-- Evaluation of `dqftRightLinearEquiv` equals `dqftRight`. -/
@[simp, grind =]
theorem dqftRightLinearEquiv_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRightLinearEquiv M μ hμ f = dqftRight M μ f := by rfl

/-- Evaluation of `(dqftRightLinearEquiv M μ hμ).symm` equals `idqftRight`. -/
@[simp, grind =]
theorem dqftRightLinearEquiv_symm_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1)
    (F : Fin M → DualNumber ℍ[ℝ]) :
    (dqftRightLinearEquiv M μ hμ).symm F = idqftRight M μ F := by rfl

/-- Bundled `ℝ`-linear equivalence `(Fin M → DualNumber ℍ[ℝ]) ≃ₗ[ℝ] (Fin M → DualNumber ℍ[ℝ])`
given by `dqftLeft` with inverse `idqftLeft` whenever `μ ^ 2 = -1`. -/
def dqftLeftLinearEquiv (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) :
    (Fin M → DualNumber ℍ[ℝ]) ≃ₗ[ℝ] (Fin M → DualNumber ℍ[ℝ]) where
  toFun := dqftLeft M μ
  map_add' := dqftLeft_add M μ
  map_smul' := dqftLeft_smul M μ
  invFun := idqftLeft M μ
  left_inv := idqftLeft_dqftLeft hμ
  right_inv := dqftLeft_idqftLeft hμ

/-- Evaluation of `dqftLeftLinearEquiv` equals `dqftLeft`. -/
@[simp, grind =]
theorem dqftLeftLinearEquiv_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1)
    (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeftLinearEquiv M μ hμ f = dqftLeft M μ f := by rfl

/-- Evaluation of `(dqftLeftLinearEquiv M μ hμ).symm` equals `idqftLeft`. -/
@[simp, grind =]
theorem dqftLeftLinearEquiv_symm_apply (M : ℕ) (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1)
    (F : Fin M → DualNumber ℍ[ℝ]) :
    (dqftLeftLinearEquiv M μ hμ).symm F = idqftLeft M μ F := by rfl

/-- Pure-unit specialization of `idqftRight_dqftRight`. -/
theorem idqftRight_dqftRight_of_pure_unit {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    idqftRight M μ (dqftRight M μ f) = f :=
  idqftRight_dqftRight (sq_eq_neg_one_of_pure_unit hp hu) f

/-- Pure-unit specialization of `dqftRight_idqftRight`. -/
theorem dqftRight_idqftRight_of_pure_unit {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (F : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ (idqftRight M μ F) = F :=
  dqftRight_idqftRight (sq_eq_neg_one_of_pure_unit hp hu) F

/-- Pure-unit specialization of `idqftLeft_dqftLeft`. -/
theorem idqftLeft_dqftLeft_of_pure_unit {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    idqftLeft M μ (dqftLeft M μ f) = f :=
  idqftLeft_dqftLeft (sq_eq_neg_one_of_pure_unit hp hu) f

/-- Pure-unit specialization of `dqftLeft_idqftLeft`. -/
theorem dqftLeft_idqftLeft_of_pure_unit {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (F : Fin M → DualNumber ℍ[ℝ]) :
    dqftLeft M μ (idqftLeft M μ F) = F :=
  dqftLeft_idqftLeft (sq_eq_neg_one_of_pure_unit hp hu) F

/-! ### 5. Counterexamples to Fourier Inversion for Unconstrained Generators `μ` -/

private lemma idqftRight_dqftRight_two_impulse_eval_one (μ : DualNumber ℍ[ℝ]) :
    idqftRight 2 μ (dqftRight 2 μ (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) 1 =
      (1 / 2 : ℝ) • (1 + NormedSpace.exp (Real.pi • μ)) := by
  have hdqft : ∀ t : Fin 2,
      dqftRight 2 μ (fun i : Fin 2 ↦ if i = 0 then 1 else 0) t =
        (1 / Real.sqrt 2 : ℝ) • (1 : DualNumber ℍ[ℝ]) := by
    intro t
    rw [dqftRight_apply, Fin.sum_univ_two]
    simp
  have hsqrt2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [idqftRight_apply, Fin.sum_univ_two, hdqft 0, hdqft 1]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_smul,
    NormedSpace.exp_zero, mul_one, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have hpi : 2 * Real.pi / 2 = Real.pi := by ring
  rw [hpi, Algebra.smul_mul_assoc, one_mul, ← smul_add, smul_smul, hsqrt2]

private lemma idqftLeft_dqftLeft_two_impulse_eval_one (μ : DualNumber ℍ[ℝ]) :
    idqftLeft 2 μ (dqftLeft 2 μ (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) 1 =
      (1 / 2 : ℝ) • (1 + NormedSpace.exp (Real.pi • μ)) := by
  have hdqft : ∀ t : Fin 2,
      dqftLeft 2 μ (fun i : Fin 2 ↦ if i = 0 then 1 else 0) t =
        (1 / Real.sqrt 2 : ℝ) • (1 : DualNumber ℍ[ℝ]) := by
    intro t
    rw [dqftLeft_apply, Fin.sum_univ_two]
    simp
  have hsqrt2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have h0 : 2 * Real.pi * (((0 : Fin 2).val * (1 : Fin 2).val : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 0 := by
    norm_num
  have hpi :
      2 * Real.pi * (((1 : Fin 2).val * (1 : Fin 2).val : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by
    norm_num
  rw [idqftLeft_apply, Fin.sum_univ_two, hdqft 0, hdqft 1, h0, hpi, Nat.cast_ofNat, zero_smul,
    NormedSpace.exp_zero, one_mul, Algebra.mul_smul_comm, mul_one, ← smul_add, smul_smul, hsqrt2]

/-- Explicit counterexample (`μ = 0` on `M = 2`) showing that `idqftRight` fails to invert
`dqftRight` when `μ` is unconstrained. -/
theorem exists_mu_idqftRight_dqftRight_ne :
    ∃ μ : DualNumber ℍ[ℝ], ∃ f : Fin 2 → DualNumber ℍ[ℝ],
      idqftRight 2 μ (dqftRight 2 μ f) ≠ f := by
  refine ⟨0, fun i ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [idqftRight_dqftRight_two_impulse_eval_one] at h1
  have hfst := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) h1
  simp at hfst

/-- Explicit counterexample (`μ = 0` on `M = 2`) showing that `idqftLeft` fails to invert
`dqftLeft` when `μ` is unconstrained. -/
theorem exists_mu_idqftLeft_dqftLeft_ne :
    ∃ μ : DualNumber ℍ[ℝ], ∃ f : Fin 2 → DualNumber ℍ[ℝ],
      idqftLeft 2 μ (dqftLeft 2 μ f) ≠ f := by
  refine ⟨0, fun i ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [idqftLeft_dqftLeft_two_impulse_eval_one] at h1
  have hfst := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) h1
  simp at hfst

/-- Hypothesis-sharpness counterexample (`μ = 1`, which is a unit dual quaternion) showing that
`IsUnitDualQuat μ` alone without `IsPureDualQuat μ` does not suffice for Fourier inversion. -/
theorem exists_unitDualQuat_idqftRight_dqftRight_ne :
    ∃ μ : DualNumber ℍ[ℝ], IsUnitDualQuat μ ∧
      ∃ f : Fin 2 → DualNumber ℍ[ℝ], idqftRight 2 μ (dqftRight 2 μ f) ≠ f := by
  refine ⟨1, IsUnitDualQuat.one, fun i ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [idqftRight_dqftRight_two_impulse_eval_one] at h1
  have hexp : NormedSpace.exp (Real.pi • (1 : DualNumber ℍ[ℝ])) =
      TrivSqZeroExt.inl (Real.exp Real.pi : ℍ[ℝ]) := by
    have hinl : Real.pi • (1 : DualNumber ℍ[ℝ]) = TrivSqZeroExt.inl (Real.pi : ℍ[ℝ]) := by
      ext <;> simp
    rw [hinl, TrivSqZeroExt.exp_inl, Quaternion.exp_coe, Real.exp_eq_exp_ℝ]
  rw [hexp] at h1
  have hfst := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) h1
  simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.fst_inl, Quaternion.re_smul, Quaternion.re_add, Quaternion.re_one,
    Quaternion.re_coe, smul_eq_mul, one_ne_zero, ↓reduceIte, TrivSqZeroExt.fst_zero,
    Quaternion.re_zero] at hfst
  linarith [Real.exp_pos Real.pi]

/-- Hypothesis-sharpness counterexample (`μ = ε i ≠ 0`, which is a nonzero pure dual quaternion)
showing that `IsPureDualQuat μ` and `μ ≠ 0` without `IsUnitDualQuat μ` do not suffice for Fourier
inversion. -/
theorem exists_pureDualQuat_idqftRight_dqftRight_ne :
    ∃ μ : DualNumber ℍ[ℝ], IsPureDualQuat μ ∧ μ ≠ 0 ∧
      ∃ f : Fin 2 → DualNumber ℍ[ℝ], idqftRight 2 μ (dqftRight 2 μ f) ≠ f := by
  let μ : DualNumber ℍ[ℝ] := TrivSqZeroExt.inr Quaternion.quatI
  have hp : IsPureDualQuat μ := by simp [μ]
  have hne : μ ≠ 0 := by
    intro h0
    have hsnd := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.snd.imI) h0
    simp [μ] at hsnd
  refine ⟨μ, hp, hne, fun i ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [idqftRight_dqftRight_two_impulse_eval_one] at h1
  have hexp : NormedSpace.exp (Real.pi • μ) =
      1 + TrivSqZeroExt.inr (Real.pi • Quaternion.quatI) := by
    simp only [μ, ← TrivSqZeroExt.inr_smul, TrivSqZeroExt.exp_inr]
  rw [hexp] at h1
  have hfst := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) h1
  simp at hfst

/-! ### 6. Dual-Quaternion Parseval / Plancherel Identity (`dualSqMag` Conservation) -/

private lemma re_sum_quat {ι : Type*} (s : Finset ι) (g : ι → ℍ[ℝ]) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

/-- Dual-quaternion Parseval / Plancherel identity for `dqftRight`: for any pure unit dual
quaternion `μ`, `dqftRight M μ` preserves the total `DualNumber ℍ[ℝ]`-valued dual-squared
magnitude `∑ x, dualSqMag (f x)`. -/
theorem sum_dualSqMag_dqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, dualSqMag (dqftRight M μ f t)) = ∑ x : Fin M, dualSqMag (f x) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hμ : μ ^ 2 = -1 := sq_eq_neg_one_of_pure_unit hp hu
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hsq_sqrt : (1 / Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt hM_nonneg, one_div]
    let e : ℝ → DualNumber ℍ[ℝ] := fun θ ↦ NormedSpace.exp (θ • μ)
    let θ : Fin M → Fin M → ℝ :=
      fun x t ↦ 2 * Real.pi * ((x.val * t.val : ℕ) : ℝ) / (M : ℝ)
    have hterm : ∀ t : Fin M,
        dualSqMag (dqftRight M μ f t) =
          (M : ℝ)⁻¹ •
            ∑ x : Fin M, ∑ y : Fin M,
              f x * e (-θ x t + θ y t) * quatConj (f y) := by
      intro t
      rw [dqftRight_apply, dualSqMag_smul, hsq_sqrt, dualSqMag_def, quatConj_sum,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [quatConj_mul, quatConj_exp_smul_of_pure_unit hp hu, neg_neg]
      have hexp_mul : e (-θ x t) * e (θ y t) = e (-θ x t + θ y t) :=
        (exp_add_smul_of_sq_eq_neg_one hμ (-θ x t) (θ y t)).symm
      calc
        (f x * e (-θ x t)) * (e (θ y t) * quatConj (f y)) =
            f x * (e (-θ x t) * e (θ y t)) * quatConj (f y) := by simp only [mul_assoc]
        _ = f x * e (-θ x t + θ y t) * quatConj (f y) := by rw [hexp_mul]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : Fin M, ∑ t : Fin M, ∑ y : Fin M,
          f x * e (-θ x t + θ y t) * quatConj (f y)) =
        ∑ x : Fin M, ∑ y : Fin M,
          f x *
            (∑ t : Fin M,
              NormedSpace.exp
                (((2 * Real.pi * (((y.val : ℝ) - (x.val : ℝ)) * (t.val : ℝ))) / (M : ℝ)) • μ)) *
            quatConj (f y) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hang : -θ x t + θ y t =
          (2 * Real.pi * (((y.val : ℝ) - (x.val : ℝ)) * (t.val : ℝ))) / (M : ℝ) := by
        simp only [θ]
        push_cast
        ring
      simp only [e, hang]
    rw [hswap]
    simp_rw [sum_exp_sub_mul_of_sq_eq_neg_one hμ, mul_ite, mul_zero, ite_mul, zero_mul]
    have hdiag : ∀ x : Fin M,
        (∑ y : Fin M, if x = y then f x * (M : DualNumber ℍ[ℝ]) * quatConj (f y) else 0) =
          (M : ℝ) • dualSqMag (f x) := by
      intro x
      rw [Finset.sum_ite_eq Finset.univ x]
      simp only [Finset.mem_univ, ↓reduceIte, mul_natCast_dualQuat, Algebra.smul_mul_assoc,
        dualSqMag_def]
    simp_rw [hdiag, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]

/-- Dual-quaternion Parseval / Plancherel identity for `dqftLeft`: for any pure unit dual
quaternion `μ`, `dqftLeft M μ` preserves the total `DualNumber ℍ[ℝ]`-valued dual-squared
magnitude `∑ x, dualSqMag (f x)`. -/
theorem sum_dualSqMag_dqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, dualSqMag (dqftLeft M μ f t)) = ∑ x : Fin M, dualSqMag (f x) := by
  have hterm : ∀ t : Fin M,
      dualSqMag (dqftLeft M μ f t) =
        dualSqMag (dqftRight M (-μ) (fun x ↦ quatConj (f x)) t) := by
    intro t
    rw [← dualSqMag_quatConj (dqftLeft M μ f t), quatConj_dqftLeft hp,
      idqftRight_eq_dqftRight_neg]
  simp_rw [hterm]
  rw [sum_dualSqMag_dqftRight hp.neg hu.neg]
  simp

/-- Dual-quaternion Parseval / Plancherel identity for `idqftRight`. -/
theorem sum_dualSqMag_idqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (F : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, dualSqMag (idqftRight M μ F t)) = ∑ x : Fin M, dualSqMag (F x) := by
  simp_rw [idqftRight_eq_dqftRight_neg]
  exact sum_dualSqMag_dqftRight hp.neg hu.neg F

/-- Dual-quaternion Parseval / Plancherel identity for `idqftLeft`. -/
theorem sum_dualSqMag_idqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (F : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, dualSqMag (idqftLeft M μ F t)) = ∑ x : Fin M, dualSqMag (F x) := by
  simp_rw [idqftLeft_eq_dqftLeft_neg]
  exact sum_dualSqMag_dqftLeft hp.neg hu.neg F

/-- Primal `L²` norm-squared conservation for `dqftRight` along any pure unit dual quaternion
`μ`. -/
theorem sum_norm_fst_sq_dqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, ‖(dqftRight M μ f t).fst‖ ^ 2) = ∑ x : Fin M, ‖(f x).fst‖ ^ 2 := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) (sum_dualSqMag_dqftRight hp hu f)
  simpa [TrivSqZeroExt.fst_sum, re_sum_quat, fst_dualSqMag, -Quaternion.coe_pow] using h

/-- Primal `L²` norm-squared conservation for `dqftLeft` along any pure unit dual quaternion
`μ`. -/
theorem sum_norm_fst_sq_dqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, ‖(dqftLeft M μ f t).fst‖ ^ 2) = ∑ x : Fin M, ‖(f x).fst‖ ^ 2 := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.re) (sum_dualSqMag_dqftLeft hp hu f)
  simpa [TrivSqZeroExt.fst_sum, re_sum_quat, fst_dualSqMag, -Quaternion.coe_pow] using h

/-- Dual Plücker inner-product conservation for `dqftRight` along any pure unit dual quaternion
`μ`. -/
theorem sum_inner_fst_snd_dqftRight {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, inner ℝ (dqftRight M μ f t).fst (dqftRight M μ f t).snd) =
      ∑ x : Fin M, inner ℝ (f x).fst (f x).snd := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.snd.re) (sum_dualSqMag_dqftRight hp hu f)
  simp only [TrivSqZeroExt.snd_sum, re_sum_quat, snd_dualSqMag, Quaternion.re_coe,
    ← Finset.mul_sum] at h
  linarith

/-- Dual Plücker inner-product conservation for `dqftLeft` along any pure unit dual quaternion
`μ`. -/
theorem sum_inner_fst_snd_dqftLeft {M : ℕ} {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (f : Fin M → DualNumber ℍ[ℝ]) :
    (∑ t : Fin M, inner ℝ (dqftLeft M μ f t).fst (dqftLeft M μ f t).snd) =
      ∑ x : Fin M, inner ℝ (f x).fst (f x).snd := by
  have h := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.snd.re) (sum_dualSqMag_dqftLeft hp hu f)
  simp only [TrivSqZeroExt.snd_sum, re_sum_quat, snd_dualSqMag, Quaternion.re_coe,
    ← Finset.mul_sum] at h
  linarith

/-! ### 7. Non-Commutativity Separation of `dqftRight` and `dqftLeft` -/

/-- For signal lengths `M ≤ 2` and any axis `μ` with `μ ^ 2 = -1`, all discrete Fourier kernel
values lie in `{1, -1}` and therefore `dqftRight M μ f = dqftLeft M μ f` for every signal `f`. -/
theorem dqftRight_eq_dqftLeft_of_le_two {M : ℕ} (hM : M ≤ 2) {μ : DualNumber ℍ[ℝ]}
    (hμ : μ ^ 2 = -1) (f : Fin M → DualNumber ℍ[ℝ]) :
    dqftRight M μ f = dqftLeft M μ f := by
  interval_cases M
  · exact funext fun t ↦ Fin.elim0 t
  · funext t
    rw [dqftRight_apply, dqftLeft_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    fin_cases x
    fin_cases t
    simp
  · funext t
    rw [dqftRight_apply, dqftLeft_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    fin_cases x <;> fin_cases t
    · simp
    · simp
    · simp
    · simp only [one_mul, Nat.cast_one, Nat.cast_ofNat]
      have hpi : -(2 * Real.pi * 1 / 2) = -Real.pi := by ring
      rw [hpi, exp_smul_of_sq_eq_neg_one hμ (-Real.pi), Real.cos_neg, Real.sin_neg, Real.cos_pi,
        Real.sin_pi, neg_zero, zero_smul, add_zero, map_neg, map_one, mul_neg, mul_one, neg_mul,
        one_mul]

private lemma impulse_dqftRight_ne_dqftLeft_of_three_le {M : ℕ} (hM : 3 ≤ M) :
    let x₁ : Fin M := ⟨1, by omega⟩
    let ζ₀ : DualNumber ℍ[ℝ] :=
      TrivSqZeroExt.inl Quaternion.quatJ + TrivSqZeroExt.inr Quaternion.quatK
    let f : Fin M → DualNumber ℍ[ℝ] := fun x ↦ if x = x₁ then ζ₀ else 0
    dqftRight M canonicalDualAxis f ≠ dqftLeft M canonicalDualAxis f := by
  intro x₁ ζ₀ f heq
  have h1 := congrFun heq x₁
  have hsumR :
      (∑ x : Fin M,
        f x *
          NormedSpace.exp
            ((-(2 * Real.pi * ((x.val * x₁.val : ℕ) : ℝ) / (M : ℝ))) • canonicalDualAxis)) =
        ζ₀ * NormedSpace.exp ((-(2 * Real.pi / (M : ℝ))) • canonicalDualAxis) := by
    simp only [f, ite_mul, zero_mul, Finset.sum_ite_eq' Finset.univ x₁, Finset.mem_univ,
      ↓reduceIte, x₁, Nat.cast_one, mul_one]
  have hsumL :
      (∑ x : Fin M,
        NormedSpace.exp
          ((-(2 * Real.pi * ((x.val * x₁.val : ℕ) : ℝ) / (M : ℝ))) • canonicalDualAxis) *
        f x) =
        NormedSpace.exp ((-(2 * Real.pi / (M : ℝ))) • canonicalDualAxis) * ζ₀ := by
    simp only [f, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ x₁, Finset.mem_univ,
      ↓reduceIte, x₁, Nat.cast_one, mul_one]
  rw [dqftRight_apply, dqftLeft_apply, hsumR, hsumL,
    exp_smul_of_sq_eq_neg_one canonicalDualAxis_sq, Real.cos_neg, Real.sin_neg] at h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_ne : (Real.sqrt (M : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hM_pos)
  have hangle_pos : 0 < 2 * Real.pi / (M : ℝ) := by positivity
  have hangle_lt_pi : 2 * Real.pi / (M : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hM_pos]
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (2 * Real.pi / (M : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt_pi).ne'
  have hfst_imK := congrArg (fun ζ : DualNumber ℍ[ℝ] ↦ ζ.fst.imK) h1
  have hdiff :
      ((1 / Real.sqrt (M : ℝ)) •
        (ζ₀ * (algebraMap ℝ (DualNumber ℍ[ℝ]) (Real.cos (2 * Real.pi / (M : ℝ))) +
          (-Real.sin (2 * Real.pi / (M : ℝ))) • canonicalDualAxis))).fst.imK -
      ((1 / Real.sqrt (M : ℝ)) •
        ((algebraMap ℝ (DualNumber ℍ[ℝ]) (Real.cos (2 * Real.pi / (M : ℝ))) +
          (-Real.sin (2 * Real.pi / (M : ℝ))) • canonicalDualAxis) * ζ₀)).fst.imK =
      2 * ((Real.sqrt (M : ℝ))⁻¹ * Real.sin (2 * Real.pi / (M : ℝ))) := by
    simp [ζ₀, Algebra.algebraMap_eq_smul_one]
    ring
  have hprod_zero : (Real.sqrt (M : ℝ))⁻¹ * Real.sin (2 * Real.pi / (M : ℝ)) = 0 := by linarith
  exact mul_ne_zero hsqrt_ne hsin_ne hprod_zero

/-- Explicit separation of `dqftRight` and `dqftLeft` on `M = 4` along the non-degenerate pure
unit dual-quaternion axis `canonicalDualAxis = i + ε j` for the impulse signal `j + ε k` at
sample `x = 1`. -/
theorem dqftRight_canonicalDualAxis_ne_dqftLeft :
    dqftRight 4 canonicalDualAxis
      (fun x : Fin 4 ↦
        if x = 1 then
          TrivSqZeroExt.inl Quaternion.quatJ + TrivSqZeroExt.inr Quaternion.quatK
        else 0) ≠
    dqftLeft 4 canonicalDualAxis
      (fun x : Fin 4 ↦
        if x = 1 then
          TrivSqZeroExt.inl Quaternion.quatJ + TrivSqZeroExt.inr Quaternion.quatK
        else 0) :=
  impulse_dqftRight_ne_dqftLeft_of_three_le (by omega)

/-- For every signal length `M ≥ 3`, there exists a dual-quaternion signal `f` on `Fin M` for
which `dqftRight M canonicalDualAxis f ≠ dqftLeft M canonicalDualAxis f`. -/
theorem exists_dqftRight_ne_dqftLeft_of_three_le {M : ℕ} (hM : 3 ≤ M) :
    ∃ f : Fin M → DualNumber ℍ[ℝ],
      dqftRight M canonicalDualAxis f ≠ dqftLeft M canonicalDualAxis f :=
  ⟨_, impulse_dqftRight_ne_dqftLeft_of_three_le hM⟩

/-- Sharp sample-count characterization: `dqftRight M canonicalDualAxis` and
`dqftLeft M canonicalDualAxis` differ on some signal `f` if and only if `3 ≤ M`. -/
theorem exists_dqftRight_canonicalDualAxis_ne_dqftLeft_iff {M : ℕ} :
    (∃ f : Fin M → DualNumber ℍ[ℝ],
      dqftRight M canonicalDualAxis f ≠ dqftLeft M canonicalDualAxis f) ↔ 3 ≤ M := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hlt
    exact hf (dqftRight_eq_dqftLeft_of_le_two (by omega) canonicalDualAxis_sq f)
  · exact exists_dqftRight_ne_dqftLeft_of_three_le

/-! ### 8. Joint Intended-Domain Synthesis on 3D Plücker Screw-Motion Trajectories -/

/-- Joint intended-domain synthesis: for any 3D Plücker screw axis
`μ = screwAxis l (pluckerMoment p l)` with unit direction `‖l‖ = 1` and any `M`-sample rigid-body
trajectory `f x = rigidDualQuat (r x) (tr x)` (`‖r x‖ = 1`), both right-sided and left-sided DQFTs
admit exact IDQFT reconstruction and conserve the total unit dual-squared magnitude `M`. -/
theorem screwAxis_rigidTrajectory_dqft_inversion_and_parseval {M : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    (r : Fin M → ℍ[ℝ]) (hr : ∀ x, ‖r x‖ = 1) (tr : Fin M → EuclideanSpace ℝ (Fin 3)) :
    let μ := screwAxis l (pluckerMoment p l)
    let f : Fin M → DualNumber ℍ[ℝ] := fun x ↦ rigidDualQuat (r x) (tr x)
    idqftRight M μ (dqftRight M μ f) = f ∧
      idqftLeft M μ (dqftLeft M μ f) = f ∧
      (∑ t : Fin M, dualSqMag (dqftRight M μ f t)) = (M : DualNumber ℍ[ℝ]) ∧
      (∑ t : Fin M, dualSqMag (dqftLeft M μ f t)) = (M : DualNumber ℍ[ℝ]) := by
  intro μ f
  have hp : IsPureDualQuat μ := isPureDualQuat_screwAxis l (pluckerMoment p l)
  have hu : IsUnitDualQuat μ := isUnitDualQuat_screwAxis_pluckerMoment p hl
  have hunit_f : ∀ x : Fin M, dualSqMag (f x) = 1 := fun x ↦
    (isUnitDualQuat_def (f x)).mp (isUnitDualQuat_rigidDualQuat (hr x) (tr x))
  refine ⟨idqftRight_dqftRight_of_pure_unit hp hu f,
    idqftLeft_dqftLeft_of_pure_unit hp hu f, ?_, ?_⟩
  · rw [sum_dualSqMag_dqftRight hp hu f]
    simp [hunit_f]
  · rw [sum_dualSqMag_dqftLeft hp hu f]
    simp [hunit_f]

end Papers.arxiv_2305_02802
